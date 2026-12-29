import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B003
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace OAI.NumberTheory.RankCircuits
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → lP, AlmostEq → eP, Much → mP
open Growth renaming Grow → gP
open NSA renaming legal_fun → lF, legal_all → lA, legal_auto → lZ, Legal → Lg, plot_fun → pF
namespace NSA
private alias Plot.rP := Plot.reindex
private alias Plot.aP := Plot.app
private alias Legal.aP := Legal.app
end NSA
-- Rebase.Budget
section
noncomputable section
namespace Square
open NSA Growth HX
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Lift Filter NF
open ScaleSeq
namespace Params
variable (z:Params)
open Classical
set_option maxHeartbeats 1500000 in
private theorem rep_brMul {j:Stage}
   {k:Hy StationField} {ak:(i:Sample)→ StationField} (hk:Rep j k ak)
   {P:Obj.{0}} {aP:(i:Sample)→ Type 0} (hP:Rep j P aP)
   {I:Obj.{0}} {aI:(i:Sample)→ Type 0} (hI:Rep j I aI)
   {x:Arr P (NF.mat k I I)} {ax:(i:Sample)→(aP i)→ Matrix (aI i) (aI i) (ak i).K} (hx:Rep j x ax)
   {y:Arr P (NF.mat k I I)} {ay:(i:Sample)→(aP i)→ Matrix (aI i) (aI i) (ak i).K} (hy:Rep j y ay)
   (h:IsHFinite I) (ah:∀ i, Finite (aI i)) :
   Rep j (brMul k P I x y h) (fun i=>(letI:=(ah i); letI:=Fintype.ofFinite (aI i); (ax i)*(ay i))) :=
 rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:((_:((_:PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.2→ Matrix ρ.2 ρ.2 ρ.1.1.2.K))) × (ρ.1.1.2→ Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=> Finite ρ.1.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hk) hP) hI) hx) hy))
private theorem takeB (z:Params) (X Y:z.branch):
   ∃ j,∃ k:Sample→ StationField,∃ u:Sample→ Type,∃ A B:∀ i,((k i).K ≃ₐ[ℚ] (k i).K)→ Matrix (u i) (u i) (k i).K,
     Rep j z.k k∧Rep j z.L u∧Rep j X A∧Rep j Y B∧(∀ i,Finite (u i)):=by
 obtain ⟨s,k,u,g,p⟩:=pair_rep_hy z.k z.L
 have m:=rep_arr (rep_Gal g) (rep_mat g p p)
 obtain ⟨r,A,a⟩:=m.exists_rep X
 obtain ⟨v,B,b⟩:=(m.reidx r).exists_rep Y
 obtain ⟨q,_,w⟩:=reindex_of_eventually ((rep_finite ((p.reidx r).reidx v)).mp z.finite.out)
 exact ⟨_,_,_,_,_,((g.reidx r).reidx v).reidx q,((p.reidx r).reidx v).reidx q,
   (a.reidx v).reidx q,b.reidx q,w⟩
set_option maxHeartbeats 2000000 in
private theorem budget_eval {z:Params} (A B:z.branch) (σ:z.k.Gal) :
   (A*B) σ=A σ*B σ:=by
 obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:=takeB z A B
 obtain ⟨r,t,e⟩:=(rep_Gal g).exists_rep σ
 have h:=g.reidx r
 have i:=p.reidx r
 have l:=rep_Gal h
 have m:=rep_mat h i i
 have d:=fun j=> w (r j)
 exact Rep.unique (rep_ieval l m (rep_brMul h l i (a.reidx r) (b.reidx r) z.finite.out d) e)
   (rep_mmul h i i i (rep_ieval l m (a.reidx r) e) (rep_ieval l m (b.reidx r) e) z.finite.out d)
theorem OkB.mul {z:Params} {A B} (h:z.OkB A) (k:z.OkB B):z.OkB (A*B):=by
 intro σ
 rw [budget_eval]
 exact (h σ).mul (k σ)
theorem OkB.booked {z:Params} {A} (h:z.OkB A):z.OkB (z.booked A) :=
 OkB.mul ((okB_vert ..).mpr (ok_natMat ..)) h
set_option maxHeartbeats 2000000 in
theorem htB_mul (A B):z.htB (A*B)≤ z.htB A+z.htB B:=by
 rw [htB,htB,htB,← add_div]
 apply div_le_div_of_nonneg_right _ z.on_n.1.le
 obtain ⟨s,k,u,A,B,g,p,a,b,w⟩:=takeB z A B
 apply (ple (rep_heightAll g p (rep_brMul g (rep_Gal g) p a b z.finite.out w))
   (pa (rep_heightAll g p a) (rep_heightAll g p b))).mpr
 apply Eventually.of_forall
 intro i
 letI:=w i
 letI:=Fintype.ofFinite (u i)
 apply ciSup_le
 intro σ
 change rowHt (A i σ*B i σ)≤_
 exact (rowHt_mul ..).trans (add_le_add
   (le_ciSup (Set.finite_range (fun j=> rowHt (A i j))).bddAbove σ)
   (le_ciSup (Set.finite_range (fun j=> rowHt (B i j))).bddAbove σ))
theorem booking_ht (A) :
   z.htB (z.booked A)≤ z.logSize z.bookingNum+z.htB A:=by
 refine (z.htB_mul ..).trans ?_
 rw [z.htB_vert]
 gcongr
 exact z.ht_natMat _
theorem logSize_nn (n):0≤ z.logSize n :=
 (z.ht_nonneg _).trans (z.ht_natMat n)
theorem ledge_gaps :
   (1< z.ledge)∧
   ((mP z.floorWide 1 z.basic.v))∧
   ((mP z.basic.v 1 z.ledge))∧
   ((mP z.ledge 1 z.loft)):=by
 have e:=Scale.mid_gap (Scale.mid_gap z.gaps_bigger.1).1
 exact ⟨one_lt_two.trans_le (z.basic.mid (z.basic.mid z.bigger)).two_le,
   (Scale.mid_gap z.gaps_basic.1).2,e⟩
theorem loft_gaps :
   1< z.loft∧((mP z.basic.v 1 z.loft))∧((mP z.loft 1 z.bigger.v)):=by
 exact ⟨one_lt_two.trans_le (z.basic.mid z.bigger).two_le,Scale.mid_gap z.gaps_bigger.1⟩
theorem d_roomy (r:z.roomy=true):z.d=z.bigger:=by rw [d,r]; rfl
theorem d_small (r:z.roomy=false):z.d=z.basic:=by rw [d,r]; rfl
variable {z} {c:Quote} {A:z.branch}
theorem Client.live (h:z.Client c):z.Live c.s:=h.1
set_option maxHeartbeats 450000 in
theorem Client.wide (h:z.Client c) (r:z.roomy=true):z.Wide c.x∧z.Wide c.y:=by
 unfold Wide Width
 rw [z.d_roomy r]
 have e:=Scale.mid_gap z.gaps_bigger.1
 have v:z.basic.mid (z.basic.mid z.bigger)< z.basic.mid z.bigger:=(Scale.mid_gap e.1).2
 have w:z.basic.mid (z.basic.mid z.bigger)≤ z.bigger:=(v.trans e.2).le
 have m:z.bigger.Mod z.ledge:=Scale.le_def.mp w
 have n:=zero_le_one.trans z.gaps_floorWide.1.le
 obtain ⟨_,_,a,b,c,d⟩:=h
 exact ⟨⟨⟨n.trans a,m.of_between (n.trans a) b⟩,a⟩,⟨⟨n.trans c,m.of_between (n.trans c) d⟩,c⟩⟩
theorem Buys.ok (a:z.Buys c A):z.OkB A:=by
 rcases a with rfl | ⟨_,rfl,_,h,_⟩
 · exact z.vert_zero ▸ (okB_vert ..).mpr z.ok_zero
 · exact h.booked
theorem Buys.ht (a:z.Buys c A) (h:z.Client c):z.htB A≤ c.y:=by
 have n:=zero_le_one.trans z.gaps_floorWide.1.le
 rcases a with rfl | ⟨B,rfl,_,_,k⟩
 · rw [z.htB_zero]; exact n.trans h.2.2.2.2.1
 · linarith [z.booking_ht B,n.trans h.2.2.1,inv_pos.mpr (zero_lt_two.trans_le (Ej_two_le 0))]
theorem Buys.cheap (a:z.Buys c A) (h:z.Client c) (w:z.Wide c.y) :
   z.CheapB A:=by
 exact w.1.2.of_between (z.priceB_nonneg A) ((z.priceB_le a.ok).trans (a.ht h))
end Params
end Square
end
end
-- Rebase.Frames
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
abbrev Trace (X X':C.Obj):=((HX.Obj.prod X X')).Sub
def Match (r:Trace X X') (x:X.El o) (x':X'.El o):=((r).contains (x.pair x'))
def DomLower (f:(HX.Hom X Y)) (r:Trace X X') (s:Trace Y Y') :=
 f.image r.dom≤ s.dom∧f.image r.ker≤ s.ker
structure Partial (r:Trace X X'):Prop where
 vert:r.vert=⊥
 range:r.range=⊤
structure Frames (r:Trace X X') (L U:X.Sub):Prop extends Partial r where
 ker:r.ker=L
 dom:r.dom=U
structure Sends (r:Trace X X') (s:Trace Y Y') (f:(HX.Hom X Y)) (f':(HX.Hom X' Y')):Prop where
 source:Partial r
 target:Partial s
 sends {o:Obs G} {x:X.El o} {x':X'.El o} :
   Match r x x'→ Match s (f x) (f' x')
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
namespace Match
variable {x y:X.El o} {x' y':X'.El o}
theorem zero:Match r (0:X.El o) 0:=by simp [Match]
theorem add (h:Match r x x') (k:Match r y y'):Match r (x+y) (x'+y') :=
 by rw [Match,show (x+y).pair (x'+y')=x.pair x'+y.pair y' by apply El.ext <;> simp]; exact r.add_mem h k
theorem neg (h:Match r x x'):Match r (-x) (-x') :=
 by rw [Match,show (-x).pair (-x')=-(x.pair x') by apply El.ext <;> simp]; exact r.neg_mem h
theorem sub (h:Match r x x') (k:Match r y y'):Match r (x-y) (x'-y'):=by
 simpa [sub_eq_add_neg] using h.add k.neg
theorem dom (h:Match r x x'):((r.dom).contains x):=Sub.mem_dom.mpr ⟨_,h⟩
theorem diff (h:Match r x x') (k:Match r y x'):((r.ker).contains (x-y)) :=
 Sub.mem_ker.mpr (show Match r (x-y) 0 by simpa using h.sub k)
end Match
namespace Partial
variable (h:Partial r)
include h
theorem lift (x':X'.El o):∃ x,Match r x x' :=
 Sub.mem_range.mp (by simp [h.range])
theorem eq {x:X.El o} {x' y'} (m:Match r x x') (n:Match r x y'):x'=y' :=
 sub_eq_zero.mp <| Sub.mem_bot.mp <| h.vert.le <|
   Sub.mem_vert.mpr (show Match r 0 (x'-y') by simpa using m.sub n)
theorem frame:Frames r r.ker r.dom:=⟨h,rfl,rfl⟩
theorem pull_iff {x:X.El o} {x'} (m:Match r x x') (D:X'.Sub) :
   ((r.relPreimage D).contains x)↔((D).contains x'):=by
 rw [Sub.mem_relPreimage]
 refine ⟨?_,fun k=>⟨_,k,m⟩⟩
 rintro ⟨y',k,e⟩
 rwa [h.eq m e]
end Partial
def Trace.down (r:Trace X X'):=r.relImage
theorem Trace.legal_down:Lg (@Trace.down G κ C):=by exact Sub.legal_relImage
theorem mem_down {x':X'.El o} :
   ((r.down U).contains x')↔∃ x, U.contains x∧Match r x x':=Sub.mem_relImage
theorem Match.down {x:X.El o} {x'} (m:Match r x x') (a:((U).contains x)):((r.down U).contains x') :=
 mem_down.mpr ⟨_,a,m⟩
theorem down_mono (r:Trace X X'):Monotone r.down:=by
 intro _ _ h _ _ k
 obtain ⟨_,l,m⟩:=mem_down.mp k
 exact m.down (h l)
namespace Frames
theorem of_match
   (uniq:∀ {x:X.El ⊤} {x' y'},Match r x x'→ Match r x y'→ x'=y')
   (lift:∀ x':X'.El ⊤,∃ x,Match r x x')
   (lower:∀ x:X.El ⊤,Match r x 0↔((L).contains x))
   (upper:∀ x:X.El ⊤,(∃ x',Match r x x')↔((U).contains x)) :
   Frames r L U:=by
 refine ⟨⟨?_,?_⟩,Sub.ext (fun x=> Sub.mem_ker.trans (lower x)),
   Sub.ext (fun x=> Sub.mem_dom.trans (upper x))⟩
 · apply Sub.ext; intro x
   rw [Sub.mem_vert,Sub.mem_bot]
   exact ⟨fun h=> uniq h Match.zero,by rintro rfl; exact Match.zero⟩
 · apply Sub.ext; intro x
   exact iff_of_true (Sub.mem_range.mpr (lift x)) (by simp)
variable (h:Frames r L U)
include h
theorem lower {x:X.El o}:Match r x 0↔((L).contains x) :=
 by rw [← h.ker]; exact Sub.mem_ker.symm
theorem upper {x:X.El o} {x'} (m:Match r x x'):((U).contains x) :=
 by rw [← h.dom]; exact m.dom
theorem post {x:X.El o} (a:((U).contains x)):∃ x',Match r x x' :=
 Sub.mem_dom.mp (h.dom.ge a)
theorem lower_iff {x:X.El o} {x'} (m:Match r x x'):((L).contains x)↔x'=0 :=
 ⟨fun a=> h.eq m (h.lower.mpr a),by rintro rfl; exact h.lower.mp m⟩
theorem down:r.down U=⊤:=by
 apply top_unique
 intro _ x _
 obtain ⟨_,m⟩:=h.lift x
 exact m.down (h.upper m)
theorem down_iff {x:X.El o} {x'} (m:Match r x x') (D:X.Sub) :
   ((r.down D).contains x')↔((D⊔L).contains x):=by
 rw [mem_down,Sub.mem_sup]
 constructor
 · rintro ⟨y,k,j⟩
   exact ⟨_,k,_,h.ker.le (m.diff j),by abel⟩
 · rintro ⟨y,k,l,a,rfl⟩
   exact ⟨_,k,by simpa using m.sub (h.lower.mpr a)⟩
theorem dim_down (D:X.Sub) :
   (r.down D).dim=(D⊓U).dim - (D⊓L).dim:=by
 let t:=r⊓D.prod ⊤
 have k:t.ker=D⊓L:=by
   apply Sub.ext; intro x; rw [← h.ker]; simp [t,and_comm]
 have d:t.dom=D⊓U:=by
   apply Sub.ext; intro x; rw [← h.dom]; simp [t,Sub.mem_dom,and_comm]
 have v:t.vert=⊥:=by
   rw [← h.vert]
   apply Sub.ext; intro x; simp [t]
 have g:=t.dim_vert_add_dom.trans t.dim_ker_add_range.symm
 rw [v,d,k,Sub.dim_bot] at g
 change t.range.dim=_
 linarith
theorem dim:X'.dim=U.dim - L.dim:=by
 have g:=r.dim_vert_add_dom.trans r.dim_ker_add_range.symm
 rw [h.vert,h.range,h.dom,h.ker,Sub.dim_bot,Sub.dim_top] at g
 linarith
end Frames
end Square
end
end
-- Rebase.MM
section
noncomputable section
namespace Square
open NSA Growth HX
namespace Plates
variable {plain:Bool} (z:Plates plain) {o:Obs z.G}
theorem mem_MM {s x y A} {a:z.C.Pin o (Knobs.prod z.w z.w)} :
   ((z.MM s x y A).contains a)↔
     ∃ hx hy,z.br s A (z.ev s x ((z.V x).view a.fst hx)) =
              z.ev s y ((z.V y).view a.snd hy):=by
 unfold MM
 constructor
 · intro h
   have k:=(((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph).hi h
   rw [← Obj.Sub.view_mem (h:=k),Hom.mem_preimage,Hom.prod_apply,
     Hom.pair_mem_graph,Obj.El.view_fst,Obj.El.view_snd] at h
   exact ⟨_,_,h⟩
 · rintro ⟨hx,hy,e⟩
   rw [← Obj.Sub.view_mem (h:=Zone.mem_prod.mpr ⟨hx,hy⟩),Hom.mem_preimage,Hom.prod_apply,
     Hom.pair_mem_graph,Obj.El.view_fst,Obj.El.view_snd]
   exact e
theorem mem_ev_ker {s x} {a:z.C.Pin o z.w} :
   (((z.ev s x).ker.zone).contains a)↔∃ h,z.ev s x ((z.V x).view a h)=0:=by
 constructor
 · exact fun h=>⟨(z.ev s x).ker.hi h,Hom.mem_ker.mp (Obj.Sub.view_mem.mpr h)⟩
 · rintro ⟨h,e⟩
   exact Obj.Sub.view_mem.mp (Hom.mem_ker.mpr e)
variable [Pages z]
theorem MM_zero {s} (hs:z.Live s) (x y) :
   z.MM s x y 0=(z.v x).prod (z.ev s y).ker.zone:=by
 apply Zone.ext; intro a
 rw [z.mem_MM,z.br_zero hs,Zone.mem_prod,z.mem_ev_ker]
 constructor
 · rintro ⟨hx,hy,h⟩
   rw [Hom.zero_apply] at h
   exact ⟨hx,hy,h.symm⟩
 · rintro ⟨hx,hy,h⟩
   exact ⟨hx,hy,(Hom.zero_apply _).trans h.symm⟩
theorem ht_MM_zero {s} (hs:z.Live s) (x y) :
   z.height (z.MM s x y 0)=z.height (z.ev s y).ker.zone:=by
 rw [z.MM_zero hs,Chassis.height,z.Q.ht_prod]
 change z.height (z.v x)+_=_
 rw [z.ht_v,zero_add]
theorem ev_view {s x y} (hs:z.Live s)
   (hx:z.Width x) (hy:z.Width y) {a:z.C.Pin o z.w} (u:((z.v x).contains a)) (v:((z.v y).contains a)) :
   z.ev s x ((z.V x).view a u)=z.ev s y ((z.V y).view a v):=by
 wlog h:x≤ y generalizing x y
 · exact (this hy hx v u (le_of_not_ge h)).symm
 have p:=hx.pass hy (AlmostLE.of_le h)
 have k:z.vx x y 1 ((z.V x).view a u)=(z.V y).view a v:=by
   rw [z.vx_view p,Obj.view_eq,z.track_one,act_id,sub_self]
   exact Zone.zero_mem _
 rw [← k,← Hom.comp_apply,z.ev_vx hs p,z.ver_one hs,Hom.id_comp]
theorem MM_width_le {s x x' y y'} (hs:z.Live s)
   (hx:z.Width x) (hx':z.Width x') (hy:z.Width y) (hy':z.Width y')
   (h:(lP z.G.v x x')) (k:(lP z.G.v y y')) (A) :
   z.MM s x y A≤ z.MM s x' y' A:=by
 intro _ _ ha
 obtain ⟨u,v,e⟩:=z.mem_MM.mp ha
 refine z.mem_MM.mpr ⟨z.v_mono hx hx' h u,z.v_mono hy hy' k v,?_⟩
 rwa [z.ev_view hs hx' hx _ u,z.ev_view hs hy' hy _ v]
theorem MM_width {s x x' y y'} (hs:z.Live s)
   (hx:z.Width x) (hx':z.Width x') (hy:z.Width y) (hy':z.Width y')
   (h:(eP z.G.v x x')) (k:(eP z.G.v y y')) (A) :
   z.MM s x y A=z.MM s x' y' A :=
 le_antisymm (z.MM_width_le hs hx hx' hy hy' (AlmostEq.le h) (AlmostEq.le k) A)
   (z.MM_width_le hs hx' hx hy' hy (AlmostEq.le (AlmostEq.symm h)) (AlmostEq.le (AlmostEq.symm k)) A)
theorem MM_slot {s t x y A} (hs:z.Live s) (ht:t≤ s)
   (hx:z.Width x) (hy:z.Width y)
   (h:(eP z.G.v s.mu t.mu)) (c:z.CheapB A) :
   z.MM s x y A=z.MM t x y A:=by
 have lt:=hs.mono ht
 have i:(z.res s t).Injective:=by
   refine ((z.res_surj hs ht).bijective ?_).1
   have v:z.d≤ z.G:=by
     have w:z.d< Scale.of z.bar z.bar_below:=fun e=> z.gaps_d.2 (Scale.of_le.mp e)
     exact w.le.trans ((Scale.of_le.mpr z.gaps.2.2.2.1).trans (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le)
   rw [z.dim_X_mass hs,z.dim_X_mass lt,(Scale.res_eq_iff (hs.mu.2.mono v) (lt.mu.2.mono v)).mpr h]
 apply Zone.ext; intro a
 rw [z.mem_MM,z.mem_MM]
 apply exists_congr; intro u; apply exists_congr; intro v
 have g (u v:(z.X s).El ⊤):u=v↔z.res s t u=z.res s t v :=
   ⟨by rintro rfl; rfl,fun e=> i e⟩
 rw [g,← Hom.comp_apply,z.res_br hs ht c,Hom.comp_apply,
   ← Hom.comp_apply (z.res s t),z.res_ev hs ht hx,
   ← Hom.comp_apply (z.res s t),z.res_ev hs ht hy]
end Plates
end Square
end
end
-- Rebase.Mount
section
noncomputable section
namespace Square
open NSA Growth HX
variable {G:Scale} {kx:Sig G} {C:HX G kx}
open HX.Obj
variable {X Y Z W:C.Obj} {S:X.Sub} {T:Y.Sub}
variable {p:(HX.Hom S.obj Z)} {q:(HX.Hom T.obj W)}
def drip (p:(HX.Hom S.obj Z)) (U:X.Sub) :=
 p.image (S.inc.preimage U)
set_option maxHeartbeats 2000000 in
theorem legal_drip:Lg (@drip G kx C):=by
 unfold drip
 refine lF fun J X x=> pF fun K r Z z=> pF fun I s S t=>
   pF fun P u p a=> pF fun Q v U b=>?_
 have i:=(((x.rP r).rP s).rP u).rP v
 have j:=(t.rP u).rP v
 have k:=(Sub.legal_obj.map i).aP j
 exact (((Hom.legal_image.map k).aP (((z.rP s).rP u).rP v)).aP (a.rP v)).app
   ((((Hom.legal_preimage.map k).aP i).aP ((Sub.legal_inc.map i).aP j)).aP b)
theorem drip_mono (p:(HX.Hom S.obj Z)):Monotone (drip p) :=
 fun _ _ h=> p.image_mono (S.inc.preimage_mono h)
namespace Mounts
variable {f:(HX.Hom X Y)} {g:(HX.Hom Z W)}
theorem moves (h:Mounts f g p q):f.image S≤ T:=h.choose
theorem lift (h:Mounts f g p q) {s} (x:S.obj.El s) :
   ∃ y,T.inc y=f (S.inc x)∧q y=g (p x):=by
 refine ⟨_,Hom.inc_subMap f S T h.choose x,?_⟩
 simpa using Hom.congr h.choose_spec x
theorem of_lift (h:∀ x:S.obj.El ⊤,∃ y,T.inc y=f (S.inc x)∧q y=g (p x)) :
   Mounts f g p q:=by
 have h':f.image S≤ T:=by
   rw [Hom.image_le,← leAt_top]
   intro x hx
   obtain ⟨y,e,_⟩:=h (S.inObj x hx)
   rw [Sub.inc_inObj] at e
   rw [Hom.mem_preimage,← e]
   exact T.inc_mem _
 refine ⟨h',?_⟩
 apply Hom.ext; intro x
 obtain ⟨y,e,k⟩:=h x
 rw [Hom.comp_apply,Hom.comp_apply,← k]
 exact congrArg _ (T.inc_injective (by simp [e]))
theorem drip_le (h:Mounts f g p q) {U V} (e:f.image U≤ V) :
   g.image (drip p U)≤ drip q V:=by
 rw [Hom.image_le]
 intro _ x hx
 obtain ⟨x,hx1,rfl⟩:=Hom.mem_image.mp hx
 obtain ⟨y,a,b⟩:=h.lift x
 rw [Hom.mem_preimage,← b]
 apply q.mem_image_of_mem
 rw [Hom.mem_preimage,a]
 exact e (f.mem_image_of_mem (Hom.mem_preimage.mp hx1))
end Mounts
variable [C.Rolls]
structure Wrap (p:(HX.Hom S.obj Z)) (B:G.R):Prop where
 onto:p.Surjective
 swells:X.rollIm B≤ S
 ker:p.ker=S.obj.rollIm B
namespace Wrap
variable {B m k:G.R} (w:Wrap p B)
variable {U:X.Sub}
include w
theorem ker_slice (h:X.Free (2*B) k) (u:U.Free (2*B) m) :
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
theorem free_drip (h:X.Free (2*B) k) (u:U.Free (2*B) m) :
   (drip p U).Free B m:=by
 let D:=S.inc.preimage U
 have b:0≤ B:=by linarith [h.nonneg]
 have d {t} (t0:0≤ t) (tb:t≤ B):D.depth t=t*m:=by
   have i:X.rollKer t≤ S:=by
     rw [h.ker]
     exact le_trans (Sub.roll_anti _ (by linarith)) w.swells
   have g:(S.inc.image D).depth t=U.depth t:=by
     unfold D
     rw [Hom.image_preimage,Sub.inc_range,Sub.depth_ker,Sub.depth_ker]
     rw [inf_comm S U,inf_assoc,inf_eq_right.mpr i]
   rw [u.depth,max_eq_left t0,min_eq_left (by linarith),
     Sub.depth,← Hom.image_roll,S.inc_injective.dim_image,S.inc_injective.dim_image] at g
   exact g
 apply Sub.free_of_interval b
 intro t t0 tb
 have i:D.roll t⊓p.ker=D.roll B :=
   le_antisymm ((inf_le_inf_right _ (Sub.roll_le_self ..)).trans (w.ker_slice h u).le)
     (le_inf (Sub.roll_anti D tb) ((w.ker_slice h u).ge.trans inf_le_right))
 change ((p.image D).roll t).dim=_
 rw [Sub.dim_roll_image,Sub.leak,i]
 have:=d t0 tb; have:=d b le_rfl
 unfold Sub.depth at *
 linarith
end Wrap
theorem wrap_crop {B:G.R} (b:0≤ B) (X:C.Obj):Wrap (X.cropProj (B/2) B) B :=
 ⟨Sub.proj_surjective _,Sub.roll_anti _ (by linarith),Sub.proj_ker _⟩
end Square
end
end
-- Pas.Packet
section
noncomputable section
namespace Pas
open NSA Growth ScaleSeq NSA.Transfer NSA.Pin35
abbrev packetMax:=Q 10000003
abbrev packetLog:=hlog packetMax
open NSA.Transfer.Prog
private theorem packetTypeRep (j:ShelfModel.Stage) :
   Rep j (HFinset hPrimes) (fun _=> Finset Nat.Primes):=by
 have u:=models_push Unit (fun _=> Type) (fixed Type) empty hPrimes _ _
   models_empty (rep_std j Nat.Primes)
 exact rep_readType _ (fun a:Sigma (fun _:Unit=> Type)=> Finset a.2) _ _ u
def packet:HFinset hPrimes :=
 read _ (fun _=> Finset Nat.Primes)
   (fun p=> PNT.primesOC (Real.log (Real.sqrt p.2)) (Real.log p.2))
   (push _ (fun _=>ℝ) _ empty packetMax) _ (by
     obtain ⟨j,u,h⟩:=exists_rep_hy packetMax
     exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) (packetTypeRep j))
def InPacket (p:HPrime):Prop :=
 (hsqrt packetMax< p.num∧p.num≤ packetMax)∧
 packetLog/2≤ p.log∧p.log≤ packetLog
set_option maxHeartbeats 2500000 in
lemma mem_packet (p:HPrime) :
   p∈ packet↔hsqrt packetMax< p.num∧p.num≤ packetMax:=by
 have hp:=p.num_pos
 have hx:0< packetMax:=Q_pos _
 unfold packet
 revert hp hx; refine (ask (ad (ad start p) packetMax) _).use ?_; rintro ⟨⟨_,p⟩,x⟩ hp hx
 rw [PNT.mem_primesOC]
 unfold PNT.logp
 rw [Real.log_lt_log_iff (by positivity) hp,Real.log_le_log_iff hp hx]
set_option maxHeartbeats 2500000 in
lemma inPacket (p:HPrime) (h:p∈ packet):InPacket p:=by
 rw [mem_packet] at h
 refine ⟨h,?_⟩
 unfold packetLog
 have hx:0< packetMax:=Q_pos _
 revert h hx; refine (ask (ad (ad start p) packetMax) _).use ?_; rintro ⟨⟨_,p⟩,x⟩ h hx
 push_cast
 exact ⟨by rw [← Real.log_sqrt hx.le]; exact Real.log_le_log (by positivity) h.1.le,
   Real.log_le_log (lt_trans (by positivity) h.1) h.2⟩
structure Pool (S:HFinset hPrimes):Prop where
 subset:S⊆ packet
 misses:gP (Q 10000001) ((HFinset.card (packet \ S):(fixed ℝ))) (1)
set_option maxHeartbeats 2500000 in
lemma pool_packet:Pool packet:=by
 have h:(HFinset.card (packet \ packet):(fixed ℝ))=0:=by
   refine (ask (ad start packet) _).use ?_; rintro ⟨_,S⟩
   simp
 exact ⟨fun _=> id,by rw [h]; exact Grow.zero _⟩
namespace Pool
variable {S T:HFinset hPrimes}
lemma inPacket (h:Pool S) {p} (hp:p∈ S):InPacket p :=
 Pas.inPacket _ (h.subset hp)
set_option maxHeartbeats 2500000 in
lemma erase (h:Pool S) (k:gP (Q 10000001) ((HFinset.card T:(fixed ℝ))) (1)) :
   Pool (S \ T):=by
 refine ⟨fun _ hp=> h.subset (HFinset.mem_sdiff.mp hp).1,?_⟩
 have e:(HFinset.card (packet \ (S \ T)):(fixed ℝ))≤
     HFinset.card (packet \ S)+(HFinset.card T:(fixed ℝ)):=by
   refine (ask (ad (ad (ad start packet) S) T) _).use ?_; rintro ⟨⟨⟨_,P⟩,S⟩,T⟩
   norm_cast
   exact (Finset.card_le_card (by intro p; simp; tauto)).trans (Finset.card_union_le ..)
 have n:0≤(HFinset.card (packet \ (S \ T)):(fixed ℝ)):=by
   refine (ask (ad (ad (ad start packet) S) T) _).use ?_; rintro ⟨⟨⟨_,P⟩,S⟩,T⟩
   positivity
 exact Grow.trans (K36.rise n e) (Grow.add h.misses k)
set_option maxHeartbeats 2500000 in
lemma inter (h:Pool S) (k:Pool T):Pool (S∩T):=by
 have g:=h.subset
 have eq:S∩T=S \ (packet \ T):=by
   revert g; refine (ask (ad (ad (ad start packet) S) T) _).use ?_; rintro ⟨⟨⟨_,P⟩,S⟩,T⟩ g
   ext p; simp; have gh:=@g p; tauto
 rw [eq]
 exact h.erase k.misses
open NSA.Transfer.Prog
private abbrev packetInputs (S:HFinset hPrimes) (x:(fixed ℝ)) :=
 push _ (fun _=>ℝ) _ (push _ (fun _=> Finset Nat.Primes) _ empty S) x
private theorem packetInputsRep (S:HFinset hPrimes) (x:(fixed ℝ)) :
   ∃ j,∃ u,Models j (packetInputs S x) u:=by
 obtain ⟨j,X,hx⟩:=exists_rep_hy x
 obtain ⟨r,U,hu⟩:=(packetTypeRep j).exists_rep S
 exact ⟨_,_,models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ models_empty hu) (hx.reidx r)⟩
private def prefixMass (S:HFinset hPrimes) (x:(fixed ℝ)):(fixed ℝ) :=
 read _ (fun _=>ℝ) (fun a=>∑ p∈ a.1.2,
   if (p.val:ℝ)≤ a.2 then PNT.logp p/p.val else 0) (packetInputs S x) _ (by
     obtain ⟨j,u,h⟩:=packetInputsRep S x
     exact fits _ _ _ _ _ _ h (rep_std j ℝ))
set_option maxHeartbeats 2500000 in
private lemma prefix_nonneg (S:HFinset hPrimes) (x:(fixed ℝ)):0≤ prefixMass S x:=by
 refine (ask (ad (ad start S) x) _).use ?_; rintro ⟨⟨_,S⟩,x⟩
 refine Finset.sum_nonneg fun p _=>?_
 split
 · have:=PNT.logp_pos p; positivity
 · exact le_rfl
private def piece (S:HFinset hPrimes) (x y:(fixed ℝ)):HFinset hPrimes :=
 read _ (fun _=> Finset Nat.Primes)
   (fun a=> a.1.1.2.filter fun p=> a.1.2<(p.val:ℝ)∧(p.val:ℝ)≤ a.2)
   (push _ (fun _=>ℝ) _ (packetInputs S x) y) _ (by
     obtain ⟨j,u,h⟩:=packetInputsRep S x
     obtain ⟨r,Y,hy⟩:=(rep_std j ℝ).exists_rep y
     exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (h.reidx r) hy) (packetTypeRep _))
private def asSet (S:HFinset hPrimes):PNT.PrimeSet:=S
set_option maxHeartbeats 2500000 in
private lemma gain (S:HFinset hPrimes) (x y:(fixed ℝ)) (hy:0< y) (hxy:x≤ y) :
   PNT.logTotal (asSet (piece S x y))/y≤ prefixMass S y - prefixMass S x:=by
 revert hy hxy; refine (ask (ad (ad (ad start S) x) y) _).use ?_; rintro ⟨⟨⟨_,S⟩,x⟩,y⟩ hy hxy
 rw [div_eq_mul_inv,Finset.sum_mul,Finset.sum_filter,← Finset.sum_sub_distrib]
 refine Finset.sum_le_sum fun p _=>?_
 rw [← div_eq_mul_inv]
 have hp:0<(p.val:ℝ):=by exact_mod_cast p.prop.pos
 have k:=PNT.logp_pos p
 rcases le_or_gt (p.val:ℝ) x with h|h
 · simp [h,h.trans hxy,not_lt.mpr h]
 rcases le_or_gt (p.val:ℝ) y with l|l
 · simp [h,not_le.mpr h,l]
   gcongr
 · simp [not_le.mpr h,not_le.mpr l]
set_option maxHeartbeats 2500000 in
private lemma step (h:Pool S) (pnt:PNT.Effective)
   (x:(fixed ℝ)) (l:hsqrt packetMax≤ x) (r:x*2≤ packetMax) :
   prefixMass S x+1/3≤ prefixMass S (x*2):=by
 let y:=x*2
 let B:=packet \ S
 have gap (p:HPrime) (lp:x< p.num) (rp:p.num≤ y):p∈ packet :=
   (mem_packet p).mpr ⟨l.trans_lt lp,rp.trans r⟩
 have x0:=(trop_hsqrt packetMax).1.trans l
 have q:=(Z37.ss (Q_pos 10000003).le).symm.le.trans (pow_le_pow_left₀ (trop_hsqrt packetMax).1 l 2)
 have inf:mP 2 1 x:=fun u=>
   (Q_large 10000003).2 (Grow.trans (K36.rise (Q_pos _).le q) (K36.pow u 2))
 have xp:0< x:=lt_of_le_of_ne x0 (Ne.symm (Much.nonzero inf))
 have big:=K36.cap (K36.pow (K36.same 2) 7) inf xp
 have t:=pnt.logTotal_ge (N:=x) xp inf (x:=x) (by norm_num at big; linarith)
   (y:=y) (by unfold y; rw [mul_comm]; exact Z37.units (K36.same _) (Grow.refl _))
   (asSet (piece S x y)) (asSet B) (by
     have u:=K36.cap (K36.pow h.misses 4) (Q_gap (show 10000001<10000003 by decide)) (Q_pos _)
     have v:hsqrt x^4=x^2:=by rw [show 4=2*2 by decide,pow_mul,Z37.ss x0]
     have n:0≤(HFinset.card B:Hy ℝ):=by
       refine (ask (ad start B) _).use ?_; rintro ⟨_,D⟩
       positivity
     exact K36.rise n (le_of_pow_le_pow_left₀ (by decide:4≠0) (trop_hsqrt x).1
       ((u.le.trans q).trans_eq v.symm))) (by
     unfold B; revert gap; refine (ask (ad (ad (ad (ad start x) y) S) packet) _).use ?_; rintro ⟨⟨⟨⟨_,x⟩,y⟩,S⟩,P⟩ gap
     intro p l r n
     let:DecidableEq Nat.Primes:=fun a b=> Classical.propDecidable _
     rw [Finset.mem_sdiff] at n
     exact Finset.mem_filter.mpr ⟨not_not.mp (fun a=> n ⟨gap p l r,a⟩),l,r⟩)
 have b:1/3≤ PNT.logTotal (asSet (piece S x y))/y:=by
   rw [le_div_iff₀ (by unfold y; positivity)]
   apply le_trans _ t
   have k:3≤ hsqrt (hsqrt x):=by
     have s:=Z37.ss x0
     have w:=Z37.ss (trop_hsqrt x).1
     have u:9≤ hsqrt x:=by nlinarith [(trop_hsqrt x).1]
     nlinarith [(trop_hsqrt (hsqrt x)).1]
   have v:x/hsqrt (hsqrt x)≤ x/3:=div_le_div_of_nonneg_left x0 (by norm_num) k
   unfold y; linarith
 exact le_sub_iff_add_le'.mp (b.trans (gain S _ _ (by unfold y; positivity) (by unfold y; linarith)))
private lemma descent (N:ℝ) (hn:0< N) (F:ℝ→ℝ) (h:∀ x,0≤ F x)
   (k:∀ x,Real.sqrt N≤ x→ x*2≤ N→ F x+1/3≤ F (x*2)) :
   Real.log N/2≤3*F N+1:=by
 suffices ∀ n:ℕ,∀ x:ℝ,0< x→ x≤ N→ F x*3< n→
     Real.log x≤ Real.log N/2+(3*F x+1) by
   obtain ⟨n,e⟩:=exists_nat_gt (F N*3)
   linarith only [this n N hn le_rfl e]
 intro n
 induction n with
 | zero=> intro x _ _ t; norm_num at t; linarith [h x]
 | succ n ih=>
   intro x pos l t
   push_cast at t
   have a:=Real.log_div pos.ne' (by norm_num:(2:ℝ)≠0)
   have b:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
   rcases le_total (x/2) (Real.sqrt N) with g|g
   · have e:=Real.log_le_log (by positivity) g
     rw [Real.log_sqrt hn.le] at e; linarith [h x]
   have m:=k _ g (by linarith)
   rw [div_mul_cancel₀ _ (by norm_num)] at m
   linarith [ih (x/2) (by positivity) (by linarith) (by linarith)]
set_option maxHeartbeats 2500000 in
theorem log_mass (h:Pool S) (pnt:PNT.Effective) :
   packetLog/8≤ hsumOn S (fun p:HPrime=> p.log/p.num):=by
 have b:=h.step pnt
 have n:=prefix_nonneg S
 have hp:0< packetMax:=Q_pos _
 have g:packetLog/2≤3*prefixMass S packetMax+1:=by
   unfold packetLog
   revert b n hp; refine (ask (ad (ad start S) packetMax) _).use ?_; rintro ⟨⟨_,S⟩,N⟩ b n hp
   push_cast at *
   exact descent _ hp _ n b
 have high (p:HPrime) (hp:p∈ S):p.num≤ packetMax:=(h.inPacket hp).1.2
 have e:hsumOn S (fun p:HPrime=> p.log/p.num)=prefixMass S packetMax:=by
   let f:Arr hPrimes (fixed ℝ):=read Unit (fun _=> Nat.Primes→ℝ)
     (fun _ p=> PNT.logp p/p.val) empty _ (by
       exact fits _ _ _ _ _ _ (models_empty (j:=.first)) (rep_arr (rep_std _ Nat.Primes) (rep_std _ ℝ)))
   unfold hsumOn
   rw [heval_eq_eval _ f (by
     intro p _
     refine (ask (ad start p) _).use ?_; rintro ⟨_,p⟩
     rfl)]
   revert high; refine (ask (ad (ad start S) packetMax) _).use ?_; rintro ⟨⟨_,S⟩,N⟩ high
   rw [FMeasure.eval_count]
   exact Finset.sum_congr rfl fun p hp=>(ite_eq_left (high p hp)).symm
 have j:=K36.cap (K36.pow (K36.same 2) 3) (logQ_large 10000003).2.1 (logQ_large _).1
 change 2^3< packetLog at j
 linarith only [g,e,j]
end Pool
end Pas
end
end
-- VF.Spiral
section
noncomputable section
namespace VF
open NSA Growth NSA.Pin35
def SliceOK (p:HPrime) (a b:(fixed ℝ)):Prop :=
 0< a∧a≤ b∧b≤ a*p.num
def share (p:HPrime) (a b:(fixed ℝ)):=hlog (b/a)/p.log
namespace SliceOK
variable {p:HPrime} {a b c:(fixed ℝ)}
theorem pos (r:SliceOK p a b):0< b:=r.1.trans_le r.2.1
theorem left (r:SliceOK p a c) (e:a≤ b) (f:b≤ c):SliceOK p a b :=
 ⟨r.1,e,f.trans r.2.2⟩
theorem right (r:SliceOK p a c) (e:a≤ b) (f:b≤ c):SliceOK p b c :=
 ⟨r.1.trans_le e,f,r.2.2.trans (mul_le_mul_of_nonneg_right e p.num_pos.le)⟩
theorem shell (p:HPrime) (h:0< a):SliceOK p a (a*p.num):=by
 exact ⟨h,le_mul_of_one_le_right h.le (one_le_two.trans p.num_two_le),le_rfl⟩
theorem compl (r:SliceOK p a b):SliceOK p b (a*p.num) :=
 (shell p r.1).right r.2.1 r.2.2
theorem mul (r:SliceOK p a b) (h:0< c):SliceOK p (a*c) (b*c) :=
 ⟨mul_pos r.1 h,mul_le_mul_of_nonneg_right r.2.1 h.le,by
   rw [mul_right_comm a]; exact mul_le_mul_of_nonneg_right r.2.2 h.le⟩
set_option maxHeartbeats 2500000 in
theorem share_nonneg (r:SliceOK p a b):0≤ share p a b:=by
 have h:=(one_le_div r.1).mpr r.2.1
 refine div_nonneg ?_ p.log_pos.le
 revert h; refine (ask (ad (ad start a) b) _).use ?_; rintro ⟨⟨_,a⟩,b⟩ h
 exact Real.log_nonneg h
set_option maxHeartbeats 2500000 in
theorem add (r:SliceOK p a c) (h:0< b) :
   share p a b+share p b c=share p a c:=by
 have ha:=r.1
 have hc:=r.pos
 unfold share
 rw [← add_div]
 congr 1
 revert h ha hc; refine (ask (ad (ad (ad start a) b) c) _).use ?_; rintro ⟨⟨⟨_,a⟩,b⟩,c⟩ h ha hc
 rw [Real.log_div h.ne' ha.ne',Real.log_div hc.ne' h.ne',Real.log_div hc.ne' ha.ne']
 ring
theorem share_shell (p:HPrime) (h:0< a):share p a (a*p.num)=1:=by
 unfold share
 rw [mul_div_cancel_left₀ _ h.ne']
 exact div_self p.log_pos.ne'
theorem share_le (r:SliceOK p a b):share p a b≤1:=by
 rw [← share_shell p r.1,← (shell p r.1).add r.pos]
 exact le_add_of_nonneg_right r.compl.share_nonneg
end SliceOK
set_option maxHeartbeats 2500000 in
theorem slide (p:HPrime) {a b:(fixed ℝ)} (ha:0< a) (hb:0< b) :
   ∃ k:(fixed ℤ),0< p.num^k∧a*p.num^k≤ b∧b≤ a*p.num^k*p.num:=by
 have q:1< p.num:=one_lt_two.trans_le p.num_two_le
 revert ha hb q; refine (ask (ad (ad (ad start p) a) b) _).use ?_; rintro ⟨⟨⟨_,p⟩,a⟩,b⟩ ha hb q
 obtain ⟨k,l,u⟩:=exists_mem_Ico_zpow (div_pos hb ha) q
 refine ⟨k,by positivity,(le_div_iff₀' ha).mp l,?_⟩
 rw [zpow_add_one₀ (by positivity)] at u
 rw [mul_assoc]; exact (div_le_iff₀' ha).mp u.le
variable {G g:Scale}
set_option maxHeartbeats 2500000 in
lemma spiral {p:HPrime} (num:g.Mod p.num) (gg:g≤ G)
   {f:(fixed ℝ)→(fixed ℝ)→ G.R} (lf:Lg f) {slope:(fixed ℝ)} (m:G.Mod slope)
   (subadd:∀ a b c,SliceOK p a c→ a≤ b→ b≤ c→ f a c≤ f a b+f b c)
   (short:∀ a b,SliceOK p a b→ b≤2*a→
     (lP g.v ((f a b).val) (slope*share p a b)))
   {a b:(fixed ℝ)} (r:SliceOK p a b) :
   (lP g.v ((f a b).val) (slope*share p a b)):=by
 let s x y:=min 1 (max 0 (share p x y))
 have se {x y} (h:SliceOK p x y):s x y=share p x y:=by
   unfold s; rw [max_eq_right h.share_nonneg,min_eq_right h.share_le]
 have ms (x y):G.Mod (slope*s x y) :=
   m.mul (G.mod_one.of_between (le_min zero_le_one (le_max_left ..)) (min_le_left ..))
 let F x y:=f x y - G.res (slope*s x y)
 have e {x y} (h:SliceOK p x y) :
     (eP g.v ((F x y).val) ((f x y).val - slope*share p x y)):=by
   rw [← se h]
   unfold F
   exact AlmostEq.sub (AlmostEq.refl _) (AlmostEq.symm
     (show eP g.v _ _ from
       Scale.Tiny.mono (Scale.res_approx (ms x y)) gg))
 have rr {x y:(fixed ℝ)} (hx:1≤ x) (xy:x≤ y) (hy:y≤ b/a) :
     a≤ a*x∧a*x≤ a*y∧a*y≤ b :=
   ⟨le_mul_of_one_le_right r.1.le hx,mul_le_mul_of_nonneg_left xy r.1.le,
     (le_div_iff₀' r.1).mp hy⟩
 have hb:=(one_le_div r.1).mpr r.2.1
 have mb:g.Mod (b/a - 1):=by
   exact (num.of_between (zero_le_one.trans hb) ((div_le_iff₀' r.1).mpr r.2.2)).sub g.mod_one
 suffices (lP g.v ((F (a*1) (a*(b/a))).val) 0) by
   rw [mul_one,mul_div_cancel₀ _ r.1.ne'] at this
   exact B35.move (B35.seq (B35.right le_rfl (e r)) this) (by rw [sub_zero])
 refine telescope_chunk (f:=fun x y=> F (a*x) (a*y)) gg hb mb zero_lt_one (by rw [inv_one]; exact g.mod_one) ?_ ?_ ?_
 · intro x y hx xy hy
   obtain ⟨l,w,h⟩:=rr hx xy hy
   rw [mul_one]
   have r':=r.left (l.trans w) h
   have r₁:=r'.left l w
   have r₂:=r'.right l w
   have add:=congrArg (slope*·) (r'.add r₁.pos)
   rw [mul_add] at add
   refine B35.seq (B35.left le_rfl (e r')) (B35.seq ?_
     (B35.plus (B35.right le_rfl (e r₁)) (B35.right le_rfl (e r₂))))
   have m:=B35.weaken gg (Scale.R.le_iff.mp (subadd _ _ _ r' l w))
   apply B35.move m
   rw [Scale.R.val_add]
   linarith only [add]
 · intro x y hx xy hy step
   obtain ⟨l,w,h⟩:=rr hx xy hy
   have r':=(r.left (l.trans w) h).right l w
   have h₂:a*y≤2*(a*x):=by
     rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by linarith only [hx,step]) r.1.le
   exact B35.seq (B35.left le_rfl (e r')) (B35.move (short _ _ r' h₂) (by rw [sub_zero]))
 · change Lg (fun y=> f _ _ - G.res' _ (ms (a*1) (a*y)))
   refine lF fun I y u=>?_
   have v:=PV.mul (lA a).plot u
   have z:=PV.div (PV.log (PV.div v (lA (a*1)).plot)) (lA p.log).plot
   have t:=PV.lo (lA (1:Hy ℝ)).plot (PV.hi (lA (0:Hy ℝ)).plot z)
   exact (G.legal_sub.map ((lf.map (lA (a*1)).plot).aP v)).app
     ((G.legal_res'.map (PV.mul (lA slope).plot t)).aP (plot_proof _))
end VF
end
end
-- Rebase.Bind
section
noncomputable section
namespace Square
open NSA Growth HX
open ScaleSeq
theorem image_identity {G:Scale} {kx:Sig G} {C:HX G kx} {X:C.Obj} (U:X.Sub) :
   (Hom.id X).image U=U:=by
 apply Obj.Sub.ext; intro x; simp [Hom.mem_image]
namespace Sheets
variable {plain:Bool} (z:Sheets plain)
theorem restrict_mono {U V} (h:U≤ V) (x) :
   z.restrict U x≤ z.restrict V x:=by
 rw [← Obj.Sub.zone_le]
 exact sup_le_sup (inf_le_inf h le_rfl) le_rfl
theorem mass_mono {U V} (h:U≤ V):z.mass U≤ z.mass V :=
 Obj.Sub.dim_mono (z.restrict_mono h 1)
theorem mass_nonneg (U):0≤ z.mass U:=Obj.Sub.dim_nonneg _
theorem zone_restrict_of {U} (h:z.den≤ U) (x) :
   (z.restrict U x).zone=U⊓z.v x :=
 sup_eq_left.mpr (le_inf h (z.V x).le)
theorem zone_restrict (z:Sheets true) (U x) :
   (z.restrict U x).zone=U⊓z.v x :=
 z.zone_restrict_of bot_le x
end Sheets
open HX.Obj
namespace Plates
variable {plain:Bool} (z:Plates plain)
set_option maxHeartbeats 700000 in
theorem legal_onDouble:Lg (@onDouble plain z):=by
 refine lF fun _ _ p=> pF fun _ r _ x=> pF fun P u _ t=>?_
 have i:=(p.rP r).rP u
 have j:=x.rP u
 have a:=(z.toSheets.legal_V₂.map j).aP i
 have b:=(Sub.legal_zone.map (z.toSheets.legal_V.map j)).aP t
 exact (Obj.legal_hull.map a).aP (((z.toChassis.legal_red₂.map i).aP (lZ z.w P)).aP b)
theorem zone_onDouble {x} (p) (U:(z.V x).Sub) :
   (z.onDouble p U).zone=z.red₂ p U.zone:=by
 change _⊓z.red₂ p (z.v x)⊔z.den₂ p=_
 rw [inf_eq_left.mpr (z.Q.red_mono p U.hi),← z.red_den,
   sup_eq_left.mpr (z.Q.red_mono p U.lo)]
theorem onDouble_mono {x} (p) {U V:(z.V x).Sub} (h:U≤ V) :
   z.onDouble p U≤ z.onDouble p V:=by
 rw [← Sub.zone_le,z.zone_onDouble,z.zone_onDouble]
 exact z.Q.red_mono _ (Sub.zone_le.mpr h)
theorem free_onDouble {p x} (hp:z.Has p) (U:(z.V x).Sub) :
   (z.onDouble p U).Free (2*z.B) U.dim:=by
 rw [← Sub.free_obj]
 let D:(z.onDouble p U).zone.obj.Sub:=⟨z.den₂ p,bot_le,(z.onDouble p U).lo⟩
 have d:D.obj.Free (2*z.B) z.den.dim:=by
   change (z.den₂ p).obj.Free _ _
   rw [← z.red_den]
   exact z.free_red₂ hp _
 have u:(z.onDouble p U).zone.obj.Free (2*z.B) U.zone.dim:=by
   rw [z.zone_onDouble]
   exact z.free_red₂ hp _
 exact (Sub.free_obj.mp d).quo u
theorem onMiddle_mono {x} (p) {U V:(z.V x).Sub} (h:U≤ V) :
   z.onMiddle p U≤ z.onMiddle p V :=
 drip_mono (z.slice x p) (z.onDouble_mono p h)
theorem wrap_slice (x p):Wrap (z.slice x p) z.B:=wrap_crop z.B_pos.le _
theorem free_onMiddle {p x} (hp:z.Has p) (U:(z.V x).Sub) :
   (z.onMiddle p U).Free z.B U.dim :=
 (z.wrap_slice x p).free_drip (z.free_V₂_dim hp _) (z.free_onDouble hp _)
variable [SectionPage z]
theorem onDouble_vy {x y A} (h:z.Pass x y A) {p} (hp:z.Has p)
   {U V} (e:(z.vx x y A).image U≤ V) :
   (z.vy₂ p x y A).image (z.onDouble p U)≤ z.onDouble p V:=by
 obtain ⟨i,xi⟩:=z.vx_desc h
 obtain ⟨j,yj⟩:=z.vy₂_desc hp h
 rw [← Sub.zone_le,xi,i.zone_image] at e
 rw [← Sub.zone_le,yj,j.zone_image]
 refine sup_le ?_ (z.onDouble p V).lo
 rw [z.zone_onDouble,z.zone_onDouble]
 exact z.Q.red_carries _ _ _ _ (le_sup_left.trans e)
theorem mount_slice {p} (hp:z.Has p) {x y A} (h:z.Pass x y A) :
   Mounts (z.vy₂ p x y A) (z.vy p x y A) (z.slice x p) (z.slice y p) :=
 z.slice_vy hp h
end Plates
namespace Plates
variable (z:Plates true)
def bind₂ (U:z.C.Zone z.w) (p) (x):=z.onDouble p (z.restrict U x)
def bind (U:z.C.Zone z.w) (p) (x):=z.onMiddle p (z.restrict U x)
set_option maxHeartbeats 700000 in
theorem legal_bind₂:Lg z.bind₂:=by
 refine lF fun _ _ a=> pF fun _ r _ p=> pF fun P s _ x=>?_
 exact ((z.legal_onDouble.map (p.rP s)).aP x).app
   ((z.toSheets.legal_restrict.map ((a.rP r).rP s)).aP x)
set_option maxHeartbeats 700000 in
theorem legal_bind:Lg z.bind:=by
 refine lF fun _ _ a=> pF fun _ r _ p=> pF fun P s _ x=>?_
 exact ((z.legal_onMiddle.map (p.rP s)).aP x).app
   ((z.toSheets.legal_restrict.map ((a.rP r).rP s)).aP x)
theorem drip_bind₂ (U p x):drip (z.slice x p) (z.bind₂ U p x)=z.bind U p x:=rfl
theorem bind₂_mono {U V} (h:U≤ V) (p x) :
   z.bind₂ U p x≤ z.bind₂ V p x :=
 z.onDouble_mono p (z.restrict_mono h x)
theorem bind_mono {U V} (h:U≤ V) (p x) :
   z.bind U p x≤ z.bind V p x :=
 z.onMiddle_mono p (z.restrict_mono h x)
end Plates
namespace Sync
variable {z:Plates true} {U} (u:Sync z U)
include u
variable {p:HPrime} {x y:(fixed ℝ)}
theorem free_bind₂ (hp:z.Has p) (hx:z.Width x) :
   (z.bind₂ U p x).Free (2*z.B) (z.mass U*z.G.res x):=by
 rw [← u.dim_restrict hx]
 exact z.free_onDouble hp _
theorem free_bind (hp:z.Has p) (hx:z.Width x) :
   (z.bind U p x).Free z.B (z.mass U*z.G.res x):=by
 rw [← u.dim_restrict hx]
 exact z.free_onMiddle hp _
variable [Rooted z]
theorem vx {A} (h:z.Pass x y A) :
   (z.vx x y A).image (z.restrict U x)≤ z.restrict U y:=by
 rw [Hom.image_le]
 intro _ a ha
 obtain ⟨b,hb,_,rfl⟩:=Obj.mem_hull.mp ha
 rw [Hom.mem_preimage,z.vx_view h]
 exact Obj.mem_hull.mpr ⟨_,u.track A (Zone.act_mem_image _ hb),_,rfl⟩
theorem vy₂ (hp:z.Has p) {A} (h:z.Pass x y A) :
   (z.vy₂ p x y A).image (z.bind₂ U p x)≤ z.bind₂ U p y :=
 z.onDouble_vy h hp (u.vx h)
theorem vy (hp:z.Has p) {A} (h:z.Pass x y A) :
   (z.vy p x y A).image (z.bind U p x)≤ z.bind U p y :=
 (z.mount_slice hp h).drip_le (u.vy₂ hp h)
theorem ev_eq {s} (hs:z.Live s) (hx:z.Width x) (h:(lP z.sharp.v s.mu x)) :
   (z.ev s x).image (z.restrict U x)=z.restrict U s.mu:=by
 apply le_antisymm (u.ev hs hx)
 have i:=(z.ev s x).image_mono (u.vx (hs.mu.pass hx h))
 rwa [← Hom.image_comp,z.ev_large hs hx h,image_identity] at i
end Sync
end Square
end
end
-- Rebase.Half
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y Z W:C.Obj}
theorem dim_image_leak (f:(HX.Hom X Y)) (U:X.Sub):(f.image U).dim=U.leak f.ker:=by
 rw [Sub.leak,eq_sub_iff_add_eq',f.dim_inf_ker_add_image]
variable [C.Rolls]
variable {S:X.Sub} {T:Y.Sub} {p:(HX.Hom S.obj Z)} {q:(HX.Hom T.obj W)}
variable {f:(HX.Hom X Y)} {g:(HX.Hom Z W)} {B:G.R}
theorem Mounts.dim_drip (h:Mounts f g p q) (w:Wrap q B) (U:X.Sub) :
   (g.image (drip p U)).dim=(f.image (S⊓U)).leak (T.roll B):=by
 have e:T.inc.comp (f.subMap S T h.moves)=f.comp S.inc:=by apply Hom.ext; intro x; simp
 rw [drip,← Hom.image_comp,← h.choose_spec,Hom.image_comp,dim_image_leak,
   w.ker,← T.inc_injective.leak_image,← Hom.image_comp,e,Hom.image_comp,
   Hom.image_preimage,Sub.inc_range,Hom.image_rollIm,Sub.inc_range]
theorem dim_crop {A m n k}
   (h:Mounts f g p q) (w:Wrap q B)
   (hx:X.Free (2*B) k) (hy:Y.Free (2*B) n)
   (a₀:0≤ A) (ab:A≤ B)
   (s:S=X.rollIm A) (t:T=Y.rollIm A)
   {U:X.Sub} (u:U.Free (2*B) m) :
   (g.image (drip p U)).dim=((f.image U).roll B).dim:=by
 have d:T.roll B=Y.rollKer (B-A):=by
   rw [hy.ker,show 2*B-(B-A)=A+B by ring,t]
   exact Sub.roll_roll _ a₀ (a₀.trans ab)
 rw [h.dim_drip w,d,s,inf_comm,u.inf_rollIm hx,Hom.image_roll,Sub.leak,
   ← Sub.dim_roll,Sub.roll_roll _ a₀ (sub_nonneg.mpr ab),add_sub_cancel]
end Square
end
end
-- Rebase.Mesh
section
noncomputable section
namespace Square
open NSA Growth HX
open ScaleSeq NSA.Pin35 NSA.Lift
namespace Quote
def mk (s:Slot) (x y:(fixed ℝ)):Quote:=NSA.Lift.map₂ (fun v y=> QuoteData.mk v.1 v.2 y) (NSA.Lift.map₂ Prod.mk s x) y
set_option maxHeartbeats 1100000 in
@[simp] theorem s_mk (s:Slot) (x y:(fixed ℝ)):(mk s x y).s=s:=by
 refine (ask (ad (ad (ad start s) x) y) _).use ?_; rintro ⟨⟨⟨_,s⟩,x⟩,y⟩; rfl
set_option maxHeartbeats 1100000 in
@[simp] theorem x_mk (s:Slot) (x y:(fixed ℝ)):(mk s x y).x=x:=by
 refine (ask (ad (ad (ad start s) x) y) _).use ?_; rintro ⟨⟨⟨_,s⟩,x⟩,y⟩; rfl
set_option maxHeartbeats 1100000 in
@[simp] theorem y_mk (s:Slot) (x y:(fixed ℝ)):(mk s x y).y=y:=by
 refine (ask (ad (ad (ad start s) x) y) _).use ?_; rintro ⟨⟨⟨_,s⟩,x⟩,y⟩; rfl
end Quote
namespace Params
variable (z:Params)
set_option maxHeartbeats 1100000 in
theorem client_exists:∃ c,z.Client c:=by
 let s:Slot:=std default
 have k:s.b=2∧s.a=1∧s.t=1∧s.ell=hlog 2:=by
   refine (ask start _).use ?_; intro i
   refine ⟨rfl,rfl,rfl,?_⟩
   exact show Real.log (2/1)=Real.log 2 by rw [div_one]
 refine ⟨Quote.mk s z.floorWide z.floorWide,?_⟩
 rw [Client,Quote.s_mk,Quote.x_mk,Quote.y_mk]
 have a:2≤ z.slotCap:=(z.u.mid (z.u.mid z.basic)).two_le
 have b:2≤ quoteMesh:=(K36.cap (Grow.weaken B35.twice)
   (Slack_growth 590000000).2.1 (Slack_positive _)).le
 have f:z.floorWide≤ z.ledge:=(Scale.v_strictMono (show z.u.mid z.basic< z.basic from
   z.ledge_gaps.2.1)).le.trans (Scale.v_strictMono (show z.basic< z.basic.mid (z.basic.mid z.bigger) from
   z.ledge_gaps.2.2.1)).le
 refine ⟨⟨k.1.le.trans a,?_,k.2.2.1.le.trans (one_le_two.trans a)⟩,?_,le_rfl,f,le_rfl,f⟩
 · rw [k.2.1,inv_one]; exact one_le_two.trans a
 · change quoteMesh⁻¹≤ s.t*s.ell
   rw [k.2.2.1,k.2.2.2,one_mul,← one_div]
   exact (one_div_le_one_div_of_le zero_lt_two b).trans hlog_two.1
abbrev Raster:=HFin ((SlackN 590000000)^2+1)
open NSA.Transfer NSA.Transfer.Prog
set_option maxHeartbeats 1100000 in
private def pixel (x:(fixed ℝ)):Raster :=
 read _ (fun p=> Fin (p.1.2^2+1))
   (fun p=>⟨_,Nat.mod_lt ⌊p.2*(p.1.2:ℝ)⌋₊ (Nat.succ_pos (p.1.2^2))⟩)
   (push _ (fun _=>ℝ) _ (push _ (fun _=>ℕ) _ empty (SlackN 590000000)) x) Raster (by
     obtain ⟨j,N,X,hn,hx⟩:=pair_rep_hy (SlackN 590000000) x
     refine NSA.Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
       (models_push _ _ _ _ _ _ _ models_empty hn) hx) ?_
     unfold Raster HFin
     exact rep_hfin (pa (pnp 2 hn) (po j)))
private theorem prox_std {n:ℕ} (p:0<(n:ℝ)) {x y:ℝ}
   (hx:0≤ x∧x≤ n) (hy:0≤ y∧y≤ n)
   (h:⌊x*n⌋₊ % (n^2+1)=⌊y*n⌋₊ % (n^2+1)) :
   |x-y|≤(n:ℝ)⁻¹:=by
 have g (a:ℝ) (e:0≤ a∧a≤ n) :
     (⌊a*n⌋₊:ℝ)≤ a*n∧⌊a*n⌋₊ < n^2+1:=by
   have h:=Nat.floor_le (mul_nonneg e.1 p.le)
   refine ⟨h,Nat.lt_succ_iff.mpr ?_⟩
   have k:=h.trans (mul_le_mul_of_nonneg_right e.2 p.le)
   rw [← sq] at k
   exact_mod_cast k
 obtain ⟨x₀,x₁⟩:=g _ hx
 obtain ⟨y₀,y₁⟩:=g _ hy
 rw [Nat.mod_eq_of_lt x₁,Nat.mod_eq_of_lt y₁] at h
 have x₂:=Nat.lt_floor_add_one (x*n)
 rw [h] at x₀ x₂
 rw [← one_div,le_div_iff₀ p,← abs_of_pos p,← abs_mul,abs_le]
 constructor <;> linarith [Nat.lt_floor_add_one (y*n)]
set_option maxHeartbeats 1100000 in
private theorem prox {x y:(fixed ℝ)}
   (hx:0≤ x∧x≤ quoteMesh) (hy:0≤ y∧y≤ quoteMesh)
   (h:pixel x=pixel y) :
   |x-y|≤ quoteMesh⁻¹:=by
 have p:0< quoteMesh:=Slack_positive _
 unfold quoteMesh Slack at p hx hy ⊢
 revert hx hy h p; refine (ask (ad (ad (ad start (SlackN 590000000)) x) y) _).use ?_; rintro ⟨⟨⟨_,n⟩,x⟩,y⟩ hx hy h p
 exact prox_std p hx hy (congrArg Fin.val h)
private abbrev Roster :=
 (NSA.ProdObj (fixed Bool) (((NSA.ProdObj Raster (((NSA.ProdObj Raster (((NSA.ProdObj Raster (((NSA.ProdObj Raster Raster)))))))))))))
open Classical in
private def seatOf (c:Quote):Roster :=
 ipair (if z.Dyad c.s then std true else std false) <|
 ipair (pixel c.s.a) <| ipair (pixel c.s.b) <| ipair (pixel c.s.t) <|
 ipair (pixel c.x) (pixel c.y)
set_option maxHeartbeats 1100000 in
private theorem roster_size :
   (hcard Roster:(fixed ℝ))≤ Slack 580000000:=by
 have s:(hcard Roster:(fixed ℝ))=2*(quoteMesh^2+1)^5:=by
   unfold quoteMesh Slack
   refine (ask (ad start (SlackN 590000000)) _).use ?_; rintro ⟨_,n⟩
   simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
   push_cast
   ring
 rw [s]
 let g:=SlackS 590000000
 have t:g.Mod 2:=Grow.weaken B35.twice
 have m:g.Mod quoteMesh:=(SlackS_cmp _).2
 exact (K36.cap (Grow.change (t.mul (((m.pow 2).add g.mod_one).pow 5)) (SlackS_cmp 590000000).1)
   (Slack_gap (show 580000000<590000000 by decide))
   (Slack_positive _)).le
private theorem roster_choice {J Q:Type} (C:Q→ Prop) (r:Q→ J)
   (h:∃ q,C q) :
   ∃ d:J→ Q,(∀ j,C (d j))∧∀ c j,C c→ r c=j→ r (d j)=j:=by
 classical
 have e (j:J):∃ x:Q,C x∧((∃ y,C y∧r y=j)→ r x=j):=by
   grind
 choose d s e using e
 exact ⟨d,s,fun x _ hx h=> e _ ⟨x,hx,h⟩⟩
private theorem splitPair {I J:NSA.Obj} (a b a' b') :
   ipair (A:=I) (B:=J) a b=ipair a' b'↔a=a'∧b=b':=by
 constructor
 · intro e
   exact ⟨by simpa only [ifst_ipair] using congrArg ifst e,by simpa only [isnd_ipair] using congrArg isnd e⟩
 · rintro ⟨rfl,rfl⟩; rfl
set_option maxHeartbeats 480000 in
private theorem pickR {I J:NSA.Obj.{0}} (C:IPred I) (r:Arr I J) (n:∃ q,q∈ C) :
   ∃ d:Arr J I,(∀ j,d j∈ C)∧∀ c j,c∈ C→ r c=j→ r (d j)=j:=by
 revert n; refine (ask (ad (ad (ad (ad start I) J) C) r) _).use ?_; rintro ⟨⟨⟨⟨_,I⟩,J⟩,C⟩,r⟩ n
 exact roster_choice C r n
set_option maxHeartbeats 490000 in
private theorem clientCode:∃ P:IPred Quotes, ∀ c,c∈ P↔z.Client c:=by
 refine (ask (ad (ad (ad (ad start z.slotCap) z.floorWide) z.ledge) quoteMesh) _).use ?_; rintro ⟨⟨⟨⟨_,s⟩,x⟩,y⟩,m⟩
 exact ⟨fun c:QuoteData=>(c.s.b≤ s∧c.s.a⁻¹≤ s∧c.s.t≤ s)∧
   m⁻¹≤ c.s.t*c.s.toBand.ell∧x≤ c.x∧c.x≤ y∧x≤ c.y∧c.y≤ y,fun _=> Iff.rfl⟩
set_option maxHeartbeats 490000 in
private theorem paired {J K:NSA.Obj.{0}} {f:Quote→ J} {g:Quote→ K}
   (h:IsInternal f) (k:IsInternal g):IsInternal (fun c=> ipair (f c) (g c)):=by
 obtain ⟨r,rfl⟩:=h
 obtain ⟨s,rfl⟩:=k
 suffices ∃ u:Arr Quotes (ProdObj J K), ∀ c, u c=ipair (r c) (s c) from
   ⟨_,(funext this.choose_spec).symm⟩
 refine (ask (ad (ad (ad (ad start J) K) r) s) _).use ?_; rintro ⟨⟨⟨⟨_,J⟩,K⟩,r⟩,s⟩
 exact ⟨fun c=>(r c,s c),fun _=> rfl⟩
private theorem pixelCode (f:QuoteData→ℝ):IsInternal (fun c:Quote=> pixel (Lift.map f c)):=by
 suffices ∃ u:Arr Quotes Raster, ∀ c, u c=pixel (Lift.map f c) from ⟨_,(funext this.choose_spec).symm⟩
 refine (ask (ad start (SlackN 590000000)) _).use ?_; rintro ⟨_,n⟩
 exact ⟨fun c=>⟨_,Nat.mod_lt ⌊f c*(n:ℝ)⌋₊ (Nat.succ_pos (n^2))⟩,fun _=> rfl⟩
private theorem seatCode:∃ r:Arr Quotes Roster, ∀ c,r c=z.seatOf c:=by
 classical
 have w:IsInternal (fun c:Quote=> if z.Dyad c.s then std true else std false):=by
   have v:∃ u:Arr Quotes (fixed Bool), ∀ c:Quote,
       (z.Dyad c.s→ u c=std true)∧(¬ z.Dyad c.s→ u c=std false):=by
     refine (ask (ad start z.n) _).use ?_; rintro ⟨_,n⟩
     refine ⟨fun c=> if ∃ k:ℕ,c.s.m n=2^k then true else false,fun c=>?_⟩
     exact ⟨fun p=> if_pos p,fun p=> if_neg p⟩
   obtain ⟨u,h⟩:=v
   exact ⟨u,funext fun c=> by split <;> [exact ((h c).1 ‹_›).symm; exact ((h c).2 ‹_›).symm]⟩
 have i:IsInternal z.seatOf:=by
   unfold seatOf
   apply paired w
   have a (c:Quote):c.s.a=Lift.map (fun c:QuoteData=> c.s.a) c:=by
     refine (ask (ad start c) _).use ?_; rintro ⟨_,c⟩; rfl
   have b (c:Quote):c.s.b=Lift.map (fun c:QuoteData=> c.s.b) c:=by
     refine (ask (ad start c) _).use ?_; rintro ⟨_,c⟩; rfl
   have t (c:Quote):c.s.t=Lift.map (fun c:QuoteData=> c.s.t) c:=by
     refine (ask (ad start c) _).use ?_; rintro ⟨_,c⟩; rfl
   simp only [a,b,t]
   exact paired (pixelCode _) (paired (pixelCode _) (paired (pixelCode _)
     (paired (pixelCode QuoteData.x) (pixelCode QuoteData.y))))
 obtain ⟨r,h⟩:=i
 exact ⟨r,fun c=> congrFun h.symm c⟩
private theorem pickQ (n:∃ q,z.Client q) :
   ∃ d:(NSA.Arr Roster Quotes),(∀ j,z.Client (d j))∧
      ∀ c j,z.Client c→ z.seatOf c=j→ z.seatOf (d j)=j:=by
 obtain ⟨r,e⟩:=z.seatCode
 obtain ⟨P,hP⟩:=z.clientCode
 obtain ⟨d,g,h⟩:=pickR P r ⟨_,(hP _).mpr n.choose_spec⟩
 refine ⟨d,fun j=>(hP _).mp (g j),fun c j p=>?_⟩
 rw [← e,← e]
 exact h c j ((hP _).mpr p)
variable {z} (m:MeshParameters z)
include m
set_option maxHeartbeats 1100000 in
private theorem cube {c} (h:z.Client c) :
   (0≤ c.s.a∧c.s.a≤ quoteMesh)∧
   (0≤ c.s.b∧c.s.b≤ quoteMesh)∧
   (0≤ c.s.t∧c.s.t≤ quoteMesh)∧
   (0≤ c.x∧c.x≤ quoteMesh)∧
   (0≤ c.y∧c.y≤ quoteMesh):=by
 have v:=B35.gap z.gaps_bigger.2 m.low_bar
 have j:z.basic.mid (z.basic.mid z.bigger)< z.basic.mid z.bigger:=z.ledge_gaps.2.2.2
 have k:z.basic.mid z.bigger< z.bigger:=z.loft_gaps.2.2
 have g:(SlackS 600000000).Mod z.ledge:=Scale.le_def.mp ((j.trans k).le.trans v)
 have w:z.ledge≤ quoteMesh:=(K36.cap (Grow.change g (SlackS_cmp _).1)
   (Slack_gap (show 590000000<600000000 by decide)) (Slack_positive _)).le
 have a:z.slotCap≤ quoteMesh:=(Scale.v_strictMono (show z.u.mid (z.u.mid z.basic)< z.u.mid z.basic from
   z.gaps_slotCap.2.2)).le.trans ((Scale.v_strictMono (show z.u.mid z.basic< z.basic from
   z.ledge_gaps.2.1)).le.trans ((Scale.v_strictMono (show z.basic< z.basic.mid (z.basic.mid z.bigger) from
   z.ledge_gaps.2.2.1)).le.trans w))
 have b:=h.1.1.trans a
 have p:=zero_le_one.trans z.gaps_floorWide.1.le
 exact ⟨⟨c.s.a_pos.le,c.s.lt.le.trans b⟩,⟨c.s.b_pos.le,b⟩,⟨c.s.t_pos.le,h.1.2.2.trans a⟩,
   ⟨p.trans h.2.2.1,h.2.2.2.1.trans w⟩,⟨p.trans h.2.2.2.2.1,h.2.2.2.2.2.trans w⟩⟩
set_option maxHeartbeats 850000 in
theorem net_exists:∃ q,z.Net q:=by
 have e:∃ d:(NSA.Arr Roster Quotes),(∀ j,z.Client (d j))∧
     ∀ c j,z.Client c→ z.seatOf c=j→ z.seatOf (d j)=j:=by
   have n:=z.client_exists
   exact z.pickQ n
 have:HFinite Roster:=by
   refine (ask (ad start (SlackN 590000000)) _).use ?_; rintro ⟨_,r⟩; infer_instance
 have:Nonempty Roster:=⟨z.seatOf z.client_exists.choose⟩
 obtain ⟨d,g,s⟩:=e
 refine ⟨{J:=Roster,ask:=d,small:=roster_size},g,fun c hc=>⟨z.seatOf c,?_⟩⟩
 let t:Quote:=d (z.seatOf c)
 have h:z.seatOf t=z.seatOf c:=s c _ hc rfl
 simp only [seatOf,splitPair] at h
 obtain ⟨h,h₁,h₂,h₃,h₄,h₅⟩:=h
 obtain ⟨x₁,x₂,x₃,x₄,x₅⟩:=cube m (c:=t) (g _)
 obtain ⟨y₁,y₂,y₃,y₄,y₅⟩:=cube m hc
 refine ⟨prox x₁ y₁ h₁,prox x₂ y₂ h₂,prox x₃ y₃ h₃,prox x₄ y₄ h₄,
   prox x₅ y₅ h₅,fun e=>?_⟩
 change z.Dyad t.s
 by_contra k
 rw [ite_eq_left e,ite_eq_right k] at h
 exact Bool.false_ne_true (std_inj.mp h)
private theorem meshBound {x:Hy ℝ} (h:(SlackS 590000000).Mod x):x≤ Slack 580000000 :=
 (K36.cap (Grow.change h (SlackS_cmp _).1) (Slack_gap (show 580000000<590000000 by decide))
   (Slack_positive _)).le
set_option maxHeartbeats 570000 in
private theorem meshCost {c} (h:z.Client c) :
   (0≤ c.floor∧c.floor≤ Slack 580000000)∧
     (Slack 580000000)⁻¹≤ z.target c∧z.target c≤ Slack 580000000:=by
 let g:=SlackS 590000000
 have M:g.Mod quoteMesh:=(SlackS_cmp _).2
 obtain ⟨_,b,t,_,y⟩:=cube m h
 have d:z.slotCap≤ quoteMesh :=
   (Scale.v_strictMono (show z.u.mid (z.u.mid z.basic)< z.u.mid z.basic from z.gaps_slotCap.2.2)).le.trans
     (h.2.2.2.2.1.trans y.2)
 have w:=M.of_between (inv_pos.mpr c.s.a_pos).le (h.1.2.1.trans d)
 have mt:=M.of_between t.1 t.2
 have mb:=M.of_between b.1 b.2
 have mr:g.Mod c.s.mu:=mt.mul (g.mod_one.of_between c.s.ell_pos.le c.s.ell_lt.le)
 have mn:g.Mod c.s.nu:=(mr.mul w).of_between c.s.nu_pos.le
   (by rw [← div_eq_mul_inv]; exact c.s.nu_bounds.2)
 have zy:=M.of_between y.1 y.2
 refine ⟨⟨mul_nonneg (sub_nonneg.mpr (h.1.lt.le.trans h.2.2.2.2.1)) c.s.nu_pos.le,
   meshBound m ((zy.sub mr).mul mn)⟩,?_,?_⟩
 · have mi:g.Mod c.s.mu⁻¹:=M.of_between (inv_pos.mpr c.s.mu_pos).le
     ((inv_le_comm₀ c.s.mu_pos (Slack_positive _)).mpr h.2.1)
   have ti:=mi.of_between (inv_pos.mpr c.s.t_pos).le
     ((inv_le_inv₀ c.s.t_pos c.s.mu_pos).mpr (mul_le_of_le_one_right c.s.t_pos.le c.s.ell_lt.le))
   have ni:g.Mod c.s.nu⁻¹:=(mb.mul mi).of_between (inv_pos.mpr c.s.nu_pos).le (by
     rw [← div_eq_mul_inv,← inv_div]
     exact (inv_le_inv₀ c.s.nu_pos (div_pos c.s.mu_pos c.s.b_pos)).mpr c.s.nu_bounds.1)
   have u:g.Mod c.s.self⁻¹:=((B35.twoMod g).mul (ti.mul ni)).of_between (inv_pos.mpr c.s.self_pos).le (by
     have a:=(inv_le_inv₀ c.s.self_pos (half_pos (mul_pos c.s.t_pos c.s.nu_pos))).mpr c.s.self_bounds.1
     simpa only [inv_inv,inv_div,div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc] using a)
   exact ((inv_le_comm₀ (Slack_positive _) c.s.self_pos).mpr (meshBound m u)).trans
     (le_mul_of_one_le_left c.s.self_pos.le (by linarith [m.large]:1≤ z.K0/100))
 · have k:g.Mod z.K0:=Grow.weaken z.bound_K0.2
   have r:=k.of_between (div_nonneg (zero_le_one.trans z.bound_K0.1) (by norm_num:(0:Hy ℝ)≤100))
     (div_le_self (zero_le_one.trans z.bound_K0.1) (by norm_num))
   exact meshBound m (r.mul ((mt.mul ((mt.mul (B35.twoMod g)).mul w)).of_between c.s.self_pos.le
     (by rw [← div_eq_mul_inv]; exact c.s.self_bounds.2)))
end Params
theorem slot_waste (s:Slot):s.mu*s.nu≤2*s.self:=by
 have h:s.mu*s.nu≤ s.t*s.nu :=
   mul_le_mul_of_nonneg_right (mul_le_of_le_one_right s.t_pos.le s.ell_lt.le) s.nu_pos.le
 linarith only [h,s.self_bounds.1]
theorem MeshParameters.law {z} (m:MeshParameters z):MeshLaw z where
 exists_net:=Params.net_exists m
 floor h:=(Params.meshCost m h).1
 slack {c} _:=by
   unfold Params.cashBound Quote.floor Params.target
   linarith only [c.s.self_pos,slot_waste c.s,mul_le_mul_of_nonneg_right m.large c.s.self_pos.le]
 target h:=(Params.meshCost m h).2
 width r h:=h.wide r
 cheap r h a:=a.cheap h (h.wide r).2
end Square
end
end
-- Rebase.Peer
section
noncomputable section
namespace Square
open NSA Growth HX NSA.Pin35
private theorem peerNT {g:Scale} {x y:Hy ℝ}
   (e:eP g.v x y) (p:0< x) (i:g.Mod x⁻¹) :
   ¬g.Tiny y:=by
 intro n
 have k:=(Scale.Tiny.add (x:=x-y) e n).mul_mod i
 rw [sub_add_cancel,mul_inv_cancel₀ p.ne'] at k
 exact k (Grow.refl _)
set_option maxHeartbeats 430000 in
theorem log_close {g:Scale} {x y:(fixed ℝ)} (xp:0< x) (yp:0< y)
   (i:g.Mod x⁻¹) (e:(eP g.v x y)) :
   (eP g.v (hlog x) (hlog y)):=by
 have h {u v:(fixed ℝ)} (a:0< u) (b:0< v):hlog u - hlog v≤(u-v)*v⁻¹:=by
   revert a b; refine (ask (ad (ad start u) v) _).use ?_; rintro ⟨⟨_,u⟩,v⟩ a b
   rw [← Real.log_div a.ne' b.ne',sub_mul,mul_inv_cancel₀ b.ne',← div_eq_mul_inv]
   exact Real.log_le_sub_one_of_pos (div_pos a b)
 have j:=Scale.mod_inv_of_nontiny (peerNT e xp i)
 exact AlmostLE.antisymm (B35.bound (Scale.Tiny.mul_mod e j) (h xp yp))
   (B35.bound (Scale.Tiny.mul_mod (AlmostEq.symm e) i) (h yp xp))
set_option maxHeartbeats 430000 in
theorem inv_close {g:Scale} {x y:(fixed ℝ)} (e:(eP g.v x y)) (xp:0< x) (i:g.Mod x⁻¹) :
   (eP g.v (x⁻¹) (y⁻¹)):=by
 have k:=peerNT e xp i
 have yp:y≠0:=fun v=> k (v.symm ▸ g.tiny_zero)
 have t:g.Tiny (y-x):=AlmostEq.symm e
 change g.Tiny (x⁻¹-y⁻¹)
 rw [show x⁻¹-y⁻¹=(y-x)*(x⁻¹*y⁻¹) by field_simp [xp.ne',yp]]
 exact t.mul_mod (i.mul (Scale.mod_inv_of_nontiny k))
namespace Params
variable {z:Params} {s t:Slot}
structure Peer (z:Params) (s t:Slot):Prop where
 left:z.Live s
 right:z.Live t
 pos:(gP z.G.v 1 s.mu)
 near_a:(eP z.G.v s.a t.a)
 near_b:(eP z.G.v s.b t.b)
 near_t:(eP z.G.v s.t t.t)
namespace Peer
variable (h:z.Peer s t)
include h
private theorem good:s.Good z.G:=by
 have d:=(B35.gap z.gaps_d.2 z.gaps.2.2.2.1).trans (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
 have k:=Slot.later35 h.left.mod d
 have m:z.G.Mod s.mu⁻¹:=Grow.inv_bounded h.pos
 refine ⟨k,m.of_between (inv_pos.mpr s.t_pos).le (inv_anti₀ s.mu_pos
   (mul_le_of_le_one_right s.t_pos.le s.ell_lt.le)),?_⟩
 have a:=k.2.2.mul m
 rwa [Slot.mu,mul_inv,← mul_assoc,mul_inv_cancel₀ s.t_pos.ne',one_mul] at a
set_option maxHeartbeats 430000 in
theorem ell:(eP z.G.v s.ell t.ell):=by
 have w:=h.good.1
 have e (s:Slot):s.ell=hlog (s.b/s.a):=by refine (ask (ad start s) _).use ?_; rintro ⟨_,s⟩; rfl
 rw [e s,e t]
 rw [div_eq_mul_inv,div_eq_mul_inv]
 refine log_close (mul_pos s.b_pos (inv_pos.mpr s.a_pos)) (mul_pos t.b_pos (inv_pos.mpr t.a_pos)) ?_
   (AlmostEq.mul h.near_b (inv_close h.near_a s.a_pos w.2.1) (Slot.mb36 w) w.2.1)
 rw [mul_inv,inv_inv]
 exact (Slot.mi36 w s.lt.le).mul w.1
theorem mu:(eP z.G.v s.mu t.mu):=by
 exact AlmostEq.mul h.near_t h.ell h.good.1.2.2
   (z.G.mod_one.of_between s.ell_pos.le s.ell_lt.le)
theorem nu:(eP z.G.v s.nu t.nu):=by
 have w:=h.good.1
 unfold Slot.nu
 have i:=inv_close h.near_a s.a_pos w.2.1
 have j:=inv_close h.near_b s.b_pos (Slot.mi36 w s.lt.le)
 exact AlmostEq.mul h.near_t (AlmostEq.sub i j) w.2.2 (w.2.1.sub (Slot.mi36 w s.lt.le))
set_option maxHeartbeats 430000 in
theorem self:(eP z.G.v s.self t.self):=by
 have e:=h.ell
 have n:=h.nu
 have w:=h.good
 have l:(eP z.G.v (hlog (2/s.ell)) (hlog (2/t.ell))):=by
   rw [div_eq_mul_inv,div_eq_mul_inv]
   refine log_close (mul_pos zero_lt_two (inv_pos.mpr s.ell_pos))
     (mul_pos zero_lt_two (inv_pos.mpr t.ell_pos)) ?_
     (AlmostEq.mul_left (inv_close e s.ell_pos w.2.2) (B35.twoMod z.G))
   exact z.G.mod_one.of_between (inv_pos.mpr (mul_pos zero_lt_two (inv_pos.mpr s.ell_pos))).le
     (inv_le_one_of_one_le₀ (by rw [← div_eq_mul_inv]; exact (one_le_div s.ell_pos).mpr (s.ell_lt.le.trans one_le_two)))
 have mod_s:z.G.Mod (hlog (2/s.ell)):=by
   have j:=(Slot.self35 w.1).mul (w.2.1.mul (Slot.miNu37 w))
   rw [← mul_inv,Slot.self,mul_comm (s.t*s.nu),mul_assoc,mul_inv_cancel₀ (mul_pos s.t_pos s.nu_pos).ne',mul_one] at j
   exact j
 unfold Slot.self
 exact AlmostEq.mul (AlmostEq.mul h.near_t n w.1.2.2 (Slot.nu35 w.1)) l
   (w.1.2.2.mul (Slot.nu35 w.1)) mod_s
set_option maxHeartbeats 430000 in
theorem meet:∃ u:Slot,u≤ s∧u≤ t∧z.Peer s u:=by
 have q:s.ell*s.a≤ s.b - s.a:=by
   refine (ask (ad start s) _).use ?_; rintro ⟨_,s⟩; change Real.log (s.b/s.a)*s.a≤ s.b - s.a
   rw [← le_div_iff₀ s.pos,sub_div,div_self s.pos.ne']
   exact Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)
 have a0:=AlmostEq.max (AlmostEq.refl s.a) h.near_a
 have b0:=AlmostEq.min (AlmostEq.refl s.b) h.near_b
 have t0:=AlmostEq.min (AlmostEq.refl s.t) h.near_t
 rw [max_self] at a0
 rw [min_self] at b0 t0
 have p:max s.a t.a< min s.b t.b:=by
   by_contra! e
   have k:=B35.seq (AlmostEq.le b0) (B35.seq (B35.le e) (AlmostEq.le (AlmostEq.symm a0)))
   have j:=h.good
   have w:z.G.Tiny (s.ell*s.a):=by
     apply Grow.trans_much _ k
     exact K36.rise (mul_pos s.ell_pos s.a_pos).le (q.trans (le_max_left ..))
   have r:=w.mul_mod (j.2.2.mul j.1.2.1)
   rw [mul_mul_mul_comm,mul_inv_cancel₀ s.ell_pos.ne',mul_inv_cancel₀ s.a_pos.ne',one_mul] at r
   exact r (Grow.refl _)
 let I:=HB.mk _ _ (s.a_pos.trans_le (le_max_left ..)) p
 have a:I.a=max s.a t.a:=HB.a_mk ..
 have b:I.b=min s.b t.b:=HB.b_mk ..
 let u:=Slot.mk I (min s.t t.t) (lt_min s.t_pos t.t_pos) (by
   rw [a,b]
   exact (min_le_left ..).trans (s.b_le.trans (by gcongr; exact le_max_left ..)))
 have Iu:u.I=I:=Slot.I_mk ..
 have tu:u.t=min s.t t.t:=Slot.t_mk ..
 have us:u≤ s:=by
   rw [Slot.le_def,HB.subset,Iu,a,b,tu]
   exact ⟨⟨le_max_left ..,min_le_left ..⟩,min_le_left ..⟩
 have ut:u≤ t:=by
   rw [Slot.le_def,HB.subset,Iu,a,b,tu]
   exact ⟨⟨le_max_right ..,min_le_right ..⟩,min_le_right ..⟩
 refine ⟨_,us,ut,h.left,h.left.mono us,h.pos,?_,?_,?_⟩
 · rw [Slot.a,Slot.a,Iu,a]; exact a0
 · rw [Slot.b,Slot.b,Iu,b]; exact b0
 · rw [tu]; exact t0
end Peer
end Params
theorem Plates.MM_peer {plain} (z:Plates plain) [Pages z] {s t x y A}
   (p:z.Peer s t) (hx:z.Width x) (hy:z.Width y) (c:z.CheapB A) :
   z.MM s x y A=z.MM t x y A:=by
 obtain ⟨u,i,j,q⟩:=p.meet
 rw [z.MM_slot p.left i hx hy q.mu c,
     z.MM_slot p.right j hx hy (AlmostEq.trans (AlmostEq.symm p.mu) q.mu) c]
end Square
end
end
-- Rebase.Send
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
namespace Sends
variable (h:Sends r s f f')
theorem id (h:Partial r):Sends r r (Hom.id _) (Hom.id _) :=
 ⟨h,h,by simp⟩
theorem zero (h:Partial r) (k:Partial s):Sends r s 0 0 :=
 ⟨h,k,by simp [Match.zero]⟩
include h
theorem eq {g g'} (k:Sends r s g g') (e:f=g):f'=g':=by
 subst g
 apply Hom.ext; intro x'
 obtain ⟨x,m⟩:=h.source.lift x'
 exact h.target.eq (h.sends m) (k.sends m)
theorem zero_of (e:f=0):f'=0 :=
 h.eq (zero h.source h.target) e
theorem add {g g'} (k:Sends r s g g'):Sends r s (f+g) (f'+g') :=
 ⟨h.source,h.target,fun m=> by simpa using (h.sends m).add (k.sends m)⟩
theorem sub {g g'} (k:Sends r s g g'):Sends r s (f-g) (f'-g') :=
 ⟨h.source,h.target,fun m=> by simpa using (h.sends m).sub (k.sends m)⟩
theorem comp {g g'} (k:Sends t r g g'):Sends t s (f.comp g) (f'.comp g') :=
 ⟨k.source,h.target,fun m=> by simpa using h.sends (k.sends m)⟩
theorem high (hr:Frames r L U) (hs:Frames s K V):f.image U≤ V :=
 Hom.image_le.mpr (fun _ _ u=> by
   obtain ⟨_,m⟩:=hr.post u
   exact Hom.mem_preimage.mpr (hs.upper (h.sends m)))
theorem low (hr:Frames r L U) (hs:Frames s K V):f.image L≤ K :=
 Hom.image_le.mpr (fun _ _ l=> Hom.mem_preimage.mpr <|
   hs.lower.mp (by simpa using h.sends (hr.lower.mpr l)))
theorem down_le (D:X.Sub):f'.image (r.down D)≤ s.down (f.image D):=by
 rw [Hom.image_le]
 intro _ _ a
 obtain ⟨_,d,m⟩:=mem_down.mp a
 exact Hom.mem_preimage.mpr <| (h.sends m).down (f.mem_image_of_mem d)
theorem image_down (hr:Frames r L U) {D} (d:D≤ U) :
   f'.image (r.down D)=s.down (f.image D):=by
 refine le_antisymm (h.down_le D) ?_
 intro _ _ a
 obtain ⟨_,i,m⟩:=mem_down.mp a
 obtain ⟨x,l,rfl⟩:=Hom.mem_image.mp i
 obtain ⟨_,n⟩:=hr.post (d l)
 exact Hom.mem_image.mpr ⟨_,n.down l,h.target.eq (h.sends n) m⟩
theorem range (hr:Frames r L U):f'.range=s.down (f.image U):=by
 rw [← h.image_down hr le_rfl,hr.down,Hom.image_top]
theorem surj (hr:Frames r L U) (hs:Frames s K V) (e:f.image U=V) :
   f'.Surjective:=by
 rw [Hom.surjective_iff_dim_le_rank,Hom.rank,h.range hr,e,hs.down,Sub.dim_top]
theorem ker
   (hr:Frames r L U) (hs:Frames s K V)
   (i:f.image U⊓K≤ f.image L) :
   f'.ker=r.down f.ker:=by
 apply Sub.ext; intro x'
 rw [Hom.mem_ker,mem_down]
 constructor
 · intro e
   obtain ⟨x,m⟩:=h.source.lift x'
   obtain ⟨y,l,eq⟩:=Hom.mem_image.mp <| i <| Sub.mem_inf.mpr
     ⟨f.mem_image_of_mem (hr.upper m),(hs.lower_iff (h.sends m)).mpr e⟩
   exact ⟨x-y,by simp [eq],by simpa using m.sub (hr.lower.mpr l)⟩
 · rintro ⟨_,a,m⟩
   exact (hs.lower_iff (h.sends m)).mp (by simp [Hom.mem_ker.mp a])
theorem dim_range
   (hr:Frames r L U) (hs:Frames s K V)
   (i:f.image U⊓K≤ f.image L) :
   f'.range.dim=(f.image U).dim - (f.image L).dim:=by
 have le:L≤ U:=fun _ _ l=> hr.upper (hr.lower.mpr l)
 rw [h.range hr,hs.dim_down,inf_eq_left.mpr (h.high hr hs),le_antisymm i
   (le_inf (f.image_mono le) (h.low hr hs))]
end Sends
structure Preserves (r:Trace X X') (s:Trace Y Y') (f:(HX.Hom X Y)):Prop where
 source:Partial r
 target:Partial s
 dom_lower:DomLower f r s
theorem Preserves.between
   (hr:Frames r L U) (hs:Frames s K V)
   (low:f.image L≤ K) (high:f.image U≤ V) :
   Preserves r s f :=
 ⟨hr.toPartial,hs.toPartial,by rw [DomLower,hr.dom,hr.ker,hs.dom,hs.ker]; exact ⟨high,low⟩⟩
open Classical in
theorem Preserves.graph (h:Preserves r s f) :
   (s.after (f.graph.after r.inv)).IsGraph ⊤:=by
 have mem (x' y'):((s.after (f.graph.after r.inv)).contains (El.pair (s:=⊤) x' y'))↔
     ∃ x,Match r x x'∧Match s (f x) y':=by
   simp [Sub.mem_after,Match]
 refine ⟨?_,?_⟩
 · intro x'
   obtain ⟨x,m⟩:=h.source.lift x'
   obtain ⟨_,y⟩:=Sub.mem_dom.mp (h.dom_lower.1 (f.mem_image_of_mem m.dom))
   exact ⟨_,(mem ..).mpr ⟨_,m,y⟩⟩
 intro x' y' z' a b
 obtain ⟨x,m,p⟩:=(mem ..).mp a
 obtain ⟨u,n,q⟩:=(mem ..).mp b
 apply sub_eq_zero.mp
 apply h.target.eq (p.sub q)
 rw [← Hom.apply_sub]
 exact Sub.mem_ker.mp (h.dom_lower.2 (f.mem_image_of_mem (m.diff n)))
open Classical in
def etch (r:Trace X X') (s:Trace Y Y') (f:(HX.Hom X Y))
   (P:Prop) (h:P→ Preserves r s f):(HX.Hom X' Y') :=
 if p:P then (s.after (f.graph.after r.inv)).toHom (h p).graph else 0
set_option maxHeartbeats 850000 in
theorem legal_etch:Lg (@etch G κ C):=by
 exact lF fun _ _ hx=> pF fun _ ry _ hy=> pF fun _ ra _ ha=> pF fun _ rb _ hb=> pF fun _ rr _ hr=> pF fun _ rs _ hs=> pF fun _ rf _ hf=> pF fun _ rp _ hp=> pF fun _ rh _ hh=>
   by
   have zx:=((((((((hx.rP ry).rP ra).rP rb).rP rr).rP rs).rP rf).rP rp).rP rh)
   have zy:=(((((((hy.rP ra).rP rb).rP rr).rP rs).rP rf).rP rp).rP rh)
   have za:=((((((ha.rP rb).rP rr).rP rs).rP rf).rP rp).rP rh)
   have zb:=(((((hb.rP rr).rP rs).rP rf).rP rp).rP rh)
   classical
   refine plot_dite (hp.rP rh) (pF fun _ k _ _=>?_) (pF fun _ k _ _=>(Hom.legal_zero.map (za.rP k)).aP (zb.rP k))
   have i:=((Sub.legal_inv.map zx).aP za).aP ((((hr.rP rs).rP rf).rP rp).rP rh)
   have g:=((Hom.legal_graph.map zx).aP zy).aP ((hf.rP rp).rP rh)
   have t:=((((Sub.legal_after.map za).aP zx).aP zy).aP g).aP i
   have u:=((((Sub.legal_after.map za).aP zy).aP zb).aP (((hs.rP rf).rP rp).rP rh)).aP t
   exact (((Sub.legal_toHom.map za).aP zb).aP u).rP k |>.aP (plot_proof _)
theorem etch_spec {P:Prop} {h} (p:P):Sends r s f (etch r s f P h):=by
 rw [etch,dite_eq_left p]
 refine ⟨(h p).source,(h p).target,?_⟩
 intro _ x x' m
 obtain ⟨y,a⟩:=Sub.mem_dom.mp ((h p).dom_lower.1 (f.mem_image_of_mem m.dom))
 have e:((s.after (f.graph.after r.inv)).contains (x'.pair y)) :=
   Sub.mem_after.mpr ⟨f x,Sub.mem_after.mpr ⟨x,by simpa [Match] using m,by simp⟩,by simpa using a⟩
 rw [Sub.toHom_apply.mpr e]
 exact a
end Square
end
end
-- Rebase.Shadow
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
namespace Plates
variable {plain:Bool} (z:Plates plain)
def shadow (s p x y A) :=
 ((z.ey₂ s p x).prod (z.ey₂ s p y)).image
   (((HX.Obj.prod (z.V₂ x p) (z.V₂ y p))).hull (z.red₂ p (z.MM s x y A)))
variable [ColdPage z] [SectionPage z]
variable {s} (hs:z.Live s)
variable {x x' y y' P} (i:z.Pass x x' 1) (j:z.Pass y y' P)
variable {A} (ha:z.CheapB A)
include hs i j ha
theorem MM_push :
   (z.MM s x y A).image ((z.track 1).prod (z.track P))≤
     z.MM s x' y' (z.vert P*A):=by
 intro _ _ h
 obtain ⟨a,k,rfl⟩:=Zone.mem_image.mp h
 obtain ⟨u,v,e⟩:=z.mem_MM.mp k
 rw [act_prod,z.mem_MM]
 simp only [Pin.fst_pair,Pin.snd_pair]
 refine ⟨(z.vx_descent i).num u,(z.vx_descent j).num v,?_⟩
 rw [← z.vx_view i u,← z.vx_view j v,← Hom.comp_apply (z.ev s x'),← Hom.comp_apply (z.ev s y'),
   z.ev_vx hs i,z.ev_vx hs j,z.ver_one hs,Hom.id_comp,
   z.br_mul hs ((z.cheapB_vert _).mpr j.cheap) ha,Hom.comp_apply,e]
 exact (Hom.comp_apply ..).symm
variable [TrayPage z]
theorem shadow_push {p} (hp:z.Has p) {o} {u v:(z.Y₂ s p).El o}
   (h:((z.shadow s p x y A).contains (u.pair v))) :
   ((z.shadow s p x' y' (z.vert P*A)).contains ((z.ver₂ s p 1 u).pair (z.ver₂ s p P v))):=by
 obtain ⟨w,k,e⟩:=Hom.mem_image.mp h
 obtain ⟨a,m,g,rfl⟩:=mem_hull.mp k
 rw [Hom.prod_apply,El.view_fst,El.view_snd,El.pair_inj] at e
 obtain ⟨rfl,rfl⟩:=e
 obtain ⟨l,r⟩:=Zone.mem_prod.mp g
 rw [← Hom.comp_apply,← Hom.comp_apply,
   ← z.ey₂_vy₂ hs hp i,← z.ey₂_vy₂ hs hp j,
   Hom.comp_apply,Hom.comp_apply,z.vy₂_view hp i l,z.vy₂_view hp j r]
 refine Hom.mem_image.mpr ⟨El.pair
   ((z.V₂ x' p).view _ ((z.vy₂_descent hp i).num l))
   ((z.V₂ y' p).view _ ((z.vy₂_descent hp j).num r)),?_,by simp⟩
 rw [El.pair_view]
 refine mem_hull.mpr ⟨_,?_,_,rfl⟩
 rw [← act_prod]
 exact z.Q.red_carries p _ _ _ (z.MM_push hs i j ha) (Zone.mem_image.mpr ⟨_,m,rfl⟩)
end Plates
end Square
end
end
-- Pas.PacketLane
section
noncomputable section
namespace Pas
open NSA Growth ScaleSeq NSA.Transfer
variable (z:Archive) {p:HPrime} {S:HFinset hPrimes}
lemma InPacket.has (hp:InPacket p):z.main.Has p :=
 (z.main_primes p).mpr (hp.1.2.trans (Q_strictMono.monotone (by decide:10000003≤100000000)))
private lemma largeNum (hp:InPacket p) :
   mP 2 1 p.num:=by
 have u:=(Z37.ss (Q_pos 10000003).le).symm.le.trans (pow_le_pow_left₀ (trop_hsqrt packetMax).1 hp.1.1.le 2)
 exact fun k=>(Q_large 10000003).2 (Grow.trans (K36.rise (Q_pos _).le u) (K36.pow k 2))
lemma InPacket.test (hp:InPacket p):Igneous.TestPrime z.E p :=
 z.main_test p (hp.has z) (largeNum hp)
lemma InPacket.ne (hp:InPacket p) (q:Nat.Primes):p≠std q:=by
 intro e; subst p
 have:HPrime.num (std q)=std (q.val:ℝ):=by exact (Lift.rep_map (fun n:ℕ=>(n:ℝ)) (Lift.rep_map (fun q:Nat.Primes=> q.val) (rep_std .first q))).unique (rep_std .first _)
 exact largeNum hp (this.symm ▸ grow_std _:Grow 2 (HPrime.num (std q)) 1)
lemma InPacket.ne_q (hp:InPacket p):p≠z.main.q:=hp.ne z.E.ell
lemma Pool.has (h:Pool S):S⊆ z.main.primes :=
 fun _ hp=>(h.inPacket hp).has z
lemma Pool.light (h:Pool S):z.main.G.Light S :=
 letI:z.main.G.Light z.main.primes:=z.main.g_small
 Scale.light_of_subset (h.has z)
set_option maxHeartbeats 780000 in
theorem Pool.sum_weight (h:Pool S) [z.main.G.Light S] :
   z.main.G.res packetLog/8≤
     Scale.sumOn S (fun p:HPrime=> z.main.G.res (p.log/p.num)):=by
 have a:=Scale.sumOn_approx S (g:=fun p:HPrime=> p.log/p.num)
   (f:=fun p:HPrime=> z.main.G.res (p.log/p.num))
   (lF fun _ _ u=> by
     have v:=Lift.plot_map (fun x:ℕ=>(x:ℝ)) (Lift.plot_map (fun x:Nat.Primes=> x.val) u)
     exact Lift.plot_map₂ (fun a b:ℝ=> a/b) (Lift.plot_map Real.log v) v)
   (fun (p:HPrime) _=> Scale.res_approx (z.main.G.mod_one.of_between
     (div_nonneg p.log_pos.le p.num_pos.le) ((div_le_one p.num_pos).mpr p.log_bounds.2)))
 have l:=h.log_mass z.effective
 have t:z.main.G.Mod (hsumOn S (fun p:HPrime=> p.log/p.num)):=B35.approx a (Scale.sumOn S (fun p:HPrime=> z.main.G.res (p.log/p.num))).mod
 have m:z.main.G.Mod 8:=by simpa using z.main.G.mod_std 8
 have k:z.main.G.Mod packetLog:=(t.mul m).of_between (logQ_large 10000003).1.le ((div_le_iff₀ (by norm_num)).mp l)
 rw [← Scale.res_eq a,div_le_iff₀ (by norm_num),← Scale.res_ofNat (G:=z.main.G) 8,← Scale.res_mul t m]
 exact (Scale.res_le_iff k (t.mul m)).mpr (B35.le ((div_le_iff₀ (by norm_num)).mp l))
end Pas
end
end
-- VF.ArcSlot
section
noncomputable section
namespace VF
open NSA Growth Square NSA.Pin35
variable {p:HPrime} {x:(fixed ℝ)}
variable {a b:(fixed ℝ)}
lemma slot_exists (ha:0< a) (ab:a< b) (short:b≤2*a) (tx:0< x) :
   ∃ s:Slot,s.a=a∧s.b=b∧s.t=x:=by
 refine ⟨Slot.mk (HB.mk a b ha ab) x tx (by simpa),?_⟩
 simp [Slot.a,Slot.b]
lemma SliceOK.share_mod (r:SliceOK p a b) (g:Scale) :
   g.Mod (share p a b):=by exact g.mod_one.of_between r.share_nonneg r.share_le
lemma slot_slice (p:HPrime) (s:Slot):SliceOK p s.a s.b :=
 ⟨s.a_pos,s.lt.le,s.b_le.trans (by
   rw [mul_comm]; exact mul_le_mul_of_nonneg_left p.num_two_le s.a_pos.le)⟩
lemma slot_share (p:HPrime) (s:Slot):s.t*p.log*share p s.a s.b=s.mu:=by
 have e:hlog (s.b/s.a)=s.ell:=by refine (ask (ad start s) _).use ?_; rintro ⟨_,s⟩;rfl
 rw [share,e,mul_assoc,mul_div_cancel₀ _ p.log_pos.ne']
 rfl
end VF
end
end
-- Rebase.Many
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X X':C.Obj} {r:Trace X X'} {L U:X.Sub}
variable {I:NSA.Obj.{0}} [G.Small I]
variable {Y Y':I→ C.Obj}
theorem Frames.pi_inj
   (hr:Frames r L U)
   {K:∀ i,(Y i).Sub} {f:∀ i,(HX.Hom X (Y i))} {f':∀ i,(HX.Hom X' (Y' i))}
   (send:∀ i {x:X.El ⊤} {x'},Match r x x'→(((K i).contains (f i x))↔f' i x'=0))
   (inj:(Hom.pi f).Injective)
   (dim:(Sub.pi K).dim=L.dim)
   (y:Lg Y:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (y':Lg Y':=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot])
   (k:Lg K:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (g:Lg f:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (g':Lg f':=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
   (Hom.pi f').Injective:=by
 have e:(Hom.pi f).image L=Sub.pi K:=by
   apply Sub.eq_of_le_of_dim_ge _ (by rw [dim,inj.dim_image])
   rw [Hom.image_le,Sub.le_iff]
   intro x a
   rw [Hom.mem_preimage,Sub.mem_pi (hA:=y) (hU:=k)]
   intro i
   rw [Hom.eval_pi (hA:=y) (hf:=g)]
   exact (send i (hr.lower.mpr a)).mpr (by simp)
 rw [Hom.injective_iff]
 intro x' h
 obtain ⟨x,m⟩:=hr.lift x'
 rw [← hr.lower_iff m,← inj.apply_mem_image,e,Sub.mem_pi (hA:=y) (hU:=k)]
 intro i
 rw [Hom.eval_pi (hA:=y) (hf:=g),send i m,← Hom.eval_pi (hA:=y') (hf:=g'),h]
 simp
end Square
end
end
-- Rebase.Spiral
section
noncomputable section
namespace Square
open NSA Growth HX
open ScaleSeq
open VF
theorem spiral_res {G:Scale} {p:HPrime} (num:G.Mod p.num)
   {f:(fixed ℝ)→(fixed ℝ)→ G.R} (lf:Lg f) {slope:G.R}
   (subadd:∀ a b c,SliceOK p a c→ a≤ b→ b≤ c→ f a c≤ f a b+f b c)
   (short:∀ a b,SliceOK p a b→ b≤2*a→
     f a b≤ slope*G.res (share p a b))
   {a b:(fixed ℝ)} (r:SliceOK p a b) :
   f a b≤ slope*G.res (share p a b):=by
 have e {x y} (s:SliceOK p x y) :
     (lP G.v ((f x y).val) (slope.val*share p x y))↔f x y≤ slope*G.res (share p x y):=by
   refine Iff.trans (Scale.res_le_iff (f x y).mod (slope.mod.mul (s.share_mod G))).symm ?_
   rw [Scale.res_mul slope.mod (s.share_mod G),Scale.res_val,Scale.res_val]
 exact (e r).mp (spiral num le_rfl lf slope.mod subadd
   (fun x y s h=>(e s).mpr (short x y s h)) r)
namespace Params
def Slim (z:Params) (x:(fixed ℝ)):=0≤ x∧x≤ z.ledge
end Params
namespace Plates
variable (z:Plates true) [Rooted z]
theorem loft_mod:z.d.Mod z.loft:=by
 have d:z.d.v=z.bigger.v:=by
   unfold Params.d
   rw [Rooted.roomy (z:=z)]
   rfl
 change Grow z.d.v z.loft 1
 rw [d]
 exact Scale.le_def.mp (show z.basic.mid z.bigger< z.bigger from z.loft_gaps.2.2).le
theorem slim_width {x} (hx:z.Slim x):z.Width x:=by exact ⟨hx.1,z.loft_mod.of_between hx.1 (hx.2.trans
 (Scale.v_strictMono (show z.basic.mid (z.basic.mid z.bigger)< z.basic.mid z.bigger from z.ledge_gaps.2.2.2)).le)⟩
theorem small_num {p} (hp:z.Has p):z.G.Mod p.num:=by
 exact (Rooted.prime_small hp).mono (z.ur.trans z.rG).le
set_option maxHeartbeats 780000 in
theorem recenter {p} (hp:z.Has p) {a b} (r:SliceOK p a b)
   (ab:a< b) (short:b≤2*a) {w:(fixed ℝ)} (hw:0< w) (w₂:w≤ z.ledge^2) :
   ∃ (k:(fixed ℤ)) (s:Slot),
     s.a=a*p.num^k∧s.b=b*p.num^k∧s.b≤(2*z.bar)⁻¹∧
     z.Extra s∧w=s.t*p.log∧s.mu=w*share p a b:=by
 obtain ⟨k,pos,lo,hi⟩:=slide p (r.1.trans ab) (show 0<(2*z.bar)⁻¹ from inv_pos.mpr (mul_pos zero_lt_two z.gaps.2.2.1))
 obtain ⟨s,left,right,t⟩:=slot_exists (mul_pos r.1 pos)
   (mul_lt_mul_of_pos_right ab pos)
   (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right short pos.le)
   (div_pos hw p.log_pos)
 rw [← right] at lo hi
 have scale:share p s.a s.b=share p a b:=by
   rw [share,left,right,mul_div_mul_right _ _ pos.ne']; rfl
 have e:w=s.t*p.log:=by rw [t,div_mul_cancel₀ _ p.log_pos.ne']
 refine ⟨k,s,left,right,lo,?_,e,by rw [← scale,e,slot_share]⟩
 unfold Params.Extra
 have b:=z.gaps.2.2.1
 have c:=(B35.far (((B35.twoMod z.u).mul (B35.twoMod z.u)).mul (Rooted.prime_small hp)) z.gaps.2.1 b).le
 have j:=(B35.far z.u.mod_one z.gaps.2.1 b).le
 refine ⟨?_,?_,?_⟩
 · rw [t]
   have u:=(div_le_iff₀ p.log_pos).mpr (show w≤ w*2*p.log by
     nlinarith only [mul_le_mul_of_nonneg_left p.log_bounds.1 hw.le])
   apply u.trans
   exact (mul_le_mul_of_nonneg_right w₂ zero_le_two).trans (K36.cap
     ((B35.selfMod (z.basic.mid (z.basic.mid z.bigger))).pow 2 |>.mul (B35.twoMod _))
       z.ledge_gaps.2.2.2 (zero_lt_one.trans z.loft_gaps.1)).le
 · have g0:=hi.trans (mul_le_mul_of_nonneg_right s.b_le p.num_pos.le)
   rw [inv_le_comm₀ s.a_pos (pow_pos b 2)]
   have g:=(inv_le_iff_one_le_mul₀ (mul_pos zero_lt_two b)).mp g0
   rw [sq]
   apply (inv_le_iff_one_le_mul₀ (mul_pos b b)).mpr
   nlinarith only [g,mul_le_mul_of_nonneg_right c (mul_pos b s.a_pos).le]
 · apply lo.trans
   apply le_trans _ z.gaps_slotCap.1.le
   apply inv_le_one_of_one_le₀
   apply one_le_two.trans
   exact le_mul_of_one_le_right zero_le_two j
end Plates
end Square
end
end
-- Rebase.Stitch
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
variable {N D:C.Zone X.wire}
abbrev sheetObj (X:C.Obj) {N D:C.Zone X.wire} (e:D≤ N):C.Obj :=
 ⟨X.wire,N,D,e⟩
def stitch (U:X.Sub) (e:D≤ N):Trace X (sheetObj X e) :=
 ((HX.Obj.prod X (sheetObj X e))).hull (U.zone.image ((Knobs.id _).pair (Knobs.id _)))
set_option maxHeartbeats 850000 in
theorem legal_sheetObj:Lg (@sheetObj G κ C):=by
 exact lF fun _ _ hx=> pF fun _ rn _ hn=> pF fun _ rd _ hd=> pF fun _ re _ he=>
   ((((Obj.legal_mk.map (Obj.legal_wire.map (((hx.rP rn).rP rd).rP re))).aP ((hn.rP rd).rP re)).aP (hd.rP re)).aP he)
set_option maxHeartbeats 850000 in
theorem legal_stitch:Lg (@stitch G κ C):=by
 exact lF fun _ _ hx=> pF fun _ rn _ hn=> pF fun _ rd _ hd=> pF fun _ ru _ hu=> pF fun _ re _ he=>
   by
   have zx:=((((hx.rP rn).rP rd).rP ru).rP re)
   have w:=Obj.legal_wire.map zx
   have i:=Knobs.Coherent.legal_id.map w
   have t:=(((legal_sheetObj.map zx).aP (((hn.rP rd).rP ru).rP re)).aP ((hd.rP ru).rP re)).aP he
   exact (Obj.legal_hull.map ((Obj.legal_prod.map zx).aP t)).app
     ((((Zone.legal_image.map w).aP ((Knobs.Coherent.legal_prod.map w).aP w)).aP ((Sub.legal_zone.map zx).aP (hu.rP re))).app
     (((((Knobs.Coherent.legal_pair.map w).aP w).aP w).aP i).aP i))
variable {e:D≤ N}
structure Anchor (r:Trace X (sheetObj X e)) (L U:X.Sub):Prop where
 lo:L.zone=U.zone⊓D
 hi:N=U.zone⊔D
 same {o:Obs G} {x:X.El o} {x'} :
   Match r x x'↔∃ a, U.zone.contains a∧∃ h h',X.view a h=x∧(sheetObj X e).view a h'=x'
theorem Anchor.mk_stitch (l:L.zone=U.zone⊓D) (u:N=U.zone⊔D) :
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
theorem top:U.zone≤ N:=le_sup_left.trans h.hi.ge
theorem den:X.den≤ D:=L.lo.trans (h.lo.le.trans inf_le_right)
theorem post {a:C.Pin o X.wire} (u:((U.zone).contains a)) :
   Match r (X.view a (U.hi u)) ((sheetObj X e).view a (h.top u)) :=
 h.same.mpr ⟨_,u,_,_,rfl,rfl⟩
theorem frames:Frames r L U:=by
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
   induction x using El.ind with | view a u=>
   rw [Sub.view_mem,h.lo,Zone.mem_inf]
   rintro ⟨v,d⟩
   have w:(sheetObj X e).view a (h.top v)=0:=view_eq_zero.mpr d
   exact w ▸ h.post v
 · intro x
   constructor
   · rintro ⟨_,m⟩
     obtain ⟨_,v,_,_,rfl,_⟩:=h.same.mp m
     exact Sub.view_mem.mpr v
   induction x using El.ind with | view a u=>
   intro v; exact ⟨_,h.post (Sub.view_mem.mp v)⟩
theorem down_zone (T:X.Sub) :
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
theorem sends_wire {M F:C.Zone Y.wire} {i:F≤ M} {s:Trace Y (sheetObj Y i)}
   (g:Anchor s K V)
   {w} (d:Descends X Y w) (a:D.image w≤ F)
   (yes:d.hom.image U≤ V) :
   ∃ m:Descends (sheetObj X e) (sheetObj Y i) w,Sends r s d.hom m.hom:=by
 have v:U.zone.image w≤ V.zone:=by
   rw [← Sub.zone_le,d.zone_image] at yes
   exact le_sup_left.trans yes
 have num:N.image w≤ M:=by
   rw [h.hi,g.hi]
   intro _ _ c
   obtain ⟨_,k,rfl⟩:=Zone.mem_image.mp c
   obtain ⟨_,b,_,l,rfl⟩:=Zone.mem_sup.mp k
   rw [act_add]
   exact Zone.mem_sup.mpr ⟨_,v (Zone.mem_image.mpr ⟨_,b,rfl⟩),_,a (Zone.mem_image.mpr ⟨_,l,rfl⟩),rfl⟩
 have m:Descends (sheetObj X e) (sheetObj Y i) w:=by
   apply Descends.mk'
   · exact fun _ u=> num (Zone.mem_image.mpr ⟨_,u,rfl⟩)
   · exact fun _ u=> a (Zone.mem_image.mpr ⟨_,u,rfl⟩)
 refine ⟨m,h.frames.toPartial,g.frames.toPartial,?_⟩
 intro _ _ _ n
 obtain ⟨_,u,_,_,rfl,rfl⟩:=h.same.mp n
 rw [Descends.hom_view,Descends.hom_view]
 exact g.post (v (Zone.mem_image.mpr ⟨_,u,rfl⟩))
end Anchor
def stone (s:X.Sector):Trace X s.obj :=
 stitch s.hi (Sub.zone_le.mpr s.le)
set_option maxHeartbeats 850000 in
theorem legal_stone:Lg (@stone G κ C):=by
 exact lF fun _ _ hx=> pF fun _ rs _ hs=>
   by
   have zx:=(hx.rP rs)
   have i:=(Sector.legal_hi.map zx).aP hs
   have w:=Sub.legal_zone.map zx
   exact ((((legal_stitch.map zx).aP (w.aP i)).aP (w.aP ((Sector.legal_lo.map zx).aP hs))).aP i).aP (plot_proof _)
theorem stone_frames (s:X.Sector):Frames (stone s) s.lo s.hi :=
 (Anchor.mk_stitch (inf_eq_right.mpr (Sub.zone_le.mpr s.le)).symm
   (sup_eq_left.mpr (Sub.zone_le.mpr s.le)).symm).frames
end Square
end
end
-- Rebase.SubTrace
section
noncomputable section
namespace Square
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
set_option maxHeartbeats 850000 in
theorem Trace.legal_on:Lg (@Trace.on G κ C):=by
 exact lF fun _ _ hx=> pF fun _ ry _ hy=> pF fun _ rr _ hr=> pF fun _ rs _ hs=> pF fun _ rt _ ht=>
   by
   have zx:=((((hx.rP ry).rP rr).rP rs).rP rt)
   have zy:=(((hy.rP rr).rP rs).rP rt)
   have zs:=(hs.rP rt)
   have u:=(Sub.legal_obj.map zx).aP zs
   have v:=(Sub.legal_obj.map zy).aP ht
   have f:=(((((Hom.legal_prod.map u).aP zx).aP v).aP zy).aP ((Sub.legal_inc.map zx).aP zs)).aP ((Sub.legal_inc.map zy).aP ht)
   exact (((Hom.legal_preimage.map ((Obj.legal_prod.map u).aP v)).aP ((Obj.legal_prod.map zx).aP zy)).aP f).aP ((hr.rP rs).rP rt)
set_option maxHeartbeats 850000 in
theorem Trace.legal_off:Lg (@Trace.off G κ C):=by
 exact lF fun _ _ hx=> pF fun _ ry _ hy=> pF fun _ ra _ ha=> pF fun _ rb _ hb=> pF fun _ rr _ hr=> pF fun _ rf _ hf=> pF fun _ rg _ hg=>
   by
   have zx:=((((((hx.rP ry).rP ra).rP rb).rP rr).rP rf).rP rg)
   have zy:=(((((hy.rP ra).rP rb).rP rr).rP rf).rP rg)
   have za:=((((ha.rP rb).rP rr).rP rf).rP rg)
   have zb:=(((hb.rP rr).rP rf).rP rg)
   have f:=(((((Hom.legal_prod.map zx).aP zy).aP za).aP zb).aP (hf.rP rg)).aP hg
   exact (((Hom.legal_image.map ((Obj.legal_prod.map zx).aP za)).aP ((Obj.legal_prod.map zy).aP zb)).aP f).aP ((hr.rP rf).rP rg)
theorem on_match {x:S.obj.El o} {x':S'.obj.El o} :
   Match (r.on S S') x x'↔Match r (S.inc x) (S'.inc x'):=by
 simp [Match,Trace.on]
theorem off_match {y:Y.El o} {y'} :
   Match (r.off f f') y y'↔∃ x x',Match r x x'∧f x=y∧f' x'=y':=by
 simp [Match,Trace.off,Hom.mem_image,El.exists_pair]
namespace Frames
variable (h:Frames r L U)
include h
theorem on_frames (e:r.down S=S') :
   Frames (r.on S S') (S.inc.preimage L) (S.inc.preimage U):=by
 apply of_match
 · exact fun m n=> S'.inc_injective (h.eq (on_match.mp m) (on_match.mp n))
 · intro x'
   obtain ⟨x,a,m⟩:=mem_down.mp (e.ge (S'.inc_mem x'))
   exact ⟨S.inObj _ a,on_match.mpr (by simpa)⟩
 · simp [on_match,h.lower]
 intro x; rw [Hom.mem_preimage]
 constructor
 · rintro ⟨_,m⟩; exact h.upper (on_match.mp m)
 · intro a
   obtain ⟨x',m⟩:=h.post a
   exact ⟨S'.inObj _ (e.le (m.down (S.inc_mem x))),on_match.mpr (by simpa)⟩
theorem off_frames (k:r.down f.ker=f'.ker) (surj:f'.Surjective) :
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
end Square
end
end
-- Rebase.Through
section
noncomputable section
namespace Square
open NSA Growth HX
open ScaleSeq NSA.Pin35
theorem Params.pass_power (z:Params) {x y} (hx:z.Width x) (hy:z.Width y)
   {p} {e:(fixed ℕ)} (h:(lP z.sharp.v (x+z.fare p e) y)):z.Pass x y (z.powMat p e) :=
 ⟨hx,hy,z.ok_powMat p e,B35.seq (B35.le (add_le_add le_rfl (z.ht_powMat p e))) h⟩
namespace Plates
variable {plain:Bool} (z:Plates plain) [SectionPage z]
variable {x y:(fixed ℝ)} {p:HPrime} {e:(fixed ℕ)}
theorem vx_power_inj (hx:z.Width x) (hy:z.Width y)
   (h:(lP z.sharp.v (x+z.fare p e) y)) :
   (z.vx x y (z.powMat p e)).Injective:=by
 rw [z.powMat_ofNat]
 refine z.vx_nat_inj hx hy ?_ (by rwa [z.logSize_power])
 refine (ask (ad (ad start p) e) _).use ?_; rintro ⟨⟨_,p⟩,e⟩
 exact pow_pos p.property.pos _
theorem vy_power_inj (hp:z.Has p) (hx:z.Width x) (hy:z.Width y)
   (h:(lP z.sharp.v (x+z.fare p e) y)) :
   (z.vy p x y (z.powMat p e)).Injective :=
 z.vy_inj hp (z.pass_power hx hy h) (z.vx_power_inj hx hy h)
end Plates
open HX.Obj
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {p:HPrime} (hp:z.Has p)
include u hp
set_option maxHeartbeats 550000 in
theorem cut_split {x y w} (hx:z.Width x) (hy:z.Width y) (hw:z.Width w)
   (h:(eP z.sharp.v (x+y) w)) {e:(fixed ℕ)} (he:(eP z.sharp.v x (z.fare p e))) :
   (z.cut p w x).image (z.bind U p w)=z.bind U p x∧
     z.bind U p w⊓(z.cut p w x).ker =
       (z.vy p y w (z.powMat p e)).image (z.bind U p y):=by
 have l:(lP z.sharp.v x w):=by exact B35.seq (B35.le (le_add_of_nonneg_right hy.1)) (AlmostEq.le h)
 have r:(lP z.sharp.v (y+z.fare p e) w):=by rw [add_comm];exact AlmostEq.le (AlmostEq.trans (AlmostEq.add (AlmostEq.symm he) (AlmostEq.refl y)) h)
 have j:=(z.cut p w x).image_mono (u.vy hp (hx.pass hw l))
 rw [← Hom.image_comp,z.cut_vy hp hx hw l,image_identity] at j
 have k:(z.vy p y w (z.powMat p e)).image (z.bind U p y)≤ z.bind U p w⊓(z.cut p w x).ker:=by
   apply le_inf (u.vy hp (z.pass_power hy hw r))
   rw [Hom.image_le]
   intro _ b _
   rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,z.cut_shift_zero hp hy hw r hx (AlmostEq.le he),Hom.zero_apply]
 have eq :
     (z.bind U p w⊓(z.cut p w x).ker).dim+((z.cut p w x).image (z.bind U p w)).dim =
       ((z.vy p y w (z.powMat p e)).image (z.bind U p y)).dim+(z.bind U p x).dim:=by
   rw [Hom.dim_inf_ker_add_image,(z.vy_power_inj hp hy hw r).dim_image,
     (u.free_bind hp hw).dim,(u.free_bind hp hy).dim,(u.free_bind hp hx).dim,
     show z.G.res w=z.G.res x+z.G.res y by
       have d:=(B35.gap z.gaps_d.2 z.gaps.2.2.2.1).trans z.rG.le
       rw [← Scale.res_add (hx.2.mono d) (hy.2.mono d)]
       exact (Scale.res_eq_iff (hw.2.mono d) ((hx.2.add hy.2).mono d)).mpr
         (Scale.Tiny.mono (AlmostEq.symm h) z.sharp_ge)]
   ring
 exact ⟨(Sub.eq_of_le_of_dim_ge j (by linarith [Sub.dim_mono k])).symm,
   (Sub.eq_of_le_of_dim_ge k (by linarith [Sub.dim_mono j])).symm⟩
set_option maxHeartbeats 550000 in
theorem cut {x y} (hx:z.Width x) (hy:z.Width y) (h:(lP z.sharp.v x y)) :
   (z.cut p y x).image (z.bind U p y)=z.bind U p x :=
 (u.cut_split hp hx ⟨le_max_left ..,z.d.mod_zero.max (hy.2.sub hx.2)⟩ hy (by
   rw [add_max,add_zero,add_sub_cancel]
   exact AlmostLE.antisymm (AlmostLE.max_lub h (AlmostLE.refl y)) (B35.le (le_max_right ..)))
   (e:=z.step p x) (AlmostEq.symm (z.step_sharp hp hx.1))).1
end Sync
end Square
end
end
-- Rebase.ThroughImage
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
theorem Frames.down_cap (h:Frames r L U) (D):r.down (U⊓D)=r.down D:=by
 refine le_antisymm (down_mono _ inf_le_right) ?_
 intro _ _ a
 obtain ⟨_,d,m⟩:=mem_down.mp a
 exact m.down (Sub.mem_inf.mpr ⟨h.upper m,d⟩)
theorem Frames.cost (h:Frames r L U) (D) :
   X'.dim - (r.down D).dim=U.leak D - L.leak D:=by
 rw [h.dim,h.dim_down,inf_comm D,inf_comm D,Sub.leak,Sub.leak]
 ring
theorem Sends.range_down (h:Sends r s f f') (hr:Frames r L U)
   (hs:Frames s K V) (strict:f.image U=V⊓f.range) :
   f'.range=s.down f.range:=by
 rw [h.range hr,strict,hs.down_cap]
theorem Sends.central {f f'} (h:Sends r r f f') (g:∀ D,f.image D≤ D)
   (D'):f'.image D'≤ D':=by
 rw [Hom.image_le]; intro _ x' d
 obtain ⟨x,m⟩:=h.source.lift x'
 rw [Hom.mem_preimage,← h.target.pull_iff (h.sends m)]
 exact g _ (f.mem_image_of_mem ((h.source.pull_iff m D').mpr d))
end Square
end
end
-- Rebase.Upgrade
section
noncomputable section
namespace Square
open NSA Growth HX
open ScaleSeq NSA.Pin35
namespace Params
def Wants (z:Params) (s:Slot) (x y:(fixed ℝ)) (A:z.branch) :=
 A=0∨∃ B,A=z.booked B∧z.Dyad s∧z.OkB B∧
   ((lP z.sharp.v (x+z.htB B+z.logSize z.bookingNum) y))
set_option maxHeartbeats 750000 in
private theorem buy_gap {x y u v a g:(fixed ℝ)}
   (hu:|u-x|≤ quoteMesh⁻¹)
   (hv:|v - (y+8*quoteMesh⁻¹)|≤ quoteMesh⁻¹)
   (h:(lP ((EjS 54).v) (x+a+g) y)) :
   u+a+g+(Ej 0)⁻¹≤ v:=by
 obtain ⟨_,i⟩:=abs_le.mp hu
 obtain ⟨j,_⟩:=abs_le.mp hv
 have q:0< quoteMesh:=Slack_positive _
 have l:quoteMesh≤ Ej 0:=by rw [Ej_zero,← Slack_zero];exact (Slack_growth _).2.2.1
 have m:(EjS 54).Mod quoteMesh:=(B35.down (EjS_cmp 54).2 q.le
   (l.trans (K36.cap (K36.same _) (Ej_gap (by decide:0<54)) (zero_lt_two.trans_le (Ej_two_le _))).le))
 have k:x+a+g - y≤ quoteMesh⁻¹:=by
   rw [← one_div,le_div_iff₀ q]
   apply (mul_le_mul_of_nonneg_right (le_max_left _ 0) q.le).trans
   have d:=Much.abs_lt (Scale.Tiny.mul_mod h m)
   rw [abs_one] at d
   exact (le_abs_self _).trans d.le
 have m:(Ej 0)⁻¹≤ quoteMesh⁻¹:=by exact inv_anti₀ q l
 linarith only [i,j,k,m,show 0≤ quoteMesh⁻¹ from (inv_pos.mpr q).le]
variable {z:Params} {q:QuoteSheet} {s:Slot} {x y:(fixed ℝ)} {A:z.branch}
private theorem wide_near (hx:z.Wide x) (w:z.floorWide≤ y) (h:(eP z.G.v x y)) :
   z.Wide y:=by
 have d:=(B35.gap z.gaps_d.2 z.gaps.2.2.2.1).trans z.rG.le
 exact ⟨⟨zero_le_one.trans (z.gaps_floorWide.1.le.trans w) ,B35.subeq (Scale.Tiny.mono h d) hx.1.2⟩,w⟩
set_option maxHeartbeats 750000 in
theorem Net.fills (n:z.Net q)
   (G:z.G=SlackS 600000000) (sharp:z.sharp=EjS 54) (r:z.roomy=false)
   (hs:z.Live s) (hx:z.Wide x) (hy:z.Wide y)
   (m:(gP z.G.v 1 s.mu))
   (h:z.Wants s x y A) :
   ∃ j,let c:Quote:=q.ask j
     z.Peer s c.s∧((eP z.G.v x c.x))∧((eP z.G.v y c.y))∧
     z.Wide c.x∧z.Wide c.y∧z.Buys c A:=by
 have gm:=congrArg Scale.v G
 have gp:0< quoteMesh:=Slack_positive _
 have qt:z.G.Tiny quoteMesh⁻¹:=K36.inv (fun j=> Slack_gap (show 590000000<600000000 by decide)
   (Grow.change j (by rw [gm];exact (SlackS_cmp _).1)))
 have e:z.G.Tiny (8*quoteMesh⁻¹):=by
   rw [mul_comm]
   exact qt.mul_mod (by simpa using z.G.mod_std 8)
 have t0:0≤8*quoteMesh⁻¹:=mul_nonneg (by norm_num) (inv_pos.mpr gp).le
 have close {a b:Hy ℝ} (u:|b-a|≤ quoteMesh⁻¹):eP z.G.v a b:=
   Grow.trans_much (Grow.of_abs_le (by rw [abs_sub_comm]; exact u.trans (le_abs_self _))) qt
 have cap {a} (l:z.d.Mod a):a≤ z.ledge:=by
   rw [z.d_small r] at l
   exact (B35.far l z.ledge_gaps.2.2.1 (zero_lt_one.trans z.ledge_gaps.1)).le
 have k:z.Client (Quote.mk s x (y+8*quoteMesh⁻¹)):=by
   rw [Client,Quote.s_mk,Quote.x_mk,Quote.y_mk]
   have d:=(B35.gap z.gaps_d.2 z.gaps.2.2.2.1).trans z.rG.le
   refine ⟨hs,?_,hx.2,cap hx.1.2,hy.2.trans (le_add_of_nonneg_right t0),cap (hy.1.2.add (e.mono d).mod)⟩
   by_contra! j
   exact qt (Grow.trans m (K36.rise s.mu_pos.le j.le))
 obtain ⟨j,j'⟩:=n.2 _ k
 refine ⟨j,?_⟩
 generalize hc:q.ask j=c at j' ⊢
 have lc:=hc ▸ n.1 j
 clear hc
 simp only [Quote.s_mk,Quote.x_mk,Quote.y_mk] at j'
 obtain ⟨a,b,t,u,v,dy⟩:=j'
 have i:(eP z.G.v x (Quote.x c)):=by exact close u
 have l:(eP z.G.v y (Quote.y c)):=by
   apply AlmostEq.trans _ (close v)
   change z.G.Tiny (y-(y+8*quoteMesh⁻¹))
   rw [sub_add_cancel_left];exact e.neg
 obtain ⟨ls,_,wx,_,wy,_⟩:=lc
 refine ⟨⟨hs,ls,m,close a,close b,close t⟩,
   i,l,wide_near hx wx i,wide_near hy wy l,?_⟩
 rcases h with h | ⟨B,o,f,k,h⟩
 · exact Or.inl h
 rw [sharp] at h
 exact Or.inr ⟨B,o,dy f,k,buy_gap u v h⟩
end Params
namespace Plates
variable (z:Plates true) [Pages z]
private theorem mm_tiny {s} (hs:z.Live s) (tiny:(mP z.G.v s.mu 1)) (x y A) :
   z.height (z.MM s x y A)=0:=by
 have e:(⊤:(z.X s).Sub)=⊥:=by
   rw [← Obj.Sub.dim_eq_zero,Obj.Sub.dim_top,z.dim_X_mass hs,
       show z.G.res s.mu=0 from B35.resTiny tiny,mul_zero]
 have k (a:(z.X s).El ⊤):a=0:=by
   rw [← Obj.Sub.mem_bot,← e]
   exact Obj.Sub.mem_top
 have h:z.MM s x y A=(z.v x).prod (z.v y):=by
   apply Zone.ext; intro a
   rw [z.mem_MM,Zone.mem_prod]
   constructor
   · rintro ⟨h,g,_⟩; exact ⟨h,g⟩
   · rintro ⟨h,g⟩; exact ⟨h,g,(k _).trans (k _).symm⟩
 rw [h,Chassis.height,z.Q.ht_prod]
 change z.height (z.v x)+z.height (z.v y)=_
 rw [z.ht_v,z.ht_v,zero_add]
variable (G:z.G=SlackS 600000000) (sharp:z.sharp=EjS 54)
 (r:z.roomy=false) (unit:z.unit=1)
include G sharp r unit
set_option maxHeartbeats 750000 in
private theorem worth {s x y A} {q} (n:z.Net q) (sale:MeshSale z q)
   (hs:z.Live s) (hx:z.Wide x) (hy:z.Wide y)
   (h:z.Wants s x y A) :
   z.height (z.MM s x y A)≤ z.G.res (y*s.nu+z.K0*s.self):=by
 have d:=(B35.gap z.gaps_d.2 z.gaps.2.2.2.1).trans z.rG.le
 have mY:=hy.1.2.mono d
 have w:=Slot.later35 hs.mod d
 have k:z.G.Mod z.K0:=Grow.weaken z.bound_K0.2
 have n0:=(mY.mul (Slot.nu35 w)).add (k.mul (Slot.self35 w))
 by_cases m:(gP z.G.v 1 s.mu)
 swap
 · rw [z.mm_tiny hs m x y A]
   rw [← Scale.res_zero (G:=z.G),Scale.res_le_iff z.G.mod_zero n0]
   exact B35.le (add_nonneg (mul_nonneg hy.1.1 s.nu_pos.le)
     (mul_nonneg (zero_le_one.trans z.bound_K0.1) s.self_pos.le))
 obtain ⟨j,p,xx,yy,wx,wy,b⟩:=n.fills G sharp r hs hx hy m h
 let c:Quote:=q.ask j
 change z.Peer s c.s at p
 change (eP z.G.v x c.x) at xx
 change (eP z.G.v y c.y) at yy
 have cheap:=b.cheap (n.1 j) wy
 rw [z.MM_width hs hx.1 wx.1 hy.1 wy.1 xx yy,z.MM_peer p wx.1 wy.1 cheap]
 have gap:=sale j wx wy A b
 rw [unit,div_one] at gap
 have same:(eP z.G.v (y*s.nu+z.K0*s.self) (z.limit c)) :=
   AlmostEq.add (AlmostEq.mul yy p.nu mY (Slot.nu35 w)) (AlmostEq.mul_left p.self k)
 change z.height (z.MM c.s c.x c.y A)≤_
 change (lP (Slack 600000000) ((z.height (z.MM c.s c.x c.y A)).val) (z.limit c)) at gap
 apply Scale.R.le_iff.mpr
 apply B35.seq _ (AlmostEq.le (Scale.res_approx n0))
 apply B35.seq _ (AlmostEq.le (AlmostEq.symm same))
 exact fun e=> gap (Grow.change e (by rw [G]; exact (SlackS_cmp _).1))
theorem upgrade:Upgrade z:=by
 intro q n sale
 constructor
 · intro s x hs hx
   rw [← z.ht_MM_zero hs x]
   exact z.worth G sharp r unit n sale hs hx hx (.inl rfl)
 · intro s x y A hs hx hy d a k
   exact z.worth G sharp r unit n sale hs hx hy (.inr ⟨A,rfl,d,a,k⟩)
end Plates
end Square
end
end
-- W.Depth
section
noncomputable section
namespace W
open Filter Topology Real
variable {p:Nat.Primes} {A:Type*} [NormedCommRing A] [WBase A]
 [NormedAlgebra (Cp p) A]
def High (h:ℝ) (x:W p A):Prop:=‖ghost 0 (head x)‖≤ exp (-h)
lemma qpow_pos (p:Nat.Primes) (j:ℤ):0<(p.val:ℝ)^j:=zpow_pos (q_pos p) _
lemma exists_bound (p:Nat.Primes) (h:ℝ) :
   ∃ j:ℤ,(p.val:ℝ)^j*h≤ log p.val:=by
 have ht:=(inv_pow_tendsto p).mul_const h
 rw [zero_mul] at ht
 obtain ⟨n,hn⟩:=(ht.eventually (gt_mem_nhds (log_pos p))).exists
 use -(n:ℤ)
 rw [zpow_neg,zpow_natCast,← inv_pow]
 exact hn.le
variable {x y:W p A} {k:ℕ} {h g:ℝ}
private lemma slope_step (p:Nat.Primes) (h:ℝ) (j:ℤ) :
   exp (-((p.val:ℝ)^(j+1)*h))=exp (-((p.val:ℝ)^j*h))^p.val:=by
 rw [← exp_nat_mul,zpow_add_one₀ (q_pos p).ne']
 congr 1
 ring
lemma IsTeich.ghost_norm (hx:IsTeich x)
   (hh:‖W.ghost 0 x‖=exp (-h)) (j:ℤ) :
   ‖W.ghost j x‖=exp (-(((p.val:ℝ))^j*h)):=by
 induction j using Int.induction_on with
 | zero=> simpa
 | succ i ih=> rw [hx.ghost,WBase.norm_pow _ _ p.prop.ne_zero,ih,slope_step]
 | pred i ih=>
   apply pow_left_inj₀ (norm_nonneg _) (exp_pos _).le p.prop.ne_zero |>.mp
   rw [← slope_step,← WBase.norm_pow _ _ p.prop.ne_zero,← hx.ghost,sub_add_cancel]
   exact ih
lemma high_shift (j:ℤ) :
   High h x↔‖ghost j (head x)‖≤ exp (-(((p.val:ℝ))^j*h)):=by
 have step (i:ℤ) :
     (‖ghost (i+1) (head x)‖≤ exp (-(((p.val:ℝ))^(i+1)*h)))↔
     ‖ghost i (head x)‖≤ exp (-(((p.val:ℝ))^i*h)):=by
   rw [(head_teich x).ghost,WBase.norm_pow _ _ p.prop.ne_zero,slope_step]
   exact pow_le_pow_iff_left₀ (norm_nonneg _) (exp_pos _).le p.prop.ne_zero
 induction j using Int.induction_on with
 | zero=> simp [High]
 | succ i ih=> rwa [step]
 | pred i ih=> rwa [← step,sub_add_cancel]
lemma high_ghost {j:ℤ} (hj:((p.val:ℝ))^j*h≤ log ((p.val:ℝ))) :
   High h x↔‖ghost j x‖≤ exp (-(((p.val:ℝ))^j*h)):=by
 rw [high_shift j]
 have h':((p.val:ℝ))⁻¹≤ exp (-(((p.val:ℝ))^j*h)):=by
   simpa [exp_neg,exp_log (q_pos p)] using (exp_le_exp.mpr (neg_le_neg hj))
 have d:=(ghost_head_le x j).trans h'
 constructor
 · intro hh
   simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le d hh)
 · intro hh
   rw [norm_sub_rev] at d
   simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le d hh)
lemma High.add (hx:High h x) (hy:High h y):High h (x+y):=by
 obtain ⟨j,hj⟩:=exists_bound p h
 rw [high_ghost hj] at *
 rw [map_add]
 exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
lemma High.mul (hx:High h x) (hy:High g y):High (h+g) (x*y):=by
 rw [High,head_mul,map_mul,neg_add,exp_add]
 exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (exp_pos _).le)
lemma High.mono (hx:High h x) (hle:g≤ h):High g x :=
 hx.trans (exp_le_exp.mpr (neg_le_neg hle))
lemma deep_iff :
   Deep k h x↔∀ i< k,High h (D^[i] x):=by
 constructor
 · intro hx i hi
   obtain ⟨j,hj⟩:=exists_bound p h
   exact (high_ghost hj).mpr (hx i hi j hj)
 · exact fun hx i hi _ hj=>(high_ghost hj).mp (hx i hi)
lemma deep_succ :
   Deep (k+1) h x↔High h x∧Deep k h (D x):=by
 simp only [deep_iff]
 constructor
 · exact fun hx=>⟨hx 0 (Nat.zero_lt_succ _),fun i hi=> hx (i+1) (by omega)⟩
 · rintro ⟨a,b⟩ (_|i) hi
   · exact a
   · exact b i (by omega)
lemma deep_ghost {j:ℤ} (hj:((p.val:ℝ))^j*h≤ log ((p.val:ℝ))) :
   Deep k h x↔∀ i< k,‖ghost j (D^[i] x)‖≤ exp (-(((p.val:ℝ))^j*h)):=by
 simp only [deep_iff,high_ghost hj]
@[simp] lemma deep_empty:Deep 0 h x:=by simp [deep_iff]
lemma Deep.shorten (hx:Deep k h x) {m} (hm:m≤ k):Deep m h x :=
 fun i hi=> hx i (lt_of_lt_of_le hi hm)
lemma Deep.prev (hx:Deep (k+1) h x):Deep k h x:=hx.shorten k.le_succ
lemma Deep.mono (hx:Deep k h x) (hle:g≤ h):Deep k g x :=
 deep_iff.mpr fun i hi=>(deep_iff.mp hx i hi).mono hle
lemma deep_nonpos (hle:h≤0):Deep k h x :=
 deep_iff.mpr fun _ _=>(norm_ghost_le ..).trans
   (one_le_exp_iff.mpr (neg_nonneg.mpr hle))
lemma deep_closed:IsClosed {g | Deep k g x}:=by
 simp only [deep_iff,High,Set.ofPred_forall]
 exact isClosed_iInter fun _=> isClosed_iInter fun _=> isClosed_le (by fun_prop) (by fun_prop)
lemma deep_of_lt (hx:∀ g< h,Deep k g x):Deep k h x :=
 deep_closed.mem_of_tendsto (f:=id) (b:=𝓝[<] h) nhdsWithin_le_nhds
   (mem_of_superset self_mem_nhdsWithin fun _=> hx _)
lemma deep_phi (j:ℤ) :
   Deep k (((p.val:ℝ))^j*h) (phi j x)↔Deep k h x:=by
 induction k generalizing x with
 | zero=> simp
 | succ k ih=>
   rw [deep_succ,deep_succ,D_phi,ih,High,head_phi,ghost_phi,zero_add,
     ← high_shift]
@[simp] lemma deep_zero:Deep k h (0:W p A):=by
 induction k with
 | zero=> simp
 | succ k ih=>
   rw [deep_succ,D_zero]
   exact ⟨by simp [High,(exp_pos _).le],ih⟩
structure Filtered (F:ℝ→ W p A→ Prop):Prop where
 zero (h:ℝ):F h 0
 int (n:ℤ):F 0 n
 add {h:ℝ} {x y:W p A}:F h x→ F h y→ F h (x+y)
 mul {h g:ℝ} {x y:W p A}:F h x→ F g y→ F (h+g) (x*y)
 phi {h:ℝ} {x:W p A} (j:ℤ):F h x→ F (((p.val:ℝ))^j*h) (phi j x)
namespace Filtered
variable {F:ℝ→ W p A→ Prop} (f:Filtered F)
include f
lemma neg (hx:F h x):F h (-x):=by simpa using f.mul (f.int (-1)) hx
lemma sub (hx:F h x) (hy:F h y):F h (x-y) :=
 sub_eq_add_neg x y ▸ f.add hx (f.neg hy)
lemma sum {ι:Type*} {s:Finset ι} {z:ι→ W p A} (hz:∀ i∈ s,F h (z i)) :
   F h (∑ i∈ s,z i) :=
 Finset.sum_induction z _ (fun _ _=> f.add) (f.zero _) hz
lemma pow (hx:F h x) (n:ℕ):F (n*h) (x^n):=by
 induction n with
 | zero=> simpa using f.int 1
 | succ n ih=> simpa [pow_succ,add_mul] using f.mul ih hx
lemma down {z} (hz:F (((p.val:ℝ))*h) z):F h (W.phi (-1) z):=by
 simpa [inv_mul_cancel_left₀ (q_pos p).ne'] using f.phi (-1) hz
lemma error_add (hx:F h x) (hy:F h y) :
   F h (D x+D y - D (x+y)):=by
 rw [D_add,sub_sub_cancel]
 apply f.down
 apply f.sum
 intro i hi
 have hz (n:ℕ):F 0 n:=by simpa using f.int n
 have hm:=f.mul (f.pow hx i) (f.pow hy (p.val-i))
 rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le] at hm
 exact add_zero (((p.val:ℝ))*h) ▸ f.mul hm (hz _)
end Filtered
lemma deep_filtered (k:ℕ):Filtered (Deep k (p:=p) (A:=A)):=by
 induction k with
 | zero=> constructor <;> intros <;> exact deep_empty
 | succ k f=>
   refine ⟨fun _=> deep_zero,fun _=> deep_nonpos le_rfl,?_,?_,fun _=>(deep_phi _).mpr⟩
   · intro h x y hx hy
     obtain ⟨hx₀,hx'⟩:=deep_succ.mp hx
     obtain ⟨hy₀,hy'⟩:=deep_succ.mp hy
     refine deep_succ.mpr ⟨hx₀.add hy₀,?_⟩
     simpa using f.sub (f.add hx' hy') (f.error_add hx.prev hy.prev)
   · intro h g x y hx hy
     obtain ⟨hx₀,hx'⟩:=deep_succ.mp hx
     obtain ⟨hy₀,hy'⟩:=deep_succ.mp hy
     refine deep_succ.mpr ⟨hx₀.mul hy₀,?_⟩
     rw [D_mul,← map_pow]
     exact f.add (f.mul hx' hy.prev) (f.mul (f.down (f.pow hx.prev p.val)) hy')
lemma Deep.add (hx:Deep k h x) (hy:Deep k h y):Deep k h (x+y) :=
 (deep_filtered k).add hx hy
lemma Deep.neg (hx:Deep k h x):Deep k h (-x):=(deep_filtered k).neg hx
lemma Deep.sub (hx:Deep k h x) (hy:Deep k h y):Deep k h (x-y) :=
 (deep_filtered k).sub hx hy
lemma Deep.mul (hx:Deep k h x) (hy:Deep k g y):Deep k (h+g) (x*y) :=
 (deep_filtered k).mul hx hy
lemma Deep.mul_right (hx:Deep k h x) (y):Deep k h (x*y):=by
 simpa using hx.mul (deep_nonpos (x:=y) le_rfl)
lemma Deep.mul_left (hx:Deep k h x) (y):Deep k h (y*x) :=
 mul_comm x y ▸ hx.mul_right y
lemma Deep.of_dvd (hx:Deep k h x) (hxy:x ∣ y):Deep k h y:=by
 obtain ⟨z,rfl⟩:=hxy
 exact hx.mul_right z
lemma deep_p_mul:Deep (k+1) h (((p.val:W p A))*x)↔Deep k h x:=by
 have step {n} (hx:Deep n h x):Deep n h (phi (-1) x^p.val):=by
   rw [← map_pow]
   exact (deep_filtered n).down ((deep_filtered n).pow hx _)
 have aux {x:W p A} {n} (hx:Deep n h x):Deep (n+1) h (((p.val:W p A))*x):=by
   refine deep_succ.mpr ⟨?_,?_⟩
   · rw [High,head_eq_zero.mpr (dvd_mul_right ..),map_zero,norm_zero]; positivity
   rw [D_p_mul,← map_pow]
   exact hx.sub (((deep_filtered n).down ((deep_filtered n).pow hx _)).mul_left _)
 refine ⟨?_,aux⟩
 induction k with
 | zero=> simp
 | succ k ih=>
   intro hx
   have hy:=deep_succ.mp hx |>.2
   rw [D_p_mul] at hy
   obtain ⟨r,hr⟩:((p.val:W p A)) ∣ ((p.val:W p A))^(p.val-1) :=
     dvd_pow_self _ (by have:=p.prop.two_le; omega)
   rw [hr,mul_assoc] at hy
   simpa using hy.add (aux ((step (ih hx.prev)).mul_left r))
lemma deep_of_p_pow_dvd (hx:((p.val:W p A))^k ∣ x):Deep k h x:=by
 refine Deep.of_dvd ?_ hx
 clear hx
 induction k with
 | zero=> simp
 | succ k ih=> rwa [pow_succ',deep_p_mul]
variable {t:Ainf p}
lemma deep_scalar_mul (ht:IsTeich t) (hh:‖ghost 0 t‖=exp (-g)) :
   Deep k h (scalar A t*x)↔Deep k (h-g) x:=by
 induction k generalizing x with
 | zero=> simp
 | succ k ih=>
   rw [deep_succ,deep_succ,ht.scalar.D_mul,ih]
   apply and_congr _ .rfl
   rw [High,High,head_mul,ht.scalar.head,map_mul,ghost_scalar,← Algebra.smul_def,
     norm_smul,hh,neg_sub,← neg_sub_neg h g,exp_sub,
     le_div_iff₀' (exp_pos _)]
lemma deep_teich (ht:IsTeich t) (hh:‖ghost 0 t‖=exp (-h)) :
   Deep k h (scalar A t):=by
 rw [← mul_one (scalar A t),deep_scalar_mul ht hh]
 exact deep_nonpos (by simp)
lemma deep_factor (ht:IsTeich t) (hh:‖ghost 0 t‖=exp (-h)) (hx:Deep k h x) :
   ∃ z w,x=scalar A t*z+((p.val:W p A))^k*w:=by
 induction k generalizing x with
 | zero=> exact ⟨0,x,by simp⟩
 | succ k ih=>
   obtain ⟨u,_,hu⟩:=teich_div ht (head_teich x) (hh.symm ▸ (deep_succ.mp hx).1)
   obtain ⟨y,hy⟩:=head_dvd x
   rw [hu] at hy
   have dy:Deep k h y:=by
     rw [← deep_p_mul,← hy]
     exact hx.sub ((deep_teich ht hh).mul_right u)
   obtain ⟨z,w,e⟩:=ih dy
   refine ⟨u+((p.val:W p A))*z,w,?_⟩
   rw [pow_succ']
   rw [e] at hy
   linear_combination hy
lemma deep_ideal (ht:IsTeich t) (hh:‖ghost 0 t‖=exp (-h)) :
   Deep k h x↔x∈ Ideal.span {scalar A t,((p.val:W p A))^k}:=by
 rw [Ideal.mem_span_pair]
 constructor
 · intro h
   obtain ⟨z,w,e⟩:=deep_factor ht hh h
   exact ⟨z,w,by rw [e]; ring⟩
 · rintro ⟨z,w,rfl⟩
   exact ((deep_teich ht hh).mul_left z).add (deep_of_p_pow_dvd (by simp))
lemma exists_teich_between (p:Nat.Primes) {a b:ℝ} (ha:0≤ a) (hb:a< b) :
   ∃ c,a< c∧c< b∧∃ t:Ainf p,IsTeich t∧‖ghost 0 t‖=exp (-c):=by
 let q':=(p.val:ℝ)
 have ht:=(inv_pow_tendsto p).mul_const (log q')
 rw [zero_mul] at ht
 obtain ⟨n,hn⟩:=(ht.eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
 let j:=-(n:ℤ)
 let d:=q'^j*log q'
 have hd:0< d:=mul_pos (qpow_pos p j) (log_pos p)
 have hl:d< b - a:=by simpa [d,j,q'] using hn
 let m:=⌊a/d⌋₊+1
 have h1:a< m*d:=(div_lt_iff₀ hd).mp (by simpa [m] using Nat.lt_floor_add_one (a/d))
 have h2:(m-1:ℝ)*d≤ a:=(le_div_iff₀ hd).mp (by
   simpa [m] using Nat.floor_le (div_nonneg ha hd.le))
 obtain ⟨ht,h⟩:=pflat_spec p
 refine ⟨m*d,h1,by linarith,phi j (pflat p)^m,(ht.phi j).power _,?_⟩
 rw [map_pow,ghost_phi,zero_add,norm_pow,
   show -(m*d)=(m:ℝ)*-d by ring,exp_nat_mul]
 exact congrArg (·^m) (ht.ghost_norm (h:=log q') (by
   rw [h,cp_norm_p,exp_neg,exp_log (q_pos p)]) j)
lemma Deep.apply {B:Type*} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
   (hx:Deep k h x) (f:W p A→+ W p B)
   (hf:∀ t z,f (scalar A t*z)=scalar B t*f z) :
   Deep k h (f x):=by
 apply deep_of_lt
 intro g hg
 rcases le_total g 0 with hg0|hg0
 · exact deep_nonpos hg0
 obtain ⟨c,hc,hc',t,ht,he⟩:=exists_teich_between p hg0 hg
 obtain ⟨z,w,rfl⟩:=deep_factor ht he (hx.mono hc'.le)
 rw [map_add,hf,← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,
   nsmul_eq_mul,Nat.cast_pow]
 exact (((deep_teich ht he).mul_right _).add (deep_of_p_pow_dvd (dvd_mul_right ..))).mono hc.le
end W
end
end
-- Rebase.Couple
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
def couple (r:Trace X X') (s:Trace Y Y'):Trace ((HX.Obj.prod X Y)) ((HX.Obj.prod X' Y')) :=
 ((Hom.fst X Y).prod (Hom.fst X' Y')).preimage r⊓
 ((Hom.snd X Y).prod (Hom.snd X' Y')).preimage s
@[simp] theorem match_couple {x:((HX.Obj.prod X Y)).El o} {x'} :
   Match (couple r s) x x'↔Match r x.fst x'.fst∧Match s x.snd x'.snd:=by
 simp [Match,couple]
theorem Frames.prod (h:Frames r L U) (k:Frames s K V) :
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
   · rintro ⟨_,a,b⟩; exact ⟨h.upper a,k.upper b⟩
   rintro ⟨a,b⟩
   obtain ⟨x',i⟩:=h.post a
   obtain ⟨y',j⟩:=k.post b
   exact ⟨x'.pair y',by simp [i,j]⟩
theorem Partial.prod (h:Partial r) (k:Partial s):Partial (couple r s) :=
 (h.frame.prod k.frame).toPartial
namespace Sends
theorem pair {g g'} (h:Sends r s f f') (k:Sends r t g g') :
   Sends r (couple s t) (f.pair g) (f'.pair g') :=
 ⟨h.source,h.target.prod k.target,fun m=> by simp [h.sends m,k.sends m]⟩
theorem copair {g g'} (h:Sends r s f f') (k:Sends t s g g') :
   Sends (couple r t) s (f.copair g) (f'.copair g') :=
 ⟨h.source.prod k.source,h.target,fun m=> by
   obtain ⟨a,b⟩:=match_couple.mp m
   simpa using (h.sends a).add (k.sends b)⟩
theorem bij (h:Sends r s f f') (hr:Frames r L U) (hs:Frames s K V)
   (inj:f.Injective) (lo:L.dim=K.dim) (hi:U.dim=V.dim) :
   f'.Bijective:=by
 have e:f.image U=V :=
   Sub.eq_of_le_of_dim_ge (h.high hr hs) (by rw [inj.dim_image,hi])
 exact (h.surj hr hs e).bijective (by rw [hr.dim,hs.dim,lo,hi])
theorem auto {f f'} (h:Sends r r f f') (inj:f.Injective):f'.Bijective :=
 h.bij h.source.frame h.target.frame inj rfl rfl
theorem self {f f'} (h:Sends r r f f') (e:f=Hom.id _):f'=Hom.id _ :=
 h.eq (id h.source) e
end Sends
end Square
end
end
-- Rebase.Hatch
section
noncomputable section
namespace Square
open NSA Growth HX
open ScaleSeq
namespace Params
variable (z:Params)
private theorem leH {I:Probe} {x y:I→ Hy ℝ} (a:Plot x) (b:Plot y):Plot (fun i=> x i≤ y i):=
 legal_truth.map (Lift.plot_map₂ (fun u v:ℝ=> u≤ v) a b)
theorem legal_slim:Lg z.Slim:=by
 refine lF fun I _ a=>?_
 exact (legal_and.map (leH (lZ (0:Hy ℝ) I) a)).aP (leH a (lZ z.ledge I))
def Near (x y:(fixed ℝ)):=x≤ y+(Ej 30)⁻¹
def Hatch (x y:(fixed ℝ)) (A:z.mat) :=
 z.Slim x∧z.Slim y∧z.OK A∧Near (x+z.ht A) y
set_option maxHeartbeats 950000 in
theorem legal_hatch:Lg z.Hatch:=by
 refine lF fun _ _ a=> pF fun _ r _ b=> pF fun I s A c=>?_
 have x:=(a.rP r).rP s
 have y:=b.rP s
 have o:Plot (fun i=> z.OK (A i)):=by
   apply Transfer.Prog.plot_readProp
   with_reducible repeat' first | assumption | exact (lA _).plot | apply Transfer.Prog.plot_push
 have k:Plot (fun i=> NF.ht (A i)):=by
   apply Transfer.Prog.plot_read
   with_reducible repeat' first | assumption | exact (lA _).plot | apply Transfer.Prog.plot_push
 exact (legal_and.map (z.legal_slim.map x)).aP ((legal_and.map (z.legal_slim.map y)).app
   ((legal_and.map o).aP (leH (PV.add x (PV.div k (lZ (z.n:Hy ℝ) I)))
   (PV.add y (lZ (Ej 30)⁻¹ I)))))
def ListB (A:z.branch):=z.priceB A≤ z.ledge
def Board (m:Mode):=|z.load m.shift|≤ z.ledge
def Sit (q:(fixed ℕ)):=|z.load q|≤ z.ledge
end Params
namespace Plates
variable (z:Plates true) [Rooted z]
theorem near {x y} (h:Params.Near x y):(lP z.sharp.v x y):=by
 rw [Rooted.sharp,Rooted.mid]
 exact B35.bound (K36.inv (fun v=> Ej_gap (show 17<30 by decide)
   (Grow.change v (EjS_cmp _).1))) (sub_le_iff_le_add'.mpr h)
theorem hatch_pass {x y A} (h:z.Hatch x y A):z.Pass x y A :=
 ⟨z.slim_width h.1,z.slim_width h.2.1,h.2.2.1,z.near h.2.2.2⟩
private theorem ledgeMod:z.d.Mod z.ledge:=z.loft_mod.of_between (zero_le_one.trans z.ledge_gaps.1.le)
 (Scale.v_strictMono (show z.basic.mid (z.basic.mid z.bigger)< z.basic.mid z.bigger from z.ledge_gaps.2.2.2)).le
theorem listed {A} (h:z.ListB A):z.CheapB A:=z.ledgeMod.of_between (z.priceB_nonneg _) h
theorem valid {m} (h:z.Board m):z.Valid m:=by exact Grow.trans (Grow.of_abs_le (h.trans (le_abs_self _))) z.ledgeMod
theorem seat {q} (h:z.Sit q):z.Seat q:=by exact Grow.trans (Grow.of_abs_le (h.trans (le_abs_self _))) z.ledgeMod
end Plates
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
theorem slim {x} (h:b.sheets.Width x):z.Slim x:=by
 change 0≤ x∧z.basic.Mod x at h
 exact ⟨h.1,(B35.far h.2 z.ledge_gaps.2.2.1 (zero_lt_one.trans z.ledge_gaps.1)).le⟩
theorem width {x} (h:b.sheets.Width x):z.Width x:=z.slim_width (b.slim h)
theorem wide {x} (h:b.sheets.Wide x):z.Wide x:=⟨b.width h.width,h.2⟩
theorem near {x y} (h:(lP b.sheets.sharp.v x y)):Params.Near x y:=by
 change (lP ((EjS 54).v) x y) at h
 have m:(EjS 54).Mod (Ej 30):=B35.down (EjS_cmp 54).2 (zero_le_two.trans (Ej_two_le 30)) (K36.cap (K36.same _) (Ej_gap (show 30<54 by decide)) (zero_lt_two.trans_le (Ej_two_le _))).le
 apply sub_le_iff_le_add'.mp
 rw [← one_div,le_div_iff₀ (zero_lt_two.trans_le (Ej_two_le _))]
 apply (mul_le_mul_of_nonneg_right (le_max_left _ 0) (zero_le_two.trans (Ej_two_le _))).trans
 have d:=Much.abs_lt (Scale.Tiny.mul_mod h m)
 rw [abs_one] at d
 exact (le_abs_self _).trans d.le
theorem near_le {x y} (h:(lP b.sheets.sharp.v x y)):(lP z.sharp.v x y) :=
 z.near (b.near h)
theorem near_eq {x y} (h:(eP b.sheets.sharp.v x y)):(eP z.sharp.v x y):=by
 exact AlmostLE.antisymm (b.near_le (AlmostEq.le h)) (b.near_le (AlmostEq.le (AlmostEq.symm h)))
theorem hatch {x y A} (h:b.sheets.Pass x y A):z.Hatch x y A :=
 ⟨b.slim h.left,b.slim h.right,h.ok,b.near h.covers⟩
theorem pass {x y A} (h:b.sheets.Pass x y A):z.Pass x y A :=
 z.hatch_pass (b.hatch h)
theorem listB {A} (h:b.sheets.CheapB A):z.ListB A:=by
 change z.basic.Mod (z.priceB A) at h
 exact (B35.far h z.ledge_gaps.2.2.1 (zero_lt_one.trans z.ledge_gaps.1)).le
theorem cheapB {A} (h:b.sheets.CheapB A):z.CheapB A:=z.listed (b.listB h)
theorem board {m} (h:b.sheets.Valid m):z.Board m:=by
 change z.basic.Mod (z.load m.shift) at h
 exact (B35.far h.abs z.ledge_gaps.2.2.1 (zero_lt_one.trans z.ledge_gaps.1)).le
theorem valid {m} (h:b.sheets.Valid m):z.Valid m:=z.valid (b.board h)
theorem sit {q} (h:b.sheets.Seat q):z.Sit q:=by
 change z.basic.Mod (z.load q) at h
 exact (B35.far h.abs z.ledge_gaps.2.2.1 (zero_lt_one.trans z.ledge_gaps.1)).le
theorem seat {q} (h:b.sheets.Seat q):z.Seat q:=z.seat (b.sit h)
end Span
end Square
end
end
-- Rebase.Heat
section
noncomputable section
namespace Square
open NSA Growth HX
open ScaleSeq
open VF HX.Obj
section
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y Z:C.Obj}
theorem dim_image_add_le (f g:(HX.Hom X Y)) (U:X.Sub) :
   ((f+g).image U).dim≤(f.image U).dim+(g.image U).dim:=by
 have h:(f+g).image U≤ f.image U⊔g.image U:=by
   rw [Hom.image_le]
   intro _ x hx
   rw [Hom.mem_preimage,Hom.add_apply]
   exact Sub.mem_sup.mpr ⟨_,f.mem_image_of_mem hx,_,g.mem_image_of_mem hx,rfl⟩
 rw [← Sub.dim_inf_add_sup]
 exact le_add_of_nonneg_of_le (Sub.dim_nonneg _) (Sub.dim_mono h)
variable [C.Rolls]
theorem twin_bound {B h m:G.R} (h₀:0< h) (hB:h≤ B)
   {D T:X.Sub} (dt:D≤ T) (fd:D.Free B m)
   (k:T.roll B=⊥)
   {f:(HX.Hom X Y)} (df:D≤ f.ker)
   {g:(HX.Hom X Z)} (dg:g.image D≤ Z.rollKer (B-h)) :
   (f.image T).dim/B+(g.image ((T⊓f.ker).roll (B-h))).dim/h≤
     T.dim/B - m:=by
 have b:=h₀.trans_le hB
 let S:=T⊓f.ker
 have i:D.roll (B-h)≤ S.roll (B-h)⊓g.ker:=by
   rw [Hom.image_le,Hom.preimage_rollKer,← Sub.roll_le] at dg
   exact le_inf (Sub.roll_mono _ (le_inf dt df)) dg
 have l:S.roll B=⊥:=bot_unique ((Sub.roll_mono B inf_le_left).trans k.le)
 have chord:(S.roll (B-h)).dim≤ h*(S.dim/B):=by
   simpa using Sub.roll_chord l (mul_div_cancel₀ S.dim b.ne').symm
     (sub_nonneg.mpr hB) (show B-h≤ B by linarith)
 have cost:=Sub.dim_mono i
 rw [fd.dim_roll,max_eq_left (sub_nonneg.mpr hB),sub_sub_cancel,max_eq_left h₀.le] at cost
 rw [← f.dim_inf_ker_add_image T]
 have e:(g.image (S.roll (B-h))).dim/h≤ S.dim/B - m:=by
   rw [div_le_iff₀' h₀,mul_sub]
   linarith [g.dim_inf_ker_add_image (S.roll (B-h))]
 rw [add_div]
 unfold S at e
 linarith
end
namespace Plates
variable {plain:Bool} (z:Plates plain)
def heat (p:HPrime) (x:(fixed ℝ)) (U:(z.Vy x p).Sub) (a b:(fixed ℝ)) :=
 ((z.arc p x a b).image U).dim
set_option maxHeartbeats 950000 in
theorem legal_heat:Lg z.heat:=by
 exact lF fun _ _ hp=> pF fun _ rx _ hx=> pF fun _ ru _ hu=> pF fun _ ra _ ha=> pF fun _ rb _ hb=>
   by
   have zp:=((((hp.rP rx).rP ru).rP ra).rP rb)
   have zx:=(((hx.rP ru).rP ra).rP rb)
   have t:=(z.toSheets.legal_Vy.map zx).aP zp
   have f:=(((z.legal_arc.map zp).aP zx).aP (ha.rP rb)).aP hb
   exact (Sub.legal_dim.map t).aP ((((Hom.legal_image.map t).aP t).aP f).aP ((hu.rP ra).rP rb))
variable [DigitPage z] {p:HPrime} (hp:z.Has p)
include hp
variable {x:(fixed ℝ)} (hx:z.Width x)
include hx
theorem heat_add (U:(z.Vy x p).Sub) {a b c} (r:SliceOK p a c) (l:a≤ b) (w:b≤ c) :
   z.heat p x U a c≤ z.heat p x U a b+z.heat p x U b c:=by
 unfold heat
 rw [show z.arc p x a c=z.arc p x a b+z.arc p x b c by
   rw [← z.arc_step hp hx r.1 l w r.2.2,RadialView.slice]; abel]
 exact dim_image_add_le ..
theorem heat_zero (U:(z.Vy x p).Sub) {a} (ha:0< a):z.heat p x U a a=0:=by
 rw [heat,(z.arc_on hp hx ha).left,Sub.dim_eq_zero]
 apply bot_unique
 rw [Hom.image_le]
 intro _ _ _
 simp
theorem heat_compl (U:(z.Vy x p).Sub) {a b} (r:SliceOK p a b) :
   U.dim≤ z.heat p x U a b+z.heat p x U b (a*p.num):=by
 apply le_trans _ (z.heat_add hp hx U (SliceOK.shell p r.1) r.2.1 r.2.2)
 rw [heat,(z.arc_on hp hx r.1).right,image_identity]
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
include u
theorem capacity {p} (hp:z.Has p) {w s}
   (hs:z.Extra s) (e:w=s.t*p.log) (hw:z.Width w) (w₂:w≤ z.loft^2) :
   ∃ (m:z.G.R) (D:(z.Vy w p).Sub),
     D≤ z.bind U p w∧D.Free z.B m∧
     z.mass U*z.G.res w - m≤ z.mass U*z.G.res s.mu∧
     ∀ x h,z.Width x→ x≤ w→0≤ h→ h≤ z.bar→
       z.G.res (x+h*s.b)< z.G.res w→
       ((z.arc p x s.a s.b).comp (z.cut p w x)).image D≤(z.Vy x p).rollIm (z.G.res h):=by
 let E:=z.restrict U w⊓(z.ev s w).ker
 refine ⟨E.dim,z.onMiddle p E,z.onMiddle_mono p inf_le_left,z.free_onMiddle hp E,?_,?_⟩
 · have v:=Sub.dim_mono (u.ev_extra hs hw.1 w₂)
   have mu:z.Width s.mu:=by
     exact ⟨s.mu_pos.le,z.loft_mod.of_between s.mu_pos.le
       ((mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans hs.1)⟩
   rw [u.dim_restrict mu] at v
   rw [← u.dim_restrict hw,← (z.ev s w).dim_inf_ker_add_image,add_sub_cancel_left]
   exact v
 · intro x h hx xw h₀ hb j
   obtain ⟨_,a⟩:=Rooted.has_air (z:=z)
   exact le_trans (Hom.image_mono _ (z.onMiddle_mono p inf_le_right))
     (a.aux_spec hs hp e hx.1 h₀ hb j xw)
set_option maxHeartbeats 950000 in
theorem second_reading {p} (hp:z.Has p) {x w a}
   (hx:z.Width x) (hw:z.Width w) (h:x+1≤ w)
   (ha:0< a) (b t) :
   let f y:=(z.arc p y a b).comp (z.cut p w y)
   z.heat p 1 ((z.bind U p 1).roll t) a b≤
     ((f (x+1)).image ((z.bind U p w⊓(f x).ker).roll t)).dim:=by
 intro f
 let g:=z.cut p w (x+1)
 let S:=z.bind U p w⊓(f x).ker
 let v:=z.vy p 1 (x+1) (z.powMat p (z.step p x))
 have h₁:z.Width 1:=by exact ⟨zero_le_one,z.d.mod_one⟩
 have hy:z.Width (x+1):=by exact ⟨add_nonneg hx.1 zero_le_one,hx.2.add z.d.mod_one⟩
 have yw:(lP z.sharp.v (x+1) w):=by exact B35.le h
 have e:(eP z.sharp.v (1+z.fare p (z.step p x)) (x+1)):=by rw [add_comm];exact AlmostEq.add (z.step_sharp hp hx.1) (AlmostEq.refl _)
 have i:v.Injective:=z.vy_power_inj hp h₁ hy (AlmostEq.le e)
 have piece:v.image (z.bind U p 1)≤ g.image S:=by
   unfold v
   rw [← (u.cut_split hp hx h₁ hy (AlmostEq.refl _) (e:=z.step p x) (AlmostEq.symm (z.step_sharp hp hx.1))).2]
   intro _ y my
   obtain ⟨ym,yk⟩:=Sub.mem_inf.mp my
   rw [← u.cut hp hy hw yw] at ym
   obtain ⟨d,md,rfl⟩:=Hom.mem_image.mp ym
   apply g.mem_image_of_mem
   refine Sub.mem_inf.mpr ⟨md,?_⟩
   rw [Hom.mem_ker,← Hom.comp_apply,z.cut_comp hp hx hy hw (B35.le (le_add_of_nonneg_right zero_le_one)) yw] at yk
   rw [Hom.mem_ker,Hom.comp_apply,yk,Hom.apply_zero]
 rw [Plates.heat,← i.dim_image,← Hom.image_comp]
 unfold v
 rw [← z.arc_shift_vy hp h₁ hy e ha b,Hom.image_comp]
 unfold f
 rw [Hom.image_comp,Hom.image_roll,Hom.image_roll (z.cut p w (x+1))]
 exact Sub.dim_mono (Hom.image_mono _ (Sub.roll_mono _ piece))
end Sync
end Square
end
end
-- Rebase.Port
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
variable {S:X.Sub} {S':X'.Sub}
structure Ported (r:Trace X X') (s:Trace Y Y')
   (p:(HX.Hom S.obj Y)) (p':(HX.Hom S'.obj Y')):Prop where
 tray:r.down S=S'
 pour:Sends (r.on S S') s p p'
variable {p:(HX.Hom S.obj Y)} {p':(HX.Hom S'.obj Y')}
theorem Ported.mount
   {W W':C.Obj} {w:Trace W W'} {T:Z.Sub} {T':Z'.Sub}
   {q:(HX.Hom T.obj W)} {q':(HX.Hom T'.obj W')}
   (P:Ported r s p p') (Q:Ported t w q q')
   {f g f' g'} (F:Sends r t f f') (G:Sends s w g g')
   (h:Mounts f g p q):Mounts f' g' p' q':=by
 apply Mounts.of_lift
 intro x'
 obtain ⟨x,m⟩:=P.pour.source.lift x'
 obtain ⟨z,i,j⟩:=h.lift x
 have u:=F.sends (on_match.mp m)
 rw [← i] at u
 let z':=T'.inObj _ (Q.tray.le (u.down (T.inc_mem z)))
 refine ⟨z',by simp [z'],?_⟩
 have v:Match (t.on T T') z z':=on_match.mpr (by simpa [z'])
 have a:=Q.pour.sends v
 rw [j] at a
 exact G.target.eq a (G.sends (P.pour.sends m))
theorem Ported.drip_down (P:Ported r s p p') (h:Frames r L U)
   {D} (l:L≤ D) (u:D≤ U) :
   drip p' (r.down D)=s.down (drip p D):=by
 have n:=h.on_frames P.tray
 have v:S'.inc.preimage (r.down D)=(r.on S S').down (S.inc.preimage D):=by
   apply Sub.ext;intro x'
   obtain ⟨x,m⟩:=n.lift x'
   rw [Hom.mem_preimage,h.down_iff (on_match.mp m),n.down_iff m,
     sup_eq_left.mpr l,sup_eq_left.mpr (S.inc.preimage_mono l),
     Hom.mem_preimage]
 rw [drip,v,P.pour.image_down n (S.inc.preimage_mono u)]
 rfl
variable [C.Rolls]
theorem Match.roll {x:X.El o} {x'} (m:Match r x x') (d) :
   Match r (x.roll d) (x'.roll d):=by
 rw [Match,← El.pair_roll]
 exact r.roll_mem d m
namespace Frames
variable (h:Frames r L U)
include h
theorem roll_down {d} (u:U⊓X.rollIm d=U.roll d) :
   r.down (X.rollIm d)=X'.rollIm d:=by
 apply Sub.ext;intro x'
 rw [mem_down,mem_rollIm]
 constructor
 · rintro ⟨x,a,m⟩
   obtain ⟨y,b,rfl⟩:=Sub.mem_roll.mp (u.le (Sub.mem_inf.mpr ⟨h.upper m,a⟩))
   obtain ⟨_,n⟩:=h.post b
   exact ⟨_,h.eq (n.roll d) m⟩
 · rintro ⟨y',rfl⟩
   obtain ⟨_,m⟩:=h.lift y'
   exact ⟨_,mem_rollIm.mpr ⟨_,rfl⟩,m.roll d⟩
theorem free {B k m n} (x:X.Free B k) (l:L.Free B m) (u:U.Free B n) :
   X'.Free B (n - m):=by
 refine ⟨x.nonneg,fun d=>?_⟩
 change (X'.rollIm d).dim=_
 rw [← h.roll_down (u.inf_rollIm x d),h.dim_down,
   inf_comm,u.inf_rollIm x,inf_comm,l.inf_rollIm x,
   u.dim_roll,l.dim_roll,mul_sub]
theorem drip_ker {B k n} (w:Wrap p B)
   (x:X.Free (2*B) k) (u:U.Free (2*B) n)
   (e:r.down S=S') :
   (r.on S S').down p.ker=S'.obj.rollIm B:=by
 rw [w.ker]
 exact (h.on_frames e).roll_down (by rw [← w.ker,w.ker_slice x u])
theorem drip_frames {B k n} (w:Wrap p B) (w':Wrap p' B)
   (x:X.Free (2*B) k) (u:U.Free (2*B) n)
   (e:r.down S=S') :
   Frames ((r.on S S').off p p') (drip p L) (drip p U)∧
     Ported r ((r.on S S').off p p') p p':=by
 have j:=h.on_frames e
 have i:=j.off_frames (by rw [w'.ker,h.drip_ker w x u e]) w'.onto
 exact ⟨i,e,j.toPartial,i.toPartial,fun m=> off_match.mpr ⟨_,_,m,rfl,rfl⟩⟩
end Frames
theorem Ported.wrap {B k n} (P:Ported r s p p') (h:Frames r L U)
   (j:Frames s (drip p L) (drip p U))
   (w:Wrap p B) (x:X.Free (2*B) k) (u:U.Free (2*B) n) :
   Wrap p' B where
 onto:=P.pour.surj (h.on_frames P.tray) j rfl
 swells:=by
   rw [← h.roll_down (u.inf_rollIm x B)]
   exact (down_mono r w.swells).trans P.tray.le
 ker:=(P.pour.ker (h.on_frames P.tray) j inf_le_right).trans (h.drip_ker w x u P.tray)
end Square
end
end
-- Rebase.ThroughPre
section
noncomputable section
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
theorem Frames.down_sup (h:Frames r L U) {D E}
   (i:U⊓(D⊔E)≤ U⊓D⊔U⊓E) :
   r.down (D⊔E)=r.down D⊔r.down E:=by
 refine le_antisymm ?_ (sup_le (down_mono _ le_sup_left) (down_mono _ le_sup_right))
 intro _ _ a
 obtain ⟨_,d,m⟩:=mem_down.mp a
 obtain ⟨_,g,_,k,rfl⟩:=Sub.mem_sup.mp (i (Sub.mem_inf.mpr ⟨h.upper m,d⟩))
 rw [Sub.mem_inf] at g k
 obtain ⟨_,l⟩:=h.post g.1
 obtain ⟨_,j⟩:=h.post k.1
 exact Sub.mem_sup.mpr ⟨_,l.down g.2,_,j.down k.2,h.eq (l.add j) m⟩
theorem Sends.down_pre (h:Sends r s f f') (D) :
   r.down (f.preimage D)≤ f'.preimage (s.down D):=by
 intro _ _ a
 obtain ⟨_,d,m⟩:=mem_down.mp a
 exact Hom.mem_preimage.mpr <| (h.sends m).down (Hom.mem_preimage.mp d)
theorem Sends.preimage (h:Sends r s f f')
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
theorem Sends.pre_projector {p p'} (h:Sends r r p p')
   (k:p.Projector) {D} (i:p.image D≤ D) :
   p'.preimage (r.down D)=r.down (p.preimage D):=by
 refine le_antisymm ?_ (h.down_pre D)
 intro _ x' d
 obtain ⟨x,m⟩:=h.source.lift x'
 have hr:=h.source.frame
 rw [Hom.mem_preimage,hr.down_iff (h.sends m),Sub.mem_sup] at d
 obtain ⟨_,d,l,a,w⟩:=d
 refine mem_down.mpr ⟨x-l,?_,by simpa using m.sub (hr.lower.mpr a)⟩
 rw [Hom.mem_preimage,Hom.apply_sub,← k.twice x,← w,Hom.apply_add,add_sub_cancel_right]
 exact i (p.mem_image_of_mem d)
theorem Sends.projector_dim {p p'} (h:Sends r r p p')
   (hr:Frames r L U) (k:p.Projector) :
   p'.range.dim=(p.image U).dim - (p.image L).dim :=
 h.dim_range hr hr <| le_trans
   (le_inf inf_le_right (inf_le_left.trans (p.image_le_range _)))
   (k.inf_range L)
end Square
end
end
end OAI.NumberTheory.RankCircuits
