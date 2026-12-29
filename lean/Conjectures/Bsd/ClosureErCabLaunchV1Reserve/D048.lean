import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D046
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
namespace Cab
open SQ Eng Pas Collision
section
omit [PlaceAPI]
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj}
set_option synthInstance.maxSize 2048 in
private lemma epi_bijective (a:X.Aut) {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} (e:f.Surjective) {b:Y.End}
  (h:b.comp f= f.comp a.hom):b.Bijective:=by
 have s:(b.comp f).Surjective:=h ▸ e.comp a.surjective
 refine Hom.Surjective.bijective (Hom.surjective_iff.mpr fun y=> ?_) le_rfl
 obtain ⟨x,rfl⟩:=Hom.surjective_iff.mp s y
 exact ⟨f x,(Hom.comp_apply ..).symm⟩
set_option synthInstance.maxSize 2048 in
private lemma polar_move (v:X.Aut) (d e) (A B S T:X.Flag):
  Board.polar d e (v.move A).unitPt (v.move B).unitPt (v.move S).unitPt (v.move T).unitPt=
  Board.polar d e A.unitPt B.unitPt S.unitPt T.unitPt:=by
 simp only [Board.polar,← view_unitPt,← Arena.Obj.Iso.map_shift,
  Arena.Obj.Iso.d,Arena.Obj.Iso.d₁]
end
variable {I:Type} {Q:Board z.main I} {k:Setup z.main}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma rate_mast (e:Q.Edge k) (hp:TestPrime z.E e.p) (T:Torch z)
  {w:Steps z} (h:LoadsRaw w) (y L:Q.Flags) (r):
  e.rate (fun i=> T.mast (Q.s i) w• y i) (fun i=> T.mast (Q.s i) w• L i) r=
  e.rate y L r:=by
 have mode:z.main.PilotMode .canon:=by
  simp only [Station.PilotMode,Mode.shift_canon,Params.load_zero,abs_zero]; exact z.main.d.v_pos.le
 have d:Landing z (Q.s e.low) e.p .canon:=⟨e.lowLive,e.has,hp,mode⟩
 have f:Landing z (Q.s e.high) e.p .canon:=⟨e.highLive,e.has,hp,mode⟩
 have ls:=z.main.loOn_surj (e.pair r) d.slot (e.sub_lo r).le
 have hs:=z.main.hiOn_surj (e.pair r) f.slot (e.sub_hi r).le
 have ok:z.main.OkLocal (z.main.vertical e.p (T.vertical (T.flag w))):=by
  have g:=((T.flag_cooled hp w).unitLocal T hp).1
  rw [Torch.branch_uniform] at g
  exact g
 obtain ⟨v,l,g⟩: ∃ v:(e.node r).Aut,
     Across (z.main.loOn (e.lo r) (e.hi r) _ e.p) (d.deck.mast T w) v∧
     Across (z.main.hiOn (e.lo r) (e.hi r) _ e.p) (f.deck.mast T w) v:=by
  obtain ⟨a,b⟩:=z.main.beam_commOn (e.pair r) d.slot (e.sub_lo r).le
    f.slot (e.sub_hi r).le ok ok (z.main.coherent_vertical ..)
    (z.main.coherent_vertical ..) (by intros; simp only [Params.vertical,Params.atPrime_apply,Params.vert_apply])
  let A:=z.main.vertical e.p (T.vertical (T.flag w))
  let b₀:=z.main.beam (e.lo r) (e.hi r) e.p A A
  let q:=z.main.loOn (e.lo r) (e.hi r) (Q.s e.low) e.p
  have low:b₀.comp q= q.comp (d.deck.mast T w).hom:=by
    rw [Deck.mast_hom]; exact a
  refine ⟨⟨b₀,epi_bijective _ ls low⟩,low.symm,?_⟩
  rw [Across,Deck.mast_hom]; exact b.symm
 have low (A):(e.readLow r).map (T.mast (Q.s e.low) w• A)=
    v.move ((e.readLow r).map A):=by
  have eqn (B):(e.readLow r).map B= ls.push (z.main.dyHome (Q.s e.low) e.p .canon B):=by
    apply HX.Obj.Flag.ext; intro t
    rw [CutMap.cut_map,Hom.Surjective.cut_push,z.main.cut_dyHome _ e.has]
    rfl
  rw [eqn,eqn,(d.taxi_mast T h).dy]
  exact l.push ls _
 have high (A):(e.readHigh r).map (T.mast (Q.s e.high) w• A)=
    v.move ((e.readHigh r).map A):=by
  have eqn (B):(e.readHigh r).map B= hs.push (z.main.dyHome (Q.s e.high) e.p .canon B):=by
    apply HX.Obj.Flag.ext; intro t
    rw [CutMap.cut_map,Hom.Surjective.cut_push,z.main.cut_dyHome _ e.has]
    rfl
  rw [eqn,eqn,(f.taxi_mast T h).dy]
  exact g.push hs _
 rw [Board.Edge.rate,low,high,low,high,polar_move]
 rfl
set_option synthInstance.maxSize 2048 in
lemma reward_seal {E} [Fintype E] (r:Q.Routes k E)
  (hp: ∀ i,TestPrime z.E (r.edge i).p) (y L:Q.Flags)
  (F:Cab z) (d:Recipe) (q:Strip) (j:d.Reg) {ε} (pe:Eps ε):
  r.reward ((F.seal d q j pe).localFlags y) ((F.seal d q j pe).localFlags L)
  = r.reward y L:=by
 unfold Board.Routes.reward
 refine Finset.sum_congr rfl fun i _=> ?_
 have g:(r.edge i).rate ((F.seal d q j pe).localFlags y) ((F.seal d q j pe).localFlags L)
   = (r.edge i).rate y L:=
  funext (rate_mast (r.edge i) (hp i) F.torch (F.word_load _ _ _ _ pe) y L)
 rw [Board.Edge.reward,Board.Edge.reward,g]
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Arena
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
variable {X Y Z T:V.Flag}
set_option synthInstance.maxSize 2048 in
def click (X Y Z:V.Flag):G.R:=
 (X.nd Y^ 2+ X.nd Z^ 2- Y.nd Z^ 2)/ 2
set_option synthInstance.maxSize 2048 in
lemma legal_click:Legal (@click G _ C):=by
 refine legal_fun fun _ _ v=>plot_fun fun _ r _ x=>plot_fun fun _ t _ y=>plot_fun fun I u _ z=>?_
 have d:=HX.Obj.Flag.legal_nd.map (((v.reindex r).reindex t).reindex u)
 have a:=d.app ((x.reindex t).reindex u)
 have b:=y.reindex u
 have k:=(Scale.legal_add.map ((Scale.legal_pow 2).map (a.app b))).app
  ((Scale.legal_pow 2).map (a.app z))
 exact (Scale.legal_div_const 2).map ((Scale.legal_sub.map k).app
  ((Scale.legal_pow 2).map ((d.app b).app z)))
set_option synthInstance.maxSize 2048 in
lemma click_comm (X Y Z:V.Flag):click X Y Z= click X Z Y:=by
 rw [click,click,Y.nd_comm Z,add_comm]
lemma click_anti (h:Y≤ X) (k:Z≤ T):
  click X Y T≤ click X Y Z:=by
 have p:=Flag.unitPt_mono h
 have q:=Flag.unitPt_mono k
 have l:=Y.unitPt.d_sort X.unitPt T.unitPt Z.unitPt
 rw [inf_eq_left.mpr p,sup_eq_right.mpr p,
   inf_eq_right.mpr q,sup_eq_left.mpr q] at l
 unfold click Flag.nd
 linear_combination l/ 2
lemma click_move (i:(OAI.NumberTheory.RankCircuits.HX.Obj.Iso V W)) (X Y Z):
  click (i.move X) (i.move Y) (i.move Z)= click X Y Z:=by
 simp only [click,i.nd_move]
lemma click_congr {X' Y' Z':V.Flag}
  (x:Unison X X') (y:Unison Y Y') (z:Unison Z Z')
  (p:Audible Y' X') (q:Audible Z' X'):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (click X Y Z) (click X' Y' Z'):=by
 unfold click
 rw [div_eq_mul_inv,div_eq_mul_inv]
 exact AlmostEq.mul_right (AlmostEq.sub (AlmostEq.add (x.sq y p.symm) (x.sq z q.symm))
  (y.sq z (p.trans q.symm))) (Grow.of_abs_le (by rw [abs_of_pos (by norm_num:(0:G.R)<2⁻¹),abs_one];norm_num))
structure Below (X Y Ys:V.Flag):Prop where
 le:Ys≤ X
 a:Audible Y X
 b:Audible Ys X
 low: ∃ Y',Unison Y Y'∧ Y'≤ Ys
lemma click_below {X' Ys Zs:V.Flag}
  (x:Unison X X') (y:Below X Y Ys) (z:Below X' Z Zs):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (click X Ys Zs) (click X Y Z):=by
 obtain ⟨Y',p,yp⟩:=y.low
 obtain ⟨Z',q,zq⟩:=z.low
 apply AlmostLE.trans (.of_le (click_anti y.le zq))
 rw [click_comm,click_comm X Y]
 apply AlmostLE.trans (AlmostEq.le (click_congr x (.refl _) (.refl _)
  (q.symm.audible.trans z.a) (y.b.trans x.audible)))
 apply AlmostLE.trans (.of_le (click_anti (zq.trans z.le) yp))
 exact AlmostEq.le (click_congr x.symm q.symm p.symm (z.a.trans x.symm.audible) y.a)
set_option synthInstance.maxSize 2048 in
def tilt (d:ℝ) (X:V.Flag):=X.shift (std (-d)) (G.mod_std _)
lemma legal_tilt (d:ℝ):
  Legal (fun V=> @tilt G _ C V d):=by
 refine legal_fun fun _ _ v=>plot_fun fun I r _ x=>?_
 exact (((HX.Obj.Flag.legal_shift.map (v.reindex r)).app x).app (legal_auto (std (-d)) I)).app
  (plot_proof fun _=>G.mod_std (-d))
set_option synthInstance.maxSize 2048 in
lemma Unison.tilt (p:Unison X Y) (d):Unison (tilt d X) (tilt d Y):=
 p.shift _ (G.mod_std _)
set_option synthInstance.maxSize 2048 in
lemma Audible.tilt (p:Audible X Y) (d):Audible (tilt d X) Y:=p.shift_left _ (grow_std _)
set_option synthInstance.maxSize 2048 in
lemma tilt_le {d} (p:X.Nudged Y (std d)):tilt d X≤ Y:=by
 have n:std (-d)= -std d:=std_neg d
 simpa only [tilt,n] using p.shift_le (G.mod_std d)
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
omit [PlaceAPI] in
lemma Collision.move_fixed {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
  {X:V.Flag} {a:V.Aut} (h:X.Via a.hom X):a• X= X:=by
 rw [Flag.smul_eq]
 apply HX.Obj.Flag.ext; intro t
 rw [Iso.cut_move]
 exact Sub.eq_of_le_of_dim_ge (h t) (a.dim_image _).ge
namespace Assembly.Cab
set_option synthInstance.maxSize 2048 in
lemma turn_across {s t:Slot} {f:(OAI.NumberTheory.RankCircuits.HX.Hom (z.main.X s) (z.main.X t))}
  (h:CabinLink z f) (w):Across f (F.turn s w) (F.turn t w):=
 h.swing F.torch _ _
variable {s:Slot} {p:HParam} {ε:(fixed ℝ)}
lemma turn_ramp (hs:z.main.Live s) (w):
  F.turn s w• z.main.rampX s= z.main.rampX s:=
 have k:=z.main.rampX_follows hs
 move_fixed (k.via k (fun r _=>
  Stairs.move_ker (F.turn_across (link_res z hs (s.thin_le r)) w).eq))
lemma base_neutral (h:Spot ε p s):
  gS.Tiny ((z.main.rampX s).pair (F.base ε p s)):=by
 rw [F.base_eq h.eps,Flag.pair_comm,Flag.scale_pair,Flag.pair_comm]
 have hs:=h.good
 have h0:pin.Tiny ((z.main.rampX s).pair (F.lamp s p)):=
  dawn_neutral (F.dawn_ret h.ns) (Slot.good37 hs (gS_brisk.le.trans brisk_pin.le))
 have l:=(VF.gS_brisk.le.trans VF.brisk_pin.le)
 rw [max_eq_left (B35.nonneg (h.eps.2.2.mono (gS_G z)) (inv_pos.mpr h.eps.1).le),
  Scale.R.val_mul,mul_comm]
 exact (h0.mono l).mul_mod (B35.resMod (gS_G z) h.eps.2.2)
lemma run_neutral (h:Spot ε p s) (w):
  gS.Tiny ((z.main.rampX s).npair ((F.stage ε p s).run w)):=by
 rw [Flag.npair_eq]
 change gS.Tiny ((((z.main.rampX s).pair (F.turn s w• F.base ε p s))/ _:z.main.G.R))
 rw [← F.turn_ramp (s:=s) (z.main.live (Slot.later35 h.good.1 (QS_strictMono.monotone (by decide:1000000≤200000000)))) w,Flag.smul_eq,Flag.smul_eq,
  Iso.pair_move]
 have room:=(F.venue h.good).toRoom
 rw [room.unit_eq,Scale.R.val_div,div_eq_mul_inv]
 exact (F.base_neutral h).mul_mod (Grow.inv_bounded room.lower)
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
namespace Collision
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open Matrix NSA.Pin21 NSA.HMatrix
variable {S A:NSA.Obj.{0}} [HIdx S]
variable {j:NSA.ShelfModel.Stage} {s t:Sample→ Type} {x:HP S A} {X:∀i,Port (s i) (t i)}
 {f:∀i,Fintype (s i)} {d:∀i,DecidableEq (s i)}
private lemma indices (a:Rep j S s):
  ∃ (r:Reidx j) (u:∀i,Fintype (s (r i))) (v:∀i,DecidableEq (s (r i))),
  Rep r.stage (idxFin (I:=S)) u∧Rep r.stage (idxDec (I:=S)) v:=by
 obtain ⟨r,_,u⟩:=(rep_FintObj a).exists_rep (idxFin (I:=S))
 obtain ⟨q,_,v⟩:=(rep_DecEqObj (a.reidx r)).exists_rep (idxDec (I:=S))
 exact ⟨r.comp q,_,_,u.reidx q,v⟩
private lemma rInf {P:zMat A} {M:∀i,Matrix (t i) (t i) ℤ} (a:Rep j S s) (b:Rep j A t)
  (p:Rep j x X) (q:Rep j P M):Rep j (hpInf x P) (fun i=>(X i).infM (M i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b) p) q)
private lemma rOne (a:Rep j S s) (u:Rep j (idxFin (I:=S)) f) (v:Rep j (idxDec (I:=S)) d):
  Rep j (1:zMat S) (fun i=> letI:=d i;(1:Matrix (s i) (s i) ℤ)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) u) v)
private lemma rMul {P Q:zMat S} {M N:∀i,Matrix (s i) (s i) ℤ} (a:Rep j S s) (u:Rep j (idxFin (I:=S)) f)
  (v:Rep j (idxDec (I:=S)) d) (p:Rep j P M) (q:Rep j Q N):
  Rep j (P*Q) (fun i=> letI:=f i;M i*N i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) a) a) u) v) p) q)
private lemma oneInf [HIdx A] (x:HP S A):hpInf x 1=1:=by
 obtain ⟨_,w,⟨⟨⟨_,a⟩,b⟩,p⟩⟩:=(ad (ad (ad start S) A) x).ok
 obtain ⟨r,F,D,u,v⟩:=indices a
 obtain ⟨q,G,E,l,m⟩:=indices (b.reidx r)
 have a:=(a.reidx r).reidx q
 have b:=(b.reidx r).reidx q
 have p:=(p.reidx r).reidx q
 have u:=u.reidx q
 have v:=v.reidx q
 refine ((rInf a b p (rOne b l m)).eq_iff (rOne a u v)).mpr (Filter.Eventually.of_forall ?_)
 intro i;letI:=D (q i);letI:=E i
 exact (w (r (q i))).2.vary_one
private lemma mulInf [HIdx A] (x:HP S A) (P Q:zMat A):hpInf x (P*Q)=hpInf x P*hpInf x Q:=by
 obtain ⟨_,w,⟨⟨⟨⟨⟨_,a⟩,b⟩,p⟩,k⟩,h⟩⟩:=(ad (ad (ad (ad (ad start S) A) x) P) Q).ok
 obtain ⟨r,F,D,u,v⟩:=indices a
 obtain ⟨q,G,E,l,m⟩:=indices (b.reidx r)
 have a:=(a.reidx r).reidx q
 have b:=(b.reidx r).reidx q
 have p:=(p.reidx r).reidx q
 have k:=(k.reidx r).reidx q
 have h:=(h.reidx r).reidx q
 have u:=u.reidx q
 have v:=v.reidx q
 refine ((rInf a b p (rMul b l m k h)).eq_iff
  (rMul a u v (rInf a b p k) (rInf a b p h))).mpr (Filter.Eventually.of_forall ?_)
 intro i;letI:=F (q i);letI:=G i
 exact (w (r (q i))).1.1.2.infM_mul _ _
end
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
theorem pass_fits (w:Bool):Pas.Fits (zRot (baton w)) (iid lane) (pass w):=by
 have e:hrotate (baton w) (iid lane)=pass w:=by
  apply arr_ext
  intro i
  rw [hrotate_apply,iid_apply]
  obtain ⟨t,N,h⟩:=exists_rep_hy Igneous.pencilWidthN
  have a:=rep_prod (rep_hfin h) (rep_std _ Bool)
  have b:Rep t (baton w) (fun j=>pairPerm (N:=N j) w):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
  have c:Rep t (pass w) (fun j (x:Fin (N j)×Bool)=>(x.1,w ^^ x.2)):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
  obtain ⟨r,x,k⟩:=a.exists_rep i
  have d:=a.reidx r
  exact (rep_hevalEq d d (b.reidx r) k).unique (rep_ieval d d (c.reidx r) k)
 rw [← e]
 exact fits_hrotate _ _
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
set_option synthInstance.maxSize 2048 in
@[simp] theorem pass_false:pass false= iid lane:=by
 refine (ask (ad start Igneous.pencilWidthN) _).use ?_
 rintro ⟨_,n⟩;funext i;simp
set_option synthInstance.maxSize 2048 in
theorem fits_marker (b) (d q j ε) (h:0< j∨ d.rank= true):
  Pas.Fits (zRot (baton b)) (marker d q j ε) (marker d q j ε):=by
 intro i k hk
 refine marker_independent _ _ _ h _ _ _ _ ?_
 have h1:k= pass b i:=by simpa using pass_fits b i k hk
 rw [h1]
 refine (ask (ad (ad start Igneous.pencilWidthN) i) _).use ?_
 rintro ⟨⟨_,n⟩,i⟩;rfl
set_option synthInstance.maxSize 2048 in
private theorem inf_square {S:NSA.Obj} [HIdx S] (x:HP S lane)
  (P:zMat lane) (h:P* P= 1):hpInf x P* hpInf x P= 1:=by
 rw [← mulInf x P P,h,oneInf]
private theorem rotOne54 {S:NSA.Obj} [HIdx S]:zRot (1:HPerm S)=1:=by
 refine (ask (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
 rintro ⟨⟨⟨_,S⟩,f⟩,d⟩;letI:DecidableEq S:=d;apply Matrix.ext;intro i j;exact (Matrix.one_apply (α:=ℤ) (i:=i) (j:=j)).symm
end Collision
namespace Assembly.Cab
open NSA.Pin21 hiding im ad ask
open NSA.Pin25 NSA.Transfer NSA.Transfer.Prog
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
set_option synthInstance.maxSize 2048 in
theorem batonZ_fit (b) (d q j ε) (h:0< j∨ d.rank= true):
  Pas.Fits (F.batonZ b) (F.word d q j ε) (F.word d q j ε):=
 (fits_marker b d q j ε h).inf F.air.mix
theorem batonZ_ht (b):zHt (F.batonZ b)= 0:=
 le_antisymm ((zHt_inf _ _).trans_eq (zHt_rot _)) (zHt_nonneg _)
set_option synthInstance.maxSize 2048 in
theorem batonZ_sq (b):F.batonZ b* F.batonZ b= 1:=by
 have h:=zRot_mul_inv (baton b)
 rw [show (baton b)⁻¹= baton b by
  refine (ask (ad start Igneous.pencilWidthN) _).use ?_
  rintro ⟨_,n⟩;rfl] at h
 exact inf_square _ _ h
set_option synthInstance.maxSize 2048 in
theorem batonMat_sq (b):F.batonMat b* F.batonMat b= 1:=by
 rw [batonMat,← z.hawser.map_mul,batonZ_sq,z.hawser.map_one]
theorem batonOk (b):Dye.Ok z (F.batonMat b):=
 ⟨z.hawser.ok _,le_antisymm ((z.hawser.ht _).trans_eq
   (by rw [F.batonZ_ht,zero_div])) (z.main.ht_nonneg _)⟩
set_option synthInstance.maxSize 2048 in
theorem batonMat_false:F.batonMat false= 1:=by
 have e:baton false= 1:=by
  refine (ask (ad start Igneous.pencilWidthN) _).use ?_
  rintro ⟨_,n⟩;apply Equiv.ext;intro i;change (i.1,false ^^ i.2)=i;simp
 rw [batonMat,batonZ,e,rotOne54,oneInf,z.hawser.map_one]
theorem ink_sq (χ):F.ink χ* F.ink χ= 1:=by
 rw [ink,Dye.mul,F.batonMat_sq,Dye.one]
set_option synthInstance.maxSize 2048 in
theorem ink_ready (χ):z.main.ReadyPilot (F.ink χ):=by
 refine ⟨?_,?_⟩
 · have h:=F.batonOk (active χ)
   unfold ink
   exact (z.main.priceB_le h.branch).trans (h.branch_ht.le.trans z.main.d.v_pos.le)
 · have e:=F.ink_sq χ
   intro σ
   revert e
   refine (liftC ((ask (ad (ad (ad (ad start z.main.k) z.main.L) (F.ink χ)) σ) (HFinite z.main.L)).keep z.main.finite) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,K⟩,L⟩,M⟩,σ⟩,f⟩ e
   letI:=f
   classical
   let:=Fintype.ofFinite L
   have i:=congrFun e σ
   simp only [Pi.mul_apply,Pi.one_apply] at i
   intro x y he
   have hx:=congrArg (M σ).mulVec he
   simpa only [Matrix.mulVec_mulVec,i,Matrix.one_mulVec] using hx
theorem ink_clear:F.ink Window.clear= 1:=by
 rw [ink,active_clear,F.batonMat_false,Dye.one]
theorem twist_hom {s} (hs:z.main.Live s) (χ):
  (F.twist χ s).hom= z.main.br s (F.ink χ):=
 z.main.pilot_hom hs (F.ink_ready χ)
set_option synthInstance.maxSize 2048 in
theorem twist_clear (s):F.twist Window.clear s= 1:=by
 by_cases hs:z.main.Live s
 · apply Iso.hom_injective
   rw [F.twist_hom hs,F.ink_clear,z.main.br_one hs]
   rfl
 · simp [twist,Station.pilot,hs]
set_option synthInstance.maxSize 2048 in
theorem twist_sq (χ s):F.twist χ s* F.twist χ s= 1:=by
 by_cases hs:z.main.Live s
 · apply Iso.hom_injective
   change (F.twist χ s).hom.comp (F.twist χ s).hom= Hom.id _
   have c:=(F.ink_ready χ).cheap
   rw [F.twist_hom hs,← z.main.br_mul hs c c,F.ink_sq,z.main.br_one hs]
 · simp [twist,Station.pilot,hs]
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glissando
open NSA Growth ScaleSeq Square HX HX.Obj Igneous VF Pas Tally
variable {z:Archive} {s:Slot} {p:HPrime} {r:(fixed ℝ)} {S:HFinset hPrimes}
open NSA.Pin21
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → much54, AlmostEq → eq54
private lemma rateLo54 (hr:PriceRate r):1≤r:=(one_le_pow₀ (N36.one _) (n:=18)).trans hr.1
private lemma ratePos54 (hr:PriceRate r):0<r:=zero_lt_one.trans_le (rateLo54 hr)
private lemma rateMod54 (hr:PriceRate r):pin.Mod r:=
 B35.down ((N36.mq (by decide:10000000≤30000000)).pow 20) (ratePos54 hr).le hr.2
private lemma share54 (hr:PriceRate r):pin.Mod (r/8):=
 B35.down (rateMod54 hr) (div_nonneg (ratePos54 hr).le (by norm_num))
  (div_le_self (ratePos54 hr).le (by norm_num))
private lemma frac54 (g:Scale) (p:HPrime):g.Mod (p.log/p.num):=
 g.mod_one.of_between (div_nonneg p.log_pos.le p.num_pos.le) ((div_le_one p.num_pos).mpr p.log_bounds.2)
private lemma packet54 (hp:InPacket p):pin.Mod p.num:=
 B35.down (N36.mq (by decide:10000003≤30000000)) p.num_pos.le hp.1.2
private lemma log54 (hp:InPacket p):pin.Mod p.log:=
 B35.down (packet54 hp) p.log_pos.le p.log_bounds.2
private lemma notTiny54 {g:Scale} {x:Hy ℝ} (hx:0<x) (k:g.Mod x⁻¹):¬g.Tiny x:=by
 intro t
 have w:=t.mul_mod k
 rw [mul_inv_cancel₀ hx.ne'] at w
 exact w (Grow.refl _)
private lemma floor54 {g:Scale} {x:Hy ℝ} (hx:0<x) (k:g.Mod x⁻¹):Grow g.v 1 x:=by
 have w:=Grow.mul k (Grow.refl x)
 rwa [inv_mul_cancel₀ hx.ne',one_mul] at w
private lemma near54 {g:Scale} {x y d:Hy ℝ} (hd:g.Tiny d) (l:x≤y) (u:y≤x+d):eq54 g.v y x:=by
 apply Grow.trans_much _ hd
 apply Grow.of_abs_le
 rw [abs_of_nonneg (sub_nonneg.mpr l)]
 exact (sub_le_iff_le_add'.mpr u).trans (le_abs_self _)
private lemma legalFrac54 (G:Scale):Legal (fun p:HPrime=>G.res (p.log/p.num)):=by
 refine Scale.legal_res_of_mod (f:=fun p:HPrime=>p.log/p.num) ?_ (frac54 G)
 refine legal_fun fun _ _ u=>?_
 have v:=Lift.plot_map (fun x:ℕ=>(x:ℝ)) (Lift.plot_map (fun x:Nat.Primes=>x.val) u)
 exact Lift.plot_map₂ (fun a b:ℝ=>a/b) (Lift.plot_map Real.log v) v
private lemma pu54 (z:Archive):pin≤z.main.u:=QS_strictMono.monotone (by decide:30000000≤200000000)
private lemma cap54 (z:Archive):BelowHorizon (z.main.n:Hy ℝ):=by
 rw [z.main_n,pencilWidthN_cast]
 exact Q_below _
private lemma tiny54 (z:Archive) {x:Hy ℝ} (m:z.main.u.Mod x):z.main.u.Tiny (x/pencilWidth):=by
 rw [div_eq_mul_inv,mul_comm]
 exact Scale.Tiny.mul_mod (B35.bigInv (fun e=>Q_gap (by decide:200000000<1000000000)
  (Grow.change e (QS_cmp 200000000).1))) m
private lemma lq54 (n:ℕ):pin.Mod (hlog (Q n)):=
 B35.down (N36.mq (by decide:0≤30000000)) (logQ_large n).1.le
  (K36.cap (K36.same _) (logQ_large n).2.2 (Q_pos _)).le
private lemma bill54 (hr:PriceRate r):pin.Mod (widthBill r):=(rateMod54 hr).mul (lq54 _)
section
variable (z r)
set_option synthInstance.maxSize 2048 in
def weight (p:HPrime):=(z.main.G.res) (r/8)* (z.main.G.res) (p.log/p.num)
theorem legal_weight:Legal (weight z r):=by
 exact legal_fun fun I _ u=>(Scale.legal_mul.map (legal_auto (z.main.G.res (r/8)) I)).app ((legalFrac54 z.main.G).map u)
set_option synthInstance.maxSize 2048 in
private lemma transfer_near {g G:Scale} {x y d:(fixed ℝ)} (gg:g≤ G)
  (hx:g.Mod x∧ OAI.NumberTheory.RankCircuits.Growth.Grow (g.v) (1) (x)) (hd:g.Tiny d)
  (hy:x≤ y∧ y≤ x+ d):
  G.res x≤ G.res y∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) (G.res y) (G.res x)∧ g.Mod y∧ OAI.NumberTheory.RankCircuits.Growth.Grow (g.v) (1) (y):=by
 have e:=near54 hd hy.1 hy.2
 have m:=B35.approx e hx.1
 refine ⟨B35.res (hx.1.mono gg) (m.mono gg) hy.1,
  ((Foam.Matches.of_res G _ (m.mono gg)).iff_aeq (Foam.Matches.of_res G _ (hx.1.mono gg))
   (Foam.Matches.of_res G _ (Scale.le_def.mp gg))).mpr e,m,?_⟩
 by_contra h
 have v:=Much.add (show much54 g.v (x-y) 1 from AlmostEq.symm e) (show much54 g.v y 1 from h)
 rw [sub_add_cancel] at v
 exact v hx.2
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
theorem fee_weight (hr:PriceRate r) (hp:InPacket p):
  let fee:=((z.main)).fare p (shallow r p)
  weight z r p≤ (z.main.G.res) fee∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (((z.main.G.res) pin.v)) ((z.main.G.res) fee) (weight z r p)∧
  pin.Mod fee∧ OAI.NumberTheory.RankCircuits.Growth.Grow (pin.v) (1) (fee):=by
 dsimp only [weight]
 have est:
   let fee:=((z.main)).fare p (shallow r p)
   let v:=(r/8)*(p.log/p.num)
   v≤ fee∧ fee≤ v+ p.log/ pencilWidth:=by
  let x:=r*pencilWidth/ (8*p.num)
  have h:x≤ shallow r p∧ (shallow r p:(fixed ℝ))≤ x+ 1:=by
   have t:=shallow_est r p
   have i:0≤x:=(div_pos (mul_pos (ratePos54 hr) Pas.K.p) (mul_pos (by norm_num) p.num_pos)).le
   simpa only [x,max_eq_left i] using t
  have k:0≤ p.log/ pencilWidth:=div_nonneg p.log_pos.le Pas.K.p.le
  have pn:pencilWidth≠ 0:=Pas.K.p.ne'
  have eq:r/8*(p.log/p.num)= x*(p.log/pencilWidth):=by
   dsimp [x]
   field_simp
  dsimp only
  rw [Params.fare,z.main_n,pencilWidthN_cast,hintCast_hnatCast,eq,mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_right h.1 k,(mul_le_mul_of_nonneg_right h.2 k).trans
   (by rw [add_mul,one_mul])⟩
 rw [← Scale.res_mul ((share54 hr).mono (pin_G z)) (frac54 z.main.G p)]
 refine transfer_near (pin_G z) ⟨(share54 hr).mul (frac54 _ _),?_⟩
  ((tiny54 z ((log54 hp).mono (pu54 z))).mono (pu54 z)) est
 apply floor54 (mul_pos (div_pos (ratePos54 hr) (by norm_num)) (div_pos p.log_pos p.num_pos))
 have a:pin.Mod r⁻¹:=B35.unit _ (inv_pos.mpr (ratePos54 hr)).le (inv_le_one_of_one_le₀ (rateLo54 hr))
 have b:pin.Mod p.log⁻¹:=B35.down (B35.twoMod _) (inv_pos.mpr p.log_pos).le
  ((inv_le_comm₀ p.log_pos zero_lt_two).mpr (by simpa only [one_div] using p.log_bounds.1))
 rw [mul_inv,inv_div,inv_div,div_eq_mul_inv,div_eq_mul_inv]
 exact ((show pin.Mod 8 by simpa using pin.mod_std 8).mul a).mul ((packet54 hp).mul b)
set_option synthInstance.maxSize 2048 in
theorem vault (hr:PriceRate r) (hs:s.Good gS) (hp:InPacket p):
  ((z.main)).Vaulted pin s p (shallow r p):=by
 have h:=fee_weight z r hr hp
 have gs:s.Good pin:=Slot.good37 hs (gS_brisk.le.trans brisk_pin.le)
 exact ⟨⟨pu54 z,gs.1,hp.has z,log54 hp,h.2.2.1,cap54 z⟩,gs,h.2.2.2⟩
set_option synthInstance.maxSize 2048 in
def pot (S) [((z.main)).G.Light S]:=Scale.sumOn S (weight z r)
set_option synthInstance.maxSize 2048 in
theorem pot_lower (hr:PriceRate r) (pool:Pool S) [((z.main)).G.Light S]:
   (z.main.G.res) (r/8)* ((z.main.G.res) packetLog/ 8)≤ pot z r S:=by
 refine (mul_le_mul_of_nonneg_left (pool.sum_weight z) (B35.nonneg ((share54 hr).mono (pin_G z)) (div_nonneg (ratePos54 hr).le (by norm_num)))).trans ?_
 unfold pot
 refine le_of_eq ?_
 rw [← Scale.sumOn_mul S]
 · rfl
 · exact legalFrac54 _
theorem card_mod (pool:Pool S):
  OAI.NumberTheory.RankCircuits.Growth.Grow (((z.main.G.res) pin.v)) ((z.main.G.res) (HFinset.card S)) (1):=by
 have b:(HFinset.card S:(fixed ℝ))≤ packetMax+1:=
  SQ.Setup.prime_count_bound _ (Q_pos 10000003).le fun _ hp=> (pool.inPacket hp).1.2
 have g:=pin_G z
 have u:pin.Mod (HFinset.card S):=B35.down ((N36.mq (by decide:10000003≤30000000)).add pin.mod_one) (trop_hnatCast _) b
 exact ((Foam.Matches.of_res _ _ (u.mono g)).iff_grow (Foam.Matches.one _)
  (Foam.Matches.of_res _ _ (Scale.le_def.mp g)) (fun t=>t (Grow.refl _))).mpr u
set_option synthInstance.maxSize 2048 in
theorem canon_on [PlaceAPI] (hp:InPacket p):z.fixture.base p= .canon:=by
 apply z.fixture.off_pool (hp.has z)
 intro bad
 have h:=hp.1.1.le.trans ((le_add_of_nonneg_right (z.main.k.diff_nonneg p)).trans (z.fixture.cap_at bad))
 have u:=(Z37.ss (Q_pos 10000003).le).symm.le.trans (pow_le_pow_left₀ (trop_hsqrt packetMax).1 h 2)
 exact (Q_large 10000003).2 (Grow.trans (K36.rise (Q_pos _).le u) (K36.pow z.fixture.cap_bounds.2 2))
set_option synthInstance.maxSize 2048 in
theorem backup (hr:PriceRate r) (hs:s.Good gS):
   ∃ e:(fixed ℕ),((z.main)).Room pin s ((z.main)).q e∧
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.u.v) (0+ ((z.main)).fare ((z.main)).q e) (widthBill r):=by
 let w:=widthBill r
 let a:=((z.main)).q.log/ ((z.main)).n
 have wp:0≤ w:=(mul_pos (ratePos54 hr) (logQ_large 10000001).1).le
 have ap:0< a:=div_pos z.main.q.log_pos Pas.K.p
 let e:=hnceil (w/a)
 have ce:w≤ (e:(fixed ℝ))*a∧ (e:(fixed ℝ))*a< w+ a:=by
   dsimp [e]
   revert wp ap
   refine (ask (ad (ad start w) a) _).use ?_
   rintro ⟨⟨_,w⟩,a⟩ wp ap
   change 0≤(w:ℝ) at wp
   change 0<(a:ℝ) at ap
   change w≤(⌈w/a⌉₊:ℝ)*a∧ (⌈w/a⌉₊:ℝ)*a<w+a
   exact ⟨(div_le_iff₀ ap).mp (Nat.le_ceil _),
    (lt_div_iff₀ ap).mp (by
     rw [add_div,div_self ap.ne']
     exact Nat.ceil_lt_add_one (by positivity))⟩
 have eq:((z.main)).fare ((z.main)).q e= (e:(fixed ℝ))* a:=by
   rw [Params.fare,hintCast_hnatCast,mul_div_assoc]
 have wm:pin.Mod w:=bill54 hr
 have small:z.main.q.log= std (Real.log z.E.ell.val):=by
   change HPrime.log (std z.E.ell)= _
   refine (ask start _).use ?_
   rintro _;rfl
 have l:pin.Mod z.main.q.log:=by rw [small];exact pin.mod_std _
 have tiny:z.main.u.Tiny a:=by
   unfold a
   rw [z.main_n,pencilWidthN_cast]
   exact tiny54 z (l.mono (pu54 z))
 have pe:=pu54 z
 have e1:=near54 tiny ce.1 ce.2.le
 refine ⟨e,⟨pe,(Slot.good37 hs (gS_brisk.le.trans brisk_pin.le)).1,z.main.q_mem,l,?_,cap54 z⟩,?_⟩
 · rw [eq]
   exact B35.approx (Scale.Tiny.mono e1 pe) wm
 rw [eq,zero_add]
 exact e1
end
variable (z) in
set_option synthInstance.maxSize 2048 in
def err:=2* (5* (z.main.G.res) (Q 10000000))* (4* |(z.main.G.res) amplitude|)^2
private lemma pass54 {G:Scale} {a b:G.R} {x y:Hy ℝ}
  (u:Foam.Matches a x) (v:Foam.Matches b y) (h:much54 2 x y) (p:¬G.Tiny y):much54 2 a b:=
 (u.iff_much v (Foam.Matches.ofNat _ 2) p).mpr h
private lemma above54 {G:Scale} {x:Hy ℝ} (p:1≤x):¬G.Tiny x:=
 notTiny54 (zero_lt_one.trans_le p) (B35.unit _ (inv_pos.mpr (zero_lt_one.trans_le p)).le (inv_le_one_of_one_le₀ p))
private lemma growth54 {i:ℕ} (n:ℕ):Grow (Q i) (n:Hy ℝ) 1:=by
 have k:Grow 2 (n:Hy ℝ) 1:=by simpa only [std_natCast] using grow_std (n:ℝ)
 exact k.weaken
private lemma expand54 {K:Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y:K} (p:0≤x) (e:x≤y):Grow 2 x y:=
 Grow.of_abs_le ((abs_of_nonneg p).le.trans (e.trans (le_abs_self _)))
private lemma arc54 (n:ℕ):8≤hlog (Q n):=by
 have h:=K36.cap (K36.pow (K36.same 2) 3) (logQ_large n).2.1 (logQ_large _).1
 norm_num at h
 exact h.le
set_option maxHeartbeats 900000 in
private lemma billGap54 (z:Archive) (hr:PriceRate r) {q:Hy ℝ}
   (hf:eq54 z.main.u.v (0+q) (widthBill r)):
   much54 2 (z.main.G.res q) (z.main.G.res (r/8)*z.main.G.res packetLog):=by
 rw [zero_add] at hf
 have w:1≤widthBill r:=one_le_mul_of_one_le_of_one_le (rateLo54 hr)
   (le_trans (by norm_num) (arc54 _))
 have qr:=B35.approx hf ((bill54 hr).mono (pu54 z))
 have g:=pin_G z
 apply pass54 (Foam.Matches.of_res _ _ (qr.mono z.main.ug35))
   ((Foam.Matches.of_res _ _ ((share54 hr).mono g)).mul (Foam.Matches.of_res _ _ ((lq54 10000003).mono g)))
 · have u:Grow 2 q (widthBill r):=by
    have h:Grow 2 (q-widthBill r) 1:=Grow.of_abs_le (Much.abs_lt hf).le
    have e:=(h.trans (expand54 zero_le_one w)).add (Grow.refl (widthBill r))
    rwa [sub_add_cancel] at e
   intro j
   have y:=(Grow.trans j u).mul (Grow.refl (8/r))
   have p:=ratePos54 hr
   rw [show r/8*packetLog*(8/r)=packetLog by field_simp,
    show widthBill r*(8/r)=8*hlog (Q 10000001) by unfold widthBill;field_simp] at y
   apply logQ_gap (by decide:10000001<10000003)
   refine Grow.trans (Grow.weaken y) ?_
   simpa only [one_mul] using Grow.mul (show Grow (hlog (Q 10000001)) 8 1 from by
    simpa only [show (2:Hy ℝ)^3=8 by norm_num] using (Grow.weaken (K36.pow (K36.same 2) 3) (g:=hlog (Q 10000001))))
    (Grow.base_of_le (y:=hlog (Q 10000001)) le_rfl)
 · apply above54
   rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num:(0:Hy ℝ)<8),one_mul]
   exact (arc54 _).trans (le_mul_of_one_le_left (logQ_large _).1.le (rateLo54 hr))
set_option maxHeartbeats 900000 in
private lemma cost54 (z:Archive):much54 2 (err z) (z.main.G.res (Q 10000000)^2):=by
 have d:=Foam.Matches.of_res z.main.G _ ((N36.mq (by decide:10000000≤30000000)).mono (pin_G z))
 have a:=Foam.Matches.of_res z.main.G _ ((N36.mq (by decide:1100≤1000000)).mono (gS_G z))
 apply pass54 (((Foam.Matches.ofNat _ 2).mul ((Foam.Matches.ofNat _ 5).mul d)).mul
  (((Foam.Matches.ofNat _ 4).mul a.abs).pow 2)) (d.pow 2) _ (above54 (one_le_pow₀ (N36.one _)))
 intro t
 have p:=Q_pos 10000000
 have h:=Grow.mul t (Grow.refl (Q 10000000)⁻¹)
 rw [show Q 10000000^2*(Q 10000000)⁻¹=Q 10000000 by field_simp,
  show 2*(5*Q 10000000)*(4*|Q 1100|)^2*(Q 10000000)⁻¹=2*(5:Hy ℝ)*(4*|Q 1100|)^2 by field_simp] at h
 apply Q_gap (by decide:1100<10000000)
 refine Grow.trans h.weaken ?_
 have u:Grow (Q 1100) |Q 1100| 1:=Grow.base_of_le (abs_abs _).le
 have e:Grow (Q 1100) (4*|Q 1100|) 1:=by simpa only [Nat.cast_ofNat,one_mul] using (growth54 (i:=1100) 4).mul u
 simpa only [Nat.cast_ofNat,one_mul] using
  ((growth54 (i:=1100) 2).mul (growth54 (i:=1100) 5)).mul (K36.pow e 2)
private theorem finish54 {K:Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {D N U L P E F:K} (d:1<D) (n:0<N) (v:1<D*N)
  (g:D^4≤U) (l:8≤L) (a:U*(L/8)≤P) (cost:much54 2 E (D^2)) (q:much54 2 F (U*L)):
  0<N∧ 1<P*N∧ much54 2 E (P*N)∧ much54 2 F P:=by
 have p:=zero_lt_one.trans d
 have r:0<U:=(pow_pos p 4).trans_le g
 have b:U≤P:=(le_mul_of_one_le_right r.le ((one_le_div (by norm_num:(0:K)<8)).mpr l)).trans a
 have e:D^2<P*N:=calc
  _≤D^3:=pow_le_pow_right₀ d.le (by decide)
  _<D^3*(D*N):=lt_mul_of_one_lt_right (pow_pos p 3) v
  _=D^4*N:=by ring
  _≤_:=mul_le_mul_of_nonneg_right (g.trans b) n.le
 refine ⟨n,lt_of_le_of_lt (one_le_pow₀ d.le) e,Much.trans_grow cost (expand54 (sq_nonneg _) e.le),
  Much.trans_grow q ?_⟩
 have h:Grow (2:K) 8 1:=by
  refine ⟨3,?_⟩
  norm_num
 have j:=h.mul (Grow.refl (U*(L/8)))
 rw [show (8:K)*(U*(L/8))=U*L by ring,one_mul] at j
 exact j.trans (expand54 (mul_nonneg r.le (div_nonneg (le_trans (by norm_num) l) (by norm_num))) a)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
theorem negligible (hs:s.Good gS) (hr:PriceRate r) (pool:Pool S)
  [((z.main)).G.Light S] {qfee}
  (hf:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.u.v) (0+ qfee) (widthBill r)):
  let P:=pot z r S
  0< (z.main.G.res) s.nu∧ 1< P* (z.main.G.res) s.nu∧
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (err z) (P* (z.main.G.res) s.nu)∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((z.main.G.res) qfee) (P):=by
 have g:=gS_G z
 have d:=Foam.Matches.of_res z.main.G _ ((N36.mq (by decide:10000000≤30000000)).mono (pin_G z))
 have n:=Foam.Matches.of_res z.main.G _ ((Slot.nu35 hs.1).mono g)
 have p:=Q_pos 10000000
 have ni:=(Slot.miNu37 hs).mono g
 have v:much54 2 (1:z.main.G.R) (z.main.G.res (Q 10000000)*z.main.G.res s.nu):=by
  apply pass54 (Foam.Matches.one _) (d.mul n)
  · intro h
    have l:=(B35.unif h gS).mul (Slot.miNu37 hs)
    rw [mul_inv_cancel_right₀ s.nu_pos.ne'] at l
    exact Q_gap (by decide:1000000<10000000) (Grow.change l (QS_cmp _).1)
  · apply notTiny54 (mul_pos p s.nu_pos)
    rw [mul_inv]
    exact (B35.unit _ (inv_pos.mpr p).le (inv_le_one_of_one_le₀ (N36.one _))).mul ni
 have np:0<z.main.G.res s.nu:=by
  apply lt_of_le_of_ne (B35.nonneg n.mod s.nu_pos.le)
  intro b
  rw [←b,mul_zero] at v
  exact v (Grow.zero _)
 have l:8≤z.main.G.res packetLog:=by
  rw [←Scale.res_ofNat (G:=z.main.G) 8]
  exact B35.res (by simpa using z.main.G.mod_std 8) ((lq54 _).mono (pin_G z)) (arc54 _)
 have dp:=B35.nonneg d.mod p.le
 have h:much54 2 (1:z.main.G.R) (z.main.G.res (Q 10000000)):=
  pass54 (Foam.Matches.one _) d (Q_large _).2 (above54 (N36.one _))
 have e:z.main.G.res (Q 10000000)^4≤z.main.G.res (r/8):=by
  rw [←Scale.res_pow d.mod]
  apply B35.res (d.mod.pow 4) ((share54 hr).mono (pin_G z))
  rw [le_div_iff₀ (by norm_num:(0:Hy ℝ)<8)]
  have t:8≤Q 10000000:=by
    have m:=(K36.cap (K36.pow (K36.same 2) 3) (Q_large 10000000).2 p).le
    norm_num at m
    exact m
  exact (mul_le_mul_of_nonneg_left t (pow_nonneg p.le 4)).trans (by
    rw [←pow_succ]
    exact (pow_le_pow_right₀ (N36.one _) (by decide:5≤18)).trans hr.1)
 exact finish54 (by simpa only [abs_one,abs_of_nonneg dp] using h.abs_lt) np
  (by simpa only [abs_one,abs_of_nonneg (mul_nonneg dp np.le)] using v.abs_lt)
  e l (pot_lower z r hr pool) (cost54 z) (billGap54 z hr hf)
set_option synthInstance.maxSize 2048 in
private theorem via {G:Scale} {x:(fixed ℝ)} (hx:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (x) (1)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (G.res x) (1):=by
 have m:G.Mod x:=Grow.weaken (AlmostEq.bounded hx (Grow.refl _))
 exact ((Foam.Matches.of_res _ _ m).iff_aeq (Foam.Matches.one _) (Foam.Matches.ofNat _ 2)).mpr hx
variable (z) in
set_option synthInstance.maxSize 2048 in
theorem squeeze (hs:s.Good gS) (thin:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (s.ell) (1)) {v}
  (va:s.a≤ v) (vb:v≤ s.b):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) ((z.main.G.res) v⁻¹* (z.main.G.res) s.mu/ (z.main.G.res) s.nu) (1):=by
 obtain ⟨vm,mm,nm,pos⟩:
   ((z.main)).G.Mod v⁻¹∧ ((z.main)).G.Mod s.mu∧ ((z.main)).G.Mod s.nu∧ ¬((z.main)).G.Tiny s.nu:=by
  have t:=Slot.good37 hs (gS_G z)
  exact ⟨B35.down t.1.2.1 (inv_pos.mpr (s.a_pos.trans_le va)).le (inv_anti₀ s.a_pos va),
   Slot.mu35 t.1,Slot.nu35 t.1,notTiny54 s.nu_pos (Slot.miNu37 t)⟩
 rw [← Scale.res_mul vm mm,← Scale.res_div (vm.mul mm) nm pos,← div_eq_inv_mul]
 apply via
 have a:=s.a_pos
 have l:=s.nu_bounds
 have n:=s.nu_pos
 have m:=s.mu_pos
 have eq:(s.mu/ s.a- s.mu/ s.b)/ s.nu= s.ell:=by
  apply (div_eq_iff n.ne').mpr
  rw [Slot.mu,Slot.nu]
  ring
 have bd: |s.mu/ v/ s.nu- 1| ≤ s.ell:=by
  have av:s.mu/ v≤ s.mu/ s.a:=div_le_div_of_nonneg_left m.le a va
  have bv:s.mu/ s.b≤ s.mu/ v:=div_le_div_of_nonneg_left m.le (a.trans_le va) vb
  rw [←eq,← div_self n.ne',←sub_div,abs_div,abs_of_pos n]
  refine div_le_div_of_nonneg_right ?_ n.le
  exact abs_le.mpr ⟨by linarith only [av,bv,l.1,l.2],by linarith only [av,bv,l.1,l.2]⟩
 exact Grow.trans_much (Grow.of_abs_le (bd.trans (le_abs_self _))) thin
end OAI.NumberTheory.RankCircuits.Glissando
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Room
open NSA Growth Pas HX HX.Obj
variable {z:Station} {g:Scale} {s:Slot} {p:HPrime} {e:(fixed ℕ)}
variable (h:z.Room g s p e)
include h
set_option synthInstance.maxSize 2048 in
lemma kernel (a):((z.vl s p e)).ker≤ (((z.vl s p e)).comp ((z.radY s p Mode.canon) a)).ker:=by
 rw [vl_ker]
 intro s' x hx
 obtain ⟨y,rfl⟩:=Hom.mem_range.mp hx
 rw [Hom.mem_ker,Hom.comp_apply,← Hom.comp_apply ((z.radY s p Mode.canon) a),
  z.radY_powY h.live h.hp z.valid_canon,Hom.comp_apply,← Hom.mem_ker,vl_ker]
 exact Hom.mem_range.mpr ⟨_,rfl⟩
set_option synthInstance.maxSize 2048 in
def circle:RadialView (z.vault s p e):=
 fun a=> ((z.vl s p e)).epiDesc _ (z.vl_surjective ..) (h.kernel a)
set_option synthInstance.maxSize 2048 in
theorem legal_circle:Legal h.circle:=by
 unfold circle
 apply legal_fun
 intro I x hx
 have a:=legal_auto (z.Y s p Mode.canon) I
 have b:=legal_auto (z.vault s p e) I
 have f:=legal_auto (z.vl s p e) I
 have l:=(((z.legal_radY.map (legal_auto s I)).app (legal_auto p I)).app
  (legal_auto Mode.canon I)).app hx
 have d:=((((Hom.legal_comp.map a).app a).app b).app f).app l
 exact ((((((Hom.legal_epiDesc.map a).app b).app b).app f).app d).app
  (plot_proof fun _=>z.vl_surjective s p e)).app (plot_proof fun i=>h.kernel (x i))
set_option synthInstance.maxSize 2048 in
lemma through (a):(h.circle a).comp (z.vl s p e)= ((z.vl s p e)).comp ((z.radY s p Mode.canon) a):=by
 apply Hom.ext; intro x; rw [circle,Hom.comp_apply,Hom.epiDesc_spec]
set_option synthInstance.maxSize 2048 in
lemma slice_through (a b):(h.circle.slice a b).comp (z.vl s p e)= ((z.vl s p e)).comp (((z.radY s p Mode.canon)).slice a b):=by
 apply Hom.ext; intro x
 simp only [RadialView.slice,Hom.comp_apply,Hom.sub_apply,Hom.apply_sub]
 rw [← Hom.comp_apply,h.through,Hom.comp_apply,
  ← Hom.comp_apply (h.circle a),h.through,Hom.comp_apply]
lemma circle_on:h.circle.On s.a s.b where
 legal:=h.legal_circle
 comp x y:=right_epi (z.vl_surjective s p e) (by
  rw [Hom.comp_assoc,h.through,← Hom.comp_assoc,h.through,Hom.comp_assoc,h.model.hot.comp,h.through])
 left:=right_epi (z.vl_surjective s p e) (by rw [h.through,h.model.hot.left]; apply Hom.ext; intro x; simp)
 right:=right_epi (z.vl_surjective s p e) (by rw [h.through,h.model.hot.right]; simp)
lemma fired {X} (hx:SheetStable g X):
  h.circle.Fired g (z.engrave s p e X) where
 fits:=z.engrave_fits s e h.hp hx.fits
 split t a:=by
  rw [z.cut_engrave _ _ h.hp,etch,← Hom.image_comp,h.through,Hom.image_comp]
  exact LeAt.trans (.of_le (((z.vl s p e)).image_mono (h.model.cut ..)))
   (h.inclusion ((hx.stable t).split a))
end OAI.NumberTheory.RankCircuits.Square.Station.Room
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj
namespace HX
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} [C.Rolls] {X Y Z:C.Obj} {B:G.R}
set_option synthInstance.maxSize 2048 in
def Obj.Flag.Settled (B:G.R) (A:X.Flag):Prop:=
 ∀ t,∃ n,(A.cut t).Free B n
variable {A D:X.Flag}
set_option synthInstance.maxSize 2048 in
theorem Obj.Flag.Settled.smul (a:A.Settled B) (f:X.Aut):
  (f• A).Settled B:=by
 intro t
 obtain ⟨n,h⟩:=a t
 exact ⟨n,(Sub.free_image_iff f.injective).mpr h⟩
namespace Hom
omit [C.Rolls] in
set_option synthInstance.maxSize 2048 in
lemma energy_nonneg (f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)) (A D:X.Flag):0≤ f.energy A D:=
 Flag.chordSq_nonneg ..
omit [C.Rolls] in
private theorem pond54 {κD:HX.Sig G} {J:HX G κD} {T:J.Obj} {R S:T.Flag} {a b:G.R}
   (h:∀ t u,a*(A.cut t).leak (D.cut u)≤b*(R.cut t).leak (S.cut u)):
   a*A.pondSq D≤b*R.pondSq S:=by
 unfold Obj.Flag.pondSq Obj.Flag.bleed
 rw [← Piece.integral_smul,← Piece.integral_smul]
 apply Piece.integral_le
 intro t
 rw [Piece.smul_val,Piece.smul_val,Obj.Flag.pond_val,Obj.Flag.pond_val,
   ← Piece.integral_smul,← Piece.integral_smul]
 apply Piece.integral_le
 intro u
 rw [Piece.smul_val,Piece.smul_val,Obj.Flag.stainRow_val,Obj.Flag.stainRow_val,
   Obj.Flag.stain_id,Obj.Flag.stain_id]
 split
 · rw [mul_left_comm a,mul_left_comm b]
   exact mul_le_mul_of_nonneg_left (h _ _) zero_le_two
 · simp
variable {s t m:G.R}
set_option synthInstance.maxSize 2048 in
theorem energy_roll (hx:X.Free B m) (s₀:0≤ s) (st:s≤ t) (tb:t≤ B)
   (a:A.Settled B) (d:D.Settled B):
   t* (X.rollIm s).proj.energy A D≤ s* (X.rollIm t).proj.energy A D:=by
 unfold energy Obj.Flag.chordSq
 rw [mul_add,mul_add]
 refine add_le_add (pond54 ?_) (pond54 ?_)
 · intro x y
   obtain ⟨n,v⟩:=d y
   rw [leak_shadow,leak_shadow]
   exact Pas.Depth.bar_leak_ratio hx s₀ st tb
    (X.rollIm s).proj_ker (X.rollIm t).proj_ker (A.cut x) v
 · intro x y
   obtain ⟨n,u⟩:=a y
   rw [leak_shadow,leak_shadow]
   exact Pas.Depth.bar_leak_ratio hx s₀ st tb
    (X.rollIm s).proj_ker (X.rollIm t).proj_ker (D.cut x) u
theorem energy_bar {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {g:(OAI.NumberTheory.RankCircuits.HX.Hom X Z)}
   (hx:X.Free B m) (s₀:0≤ s) (tb:t≤ B)
   (a:A.Settled B) (d:D.Settled B)
   (hf:X.rollIm s≤ f.ker) (hg:g.ker≤ X.rollIm t) (mono:g.ker≤ f.ker):
   t* f.energy A D≤ s* g.energy A D:=by
 rcases le_total t s with h|h
 · exact mul_le_mul h (energy_le mono ..) (energy_nonneg ..) s₀
 calc
   _≤ t* (X.rollIm s).proj.energy A D:=mul_le_mul_of_nonneg_left
    (energy_le (((X.rollIm s).proj_ker.le).trans hf) ..) (s₀.trans h)
   _≤ _:=(energy_roll hx s₀ h tb a d).trans
    (mul_le_mul_of_nonneg_left (energy_le (hg.trans (X.rollIm t).proj_ker.ge) ..) s₀)
end Hom
end HX
namespace Square.Params.Pairing
variable {z:Station} {s t t':Slot} {p:HPrime} {k:(fixed ℕ)}
variable (h:z.Pairing s t p k)
include h
lemma settled (A:(z.X s).Flag):
  (z.dyHome s p .canon A).Settled z.B:=by
 intro x; rw [z.cut_dyHome _ h.has]
 exact ⟨_,(z.barModel s h.has .canon).free _⟩
set_option maxHeartbeats 480000 in
lemma energy_low (A D:(z.X s).Flag):
   (z.lo s t p).energy (z.dyHome s p .canon A) (z.dyHome s p .canon D)≤
    z.G.res (hitDepth s t p)* A.chordSq D:=by
 unfold Hom.energy Obj.Flag.chordSq
 rw [← one_mul (_+_),mul_add,mul_add]
 refine add_le_add (Hom.pond54 ?_) (Hom.pond54 ?_)
 · intro x y
   rw [one_mul,Hom.leak_shadow,z.cut_dyHome _ h.has,z.cut_dyHome _ h.has]
   exact h.lowProjection.lip (z.barModel s h.has .canon) (A.cut x) (D.cut y)
 · intro x y
   rw [one_mul,Hom.leak_shadow,z.cut_dyHome _ h.has,z.cut_dyHome _ h.has]
   exact h.lowProjection.lip (z.barModel s h.has .canon) (D.cut x) (A.cut y)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
lemma energy_thick (h':z.Pairing s t' p k) (le:t≤ t')
  {A D:(z.Y s p .canon).Flag} (a:A.Settled z.B) (d:D.Settled z.B):
  z.G.res (hitDepth' s t' p)* (z.lo s t p).energy A D≤
    z.G.res (hitDepth s t p)* (z.lo s t' p).energy A D:=by
 refine Hom.energy_bar (z.barModel s h.has .canon).ambient h.lowProjection.depth_nonneg
  (by
    have r:=B35.down h'.high.mod.2.1 (inv_pos.mpr t'.b_pos).le
     ((inv_le_inv₀ t'.b_pos t'.a_pos).mpr t'.lt.le)
    have m:=((h'.high.mod.2.2.sub h.low.mod.2.2).mul
     ((z.log_mod p h.has).mono z.gaps_d.1.le)).mul r
    rw [hitDepth',div_eq_mul_inv]
    exact B35.res (m.mono z.dg35) (z.on_r.2.mono (z.on_h.2.le.trans z.on_G.2.1.le))
     (B35.far m z.gaps_d.2 z.gaps.2.2.1).le)
  a d (z.le_lo_ker h) (z.lo_ker_le h') ?_
 have e:=(z.focus_comm h' le_rfl le h).1
 rw [z.resY_self h.low h.has z.valid_canon,Hom.comp_id] at e
 intro i x hx
 rw [← e,Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
end Square.Params.Pairing
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
variable [PlaceAPI] {z:Archive} {s:Slot}
private lemma qgrow54 {i j:ℕ} (u:i≤j):Grow (Q j) (Q i) 1:=
 Grow.base_of_le ((abs_of_pos (Q_pos i)).le.trans ((Q_strictMono.monotone u).trans (le_abs_self _)))
private lemma qres54 (z:Archive) {i j:ℕ} (u:i≤j) (v:j≤1000000):
  Grow (z.main.G.res (Q j)) (z.main.G.res (Q i)) 1:=
 ((Foam.Matches.of_res _ _ ((N36.mq (u.trans v)).mono (gS_G z))).iff_grow (Foam.Matches.one _)
  (Foam.Matches.of_res _ _ ((N36.mq v).mono (gS_G z))) (fun p=>p (Grow.refl _))).mpr (qgrow54 u)
private lemma jet54 {k:Hy ℤ} (e:Grow pasFuel (k:Hy ℝ) shearBase):Jet k:=by
 have m:=e.mul (Grow.refl shearBase⁻¹)
 rw [mul_inv_cancel₀ Pas.K.s.ne'] at m
 have r:Grow pasFuel |(k:Hy ℝ)*shearBase⁻¹| 1:=Grow.trans (Grow.of_abs_le (abs_abs _).le) m
 have h:=(K36.cap r (Q_gap (by decide:25000000<26000000)) (Q_pos _)).le
 rw [abs_mul,abs_of_pos (inv_pos.mpr Pas.K.s),←div_eq_mul_inv,div_le_iff₀ Pas.K.s,mul_comm (Q 26000000)] at h
 exact h
private lemma live54 (z:Archive) (hs:s.Good gS):z.main.Live s:=
 z.main.live (Slot.later35 hs.1 (QS_strictMono.monotone (by decide:1000000≤200000000)))
namespace Igneous.Freeze.Torch
variable (T:Torch z)
set_option synthInstance.maxSize 2048 in
lemma spray_mist (hs:z.main.Live s) {Y:(z.main.X s).Flag} (hy:Loft Y)
  {u v} (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((T.reef hs).spray Y.unitPt u v).val) (drip)):
  Mist (z.main.G.res (Q 1600)) (T.cold s (plain z u)• Y) (T.cold s (plain z v)• Y):=by
 apply Mist.of_d₁ (Q_strictMono.monotone (by decide:1300≤1600)) ((N36.mq (by decide:1600≤1000000)).mono (gS_G z)) (hy.move _) (hy.move _)
 rw [Flag.nd₁,unit_smul,unit_smul]
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((z.main.G.res (Q 1600))) (((T.reef hs).act u Y.unitPt).d₁ ((T.reef hs).act v Y.unitPt)) (1)
 rw [Reef.d₁_eq]
 apply (((Foam.Matches.ofNat _ 2).mul (Foam.Matches.of_val _ _)).iff_much (Foam.Matches.one _)
  (Foam.Matches.of_res _ _ ((N36.mq (by decide:1600≤1000000)).mono (gS_G z))) (fun p=>p (Grow.refl _))).mpr
 refine Grow.trans_much ?_ (K36.inv (Q_gap (by decide:1600<1700)))
 exact Grow.trans (by simpa only [one_mul] using (Grow.weaken B35.twice (g:=Q 1600)).mul (Grow.refl ((T.reef hs).spray Y.unitPt u v).val)) (Grow.of_abs_le h.abs_lt.le)
omit [PlaceAPI] in
lemma mast_const (s:Slot) (k:(fixed ℤ)):
  T.mast s (iconst _ k)= T.cold s (plain z (T.badge k)):=by
 change T.cold s (uniform (T.flag _))= _
 apply congrArg (T.cold s)
 apply congrArg uniform
 exact arr_ext fun i=>by rw [T.flag_badge,iconst_apply,steady_apply]
set_option synthInstance.maxSize 2048 in
lemma slip_mast (hs:z.main.Live s) {Y:(z.main.X s).Flag} (hy:Linen (z.helm s) Y)
  (h:(T.reef hs).Banked T Y.unitPt):
  Pas.Slip (z.main.G.res (Q 1600)) (T.mast s) Y:=by
 intro k l hk hl
 have t:=(T.trio hs).mast
 apply (hy.ramp.smul ((t.route hk).mul (t.route hl))).mist
  (hy.ramp.smul (t.route (hk.add hl))) (qres54 z (by decide) le_rfl)
 intro i
 have u:Jet (k i):=jet54 (hk i)
 have v:Jet (l i):=jet54 (hl i)
 have w:Jet (k i+l i):=by apply jet54;rw [hintCast_add];exact (hk i).add (hl i)
 rw [Arr.add_apply,mast_const,mast_const,mast_const]
 unfold badge
 rw [← T.cold_plain_mul hs (T.high.buoy u) (T.high.buoy v)]
 exact T.spray_mist hs hy.toLoft (h.badge_add u v w)
end Igneous.Freeze.Torch
namespace Assembly.Cab
variable (F:Cab z) {p:HParam}
lemma lamp_slip (hs:s.Good gS) (hp:NS p):
  Pas.Slip (z.main.G.res (Q 1600)) (F.torch.mast s) (F.lamp s p):=
 F.torch.slip_mast (live54 z hs) (F.lamp_linen (Slot.good37 hs (gS_brisk.le.trans brisk_pin.le)) hp)
  ((F.beacon hs).banked _ (p.ns_dome _ hp))
lemma lamp_skid (hs:s.Good gS) (hp:NS p):
  Skid (z.main.G.res (Q 1600)) (z.helm s) (F.torch.gun s) (F.lamp s p):=
 (F.torch.trio (live54 z hs)).skid (F.lamp_linen (Slot.good37 hs (gS_brisk.le.trans brisk_pin.le)) hp) (qres54 z (by decide) le_rfl) (F.lamp_slip hs hp)
set_option synthInstance.maxSize 2048 in
lemma ready_glide {x:(fixed ℝ)} (hx:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (x) (1)):
  Ready F.air.home (tickMany (iconst _ x)):=by
 apply Ready.tick vol_volLong (.const ..)
 intro; rw [iconst_apply]; exact hx
private lemma long54:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Q 1000000) 1 (volLong:Hy ℝ):=by
 rw [volLong_real]
 exact Much.trans_grow (Q_gap (by decide:1000000<1000000000))
  (K36.rise Pas.K.p.le (le_mul_of_one_le_right Pas.K.p.le (Pas.K.bp _)))
private lemma small54:Grow pasFuel ((volLong:Hy ℝ)*Pas.tick) 1:=by
 have d:=K36.floor Pas.K.p (zero_lt_one.trans_le (Pas.K.bp 22)) Pas.K.limit drive_round
 have e:Pas.tick≤pencilWidth⁻¹:=(K36.tick Pas.K.p (Pas.K.bp _) Pas.K.s d).2.1
 have k:=Grow.mul vol_volLong (K36.rise (g:=pasFuel) Pas.tick_pos.le e)
 rwa [mul_inv_cancel₀ Pas.K.p.ne'] at k
lemma skid_glide (hs:s.Good gS) (hp:NS p)
  {x y w:(fixed ℝ)} (hx:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (x) (1)) (hy:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (y) (1))
  (hw:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Q 1000000) (x+y-w) (volLong*Pas.tick)):
  Mist (z.main.G.res (Q 1600)) (F.glide s x• F.move s y p) (F.move s w p):=by
 rw [move,← mul_smul]
 exact (F.lamp_skid hs hp).glide_approx_add (F.ready_glide hx) (F.ready_glide hy)
  (F.ready_glide (by
    have v:=Grow.trans (Grow.of_abs_le hw.abs_lt.le) small54
    have k:=(hx.add hy).add (Grow.trans (Grow.of_abs_le (abs_neg (x+y-w)).le) v)
    rwa [← sub_eq_add_neg,sub_sub_cancel] at k)) long54
  (fun i=> by simpa only [iconst_apply] using hw)
lemma lamp_compose {x y:(fixed ℝ)}
  (hs:s.Good gS) (hp:NS p)
  (hx:OAI.NumberTheory.RankCircuits.Growth.Grow (Q 20000000) (x) (1)) (hy:OAI.NumberTheory.RankCircuits.Growth.Grow (Q 20000000) (y) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (z.main.G.res (Q 1300)) ((F.glide s x• F.move s y p).nd (F.move s (x+y) p)) (1):=
 (F.skid_glide hs hp (Grow.change hx (qgrow54 (by decide:20000000≤25000000)))
  (Grow.change hy (qgrow54 (by decide:20000000≤25000000))) (w:=x+y) (by
   rw [sub_self]
   intro h
   obtain ⟨i,k⟩:=h
   rw [abs_zero,mul_zero] at k
   exact (abs_pos.mpr (mul_ne_zero long54.nonzero Pas.tick_pos.ne')).not_ge k)).mono
  (qres54 z (by decide) (by decide))
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open Tally
open NSA Growth HX HX.Obj
variable {z:Station} {L H:Slot} {p:HPrime}
variable (z L H) in
set_option synthInstance.maxSize 2048 in
theorem sum_hitIdx (f:HPrime→ z.G.R) (hf:Legal f:=by solve_by_elim [legal_auto]):
  Scale.sum (fun i:z.hitIdx L H=> f (ival i))= Scale.sumOn (z.hits L H) f:=by
 have:=z.G.small_hFinite (z.hitIdx L H)
 exact Scale.sumOn_bij ival HMeasure.legal_ival (fun x _=> z.mem_hits_ival x)
  (fun _ _ _ _=> ival_inj)
  (fun i hi=> ⟨isub i (HFinset.mem_pred.mpr hi),HFinset.mem_univ _,ival_isub ..⟩)
  hf (fun _ _=> rfl)
private theorem ldim54 (z:Station) (L H:Slot):Legal (fun p=>(z.lensObj .lo L H p).dim):=
 legal_fun fun I p w=>HX.Obj.legal_dim.map
  ((((z.legal_lensObj .lo).map (legal_auto L I)).app (legal_auto H I)).app w)
private lemma dlt54 (z:Station):z.d< z.G:=
 lt_of_lt_of_le (show z.d< z.r by by_contra! u;exact z.gaps_d.2 (z.on_r.2.mono u)) z.rG.le
private theorem mn54 (z:Station):z.G.Mod z.G.v⁻¹:=
 B35.down z.G.mod_one (inv_pos.mpr z.G.v_pos).le
  (inv_le_one_of_one_le₀ (one_le_two.trans z.G.two_le))
private lemma unit54 (z:Station) {x:Hy ℝ} (h:0<x) (m:z.d.Mod x) (n:z.d.Mod x⁻¹):
  z.G.res z.G.v⁻¹≤ z.G.res x:=by
 apply (Scale.res_le_iff (mn54 z) (m.mono z.dg35)).mpr
 apply B35.le
 rw [inv_le_comm₀ z.G.v_pos h]
 exact (B35.far n (Scale.lt_def.mp (dlt54 z)) z.G.v_pos).le
variable (z L H) in
theorem dim_pool:
  (z.pool L H).dim= Scale.sumOn (z.hits L H) (fun p=> (z.lensObj .lo L H p).dim):=by
 have v:Legal (fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i)):=legal_fun fun I i h=>
  ((((z.legal_lensObj .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h))
 rw [dim_pi (fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i)) v]
 exact z.sum_hitIdx L H (fun p=> (z.lensObj .lo L H p).dim) (ldim54 z L H)
namespace PoolCross
variable (c:z.PoolCross L H)
include c
theorem dim_pool_estimate:
  OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((z.pool L H).dim.val- hitVolume L H) (hitVolume L H* HitSide.lo.error L H):=by
 rw [z.dim_pool]
 exact c.volume_total
set_option synthInstance.maxSize 2048 in
theorem pool_unit:(z.pool L H).volumeUnit= (z.pool L H).dim:=by
 apply volumeUnit_eq
 have p:0<hitVolume L H:=mul_pos L.nu_pos H.mu_pos
 have m:=Grow.trans_much (c.dim_pool_estimate) (by
  intro t
  have a:=Grow.mul t (Grow.refl (hitVolume L H)⁻¹)
  rw [mul_inv_cancel₀ p.ne',mul_right_comm,mul_inv_cancel₀ p.ne',one_mul] at a
  exact c.small a:Growth.Much 2 (hitVolume L H*HitSide.lo.error L H) (hitVolume L H))
 have a:=((show Growth.Grow 2 (2*((z.pool L H).dim.val-hitVolume L H))
   ((z.pool L H).dim.val-hitVolume L H) by
   simpa only [one_mul] using B35.twice.mul (Grow.refl ((z.pool L H).dim.val-hitVolume L H))).trans_much m).abs_lt
 rw [abs_of_pos p] at a
 have x:0<hitVolume L H/2:=half_pos p
 have k:=unit54 z x (B35.down c.vol_regular.1 x.le (half_le_self p.le))
  (by rw [inv_div,div_eq_mul_inv];exact (B35.twoMod z.d).mul c.vol_regular.2)
 apply k.trans
 rw [←Scale.res_val (z.pool L H).dim]
 exact B35.res (B35.down (c.vol_regular.1.mono z.dg35) x.le (half_le_self p.le))
  (z.pool L H).dim.mod (by linarith only [(abs_lt.mp a).1])
set_option synthInstance.maxSize 2048 in
theorem dim_pool_pos:0< (z.pool L H).dim:=c.pool_unit ▸ volumeUnit_pos _
theorem exists_hit: ∃ p,p∈ z.hits L H:=by
 by_contra! no
 have d:=c.dim_pool_pos
 rw [z.dim_pool] at d
 apply d.ne'
 rw [Scale.sumOn_congr _ (ldim54 z L H) (legalK (0:z.G.R)) (fun p hp=>(no p hp).elim),
  Scale.sumOn_const,mul_zero]
set_option synthInstance.maxSize 2048 in
theorem low_dim:(z.X L).volumeUnit= (z.X L).dim:=by
 apply volumeUnit_eq; rw [z.dim_X c.low];exact unit54 z L.mu_pos (Slot.mu35 c.low.mod) (Slot.miMu37 c.goodSlots.1)
set_option synthInstance.maxSize 2048 in
theorem high_dim:(z.X H).volumeUnit= (z.X H).dim:=by
 apply volumeUnit_eq; rw [z.dim_X c.high];exact unit54 z H.mu_pos (Slot.mu35 c.high.mod) (Slot.miMu37 c.goodSlots.2)
set_option synthInstance.maxSize 2048 in
theorem low_unit:(z.X L).volumeUnit= z.G.res L.mu:=by rw [c.low_dim,z.dim_X c.low]
set_option synthInstance.maxSize 2048 in
theorem high_unit:(z.X H).volumeUnit= z.G.res H.mu:=by rw [c.high_dim,z.dim_X c.high]
theorem lens_unit (hp:p∈ z.hits L H):
  (z.lensObj .lo L H p).volumeUnit= (z.lensObj .lo L H p).dim:=by
 apply volumeUnit_eq; rw [c.dim_lensObj hp]; exact unit54 z (HitSide.lo.dim_pos L H p) (c.dim_mod hp).1 (c.dim_mod hp).2
end PoolCross
variable (z L H)
set_option synthInstance.maxSize 2048 in
def depthRatio:=z.G.res (HitSide.lo.depthFactor L H)* z.G.res L.mu
namespace PoolCross
variable {z L H} (c:z.PoolCross L H)
include c
theorem depthRatio_err:
  OAI.NumberTheory.RankCircuits.Growth.Grow (2) (z.depthRatio L H- 1) (z.G.res (HitSide.lo.error L H)):=by
 unfold depthRatio
 have l:=c.reads.depthFactor_mod.mono z.dg35
 have m:=(Slot.mu35 c.low.mod).mono z.dg35
 have a:=(l.mul m).sub z.G.mod_one
 have b:=c.err_regular.1.mono z.dg35
 rw [← Scale.res_mul l m,← Scale.res_one (G:=z.G),← Scale.res_sub (l.mul m) z.G.mod_one]
 obtain ⟨n,k⟩:=HitSide.depthFactor_mu L H
 rw [abs_of_pos (by norm_num:(0:Hy ℝ)<2),max_self] at k
 have u:=B35.twoMod z.G
 have e:=B35.res a.abs ((u.pow n).mul b.abs) k
 rw [Scale.res_abs a,Scale.res_mul (u.pow n) b.abs,Scale.res_abs b,Scale.res_pow u] at e
 have r:z.G.res 2=2:=by rw [show (2:Hy ℝ)=1+1 by norm_num,Scale.res_add z.G.mod_one z.G.mod_one,Scale.res_one];norm_num
 rw [r] at e
 exact ⟨n,by rw [abs_of_pos (by norm_num:(0:z.G.R)<2),max_self];exact e⟩
set_option synthInstance.maxSize 2048 in
theorem depthRatio_pos:0< z.depthRatio L H:=by
 have e:=Grow.trans_much (HitSide.depthFactor_mu L H) c.small
 have x:Growth.Grow 2 (2*(HitSide.lo.depthFactor L H*L.mu-1)) (HitSide.lo.depthFactor L H*L.mu-1):=by
  simpa only [one_mul] using B35.twice.mul (Grow.refl (HitSide.lo.depthFactor L H*L.mu-1))
 have h:=(Grow.trans_much x e).abs_lt
 rw [abs_one] at h
 have l:=c.reads.depthFactor_mod.mono z.dg35
 have m:=(Slot.mu35 c.low.mod).mono z.dg35
 have k:=B35.res z.G.mod_one ((l.mul m).add (l.mul m)) (by linarith only [(abs_lt.mp h).1])
 rw [Scale.res_one,Scale.res_add (l.mul m) (l.mul m),Scale.res_mul l m] at k
 unfold depthRatio;linarith only [k]
theorem depthRatio_dim:
  z.depthRatio L H= z.G.res (HitSide.lo.depthFactor L H)* (z.X L).volumeUnit:=by
 rw [c.low_unit]; rfl
end PoolCross
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Arena HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
structure Board (G:Scale) where
 g:Scale
 gap:g< G
 m:G.R
 size:0< m∧ OAI.NumberTheory.RankCircuits.Growth.Grow (G.res g.v) (m) (1)∧ OAI.NumberTheory.RankCircuits.Growth.Grow (G.res g.v) (1) (m)
 K:Type
 dir:K→ Phase
 onto:Function.Surjective dir
 o:K
 dir_o:dir o= 0
namespace Board
variable (P:Board G)
set_option synthInstance.maxSize 2048 in
def prec:=G.res P.g.v
set_option synthInstance.maxSize 2048 in
def Sized (X:C.Obj):Prop:=OAI.NumberTheory.RankCircuits.Growth.Grow (2) (P.m) (X.dim)∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.dim) (P.m)
lemma m_size:
 0< P.m∧ OAI.NumberTheory.RankCircuits.Growth.Grow (P.prec) (P.m) (1)∧ OAI.NumberTheory.RankCircuits.Growth.Grow (P.prec) (1) (P.m):=P.size
set_option synthInstance.maxSize 2048 in
lemma volume (s:P.Sized X):X.volumeUnit= X.dim:=by
 apply X.volumeUnit_eq
 apply C38.unit P.gap X.dim_nonneg
 have e:Grow (G.res P.g.v) 1 X.dim:=P.size.2.2.trans s.1.weaken
 exact fun q=>q ((C38.changeG (x:=1) (y:=X.dim) P.gap.le).mp e)
end Board
variable {P:Board G}
structure Body (P:Board G) (X:C.Obj) where
 size:P.Sized X
 run:P.K→ X.Flag
 fit (k):(run k).Fits P.g
 length (k t):((run k).cut t).dim= ((run P.o).cut t).dim
namespace Body
variable (b:Body P X)
set_option synthInstance.maxSize 2048 in
abbrev base:X.Flag:=b.run P.o
include b in
set_option synthInstance.maxSize 2048 in
lemma volume:X.volumeUnit= X.dim:=P.volume b.size
set_option synthInstance.maxSize 2048 in
def focus:Focus X.unitView:=⟨b.base.unitPt,X.mass_volView le_rfl b.volume⟩
lemma tr_run (k):(b.run k).tr= b.base.tr:=by
 rw [Flag.tr_layer,Flag.tr_layer]
 apply congrArg Piece.integral
 apply Piece.ext
 intro t
 rw [Flag.density_val,Flag.density_val,b.length]
set_option synthInstance.maxSize 2048 in
lemma tangent_zero:(0:b.focus.Tang).Seen b.base.unitPt:=
 Focus.Tang.seen_zero b.focus
set_option synthInstance.maxSize 2048 in
def Plays (A:Plane b.focus.Tang):Prop:=
 ∀ k,(A.base (P.dir k)).Seen (b.run k).unitPt
set_option synthInstance.maxSize 2048 in
def Ready:Prop:= ∃ A,b.Plays A
open Classical in
set_option synthInstance.maxSize 2048 in
def car (h:b.Ready):Car X:=⟨b.focus,h.choose⟩
open Classical in
set_option synthInstance.maxSize 2048 in
def law:Measure Phase:=if h:b.Ready then (b.car h).law else 0
set_option synthInstance.maxSize 2048 in
lemma law_eq (h:b.Ready):b.law= (b.car h).law:=by rw [law,dite_eq_left h]
set_option synthInstance.maxSize 2048 in
lemma prob (h:b.Ready):IsProbabilityMeasure b.law:=by rw [b.law_eq h]; infer_instance
set_option synthInstance.maxSize 2048 in
def mass (_:Body P X):=sts (X.dim/ P.m)
set_option synthInstance.maxSize 2048 in
def mean (f:Label):= ∫ z,f z ∂b.law
set_option synthInstance.maxSize 2048 in
def price (f:Label):=b.mass* b.mean f
lemma mass_st:HasSt (X.dim/ P.m) b.mass:=
 has_sts (by
  have v:=b.size.2.mul (Grow.refl P.m⁻¹)
  rwa [mul_inv_cancel₀ P.size.1.ne',← div_eq_mul_inv] at v)
lemma mass_pos:0< b.mass:=
 (HasSt.zero.lt b.mass_st).mpr (by
  intro e
  change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (max (X.dim/P.m-0) 0) 1 at e
  rw [sub_zero,max_eq_left (div_nonneg X.dim_nonneg P.size.1.le)] at e
  apply e
  have v:=b.size.1.mul (Grow.refl P.m⁻¹)
  rwa [mul_inv_cancel₀ P.size.1.ne',← div_eq_mul_inv] at v)
set_option synthInstance.maxSize 2048 in
lemma mean_nn {f} (p:0≤ f):0≤ b.mean f:=integral_nonneg p
set_option synthInstance.maxSize 2048 in
lemma price_nn {f} (p:0≤ f):0≤ b.price f:=mul_nonneg b.mass_pos.le (b.mean_nn p)
set_option synthInstance.maxSize 2048 in
lemma price_neg (f):b.price (-f)= -b.price f:=by simp [price,mean,integral_neg]
variable (h:b.Ready)
set_option synthInstance.maxSize 2048 in
abbrev plane:Plane b.focus.Tang:=(b.car h).plane
set_option synthInstance.maxSize 2048 in
lemma plays:b.Plays (b.plane h):=h.choose_spec
set_option synthInstance.maxSize 2048 in
lemma plane_eq {A:Plane b.focus.Tang} (p:b.Plays A):b.plane h= A:=by
 have e:(b.plane h).base= A.base:=by
  funext v
  obtain ⟨k,rfl⟩:=P.onto v
  exact (b.plays h k).unique (p k)
 generalize b.plane h= B at*
 cases A; cases B; congr
set_option synthInstance.maxSize 2048 in
lemma mean_eq {f} (p:PL f):b.mean f= tr ((b.plane h).render f):=by
 rw [mean,b.law_eq h]; exact ((b.plane h).mean p).val
set_option synthInstance.maxSize 2048 in
lemma motion (k):(b.car h).Seen (lin (P.dir k)) (b.run k):=
 ((b.car h).seen_lin ..).mpr (b.plays h k)
lemma base_seen:(b.car h).Seen 0 b.base:=
 ((b.car h).seen_zero _).mpr b.tangent_zero
lemma trace {f A} (a:(b.car h).Seen f A):
  HasSt (A.ntr- b.base.ntr) (b.mean f):=by
 rw [b.mean_eq h a.pl]
 exact a.seen.tr
set_option synthInstance.maxSize 2048 in
lemma price_raw {f A B} (a:(b.car h).Seen f A) (s:(b.car h).Seen 0 B):
  HasSt ((A.tr- B.tr)/P.m) (b.price f):=by
 have q:=a.ntr s
 simp only [Pi.zero_apply,sub_zero,← b.law_eq h] at q
 rw [show (A.tr- B.tr)/P.m= X.dim/ P.m* (A.ntr- B.ntr) by
  rw [Flag.ntr_eq,Flag.ntr_eq,← b.volume]
  field_simp [X.volumeUnit_pos.ne']]
 exact b.mass_st.mul q
include h in
lemma mean_lin (v):b.mean (lin v)= 0:=by
 obtain ⟨k,rfl⟩:=P.onto v
 have t:=b.trace h (b.motion h k)
 rw [Flag.ntr_eq,b.tr_run k,Flag.ntr_eq,sub_self] at t
 exact t.unique HasSt.zero
set_option synthInstance.maxSize 2048 in
lemma direction (v):tr ((b.plane h).base v)= 0:=by
 rw [← render_lin,← b.mean_eq h (pl_lin _),b.mean_lin h]
inductive Generated:X.Sub→ Prop
 | cut (k t):Generated ((b.run k).cut t)
 | sup {U V}:Generated U→ Generated V→ Generated (U⊔ V)
 | inf {U V}:Generated U→ Generated V→ Generated (U⊓ V)
lemma witness {f} (p:PL f):
  ∃ A,(b.car h).Seen f A∧ A.Fits P.g∧ ∀ t,b.Generated (A.cut t):=by
 induction p with
 | aff i j t=>
  obtain ⟨k,r⟩:=P.onto (i,j)
  have a:=(b.motion h k).shift t
  rw [r] at a
  exact ⟨_,a,(b.fit k).shift (P.g.mod_std t),fun u=> by rw [Flag.cut_shift]; exact .cut ..⟩
 | sup _ _ i j=>
  obtain ⟨_,a,c,g⟩:=i
  obtain ⟨_,d,e,j⟩:=j
  exact ⟨_,a.sup d,c.sup e,fun u=> (g u).sup (j u)⟩
 | inf _ _ i j=>
  obtain ⟨_,a,c,g⟩:=i
  obtain ⟨_,d,e,j⟩:=j
  exact ⟨_,a.inf d,c.inf e,fun u=> (g u).inf (j u)⟩
lemma witness_nn {f} (p:PL f) (n:0≤ f):
  ∃ A,(b.car h).Seen f A∧ b.base≤ A∧ A.Fits P.g∧ ∀ t,b.Generated (A.cut t):=by
 obtain ⟨A,a,c,g⟩:=b.witness h p
 exact ⟨_,(a.sup (b.base_seen h)).of_ae p (.of_forall fun z=> max_eq_left (n z)),
  le_sup_right,c.sup (b.fit _),fun u=> (g u).sup (.cut ..)⟩
set_option synthInstance.maxSize 2048 in
lemma same_law (d:Body P Y) (hb:b.Ready) (hd:d.Ready)
  (e: ∀ f,PL f→ 0≤ f→ b.mean f≤ d.mean f):
  b.law= d.law:=by
 have:=b.prob hb
 have:=d.prob hd
 exact determine _ _ (fun f p n=> e f p (fun z=> (n z).1))
set_option synthInstance.maxSize 2048 in
def speed (k:P.K):G.R:=((b.run k).nd b.base)^2
set_option synthInstance.maxSize 2048 in
def energy (k:P.K):G.R:=((b.run k).d b.base)^2/ P.m
set_option synthInstance.maxSize 2048 in
lemma energy_eq (k):b.energy k= X.dim/ P.m* b.speed k:=by
 rw [energy,speed,Flag.nd_sq,← b.volume]
 field_simp [X.volumeUnit_pos.ne']
lemma speed_nn (k):0≤ b.speed k:=sq_nonneg _
set_option synthInstance.maxSize 2048 in
lemma energy_nn (k):0≤ b.energy k:=div_nonneg (sq_nonneg _) P.size.1.le
include h in
set_option synthInstance.maxSize 2048 in
lemma speed_st (k):HasSt (b.speed k) (∫ z,(lin (P.dir k) z)^2 ∂b.law):=by
 simpa only [speed,b.law_eq h,Pi.zero_apply,sub_zero] using (b.motion h k).nd_sq (b.base_seen h)
lemma energy_st {k s} (v:HasSt (b.speed k) s):
 HasSt (b.energy k) (b.mass* s):=by rw [energy_eq]; exact b.mass_st.mul v
end Body
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed ℝ)} {r:Grove}
set_option synthInstance.maxSize 2048 in
def Bright (z:Archive):= ∀ p:Nat.Primes,p∉ z.E.bad→ Real.sin (z.E.θ p)≠ 0
set_option synthInstance.maxSize 2048 in
def Step (x:(fixed ℝ)):Prop:=
 0< x∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)∧ OAI.NumberTheory.RankCircuits.Growth.Grow (Q 1000) (1) (x)
set_option synthInstance.maxSize 2048 in
private lemma stepInv54 {x:Hy ℝ} (h:Step x):gS.Mod x⁻¹:=
 Grow.change (Grow.inv_bounded h.2.2) (Scale.Mod.mono (QS_cmp 1000).2
  (QS_strictMono.monotone (by decide:1000≤1000000)))
private lemma box54:gS.Mod (Q 1100):=
 Scale.Mod.mono (QS_cmp 1100).2 (QS_strictMono.monotone (by decide:1100≤1000000))
set_option synthInstance.maxSize 2048 in
structure Span (_F:Cab z) (ξ ε:(fixed ℝ)):Prop where
 xi:Step ξ
 e:Step ε
set_option synthInstance.maxSize 2048 in
structure Stage (F:Cab z) (ξ ε:(fixed ℝ)) (r:Grove):Prop extends Span F ξ ε where
 bright:Bright z
 good:r.prime∉ z.E.bad
 zone:r.Zone
 arc:Size r.ell ξ
namespace Span
variable (s:Span F ξ ε)
include s in
set_option synthInstance.maxSize 2048 in
lemma mod:z.main.G.Mod ε⁻¹:=(stepInv54 s.e).mono (VF.gS_G z)
set_option synthInstance.maxSize 2048 in
def cold (a:Slot):=(F.lamp a y₀).scale ε⁻¹ s.mod
set_option synthInstance.maxSize 2048 in
def sectionY (w):=((F.ret y₀).K w).scale ε⁻¹ s.mod
omit [PlaceAPI] in
lemma base_NS:NS y₀:=⟨_,near_std _⟩
include s
set_option synthInstance.maxSize 2048 in
lemma dawn:VF.Dawn (F.ret y₀):=F.dawn_ret base_NS
lemma cold_fits (a):(s.cold a).Fits gS:=
 ((s.dawn.boxY a).fits box54).scale (stepInv54 s.e)
set_option synthInstance.maxSize 2048 in
lemma section_fits (w):(s.sectionY w).Fits gS:=
 ((s.dawn.boxK w).fits box54).scale (stepInv54 s.e)
set_option synthInstance.maxSize 2048 in
lemma cut_cold (a t):(s.cold a).cut t= ((F.ret y₀).Y a).cut (t/ ε⁻¹):=
 Flag.cut_scale (inv_pos.mpr s.e.1)
set_option synthInstance.maxSize 2048 in
lemma cut_section (w t):(s.sectionY w).cut t= ((F.ret y₀).K w).cut (t/ ε⁻¹):=
 Flag.cut_scale (inv_pos.mpr s.e.1)
set_option synthInstance.maxSize 2048 in
lemma slot {a} (h:Sector ξ ε a):a.Good gS:=h.good s.e.2.1 (stepInv54 s.e) (stepInv54 s.xi)
end Span
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(fixed ℝ)}
include S
set_option synthInstance.maxSize 2048 in
lemma sin:Real.sin (r.θ z)≠ 0:=S.bright _ S.good
lemma has:z.main.Has r.p:=r.has z
open NSA.Pin21 hiding im ad ask
open NSA.Pin25 NSA.Transfer NSA.Transfer.Prog
lemma test:TestPrime z.E r.p:=by
 have g:r.prime∉ z.E.bad:=S.good
 have h:r.p.num≤ master z.E:=by
  have k:=(r.num.2.1.weaken.trans_much (master_size z.E).2.1).abs_lt.le
  simpa only [abs_of_pos r.p.num_pos,abs_of_pos (master_pos z.E)] using k
 unfold Grove.p at h ⊢
 revert h
 refine (ask (ad start (job z.E)) _).use ?_
 rintro ⟨_,j⟩ d
 exact ⟨g,by exact_mod_cast d⟩
set_option synthInstance.maxSize 2048 in
lemma well:r.Well ξ:=⟨S.zone.1,S.zone.2.1,S.arc⟩
set_option synthInstance.maxSize 2048 in
lemma sector (ha:r.Tag ε i a):Sector ξ ε a:=ha.sector S.well
set_option synthInstance.maxSize 2048 in
lemma sound (ha:r.Tag ε i a):a.Good gS:=S.slot (S.sector ha)
set_option synthInstance.maxSize 2048 in
lemma live (ha:r.Tag ε i a):z.main.Live a:=ha.live S.zone S.e.2.1 _
set_option synthInstance.maxSize 2048 in
lemma pairing (ha:r.Tag ε i a) (hb:r.Tag ε j b) (ij:i< j):
 z.main.Pairing a b r.p (std (j-i).toNat):=ha.pairing hb ij S.zone S.e.2.1 z
set_option synthInstance.maxSize 2048 in
lemma land (ha:r.Tag ε i a):Landing z a r.p .canon:=
 ⟨S.live ha,S.has,S.test,by simp only [Station.PilotMode,Mode.shift_canon,Params.load_zero,abs_zero]; exact z.main.d.v_pos.le⟩
set_option synthInstance.maxSize 2048 in
lemma ok (W:Size w ε) (H:Size h ε):(r.pane w h).OK z.main:=
 S.zone.ok W H S.e.2.1 z
set_option synthInstance.maxSize 2048 in
lemma fits (ha:r.Tag ε i a) (W:Size w ε) (H:Size h ε)
   (f:w+ h*a.b≤ a.t*r.p.log):(r.pane w h).Fits z.main a:=
 ⟨S.ok W H,S.live ha,ha.aligned w h,f⟩
set_option synthInstance.maxSize 2048 in
lemma fitting (W:Size w ε) (H:Size h ε) (i:ℤ):
  ∃ a,r.Tag ε i a∧ (r.pane w h).Fits z.main a∧ w+ h*a.b= a.t*r.p.log:=by
 obtain ⟨a,ha,t⟩:=S.zone.slot i (show Size ((w+ h*(r.b*r.p.num^i))/r.p.log) ε by
  have m:=S.zone
  have l:=r.log
  have p:=r.power i
  have k:Grow 2 r.b 1:=by
    refine Grow.trans (Grow.of_abs_le ?_) (B35.twice.mul m.1.2.1 |>.trans (by rw [one_mul];exact Grow.refl _))
    rw [abs_of_pos (m.1.1.trans m.2.1)]
    exact m.2.2.trans (le_abs_self _)
  have v:Grow 2 (w+h*(r.b*r.p.num^i)) ε:=by
    apply W.2.1.add
    simpa only [mul_one] using H.2.1.mul (k.mul p.2.1)
  have u:=add_pos W.1 (mul_pos H.1 (mul_pos (m.1.1.trans m.2.1) p.1))
  refine ⟨div_pos u l.1,?_,?_⟩
  · simpa only [div_eq_mul_inv,mul_one] using v.mul (Grow.inv_bounded l.2.2)
  · have y:Grow 2 w (w+h*(r.b*r.p.num^i)):=by
     apply Grow.of_abs_le
     rw [abs_of_pos W.1,abs_of_pos u]
     exact le_add_of_nonneg_right (mul_pos H.1 (mul_pos (m.1.1.trans m.2.1) p.1)).le
    have q:=(l.2.1.mul (Grow.refl ((w+h*(r.b*r.p.num^i))/r.p.log)))
    rw [one_mul,mul_div_cancel₀ _ l.1.ne'] at q
    exact W.2.2.trans (y.trans q))
 have e:w+ h*a.b= a.t*r.p.log:=by
  rw [ha.2.1,t,div_mul_cancel₀ _ r.log.1.ne']
 exact ⟨_,ha,S.fits ha W H e.le,e⟩
set_option synthInstance.maxSize 2048 in
lemma pos (H:Size h ε):0< z.main.G.res h:=by
 have m:=B35.unif (H.2.1.trans S.e.2.1) z.main.G
 have t:z.main.G.Mod h⁻¹:=by
  have q:Grow z.main.G.v 1 h:=
   (Grow.change S.e.2.2 (Scale.Mod.mono (QS_cmp 1000).2
    ((QS_strictMono.monotone (by decide:1000≤1000000)).trans (VF.gS_G z)))).trans H.2.2.weaken
  exact Grow.inv_bounded q
 have n:=Scale.res_mul m t
 rw [mul_inv_cancel₀ H.1.ne',Scale.res_one] at n
 exact lt_of_le_of_ne (B35.nonneg m H.1.le) (fun v=>by rw [←v,zero_mul] at n;exact one_ne_zero n)
set_option synthInstance.maxSize 2048 in
lemma below (H:Size h ε):z.main.G.res h≤ z.main.B:=by
 have k:=H.2.1.trans S.e.2.1
 exact B35.res (B35.unif k _) (Scale.le_def.mp z.main.rG.le)
  (B35.far (B35.unif k z.main.u) (Scale.lt_def.mp (by exact QS_strictMono (by decide:200000000<300000000))) z.main.r.v_pos).le
set_option synthInstance.maxSize 2048 in
lemma mod_size (H:Size h ε):z.main.G.Mod h:=B35.unif (H.2.1.trans S.e.2.1) _
end Stage
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Arena HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κC':HX.Sig G} {C':HX G κC'} {X:C.Obj} {Y:C'.Obj}
set_option synthInstance.maxSize 2048 in
structure Proportional (u:CutMap X Y):Prop where
 src:X.volumeUnit= X.dim
 tgt:Y.volumeUnit= Y.dim
 scale: ∃ k,u.Homothetic k
namespace Proportional
variable {u:CutMap X Y} (h:Proportional u)
include h
set_option synthInstance.maxSize 2048 in
lemma ntr (A:X.Flag):(u.map A).ntr= A.ntr:=by
 obtain ⟨k,g⟩:=h.scale
 rw [Flag.ntr_eq,Flag.ntr_eq,g.tr]
 apply (div_eq_div_iff Y.volumeUnit_pos.ne' X.volumeUnit_pos.ne').mpr
 rw [h.src,h.tgt,g.total]; ring
set_option synthInstance.maxSize 2048 in
lemma nowe (A B:X.Flag) (t):(u.map A).nowe (u.map B) t≤ A.nowe B t:=by
 obtain ⟨k,g⟩:=h.scale
 rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,← u.map_shift]
 apply (div_le_div_iff₀ Y.volumeUnit_pos X.volumeUnit_pos).mpr
 calc
  _≤ _:=mul_le_mul_of_nonneg_right (g.over _ _) X.volumeUnit_pos.le
  _= _:=by rw [h.src,h.tgt,g.total]; ring
set_option synthInstance.maxSize 2048 in
lemma ntail (A B:X.Flag) (t):(u.map A).ntail (u.map B) t≤ A.ntail B t:=
 Pt.tail_le_of_owe_le _ _ _ _ _ fun _ _=> h.nowe ..
set_option synthInstance.maxSize 2048 in
lemma nd (A B:X.Flag):(u.map A).nd (u.map B)≤ A.nd B:=
 Pt.d_le_of_owe_le _ _ _ _ (fun _ _=> h.nowe ..) (fun _ _=> h.nowe ..)
set_option synthInstance.maxSize 2048 in
lemma gentle:Gentle u:=fun A B t=>
 Grow.of_abs_le ((abs_of_nonneg (Pt.tail_nonneg _ _ _)).le.trans
  ((h.ntail A B t).trans (le_abs_self _)))
lemma tail_gap (A B:X.Flag) (t):
  A.ntail B t^ 2- (u.map A).ntail (u.map B) t^ 2≤
   A.nd B^ 2- (u.map A).nd (u.map B)^ 2:=by
 have mx:X.unitView.mass= 1:=by
  rw [X.mass_unitView,← h.src,div_self X.volumeUnit_pos.ne']
 have my:Y.unitView.mass= 1:=by
  rw [Y.mass_unitView,← h.tgt,div_self Y.volumeUnit_pos.ne']
 have r:=A.unitPt.tail_sum B.unitPt t
 have s:=(u.map A).unitPt.tail_sum (u.map B).unitPt t
 rw [Pt.d_shift_sq,mx] at r
 rw [Pt.d_shift_sq,my,← Flag.ntr_def,← Flag.ntr_def,h.ntr,h.ntr] at s
 have v:=pow_le_pow_left₀ (show 0≤(u.map B).ntail (u.map A) (-t) from Pt.tail_nonneg ..) (h.ntail B A (-t)) 2
 rw [← Flag.ntr_def,← Flag.ntr_def] at r
 unfold Flag.ntail Flag.nd at*
 linarith only [r,s,v]
variable {c:Car X} {d:Car Y}
variable {A B:X.Flag} {f g:Label}
set_option synthInstance.maxSize 2048 in
lemma marginal (zc:c.Seen 0 B) (zd:d.Seen 0 (u.map B))
   (pc:c.Seen f A) (pd:d.Seen g (u.map A))
   (e: ∫ x,f x^ 2 ∂c.law= ∫ y,g y^ 2 ∂d.law):
   c.law.map f= d.law.map g:=by
 have:IsProbabilityMeasure (d.law.map g):=
   (Measure.isProbabilityMeasure_map_iff pd.pl.cont.measurable.aemeasurable).2 inferInstance
 refine c.plane.marginal pc.pl ?_
 suffices tailCurve (c.plane.render f) 0= tailCurve (d.plane.render g) 0 by
   rw [this]
   exact d.plane.tail_label pd.pl
 have j:=(pc.nd_sq zc).sub (pd.nd_sq zd)
 simp only [Pi.zero_apply,sub_zero,e,sub_self] at j
 funext t
 have r:=pc.seen.tail ((c.seen_zero _).mp zc) t
 have s:=pd.seen.tail ((d.seen_zero _).mp zd) t
 apply le_antisymm
 · apply sub_nonpos.mp
   apply ((r.sub s).le j).mpr
   exact AlmostLE.of_le (h.tail_gap A B (G.ofReal t))
 · apply (s.le r).mpr
   exact AlmostLE.of_le (pow_le_pow_left₀ (Pt.tail_nonneg ..) (h.ntail A B (G.ofReal t)) 2)
end Proportional
lemma pl_comp {φ:Phase→ Phase}
  (a:PL (fun x=> (φ x).1)) (b:PL (fun x=> (φ x).2))
  {f} (p:PL f):PL (f∘ φ):=by
 induction p with
 | aff=> exact ((a.scale _).add (b.scale _)).add (PL.const _)
 | sup _ _ i j=> exact i.sup j
 | inf _ _ i j=> exact i.inf j
set_option synthInstance.maxSize 2048 in
lemma compose_chart (d:Car Y) {φ:Phase→ Phase}
  (p: ∀ {f},PL f→ PL (f∘ φ)):
  Chart (fun f=> d.plane.render (f∘ φ)) where
 zero:=d.plane.render_zero
 shifted h:=d.plane.render_shift (p h)
 sup h k:=d.plane.render_sup (p h) (p k)
 inf h k:=d.plane.render_inf (p h) (p k)
set_option synthInstance.maxSize 2048 in
lemma Carries.trace {u:CutMap X Y} {S:Focus X.unitView} {T:Focus Y.unitView}
  {F:S.Tang→ T.Tang} (k:Carries u F) (h:Proportional u) (x):
  tr (F x)= tr x:=by
 obtain ⟨A,a⟩:=Car.flag_of_tang x
 obtain ⟨B,b⟩:=Car.flag_of_tang (0:S.Tang)
 have r:=a.tr.sub b.tr
 have s:=(k.seen a).tr.sub (k.seen b).tr
 rw [k.zero,tr_zero,sub_zero,sub_sub_sub_cancel_right,
  ← Flag.ntr_def,← Flag.ntr_def,h.ntr,h.ntr] at s
 rw [tr_zero,sub_zero,sub_sub_sub_cancel_right] at r
 exact s.unique r
set_option synthInstance.maxSize 2048 in
lemma Proportional.relabel {u:CutMap X Y} (h:Proportional u)
   (c:Car X) (d:Car Y) {φ:Phase→ Phase}
   (p: ∀ {f},PL f→ PL (f∘ φ))
   (law:MeasurePreserving φ d.law c.law)
   (linear: ∀ v:Phase,∃ A,c.Seen (lin v) A∧ d.Seen (lin v∘ φ) (u.map A))
   {f A} (a:c.Seen f A):d.Seen (f∘ φ) (u.map A):=by
 have lin0:lin 0= 0:=by funext x; simp [lin]
 obtain ⟨B,b,b'⟩:=linear 0
 rw [lin0] at b b'
 obtain ⟨F,k⟩:=h.gentle.carry ((c.seen_zero _).mp b) ((d.seen_zero _).mp b')
 suffices F (c.plane.render f)= d.plane.render (f∘ φ) from
   ⟨p a.pl,this ▸ k.seen a.seen⟩
 refine (compose_chart d p).same (S:=fun l=> F (c.plane.render l))
   (fun q r s=> k.mono (c.plane.mono q r s)) ?_ ?_ a.pl
 · intro g q
   rw [k.trace h,← (c.plane.mean q).val,← (d.plane.mean (p q)).val]
   change ∫ x,g x ∂c.law= _
   rw [← law.map_eq]
   exact integral_map law.measurable.aemeasurable q.cont.aestronglyMeasurable
 · intro x y z
   obtain ⟨C,l,l'⟩:=linear (x,y)
   have r:=k.seen (l.shift z).seen
   rw [u.map_shift] at r
   exact r.unique (l'.shift z).seen
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
namespace HX.Obj.Flag
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag}
set_option synthInstance.maxSize 2048 in
lemma Fits.over_moderate (x:X.Fits g) (y:Y.Fits g) (hg:g≤ G)
  (m:g.Mod V.dim):g.Mod (X.over Y):=by
 obtain ⟨a,l,b⟩:=x
 obtain ⟨c,r,d⟩:=y
 have u:=l.max r
 have k:=(b.mono (le_max_left a c)).over_le_dim (d.mono (le_max_right a c)) (u.neg.mono hg) (u.mono hg)
 apply D37.md _ (X.over_nonneg Y) k
 rw [Scale.R.val_mul,Scale.R.val_max,Scale.R.val_sub,Scale.R.val_zero]
 exact (((B35.resMod hg u).sub (B35.resMod hg u.neg)).max g.mod_zero).mul m
lemma leak_sup_shared (f:(OAI.NumberTheory.RankCircuits.HX.Hom V V)):
  (X⊔ Y).leak f (X⊔ Y)≤ X.leak f X+ Y.leak f Y:=by
 rw [leak_layer,leak_layer,leak_layer,← Piece.integral_add]
 apply Piece.integral_le;intro t
 simp only [Piece.add_val,leakDensity_val]
 rw [cut_sup,f.image_sup]
 exact Sub.leak_sup_le ..
end HX.Obj.Flag
namespace Square.Station
open NSA.Pin21 hiding im ad ask
open NSA.Pin25 NSA.Transfer NSA.Transfer.Prog
variable {z:Station} {s:Slot} {g:Scale} {p:HPrime} {i j:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
lemma fare_times (z:Station) (p:HPrime) (n i:(fixed ℕ)):
  z.fare p (n*i:(fixed ℕ))= n* z.fare p i:=by
 unfold Params.fare
 rw [hintCast_hnatCast,hintCast_hnatCast,hnatCast_mul]
 ring
set_option synthInstance.maxSize 2048 in
private lemma amplify {G:Scale} {A B C:G.R} (hg:g≤ G) (mod:g.Mod C)
  (h: ∀ n:(fixed ℕ),0< n→ g.Mod n→
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (G.res n* A) (G.res n* B+ C)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (A) (B):=by
 apply (C38.pass hg).mpr
 by_contra e
 have k:Growth.Grow g.v 1 (max (A.val-B.val) 0):=of_not_not e
 have d:0< A.val-B.val:=by
  by_contra! w
  rw [max_eq_right w] at k
  exact one_ne_zero k.eq_zero
 rw [max_eq_left d.le] at k
 let x:Hy ℝ:=(|C.val|+1)*(A.val-B.val)⁻¹+1
 have p:0<x:=add_pos (mul_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one) (inv_pos.mpr d)) zero_lt_one
 have mx:g.Mod x:=(((mod.abs.add g.mod_one).mul k.inv_bounded).add g.mod_one)
 let n:=hnceil x
 have t:x≤n∧ (n:Hy ℝ)≤x+1:=by
  have ceil54 (z:Hy ℝ) (h:0≤z):z≤hnceil z∧(hnceil z:Hy ℝ)≤z+1:=by
   revert h
   refine (NSA.Pin25.ask (NSA.Pin25.ad NSA.Pin25.sx z) _).use ?_
   rintro ⟨_,z⟩ h;exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one h).le⟩
  exact ceil54 _ p.le
 have mn:g.Mod n:=B35.down (mx.add g.mod_one) (trop_hnatCast _) t.2
 have pn:0< n:=by
  apply (hnatCast_lt (α:=ℝ)).mp
  rw [hnatCast_zero];exact p.trans_le t.1
 have r:=(C38.pass hg).mp (h n pn mn)
 rw [Scale.R.val_add,Scale.R.val_mul,Scale.R.val_mul] at r
 have w:=(Scale.res_approx (mn.mono hg)).abs_lt
 rw [abs_one] at w
 have u:(|C.val|+1)/(A.val-B.val)≤(G.res n).val:=by
  rw [div_eq_mul_inv];unfold x at t
  linarith only [t.1,(abs_lt.mp w).2]
 apply r
 apply Grow.of_abs_le
 rw [abs_one,abs_of_nonneg (le_max_right ..)]
 apply le_max_of_le_left
 linarith only [(div_le_iff₀ d).mp u,le_abs_self C.val]
namespace Room
variable {X Y:(z.X s).Flag}
lemma wind_over (h:z.Room g s p i)
  (moderate:g.Mod (X.over Y))
  (x: ∀ j:(fixed ℕ),g.Mod (z.fare p j)→ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((z.G.res g.v)) (X.leak ((z.ver s (z.powMat p (j:(fixed ℕ))))) X) (1))
  (y: ∀ j:(fixed ℕ),g.Mod (z.fare p j)→ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((z.G.res g.v)) (Y.leak ((z.ver s (z.powMat p (j:(fixed ℕ))))) Y) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) (((z.engrave s p i) X).over ((z.engrave s p i) Y)) (
     ((z.G.res (z.fare p (i:(fixed ℕ))))* z.G.res s.a⁻¹)* X.over Y):=by
 have mono:Monotone ((z.engrave s p i)):=by
  intro A B le t
  rw [z.cut_engrave s i h.hp,z.cut_engrave s i h.hp]
  exact z.etch_mono s i h.hp (le t)
 have o:((z.engrave s p i) X).over ((z.engrave s p i) Y)≤ ((z.engrave s p i) (X⊔ Y)).tr- ((z.engrave s p i) Y).tr:=by
  rw [Flag.over_eq]
  exact tsub_le_tsub_right (Flag.tr_mono (sup_le (mono le_sup_left) (mono le_sup_right))) _
 have sharp:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) (((z.engrave s p i) (X⊔ Y)).tr- ((z.engrave s p i) Y).tr) (
     ((z.G.res (z.fare p (i:(fixed ℕ))))* z.G.res s.a⁻¹)* X.over Y):=by
  have gg:=h.gd.trans z.dg35
  refine amplify (C:=z.G.res (s.t*p.log)* z.G.res s.a⁻¹* X.over Y)
   gg (((B35.resMod gg (h.sm.2.2.mul h.mp)).mul (B35.resMod gg h.sm.2.1)).mul moderate) ?_
  intro n pos m
  have e:=h.atDepth (i:=n*i) (by rw [fare_times];exact m.mul h.mf)
  have w:=h.windup (X⊔ Y) Y Y pos m e
   (by
    intro j le
    have a:=(e.mono le).mf
    have l:=Flag.leak_sup_shared (X:=X) (Y:=Y) (z.ver s (z.powMat p j))
    have p0:=(X⊔ Y).leak_nonneg (z.ver s (z.powMat p j)) (X⊔ Y)
    exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg p0];exact l.trans (le_abs_self _)))
     (Growth.Much.add (x j a) (y j a)))
   (fun j le=> y j (e.mono le).mf)
  unfold burr at w
  rw [fare_times,Scale.res_mul (m.mono gg) (h.mf.mono gg),
   Flag.over_eq,sup_assoc,sup_idem,←Flag.over_eq] at w
  convert w using 1
  ring
 exact AlmostLE.trans (AlmostLE.of_le o) sharp
end Room
end Square.Station
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
set_option synthInstance.maxSize 2048 in
private lemma big54:Much gS.v 1 wickRatio⁻¹:=by
 rw [wickRatio,inv_inv]
 exact fun h=>Q_gap (by decide:1000000<10000000) (Grow.change h (QS_cmp _).1)
lemma wick_decay:0< wickRatio∧ gS.Tiny wickRatio∧ pin.Mod wickRatio⁻¹:=by
 refine ⟨inv_pos.mpr (Q_pos _),?_,?_⟩
 · have k:=K36.inv big54;rw [inv_inv] at k;exact k
 · rw [wickRatio,inv_inv];exact N36.mq (by decide:10000000≤30000000)
section
variable {I:NSA.Obj.{0}} {G:Scale} {S:HFinset I} [G.Light S]
set_option synthInstance.maxSize 2048 in
open ShelfModel in
private lemma filt54 (g:Arr I (fixed ℝ)) (t:Hy ℝ):
  ∃ p:IPred I,∀ i:I,i∈p↔t≤g i:=by
 obtain ⟨j,A,a⟩:=exists_rep_hy I
 obtain ⟨r,f,b⟩:=(rep_arr a (rep_std j ℝ)).exists_rep g
 obtain ⟨s,x,c⟩:=(rep_std r.stage ℝ).exists_rep t
 have u:=(a.reidx r).reidx s
 obtain ⟨q,e⟩:=(rep_arr u (rep_std _ Prop)).exists_represented (fun k i=>x k≤ f (s k) i)
 refine ⟨q,fun i=>?_⟩
 obtain ⟨v,y,d⟩:=u.exists_rep i
 exact (rep_truth (rep_ieval (u.reidx v) (rep_std _ Prop) (e.reidx v) d)).trans
  (ple (c.reidx v) (rep_ieval (u.reidx v) (rep_std _ ℝ) ((b.reidx s).reidx v) d)).symm
set_option synthInstance.maxSize 2048 in
lemma block_threshold {f:I→ G.R} (lf:Legal f) (n: ∀ i∈ S,0≤ f i)
   {t:(fixed ℝ)} (m:G.Mod t):
   ∃ B:HFinset I,B⊆ S∧ G.res (HFinset.card B)* G.res t≤ Scale.sumOn S f∧
     ∀ i∈ S,i∉ B→ f i≤ G.res t:=by
 have:=Scale.count_slim G S
 obtain ⟨g,hg⟩:=lf.approxRes_on (HMeasure.count S)
 simp only [HMeasure.supp_count] at hg
 obtain ⟨p,e⟩:=filt54 g t
 let B:=HFinset.filter p S
 have mem (i):i∈ B↔ i∈ S∧ t≤ g i:=by rw [HFinset.mem_filter,e]
 have sub:B⊆ S:=fun i h=> ((mem i).mp h).1
 have:G.Light B:=Scale.light_of_subset sub
 refine ⟨B,sub,?_,?_⟩
 · rw [← Scale.sumOn_const B (G.res t)]
   refine le_trans ?_ (Scale.sumOn_le_of_subset.{0} lf sub fun i h _=> n i h)
   exact Scale.sumOn_mono B (legalK _) lf fun i h=>
     Scale.R.le_iff.mpr ((Scale.res_approx m).symm.le.trans
      ((AlmostLE.of_le ((mem i).mp h).2).trans (hg i (sub h)).le))
 · intro i h b
   have u:g i< t:=lt_of_not_ge (fun a=> b ((mem i).mpr ⟨h,a⟩))
   exact Scale.R.le_iff.mpr ((hg i h).symm.le.trans
     ((AlmostLE.of_le u.le).trans (Scale.res_approx m).le))
end
private lemma mod54 (z:Archive):z.main.G.Mod (wickRatio^4):=
 (wick_decay.2.1.mod.mono (gS_G z)).pow 4
private lemma card54 {x y:Hy ℝ} {G:Scale} (e:gS≤G) (r:gS.Mod y)
  (f:AlmostLE G.v (x*wickRatio^4) y):x≤(wickRatio⁻¹)^5:=by
 have p:=wick_decay.1
 have a:|max (x*wickRatio^4-y) 0| < |1| :=Much.abs_lt f
 rw [abs_one,abs_of_nonneg (le_max_right ..)] at a
 have b:=B35.far (r.add gS.mod_one) big54 (inv_pos.mpr p)
 have l:x*wickRatio^4≤wickRatio⁻¹:=by linarith only [(max_lt_iff.mp a).1,b]
 rw [pow_succ (wickRatio⁻¹) 4,inv_pow,mul_comm,←div_eq_mul_inv]
 exact (le_div_iff₀ (pow_pos p 4)).mpr l
namespace Junction
variable {z:Archive}
variable {o:Output z} {b:Slot→ HPrime→ z.main.G.R}
set_option synthInstance.maxSize 2048 in
theorem block (j:Junction o b) {H:Slot} (h:H.Good gS):
  ∃ B:HFinset hPrimes,(HFinset.card B:(fixed ℝ))≤ (wickRatio⁻¹)^5∧
   ∀ p,z.main.Has p→ p∉ B→ b H p≤ z.main.G.res (wickRatio^ 4):=by
 have hs:=Slot.good37 h (gS_brisk.le.trans brisk_pin.le)
 have m:=mod54 z
 have l:Legal (b H):=legal_fun fun I p w=>(j.legal.map (legal_auto H I)).app w
 obtain ⟨B,sub,e,out⟩:=block_threshold (S:=z.main.primes) l
  (fun p hp=> j.nonneg hs p hp) m
 refine ⟨B,?_,out⟩
 have:z.main.G.Light B:=Scale.light_of_subset sub
 have a:=z.main.G.light_mod B
 rw [← Scale.res_mul a m] at e
 have r:gS.Mod (allowance H):=
  (N36.mq (by decide:4200≤1000000)).mul (((gS.mod_one.add (Slot.nu35 h.1)).mul
   ((Slot.mu35 h.1).add wick_decay.2.1.mod)).add (Slot.self35 h.1))
 have f:=(Scale.res_le_iff (a.mul m) (r.mono (gS_G z))).mp (e.trans (j.sum hs))
 exact card54 (gS_G z) r f
end Junction
open Tally
variable {z:Archive} {L T H:Slot} {p:HPrime} {k:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
structure Signal (o:Output z) (H:Slot) (p:HPrime):Prop where
 delta {L T:Slot} {k:(fixed ℕ)} (a:Arrival z L T H p k) (u:(fixed ℝ)):
  let lo:=a.lo ((o.Y L).cut u)
  let hi:=a.hi ((o.Y H).cut u)
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res gS.v) ((lo.leak hi+ hi.leak lo)/ (z.main.Lens L T p).dim) (0)
variable [PlaceAPI] {o:Output z}
set_option synthInstance.maxSize 2048 in
theorem Signal.nd₁ (s:Signal o H p) (d:Dawn o) (a:Arrival z L T H p k):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res gS.v) ((a.lo.map (o.Y L)).nd₁ (a.hi.map (o.Y H))) (0):=by
 rw [Flag.nd₁_eq,a.unit_lens,Flag.d₁,Flag.over_layer,Flag.over_layer,
   ←Piece.integral_add,←Piece.integral_div]
 apply Piece.Layer.left
 intro u
 simp only [Piece.Layer.Rule.Goal,Piece.div_val,Piece.add_val,Flag.overDensity_val,
   Piece.zero_val,CutMap.cut_map]
 rcases le_or_gt u (-amplitude) with h|h
 · left
   rw [(d.boxY L).low h,(d.boxY H).low h,a.lo.top,a.hi.top]
   simp [HX.Obj.Sub.leak_eq]
 rcases le_or_gt u amplitude with k|k
 · exact Or.inr ⟨s.delta a u,by
    apply Grow.trans _ (C38.rise (gS_G z) (N36.mq (by decide:1100≤1000000)))
    exact Grow.of_abs_le ((abs_le.mpr ⟨h.le,k⟩).trans (le_abs_self _))⟩
 left
 rw [(d.boxY L).high k,(d.boxY H).high k,a.lo.bot,a.hi.bot]
 simp [HX.Obj.Sub.leak_eq]
set_option synthInstance.maxSize 2048 in
private lemma leak54 (a:Arrival z L T H p k) {x:z.main.G.R}
  (n:0≤x) (f:x≤z.main.G.res (wickRatio^4)):
  AlmostEq gS.v (x.val/hitDim L T p) 0:=by
 have w:=wick_decay.1
 have d:=a.sized.1
 have h:(wickRatio^3)≤hitDim L T p:=by
  simpa only [abs_of_pos (pow_pos w 3),abs_of_pos d] using a.volume.2.abs_lt.le
 have k:wickRatio^4/hitDim L T p≤wickRatio:=by
  rw [div_le_iff₀ d,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left h w.le
 have v:gS.Tiny (wickRatio^4/hitDim L T p):=
  Grow.trans_much (Grow.of_abs_le (by
   rw [abs_of_nonneg (div_nonneg (pow_pos w 4).le d.le),abs_of_pos w];exact k)) wick_decay.2.1
 have u:z.main.G.Tiny ((z.main.G.res (wickRatio^4)).val-wickRatio^4):=(Scale.res_approx (mod54 z)).symm
 have l:=(u.mul_mod (a.sized.2.2.mono (pin_G z))).mono (gS_G z)
 rw [←div_eq_mul_inv,sub_div] at l
 have t:=l.add v
 rw [sub_add_cancel] at t
 rw [AlmostEq,sub_zero]
 apply Grow.trans_much _ t
 apply Grow.of_abs_le
 rw [abs_of_nonneg (div_nonneg (Scale.R.val_le.mpr n) d.le)]
 exact (div_le_div_of_nonneg_right (Scale.R.val_le.mpr f) d.le).trans (le_abs_self _)
set_option maxHeartbeats 520000 in
set_option synthInstance.maxSize 2048 in
theorem Dawn.signals (d:Dawn o) (h:H.Good gS):
  ∃ B:HFinset hPrimes,(HFinset.card B:(fixed ℝ))≤ (wickRatio⁻¹)^5∧
   ∀ p:HPrime,OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (p.num)→ p∉ B→ Signal o H p:=by
 obtain ⟨b,j⟩:=d.junction
 obtain ⟨B,c,r⟩:=j.block h
 refine ⟨B,c,?_⟩
 intro p hp n
 constructor
 intro L T k a u lo hi
 have f:hi.leak lo≤ z.main.G.res (wickRatio^ 4):=
  (j.lowHigh a.good_low a.good_high le_rfl a.sub.le hp a.p_mod a.pair u).2.trans
   (r _ a.pair.has n)
 have e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (gS.v) ((hi.leak lo).val/ hitDim L T p) (0):=by
  exact leak54 a (Sub.leak_nonneg hi lo) f
 have m:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (gS.v) (lo.dim.val/ hitDim L T p) (hi.dim.val/ hitDim L T p):=
  d.arrival_mass a u
 have e':OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (gS.v) (((lo.leak hi+ hi.leak lo).val/ hitDim L T p)) (0):=by
  rw [show lo.leak hi= lo.dim- hi.dim+ hi.leak lo from by
   rw [Sub.leak_eq,Sub.leak_eq,sup_comm]; ring]
  simp only [Scale.R.val_add,Scale.R.val_sub,add_div,sub_div]
  have l:=AlmostEq.sub m (AlmostEq.refl (g:=gS.v) (hi.dim.val/hitDim L T p))
  rw [sub_self] at l
  have w:=AlmostEq.add (AlmostEq.add l e) e
  rw [add_zero,add_zero] at w
  exact w
 rw [a.dim_lens]
 have s:=a.sized
 have v:=AlmostEq.trans (AlmostEq.symm (frac_res_at (gS_G z) (s.2.1.mono (pin_G z)) (s.2.2.mono (pin_G z)) s.1 _)) e'
 exact (C38.same (gS_G z)).mpr v
end OAI.NumberTheory.RankCircuits.VF
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
set_option synthInstance.maxSize 2048 in
def Regular (x:(fixed ℝ)):=0< x∧ gS.Mod x∧ gS.Mod x⁻¹
set_option synthInstance.maxSize 2048 in
structure Inspection (z:Archive) (p:HPrime) (h:(fixed ℝ)):Prop where
 has:z.main.Has p
 num:gS.Mod p.num
 nonneg:0≤ h
 depth:gS.Mod h
variable {z:Archive} {p:HPrime} {s t:Slot} {x y h:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem gS_pin:gS< pin:=lt_trans gS_brisk brisk_pin
set_option synthInstance.maxSize 2048 in
theorem gS_u (z:Archive):gS≤ z.main.u:=QS_strictMono.monotone (by decide:1000000≤200000000)
theorem regular_one:Regular 1:=⟨one_pos,gS.mod_one,by rw [inv_one];exact gS.mod_one⟩
set_option synthInstance.maxSize 2048 in
theorem good_pin (h:s.Good gS):s.Good pin:=Slot.good37 h gS_pin.le
set_option synthInstance.maxSize 2048 in
theorem live_pin (z:Archive) (h:s.Good pin):z.main.Live s:=z.main.live (Slot.later35 h.1 (QS_strictMono.monotone (by decide:30000000≤200000000)))
set_option synthInstance.maxSize 2048 in
theorem Regular.wide (rx:Regular x):Wide x:=by
 refine ⟨?_,rx.2.1.mono gS_pin.le⟩
 have w:=(rx.2.2.mono (QS_strictMono.monotone (by decide:1000000≤1000001))).mul
  (N36.mq (le_refl 1000001))
 have m:=(Grow.trans_much (Grow.change w (QS_cmp 1000001).1)
  (Q_gap (by decide:1000001<10000000))).abs_lt
 rw [abs_of_pos (Q_pos _)] at m
 rw [wickRatio,inv_mul_le_iff₀ (Q_pos _)]
 exact (inv_mul_le_iff₀ rx.1).mp (((le_abs_self _).trans m.le).trans_eq rfl) |>.trans_eq (mul_comm _ _)
set_option synthInstance.maxSize 2048 in
theorem Regular.sized (rx:Regular x):Sized x:=rx.wide.sized
set_option synthInstance.maxSize 2048 in
theorem Sized.width (z:Archive) (sx:Sized x):z.main.Width x:=⟨sx.1.le,sx.2.1.mono (pin_d z)⟩
set_option synthInstance.maxSize 2048 in
theorem Regular.width (z:Archive) (rx:Regular x):z.main.Width x:=rx.sized.width z
namespace Inspection
variable (i:Inspection z p h)
include i
set_option synthInstance.maxSize 2048 in
theorem log:Regular p.log:=by
 refine ⟨p.log_pos,B35.down i.num p.log_pos.le p.log_bounds.2,
  B35.down (B35.twoMod gS) (inv_pos.mpr p.log_pos).le ?_⟩
 rw [inv_le_comm₀ p.log_pos zero_lt_two]
 simpa only [one_div] using p.log_bounds.1
set_option synthInstance.maxSize 2048 in
theorem pay (hs:s.Good gS):Regular (s.t* p.log):=by
 exact ⟨mul_pos s.t_pos i.log.1,hs.1.2.2.mul i.log.2.1,by rw [mul_inv];exact hs.2.1.mul i.log.2.2⟩
set_option synthInstance.maxSize 2048 in
theorem depth_G:z.main.G.Mod h:=i.depth.mono (gS_G z)
set_option synthInstance.maxSize 2048 in
abbrev r (_:Inspection z p h):=z.main.G.res h
theorem within:0≤ i.r∧ i.r≤ z.main.B:=by
 unfold r
 exact ⟨B35.nonneg i.depth_G i.nonneg,
  (z.main.bar29 (i.depth.mono (gS_pin.le.trans (pin_d z)))).trans (by linarith only [z.main.B_pos])⟩
set_option synthInstance.maxSize 2048 in
theorem val:(pec gS.v i.r.val h)∧ gS.Mod i.r.val:=by
 unfold r
 exact ⟨Scale.Tiny.mono (AlmostEq.symm (Scale.res_approx i.depth_G)) (gS_G z),
  B35.resMod (gS_G z) i.depth⟩
end Inspection
set_option synthInstance.maxSize 2048 in
def Output.density (o:Output z) (u):=((o.K 1).cut u).dim.val
set_option synthInstance.maxSize 2048 in
theorem Output.density_bound (o:Output z) (u):
  0≤ o.density u∧ o.density u≤ 1∧ gS.Mod (o.density u):=by
 have e:=((o.K 1).cut u).dim_le
 rw [z.main.dim_V (regular_one.width z),Scale.res_one] at e
 unfold density
 have n:=Scale.R.val_le.mpr ((o.K 1).cut u).dim_nonneg
 rw [Scale.R.val_zero] at n
 have t:=Scale.R.val_le.mpr e
 rw [Scale.R.val_one] at t
 exact ⟨n,t,B35.down gS.mod_one n t⟩
namespace Dawn
variable [PlaceAPI] {o:Output z} (d:Dawn o)
include d
theorem density_res (hs:s.Good pin) (u):
  (pec gS.v ((((o.Y s).cut u).dim/ z.main.G.res s.mu).val) (o.density u)):=by
 have e:=d.lengthK hs regular_one.wide u
 rw [Scale.res_one,div_one] at e
 unfold Output.density
 exact AlmostEq.symm ((C38.same (gS_G z)).mp e)
theorem density (hs:s.Good pin) (u):
  (pec gS.v (((o.Y s).cut u).dim.val/ s.mu) (o.density u)):=
 AlmostEq.trans (frac_res_at (gS_G z) ((Slot.mu35 hs.1).mono (pin_G z)) ((Slot.miMu37 hs).mono (pin_G z)) s.mu_pos _)
  (d.density_res hs u)
set_option synthInstance.maxSize 2048 in
theorem densityY (hs:s.Good pin) (m:gS.Mod s.mu) (u):
  (pec gS.v (((o.Y s).cut u).dim.val) (s.mu* o.density u)):=by
 have e:=AlmostEq.mul_left (d.density hs u) m
 rwa [mul_div_cancel₀ _ s.mu_pos.ne'] at e
theorem density_wide (wx:Wide x) (u):
  (pec gS.v (((o.K x).cut u).dim.val/ x) (o.density u)):=by
 have s:=wx.sized
 have l:low0.Good pin:=Slot.good37 low0_low.good (QS_strictMono.monotone (by decide:20000000≤30000000))
 refine AlmostEq.trans (frac_res_at (gS_G z) (s.2.1.mono (pin_G z)) (s.2.2.mono (pin_G z)) s.1 _)
   (AlmostEq.trans ?_ (d.density_res l u))
 exact (C38.same (gS_G z)).mp (d.lengthK l wx u)
theorem densityK (rx:Regular x) (u):
  (pec gS.v (((o.K x).cut u).dim.val) (x* o.density u)):=by
 have e:=AlmostEq.mul_left (d.density_wide rx.wide u) rx.2.1
 rwa [mul_div_cancel₀ _ rx.1.ne'] at e
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
end
section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zj:= @Models.reidx j G e s
private abbrev tr67 {P:G→Prop}:= @tr_readProp j G P e s
private abbrev Y {B:Unit→Type v} {w:Sample→B ()}:= @models_push j Unit B I Prog.empty x (fun _=>()) w models_empty
private abbrev Z:= @models_push j G A I e x s y
private abbrev O:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev T {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
noncomputable section
open OAI.NumberTheory.EllipticRank in
private abbrev zF (z:FQ.Input):=zu OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.empty (fun _=>FQ.Frame) z.2
end
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
namespace Quote
variable {a b c:z.Reg}
open NSA.Transfer.Prog NSA.ShelfModel Filter
variable (y:z.Ore b) (test:(NSA.Arr (z.Ω) (z.Map (z.pair a b) c)))
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
private theorem omegaRep67 {j:Stage} {F:Sample→Frame} (hf:Rep j z.f F):
  Rep j z.Ω (fun i=>(F i).roll.Ω):=
 rep_readType (Σ _:Unit,Frame) (fun q=>q.2.roll.Ω) (zF z) (fun i=>⟨(),F i⟩)
  (models_push Unit (fun _=>Frame) (fixed Frame) Prog.empty z.f (fun _=>()) F models_empty hf)
section
variable {j:Stage} {F:Sample→Frame}
private theorem shapes67 (h:Rep j z.f F):
 Rep j z.shapes (fun i=>Shape (F i).g):=O (Y h)
variable {A B C:∀ i,Shape (F i).g}
private theorem ores67 (h:Rep j z.f F) (ha:Rep j a.1 A):
 Rep j (z.Ore a) (fun i=>Bundle (F i).C (A i)):=O (Z (Y h) ha)
private theorem pair67 (h:Rep j z.f F) (ha:Rep j a.1 A) (hb:Rep j b.1 B):
 Rep j (z.pair a b).1 (fun i=>(A i).prod (B i)):=zr (Z (Z (Y h) ha) hb)
private theorem map67 (h:Rep j z.f F) (ha:Rep j a.1 A) (hb:Rep j b.1 B):
 Rep j (z.Map a b) (fun i=>Shape.Hom (A i) (B i)):=O (Z (Z (Y h) ha) hb)
end
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
def tender:(NSA.fixed ℝ):=(zv (zu (zu (zu (zu (zu (zF z) (λ q=>Shape q.2.g) a.1) (λ q=>Shape q.1.2.g) b.1) (λ q=>Shape q.1.1.2.g) c.1) (λ q=>Bundle (q.1.1.1.2.C) q.1.2) y) (λ q=>(q.1.1.1.1.2.roll.Ω)→Shape.Hom (Shape.prod q.1.1.1.2 q.1.1.2) q.1.2) test) (λ q=>ℝ) (λ q=>Flux.Quote.bid q.1.1.1.1.1.2 q.1.2 q.2) (fixed ℝ) (by
 obtain ⟨j,F,hf⟩:=exists_rep_hy z.f
 obtain ⟨r,A,ha⟩:=(shapes67 hf).exists_rep a.1
 obtain ⟨s,B,hb⟩:=(shapes67 (T hf r)).exists_rep b.1
 obtain ⟨l,C,hc⟩:=(shapes67 (T (T hf r) s)).exists_rep c.1
 have e:=T (T (T hf r) s) l
 obtain ⟨g,D,hd⟩:=(ores67 (a:=b) e (T hb l)).exists_rep y
 have h:=T e g
 have x:=T (T (T ha s) l) g
 have w:=T (T hb l) g
 have q:=T hc g
 have hmap:=map67 (a:=z.pair a b) (b:=c) h (pair67 (a:=a) (b:=b) h x w) q
 obtain ⟨m,U,hu⟩:=(rep_arr (omegaRep67 h) hmap).exists_rep test
 exact zf (Z (Z (Z (Z (Z (Y (T h m)) (T x m)) (T w m)) (T q m)) (T hd m)) hu) (zs ℝ)))
set_option maxHeartbeats 900000 in
theorem legal_tender:Legal (@tender z):=by
 refine lF fun _ _ x=>pF fun _ s _ w=>pF fun _ t _ v=>pF fun _ r _ l=>pF fun J d _ e=>?_
 have a:=plot_val ((((x.reindex s).reindex t).reindex r).reindex d)
 have b:=plot_val (((w.reindex t).reindex r).reindex d)
 have c:=plot_val ((v.reindex r).reindex d)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (lA (zF z) J) a) b) c) (l.reindex d)) e)
def Eligible (r:Pool z):=Prog.readProp _ (fun ρ=>
 ∀ (i:((ρ.1).2).l.I),(ρ.2) (((ρ.1).2).l.slot i)) (Prog.push _ (λ ρ=>
 (((ρ.1).1).2).C.Key→Prop) (Book z) (Prog.push _ (λ ρ=>Bundle ((ρ.1).2).C (ρ.2)) (Input.Ore z b) (Prog.push
 _ (λ ρ=>Shape (ρ.2).g) (Input.shapes z) (Prog.push _ (λ ρ=>Frame) (fixed Frame) Prog.empty (z.2)) (b.1)) y) (r.1))
end Quote
end Flux
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace Flux
open scoped OAI.NumberTheory.EllipticRank.FQ
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
section
variable [z.G.Small z.Ω] {f g:z.Ω→z.G.R}
theorem meanRoll_const (x:z.G.R):z.meanRoll (fun _=>x)=x:=by
 rw [Input.meanRoll,Scale.sum_const,mul_div_cancel_left₀ _ Quote.roll_pos.ne']
theorem meanRoll_add (hf:Legal f) (hg:Legal g):
  z.meanRoll (fun t=>f t+g t)=z.meanRoll f+z.meanRoll g:=by
 rw [Input.meanRoll,Scale.sum_add hf hg,add_div];rfl
theorem meanRoll_sub (hf:Legal f) (hg:Legal g):
  z.meanRoll (fun t=>f t-g t)=z.meanRoll f-z.meanRoll g:=by
 rw [Input.meanRoll,Scale.sum_sub hf hg,sub_div];rfl
theorem meanRoll_mul (x:z.G.R) (hf:Legal f):
  z.meanRoll (fun t=>x*f t)=x*z.meanRoll f:=by
 rw [Input.meanRoll,Scale.sum_mul _ hf,mul_div_assoc];rfl
theorem meanRoll_mono (hf:Legal f) (hg:Legal g) (h:∀ t,f t≤g t):
  z.meanRoll f≤z.meanRoll g:=
 div_le_div_of_nonneg_right (Scale.sum_mono hf hg h) Quote.roll_pos.le
end
namespace Stamp
section
variable {G:Scale} {kx:Sig G} {C:HX G kx} {A B D:kx.Wire}
open Knobs
def throwMap (f:kx.Arr B A) (g:kx.Arr B D):
  kx.Arr (prod A B) (prod A D):=
 Arr.pair (fst .. + f.comp (snd ..)) (g.comp (snd ..))
private theorem dim_pair (N:C.Zone B) (f:kx.Arr B A) (g:kx.Arr B D):
  (N.image (f.pair g)).dim=((N.ker g).image f).dim+(N.image g).dim:=by
 let M:=N.image (f.pair g)
 change M.dim=_
 have im:M.image (snd ..)=N.image g:=by
  apply Zone.ext
  intro x
  simp [M,Zone.mem_image]
 have ki:((M.ker (snd ..)).image (fst ..))=(N.ker g).image f:=by
  apply Zone.ext
  intro x
  simp [M,Zone.mem_image,Zone.mem_ker,and_assoc]
 rw [←Zone.dim_ker_add_image M (snd ..),im,←ki,Zone.dim_image_of_inj (f:=fst A D)]
 simp+contextual [Pin.forall_pair]
theorem dim_throw (U:C.Zone A) (N:C.Zone B) (f:kx.Arr B A) (g:kx.Arr B D):
  2*((U.prod N).image (throwMap f g)).dim=
  (U.travel ((N.ker g).image f)+U.dim)+((N.image g).dim+(N.image (f.pair g)).dim):=by
 have im:(U.prod N).image (g.comp (snd ..))=N.image g:=by
  rw [Zone.image_comp,Zone.prod_image_snd]
 have ki:((U.prod N).ker (g.comp (snd ..))).image (fst .. + f.comp (snd ..))=
   U⊔ (N.ker g).image f:=by
  apply Zone.ext
  intro x
  simp [Zone.mem_image,Zone.mem_sup,Zone.mem_prod,Zone.mem_ker,Pin.exists_pair,and_assoc]
 rw [throwMap,dim_pair,dim_pair,im,ki,Zone.travel_sup]
 ring
end
open Knobs Quote
variable {a b c:z.Reg}
def blank (a:z.Reg) (g:(NSA.Arr (z.Ω) (z.Map b c))):
  (NSA.Arr (z.Ω) (z.Map (z.pair a b) (z.pair a c))):=
 opack (fun i=>((Knobs.id (K:=z.knobs) a).prod (g i)))
variable (y:z.Ore b) (f:(NSA.Arr (z.Ω) (z.Map b a))) (g:(NSA.Arr (z.Ω) (z.Map b c)))
def joint:(NSA.Arr (z.Ω) (z.Map b (z.pair a c))):=
 opack (fun i=>Arr.pair (K:=z.knobs) (f i) (g i))
def test:(NSA.Arr (z.Ω) (z.Map (z.pair a b) (z.pair a c))):=
 opack (fun i=>throwMap (kx:=z.sig) (f i) (g i))
def ink:(NSA.fixed ℝ):=
 (tender y (blank a g)+tender y (blank a (joint f g)))/2-tender y (test f g)
variable [z.G.Small z.Ω]
set_option maxHeartbeats 650000 in
private theorem legalThrow67 {G:Scale} {k:Sig G}:Legal (@throwMap G k):=by
 refine lF fun _ _ x=>pF fun _ s _ w=>pF fun _ t _ v=>pF fun _ r _ l=>pF fun J d _ e=>?_
 have a:=(((x.reindex s).reindex t).reindex r).reindex d
 have b:=((w.reindex t).reindex r).reindex d
 have c:=(v.reindex r).reindex d
 have ab:=((Knobs.Coherent.legal_prod (K:=k.toKnobs)).map a).app b
 have fstp:=((Knobs.Coherent.legal_fst (K:=k.toKnobs)).map a).app b
 have sndp:=((Knobs.Coherent.legal_snd (K:=k.toKnobs)).map a).app b
 have cp:=((Knobs.Coherent.legal_comp (K:=k.toKnobs)).map ab).app b
 have left:=(((cp.app a).app (l.reindex d)).app sndp)
 have right:=(((cp.app c).app e).app sndp)
 have sum:=((((Knobs.Coherent.legal_hadd (K:=k.toKnobs)).map ab).app a).app fstp).app left
 exact (((((Knobs.Coherent.legal_pair (K:=k.toKnobs)).map a).app c).app ab).app sum).app right
set_option maxHeartbeats 650000 in
private theorem blankPlot67 {J:Probe} {a b c:J→z.Reg} {g:∀ i,NSA.Arr z.Ω (z.Map (b i) (c i))}
 (x:Plot a) (y:Plot b) (w:Plot c) (v:Plot g):Plot (fun i=>blank (a i) (g i)):=by
 refine @plot_opack J _ _ (fun _=>Scale.Small.testable z.G z.Ω) _ (lA z.Ω J) ((z.legal_map.map ((z.legal_pair.map x).app y)).app
  ((z.legal_pair.map x).app w)) ?_
 refine pF fun I r _ i=>?_
 have A:=x.reindex r
 have B:=y.reindex r
 have C:=w.reindex r
 have k:=(((legal_ieval.map (lA z.Ω I)).app ((z.legal_map.map B).app C)).app (v.reindex r)).app i
 exact ((((((Knobs.legal_Arr_prod (K:=z.knobs)).map A).app A).app B).app C).app
   ((Knobs.Coherent.legal_id (K:=z.knobs)).map A)).app k
set_option maxHeartbeats 650000 in
private theorem jointPlot67 {J:Probe} {a b c:J→z.Reg} {f:∀ i,NSA.Arr z.Ω (z.Map (b i) (a i))}
 {g:∀ i,NSA.Arr z.Ω (z.Map (b i) (c i))} (x:Plot a) (y:Plot b) (w:Plot c) (u:Plot f) (v:Plot g):
 Plot (fun i=>joint (f i) (g i)):=by
 refine @plot_opack J _ _ (fun _=>Scale.Small.testable z.G z.Ω) _ (lA z.Ω J) ((z.legal_map.map y).app ((z.legal_pair.map x).app w)) ?_
 refine pF fun I r _ i=>?_
 have A:=x.reindex r
 have B:=y.reindex r
 have C:=w.reindex r
 have k:=(((legal_ieval.map (lA z.Ω I)).app ((z.legal_map.map B).app A)).app (u.reindex r)).app i
 have l:=(((legal_ieval.map (lA z.Ω I)).app ((z.legal_map.map B).app C)).app (v.reindex r)).app i
 exact (((((Knobs.Coherent.legal_pair (K:=z.knobs)).map A).app C).app B).app k).app l
set_option maxHeartbeats 650000 in
private theorem testPlot67 {J:Probe} {a b c:J→z.Reg} {f:∀ i,NSA.Arr z.Ω (z.Map (b i) (a i))}
 {g:∀ i,NSA.Arr z.Ω (z.Map (b i) (c i))} (x:Plot a) (y:Plot b) (w:Plot c) (u:Plot f) (v:Plot g):
 Plot (fun i=>test (f i) (g i)):=by
 refine @plot_opack J _ _ (fun _=>Scale.Small.testable z.G z.Ω) _ (lA z.Ω J) ((z.legal_map.map ((z.legal_pair.map x).app y)).app
   ((z.legal_pair.map x).app w)) ?_
 refine pF fun I r _ i=>?_
 have A:=x.reindex r
 have B:=y.reindex r
 have C:=w.reindex r
 have k:=(((legal_ieval.map (lA z.Ω I)).app ((z.legal_map.map B).app A)).app (u.reindex r)).app i
 have l:=(((legal_ieval.map (lA z.Ω I)).app ((z.legal_map.map B).app C)).app (v.reindex r)).app i
 exact (((((legalThrow67 (k:=z.sig)).map A).app B).app C).app k).app l
set_option maxHeartbeats 950000 in
theorem legal_ink:Legal (@ink z):=by
 refine lF fun _ _ x=>pF fun _ s _ w=>pF fun _ t _ v=>pF fun _ r _ l=>pF fun _ d _ e=>pF fun J o _ g=>?_
 have a:=((((x.reindex s).reindex t).reindex r).reindex d).reindex o
 have b:=(((w.reindex t).reindex r).reindex d).reindex o
 have c:=((v.reindex r).reindex d).reindex o
 have y:=(l.reindex d).reindex o
 have f:=e.reindex o
 have ac:=(z.legal_pair.map a).app c
 have jb:=jointPlot67 (z:=z) a b c f g
 have tv:=((legal_tender (z:=z)).map a).app b
 have tc:=(tv.app ac).app y
 have lv:=tc.app (blankPlot67 (z:=z) a b c g)
 have rv:=((tv.app ((z.legal_pair.map a).app ac)).app y).app (blankPlot67 (z:=z) a b ac jb)
 have sv:=tc.app (testPlot67 (z:=z) a b c f g)
 exact Lift.plot_map₂ (fun x y:ℝ=>x-y) (Lift.plot_map₂ (fun x y:ℝ=>x/y)
  (Lift.plot_map₂ (fun x y:ℝ=>x+y) lv rv) (lA (2:Hy ℝ) J)) sv
variable (m:Mill z)
def echo:=z.meanRoll (fun i=>((m.ingot y).image (g i)).dim)
private theorem legalMeasure67 {d e:z.Reg} (V:m.C.Zone d) (k:NSA.Arr z.Ω (z.Map d e)):
 Legal (fun i=> (V.image (k i)).dim):=by
 refine lF fun J _ h=>?_
 exact ((Zone.legal_dim (C:=m.C)).map (lA e J)).app
  (((((Zone.legal_image (C:=m.C)).map (lA d J)).app (lA e J)).app (lA V J)).app ((lI k).map h))
private theorem plusLegal67 {x y:z.Ω→z.G.R} (u:Legal x) (v:Legal y):
 Legal (fun i=>x i+y i):=lF fun J _ h=>(Scale.legal_add.map (u.map h)).app (v.map h)
set_option maxHeartbeats 780000 in
theorem score_blank (U:m.C.Zone a) (r:z.G.R):
  score m y (blank a g) U r=
  -(2*m.lip*echo y g m)-m.lip*U.dim-r*m.ht U:=by
 have h:z.gaugeAsk m.toQGauge U (m.ingot y) (blank a g)=
    U.dim+echo y g m:=by
  have k:Legal (fun _:z.Ω=>U.dim):=lF fun J _ _=>lA _ J
  rw [←meanRoll_const U.dim,echo,←meanRoll_add k (legalMeasure67 m (m.ingot y) g),Input.gaugeAsk]
  apply congrArg z.meanRoll
  funext i
  letI:Testable z.Ω:=Scale.Small.testable z.G z.Ω
  have e:blank a g i=((Knobs.id (K:=z.knobs) a).prod (g i)):=by
   unfold blank
   refine opack_apply ?_ _
   refine lF fun J _ w=>?_
   exact ((((((Knobs.legal_Arr_prod (K:=z.knobs)).map (lA a J)).app (lA a J)).app
     (lA b J)).app (lA c J)).app (lA (Knobs.id (K:=z.knobs) a) J)).app ((lI g).map w)
  erw [e,Zone.image_prod,Zone.image_id,Zone.dim_prod]
 rw [score,h]
 ring
def mist (i:z.Ω):m.C.Zone a:=((m.ingot y).ker (g i)).image (f i)
omit [z.G.Small z.Ω] in
theorem legal_mist:Legal (mist y f g m):=by unfold mist;exact fun I=>pF fun J r x a_1=>pA (pA (pA (pA (Zone.legal_image J) (lA b J)) (lA a J)) (pA (pA (pA (pA
 (Zone.legal_ker J) (lA b J)) (lA c J)) (lA (m.ingot y) J)) (pA (lI g J) ‹Plot x›))) (pA (lI f J) ‹Plot x›)
set_option maxHeartbeats 1000000 in
theorem ask_test (U:m.C.Zone a):
  2*z.gaugeAsk m.toQGauge U (m.ingot y) (test f g)=
  (z.meanRoll (fun i=>U.travel (mist y f g m i))+U.dim)+
    (echo y g m+echo y (joint f g) m):=by
 have k:Legal (fun _:z.Ω=>U.dim):=lF fun J _ _=>lA _ J
 have u:Legal (fun i=>U.travel (mist y f g m i)):=by
  refine lF fun J _ w=>?_
  exact ((((Zone.legal_travel (C:=m.C)).map (lA a J)).app (lA U J)).app
    ((legal_mist y f g m).map w))
 have v:=legalMeasure67 m (m.ingot y) g
 have w:=legalMeasure67 m (m.ingot y) (joint f g)
 erw [Input.gaugeAsk,←meanRoll_mul 2 (legalMeasure67 m (U.prod (m.ingot y)) (test f g))]
 unfold echo
 conv_rhs=>lhs;rhs;rw [←meanRoll_const U.dim]
 erw [←meanRoll_add u k,←meanRoll_add v w,←meanRoll_add (plusLegal67 u k) (plusLegal67 v w)]
 apply congrArg z.meanRoll
 funext i
 letI:Testable z.Ω:=Scale.Small.testable z.G z.Ω
 have e:test f g i=throwMap (kx:=z.sig) (f i) (g i):=by
  unfold test
  refine opack_apply ?_ _
  refine lF fun J _ x=>?_
  exact (((((legalThrow67 (k:=z.sig)).map (lA a J)).app (lA b J)).app
   (lA c J)).app ((lI f).map x)).app ((lI g).map x)
 have d:joint f g i=Arr.pair (K:=z.knobs) (f i) (g i):=by
  unfold joint
  refine opack_apply ?_ _
  refine lF fun J _ x=>?_
  exact (((((Knobs.Coherent.legal_pair (K:=z.knobs)).map (lA a J)).app (lA c J)).app
   (lA b J)).app ((lI f).map x)).app ((lI g).map x)
 erw [e,d]
 exact dim_throw ..
theorem split_formula (U:m.C.Zone a) (r:z.G.R):
  r*m.ht U+m.lip*z.meanRoll (fun i=>U.travel (mist y f g m i))=
  -(m.lip*(echo y g m+echo y (joint f g) m))-score m y (test f g) U r:=by
 rw [score]
 linear_combination-m.lip*ask_test y f g m U
structure Aware (N:z.Ω→m.C.Zone a) (v:z.G.R):Prop where
 upper (U:m.C.Zone a):
  v≤(1+m.δ)*m.ht U+m.lip*z.meanRoll (fun i=>U.travel (N i))
 lower:∃ W:m.C.Zone a,m.ht W+m.lip*z.meanRoll (fun i=>W.travel (N i))≤v
end Stamp
end Flux
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {z:Input} {r:Zoom z} {m:Mill z} {M:Mill r.high}
-- Provided by B067Lead
namespace Shuttle
variable {c:Chute r m M}
variable {X Y Z T:M.C.Obj} {x y v t:m.C.Obj}
variable {I J:NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
variable (p:Shuttle c X x) (q:Shuttle c Y y) (k:Shuttle c Z v)
namespace Knot
variable {p q k} {f:(HX.Hom (X) (Y))} {g:(HX.Hom (x) (y))}
set_option maxHeartbeats 920000 in
theorem comp {f':(HX.Hom (Y) (Z))} {g':(HX.Hom (y) (v))} (h':q.Knot k f' g') (h:p.Knot q f g):
  p.Knot k (f'.comp f) (g'.comp g):=by
 obtain ⟨a,b,h⟩:=h;obtain ⟨a',b',h'⟩:=h'
 refine ⟨a'.comp a,b'.comp b,λ u=> ?_⟩
 change M.C.act k.out (M.C.act (a'.val.comp a.val) u)=
  M.C.act (Knobs.Arr.comp (K:=r.high.knobs) (r.upMap (a:=y.wire) (b:=v.wire) b'.val) (r.upMap (a:=x.wire) (b:=y.wire) b.val)) (M.C.act p.out u)
 rw [act_comp,act_comp,h',h]
set_option maxHeartbeats 420000 in
set_option synthInstance.maxSize 2048 in
theorem add {f':(HX.Hom (X) (Y))} {g':(HX.Hom (x) (y))} (h:p.Knot q f g) (h':p.Knot q f' g'):
  p.Knot q (f+f') (g+g'):=by
 obtain ⟨a,b,h⟩:=h;obtain ⟨a',b',h'⟩:=h'
 refine ⟨a.add a',b.add b',λ u=> ?_⟩
 change M.C.act q.out (M.C.act (a.val+a'.val) u)=
  M.C.act (r.upMap (a:=x.wire) (b:=y.wire) b.val+r.upMap (a:=x.wire) (b:=y.wire) b'.val) (M.C.act p.out u)
 erw [M.C.act_add_map a.val,M.C.act_add_map (r.upMap (a:=x.wire) (b:=y.wire) b.val),act_add,h,h']
set_option maxHeartbeats 780000 in
set_option synthInstance.maxSize 2048 in
theorem image (h:p.Knot q f g) (U:X.Sub):
  q.send (f.image U)=g.image (p.send U):=by
 obtain ⟨a,b,h⟩:=h
 apply Obj.Sub.zone_injective
 rw [←a.hom,←b.hom,zone,Descends.zone_image,Descends.zone_image,zone,Cable.zip_sup,q.den]
 congr 1
 unfold Cable.zip
 have e:(U.zone.image a.val).image q.out=
   (U.zone.image p.out).image (r.upMap (a:=x.wire) (b:=y.wire) b.val):=by
  rw [←Zone.image_comp,←Zone.image_comp]
  apply Zone.ext
  intro u
  simp [Zone.mem_image,h]
 exact (congrArg (c.drop (a:=y.wire)) e).trans
  (c.drop_image (a:=x.wire) (b:=y.wire) (U.zone.image p.out) b.val)
end Knot
end Shuttle
end FQ
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
variable {m:Mill z} {X Y Z:m.C.Obj}
variable {I:NSA.Obj.{0}} [z.G.Small I] {A:I→m.C.Obj}
theorem charge_nonneg (U:X.Sub):0≤charge m U:=m.ht_isWeight.nonneg _
theorem charge_change (U V:X.Sub):
  charge m U≤charge m V+m.lip*U.travel V:=by
 rw [←HX.Obj.Sub.travel_zone]
 exact m.ht_change ..
theorem charge_submod (U V:X.Sub):
  charge m (U⊓ V)+charge m (U⊔ V)≤charge m U+charge m V:=
 m.ht_isWeight.submod ..
theorem charge_prod (U:X.Sub) (V:Y.Sub):
  charge m (U.prod V)=charge m U+charge m V:=
 m.ht_isWeight.prod U.zone V.zone
theorem charge_pi (U:∀ i,(A i).Sub) (hA:Legal A:=by solve_by_elim [legal_auto]) (hU:Legal U:=by solve_by_elim [legal_auto]):
  charge m (HX.Obj.Sub.pi U)=Scale.sum (fun i=>charge m (U i)):=by
 rw [charge,HX.Obj.Sub.zone_pi hA hU]
 exact m.ht_isWeight.pi (λ i=>(U i).zone) (lF fun _ _ e=>HX.Obj.legal_wire.map (hA.map e))
   (lF fun _ _ e=>(HX.Obj.Sub.legal_zone.map (hA.map e)).app (hU.map e))
theorem charge_pow (U:X.Sub) (I:NSA.Obj.{0}) [z.G.Small I]:
  charge m (U.pow I)=z.G.res (hcard I)*charge m U:=by
 rw [HX.Obj.Sub.pow,charge_pi (fun _=>U) (lF fun _ _ _=>lA _ _) (lF fun _ _ _=>lA _ _),Scale.sum_const]
theorem Bare.prod (h:Bare X) (k:Bare Y):Bare ((HX.Obj.prod (X) (Y))):=
 ⟨m.ht_isWeight.prod_zero h.1 k.1,m.ht_isWeight.prod_zero h.2 k.2⟩
theorem Bare.pi (h:∀ i,Bare (A i)) (hA:Legal A:=by solve_by_elim [legal_auto]):Bare (HX.Obj.pi A):=by
 rw [Bare,HX.Obj.pi_num hA,HX.Obj.pi_den]
 have g:Legal (fun i=>(A i).wire):=lF fun _ _ e=>HX.Obj.legal_wire.map (hA.map e)
 exact ⟨m.ht_isWeight.pi_zero (λ i=>(h i).1) g (lF fun _ _ e=>HX.Obj.legal_num.map (hA.map e)),
  m.ht_isWeight.pi_zero (λ i=>(h i).2) g (lF fun _ _ e=>HX.Obj.legal_den.map (hA.map e))⟩
theorem Bare.pow (h:Bare X) (I:NSA.Obj.{0}) [z.G.Small I]:Bare (X.pow I):=
 Bare.pi (fun _=>h) (lF fun _ _ _=>lA _ _)
theorem Bare.charge_bot (h:Bare X):charge m (⊥:X.Sub)=0:=h.2
theorem Bare.charge_top (h:Bare X):charge m (⊤:X.Sub)=0:=h.1
private theorem grade_desc
  {u:z.sig.Arr X.wire Y.wire} (h:Descends X Y u) (U:X.Sub) (V:Y.Sub):
  charge m (U⊓ h.hom.preimage V)+charge m (h.hom.image U⊔ V)≤
    charge m U+charge m V:=by
 unfold charge
 rw [HX.Obj.Sub.zone_inf,HX.Obj.Sub.zone_sup,h.zone_image,h.zone_preimage]
 have e:U.zone⊓ X.num.whereIn u V.zone=U.zone.whereIn u V.zone:=by
  apply Zone.ext;intro x
  simp only [Zone.mem_inf,Zone.mem_whereIn]
  exact ⟨fun e=>⟨e.1,e.2.2⟩,fun e=>⟨e.1,U.hi e.1,e.2⟩⟩
 rw [sup_assoc,sup_eq_right.mpr V.lo,e]
 exact m.ht_isWeight.grade_whereIn ..
variable {f:(HX.Hom (X) (Y))}
theorem charge_spell (p:Spell f) (U:X.Sub) (V:Y.Sub):
  charge m (U⊓ f.preimage V)+charge m (f.image U⊔ V)≤charge m U+charge m V:=by
 simpa only [p.hom] using grade_desc p.desc U V
theorem charge_image_fst_le (U:((HX.Obj.prod (X) (Y))).Sub):
  charge m ((Hom.fst X Y).image U)≤charge m U:=by
 have h:=Zone.image_mono (Knobs.fst X.wire Y.wire) U.lo
 have k:X.den≤U.zone.image (Knobs.fst ..):=
  le_trans (Zone.prod_image_fst X.den Y.den).symm.le h
 rw [Hom.fst,charge,Descends.zone_image,sup_eq_left.mpr k]
 exact m.ht_isWeight.image_le ..
theorem Clean.splice (h:Clean f) (U:X.Sub) (V:Y.Sub):
  charge m (U⊓ f.preimage V)+charge m (f.image U⊔ V)≤charge m U+charge m V:=by
 let G:=f.graph⊓ (Hom.fst X Y).preimage U
 let H:=G⊓ (Hom.snd X Y).preimage V
 have e:(Hom.snd X Y).image G=f.image U:=by
  apply HX.Obj.Sub.ext;intro x
  simp [G,Hom.mem_image,HX.Obj.El.exists_pair,and_assoc]
 have d:(Hom.fst X Y).image H=U⊓ f.preimage V:=by
  apply HX.Obj.Sub.ext;intro x;simp [H,G,Hom.mem_image,HX.Obj.El.exists_pair,and_assoc]
 rw [←d,←e]
 have s:=charge_spell (Spell.fst X Y) f.graph U
 rw [show charge m f.graph=0 from h,zero_add] at s
 exact (add_le_add (charge_image_fst_le H) le_rfl).trans
  ((charge_spell (Spell.snd X Y) G V).trans
   (add_le_add ((le_add_of_nonneg_right (charge_nonneg _)).trans s) le_rfl))
theorem Clean.zero_num (h:Clean f):charge m (⊤:X.Sub)=0:=by
 have e:(Hom.fst X Y).image f.graph= ⊤:=by
  apply HX.Obj.Sub.ext;intro x;simp [Hom.mem_image,HX.Obj.El.exists_pair]
 rw [←e]
 exact le_antisymm ((charge_image_fst_le _).trans_eq h) (charge_nonneg _)
theorem Clean.zero_den (h:Clean f):charge m (⊥:Y.Sub)=0:=by
 have s:=charge_spell (Spell.fst X Y) f.graph ⊥
 have e:f.graph⊓ (Hom.fst X Y).preimage ⊥ = (⊥:X.Sub).prod ⊥:=by
  apply HX.Obj.Sub.ext;intro x;simp;rw [and_comm];exact and_congr_right fun hx=>by rw [hx,Hom.apply_zero,eq_comm]
 rw [e,charge_prod,show charge m f.graph=0 from h,sup_bot_eq] at s
 exact le_antisymm (by linarith [charge_nonneg ((Hom.fst X Y).image f.graph)]) (charge_nonneg _)
theorem Clean.charge_image_le (h:Clean f) (U:X.Sub):
  charge m (f.image U)≤charge m U:=by
 have s:=h.splice U ⊥
 rw [sup_bot_eq,h.zero_den,add_zero] at s
 exact (le_add_of_nonneg_left (charge_nonneg _)).trans s
theorem Clean.charge_preimage_le (h:Clean f) (V:Y.Sub):
  charge m (f.preimage V)≤charge m V:=by
 have s:=h.splice ⊤ V
 rw [top_inf_eq,h.zero_num,zero_add] at s
 exact (le_add_of_nonneg_right (charge_nonneg _)).trans s
theorem Clean.spell (p:Spell f) (x:Bare X) (y:Bare Y):Clean f:=by
 have g:((Hom.id X).pair f).image ⊤ = f.graph:=by
  apply HX.Obj.Sub.ext;intro a;rw [Hom.mem_image];simp
  constructor
  · rintro ⟨_,rfl⟩;simp
  · intro h
    exact ⟨a.fst,by simp [h]⟩
 have s:=charge_spell ((Spell.id X).pair p) ⊤ ⊥
 rw [x.charge_top,(x.prod y).charge_bot,zero_add,sup_bot_eq,g] at s
 exact le_antisymm ((le_add_of_nonneg_left (charge_nonneg _)).trans s) (charge_nonneg f.graph)
theorem Clean.zero (x:Bare X) (y:Bare Y):Clean (0:(HX.Hom (X) (Y))):=
 .spell (.zero ..) x y
theorem Clean.id (x:Bare X):Clean (Hom.id X):= .spell (.id _) x x
def Washed (U:X.Sub):=charge m U=0
theorem Clean.washed_graph (h:Clean f):Washed f.graph:=h
theorem Bare.washed_top (x:Bare X):Washed (⊤:X.Sub):=x.charge_top
theorem Bare.washed_bot (x:Bare X):Washed (⊥:X.Sub):=x.charge_bot
namespace Washed
variable {U:X.Sub} {V:Y.Sub}
theorem image (hu:Washed U) (h:Clean f):Washed (f.image U):=
 le_antisymm ((h.charge_image_le U).trans_eq hu) (charge_nonneg _)
theorem preimage (hv:Washed V) (h:Clean f):Washed (f.preimage V):=
 le_antisymm ((h.charge_preimage_le V).trans_eq hv) (charge_nonneg _)
theorem viaImage (hu:Washed U) (p:Spell f) (y:Bare Y):Washed (f.image U):=by
 have s:=charge_spell p U ⊥
 rw [sup_bot_eq,y.charge_bot,hu,add_zero] at s
 exact le_antisymm ((le_add_of_nonneg_left (charge_nonneg _)).trans s) (charge_nonneg _)
theorem viaPre (hv:Washed V) (p:Spell f) (x:Bare X):Washed (f.preimage V):=by
 have s:=charge_spell p ⊤ V
 rw [top_inf_eq,x.charge_top,hv,add_zero] at s
 exact le_antisymm ((le_add_of_nonneg_right (charge_nonneg _)).trans s) (charge_nonneg _)
theorem prod (hu:Washed U) (hv:Washed V):Washed (U.prod V):=
 m.ht_isWeight.prod_zero hu hv
theorem inf {T:X.Sub} (hu:Washed U) (ht:Washed T):Washed (U⊓ T):=
 m.ht_isWeight.inf_zero hu ht
theorem sup {T:X.Sub} (hu:Washed U) (ht:Washed T):Washed (U⊔ T):=
 m.ht_isWeight.sup_zero hu ht
theorem pi {T:∀ i,(A i).Sub} (h:∀ i,Washed (T i))
  (hA:Legal A:=by solve_by_elim [legal_auto]) (hT:Legal T:=by solve_by_elim [legal_auto]):Washed (HX.Obj.Sub.pi T):=by
 rw [Washed,charge_pi T hA hT]
 unfold Washed at h
 simp only [h,Scale.sum_const,mul_zero]
end Washed
end Flux
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
namespace Quote
-- Provided by B067Code
variable {a b c:z.Reg}
open NSA.Transfer.Prog NSA.ShelfModel Filter
section
variable {j:Stage} {F:Sample→Frame} {A B C:∀ i,Shape (F i).g}
private theorem shapesN67 (h:Rep j z.f F):
 Rep j z.shapes (fun i=>Shape (F i).g):=O (Y h)
private theorem volN67 {x:z.shapes} (h:Rep j z.f F) (u:Rep j x A):
 Rep j (z.vol x) (fun i=>(A i).vol):=zr (Z (Y h) u)
private theorem idN67 (h:Rep j z.f F) (u:Rep j a.1 A):
 Rep j (@Knobs.id z.knobs a) (fun i=>(LinearMap.id:Shape.Hom (A i) (A i))):=zr (Z (Y h) u)
set_option maxHeartbeats 700000 in
set_option synthInstance.maxSize 2048 in
private theorem compN67 (h:Rep j z.f F) (x:Rep j a.1 A) (v:Rep j b.1 B) (w:Rep j c.1 C)
 {f:z.Map a b} {g:z.Map b c} {p:∀i,Shape.Hom (A i) (B i)} {q:∀i,Shape.Hom (B i) (C i)}
 (l:Rep j g q) (e:Rep j f p):
 Rep j (@Knobs.Arr.comp z.knobs a b c g f) (fun i=>(q i).comp (p i)):=
 zr (Z (Z (Z (Z (Z (Y h) x) v) w) l) e)
private theorem oreN67 (h:Rep j z.f F) (u:Rep j b.1 B):
 Rep j (z.Ore b) (fun i=>Bundle (F i).C (B i)):=O (Z (Y h) u)
private theorem countN67 (h:Rep j z.f F) (u:Rep j b.1 B)
 {y:z.Ore b} {D:∀i,Bundle (F i).C (B i)} (e:Rep j y D):
 Rep j (z.countOre y) (fun i=>((D i).l.size:ℝ)):=zr (Z (Z (Y h) u) e)
end
section
variable {j:Stage} {F:Sample→Frame} {A B:∀ i,Shape (F i).g}
private theorem codeN67 (h:Rep j z.f F) (u:Rep j a.1 A):
 Rep j (codeReg a).1 (fun i=>(A i).code.shape):=zr (Z (Y h) u)
private theorem homN67 (h:Rep j z.f F) (u:Rep j a.1 A) (v:Rep j b.1 B):
 Rep j (z.Map a b) (fun i=>Shape.Hom (A i) (B i)):=O (Z (Z (Y h) u) v)
end
private abbrev shapeSpace67:=Σ q:(Σ _:Unit,Frame),Shape q.2.g
section
variable {j:Stage} {F:Sample→Frame} {A:∀ i,Shape (F i).g}
set_option maxHeartbeats 600000 in
private theorem enN67 (h:Rep j z.f F) (u:Rep j a.1 A):
 NSA.Rep j (encode a) (fun i=>(A i).codeIso.toLinearMap):=by
 unfold encode
 refine rep_read shapeSpace67 (fun q=>Shape.Hom q.2 q.2.code.shape) (fun q=>q.2.codeIso.toLinearMap) _ (z.Map a (codeReg a)) _ (fun i=>⟨⟨(),F i⟩,A i⟩) ?_
 exact Z (Y h) u
set_option maxHeartbeats 600000 in
private theorem deN67 (h:Rep j z.f F) (u:Rep j a.1 A):
 NSA.Rep j (decode a) (fun i=>(A i).codeIso.symm.toLinearMap):=by
 unfold decode
 refine rep_read shapeSpace67 (fun q=>Shape.Hom q.2.code.shape q.2) (fun q=>q.2.codeIso.symm.toLinearMap) _ (z.Map (codeReg a) a) _ (fun i=>⟨⟨(),F i⟩,A i⟩) ?_
 exact Z (Y h) u
end
variable (y:z.Ore b) (test:(NSA.Arr (z.Ω) (z.Map (z.pair a b) c)))
private abbrev fogSpace67:=Σ q:shapeSpace67,Bundle q.1.2.C q.2
private abbrev fogEnv67:Prog.Env fogSpace67:=
 zu (zu (zF z) (fun q=>Shape q.2.g) b.1) (fun q=>Bundle q.1.2.C q.2) y
set_option maxHeartbeats 970000 in
set_option synthInstance.maxSize 2048 in
abbrev fogReg:z.Reg:=
 let u:z.shapes:=Prog.read fogSpace67 (fun q=>Shape q.1.1.2.g)
   (fun q=>fog q.1.1.2 q.2) (fogEnv67 y) z.shapes (by
    obtain ⟨j,F,r⟩:=exists_rep_hy z.f
    obtain ⟨s,B,v⟩:=(shapesN67 r).exists_rep b.1
    obtain ⟨t,D,l⟩:=(oreN67 (b:=b) (T r s) v).exists_rep y
    have h:=T (T r s) t
    have e:=T v t
    exact Prog.fits _ _ _ _ _ _ (Z (Z (Y h) e) l) (shapesN67 h))
 ⟨u,by
  have:z.vol (u)=z.sz b:=by
    obtain ⟨j,F,r⟩:=exists_rep_hy z.f
    obtain ⟨s,B,v⟩:=(shapesN67 r).exists_rep b.1
    obtain ⟨t,D,l⟩:=(oreN67 (b:=b) (T r s) v).exists_rep y
    have h:=T (T r s) t
    have e:=T v t
    have g:Rep t.stage u (fun i=>fog (F (s (t i))) (D i)):=zr (Z (Z (Y h) e) l)
    exact ((volN67 h g).eq_iff (volN67 h e)).mpr (Eventually.of_forall fun i=>
     (Shape.vol_eq_of_iso (packIso _ (D i))).symm)
  unfold Input.Active;rw [this];exact b.property⟩
private theorem fogShape67 {j:Stage} {F:Sample→Frame} {B:∀i,Shape (F i).g}
 {D:∀i,Bundle (F i).C (B i)} (f:Rep j z.f F) (w:Rep j b.1 B) (l:Rep j y D):
 Rep j (fogReg y).1 (fun i=>fog (F i) (D i)):=by
 refine rep_read fogSpace67 (fun q=>Shape q.1.1.2.g) (fun q=>fog q.1.1.2 q.2)
   (fogEnv67 y) z.shapes _ (fun i=>⟨⟨⟨(),F i⟩,B i⟩,D i⟩) ?_
 exact Z (Z (Y f) w) l
set_option maxHeartbeats 450000 in
set_option synthInstance.maxSize 2048 in
def fogEncode:z.knobs.Arr b (fogReg y):=
 Prog.read fogSpace67 (fun q=>Shape.Hom q.1.2 (fog q.1.1.2 q.2))
  (fun q=>(packIso q.1.1.2 q.2).toLinearMap) (fogEnv67 y) (z.Map b (fogReg y)) (by
   obtain ⟨j,F,r⟩:=exists_rep_hy z.f
   obtain ⟨s,B,v⟩:=(shapesN67 r).exists_rep b.1
   obtain ⟨t,D,l⟩:=(oreN67 (b:=b) (T r s) v).exists_rep y
   have h:=T (T r s) t
   have e:=T v t
   have v:=fogShape67 y h e l
   exact Prog.fits _ _ _ _ _ _ (Z (Z (Y h) e) l)
    (homN67 (a:=b) (b:=fogReg y) h e v))
set_option maxHeartbeats 450000 in
set_option synthInstance.maxSize 2048 in
def packet:z.Ore (fogReg y):=
 Prog.read fogSpace67 (fun q=>Bundle q.1.1.2.C (fog q.1.1.2 q.2))
  (fun q=>pack q.1.1.2 q.2) (fogEnv67 y) (z.Ore (fogReg y)) (by
   obtain ⟨j,F,r⟩:=exists_rep_hy z.f
   obtain ⟨s,B,v⟩:=(shapesN67 r).exists_rep b.1
   obtain ⟨t,D,l⟩:=(oreN67 (b:=b) (T r s) v).exists_rep y
   have h:=T (T r s) t
   have e:=T v t
   have v:=fogShape67 y h e l
   exact Prog.fits _ _ _ _ _ _ (Z (Z (Y h) e) l)
    (oreN67 (b:=fogReg y) h v))
set_option maxHeartbeats 1280000 in
set_option synthInstance.maxSize 2048 in
theorem fine_packet (hy:z.Fine y):z.Fine (packet y):=by
 have:z.countOre (packet y)=z.countOre y:=by
  obtain ⟨j,F,r⟩:=exists_rep_hy z.f
  obtain ⟨s,B,v⟩:=(shapesN67 r).exists_rep b.1
  obtain ⟨t,D,l⟩:=(oreN67 (b:=b) (T r s) v).exists_rep y
  have h:=T (T r s) t
  have e:=T v t
  have g:Rep t.stage (fogReg y).1 (fun i=>fog (F (s (t i))) (D i)):=fogShape67 y h e l
  have b':Rep t.stage (packet y) (fun i=>pack (F (s (t i))) (D i)):=zr (Z (Z (Y h) e) l)
  apply ((countN67 (b:=fogReg y) h g b').eq_iff (countN67 (b:=b) h e l)).mpr
  apply Eventually.of_forall
  intro i
  simp [pack,list,keys,SlotList.wrap,SlotList.size,SlotList.ofFamily]
  exact Fintype.card_fin _
 unfold Input.Fine;rw [this];exact hy
end Quote
end Flux
end
end OAI.NumberTheory.EllipticRank
end
