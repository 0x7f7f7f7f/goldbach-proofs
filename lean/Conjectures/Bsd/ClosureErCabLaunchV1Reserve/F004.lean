import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F003
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open WdB120
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA HX Growth ScaleSeq Square
open ShelfModel renaming Stage→J9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→Gm,AlmostLE→Gl,AlmostEq→Geq9
namespace RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Biscuit.Whorl
section
open HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
variable [PlaceAPI] {z:Archive}{F:Cab z}{ε:(fixed Real)}{s:Slot}
 {m:(fixed Nat)}{D:Rotor z.Spect m}
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
omit [PlaceAPI] in
private lemma tie120{S:NSA.Obj.{0}}{m:fixed ℕ}{x y:HP S (HFin m)}
  {σ:HPerm S}(c:Tether x y σ)(s:S):hpGet x (σ s)=hpGet y s:=by
 obtain⟨j,A,M,h,k⟩:=pair_rep_hy S m
 have hp:Rep j (HP S (HFin m)) (fun i=>Port (A i) (Fin (M i))):= rep_readType _ _ _ _ (pu9 (pu9 models_empty h) (rep_hfin k))
 obtain⟨r,a,ha⟩:=hp.exists_rep x
 obtain⟨l,b,hb⟩:=(hp.reidx r).exists_rep y
 have u:=(h.reidx r).reidx l
 obtain⟨q,g,hg⟩:=(rep_equiv u u).exists_rep σ
 obtain⟨v,t,ht⟩:=(u.reidx q).exists_rep s
 have hs:=(u.reidx q).reidx v
 have hm:=(((k.reidx r).reidx l).reidx q).reidx v
 have hx:=((ha.reidx l).reidx q).reidx v
 have hy:=(hb.reidx q).reidx v
 have hr:=hg.reidx v
 have e:Tr v.stage (Tether x y σ) (fun i=>Port.Tie (a (l (q (v i)))) (b (q (v i))) (g (v i))):=by
  unfold Tether
  exact tr_readProp _ _ _ _ (pu9 (pu9
   (pu9 (pu9 (pu9 models_empty hs) hm) hx) hy) hr)
 have w:=models_push _ (fun _=>Type) _ _ (HFin m) _ _
  (models_push PUnit.{1} (fun _=>Type) _ _ S _ _ models_empty hs) (rep_hfin hm)
 have xh:Rep v.stage (hpGet x) (fun i=>(a (l (q (v i)))).get):= rep_read _ _ _ _ _ _ _ (pu9 w hx)
 have yh:Rep v.stage (hpGet y) (fun i=>(b (q (v i))).get):= rep_read _ _ _ _ _ _ _ (pu9 w hy)
 exact ((rep_ieval hs (rep_hfin hm) xh (rep_hevalEq hs hs hr ht)).eq_iff
  (rep_ieval hs (rep_hfin hm) yh ht)).mpr ((e.mp c).mono fun i f=>f.get (t i))
namespace Oven
variable (e:Oven ε s)
include e
section
omit [PlaceAPI]
lemma via_ramp{P:zMat z.Spect}(l:LoadsMat P):(z.main.rampX s).Via ((z.helm s).seat P) (z.main.rampX s):=
 have k:=z.main.rampX_follows (e.live (z:=z))
 k.via k (fun r _=>Stairs.move_ker ((link_res z e.live (s.thin_le r)).seat l))
lemma send_ramp(p:Bit z.Spect):e.wire.send p (z.main.rampX s)=(z.main.rampX s).prod (z.main.rampX s):=
 e.wire.send_eq p _ (fun _=>z.main.rampX s)
  (fun _ _=>e.via_ramp (p.load_leg ..)) (fun _ _=>e.via_ramp (p.load_leg ..))
lemma rotate_ramp(σ:HPerm z.Spect):(z.helm s).rot σ•z.main.rampX s=z.main.rampX s:=by
 apply Flag.Via.fixed
 rw[e.wire.rot_hom]
 exact e.via_ramp (e.wire.ok_rot _)
omit e in
lemma deal{o o' :Orders z.Spect}
  (h:hpFree D.strip o)(j:hpFree D.strip o'):
  ∃σ,hrotate σ (D.paint o)=D.paint o':=by
 obtain⟨x,a⟩:=D.seated o h
 obtain⟨y,b⟩:=D.seated o' j
 obtain⟨σ,c⟩:=tether x y
 use σ
 rw[Rotor.paint,Rotor.paint,←a,←b]
 apply arr_ext
 intro i
 rw[hrotate_apply,icomp_apply,icomp_apply,tie120 c]
lemma rotate_stripe{f g:Paint z.Spect}
  (u:Printable z.main.G f)(v:Printable z.main.G g) {σ}(k:hrotate σ f=g):
  (z.helm s).rot σ•(z.helm s).stripe f=(z.helm s).stripe g:=by
 have m {f g} (a:Printable z.main.G f) (b:Printable z.main.G g) {σ}
   (c:hrotate σ f=g):
   ((z.helm s).stripe f).Via ((z.helm s).rot σ).hom ((z.helm s).stripe g):=by
  rw[e.wire.rot_hom]
  subst g
  exact (e.wire.stripe a).image e.wire (e.wire.stripe b) (e.wire.ok_rot _) (fits_hrotate σ f)
 apply(m u v k).smul_eq _ (m v u (σ:=σ⁻¹) (k ▸ hrotate_symm ..))
 exact ((z.helm s).rot σ⁻¹).2.1
lemma roll_gate(T:Torch z)(v:D.Valid s.t) {o}(h:hpFree D.strip o):
  ∃u:(z.main.X s).Aut,u•D.sorted z s o=D.gate T s:=by
 have l:hpFree D.strip (natural _):=hpFree.const D.strip _
 obtain⟨σ,k⟩:=deal h l
 have t:(z.helm s).rot σ•D.sorted z s o=D.sorted z s (natural _):=by
  rw[v.sorted_eq,v.sorted_eq,act_add,act_scale,e.rotate_ramp,e.rotate_stripe (v.ink o) (v.ink _) k]
 use T.yaw s (-D.k)*D.pulse z s*(z.helm s).rot σ
 rw[mul_smul,t,mul_smul]; rfl
end
lemma weight(F:Cab z)(v:D.Valid s.t) {o}(h:hpFree D.strip o):(e.topping F (D.gate F.torch s)).npair (e.topping F (D.gate F.torch s))=
  (e.topping F (D.sorted z s o)).npair (e.topping F (D.sorted z s o)):=by
 obtain⟨u,w⟩:=e.roll_gate F.torch v h
 have m:z.main.G.Mod 2:=by simpa only [one_add_one_eq_two] using z.main.G.mod_one.add z.main.G.mod_one
 let T (X:(z.main.X s).Flag):=e.wire.send F.air.probe (X.scale 2 m)
 change (T (D.gate F.torch s)).npair (T (D.gate F.torch s))= (T (D.sorted z s o)).npair (T (D.sorted z s o))
 unfold T
 rw[e.wire.send_np e.mass,e.wire.send_np e.mass,←w,←act_scale,Flag.npair_eq,Flag.npair_eq,Flag.smul_eq,Iso.pair_move]
end Oven
end Ink
end
end RankCircuits
namespace RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Biscuit.Bite
section
open HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
section
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{V:C.Obj}{S:NSA.Obj.{0}}
lemma layers(X:V.Flag){a b c:(fixed Real)} {ma mb mc}
   (p:0<b)(q:0≤a)(h:b*a=c):
   (X.scale a ma).scale b mb=X.scale c mc:=by
 subst c
 rcases q.eq_or_lt with e|q'
 · subst a
   rw[Flag.scale_of_nonpos (show (0:fixed Real)≤0 from le_rfl),Flag.scale_of_nonpos (show b*0≤0 by rw[mul_zero])]
   apply HX.Obj.Flag.ext
   intro t
   rw[Flag.cut_scale p,Flag.cut_zero,Flag.cut_zero]
   simp only[div_le_iff₀ p,zero_mul]
 apply HX.Obj.Flag.ext
 intro t
 rw[Flag.cut_scale p,Flag.cut_scale q',Flag.cut_scale (mul_pos p q'),show t/b/a=t/(b*a) by ring]
lemma stretch [HIdx S] {B:Board S V}{f:Paint S}{X:V.Flag}(h:B.Striped f X)
  {b:(fixed Real)}(p:0<b) {mb}:
  B.Striped (b•f) (X.scale b mb):=by
 intro t
 rw[Flag.cut_scale p,h]
 congr 2
 apply arr_ext
 intro i
 suffices∀a b:Hy Bool,(a=std true↔b=std true)→a=b by
  apply this
  rw[patch_eq,patch_eq,Arr.smul_apply,div_le_iff₀' p]
 intro a b
 obtain⟨x,rfl⟩:=std_covers a
 obtain⟨y,rfl⟩:=std_covers b
 cases x <;> cases y <;> simp only[std_inj] <;> decide
lemma nd_dilate(X Y:V.Flag) (a ma):(X.scale a ma).nd (Y.scale a ma)=max (G.res a) 0*X.nd Y:=by
 simp[Flag.nd,Flag.unitPt_scale]
end
variable [PlaceAPI] {z:Archive}{F:Cab z}{ε:(fixed Real)}{s:Slot}
 {m:(fixed Nat)}{D:Rotor z.Spect m}
abbrev pinion(F:Cab z):Bit z.Spect:=F.air.probe
namespace Oven
variable (e:Oven ε s)
include e
lemma mast_ramp(F:Cab z) (k):F.torch.mast s k•z.main.rampX s=z.main.rampX s:= have u:=z.main.rampX_follows (e.live (z:=z))
 (u.via u (fun r _=>Stairs.move_ker ((link_res z e.live (s.thin_le r)).mast _ _).eq)).fixed
lemma mast_stripe(F:Cab z) {k}(l:LoadsRaw k)
  {f:Paint z.Spect} {X}(h:(z.helm s).Striped f X):
  F.torch.mast s k•X=X:=by
 have c (d):(F.torch.mast s k).comp ((z.helm s).mask d)= ((z.helm s).mask d).comp (F.torch.mast s k).hom:=
  ((F.torch.trio e.live).mast.fits (e.wire.ok_mask d) l l
   (fits_mask (fun _ _=>rfl))).symm
 apply Flag.Via.fixed
 intro t
 rw[h,←Hom.image_top,←Hom.image_comp,c,Hom.image_comp]
 exact Hom.image_mono _ le_top
omit e [PlaceAPI] in
set_option maxHeartbeats 480000 in
private lemma spr120{i:ℕ}{G:Scale}(L:(QS i)≤G){v:fixed ℝ}(u:(QS i).Mod v){y:G.R}
  (m:Much (G.res (Q i)) y 1):Much 2 (max (G.res v) 0*y) 1:=by
 rw[mul_comm]
 have a:=Scale.res_approx ((show (QS i).Mod (Q i) from (QS_cmp _).2).mono L)
 have b:Much 2 (Q i-(G.res (Q i)).val) 1:=fun g=>a (Grow.weaken g)
 have w:=(Grow.weaken (Much.grow b)).add (K36.same (G.res (Q i)).val)
 rw[sub_add_cancel] at w
 have d:(QS i).Mod (max (G.res v).val 0):=(B35.resMod L u).max (QS i).mod_zero
 have f:Grow (G.res (Q i)) (max (G.res v) 0) 1:=by
  change Grow (G.res (Q i)).val (max (G.res v).val 0) 1
  exact Grow.change (Grow.change d (QS_cmp i).1) w
 exact fun k=>Much.mul_bounded m f (Grow.weaken k)
set_option maxHeartbeats 650000 in
lemma cookie_tack{p:HParam}(n:NS p) {k}(l:Rig F s k)
  {x}(h:Breeze F s x):
  let X i:=(tack F s p ((pinion F).take i k) ((pinion F).take i x)).scale ε⁻¹ (e.1.2.2.mono (gS_G z))
  Blur ((X false).prod (X true)) (e.cookie F (tack F s p k x)):=by
 dsimp only
 change Blur _ (e.wire.send F.air.probe ((tack F s p k x).scale ε⁻¹ (e.1.2.2.mono (gS_G z))))
 rw[←Flag.scale_prod,e.wire.send_scale,(pinion F).take_eq,(pinion F).take_eq,(pinion F).take_eq,(pinion F).take_eq]
 have m:=e.wire.send_ramp (tack_ramp l h n (F.air.orth_probe_wing ..).symm)
  (loft_tack F e.good n _ _) (fun _=>loft_tack F e.good n _ _)
 rw[Blur,nd_dilate]
 exact spr120 (i:=1000000) (gS_G z) e.1.2.2 m
lemma bite_sorted(F:Cab z)(v:D.Valid s.t) (o)(Z:Bool→_){c:(fixed Real)} {mc}
  (st:∀i,(z.helm s).Striped ((pinion F).take i ((2:(fixed Real))•D.paint o)) (Z i))
  (eq:2*D.a=c):
  let X i:=Z i+(z.main.rampX s).scale c mc
  e.topping F (D.sorted z s o)=(X false).prod (X true):=by
 dsimp only
 change e.wire.send F.air.probe ((D.sorted z s o).scale 2 (B35.twoMod _))=_
 rw[v.sorted_eq,Flag.plus_comm,Flag.scale_add,e.wire.send_add,layers _ (by norm_num) v.a_pos.le eq (mc:=mc),
  e.wire.send_striped _ _ (stretch (e.wire.stripe (v.ink o)) (by norm_num)) Z st,
  e.wire.send_scale,e.send_ramp,Flag.scale_prod,Flag.add_prod]
set_option maxHeartbeats 900000 in
lemma bite{p}(n:NS p) {k}(l:Rig F s k)
  {x}(h:Breeze F s x)
  {f}(pf:Printable z.main.G f)
  (Z:Bool→_)(st:∀i,(z.helm s).Striped ((pinion F).take i (ε⁻¹•f)) (Z i))
  {c b:(fixed Real)}(eq:ε⁻¹*(min 1 (max c 0))=b) {mb}:
  let X i:=(tack F s p ((pinion F).take i k) ((pinion F).take i x)).scale ε⁻¹ (e.1.2.2.mono (gS_G z))
   + Z i+(z.main.rampX s).scale b mb
  Blur ((X false).prod (X true)) (e.cookie F (wheat F s p k x f c)):=by
 dsimp only
 have m:z.main.G.Mod (min 1 (max c 0)):=z.main.G.mod_iff.mpr
  ⟨0,by rw[pow_zero,abs_of_nonneg (le_min zero_le_one (le_max_right ..))];exact min_le_left ..⟩
 change Blur _ (e.wire.send F.air.probe ((tack F s p k x+(z.helm s).stripe f+ (z.main.rampX s).scale _ m).scale ε⁻¹ (e.1.2.2.mono (gS_G z))))
 rw[Flag.scale_add,Flag.scale_add]
 rw[e.wire.send_add,e.wire.send_add,e.wire.send_striped _ _ (stretch (e.wire.stripe pf) (inv_pos.mpr e.1.1)) Z st,
  layers _ (inv_pos.mpr e.1.1) (le_min zero_le_one (le_max_right _ _)) eq (mc:=mb),
  e.wire.send_scale _ (z.main.rampX s),e.send_ramp,Flag.scale_prod,
  ←Flag.add_prod,←Flag.add_prod]
 exact ((e.cookie_tack n l h).add (.refl _)).add (.refl _)
end Oven
end Ink
end
end RankCircuits
end OAI.NumberTheory
end
section
open WdB120
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA HX Growth ScaleSeq Square
open ShelfModel renaming Stage→J9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→Gm,AlmostLE→Gl,AlmostEq→Geq9
namespace EllipticRank.Casting
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
lemma rdT.{u,v}{J:J9}{Γ:Type u}{A:Γ→Type v}{f:∀t,A t}
  {e:NSA.Transfer.Prog.Env Γ}{I:NSA.Obj.{v}}{h:NSA.Transfer.Prog.Fits Γ A f e I}
  {s:Sample→Γ}{T:Sample→Type v}{y:∀i,T i}
  (t:Models J e s)(eq:GermKit.pay J (fun i=>f (s i))=GermKit.pay J y):
  Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
end
end EllipticRank.Casting
namespace RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Biscuit.Cream
section
open HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
open Ballet Sticky
variable {d:Recipe}{q:Strip}{ε:(fixed Real)}
open NSA.Transfer.Prog NSA.Transfer NSA.ShelfModel Filter
open EllipticRank.Casting (rdT)
private lemma lin120 {j:J9}{n r:Sample→ℕ}(u:Rep j pencilWidthN n)(v:Rep j comb r)
  (d:Recipe)(q:Strip):
  Rep j (color d q) (fun m=>fun i:Fin (n m) × Bool=>eSig d q i.2)∧
  Rep j jitterU (fun m=>fun i:Fin (n m) × Bool=>jitter (r m) i.1):=by
 constructor
 · apply rdT
   · exact pu9 models_empty u
   · rfl
 · apply rdT
   · exact pu9 (pu9 models_empty u) v
   · rfl
private lemma cg120(d q i):Grow 2 (color d q i) 1:=by
 rcases color_sign d q i with e|e <;> exact Grow.of_abs_le (by simp[e])
private lemma jg120(i:lane):Grow 2 (jitterU i) 1:=Grow.of_abs_le (by rw[abs_one];exact u_abs i)
private lemma wide120{G:Scale}(g:gS≤G){x:fixed ℝ}(h:Grow (Q 400000) x 1):x≤G.v:=by
 by_contra! e
 have u:Grow (Q 400000) G.v 1:=(K36.rise G.v_pos.le e.le).trans h
 have t:G.Mod (Q 1000000):=Scale.Mod.mono (QS_cmp _).2 g
 exact Q_gap (show 400000<1000000 by decide) (Grow.change t u)
private lemma comb120:Grow (Q 400000) ((comb:fixed ℝ)*2) 1:=
 gm9 (K36.same _) (Grow.weaken B35.twice)
lemma band_eq(d q a b i):band d q a b i=std a+std b*(color d q i*jitterU i):=by
 obtain ⟨j,n,r,u,v⟩:=pair_rep_hy pencilWidthN comb
 have L:=rep_prod (rep_hfin u) (rep_std j Bool)
 have H:Rep j (band d q a b) (fun m=>fun i:Fin (n m) × Bool=>a+b*(eSig d q i.2*jitter (r m) i.1)):=by
  apply rdT
  · exact pu9 (pu9 models_empty u) v
  · rfl
 obtain ⟨k,I,h⟩:=L.exists_rep i
 obtain ⟨c,t⟩:=lin120 (u.reidx k) (v.reidx k) d q
 have x:=L.reidx k
 have B:=rep_std k.stage ℝ
 exact (rep_ieval x B (H.reidx k) h).unique
   (pa (rep_std _ a) (pm (rep_std _ b) (pm (rep_ieval x B c h) (rep_ieval x B t h))))
lemma band_small(d q a b i):Growth.Grow (2) (band d q a b i) (1):=by
 rw[band_eq]
 exact (grow_std a).add (gm9 (grow_std b) (gm9 (cg120 d q i) (jg120 i)))
lemma band_tones(d q a b)(u:(fixed Real)):tones (u•band d q a b)≤ (comb:(fixed Real))*2:=by
 apply tones_le _ (iid _)
 intro i j h c
 simp only [iid_apply] at h c
 rw[Arr.smul_apply,Arr.smul_apply,band_eq,band_eq,h,color_eq,color_eq,c]

lemma band_print(d q a b):Printable Camp.main.G (band d q a b):=by
 have t:=band_tones d q a b 1
 rw[one_smul] at t
 have g:gS≤Camp.main.G:=(QS_strictMono.monotone (by decide:1000000≤200000000)).trans VF.N36.camp
 refine ⟨t.trans (wide120 g comb120),fun i=>wide120 g ?_⟩
 exact (Grow.of_abs_le (by rw[abs_abs])).trans (Grow.weaken (band_small d q a b i))
lemma cue_eq(d q ε j k i t):cue d q ε j k i t=ε/std (d.N:ℝ) *
     (color d q t*(std k-(std (riff j i)+std d.η*(color d q t*jitterU t)))):=by
 obtain ⟨J,n,r,u,v⟩:=pair_rep_hy pencilWidthN comb
 obtain ⟨l,E,h⟩:=(rep_std J ℝ).exists_rep ε
 have L:=rep_prod (rep_hfin (u.reidx l)) (rep_std l.stage Bool)
 have H:Rep l.stage (cue d q ε j k i) (fun m=>fun t:Fin (n (l m)) × Bool=>
    E m/d.N*(eSig d q t.2*(k-(riff j i+d.η*(eSig d q t.2*jitter (r (l m)) t.1))))) :=by
  apply rdT
  · exact pu9 (pu9 (pu9 models_empty (u.reidx l)) h) (v.reidx l)
  · rfl
 obtain ⟨m,T,w⟩:=L.exists_rep t
 obtain ⟨c,b⟩:=lin120 ((u.reidx l).reidx m) ((v.reidx l).reidx m) d q
 have x:=L.reidx m
 have B:=rep_std m.stage ℝ
 have a:=rep_ieval x B c w
 exact (rep_ieval x B (H.reidx m) w).unique
  (pm (pd (h.reidx m) (rep_std _ (d.N:ℝ))) (pm a (ps (rep_std _ k)
   (pa (rep_std _ (riff j i)) (pm (rep_std _ d.η) (pm a (rep_ieval x B b w)))))))
private lemma sm120{x y:fixed ℝ}(h:Gm 2 x 1)(k:Grow 2 y 1):Gm 2 (x*y) 1:=
 fun e=>h (e.trans (by simpa only [mul_one] using (Grow.refl x).mul k))
variable (d q){j:ℕ}
lemma cue_small(e:Oval ε) (k i t):Gm (2) (cue d q ε j k i t) (1):=by
 rw[cue_eq,div_eq_mul_inv,←std_inv,sub_eq_add_neg]
 refine sm120 (sm120 e.2.1 (grow_std _)) (gm9 (cg120 d q t) ?_)
 have u:=(grow_std (riff j i)).add (gm9 (grow_std d.η) (gm9 (cg120 d q t) (jg120 t)))
 exact (grow_std k).add ((Grow.of_abs_le (by rw[abs_neg])).trans u)
lemma marker_small(e:Oval ε) (j t):Gm (2) (((marker d q j ε t:(fixed Real))/shearBase)) (1):=by
 have p:0<shearBase:=Pas.K.s
 refine Grow.trans_much (Grow.of_abs_le ?_) (sm120 e.2.1
    (grow_std ((d.N:ℝ)⁻¹*(|(beat d j:ℝ)|+d.η))))
 rw[abs_div,abs_of_pos p]
 refine (div_le_div_of_nonneg_right (marker_bound d q j e.1.le t) p.le).trans ?_
 refine le_trans (le_of_eq ?_) (le_abs_self _)
 rw[std_mul,std_inv]
 field_simp
def chime(ε:(fixed Real))(k:ℝ):=(tempo d ε*(std k+std (beat d 0:ℝ)))•color d q
lemma pitch(e:Oval ε)(p:0<j)(u:j≤d.N) (k i t):
   |(marker d q (reg j i) ε t:(fixed Real))/shearBase+cue d q ε j k i t-chime d q ε k t|
     ≤ (Q 0)⁻¹:=by
 have h:(beat d (reg j i):ℝ)=beat d 0+riff j i:=by
   cases i with
   | store=>simp[reg,riff]
   | main=>
     change (beat d j:ℝ)=_+(_+_)
     exact_mod_cast show beat d j=beat d 0+(j+2) from by have:=beat_diff d j p u; omega
 have eq:chime d q ε k t=ε/std (d.N:ℝ)*tune d q (reg j i) t+cue d q ε j k i t:=by
   rw[cue_eq,tune_eq,h]
   rw[chime,Arr.smul_apply,tempo,std_add]
   rcases color_sign d q t with a|a <;> rw[a] <;> ring
 rw[eq,add_sub_add_right_eq_sub]
 have m:=marker_phase d q (reg j i) e.2.1.grow t
 by_contra! c
 have y:Grow (Q 399999) (Q 0) 1:=Grow.base_of_le (by
  rw[abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)]; exact Q_strictMono.monotone (by decide))
 have x:=y.mul (Grow.refl (Q 0)⁻¹)
 rw[mul_inv_cancel₀ (Q_pos _).ne',one_mul] at x
 exact m (x.trans (Grow.of_abs_le (by rw[abs_of_pos (inv_pos.mpr (Q_pos _))];exact c.le)))
def stageBin(b:Bool):Bin:=if b then .store else .main
open scoped Classical
private def count120 {S:Type}(x:S→ℝ)(f:Fintype S):ℝ:=
 letI:=f
 (Finset.univ.image x).card
private lemma tone120 {S:NSA.Obj.{0}} [HIdx S] {j:J9}{s:Sample→Type}{X:Paint S}
  {x:∀i,s i→ℝ}{f:∀i,Fintype (s i)}(u:Rep j S s)(m:Rep j X x)
  (v:Rep j (HIdx.idxFin (I:=S)) f):
  Rep j (tones X) (fun i=>count120 (x i) (f i)):=by
 apply rdT
 · exact pu9 (pu9 (pu9 models_empty u) m) v
 · rfl
private lemma bad120 {S T:Type}(f:Fintype S)(g:Fintype T)(x:S→ℝ)(a b:T→ℝ)
    (bad:count120 a g+count120 b g<count120 x f):∃i,∀t,x i≠a t∧x i≠b t:=by
 letI:=f
 letI:=g
 by_contra! h
 apply (not_le_of_gt bad)
 unfold count120
 norm_cast
 refine (Finset.card_le_card ?_).trans (Finset.card_union_le ..)
 simp[Finset.subset_iff]
 intro i
 obtain ⟨t,r⟩:=h i
 by_cases e:x i=a t
 · exact .inl ⟨t,e.symm⟩
 · exact .inr ⟨t,(r e).symm⟩
set_option maxHeartbeats 820000 in
private lemma schmutz{S T:NSA.Obj.{0}} [HIdx S] [HIdx T] {X:Paint S}{A B:Paint T}
   (h:∀i,∃t,X i=A t ∨ X i=B t):
   tones X≤tones A+tones B:=by
 by_contra! bad
 obtain ⟨j,s,t,u,v⟩:=pair_rep_hy S T
 obtain ⟨l,f,w⟩:=(rep_FintObj u).exists_rep HIdx.idxFin
 obtain ⟨q,g,y⟩:=(rep_FintObj (v.reidx l)).exists_rep HIdx.idxFin
 have I:=(u.reidx l).reidx q
 have M:=(v.reidx l).reidx q
 obtain ⟨m,x,c⟩:=(rep_arr I (rep_std _ ℝ)).exists_rep X
 obtain ⟨o,a,r⟩:=(rep_arr (M.reidx m) (rep_std _ ℝ)).exists_rep A
 obtain ⟨p,b,d⟩:=(rep_arr ((M.reidx m).reidx o) (rep_std _ ℝ)).exists_rep B
 have L:=(((I.reidx m).reidx o).reidx p)
 have W:=(((M.reidx m).reidx o).reidx p)
 have F:=((((w.reidx q).reidx m).reidx o).reidx p)
 have G:=(((y.reidx m).reidx o).reidx p)
 have C:=(c.reidx o).reidx p
 have R:=r.reidx p
 have H:=(plt (pa (tone120 W R G) (tone120 W d G)) (tone120 L C F)).mp bad
 obtain ⟨e,_,E⟩:=reindex_of_eventually H
 choose i hi using fun l=>bad120 _ _ _ _ _ (E l)
 obtain ⟨s₀,X₀⟩:=(L.reidx e).exists_represented i
 obtain ⟨t₀,Z⟩:=h s₀
 obtain ⟨n,t',T'⟩:=(W.reidx e).exists_rep t₀
 have U:=((W.reidx e).reidx n)
 have P:=(rep_ieval (L.reidx e) (rep_std _ ℝ) (C.reidx e) X₀).reidx n
 rcases Z with z|z
 · obtain ⟨k,hk⟩:=((P.eq_iff (rep_ieval U (rep_std _ ℝ) ((R.reidx e).reidx n) T')).mp z).exists
   exact (hi (n k) (t' k)).1 hk
 · obtain ⟨k,hk⟩:=((P.eq_iff (rep_ieval U (rep_std _ ℝ) ((d.reidx e).reidx n) T')).mp z).exists
   exact (hi (n k) (t' k)).2 hk

variable [PlaceAPI] {z:Archive}{F:Cab z}
variable (F){A:NSA.Obj.{0}}
def wrap(f:(NSA.Arr (lane) (A))):=icomp f (hpGet F.air.mix)
def braid(f:Bin→((NSA.Arr (lane) (A)))):=hsplice (hpGet (pinion F)) (wrap F (f .main)) (wrap F (f .store))
def spout(s:z.Spect):Bin:=if F.air.probe s=std true then .store else .main
lemma braid_eq(f:Bin→((NSA.Arr (lane) (A)))) (s):braid F f s=f (spout F s) (F.air.mix s):=by
 rw[braid,hsplice_apply,pinion,spout]
 split <;> rw[wrap,icomp_apply]
lemma wrap_tin(f:(NSA.Arr (lane) (A))):OnTin F (wrap F f):=by
 intro i j e _
 rw[wrap,icomp_apply,icomp_apply]
 exact congrArg _ e
lemma braid_tin(f:Bin→((NSA.Arr (lane) (A)))):OnTin F (braid F f):=by
 intro i j e h
 rw[braid_eq,braid_eq,e,spout,spout,h]
lemma braid_take(f:Bin→((NSA.Arr (lane) (A))))(i:Bool):(pinion F).take i (braid F f)=wrap F (f (stageBin i)):=by
 have h:=F.air.orth_mix_probe.symm
 have a:braid F f=(pinion F).join (wrap F (f .main)) (wrap F (f .store)):=by
  apply arr_ext
  intro s
  rw[braid,hsplice_apply]
  rcases Bit.join_cases (pinion F) (wrap F (f .main)) (wrap F (f .store)) s with ⟨e,v⟩|⟨e,v⟩
  · rw[if_neg (show hpGet (pinion F) s≠std true from fun h=>Bool.false_ne_true (std_inj.mp (e.symm.trans h))),v]
  · rw[if_pos e,v]
 rw[a]
 cases i
 · exact Bit.take_left (h.get.map _) _
 · exact Bit.take_right _ (h.get.map _)

def icing(R:Card):=braid F (fun i=>band d q (R.b i) (R.m i))
lemma icing_strike(R:Card):icing d q F R=strike d q (hpGet F.air.mix) (hpGet F.air.probe) R:=by
 have e i:band d q (R.b i) (R.m i)=strokeLane d q R i:=by first | rfl | simp[std_add,std_mul,std_neg]
 simp only[icing,braid,e]; rfl
omit [PlaceAPI] in
lemma smul_apply{S:NSA.Obj.{0}}(u:(fixed Real))(f:Paint S) (i):(u•f) i=u*f i:=Arr.smul_apply _ _ _
lemma icing_few(R:Card)(u:(fixed Real)):tones (u•icing d q F R)≤z.main.G.v:=by
 let f i:=u•band d q (R.b i) (R.m i)
 apply le_trans (schmutz (A:=f .main) (B:=f .store) ?_)
 · dsimp[f]
   exact (add_le_add (band_tones ..) (band_tones ..)).trans (wide120 (gS_G z) (comb120.add comb120))
 · intro s; refine⟨F.air.mix s,?_⟩
   dsimp[f]
   rw[smul_apply,icing,braid_eq,smul_apply,smul_apply]
   cases spout F s <;> simp
lemma icing_small(R:Card){u:(fixed Real)}(hu:Gm (2) (u) (1)) (s):
   |(u•icing d q F R) s| ≤ 1:=by
 rw[smul_apply,icing,braid_eq]
 generalize spout F s=i
 simpa only [abs_one] using (sm120 hu (band_small d q (R.b i) (R.m i) (F.air.mix s))).abs_lt.le
lemma icing_take(R:Card)(i:Bool):(pinion F).take i (icing d q F R)=
   wrap F (band d q (R.b (stageBin i)) (R.m (stageBin i))):=
 braid_take F _ _
lemma icing_vote(R:Card)(i:Bool)(δ:ℝ)(e:Oval ε):(pinion F).take i (ε⁻¹•((ε*std δ)•icing d q F R))=
   wrap F (band d q (δ*R.b (stageBin i)) (δ*R.m (stageBin i))):=by
 rw[←mul_smul,inv_mul_cancel_left₀ e.1.ne']
 rw[Bit.take_eq]
 apply arr_ext
 intro s
 have h:=icing_take d q F R i
 rw[Bit.take_eq] at h
 have t:=congrArg (fun f:Paint z.Spect=>f s) h
 change atPort _ _ _ s=_ at t
 rw[atPort_apply] at t
 rw[atPort_apply,smul_apply,t,wrap,wrap,icomp_apply,icomp_apply,band_eq,band_eq,std_mul,std_mul]
 ring

def ribbon(s:Slot)(a b:ℝ):=(F.board s).stripe (band d q a b)
lemma ribbon_striped{s}(e:Oven ε s)(a b:ℝ):(z.helm s).Striped (wrap F (band d q a b)) (ribbon d q F s a b):=by
 apply(Pas.Board.striped_focus F.air.mix (band d q a b) _).mp
 exact (e.wire.focus F.air.mix).stripe (band_print ..)
end Ink
end
end RankCircuits
namespace RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Biscuit.Pie
section
open HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
open Ballet Sticky
variable [PlaceAPI] {z:Archive}{F:Cab z}{ε:(fixed Real)}
 {d:Recipe}{q:Strip}{j:ℕ}{m:(fixed Nat)}{D:Rotor z.Spect m}
section
omit [PlaceAPI]
private lemma rev120 {g:fixed ℝ}{x:ℝ}(p:0<x):Grow g 1 (std x):=by
 have t:Grow g (std x⁻¹) 1:=Grow.weaken (grow_std _)
 have a:=t.mul (Grow.refl (std x))
 rw[std_inv,inv_mul_cancel₀ (by simpa using (std_lt.mpr p).ne'),one_mul] at a
 exact a
lemma Oval.oven(e:Oval ε)(q:Strip):Oven ε (q.slot ε):=by
 refine ⟨e,?_⟩
 unfold Batch
 rw[q.slot_a,q.slot_t e.1,q.slot_ell]
 have t:Grow ε⁻¹ 1 ε:=by
  have h:=(K36.same ε⁻¹).mul (Grow.refl ε)
  rwa[inv_mul_cancel₀ e.1.ne',one_mul] at h
 exact ⟨Grow.weaken (grow_std _),rev120 q.s_pos,Grow.weaken (sm120 e.2.1 (grow_std _)).grow,
    by simpa only [one_mul] using t.mul (rev120 q.amp_pos),rev120 q.pos⟩
lemma Oval.eps(e:Oval ε):Collision.Eps ε:=⟨e.1,e.2.1.grow,e.2.2⟩
lemma Oval.thin(e:Oval ε)(q:Strip):Gm (2) ((q.slot ε).t) (1):=by
 rw[q.slot_t e.1]
 exact sm120 e.2.1 (grow_std _)
end
structure Pie (F:Cab z) (d:Recipe) (q:Strip) (j:ℕ) (ε:(fixed Real))
  {m:(fixed Nat)} (D:Rotor z.Spect m):Prop extends
  Scoring d q j ε (q.slot ε).t (hpGet F.air.mix) (hpGet F.air.probe) D where
 oval:Oval ε
 lo:0<j
 hi:j≤d.N
lemma Oval.pie(e:Oval ε)(F:Cab z)(p:0<j)(u:j≤d.N)(q:Strip):
   ∃(m:(fixed Nat))(D:Rotor z.Spect m),Pie F d q j ε D:=by
 have y:Grow pasFuel ε⁻¹ 1:=K36.inc (Q_pos _) (Q_strictMono.monotone (show 1000000≤25000000 by decide))
    (Q_pos _).le (Grow.change e.2.2 (QS_cmp _).1)
 have v:Grow pasFuel (q.slot ε).t⁻¹ 1:=by
  rw[q.slot_t e.1,mul_inv,←std_inv]
  exact gm9 y (Grow.weaken (grow_std _))
 obtain ⟨m,D,h⟩:=scoring_exists d q j ε _ p u e.1.le e.2.1.grow
   (q.slot ε).t_pos v (e.thin q) _ _ F.air.orth_mix_probe.symm
 exact⟨m,D,h,e,p,u⟩
abbrev steam(F:Cab z)(d:Recipe)(q:Strip)(j:ℕ)(ε:(fixed Real))(k:ℝ):Paint z.Spect:=braid F (cue d q ε j k)
namespace Pie
variable (h:Pie F d q j ε D)
include h
lemma oven:Oven ε (q.slot ε):=h.oval.oven q
lemma stroke:D.k=braid F (fun i=>marker d q (reg j i) ε):=h.k
lemma t_pitch(s):Gm (2) (((D.k s:(fixed Real))/shearBase)) (1):=by
 rw[h.stroke,braid_eq]; exact marker_small d q h.oval _ _
lemma t_cue(k s):Gm (2) (steam F d q j ε k s) (1):=by
 rw[steam,braid_eq]; exact cue_small d q h.oval _ _ _
lemma butter(k):Butter F (q.slot ε) D (steam F d q j ε k) (wrap F (chime d q ε k)):=by
 have t:=sm120 (h.oval.thin q) (gm9 (grow_std (d.N:ℝ)) B35.twice)
 have w:2*(std (d.N:ℝ)*(q.slot ε).t)≤1:=by
  rw[show 2*(std (d.N:ℝ)*(q.slot ε).t)=(q.slot ε).t*(std (d.N:ℝ)*2) by ring]
  exact (le_abs_self _).trans (by simpa only [abs_one] using t.abs_lt.le)
 refine ⟨h.valid,h.wide.trans (by rw[←mul_assoc];exact mul_le_of_le_one_left (Q_pos _).le w),
   by rw[h.stroke];exact braid_tin _ _,fun s=>by simpa only [abs_one] using (h.t_pitch s).abs_lt.le,
   braid_tin _ _,fun s=>by simpa only [abs_one] using (h.t_cue k s).abs_lt.le,wrap_tin _ _,?_,fun s=>?_⟩
 · let t:=tempo d ε*(std k+std (beat d 0:ℝ))
   have e:wrap F (chime d q ε k)=icomp (t•iid (fixed ℝ)) (icomp (color d q) (hpGet F.air.mix)):=by
    apply arr_ext;intro s
    rw[wrap,chime,icomp_apply,icomp_apply,Arr.smul_apply,Arr.smul_apply,iid_apply,icomp_apply]
   rw[e];exact h.angle.map _

 rw[h.stroke,steam,braid_eq,braid_eq,wrap,icomp_apply]
 exact pitch d q h.oval h.lo h.hi _ _ _
lemma bill:Growth.Grow (ε⁻¹) (hexp D.w) (1):=by
 rw[h.w,show hexp (std (q.taxLog d))=std (Real.exp (q.taxLog d)) from
  (Lift.rep_map Real.exp (rep_std .first _)).unique (rep_std _ _)]
 exact Grow.weaken (grow_std _)
lemma rig:Rig F (q.slot ε) D.k:= ⟨h.oven.good,fun i=>by
  unfold phase
  rw[q.slot_a,←Cash.NSARules.real_sqrt,div_eq_mul_inv,←std_inv]
  exact gm9 (h.t_pitch i).grow (grow_std _),((h.butter 0).2.2.1).wing⟩
lemma breeze(k):Breeze F (q.slot ε) (steam F d q j ε k):= ⟨h.oven.good,fun i=>by
  rw[q.slot_a,←Cash.NSARules.real_sqrt]
  exact (h.t_cue k i).grow.trans (rev120 (Real.sqrt_pos.2 q.s_pos)),
  (braid_tin _ _).wing⟩
end Pie
def infusion(F:Cab z)(d:Recipe)(q:Strip)(ε:(fixed Real))(R:Card):=(ε*std (q.δ d))•icing d q F R
def salt(s:Dir):Card:=⟨fun i=> -s.b i,fun i=> -s.m i⟩
def Star(F:Cab z)(d:Recipe)(q:Strip)(ε:(fixed Real))(D:Rotor z.Spect m)(s:Dir)
  (o:Orders z.Spect):=
 hpFree D.strip o∧
 icing d q F (salt s)=(2:(fixed Real))•D.paint o∧
 ∀R:Card,R.Sorted s 0→Glaze z D o (infusion F d q ε R)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
private lemma order120 {S:NSA.Obj.{0}}{r:Orders S}{D:Rotor S m}{f:Paint S}
  (h:D.ordered r f){a:fixed ℝ}(p:0≤a):D.ordered r (a•f):=by
 obtain ⟨j,s,n,u,v⟩:=pair_rep_hy S m
 have R:Rep j (deck S m) (fun i=>Badge (s i) (n i)):=rep_readType _ _ _ _ (pu9 (pu9 models_empty u) v)
 obtain ⟨l,B,b⟩:=R.exists_rep D
 obtain ⟨q,X,x⟩:=(rep_arr (u.reidx l) (rep_std _ Prism.Route)).exists_rep r
 obtain ⟨o,Y,y⟩:=(rep_arr ((u.reidx l).reidx q) (rep_std _ ℝ)).exists_rep f
 obtain ⟨k,A,w⟩:=(rep_std o.stage ℝ).exists_rep a
 have U:=(((u.reidx l).reidx q).reidx o).reidx k
 have V:=(((v.reidx l).reidx q).reidx o).reidx k
 have W:=((b.reidx q).reidx o).reidx k
 have c:=y.reidx k
 have d:=rep_arrLift U (fun i j:ℝ=>i•j) (rep_iconst U (rep_std _ ℝ) w) c
 have O:Tr k.stage (D.ordered r f) (fun i=>(B (q (o (k i)))).rail.Ordered (X (o (k i))) (Y (k i))):=
   tr_readProp _ _ _ _ (pu9 (pu9 (pu9 (pu9 (pu9 models_empty U) V) W) ((x.reidx o).reidx k)) c)
 have P:Tr k.stage (D.ordered r (a•f)) (fun i=>(B (q (o (k i)))).rail.Ordered (X (o (k i))) (fun s=>A i*Y (k i) s)):=
   tr_readProp _ _ _ _ (pu9 (pu9 (pu9 (pu9 (pu9 models_empty U) V) W) ((x.reidx o).reidx k)) d)
 apply P.mpr
 filter_upwards [O.mp h,(ple (pz _) w).mp p] with i e l
 exact fun s t u v=>mul_le_mul_of_nonneg_left (e s t u v) l
namespace Pie
variable (h:Pie F d q j ε D)
include h
lemma star(s:Dir): ∃o,Star F d q ε D s o:=by
 obtain⟨o,f,b⟩:=h.winds s
 simp only[←icing_strike d q F] at b
 refine⟨o,f,?_,fun R a=> ?_⟩
 · let Z:Card:=⟨0,0⟩
   have e:icing d q F Z=0:=by
     apply arr_ext
     intro i
     rw[icing,braid_eq,band_eq]
     dsimp[Z]
     simp[std_add,std_mul,std_neg]
   rw[show salt s=Z.rank s 1 by simp[salt,Z,Sticky.Card.rank],(b Z).2,e,zero_add,mul_one,std_ofNat]
 · have p:∀i,|infusion F d q ε R i|≤1:=icing_small d q F R (sm120 h.oval.2.1 (grow_std _))
   refine⟨⟨icing_few ..,fun i=>(p i).trans (one_le_two.trans z.main.G.two_le)⟩,p,?_⟩
   have c:=(b R).1 a
   exact order120 c (mul_nonneg h.oval.1.le (by simpa only [std_zero] using std_le.mpr (q.δ_pos d).le))

end Pie
end Ink
end
end RankCircuits
end OAI.NumberTheory
end
end
open OAI.NumberTheory.RankCircuits.NSA
open WdB121
namespace OAI.NumberTheory
open RankCircuits
noncomputable section
namespace RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Biscuit.Wafer
section
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
open Ballet Sticky
variable [PlaceAPI] {z:Archive}{F:Cab z}{ε:(fixed Real)}
 {d:Recipe}{q:Strip}{j:ℕ}{m:(fixed Nat)}{D:Rotor z.Spect m}
 {s:Dir}{o:Orders z.Spect}
lemma mark_ramp (F:Cab z) (d q j)(e:Oval ε):
  F.mark d q j ε (q.slot ε) • z.main.rampX (q.slot ε)=z.main.rampX (q.slot ε):=
 (e.oven q).mast_ramp ..
lemma mark_ribbon (F:Cab z) (d q j)(e:Oval ε) (a b):
  F.mark d q j ε (q.slot ε) • ribbon d q F (q.slot ε) a b=ribbon d q F (q.slot ε) a b:=
 (e.oven q).mast_stripe F (F.word_load _ _ _ _ e.eps)
  (ribbon_striped d q F (e.oven q) a b)
set_option maxHeartbeats 1200000 in
lemma moved_run (F:Cab z){t:Slot}(e:Oval ε)(p:HParam) (d q j)(f:Paint lane):
  F.mark d q j ε t • (F.stage ε p t).actor.run f=
   (tack F t p (F.word d q j ε) (wrap F f)).scale ε⁻¹ (e.2.2.mono (gS_G z)):=by
 change F.mark d q j ε t • F.turn t f • F.base ε p t=_
 rw [F.base_eq e.eps,act_scale,act_scale]; rfl
namespace Pie
variable (h:Pie F d q j ε D)
include h
variable (G:Gear z.rankR)
def voucher:=h.oven.topping F (D.gate F.torch (q.slot ε))
set_option maxHeartbeats 1200000 in
lemma salt_eq (r:Star F d q ε D s o):
  ((F.dance G d q ε)).sorted j s=h.oven.topping F (D.sorted z (q.slot ε) o):=by
 let b:=fun i=> -s.b (stageBin i)
 let u:=fun i=> -s.m (stageBin i)
 let Z:=fun i=>ribbon d q F (q.slot ε) (b i) (u i)
 let c:=std (2 / (d.N:ℝ))
 have m₀:z.main.G.Mod c:=z.main.G.mod_std _
 have e:2*D.a=c:=by
  unfold c
  rw [h.a]
  rw [std_div,std_ofNat,div_eq_mul_inv,std_inv]
 have st (i):(z.helm (q.slot ε)).Striped ((pinion F).take i ((2:(fixed Real)) • D.paint o)) (Z i):=by
  rw [← r.2.1,icing_take]
  exact ribbon_striped _ _ F h.oven _ _
 have s₀ (i:Bool):
   (((F.dance G d q ε)).M (reg j (stageBin i))).move (((F.dance G d q ε)).step (b i) (u i) (2/d.N))=
    Z i+(z.main.rampX (q.slot ε)).scale c m₀:=by
  change (F.mark d q) _ ε (q.slot ε) • (ribbon d q F (q.slot ε) (b i) (u i)+(z.main.rampX (q.slot ε)).scale c m₀)=_
  rw [act_add,act_scale,mark_ribbon _ _ _ _ h.oval,mark_ramp _ _ _ _ h.oval]
 have app:=h.oven.bite_sorted F h.valid o Z st e (mc:=m₀)
 dsimp only at app
 rw [app, ← s₀, ← s₀]
 rfl
set_option maxHeartbeats 1600000 in
lemma wafer (p:HParam)(n:NS p)(R:Card)(g:Glaze z D o (infusion F d q ε R))
  (k a:ℝ)(l:0≤a):
  Blur (((F.dance G d q ε)).setting j k (F.stage ε p (q.slot ε)).actor R a)
   (h.oven.cookie F (wheat F (q.slot ε) p D.k (steam F d q j ε k)
    (infusion F d q ε R) (ε*std (q.δ d*a)))):=by
 let b:=fun i=>q.δ d*R.b (stageBin i)
 let u:=fun i=>q.δ d*R.m (stageBin i)
 let Z:=fun i=>ribbon d q F (q.slot ε) (b i) (u i)
 let c:=std (q.δ d*a)
 have m₀:z.main.G.Mod c:=z.main.G.mod_std _
 have e:ε⁻¹*min 1 (max (ε*c) 0)=c:=by
  have p₀:0≤c:=by
   change 0≤ std (q.δ d*a)
   rw [← std_zero,std_le]
   exact mul_nonneg (q.δ_pos d).le l
  have sm:=Much.mul_bounded h.oval.2.1 (grow_std (q.δ d*a))
  have le:ε*c≤1:=(le_abs_self _).trans (sm.abs_lt.le.trans (abs_one.le))
  rw [max_eq_left (mul_nonneg h.oval.1.le p₀),min_eq_right le]
  exact inv_mul_cancel_left₀ h.oval.1.ne' _
 have st (i):(z.helm (q.slot ε)).Striped ((pinion F).take i (ε⁻¹ • infusion F d q ε R)) (Z i):=by
  rw [infusion,icing_vote _ _ _ _ _ _ h.oval]
  exact ribbon_striped _ _ F h.oven _ _
 have mi:z.main.G.Mod ε⁻¹:=h.oval.2.2.mono (gS_G z)
 have w (i:Bool):
   (((F.dance G d q ε)).M (reg j (stageBin i))).move (((F.dance G d q ε)).pose j k (F.stage ε p (q.slot ε)).actor R a (stageBin i))=
    (tack F (q.slot ε) p ((pinion F).take i D.k) ((pinion F).take i (steam F d q j ε k))).scale ε⁻¹ mi +
     Z i+(z.main.rampX (q.slot ε)).scale c m₀:=by
  change (F.mark d q) _ ε (q.slot ε) • ((F.stage _ _ _).actor.run _+ribbon d q F (q.slot ε) (b i) (u i) +
   (z.main.rampX (q.slot ε)).scale c m₀)=_
  rw [act_add,act_add,act_scale,mark_ribbon _ _ _ _ h.oval,mark_ramp _ _ _ _ h.oval,
   moved_run _ h.oval,h.stroke,braid_take,steam,braid_take]
  rfl
 let X i:=(tack F (q.slot ε) p ((pinion F).take i D.k) ((pinion F).take i (steam F d q j ε k))).scale ε⁻¹ mi +
  Z i+(z.main.rampX (q.slot ε)).scale c m₀
 have app:Blur ((X false).prod (X true)) (h.oven.cookie F (wheat F (q.slot ε) p D.k
   (steam F d q j ε k) (infusion F d q ε R) (ε*c))):=
  h.oven.bite n h.rig (h.breeze k) g.1 Z st e (mb:=m₀)
 unfold X at app
 rw [← w, ← w] at app
 exact app
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1650000 in
lemma gate (dy:Discrepancy F y₀ y₀ ε⁻¹)
   (dx:Discrepancy F G.ex y₀ ε⁻¹):
   ((F.dance G d q ε)).Gate j h.voucher where
 box:=h.oven.topping_box F (h.oven.gate_box h.valid)
 size s:=by
   obtain ⟨o,r⟩:=h.star s
   rw [voucher,h.salt_eq G r,h.oven.weight F h.valid r.1]
   exact AlmostLE.of_le le_rfl
 match_pair k s S T a b:=by
   obtain ⟨o,r⟩:=h.star s
   let X:=tack F (q.slot ε) y₀ D.k (steam F d q j ε k)
   let u:=2*z.main.G.res ε⁻¹*(X.npair (D.gate F.torch (q.slot ε))-X.npair (D.sorted z (q.slot ε) o))
   have e {Y} (t:((F.dance G d q ε)).Setting j k s Y):
       OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (h.voucher.npair Y-(((F.dance G d q ε)).sorted j s).npair Y) (u):=by
     rw [voucher,h.salt_eq G r]
     rcases t with ⟨p,A,a,sel,b,c,rfl⟩
     have g:=r.2.2 A b
     rcases sel with rfl | rfl
     · exact h.oven.smear_diff dy (h.butter k) h.bill r.1 g
         (h.wafer G y₀ (ns_std _) A g k a c)
     · exact h.oven.smear_diff dx (h.butter k) h.bill r.1 g
         (h.wafer G G.ex (ns_std _) A g k a c)
   have u' :=AlmostEq.trans (e a) (AlmostEq.symm (e b))
   unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq at u' ⊢
   rw [sub_sub_sub_comm]
   exact u'
end Pie
end Ink
end
end RankCircuits
namespace RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Biscuit.Sale
section
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
open Ballet Sticky
def tag (C:ℝ):=39*C+64
lemma tag_one {C}(h:1≤C):1≤tag C:=by unfold tag; linarith
variable {ε:(fixed Real)}{r:(fixed Real)}
lemma basic (q:Strip)(d:Recipe)(e:Oval ε):
   (q.slot ε).self / (q.slot ε).mu≤ε*std (q.premium d):=by
 rw [q.slot_self e.1,q.slot_mu e.1]
 have h:=e.1
 have b:=std_le.mpr (q.blemish_le d)
 rw [std_div] at b
 calc
   _=ε*(std q.blemish / std q.vol):=by field_simp
   _≤_:=mul_le_mul_of_nonneg_left b h.le
def Cheap (q:Strip)(d:Recipe)(ε r:(fixed Real)):=
 r / (q.slot ε).a≤2*(ε*std (q.premium d))
lemma Cheap.zero (q:Strip)(d:Recipe)(e:Oval ε):Cheap q d ε 0:=by
 unfold Cheap; rw [zero_div]
 have p:0<std (q.premium d):=by rw [← std_zero,std_lt]; exact q.premium_pos d
 exact (mul_pos zero_lt_two (mul_pos e.1 p)).le
lemma Cheap.of_rate (q:Strip)(d:Recipe)(e:Oval ε)
  (h:r≤2*(std (d.N:ℝ)*(q.slot ε).t)*std (q.taxLog d)):
  Cheap q d ε r:=by
 unfold Cheap
 apply (div_le_div_of_nonneg_right h (q.slot ε).a_pos.le).trans
 rw [q.slot_t e.1,q.slot_a]
 simp only [Strip.premium,std_mul,std_div]
 exact le_of_eq (by ring)
variable [PlaceAPI] {z:Archive}{q:Strip}{d:Recipe}{C:ℝ}
def Major (z:Archive)(C:ℝ):=1≤C∧z.fixture.K≤ std C
lemma major (z:Archive):∃C,Major z C:=by
 obtain ⟨a,h⟩:=bdd_by_real z.fixture.K_bounds.2
 exact ⟨max 1 a,le_max_left ..,(abs_le.mp h).2.trans (by
  change std a≤_
  (try simp only [std_inj,std_lt,std_le]); exact le_max_right ..)⟩
lemma Cheap.toll (p:Cheap q d ε r)(e:Oval ε)(u:0≤r)
   (c:Major z C):
   z.fixture.toll (q.slot ε) r≤ε*std (tag C*q.premium d):=by
 set t:=q.slot ε
 calc
   _=39*z.fixture.K*(t.self/t.mu)+32*(r*t.nu / t.mu):=by
     unfold SQ.Fixture.toll SQ.Fixture.debit
     rw [z.fixture.tax_eq]; ring
   _≤39*std C*(ε*std (q.premium d))+32*(2*(ε*std (q.premium d))):=by
     have a:r*t.nu / t.mu≤2*(ε*std (q.premium d)):=le_trans (by
       apply (div_le_div_of_nonneg_right
         (mul_le_mul_of_nonneg_left t.nu_bounds.2 u) t.mu_pos.le).trans
       change _≤r / t.a
       exact le_of_eq (by field_simp [t.mu_pos.ne'])) p
     have n:=div_nonneg t.self_pos.le t.mu_pos.le
     have k:0≤ std C:=by rw [← std_zero,std_le]; exact zero_le_one.trans c.1
     exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left c.2 (by norm_num))
       (basic q d e) n (mul_nonneg (by norm_num) k)) (mul_le_mul_of_nonneg_left a (by norm_num))
   _=_:=by simp only [tag,std_mul,std_add,std_ofNat]; ring
variable {F:Cab z}{j:ℕ}{m:(fixed Nat)}{D:Rotor z.Spect m}
lemma Pie.cheap (h:Pie F d q j ε D):Cheap q d ε D.bill:=by
 apply Cheap.of_rate q d h.oval
 rw [Rotor.bill,h.w]
 have l:(m:(fixed Real)) / pencilWidth≤2*(std (d.N:ℝ)*(q.slot ε).t):=by
  rw [div_le_iff₀ (Q_pos 1000000000),mul_assoc]
  exact h.wide
 have u:0≤ std (q.taxLog d):=by rw [← std_zero,std_le]; exact (q.tax_pos d).le
 exact mul_le_mul_of_nonneg_right l u
open Curve Bundle
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
lemma Oven.post (e:Oven ε (q.slot ε))
  {X:(z.main.X (q.slot ε)).Flag}(w:X.box 2)(F:Cab z):
  let a:=z.torque.body (q.slot ε) 0
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (Ballet.fee (OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod (a) (a)) ε (e.topping F X)) (2*Ballet.fee a ε X):=by
 intro a
 have h:=height_send (Slot.good37 e.good (gS_u z)) e.live (pinion F) w
 have d:(OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod (a) (a)).height (e.topping F X)=
   2*(OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod (a) (a)).height (e.wire.send (pinion F) X):=by
  change (Bundle.prod a a).height (e.wire.send F.air.probe (X.scale 2 (B35.twoMod _)))=_
  rw [e.wire.send_scale,Bundle.height,Bundle.height,dg_scale,Scale.res_ofNat,max_eq_left zero_le_two]
  change -(2*(Bundle.prod a a).dg (e.wire.send F.air.probe X)) / _=_
  ring
 rw [Ballet.fee,Ballet.fee,d]
 have l:=z.main.ug35
 have m:=e.1.2.2.mono (gS_u z)
 have n:z.main.u.Mod ε:=Grow.weaken (Much.grow e.1.2.1)
 have b:Grow (z.main.G.res z.main.u.v) (z.main.G.res ε)⁻¹ 1:=by
  rw [← Scale.res_inv (n.mono l) (C38.nz (m.mono l) e.1.1)]
  apply (C38.changeG l).mpr
  rw [Scale.R.val_one]
  exact B35.resMod l m
 have r:=AlmostEq.mul_right h b
 have t:Grow (2:z.main.G.R) 2 1:=by
  simpa only [one_add_one_eq_two] using Grow.add (Grow.refl (g:=(2:z.main.G.R)) 1) (Grow.refl 1)
 rw [mul_div_assoc,div_eq_mul_inv,div_eq_mul_inv]
 apply AlmostEq.mul_left _ t
 exact fun n=>r (Grow.weaken n)
variable [SQ.Passage] [SQ.PassagePlus]
omit [PlaceAPI] [SQ.Passage] [SQ.PassagePlus] in
private lemma claim {G g:Scale}(l:g≤G){x:G.R}{a:ℝ}{b:(fixed Real)}
   (p:0<ε)(m:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ε) (1))(f:g.Mod ε⁻¹)(h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (g.v) (|x.val|) (b))(w:b≤ε*std a):
   Capped (x / G.res ε) a:=by
 have k:=AlmostLE.trans (AlmostLE.of_le (le_abs_self x.val)) (AlmostLE.trans h (AlmostLE.of_le w))
 have r:=AlmostLE.mul_left_nonneg k (inv_nonneg.mpr p.le) f
 rw [inv_mul_cancel_left₀ p.ne',← div_eq_inv_mul] at r
 have n:G.Mod ε:=Grow.weaken (Much.grow m)
 have j:G.Mod (x.val / ε):=by rw [div_eq_mul_inv]; exact x.mod.mul (f.mono l)
 have o:=B35.seq (B35.right l (Scale.res_approx j)) r
 rw [Scale.res_div x.mod n (C38.nz (f.mono l) p),Scale.res_val] at o
 exact fun v=>o (Grow.weaken v)
lemma sold {X:(z.main.X (q.slot ε)).Flag}(e:Oval ε)
  (f:z.torque.f.Mod ε⁻¹)(v:z.fixture.Voucher (q.slot ε) X r)
  (p:Cheap q d ε r)
  (c:Major z C):
  Capped (Ballet.fee (z.torque.body (q.slot ε) 0) ε X) (tag C*q.premium d):=by
 have n:z.torque.f.Mod ε:=Grow.weaken (Much.grow e.2.1)
 have u:=q.slot_good e.1 n f
 have m:z.torque.f.Mod r:=by
  unfold Cheap at p
  exact B35.down (((B35.twoMod _).mul (n.mul (z.torque.f.mod_std _))).mul u.1.1)
   v.nonneg ((div_le_iff₀ (q.slot ε).a_pos).mp p)
 have h:=z.torque.ticket u v m
 exact claim (z.torque.fw38.le.trans z.torque.wg38) e.1 e.2.1 f h (p.toll e v.nonneg c)
lemma sold2 {X:(z.main.X (q.slot ε)).Flag}(e:Oval ε)
  (f:z.torque.f.Mod ε⁻¹)(v:z.fixture.Voucher (q.slot ε) X r)
  (p:Cheap q d ε r)(c:Major z C):
  Capped (Ballet.fee (z.torque.body (q.slot ε) 0) ε X) (2*tag C*q.premium d):=
 (sold e f v p c).mono (by nlinarith [tag_one c.1,q.premium_pos d])
lemma Pie.price [Keeps z] (h:Pie F d q j ε D)
  (f:z.torque.f.Mod ε⁻¹)(c:Major z C):
  let a:=z.torque.body (q.slot ε) 0
  Capped (Ballet.fee (OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod (a) (a)) ε h.voucher) (2*tag C*q.premium d):=by
 intro a
 have v:=h.valid.voucher_gate z.fixture (Slot.later35 h.oven.good.1 (gS_u z)) h.sized F.torch
 rw [mul_assoc]
 exact ((sold h.oval f v h.cheap c).mul (HasSt.ofNat _) (by norm_num)).down
  (AlmostEq.le (h.oven.post v.box F))
end Ink
end
end RankCircuits
namespace RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Biscuit.Choreo
section
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
open Ballet Sticky
lemma wind_one (d:Recipe)(q:Strip){a:ℝ}(h:Sticky.IsSign a) (i):
   |band d q 0 a i| ≤ 1:=by
 rw [band_eq,std_zero,zero_add]
 rcases h with rfl|rfl <;> rcases color_sign d q i with e|e <;>
   simpa only [e,std_neg,std_one,one_mul,neg_mul,abs_neg] using u_abs i
variable [PlaceAPI] {z:Archive}{F:Cab z}
variable [Keeps z] [SQ.Passage] [SQ.PassagePlus]
lemma tickets {G:Gear z.rankR}{ε:(fixed Real)}(e:Oval ε)
  (f:z.torque.f.Mod ε⁻¹)
  (dy:Discrepancy F y₀ y₀ ε⁻¹)
  (dx:Discrepancy F G.ex y₀ ε⁻¹)
  {C}(c:Major z C)(d:Recipe)(q:Strip):
  (F.dance G d q ε).Quota (z.torque.body (q.slot ε) 0) (2*tag C) where
 gate j p u:=by
  obtain ⟨_,_,h⟩:=e.pie F p u q
  exact ⟨_,h.gate G dy dx,h.price f c⟩
 ramp j _ _:=by
  rw [← Flag.smul_eq]
  change Capped (Ballet.fee _ _ (F.mark d q j ε (q.slot ε) • z.main.rampX (q.slot ε))) _
  rw [mark_ramp _ _ _ _ e]
  exact sold2 e f (z.fixture.voucher_rampX (Slot.later35 (e.oven q).good.1 (gS_u z))) (.zero _ _ e) c
 jitter j a _ h:=by
  rw [← Flag.smul_eq]
  change Capped (Ballet.fee _ _ (F.mark d q j ε (q.slot ε) • ribbon d q F (q.slot ε) 0 a)) _
  rw [mark_ribbon _ _ _ _ e]
  have y:=ribbon_striped d q F (e.oven q) 0 a
  have b:=y.box (e.oven q).wire (r:=1) (fun i=>by rw [wrap,icomp_apply]; exact wind_one d q h _)
  have v:=z.fixture.voucher_striped (Slot.later35 (e.oven q).good.1 (gS_u z)) z.hawser b y
  exact sold2 e f v (.zero _ _ e) c
open Filter
theorem choreo (F:Cab z)(pas:F.PAS)(port:F.PortEnd):F.Choreography:=by
 intro G
 obtain ⟨C,c⟩:=major z
 have n:NS y₀:=ns_std _
 have n' :NS G.ex:=ns_std _
 apply via_swell
 have bot (n): ⊥ < QS n:=by
   rw [Scale.lt_def,Scale.v_bot]
   exact fun h=>(Q_large n).2 (Grow.change (QS_cmp n).2 h)
 filter_upwards [swell_pos,swell_inf,swell_lt gS (bot _),swell_lt z.torque.f (bot _),
   crisp pas port n n,crisp pas port n' n] with u p i s t dy dx
 have m {H:Scale} (l:Much u 1 H.v):H.Mod u⁻¹⁻¹:=by
   rw [inv_inv]
   exact B35.down (B35.selfMod H) p.le (K36.cap (K36.same u) l H.v_pos).le
 have n:(⊥:Scale).Tiny u⁻¹:=B35.bigInv (by change Much (⊥:Scale).v 1 u; rw [Scale.v_bot]; exact i)
 have e:Oval u⁻¹:= ⟨inv_pos.mpr p,by simpa only [Scale.Tiny,Scale.v_bot] using! n,m s⟩
 refine ⟨2*tag C,by linarith [tag_one c.1],tickets e (m t) ?_ ?_ c⟩
 · rwa [inv_inv]
 · rwa [inv_inv]
end Ink
end
end RankCircuits
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open WdB122

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

theorem slotLimit122 (q : Square.Params) : q.slotCap ≤ q.bar := by
  have step {a b : fixed Real} (ha : 0 < a) (hb : 0 < b)
      (h : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much a 1 b) : a ≤ b := by
    apply le_of_not_gt
    intro l
    exact h (Grow.base_of_le (by rw [abs_of_pos ha,abs_of_pos hb]; exact l.le))
  have fs := one_pos.trans q.gaps_floorWide.1
  have ds := zero_lt_two.trans_le q.d.two_le
  exact (step (one_pos.trans q.gaps_slotCap.1) fs q.gaps_slotCap.2.2).trans
    ((step fs ds q.gaps_floorWide.2.2).trans (step ds q.gaps.2.2.1 q.gaps_d.2))

theorem limCharge122 (G : Scale) (s : G ≤ EjS 50)
    {d : fixed Real} (hd : 0 < d) (dd : d ≤ (Q 1000000000)⁻¹) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE G.v
      (2 * ((Ej 75)⁻¹ ^ 100) + 3 * d) 0 := by
  have sm : Grow (Ej 50) G.v 1 :=
    Grow.change (show Grow (EjS 50).v G.v 1 from s) (EjS_cmp 50).1
  have ep := zero_lt_two.trans_le (Ej_two_le 75)
  have tiny : G.Tiny (Ej 75)⁻¹ := by
    intro h
    apply Ej_gap (by decide : 50 < 75)
    have h' := Grow.mul (Grow.change h sm) (Grow.refl (Ej 75))
    rwa [one_mul,inv_mul_cancel₀ ep.ne'] at h'
  have le : Ej 75 ≤ Q 1000000000 := by
    apply le_trans _ (Q_strictMono.monotone (by decide : 510000001 ≤ 1000000000))
    by_contra! h
    apply (Ej_trigger 75).2.2
    exact Grow.base_of_le (by rw [abs_of_pos (Q_pos _),abs_of_pos ep]; exact h.le)
  have dt : G.Tiny d := by
    refine Grow.trans_much (Grow.of_abs_le ?_) tiny
    rw [abs_of_pos hd,abs_of_pos (inv_pos.mpr ep)]
    apply dd.trans
    simpa only [one_div] using one_div_le_one_div_of_le ep le
  have t : G.Tiny ((Ej 75)⁻¹ ^ 100) := by
    rw [show 100 = 99+1 from rfl,pow_succ']
    exact tiny.mul_mod (tiny.mod.pow 99)
  have m : G.Mod 2 := by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one
  have n : G.Mod 3 := by convert m.add G.mod_one using 1; norm_num
  apply AlmostEq.le
  rw [show 2 * ((Ej 75)⁻¹ ^ 100) + 3 * d = ((Ej 75)⁻¹ ^ 100)*2 + d*3 by rw [mul_comm 2,mul_comm 3]]
  change G.Tiny (_ - 0)
  rw [sub_zero]
  exact (t.mul_mod m).add (dt.mul_mod n)

open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
theorem typeTail.{u,v} {J : NSA.ShelfModel.Stage} {Γ : Type u} {A : Γ → Type v} {e : NSA.Transfer.Prog.Env Γ}
    {s : Sample → Γ} {T : Sample → Type v}
    (t : Models J e s) (eq : (fun i => A (s i)) = T) : Rep J (readType Γ A e) T := by
  subst T
  exact rep_readType _ _ _ _ t

theorem shapeTail (z : Run) : z.feed.shapes = mapH z.p (fun P => P.Shape) := by
  obtain ⟨j,a,hp⟩ := exists_rep_hy z.p
  have hf : Rep j z.feed.f (fun i => (a i).frame) := mapH_rep hp (fun P => P.frame)
  have he : Rep j z.feed.shapes (fun i => (a i).Shape) := by
    apply typeTail
    · solve_by_elim only [models_push,models_empty,hf]
    · rfl
  exact payload_inj (he.trans (mapH_rep hp (fun P => P.Shape)).symm)

noncomputable abbrev seatTail122 (z : Run) := pairH z.p (fun P => P.Shape) z.String.val (shapeTail z)
noncomputable abbrev panelT (z : Run) := pairH (seatTail122 z) (fun q => q.1.Panel q.2)
    (I := mapH (seatTail122 z) (fun q => q.1.Panel q.2)) z.panel rfl

theorem paneTail (z : Run) : mapH (panelT z) (fun q => q.1.1) = z.p := by
  refine (mapH_pair (seatTail122 z) (fun q => q.1.Panel q.2)
    (I := mapH (seatTail122 z) (fun q => q.1.Panel q.2)) z.panel rfl (fun q => q.1)).trans ?_
  exact (mapH_pair z.p (fun P => P.Shape) z.String.val (shapeTail z) id).trans (mapH_id z.p)

namespace Run
open Filter
variable [PrismAPI] (z : Run)

variable {p : HPrime}

open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
noncomputable def chosen122 (P : Production) (q : Nat.Primes) : P.Port q :=
  Classical.ofNonempty

private theorem dataF122.{u,v} {J : NSA.ShelfModel.Stage} {Γ : Type u} {A : Γ → Type v} {f : ∀ t, A t}
    {e : NSA.Transfer.Prog.Env Γ} {I : NSA.Obj.{v}} {h : NSA.Transfer.Prog.Fits Γ A f e I}
    {s : Sample → Γ} {T : Sample → Type v} {y : ∀ i, T i}
    (t : Models J e s) (eq : GermKit.pay J (fun i => f (s i)) = GermKit.pay J y) :
    Rep J (NSA.Transfer.Prog.read Γ A f e I h) y :=
  (rep_read _ _ _ _ _ h _ t).trans eq

set_option maxHeartbeats 890000 in
private theorem data122 {j : ShelfModel.Stage} {a : Sample → Production} {q : Sample → Nat.Primes}
    (u : Params) (hp : Rep j p q)
    (hk : Rep j u.k (fun i => (a i).toStationField))
    (hn : Rep j u.n (fun i => (a i).n))
    (hb : Rep j u.bar (fun i => (a i).bar)) :
    Rep j (u.chip p) (fun i => (chosen122 (a i) (q i)).Chip) ∧
    Rep j (u.cloud p) (fun i => (chosen122 (a i) (q i)).measure) ∧
    Rep j (u.dust p) (fun i => (chosen122 (a i) (q i)).g.err) ∧
    Rep j (u.platesOf p) (fun i => (a i).Port (q i)) ∧
    Rep j (u.atlas p) (fun i => chosen122 (a i) (q i)) := by
  have k := models_push PUnit.{1} (fun _ => StationField) _ _ u.k _ _ models_empty hk
  have n := models_push _ (fun _ => ℕ) _ _ u.n _ _ k hn
  have b := models_push _ (fun _ => ℝ) _ _ u.bar _ _ n hb
  have hm : Rep j u.maps (fun i => chosen122 (a i)) := by
    unfold Params.maps
    exact rep_read ((_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) (fun v => ∀ q : Nat.Primes, Atlas v.1.1.2 q v.1.2 v.2)
      (fun _ _ => Classical.ofNonempty) _ _ _ _ b
  have x := models_push _ (fun _ => Nat.Primes) _ _ p _ _ k hp
  have y := models_push _ (fun _ => ℕ) _ _ u.n _ _ x hn
  have d := models_push _ (fun _ => ℝ) _ _ u.bar _ _ y hb
  have t := models_push _ (fun r => ∀ l : Nat.Primes, Atlas r.1.1.1.2 l r.1.2 r.2) _ _
    u.maps _ _ d hm
  have v := models_push PUnit.{1} (fun _ => Nat.Primes) _ _ p _ _ models_empty hp
  have w := models_push _ (fun _ => StationField) _ _ u.k _ _ v hk
  have i := models_push _ (fun _ => ℕ) _ _ u.n _ _ w hn
  have l := models_push _ (fun _ => ℝ) _ _ u.bar _ _ i hb
  have m := models_push _ (fun r => ∀ h : Nat.Primes, Atlas r.1.1.2 h r.1.2 r.2) _ _
    u.maps _ _ l hm
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Params.chip
    exact rep_readType _ _ _ _ t
  · unfold Params.cloud
    exact rep_read _ _ _ _ _ _ _ t
  · unfold Params.dust
    apply dataF122
    · exact m
    · rfl
  · unfold Params.platesOf
    exact rep_readType _ _ _ _ d
  · have hM := models_push _ (fun r => ∀ v : Nat.Primes, Atlas r.1.1.2 v r.1.2 r.2) _ _ u.maps _ _ b hm
    have hP := models_push _ (fun _ => Nat.Primes) _ _ p _ _ hM hp
    unfold Params.atlas
    exact rep_read _ _ _ _ _ _ _ hP

set_option maxHeartbeats 1000000 in
theorem cloud122 {j : ShelfModel.Stage} {a : Sample → Production} {q : Sample → Nat.Primes}
    (ha : Rep j z.p a) (hp : Rep j p q) :
    Rep j (z.cfg.chip p) (fun i => (chosen122 (a i) (q i)).Chip) ∧
    Rep j (z.cfg.cloud p) (fun i => (chosen122 (a i) (q i)).measure) ∧
    Rep j (z.cfg.dust p) (fun i => (chosen122 (a i) (q i)).g.err) ∧
    Rep j (z.cfg.platesOf p) (fun i => (a i).Port (q i)) ∧
    Rep j (z.cfg.atlas p) (fun i => chosen122 (a i) (q i)) := by
  have hs : Rep j (sceneOf z.p) (fun i => (a i).toScenery) :=
    mapH_rep ha (fun P : Production => P.toScenery)
  apply data122 (a := a) z.cfg hp
  · change Rep j (snapshot (sceneOf z.p)).k _
    have v := Lift.rep_map Scenery.toStationField hs
    rw [Lift.map_eq] at v
    exact v
  · change Rep j (snapshot (sceneOf z.p)).n _
    have v := Lift.rep_map (fun r : Scenery => r.dial.n) hs
    rw [Lift.map_eq] at v
    exact v
  · change Rep j (snapshot (sceneOf z.p)).bar _
    have v := Lift.rep_map Scenery.bar hs
    rw [Lift.map_eq] at v
    exact v

private abbrev T122 := (Production × Nat.Primes) × Stamp
private abbrev port122 (x : T122) := chosen122 x.1.1 x.1.2
private abbrev space122 (x : T122) := (port122 x).Chip → Prop
private abbrev token122 (x : T122) (c : (port122 x).Chip) :=
  x.1.1.Safe x.2 c

private theorem flagEq122 (p : HPrime) (s : Slot) :
    z.cfg.Flag p = mapH (zipH (zipH z.p p) s) space122 := by
  obtain ⟨j,a,q,ha,hp⟩ := pair_rep_hy z.p p
  obtain ⟨r,w,hw⟩ := (rep_std j Stamp).exists_rep s
  have e := rep_arr (((z.cloud122 ha hp).1).reidx r) (rep_std _ Prop)
  have y := Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (ha.reidx r) (hp.reidx r)) hw
  exact payload_inj (e.trans (mapH_rep y space122).symm)

noncomputable def flag122 (p : HPrime) (s : Slot) (b : Prop → Prop) : z.cfg.Flag p :=
  readH (zipH (zipH z.p p) s) space122 (fun x c => b (token122 x c)) (z.flagEq122 p s)

theorem flagRep122 {s : Slot} {j : ShelfModel.Stage} {a : Sample → Production}
    {q : Sample → Nat.Primes} {w : Sample → Stamp}
    (ha : Rep j z.p a) (hp : Rep j p q) (hs : Rep j s w) (b : Prop → Prop) :
    Rep j (z.flag122 p s b) (fun i => fun c : (chosen122 (a i) (q i)).Chip =>
      b ((a i).Safe (w i) c)) :=
  readH_rep space122 (fun x c => b (token122 x c)) (z.flagEq122 p s)
    (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk ha hp) hs)

noncomputable abbrev desk122 (p : HPrime) := zipH (panelT z) p

theorem plates122 (p : HPrime) : z.cfg.platesOf p =
    mapH (z.desk122 p) (fun q => q.1.1.1.Port q.2) := by
  obtain ⟨j,a,q,h,k⟩ := pair_rep_hy (panelT z) p
  have m : Rep j z.p (fun i => (a i).1.1) := (paneTail z) ▸ mapH_rep h (fun x => x.1.1)
  exact payload_inj ((z.cloud122 m k).2.2.2.1.trans
    (mapH_rep (Lift.rep_map₂ Prod.mk h k) (fun t => t.1.1.1.Port t.2)).symm)

noncomputable abbrev portT122 (p : HPrime) :=
  pairH (z.desk122 p) (fun q => q.1.1.1.Port q.2) (z.cfg.atlas p) (z.plates122 p)

theorem chip122 (p : HPrime) (s : Slot) :
    z.cfg.chip p = mapH (zipH (z.portT122 p) s) (fun q => q.1.2.Chip) := by
  obtain ⟨j,a,q,h,k⟩ := pair_rep_hy (panelT z) p
  have m : Rep j z.p (fun i => (a i).1.1) := (paneTail z) ▸ mapH_rep h (fun x => x.1.1)
  have u := z.cloud122 m k
  have v := pairH_rep (s := z.desk122 p) (fun q => q.1.1.1.Port q.2) (z.plates122 p)
    (Lift.rep_map₂ Prod.mk h k) u.2.2.2.2
  exact (payload_inj (u.1.trans (mapH_rep v (fun x => x.2.Chip)).symm)).trans
    (mapH_fst (z.portT122 p) s (fun x => x.2.Chip)).symm


private abbrev up122.{u,v} {G : Type u} (e : Prog.Env G) (A : G → Type v) {J : NSA.Obj.{v}} (x : J) :=
  Prog.push G A J e x
private abbrev env122 (u : Params) (p : HPrime) :=
  up122 (up122 (up122 (up122 (up122 Prog.empty (fun _ => StationField) u.k)
    (fun _ => Nat.Primes) p) (fun _ => ℕ) u.n) (fun _ => ℝ) u.bar)
    (fun t => ∀ b : Nat.Primes, Atlas t.1.1.1.2 b t.1.2 t.2) u.maps

private abbrev point122 (P : Production) (p : Nat.Primes) :=
  (⟨⟨⟨⟨⟨PUnit.unit,P.toStationField⟩,p⟩,P.n⟩,P.bar⟩,chosen122 P⟩ :
    Σ t : (Σ _ : (Σ _ : (Σ _ : (Σ _ : PUnit.{1}, StationField), Nat.Primes), ℕ), ℝ),
      ∀ b : Nat.Primes, Atlas t.1.1.1.2 b t.1.2 t.2)

set_option maxHeartbeats 1000000 in
theorem basics122 {j : ShelfModel.Stage} {a : Sample → Production} {q : Sample → Nat.Primes}
    (ha : Rep j z.p a) (hq : Rep j p q) :
    Models j (env122 z.cfg p) (fun i => point122 (a i) (q i)) ∧
    Rep j z.cfg.L (fun i => (a i).L) ∧
    Rep j z.cfg.k (fun i => (a i).toStationField) ∧
    Rep j z.cfg.n (fun i => (a i).n) ∧
    Rep j z.cfg.bar (fun i => (a i).bar) := by
  have hs : Rep j (sceneOf z.p) (fun i => (a i).toScenery) :=
    mapH_rep ha (fun P : Production => P.toScenery)
  have hk := Lift.rep_map Scenery.toStationField hs
  have hn := Lift.rep_map (fun r : Scenery => r.dial.n) hs
  have hb := Lift.rep_map Scenery.bar hs
  rw [Lift.map_eq] at hk hn hb
  refine ⟨?_,?_,hk,hn,hb⟩
  · have k := models_push PUnit.{1} (fun _ => StationField) _ _ z.cfg.k _ _ models_empty hk
    have n := models_push _ (fun _ => ℕ) _ _ z.cfg.n _ _ k hn
    have b := models_push _ (fun _ => ℝ) _ _ z.cfg.bar _ _ n hb
    have hm : Rep j z.cfg.maps (fun i => chosen122 (a i)) := by
      unfold Params.maps
      exact rep_read ((_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ)
        (fun v => ∀ q : Nat.Primes, Atlas v.1.1.2 q v.1.2 v.2)
        (fun _ _ => Classical.ofNonempty) _ _ _ _ b
    exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ k hq) hn) hb) hm
  · exact rep_readType _ (fun t => t.2.L) _ _
      (models_push _ (fun _ => Scenery) _ _ _ _ _ models_empty hs)

theorem attachRep.{u,v} {A : Type u} {s : Hy A} (F : A → Type v)
    {I : NSA.Obj.{v}} {x : I} {j : ShelfModel.Stage} {a : Sample → A} {b : ∀ i, F (a i)}
    (h : Rep j s a) (k : Rep j x b) :
    Rep j (pairH s F x (payload_inj (k.type.trans (mapH_rep h F).symm)))
      (fun i => (⟨a i,b i⟩ : Sigma F)) :=
  pairH_rep _ _ h k

abbrev Boards122 := Σ w : (Σ P : Production, P.Shape), w.1.Panel w.2

theorem readBy122.{u,v} {A : Type u} {s : Hy A} {j : ShelfModel.Stage}
    {a : Sample → A} (h : Rep j s a) (F : A → Type v) (f : ∀ a, F a)
    {I : NSA.Obj.{v}} (k : Rep j I (fun i => F (a i))) :
    Rep j (readH s F f (payload_inj (k.trans (mapH_rep h F).symm))) (fun i => f (a i)) :=
  readH_rep F f _ h

section
variable {z} {j : ShelfModel.Stage} {a : Sample → Production} {q : Sample → Nat.Primes}
    (ha : Rep j z.p a) (hq : Rep j p q)
    {s : Slot} {w : Sample → Stamp} {e : fixed ℕ} {n : Sample → ℕ}
    {c : z.cfg.Cell p} {C : ∀ i, (chosen122 (a i) (q i)).Chip}
    {r : z.cfg.Pen p} {R : ∀ i, (chosen122 (a i) (q i)).Rod (a i).L (a i).L}
    {X Y : z.cfg.soil p} {x y : ∀ i, (chosen122 (a i) (q i)).Land (a i).L}
    {u v : z.cfg.yarn c} {U V : ∀ i, (C i).Vec (a i).L}
include ha hq

theorem penType122 :
    Rep j (z.cfg.rods p z.cfg.L z.cfg.L) (fun i => (chosen122 (a i) (q i)).Rod (a i).L (a i).L) := by
  obtain ⟨b,l,_⟩ := z.basics122 ha hq
  apply typeTail
  · exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ b l) l
  · rfl

private theorem landType122 :
    Rep j (z.cfg.parcel p z.cfg.L) (fun i => (chosen122 (a i) (q i)).Land (a i).L) := by
  obtain ⟨b,l,_⟩ := z.basics122 ha hq
  apply typeTail
  · exact models_push _ _ _ _ _ _ _ b l
  · rfl

private theorem vecType122 (hc : Rep j c C) :
    Rep j (z.cfg.yarn c) (fun i => (C i).Vec (a i).L) := by
  obtain ⟨b,l,_⟩ := z.basics122 ha hq
  apply typeTail
  · exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ b hc) l
  · rfl

private theorem seaRep122 :
    Rep j (z.cfg.sea : z.cfg.soil p) (fun i => (chosen122 (a i) (q i)).sea (a i).L) := by
  obtain ⟨b,l,_⟩ := z.basics122 ha hq
  apply dataF122
  · exact models_push _ _ _ _ _ _ _ b l
  · rfl

private theorem landSup122 (h : Rep j X x) (k : Rep j Y y) :
    Rep j (X ⊔ Y) (fun i => Atlas.landSup (x i) (y i)) := by
  obtain ⟨b,l,_⟩ := z.basics122 ha hq
  apply dataF122
  · exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ b l) h) k
  · rfl

private theorem subRep122 (hc : Rep j c C) (h : Rep j u U) (k : Rep j v V) :
    Rep j (u - v) (fun i => Atlas.vecSub (U i) (V i)) := by
  obtain ⟨b,l,_⟩ := z.basics122 ha hq
  apply dataF122
  · exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ b l) hc) h) k
  · rfl

private theorem hitRep122 (hc : Rep j c C) (hr : Rep j r R) (h : Rep j u U) :
    Rep j (r.hit u) (fun i => R i (C i) (U i)) := by
  obtain ⟨b,l,_⟩ := z.basics122 ha hq
  apply dataF122
  · exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ b l) l) hr) hc) h
  · rfl

private theorem holds122 (hc : Rep j c C) (h : Rep j X x) (k : Rep j u U) :
    Tr j (Params.Land.Holds X u) (fun i => U i ∈ x i (C i)) := by
  obtain ⟨b,l,_⟩ := z.basics122 ha hq
  unfold Params.Land.Holds
  exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ b l) hc) h) k)

private theorem strokeRep122 (he : Rep j e n) :
    Rep j ((z.cfg.stroke (p := p) e).pen) (fun i =>
      Atlas.Wind.pen (I := (a i).L) (Atlas.gust
        (fun c : (chosen122 (a i) (q i)).Chip => n i * c.beat))) := by
  obtain ⟨b,l,_⟩ := z.basics122 ha hq
  have t : Rep j (z.cfg.rhythm (p := p) e)
      (fun i => fun c : (chosen122 (a i) (q i)).Chip => n i * c.beat) := by
    apply dataF122
    · exact models_push _ _ _ _ _ _ _ b he
    · rfl
  have g : Rep j (z.cfg.stroke (p := p) e)
      (fun i => Atlas.gust (fun c : (chosen122 (a i) (q i)).Chip => n i * c.beat)) := by
    apply dataF122
    · exact models_push _ _ _ _ _ _ _ b t
    · rfl
  apply dataF122
  · exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ b l) g
  · rfl

private theorem ghostPlain122 (hs : Rep j s w) :
    Rep j (z.cfg.ghost (p := p) s) (fun i => (chosen122 (a i) (q i)).ghost (I := (a i).L) (w i)) ∧
    Rep j (z.cfg.plain (p := p) s) (fun i => (chosen122 (a i) (q i)).berth (I := (a i).L) (w i) ⟨0,0⟩) := by
  obtain ⟨m,l,_⟩ := z.basics122 ha hq
  have g := models_push _ (fun _=>Stamp) _ _ s _ _ (models_push _ (fun _=>Type) _ _ z.cfg.L _ _ m l) hs
  constructor
  · apply dataF122
    · exact g
    · rfl
  · apply dataF122
    · exact models_push _ (fun _=>Gauge) _ _ Mode.canon _ _ g (rep_std j (⟨0,0⟩:Gauge))
    · rfl
end

section
variable {z} {j : ShelfModel.Stage} {a : Sample → Production} {q : Sample → Nat.Primes}
    (ha : Rep j z.p a) (hq : Rep j p q)
    {s : Slot} {w : Sample → Stamp}
    {r : z.cfg.Pen p} {R : ∀ i, (chosen122 (a i) (q i)).Rod (a i).L (a i).L}
    {u : z.Col} {U : ∀ i, (a i).Col}
include ha hq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
theorem noteRep122 (hs : Rep j s w) (hr : Rep j r R) (hu : Rep j u U) :
    Tr j (z.cfg.Note s r (z.cfg.atPrime p u))
      (fun i => (chosen122 (a i) (q i)).Note (w i) (R i) (fun _ => U i)) := by
  obtain ⟨m,l,k,_⟩ := z.basics122 ha hq
  have g := models_push _ (fun _=>Stamp) _ _ s _ _ (models_push _ (fun _=>Type) _ _ z.cfg.L _ _ m l) hs
  have v : Rep j (z.cfg.atPrime p u) (fun i (_:FinEmb (a i).K (q i))=>U i) := by
    have rf := NF.rep_fin k hq
    have rb := rep_arr (NF.rep_Gal k) (NF.rep_mat k l l)
    apply dataF122
    · solve_by_elim (maxDepth:=18) only [models_push,models_empty,hq,rf,hu,l,k,rb]
    · rfl
  have hm := models_push _ (fun t=>let d:=t.1.1; Atlas.Msg d.1.1.1.1.2 d.1.1.1.2 t.1.2) _ _
    (z.cfg.atPrime p u) _ _ g v
  have e := models_assumeProof _ (fun t=>Finite t.1.1.2) _ _ z.cfg.finite.out _ (fun i=>(a i).finite) hm
  exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ e hr)
end

private abbrev timeHit122 {k : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}
    {A : Atlas k p n b} {I : Type} (c : A.Chip) (e : ℕ) (v : c.Vec I) :=
  (Atlas.Wind.pen (I := I) (Atlas.gust (fun t : A.Chip => e * t.beat))) c v

section
variable {z} {j : ShelfModel.Stage} {a : Sample → Production} {q : Sample → Nat.Primes}
    (ha : Rep j z.p a) (hq : Rep j p q)
    {s : Slot} {w : Sample → Stamp} {e : fixed ℕ} {n : Sample → ℕ}
    {c : z.cfg.Cell p} {C : ∀ i, (chosen122 (a i) (q i)).Chip}
    {r : z.cfg.Pen p} {R : ∀ i, (chosen122 (a i) (q i)).Rod (a i).L (a i).L}
include ha hq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 175000 in
theorem pay122 (hs : Rep j s w) (he : Rep j e n) (hc : Rep j c C)
    (hr : Rep j r R)
    (h : ((z.cfg.stroke e).pen.comp r).Sends (z.cfg.plain s) (z.cfg.plain s)) :
    ∀ᶠ i in NSA.base j, ∀ t ∈ ((chosen122 (a i) (q i)).berth (I := (a i).L) (w i) ⟨0,0⟩ (C i)),
      timeHit122 (C i) (n i) (R i (C i) t) ∈
        ((chosen122 (a i) (q i)).berth (I := (a i).L) (w i) ⟨0,0⟩ (C i)) := by
  have plain := (ghostPlain122 ha hq hs).2
  have ink := strokeRep122 ha hq he
  have tr : Tr j
      (∀ t : z.cfg.yarn c, Params.Land.Holds (z.cfg.plain s) t →
        Params.Land.Holds (z.cfg.plain s) ((z.cfg.stroke e).pen.hit (r.hit t)))
      (fun i => ∀ t ∈ ((chosen122 (a i) (q i)).berth (I := (a i).L) (w i) ⟨0,0⟩ (C i)),
        timeHit122 (C i) (n i) (R i (C i) t) ∈
          ((chosen122 (a i) (q i)).berth (I := (a i).L) (w i) ⟨0,0⟩ (C i))) := by
    refine tr_all _ _ _ _ (vecType122 ha hq hc) ?_
    intro t b v hv
    have aa := ha.reidx b
    have qq := hq.reidx b
    have cc := hc.reidx b
    have tt := hitRep122 aa qq cc (hr.reidx b) hv
    exact tr_arrow _ _ _ _ (holds122 aa qq cc (plain.reidx b) hv)
      (holds122 aa qq cc (plain.reidx b) (hitRep122 aa qq cc (ink.reidx b) tt))
  apply tr.mp
  intro t ht
  rw [← Params.Rod.comp_hit]
  exact h ht
set_option maxRecDepth 8192 in
set_option maxHeartbeats 175000 in
theorem result122 (hs : Rep j s w) (he : Rep j e n) (hc : Rep j c C)
    (hr : Rep j r R) {u v : z.cfg.yarn c} {U V : ∀ i, (C i).Vec (a i).L}
    (hu : Rep j u U) (hv : Rep j v V) :
    Tr j (Same ((z.cfg.stroke e).pen.pull (z.cfg.ghost s ⊔ z.cfg.sea)) (r.hit u) v)
      (fun i => timeHit122 (C i) (n i) (Atlas.vecSub (R i (C i) (U i)) (V i)) ∈
        Atlas.landSup ((chosen122 (a i) (q i)).ghost (w i))
          ((chosen122 (a i) (q i)).sea (a i).L) (C i)) := by
  rw [Same,Params.Rod.holds_pull]
  have land := landSup122 ha hq (ghostPlain122 ha hq hs).1 (seaRep122 ha hq)
  have diff := subRep122 ha hq hc (hitRep122 ha hq hc hr hu) hv
  exact holds122 ha hq hc land (hitRep122 ha hq hc (strokeRep122 ha hq he) diff)
end

theorem poolTail {z : Run} {j : ShelfModel.Stage} {a : Sample → Production}
    {R : z.feed.sig.Wire} {u : ∀ i, (a i).Shape} (hp : Rep j z.p a) (hr : Rep j R.val u) :
    Rep j (z.Pool R) (fun i => (a i).Ore (u i)) := by
  have hf : Rep j z.feed.f (fun i => (a i).frame) := mapH_rep hp (fun P => P.frame)
  apply typeTail
  · solve_by_elim (maxDepth := 15) only [models_push,models_empty,hf,hr]
  · rfl

theorem viaTail {z : Run} {j : ShelfModel.Stage} {a : Sample → Production}
    {R S : z.feed.sig.Wire} {u v : ∀ i, (a i).Shape} (hp : Rep j z.p a)
    (hr : Rep j R.val u) (hs : Rep j S.val v) :
    Rep j (z.feed.Map R S) (fun i => (u i).Hom (v i)) := by
  have hf : Rep j z.feed.f (fun i => (a i).frame) := mapH_rep hp (fun P => P.frame)
  apply typeTail
  · exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty hf) hr) hs
  · rfl

universe uT vT
theorem backTail {A : Type uT} (s : Hy A) (F : A → Type vT)
    {I : NSA.Obj.{vT}} (x : I) (e : I = mapH s F) :
    mapH (pairH s F x e) Sigma.fst = s :=
  (pairH_exists s F x e).choose_spec.1

theorem sndTail {A : Type uT} {s : Hy A} (F : A → Type vT) {I : NSA.Obj.{vT}} {x : I}
    (e : I = mapH s F) {j : ShelfModel.Stage} {a : Sample → Sigma F}
    (h : Rep j (pairH s F x e) a) : Rep j x (fun i => (a i).2) := by
  obtain ⟨_,k,c,hc,hx⟩ := (pairH_exists s F x e).choose_spec
  refine hx.trans ?_
  change GermKit.G.map (fun q : Sigma F => GermKit.D.mk _ q.2) (GermKit.g k c) =
    GermKit.G.map (fun q : Sigma F => GermKit.D.mk _ q.2) (GermKit.g j a)
  rw [← rep_hy.mp hc,← rep_hy.mp h]
  rfl

theorem comp120 {z : Run} {j : ShelfModel.Stage} {a : Sample → Production}
    {R S T : z.feed.sig.Wire} {u v w : ∀ i, (a i).Shape} {f : z.Via R S} {g : z.Via S T}
    {x : ∀ i, (u i).Hom (v i)} {y : ∀ i, (v i).Hom (w i)}
    (hp : Rep j z.p a) (hr : Rep j R.val u) (hs : Rep j S.val v) (ht : Rep j T.val w)
    (hf : Rep j f x) (hg : Rep j g y) :
    Rep j (g.comp f) (fun i => (y i).comp (x i)) := by
  have he : Rep j z.feed.f (fun i => (a i).frame) := mapH_rep hp (fun P => P.frame)
  apply dataF122
  · exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
        models_empty he) hr) hs) ht) hg) hf
  · rfl



end Run

end OAI.NumberTheory.EllipticRank.Casting
end
end

open OAI.NumberTheory.RankCircuits.NSA
open WdB121
namespace OAI.NumberTheory
open RankCircuits
-- OAI.NumberTheory.EllipticRank.Down.Test
namespace EllipticRank.Down
open NSA Growth Square Assembly
theorem arithmetic
  [PlaceAPI] [SQ.Soundness] [SQ.Tight] [SQ.PassagePlus] [SQ.Eng.Engine]
  (hp:PNT.Effective)(setup:Desk.Arranges)(activate:Activate)
  (coupons:∀ {z:Archive}(F:Cab z),F.Coupons):
  Arithmetic:=by
 apply OAI.NumberTheory.RankCircuits.HW.arithmetic_of_window hp EC.existence
 intro E
 obtain ⟨k,k1,start⟩:=setup
 obtain ⟨p,flare⟩:=activate
 have kl:1≤ std k:=std_le.mpr (show (1:ℝ)≤k by linarith only [k1])
 obtain ⟨a,rfl,ak,⟨air⟩⟩:=Filing.exists_air E AdFrame.calibrates hp (std k) ⟨kl,grow_std k⟩
 obtain ⟨d,⟨album⟩,hist⟩:=start a ak (p a)
 let z:Archive:= ⟨a,d⟩
 obtain ⟨t⟩:=flare z album air
 have:Keeps z:= ⟨Shield.wear hist⟩
 let F:Cab z:= ⟨t,air⟩
 have lit:F.Lit:= ⟨F.pas,F.lease,Ink.gauges F F.pas F.portEnd,coupons F⟩
 have b:=F.airBudget lit (Ink.choreo F F.pas F.portEnd) Ballet.performance
 exact b.tests
end EllipticRank.Down
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.EllipticRank.Casting renaming Ceiling→K5
open OAI.NumberTheory.RankCircuits.Square.Curve.Bundle renaming prod→B5
open Filter.Eventually renaming of_forall→W5
open OAI.NumberTheory.RankCircuits.NSA.Legal renaming app→J5,map→D5
open OAI.NumberTheory.RankCircuits.NSA renaming exists_rep_hy→I5,legal_auto→A5,std_inj→G5,std_lt→H5,std_le→N5,legal_fun→L5,plot_fun→P5,fixed→F5
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel renaming Stage → T5,Sample → S5
namespace WdB115
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
abbrev X5:=F5 ℝ
universe u v w
variable {A:Type u}{B:Type v}{C:Type w}
def m5 (s:Hy A)(f:A->B):Hy B:=
 Lift.map f s
lemma R5 {j:T5}{s:Hy A}{a:S5->A}
  (h:Rep j s a)(f:A->B):Rep j (m5 s f) (λ i=>f (a i)):=Lift.rep_map f h
lemma mc5 (s:Hy A)(f:A->B)(g:B->C):
  m5 (m5 s f) g=m5 s (λ i=>g (f i)):=by
 obtain⟨j,a,hs⟩:=I5 s
 exact payload_inj ((R5 (R5 hs f) g).trans (R5 hs (λ i=>g (f i))).symm)
lemma mi5 (s:Hy A):m5 s id=s:=by
 obtain⟨j,a,hs⟩:=I5 s
 exact payload_inj ((R5 hs id).trans hs.symm)
lemma mk5 (s:Hy A)(b:B):m5 s (λ _=>b)=std b:=by
 obtain⟨j,a,h⟩:=I5 s
 exact payload_inj ((R5 h (λ _=>b)).trans (rep_std j b).symm)
lemma ng5 {P:Prop}(h:P:=by first|assumption|positivity|grind):P:=h
lemma mg5 {P:Prop}(h:P:=by first|solve_by_elim [Scale.mod_zero,Scale.mod_one,Scale.Mod.add,Scale.Mod.mul,Scale.Mod.sub,Scale.Mod.neg,Scale.Tiny.mod]|grind):P:=h
lemma pg5 {P:Prop}(h:P:=by solve_by_elim [A5,J5,L5,D5,Plot.app]):P:=h
lemma d5 {α:Sort u}{a b:α}(h:a=b:=by first|rfl|simp only[mc5,mk5,mi5]):a=b:=h
lemma V5 (s:Hy A)(F:A->Type v){I:Obj.{v}}(x:I)
  (e:I=m5 s F):∃z:Hy (Sigma F),m5 z Sigma.fst=s ∧
   ∃(j:T5) (a:S5->Sigma F),
    Rep j z a∧Rep j x (λ i=>(a i).2):=by
 obtain⟨j,a,h0⟩:=I5 s
 have h1:Rep j I (λ i=>F (a i)):=e.symm ▸ R5 h0 F
 obtain⟨r,y,hy⟩:=h1.exists_rep x
 let p:S5->Sigma F:=λ i=>⟨a (r i),y i⟩
 exact ⟨germ r.stage p,payload_inj ((R5 (rep_germ r.stage p) Sigma.fst).trans (h0.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
def p5 (s:Hy A)(F:A->Type v){I:Obj.{v}}(x:I)
  (e:I=m5 s F):Hy (Sigma F):=
 (V5 s F x e).choose
lemma s5 (s:Hy A)(F:A->Type v){I:Obj.{v}}(x:I)
  (e:I=m5 s F)(g:A->C):
  m5 (p5 s F x e) (λ p=>g p.1)=m5 s g:=by
 rw[<-mc5 _ Sigma.fst g]
 exact congrArg (λ q=>m5 q g) (V5 s F x e).choose_spec.1
def r5 (s:Hy A)(F:A->Type v)(f:∀a,F a)
  {I:Obj.{v}}(e:I=m5 s F):I:=by
 have h:∃x:I,∃(j:T5) (a:S5->A),
   Rep j s a∧Rep j x (λ i=>f (a i)):=by
  obtain⟨j,a,h0⟩:=I5 s
  have h1:Rep j I (λ i=>F (a i)):=e.symm ▸ R5 h0 F
  obtain⟨x,hx⟩:=h1.exists_represented (λ i=>f (a i))
  exact ⟨x,j,a,h0,hx⟩
 exact h.choose
def z5 (x:Hy A)(y:Hy B):Hy (A × B):=
 Lift.map₂ Prod.mk x y
lemma mf5 (x:Hy A)(y:Hy B)(f:A->C):
  m5 (z5 x y) (λ p=>f p.1)=m5 x f:=by
 obtain⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold m5 z5 Lift.map Lift.map₂
 rw[Equiv.apply_symm_apply,<-h,<-k]
 rfl
lemma ce5 (s:Hy A)(P:A->Prop)
  (h:m5 s P=std True):∃z:Hy (Subtype P),m5 z Subtype.val=s:=by
 obtain⟨j,a,hs⟩:=I5 s
 have ht:Rep j (std True) (λ i=>P (a i)):=h ▸ R5 hs P
 have he:=GermKit.geq.mp ((rep_hy.mp ht).symm.trans (rep_hy.mp (rep_std j True)))
 obtain⟨r,_,hr⟩:=reindex_of_eventually (p:=λ i=>P (a i)) (he.mono λ _ e=>of_eq_true e)
 let b:S5->Subtype P:=λ i=>⟨a (r i),hr i⟩
 exact ⟨germ r.stage b,payload_inj ((R5 (rep_germ r.stage b) Subtype.val).trans (hs.reidx r).symm)⟩
def cutH (s:Hy A)(P:A->Prop)(h:m5 s P=std True):Hy (Subtype P):=
 (ce5 s P h).choose
lemma cu5 (s:Hy A)(P:A->Prop)(h:m5 s P=std True)(f:A->C):
  m5 (cutH s P h) (λ a=>f a.val)=m5 s f:=by
 rw[<-mc5 _ Subtype.val f]
 exact congrArg (λ q=>m5 q f) (ce5 s P h).choose_spec
def tyH (s:Hy A)(F:A->Type v):Obj.{v}:=m5 s F
open Filter ShelfModel
lemma rr5 {s:Hy A}(F:A->Type v)(f:∀a,F a)
  {I:Obj.{v}}(e:I=m5 s F){j:T5}
  {a:S5->A}(hs:Rep j s a):
  Rep j (r5 s F f e) (λ i=>f (a i)):=by
 have hi:Rep j I (λ i=>F (a i)):=e.symm ▸ R5 hs F
 obtain⟨x,hx⟩:=hi.exists_represented (λ i=>f (a i))
 have u:∃y:I,∃(k:T5) (p:S5->A),
   Rep k s p∧Rep k y (λ i=>f (p i)):=⟨x,j,a,hs,hx⟩
 have t:r5 s F f e=x:=by
  apply ibox_inj
  obtain⟨k,p,hp,hq⟩:=u.choose_spec
  let d:=λ v=>GermKit.D.mk (F v) (f v)
  exact ((rep_ibox hq.type hq).unique (R5 hp d)).trans
   ((R5 hs d).unique (rep_ibox hi hx))
 rw[t]
 exact hx
lemma b5 {s:Hy A}(F:A->Type v){I:Obj.{v}}{x:I}
  (e:I=m5 s F){j:T5}{a:S5->A}
  (hs:Rep j s a){b:∀i,F (a i)}(hx:Rep j x b):
  Rep j (p5 s F x e) (λ i=>(⟨a i,b i⟩:Sigma F)):=by
 let d:=λ p:Sigma F=>GermKit.D.mk (F p.1) p.2
 let z:=p5 s F x e
 let w:=germ j (λ i=>(⟨a i,b i⟩:Sigma F))
 have hw:Rep j w (λ i=>(⟨a i,b i⟩:Sigma F)):=rep_germ j _
 have u:=(V5 s F x e).choose_spec
 have fst:m5 z Sigma.fst=m5 w Sigma.fst:=
  u.1.trans (hs.unique (R5 hw Sigma.fst))
 have snd:m5 z d=m5 w d:=by
  obtain⟨k,p,hp,hq⟩:=u.2
  exact ((R5 hp d).unique (rep_ibox hq.type hq)).trans
   ((rep_ibox hx.type hx).unique (R5 hw d))
 suffices z=w by rw[show p5 s F x e=w from this]; exact hw
 obtain⟨k,p,q,hp,hq⟩:=pair_rep_hy z w
 apply (hp.eq_iff hq).mpr
 filter_upwards [((R5 hp Sigma.fst).eq_iff (R5 hq Sigma.fst)).mp fst,
  ((R5 hp d).eq_iff (R5 hq d)).mp snd] with i h g
 exact Sigma.ext h (GermKit.D.mk.inj g).2
open Transfer.Prog in
lemma app115 (s:Hy A)(F:A->Type v){I:Obj.{v}}(e:I=m5 s F)
  (G:Sigma F->Type w)(f:∀q,G q){K:Obj.{w}}(d:∀x:I,K=m5 (p5 s F x e) G):
  Legal (λ x:I=>r5 (p5 s F x e) G f (d x)):=by
 have a (x:I):m5 (p5 s F x e) some=push A F I (m5 s some) x:=by
  have p:=(V5 s F x e).choose_spec
  obtain⟨j,r,h,g⟩:=p.2
  have b:=R5 h Sigma.fst
  rw[p.1] at b
  exact (R5 h some).unique (rep_hy.mpr (models_push A F I (m5 s some) x _ _
   (rep_hy.mp (R5 b some)) g))
 refine λ _=>P5 λ J _ x h=>?_
 have v:Plot (λ i=>m5 (p5 s F (x i) e) some):=by
  simp only[a]
  exact plot_push A F (A5 _ J) h
 let b:Option (Sigma F)->GermKit.D.{w}:=λ o=>o.elim ⟨PUnit,PUnit.unit⟩ (λ p=>⟨_,f p⟩)
 change IsInternal (λ i=>ibox (r5 (p5 s F (x i) e) G f (d (x i))))
 convert (Lift.plot_map b v).internal using 1
 funext i
 obtain⟨j,r,m⟩:=I5 (p5 s F (x i) e)
 have q:=rr5 G f (d (x i)) m
 exact (rep_ibox q.type q).unique (Lift.rep_map b (R5 m some))
lemma cr5 {s:Hy A}(P:A->Prop)(h:m5 s P=std True)
  {j:Stage}{a:Sample->A}(ha:Rep j s a)(g:∀i,P (a i)):
  Rep j (cutH s P h) (λ i=>(⟨a i,g i⟩:Subtype P)):=by
 let w:=germ j (λ i=>(⟨a i,g i⟩:Subtype P))
 have hw:Rep j w (λ i=>(⟨a i,g i⟩:Subtype P)):=rep_germ j _
 have e:m5 (cutH s P h) Subtype.val=m5 w Subtype.val:=
  (ce5 s P h).choose_spec.trans (ha.unique (R5 hw Subtype.val))
 suffices cutH s P h=w by rw[this]; exact hw
 obtain⟨l,u,v,hu,hv⟩:=pair_rep_hy (cutH s P h) w
 apply (hu.eq_iff hv).mpr
 exact (((R5 hu Subtype.val).eq_iff (R5 hv Subtype.val)).mp e).mono
  λ _ k=>Subtype.ext k
lemma sp5 (s:Hy A)(F:A->Type v){I J:Obj.{v}}
  (hi:I=m5 s F)(hj:J=m5 s (λ p=>F p ⊕ F p))(x:J):
  (∃y:I,x=r5 (p5 s F y hi) (λ p=>F p.1 ⊕ F p.1)
   (λ p=>.inl p.2) (hj.trans (s5 s F y hi (λ q=>F q ⊕ F q)).symm)) ∨
  (∃y:I,x=r5 (p5 s F y hi) (λ p=>F p.1 ⊕ F p.1)
   (λ p=>.inr p.2) (hj.trans (s5 s F y hi (λ q=>F q ⊕ F q)).symm)):=by
 obtain⟨j,a,h⟩:=I5 s
 have hI:Rep j I (λ i=>F (a i)):=hi.symm ▸ R5 h F
 have hJ:Rep j J (λ i=>F (a i) ⊕ F (a i)):=
  hj.symm ▸ R5 h (λ p=>F p ⊕ F p)
 obtain⟨r,b,hb⟩:=hJ.exists_rep x
 let v:∀i:Sample,F (a (r i)):=λ i=>Sum.elim id id (b i)
 obtain⟨y,hy⟩:=(hI.reidx r).exists_represented v
 have hp:=b5 F hi (h.reidx r) hy
 have e:J=m5 (p5 s F y hi) (λ p=>F p.1 ⊕ F p.1):=
  hj.trans (s5 s F y hi (λ p=>F p ⊕ F p)).symm
 have hor:∀ᶠ i in base r.stage,b i=Sum.inl (v i)∨b i=Sum.inr (v i):=
  W5 λ i=>by
   dsimp only [v]
   cases b i
   ·exact Or.inl rfl
   ·exact Or.inr rfl
 rcases Ultrafilter.eventually_or.mp hor with l | r'
 ·left
  exact ⟨y,(hb.eq_iff (rr5 (λ p:Sigma F=>F p.1 ⊕ F p.1)
   (λ p=>.inl p.2) e hp)).mpr l⟩
 ·right
  exact ⟨y,(hb.eq_iff (rr5 (λ p:Sigma F=>F p.1 ⊕ F p.1)
   (λ p=>.inr p.2) e hp)).mpr r'⟩
lemma sc5 (s:Hy A)(F:A->Type v){I J:Obj.{v}}
  (hi:I=m5 s F)(hj:J=m5 s (λ p=>F p ⊕ F p))
  (fin:HFinite I):HFinite J∧hcard J=hcard I+hcard I:=by
 obtain⟨j,a,h⟩:=I5 s
 have hI:Rep j I (λ i=>F (a i)):=hi.symm ▸ R5 h F
 have hJ:Rep j J (λ i=>F (a i) ⊕ F (a i)):=
  hj.symm ▸ R5 h (λ p=>F p ⊕ F p)
 have t:=(rep_finite hI).mp fin.out
 constructor
 ·refine ⟨(rep_finite hJ).mpr (t.mono ?_)⟩
  intro i hfin
  letI:Finite (F (a i)):=hfin
  infer_instance
 ·apply ((rep_hcard hJ).eq_iff (pa (rep_hcard hI) (rep_hcard hI))).mpr
  refine t.mono ?_
  intro i hfin
  letI:Finite (F (a i)):=hfin
  exact Nat.card_sum
end
end WdB115
open WdB115
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→M5,AlmostEq→E5,AlmostLE→U5
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA Growth ScaleSeq
open Growth.Grow renaming of_abs_le-> g5,trans_much-> h5,change-> j5,base_of_le-> k5,refl-> l5,trans-> n5
open Growth.Much renaming abs_lt-> o5
open NSA.Transfer.Prog renaming models_push-> q5,rep_readType-> t5,plot_push-> u5,models_empty-> v5
namespace RankCircuits
section
open Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
open Square.Curve Bundle
open scoped Square.CastFees
namespace Ink
variable [PlaceAPI]{z:Archive}{s:Slot}
lemma im5 {G U:Scale}{x:Hy ℝ}(u:U<G)(h:x≠0)(m1:U.Mod x⁻¹)(m0:G.Mod x):
 Grow (G.res U.v) (G.res x)⁻¹ 1∧G.res x≠0:=by
 have b:Grow (G.res U.v).val U.v 1:=by
   have d:=Scale.res_approx (Scale.le_def.mp u.le)
   have l:=o5 d
   have k:Grow (G.res U.v).val (U.v-(G.res U.v).val) 1:=g5 l.le
   simpa using Grow.add k (k5 le_rfl)
 have e:G.res x⁻¹*G.res x=1:=by rw[<-Scale.res_mul (m1.mono u.le) m0,inv_mul_cancel₀ h,Scale.res_one]
 refine ⟨?_,right_ne_zero_of_mul_eq_one e⟩
 rw[<-eq_inv_of_mul_eq_one_left e,RTrop.grow,Scale.R.val_one]
 have k:=o5 (AlmostEq.symm (Scale.res_approx (m1.mono u.le)))
 have c:U.Mod ((G.res x⁻¹).val-x⁻¹):=g5 k.le
 apply j5 _ b
 simpa[Scale.Mod] using c.add m1
lemma lg5 {g h:Scale}(r:s.Good g)(e:g<=h):s.Good h:=
 ⟨⟨r.1.1.mono e,r.1.2.1.mono e,r.1.2.2.mono e⟩,r.2.1.mono e,r.2.2.mono e⟩
lemma tlow5 (z:Archive){r:Hy ℝ}(l:M5 2 s.self s.mu)(c:M5 2 r s.a):
  M5 2 (z.fixture.toll s r) 1:=by
 have i:Grow 2 (z.fixture.tax s) s.self:=by simpa only[SQ.Fixture.tax,one_mul] using z.fixture.K_bounds.2.mul (l5 s.self)
 have j:Grow 2 (39*z.fixture.tax s) (z.fixture.tax s):=by simpa only[nsmul_eq_mul,Nat.cast_ofNat] using (Grow.nsmul (g:=2) (z.fixture.tax s) 39)
 have a:M5 2 (r*s.nu) s.mu:=by
  intro h
  apply c
  have k:0<s.nu:=s.nu_pos
  have v:s.a*s.nu<= s.mu:=by rw[mul_comm];exact (le_div_iff₀ s.a_pos).mp s.nu_bounds.2
  have b:Grow 2 (s.a*s.nu) s.mu:=g5 (by rwa[abs_of_pos (mul_pos s.a_pos k),abs_of_pos s.mu_pos])
  simpa only[mul_inv_cancel_right₀ k.ne'] using (b.trans h).mul (l5 s.nu⁻¹)
 have t:Grow 2 (32*r*s.nu) (r*s.nu):=by simpa only[nsmul_eq_mul,Nat.cast_ofNat,mul_assoc] using (Grow.nsmul (g:=2) (r*s.nu) 32)
 intro h
 apply ((j.trans i).trans_much l).add (t.trans_much a)
 simpa only[SQ.Fixture.toll,SQ.Fixture.debit,div_mul_cancel₀ _ s.mu_pos.ne',one_mul] using h.mul (l5 s.mu)
lemma gd5 (z:Archive)(r:Ready s):s.Good z.torque.f∧s.Good z.main.u:=
 ⟨lg5 r.1 (QS_strictMono.monotone (by decide:200000<=500001)),lg5 r.1 (QS_strictMono.monotone (by decide:200000<=200000000))⟩
lemma dh5 {G:Scale}{x y g:G.R}{a b:Hy ℝ}
 (l:M5 2 b 1)(t:U5 a |y.val| b)(w:E5 g x y):M5 2 x 1:=by
 have p:M5 2 (max (|y.val|-b) 0) 1:=λ h=>t h.weaken
 have m:M5 2 y.val 1:=by
  apply h5 _ (Growth.Much.add p l)
  exact g5 (le_trans (sub_le_iff_le_add.mp (le_max_left _ _)) (le_abs_self _))
 have r:M5 2 y 1:=by
  intro h
  rw[RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat] at h
  exact m h
 have v:M5 2 (x-y) 1:=λ h=>w h.weaken
 have k:=Growth.Much.add v r
 rwa[sub_add_cancel] at k
lemma dlow5 {G:Scale}{x y g b:G.R}
 (m:Grow g 1 b)(h:E5 g x (2*y))(l:M5 2 (max (-y) 0) b):
 M5 2 (max (-x) 0) b:=by
 have e:M5 2 |x-2*y| b:=λ k=>h ((m.trans k.weaken).trans (g5 (abs_abs _).le))
 refine h5 (g5 ?_) (Growth.Much.add e (Growth.Much.add l l))
 rw[abs_of_nonneg (le_max_right _ _)]
 apply le_trans _ (le_abs_self _)
 exact max_le (by linarith only [neg_le_abs (x-2*y),le_max_left (-y) 0])
   (add_nonneg (abs_nonneg _) (add_nonneg (le_max_right _ _) (le_max_right _ _)))
set_option maxHeartbeats 750000 in
lemma fGrow5 (z:Archive)(r:s.Good z.main.u):
 Grow (z.main.G.res z.main.u.v) 1 (flood z s):=by
 have u:z.main.u<z.main.G:=z.main.ur.trans z.main.rG
 have m1:z.main.u.Mod s.mu⁻¹:=by rw[Slot.mu,mul_inv_rev];exact r.2.2.mul r.2.1
 have m0:z.main.G.Mod s.mu:=r.1.2.2.mono u.le |>.mul (z.main.G.mod_one.of_between s.ell_pos.le s.ell_lt.le)
 let G:=z.main.G
 let U:=z.main.u
 obtain⟨m2,ne⟩:=im5 (G:=G) (U:=U) u s.mu_pos.ne' m1 m0
 have i:Grow (G.res U.v) 1 (G.res s.mu):=by
  simpa only[inv_mul_cancel₀ ne,one_mul] using m2.mul (l5 (G.res s.mu))
 have l:=logQ_large 10000003
 have h:=o5 l.2.1
 rw[abs_one,abs_of_pos l.1] at h
 have a:=trop_hsqrt packetLog
 have b:=a.2.trans (max_eq_left l.1.le)
 have hn:1<=hsqrt packetLog:=by nlinarith only [a.1,b,(show 1<packetLog from h)]
 have hl:hsqrt packetLog<=packetLog:=by nlinarith only [hn,b]
 have w:G.Mod (hsqrt packetLog):=by
  have j:QS 0<=U:=QS_strictMono.monotone (Nat.zero_le 200000000)
  have v:=o5 (h5 (k5 le_rfl) l.2.2)
  have k:Grow (QS 0).v (hsqrt packetLog) (Q 0):=g5 (by rw[abs_of_nonneg a.1];exact hl.trans ((le_abs_self _).trans v.le))
  exact Scale.Mod.mono (k.trans (QS_cmp 0).2) (j.trans u.le)
 have lo:G.res s.mu<=flood z s:=(Scale.res_le_iff m0 (m0.mul w)).mpr
   (AlmostLE.of_le (le_mul_of_one_le_right s.mu_pos.le hn))
 have p:0<=G.res s.mu:=by simpa only[Scale.res_zero] using (Scale.res_le_iff G.mod_zero m0).mpr (AlmostLE.of_le s.mu_pos.le)
 exact i.trans (g5 (by rw[abs_of_nonneg p,abs_of_nonneg (p.trans lo)];exact lo))
end Ink
end
end RankCircuits
end OAI.NumberTheory
end
end
