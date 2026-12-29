import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D019
import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
namespace OAI.NumberTheory.RankCircuits.NSA
open Pin21
private abbrev ix31 (I:Obj) [HIdx I]:=ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)
universe vv31
private lemma vec31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ→Type vv31}
   {A B E:Type} {op:A→B→E} {x:Arr S (fixed A)} {y:Arr S (fixed B)}
   {f:∀ t,s t→A} {g:∀ t,s t→B}
   (hs:Val D S s) (hx:Val D x (a:=fun t=>s t→A) f) (hy:Val D y (a:=fun t=>s t→B) g):
   Val D (arrLift op x y) (a:=fun t=>s t→E) (fun t i=>op (f t i) (g t i)):=
 ⟨fun h=>rep_arrLift (hs.get h) op (hx.get h) (hy.get h)⟩
private lemma fill31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ→Type vv31}
 {x:Hy ℝ} {f:Γ→ℝ} (hs:Val D S s) (hx:Val D x (a:=fun _=>ℝ) f):
 Val D (iconst S x) (a:=fun t=>s t→ℝ) (fun t _=>f t):=
 ⟨fun h=>rep_iconst (hs.get h) (rep_std _ ℝ) (hx.get h)⟩
private abbrev av31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  first|apply eqV|apply propV
  repeat' first
   | apply here | apply hereD | apply here1 | apply here1D | apply here2
   | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
   | apply constV | apply emptyV | apply pushV | apply dataD | apply typeV | apply vec31 | apply fill31 | apply mapV | apply mapV₂ | rfl):=d
end OAI.NumberTheory.RankCircuits.NSA
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC MatTrop
open Matrix hiding mul_inv_rev
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev rk25:=ad start rack
abbrev Pole:=(NSA.Arr Tile (((NSA.Arr Col ((fixed ℤ))))))
abbrev Glow:=(NSA.Arr Col ((fixed ℝ)))
def shine (z:Pole) (b:Tile):Glow:=
 hmvec (htrans (hm (plumb b)⁻¹)) (hzv (z b))
lemma raw_shine (z:Pole) (b:Tile):
  hmvec (htrans (hm (plumb b))) (shine z b)=hzv (z b):=by
 unfold shine
 have e:htrans (hm (1:HGL Col ℝ))=hm (1:HGL Col ℝ)⁻¹:=turn_one
 rw[←hmvec_mul,←htrans_mul_sq,←hm_mul,inv_mul_cancel,e,inv_one,hm_one,hmvec_one]
scoped instance:Add (Pole.El):=⟨fun x y=>(ipack (fun b=>ipack (fun i=>x b i+y b i)))⟩
scoped instance:Zero (Pole.El):=⟨(iconst Tile (iconst Col 0))⟩
scoped instance:SMul (fixed ℤ) (Pole.El):=⟨fun k x=>(ipack (fun b=>ipack (fun i=>k*x b i)))⟩
private abbrev mc31 (A:HMatrix Col Col ℝ):=ad (ix31 Col) A (HMatrix.matImage ℝ here2 here2)
private lemma va31 (A:HMatrix Col Col ℝ) (v w:Glow):hmvec A (v+w)=hmvec A v+hmvec A w:=by
 refine (av31 (ad (ad (mc31 A) v (HMatrix.vecImage ℝ (prev here2))) w (HMatrix.vecImage ℝ (prev (prev here2)))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,A⟩,v⟩,w⟩;letI:Fintype I:=fi;exact mulVec_add ..
private lemma vs31 (A:HMatrix Col Col ℝ) (r:fixed ℝ) (v:Glow):hmvec A (r•v)=r•hmvec A v:=by
 refine (av31 (ad (ad (mc31 A) r) v (HMatrix.vecImage ℝ (prev (prev here2)))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,A⟩,r⟩,v⟩;letI:Fintype I:=fi;change Matrix I I ℝ at A;change ℝ at r;change I→ℝ at v;exact mulVec_smul A r v
private lemma pack31 {f:Tile→ Col→fixed ℤ} (h:Legal f) (b:Tile) (i:Col):
  ipack (fun t=>ipack (f t)) b i=f b i:=by
 have u:Legal (fun t=>ipack (f t)):=legal_fun fun I t g=>plot_ipack (legal_auto _ I) (legal_auto _ I) (h.map g)
 rw [ipack_apply u,ipack_apply (h.app (legal_auto b))]
private lemma ev31 (z:Pole):Legal (fun b i=>z b i):=by
 refine legal_fun fun I b e=>plot_fun fun J r i h=>?_
 exact ((((legal_ieval J).app (legal_auto Col J)).app (legal_auto (fixed ℤ) J)).app (((legal_ieval_const z).map e).reindex r)).app h
private abbrev zp31 (z:Pole):=ad rk25 z
lemma shine_add (z z':Pole) (b:Tile):
  shine (z+z') b=shine z b+shine z' b:=by
 have e:(z+z') b=z b+z' b:=by
  apply arr_ext;intro i;rw [Arr.add_apply]
  refine pack31 (f:=fun b i=>z b i+z' b i) ?_ b i
  refine legal_fun fun _ _ e=>plot_fun fun _ r _ h=>?_
  exact Lift.plot_map₂ (·+·) (((ev31 z).map (e.reindex r)).app h) (((ev31 z').map (e.reindex r)).app h)
 rw [shine,e,hzv_add,va31,shine,shine]
lemma shine_zero (b:Tile):shine 0 b=0:=by
 have e:(0:Pole) b=0:=iconst_apply ..
 rw [shine,e,hzv_zero]
 simpa using (va31 (htrans (hm (plumb b)⁻¹)) 0 0).symm
def beam (t:(fixed ℝ)) (z:Pole) (b:Tile):Glow:=
 (colK t)⁻¹•shine z b
lemma shine_eq (t:(fixed ℝ)) (z:Pole) (b:Tile):
  shine z b=colK t•beam t z b:=by
 unfold beam
 rw [smul_smul,mul_inv_cancel₀ (colK_spec t).1.ne',one_smul]
lemma shine_smul (l:(fixed ℤ)) (z:Pole) (b:Tile):
  shine (l•z) b=(l:(fixed ℝ))•shine z b:=by
 unfold shine
 have e:(l•z) b=l•z b:=by
  apply arr_ext;intro i;rw [Arr.smul_apply]
  refine pack31 (f:=fun b i=>l*z b i) ?_ b i
  refine legal_fun fun _ _ e=>plot_fun fun J r _ h=>?_
  exact Lift.plot_map₂ (·*·) (legal_auto l J) (((ev31 z).map (e.reindex r)).app h)
 rw [e,hzv_smul,vs31]
lemma beam_add (t:(fixed ℝ)) (z z':Pole) (b:Tile):
  beam t (z+z') b=beam t z b+beam t z' b:=by
 unfold beam;rw [shine_add];rw [smul_add]
lemma beam_zero (t:(fixed ℝ)) (b:Tile):beam t 0 b=0:=by
 unfold beam;rw [shine_zero];rw [smul_zero]
lemma beam_smul (t:(fixed ℝ)) (l:(fixed ℤ)) (z:Pole) (b:Tile):
  beam t (l•z) b=(l:(fixed ℝ))•beam t z b:=by
 unfold beam;rw [shine_smul];rw [smul_comm]
lemma beam_shift (t u:(fixed ℝ)) (z:Pole) (b:Tile):
  beam t z b=hexp ((t-u)/2)•beam u z b:=by
 unfold beam
 have e:colK u=colK t*hexp ((t-u)/2):=by
  simpa only [add_sub_cancel_left,add_sub_cancel,neg_sub] using colK_add t (u-t)
 rw [e,smul_smul,mul_inv_rev,←mul_assoc,mul_inv_cancel₀,one_mul]
 exact (ask (ad start ((t-u)/2)) _).use fun _=>Real.exp_ne_zero _
def pullPole (s:Move) (z:Pole):Pole:=
 (ipack (fun b=>hmvec (htrans (hm (moveMat s b))) (z (moveTile s b))))
lemma pullPole_apply (s:Move) (z:Pole) (b:Tile):
  pullPole s z b=hmvec (htrans (hm (moveMat s b))) (z (moveTile s b)):=by
 exact (ask (ad (ad (zp31 z) s) b) _).use fun _=>rfl
lemma shine_pull (s:Move) (z:Pole) (b:Tile):
  shine (pullPole s z) b=
  hmvec (htrans (hm (physical s b))) (shine z (moveTile s b)):=by
 have tr: ∀a:HMatrix Col Col ℤ,hzm (htrans a)=htrans (hzm a):=by
  intro a;apply HMatrix.ext;simp
 rw [shine,pullPole_apply,hzv_hmvec,tr,←hm_hzg,←raw_shine z]
 rw [physical,hm_mul,hm_mul]
 rw [htrans_mul_sq,htrans_mul_sq,hmvec_mul,hmvec_mul]
lemma beam_pull (t:(fixed ℝ)) (s:Move) (z:Pole) (b:Tile):
  beam t (pullPole s z) b=
  hmvec (htrans (hm (physical s b))) (beam t z (moveTile s b)):=by
 unfold beam;rw [shine_pull]
 rw [vs31]
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC MatTrop
open Matrix hiding mul_inv_rev
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {Γ:Type*} {C:Context Γ} {S:Obj} [HIdx S] {s:Γ→Type}
private lemma fi25 (h:Val C S s) (f:∀ t,Fintype (s t)):
  Val C (idxFin (I:=S)) (a:=fun t=>Fintype (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_FintObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxFin (I:=S):=congrArg (@HIdx.idxFin S) (Subsingleton.elim (α:=HIdx S) ⟨x,idxDec⟩ inferInstance)
 exact e ▸ hx
private lemma de25 (h:Val C S s) (f:∀ t,DecidableEq (s t)):
  Val C (idxDec (I:=S)) (a:=fun t=>DecidableEq (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_DecEqObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxDec (I:=S):=congrArg (@HIdx.idxDec S) (Subsingleton.elim (α:=HIdx S) ⟨idxFin,x⟩ inferInstance)
 exact e ▸ hx
end
private lemma bi25:Val rk25 Bit (fun t=>t.2.Bit):=(im rk25 Bit).val
private lemma bf25:Val rk25 (idxFin (I:=Bit)) (a:=fun t=>Fintype t.2.Bit) (fun _=>inferInstance):=fi25 bi25 _
private lemma bd25:Val rk25 (idxDec (I:=Bit)) (a:=fun t=>DecidableEq t.2.Bit) (fun _=>inferInstance):=de25 bi25 _
private lemma mi25:Val rk25 Marker (fun t=>t.2.Marker):=(im rk25 Marker).val
private lemma mf25:Val rk25 (idxFin (I:=Marker)) (a:=fun t=>Fintype t.2.Marker) (fun _=>inferInstance):=fi25 mi25 _
private lemma md25:Val rk25 (idxDec (I:=Marker)) (a:=fun t=>DecidableEq t.2.Marker) (fun _=>inferInstance):=de25 mi25 _
private lemma ci25:Val rk25 Col (fun t=>t.2.Col):=(im rk25 Col).val
private lemma cf25:Val rk25 (idxFin (I:=Col)) (a:=fun t=>Fintype t.2.Col) (fun _=>inferInstance):=fi25 ci25 _
private lemma cd25:Val rk25 (idxDec (I:=Col)) (a:=fun t=>DecidableEq t.2.Col) (fun _=>inferInstance):=de25 ci25 _
private lemma mv31:Val rk25 Move (fun t=>t.2.Move):=(im rk25 Move).val
private lemma tl31:Val rk25 Tile (fun t=>t.2.Tile):=(im rk25 Tile).val
private abbrev ask31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  apply eqV
  repeat' first
   | apply pushV | apply emptyV
   | apply here | apply here1 | apply here2
   | (solve | repeat' first | apply hereD | exact here | exact tl31 | exact mv31 | exact bi25 | exact bf25 | exact bd25 | exact mi25 | exact mf25 | exact md25 | exact ci25 | exact cf25 | exact cd25 | apply backV | rfl)
   | apply constV | apply dataD | apply typeV | rfl):=d
private lemma fr31:Val rk25 (Arr Tile (HGL Marker ℝ)) (fun t=>t.2.Tile→GL t.2.Marker ℝ):=
 ⟨fun h=>rep_arr (tl31.get h) ((glImage24 ℝ mi25 mf25 md25).val.get h)⟩
private lemma card31:gS.Mod (hcard Col):=
 Bnd.down (Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2) card_col.1 card_col.2.le
def snap (t:(fixed ℝ)) (v:Glow):Pole:=
 (ipack (fun b=>ipack (fun i=>hfloor (hmvec (htrans (hm (plumb b))) (colK t•v) i))))
private lemma lp31:Legal plumb:=by
 have f:Val rk25 (Arr Tile (HGL Col ℝ)) (fun t=>t.2.Tile→GL t.2.Col ℝ):=
  ⟨fun h=>rep_arr (tl31.get h) ((glImage24 ℝ ci25 cf25 cd25).val.get h)⟩
 let c:=ad (ad rk25 bitPlumb (glImage24 ℝ bi25 bf25 bd25)) frame ⟨_,prev fr31⟩
 let q:Arr Tile (HGL Col ℝ):=Image.pick (C:=c) ⟨_,prev (prev f)⟩ (fun u i=>panels (u.2 i) 0 u.1.2)
 have h:plumb=ieval q:=by
  funext b
  exact (ask31 (ad c b ⟨_,prev (prev tl31)⟩) _).use fun _=>rfl
 rw[h];exact legal_ieval_const _
set_option maxHeartbeats 650000 in
lemma snap_error (t:(fixed ℝ)) (v:Glow) (b:Tile):
  Growth.Grow (gS.v) (hvnorm (beam t (snap t v) b-v)) ((colK t)⁻¹):=by
 let u:=hmvec (htrans (hm (plumb b))) (colK t•v)
 let r:=hzv (snap t v b)-u
 have r1 (i:Col):|r i| ≤1:=by
  have a:Legal (fun b:Tile=>hmvec (htrans (hm (plumb b))) (colK t•v)):=by
   refine legal_fun fun I b e=>?_
   dsimp only [hmvec,htrans,hm,Image.pick,Pin21.im,Pin21.ad,extend]
   apply plot_read
   refine plot_push _ _ ?_ (legal_auto _ I)
   refine plot_push _ _ (legal_all _).plot ?_
   apply plot_read
   refine plot_push _ _ (legal_all _).plot ?_
   apply plot_read
   exact plot_push _ _ (legal_all _).plot (lp31.map e)
  have q:Legal (fun b i=>hfloor (hmvec (htrans (hm (plumb b))) (colK t•v) i)):=by
   refine legal_fun fun _ _ e=>plot_fun fun J d _ h=>?_
   apply plot_read
   refine plot_push _ _ (legal_all _).plot ?_
   exact ((((legal_ieval J).app (legal_auto Col J)).app (legal_auto (fixed ℝ) J)).app (a.map (e.reindex d))).app h
  unfold r snap u
  rw[Arr.sub_apply,hzv_apply,pack31 q]
  generalize hmvec (htrans (hm (plumb b))) (colK t•v) i=x
  refine (ask (ad start x) _).use ?_
  rintro ⟨_,x⟩
  change |(⌊x⌋:ℤ)-x|≤(1:ℝ)
  exact abs_le.mpr (by constructor<;>linarith [Int.floor_le x,Int.lt_floor_add_one x])
 have mag:gS.Mod (hvnorm r):=card31.root24.smaller24 (hvnorm_nonneg _) (by simpa using hvnorm_bound r zero_le_one r1)
 have eq:beam t (snap t v) b-v=
   (colK t)⁻¹•hmvec (htrans (hm (plumb b)⁻¹)) r:=by
  unfold r u beam shine
  have e:htrans (hm (1:HGL Col ℝ))=hm (1:HGL Col ℝ)⁻¹:=turn_one
  have f (A:HMatrix Col Col ℝ) (x y:Glow):hmvec A (x-y)=hmvec A x-hmvec A y:=
   eq_sub_iff_add_eq.mpr (by rw [←va31,sub_add_cancel])
  rw [f,←hmvec_mul,←htrans_mul_sq,←hm_mul,mul_inv_cancel,e,inv_one,hm_one,
   hmvec_one,smul_sub,smul_smul,inv_mul_cancel₀ (colK_spec t).1.ne',one_smul]
 rw [eq,hvnorm_smul,abs_of_pos (inv_pos.mpr (colK_spec t).1)]
 simpa only[mul_one] using Grow.mul (Grow.refl (g:=(gS.v)) (colK t)⁻¹)
  (((plumb_inv_mod b).mul mag).smaller24 (hvnorm_nonneg _) (by simpa using hvnorm_hmvec (htrans (hm (plumb b)⁻¹)) r))
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC MatTrop
open Matrix hiding mul_inv_rev
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
structure Tracks (t:(fixed ℝ)) (z:Pole) (v:Glow):Prop where
 dir:gS.Mod (hvnorm v)
 beamMod: ∀b,gS.Mod (hvnorm (beam t z b))
 most:MostTiles fun b=>gS.Tiny (hvnorm (Freeze.beam t z b-v))
section
variable {t:(fixed ℝ)} {z z':Pole} {v v':Glow}
private lemma am31 (h:gS.Mod (hvnorm v)) (k:gS.Mod (hvnorm v')):gS.Mod (hvnorm (v+v')):=
 (h.add k).smaller24 (hvnorm_nonneg _) (hvnorm_add ..)
private lemma at31 (h:gS.Tiny (hvnorm v)) (k:gS.Tiny (hvnorm v')):gS.Tiny (hvnorm (v+v')):=
 (h.add k).smaller24 (hvnorm_nonneg _) (hvnorm_add ..)
lemma Tracks.all (hv:gS.Mod (hvnorm v))
   (h:∀ b,gS.Tiny (hvnorm (beam t z b-v))):Tracks t z v:=
 ⟨hv,fun b=>by simpa using am31 (h b).mod hv,MostTiles.all h⟩
lemma Tracks.zero:Tracks t 0 0:=
 .all (by rw[hvnorm_zero];exact gS.mod_zero) (fun b=>by rw[beam_zero,sub_self,hvnorm_zero];exact gS.tiny_zero)
lemma Tracks.add (h:Tracks t z v) (k:Tracks t z' v'):
  Tracks t (z+z') (v+v') where
 dir:=am31 h.dir k.dir
 beamMod b:=by rw[beam_add];exact am31 (h.beamMod b) (k.beamMod b)
 most:=(h.most.and k.most).mono fun b hb=>by rw[beam_add,add_sub_add_comm];exact at31 hb.1 hb.2
lemma Tracks.smul (h:Tracks t z v) (l:fixed ℤ) (hl:gS.Mod (l:fixed ℝ)):
  Tracks t (l•z) ((l:fixed ℝ)•v) where
 dir:=by rw[hvnorm_smul];exact hl.abs.mul h.dir
 beamMod b:=by rw[beam_smul,hvnorm_smul];exact hl.abs.mul (h.beamMod b)
 most:=h.most.mono fun b hb=>by
  rw[beam_smul,←smul_sub,hvnorm_smul,mul_comm]
  exact hb.mul_mod hl.abs
def swing (g:HGL Col ℝ) (v:Glow):Glow:=
 hmvec (htrans (hm g)) v
lemma swing_sub (g g':HGL Col ℝ) (v v':Glow):
  swing g v-swing g' v'= swing g (v-v')+hmvec (htrans (hm g-hm g')) v':=by
 unfold swing
 refine (av31 (ad (ad (ad (ad (ix31 Col) g (glImage24 ℝ here2 here1 here)) g'
  (glImage24 ℝ (prev here2) here2 here1)) v (HMatrix.vecImage ℝ (prev (prev here2)))) v'
  (HMatrix.vecImage ℝ (prev (prev (prev here2))))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,g⟩,g'⟩,v⟩,v'⟩
 letI:Fintype I:=f
 letI:DecidableEq I:=d
 change GL I ℝ at g g'
 change I→ℝ at v v'
 change g.valᵀ*ᵥ v-g'.valᵀ*ᵥ v'=g.valᵀ*ᵥ (v-v')+(g.val-g'.val)ᵀ*ᵥ v'
 rw [mulVec_sub,transpose_sub,sub_mulVec]
 abel
private lemma mvb31 {g:HGL Col ℝ} (h:Mild gS g) (a:gS.Mod (hvnorm v)):
  gS.Mod (hvnorm (swing g v)):=
 (h.1.mul a).smaller24 (hvnorm_nonneg _) (by simpa [swing] using hvnorm_hmvec (htrans (hm g)) v)
lemma Tracks.pull {s:Move} {g:HGL Col ℝ} (h:Tracks t z v)
  (r:Realizes s g):Tracks t (pullPole s z) (swing g v) where
 dir:=mvb31 r.mild h.dir
 beamMod b:=by rw [beam_pull];exact mvb31 (r.tiles b) (h.beamMod _)
 most:=((h.most.pull (moveTile s)).and r.near).mono fun b hb=>by
  rw [beam_pull,←swing,swing_sub]
  apply at31
  · refine Scale.Tiny.smaller24 ?_ (hvnorm_nonneg _) (hvnorm_hmvec ..)
    rw [hfrob_htrans,mul_comm]
    exact hb.1.mul_mod (r.tiles b).1
  refine Scale.Tiny.smaller24 ?_ (hvnorm_nonneg _) (hvnorm_hmvec ..)
  rw[hfrob_htrans]
  exact Scale.Tiny.mul_mod hb.2 h.dir
end
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zbase:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense.Runner
open NSA.Dense Growth NSA.Pin35
abbrev Stack:=ℕ→Sheet
def layer (F:Hy Stack) (i:(fixed ℕ)):Hy Sheet:=(Lift.map₂ (fun w0 w1=>w0 w1) F i)
def opp (n i:(fixed ℕ)):(fixed ℕ):=n-1-i
lemma opp_mod {n:(fixed ℕ)} (hn:G.Mod n) (i:(fixed ℕ)):G.Mod (opp n i):=by
 apply hn.of_between (trop_hnatCast _)
 apply hnatCast_le.mpr
 refine (ask (ad (ad start n) i) _).use ?_
 rintro ⟨⟨_,n⟩,i⟩
 exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
variable (R:Runner X Y) {n k d:(fixed ℕ)}
def entry (d:(fixed ℕ)) (hn:G.Mod n) (F:Hy Stack) (i:HFin n):G.R:=
 R.score d (hval i) (opp n (hval i)) (mod_val i hn) (opp_mod hn _) (layer F (hval i))
def total (d n:(fixed ℕ)) (hn:G.Mod n) (F:Hy Stack):G.R:=
 have:=Scale.small_hFin hn
 Scale.sum (R.entry d hn F)
private lemma fin59:Legal HFin:=by
 apply legal_fun
 intro D w h
 unfold HFin
 apply plot_readType
 exact plot_push _ _ (legal_all _ D) h
private lemma index59:Legal (@hval):=by
 refine legal_fun fun D n h=>plot_fun fun J r u g=> ?_
 unfold hval
 apply plot_read
 exact plot_push _ _ (plot_push _ _ (legal_all _ J) (h.reindex r)) g
set_option maxHeartbeats 950000 in
lemma legal_entry:Legal (@entry G _ _ X Y R):=by
 refine legal_fun fun A n a=>plot_fun fun B b d g=>plot_fun fun D c _ _=>
  plot_fun fun E e F p=>plot_fun fun H h i q=> ?_
 have nn:=(((a.reindex b).reindex c).reindex e).reindex h
 have dd:=((g.reindex c).reindex e).reindex h
 have j:=(index59.map nn).app q
 have o:=Lift.plot_map₂ (fun u v:ℕ=>u-v)
  (Lift.plot_map₂ (fun u v:ℕ=>u-v) nn (legal_auto (1:Hy ℕ) H)) j
 refine (((((R.legal_score.map dd).app j).app o).app (plot_proof _)).app (plot_proof _)).app ?_
 exact Lift.plot_map₂ (fun (a:Stack) (b:ℕ)=>a b) (p.reindex h) j
set_option maxHeartbeats 650000 in
lemma legal_total:Legal R.total:=by
 refine legal_fun fun A d a=>plot_fun fun B b n g=>plot_fun fun D c m l=>
  plot_fun fun E e F p=> ?_
 have nn:=(g.reindex c).reindex e
 have dd:=((a.reindex b).reindex c).reindex e
 exact ((Scale.legal_sum.map (fin59.map nn)).app (plot_proof fun j=>Scale.small_hFin (m (e j)))).app
  ((((R.legal_entry.map nn).app dd).app (l.reindex e)).app p)
private lemma leg59 {n d:Hy ℕ} (h:G.Mod n) (F:Hy Stack):Legal (R.entry d h F):=
 (((R.legal_entry.app (legal_all n)).app (legal_all d)).app (legal_all h)).app (legal_all F)
variable {R}
def twice (F:Hy Stack):Hy Stack:=
 (Lift.map (fun w0=>fun i=>HX.Dense.unfoldBit (w0 (i/2))) F)
lemma two_mod (hn:G.Mod n):G.Mod (↑(n*2:(fixed ℕ))):=by
 rw [hnatCast_mul,hnatCast_ofNat]
 exact hn.mul (by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one)
private lemma layer59 (F:Hy Stack) (j:Hy ℕ):
  layer (twice F) j=expandSheet (layer F (j/2)):=by
 refine (ask (ad (ad start F) j) _).use ?_
 rintro ⟨⟨_,F⟩,j⟩
 rfl
private lemma half59 (n i j:Hy ℕ) (h:j/2=i):
  2*i≤j∧2*opp n i≤opp (n*2) j:=by
 revert h
 refine (ask (ad (ad (ad start n) i) j) _).use ?_
 rintro ⟨⟨⟨_,n⟩,i⟩,j⟩ h
 have q (a b c:ℕ) (e:c/2=b):2*b≤c∧2*(a-1-b)≤a*2-1-c:=by omega
 exact q n i j h
private lemma div59 (i:Hy ℕ):i*2/2=i∧(i*2+1)/2=i:=by
 refine (ask (ad start i) _).use ?_
 rintro ⟨_,i⟩
 have q (j:ℕ):j*2/2=j∧(j*2+1)/2=j:=by omega
 exact q i
private lemma lee59 (n:Hy ℕ):Legal (@even n):=by
 refine legal_fun fun P _ h=> ?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_all empty P) (legal_all n P)) h)
private lemma leo59 (n:Hy ℕ):Legal (@odd n):=by
 refine legal_fun fun P _ h=> ?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_all empty P) (legal_all n P)) h)
set_option maxHeartbeats 1400000 in
lemma total_twice (h:R.Rules k) (hd:d<k) (hn:G.Mod n) (F:Hy Stack):
  4*R.total (d+1) n hn F≤R.total d (n*2) (two_mod hn) (twice F):=by
 have:=Scale.small_hFin hn
 have:=Scale.small_hFin (two_mod hn)
 have step (i:HFin n) (j:HFin (n*2)) (he:hval j/2=hval i):
   2*R.entry (d+1) hn F i≤R.entry d (two_mod hn) (twice F) j:=by
  have e:=half59 n _ _ he
  unfold entry
  rw [layer59,he]
  exact score_double h hd _ _ _ _ e.1 e.2 _
 have a:=R.leg59 (d:=d+1) hn F
 have b:=R.leg59 (d:=d) (two_mod hn) (twice F)
 have u:Legal (fun i=>R.entry d (two_mod hn) (twice F) (even i)):=
  legal_fun fun _ _ p=>b.map ((lee59 n).map p)
 have v:Legal (fun i=>R.entry d (two_mod hn) (twice F) (odd i)):=
  legal_fun fun _ _ p=>b.map ((leo59 n).map p)
 dsimp only [total]
 rw [sum_two _ b,←Scale.sum_add u v,←Scale.sum_mul 4 a]
 refine Scale.sum_mono (legal_bin Scale.legal_mul (legalK _) a) (legal_bin Scale.legal_add u v) (fun i=> ?_)
 rw [show (4:G.R)=2+2 by norm_num,add_mul]
 exact add_le_add
  (step i (even i) (by rw [even_val];exact (div59 _).1))
  (step i (odd i) (by rw [odd_val];exact (div59 _).2))
abbrev Seeds (w l:(fixed ℕ)):=(Arr (HFin w) ((ProdObj (HFin l) (HFin w))))
variable {w l:(fixed ℕ)}
def down (n:(fixed ℕ)) (F:Hy Stack) (s:Seeds w l):Hy Stack:=
 (Prog.read _ (fun ρ=>ℕ→HX.Dense.Sheet) (fun ρ=>fun i=>if h:i<ρ.1.1.1.1.2 then HX.Dense.packBit i ((ρ.1.1.1.2-1)-i) (Fin.val ((ρ.1.2 (Fin.mk i h)).1)) (Fin.val ((ρ.1.2 (Fin.mk i h)).2)) (ρ.2 (i+1)) (ρ.2 i) else 0) (zu (fun ρ=>HX.Dense.Runner.Stack) (zu (fun ρ=>(Fin ρ.1.1.2)→(Fin ρ.2)×(Fin ρ.1.1.2)) (zu (fun ρ=>ℕ) (zu (fun ρ=>ℕ) (zu (fun ρ=>ℕ) Prog.empty w) n) l) s) F) (fixed HX.Dense.Runner.Stack) (zc (fun _=>zx w _ (zs ℕ) (fun _ h7=>zx n _ (zs ℕ) (fun _ h9=>zx l _ (zs ℕ) (fun _ h11=>zd s _ (zt (zp (zp zm (zt (zp zm h7))) (zt (zp (zp zm (zt (zp zm h11))) (zt (zp zm h7)))))) (fun r12 _ h14=>zx F _ (zs HX.Dense.Runner.Stack) (fun _ h16=>zbase (zf (zp (zp (zp (zp (zp zm (zi h7 r12)) (zi h9 r12)) (zi h11 r12)) h14) h16) (zs HX.Dense.Runner.Stack))))))))))
lemma score_congr {m n m' n':(fixed ℕ)}
 {hm:G.Mod m} {hn:G.Mod n} {hm':G.Mod m'} {hn':G.Mod n'}
 {A A':Hy Sheet} (em:m=m') (en:n=n') (e:A=A'):
 R.score d m n hm hn A=R.score d m' n' hm' hn' A':=by subst_vars;rfl
private lemma cells59 {n l w:Hy ℕ} (hl:0<l) (hw:n<w):
  Nonempty (ProdObj (HFin l) (HFin w)):=by
 revert hl hw
 refine (ask (ad (ad (ad start l) n) w) _).use ?_
 rintro ⟨⟨⟨_,l⟩,n⟩,w⟩ hl hw
 exact ⟨(⟨0,hl⟩,⟨n,hw⟩)⟩
private lemma place59 (n i t x l w:Hy ℕ) (hi:i<n) (ht:t<l)
  (hx:x≤ i+opp n i) (nw:n<w):
  ∃y:ProdObj (HFin l) (HFin w),hval (ifst y)=t∧hval (isnd y)=x:=by
 revert hi ht hx nw
 refine (ask (ad (ad (ad (ad (ad (ad start n) i) t) x) l) w) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,n⟩,i⟩,t⟩,x⟩,l⟩,w⟩ hi ht hx nw
 have q (a b c d:ℕ) (h:b<a) (l:c≤b+(a-1-b)) (r:a<d):c<d:=by omega
 exact ⟨(⟨t,ht⟩,⟨x,q n i x w hi hx nw⟩),rfl,rfl⟩
private lemma sum59 (n i:Hy ℕ) (hi:i<n):
  i+opp n i+1=n∧opp (n+1) (i+1)=opp n i∧opp (n+1) i=opp n i+1:=by
 revert hi
 refine (ask (ad (ad start n) i) _).use ?_
 rintro ⟨⟨_,n⟩,i⟩ hi
 have q (m j:ℕ) (h:j< m):
   j+(m-1-j)+1=m∧m+1-1-(j+1)=m-1-j∧m+1-1-j=m-1-j+1:=by omega
 exact q n i hi
set_option maxHeartbeats 1750000 in
private lemma pick59 (n w l:Hy ℕ) (F:Hy Stack) (v:Arr (HFin n) (ProdObj (HFin l) (HFin w)))
  (nw:n<w) (lp:0<l):
  ∃s:Seeds w l, ∀i:HFin n,layer (down n F s) (hval i)=
   shrinkSheet (hval i) (opp n (hval i)) (hval (ifst (v i))) (hval (isnd (v i)))
    (layer F (hval i+1)) (layer F (hval i)):=by
 revert nw lp
 refine (ask (ad (ad (ad (ad (ad start n) w) l) F) v) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,n⟩,w⟩,l⟩,F⟩,v⟩ nw lp
 change n<w at nw
 change 0<l at lp
 refine ⟨fun i:Fin w=>if h:i.val<n then v ⟨i.val,h⟩ else (⟨0,lp⟩,⟨n,nw⟩),fun i=> ?_⟩
 simp [i.isLt.trans nw]
set_option maxHeartbeats 950000 in
private lemma lg59 (n:Hy ℕ) (hn:G.Mod n) (d w l:Hy ℕ) (F:Hy Stack) (R:Runner X Y):
   Legal (fun (i:HFin n) (v:ProdObj (HFin l) (HFin w))=>
    R.score d (hval i) (opp n (hval i)) (mod_val i hn) (opp_mod hn _)
     (shrinkSheet (hval i) (opp n (hval i)) (hval (ifst v)) (hval (isnd v))
      (layer F (hval i+1)) (layer F (hval i)))):=by
 refine legal_fun fun _ _ a=>plot_fun fun P r v b=> ?_
 have i:=P743Read.indexLeg.map (a.reindex r)
 have j:=Lift.plot_map₂ (fun u v:ℕ=>u-v) (legal_auto (n-1) P) i
 refine (((((R.legal_score.map (legal_auto d P)).app i).app j).app (plot_proof _)).app (plot_proof _)).app ?_
 unfold shrinkSheet
 refine plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
   (plot_push _ _ (plot_push _ _ (legal_all empty P) i) j)
    (P743Read.indexLeg.map (legal_ifst.map b))) (P743Read.indexLeg.map (legal_isnd.map b))) ?_) ?_)
 · exact Lift.plot_map₂ (fun (a:Stack) (b:ℕ)=>a b) (legal_auto F P)
    (Lift.plot_map₂ (fun x y:ℕ=>x+y) i (legal_auto (1:Hy ℕ) P))
 · exact Lift.plot_map₂ (fun (a:Stack) (b:ℕ)=>a b) (legal_auto F P) i
set_option maxHeartbeats 1700000 in
lemma total_down [Flat Y] (h:R.Rules k) (hd:d≤k)
   (hn:G.Mod n) (hw:G.Mod w) (nw:n<w) (hl:G.Mod l) (lp:0<l) (F:Hy Stack):
   ∃s:Seeds w l,
    (G.res l-1)*((G.res n-2)*R.total d (n+1) (succMod hn) F)≤
     (G.res l*G.res n)*R.total d n hn (down n F s):=by
 have:=Scale.small_hFin hn
 have:=Scale.small_hFin (succMod hn)
 have:=Scale.small_hFin hw
 have:=Scale.small_hFin hl
 haveI:=Scale.Small.testable G (HFin n)
 haveI:=Scale.Small.testable G (HFin w)
 haveI:=Scale.Small.testable G (HFin l)
 have ne:=cells59 lp nw
 let packed (i:HFin n) (v:(ProdObj (HFin l) (HFin w))):=
   shrinkSheet (hval i) (opp n (hval i)) (hval (ifst v)) (hval (isnd v))
    (layer F (hval i+1)) (layer F (hval i))
 let f (i:HFin n) v:=
   R.score d (hval i) (opp n (hval i)) (mod_val i hn) (opp_mod hn _) (packed i v)
 have lf:Legal f:=lg59 n hn d w l F R
 obtain ⟨v,lv,max⟩:=lf.choose_max (legalK _)
 obtain ⟨v,rfl⟩:=lv.internal
 obtain ⟨s,image⟩:
    ∃s:Seeds w l,∀i:HFin n,layer (down n F s) (hval i)=packed i (v i):=by
   exact pick59 n w l F v nw lp
 refine ⟨s,?_⟩
 have l1:(1:Hy ℝ)≤l:=by simpa using (hnatCast_le (α:=ℝ)).mpr (hnat_lt.mp lp)
 have e:G.res l-1≥0:=by
   have h:=(Scale.res_le_iff G.mod_one hl).mpr (AlmostLE.of_le l1)
   rw [Scale.res_one] at h
   exact sub_nonneg.mpr h
 unfold total
 dsimp only
 refine urn _ (fun i=>nonneg ..) _ _ _ e ?_ (R.leg59 (succMod hn) F) (R.leg59 hn (down n F s))
 intro i
 have hs:=score_step h hd (mod_val i hn) (opp_mod hn (hval i))
   (layer F (hval i+1)) (layer F (hval i)) hl lp (R.entry d hn (down n F s) i)
   (fun t x ht hx=>by
    rw [entry,image]
    obtain ⟨y,hy,hy'⟩: ∃y:(ProdObj (HFin l) (HFin w)),hval (ifst y)=t∧hval (isnd y)=x:=by
     exact place59 n _ _ _ l w (val_lt i) ht hx nw
    subst t x
    exact max i y)
 have sz:G.res (hval i)+G.res (opp n (hval i))+1=G.res n:=by
   have a:=mod_val i hn
   have b:=opp_mod hn (hval i)
   have ee:=congrArg (fun x:Hy ℕ=>(x:Hy ℝ)) (sum59 n _ (val_lt i)).1
   rw [hnatCast_add,hnatCast_add,hnatCast_one] at ee
   have r:=congrArg G.res ee
   rw [Scale.res_add (a.add b) G.mod_one,Scale.res_add a b,Scale.res_one] at r
   exact r
 rw [sz,←mul_assoc] at hs
 rw [show G.res n-1-G.res (hval i)=G.res (opp n (hval i)) by linear_combination-sz]
 refine le_trans (le_of_eq ?_) hs
 congr 1
 congr 1
 · congr 1
   exact score_congr (high_val i)
    (by rw [high_val];exact (sum59 n _ (val_lt i)).2.1)
    (by rw [high_val])
 · congr 1
   exact score_congr (low_val i)
    (by rw [low_val];exact (sum59 n _ (val_lt i)).2.2)
    (by rw [low_val])
def monoStack (A:Hy Letter):Hy Stack:=(Lift.map (fun w0=>fun x=>fun x₀=>fun x₀₀=>w0) A)
private lemma let59 (A:Hy Letter) (i j k:Hy ℕ):
  letter (layer (monoStack A) i) j k=A:=by
 refine (ask (ad (ad (ad (ad start A) i) j) k) _).use ?_
 rintro ⟨⟨⟨⟨_,A⟩,i⟩,j⟩,k⟩
 rfl
lemma total_init (A:Hy Letter) (hn:G.Mod n) (nh:3≤n):
  (R.read d A).rank≤R.total d n hn (monoStack A):=by
 have:=Scale.small_hFin hn
 obtain ⟨i,r,c⟩:
   ∃i:HFin n,Nonempty (HFin (hval i))∧Nonempty (HFin (opp n (hval i))):=by
  revert nh
  refine (ask (ad start n) _).use ?_
  rintro ⟨_,n⟩ nh
  have q (m:ℕ) (h:3≤ m):1< m∧0< m-1-1:=by omega
  exact ⟨⟨1,(q n nh).1⟩,⟨⟨0,Nat.zero_lt_one⟩⟩,⟨⟨0,(q n nh).2⟩⟩⟩
 dsimp only [total]
 refine le_trans ?_ (Scale.single_le_sum (R.leg59 hn (monoStack A)) (fun j=>nonneg ..) i)
 have:=Scale.small_hFin (mod_val i hn)
 have:=Scale.small_hFin (opp_mod hn (hval i))
 obtain ⟨a⟩:=r
 obtain ⟨b⟩:=c
 have e:=rank_entry (R.block d _ _ (layer (monoStack A) (hval i))) a b
 rw [block_entry,let59] at e
 exact e
lemma total_zero (h:R.Rules k) (F:Hy Stack) (hn:G.Mod n):R.total 0 n hn F=0:=by
 have:=Scale.small_hFin hn
 dsimp only [total]
 rw [show R.entry 0 hn F=fun _=>0 by funext i;exact score_zero h ..,
  Scale.sum_const,mul_zero]
end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense.Runner
open NSA.Dense Growth NSA.Pin35
section Numeric
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def den (b n d:K):=(n-2)*(n-3)*(b+20*d)
private lemma faster {u v s t p q:K} (hs:0< s) (ht:0< t) (hp:0< p)
  (pos:0<u/s) (scale:t*p< s*q) (speed:q*u≤ p*v):
  u/s<v/t:=by
 rw [div_lt_div_iff₀ hs ht]
 rw [div_pos_iff_of_pos_right hs] at pos
 rw [←mul_lt_mul_iff_right₀ hp]
 linarith only [mul_lt_mul_of_pos_right scale pos,mul_le_mul_of_nonneg_left speed hs.le]
private lemma cost_pos {b n d:K} (hb:100≤b) (hn:100≤n) (hd:0≤d):
  0<den b n d:=by
 unfold den
 have:0<n-2:=by linarith
 have:0<n-3:=by linarith
 have:0<b:=by linarith
 positivity
private lemma peel_num {b d u v:K} (hb:100≤b) (hd:0≤d) (db:100*d≤b)
  (pos:0<u/den b b (d+1)) (speed:4*u≤v):
  u/den b b (d+1)<v/den b (b*2) d:=by
 refine faster (cost_pos hb hb (by linarith)) (cost_pos hb (by linarith) hd) one_pos
  pos ?_ (q:=4) (by simpa)
 unfold den
 have:0≤(b-100)*b:=mul_nonneg (by linarith) (by linarith)
 linarith [mul_le_mul_of_nonneg_left db (show 0≤b by linarith)]
private lemma shrink_num {b n d u v l:K} (hb:100≤b) (hd:0≤d)
  (bn:b≤n) (nl:n*n≤l)
  (pos:0<u/den b (n+1) d)
  (speed:(l-1)*((n-2)*u)≤l*n*v):
  u/den b (n+1) d<v/den b n d:=by
 have ln:0<l*n:=mul_pos (lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) nl)
  (by linarith)
 refine faster (cost_pos hb (by linarith) hd) (cost_pos hb (by linarith) hd) ln pos ?_
  (show ((l-1)*(n-2))*u≤_ by rw [mul_assoc];exact speed)
 unfold den
 have p:0<2*l-n*n+3*n-2:=by linarith [sq_nonneg n]
 rw [←sub_pos]
 convert! (mul_pos (mul_pos (show 0<n-2 by linarith)
  (show 0<b+20*d by linarith)) p) using 1
 ring
end Numeric
variable {R:Runner X Y} {k:(fixed ℕ)}
def base (k:(fixed ℕ)):(fixed ℕ):=100*(k+1)
def width (k:(fixed ℕ)):=base k*2
def shots (k:(fixed ℕ)):=width k*width k
abbrev Coins (k:(fixed ℕ)):=Seeds (width k) (shots k)
abbrev State:=(ProdObj (fixed ℕ) ((ProdObj (fixed ℕ) (fixed Stack))))
def Good (k:(fixed ℕ)) (x:State):=
 ifst x≤k∧base k≤ ifst (isnd x)∧ifst (isnd x)≤width k
def budget (k d n:(fixed ℕ)):(fixed ℕ):=d*width k+n
def steps (k:(fixed ℕ)):(fixed ℕ):=budget k k (base k)
structure Ready (G:Scale) (k:(fixed ℕ)):Prop where
 mod:G.Mod k
 cost:Testable ((Arr (HFin (steps k)) (Coins k)))
lemma size (h:Ready G k):
   (100:(fixed ℝ))≤base k∧G.Mod (base k)∧G.Mod (width k)∧G.Mod (shots k)∧
    G.Mod (steps k):=by
 have c:G.Mod 100:=by simpa only [std_ofNat] using G.mod_std 100
 have b:G.Mod (base k):=by
   rw [base,hnatCast_mul,hnatCast_ofNat]
   exact c.mul (succMod h.mod)
 have w:G.Mod (width k):=two_mod b
 refine ⟨?_,b,w,?_,?_⟩
 · rw [base,hnatCast_mul,hnatCast_ofNat,hnatCast_add,hnatCast_one]
   linarith only [trop_hnatCast k]
 · rw [shots,hnatCast_mul]
   exact w.mul w
 · rw [steps,budget,hnatCast_add,hnatCast_mul]
   exact (h.mod.mul w).add b
private lemma basics59 (k:Hy ℕ):
  3≤base k∧base k≤width k∧0< shots k∧0<base k∧Nonempty (Coins k):=by
 refine (ask (ad start k) _).use ?_
 rintro ⟨_,k⟩
 have q (i:ℕ):3≤100*(i+1)∧100*(i+1)≤100*(i+1)*2∧
    0<100*(i+1)*2*(100*(i+1)*2)∧0<100*(i+1)∧
    Nonempty (Fin (100*(i+1)*2)→Fin (100*(i+1)*2*(100*(i+1)*2))×Fin (100*(i+1)*2)):=
  ⟨by omega,by omega,by positivity,by positivity,⟨fun _=>(⟨0,by positivity⟩,⟨0,by positivity⟩)⟩⟩
 exact q k
lemma coins_nonempty (k):Nonempty (Coins k):=(basics59 k).2.2.2.2
private lemma min59 (h:Ready G k):100≤ G.res (base k):=by
 have c:G.Mod 100:=by simpa only [std_ofNat] using G.mod_std 100
 have e:=(Scale.res_le_iff c (size h).2.1).mpr (AlmostLE.of_le (size h).1)
 rwa [Scale.res_ofNat] at e
lemma bounded (h:Ready G k) {x} (hx:Good k x):
  G.Mod ((ifst x:(fixed ℕ)))∧G.Mod ((ifst (isnd x):(fixed ℕ))):=by
 exact ⟨h.mod.of_between (trop_hnatCast _) (hnatCast_le.mpr hx.1),
  (size h).2.2.1.of_between (trop_hnatCast _) (hnatCast_le.mpr hx.2.2)⟩
lemma den_pos (h:Ready G k) {x} (hx:Good k x):
  0<den (G.res (base k)) (G.res ((ifst (isnd x):(fixed ℕ)))) (G.res ((ifst x:(fixed ℕ)))):=by
 have:(base k:(fixed ℝ))≤(ifst (isnd x):(fixed ℕ)):=hnatCast_le.mpr hx.2.1
 exact cost_pos (min59 h) ((min59 h).trans
  ((Scale.res_le_iff (size h).2.1 (bounded h hx).2).mpr (AlmostLE.of_le this)))
  (B35.nonneg (bounded h hx).1 (trop_hnatCast _))
def merit (R:Runner X Y) (h:Ready G k) (x:State) (hx:Good k x):=
 R.total ((ifst x:(fixed ℕ))) ((ifst (isnd x):(fixed ℕ))) (bounded h hx).2 (isnd (isnd x))/
  den (G.res (base k)) (G.res ((ifst (isnd x):(fixed ℕ)))) (G.res ((ifst x:(fixed ℕ))))
set_option maxHeartbeats 1000000 in
lemma legal_merit (R:Runner X Y) (h:Ready G k):Legal (R.merit h):=by
 refine legal_fun fun _ _ p=>plot_fun fun D r f _=> ?_
 have a:=legal_ifst.map (p.reindex r)
 have b:=legal_ifst.map (legal_isnd.map (p.reindex r))
 have c:=legal_isnd.map (legal_isnd.map (p.reindex r))
 have e:=(G.legal_res'.map (Lift.plot_map (fun n:ℕ=>(n:ℝ)) b)).app (plot_proof fun i=>(bounded h (f i)).2)
 have j:=(G.legal_res'.map (Lift.plot_map (fun n:ℕ=>(n:ℝ)) a)).app (plot_proof fun i=>(bounded h (f i)).1)
 have t:=(((R.legal_total.map a).app b).app (plot_proof fun i=>(bounded h (f i)).2)).app c
 have l:=(Scale.legal_mul.map ((Scale.legal_sub.map e).app (legal_auto (2:G.R) D))).app
  ((Scale.legal_sub.map e).app (legal_auto (3:G.R) D))
 have m:=(Scale.legal_add.map (legal_auto (G.res (base k)) D)).app
  ((Scale.legal_mul.map (legal_auto (20:G.R) D)).app j)
 unfold merit
 simp only [div_eq_mul_inv]
 exact (Scale.legal_mul.map t).app
  ((Scale.legal_invNZ.map ((Scale.legal_mul.map l).app m)).app (plot_proof fun i=>(den_pos h (f i)).ne'))
open Classical in
def next (k:(fixed ℕ)) (x:State) (s:Coins k):State:=
 if ifst (isnd x)=base k then
  ipair (ifst x-1) (ipair (width k) (twice (isnd (isnd x))))
 else
  ipair (ifst x) (ipair (ifst (isnd x)-1) (down (ifst (isnd x)-1) (isnd (isnd x)) s))
abbrev node (d n:(fixed ℕ)) (F:Hy Stack):State:=ipair d (ipair n F)
variable {d n:(fixed ℕ)} {F:Hy Stack}
@[simp] lemma good_mk:
 Good k (node d n F)↔d≤k∧base k≤n∧n≤width k:=by simp [Good,node]
lemma mk_mod (h:Ready G k) (hx:Good k (node d n F)):G.Mod d∧G.Mod n:=by
 simpa [node] using bounded h hx
lemma merit_mk (h:Ready G k) (hx:Good k (node d n F)):
  R.merit h (node d n F) hx=
   R.total d n (mk_mod h hx).2 F/den (G.res (base k)) (G.res n) (G.res d):=by
 simp [merit,node]
def countdown (k:(fixed ℕ)) (x:State):=budget k (ifst x) (ifst (isnd x))
@[simp] lemma countdown_mk:
 countdown k (node d n F)=budget k d n:=by simp [countdown,node]
def Advances (R:Runner X Y) (h:Ready G k) (x:State) (hx:Good k x):Prop:=
 ∃s:Coins k,∃hy,
  countdown k (next k x s)<countdown k x∧R.merit h x hx<R.merit h (next k x s) hy
private lemma minus59 (d:Hy ℕ):d+1-1=d:=by
 refine (ask (ad start d) _).use ?_
 rintro ⟨_,d⟩
 exact Nat.add_sub_cancel d 1
private lemma add59 {d:Hy ℕ} (m:G.Mod d):G.res (↑(d+1:Hy ℕ))=G.res d+1:=by
 rw [hnatCast_add,hnatCast_one,Scale.res_add m G.mod_one,Scale.res_one]
set_option maxHeartbeats 800000 in
lemma adv_peel (rule:R.Rules k) (h:Ready G k)
   (hx:Good k (node (d+1) (base k) F)) (pos:0<R.merit h _ hx):
   R.Advances h _ hx:=by
 obtain ⟨hd,_,bw⟩:=good_mk.mp hx
 have dk:d<k:=hnat_lt.mpr hd
 obtain ⟨s⟩:=coins_nonempty k
 refine ⟨s,?_⟩
 have next_eq:next k (node (d+1) (base k) F) s=
    node d (width k) (twice F):=by
   simp [next,node,minus59]
 rw [next_eq]
 have hy:=(good_mk (F:=twice F)).mpr ⟨dk.le,bw,le_rfl⟩
 refine ⟨hy,?_,?_⟩
 · rw [countdown_mk,countdown_mk]
   unfold budget
   rw [add_mul,one_mul]
   exact lt_add_of_pos_right _ (basics59 k).2.2.2.1
 · rw [merit_mk,merit_mk]
   rw [merit_mk] at pos
   have dm:=(mk_mod h hy).1
   have rd:=add59 dm
   have rw':G.res (width k)=G.res (base k)*2:=by
    rw [width,hnatCast_mul,hnatCast_ofNat,Scale.res_mul (size h).2.1 (B35.twoMod G),Scale.res_ofNat]
   rw [rd] at pos
   rw [rd,rw']
   have db:(100:(fixed ℝ))*d≤base k:=by
    rw [base,hnatCast_mul,hnatCast_ofNat,hnatCast_add,hnatCast_one]
    exact mul_le_mul_of_nonneg_left ((hnatCast_le.mpr dk.le).trans (le_add_of_nonneg_right zero_le_one)) (by norm_num)
   have c:G.Mod 100:=by simpa only [std_ofNat] using G.mod_std 100
   have b:=(Scale.res_le_iff (c.mul dm) (size h).2.1).mpr (AlmostLE.of_le db)
   rw [Scale.res_mul c dm,Scale.res_ofNat] at b
   exact peel_num (min59 h) (B35.nonneg dm (trop_hnatCast _)) b pos
    (total_twice rule dk (size h).2.1 _)
set_option maxHeartbeats 900000 in
lemma adv_shrink [Flat Y] (rule:R.Rules k) (h:Ready G k) (bn:base k≤n)
   (hx:Good k (node d (n+1) F)) (pos:0<R.merit h _ hx):
   R.Advances h _ hx:=by
 obtain ⟨hd,_,nw⟩:=good_mk.mp hx
 have nw':n<width k:=hnat_lt.mpr nw
 have ne:n+1≠base k:=ne_of_gt (lt_of_le_of_lt bn (hnat_lt.mpr le_rfl))
 have hy (F):Good k (node d n F):=good_mk.mpr ⟨hd,bn,nw'.le⟩
 obtain ⟨dm,nm⟩:=mk_mod h (hy F)
 obtain ⟨s,speed⟩:=total_down rule hd nm
   (size h).2.2.1 nw' (size h).2.2.2.1 (basics59 k).2.2.1 F
 refine ⟨s,?_⟩
 have eqn:next k (node d (n+1) F) s=node d n (down n F s):=by
   simp [next,node,ne,minus59]
 rw [eqn]
 refine ⟨hy _,?_,?_⟩
 · rw [countdown_mk,countdown_mk]
   unfold budget
   rw [←add_assoc]
   exact hnat_lt.mpr le_rfl
 · rw [merit_mk,merit_mk]
   rw [merit_mk] at pos
   have rn:=add59 nm
   rw [rn] at pos ⊢
   have b:(base k:(fixed ℝ))≤n:=hnatCast_le.mpr bn
   have l:(n:(fixed ℝ))*n≤ shots k:=by
    rw [shots,hnatCast_mul]
    exact mul_self_le_mul_self (trop_hnatCast _) (hnatCast_le.mpr nw'.le)
   refine shrink_num (min59 h) (B35.nonneg dm (trop_hnatCast _))
    ((Scale.res_le_iff (size h).2.1 nm).mpr (AlmostLE.of_le b)) ?_ pos speed
   rw [←Scale.res_mul nm nm]
   exact (Scale.res_le_iff (nm.mul nm) (size h).2.2.2.1).mpr (AlmostLE.of_le l)
lemma advance [Flat Y] (rule:R.Rules k) (h:Ready G k)
   (x) (hx:Good k x) (pos:0<R.merit h _ hx):R.Advances h x hx:=by
 obtain ⟨d,n,F,rfl⟩: ∃d n F,x=node d n F:=by
   refine (ask (ad start x) _).use ?_
   rintro ⟨_,⟨d,n,F⟩⟩
   exact ⟨d,n,F,rfl⟩
 rcases (good_mk.mp hx).2.1.eq_or_lt with rfl | lt
 · obtain rfl | ⟨d,rfl⟩:d=0∨ ∃m,d=m+1:=by
     refine (ask (ad start d) _).use ?_
     rintro ⟨_,d⟩
     have a (i:ℕ):i=0∨ ∃m,i=m+1:=by
      cases i with
      | zero=>exact Or.inl rfl
      | succ m=>exact Or.inr ⟨m,rfl⟩
     exact a d
   · rw [merit_mk,total_zero rule,zero_div] at pos;exact (lt_irrefl _ pos).elim
   exact adv_peel rule h hx pos
 · obtain ⟨m,bm,rfl⟩: ∃m,base k≤ m∧n=m+1:=by
     suffices u:base k<n→ ∃m,base k≤ m∧n=m+1 from u lt
     refine (ask (ad (ad start k) n) _).use ?_
     rintro ⟨⟨_,k⟩,n⟩ lt
     have e (a b:ℕ) (h:a<b): ∃m,a≤ m∧b=m+1:=⟨b-1,by omega⟩
     exact e (100*(k+1)) n lt
   exact adv_shrink rule h bm hx pos
lemma gd59 (k:Hy ℕ):Legal (Good k):=by
 refine legal_fun fun J _ p=> ?_
 have i:=legal_ifst.map p
 have j:=legal_ifst.map (legal_isnd.map p)
 exact (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun x y:ℕ=>x≤y) i (legal_auto k J)))).app
  ((legal_and.map (legal_truth.map (Lift.plot_map₂ (fun x y:ℕ=>x≤y) (legal_auto (base k) J) j))).app
   (legal_truth.map (Lift.plot_map₂ (fun x y:ℕ=>x≤y) j (legal_auto (width k) J))))
lemma cnt59 (k:Hy ℕ):Legal (countdown k):=by
 refine legal_fun fun J _ p=> ?_
 exact Lift.plot_map₂ (fun x y:ℕ=>x+y)
  (Lift.plot_map₂ (fun x y:ℕ=>x*y) (legal_ifst.map p) (legal_auto (width k) J))
  (legal_ifst.map (legal_isnd.map p))
end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack
section
set_option synthInstance.maxSize 2048 in
structure ForkStd (d:ℕ) where
 k:ℕ
 j:ℕ
 le:k≤d
 lt:j<2^k
set_option synthInstance.maxSize 2048 in
theorem ForkStd.model (d:ℕ):
  Finite (ForkStd d)∧Nat.card (ForkStd d)≤(d+1)*2^d:=by
 let f:ForkStd d→Fin (d+1)×Fin (2^d):=fun a=>
  (⟨a.k,Nat.lt_succ_of_le a.le⟩,
   ⟨a.j,a.lt.trans_le (Nat.pow_le_pow_right (by decide) a.le)⟩)
 have h:Function.Injective f:=by rintro ⟨⟩ ⟨⟩;simp [f]
 exact ⟨Finite.of_injective _ h,by simpa using Nat.card_le_card_of_injective f h⟩
end
set_option synthInstance.maxSize 2048 in
def Forks (d:(NSA.fixed ℕ)):Obj:=
 Transfer.Prog.readType ((_:PUnit.{1})× ℕ) (fun r=>ForkStd r.2)
  (Transfer.Prog.push PUnit.{1} (fun _=>ℕ) (fixed ℕ) Transfer.Prog.empty d)
set_option synthInstance.maxSize 2048 in
abbrev Fork (d:(NSA.fixed ℕ)):=(Forks d).El
variable {d:(NSA.fixed ℕ)}
namespace Fork
open Filter ShelfModel Transfer Transfer.Prog
set_option maxHeartbeats 2000000 in
private lemma rep77 {t:ShelfModel.Stage} {a:ShelfModel.Sample→ℕ} (r:Rep t d a):
  Rep t (Forks d) (fun i=>ForkStd (a i)):=
 Transfer.Prog.rep_readType ((_:Unit)× ℕ) (fun r=>ForkStd r.2) _ _
  (Transfer.Prog.models_push PUnit.{1} (fun _=>ℕ) (fixed ℕ) _ d _ a
   (@Transfer.Prog.models_empty t) r)
private def coord77 (f: ∀n,ForkStd n→ℕ) (u:Fork d):Hy ℕ:=
 Transfer.Prog.read ((r:(_:PUnit.{1})× ℕ)×ForkStd r.2) (fun _=>ℕ)
  (fun r=>f r.1.2 r.2) (Transfer.Prog.push _ (fun r=>ForkStd r.2) (Forks d)
   (Transfer.Prog.push PUnit.{1} (fun _=>ℕ) (fixed ℕ) Transfer.Prog.empty d) u) (fixed ℕ) (by
  obtain ⟨t,a,h⟩:=exists_rep_hy d
  obtain ⟨r,w,e⟩:=(rep77 h).exists_rep u
  have q:=Transfer.Prog.models_push PUnit.{1} (fun _=>ℕ) (fixed ℕ) _ d _
   (fun i=>a (r i)) (@Transfer.Prog.models_empty r.stage) (h.reidx r)
  exact Transfer.Prog.fits _ _ _ _ _ _ (Transfer.Prog.models_push _ (fun v=>ForkStd v.2)
   (Forks d) _ u _ w q e) (@Transfer.tr_std r.stage Type ℕ))
set_option synthInstance.maxSize 2048 in
def k (u:Fork d):(NSA.fixed ℕ):=coord77 (fun _ v=>v.k) u
set_option synthInstance.maxSize 2048 in
def j (u:Fork d):(NSA.fixed ℕ):=coord77 (fun _ v=>v.j) u
set_option synthInstance.maxSize 2048 in
def pack (d k j:(NSA.fixed ℕ)):Fork d:=
 Transfer.Prog.read ((_:(_:(_:PUnit.{1})× ℕ)× ℕ)× ℕ) (fun r=>ForkStd r.1.1.2)
  (fun r=>if h:r.1.2≤r.1.1.2∧r.2<2^r.1.2 then ⟨r.1.2,r.2,h.1,h.2⟩
    else ⟨0,0,by simp,by simp⟩)
  (Transfer.Prog.push _ (fun _=>ℕ) (fixed ℕ)
   (Transfer.Prog.push _ (fun _=>ℕ) (fixed ℕ)
     (Transfer.Prog.push PUnit.{1} (fun _=>ℕ) (fixed ℕ) Transfer.Prog.empty d) k) j)
  (Forks d) (by
   obtain ⟨t,a,b,h,g⟩:=pair_rep_hy d k
   obtain ⟨r,c,e⟩:=(@Transfer.tr_std t Type ℕ).exists_rep j
   have q:=Transfer.Prog.models_push PUnit.{1} (fun _=>ℕ) (fixed ℕ) _ d _
     (fun i=>a (r i)) (@Transfer.Prog.models_empty r.stage) (h.reidx r)
   have w:=Transfer.Prog.models_push _ (fun _=>ℕ) (fixed ℕ) _ k _
     (fun i=>b (r i)) q (g.reidx r)
   exact Transfer.Prog.fits _ _ _ _ _ _
     (Transfer.Prog.models_push _ (fun _=>ℕ) (fixed ℕ) _ j _ c w e) (rep77 (h.reidx r)))
set_option synthInstance.maxSize 2048 in
instance:Nonempty (Fork d):=⟨pack d 0 0⟩
set_option synthInstance.maxSize 2048 in
instance:HFinite (Forks d):=by
 constructor
 obtain ⟨t,a,h⟩:=exists_rep_hy d
 exact Transfer.finish _ _ (Transfer.Prog.tr_readProp _ (fun r=>Finite r.2) _ _
  (Transfer.Prog.models_push PUnit.{1} (fun _=>Type) (fixed Type) _ (Forks d) _
   (fun i=>ForkStd (a i)) (@Transfer.Prog.models_empty t) (rep77 h)))
  (fun _=>(ForkStd.model _).1)
private lemma coordRep {t:ShelfModel.Stage} {a:Sample→ℕ} (h:Rep t d a)
  {u:Fork d} {v: ∀i,ForkStd (a i)} (hu:Rep t u v) (f: ∀n,ForkStd n→ℕ):
  Rep t (coord77 f u) (fun i=>f (a i) (v i)):=
 by
 unfold coord77
 exact rep_read _ _ _ _ _ _ _
  (models_push ((_:Unit)× ℕ) (fun r=>ForkStd r.2) (Forks d) _ u _ v
    (models_push Unit (fun _=>ℕ) (fixed ℕ) _ d _ a models_empty h) hu)
private lemma packRep {t:ShelfModel.Stage} {a b c:Sample→ℕ}
  {k j:Hy ℕ} (h:Rep t d a) (e:Rep t k b) (g:Rep t j c):
  Rep t (pack d k j) (fun i=>if l:b i≤a i∧c i<2^b i then
    (⟨b i,c i,l.1,l.2⟩:ForkStd (a i)) else ⟨0,0,by simp,by simp⟩):=by
 unfold pack
 exact rep_read _ _ _ _ _ _ _
  (models_push _ (fun _=>ℕ) (fixed ℕ) _ j _ c
    (models_push _ (fun _=>ℕ) (fixed ℕ) _ k _ b
     (models_push Unit (fun _=>ℕ) (fixed ℕ) _ d _ a models_empty h) e) g)
variable (u:Fork d)
set_option synthInstance.maxSize 2048 in
theorem le:u.k≤d:=by
 obtain ⟨t,a,h⟩:=exists_rep_hy d
 obtain ⟨r,v,w⟩:=(rep77 h).exists_rep u
 have k:=coordRep (h.reidx r) w (fun _ y=>y.k)
 have j:=coordRep (h.reidx r) w (fun _ y=>y.j)
 exact (ple k (h.reidx r)).mpr (Eventually.of_forall fun i=>(v i).le)
set_option synthInstance.maxSize 2048 in
theorem lt:u.j<2^u.k:=by
 obtain ⟨t,a,h⟩:=exists_rep_hy d
 obtain ⟨r,v,w⟩:=(rep77 h).exists_rep u
 have k:=coordRep (h.reidx r) w (fun _ y=>y.k)
 have j:=coordRep (h.reidx r) w (fun _ y=>y.j)
 exact (plt j (ppow (rep_std r.stage (2:ℕ)) k)).mpr (Eventually.of_forall fun i=>(v i).lt)
set_option synthInstance.maxSize 2048 in
def left:=pack d (u.k+1) u.j
set_option synthInstance.maxSize 2048 in
def right:=pack d (u.k+1) (u.j+2^u.k)
set_option synthInstance.maxSize 2048 in
theorem proj {k j:(NSA.fixed ℕ)} (a:k≤d) (b:j<2^k):
   (pack d k j).k=k∧(pack d k j).j=j:=by
 obtain ⟨t,x,y,z,h,g,e⟩:=reps3 d k j
 have r:=packRep h g e
 have w:=(ple g h).mp a
 have v:=(plt e (ppow (rep_std t (2:ℕ)) g)).mp b
 constructor
 · apply ((coordRep h r (fun _ u=>u.k)).eq_iff g).mpr
   filter_upwards [w,v] with i l p
   simp [l,p]
 · apply ((coordRep h r (fun _ u=>u.j)).eq_iff e).mpr
   filter_upwards [w,v] with i l p
   simp [l,p]
set_option synthInstance.maxSize 2048 in
@[simp] theorem eta:pack d u.k u.j=u:=by
 obtain ⟨t,a,h⟩:=exists_rep_hy d
 obtain ⟨r,v,w⟩:=(rep77 h).exists_rep u
 have k:=coordRep (h.reidx r) w (fun _ y=>y.k)
 have j:=coordRep (h.reidx r) w (fun _ y=>y.j)
 apply ((packRep (h.reidx r) k j).eq_iff w).mpr
 exact Eventually.of_forall fun i=>by simp [(v i).lt,(v i).le]
end Fork
open Filter ShelfModel Transfer
set_option synthInstance.maxSize 2048 in
theorem both_lt {k j:(NSA.fixed ℕ)} (h:j<2^k):
   j<2^(k+1)∧j+2^k<2^(k+1):=by
 obtain ⟨t,a,b,x,y⟩:=pair_rep_hy k j
 have r:=rep_std t (2:ℕ)
 have w:=ppow r x
 have g:=ppow r (pa x (po t))
 have l:=(plt y w).mp h
 constructor
 · apply (plt y g).mpr
   filter_upwards [l] with i e
   rw [pow_succ];omega
 · apply (plt (pa y w) g).mpr
   filter_upwards [l] with i e
   rw [pow_succ];omega
set_option synthInstance.maxSize 2048 in
theorem base_lt:(0:(NSA.fixed ℕ))<2^(0:(NSA.fixed ℕ)):=by
 apply (plt (pz .first) (ppow (rep_std .first (2:ℕ)) (pz .first))).mpr
 exact Eventually.of_forall fun _=>by simp
namespace Fork
variable (u:Fork d)
theorem coords (h:u.k<d):
  u.left.k=u.k+1∧u.right.k=u.k+1∧
  u.left.j=u.j∧u.right.j=u.j+2^u.k:=by
 obtain ⟨a,b,c⟩:u.k+1≤d∧u.j<2^(u.k+1)∧u.j+2^u.k<2^(u.k+1):=by
  exact ⟨hnat_lt.mp h,both_lt u.lt⟩
 exact ⟨(proj a b).1,(proj a c).1,(proj a b).2,(proj a c).2⟩
end Fork
open Filter ShelfModel Transfer
set_option synthInstance.maxSize 2048 in
theorem forks_card (d:(NSA.fixed ℕ)):
  (hcard (Forks d):(NSA.fixed ℝ))≤(d+1)*2^d:=by
 obtain ⟨t,a,h⟩:=exists_rep_hy d
 apply (ple (phnat (α:=ℝ) (rep_hcard (Fork.rep77 h)))
  (pm (pa (phnat (α:=ℝ) h) (po t)) (ppow (rep_std t (2:ℝ)) h))).mpr
 exact Eventually.of_forall fun i=>by exact_mod_cast (ForkStd.model (a i)).2
theorem cube_budget (a:d≤ full):
  (d:(NSA.fixed ℝ))≤ full∧(2:(NSA.fixed ℝ))^d≤Q 1200000:=by
 rw [Q_pow_two]
 refine ⟨hnatCast_le.mpr a,?_⟩
 obtain ⟨t,x,y,h,g⟩:=pair_rep_hy d full
 have q:=rep_std t (2:ℝ)
 apply (ple (ppow q h) (ppow q g)).mpr
 filter_upwards [(ple h g).mp a] with i e
 exact pow_le_pow_right₀ (by norm_num) e
set_option synthInstance.maxSize 2048 in
private lemma below77 {x y:Hy ℝ} (h:0≤x) (g:x≤y) (m:topS.Mod y):topS.Mod x:=by
 apply Grow.trans _ m
 apply Grow.of_abs_le
 rwa [abs_of_nonneg h,abs_of_nonneg (h.trans g)]
private lemma cost77:topS.Mod (Q 1200000):=
 below77 (Q_pos _).le (Q_strictMono.monotone (show 1200000≤1260000 by decide)) (QS_cmp 1260000).2
private lemma nn77 (x:Hy ℕ):0≤(x:Hy ℝ):=by
 obtain ⟨t,a,h⟩:=exists_rep_hy x
 exact (ple (pz t) (phnat h)).mpr (Eventually.of_forall fun _=>Nat.cast_nonneg _)
set_option synthInstance.maxSize 2048 in
theorem cube_mod (a:d≤ full):topS.Mod d:=by
 refine below77 (nn77 _) (le_trans ?_ (cube_budget a).2) cost77
 obtain ⟨t,x,h⟩:=exists_rep_hy d
 apply (ple (phnat (α:=ℝ) h) (ppow (rep_std t (2:ℝ)) h)).mpr
 exact Eventually.of_forall fun i=>by exact_mod_cast (Nat.lt_two_pow_self (n:=x i)).le
set_option synthInstance.maxSize 2048 in
theorem forks_small (a:d≤ full):topS.Small (Forks d):=by
 refine ⟨inferInstance,?_⟩
 have w:0≤(2:Hy ℝ)^d:=by
  obtain ⟨t,x,h⟩:=exists_rep_hy d
  exact (ple (pz t) (ppow (rep_std t (2:ℝ)) h)).mpr
   (Eventually.of_forall fun _=>pow_nonneg (by norm_num) _)
 exact below77 (nn77 _) (forks_card d)
  (((cube_mod a).add topS.mod_one).mul (below77 w (cube_budget a).2 cost77))
set_option synthInstance.maxSize 2048 in
theorem forks_test (a:d≤ full):Testable (Forks d):=by
 exact @Scale.Small.testable topS (Forks d) (forks_small a)
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack
variable {d:(NSA.fixed ℕ)} {A:Arena topS} {V:A.Obj}
open Filter NSA.Transfer.Prog
private lemma lk77:Legal (@Fork.k d):=
 legal_fun fun W _ h=>plot_read _ _ _ (plot_push _ _
  (plot_push _ _ (legal_auto empty W) (legal_auto d W)) h)
private lemma lj77:Legal (@Fork.j d):=
 legal_fun fun W _ h=>plot_read _ _ _ (plot_push _ _
  (plot_push _ _ (legal_auto empty W) (legal_auto d W)) h)
theorem Fork.bound (a:d≤ full)
   (f:Fork d→topS.R) (lf:Legal f) {b:topS.R}
   (base: ∀u,u.k=d→f u≤b)
   (step: ∀u,u.k<d→f u≤ max (f u.left) (f u.right))
   (u:Fork d):f u≤b:=by
 have:=forks_test a
 apply rankDescent (p:=fun _=>True) (r:=fun v:Fork d=> -(v.k:(NSA.fixed ℝ)))
   (legal_fun fun W _ _=>legal_auto True W) (legal_fun fun _ _ v=>Lift.plot_map (fun x:ℝ=> -x) (Lift.plot_map (fun n:ℕ=>(n:ℝ)) (lk77.map v))) (fun v _=>(cube_mod ((Fork.le v).trans a)).neg)
   lf _ u trivial
 intro v _ h
 change Fork d at v
 have l:v.k<d:=lt_of_le_of_ne v.le (fun e=>h.not_ge (base v e))
 have low (w:Fork d) (e:w.k=v.k+1):
    topS.res (-(w.k:(NSA.fixed ℝ)))< topS.res (-(v.k:(NSA.fixed ℝ))):=by
   rw [e,hnatCast_add,hnatCast_one,Scale.res_neg,Scale.res_neg,
    Scale.res_add (cube_mod (v.le.trans a)) topS.mod_one,Scale.res_one]
   nlinarith
 rcases le_max_iff.mp (step v l) with h | h
 · exact ⟨_,trivial,low _ (v.coords l).1,h⟩
 · exact ⟨_,trivial,low _ (v.coords l).2.1,h⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem cube_bound (a:d≤ full) (f:(NSA.fixed ℕ)→(NSA.fixed ℕ)→topS.R)
   (lf:Legal f) {b}
   (base: ∀j,j<2^d→f d j≤b)
   (step: ∀k j,k<d→j<2^k→
     f k j≤ max (f (k+1) j) (f (k+1) (j+2^k)))
   {k j} (hk:k≤d) (hj:j<2^k):f k j≤b:=by
 let v:=Fork.pack d k j
 rw [show k=v.k from (Fork.proj hk hj).1.symm,show j=v.j from (Fork.proj hk hj).2.symm]
 apply Fork.bound a (fun u=>f u.k u.j) (legal_fun fun _ _ h=>(lf.map (lk77.map h)).app (lj77.map h))
 · intro u hu;rw [hu];exact base _ (by simpa only [hu] using u.lt)
 · intro u hu;obtain ⟨h,l,m,n⟩:=u.coords hu
   rw [h,l,m,n];exact step _ _ hu u.lt
open Arena.Pt
variable {f g:(NSA.fixed ℕ)→V.Pt} {x y:V.Pt}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem Fired.d_bound (a:d≤ full) (hx:Fired d f x) (hy:Fired d g y)
   {b} (h: ∀j<2^d,(f j).d (g j)≤b):x.d y≤b:=by
 obtain ⟨u,B,rfl,X⟩:=hx;obtain ⟨v,C,rfl,Y⟩:=hy
 have lu:=B.legal;have lv:=C.legal
 refine cube_bound a (fun k j=>(u k j).d (v k j)) (legal_fun fun _ _ k=>plot_fun fun _ r _ j=>((Arena.Pt.legal_d.app (legal_auto V)).map ((lu.map (k.reindex r)).app j)).app ((lv.map (k.reindex r)).app j)) ?_ ?_
   (by obtain ⟨t,x,h⟩:=exists_rep_hy d;exact (ple (pz t) h).mpr (Eventually.of_forall fun _=>Nat.zero_le _)) base_lt
 · intro j hj;rw [X _ hj,Y _ hj];exact h _ hj
 · intro k j hk hj;rw [B.step hk hj,C.step hk hj]
   refine (d_seg_diag _ _ _ _ (by norm_num) (by norm_num)).trans ?_
   have half (x y:topS.R):(1-1/2)*x+(1/2)*y≤ max x y:=by
     linarith only [le_max_left x y,le_max_right x y]
   exact half _ _
open Classical in
set_option synthInstance.maxSize 2048 in
def bake (d:(NSA.fixed ℕ)) (f:(NSA.fixed ℕ)→V.Pt):=
 if h:d≤ full∧ ∃x,Fired d f x then h.2.choose else (0:V.Pt)
set_option synthInstance.maxSize 2048 in
theorem Fired.bake (a:d≤ full) (hx:Fired d f x):bake d f=x:=by
 rw [Ramp.bake,dite_eq_left (show d≤ full∧ ∃y,Fired d f y from ⟨a,x,hx⟩),←d_eq_zero]
 exact le_antisymm (Fired.d_bound a (Exists.choose_spec _) hx (by simp)) (d_nonneg ..)
set_option synthInstance.maxSize 2048 in
theorem bake_long (a: ¬d≤ full):bake d f=0:=by simp [bake,a]
set_option synthInstance.maxSize 2048 in
theorem bake_const (a:d≤ full) (x:V.Pt):bake d (fun _=>x)=x:=
 Fired.bake a ⟨fun _ _=>x,⟨legal_fun fun _ _ _=>plot_fun fun W _ _ _=>legal_auto x W,by simp⟩,rfl,fun _ _=>rfl⟩
set_option synthInstance.maxSize 2048 in
@[simp] theorem bake_zero:bake (V:=V) d (fun _=>0)=0:=by
 by_cases a:d≤ full
 · exact bake_const a _
 · exact bake_long a
end OAI.NumberTheory.RankCircuits.Ramp
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open VF OAI.NumberTheory.RankCircuits.HX.Obj
set_option synthInstance.maxSize 2048 in
theorem share_compl {p:HPrime} {a b} (r:SliceOK p a b) (G:Scale):
  G.res (share p b (a*p.num))=1-G.res (share p a b):=by
 rw [eq_sub_iff_add_eq',←Scale.res_add (r.share_mod _) (r.compl.share_mod _),
  (SliceOK.shell p r.1).add r.pos,SliceOK.share_shell p r.1,Scale.res_one]
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {p:HPrime} (hp:z.Has p) {x a b:(fixed ℝ)}
include u hp
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
theorem small_heat (hx:z.Slim x) (r:SliceOK p a b) (short:b≤2*a)
   {h} (h₀:0<h) (h₁:h≤1) (hh:0<z.G.res h):
   z.heat p x (z.bind U p x) a b/z.B+
     z.heat p 1 ((z.bind U p 1).roll (z.B-z.G.res h)) a b/z.G.res h≤
     (z.mass U*z.G.res (x+1+h))*z.G.res (share p a b):=by
 have dg:z.d≤z.G:=(B35.gap z.gaps_d.2 z.on_r.2).trans z.rG.le
 have hwx:=z.slim_width hx
 have hy:z.Width (x+1):=⟨add_nonneg hwx.1 zero_le_one,hwx.2.add z.d.mod_one⟩
 have one:z.Width 1:=⟨zero_le_one,z.d.mod_one⟩
 let w:=x+1+h
 have hw:z.Width w:=⟨add_nonneg hy.1 h₀.le,hy.2.add (z.d.mod_one.of_between h₀.le h₁)⟩
 have wm:=hw.2.mono dg
 have hm:=B35.unit z.G h₀.le h₁
 have lo:2≤z.ledge:=(z.basic.mid (z.basic.mid z.bigger)).two_le
 have ll:z.ledge≤z.loft:=(Scale.v_strictMono (show z.basic.mid (z.basic.mid z.bigger)<z.basic.mid z.bigger from z.ledge_gaps.2.2.2)).le
 have cut:w≤z.ledge^2:=by
   unfold w
   nlinarith only [hx.2,h₁,lo]
 rcases r.2.1.eq_or_lt with rfl|lt
 · rw [z.heat_zero hp hwx _ r.1,z.heat_zero hp one _ r.1,zero_div,zero_div,add_zero]
   exact mul_nonneg (mul_nonneg (z.mass_nonneg U) (B35.nonneg wm hw.1))
     (B35.nonneg (r.share_mod z.G) r.share_nonneg)
 obtain ⟨k,s,sa,sb,bnd,ex,e,mu⟩:=
   z.recenter hp r lt short (w:=w) (add_pos_of_nonneg_of_pos hy.1 h₀) cut
 obtain ⟨m,D,di,df,cap,d⟩:=
   u.capacity hp ex e hw (cut.trans (pow_le_pow_left₀ (by linarith only [lo]) ll 2))
 let f y:=(z.arc p y a b).comp (z.cut p w y)
 have xw:x≤w:=by unfold w;linarith only [h₀]
 have yw:x+1≤w:=by unfold w;linarith only [h₀]
 have bp2:0<z.bar:=z.gaps.2.2.1
 have bb:1≤z.bar:=one_le_two.trans ((B35.far (B35.twoMod z.u) z.gaps.2.1 bp2).le)
 have bgap:z.bar*s.b≤1/2:=by
   have p₂:0<2*z.bar:=mul_pos zero_lt_two bp2
   rw [←one_div,le_div_iff₀ p₂] at bnd
   linarith only [bnd]
 have bg:s.b≤1/2:=(le_mul_of_one_le_left s.b_pos.le bb).trans bgap
 have dx:D≤(f x).ker:=by
   have m:=B35.unit z.G (mul_nonneg bp2.le s.b_pos.le) (by linarith only [bgap])
   have j:=d x z.bar hwx xw bp2.le le_rfl (by
     unfold w
     have xg:=hwx.2.mono dg
     rw [Scale.res_add xg m,Scale.res_add (hy.2.mono dg) hm,Scale.res_add xg z.G.mod_one,Scale.res_one]
     have a:=B35.res m z.G.mod_one (by linarith only [bgap])
     rw [Scale.res_one] at a
     linarith only [a,hh])
   rw [sa,sb,z.arc_shift hp hwx r.1,
     show z.G.res z.bar=z.B by rfl,
     (z.free_Vy_dim hp _).kill,Hom.image_le] at j
   exact j
 have dy:(f (x+1)).image D≤(z.Vy (x+1) p).rollKer (z.B-z.G.res h):=by
   have half:=mul_le_mul_of_nonneg_left bg h₀.le
   have m:=B35.unit z.G (mul_nonneg h₀.le s.b_pos.le) (by linarith only [half,h₁])
   have j:=d (x+1) h hy yw h₀.le (h₁.trans bb) (by
     unfold w
     rw [Scale.res_add (hy.2.mono dg) m,Scale.res_add (hy.2.mono dg) hm]
     have a:=B35.res (m.add m) hm (by linarith only [half])
     rw [Scale.res_add m m] at a
     linarith only [a,hh])
   rwa [sa,sb,z.arc_shift hp hy r.1,(z.free_Vy_dim hp _).im] at j
 have bp:=z.B_pos
 have j:=twin_bound hh (B35.res hm (z.gaps.2.2.2.1.mono z.rG.le) (h₁.trans bb)) di df (u.free_bind hp hw).kill dx dy
 rw [(u.free_bind hp hw).dim,mul_div_cancel_left₀ _ bp.ne'] at j
 have l:=j.trans cap
 rw [mu,Scale.res_mul wm (r.share_mod z.G), ←mul_assoc] at l
 refine le_trans (add_le_add ?_ ?_) l
 · unfold Plates.heat f
   rw [Hom.image_comp,u.cut hp hwx hw (B35.le xw)]
 exact div_le_div_of_nonneg_right (u.second_reading hp hwx hw yw r.1 b _) hh.le
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem twin_heat (hx:z.Slim x) (r:SliceOK p a b)
   {h:z.G.R} (h₀:0<h) (h₁:h<1):
   z.heat p x (z.bind U p x) a b/z.B+
     z.heat p 1 ((z.bind U p 1).roll (z.B-h)) a b/h≤
     (z.mass U*(z.G.res x+1+h))*z.G.res (share p a b):=by
 have dg:z.d≤z.G:=(B35.gap z.gaps_d.2 z.on_r.2).trans z.rG.le
 have hwx:=z.slim_width hx
 have one:z.Width 1:=⟨zero_le_one,z.d.mod_one⟩
 let f a b:=z.heat p x (z.bind U p x) a b/z.B+
   z.heat p 1 ((z.bind U p 1).roll (z.B-h)) a b/h
 refine spiral_res (f:=f) (z.small_num hp) ?_ ?_ ?_ r
 · unfold f
   simp only [div_eq_mul_inv]
   refine legal_fun fun _ _ a=>plot_fun fun I u _ b=> ?_
   have l:=z.legal_heat.map (legal_auto p I)
   have d:=(((l.app (legal_all x).plot).app (legal_all (z.bind U p x)).plot).app (a.reindex u)).app b
   have e:=(((l.app (legal_all (1:Hy ℝ)).plot).app
     (legal_all ((z.bind U p 1).roll (z.B-h))).plot).app (a.reindex u)).app b
   exact (Scale.legal_add.map ((Scale.legal_mul.map d).app (legal_all z.B⁻¹).plot)).app
     ((Scale.legal_mul.map e).app (legal_all h⁻¹).plot)
 · intro a b c r ab bc
   unfold f
   rw [add_add_add_comm _ _ (_/_) (_/_), ←add_div, ←add_div]
   exact add_le_add
     (div_le_div_of_nonneg_right (z.heat_add hp hwx _ r ab bc) z.B_pos.le)
     (div_le_div_of_nonneg_right (z.heat_add hp one _ r ab bc) h₀.le)
 · intro a b r s
   have j:=u.small_heat hp hx r s (h:=h.val)
     (by simpa only [Scale.R.val_zero] using (Scale.R.val_lt.mpr h₀))
     (by simpa only [Scale.R.val_one] using (Scale.R.val_le.mpr h₁.le)) (by rwa [Scale.res_val])
   rw [Scale.res_val,show z.G.res (x+1+h.val)=z.G.res x+1+h by
     rw [Scale.res_add ((hwx.2.mono dg).add z.G.mod_one) h.mod,
      Scale.res_add (hwx.2.mono dg) z.G.mod_one,Scale.res_one,Scale.res_val]] at j
   exact j
set_option synthInstance.maxSize 2048 in
omit u hp in
private theorem strip {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {a b m:K} (m₀:0≤ m) (h: ∀x:K,0<x→x<1→a≤b+x*m):a≤b:=by
 by_contra! ba
 obtain ⟨x,x₀,hx⟩:=exists_between (show (0:K)< min 1 ((a-b)/(m+1)) from
  lt_min zero_lt_one (div_pos (sub_pos.mpr ba) (by linarith)))
 rw [lt_min_iff,lt_div_iff₀ (by linarith:0< m+1)] at hx
 linarith [h x x₀ hx.1]
set_option synthInstance.maxSize 2048 in
theorem heat_bound (hx:z.Slim x) (r:SliceOK p a b):
  z.heat p x (z.bind U p x) a b≤
   z.B*(z.mass U*z.G.res x)*z.G.res (share p a b):=by
 rw [mul_assoc,←div_le_iff₀' z.B_pos]
 apply strip (z.mass_nonneg U)
 intro h h₀ h₁
 let c:=a*p.num
 let T:=(z.bind U p 1).roll (z.B-h)
 have hb:h≤z.B:=h₁.le.trans (by
  rw [←Scale.res_one (G:=z.G)]
  exact B35.res z.G.mod_one (z.on_r.2.mono z.rG.le)
   (one_le_two.trans (B35.far (B35.twoMod z.u) z.gaps.2.1 z.gaps.2.2.1).le))
 have one:z.Width 1:=⟨zero_le_one,z.d.mod_one⟩
 have d:T.dim/h=z.mass U:=by
  unfold T
  rw [(u.free_bind hp one).dim_roll,max_eq_left (sub_nonneg.mpr hb),
   sub_sub_cancel,max_eq_left h₀.le,Scale.res_one,mul_one,mul_div_cancel_left₀ _ h₀.ne']
 have both:z.mass U≤z.heat p 1 T a b/h+z.heat p 1 T b c/h:=by
  rw [←d,←add_div]
  exact div_le_div_of_nonneg_right (z.heat_compl hp one T r) h₀.le
 have base:=u.twin_heat hp (show z.Slim 0 from ⟨le_rfl,zero_le_one.trans z.ledge_gaps.1.le⟩) r.compl h₀ h₁
 rw [Scale.res_zero,share_compl r] at base
 have nn:0≤z.heat p 0 (z.bind U p 0) b c/z.B:=
  div_nonneg (Sub.dim_nonneg _) z.B_pos.le
 unfold T c at*
 linarith [u.twin_heat hp hx r h₀ h₁]
set_option synthInstance.maxSize 2048 in
theorem heat_eq (hx:z.Slim x) (r:SliceOK p a b):
  z.heat p x (z.bind U p x) a b=
   z.B*(z.mass U*z.G.res x)*z.G.res (share p a b):=by
 apply le_antisymm (u.heat_bound hp hx r)
 have l:=u.heat_bound hp hx r.compl
 rw [share_compl r] at l
 have w:=z.slim_width hx
 have e:=z.heat_compl hp w (z.bind U p x) r
 rw [(u.free_bind hp w).dim] at e
 linarith
set_option synthInstance.maxSize 2048 in
theorem arc (hx:z.Slim x) (ha:0<a) (b):
   (z.arc p x a b).image (z.bind U p x)≤z.bind U p x:=by
 have w:=z.slim_width hx
 have f:=z.arc_on hp w ha
 rcases le_total b a with ba|ab
 · rw [f.of_le ba,Hom.image_le]
   intro _ _ _
   simp
 rcases le_total (a*p.num) b with cb|bc
 · rw [f.of_ge cb,image_identity]
 have r:SliceOK p a b:=⟨ha,ab,bc⟩
 rw [←Sub.leak_eq_zero,(f.proj b).leak, ←f.right,
   ←RadialView.slice,z.arc_step hp w ha ab bc le_rfl,
   ←Plates.heat, ←Plates.heat,u.heat_eq hp hx r,u.heat_eq hp hx r.compl,
   share_compl r,(u.free_bind hp w).dim]
 ring
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open VF
private lemma seatCast40:((0:Hy ℕ):Hy ℤ)=0:=hnatCast_zero
namespace Params
variable (z:Params)
set_option synthInstance.maxSize 2048 in
theorem zero_seat:z.Seat 0:=by
 rw [Seat,seatCast40]
 rw [load_zero]
 exact z.d.mod_zero
set_option synthInstance.maxSize 2048 in
theorem unwind_seat_zero (p m):z.unwind p 0 m= m:=by
 rw [unwind,seatCast40]
 simp [Mode.twist_zero]
set_option synthInstance.maxSize 2048 in
theorem wide_floor:z.Wide z.floorWide:=by
 have h:z.u.mid z.basic<z.d:=z.gaps_floorWide.2.2
 exact ⟨⟨zero_le_one.trans z.gaps_floorWide.1.le,Scale.le_def.mp h.le⟩,le_rfl⟩
end Params
namespace Plates
section
variable {plain:Bool} (z:Plates plain)
variable [Pages z]
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
set_option synthInstance.maxSize 2048 in
theorem double_one:z.ver₂ s p 1=Hom.id _:=by
 have hw:=z.wide_floor
 have e:=z.ey₂_vy₂ hs hp hw.1.diag
 rw [z.vy₂_one hp hw.1,Hom.comp_id] at e
 apply Hom.ext;intro y
 obtain ⟨x,rfl⟩:=(z.ey₂_wide hs hp hw).1 y
 simpa using (Hom.congr e x).symm
set_option synthInstance.maxSize 2048 in
theorem wrap_pour {q} (hq:z.Seat q) (m):Wrap (z.pour s p q m) z.B:=
 ⟨z.pour_surj hs hp hq m,z.roll_le_tray hs hp hq m,z.pour_ker hs hp hq m⟩
set_option synthInstance.maxSize 2048 in
theorem tray_base:z.tray s p 0 .canon=(z.Y₂ s p).rollIm (z.B/2):=by
 simpa only [Params.unwind_seat_zero] using z.tray_unwind hs hp z.zero_seat
set_option synthInstance.maxSize 2048 in
theorem mount_ey {x} (hx:z.Width x):
  Mounts (z.ey₂ s p x) (z.ey s p x) (z.slice x p) (z.pour s p 0 .canon):=by
 have h:=z.pour_ey hs hp z.zero_seat hx
 rwa [seatCast40,z.powMat_zero,
  z.double_one hs hp,Hom.id_comp] at h
set_option synthInstance.maxSize 2048 in
theorem dim_eye_arc {x} (hx:z.Width x) (e:s.t*p.log=x)
  {T} (t:T≤(z.arc p x s.a s.b).range):
  ((z.ey s p x).image T).dim=T.dim:=by
 have i:=((z.ey_arc_surj hs hp hx e).range)
 rw [Hom.range,Hom.image_comp,Hom.image_top] at i
 have d:=(z.ey s p x).dim_inf_ker_add_image (z.arc p x s.a s.b).range
 have f:=z.arc_free_mass hp hx s.a_pos s.lt.le (slot_slice p s).2.2
 rw [show x*(hlog (s.b/s.a)/p.log)= s.mu from e ▸ slot_share p s] at f
 rw [i,f.dim,Obj.Sub.dim_top,(z.free_Y_mass hs hp z.valid_canon).dim] at d
 apply sub_eq_zero.mp
 linarith [Obj.Sub.dim_mono (inf_le_inf t (le_refl (z.ey s p x).ker)),
  (T⊓(z.ey s p x).ker).dim_nonneg,(z.ey s p x).dim_inf_ker_add_image T]
end
variable (z:Plates true)
set_option synthInstance.maxSize 2048 in
def knot₂ (U:z.C.Zone z.w) (s p):=
 (z.ey₂ s p z.floorWide).image (z.bind₂ U p z.floorWide)
set_option synthInstance.maxSize 2048 in
def knot (U:z.C.Zone z.w) (s p m):=
 drip (z.pour s p 0 m) (z.knot₂ U s p)
set_option synthInstance.maxSize 2048 in
theorem legal_knot₂:Legal z.knot₂:=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun I u _ c=>?_
 have x:=legal_auto z.floorWide I
 have e:=((z.legal_ey₂.map (b.reindex u)).app c).app x
 have w:=((z.legal_bind₂.map ((a.reindex r).reindex u)).app c).app x
 exact (((Hom.legal_image.map ((z.legal_V₂.map x).app c)).app
  ((z.legal_Y₂.map (b.reindex u)).app c)).app e).app w
set_option synthInstance.maxSize 2048 in
theorem legal_knot:Legal z.knot:=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ c=>plot_fun fun I v _ d=>?_
 have x:=((b.reindex u).reindex v)
 have y:=c.reindex v
 have n:=legal_auto (0:Hy ℕ) I
 have q:=(((z.legal_tray.map x).app y).app n).app d
 have f:=(((z.legal_pour.map x).app y).app n).app d
 have h:=((z.legal_knot₂.map (((a.reindex r).reindex u).reindex v)).app x).app y
 exact ((((legal_drip.map ((z.legal_Y₂.map x).app y)).app
  (((z.legal_Y.map x).app y).app d)).app q).app f).app h
set_option synthInstance.maxSize 2048 in
theorem knot₂_mono {U V} (h:U≤V) (s p):
  z.knot₂ U s p≤z.knot₂ V s p:=
 Hom.image_mono _ (z.bind₂_mono h ..)
set_option synthInstance.maxSize 2048 in
theorem knot_mono {U V} (h:U≤V) (s p m):
  z.knot U s p m≤z.knot V s p m:=
 drip_mono _ (z.knot₂_mono h ..)
end Plates
open OAI.NumberTheory.RankCircuits.HX.Obj
private lemma height40 {z:Plates true} {s:Slot} {p:HPrime}
  (hs:z.Live s) (hp:z.Has p):s.t*p.log≤z.floorWide:=by
 let g:=z.u.mid (z.u.mid z.basic)
 have l:z.u< g:=z.gaps_slotCap.2.1
 have h:g<z.u.mid z.basic:=z.gaps_slotCap.2.2
 have a:g.Mod z.slotCap:=Scale.le_def.mp (le_refl g)
 have b:=(a.of_between s.t_pos.le hs.2.2).mul ((z.log_mod p hp).mono l.le)
 have u:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt
  (Grow.trans_much b (Scale.lt_def.mp h))
 exact (le_abs_self _).trans (u.le.trans (abs_of_pos (zero_lt_one.trans z.gaps_floorWide.1)).le)
private lemma slim40 {z:Plates true} {s:Slot} {p:HPrime}
  (hs:z.Live s) (hp:z.Has p):z.Slim (s.t*p.log):=by
 have l:z.u.mid z.basic<z.basic:=z.ledge_gaps.2.1
 have h:z.basic<z.basic.mid (z.basic.mid z.bigger):=z.ledge_gaps.2.2.1
 exact ⟨(mul_pos s.t_pos p.log_pos).le,(height40 hs hp).trans (Scale.v_strictMono (l.trans h)).le⟩
private lemma down40 (z:Plates true):z.d<z.G:=by
 have e:z.d<z.r:=by
  by_contra! l
  exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
 exact e.trans z.rG
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
set_option synthInstance.maxSize 2048 in
theorem dim_eye {x} (hx:z.Width x):
  ((z.ey s p x).image (z.bind U p x)).dim=
   (((z.ey₂ s p x).image (z.bind₂ U p x)).roll z.B).dim:=
 dim_crop (z.mount_ey hs hp hx) (z.wrap_pour hs hp z.zero_seat _)
  (z.free_V₂_dim hp _) (z.free_Y₂_mass hs hp)
  (half_pos z.B_pos).le (half_lt_self z.B_pos).le rfl
  (z.tray_base hs hp) (u.free_bind₂ hp hx)
set_option synthInstance.maxSize 2048 in
theorem dim_eye_arc {x} (e:s.t*p.log=x):
  ((z.ey s p x).image ((z.arc p x s.a s.b).image (z.bind U p x))).dim=
   z.B*(z.mass U*z.G.res s.mu):=by
 have slim:z.Slim x:=e ▸ slim40 hs hp
 have hx:=z.slim_width slim
 rw [z.dim_eye_arc hs hp hx e (Hom.image_le_range ..), ←Plates.heat,
  u.heat_eq hp slim (slot_slice p s)]
 rw [←slot_share p s,e,Scale.res_mul (hx.2.mono (down40 z).le) ((slot_slice p s).share_mod _)]
 ring
set_option synthInstance.maxSize 2048 in
theorem ey₂_mono {x y} (hx:z.Width x) (hy:z.Width y) (h:(pinLE z.sharp.v x y)):
  (z.ey₂ s p x).image (z.bind₂ U p x)≤(z.ey₂ s p y).image (z.bind₂ U p y):=by
 have i:=(z.ey₂ s p y).image_mono (u.vy₂ hp (hx.pass hy h))
 rwa [←Hom.image_comp,z.ey₂_vy₂ hs hp (hx.pass hy h),z.double_one hs hp,Hom.id_comp] at i
set_option synthInstance.maxSize 2048 in
theorem kernel_eye {x} (hx:z.Wide x):
  z.bind₂ U p x⊓(z.ey₂ s p x).ker=
   z.onDouble p (z.restrict U x⊓(z.ev s x).ker)∧
  ((z.ey₂ s p x).image (z.bind₂ U p x)).Free (2*z.B) (z.mass U*z.G.res s.mu):=by
 let J:=(z.ey₂ s p x).image (z.bind₂ U p x)
 have b:=z.B_pos
 have lower:2*z.B*(z.mass U*z.G.res s.mu)≤J.dim:=by
  have slim:z.Slim (s.t*p.log):=slim40 hs hp
  have hw:=z.slim_width slim
  have i:z.B*(z.mass U*z.G.res s.mu)≤(J.roll z.B).dim:=by
   rw [←u.dim_eye_arc hs hp rfl]
   apply le_trans (Sub.dim_mono (Hom.image_mono _ (u.arc hp slim s.a_pos s.b)))
   rw [u.dim_eye hs hp hw]
   exact Sub.dim_mono (Sub.roll_mono _ (u.ey₂_mono hs hp hw hx.width (AlmostLE.of_le ((height40 hs hp).trans hx.2))))
  have k:J.roll (2*z.B)= ⊥ :=
   bot_unique ((Sub.roll_le_rollIm ..).trans (z.free_Y₂_mass hs hp).kill.le)
  have pos:0<2*z.B:=by linarith
  have c:=Sub.roll_chord k (mul_div_cancel₀ J.dim pos.ne').symm b.le (by linarith)
  rw [show 2*z.B-z.B=z.B by ring, ←mul_div_assoc,le_div_iff₀ pos] at c
  apply le_of_mul_le_mul_left _ b
  linarith [mul_le_mul_of_nonneg_right i pos.le]
 have incl:z.onDouble p (z.restrict U x⊓(z.ev s x).ker)≤
   z.bind₂ U p x⊓(z.ey₂ s p x).ker:=by
  apply le_inf (z.onDouble_mono p inf_le_left)
  rw [←Sub.zone_le,z.zone_onDouble,(z.ey₂_wide hs hp hx).2]
  exact z.Q.red_mono _ (Sub.zone_le.mpr inf_le_right)
 have d:=(z.ev s x).dim_inf_ker_add_image (z.restrict U x)
 rw [u.ev_eq hs hx.width (AlmostLE.of_le (hs.lt.le.trans hx.2)),u.dim_restrict hx.width,u.dim_restrict hs.mu] at d
 have eq:=(Sub.eq_of_le_of_dim_ge incl (by
  rw [(z.free_onDouble hp _).dim]
  have w:=(z.ey₂ s p x).dim_inf_ker_add_image (z.bind₂ U p x)
  rw [(u.free_bind₂ hp hx.width).dim, ←d,mul_add] at w
  unfold J at lower
  linarith only [w,lower])).symm
 refine ⟨eq,?_⟩
 have k:=z.free_onDouble hp (z.restrict U x⊓(z.ev s x).ker)
 rw [←eq] at k
 have j:=(u.free_bind₂ hp hx.width).image _ k
 rwa [←d,add_sub_cancel_left] at j
set_option synthInstance.maxSize 2048 in
theorem free_knot₂:
  (z.knot₂ U s p).Free (2*z.B) (z.mass U*z.G.res s.mu):=
 (u.kernel_eye hs hp z.wide_floor).2
set_option synthInstance.maxSize 2048 in
theorem free_knot (m):
  (z.knot U s p m).Free z.B (z.mass U*z.G.res s.mu):=
 (z.wrap_pour hs hp z.zero_seat m).free_drip (z.free_Y₂_mass hs hp) (u.free_knot₂ hs hp)
set_option synthInstance.maxSize 2048 in
theorem ey₂_eq {x} (hx:z.Wide x):
  (z.ey₂ s p x).image (z.bind₂ U p x)=z.knot₂ U s p:=by
 symm
 apply Sub.eq_of_le_of_dim_ge (u.ey₂_mono hs hp z.wide_floor.width hx.width (AlmostLE.of_le hx.2))
 rw [(u.kernel_eye hs hp hx).2.dim,(u.kernel_eye hs hp z.wide_floor).2.dim]
set_option synthInstance.maxSize 2048 in
theorem ey₂ {x} (hx:z.Width x):
   (z.ey₂ s p x).image (z.bind₂ U p x)≤z.knot₂ U s p:=by
 rcases le_total x z.floorWide with h|h
 · exact u.ey₂_mono hs hp hx z.wide_floor.width (AlmostLE.of_le h)
 exact (u.ey₂_eq hs hp ⟨hx,h⟩).le
set_option synthInstance.maxSize 2048 in
theorem ey {x} (hx:z.Width x):
  (z.ey s p x).image (z.bind U p x)≤z.knot U s p .canon:=
 (z.mount_ey hs hp hx).drip_le (u.ey₂ hs hp hx)
set_option synthInstance.maxSize 2048 in
theorem ey_arc {x} (e:s.t*p.log=x):
  (z.ey s p x).image ((z.arc p x s.a s.b).image (z.bind U p x))=
   z.knot U s p .canon:=by
 have slim:z.Slim x:=e ▸ slim40 hs hp
 apply Sub.eq_of_le_of_dim_ge ((Hom.image_mono _
  (u.arc hp slim s.a_pos s.b)).trans (u.ey hs hp (z.slim_width slim)))
 rw [u.dim_eye_arc hs hp e,(u.free_knot hs hp _).dim]
set_option synthInstance.maxSize 2048 in
theorem ey_eq {x} (hx:z.Width x) (h:(pinLE z.sharp.v (s.t*p.log) x)):
  (z.ey s p x).image (z.bind U p x)=z.knot U s p .canon:=by
 apply Sub.eq_of_le_of_dim_ge (u.ey hs hp hx)
 have hw:=z.slim_width (slim40 hs hp)
 rw [←u.ey_arc hs hp rfl]
 apply le_trans (Sub.dim_mono (Hom.image_mono _ (u.arc hp (slim40 hs hp) s.a_pos s.b)))
 rw [u.dim_eye hs hp hx,u.dim_eye hs hp hw]
 exact Sub.dim_mono (Sub.roll_mono _ (u.ey₂_mono hs hp hw hx h))
set_option synthInstance.maxSize 2048 in
theorem res₂ {t} (ht:t≤ s):
  (z.res₂ s t p).image (z.knot₂ U s p)=z.knot₂ U t p:=by
 unfold Plates.knot₂
 rw [←Hom.image_comp,z.res₂_ey₂ hs ht hp z.wide_floor.width]
set_option synthInstance.maxSize 2048 in
theorem resY {t m} (ht:t≤ s) (hm:z.Valid m):
  (z.resY s t p m).image (z.knot U s p m)≤z.knot U t p m:=
 (z.pour_res hs ht hp z.zero_seat hm).drip_le (u.res₂ hs hp ht).le
set_option synthInstance.maxSize 2048 in
theorem ver₂_short {A} (ha:z.OK A) (small:z.d.Mod (z.ht A)):
  (z.ver₂ s p A).image (z.knot₂ U s p)≤z.knot₂ U s p:=by
 have hy:z.Width (z.floorWide+z.ht A):=⟨add_nonneg z.wide_floor.1.1 (z.ht_nonneg _),z.wide_floor.1.2.add small⟩
 have i:z.Pass z.floorWide _ A:=⟨z.wide_floor.width,hy,ha,AlmostLE.of_le le_rfl⟩
 unfold Plates.knot₂
 rw [←Hom.image_comp, ←z.ey₂_vy₂ hs hp i,Hom.image_comp]
 exact (Hom.image_mono _ (u.vy₂ hp i)).trans (u.ey₂ hs hp hy)
set_option synthInstance.maxSize 2048 in
open NSA.Pin21 hiding im ad ask in
open NSA.Pin25 in
theorem drip_pour {q m} (hq:z.Seat q) (hm:z.Valid m):
   drip (z.pour s p q m) (z.knot₂ U s p)=z.knot U s p m:=by
 symm
 apply Sub.eq_of_le_of_dim_ge
 · have e:=z.pour_more hs hp z.zero_seat hq hm (by refine (NSA.Pin25.ask (NSA.Pin25.ad NSA.Pin25.sx q) _).use ?_;rintro ⟨_,q⟩;exact Nat.zero_le _)
   rw [seatCast40,sub_zero] at e
   rw [←image_identity (z.knot U s p m)]
   exact e.drip_le (u.ver₂_short hs hp (z.ok_powMat z.q q) ((z.fare29 z.q_mem hq).of_between (z.ht_nonneg _) (z.ht_powMat z.q q)))
 · rw [((z.wrap_pour hs hp hq m).free_drip (z.free_Y₂_mass hs hp) (u.free_knot₂ hs hp)).dim,
    (u.free_knot hs hp m).dim]
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ}
set_option synthInstance.maxSize 2048 in
structure Reed (s:Slot) {X:Slot→C.Obj}
  (r: ∀t,(OAI.NumberTheory.RankCircuits.HX.Hom (X s) (X t))) (p: ∀t,RadialView (X t))
  (u: ∀t,(X t).Sub) (m:G.R):Prop where
 mod:s.Mod G
 radial {t}:t.Carve s→(p t).On t.a t.b
 comm {t}:t.Carve s→ ∀x,(r t).comp (p s x)=(p t x).comp (r t)
 surj {t}:t.Carve s→(r t).Surjective
 rank {t}:t.Carve s→((p s).slice t.a t.b).rank=(X t).dim
 preserves {t}:t.Carve s→(r t).image (u s)≤u t
 dim {t}:t.Carve s→(u t).dim= m*G.res t.mu
namespace Reed
variable {s:Slot} {X:Slot→C.Obj}
 {r: ∀t,(OAI.NumberTheory.RankCircuits.HX.Hom (X s) (X t))} {p: ∀t,RadialView (X t)}
 {u: ∀t,(X t).Sub} {m:G.R}
 (h:Reed s r p u m)
include h
set_option synthInstance.maxSize 2048 in
theorem base:(p s).On s.a s.b:=h.radial (.refl _)
set_option synthInstance.maxSize 2048 in
theorem ker {t:Slot} (ht:t.Carve s):(r t).ker=((p s).slice t.a t.b).ker:=by
 symm
 apply Sub.eq_of_le_of_dim_ge
 · intro _ x i
   rw [Hom.mem_ker] at i ⊢
   have a:=Hom.congr (h.comm ht t.a) x
   have b:=Hom.congr (h.comm ht t.b) x
   rw [(h.radial ht).left,Hom.comp_apply,Hom.comp_apply,Hom.zero_apply] at a
   rw [(h.radial ht).right,Hom.comp_apply,Hom.comp_apply,Hom.id_apply] at b
   simpa [RadialView.slice,a,b] using congrArg (fun x=>r t x) i
 · have e:((p s).slice t.a t.b).range.dim=(r t).range.dim:=
    (h.rank ht).trans (h.surj ht).rank.symm
   linarith [(r t).dim_ker_add_range,((p s).slice t.a t.b).dim_ker_add_range]
set_option synthInstance.maxSize 2048 in
theorem dim_image {t:Slot} (ht:t.Carve s):
  ((r t).image (u s)).dim=(((p s).slice t.a t.b).image (u s)).dim:=by
 have d:=(r t).dim_inf_ker_add_image (u s)
 rw [h.ker ht] at d
 exact add_left_cancel (d.trans (((p s).slice t.a t.b).dim_inf_ker_add_image (u s)).symm)
set_option synthInstance.maxSize 2048 in
theorem bound {x y} (c:s.Cell x y):
   (((p s).slice x y).image (u s)).dim≤ m*G.res (s.muOn x y):=by
 rcases c.2.1.eq_or_lt with rfl|l
 · rw [s.muOn_self,Scale.res_zero,mul_zero,RadialView.slice,sub_self]
   apply le_trans _ (show (⊥ :(X s).Sub).dim≤0 by rw [Sub.dim_bot])
   apply Sub.dim_mono
   rw [Hom.image_le];intro _ z _;simp
 have i:=Slot.Carve.trim s x y
 have b:=Sub.dim_mono (h.preserves i)
 rwa [h.dim_image i,h.dim i,(c.trim l).1,(c.trim l).2,c.trim_mu l] at b
set_option synthInstance.maxSize 2048 in
theorem plus (x y z):
  G.res (s.muOn x y)+G.res (s.muOn y z)= G.res (s.muOn x z):=by
 have:=h.mod
 rw [←Scale.res_add (Slot.mm36 h.mod x y) (Slot.mm36 h.mod y z),s.muOn_add]
set_option synthInstance.maxSize 2048 in
theorem tight {x y} (c:s.Cell x y):
  (((p s).slice x y).image (u s)).dim= m*G.res (s.muOn x y):=by
 let a:=(p s).slice s.a x
 let b:=(p s).slice x y
 let d:=(p s).slice y s.b
 have e:a+b+d=Hom.id _:=by
  unfold a b d RadialView.slice
  rw [h.base.left,h.base.right]
  abel
 have i:=dim_image_add_le (a+b) d (u s)
 rw [e,image_identity,h.dim (.refl _), ←s.muOn_full,
  ←h.plus s.a y s.b, ←h.plus s.a x y] at i
 linarith [dim_image_add_le a b (u s),h.bound c,
  h.bound ⟨le_rfl,c.1,c.2.1.trans c.2.2⟩,h.bound ⟨c.1.trans c.2.1,c.2.2,le_rfl⟩]
set_option synthInstance.maxSize 2048 in
theorem stable (x):(p s x).image (u s)≤u s:=by
 rcases le_total x s.a with i|i
 · rw [h.base.of_le i,Hom.image_le];intro _ z _;simp
 rcases le_total s.b x with j|j
 · rw [h.base.of_ge j,image_identity]
 have w:=h.tight ⟨le_rfl,i,j⟩
 rw [h.base.slice_left] at w
 rw [←Sub.leak_eq_zero,(h.base.proj x).leak, ←h.base.right,←RadialView.slice,
   w,h.tight ⟨i,j,le_rfl⟩,h.dim (.refl _)]
 have k:=h.plus s.a x s.b
 rw [s.muOn_full] at k
 rw [←k]
 ring
set_option synthInstance.maxSize 2048 in
theorem image {t:Slot} (ht:t.Carve s):
  (r t).image (u s)=u t:=by
 apply Sub.eq_of_le_of_dim_ge (h.preserves ht)
 rw [h.dim_image ht,h.tight ht.cell,h.dim ht,ht.muOn]
set_option synthInstance.maxSize 2048 in
theorem split_inj {l t} (d:s.SplitCell l t):
  ((r l).pair (r t)).Injective:=by
 rw [Hom.injective_iff]
 intro x e
 have u:r l x=0:=by simpa using congrArg El.fst e
 have v:r t x=0:=by simpa using congrArg El.snd e
 rw [←Hom.mem_ker,h.ker d.left,d.1,d.2.1,h.base.slice_left,Hom.mem_ker] at u
 rw [←Hom.mem_ker,h.ker d.right,d.2.2.1,RadialView.slice,h.base.right] at v
 simpa [u] using v
set_option synthInstance.maxSize 2048 in
theorem split {l t} (d:s.SplitCell l t):
   ((r l).pair (r t)).image (u s)=(u l).prod (u t):=by
 apply Sub.eq_of_le_of_dim_ge
 · rw [Hom.image_le];intro _ x i
   rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
   simpa using And.intro
    (h.preserves d.left ((r l).mem_image_of_mem i))
    (h.preserves d.right ((r t).mem_image_of_mem i))
 · rw [(h.split_inj d).dim_image,Sub.dim_prod,h.dim d.left,h.dim d.right,h.dim (.refl _),
    ←d.mu,Scale.res_add (Slot.mu35 (d.left.mod h.mod)) (Slot.mu35 (d.right.mod h.mod)),mul_add]
end Reed
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s} (hs:z.Live s)
include u hs
set_option synthInstance.maxSize 2048 in
theorem res {t} (ht:t≤ s):
  (z.res s t).image (z.restrict U s.mu)=z.restrict U t.mu:=by
 rw [←u.ev_eq hs z.wide_floor.width (AlmostLE.of_le (hs.lt.le)), ←Hom.image_comp,
  z.res_ev hs ht z.wide_floor.width]
 have i:=hs.mono ht
 exact u.ev_eq i z.wide_floor.width (AlmostLE.of_le (i.lt.le))
set_option synthInstance.maxSize 2048 in
theorem cold:
  Reed s (z.res s) z.rad (fun t=>z.restrict U t.mu) (z.mass U) where
 mod:=Slot.later35 hs.mod (down40 z).le
 radial ht:=z.rad_on (hs.mono ht.le)
 comm ht:=z.res_rad hs ht.le
 surj ht:=z.res_surj hs ht.le
 rank ht:=by
  rw [z.rad_rank_mass hs ht.cell,ht.muOn]
  exact (z.dim_V_mass (hs.mono ht.le).mu).symm
 preserves ht:=(u.res hs ht.le).le
 dim ht:=u.dim_restrict (hs.mono ht.le).mu
variable {p} (hp:z.Has p)
include hp
set_option synthInstance.maxSize 2048 in
theorem hot {m} (hm:z.Valid m):
  Reed s (fun t=>z.resY s t p m) (fun t=>z.radY t p m)
   (fun t=>z.knot U t p m) (z.B*z.mass U) where
 mod:=Slot.later35 hs.mod (down40 z).le
 radial ht:=z.radY_on (hs.mono ht.le) hp hm
 comm ht:=z.resY_radY hs ht.le hp hm
 surj ht:=z.resY_surj_thick hs ht.le hp hm ht.t
 rank ht:=by
  rw [Hom.rank,z.radY_rank_mass hs hp hm ht.cell,ht.muOn,
   (z.free_Y_mass (hs.mono ht.le) hp hm).dim]
 preserves ht:=u.resY hs hp ht.le hm
 dim ht:=by rw [(u.free_knot (hs.mono ht.le) hp _).dim,mul_assoc]
set_option synthInstance.maxSize 2048 in
theorem res_canon {t} (ht:t≤ s):
  (z.resY s t p .canon).image (z.knot U s p .canon)=z.knot U t p .canon:=by
 have i:=hs.mono ht
 rw [←u.ey_eq hs hp z.wide_floor.width (AlmostLE.of_le (height40 hs hp)), ←Hom.image_comp,
  z.resY_ey hs ht hp z.wide_floor.width,u.ey_eq i hp z.wide_floor.width (AlmostLE.of_le (height40 i hp))]
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
section
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y Z:C.Obj}
variable (f:(OAI.NumberTheory.RankCircuits.HX.Hom Z Z)) (x:(OAI.NumberTheory.RankCircuits.HX.Hom X Z)) (y:(OAI.NumberTheory.RankCircuits.HX.Hom Y Z))
set_option synthInstance.maxSize 2048 in
theorem codim_ker (x:(OAI.NumberTheory.RankCircuits.HX.Hom X Z)) (U:X.Sub):
  U.zone.dim-(U⊓x.ker).zone.dim=(x.image U).dim:=by
 have h:=x.dim_inf_ker_add_image U
 unfold Obj.Sub.dim at*
 linarith
set_option synthInstance.maxSize 2048 in
def toll:(OAI.NumberTheory.RankCircuits.HX.Hom (OAI.NumberTheory.RankCircuits.HX.Obj.prod X Y) Z):=(-f.comp x).copair y
set_option synthInstance.maxSize 2048 in
theorem toll_ker:(toll f x y).ker=(x.prod y).preimage f.graph:=by
 apply Obj.Sub.ext
 intro w
 simp [toll]
 rw [add_comm,←sub_eq_add_neg,sub_eq_zero,eq_comm]
set_option synthInstance.maxSize 2048 in
theorem toll_image (U:X.Sub) (V:Y.Sub):
   (toll f x y).image (U.prod V)= f.image (x.image U)⊔y.image V:=by
 rw [←Hom.image_comp]
 apply Obj.Sub.ext
 intro w
 rw [Hom.mem_image,Obj.Sub.mem_sup]
 constructor
 · rintro ⟨a,m,rfl⟩
   obtain ⟨u,v⟩:=Obj.Sub.mem_prod.mp m
   exact ⟨_,(f.comp x).mem_image_of_mem (U.neg_mem u),_,y.mem_image_of_mem v,by simp [toll]⟩
 · rintro ⟨a,m,b,n,rfl⟩
   obtain ⟨u,um,rfl⟩:=Hom.mem_image.mp m
   obtain ⟨v,vm,rfl⟩:=Hom.mem_image.mp n
   exact ⟨Obj.El.pair (-u) v,by simp [um,vm],by simp [toll]⟩
end
namespace Plates
section
variable {plain:Bool} (z:Plates plain)
set_option synthInstance.maxSize 2048 in
def row (s x y A):=toll (z.br s A) (z.ev s x) (z.ev s y)
set_option synthInstance.maxSize 2048 in
theorem row_ker (s x y A):(z.row s x y A).ker.zone=z.MM s x y A:=by
 rw [row,toll_ker]
 rfl
end
variable (z:Plates true) [Rooted z]
set_option synthInstance.maxSize 2048 in
def air:Air z:=(Rooted.has_air (z:=z)).choose
set_option synthInstance.maxSize 2048 in
theorem breeze:AirPage z.air:=(Rooted.has_air (z:=z)).choose_spec
set_option synthInstance.maxSize 2048 in
def row₂ (s p x y A):=toll (z.air.fly₂ s p (z.atPrime p A)) (z.ey₂ s p x) (z.ey₂ s p y)
end Plates
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs
set_option synthInstance.maxSize 2048 in
theorem row {x y A} (hx:z.Width x) (hy:z.Wide y) (ha:z.CheapB A):
  (z.row s x y A).image ((z.restrict U x).prod (z.restrict U y))=z.restrict U s.mu:=by
 rw [Plates.row,toll_image,u.ev_eq hs hy.width (AlmostLE.of_le (hs.lt.le.trans hy.2))]
 exact sup_eq_right.mpr ((Hom.image_mono _ (u.ev hs hx)).trans (u.br hs ha))
include hp
set_option synthInstance.maxSize 2048 in
theorem row_sync {x y A} (hx:z.Wide x) (hy:z.Wide y) (ha:z.CheapB A)
   (f:z.FliesB s p .canon .canon A):
   let T:=(z.restrict U x).prod (z.restrict U y)
   let T₂:=(z.bind₂ U p x).prod (z.bind₂ U p y)
   z.red₂ p (T⊓(z.row s x y A).ker).zone=(T₂⊓(z.row₂ s p x y A).ker).zone∧
    (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p)≤z.knot₂ U s p:=by
 intro T T₂
 let D:=(T⊓(z.row s x y A).ker).zone
 let R:=z.row₂ s p x y A
 have e:z.red₂ p T.zone=T₂.zone:=by
   change z.Q.red p ((z.restrict U x).zone.prod (z.restrict U y).zone)=
    (z.onDouble p (z.restrict U x)).zone.prod (z.onDouble p (z.restrict U y)).zone
   rw [z.Q.red_prod,z.zone_onDouble,z.zone_onDouble]
 have i:z.red₂ p D≤(T₂⊓R.ker).zone:=by
   have k:z.red₂ p D≤T₂.zone:=e ▸ z.Q.red_mono p inf_le_left
   refine le_inf k ?_
   have j:=Hom.image_le.mp (z.breeze.emit₂_MM hs hp hx hy ha f)
   rw [←toll_ker] at j
   have l:z.red₂ p D≤z.red₂ p (z.MM s x y A):=by
    rw [←z.row_ker]
    exact z.Q.red_mono p inf_le_right
   intro _ a h
   rw [←Sub.view_mem (h:=T₂.hi (k h))]
   exact j (Obj.mem_hull.mpr ⟨_,l h,_,rfl⟩)
 have im:R.image T₂=
    (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p)⊔z.knot₂ U s p:=by
   unfold R T₂ Plates.row₂
   rw [toll_image,u.ey₂_eq hs hp hx,u.ey₂_eq hs hp hy]
 have j:z.knot₂ U s p≤R.image T₂:=im ▸ le_sup_right
 have d₂:=codim_ker R T₂
 have d:T₂.zone.dim-(z.red₂ p D).dim=(z.knot₂ U s p).dim:=by
   rw [←e,Chassis.red₂,Chassis.red₂,z.Q.dim_red_pos hp,z.Q.dim_red_pos hp,←mul_sub]
   unfold D T
   rw [codim_ker,u.row hs hx.width hy ha,u.dim_restrict hs.mu,(u.free_knot₂ hs hp).dim]
 refine ⟨Zone.eq_of_le_of_dim_ge i ?_, ?_⟩
 · linarith [Sub.dim_mono j]
 apply sup_eq_right.mp
 rw [←im]
 exact (Sub.eq_of_le_of_dim_ge j (by linarith [Zone.dim_mono i])).symm
set_option synthInstance.maxSize 2048 in
theorem fly₂_branch {A} (ha:z.CheapB A) (f:z.FliesB s p .canon .canon A):
  (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p)≤z.knot₂ U s p:=
 (u.row_sync hs hp z.wide_floor z.wide_floor ha f).2
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
section
variable {G:Scale} {κ:Sig G} {C:HX G κ} {X:C.Obj} {U V:X.Sub}
set_option synthInstance.maxSize 2048 in
theorem spread_anti (i:U≤V) {Q R:X.Sub} (j:V⊓Q≤R):
  V.leak R-U.leak R≤V.leak Q-U.leak Q:=by
 have eq (T:X.Sub) (t:T≤V):T.leak Q=T.leak (R⊓Q):=by
  rw [inf_comm,Sub.leak_inf,Sub.leak_eq_zero.mpr ((inf_le_inf_right Q t).trans j),add_zero]
 rw [eq V le_rfl,eq U i,Sub.leak_inf,Sub.leak_inf]
 linarith [Sub.leak_mono_left (inf_le_inf i (le_refl R)) Q]
variable [C.Rolls]
set_option synthInstance.maxSize 2048 in
theorem spread_roll (i:U≤V)
  {B x u v} (fx:X.Free B x) (fu:U.Free B u) (fv:V.Free B v)
  (s:u≤v)
  {d} (db:d≤B) {Q:X.Sub} (j:V⊓Q≤X.rollIm d):
  d*(v-u)≤V.leak Q-U.leak Q:=by
 refine le_trans ?_ (spread_anti i j)
 rw [fv.leak_rollIm fx,fu.leak_rollIm fx, ←mul_sub]
 exact mul_le_mul_of_nonneg_right (le_min (le_max_left ..) db) (sub_nonneg.mpr s)
end
namespace Plates
variable (z:Plates true)
set_option synthInstance.maxSize 2048 in
theorem restrict_bot (x):z.restrict ⊥ x= ⊥ :=by
 apply bot_unique
 rw [←Sub.zone_le,z.zone_restrict]
 exact inf_le_left
set_option synthInstance.maxSize 2048 in
theorem mass_bottom:z.mass ⊥ =0:=by
 rw [Sheets.mass,z.restrict_bot,Sub.dim_bot]
set_option synthInstance.maxSize 2048 in
theorem empty_sync:Sync z ⊥ where
 ht:=z.Q.ht_isWeight.bot
 track A:=by rw [Zone.image_bot]
 dim_restrict _:=by rw [z.restrict_bot,Sub.dim_bot,z.mass_bottom,zero_mul]
 ev _ _:=by rw [z.restrict_bot,Hom.image_bot];exact bot_le
 ev_extra _ _ _:=by rw [z.restrict_bot,Hom.image_bot];exact bot_le
 br _ _:=by rw [z.restrict_bot,Hom.image_bot]
end Plates
namespace Span
variable {z:Plates true} (b:Span z)
set_option synthInstance.maxSize 2048 in
def spread {s p m} (D:(z.Y s p m).Sub):=
 (z.knot b.U s p m).leak D-(z.knot b.L s p m).leak D
set_option synthInstance.maxSize 2048 in
theorem legal_spread:Legal (@spread z b):=by
 refine legal_fun fun _ _ hs=>plot_fun fun _ u _ hp=>plot_fun fun _ v _ hm=>plot_fun fun I w _ hd=>?_
 have a:=((hs.reindex u).reindex v).reindex w
 have c:=(hp.reindex v).reindex w
 have d:=hm.reindex w
 have Y:=((z.legal_Y.map a).app c).app d
 have L:=(((z.legal_knot.map (legal_auto b.L I)).app a).app c).app d
 have U:=(((z.legal_knot.map (legal_auto b.U I)).app a).app c).app d
 exact (Scale.legal_sub.map (((Sub.legal_leak.map Y).app U).app hd)).app
  (((Sub.legal_leak.map Y).app L).app hd)
set_option synthInstance.maxSize 2048 in
theorem amount_nonneg:0≤b.amount:=sub_nonneg.mpr (z.mass_mono b.le)
variable [Rooted z]
set_option synthInstance.maxSize 2048 in
theorem split_spread {s p m l r} (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
  (d:s.SplitCell l r) {D Dl Dr}
  (il:(z.resY s l p m).image D≤Dl)
  (ir:(z.resY s r p m).image D≤Dr):
  b.spread Dl+b.spread Dr≤b.spread D:=by
 unfold spread
 rw [sub_add_sub_comm,←Sub.leak_prod,←Sub.leak_prod,
  ←(b.syncU.hot hs hp hm).split d,←(b.syncL.hot hs hp hm).split d,
  Hom.leak_image,Hom.leak_image]
 apply spread_anti (z.knot_mono b.le ..)
 apply le_trans inf_le_right
 intro _ x hx
 rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
 simpa using And.intro (il (Hom.mem_image_of_mem _ hx)) (ir (Hom.mem_image_of_mem _ hx))
end Span
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p m}
include u
set_option synthInstance.maxSize 2048 in
theorem exact_if_spread (D:(z.Y s p m).Sub) {k:z.G.R}
  (full:(⊤ :(z.Y s p m).Sub).leak D=z.unit*k)
  (bound: ∀b:Span z,b.amount*k≤b.spread D):
  (z.knot U s p m).leak D=z.mass U*k:=by
 obtain ⟨V,v,all⟩:=Rooted.top (z:=z)
 have t:z.restrict V 1= ⊤ :=by
  apply top_unique
  rw [←Sub.zone_le,z.zone_restrict]
  exact le_inf (all _) le_rfl
 have w:z.mass V=z.unit:=by
  rw [Sheets.mass,t,Sub.dim_top,z.dim_V_mass ⟨zero_le_one,z.d.mod_one⟩,Scale.res_one,mul_one]
 have l:=bound ⟨⊥,U,bot_le,z.empty_sync,u⟩
 have h:=bound ⟨U,V,all U,u,v⟩
 simp only [Span.amount,Span.spread,z.mass_bottom,w] at l h
 linarith [Sub.leak_nonneg (z.knot ⊥ s p m) D,
  Sub.leak_mono_left (show z.knot V s p m≤ ⊤ from le_top) D]
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open NSA.Pin21 NSA.Transfer NSA.Transfer.Prog
namespace Plates
variable (z:Plates true) [Rooted z]
set_option synthInstance.maxSize 2048 in
abbrev wind₂ (s p) (e:(fixed ℕ)):=z.ver₂ s p (z.powMat p e)
set_option synthInstance.maxSize 2048 in
omit [Rooted z] in
set_option maxHeartbeats 1300000 in
theorem legal_wind₂:Legal z.wind₂:=by
 refine legal_fun fun _ s hs=>plot_fun fun _ r1 p hp=>plot_fun fun P r3 e he=>?_
 exact ((z.legal_ver₂.map ((hs.reindex r1).reindex r3)).app (hp.reindex r3)).app (plot_read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.1.2.K)))×(Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2• ρ.2) (plot_push ((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.1.2.K)) (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (plot_push ((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)) (fun ρ=>ρ.1.1.2.K) (plot_push ((_:((_:PUnit.{1})×(StationField)))×(Type 0)) (fun ρ=>Type 0) (plot_push ((_:PUnit.{1})×(StationField)) (fun ρ=>Type 0) (plot_push PUnit.{1} (fun ρ=>StationField) (legal_auto empty P) (legal_auto z.k P)) (legal_auto z.L P)) (legal_auto z.L P)) (plot_read ((_:((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)))×(Int)) (fun ρ=>ρ.1.1.2.K) (fun ρ=>(ρ.1.2.val:ρ.1.1.2.K)^ρ.2) (plot_push ((_:((_:PUnit.{1})×(StationField)))×(Nat.Primes)) (fun ρ=>Int) (plot_push ((_:PUnit.{1})×(StationField)) (fun ρ=>Nat.Primes) (plot_push PUnit.{1} (fun ρ=>StationField) (legal_auto empty P) (legal_auto z.k P)) (hp.reindex r3)) (NSA.Lift.plot_map (fun n:ℕ=>(n:ℤ)) he)))) (legal_auto (1:z.mat) P)))
set_option synthInstance.maxSize 2048 in
theorem flies_cleared {p} {A:z.localMat p} (a:z.OkLocal A) (s):
  z.Flies s p .canon .canon (z.vertical p (z.powMat p (z.sepBill s p))*A):=by
 have f:z.Flies s p .canon .sep A:=z.flies_sep a Mode.sep.shape_min le_rfl (by simp) _
 exact z.flies_to_sub (z.sub_sep s p) (z.flies_mul (z.flies_twist ..) f)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
set_option synthInstance.maxSize 2048 in
theorem air_vertical {A} (a:z.OK A):
  z.air.fly₂ s p (z.vertical p A)=z.ver₂ s p A:=
 z.breeze.fly₂_ver hs hp a
set_option synthInstance.maxSize 2048 in
theorem air_power (e:(fixed ℕ)):
  z.air.fly₂ s p (z.vertical p (z.powMat p e))=z.wind₂ s p e:=
 z.air_vertical hs hp (z.ok_powMat p e)
set_option synthInstance.maxSize 2048 in
theorem wind₂_zero:z.wind₂ s p 0=Hom.id _:=by
 unfold wind₂
 rw [show ((0:(fixed ℕ)):(fixed ℤ))=0 by exact hnatCast_zero,z.powMat_zero,z.double_one hs hp]
set_option synthInstance.maxSize 2048 in
theorem wind₂_add (a b):
  z.wind₂ s p (a+b)=(z.wind₂ s p a).comp (z.wind₂ s p b):=by
 rw [←z.air_power hs hp,show ((a+b:(fixed ℕ)):(fixed ℤ))=a+b by exact hnatCast_add ..,
  z.powMat_add,z.vertical_mul,z.breeze.fly₂_mul hs hp (z.flies_pow ..) (z.flies_pow ..),
  z.air_power hs hp,z.air_power hs hp]
set_option synthInstance.maxSize 2048 in
theorem wind₂_deep {e}
  (h:z.bar^2≤z.fare p (e:(fixed ℕ))):z.wind₂ s p (e+e)=0:=by
 have kill:=z.powY_range_le hs hp z.valid_canon (show z.G.Mod z.bar from z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le)
  (e:=e) (by
   have k:Mode.canon.flag=1:=by
    unfold Mode.flag
    apply if_neg
    intro hr
    have hq:Mode.canon=Mode.ratio:=Mode.ext hr (by simp)
    have hc:(⟨0,0⟩:Gauge)=⟨2,0⟩:=std_inj.mp hq
    have he:(0:Fin 3)=2:=congrArg Gauge.shape hc
    exact (by decide:(0:Fin 3)≠2) he
   rw [k,mul_one]
   have bp:=z.gaps.2.2.1
   have g:z.u.mid z.basic<z.basic:=z.ledge_gaps.2.1
   have fw:z.d.Mod z.floorWide:=Scale.le_def.mp (g.le.trans z.basic_le)
   have j:=B35.far (fw.add fw) z.gaps_d.2 bp
   have one:1≤z.bar:=(B35.far z.d.mod_one z.gaps_d.2 bp).le
   have jl:z.slotCap≤z.floorWide:=(Scale.v_strictMono
    (show z.u.mid (z.u.mid z.basic)<z.u.mid z.basic from z.gaps_slotCap.2.2)).le
   apply AlmostLE.of_le
   have a:=mul_le_mul_of_nonneg_left (hs.1.trans jl) bp.le
   have b:=mul_le_mul_of_nonneg_left j.le bp.le
   have c:=mul_le_mul_of_nonneg_right one (zero_lt_one.trans z.gaps_floorWide.1).le
   nlinarith only [a,b,c,h,height40 hs hp])
 rw [show z.G.res z.bar=z.B by rfl,(z.free_Y_mass hs hp z.valid_canon).kill] at kill
 have w:=z.pour_ver hs hp z.zero_seat z.valid_canon z.valid_canon
  (z.ok_powMat p e) (z.flies_pow ..)
 have f:=z.free_Y₂_mass hs hp
 have d:=dim_crop w (z.wrap_pour hs hp z.zero_seat _) f f
  (half_pos z.B_pos).le (half_lt_self z.B_pos).le
  (z.tray_base hs hp) (z.tray_base hs hp) f
 rw [bot_unique ((Hom.image_le_range _ _).trans kill),Obj.Sub.dim_bot,Hom.image_top] at d
 have k:(z.wind₂ s p e).range.roll z.B= ⊥ :=
  Obj.Sub.dim_eq_zero.mp d.symm
 have late:(z.wind₂ s p e).range≤(z.Y₂ s p).rollIm z.B:=by
  rw [f.im,show 2*z.B-z.B=z.B by ring,Obj.rollKer,←Obj.Sub.roll_le]
  exact k.le
 have v:(z.wind₂ s p (e+e)).range≤ ⊥ :=by
  rw [z.wind₂_add hs hp,Hom.range,Hom.image_comp,Hom.image_top]
  apply le_trans (Hom.image_mono _ late)
  rw [Hom.image_rollIm,k]
 apply Hom.ext
 intro x
 rw [Hom.zero_apply]
 exact Obj.Sub.mem_bot.mp (v (Hom.apply_mem_range _ x))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
theorem exists_stop:
   ∃k:(fixed ℕ),z.G.Mod k∧z.wind₂ s p (k*z.n)=0:=by
 have bm:z.G.Mod z.bar:=z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
 have pick (x:fixed ℝ) (h:0≤x):∃ k:fixed ℕ,x≤(k:fixed ℝ)∧(k:fixed ℝ)≤x+1:=by
   revert h
   refine (NSA.Pin21.ask (NSA.Pin21.ad NSA.Pin21.start x) _).use ?_
   rintro ⟨_,x⟩ h
   exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one h).le⟩
 have b:0≤z.bar^2:=sq_nonneg _
 obtain ⟨k,l,r⟩:=pick (z.bar^2+z.bar^2) (add_nonneg b b)
 have km:z.G.Mod (k:fixed ℝ):=(((bm.pow 2).add (bm.pow 2)).add z.G.mod_one).of_between
   ((add_nonneg b b).trans l) r
 refine ⟨k+k,?_,?_⟩
 · rw [hnatCast_add]
   exact km.add km
 rw [add_mul]
 apply z.wind₂_deep hs hp
 rw [z.fare_eq]
 have eq:z.load ((k*z.n:(fixed ℕ)):(fixed ℤ))=(k:fixed ℝ):=by
   change (((k*z.n:fixed ℕ):fixed ℤ):fixed ℝ)/(z.n:fixed ℝ)=(k:fixed ℝ)
   rw [hintCast_hnatCast,hnatCast_mul,mul_div_cancel_right₀ _ z.on_n.1.ne']
 rw [eq]
 linarith only [mul_le_mul_of_nonneg_right l p.log_pos.le,
   mul_le_mul_of_nonneg_left p.log_bounds.1 b]
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open NF NSA.ShelfModel NSA.Pin21 NSA.Transfer FlightRep Filter Classical
namespace Params
section
variable {z:Params} {j:Stage} {k:Sample→StationField} {L:Sample→Type}
 {p:HPrime} {q:Sample→Nat.Primes} (g:Rep j z.k k) (l:Rep j z.L L) (u:Rep j p q)
include g l u
private lemma mask64 {S:IPred (z.k.fin p)} {s:∀ i,FinEmb (k i).K (q i)→Prop}
   (h:Rep j S s):
   Rep j (z.mask S) (fun i v=>if s i v then (1:Row (k i) (L i)) else 0):=by
 have V:=rep_fin g u
 have U:=rep_Gal g
 have T:=rep_mat g l l
 have W:=rep_arr U T
 refine opack_rep _ _ _ _ _ _ V W ?_
 intro v r t e
 have d:=rep_truth (rep_ieval (V.reidx r) (rep_std r.stage Prop) (h.reidx r) e)
 obtain ⟨Y,w⟩:=(W.reidx r).exists_represented
   (fun i=>if s (r i) (t i) then 1 else 0)
 by_cases a:v∈S
 · rw [if_pos a]
   have hh:Rep r.stage (1:z.branch) _:=(rep_iconst U T (rep_matrixOne g l)).reidx r
   have y:(1:z.branch)=Y:=(hh.eq_iff w).mpr (by
    filter_upwards [d.mp a] with i hi
    exact (if_pos hi).symm)
   exact y.symm ▸ w
 · rw [if_neg a]
   have hh:Rep r.stage (0:z.branch) _:=(rep_iconst U T (rep_matrixZero g l l)).reidx r
   have y:(0:z.branch)=Y:=(hh.eq_iff w).mpr (by
    filter_upwards [(tr_not _ _ d).mp a] with i hi
    exact (if_neg hi).symm)
   exact y.symm ▸ w
end
lemma test64 (z:Params) {p} (f:IPred (z.k.fin p)):
   z.OkLocal (z.mask f)∧z.Coherent (z.mask f):=by
 obtain ⟨j,K,L,Q,_,_,_,g,l,u,_,_,_,_⟩:=getL z p (z.mask f) (z.mask f) (z.mask f)
 obtain ⟨r,F,h⟩:=(rep_arr (rep_fin g u) (rep_std j Prop)).exists_rep f
 have m:=mask64 (g.reidx r) (l.reidx r) (u.reidx r) h
 constructor
 · apply (ol (g.reidx r) (l.reidx r) (u.reidx r) m).mpr
   apply Eventually.of_forall
   intro x v σ i j
   by_cases e:F x v<;> simp [e,Matrix.one_apply]
   split<;> simp
 · apply (coh (g.reidx r) (l.reidx r) (u.reidx r) m).mpr
   apply Eventually.of_forall
   intro x v g σ _
   by_cases e:F x v<;> simp [e]
lemma natOne64 (z:Params):z.natMat 1=1:=by
 obtain ⟨j,k,L,g,l⟩:=pair_rep_hy z.k z.L
 have a:=rep_matrixOne g l
 apply ((rep_matrixSMul g l l (rep_nn g (rep_std j (1:ℕ))) a).eq_iff a).mpr
 exact Eventually.of_forall fun i=>by simp
lemma natAdd64 (z:Params) (i j:Hy ℕ):z.natMat (i+j)=z.natMat i+z.natMat j:=by
 obtain ⟨k,_,_,g,l⟩:=pair_rep_hy z.k z.L
 obtain ⟨r,I,h⟩:=(rep_std k ℕ).exists_rep i
 obtain ⟨q,J,v⟩:=(rep_std r.stage ℕ).exists_rep j
 have x:=(g.reidx r).reidx q
 have y:=(l.reidx r).reidx q
 have u:=h.reidx q
 have a:=rep_matrixOne x y
 have b:=rep_matrixSMul x y y (rep_nn x u) a
 have c:=rep_matrixSMul x y y (rep_nn x v) a
 apply ((rep_matrixSMul x y y (rep_nn x (pa u v)) a).eq_iff (rep_matrixAdd x y y b c)).mpr
 exact Eventually.of_forall fun t=>by rw [Nat.cast_add,add_smul]
end Params
lemma tinyCount64 (z:Plates true):z.sharp.Tiny (z.n:Hy ℝ)⁻¹:=by
 rw [←one_div]
 have t:=z.bounds.1.abs_lt
 rw [abs_one] at t
 have a:=(Growth.Grow.of_abs_le (g:=z.sharp.v) (x:=1) (y:=(z.T:Hy ℝ)^4)
  (by rw [abs_one,abs_pow];exact one_le_pow₀ t.le)).trans_much z.bounds.2
 rintro ⟨i,m⟩
 apply a
 refine ⟨i,?_⟩
 rw [abs_one,abs_div,abs_one,←mul_div_assoc,mul_one,le_div_iff₀ (abs_pos.mpr z.on_n.1.ne'),one_mul] at m
 simpa using m
namespace Params
variable (z:Params) {p:HPrime}
set_option maxHeartbeats 800000 in
lemma assoc64 (a b c:z.localMat p):a*b*c=a*(b*c):=by
 obtain ⟨j,K,L,Q,A,B,C,g,l,u,x,y,w,d⟩:=getL z p a b c
 have ab:=loc g l u x y z.finite.out d
 have bc:=loc g l u y w z.finite.out d
 apply ((loc g l u ab w z.finite.out d).eq_iff (loc g l u x bc z.finite.out d)).mpr
 refine Eventually.of_forall fun i=>?_
 letI:=d i
 letI:=Fintype.ofFinite (L i)
 exact mul_assoc (A i) (B i) (C i)
set_option maxHeartbeats 800000 in
lemma distribute64 (a b c:z.localMat p):a*(b+c)=a*b+a*c:=by
 obtain ⟨j,K,L,Q,A,B,C,g,l,u,x,y,w,d⟩:=getL z p a b c
 have ab:=loc g l u x y z.finite.out d
 have ac:=loc g l u x w z.finite.out d
 apply ((loc g l u x (addL g l u y w) z.finite.out d).eq_iff (addL g l u ab ac)).mpr
 refine Eventually.of_forall fun i=>?_
 letI:=d i
 letI:=Fintype.ofFinite (L i)
 exact mul_add (A i) (B i) (C i)
private def goodR64 {k:StationField} {L:Type} (x:Row k L):=∀ σ,Integral (x σ)
private def goodL64 {k:StationField} {L:Type} {p:Nat.Primes} (x:Box k L p):=∀ v,goodR64 (x v)
section
variable {z:Params} {j:Stage} {k:Sample→StationField} {L:Sample→Type}
 {p:HPrime} {q:Sample→Nat.Primes} {X:z.branch} {x:∀ i,Row (k i) (L i)}
 {A B M:z.localMat p} {a b m:∀ i,Box (k i) (L i) (q i)}
 (g:Rep j z.k k) (l:Rep j z.L L)
include g l
private lemma goodR64ow64 (h:Rep j X x):Tr j (z.OkB X) (fun i=>goodR64 (x i)):=
 tr_all _ _ (fun σ=>z.OK (X σ)) (fun i σ=>Integral (x i σ)) (rep_Gal g)
  (fun _ r _ w=>rep_OK (g.reidx r) (l.reidx r) (l.reidx r)
   (rep_ieval ((rep_Gal g).reidx r) ((rep_mat g l l).reidx r) (h.reidx r) w))
variable (u:Rep j p q)
include u
private lemma goodBox64 (h:Rep j A a):Tr j (z.OKs A) (fun i=>goodL64 (a i)):=
 tr_all _ _ (fun v=>z.OkB (A v)) (fun i v=>goodR64 (a i v)) (rep_fin g u)
  (fun _ r _ w=>goodR64ow64 (g.reidx r) (l.reidx r)
   (rep_ieval ((rep_fin g u).reidx r)
    ((rep_arr (rep_Gal g) (rep_mat g l l)).reidx r) (h.reidx r) w))
end
private def norm64 {k:StationField} {L:Type} {p:Nat.Primes} (x:Box k L p):Prop:=
 ∀(v:FinEmb k.K p) (σ:k.K≃ₐ[ℚ] k.K) i j, ‖v (σ (x v σ i j))‖≤1
set_option maxHeartbeats 900000 in
private lemma split64 {K:StationField} {L:Type} [Finite L] [Fintype L] {p:Nat.Primes}
  (A:Box K L p) (h:norm64 A) (e:ℕ)
  (dig:∀ (v:FinEmb K.K p) (x:K.K), ‖v x‖≤1→
   ∃y z:K.K,IsIntegral ℤ y∧ ‖v z‖≤1∧x=y+(p.val:K.K)^e*z):
  ∃B C:Box K L p,goodL64 B∧norm64 C∧A=B+
   (fun _ _=>(p.val:K.K)^e•(1:Matrix L L K.K))*C:=by
 choose y c g using fun (v:FinEmb K.K p) (σ:K.K≃ₐ[ℚ] K.K) i j=>
  dig (v.comp σ.toRingEquiv.toRingHom) (A v σ i j) (h v σ i j)
 refine ⟨fun v σ=>Matrix.of (y v σ),fun v σ=>Matrix.of (c v σ),
  fun v σ i j=>(g v σ i j).1,fun v σ i j=>(g v σ i j).2.1,?_⟩
 ext v σ i j
 simpa using (g v σ i j).2.2
set_option maxHeartbeats 1600000 in
lemma approx64 {a:z.localMat p} (h:z.OkLocal a) (e:Hy ℕ)
  (dig:∀ {K:Type} [Field K] [NumberField K] {p:Nat.Primes} (v:FinEmb K p) (x:K),
   ‖v x‖≤1→ ∀n:ℕ, ∃y z:K,IsIntegral ℤ y∧ ‖v z‖≤1∧x=y+(p.val:K)^n*z):
  ∃b c,z.OKs b∧z.OkLocal c∧a=b+z.vertical p (z.powMat p e)*c:=by
 obtain ⟨j,K,L,Q,A,_,_,g,l,u,x,_,_,d⟩:=getL z p a a a
 obtain ⟨r,_,s⟩:=reindex_of_eventually ((ol g l u x).mp h)
 obtain ⟨v,E,t⟩:=(rep_std r.stage ℕ).exists_rep e
 let G i:=K (r (v i))
 let D i:=L (r (v i))
 let P i:=Q (r (v i))
 let F i:=A (r (v i))
 let k:=(g.reidx r).reidx v
 let m:=(l.reidx r).reidx v
 let q:=(u.reidx r).reidx v
 let W:=rep_arr (rep_fin k q) (rep_arr (rep_Gal k) (rep_mat k m m))
 let fd (i):Finite (D i):=d (r (v i))
 have part (i):∃ B C:Box (G i) (D i) (P i),goodL64 B∧norm64 C∧
   F i=B+FlightRep.prod (G i) (D i) (P i) (fd i)
    (fun _ _=>((P i).val:(G i).K)^(E i)•(1:Matrix (D i) (D i) (G i).K)) C:=by
  letI:=fd i
  letI:=Fintype.ofFinite (D i)
  exact split64 (F i) (s (v i)) (E i) (fun a b c=>dig a b c (E i))
 choose B C w using part
 obtain ⟨b,hb⟩:=W.exists_represented B
 obtain ⟨c,hc⟩:=W.exists_represented C
 refine ⟨b,c,(goodBox64 k m q hb).mpr (Eventually.of_forall fun i=>(w i).1),
  (ol k m q hc).mpr (Eventually.of_forall fun i=>(w i).2.1),?_⟩
 rw [z.powMat_ofNat]
 have ep:=ppow (Lift.rep_map (fun p:Nat.Primes=>p.val) q) t
 have vp:=rep_iconst (rep_fin k q) (rep_arr (rep_Gal k) (rep_mat k m m))
  (rep_iconst (rep_Gal k) (rep_mat k m m)
   (rep_matrixSMul k m m (rep_nn k ep) (rep_matrixOne k m)))
 apply (((x.reidx r).reidx v).eq_iff (addL k m q hb (loc k m q vp hc z.finite.out fd))).mpr
 apply Eventually.of_forall
 intro i
 simp only [Nat.cast_pow]
 exact (w i).2.2
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
open CompactlySupported CompactlySupportedContinuousMap Filter MeasureTheory Topology
open scoped ENNReal
variable {f g:Label}
lemma PL.cont (h:PL f):Continuous f:=by
 induction h with
 | aff=>fun_prop
 | sup _ _ i j=>exact i.max j
 | inf _ _ i j=>exact i.min j
structure HasMean {X:Type*} [MeasurableSpace X]
  (μ:Measure X) (f:X→ℝ) (a:ℝ):Prop where
 integrable:Integrable f μ
 val: ∫x,f x ∂μ=a
namespace HasMean
variable {X:Type*} [MeasurableSpace X] {μ:Measure X} {f g:X→ℝ} {a b:ℝ}
lemma add (h:HasMean μ f a) (k:HasMean μ g b):
   HasMean μ (fun x=>f x+g x) (a+b):=
 ⟨h.integrable.add k.integrable,by rw [integral_add h.1 k.1,h.val,k.val]⟩
lemma sub (h:HasMean μ f a) (k:HasMean μ g b):
   HasMean μ (fun x=>f x-g x) (a-b):=
 ⟨h.integrable.sub k.integrable,by rw [integral_sub h.1 k.1,h.val,k.val]⟩
lemma nonneg (h:HasMean μ f a) (hf: ∀x,0≤ f x):0≤a:=
 h.val ▸ integral_nonneg hf
lemma monotone_limit {g:ℕ→X→ℝ} {b:ℕ→ℝ}
  (h: ∀n,HasMean μ (g n) (b n))
  (nn: ∀n x,0≤ g n x)
  (mono:Monotone g) (meas:Measurable f)
  (lim: ∀x,Tendsto (fun n=>g n x) atTop (𝓝 (f x)))
  (blim:Tendsto b atTop (𝓝 a)):HasMean μ f a:=by
 have L:(∫⁻ x,ENNReal.ofReal (f x) ∂μ)=ENNReal.ofReal a:=by
  apply tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
   (fun n=>(h n).integrable.aemeasurable.ennreal_ofReal)
   (.of_forall fun x _ _ h=>ENNReal.ofReal_le_ofReal (mono h x))
   (.of_forall fun x=>ENNReal.tendsto_ofReal (lim x)))
  refine (ENNReal.tendsto_ofReal blim).congr (fun n=> ?_)
  rw [←ofReal_integral_eq_lintegral_ofReal (h n).1 (.of_forall (nn n)),(h n).2]
 have hn:0≤ᵐ[μ] f:= .of_forall fun x=>
  ge_of_tendsto' (lim x) (fun n=>nn n x)
 refine ⟨⟨meas.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
  (by rw [L];simp)⟩, ?_⟩
 rw [integral_eq_lintegral_of_nonneg_ae hn meas.aestronglyMeasurable,L]
 exact ENNReal.toReal_ofReal (ge_of_tendsto' blim fun n=>(h n).nonneg (nn n))
end HasMean
lemma PL.normed:PL (fun z=> ‖z‖):=by
 simpa only [Prod.norm_def,Real.norm_eq_abs] using PL.first.absolute.sup PL.second.absolute
namespace Plane
variable {P:Type*} [Lattice P] [Zero P] [Kit P] (A:Plane P)
lemma compact_of_outside (R:ℝ) (h: ∀z,R< ‖z‖ →f z=0):
  HasCompactSupport f:=by
 refine .of_support_subset_isCompact (isCompact_closedBall 0 R) (fun z hz=> ?_)
 rw [Metric.mem_closedBall,dist_zero_right]
 exact le_of_not_gt (fun g=>hz (h z g))
lemma exists_majorant (F:C_c(Phase,ℝ)):
   ∃G:C_c(Phase,ℝ),PL G∧0≤ G+F:=by
 have K:IsCompact (tsupport F):=F.hasCompactSupport
 obtain ⟨B,hB⟩:=(K.image (continuous_norm.sub F.continuous)).bddAbove
 let h:=((PL.const B).sub PL.normed).sup (PL.const 0)
 refine ⟨⟨⟨_,h.cont⟩,?_⟩,h,?_⟩
 · exact compact_of_outside B (fun z hz=>max_eq_right (sub_nonpos.mpr hz.le))
 · intro z
   change 0≤ max (B-‖z‖) 0+F z
   rw [←neg_le_iff_add_nonneg]
   by_cases hz:F z=0
   · rw [hz,neg_zero];exact le_max_right ..
   · refine le_max_of_le_left ?_
     have p: ‖z‖ -F z≤B:=hB ⟨z,subset_closure hz,rfl⟩
     linarith
lemma tr_nn (h:PL f) (nn:0≤ f):0≤ tr (A.render f):=by
 simpa [tr_zero] using tr_mono (A.mono (PL.const 0) h nn)
private lemma exists_functional:
  ∃Λ:C_c(Phase,ℝ)→ₚ[ℝ] ℝ, ∀F:C_c(Phase,ℝ),PL F→Λ F= tr (A.render F):=by
 let p:C_c(Phase,ℝ)→ₗ.[ℝ] ℝ:={
  domain:={
    carrier:={F | PL F},add_mem' :=fun h k=>PL.add h k
    zero_mem' :=PL.const 0
    smul_mem' :=fun c _ h=>PL.scale h c }
  toFun:={
    toFun:=fun F=>tr (A.render F.val)
    map_add' :=fun F G=>A.tr_add F.prop G.prop
    map_smul' :=fun c F=>A.tr_scale F.prop c } }
 let:PosSMulMono ℝ C_c(Phase,ℝ):=
  ⟨fun _ hr _ _ h z=>mul_le_mul_of_nonneg_left (h z) hr⟩
 obtain ⟨Λ,eqn,pos⟩:=riesz_extension (.positive _ _) p
  (fun F nn=>A.tr_nn F.prop nn)
  (fun F=>by
    obtain ⟨G,h,k⟩:=exists_majorant F
    exact ⟨⟨G,h⟩,k⟩)
 exact ⟨.mk₀ Λ pos,fun F h=>eqn ⟨F,h⟩⟩
def law:Measure Phase:=
 RealRMK.rieszMeasure A.exists_functional.choose
lemma mean_compact (h:PL f) (k:HasCompactSupport f):
  HasMean A.law f (tr (A.render f)):=by
 unfold law
 let F:C_c(Phase,ℝ):=⟨⟨_,h.cont⟩,k⟩
 exact ⟨h.cont.integrable_of_hasCompactSupport k,
  (RealRMK.integral_rieszMeasure _ F).trans (A.exists_functional.choose_spec F h)⟩
lemma tail_limit (x y:P):
  Tendsto (fun n:ℕ=>D (shift x (-n)⊔y) y) atTop (𝓝 0):=by
 refine tendsto_order.mpr ⟨fun ε h=> .of_forall (fun _=>h.trans_le (D_nn ..)),?_⟩
 intro ε h
 obtain ⟨T,hT⟩:=D_tail x y (ε/2) (half_pos h)
 exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)).mono
  (fun _ k=>(hT _ k).trans_lt (half_lt_self h))
lemma mean_nonneg (h:PL f) (nn: ∀z,0≤ f z):
   HasMean A.law f (tr (A.render f)):=by
 let g (n:ℕ) (z:Phase):=min (f z) (max (n-‖z‖) 0)
 have p (n):PL (g n):=h.inf (((PL.const _).sub PL.normed).sup (PL.const 0))
 refine HasMean.monotone_limit (fun n=>A.mean_compact (p n) ?_) ?_ ?_
   h.cont.measurable ?_ ?_
 · apply compact_of_outside (↑n)
   intro z hz
   unfold g
   rw [max_eq_right (sub_nonpos.mpr hz.le),min_eq_right (nn z)]
 · intro n z;exact le_min (nn z) (le_max_right ..)
 · intro i j hij z
   exact min_le_min le_rfl (max_le_max (sub_le_sub_right (Nat.cast_le.mpr hij) _) le_rfl)
 · intro z
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [tendsto_natCast_atTop_atTop.eventually
     (eventually_ge_atTop (f z+ ‖z‖))] with n hn
   exact (min_eq_left (le_max_of_le_left (le_sub_iff_add_le.mpr hn))).symm
 · have q:=h.add PL.normed
   let x:=A.render (fun z=>f z+ ‖z‖)
   have l:=(tail_limit x 0).sqrt.const_sub (tr (A.render f))
   rw [Real.sqrt_zero,sub_zero] at l
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun n=> ?_)
     (fun n=>tr_mono (A.mono (p n) h (fun _=>min_le_left ..)))
   rw [sub_le_comm, ←A.tr_sub h (p n)]
   refine le_trans (tr_mono (A.mono (h.sub (p n)) ((q.add (PL.const (-n))).sup (PL.const 0))
     (fun z=> ?_))) ?_
   · unfold g
     rw [sub_le_comm]
     refine le_min (sub_le_self _ (le_max_right ..)) ?_
     linarith only [le_max_left (n-‖z‖) 0,le_max_left (f z+ ‖z‖ + -n) 0]
   · rw [A.render_sup (q.add (PL.const _)) (PL.const _),A.render_shift q,A.render_zero]
     apply Real.le_sqrt_of_sq_le
     simpa [tr_zero] using tr_sq_le (shift x (-n)⊔0) 0
theorem mean (h:PL f):HasMean A.law f (tr (A.render f)):=by
 have nn z:=abs_nonneg (f z)
 have g:=A.mean_nonneg (h.add h.absolute)
  (fun z=>neg_le_iff_add_nonneg'.mp (neg_le_abs (f z)))
 rw [A.tr_add h h.absolute] at g
 simpa using g.sub (A.mean_nonneg h.absolute nn)
instance:IsProbabilityMeasure A.law:=by
 have m:=A.mean (PL.const 1)
 have w:=ofReal_integral_eq_lintegral_ofReal m.1 (.of_forall fun _=>zero_le_one)
 rw [m.val,A.render_const,tr_shift] at w
 exact ⟨by simpa [tr_zero] using w.symm⟩
end Plane
end OAI.NumberTheory.RankCircuits.Velo
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
variable {P:Type*} [Lattice P] [Zero P] [Kit P] {f g:Label}
structure LL (L:Label→ℝ):Prop where
 add {f g:Label}:PL f→PL g→L (fun z=>f z+g z)=L f+L g
 scale {f:Label}:PL f→ ∀a:ℝ,L (fun z=>a*f z)=a*L f
namespace LL
variable {L M:Label→ℝ} (h:LL L)
include h
lemma zero:L (fun _=>0)=0:=by simpa using h.scale PL.first 0
lemma neg (p:PL f):L (fun z=> -f z)= -L f:=by simpa using h.scale p (-1)
lemma sub (p:PL f) (q:PL g):
  L (fun z=>f z-g z)=L f-L g:=by
 simp only [sub_eq_add_neg,h.add p q.neg,h.neg q]
lemma sort (p:PL f) (q:PL g):
  L (fun z=>min (f z) (g z))+L (fun z=>max (f z) (g z))=L f+L g:=by
 simp only [←h.add (p.inf q) (p.sup q),min_add_max,h.add p q]
lemma plus (k:LL M):LL (fun f=>L f+M f) where
 add p q:=by rw [h.add p q,k.add p q];ring
 scale p a:=by rw [h.scale p,k.scale p];ring
lemma minus (k:LL M):LL (fun f=>L f-M f) where
 add p q:=by rw [h.add p q,k.add p q];ring
 scale p a:=by rw [h.scale p,k.scale p];ring
lemma times (a:ℝ):LL (fun f=>a*L f) where
 add p q:=by rw [h.add p q];ring
 scale p b:=by rw [h.scale p];ring
lemma congr (e: ∀{f},PL f→M f=L f):LL M where
 add p q:=by rw [e (p.add q),e p,e q,h.add p q]
 scale p a:=by rw [e (p.scale _),e p,h.scale p]
end LL
lemma Plane.ll_tr (A:Plane P):LL (fun f=>tr (A.render f)):=
 ⟨A.tr_add,A.tr_scale⟩
structure Tilt (b:P→ℝ):Prop where
 zero:b 0=0
 conc (x y:P) {t}:UnitSeg t→
  (1-t)*b x+t*b y≤b (seg x y t)
 modular (x y:P):
  b x+b y≤b (x⊓y)+b (x⊔y)
abbrev Plane.Active (A:Plane P) (b:P→ℝ):Prop:=LL (fun f=>b (A.render f))
namespace Tilt
variable {b:P→ℝ} (h:Tilt b) (A:Plane P)
include h
lemma lower (p:PL f) (q:PL g) {t} (ht:UnitSeg t):
  (1-t)*b (A.render f)+t*b (A.render g)≤
   b (A.render (fun z=>(1-t)*f z+t*g z)):=by
 rw [A.render_seg p q ht]
 exact h.conc _ _ ht
lemma even_bound (p:PL f):
  b (A.render f)+b (A.render (fun z=> -f z))≤0:=by
 have k:=h.lower A p p.neg half
 rw [show (fun z=>(1-1/2)*f z+1/2*(-f z))=(fun _=>0) by funext;ring,
  A.render_zero,h.zero] at k
 linear_combination 2*k
lemma eq_linear {L:Label→ℝ} (lin:LL L) (bound: ∀{f},PL f→L f≤b (A.render f))
  (p:PL f):b (A.render f)=L f:=by
 refine le_antisymm ?_ (bound p)
 have k:=bound p.neg
 rw [lin.neg p] at k
 linear_combination k+h.even_bound A p
lemma active_of_odd
  (odd: ∀{f},PL f→0≤b (A.render f)+b (A.render (fun z=> -f z))):
  A.Active b:=by
 have sy {f} (p:PL f):
   b (A.render (fun z=> -f z))= -b (A.render f):=by
  linarith only [odd p,h.even_bound A p]
 have sc {f} (p:PL f) (a:ℝ):
   b (A.render (fun z=>a*f z))=a*b (A.render f):=by
  simpa only [one_mul] using ray_linear (f:=fun t=>b (A.render (fun z=>t*f z)))
   (by simp [h.zero])
   (fun x y t ht=>by
    simpa only [add_mul,mul_assoc] using h.lower A (p.scale x) (p.scale y) ht)
   (fun x=>by rw [show (fun z=> -x*f z)=(fun z=> -(x*f z)) by simp]
              exact odd (p.scale _))
   a
 refine ⟨?_,sc⟩
 have aux {f g} (p:PL f) (q:PL g):
   b (A.render f)+b (A.render g)≤b (A.render (fun z=>f z+g z)):=by
  have k:=h.lower A p q half
  rw [show (fun z=>(1-1/2)*f z+1/2*g z)=(fun z=>1/2*(f z+g z)) by funext;ring,
   sc (p.add q)] at k
  linear_combination 2*k
 intro f g p q
 refine le_antisymm ?_ (aux p q)
 have k:=aux p.neg q.neg
 rw [show (fun z=> -f z+ -g z)=(fun z=> -(f z+g z)) by funext;ring,
  sy p,sy q,sy (p.add q)] at k
 linear_combination k
lemma sort_bound (p:PL f) (q:PL g):
  b (A.render f)+b (A.render g)≤
   b (A.render (fun z=>min (f z) (g z)))+b (A.render (fun z=>max (f z) (g z))):=by
 rw [A.render_inf p q,A.render_sup p q]
 exact h.modular ..
lemma active_of_aff
  (odd: ∀v c,0≤b (shift (A.base v) c)+b (shift (A.base (-v)) (-c))):
  A.Active b:=by
 apply h.active_of_odd
 intro f p
 induction p with
 | aff x y c=>
  rw [show (fun z:Phase=> -(x*z.1+y*z.2+c))=
    (fun z=> -x*z.1+(-y)*z.2+ -c) by funext;ring,
   A.render_aff,A.render_aff]
  exact odd _ _
 | sup p q i j=>
  have k:=h.sort_bound A p.neg q.neg
  simp only [min_neg_neg,max_neg_neg] at k
  linear_combination i+j+k+h.sort_bound A p q+h.even_bound A (p.inf q)
 | inf p q i j=>
  have k:=h.sort_bound A p.neg q.neg
  simp only [min_neg_neg,max_neg_neg] at k
  linear_combination i+j+k+h.sort_bound A p q+h.even_bound A (p.sup q)
lemma active_of_axes
  (x: ∀t,0≤b (A.base (t,0))+b (A.base (-t,0)))
  (y: ∀t,0≤b (A.base (0,t))+b (A.base (0,-t)))
  (c: ∀t,0≤b (shift 0 t)+b (shift 0 (-t))):
  A.Active b:=by
 apply h.active_of_aff
 rintro ⟨s,t⟩ u
 have k (s t u:ℝ):
   (b (A.base (4*s,0))+b (A.base (0,4*t)))/4+b (shift 0 (2*u))/2≤
    b (shift (A.base (s,t)) u):=by
  have m:=h.lower A (PL.dir (4*s) 0) (PL.dir 0 (4*t)) half
  have ma:(fun z:Phase=>(1-1/2)*(4*s*z.1+0*z.2)+1/2*(0*z.1+4*t*z.2))=
    (fun z=>2*s*z.1+2*t*z.2):=by funext;ring
  rw [ma,A.render_dir,A.render_dir,A.render_dir] at m
  have n:=h.lower A (PL.dir (2*s) (2*t)) (PL.const (2*u)) half
  have na:(fun z:Phase=>(1-1/2)*(2*s*z.1+2*t*z.2)+1/2*(2*u))=
    (fun z=>s*z.1+t*z.2+u):=by funext;ring
  rw [na,A.render_dir,A.render_const,A.render_aff] at n
  linear_combination m/2+n
 have ks:=k (-s) (-t) (-u)
 simp only [mul_neg] at ks
 change 0≤_+b (shift (A.base (-s,-t)) (-u))
 linear_combination k s t u+ks+x (4*s)/4+y (4*t)/4+c (2*u)/2
end Tilt
end OAI.NumberTheory.RankCircuits.Velo
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
open MeasureTheory Filter Topology
def hinge (x:ℝ):ℝ:=(max x 0)^2
lemma hinge_mono:Monotone hinge:=
 fun _ _ h=>pow_le_pow_left₀ (le_max_right ..) (max_le_max_right 0 h) 2
lemma hinge_split (x y:ℝ):hinge (x-y)+hinge (y-x)=(x-y)^2:=by
 unfold hinge
 rcases le_total x y with h|h
 · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
   ring
 · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
   ring
lemma hinge_taylor (x c:ℝ):
   |hinge (x+c)-hinge x-2*c*max x 0| ≤c^2:=by
 unfold hinge
 rw [abs_le]
 rcases le_total x 0 with h|h
 · rw [max_eq_right h]
   rcases le_total (x+c) 0 with k|k
   · rw [max_eq_right k]
     constructor<;>nlinarith
   · rw [max_eq_left k]
     constructor<;>nlinarith
 · rw [max_eq_left h]
   rcases le_total (x+c) 0 with k|k
   · rw [max_eq_right k]
     constructor<;>nlinarith [sq_nonneg (x+c)]
   · rw [max_eq_left k]
     constructor<;>nlinarith
lemma quadratic_zero (d:ℝ→ℝ→ℝ) (add: ∀s t u,d s u=d s t+d t u)
  {C:ℝ} (bound: ∀s t, |d s t| ≤C*(t-s)^2) (s t:ℝ):d s t=0:=by
 have g (n:ℕ): |d s t| ≤(1/2)^n*(C*(t-s)^2):=by
  induction n generalizing s t with
  | zero=>simpa using bound s t
  | succ n ih=>
    rw [add s ((s+t)/2) t,pow_succ]
    exact (abs_add_le ..).trans ((add_le_add (ih ..) (ih ..)).trans (le_of_eq (by ring)))
 have h:Tendsto (fun n:ℕ=>(1/2:ℝ)^n) atTop (𝓝 0):=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
 simpa using ge_of_tendsto' (h.mul_const _) g
section
variable {X:Type*} [MeasurableSpace X] {μ:Measure X} {f g:X→ℝ} {a:ℝ}
lemma HasMean.scale (h:HasMean μ f a) (c:ℝ):
   HasMean μ (fun x=>c*f x) (c*a):=
 ⟨h.1.const_mul _,by rw [integral_const_mul,h.val]⟩
lemma HasMean.near [IsProbabilityMeasure μ] (h:HasMean μ f a)
  (meas:Measurable g) {C:ℝ} (b: ∀x, |g x-f x| ≤C):
  Integrable g μ∧ |(∫x,g x ∂μ)-a| ≤C:=by
 have p: ∀ᵐ x ∂μ, ‖g x-f x‖ ≤C:= .of_forall fun x=>by
  rw [Real.norm_eq_abs];exact b x
 have hi:Integrable (g-f) μ:=
  .of_bound (meas.aestronglyMeasurable.sub h.1.aestronglyMeasurable) C p
 have k:Integrable g μ:=by simpa using hi.add h.1
 refine ⟨k,?_⟩
 have H:=norm_integral_le_of_norm_le_const p
 rw [integral_sub k h.1,h.val] at H
 simpa using H
lemma hasMean_increments {F:ℝ→X→ℝ} {Q:ℝ→ℝ} {C:ℝ}
  (bound: ∀s t,Integrable (fun x=>F t x-F s x) μ∧
   |(∫x,F t x-F s x ∂μ)-(Q t-Q s)| ≤C*(t-s)^2)
  (s t:ℝ):
  HasMean μ (fun x=>F t x-F s x) (Q t-Q s):=by
 refine ⟨(bound s t).1,sub_eq_zero.mp (quadratic_zero _ ?_ (fun a b=>(bound a b).2) s t)⟩
 intro a b c
 have h:=integral_add (bound b c).1 (bound a b).1
 simp only [sub_add_sub_cancel] at h
 rw [h]
 ring
end
namespace Plane
variable {P:Type*} [Lattice P] [Zero P] [Kit P] (A:Plane P) {f g:Label}
lemma mean_hinge (h:PL f) (k:PL g):
   HasMean A.law (fun z=>hinge (f z-g z)) (D (A.render f⊔A.render g) (A.render g)):=by
 let F t z:=hinge (f z-g z+t)
 let Q t:=D (shift (A.render f) t⊔A.render g) (A.render g)
 have meas (t):Measurable (F t):=
   (((h.sub k).add (PL.const t)).sup (PL.const 0)).cont.measurable.pow_const _
 have inc: ∀s t,HasMean A.law (fun z=>F t z-F s z) (Q t-Q s):=by
   refine hasMean_increments (C:=2) (fun s t=> ?_)
   have hs:=h.add (PL.const s)
   have m:=((A.mean (hs.sup k)).sub (A.mean k)).scale (2*(t-s))
   rw [A.render_sup hs k,A.render_shift h] at m
   obtain ⟨i,b⟩:=m.near ((meas t).sub (meas s)) (C:=(t-s)^2) (fun z=>by
    change |F t z-F s z-2*(t-s)*(max (f z+s) (g z)-g z)| ≤_
    unfold F
    rw [←max_sub_sub_right,sub_self,show f z+s-g z= f z-g z+s by ring,
     show f z-g z+t= f z-g z+s+(t-s) by ring]
    exact hinge_taylor ..)
   refine ⟨i, ?_⟩
   have d:=D_taylor (shift (A.render f) s) (A.render g) (t-s)
   rw [shift_add,add_sub_cancel] at d
   rw [two_mul]
   exact le_trans (abs_sub_le ..) (add_le_add b ((abs_sub_comm ..).trans_le d))
 suffices HasMean A.law (F 0) (Q 0) by simpa [F,Q]
 refine HasMean.monotone_limit (fun n=>inc (-n) 0) ?_ ?_ (meas _) ?_ ?_
 · intro n z
   exact sub_nonneg.mpr (hinge_mono (by simp))
 · intro i j hij z
   exact sub_le_sub_left (hinge_mono (add_le_add le_rfl (neg_le_neg (Nat.cast_le.mpr hij)))) _
 · intro z
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f z-g z))]
    with n hn
   have e:F (-n) z=0:=by
    unfold F hinge
    rw [←sub_eq_add_neg,max_eq_right (sub_nonpos.mpr hn)]
    norm_num
   rw [e,sub_zero]
 · have L:=(tail_limit (A.render f) (A.render g)).const_sub (Q 0)
   rwa [sub_zero] at L
theorem distance (h:PL f) (k:PL g):
  HasMean A.law (fun z=>(f z-g z)^2) (D (A.render f) (A.render g)):=by
 have p:=(A.mean_hinge h k).add (A.mean_hinge k h)
 simp only [hinge_split] at p
 rw [sup_comm (A.render g),D_sym _ (A.render f),add_comm,D_top] at p
 exact p
lemma square (h:PL f):
  HasMean A.law (fun z=>(f z)^2) (D (A.render f) 0):=by
 simpa using A.distance h (PL.const 0)
lemma product (h:PL f) (k:PL g):
   HasMean A.law (fun z=>f z*g z) (pair (A.render f) (A.render g)):=by
 convert ((((A.square h).add (A.square k)).sub (A.distance h k)).scale (1/2)) using 1
 · funext z;ring
 · unfold pair;ring
end Plane
end OAI.NumberTheory.RankCircuits.Velo
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
variable {P:Type*} [Lattice P] [Zero P] [Kit P] {Q:Type*} [Lattice Q] [Zero Q] [Kit Q]
variable {f g:Label} {x y:P}
lemma D_seg_left (x y:P) {t} (ht:UnitSeg t):
  D (seg x y t) x≤ t^2*D x y:=by
 refine le_trans (cat _ _ _ ht) (le_of_eq ?_)
 rw [D_self,D_sym y x]
 ring
lemma D_seg_right (x y:P) {t} (ht:UnitSeg t):
  D (seg x y t) y≤(1-t)^2*D x y:=by
 refine le_trans (cat _ _ _ ht) (le_of_eq ?_)
 rw [D_self]
 ring
lemma D_chain {z:P} (h:x≤y) (k:y≤z):
  D x y+D y z≤D x z:=by
 have m:=sorting x y z y
 rwa [inf_eq_left.mpr h,sup_eq_right.mpr h,inf_eq_right.mpr k,
  sup_eq_left.mpr k,D_self,add_zero] at m
structure Shrinks (T:P→Q):Prop where
 mono:Monotone T
 bound (x y:P):D (T x) (T y)≤D x y
namespace Shrinks
variable {T:P→Q} (h:Shrinks T)
include h
lemma map_sup (e:D (T x) (T y)=D x y):T (x⊔y)=T x⊔T y:=by
 have k:T x⊔T y≤T (x⊔y):=sup_le (h.mono le_sup_left) (h.mono le_sup_right)
 symm
 apply eq_of_D
 have l:=(D_chain le_sup_left k).trans (h.bound ..)
 have r:=(D_chain le_sup_right k).trans (h.bound ..)
 rw [D_sym (T y),D_sym y] at r
 linear_combination (l+r+D_top x y-D_top (T x) (T y)-e)/2
lemma map_inf (e:D (T x) (T y)=D x y):T (x⊓y)=T x⊓T y:=by
 have k:T (x⊓y)≤T x⊓T y:=le_inf (h.mono inf_le_left) (h.mono inf_le_right)
 apply eq_of_D
 have l:=(D_chain k inf_le_left).trans (h.bound ..)
 have r:=(D_chain k inf_le_right).trans (h.bound ..)
 rw [D_sym _ (T x),D_sym _ x] at l
 linear_combination (l+r+D_bot x y-D_bot (T x) (T y)-e)/2
lemma map_seg (e:D (T x) (T y)=D x y) {t} (ht:UnitSeg t):
  T (seg x y t)= seg (T x) (T y) t:=by
 symm
 apply eq_of_D
 refine le_trans (cat _ _ _ ht) ?_
 rw [D_sym (T x),D_sym (T y),e]
 have l:=mul_le_mul_of_nonneg_left ((h.bound ..).trans (D_seg_left x y ht)) ht.compl.1
 have r:=mul_le_mul_of_nonneg_left ((h.bound ..).trans (D_seg_right x y ht)) ht.1
 linear_combination l+r
end Shrinks
structure Push (b:P→ℝ) (T:P→P) (K:ℝ):Prop extends Shrinks T where
 fixed (x:P):D (T x) x=K
 upper (x y:P):D (T x) y≤D x y+K+2*(b x-b y)
namespace Push
variable {A:Plane P} {b:P→ℝ} {T:P→P} {K:ℝ}
 (h:Push b T K) (k:A.Active b)
include h k
omit k in
lemma exact_of_mid {y z:P} (x:P) (e:seg y z (1/2)=x)
  (lin:b y+b z=2*b x):
  D (T x) y=D x y+K+2*(b x-b y):=by
 refine le_antisymm (h.upper ..) ?_
 have l:=D_seg_left y z half
 have r:=D_seg_right y z half
 rw [e] at l r
 have a:=cat y z (T x) half
 rw [e,D_sym _ (T x),h.fixed,D_sym y (T x),D_sym z (T x)] at a
 linear_combination l+r+2*a+h.upper x z-2*lin
lemma D_render (p:PL f) (q:PL g):
   D (T (A.render f)) (A.render g)=
    D (A.render f) (A.render g)+K+2*(b (A.render f)-b (A.render g)):=by
 refine h.exact_of_mid (z:=A.render (fun z=>2*f z-g z)) _ ?_ ?_
 · rw [←A.render_seg q ((p.scale 2).sub q) half]
   congr 1
   funext z;ring
 · linear_combination k.sub (p.scale 2) q+k.scale p 2
lemma sharp (p:PL f) (q:PL g):
  D (T (A.render f)) (T (A.render g))=D (A.render f) (A.render g):=by
 refine le_antisymm (h.bound ..) ?_
 have r:=D_quad (T (A.render f)) (A.render g) (T (A.render g)) (A.render f)
 rw [h.D_render k p q,h.D_render k q p,D_sym (A.render g) (T _),
  D_sym (A.render g) (A.render f),h.fixed,h.fixed] at r
 linear_combination r
lemma sup (p:PL f) (q:PL g):
  T (A.render (fun z=>max (f z) (g z)))=T (A.render f)⊔T (A.render g):=by
 rw [A.render_sup p q,h.toShrinks.map_sup (h.sharp k p q)]
lemma inf (p:PL f) (q:PL g):
  T (A.render (fun z=>min (f z) (g z)))=T (A.render f)⊓T (A.render g):=by
 rw [A.render_inf p q,h.toShrinks.map_inf (h.sharp k p q)]
lemma chord (p:PL f) (q:PL g) {t} (ht:UnitSeg t):
  T (A.render (fun z=>(1-t)*f z+t*g z))=
   seg (T (A.render f)) (T (A.render g)) t:=by
 rw [A.render_seg p q ht,h.toShrinks.map_seg (h.sharp k p q) ht]
end Push
end OAI.NumberTheory.RankCircuits.Velo
end
end
end
