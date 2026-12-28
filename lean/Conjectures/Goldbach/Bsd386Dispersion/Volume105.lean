import Conjectures.Goldbach.Bsd386Dispersion.Volume102
import Conjectures.Goldbach.Bsd386Dispersion.Volume104
import Mathlib.LinearAlgebra.Matrix.Rank
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.P2.Assembly.Lab
open Primary SharedCat
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι}
  {r:Option Level → ℝ}
  (l:Lab p r)
open Score Real
variable (R:Register p) {A:Pole} {d:ℝ}
private def unitScore (A:Pole) (d:ℝ):=((R.depth A).scale d⁻¹).shift (-1)
private lemma unit_bounds (ha:0<A) (hl:A.AtLevel R.F)
  (hd:0<d) (hw:d=p.W/A.width):
  const (-1)≤unitScore R A d∧unitScore R A d≤0:=by
 have h:=R.depth_le ha hl
 rw [← hw] at h
 constructor
 · simpa [unitScore] using
    shift_mono (scale_mono d⁻¹ (R.depth_nonneg ha hl)) (le_refl (-1))
 · simpa [unitScore,scale_const (inv_pos.mpr hd).le,hd.ne'] using!
    shift_mono (scale_mono d⁻¹ h) (le_refl (-1))
private lemma unit_level (ha:0<A) (hl:A.AtLevel R.F) (hd:0<d) (t):
  (unitScore R A d).level t=R.cut (((t+1)*d)⁺ • A):=by
 simp [unitScore,level_scale _ (inv_pos.mpr hd),R.depth_level ha hl]
private lemma test (a:Route) (n:ℕ) (ok:a.tint.Allowed (Set.Iic (l.reg n).F))
  (hd:0<d) (hw:d=p.W/a.target.pole.width)
  (x) (hx:exp x*d=1):
  Transport.TwinTest (l.reg n).loc a.sec
   (unitScore (l.reg n) a.target.pole d) (unitScore (l.reg n) (a.pool x) d):=by
 let R:=l.reg n
 have hf:0<a.target.pole:=
  lt_of_le_of_ne a.target.pole_nonneg fun e => a.target.width_pos.ne
   (by rw [← e,Pole.width_zero])
 have hz:=a.pool_pos x
 have hl:=a.atLevel_target ok
 have hl':=a.pool_atLevel x ok
 obtain ⟨f₀,f₁⟩:=unit_bounds R hf hl hd hw
 refine ⟨⟨f₀,f₁,unit_bounds R hz hl' hd (by rwa [a.pool_width])⟩,
  fun t => ?_,fun t => ?_,fun t => ?_, ?_⟩
 · rw [unit_level R hf hl hd,unit_level R hz hl' hd,
    R.size_cut (smul_nonneg (posPart_nonneg _) hf.le) (hl.smul _),
    R.size_cut (smul_nonneg (posPart_nonneg _) hz.le) (hl'.smul _),
    Pole.width_smul,Pole.width_smul,a.pool_width]
 · rw [unit_level R hf hl hd]
   exact R.comp_cut (smul_nonneg (posPart_nonneg _) hf.le) (hl.smul _)
 · rw [unit_level R hf hl hd]
   exact l.cost_pin n (a.target.isPin_pole.smul _)
 · intro r s hr hrs hs
   have hlt:=mul_lt_mul_of_pos_right (add_lt_add_left (neg_lt_neg hrs) 1) hd
   have hn:0≤(-s+1)*d:=mul_nonneg (by linarith) hd.le
   rw [unit_level R hf hl hd,unit_level R hz hl' hd,
    posPart_of_nonneg hn,posPart_of_nonneg (hn.trans hlt.le)]
   rcases hn.eq_or_lt with e|ht
   · rw [← e,zero_smul,R.cut_zero]
     exact (l.tests n).le_of_le le_top
   rw [show s-r=exp x*((-r+1)*d-(-s+1)*d) by linear_combination (r-s)*hx]
   refine ((l.tests n).period p.W_pos).digit a x ok ht hlt ?_
   rw [ite_eq_left rfl,mul_assoc,← (div_eq_iff a.target.width_pos.ne').mp hw.symm]
   exact mul_le_of_le_one_left p.W_pos.le (by linarith)
lemma finite_pin (a:Route):
  l.tr.Rec (fun n => (l.reg n).depth a.target.pole):=by
 let d:=p.W/a.target.pole.width
 have hd:0<d:=div_pos p.W_pos a.target.width_pos
 let x:=log d⁻¹
 have hx:exp x*d=1:=by rw [exp_log (inv_pos.mpr hd),inv_mul_cancel₀ hd.ne']
 have hz:=l.anchor (a.pool_isAnchor x) (a.pool_pos x)
 have h:l.tr.Rec (fun n => unitScore (l.reg n) a.target.pole d):=
  l.receives a.sec ((hz.scale d⁻¹).shift (-1))
   ((l.growsTint _).mono fun _ ok => l.test a _ ok hd rfl x hx)
 refine ((h.shift 1).scale d).congr (.of_forall fun n => ?_)
 apply Score.ext; intro t
 simp [unitScore,level_scale _ hd,level_scale _ (inv_pos.mpr hd),hd.ne']
end BSD.P2.Assembly.Lab
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory CategoryTheory MonoidalCategory
open H.Restrict SharedCat
variable {P:Places} {G:Rig} {σ:Scale}
namespace HSystem
variable (T:HSystem P G) (A:G)
lemma ambient_ar:IsAR P.weight (T.solar A) T.h:=T.isAR _
abbrev ambient:Body (Inds (T.gen.pt A)) P.weight where
 C:=T.gen.pt A
 L v:=(T.loc v).pt A
 R v:=T.solar A v
 h:=T.h
 ar:=T.ambient_ar _
 χ:=Inds.val
 χ_ind x:=x.isInd
 χ_le := .rfl
 χ_onto h:=⟨⟨_,h⟩,rfl⟩
 χ_vol _:=rfl
end HSystem
namespace Realm
variable {B:Anchored P G σ} {Q:Bouquet B}
variable {L:Type*} [Category* L] [Preadditive L] {F:L ⥤ Lab σ}
variable (r:Realm Q F)
def twin (X:L) (d:HasDyadic (Q.set none (F.obj X).label)):
  Twin (r.body X) (B.ambient (B.F.obj (F.obj X).label)) where
 lift:=(r.gen X).view
 lift_zero:=(r.gen X).view_zero
 dist_lift:=(r.gen X).view_dist
 loc v x y:=by
  change dist (B.R v _) (B.R v _)=_
  rw [← loc_R, ← loc_R,Portal.view_dist]
 height x:=(r.height ..).le
 prox s _ _ hx hy:=(r.mini X s hx hy).symm
 mass:=B.gen.mass_eq _
 dyadic k:=by
  obtain ⟨e⟩:=d k
  let p:=r.gen X
  refine ⟨fun f => e.map (fun i => p.view (f i)),fun x => e.diagonal (p.view_mem x),
   fun f => e.gaussian (fun _ => p.view_mem _),fun f g => ?_⟩
  refine (e.dist_sq (fun i => p.view_mem (f i)) (fun i => p.view_mem (g i))).trans ?_
  exact Finset.expect_congr rfl fun i _ => congrArg (· ^ 2) (p.view_dist ..)
end Realm
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CurveBSD.BSD.P2.Count CategoryTheory CategoryTheory Limits SharedCat Module Filter Topology
namespace Canvas
variable {ι:Type} [Fintype ι] [DecidableEq ι] (C:Canvas)
 (P:ι → Pencil) {a:ι → ℚ} (i:ι)
lemma volume_tail (a:ι → ℚ):
  volume a=(a i:ℝ)*volume (fun j:{j // j≠i} => a j):=by
 rw [volume_eq_prod,volume_eq_prod]
 exact Fintype.prod_eq_mul_prod_subtype_ne (fun j=> (a j:ℝ)) i
lemma dimVol_rank_matrix (ha : ∀ j,0<a j) (x:(P i).Point)
  {m:ℕ → ℕ} {t:ℝ} (hm:C.Rows m t):
  dimVol (C.scale ι) (fun n=> (matrix P a i x n 0 (m n)).rank) =
   volume a*(min (a i:ℝ) t/(a i:ℝ))/(C.F.degree*C.c):=by
 let I:={j // j≠i}
 let b (j:I):=a j
 let M:Mat (C.coords P a) (C.window P a i hm):=
  fun n=> matrix P a i x n 0 (m n)
 have he:volume a*(min (a i:ℝ) t/(a i:ℝ)) =
   volume b⁺ * min (a i:ℝ) t:=by
  rw [volume_tail i,posPart_of_nonneg (show 0≤b from fun _=> (ha _).le),
   mul_comm (a i:ℝ),mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast (ha i).ne')]
 rw [he]
 apply tendsto_nhds_unique (tendsto_dimVol_rank M)
 apply C.normalized_tendsto
 apply ((tendsto_card_box (fun j:I=> P j) b C.u).mul
  ((P i).tendsto_rank_taylor x (ha i).le C.u.tendsto_factorial hm)).congr
 intro n
 dsimp only [M]
 rw [div_mul_div_comm,matrix,rank_block,Nat.card_eq_fintype_card (α:=Box ..),
  Nat.cast_mul,strip_zero,card_tail i,add_comm,pow_succ]
 rfl
variable {C P i} {x:(P i).Point}
lemma jet_length_bound_of_bound [(P i).IsArith] (ha : ∀ j,0<a j)
  (hx:(P i).GoodPoint x C.F) {q:Pole} (hq:q.Valid C.F) (hq':0≤q)
  {p:Pole} (hp:p.Valid C.F) (t:ℝ)
  (h:t⁺ ≤ (a i:ℝ) → MatBound (C.scale ι) C.F q
   (fun n=> matrix P a i x n 0 (rows t n))):
  max 0 (1-max t 0/(a i:ℝ))*len (C.obj P a p) -
   size ((C.jetScore P a p i x).level t)∈Set.Icc 0 (volume a/C.c*q.width):=by
 let r:=volume a/C.c
 have hr:0≤r:=div_nonneg (volume_pos ha).le C.c_pos.le
 have hw:0≤q.width:=Pole.width_nonneg hq'
 have hw':=mul_nonneg hr hw
 change _∈Set.Icc 0 (r*q.width)
 have hai:0<(a i:ℝ):=by exact_mod_cast ha i
 rcases le_total (a i:ℝ) t with ht | ht
 · have ht':(C.jetScore P a p i x).level t=⊥:=
    bot_unique (((C.jetScore P a p i x).antitone ht).trans (jetScore_end hp hx).le)
   rw [ht',size_bot,max_eq_left (sub_nonpos.mpr ((one_le_div hai).mpr
    (ht.trans (le_max_left _ _)))),zero_mul,sub_zero]
   exact ⟨le_rfl,hw'⟩
 have ht':t⁺ ≤ (a i:ℝ):=max_le ht hai.le
 rw [show max t 0=t⁺ from rfl,max_eq_right (sub_nonneg.mpr ((div_le_one hai).mpr ht'))]
 let u:=t⁺ / (a i:ℝ)
 have hu:0≤u:=div_nonneg (posPart_nonneg _) hai.le
 have hu':u≤1:=(div_le_one hai).mpr ht'
 have hm:=Rows.rows C t
 let d:=C.window P a i hm
 let M:Mat (C.coords P a) d:=fun n=> matrix P a i x n 0 (rows t n)
 let f:=roomMap (C.coords P a) d C.F p (p+q) M
 have hM:MatBound (C.scale ι) C.F (p+q-p) M:=by
  rw [add_sub_cancel_left]
  exact h ht'
 have hj:(C.jetScore P a p i x).level t=kernelSubobject f:=by
  rw [jetScore_level hp hx]
  exact (jetTest_kernel hp (hp.add hq) hM
   (Eventually.of_forall fun _ _=> vanish_matrix ..)).jetCut hp
 have hd:dimVol (C.scale ι) (fun n=> (M n).rank)*C.F.degree=u*r:=by
  rw [dimVol_rank_matrix C P i ha x hm,min_eq_right ht',
   mul_comm (C.F.degree:ℝ), ←div_div,div_mul_cancel₀ _ (by
    exact_mod_cast C.F.degree_pos.ne')]
  exact (mul_div_right_comm ..).trans (mul_comm ..)
 have he:(1-u)*len (C.obj P a p)-size ((C.jetScore P a p i x).level t)
   = rk f-u*r*p.width⁺ := by
  have hl:len (C.obj P a p)=r*p.width⁺ := by
   rw [len_obj,posPart_of_nonneg (show 0≤a from fun j=> (ha j).le)]
  rw [hj,sub_mul,one_mul,sub_right_comm, ←size_kernel_add_rk f, add_sub_cancel_left,size_kernel_add_rk,hl,mul_assoc]

 change (1-u)*_-_∈_
 rw [he]
 constructor
 · rw [sub_nonneg, ←hd]
   exact le_rk_roomMap hp (hp.add hq) hM
 · apply sub_le_iff_le_add'.mpr
   calc
    rk f≤_:=rk_roomMap_le hp (hp.add hq) hM
    _≤u*r*(p.width⁺+q.width):=by
     rw [hd,Pole.width_add]
     exact mul_le_mul_of_nonneg_left
      (max_le (add_le_add (le_posPart _) le_rfl)
       (add_nonneg (posPart_nonneg _) hw)) (mul_nonneg hu hr)
    _≤_:=by rw [mul_add,mul_assoc _ _ q.width]; exact add_le_add le_rfl (mul_le_of_le_one_left hw' hu')
lemma jet_length_exact [(P i).IsArith] (ha : ∀ j,0<a j)
  (hx:(P i).GoodPoint x C.F)
  (hbin : ∀ m r,PowerSeries.coeff r ((P i).term x m)∈({0,1}:Set Qbar))
  {p:Pole} (hp:p.Valid C.F) (t:ℝ):
  size ((C.jetScore P a p i x).level t) =
   max 0 (1-max t 0/(a i:ℝ))*len (C.obj P a p):=by
 have hM:MatBound (C.scale ι) C.F 0 (fun n=> matrix P a i x n 0 (rows t n)):=by
  apply (Bound.one (I:=fun _=> Unit)).of_range
  refine Eventually.of_forall fun n ⟨j,k⟩ => ?_
  simp only [Pi.one_apply,Set.mem_range,exists_const,eq_comm (a:=(1:Qbar))]
  rcases matrix_entry P a i x n 0 (rows t n) j k with hz|he
  · exact Or.inl hz
  · rw [he]
    exact hbin ..
 have h:=jet_length_bound_of_bound ha hx Pole.Valid.zero le_rfl hp t (fun _=> hM)
 symm
 simpa [sub_eq_zero] using h
end CurveBSD.BSD.P2.Canvas
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
namespace Canvas
open CategoryTheory CategoryTheory Limits SharedCat CurveBSD.BSD.P2.Count CountCat Filter Topology Function
namespace Spectate
section
variable {σ τ:Scale} {R:Copies σ τ} {c:Coords σ} {c':Coords τ}
  (r : ∀ n,c' n → R.blocks n×c n)
private def route:R.Move c c':=fun n =>
 { toFun:=fun x k=> x (r n k).1 (r n k).2
   map_zero':=rfl
   map_add':=fun _ _=> rfl }
private lemma safe_route {F:Level} {p:Pole} (hp:p.Valid F):
  (route r).Safe F p F (p+0):=by
 rw [add_zero]
 refine ⟨hp,hp,?_⟩
 intro I x hx
 exact (R.resize_bound hx).reindex (fun n (k:I n×c' n)=> ((k.1,(r n k.2).1),(r n k.2).2))
private lemma faithful_route {F:Level} (hr : ∀ n,Surjective (r n)):
  (route r).Faithful F:=Eventually.of_forall fun n _ _ _ _ h=> by
 funext b j
 obtain ⟨k,hk⟩:=hr n (b,j)
 simpa [route,hk] using congrFun h k
end
open Classical
variable {ι κ:Type} (f:ι → κ) (Q:κ → Pencil) (b:κ → ℚ) (n:ℕ)
private abbrev Extra:={k // k∉Set.range f}
private abbrev Fresh:=Box (fun k:Extra f=> Q k) (fun k=> b k) n
private def unpair (h:Injective f):ι⊕Extra f ≃ κ:=
 (Equiv.sumCongr (Equiv.ofInjective f h) (Equiv.refl _)).trans (Equiv.sumCompl _)
private def proj (m:Box Q b n):Fresh f Q b n×Box (Q∘f) (b∘f) n:=
 (fun k=> m k,fun i=> m (f i))
private lemma surjective_proj (h:Injective f):Surjective (proj f Q b n):=by
 let e:=((Equiv.piCongrLeft' (fun k=> (Q k).HMon (degrees Q b n k))
  (unpair f h).symm).trans (Equiv.sumPiEquivProdPi _)).trans (Equiv.prodComm _ _)
 exact e.surjective
private abbrev Rest (i:κ):=
 Box (fun k:{k // k≠i} => Q k) (fun k=> b k) n
private def tail (h:Injective f) (i:ι) (m:Rest Q b n (f i)):
  Fresh f Q b n×Rest (Q∘f) (b∘f) n i:=
 (fun k=> m ⟨k,fun e=> k.2 ⟨_,e.symm⟩⟩,fun j=> m ⟨f j,h.ne j.2⟩)
private lemma tail_split (h:Injective f) (i:ι) (m:Rest Q b n (f i)) (k):
  proj f Q b n ((split Q b (f i) n).symm (k,m)) =
   ((tail f Q b n h i m).1,
    (split (Q∘f) (b∘f) i n).symm (k,(tail f Q b n h i m).2)):=by
 generalize e:(split Q b (f i) n).symm (k,m)=z
 rw [Equiv.symm_apply_eq] at e
 obtain ⟨rfl,rfl⟩:=Prod.ext_iff.mp e
 exact Prod.ext rfl (((split (Q∘f) (b∘f) i n).eq_symm_apply).mpr rfl)
private lemma surjective_tail (h:Injective f) (i:ι):Surjective (tail f Q b n h i):=by
 rintro ⟨x,y⟩
 let k:(Q (f i)).HMon (degrees Q b n (f i)):=Classical.ofNonempty
 obtain ⟨z,e⟩:=surjective_proj f Q b n h (x,(split (Q∘f) (b∘f) i n).symm (k,y))
 obtain ⟨e₁,e₂⟩:=Prod.ext_iff.mp e
 have e₃:=congrArg Prod.snd ((split (Q∘f) (b∘f) i n).eq_symm_apply.mp e₂)
 exact ⟨(split Q b (f i) n z).2,Prod.ext e₁ e₃⟩
private def win (h:Injective f) (i:ι) (m) (w:Window Q b (f i) n m):
  Fresh f Q b n×Window (Q∘f) (b∘f) i n m:=
 let v:=tail f Q b n h i w.2
 (v.1,(w.1,v.2))
private lemma surjective_win (h:Injective f) (i:ι) (m):Surjective (win f Q b n h i m):=by
 rintro ⟨x,j,y⟩
 obtain ⟨z,e⟩:=surjective_tail f Q b n h i (x,y)
 exact ⟨(j,z),by simp [win,e]⟩
variable [Fintype ι] [Fintype κ]
private lemma switch (h:Injective f) (i:ι) (x:(Q (f i)).Point) (m)
  (z:Fresh f Q b n → Box (Q∘f) (b∘f) n → Qbar) (w):
  (let v:=win f Q b n h i m w
   (matrix (Q∘f) (b∘f) i x n 0 m).mulVec (z v.1) v.2) =
  (matrix Q b (f i) x n 0 m).mulVec (fun k=> z (proj f Q b n k).1 (proj f Q b n k).2) w:=by
 simp only [win,matrix,block_mulVec,Equiv.refl_apply]
 simp only [tail_split f Q b n h]
 rfl
private lemma volume_fresh (h:Injective f):
  volume (b∘f)*volume (fun k:Extra f=> b k)=volume b:=by
 simp only [volume_eq_prod]
 rw [←Equiv.prod_comp (unpair f h) (fun k=> (b k:ℝ)),Fintype.prod_sum_type]
 rfl
variable (C:Canvas)
private abbrev copies (h:Injective f) (hb : ∀ j,0<b j):
  Copies (C.scale ι) (C.scale κ) where
 blocks:=⟨Fresh f Q b⟩
 factor:=volume (fun k:Extra f=> b k)
 pos:=volume_pos fun _=> hb _
 same:=rfl
 k:=rfl
 limit:=by
  have hv:(fun k:Extra f=> b k)⁺ = (fun k:Extra f=> b k):=
   posPart_of_nonneg (show 0≤fun k:Extra f=> b k from fun _=> (hb _).le)
  have ht:=tendsto_card_box (fun k:Extra f=> Q k) (fun k=> b k) C.u
  rw [hv] at ht
  apply ht.congr
  intro n
  have hk:(n.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [div_eq_div_iff (pow_ne_zero _ hk) ((C.scale κ).s_pos n).ne',
    scale_s,scale_s, ←Nat.card_congr (unpair f h),Nat.card_sum,pow_succ,
    pow_add,pow_succ]
  ring!
private def carry (h:Injective f) (hb : ∀ j,0<b j):
  Carry (copies f Q b C h hb) 0 f Q (b∘f) b where
 le:=le_rfl
 valid := .zero
 width:=Pole.width_zero
 vol:=by
  rw [posPart_of_nonneg (show 0≤b∘f from fun i=> (hb _).le),
    posPart_of_nonneg (show 0≤b from fun i=> (hb _).le),
    div_mul_eq_mul_div, ←volume_fresh f b h]
 move:=route (proj f Q b)
 safe:=safe_route _
 faithful:=faithful_route _ fun n=> surjective_proj f Q b n h
 blade i t:=by
  refine ⟨route (fun n=> win f Q b n h i (rows t n)),
   safe_route _,faithful_route _ (fun n=> surjective_win f Q b n h i _),?_⟩
  intro x n z
  exact funext (switch f Q b n h i x _ z)
end Spectate
private lemma enough {ι:Type} {P:ι → Pencil} [∀ i,(P i).IsArith] (e:Term (Marker P)):
  ∀ᶠ F in atTop, ∀ m∈e.vars,m.AtLevel F:=by
 apply (eventually_all_finset _).mpr
 intro m _
 cases m with
 | pin d=> exact d.eventually_atLevel.mono fun _ h _=> h
 | jet i x=> exact (P i).eventually_goodPoint x
lemma reference_rename {ι κ:Type} [Finite ι] [Finite κ]
  {P:ι → Pencil} {Q:κ → Pencil} {a:ι → ℚ} {b:κ → ℚ}
  (f:ι → κ) (hf:Function.Injective f) (hP : ∀ i,P i=Q (f i))
  (ha : ∀ i,a i=b (f i))
  (hQ : ∀ j,(Q j).IsArith) (hb : ∀ j,0<b j)
  (u:Factorial) (w:ℝ) (e:Term (Marker P)) (t:ℝ):
  reference u Q b w (e.rename (Marker.map f hP)) t=reference u P a w e t:=by
 obtain rfl:P=Q∘f:=funext hP
 obtain rfl:a=b∘f:=funext ha
 classical
 cases nonempty_fintype ι
 cases nonempty_fintype κ
 have : ∀ i,((Q∘f) i).IsArith:=fun i=> hQ _
 let e':Term (Marker Q):=e.rename (Marker.map f hP)
 obtain ⟨F,he,he'⟩:=((enough e).and (enough e')).exists
 let C:Canvas:=⟨u,F,1,zero_lt_one⟩
 have hp:(w•Pole.H).Valid C.F:=Pole.Valid.H.smul _
 have ht:=(Spectate.carry f Q b C hf hb).size_eval hp e he t
 rw [add_zero,DisplayImpl.size_eval _ hp he',DisplayImpl.size_eval _ hp he,
   Pole.width_smul,Pole.width_H,mul_one,show C.c=1 from rfl,div_one,div_one,
   mul_right_comm (volume (b∘f))] at ht
 have hv:volume (b∘f)*(Spectate.copies f Q b C hf hb).factor=volume b:=
  Spectate.volume_fresh f b hf
 rw [hv] at ht
 exact mul_left_cancel₀ (volume_pos hb).ne' ht
end CurveBSD.BSD.P2.Canvas
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Polynomial Real Filter
open scoped Classical
namespace BSD.P2.Collision.Desk
open SharedCat CurveBSD.BSD.P2.Count CountCat
variable (D:Desk)
def matrix (j:ℕ):Mat D.c D.c:=
 fun _ => Matrix.of fun u v => (taylor (j:Qbar) (X^(coord v).val)).coeff (coord u).val
lemma poly_mulVec (j:ℕ) {n:ℕ} (x:D.Page n):
  poly ((D.matrix j n).mulVec x)=taylor (j:Qbar) (poly x):=by
 symm
 refine (poly_vec (d:=Canvas.degrees family D.widths n) (by rw [natDegree_taylor]; exact deg_poly _)).symm.trans ?_
 congr 1
 funext u
 simp only [vec,poly,map_sum,finsetSum_coeff]
 refine Finset.sum_congr rfl fun v _ => ?_
 rw [← C_mul_X_pow_eq_monomial,taylor_mul,taylor_C,coeff_C_mul,mul_comm]
 rfl
def fee (j:ℕ):=((D.a:ℝ)*pad j)•Pole.H
lemma fee_valid (j):(D.fee j).Valid D.F:=Pole.Valid.H.smul _
def gaugeAbs (v:AbsPlace):Gauge Qbar where
 H:=Pole.H (.inl v)
 av:=v.abs
 cases:=by rw [Pole.H_inl]; split <;> simp
 ultra h:=by
  rw [Pole.H_inl] at h
  split at h
  · exact (one_ne_zero h).elim
  exact AbsPlace.nonarch ‹_›
lemma matrix_bound (j:ℕ) (p:Pole):
  MatBound D.σ D.F (p+D.fee j-p) (D.matrix j):=by
 rw [add_sub_cancel_left]
 refine Bound.of_exact ?_
 filter_upwards [D.ord_eventually] with n hn ⟨x,y⟩
 change Exact _ _ _ _ ((taylor (j:Qbar) (X^(coord y).val)).coeff _)
 refine ⟨?_,fun v => ?_⟩
 · let a:=(taylor (j:D.F) (X^(coord y).val)).coeff (coord x)
   have ha:=show val D.F a∈D.F.toIntermediateField from a.2
   simpa [a, ← coeff_map,-val_apply] using ha
 · let g:=gaugeAbs v
   have hy:(X^(coord y).val:Qbar[X]).natDegree≤D.ord n:=by
    rw [natDegree_X_pow]; exact Nat.lt_succ_iff.mp (coord y).isLt
   have h0:g.Fits (X^(coord y).val) 0:=by simpa using g.X_fit.pow (coord y).val
   refine ((h0.taylor_bound hy (mul_nonneg (Nat.cast_nonneg _) g.H_nn)
    (g.av_nat_price j)).coeff _).trans (exp_le_exp.mpr ?_)
   rw [fee,Pole.smul_apply]
   change _≤n.factorial*(_*pad j*g.H)
   rw [zero_add,← add_mul,mul_assoc _ (pad j), ← mul_assoc _ (D.a:ℝ),← hn]
   gcongr
   · exact g.H_nn
   · unfold pad; linarith
abbrev translate (j:ℕ) (p:Pole):room D.c D.F p ⟶ room D.c D.F (p+D.fee j):=
 roomMap D.c D.c D.F p _ (D.matrix j)
variable {D} {p q:Pole}
lemma in_jet (hp:p.Valid D.F) (j:ℕ) {I:Index} {x:D.Sheet I} (hx:BB D.σ D.F p x)
  (h:ℝ):
  In (roomRead D.c D.F p I x) (D.cut p (jet D.a j) h) ↔
   ∀ᶠ r in pairs D.σ I,Vanish (poly (delta x r)) j (count (h*D.a) r.n.factorial):=by
 rw [cut_jet]
 simpa using! in_atX (z:=(j:D.F)) (t:=h*D.a) hp hx
lemma pull_translate (hp:p.Valid D.F) (j:ℕ) (h:ℝ):
  (D.cut _ (jet D.a (0:ℕ)) h).pull (D.translate j p)=D.cut p (jet D.a j) h:=by
 refine eq_of_in fun I x => ?_
 have hq:=hp.add (D.fee_valid j)
 have hm:=D.matrix_bound j p
 obtain ⟨y,hy,rfl⟩:=roomRead_surj hp x
 erw [in_pull,translate,roomMap_read hp hq hm hy]
 refine (in_jet hq 0 (hm.run hy) h).trans (Iff.trans ?_ (in_jet hp j hy h).symm)
 apply Filter.eventually_congr
 refine .of_forall fun r => ?_
 rw [delta_run]
 erw [D.poly_mulVec j (delta y r)]
 simp [Vanish]
lemma pull_drop (hp:p.Valid D.F) (hq:q.Valid D.F) (le:q≤p)
  (arch : ∀ v:AbsPlace,v.IsArch → q (.inl v)=p (.inl v)) (j:ℕ):
  (roomCut D.c D.F (p+D.fee j) (q+D.fee j)).pull (D.translate j p)≤roomCut D.c D.F p q:=by
 have hp':=hp.add (D.fee_valid j)
 have hq':=hq.add (D.fee_valid j)
 have hm:=D.matrix_bound j p
 refine le_of_in fun I x => ?_
 obtain ⟨y,hy,rfl⟩:=roomRead_surj hp x
 rw [in_pull,translate,roomMap_read hp hp' hm hy,in_roomCut_exact hp' hq'
  (add_le_add_left le _) (hm.run hy),in_roomCut_exact hp hq le hy]
 intro h
 filter_upwards [h,BB.pairs_exact D.c hy hp] with r hr hr' i
 refine ⟨(hr' i).1,fun v => ?_⟩
 by_cases hv:v.IsArch
 · rw [arch _ hv]; exact (hr' _).2 _
 let g:=gaugeAbs v
 have hz:g.H=0:=by simp [g,gaugeAbs,Pole.H_inl,hv]
 let z:=delta (run (D.matrix j) y) r
 let a:=(D.σ.k r.n:ℝ)*q (.inl v)
 have hh (i):g.av ((poly z).coeff i)≤exp a:=by
  rw [coeff_poly]
  split
  · simpa [fee,Pole.H_inl,hv] using! (hr _).2 v
  · rw [map_zero]; exact (exp_pos _).le
 have hj:g.av (-(j:Qbar))≤exp 0:=by simpa [hz] using g.av_nat_price j
 have:=(g.taylor_fit hh (deg_poly _) le_rfl hj).coeff (coord i)
 unfold z at this
 rw [delta_run] at this
 erw [D.poly_mulVec j (delta y r)] at this
 simpa [taylor_taylor,hz,coeff_poly_coord] using! this
lemma gap_drop (hp:p.Valid D.F) (hq:q.Valid D.F) (le:q≤p) (j:ℕ) (h:ℝ):
  dirDist (D.cut p (jet D.a j) h) (roomCut D.c D.F p q) =
   size (D.cut p (jet D.a j) h)-size (D.cut q (jet D.a j) h):=by
 let f:=roomIncl D.c D.F q p
 have hf:Mono f:=roomIncl_mono hq hp le
 have pull:(D.cut p (jet D.a j) h).pull f=D.cut q (jet D.a j) h:=by
  refine eq_of_in fun I x => ?_
  obtain ⟨y,hy,rfl⟩:=roomRead_surj hq x
  erw [in_pull,roomIncl_read hq hp le hy]
  exact (in_jet hp j (hy.mono le) h).trans (in_jet hq j hy h).symm
 refine congrArg (fun r => size (D.cut p (jet D.a j) h)-r) (show size (D.cut p (jet D.a j) h⊓roomCut D.c D.F p q)=_ from ?_)
 erw [← pull, ← size_push_of_mono f ((D.cut p _ _).pull f),Subobject.push_pull,inf_comm] <;> rfl
end BSD.P2.Collision.Desk
end CurveBSD
end
end
section
open Filter
namespace CurveBSD
open Real Filter Polynomial
namespace BSD.P2.Collision
open Desk
section Patch
variable {F:Level} {p q:Pole} {a:ℝ}
private lemma center_patch (j:ℕ) {d:F} (hd:d≠0)
  (pay:a•((Pole.growth d)⁺ + pad j•Pole.H)≤p)
  {K n k l:ℕ} (hn:(n:ℝ)=K*a) (hkl:l+k≤n)
  {x} (hx:Price F K n (q-p) 0 x):
  ∃ y,Price F K n q 0 y∧Vanish (x-y) j k∧Vanish y (j+d⁻¹) l:=by
 let y:=atPatch k l (j:F) (linkPoly d) x
 have dy:y.natDegree≤n:=by
  have h:y.natDegree≤l*1+k:=
   natDegree_le_iff_degree_le.mpr (degree_atPatch (degree_linkPoly d)).le
  omega
 refine ⟨y,⟨dy,fun v i=> ?_⟩,vanish_sub_atPatch (linkPoly_coeff _),
  vanish_atPatch (by rw [add_sub_cancel_left]; exact root_linkPoly hd)⟩
 let g:=gauge F v
 let t:=(Pole.growth d)⁺.down F v
 have ht:0≤t:=Pole.down_nonneg (posPart_nonneg _) _
 have gd:g.av d≤exp t:=by
  apply (log_le_iff_le_exp (g.av.pos hd)).mp
  rw [gauge_av,←Pole.growth_inl]
  dsimp only [t]
  rw [Pole.down_eq]
  exact le_posPart (Pole.growth d) _
 have hj:=mul_nonneg (Nat.cast_nonneg j) g.H_nn
 have hx':=g.taylor_fit (hx.paid' v) hx.deg hj (g.av_nat_price j)
 refine ((Gauge.patch_fit_low dy hj (g.av_nat_price j) hx'.low_bound
  (Gauge.link_fit ht gd) (add_nonneg ht g.H_nn)).coeff i).trans (exp_le_exp.mpr ?_)
 have cost:n*(t+pad j*g.H)≤K * p.down F v:=by
  rw [hn,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  dsimp only [t,g]
  rw [←down_H, ←Pole.down_smul, ←Pole.down_add, ←Pole.down_smul,
   Pole.down_eq,Pole.down_eq]
  exact pay _
 rw [zero_mul,add_zero,Pole.down_sub]
 unfold pad at cost
 have h1:(k:ℝ)+l≤n:=by rw [add_comm]; exact_mod_cast hkl
 have h2:3*(k:ℝ)+l≤3*n:=by linarith
 linarith only [cost,mul_le_mul_of_nonneg_right h2 g.H_nn,
  mul_le_mul_of_nonneg_right h1 (add_nonneg ht g.H_nn),
  mul_nonneg (Nat.cast_nonneg n) (add_nonneg (mul_nonneg (show (0:ℝ)≤6 from by norm_num) hj)
   (mul_nonneg (show (0:ℝ)≤92 from by norm_num) g.H_nn))]
private lemma finite_prefix {a t:ℝ} (ha:0<a)
  (j:ℕ) {K n k l:ℕ} (hl:K*a*t≤(l:ℝ)-k+1)
  {z:F} {x} (hx:Price F K n q 0 x) (hz:Vanish x z l)
  (v:Place F) (hv:(gauge F v).H=0)
  (hp:0≤p.down F v)
  (h:0<p.down F v → (gauge F v).av (z-j)≤exp (-(p.down F v/a)))
  {i:ℕ} (hi:i<k):
  (gauge F v).av ((taylor (j:F) x).coeff i)≤exp (K * (q-t•p).down F v):=by
 let g:=gauge F v
 have hj:g.av j≤1:=(g.ultra hv).apply_natCast_le_one (by simp) (by simp)
 rw [Pole.down_sub,Pole.down_smul]
 have bound (u) (hu:g.av u≤1):g.Fits (taylor u x) (K * q.down F v):=by
  simpa [g,hv] using g.taylor_fit (hx.paid' v) hx.deg (le_refl 0) (hu.trans (exp_zero.ge))
 rcases hp.eq_or_lt with hp|hp
 · rw [←hp,mul_zero,sub_zero]
   exact (bound _ hj).coeff _
 have ha':=div_nonneg hp.le ha.le
 have hc:=(h hp).trans (exp_le_one_iff.mpr (neg_nonpos.mpr ha'))
 have hz':g.av z≤1:=by
  rw [←sub_add_cancel z j]
  exact (g.ultra hv ..).trans (max_le hc hj)
 rw [←sub_add_cancel (j:F) z, ←taylor_taylor]
 refine (g.close (d:=n) (bound _ hz').coeff (by rw [natDegree_taylor]; exact hx.deg)
  (X_pow_dvd_iff.mp hz) ha' (by rw [g.av.map_sub]; exact h hp) i).trans (exp_le_exp.mpr ?_)
 have hi':(i:ℝ)+1≤k:=by exact_mod_cast hi
 rw [hv,mul_zero,add_zero,mul_sub]
 apply sub_le_sub_left
 calc
  _=(K*a*t)*(p.down F v/a):=by field_simp
  _≤_:=mul_le_mul_of_nonneg_right (hl.trans (by linarith)) ha'
private lemma finite_patch (j:ℕ) {z:F} {a t:ℝ} (ha:0<a)
  (hq:q.Valid F) (hp:p.Valid F) (hp₀:0≤p)
  (hw:t*p.width+a*pad j<q.width)
  (h : ∀ v:Place F,0<p.down F v →
   (gauge F v).H=0∧(gauge F v).av (z-j)≤exp (-(p.down F v/a))):
  ∀ᶠ K:ℕ in atTop, ∀ n k l:ℕ,(n:ℝ)=K*a → K*a*t≤(l:ℝ)-k+1 →
   ∀ x,Price F K n q 0 x → Vanish x z l →
   ∃ y,Price F K n (q-t•p) 1 y∧Vanish (x-y) j k:=by
 let r:=(q-t•p)-(a*pad j)•Pole.H
 have hr:r.Valid F:=(hq.sub (hp.smul _)).sub (Pole.Valid.H.smul _)
 have hrw:0<r.width:=by simpa [r,sub_pos,lt_sub_iff_add_lt'] using hw
 filter_upwards [round_poly hr hrw] with K hK n k l hn hl x hx hz
 let f:=taylor (j:F) x
 let c (v:Place F):=if (gauge F v).H=0 then 0 else f
 have hd:f.natDegree≤n:=by simpa [f] using hx.deg
 have dc v:(c v).natDegree≤n:=by
  unfold c
  split
  · simp
  · exact hd
 obtain ⟨y,dy,vy,py⟩:=hK n k f c hd dc (by simp [c]) (by
  intro v i hi
  unfold c
  split
  · rename_i hv
    rw [sub_zero,Pole.down_sub,Pole.down_smul,down_H,hv,mul_zero,sub_zero]
    exact finite_prefix ha j hl hx hz v hv (Pole.down_nonneg hp₀ _) (fun h' => (h v h').2) hi
  · rw [sub_self,coeff_zero,map_zero]; exact (exp_pos _).le)
 refine ⟨taylor (-(j:F)) y,⟨by rwa [natDegree_taylor],fun v i=> ?_⟩, ?_⟩
 · let g:=gauge F v
   have err:g.Fits (taylor (-(j:F)) (y-c v)) (K * (q-t•p).down F v):=by
    refine (g.taylor_fit (py v) ((natDegree_sub_le ..).trans (max_le dy (dc _)))
     (mul_nonneg (Nat.cast_nonneg j) g.H_nn)
     (by simpa using g.av_nat_price j)).mono ?_
    rw [Pole.down_sub,Pole.down_smul,down_H,mul_sub,sub_add,sub_le_self_iff,sub_nonneg,
     ←add_mul, ←mul_assoc (K:ℝ), ←mul_assoc (K:ℝ), ←hn,mul_assoc _ (pad j)]
    gcongr
    · exact g.H_nn
    · unfold pad; linarith
   by_cases hv:g.H=0
   · rw [show c v=0 from ite_eq_left hv,sub_zero] at err
     rw [hv,mul_zero,add_zero]
     exact err.coeff _
   have hpv:=le_antisymm
    (le_of_not_gt fun hpv=> hv (h v hpv).1) (Pole.down_nonneg hp₀ v)
   rw [show c v=taylor (j:F) x from ite_eq_right hv,
    map_sub,taylor_taylor,neg_add_cancel,taylor_zero,Pole.down_sub,
    Pole.down_smul,hpv,mul_zero,sub_zero] at err
   rw [Pole.down_sub,Pole.down_smul,hpv,mul_zero,sub_zero,one_mul,g.cases.resolve_left hv,
    exp_add,mul_comm]
   have h₁:=err.coeff i
   rw [coeff_sub] at h₁
   rw [←sub_add_cancel ((taylor _ y).coeff _) (x.coeff i)]
   refine (g.av.add_le ..).trans ((add_le_add h₁ (hx.paid' v i)).trans ?_)
   rw [←two_mul]
   exact mul_le_mul_of_nonneg_right Gauge.two_exp (exp_pos _).le
 · rw [Vanish,map_sub,taylor_taylor,add_neg_cancel,taylor_zero]
   exact vy
end Patch
private lemma raise {p:Pole} (hp:Valid p) (x:Qbar):
  ∃ F:Level,p.Valid F ∧ ∃ y:F,(y:Qbar)=x:=by
 obtain ⟨F,hF⟩:=p.exists_atLevel
 obtain ⟨L,hL⟩:=Level.exists_mem x
 exact ⟨F⊔L,⟨hp.1,hF.mono le_sup_left⟩,
  ⟨x,(show L≤F⊔L by exact le_sup_right) hL⟩,rfl⟩
variable (u:Factorial) {a:ℚ} (ha:0<a) {w:ℝ}
include ha
lemma infinity (j:ℕ) {D:Qbar} (hD:D≠0) {p:Pole} (hp:Valid p)
  (pay:(a:ℝ)•((Pole.growth D)⁺ + pad j•Pole.H)≤p):
  LevelLe u a w (pin p) 1 ((jet a j).add (jet a (node j D))) 1:=by
 obtain ⟨F,hp',d,rfl⟩:=raise hp D
 let S:Desk:=⟨u,F,a,ha⟩
 let y:=j+d⁻¹
 have hq:(w•Pole.H).Valid S.F:=Pole.Valid.H.smul _
 rw [show node j d=y by simp [node,y], ←show ((j:F):Qbar)=j by simp]
 refine S.report (here_pin hp') ((here_jet (j:F) a).add (here_jet y a)) ?_
 rw [cut_pin hq hp' hp.2 zero_le_one,one_smul]
 refine add_least (jet_zero hq _) (jet_zero hq _) (fun r s hr hs h=> ?_)
 rw [cut_jet,cut_jet]
 refine drop_jets hq (hq.sub hp') (sub_le_self _ hp.2.le) (j:F) y _ _ 0
  (.of_forall fun K n hn x hx=> ?_)
 have hd:d≠0:=by rintro he; rw [he] at hD; exact hD rfl
 refine center_patch j hd pay hn ?_ hx
 have sum:(count (s*S.a) K:ℝ)+count (r*S.a) K≤K*(S.a:ℝ):=by
  unfold count
  have:=S.pos
  refine (add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))).trans ?_
  rw [←mul_add,←add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left S.pos.le (by rw [add_comm]; exact h.le))
   (Nat.cast_nonneg _)
 rw [←hn] at sum
 exact_mod_cast sum
lemma collision (j:ℕ) (z:Qbar) {b:ℝ} (hb:b∈Set.Icc (0:ℝ) 1)
  {p:Pole} (hp:Valid p)
  (small:p.width+a*pad j<w)
  (close : ∀ v:AbsPlace,0<p (.inl v) →
   ¬ v.IsArch∧v.abs (z-j)≤exp (-(p (.inl v)/a))):
  LevelLe u a w (jet a z) b ((jet a j).add (pin p)) b:=by
 obtain ⟨F,hp',x,rfl⟩:=raise hp z
 let S:Desk:=⟨u,F,a,ha⟩
 have hq:(w•Pole.H).Valid S.F:=Pole.Valid.H.smul _
 rw [←show ((j:F):Qbar)=j by simp]
 refine S.report (here_jet x _) ((here_jet (j:F) a).add (here_pin hp')) ?_
 refine add_least (jet_zero hq _) (pin_zero hq hp' hp.2) (fun r s hr hs h=> ?_)
 rw [cut_jet,cut_jet,cut_pin hq hp' hp.2 hs.le]
 have hqp:=sub_le_self (w•Pole.H) (smul_nonneg hs.le hp.2.le)
 refine jet_jet_drop hq (hq.sub (hp'.smul _)) hqp x (j:F) _ _ 1 ?_
 have hw:s*p.width+S.a*pad j<(w•Pole.H).width:=by
  rw [Pole.width_smul,Pole.width_H,mul_one]
  exact lt_of_le_of_lt (add_le_add (mul_le_of_le_one_left
   (Pole.width_nonneg hp.2.le) (by linarith [hb.2])) le_rfl) small
 filter_upwards [finite_patch j (z:=x) S.pos hq hp' hp.2.le hw (by
  intro v
  rw [Pole.down_eq]
  intro h
  obtain ⟨ha,hb⟩:=close _ h
  refine ⟨?_,?_⟩
  · rw [←down_H,Pole.down_eq,Pole.H_inl,ite_eq_right ha]
  · rw [gauge_av]; simpa using hb)]
  with K hK n hn
 refine hK n _ _ hn ?_
 have:=S.pos
 have hr':=Nat.floor_le (show 0≤K * (r*(S.a:ℝ)) by positivity)
 have hb':=Nat.lt_floor_add_one (K * (b*(S.a:ℝ)))
 unfold count
 linarith [mul_le_mul_of_nonneg_left h.le (show 0≤K * (S.a:ℝ) by positivity)]
end BSD.P2.Collision
end CurveBSD
end
noncomputable section
open Filter
namespace CurveBSD
open Polynomial Filter Real
open scoped Classical
namespace BSD.P2.Collision
open Desk
def proxy {F:Level} (h:ℝ) (s:Finset (Columns F)):=
 (meet s fun c=> (atX c.x).add (atX c.y)).scale h
variable {F:Level}
lemma proxy_here (h:ℝ) {s:Finset (Columns F)} (hne:s.Nonempty):
  Here F (proxy h s):=
 (Uses.meet hne (fun _ _=> (here_atX _).add (here_atX _))).scale _
lemma jets_proxy (h:ℝ) {s:Finset (Columns F)} (hne:s.Nonempty):
  Uses JetOnly (proxy h s):=by
 have good (x):Uses JetOnly (atX x):=by simp [Uses,atX,JetOnly]
 exact (Uses.meet hne (fun _ _=> (good _).add (good _))).scale _
abbrev board (u:Factorial) (F:Level) {a:ℚ} (ha:0<a):=
 (⟨u,F,a,ha⟩:Desk)
lemma tax_small (B τ:ℝ) (hτ:0<τ):
  ∀ᶠ h:ℝ in atTop,B*tax h≤τ*h:=by
 have t:=((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 20).add
  ((tendsto_const_nhds (x:=100)).div_atTop (tendsto_id (α:=ℝ)))).const_mul B
 rw [mul_zero,add_zero,mul_zero] at t
 filter_upwards [t.eventually (ge_mem_nhds hτ),eventually_gt_atTop 0] with h ht hh
 rw [←div_le_iff₀ hh]
 simpa only [tax,mul_div_assoc,add_div,id_eq] using ht
variable (v:IPlace F) {a:ℚ} (ha:0<a) {B ε:ℝ} (hε:0<ε)
include hε
lemma interp:
  ∀ᶠ h:ℝ in atTop, ∀ (u:Factorial) (w:ℝ), ∀ c,Outline v h c →
   ∀ s t:ℝ,0<s → 0<t →
   let D:=board u F ha
   let d:=h*(s+t)
   d≤B → (d+ε)*(sun F v).width<w →
    D.cut (w•Pole.H) (pin (sun F v)) (d+ε) ≤
     D.cut (w•Pole.H) (atX c.x) s⊔D.cut (w•Pole.H) (atX c.y) t:=by
 have ha':0<(a:ℝ):=by exact_mod_cast ha
 let τ:=ε*(sun F v).width
 have hτ:=mul_pos hε (sun_width F v)
 filter_upwards [local_splits v ha' (B:=B) hε,tax_small B τ hτ,eventually_ge_atTop 8,
  eventually_ge_atTop (B/(a:ℝ))] with h hl ht hh hba u w c hc s t hs₁ ht₁
 intro D d hd hw
 have hd₀:0<d:=mul_pos (by linarith) (by linarith)
 have total:s+t≤(a:ℝ):=le_of_mul_le_mul_left
  (hd.trans ((div_le_iff₀ ha').mp hba)) (by linarith)
 have paid:(s+t)*tax h≤τ:=by
  apply le_of_mul_le_mul_left (a:=h) _ (by linarith)
  rw [←mul_assoc,mul_comm h τ]
  exact le_trans (mul_le_mul_of_nonneg_right hd
   (show 0≤tax h by unfold tax; linarith [log_nonneg (show 1≤h by linarith)])) ht
 let q:=w•Pole.H
 have hq:q.Valid D.F:=Pole.Valid.H.smul _
 rw [cut_pin hq (sun_valid _ _) (Cell.pole_pos _) (by positivity)]
 refine drop_jets hq (hq.sub ((sun_valid _ _).smul _)) (sub_le_self _
  (smul_nonneg (by positivity) (Cell.pole_pos _).le)) c.x c.y s t 3 ?_
 let p:=(w-τ)•Pole.H-d•sun F v
 have hp:p.Valid F:=(Pole.Valid.H.smul _).sub ((sun_valid _ _).smul _)
 have hpw:0<p.width:=by
  rw [Pole.width_sub,Pole.width_smul,Pole.width_smul,Pole.width_H]
  dsimp [τ]; linarith
 have hf (z):p.down F (.finite z)=0:=by
  simp [p,Pole.down_sub,Pole.down_smul,down_H,sun,Pole.down_place]
 filter_upwards [hl,c.global hp hpw hf w] with K hs hg n hn x hx
 let k:=count s K
 let l:=count t K
 have kk:k+(l:ℝ)≤K*(s+t):=by
  rw [mul_add]; exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
 have kln:k+l≤n:=by
  have h:=kk.trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _))
  rw [←hn] at h
  exact_mod_cast h
 have kkd:h*(k+(l:ℝ))≤K*d:=by
  unfold d
  rw [mul_left_comm (K:ℝ)]
  gcongr
 have kkt:(k+(l:ℝ))*tax h≤K*τ:=by
  have hlog:=log_nonneg (show 1≤h by linarith)
  refine (mul_le_mul_of_nonneg_right kk (show 0≤tax h by unfold tax; positivity)).trans ?_
  rw [mul_assoc]; gcongr
 refine (hg n k l kln ?_ x hx.deg ?_ ?_).imp (fun g h=> ⟨h.2,h.1.2⟩)
 · intro z
   refine (hc.fee hh z k l).mono ?_
   rw [Pole.down_sub,Pole.down_smul,Pole.down_smul,down_H,gauge_infinite,sun_down,mul_one]
   split
   · linarith [mul_nonneg (show 0≤h by linarith) (Nat.cast_nonneg (α:=ℝ) k)]
   · simpa using kkt
 · intro z
   refine Gauge.of_ultra _ (gauge_finite _) (fun i=> ?_)
   simpa [q,Pole.down_sub,Pole.down_smul,down_H,sun,Pole.down_place] using hx.paid' (.finite z) i
 · intro z
   refine hs n k l _ hn hd kkd kln c hc z x hx.deg w (fun i=> ?_)
   simpa [q,Pole.down_sub,Pole.down_smul,down_H,sun_down,mul_ite] using hx.paid' (.infinite z) i
lemma recover:
  ∀ᶠ h:ℝ in atTop, ∀ (u:Factorial) (w:ℝ), ∀ s,Mesh v h s →
   ∀ d∈Set.Icc (0:ℝ) B,
   let cut:=(board u F ha).cut (w•Pole.H)
   (⨅ c∈s,cut (atX c.x) (h^2)⁻¹⊔cut (atX c.y) ((d+ε/2)/h)) ≤
    cut (pin (sun F v)) d:=by
 have ha':0<(a:ℝ):=by exact_mod_cast ha
 filter_upwards [local_recover v (B:=B) ha' hε] with h hl u w s hm d hd
 let D:=board u F ha
 let p:=w•Pole.H
 have hp:p.Valid D.F:=Pole.Valid.H.smul _
 dsimp only
 rw [cut_pin hp (sun_valid F v) (Cell.pole_pos _) hd.1]
 refine splits_drop hp (hp.sub ((sun_valid F v).smul _))
  (sub_le_self _ (smul_nonneg hd.1 (Cell.pole_pos _).le)) s Columns.x Columns.y
  (h^2)⁻¹ ((d+ε/2)/h) (fun i hi=> iInf₂_le i hi) ?_
 filter_upwards [hl] with K hr n hn x hx H
 have hv:=hr n d hn hd s hm x hx.deg w (fun c hc=> by
  obtain ⟨y,hy,vx,vy⟩:=H c hc
  refine ⟨_,⟨hy.deg,vx,vy⟩,fun i=> ?_⟩
  simpa [p,Pole.down_smul,down_H] using hy.paid' (.infinite v) i)
 refine ⟨hx.deg,fun z i=> ?_⟩
 rw [zero_mul,add_zero,Pole.down_sub,Pole.down_smul,Pole.down_smul]
 rw [sun,Pole.down_place]
 split
 · rename_i hz
   subst z
   simpa [down_H] using hv i
 · simpa [p,Pole.down_smul] using hx.paid' z i
include ha
lemma approximate (W:ℝ):
  ∀ᶠ h:ℝ in atTop, ∃ s:Finset (Columns F),Mesh v h s ∧
   ∀ (u:Factorial) (w),w≤W → ∀ t,
    LevelLe u a w (pin (sun F v)) (t+ε) (proxy h s) t ∧
     LevelLe u a w (proxy h s) t (pin (sun F v)) (t-ε):=by
 let B:=max 1 (W/(sun F v).width)
 have hB:0<B:=zero_lt_one.trans_le (le_max_left ..)
 filter_upwards [mesh F v,interp v ha (B:=B) hε,recover v (B:=B) ha hε,
  eventually_gt_atTop 0,eventually_gt_atTop (2/ε)] with h hm hi hr hh hh'
 obtain ⟨s,hm⟩:=hm
 refine ⟨_,hm,fun u w hw t=> ?_⟩
 let D:=board u F ha
 let p:=w•Pole.H
 let q:=sun F v
 have hp:p.Valid D.F:=Pole.Valid.H.smul _
 have hq:q.Valid D.F:=sun_valid F v
 have cap:w≤B*q.width:=hw.trans ((div_le_iff₀ (sun_width F v)).mp (le_max_right ..))
 have bot (d) (hd:0≤d) (h:w≤d*q.width):D.cut p (pin q) d=⊥:=
  pin_bot hp hq (Cell.pole_pos _) hd (by simpa [p])
 have qpos:=sun_width F v
 constructor
 · refine D.report (here_pin hq) (proxy_here _ hm.nonempty) ?_
   rw [proxy,scale hh]
   refine (meet_iff hm.nonempty).mpr fun c hc => add_least (atX_zero hp c.x) (atX_zero hp c.y) (fun r s' hr hs hlt=> ?_)

   rw [lt_div_iff₀' hh] at hlt
   refine (lower (add_le_add hlt.le (le_refl ε))).trans ?_
   rcases le_or_gt w ((h*(r+s')+ε)*q.width) with le|lt
   · rw [bot _ (by positivity) le]
     exact bot_le
   · have hB':=lt_of_mul_lt_mul_right (lt.trans_le cap) qpos.le
     exact hi u w _ (hm.outline _ hc) r s' hr hs (by linarith only [hB',hε]) lt
 · refine D.report (proxy_here _ hm.nonempty) (here_pin hq) ?_
   rcases le_or_gt (t-ε) 0 with le|lt
   · refine le_trans ?_ (lower le)
     rw [pin_zero hp hq (Cell.pole_pos _)]
     exact le_top
   let d:=min (t-ε) B
   refine le_trans ?_ ((hr u w _ hm d ⟨le_min lt.le hB.le,min_le_right ..⟩).trans ?_)
   · rw [proxy,scale hh]
     refine le_iInf₂ fun c hc=> ?_
     refine add_iff.mp ((meet_iff hm.nonempty).mp le_rfl c hc) _ _ ?_
     have le:d+ε≤t:=by rw [←le_sub_iff_add_le]; exact min_le_left ..
     field_simp
     linarith only [mul_le_mul_of_nonneg_right le hh.le,(div_lt_iff₀ hε).mp hh']
   · rcases min_choice (t-ε) B with h|h
     · rw [show d=_ from h]
     · rw [show d=_ from h,bot B hB.le cap]
       exact bot_le
end BSD.P2.Collision
end CurveBSD
end
namespace CurveBSD.BSD.P2.Collision
lemma approx_pin {a:ℚ} {W ε:ℝ} (ha:0<a)
  (F:Level) (v:IPlace F) (hε:0<ε):
  let P:Expr := .atom (.pin (Cell.place F (.infinite v)).pole)
  ∃ e:Expr,(∀ m∈e.vars,JetOnly m) ∧
   ∀ (u:Factorial) (w),0<w → w≤W → ∀ t,
    LevelLe u a w P (t+ε) e t∧LevelLe u a w e t P (t-ε):=by
 obtain ⟨_,s,hm,h⟩:=(approximate v ha hε W).exists
 exact ⟨_,jets_proxy _ hm.nonempty,fun u w _ => h u w⟩
end CurveBSD.BSD.P2.Collision
noncomputable section
namespace CurveBSD.BSD.P2
open SharedCat CurveBSD.BSD.P2.Count
variable {ι:Type} [Finite ι] (u:Factorial)
 (P:ι → Pencil) [∀ i,(P i).IsArith] {a:ι → ℚ}
lemma reference_jet_exact (ha : ∀ j,0<a j) (i:ι) (x:(P i).Point)
  (hbin : ∀ m r,PowerSeries.coeff r ((P i).term x m)∈({0,1}:Set Qbar))
  (w t:ℝ):
  reference u P a w (.atom (.jet i x)) t =
   max 0 (1-max t 0/(a i:ℝ))*w⁺ := by
 classical
 cases nonempty_fintype ι
 obtain ⟨F,hx⟩:=Pencil.IsArith.goodPoint x
 let C:Canvas:=⟨u,F,Canvas.volume a,Canvas.volume_pos ha⟩
 have hv:Canvas.volume a/C.c=1:=div_self C.c_pos.ne'
 have hp:(w•Pole.H).Valid C.F:=Pole.Valid.H.smul _
 have he : ∀ m∈(Term.atom (Marker.jet i x)).vars,m.AtLevel C.F:=by
  simpa [Marker.AtLevel] using hx
 have hh:=(Canvas.size_eval a hp he t).symm
 rwa [Term.eval,Canvas.mark,Canvas.jet_length_exact ha hx hbin hp,Canvas.len_obj,
  posPart_of_nonneg (show 0≤a from fun j => (ha j).le),hv,one_mul,one_mul,
  Pole.width_smul,Pole.width_H,mul_one] at hh
namespace Pencil
lemma line_binary {x:line.Point} (hx:x=some 0∨x=none) (m r):
  PowerSeries.coeff r (line.term x m)∈({0,1}:Set Qbar):=by
 rcases hx with rfl|rfl <;> simp [PencilData.term,PowerSeries.coeff_X_pow] <;> tauto
end Pencil
end CurveBSD.BSD.P2
end
namespace CurveBSD
open Finset
namespace BSD.P2.Collision
open SharedCat CurveBSD.BSD.P2.Count
private lemma here_int (D:Desk) (j:ℕ):Here D.F (jet D.a j):=by
 simpa using here_jet (j:D.F) D.a
namespace Desk
private lemma origin {D:Desk} {p:Pole} (hp:p.Valid D.F) (hw:0≤p.width)
  {h:ℝ} (hh:h∈Set.Icc (0:ℝ) 1):
  size (D.cut p (jet D.a (0:ℕ)) h)=(1-h)*p.width:=by
 have hz:Here D.F (atX 0):=by simpa using here_atX (0:D.F)
 rw [cut_jet,Nat.cast_zero,size_cut hp hz]
 rw [atX,reference_jet_exact _ _ (fun _=> D.ha) _ _ (Pencil.line_binary (.inl rfl)),
  max_eq_left (mul_nonneg hh.1 D.pos.le)]
 rw [mul_div_cancel_right₀ _ D.pos.ne',max_eq_right (sub_nonneg.mpr hh.2),posPart_of_nonneg hw]
private lemma fee_nn (D:Desk) (j):0≤(D.fee j).width:=by
 have:=D.pos
 rw [fee,Pole.width_smul,Pole.width_H,mul_one,pad]
 positivity
open CategoryTheory in
private lemma pull_fee {C:Type*} [CategoryTheory.Category C] [CategoryTheory.Abelian C] [Length C]
  {X Y:C} (f:X ⟶ Y) (T:CategoryTheory.Subobject Y) {U:CategoryTheory.Subobject X}
  {w v h:ℝ} (a:len X=w) (b:len Y=v) (c:size T=(1-h)*v) (d:CategoryTheory.Subobject.pull f T=U):
  w-size U≤h*v:=by
 have H:=dirDist_pull_le f ⊤ T
 rw [CategoryTheory.Subobject.pull_top,dirDist_top_left,dirDist_top_left,size_top,size_top,d,a,b,c,←one_sub_mul,sub_sub_cancel] at H
 exact H
private lemma upper (D:Desk) {p:Pole} (hp:p.Valid D.F) (hw:0<p.width) (j:ℕ)
  {h:ℝ} (hh:h∈Set.Icc (0:ℝ) 1):
  p.width-size (D.cut p (jet D.a j) h)≤h*(p.width+D.a*pad j):=by
 have hq:0≤(p+D.fee j).width:=by rw [Pole.width_add]; exact add_nonneg hw.le (D.fee_nn _)
 have E:(p+D.fee j).width=p.width+D.a*pad j:=by
  rw [Pole.width_add,fee,Pole.width_smul,Pole.width_H,mul_one]
 rw [←E]
 exact pull_fee (X:=D.obj p) (Y:=D.obj (p+D.fee j)) (D.translate j p) (D.cut _ (jet D.a (0:ℕ)) h)
  ((D.length p).trans (posPart_of_nonneg hw.le)) ((D.length _).trans (posPart_of_nonneg hq))
  (origin (hp.add (D.fee_valid j)) hq hh) (pull_translate hp j h)
private lemma lower_diff (D:Desk) {p q} (hp:p.Valid D.F) (hq:q.Valid D.F) (le:q≤p)
  (arch : ∀ v:AbsPlace,v.IsArch → q (.inl v)=p (.inl v)) (hw:0≤q.width) (j:ℕ)
  {h:ℝ} (hh:h∈Set.Icc (0:ℝ) 1):
  size (D.cut p (jet D.a j) h)-size (D.cut q (jet D.a j) h) ≤
   (1-h)*(p.width-q.width):=by
 have hq':0≤(q+D.fee j).width:=by rw [Pole.width_add]; exact add_nonneg hw (D.fee_nn _)
 have le':=add_le_add_left le (D.fee j)
 have hp':0≤(p+D.fee j).width:=by
  refine hq'.trans (sub_nonneg.mp ?_)
  rw [←Pole.width_sub]; exact Pole.width_nonneg (sub_nonneg.mpr le')
 refine (gap_drop hp hq le j h).symm.trans_le ?_
 refine (dirDist_mono (pull_translate hp j h).ge (pull_drop hp hq le arch j)).trans
  ((dirDist_pull_le ..).trans ?_)
 have hf:=D.fee_valid j
 refine (gap_drop (hp.add hf) (hq.add hf) le' 0 h).trans_le ?_
 rw [origin (hp.add hf) hp' hh,origin (hq.add hf) hq' hh,
  Pole.width_add,Pole.width_add,←mul_sub,add_sub_add_right_eq_sub]
private lemma joint_eval (D:Desk) {p:Pole} (hp:p.Valid D.F) {J:ℕ}
  (pos:0<J) (j:Fin J → ℕ) (inj:Function.Injective j):
  reference D.u family D.widths p.width
   (meet univ fun i=> jet D.a (j i)) (J:ℝ)⁻¹=0:=by
 classical
 have ne:(univ:Finset (Fin J)).Nonempty:=⟨⟨0,pos⟩,mem_univ _⟩
 let b:Fin J ↪ (family ()).Point:=⟨fun i=> some (j i),fun _ _ h =>
  inj (Nat.cast_injective (Option.some.inj h))⟩
 have hg : ∀ x∈univ.map b,(family ()).GoodPoint x D.canvas.F:=by
  intro x hx
  obtain ⟨i,-,rfl⟩:=mem_map.mp hx
  exact good (j i:D.canvas.F)
 rw [←size_cut hp (Uses.meet ne (fun _ _=> here_int D _)),size_eq_zero]
 apply bot_unique
 have hs:(D.widths ():ℝ) ≤ ∑ _x∈univ.map b,(J:ℝ)⁻¹*D.a:=by
  simp [pos.ne',widths]
 erw [←Canvas.iInf_jetScore_eq_bot hp hg hs]
 refine le_iInf₂ fun x hx=> ?_
 obtain ⟨i,-,rfl⟩:=mem_map.mp hx
 change _≤D.cut p (atX (j i)) _
 rw [←cut_jet]
 exact (meet_iff ne).mp le_rfl i (mem_univ _)
end Desk
variable (u:Factorial) {a:ℚ} (ha:0<a) {w:ℝ} (hw:0<w)
include ha hw
omit hw in
lemma joint {J:ℕ} (pos:0<J) (j:Fin J → ℕ) (inj:Function.Injective j):
  reference u family (fun _=> a) w
   (meet univ fun i=> jet a (j i)) (J:ℝ)⁻¹=0:=by
 let D:Desk:=⟨u,Classical.ofNonempty,a,ha⟩
 let p:=w•Pole.H
 have hp:p.Valid D.F:=Pole.Valid.H.smul _
 have wp:p.width=w:=by simp [p]
 rw [←wp]
 exact D.joint_eval hp pos j inj
lemma jet_upper (j:ℕ) {h:ℝ} (hh:h∈Set.Icc (0:ℝ) 1):
  w-reference u family (fun _=> a) w (jet a j) h≤h*(w+a*pad j):=by
 let D:Desk:=⟨u,Classical.ofNonempty,a,ha⟩
 let p:=w•Pole.H
 have hp:p.Valid D.F:=Pole.Valid.H.smul _
 have wp:p.width=w:=by simp [p]
 rw [←wp]
 have H:=D.upper hp (wp.symm ▸ hw) j hh
 rw [Desk.size_cut hp (here_int D j)] at H
 exact H
omit hw in
lemma jet_lower (j:ℕ) {h:ℝ} (hh:h∈Set.Icc (0:ℝ) 1)
  {m:ℝ} (hm:m∈Set.Ioc (0:ℝ) w):
  h * m ≤ m - reference u family (fun _=> a) w (jet a j) h +
   reference u family (fun _=> a) (w-m) (jet a j) h:=by
 let D:Desk:=⟨u,Classical.ofNonempty,a,ha⟩
 let p:=w•Pole.H
 have hp:p.Valid D.F:=Pole.Valid.H.smul _
 have wp:p.width=w:=by simp [p]
 let v:Place ℚ := .finite ⟨2,Nat.prime_two⟩
 let q:=p-m•Pole.atBase v
 have hq:q.Valid D.F:=hp.sub (Pole.Valid.smul ⟨Pole.isPin_atBase _,Pole.atLevel_atBase ..⟩ _)
 have le:q≤p:=sub_le_self _ (smul_nonneg hm.1.le (Pole.atBase_nonneg _))
 have eq:q.width=w-m:=by simp [q,wp]
 have arc (x:AbsPlace) (hx:x.IsArch):q (.inl x)=p (.inl x):=by
  rw [AbsPlace.IsArch] at hx
  simp [q,Pole.atBase_inl,hx,v]
 have H:=D.lower_diff hp hq le arc (by rw [eq]; exact sub_nonneg.mpr hm.2) j hh
 rw [Desk.size_cut hp (here_int D j),Desk.size_cut hq (here_int D j),eq,wp,sub_sub_cancel] at H
 change _ ≤ m - reference D.u _ D.widths w (jet D.a j) h + _
 linarith
end BSD.P2.Collision
end CurveBSD
noncomputable section
namespace CurveBSD
section
open Finset Polynomial Real
open scoped Classical
namespace BSD.P2.Detection
open SharedCat Collision H
structure Lens {A:Arith} (T:Tape A) (η:ℚ) where
 pos:0<η
 u:Factorial
 J:T.Jets family
 models:J.Models (reference u family (fun _ => η))
variable {A:Arith} {T:Tape A}
namespace Lens
variable {η:ℚ} (G:Lens T η)
def glass (w:ℝ) (z:Qbar) (a:ℝ):Cut (T.obj w):=
 G.J.jet w () (some z) (a*η)
section levels
variable (w:ℝ) {p:Pole} (hp:0≤p)
def v:=((G.models.tables w).law hp).scores
def layer (e:Expr) (a:ℝ):Cut (T.obj w):=
 ((e.eval (G.v w hp)).level a).val
lemma rank (e:Expr) (a):
  size (G.layer w hp e a)=reference G.u family (fun _ => η) (w-p.width) e a:=
 ((G.models.tables w).law hp).size_eval e a
lemma rank₀ (e:Expr) (a):
  size (G.layer w (le_refl 0) e a)=reference G.u family (fun _ => η) w e a:=by
 rw [rank,Pole.width_zero,sub_zero]
lemma inf (e d t):
  G.layer w hp (e.inf d) t=G.layer w hp e t⊓G.layer w hp d t:=rfl
lemma meet {ι:Type*} {s:Finset ι} (hs:s.Nonempty) (f:ι → Expr) (t):
  G.layer w hp (Collision.meet s f) t = ⨅ i∈s,G.layer w hp (f i) t:=by
 refine eq_of_forall_le_iff fun u => ?_
 simp only [le_iInf_iff]
 exact all_meet hs f (fun e => u≤G.layer w hp e t) (fun _ _ => le_inf_iff)
lemma add (e d:Expr) {a b t:ℝ} (hle:a+b≤t):
  G.layer w hp (e.add d) t≤G.layer w hp e a⊔G.layer w hp d b:=
 Score.level_add_le_sup (f:=e.eval (G.v w hp)) (g:=d.eval (G.v w hp)) hle
lemma scale (e:Expr) {c:ℝ} (hc:0<c) (t):
  G.layer w hp (e.scale c) t=G.layer w hp e (t/c):=by
 simp only [layer,Term.eval,Score.level_scale _ hc]
lemma layer_atom (a t):
  G.layer w hp (.atom a) t=(G.J.table w).raw p a t:=
 ((G.models.tables w).law hp).level a t
lemma via {e d s t} (h:LevelLe G.u η w e s d t):
  G.layer w (le_refl 0) e s≤G.layer w (le_refl 0) d t:=by
 rw [LevelLe, ← G.rank₀, ← G.rank₀,G.inf] at h
 simpa [layer] using inf_eq_left.mp (eq_of_le_of_size_eq inf_le_left h)
lemma layer_jet (z a):
  G.layer w hp (jet η z) a=G.glass w z a⊓T.cut w p:=by
 rw [jet,G.scale _ _ _ (by have:=G.pos; positivity),atX,layer_atom,div_inv_eq_mul]
 rfl
lemma layer_pin {q:Pole} (hq:Collision.Valid q) {t:ℝ} (ht:0≤t):
  G.layer w (le_refl 0) (pin q) t=T.cut w (t•q):=by
 rw [pin,layer_atom,Table.raw,ite_eq_left hq,zero_add,posPart_eq_self.mpr ht]
 rfl
end levels
variable [T.Base] (w:ℝ)
lemma layer_glass (z a):
  G.layer w (le_refl 0) (jet η z) a=G.glass w z a:=by
 rw [layer_jet,T.cut_zero,inf_top_eq]
omit [T.Base] in
lemma clear (z a):Clear (G.glass w z a):=
 G.models.clear ..
omit [T.Base] in
lemma push {w v} {Q:Pole} (hw:0≤w) (h:Q.Drop w v) (z a):
  pushCut (T.incl w v Q) (G.glass w z a)≤G.glass v z a:=by
 unfold glass
 rw [G.models.push hw h.nonneg h.isPin h.eq]
 exact inf_le_left
variable {w} (hw:0<w) {p:Pole}
include hw
lemma upper (j:ℕ) {h:ℝ} (hh:h∈Set.Icc (0:ℝ) 1):
  dirDist ⊤ (G.glass w j h)≤h*(w+η*pad j):=by
 simpa [← G.layer_glass,dirDist_top_left,posPart_eq_self.mpr hw.le,rank₀] using
  jet_upper G.u G.pos hw j hh
omit hw in
lemma joint {J:ℕ} (pos:0<J) (j:Fin J → ℕ) (inj:Function.Injective j):
  (⨅ i,G.glass w (j i) (J:ℝ)⁻¹)=⊥:=by
 have:Nonempty (Fin J):=⟨⟨0,pos⟩⟩
 have h:=Collision.joint G.u G.pos (w:=w) pos j inj
 rw [← G.rank₀,G.meet _ _ univ_nonempty] at h
 simpa [G.layer_glass] using size_eq_zero.mp h
lemma lower (j:ℕ) {h:ℝ} (hh:h∈Set.Icc (0:ℝ) 1)
  (hp:0≤p) (hm:p.width∈Set.Ioc (0:ℝ) w):
  h*p.width≤dirDist ⊤ (T.cut w p⊔G.glass w j h):=by
 have hi:=jet_lower G.u G.pos j hh hm
 rw [← G.rank₀, ← G.rank w hp,G.layer_glass,G.layer_jet] at hi
 rw [sup_comm,dirDist_top_left]
 simp [posPart_eq_self.mpr hw.le]
 linarith only [hi,T.size_cut_of_le hp hm.2,size_inf_add_size_sup (G.glass w j h) (T.cut w p)]
omit hw
lemma infinity (j:ℕ) {D:Qbar} (hD:D≠0) (hp:Valid p)
  (pay:(η:ℝ)•((Pole.growth D)⁺ + pad j•Pole.H)≤p) (h:ℝ):
  T.cut w p≤G.glass w j h⊔G.glass w (node j D) (1-h):=by
 have k:=G.via w (Collision.infinity G.u G.pos j hD hp pay)
 have q:=k.trans (G.add _ _ _ _ (add_sub_cancel h (1:ℝ)).le)
 rwa [G.layer_pin _ hp zero_le_one,one_smul,G.layer_glass,G.layer_glass] at q
lemma collision (j:ℕ) (z:Qbar) {h b:ℝ} (hb:b∈Set.Icc (0:ℝ) 1)
  (hp:Valid p)
  (small:p.width+η*pad j<w)
  (close : ∀ v:AbsPlace,0<p (.inl v) →
   ¬ v.IsArch∧v.abs (z-j)≤exp (-(p (.inl v)/η)))
  (hle:h≤b):
  G.glass w z b≤G.glass w j h⊔T.cut w ((b-h)•p):=by
 have k:=G.via w (Collision.collision G.u G.pos j z hb hp small close)
 have q:=k.trans (G.add _ _ _ _ (add_sub_cancel h b).le)
 rwa [G.layer_glass,G.layer_glass,G.layer_pin _ hp (sub_nonneg.mpr hle)] at q
end Lens
end BSD.P2.Detection
end
namespace BSD.P2
lemma reference_rename {ι κ:Type} [Finite ι] [Finite κ]
  {P:ι → Pencil} {Q:κ → Pencil} {a:ι → ℚ} {b:κ → ℚ}
  (f:ι → κ) (hf:Function.Injective f) (hP : ∀ i,P i=Q (f i))
  (ha : ∀ i,a i=b (f i))
  (hQ : ∀ j,(Q j).IsArith) (hb : ∀ j,0<b j)
  (u:Factorial) (w:ℝ) (e:Term (Marker P)) (t:ℝ):
  reference u Q b w (e.rename (Marker.map f hP)) t=reference u P a w e t:=by
 exact Canvas.reference_rename f hf hP ha hQ hb u w e t
end CurveBSD.BSD.P2
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
open CategoryTheory CategoryTheory
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff}
lemma tests_map_push {X Y:CountCat σ} (f:X ⟶ Y) [Mono f]:
  (tests A X).Maps (tests A Y) (A.gen.push f) where
 costLe h:=⟨h.1,(A.ht_push_le f _).trans h.2⟩
 span h v hv D hD:=by
  rw [A.red_push_mono v hD,A.red_push_mono v hD,A.red_push_mono v hD]
  exact (Subobject.push_mono _ (h v hv D hD)).trans_eq (Subobject.push_sup ..)
 le h v hv D hD hle:=by
  rw [A.red_push_mono v hD,A.red_push_mono v hD]
  exact Subobject.push_mono _ (h v hv D hD hle)
lemma Fleet.local (S:Fleet A t) (c) (hc:cap F c=1):
  S.world.Local t.r c where
 costLe_fmap _ x:=⟨le_rfl,(A.ht_fmap x).trans_le zero_le⟩
 costLe_inf hx hy:=⟨add_nonneg hx.1 hy.1,
  (le_self_add.trans (A.ht_submod ..)).trans
   ((add_le_add hx.2 hy.2).trans_eq (ENNReal.ofReal_add hx.1 hy.1).symm)⟩
 le_of_le h v _ _ hD _:=A.red_mono v hD h
 period hu:=S.period c hc hu.le
 push f _:=tests_map_push f
end CurveBSD.BSD.H.Slot
end
section
open Filter
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
open Slice Filter NumberField Real
open scoped Classical
namespace PaneImpl
variable {σ:Scale} {F:Level} {A:Plan σ F} {L:Lens A} {t:Tariff}
 {c d:Coords σ} {v:FPlace F} {D u w:ℝ}
def copy (F:Level) (x:Qbar):𝓞 F:=
 if h : ∃ y:𝓞 F,(y:Qbar)=x then h.choose else 0
def grid (F:Level) (M:Mat c d):Mat c d (𝓞 F):=
 fun n=> (M n).map (copy F)
lemma grid_spec {M:Mat c d} (h:Allowed σ F u M):
  ∀ᶠ n in σ.f, ∀ i j,(grid F M n i j:Qbar)=M n i j:=by
 filter_upwards [h.bound.mem,h.entire] with n hn he
 intro i j
 have e : ∃ y:𝓞 F,(y:Qbar)=M n i j:=
  ⟨⟨⟨_,hn (i,j)⟩,(isIntegral_algebraMap_iff (A:=F) (B:=Qbar)).mp (he i j)⟩,rfl⟩
 rw [grid,Matrix.map_apply,copy,dite_eq_left e]
 exact e.choose_spec
def dot {R S C:Type*} [CommRing R] [CommRing S] [Fintype C]
  (f:R →+* S) (x:C → S) (y:C → R):S:=
 ∑ k,f (y k)*x k
lemma mix {R S T C ι:Type*} [CommRing R] [CommRing S] [CommRing T] [Fintype C] [Fintype ι]
  (f:R →+* S) (g:R →+* T) (hg:Function.Injective g) (x:C → S)
  (t:C → R) (s:ι → C → R) (z:ι → T) (b:R) (y:ι → R)
  (ht : ∀ k,g (t k) = ∑ i,z i*g (s i k)) (hz : ∀ i,g b*z i=g (y i)):
  f b*dot f x t = ∑ i,f (y i)*dot f x (s i):=by
 have e (k):b*t k = ∑ i,y i*s i k:=by
  apply hg
  rw [map_mul,ht,Finset.mul_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _=> by rw [←mul_assoc,hz,map_mul]
 simp only [dot,Finset.mul_sum]
 conv_rhs=> rw [Finset.sum_comm]
 exact Finset.sum_congr rfl fun _ _=> by
  rw [←mul_assoc,←map_mul,e,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _=> by rw [map_mul,mul_assoc]
section
variable (σ) (a:Route) (ok:a.tint.Good F) (b:Shade F)
 (lands:Lands a b) (hv:InPart v a.sec) (B:FreqBox)
include ok lands hv
lemma force (hD:0≤D) {C ι:Type} [Fintype C] [Fintype ι] (n:ℕ) {r h ε:ℝ}
  (hr:0<r) (he:logPeriod v.p≤σ.k n*ε) (x:C → RingV v)
  (t:C → 𝓞 F) (s:ι → C → 𝓞 F) (z:ι → Qbar) (d:ι → ℝ)
  (hd : ∀ i,0≤d i) (hh:0<h)
  (ht : ∀ k,(t k:Qbar) = ∑ i,z i*(s i k:Qbar))
  (hz : ∀ i,z i∈F.toIntermediateField ∧ ∀ w,Belongs w a.target →
   w.abs (z i)≤1∧(d i<h → w.abs (z i)≤exp (-(σ.k n:ℝ) *
    (D/exp B.x+(h-d i)*logPeriod a.prime+ε)))):
  let f:=Twist.inc (K:=(F:Type)) (Ink v.p)
  (∀ i (hi:0<d i),dot f x (s i)∈ideal σ v D (B.resize (d i) hi) b n r) →
   dot f x t∈ideal σ v D (B.resize h hh) b n r:=by
 intro f hs
 let m i:=drop σ v D n B.x (d i) h
 obtain ⟨c,y,hc,hy⟩:=clear_target ok lands hv m z (fun i=> (hz i).1) (by
  intro i w hw
  obtain ⟨h1,h2⟩:=(hz i).2 _ hw
  unfold m Slice.drop
  split
  next hi =>
   rw [←show v.p=a.prime from hv.prime] at h2
   exact (h2 hi).trans (inv_pow_bound σ v.p n (add_nonneg (by positivity)
    (mul_nonneg (by simpa using hi.le) (logPeriod_pos _).le)) he)
  · rwa [pow_zero])
 let g:=(algebraMap F Qbar).comp (algebraMap (𝓞 F) F)
 have hg:Function.Injective g:=fun _ _ e=> Subtype.ext (Subtype.ext e)
 refine ideal_cancel σ v D n hc.ge ?_
 rw [mix f g hg x t s z _ (fun i=> (v.p:𝓞 F)^m i*y i) ht hy]
 refine Ideal.sum_mem _ fun i _=> ?_
 rw [map_mul,map_pow,map_natCast,mul_assoc,mul_left_comm]
 exact Ideal.mul_mem_left _ _ (pay σ v D n (hd i) hh hr (hs i))
end
def task (B:FreqBox) (s:Shade F) (T:Sheet c) (h:0<T.h):Beam F c:=
 ⟨B.resize _ h,s,T.d,T.w,T.M,grid F T.M⟩
lemma task_ok (B:FreqBox) (s:Shade F) (T:Sheet c) (h:0<T.h) (ok:T.OK F u):
  (task B s T h).ok u:=
 ⟨ok.1,ok.2.1,grid_spec ok.2.1⟩
lemma row_task (B:FreqBox) (s:Shade F) (T:Sheet c) (h:0<T.h):
  L.row v D u B s T=(task B s T h).pull L v D u:=by
 rw [Lens.row,dite_eq_left h]; rfl
lemma row_le (H:Ready L t (prism σ)) (hD:0≤D) (a:Route) (ok:a.tint.Good F)
  (b:Shade F) (lands:Lands a b)
  (hv:InPart v a.sec) (hu:0≤u) (B) {ι:Type} [Fintype ι] (T:ι → Sheet c) (U:Sheet c)
  (hT : ∀ i,(T i).OK F u) (hU:U.OK F u) (test:Derive F a D B T U):
  (⨅ i,L.row v D u B b (T i)) ≤
   L.row v D u B b U:=by
 by_cases hh:0<U.h
 swap
 · rw [Lens.row,dite_eq_right hh]
   exact le_top
 rw [row_task _ _ _ hh]
 let J:={i // 0<(T i).h}
 refine le_trans ?_ (H.horn v D hD c u hu J
  (fun j=> task B b (T j.1) j.2) _ (fun _=> task_ok _ _ _ _ (hT _))
  (task_ok _ _ _ _ hU) ?_)
 · exact le_iInf fun j=> (iInf_le _ j.1).trans_eq (row_task _ _ _ j.2)
 obtain ⟨ε,hε,test⟩:=test
 filter_upwards [test,grid_spec hU.2.1,
  eventually_all.mpr (fun i=> grid_spec (hT i).2.1),
  eventually_rounds σ hε (logPeriod v.p)] with n hn hU' hT' he
 intro r hr x hx k
 obtain ⟨z,hz,hz'⟩:=hn k
 refine force σ a ok b lands hv B hD (ι:=Σ i,(T i).d n) n (belt_pos _ hr) he x (grid F U.M n k)
  (fun i=> grid F (T i.1).M n i.2) (fun i=> z i.1 i.2) (fun i=> (T i.1).h)
  (fun _=> (hT _).2.2) hh (fun l=> ?_) (fun i=> hz' _ _) (fun i hi=> hx ⟨i.1,hi⟩ i.2)
 refine (hU' k l).trans ?_
 rw [Fintype.sum_sigma,hz]
 refine Finset.sum_congr rfl fun i _=> Finset.sum_congr rfl fun j _=> ?_
 exact congrArg (fun x:Qbar=> z i j*x) (hT' i j l).symm
def plain (c:Coords σ) (w:ℝ) (B:FreqBox) (s:Shade F):Beam F c:=
 ⟨B,s,c,w,1,1⟩
lemma plain_ok (c:Coords σ) (hw:u≤w) (B) (s:Shade F):
  (plain c w B s).ok u:=by
 refine ⟨hw,allowed_one F c hw,Eventually.of_forall fun n i j=> ?_⟩
 change c n at i
 simp only [plain,Pi.one_apply,Matrix.one_apply]
 split <;> rfl
lemma plain_pull (B s):(plain c u B s).pull L v D u=L.eval v D c u B s:=by
 change (A.loc v D).pull (widen F c u u) (L.eval v D c u B s)=_
 simp [widen_id,H2.Cabinet.pull]
lemma plain_mem (B) (s:Shade F) (n) (r) (x:c n → RingV v):
  (plain c w B s).mem (prism σ v) D n r x ↔ ∀ i,x i∈ideal σ v D B s n r:=by
 change (∀ i,((1:Matrix (c n) (c n) (𝓞 F)).map (Twist.inc (Ink v.p))).mulVec x i ∈
  ideal σ v D B s n r) ↔ _
 rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]
section
variable (H:Ready L t (prism σ)) (hD:0≤D) (hu:0≤u)
include H hD hu
lemma unary (a b:Beam F c) (ha:a.ok u) (hb:b.ok u)
  (h : ∀ n r,0<r → ∀ x,a.mem (prism σ v) D n r x → b.mem (prism σ v) D n r x):
  a.pull L v D u≤b.pull L v D u:=
 (le_iInf fun _=> le_rfl).trans (H.horn v D hD c u hu Unit (fun _=> a) b (fun _=> ha) hb
  (Eventually.of_forall fun n r hr x hx=> h n r (belt_pos _ hr) x (hx ())))
lemma eval_le {B C s b}
  (h : ∀ n r, 0 < r → ideal σ v D B s n r ≤ ideal σ v D C b n r) :
  L.eval v D c u B s≤L.eval v D c u C b:=by
 rw [←plain_pull,←plain_pull]
 refine unary H hD hu _ _ (plain_ok _ le_rfl ..) (plain_ok _ le_rfl ..) (fun n r hr x=> ?_)
 rw [plain_mem,plain_mem]
 exact fun hx i=> h n r hr (hx i)
lemma through (hw:u≤w) {M:Mat c d} (hM:Allowed σ F (w-u) M) (B s):
  L.eval v D c u B s≤(A.loc v D).pull (feed F u w M) (L.eval v D d w B s):=by
 rw [←plain_pull]
 refine unary H hD hu _ ⟨B,s,d,w,M,grid F M⟩ (plain_ok _ le_rfl ..)
  ⟨hw,hM,grid_spec hM⟩ (fun n r hr x=> ?_)
 rw [plain_mem]
 exact fun hx i=> Ideal.sum_mem _ fun j _=> Ideal.mul_mem_left _ _ (hx j)
lemma back (a:Beam F c) (ha:a.ok u) (B s)
  (h : ∀ n r,0<r → ∀ x:c n → RingV v,a.mem (prism σ v) D n r x →
   ∀ i,x i∈ideal σ v D B s n r):
  a.pull L v D u≤L.eval v D c u B s:=by
 rw [←plain_pull]
 exact unary H hD hu _ _ ha (plain_ok c le_rfl B s)
  (fun n r hr x hx=> (plain_mem ..).mpr (h n r hr x hx))
lemma through_widen (hw:u≤w) (B s):
  (A.loc v D).pull (widen F c u w) (L.eval v D c w B s)=L.eval v D c u B s:=by
 refine le_antisymm ?_ (through H hD hu hw (allowed_one F c hw) B s)
 exact back H hD hu (plain c w B s) (plain_ok c hw B s) B s
  (fun _ _ _ _=> (plain_mem ..).mp)
lemma reflects (hw:u≤w) (B s) {q} (hq:q≠v.p):
  (A.loc v D).pull (radix F c q u w) (L.eval v D c w B s)=L.eval v D c u B s:=by
 have hM:=allowed_radMap F c q (sub_nonneg.mpr hw)
 refine le_antisymm ?_ (through H hD hu hw hM B s)
 refine back H hD hu ⟨B,s,c,w,_,_⟩ ⟨hw,hM,Eventually.of_forall (radInt_spec F c q)⟩ B s ?_
 intro n r hr x hx i
 have hi:((radInt F c q (w-u) n).map (Twist.inc (Ink v.p))).mulVec x i ∈
   ideal σ v D B s n r:=hx i
 rw [radInt_vec] at hi
 have e:1≤v.abs (s.τ ((q^expo σ q (w-u) n:𝓞 s.K):s.K)):=by
  change 1≤v.abs (s.τ ((q:s.K)^_))
  rw [map_pow s.τ,map_natCast s.τ,map_pow,abs_other _ hq,one_pow]
 exact ideal_cancel σ v D n e (by rwa [map_pow,map_natCast,map_pow,map_natCast])
lemma joint {ι:Type} (I:Finset ι) (B:ι → FreqBox) (s:ι → Shade F)
  (sep:Independent v.p I B s) (act : ∀ i∈I,(B i).Active v.p u):
  codim (⨅ i∈I,L.eval v D c u (B i) (s i))=D * ∑ i∈I,(s i).units c*(B i).μ:=by
 obtain ⟨⟨x,hx⟩,hp⟩:=sep
 rw [iInf_subtype',←I.sum_attach]
 exact H.chinese v D hD c u hu I (fun i=> B i) (fun i=> s i) (fun i=> act _ i.2)
  fun n r hr i j hij=> ideal_coprime σ v D n (belt_pos _ hr) (hx _ i.2) (hx _ j.2)
   (hp i.2 j.2 (hij∘Subtype.ext))
end
lemma harbor (H:Ready L t (prism σ)):Nonempty (Harbor A t):=
  ⟨{ toLens:=L
     lenPres:=H.lenPres
     cutWitness := H.cutWitness
     savings:=H.savings
     reflects:=fun _ _ hD _ B s _ _ hu hw _ hq=> reflects H hD hu hw B s hq
     through:=fun _ _ hD _ _ _ _ hu hw _ hM=> through H hD hu hw hM
     through_widen:=fun _ _ hD _ _ _ hu hw=> through_widen H hD hu hw
     anti:=fun v _ hD _ _ hu _ _ he s=> eval_le H hD hu
       (fun n _ hr=> ideal_anti σ v _ n hr he s)
     le_single:=fun v _ hD _ _ hu _ s _ hg=> eval_le H hD hu
       (fun n _ _=> ideal_single σ v _ n s hg)
     row_le:=fun _ _ hD a ok b lands hv _ hu B _=> row_le H hD a ok b lands hv hu B
     cross:=fun v _ hD a ok hv hr _ _ hu i _ _ band _ dur =>
       eval_le H hD hu fun n _ he=> ideal_cross σ v _ n he a ok hv hr i
         ((show v.p=a.prime from hv.prime) ▸ band)
         ((show v.p=a.prime from hv.prime) ▸ dur)
     joint:=fun _ _ hD _ _ hu _=> joint H hD hu }⟩
end CurveBSD.BSD.H.Slot.PaneImpl
end
namespace CurveBSD.BSD.H.Restrict.Prob.Libretto
open P2 SharedCat Geo Real MeasureTheory ProbabilityTheory Set
section Sync
variable {L K:Type}
private def Sync {A:Type} (v:Finset L) (f:L → A):=
 ∀ l∈v, ∀ r∈v,f l=f r
private lemma dep_shared (S:L → Set K) (p:(K → ℝ) → Prop) (v:Finset L)
  (h : ∀ l∈v,DependsOn p (S l)):
  DependsOn p (shared S v):=by
 classical
 induction v using Finset.induction_on with
 | empty =>
   exact (dependsOn_univ _).mono (fun _ _=> by simp [shared])
 | @insert a v _ ih =>
   intro x y e
   let z:=(S a).piecewise x y
   have hx:p x=p z:=h a (by simp) (fun k hk=> by simp [z,hk])
   refine hx.trans (ih (fun l hl=> h l (by simp [hl])) ?_)
   intro k hk
   by_cases ha:k∈S a
   · simp only [z,piecewise_eq_of_mem _ _ _ ha]
     apply e
     intro l hl
     rcases Finset.mem_insert.mp hl with rfl|h
     · exact ha
     · exact hk _ h
   · simp [z,ha]
private lemma together {S:L → Set K} {E:L → Set (K → ℝ)} {v:Finset L}
  (no : ¬Fork S E v) {A:Type} {f:L → A}
  (D:A → L → Set (K → ℝ))
  (meas : ∀ a l,MeasurableSet (D a l))
  (dep : ∀ a l,DependsOn (· ∈ D a l) (S l))
  (sync : ∀ a,Sync v (D a))
  (read : ∀ a, ∀ l∈v, ∀ x∈E l,x∈D a l ↔ f l=a):
  Sync v f:=by
 intro l hl r hr
 by_contra h
 refine no (Fork.of_label f ⟨l,hl,r,hr,h⟩ ?_)
 intro a
 refine ⟨D a l,meas a l,dep_shared S _ v ?_, ?_⟩
 · intro i hi
   rw [sync a l hl i hi]
   exact dep a i
 · intro i hi x hx
   rw [sync a l hl i hi]
   exact read a i hi x hx
private lemma together_constant {S:L → Set K} {E:L → Set (K → ℝ)} {v:Finset L}
  (no : ¬Fork S E v) {A:Type} {f:L → A} (c:A)
  (read : ∀ l∈v, ∀ x∈E l,f l=c):Sync v f:=by
 refine together no (fun a _=> {_x | c=a}) ?_ ?_ (fun _ _ _ _ _=> rfl) ?_
 · exact fun _ _=> MeasurableSet.const _
 · intro _ _ _ _ _
   rfl
 · intro a l hl x hx
   rw [read l hl x hx]
   rfl
end Sync
variable {ι:Type} [Fintype ι] {r:Round ι} {s:Stage r}
variable {X:Type} [CompleteLattice X] {u:Issue s.race X}
variable {n:ℕ}
private def state (i) (p:(u.g i).Seat) (t:Drum.Time n) (l:Leaf u n):
  Option ((u.g i).Bid p):=
 Fin.lastCases (endAt l i p) (l.2 i p) t
@[local simp] private lemma state_last (i p) (l:Leaf u n):
  state i p (Fin.last n) l=endAt l i p:=by simp [state]
@[local simp] private lemma state_step (i p) (j:Fin n) (l:Leaf u n):
  state i p j.castSucc l=l.2 i p j:=by simp [state]
private lemma decision (u:Issue s.race X) (i) (p:(u.g i).Seat) (t:Drum.Time n):
  ∃ E:Option ((u.g i).Bid p) → Set (Drum.Room n),(∀ b,Drum.Heard t (E b)) ∧
   ∀ (l:Leaf u n) x,x∈(drum u n i p).event (endAt l i p) (l.2 i p) →
    ∀ b,(x∈E b ↔ state i p t l=b):=by
 let d:=drum u n i p
 cases t using Fin.lastCases with
 | last =>
   refine ⟨_,d.heard_finish,fun l x hx b=> ?_⟩
   rw [state_last]
   refine ⟨d.finish_unique hx.1, ?_⟩
   rintro rfl
   exact hx.1
 | cast j =>
   refine ⟨_,d.heard_bid _,fun l x hx b=> ?_⟩
   rw [state_step,←hx.2 j]
   rfl
private def Axis (v:Finset (Leaf u n)) (i:WithBot ι):Prop:=
 ∀ p t,Sync v (state i p t)
variable {v:Finset (Leaf u n)}
private lemma Axis.won {i} (h:Axis v i):Sync v (fun l=> (cue l).won i):=by
 intro l hl l' hl'
 apply terminal_ext
 intro p
 simpa only [state_last] using h p (Fin.last n) l hl l' hl'
private lemma Axis.tape {i} (h:Axis v i):Sync v (fun l=> l.2 i):=by
 intro l hl l' hl'
 funext p j
 simpa using h p j.castSucc l hl l' hl'
private lemma Axis.slip {i} (h:Axis v i) (j):
  Sync v (fun l=> ((cue l).page j).slip i):=by
 intro l hl l' hl'
 exact congrArg₂ Game.Slip.mk (h.won l hl l' hl')
  (congrArg (fun tape=> fun p=> tape p j) (h.tape l hl l' hl'))
variable [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {K:Type} [Fintype K] {e:u.Seed} {d:Deck X K n}
section SyncLibretto
variable (h:SetUp u n) (no : ¬Fork (footprint e d) (scene e d) v)
include h no
private lemma sync_bin (bot:Axis v ⊥):Sync v (fun l=> (cue l).bin):=by
 refine together no (fun b l=> pilot e d l ⁻¹' choice u b) ?_ ?_ ?_ ?_
 · exact fun _ _=> (meas_choice ..).preimage (by fun_prop)
 · intro b l x y hxy
   have hp:pilot e d l x=pilot e d l y:=
    (cue l).pilot_dep e d h.hu hxy
   simp only [mem_preimage,hp]
 · intro b l hl l' hl'
   obtain ⟨_,_,hu⟩:=h.hu
   have hp:pilot e d l=pilot e d l':=
    congrArg d.mix (funext fun j=> hu.pilot _ _ _ (bot.slip j l hl l' hl'))
   simp only [hp]
 · intro b l hl x hx
   constructor
   · exact h.choice_unique (mem_choice hx)
   · rintro rfl
     exact mem_choice hx
private lemma sync_state {i p t}
  (hp : ∀ l∈v,Used l i p)
  (same : ∀ j∈Drum.span t,Sync v (fun l=> (cue l).probe e d i p j)):
  Sync v (state i p t):=by
 obtain ⟨E,heard,read⟩:=decision u i p t
 refine together no (fun b l=> probes e d l i p ⁻¹' E b) ?_ ?_ ?_ ?_
 · exact fun _ _=> (heard _).meas.preimage (by fun_prop)
 · intro b l x y hxy
   simp only [mem_preimage,h.dep_probes e d l i p hxy]
 · intro b l hl l' hl'
   refine Set.ext (fun x=> ?_)
   have pair (j) (hj:j∈Drum.span t):
     probes e d l i p x j=probes e d l' i p x j:=
    congrArg (fun f:Form K=> f x) (same j hj l hl l' hl')
   exact Iff.of_eq ((heard b).dep pair)
 · intro b l hl x hx
   exact read l _ (mem_used hx (hp l hl)) b
omit h [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private lemma sync_unused {i p}
  (hp : ∀ l∈v, ¬Used l i p) (t):Sync v (state i p t):=by
 refine together_constant no none ?_
 intro l hl x hx
 cases t using Fin.lastCases with
 | last =>
   rw [state_last]
   exact terminal_other _ (fun he=> hp l hl (le_of_eq he))
 | cast j=> rw [state_step,mem_unused hx (hp l hl)]
private lemma sync_axis (i) (prev : ∀ k < i, Axis v k) : Axis v i := by
 obtain ⟨_,_,hu⟩:=h.hu
 intro p
 induction p using WellFoundedLT.induction with
 | ind p seat =>
   by_cases hex : ∃ l∈v,Used l i p
   swap
   · exact sync_unused no (fun l hl k=> hex ⟨l,hl,k⟩)
   have hp : ∀ l∈v,Used l i p:=by
    obtain ⟨l',hl',k⟩:=hex
    intro l hl
    apply (used_iff ..).mpr
    intro q hq
    have eq:=seat q hq (Fin.last n) l hl l' hl'
    rw [state_last,state_last] at eq
    exact eq.trans ((used_iff ..).mp k q hq)
   intro t
   induction t using WellFoundedLT.induction with
   | ind t earlier =>
     refine sync_state h no hp ?_
     intro j hj l hl l' hl'
     refine congrArg (d.tap j) ?_
     refine hu.probe e ((cue l).page j) ((cue l').page j) i p (hp l hl) (hp l' hl') ?_ ?_ ?_
     · intro ne
       exact sync_bin h no (prev _ (bot_lt_iff_ne_bot.mpr ne)) l hl l' hl'
     · intro k hk
       exact (prev k hk).slip j l hl l' hl'
     · intro q hq
       change l.2 i q j=l'.2 i q j
       rw [←state_step, ←state_step]
       rcases hq.lt_or_eq with lt|rfl
       · exact seat q lt _ l hl l' hl'
       · exact earlier _ (Drum.mem_span.mp hj) l hl l' hl'
private lemma sync_cell (axes : ∀ i,Axis v i):
  Sync v (fun l=> (cue l).cell):=by
 refine together no (fun c l=> reads e d l ⁻¹' wins c) ?_ ?_ ?_ ?_
 · exact fun _ _=> (measurable_wins ..).preimage (by fun_prop)
 · intro c l x y hxy
   simp only [mem_preimage,h.dep_reads e d l hxy]
 · intro c l hl l' hl'
   have scripts:(cue l).script e=(cue l').script e:=
    funext fun j=> congrArg (u.script e) (congrArg₂ Page.mk
     (sync_bin h no (axes _) l hl l' hl')
     (funext fun i=> (axes i).slip j l hl l' hl'))
   have rr:(cue l).read e d=(cue l').read e d:=by
    funext
    unfold Queue.read
    rw [scripts]
   simp only [reads,rr]
 · intro c l hl x hx
   constructor
   · exact wins_unique (mem_wins hx)
   · rintro rfl
     exact mem_wins hx
private lemma sync:Sync v id:=by
 have axes : ∀ i,Axis v i:=fun i=> WellFoundedLT.induction i (sync_axis h no)
 intro l hl l' hl'
 exact Prod.ext (Prod.ext
  (sync_bin h no (axes _) l hl l' hl')
  (Prod.ext (sync_cell h no axes l hl l' hl')
   (funext fun i=> (axes i).won l hl l' hl')))
  (funext fun i=> (axes i).tape l hl l' hl')
end SyncLibretto
private lemma play (h:SetUp u n):(playlist u n).Playable:=by
 intro e K _ d
 refine ⟨scene e d, ?_,meas_scene e d,h.dep_scene e d,fun _ _ _ P _=> paid h P⟩
 intro v hv
 by_contra no
 have eq:=sync (e:=e) (d:=d) h no
 exact hv.not_ge (Finset.card_le_one.mpr eq)
lemma produce (hr:r.Ok) (hs:r.slack≤1/2)
  (s:Stage r) (u:Issue s.race X) (hu:u.Active):
  ∃ k:ℕ,u.Full (2^k):=by
 obtain ⟨k,l,g⟩:=hr.dyadic s
 have h:SetUp u (2^k):=⟨hr,hs,hu,l,g⟩
 exact ⟨k,_,_,playlist u _,play h,h.rich⟩
end CurveBSD.BSD.H.Restrict.Prob.Libretto
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary.Register
open CurveBSD.BSD.P2.Count SharedCat
section
variable {X Y:Type*}
  [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
private lemma term_rel (s:Set (X×Y))
  (c:Compares s)
  {ι:Type*} (f:ι → Score X) (g:ι → Score Y) (e:Term ι)
  (h : ∀ i∈e.vars, ∀ a,((f i).level a,(g i).level a)∈s) (t):
  ((e.eval f).level t,(e.eval g).level t)∈closure s:=by
 have meet {x:ℝ → X} {y:ℝ → Y} (k : ∀ t,(x t,y t)∈closure s):
   (⨅ t,x t, ⨅ t,y t)∈closure s:=by
  refine isClosed_closure.mem_of_tendsto
   ((tendsto_finset_inf x).prodMk_nhds (tendsto_finset_inf y)) (.of_forall fun b↦ ?_)
  change (b.inf x,b.inf y)∈_
  induction b using Finset.induction_on with
  | empty=> simp only [Finset.inf_empty]; exact subset_closure c.top
  | @insert t b ht ih =>
    rw [Finset.inf_insert,Finset.inf_insert]
    exact c.extend.inf (k t) ih
 have cst (a t):
   ((Score.const a).level t,(Score.const a).level t)∈closure s:=by
  rw [Score.level_const,Score.level_const]
  split
  · exact subset_closure c.top
  · exact subset_closure c.bot
 induction e generalizing t with
 | atom i=> exact subset_closure (h i (by simp) t)
 | const=> exact cst _ _
 | shift e c ih =>
   rw [Term.eval,Term.eval,Score.level_shift,Score.level_shift]
   exact ih h _
 | scale e c ih =>
   rw [Term.eval,Term.eval]
   obtain hc|hc:=lt_or_ge 0 c
   · rw [Score.level_scale _ hc,Score.level_scale _ hc]
     exact ih h _
   · rw [Score.scale_of_nonpos _ hc,Score.scale_of_nonpos _ hc]
     exact cst 0 _
 | inf _ _ ih jh =>
   rw [Term.eval,Term.eval,Score.level_inf,Score.level_inf]
   exact c.extend.inf (ih (fun m hm↦ h m (by simp [hm])) t) (jh (fun m hm↦ h m (by simp [hm])) t)
 | add _ _ ih jh =>
   rw [Term.eval,Term.eval,Score.level_add,Score.level_add]
   refine meet fun a↦ meet fun b↦ ?_
   by_cases ht:a+b<t
   · rw [iInf_pos ht,iInf_pos ht]
     exact c.extend.sup (ih (fun m hm↦ h m (by simp [hm])) a) (jh (fun m hm↦ h m (by simp [hm])) b)
   · rw [iInf_neg ht,iInf_neg ht]
     exact subset_closure c.top
end
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι} (r:Register p)
private abbrev literalObj (v):=wire r.F r.coords v
private abbrev literal (v):Marker p.P → Score (Subobject (r.literalObj v)):=
 r.canvas.mark p.P p.a (v•Pole.H)
private lemma jet_test {i:ι} [(p.P i).IsArith] {x:(p.P i).Point}
  (hx:(p.P i).GoodPoint x r.F) (t:ℝ):
  ∃ A:Test r.F r.coords, ∀ v,
   (((r.literal v) (.jet i x)).level t).fmap r.world.inc=A.ker r.world v:=by
 let m:=Canvas.rows t
 let b:=r.canvas.window p.P p.a i (Canvas.Rows.rows _ t)
 let M:Mat r.coords b:=
  fun n↦ Canvas.matrix p.P p.a i x n 0 (m n)
 obtain ⟨q,hq,_,h⟩:=Canvas.matrix_bound (C:=r.canvas) p.a hx t⁺
 have hM:MatBound r.scale r.F q M:=
  h (Canvas.Rows.rows _ t) le_rfl (fun _↦ 0)
 obtain ⟨s,d,hd,_,bd,he⟩:=Bound.clear_large hM hq
 let N:Mat r.coords b:=fun n↦ (d n:Qbar)•M n
 have hN:Allowed r.scale r.F s N:=
  ⟨bd,he.mono fun n hn i j↦ hn (i,j)⟩
 let A:Test r.F r.coords:=⟨b,N,hN.moderate⟩
 refine ⟨A,fun v↦ ?_⟩
 rw [Test.ker]
 congr 1
 have g:Allowed r.scale r.F ((v+s)-v) A.M:=hN.mono (by simp)
 rw [Test.wireK_eq _ g]
 change (r.canvas.jetScore p.P p.a _ i x).level t=_
 rw [Canvas.jetScore_level (valH _) hx]
 apply Canvas.JetTest.jetCut (valH _)
 apply Canvas.jetTest_kernel (valH _) (valH _) g.mb
 refine Eventually.of_forall fun n z↦ ?_
 change _ ↔ ((d n:Qbar)•M n).mulVec z=0
 rw [Matrix.smul_mulVec,smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr (hd n).ne')]
 exact Canvas.vanish_matrix ..
private lemma literal_pin {d:Pole} (hk:d.Valid r.F) (hd:0<d) (t v:ℝ):
  ((r.literal v (.pin d)).level t).fmap r.world.inc =
   r.world.pin r.coords v (t⁺ • d):=by
 change ((pinScore _ _ _ _).level _).fmap _=_
 rw [pinScore_level (valH _) hk hd]
 rfl
private lemma slide_pin_anchor {A d:Pole} (h:0≤A) (hl:A.AtLevel r.F)
  (hd:Pin r.F d) {u} (hu:0≤u) (e:p.W-u=A.pin.width):
  (r.world.pin r.coords u d⊓r.world.anchor r.coords u A.anchor).push
    (r.world.slide r.coords u p.W A.pin)=r.cut (A+d):=by
 have hp:=Pin.pin h hl
 have ha:
   (r.world.anchor r.coords p.W A.anchor).pull (r.world.slide r.coords u p.W A.pin) =
    r.world.anchor r.coords u A.anchor:=
  r.world.pull_anchor hu (sub_nonneg.mp (e.symm ▸ hp.width)) (hp.at_gap _ e) (scalar_inj ..) _
 rw [←ha,push_inf_pull,r.world.push_slide_pin _ hp hd e,cut,World.cut]
 simp [hd.val.1.pin_eq,hd.val.1.anchor_eq]
private lemma capacity_le
  [∀ i,(p.P i).IsArith] {A:Pole} (h:0≤A) (hl:A.AtLevel r.F)
  {e:Term (Marker p.P)} (he : ∀ m∈e.vars,m.AtLevel r.F)
  (u:ℝ) (hu:A.anchor.width≤u) (eq:p.W-u=A.pin.width) (t:ℝ):
  let v:=u-A.anchor.width
  let x:=(e.eval (r.score A)).level t
  size x=size ((e.eval (r.literal v)).level t)∧IsComplemented x:=by
 have hp:=Pin.pin h hl
 have ha:Mark r.F A.anchor:=⟨Pole.anchor_nonneg h,by simp,hl.anchor⟩
 have hu0:=(Pole.width_nonneg ha.nn).trans hu
 intro v x
 have hv:0≤v:=sub_nonneg.mpr hu
 let f:=r.world.slide r.coords u p.W A.pin
 have:Mono f:=r.world.mono_slide _ hp eq
 have top:(r.world.anchor r.coords u A.anchor).push f=r.cut A:=
  r.world.slide_anchor _ hu0 h hl eq
 have c:=World.compares_pp ha hu top
 suffices rel:(x,(e.eval (r.literal v)).level t) ∈
   closure (r.world.pp A.anchor f (r.cut A)) by
  obtain ⟨z,_,zi,zs⟩:=World.complements_pp ha hu top rel
  exact ⟨c.extend.eq rel,z.1,disjoint_iff.mpr (congrArg Prod.fst zi),
   codisjoint_iff.mpr (congrArg Prod.fst zs)⟩
 refine term_rel _ c _ _ _ ?_ _
 intro m hm t
 have level:=he m hm
 cases m with
 | pin d =>
   by_cases hd:d.IsPin∧0<d
   · have hk:d.Valid r.F:=⟨hd.1,level hd⟩
     have hpin:Pin r.F (t⁺ • d):=
      ⟨smul_nonneg (posPart_nonneg _) hd.2.le,hk.smul _⟩
     obtain ⟨φ,hφ⟩:=Formula.exists_pin r.world r.coords hpin
     refine World.mem_pp φ ?_ ?_
     · dsimp only
       rw [score,ite_eq_left hd,r.slice_level h hl hd.2 hk.2,hφ _ hu0]
       exact (r.slide_pin_anchor h hl hpin hu0 eq).symm
     · dsimp only
       rw [hφ _ hv,World.anchor_zero,inf_top_eq]
       exact r.literal_pin hk hd.2 t v
   · rw [score,ite_eq_right hd,literal,Canvas.mark,pinScore,ite_eq_right hd,
       Score.zero_eq,Score.zero_eq,Score.level_const,Score.level_const]
     split
     · exact c.top
     · exact c.bot
 | jet i z =>
   obtain ⟨B,hB⟩:=r.jet_test (i:=i) (x:=z) level t
   refine World.mem_pp (Formula.kernel B) ?_ ?_
   · change (r.jet i z).level t⊓r.cut A=_
     have left:(r.jet i z).level t=B.ker r.world p.W:=hB _
     rw [left,Formula.read_kernel,inf_comm (B.ker _ u), ←B.slide r.world hp eq,
      push_inf_pull,top,inf_comm]
   · rw [Formula.read_kernel,World.anchor_zero,inf_top_eq]
     exact hB _
variable [∀ i,(p.P i).IsArith] {A:Pole} (h:0≤A) (hl:A.AtLevel r.F)
 {e:Term (Marker p.P)} (he : ∀ m∈e.vars,m.AtLevel r.F)
include h hl he
private lemma formula (t):
  size ((e.eval (r.score A)).level t) =
   size ((e.eval (r.literal (p.W-A.width))).level t) ∧
  IsComplemented ((e.eval (r.score A)).level t):=by
 obtain hw|hw:=le_total A.width p.W
 · have eA:A.width=A.pin.width+A.anchor.width:=by
    rw [←Pole.width_add,Pole.pin_add_anchor]
   rw [eA, ←sub_sub]
   exact r.capacity_le h hl he _ (by linarith) (by abel) t
 · have z (x:Set.Iic (r.cut A)):x=⊥:=
    Subtype.ext (bot_unique (x.prop.trans (r.cut_bot h hl hw).le))
   have z' (y:Subobject (r.literalObj (p.W-A.width))):size y=0:=by
    refine le_antisymm ((size_le_len _).trans ?_) (size_nonneg _)
    rw [literalObj,len_wire,posPart_of_nonpos (sub_nonpos.mpr hw),mul_zero]
   rw [z ((e.eval (r.score A)).level t),size_bot,z']
   exact ⟨rfl,isComplemented_bot⟩
lemma Proof.size_eval (t):
  size ((e.eval (r.score A)).level t)=reference p.u p.P p.a (p.W-A.width) e t:=by
 rw [(r.formula h hl he t).1,literal,Canvas.size_eval _ (valH _) he]
 rw [Pole.width_smul,Pole.width_H,mul_one]
 change Canvas.volume p.a/Canvas.volume p.a*_=_
 rw [div_self p.vol_pos.ne',one_mul]
lemma Proof.eval_split:
  (e.eval (r.score A)).Split:=
 fun t↦ (r.formula h hl he t).2
end BSD.P2.Primary.Register
end CurveBSD
end
end
namespace CurveBSD.BSD.P2.Primary.Register
open SharedCat
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι} (r:Register p)
 [∀ i,(p.P i).IsArith] {A:Pole} (h:0≤A) (hl:A.AtLevel r.F)
 {e:Term (Marker p.P)} (he : ∀ m∈e.vars,m.AtLevel r.F)
include h hl he
lemma size_eval (t):
  size ((e.eval (r.score A)).level t)=reference p.u p.P p.a (p.W-A.width) e t:=by
 exact Proof.size_eval r h hl he t
lemma eval_split:
  (e.eval (r.score A)).Split:=by
 exact Proof.eval_split r h hl he
end CurveBSD.BSD.P2.Primary.Register
noncomputable section
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter
namespace BSD.P2.Assembly
open Primary SharedCat
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι}
  {r:Option Level → ℝ}
namespace Lab
open CategoryTheory CategoryTheory Subobject CurveBSD.BSD.P2.Count Collision
variable (l:Lab p r)
private def marker (R:Register p) (m:Marker p.P):Score R.L:=
 (R.canvas.mark p.P p.a (p.W•Pole.H) m).map _ R.world.isMap
private lemma marker_pin (R:Register p) {A:Pole}
  (h:0<A) (hl:A.Valid R.F):
  marker R (.pin A)=R.depth A:=by
 apply Score.ext; intro t
 rw [marker,Score.level_map,Canvas.mark,pinScore_level (valH _) hl h,
  R.depth_level h hl.2,Register.cut,World.cut_pin _ _ _ (hl.smul _).1]
 rfl
private def index:Marker family → Marker p.P:=
 Marker.map (fun _=> l.j) (fun _=> l.line)
private def lineScore (n) (m:Marker family):=marker (l.reg n) (l.index m)
private lemma line_split (n) (e:Collision.Expr):(e.eval (l.lineScore n)).Split:=
 (Register.Native.eval _ (fun _=> ⟨_,rfl⟩) e).split
private lemma line_rec (e:Collision.Expr) (he : ∀ m∈e.vars,JetOnly m):
  l.tr.Rec (fun n=> e.eval (l.lineScore n)):=by
 induction e with
 | atom m =>
   have hm:=he m (by simp)
   cases m
   · exact hm.elim
   · exact l.jet ..
 | const=> exact .const ..
 | shift _ _ ih=> exact (ih he).shift _
 | scale _ _ ih=> exact (ih he).scale _
 | inf _ _ ih jh =>
   exact (ih (fun m hm=> he m (by simp [hm]))).inf (jh (fun m hm=> he m (by simp [hm])))
 | add e f ih jh =>
   exact (ih (fun m hm=> he m (by simp [hm]))).add
    (jh (fun m hm=> he m (by simp [hm])))
    (.of_forall (fun n=> l.line_split n (e.add f)))
variable [∀ i,(p.P i).IsArith]
private lemma size_marker (R:Register p) (e:Term (Marker p.P))
  (he : ∀ m∈e.vars,m.AtLevel R.F) (a):
  size ((e.eval (marker R)).level a)=reference p.u p.P p.a p.W e a:=by
 unfold marker
 rw [←e.map_eval _ _ _ (fmap_inf _) (fmap_sup _),Score.level_map,
  R.world.lenPres.size_fmap,Canvas.size_eval _ (valH _) he,
  div_self p.vol_pos.ne',one_mul]
 simp
private lemma line_rank {n} (e:Collision.Expr)
  (he : ∀ m∈e.vars,(l.index m).AtLevel (l.reg n).F) (a):
  size ((e.eval (l.lineScore n)).level a) =
   reference p.u family (fun _=> p.a l.j) p.W e a:=by
 rw [←reference_rename (Q:=p.P) (fun _=> l.j) (fun _ _ _=> Subsingleton.elim ..)
  (fun _=> l.line) (fun _=> rfl) (fun _=> inferInstance) p.a_pos]
 refine Eq.trans ?_ (size_marker (l.reg n) (e.rename l.index) ?_ a)
 · rw [Term.eval_rename]; rfl
 · intro m hm
   obtain ⟨k,hk,rfl⟩:=(Term.mem_vars_rename ..).mp hm
   exact he k hk
private lemma line_le {n} {e d:Collision.Expr} {a b}
  (he : ∀ m∈e.vars,(l.index m).AtLevel (l.reg n).F)
  (hd : ∀ m∈d.vars,(l.index m).AtLevel (l.reg n).F)
  (h:LevelLe p.u (p.a l.j) p.W e a d b):
  (e.eval (l.lineScore n)).level a≤(d.eval (l.lineScore n)).level b:=by
 unfold LevelLe at h
 rw [←l.line_rank _ he, ←l.line_rank (n:=n)] at h
 · apply inf_eq_left.mp
   apply eq_of_le_of_size_eq inf_le_left
   simpa [sub_sub_cancel] using h
 · intro m hm
   simp only [Term.mem_vars_inf,Term.vars_shift] at hm
   exact hm.elim (he m) (hd m)
private lemma arch_pin (F:Level) (v:IPlace F):
  l.tr.Rec (fun n=> (l.reg n).depth (Cell.place F (.infinite v)).pole):=by
 let A:=(Cell.place F (.infinite v)).pole
 have ha:0<A:=Cell.pole_pos _
 refine .of_approx (l.uniform_depth ha) (l.split_depth ha) fun ε hε=> ?_
 obtain ⟨e,he,h⟩:=approx_pin (W:=p.W) (p.a_pos l.j) F v hε
 specialize h p.u p.W p.W_pos le_rfl
 refine ⟨_,l.line_rec e he,?_⟩
 filter_upwards [l.growsPole A,eventually_all.mpr
  (fun m:e.vars=> l.growsMarker (l.index m))] with n hn hn'
 let P:Collision.Expr := .atom (.pin A)
 have hp : ∀ m∈P.vars,(l.index m).AtLevel (l.reg n).F:=by
  intro m hm
  have:m = .pin A:=by simpa [P] using hm
  subst m
  exact fun _=> hn
 have eq:P.eval (l.lineScore n)=(l.reg n).depth A:=
  marker_pin _ ha ⟨Cell.isPin_place _ _,hn⟩
 rw [←eq]
 constructor
 · intro t
   rw [Score.level_shift]
   simpa using l.line_le hp (fun m hm=> hn' ⟨m,hm⟩) (h (t-ε)).1
 · exact fun t=> l.line_le (fun m hm=> hn' ⟨m,hm⟩) hp (h t).2
private lemma cell (c:Cell):l.tr.Rec (fun n=> (l.reg n).depth c.pole):=by
 cases c with
 | place F w =>
   cases w with
   | infinite v=> exact l.arch_pin F v
   | finite v =>
     simpa [Route.target,Sector.pole] using l.finite_pin (.single F v 1)
 | time x=> exact l.anchor (by simp) (Cell.pole_pos _)
variable {A:Pole}
lemma ember (h:0<A):l.tr.Rec (fun n=> (l.reg n).depth A):=by
 obtain ⟨z,hz,eq⟩:=l.stencil le_rfl h l.tr.Rec
  (fun _ hf _ hg=> hf.inf hg) (fun c _ u v=> ((l.cell c).shift u).scale v)
 refine hz.congr ?_
 filter_upwards [eq,l.growsPole A] with n he hl
 apply Score.ext; intro t
 rw [Register.depth_level _ h hl]
 simpa [Register.cut_zero] using he t
lemma cut_lever (h:0≤A):
  l.tr.Lever (fun n=> (l.reg n).cut A) (l.sheet.cut A):=by
 rcases h.eq_or_lt with rfl|h
 · simp_rw [Register.cut_zero,l.sheet_zero]
   exact .top _
 simpa [sheet,h.ne'] using l.lever_depth h (l.ember h) 1
lemma cut_pair (h:0≤A):
  l.tr.Pair (fun n=> (l.reg n).cut A) (l.sheet.cut A):=
 (l.cut_lever h).pair
lemma jet_pair (i x a):
  l.tr.Pair (fun n=> ((l.reg n).jet i x).level a) (l.sheet.jet i x a):=by
 refine ((l.jet i x).lever (.of_forall fun _=> Register.jet_split _ _ _)
  (reference p.u p.P p.a p.W (.atom (.jet i x))) ?_ (.of_forall fun _=> rfl)).pair
 filter_upwards [l.growsMarker (.jet i x)] with n hn t
 exact size_marker (l.reg n) (.atom (.jet i x)) (by simpa) t
end Lab
end BSD.P2.Assembly
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
open Filter Real Topology SharedCat CategoryTheory CategoryTheory
open scoped Classical
namespace Harbor
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff} (H:Harbor A t)
 {c:Coords σ} {w:ℝ}
def Hits (C:FreqBox) (f:F.G) (δ x:ℝ) (g:F.G) (v:FPlace F):Prop:=
 F.Unram v.p∧v.frobOver ℚ=f⁻¹*g ∧
  logPeriod v.p-x∈Set.Ico (δ-C.y) (-C.x)
def rate (C:FreqBox) (δ:ℝ) (v:FPlace F):=
 (C.h-δ)*logPeriod v.p/v.p
lemma rate_nn {C:FreqBox} {δ:ℝ} (h:δ<C.h) (v:FPlace F):
  0≤rate C δ v:=
 div_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (logPeriod_pos _).le) (Nat.cast_nonneg _)
namespace Hits
variable {C:FreqBox} {f:F.G} {δ x:ℝ} {g:F.G} {v:FPlace F}
lemma turn (h:Hits C f δ x g v):g*(v.frobOver ℚ)^(-1:ℤ)=f:=by
 rw [h.2.1]
 group
lemma point (h:Hits C f δ x g v) (hδ:0<δ):
  x-logPeriod v.p∈C.band:=
 ⟨by linarith only [h.2.2.2],by linarith only [hδ,h.2.2.1]⟩
lemma cross (B:FreqBox) (h:Hits C f δ B.x g v)
  (hl:B.len≤δ) (hs:B.h≤δ) (ht:δ<C.h) (ha:B.Active v.p w)
  (Y:A.gen.Cut (wire F c w)) (hy:Y≤H.ker c w C (.single F f)):
  let D:=exp B.x*rate C δ v
  A.red v D Y≤A.red v D (H.ker c w B (.single F g)):=by
 intro D
 have hD:0≤D:=mul_nonneg (exp_pos _).le (rate_nn ht v)
 rw [H.red_eq v hD c B ha]
 let hw:=active_width_nonneg ha
 let T:=(B.trans ((-1:ℤ)*logPeriod v.p)).resize C.h C.pos
 have e:T≤C:=by
  refine ⟨FreqBox.band_subset.mpr ?_,le_rfl⟩
  simp only [T,FreqBox.resize_x,FreqBox.resize_y,FreqBox.trans_x,FreqBox.trans_y,Int.cast_neg,
   Int.cast_one]
  unfold FreqBox.len at hl
  exact ⟨by linarith only [h.2.2.2],by linarith only [hl,h.2.2.1]⟩
 refine (A.red_mono v hD hy).trans ((H.red_le v hD c hw C _).trans
  ((H.anti v hD c hw e _).trans ?_))
 rw [←h.turn]
 refine H.cross v hD (.single F v g) (show F≤F from le_rfl) (inPart_self v)
  h.1 c hw (-1) B T rfl (hs.trans_lt ht) ?_
 change D≤B.crossDur v.p T
 have hp:=logPeriod_pos v.p
 have hx:T.x=B.x-logPeriod v.p:=by simp [T,sub_eq_add_neg]
 rw [FreqBox.crossDur,hx,min_eq_right (exp_le_exp.mpr (sub_le_self _ hp.le)),exp_sub,
  show exp (logPeriod v.p)=v.p from exp_log (by exact_mod_cast v.p.2.pos)]
 have hD':D=exp B.x/v.p*logPeriod v.p*(C.h-δ):=by unfold D rate; ring
 rw [hD']
 exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs _) (by positivity)
end Hits
lemma hits_finite (C:FreqBox) (f:F.G) (δ x:ℝ) (g:F.G):
  Set.Finite {v | Hits C f δ x g v}:=
 (P1.finite_place_log_le F (x-C.x)).subset fun v (h:Hits C f δ x g v)=> by
  change logPeriod v.p≤x-C.x
  linarith only [h.2.2.2]
def hitsSet (C:FreqBox) (f:F.G) (δ x:ℝ) (g:F.G):=
 (hits_finite C f δ x g).toFinset
lemma mem_hits {C:FreqBox} {f g:F.G} {δ x} {v}:
  v∈hitsSet C f δ x g ↔ Hits C f δ x g v:=
 Set.Finite.mem_toFinset _
def supply (C:FreqBox) (f:F.G) (δ x:ℝ) (g:F.G):=
 ∑ v∈hitsSet C f δ x g,weight v*rate C δ v
lemma supply_lim (C:FreqBox) (f:F.G) {δ:ℝ} (hl:δ<C.len) (g:F.G):
  Tendsto (fun x=> supply C f δ x g) atTop (𝓝 ((C.h-δ)*((C.len-δ)/F.degree))):=by
 rw [show C.len-δ = -C.x-(δ-C.y) by unfold FreqBox.len; ring]
 have h:δ-C.y ≤ -C.x:=by unfold FreqBox.len at hl; linarith
 refine ((P1.chebotarev_log (S:={p | F.Unram p}) F.eventually_unram (f⁻¹*g) h).const_mul _).congr
  (fun x=> ?_)
 change _ * ∑' v,{v | Hits C f δ x g v}.indicator
  (fun v=> weight v*logPeriod v.p/v.p) v=_
 rw [tsum_eq_sum (s:=hitsSet C f δ x g),Finset.mul_sum]
 swap
 · intro v hv
   rw [Set.indicator_of_notMem]
   exact fun h=> hv (mem_hits.mpr h)
 exact Finset.sum_congr rfl fun v hv=> by
  rw [Set.indicator_of_mem (show v∈{v | Hits C f δ x g v} from mem_hits.mp hv)]
  unfold rate; ring
variable {ι:Type} (I:Finset ι) (C:ι → FreqBox) (f:ι → F.G)
lemma sum_supply (hw:w < ∑ i∈I,(C i).μ/F.degree):
  ∃ δ>0,(∀ i∈I,δ<(C i).h) ∧
   ∀ᶠ x in atTop, ∀ g,w < ∑ i∈I,supply (C i) (f i) δ x g:=by
 let p (δ:ℝ) := ∑ i∈I,((C i).h-δ)*(((C i).len-δ)/F.degree)
 have hp:Continuous p:=by unfold p; fun_prop
 have h₀:w<p 0:=by simpa [p,FreqBox.μ,mul_div_assoc] using hw
 obtain ⟨δ,hδ,h,hp⟩ : ∃ δ > 0, (∀ i ∈ I, δ < min (C i).h (C i).len) ∧ w < p δ := by
  apply Filter.Eventually.exists (f:=𝓝[>] (0:ℝ))
  refine (eventually_mem_nhdsWithin).and <| (eventually_nhdsWithin_of_eventually_nhds ?_)
  exact ((Filter.eventually_all_finset I).mpr fun i _ =>
   gt_mem_nhds (lt_min (C i).pos (C i).len_pos)).and
   ((hp.tendsto _).eventually (lt_mem_nhds h₀))
 simp only [lt_min_iff] at h
 exact ⟨δ,hδ,fun i hi=> (h i hi).1,eventually_all.mpr fun g =>
  (tendsto_finsetSum _ (fun i hi=> supply_lim (C i) (f i) (h i hi).2 g)).eventually
   (lt_mem_nhds hp)⟩
lemma collect {V:Type} (sets:ι → Finset V) (a:ι → V → ℝ) (mass:V → ℝ)
  (P:V → ℝ → Prop)
  (disj:(I:Set ι).PairwiseDisjoint sets)
  (h : ∀ i∈I, ∀ v∈sets i,P v (a i v)):
  ∃ (S:Finset V) (d:V → ℝ),(∀ v∈S,P v (d v)) ∧
   ∑ v∈S,mass v*d v = ∑ i∈I, ∑ v∈sets i,mass v*a i v:=by
 let d v := ∑ i∈I,if v∈sets i then a i v else 0
 have e {i} (hi:i∈I) {v} (hv:v∈sets i):d v=a i v:=by
  unfold d
  rw [Finset.sum_eq_single_of_mem _ hi
   (fun j hj he=> ite_eq_right <| Finset.disjoint_left.mp (disj hi hj he.symm) hv),ite_eq_left hv]
 refine ⟨I.biUnion sets,d,?_,?_⟩
 · intro v hv
   obtain ⟨i,hi,hv⟩:=Finset.mem_biUnion.mp hv
   rw [e hi hv]
   exact h i hi v hv
 · rw [Finset.sum_biUnion disj]
   exact Finset.sum_congr rfl fun i hi=> Finset.sum_congr rfl fun v hv=> by rw [e hi hv]
def Apart:Prop:=
 (I:Set ι).Pairwise (fun i j=> f i=f j → Disjoint (C i).band (C j).band)
def Thin (Y:A.gen.Cut (wire F c w)):Prop:=
 ∃ k>0, ∃ δ>0, ∃ N>logPeriod two,
  ∀ B:FreqBox,N≤B.x → B.h≤δ → B.len≤δ → B.h*(B.x+N)≤w →
   ∀ g,k*dirDist Y (H.ker c w B (.single F g))≤cost A Y/exp B.x +
    c.volume*B.μ*remainder t F w B.h B.len
lemma thin (hw:w < ∑ i∈I,(C i).μ/F.degree) (sep:Apart I C f)
  (Y:A.gen.Cut (wire F c w)) (hy:A.ht Y≠⊤)
  (hy' : ∀ i∈I,Y≤H.ker c w (C i) (.single F (f i))):
  H.Thin Y:=by
 obtain ⟨r,hr,hr'⟩:=exists_between hw
 obtain ⟨δ,hδ,h,he⟩:=sum_supply I C f hr'
 have hen : ∀ᶠ N in atTop, ∀ i∈I, -(C i).x≤N:=
  (eventually_all_finset I).mpr fun _ _=> eventually_ge_atTop _
 obtain ⟨N,hN⟩:=eventually_atTop.1 (he.and (hen.and (eventually_gt_atTop (logPeriod two))))
 have hn:=(hN N le_rfl).2.1
 have hn':=(hN N le_rfl).2.2
 refine ⟨r-w,sub_pos.mpr hr,δ,hδ,N,hn',fun B hx hs hl hwide g=> ?_⟩
 have act (p:Nat.Primes) (hp:logPeriod p≤B.x+N):B.Active p w:=
  le_trans (mul_le_mul_of_nonneg_left hp B.pos.le) hwide
 obtain ⟨S,d,hd,heq⟩:=collect I
  (fun i=> hitsSet (C i) (f i) δ B.x g)
  (fun i v=> exp B.x*rate (C i) δ v)
  weight
  (fun v D=> 0≤D∧A.red v D Y≤A.red v D (H.ker c w B (.single F g)))
  (by
   intro i hi j hj hij
   refine Finset.disjoint_left.mpr fun v hi' hj' => ?_
   have hi':=mem_hits.mp hi'
   have hj':=mem_hits.mp hj'
   exact Set.disjoint_left.mp (sep hi hj hij (hi'.turn.symm.trans hj'.turn))
    (hi'.point hδ) (hj'.point hδ))
  (by
   intro i hi v hv
   have hv:=mem_hits.mp hv
   refine ⟨mul_nonneg (exp_pos _).le (rate_nn (h i hi) _),
    hv.cross H B hl hs (h i hi) (act _ ?_) Y (hy' i hi)⟩
   linarith only [hv.2.2.2,hn i hi])
 refine H.single_test c Y hy B (act two (by linarith [logPeriod_pos two])) g S d ?_ hd
 rw [add_sub_cancel,heq]
 refine (mul_le_mul_of_nonneg_left ((hN B.x hx).1 g).le (exp_pos _).le).trans_eq ?_
 rw [Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _=> by
  rw [supply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=> mul_left_comm ..
end CurveBSD.BSD.H.Slot.Harbor
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
open Filter Real Topology SharedCat CategoryTheory CategoryTheory
open scoped Classical
namespace Harbor
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff} (H:Harbor A t)
 {c:Coords σ} {w r:ℝ}
namespace Test
def n (r:ℝ) := ⌊r^3⌋₊
def h (w r:ℝ):=w/(r^2+2*r)
def mass (w r:ℝ):=(n r:ℝ)*(h w r*r⁻¹)
def tailN (r:ℝ):=(n r:ℝ)/exp r
lemma h_pos (hw:0<w) (hr:0<r):0<h w r:=by unfold h; positivity
lemma ratio_lim:Tendsto (fun r=> (n r:ℝ)/r^3) atTop (𝓝 1):=
 tendsto_nat_floor_div_atTop.comp (tendsto_pow_atTop (by decide:(3:ℕ)≠0))
lemma tail_lim:Tendsto tailN atTop (𝓝 0):=by
 have e:=ratio_lim.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3)
 rw [one_mul] at e
 refine e.congr' ((eventually_gt_atTop 0).mono fun r hr=> ?_)
 rw [←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'),exp_neg,tailN,div_eq_mul_inv]
lemma main_lim (w:ℝ):Tendsto (fun r=> h w r*r^2) atTop (𝓝 w):=by
 have e:Tendsto (fun r:ℝ=> 1+2/r) atTop (𝓝 1):=by
  simpa using tendsto_const_nhds (x:=(1:ℝ)) |>.add
   (tendsto_const_nhds.div_atTop (a:=(2:ℝ)) tendsto_id)
 have e':=tendsto_const_nhds (x:=w) |>.div e one_ne_zero
 rw [div_one] at e'
 refine e'.congr' ((eventually_gt_atTop 0).mono fun r hr=> ?_)
 simp only [h,Pi.div_apply]
 field_simp
lemma mul_lim (w:ℝ):Tendsto (fun r=> h w r*r) atTop (𝓝 0):=
 ((main_lim w).div_atTop tendsto_id).congr' ((eventually_gt_atTop 0).mono fun r hr=> by
  simp only [id_eq]; field_simp)
lemma h_lim (w:ℝ):Tendsto (h w) atTop (𝓝 0):=
 ((mul_lim w).div_atTop tendsto_id).congr' ((eventually_gt_atTop 0).mono fun _ hr =>
  mul_div_cancel_right₀ _ hr.ne')
lemma mass_lim (w:ℝ):Tendsto (mass w) atTop (𝓝 w):=by
 have e:=ratio_lim.mul (main_lim w)
 rw [one_mul] at e
 refine e.congr' ((eventually_gt_atTop 0).mono fun r hr=> ?_)
 unfold mass
 field_simp
lemma rem_lim (t:Tariff) (F:Level) (w:ℝ):
  Tendsto (fun r=> remainder t F w (h w r) r⁻¹) atTop (𝓝 0):=by
 simpa [remainder,div_eq_mul_inv,←mul_assoc,mul_right_comm] using
  (((Real.continuous_exp.tendsto _).comp tendsto_inv_atTop_zero).mul
   (((mul_lim w).mul_const (t.r (some F))).const_add w)).sub
    ((((h_lim w).const_mul 2).mul_const (logPeriod two)).const_sub w)
lemma estimate (hw:0<w) (Y:A.gen.Cut (wire F c w))
  (hr:0<r) (hl:r⁻¹≤0.54) (p) (hp:r^2=logPeriod p) (hun:F.Unram p)
  (k M:ℝ) (hk:0<k)
  (hM : ∀ B:FreqBox,B.len=r⁻¹ → B.h=h w r → r≤B.x → B.x≤r+r^2 →
   ∀ g,k*dirDist Y (H.ker c w B (.single F g))≤M):
  k*(cap F c*mass w r-codim Y)≤n r*(F.degree:ℝ)*M:=by
 have hl':=inv_pos.mpr hr
 let B (i:Fin (n r)):=FreqBox.ofLen (r+(i:ℕ)*r⁻¹) _ _ hl' hl (h_pos hw hr)
 have hx i:r≤(B i).x:=le_add_of_nonneg_right (by positivity)
 have hy i:(B i).y≤r+r^2:=by
  have hi:((i:ℕ):ℝ)+1≤r^3:=
   le_trans (by exact_mod_cast i.isLt) (show (n r:ℝ)≤_ from Nat.floor_le (by positivity))
  rw [show r^3=r^2*r by ring, ←div_le_iff₀ hr,div_eq_mul_inv] at hi
  simp only [B,FreqBox.ofLen_y]
  linarith only [hi]
 have before (i j) (h:i<j):(B i).y≤(B j).x:=by
  have e:((i:ℕ):ℝ)+1≤(j:ℕ):=by exact_mod_cast h
  simp only [B,FreqBox.ofLen_y,FreqBox.ofLen_x]
  linarith only [mul_le_mul_of_nonneg_right e hl'.le]
 let:=Fintype.ofFinite F.G
 let I:=Fin (n r)×F.G
 let C (i:I):=B i.1
 let s (i:I):=Shade.single F i.2
 let X (i:I):=H.ker c w (C i) (s i)
 have card:(Finset.univ:Finset I).card=n r*F.degree:=by
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,←Nat.card_eq_fintype_card,F.card_G]
 have sep:Independent p Finset.univ C s:=by
  refine ⟨⟨r,fun i _=> Set.Ico_subset_Ico (hx _) (hp ▸ hy i.1)⟩,?_⟩
  intro i _ j _ hij
  rcases lt_trichotomy i.1 j.1 with lt|eq|gt
  · exact Or.inl (FreqBox.band_disjoint.mpr (Or.inl (before _ _ lt)))
  · exact Or.inr ⟨F,le_rfl,hun,i.2,j.2,fun e=> hij (Prod.ext eq e),rfl,rfl⟩
  · exact Or.inl (FreqBox.band_disjoint.mpr (Or.inr (before _ _ gt)))
 have ha (i):(C i).Active p w:=by
  change h w r*_≤_
  rw [←hp,h,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hw.le
 have he:codim (⨅ i∈Finset.univ,X i)=cap F c*mass w r:=by
  refine (H.codim_meet Finset.univ C s c hw.le sep (fun i _=> ha i)).trans ?_
  simp only [s,C,B,Shade.units_single,FreqBox.μ,FreqBox.ofLen_len,FreqBox.ofLen_h]
  rw [Finset.sum_const,card,nsmul_eq_mul,Nat.cast_mul,cap,mass]
  ring
 calc
  _≤k*dirDist Y (⨅ i∈Finset.univ,X i):=by
   rw [dirDist_eq_codim_sub,he]
   exact mul_le_mul_of_nonneg_left (sub_le_sub_left (codim_anti le_sup_left) _) hk.le
  _≤k * ∑ i,dirDist Y (X i):=
   mul_le_mul_of_nonneg_left (dirDist_biInf_right ..) hk.le
  _ ≤ ∑ _i:I,M:=by
   rw [Finset.mul_sum]
   exact Finset.sum_le_sum fun i _ =>
    hM (B i.1) (FreqBox.ofLen_len ..) rfl (hx _) ((B i.1).xy.le.trans (hy _)) i.2
  _=_:=by rw [Finset.sum_const,card,nsmul_eq_mul,Nat.cast_mul]
lemma bot_of_thin (hw:0<w) {Y:A.gen.Cut (wire F c w)} (hy:H.Thin Y):
  Y=⊥:=by
 obtain ⟨k,hk,δ,hδ,N,hN,hy⟩:=hy
 suffices k*(cap F c*w-codim Y)≤0 by
  symm
  apply eq_of_codim bot_le
  rw [codim_bot,H.len_wire c hw.le]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right this hk)
 let R (p:Nat.Primes) := √(logPeriod p)
 have hR:Tendsto R cofinite atTop:=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
   (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite)))
 let e (r:ℝ):=F.degree*(cost A Y*tailN r +
  c.volume*mass w r*remainder t F w (h w r) r⁻¹)
 have he:Tendsto e atTop (𝓝 0):=by
  simpa using ((tail_lim.const_mul (cost A Y)).add
   (((mass_lim w).const_mul c.volume).mul (rem_lim t F w))).const_mul (F.degree:ℝ)
 refine le_of_tendsto_of_tendsto
  (((((mass_lim w).const_mul (cap F c)).sub_const (codim Y)).const_mul k).comp hR)
  (he.comp hR) ?_
 filter_upwards [F.eventually_unram,hR.eventually (eventually_ge_atTop N),
  ((h_lim w).comp hR).eventually_le_const hδ,
  (tendsto_inv_atTop_zero.comp hR).eventually_le_const
   (show 0 < min δ 0.54 by positivity)] with p hun hp hh hl
 let r:=R p
 have hr:0<r:=((logPeriod_pos two).trans hN).trans_le hp
 let M:=cost A Y/exp r +
  c.volume*(h w r*r⁻¹)*remainder t F w (h w r) r⁻¹
 obtain ⟨hl,hl'⟩:=le_min_iff.mp hl
 refine (estimate H hw Y hr hl' p (sq_sqrt (logPeriod_pos p).le) hun k M hk
  (fun B bl bh bx bx' g=> ?_)).trans_eq ?_
 · have bw:B.h*(B.x+N)≤w:=by
    have hp:N≤r:=hp
    rw [bh,h,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [bx',hp]) hw.le
   refine (hy B (le_trans hp bx) (bh.trans_le hh) (bl.trans_le hl) bw g).trans ?_
   rw [FreqBox.μ,bh,bl]
   exact add_le_add (div_le_div_of_nonneg_left ENNReal.toReal_nonneg
    (exp_pos r) (exp_le_exp.mpr bx)) le_rfl
 · change _=e r
   unfold M e tailN mass
   ring
end Test
variable {ι:Type} (I:Finset ι) (B:ι → FreqBox) (g:ι → F.G)
lemma joint_small (c) (hw:0<w)
  (hw':w < ∑ i∈I,(B i).μ/F.degree) (sep:Apart I B g):
  H.meet I B (fun i=> .single F (g i)) c w=⊥:=
 Test.bot_of_thin H hw (H.thin I B g hw' sep _ (H.finite_meet I B _ c hw.le)
  (fun i hi=> iInf₂_le i hi))
lemma rank_joint (c) (hw:0≤w) (sep:Apart I B g):
  codim (H.meet I B (fun i=> .single F (g i)) c w) =
   cap F c*min w (∑ i∈I,(B i).μ/F.degree):=by
 let m := ∑ i∈I,(B i).μ/F.degree
 apply le_antisymm
 · rw [mul_min_of_nonneg _ _ (cap_nonneg F c)]
   refine le_min ((codim_le_len _).trans_eq (H.len_wire _ hw))
    ((H.codim_meet_le I B _ c hw).trans_eq ?_)
   rw [Finset.mul_sum]
   exact Finset.sum_congr rfl fun i _=> by
    rw [Shade.units_single,cap,mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr F.degree_pos.ne')]
 · refine le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Iio (min w m))
    (tendsto_const_nhds.mul tendsto_id)) ?_
   filter_upwards [self_mem_nhdsWithin] with u hu
   rcases le_or_gt u 0 with h|h
   · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (cap_nonneg F c) h) (codim_nonneg _)
   · obtain ⟨hu,hu'⟩ := lt_min_iff.mp (show u < min w m from hu)
     have e:=H.codim_meet_mono I B (fun i=> .single F (g i)) c h.le hu.le
     rw [H.joint_small I B g c h hu' sep,codim_bot,H.len_wire _ h.le] at e
     exact e
lemma size_joint (c) (hw:0≤w) (sep:Apart I B g):
  size (H.meet I B (fun i=> .single F (g i)) c w) =
   cap F c*(w-(∑ i∈I,(B i).μ/F.degree))⁺ := by
 have e:=H.rank_joint I B g c hw sep
 rw [codim,H.len_wire _ hw] at e
 have aux (x:ℝ):(w-x)⁺ = w-min w x:=by
  rcases le_total w x with h|h
  · rw [min_eq_left h,sub_self,posPart_eq_zero.mpr (sub_nonpos.mpr h)]
  · rw [min_eq_right h,posPart_eq_self.mpr (sub_nonneg.mpr h)]
 rw [aux,mul_sub,←e,sub_sub_cancel]
lemma colors (c) (hw:0≤w) (B) (s:Shade F):
  H.ker c w B s = ⨅ g∈s.colors,H.ker c w B (.single F g) ∧
  (B.μ≤w → codim (H.ker c w B s)=s.units c*B.μ):=by
 have e:=H.rank_joint s.colors (fun _=> B) id c hw (fun _ _ _ _ h he=> (h he).elim)
 let X:=H.meet s.colors (fun _=> B) (fun g=> .single F g) c w
 let m:=B.μ/s.deg
 have he:codim X=cap F c*min w m:=by
  refine e.trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,←s.card_colors,Nat.cast_mul]
  have hd:=s.cast_deg_pos
  have hc:(0:ℝ)<s.colors.card:=Nat.cast_pos.mpr (Finset.card_pos.mpr s.colors_nonempty)
  have eq:s.colors.card*(B.μ/((s.deg:ℝ)*s.colors.card))=m:=by
   unfold m
   field_simp
  rw [eq]
 have mul:cap F c*m=s.units c*B.μ:=by unfold m Shade.units; ring
 have hle:H.ker c w B s≤X:=le_iInf₂ fun g hg=> H.ker_single c hw B s hg
 have heq:H.ker c w B s=X:=by
  refine eq_of_codim hle ?_
  rw [he,mul_min_of_nonneg _ _ (cap_nonneg F c),mul]
  exact le_min ((codim_le_len _).trans_eq (H.len_wire _ hw)) (H.codim_le c hw B s)
 have hm:m≤B.μ:=div_le_self B.μ_pos.le (by exact_mod_cast s.deg_pos)
 exact ⟨heq,fun h=> by rw [heq,he,min_eq_right (hm.trans h),mul]⟩
end CurveBSD.BSD.H.Slot.Harbor
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Slot.Harbor
open CurveBSD
open P2 P2.Count P2.Primary Model
open H2 SharedCat CategoryTheory CategoryTheory Limits Real
variable {σ:Scale} {F:Level} {A:Plan σ F} {τ:Tariff} (H:Harbor A τ)
 {u w:ℝ}
lemma codim_wirePin (c:Coords σ) {b} (hb:Pin F b) (hw:b.width≤w):
  codim (wirePin F c w b)=cap F c*b.width:=by
 rw [codim,size_wirePin c w hb,Primary.len_wire,posPart_of_nonneg (hb.width.trans hw),
  posPart_of_nonneg (sub_nonneg.mpr hw)]
 ring
include H in
lemma codim_gen {X:CountCat σ} (Y:Subobject X):codim (Y.fmap A.gen.inc)=codim Y:=by
 rw [codim,H.lenPres,H.lenPres.size_fmap,codim]
private lemma sector_arch (a:Sector) (z:AbsPlace) (hz:z.IsArch):
  a.pole (.inl z)=0:=by
 cases a with
 | whole => simp [Sector.pole,Pole.atBase_inl,(show z.base=_ from hz)]
 | single E v =>
   obtain ⟨v,hv⟩:=hz.res E
   simp [Sector.pole,hv]
variable {s:ℝ}
private lemma pull_wirePin {a:Sector} (c) (hw:u≤w) (hp:Pin F (s•a.pole)):
  (wirePin (σ:=σ) F c w (s•a.pole)).pull (widen F c u w)=wirePin F c u (s•a.pole):=by
 classical
 have e:u•Pole.H⊓(w•Pole.H-s•a.pole)=u•Pole.H-s•a.pole:=by
  apply Pole.ext; rintro (z|z)
  · by_cases hz:z.IsArch
    · simp [Pole.H_inl,hz,sector_arch a z hz,hw]
    · simpa [Pole.H_inl,hz] using hp.nn (.inl z)
  · simp [a.isPin_pole z,Pole.H]
 have le:=smul_le_smul_of_nonneg_right hw Pole.H_nonneg
 rw [widen,feed,roomMap_one (valH _) (valH _) le]
 exact (pull_roomCut (valH _) (valH _) ((valH _).sub hp.val) le
  (sub_le_self _ hp.nn)).trans (congrArg _ e)
lemma joint_digit {a:Route} (ok:a.tint.Good F) {x t:ℝ} (ht:0<t) (lt:t<s)
  (f:Flotilla F a x t) (c) (hw:s*a.target.pole.width≤w)
  {v:FPlace F} (hv:InPart v a.sec) {D} (hD:0≤D) (dur:D≤exp x*(s-t)):
  let Y := ⨅ i,H.eval v D c w (f.box i) f.s
  (wirePin F c w (s•a.target.pole)).fmap (A.loc v D).inc≤Y ∧
  codim Y=D * ∑ i,f.s.units c*(f.box i).μ:=by
 let u:=max w t
 have hs:=(ht.trans lt).le
 have hu:w≤u:=le_max_left ..
 have e:v.p=a.prime:=hv.prime
 have act i:(f.box i).Active v.p u:=by
  rw [FreqBox.Active,e,f.depth]; exact le_max_right ..
 let P z:=(wirePin F c z (s•a.target.pole)).fmap (A.loc v D).inc
 let Y z := ⨅ i,H.eval v D c z (f.box i) f.s
 have le:P u≤Y u:=by
  refine le_iInf fun i => H.digit_pin hD a ok (fun σ => (f.group σ).mp) hv
   c _ (act i) hs ?_
  rw [FreqBox.digitDur,f.depth]
  exact dur.trans (mul_le_mul_of_nonneg_right
   (exp_le_exp.mpr (f.band i ⟨le_rfl,(f.box i).xy⟩).1) (sub_nonneg.mpr lt.le))
 rw [← Pole.width_smul] at hw
 have hp:=Pane.target_pin a ok hs
 have hn:=hp.width.trans hw
 let g:=(A.loc v D).inc.map (widen F c w u)
 have py:(Y u).pull g=Y w:=
  (Subobject.pull_iInf ..).trans (iInf_congr fun _ => H.through_widen v hD c hn hu _ _)
 have pp:(P u).pull g=P w:=by
  unfold P g
  rw [← Subobject.fmap_pull,pull_wirePin c hu hp]
 change P w≤Y w∧codim (Y w)=_
 rw [← pp,← py]
 refine ⟨Subobject.pull_mono g le,(full_enlarge g le ?_).trans ?_⟩
 · rw [pp]
   unfold P
   simp only [← A.red_fmap v hD,A.codim_red v hD,H.codim_gen]
   rw [codim_wirePin c hp hw,codim_wirePin c hp (hw.trans hu)]
 · have sep:Independent v.p Finset.univ f.box (fun _ => f.s):=by
    rw [e]
    exact ⟨⟨x,fun i _ => f.band i⟩,fun _ _ _ _ h => Or.inl (f.apart h)⟩
   simpa using H.joint v hD c (hn.trans hu) _ _ _ sep (fun i _ => act i)
end CurveBSD.BSD.H.Slot.Harbor
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Slot
open CurveBSD
open P2 P2.Count P2.Primary Model
open H2 SharedCat CategoryTheory CategoryTheory Limits Filter Real
open scoped Classical ENNReal
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff} (H:Harbor A t)
 {c d:Coords σ} {u w:ℝ}
namespace Harbor
namespace PinTest
variable (B:FreqBox)
def s (p:Nat.Primes):=B.h*logPeriod p+1
lemma sn (p) : 0 ≤ s B p := add_nonneg (mul_nonneg B.pos.le (logPeriod_pos _).le) zero_le_one

def pole (p):=s B p•Pole.atBase (.finite (ratPlace p))
lemma pin (p):Pin F (pole B p):=
 Pane.target_pin (.whole p) trivial (sn B p)
lemma width (p):(pole B p).width=s B p:=by simp [pole]
lemma meet (c:Coords σ) (I:Finset Nat.Primes):
  Pin F (∑ p∈I,pole B p) ∧
  (⨅ p∈I,wirePin F c w (pole B p))=wirePin F c w (∑ p∈I,pole B p):=by
 induction I using Finset.induction with
 | empty=> simp [wirePin_zero,Pin.zero]
 | insert p I hp ih =>
   have h:=pin (F:=F) B p
   rw [Finset.sum_insert hp]
   refine ⟨h.add ih.1, ?_⟩
   rw [Finset.iInf_insert,ih.2, ←wirePin_sup _ h ih.1]
   congr 1
   refine Pole.ext fun x=> ?_
   rw [Pole.sup_apply,Pole.add_apply]
   rcases x with z|z
   · by_cases hz:z.base = .finite (ratPlace p)
     · have hz':(∑ q∈I,pole B q) (.inl z)=0:=by
        rw [Pole.sum_apply]
        refine Finset.sum_eq_zero fun q hq=> ?_
        rw [pole,Pole.smul_apply,Pole.atBase_inl,hz,ite_eq_right,mul_zero]
        intro e
        have ep:p=q:=congrArg FPlace.p (Place.finite.inj e)
        exact hp (ep ▸ hq)
       rw [hz',add_zero]
       exact max_eq_left (h.nn _)
     · have h0:pole B p (.inl z)=0:=by simp [pole,Pole.atBase_inl,hz]
       rw [h0,zero_add]
       exact max_eq_right (ih.1.nn _)
   · simp [pole,Pole.sum_apply]
lemma joint (c:Coords σ) (I:Finset Nat.Primes) (hw : ∑ p∈I,s B p≤w):
  codim (⨅ p∈I,wirePin F c w (pole B p)) = ∑ p∈I,codim (wirePin F c w (pole B p)):=by
 obtain ⟨hp,e⟩:=meet (F:=F) (w:=w) B c I
 have hw':(∑ p∈I,pole B p).width≤w:=by simpa [width] using hw
 rw [e,codim_wirePin _ hp hw',Pole.width_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun p hp=> (codim_wirePin c (pin B p) ?_).symm
 rw [width]; exact (Finset.single_le_sum (fun q _=> sn B q) hp).trans hw
lemma one (p) (ha:B.Active p w) (Y:Subobject (wire F c w)) (g:F.G):
  codim (Y.fmap A.gen.inc⊔H.ker c w B (.single F g)) ≤
   codim (Y⊔wirePin F c w (pole B p)):=by
 obtain ⟨v,rfl⟩:=prime_surj F p
 let D:=B.digitDur v.p (s B v.p)
 have hD:0<D:=by simp [D,FreqBox.digitDur,s]; positivity
 rw [←codim_gen H, ←mul_le_mul_iff_right₀ hD,
  ←A.codim_red v hD.le, ←A.codim_red v hD.le,A.red_fmap v hD.le,Subobject.fmap_sup]
 refine codim_anti (sup_le ?_ ?_)
 · rw [←A.red_fmap v hD.le]
   exact A.red_mono v hD.le le_sup_left
 · refine (H.digit_pin hD.le (.whole v.p) trivial (lands_tint (.whole v.p) trivial) rfl c B ha
    (sn B v.p) le_rfl).trans ?_
   refine (H.all_single hD.le c (active_width_nonneg ha) B g).trans ?_
   rw [←H.red_eq v hD.le c B ha]
   exact A.red_mono v hD.le le_sup_right
lemma many (I:Finset Nat.Primes) (hw : ∑ p∈I,s B p≤w)
  (Y:Subobject (wire F c w)) (g:F.G):
  I.card*codim (Y.fmap A.gen.inc⊔H.ker c w B (.single F g))≤codim Y:=by
 let Z (p):=Y⊔wirePin F c w (pole B p)
 calc
  _ ≤ ∑ p∈I,codim (Z p):=by
   rw [←nsmul_eq_mul, ←Finset.sum_const]
   exact Finset.sum_le_sum fun p hp=> one H B p
    ((le_add_of_nonneg_right zero_le_one).trans
     ((Finset.single_le_sum (fun q _=> sn B q) hp).trans hw)) Y g
  _=codim (⨅ p∈I,Z p):=
   (codim_biInf_enlarge (joint B c I hw) (fun _ _=> le_sup_right)).symm
  _≤_:=codim_anti (le_iInf₂ fun _ _=> le_sup_left)
def gap (M:Mat c c) (u w:ℝ) (g):=
 codim (H.ker c u B (.single F g)) -
  codim (A.gen.pull (feed F u w M) (H.ker c w B (.single F g)))
variable {M:Mat c c}
lemma gap_mono (hu:0≤u) (hw:u≤w) (hM:Allowed σ F (w-u) M)
  {u' w':ℝ} (hu':u≤u') (e:w'-u'=w-u) (g):
  gap H B M u w g≤gap H B M u' w' g:=by
 have hM':=hM.mono e.ge
 have hw':w≤w':=by linarith only [hu',e]
 have hw'':u'≤w':=by linarith only [hw,e]
 rw [gap,←H.pull_widen c hu hu', ←H.pull_widen c (hu.trans hw) hw',
  ←pb_comp,feed_widen hM hw', ←widen_feed hu' hM',pb_comp]
 exact pull_delta _ (H.le_pull_feed (hu.trans hu') hw'' hM' B _)
lemma gap_eq (ha:B.Active two u) (hw:u≤w) (g):
  gap H B M u w g=codim ((imageSubobject (feed F u w M)).fmap A.gen.inc ⊔
   H.ker c w B (.single F g)):=by
 rw [gap,H.codim_active c B ha, ←H.codim_active c B (ha.trans hw),
  Subobject.fmap_image, ←Subobject.push_top,sub_eq_iff_eq_add,add_comm]
 exact (codim_pull_add ..).symm
lemma gap_bound (hu:0≤u) (hw:u≤w) (hM:Allowed σ F (w-u) M) (hi:Inj σ M)
  (g) (I:Finset Nat.Primes):
  I.card*gap H B M u w g≤cap F c*(w-u):=by
 obtain ⟨u',hm,_,ha⟩:=wide_exists (max u (∑ p∈I,s B p)) B two
 obtain ⟨hu',hw'⟩:=max_le_iff.mp hm.le
 let w':=w-u+u'
 have e:w'-u'=w-u:=add_sub_cancel_right ..
 have hw'':u'≤w':=le_add_of_nonneg_left (sub_nonneg.mpr hw)
 have:=mono_feed (hM.mono e.ge) hi
 refine (mul_le_mul_of_nonneg_left (gap_mono H B hu hw hM hu' e g) (by positivity)).trans ?_
 rw [gap_eq H B ha hw'']
 refine (many H B I (hw'.trans hw'') _ g).trans_eq ?_
 rw [codim,size_imageSubobject,rk_of_mono,Primary.len_wire,Primary.len_wire,
  posPart_of_nonneg ((hu.trans hu').trans hw''),posPart_of_nonneg (hu.trans hu'),
  ←mul_sub,e]
lemma square (hu:0≤u) (hw:u≤w) (hM:Allowed σ F (w-u) M) (hi:Inj σ M) (g):
  A.gen.pull (feed F u w M) (H.ker c w B (.single F g))=H.ker c u B (.single F g):=by
 symm
 apply eq_of_codim (H.le_pull_feed hu hw hM B _)
 rw [←sub_nonpos]
 by_contra! h
 obtain ⟨n,hn⟩:=exists_nat_gt (cap F c*(w-u)/gap H B M u w g)
 obtain ⟨I,rfl⟩:=Infinite.exists_subset_card_eq Nat.Primes n
 exact not_lt_of_ge (gap_bound H B hu hw hM hi g I) ((div_lt_iff₀ h).mp hn)
private lemma surj_transpose {I J:Type} [Fintype I] [Fintype J] {X:Matrix J I Qbar}
  (h:Function.Injective X.mulVec):
  Function.Surjective X.transpose.mulVec:=by
 change Function.Surjective ⇑X.transpose.mulVecLin
 rw [←LinearMap.range_eq_top,Submodule.eq_top_iff_finrank_eq]
 change X.transpose.rank=_
 rw [Matrix.rank_transpose]
 exact LinearMap.finrank_range_of_inj (f:=X.mulVecLin) h
private lemma pivot_left {I J:Type} [Fintype I] [Fintype J] (X:Matrix J I Qbar)
  (h:Function.Injective X.mulVec):
  ∃ D:Matrix I J Qbar,(∀ i j,D i j=0∨D i j=1)∧Function.Injective (D*X).mulVec:=by
 obtain ⟨P,hP,hi⟩:=pivot _ (surj_transpose h)
 have he:=surj_transpose hi
 rw [Matrix.transpose_mul,Matrix.transpose_transpose] at he
 exact ⟨P.transpose,fun i j=> hP j i,
  (LinearMap.injective_iff_surjective (f:=(P.transpose*X).mulVecLin)).mpr he⟩
end PinTest
lemma pull_box (hu:0≤u) (hw:u≤w)
  {M:Mat c d} (hM:Allowed σ F (w-u) M) (hi:Inj σ M) (B g):
  A.gen.pull (feed F u w M) (H.ker d w B (.single F g))=H.ker c u B (.single F g):=by
 choose! P he using fun n=> PinTest.pivot_left (M n)
 have hP:Allowed σ F (w-w) P:=by
  rw [sub_self]
  exact .bit (hi.mono fun n hn=> (he n hn).1)
 have h:=PinTest.square H B hu hw (hP.comp hM) (hi.mono fun n hn=> (he n hn).2) g
 refine le_antisymm ?_ (H.le_pull_feed hu hw hM B _)
 rw [←h, ←feed_comp hM hP,pb_comp]
 exact Subobject.pull_mono _ (H.le_pull_feed (hu.trans hw) le_rfl hP B _)
def ship:Ship A where
 lenPres:=H.lenPres
 ker:=H.ker
abbrev world:=H.ship.world
instance good:H.world.Good where
 anti_box c _ hu _ _ h g:=H.anti_ker c hu h (.single F g)
 size_joint c _ hu _ s B g:=H.size_joint s B g c hu
 le_pull_box hu hw _ hM B g:=H.le_pull_feed hu hw hM B (.single F g)
 pull_box hu hw _ hM hi:=H.pull_box hu hw hM hi
lemma cut_eq (c) (hw:0≤w) (B) (a:Tint) (ha:a.Good F):
  H.world.cut c w (B.pole a)=H.ker c w B (.ofTint a ha):=by
 rw [H.world.cut_dye c hw B ha,(H.colors c hw B _).1,Shade.colors_ofTint]
 rfl
lemma span_pair {ι:Type} [Fintype ι] (v) {D} (hD:0≤D) (c) (hw:0≤w)
  (B:Option ι → FreqBox) (s:Option ι → Shade F)
  (sep:Independent v.p Finset.univ B s) (act : ∀ i,(B i).Active v.p w):
  let X i:=H.ker c w (B i) (s i)
  A.red v D (X none)⊔A.red v D (⨅ i,X (some i))=⊤:=by
 intro X
 have he:codim (⨅ i,A.red v D (X i)) = ∑ i,codim (A.red v D (X i)):=by
  simp_rw [X,fun i=> H.red_eq v hD c _ (act i)]
  exact H.joint_univ v hD c hw B s sep act
 rw [iInf_option,Fintype.sum_option] at he
 rw [←codim_eq_zero]
 refine le_antisymm ?_ (codim_nonneg _)
 rw [←add_le_add_iff_left,codim_mod,add_zero]
 refine le_trans ?_ (codim_anti (inf_le_inf_left _
  (le_iInf fun i=> A.red_mono v hD (iInf_le _ i))))
 rw [he,add_le_add_iff_left]
 simp only [A.codim_red v hD, ←Finset.mul_sum]
 exact mul_le_mul_of_nonneg_left (codim_iInf_le _) hD
lemma span (c) (hw:0≤w) {B} {ι:Type} {s:Finset ι} {a C f}
  (v) {D} (hD:0≤D) (test:PeriodTest v.p B s a C f)
  (act:B.Active v.p w) (ok:a.Good F):
  A.red v D (H.world.cut c w (B.pole a)) ⊔
   A.red v D (⨅ i:s,H.world.cut c w ((C i).pole (f i)))=⊤:=by
 cases test with
 | period x C b cb eq disj pair =>
   simp_rw [fun B=> H.cut_eq c hw B _ ok]
   let L (i:Option s):=i.elim B (fun j=> C j)
   refine H.span_pair v hD c hw L (fun _=> .ofTint _ ok) ⟨⟨x,?_⟩,?_⟩ ?_
   · rintro (_|i) _
     · exact b
     · exact cb i i.property
   · intro i _ j _ hij
     left
     cases i <;> cases j
     · exact (hij rfl).elim
     · exact disj _ (Subtype.property _)
     · exact (disj _ (Subtype.property _)).symm
     · exact pair (Subtype.property _) (Subtype.property _)
        (fun e=> hij (congrArg some (Subtype.ext e)))
   · rintro (_|i)
     · exact act
     · change (C i).h*_≤_
       rw [eq i i.property]
       exact act
 | colors E unram g gs hne inj =>
   simp_rw [fun g=> H.cut_eq c hw B (.single E g) ok]
   let k (i:Option s):=i.elim g (fun j=> gs j)
   refine H.span_pair v hD c hw (fun _=> B) (fun i=> .ofTint (.single E (k i)) ok)
    ⟨⟨_,fun _ _=> band_within ..⟩,?_⟩ (fun _=> act)
   intro i hi j hj hij
   refine Or.inr ⟨E,ok,unram,k i,k j,?_,rfl,rfl⟩
   cases i <;> cases j
   · exact (hij rfl).elim
   · exact hne _ (Subtype.property _)
   · exact (hne _ (Subtype.property _)).symm
   · rename_i i j
     exact fun e=> hij (congrArg some (Subtype.ext (inj i.property j.property e)))
lemma codim_ker (c) (B:FreqBox) (ha:B.μ≤w) (s):
  codim (H.ker c w B s)=s.units c*B.μ:=
 (H.colors c (B.μ_pos.le.trans ha) B s).2 ha
lemma period (c) (hc:cap F c=1) (hw:0≤w):
  Period t.r (Set.Iic F) w (H.world.loc c w) (H.world.cut c w) true where
 cost B a ha ok:=by
  let s:=Shade.ofTint a ok
  have hg:=Tariff.gens_spec s.K
  have he:=t.price_ofTint c w B a ok
  dsimp only at he
  rw [hc,one_mul] at he
  rw [H.cut_eq c hw B a ok, ←he]
  exact ⟨price_nonneg hg hw,
   (ENNReal.le_ofReal_iff_toReal_le (H.finite c hw B s) (price_nonneg hg hw)).mpr
    (H.cost_le c hw B s (H.codim_ker c B ha s) hg)⟩
 span test hs act ok:=by
  intro v hv D hD
  cases (show v.p=_ from hv)
  rw [Finset.inf'_eq_inf,Finset.inf_eq_iInf]
  have e:=H.span c hw v hD test act ok
  rw [iInf_subtype] at e
  exact top_le_iff.mpr e |>.trans' le_top
 cross a i B C unram ok band lt act:=by
  intro v hv D hD hd
  have he:v.p=a.prime:=hv.prime
  have actB:B.Active v.p w:=by
   rw [he]
   exact (mul_le_mul_of_nonneg_right lt.le (logPeriod_pos _).le).trans act
  rw [H.cut_eq c hw C _ (a.turn_allowed ok i),H.cut_eq c hw B _ ok,
   H.red_eq v hD c B actB]
  exact (H.red_le v hD c hw C _).trans (H.cross v hD a ok hv unram c hw i B C band lt hd)
 digit a x t s ok ht lt h:=by
  intro v hv D hD hd
  obtain ⟨f⟩:=Flotilla.exists_partition x ok ht
  obtain ⟨le,full⟩:=H.joint_digit ok ht lt f c h hv hD hd
  rw [H.world.cut_pin c w (a.target.isPin_pole.smul _)]
  rw [←A.red_fmap v hD] at le
  refine le.trans_eq (eq_of_codim ?_ ?_).symm
  · refine le_iInf fun i=> le_trans (A.red_mono v hD ?_) (H.red_le v hD c hw _ _)
    rw [(H.colors c hw _ _).1]
    refine le_iInf₂ fun g hg=> ?_
    rw [H.world.cut_anchor c w ((a.pool_isAnchor x).smul t)]
    exact iInf_le_of_le (f.box i) <| iInf_le_of_le g <| iInf_le _ (f.tile_le i hg)
  · rw [full,A.codim_red v hD]
    apply mul_le_mul_of_nonneg_left _ hD
    refine le_trans ?_ (f.units c)
    have hn:=smul_nonneg ht.le (a.pool_nonneg x)
    change len (H.world.tape c w)-size (H.world.cut c w _)≤_
    rw [H.world.len_tape,H.world.size_cut c w hn ((a.pool_atLevel x ok).smul t),
     hc,one_mul,one_mul,one_mul,posPart_of_nonneg hw,sub_le_comm]
    exact le_posPart _
end Harbor
include H in
lemma FleetImpl.fleet:Nonempty (Fleet A t):=⟨{
 toPane:=H.toPane
 toShip:=H.ship
 good:=H.good
 ker_eq:=fun c _ hu B s=> (H.colors c hu B s).1
 finite:=fun c _=> H.finite c
 cost:=fun c _ B ha s =>
  H.cost_le c (B.μ_pos.le.trans ha) B s (H.codim_ker c B ha s)
 red_le:=fun v _ hD c _=> H.red_le v hD c
 red_eq:=fun v _ hD c _=> H.red_eq v hD c
 codim_ker:=fun c _=> H.codim_ker c
 deficit:=fun c _ B ha s _ hh T D hD =>
  le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
   (H.sharp c (B.μ_pos.le.trans ha) B s (H.codim_ker c B ha s) hh T D hD)
 period:=fun c hc _=> H.period c hc
}⟩
end CurveBSD.BSD.H.Slot
end
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
variable {σ:Scale} {F:Level} {A:Plan σ F} {L:Lens A} {t:Tariff}
lemma Ready.harbor (h:Ready L t (prism σ)):Nonempty (Harbor A t):=by
 exact PaneImpl.harbor h
lemma Harbor.fleet (H:Harbor A t):Nonempty (Fleet A t):=by
 exact FleetImpl.fleet H
lemma Ready.fleet (h:Ready L t (prism σ)):Nonempty (Fleet A t):=
 h.harbor.elim Harbor.fleet
end CurveBSD.BSD.H.Slot
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Opposite Functor.Monoidal
open Filter Filter Topology
namespace BSD.H2.Binary
open SharedCat H.Bundles P2 P2.H
open scoped Score
variable {P:Places} {G:Rig}
variable (S:HSystem P G) {X Y:G}
variable {A:Arith.{0}} (r:Horizontal S.toSystem S.h A)
def Sound (x:S.gen.pt X) (f:Score (Cut (r.F.obj (op X)))):Prop:=
 S.h x=0 ∧ ∀ t,r.Matches (threshold t x).val (OrderDual.ofDual (f.op.level t))
variable {x:S.gen.pt X}
lemma zero_threshold_cost (hx:S.h x=0) (t:ℝ):
  S.h (threshold t x).val=0:=by
 have hz:prox (S.h (A:=X))=0:=by simpa using (S.isAR X).prox_geom ∅ hx
 have hc:IsExpense.Contact S.h x:=by simp [IsExpense.Contact,hz,hx]
 simpa [IsExpense.Contact,hz] using (S.isAR X).isExpense.contact_threshold hc t
private lemma mirror_dist {a b:Inds (S.gen.pt X)} {U V}
  (ha:r.Matches a.val U) (hb:r.Matches b.val V):
  dist U V=wt X*dist a b:=by
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq,(ha.inf hb).size_cut,
  (ha.sup hb).size_cut,Inds.size_eq_vol,Inds.size_eq_vol,Inds.val_sup,Inds.val_inf]
 ring
lemma exists_sound (hx:S.h x=0) : ∃ f,Sound S r x f:=by
 choose u hu using fun t=> r.exists_matches (threshold t x).2
  ((zero_threshold_cost S hx t).trans_ne WithTop.coe_ne_top)
 have pass {a:Inds (S.gen.pt X)} {U} (ha:r.Matches a.val U)
   {l:Filter ℝ} (h:Tendsto (score x).level l (𝓝 a)):
   Tendsto (fun t=> OrderDual.toDual (u t)) l (𝓝 (OrderDual.toDual U)):=by
  rw [tendsto_iff_dist_tendsto_zero] at *
  simp only [level_score] at h
  change Tendsto (fun t=> dist (u t) U) l (𝓝 0)
  simp_rw [fun t=> mirror_dist S r (hu t) ha]
  simpa using h.const_mul (wt X)
 let g:=Score.ofValid (fun t=> OrderDual.toDual (u t)) (Score.valid_of_limits
  (fun _ _ h=> ((hu _).le_iff (hu _)).mpr ((score x).antitone h))
  (fun t=> pass (hu t) ((score x).tendsto_level_left t))
  (pass (r.matches_one X) (score x).tendsto_level_atBot)
  (pass (r.matches_zero X) (score x).tendsto_level_atTop))
 let f:Score (Cut (r.F.obj (op X))):=g.op
 have ef:f.op=g:=g.op_op
 exact ⟨f,hx,fun t=> by rw [ef]; exact hu t⟩
namespace Sound
variable {S r}
variable {f g:Score (Cut (r.F.obj (op X)))}
private lemma op_inj (h:f.op=g.op):f=g:=by
 rw [←f.op_op, ←g.op_op,h]
lemma uniq (hf:Sound S r x f) (hg:Sound S r x g):f=g:=
 op_inj (Score.ext (fun t=> (hf.2 t).uniq (hg.2 t)))
lemma match_strict (hf:Sound S r x f) (t:ℝ):
  r.Matches (threshold t x).val (f.strict (-t)):=hf.2 t
lemma hyaline (hf:Sound S r x f):f.Hyaline:=by
 intro t
 rw [Score.level_eq_iInf_strict]
 apply clear_iInf
 intro u
 apply clear_iInf
 intro _
 simpa using (hf.match_strict (-u)).clear (zero_threshold_cost S hf.1 (-u)).le
open ProbabilityTheory MeasureTheory
lemma gaussian (hf:Sound S r x f) (hX:wt X=1)
  {v:NNReal} (h:disp 0 x=gaussianReal 0 v):
  f.law=gaussianReal 0 v:=by
 have lop:f.op.law=(score x).law:=by
  apply Measure.ext_of_Ici
  intro t
  rw [←ofReal_measureReal (μ:=f.op.law), ←ofReal_measureReal (μ:=(score x).law),
   Score.law_Ici,Score.law_Ici,level_score,Inds.size_eq_vol,Score.level_op,
   size_toDual,size_top,(hf.match_strict t).size_cut]
  have:len (A.η.obj (r.F.obj (op X)))=wt X:=r.mass_obj _
  rw [this,hX,one_mul,sub_sub_cancel]
 rw [Score.law_op,law_score,h] at lop
 apply_fun (Measure.map (fun x=> -x)) at lop
 rw [Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_neg] at lop
 simpa [Function.comp_def] using lop
lemma act (hf:Sound S r x f) (e:X ≅ Y):
  Sound S r ((Device.act _ e x)) ((BSD.P2.Score.slideIso (r.F.mapIso e.op.symm) f)):=by
 refine ⟨by rw [S.h_act,hf.1],fun t=> ?_⟩
 rw [Raw.threshold_act,Score.level_op,Score.strict_slideIso]
 exact (hf.2 t).act e
lemma left (hf:Sound S r x f) (Y:G):
  Sound S r ((Device.ten _ x (0:S.gen.pt Y)))
   ((BSD.P2.Score.slideIso (μIso r.F (op X) (op Y)) (f.leftCy (r.F.obj (op Y))))):=by
 refine ⟨by simp [hf.1],fun t=> ?_⟩
 rw [Raw.threshold_ten_zero,Score.level_op,Score.strict_slideIso,Score.strict_leftCy]
 exact (hf.2 t).left Y
lemma right (hf:Sound S r x f) (Y:G):
  Sound S r ((Device.ten _ (0:S.gen.pt Y) x))
   ((BSD.P2.Score.slideIso (μIso r.F (op Y) (op X)) (f.rightCy (r.F.obj (op Y))))):=by
 refine ⟨by simp [hf.1],fun t=> ?_⟩
 rw [Raw.threshold_zero_ten,Score.level_op,Score.strict_slideIso,Score.strict_rightCy]
 exact (hf.2 t).right Y
lemma plus {y:S.gen.pt X} (hf:Sound S r x f) (hg:Sound S r y g):
  Sound S r (CAT.plus x y) (f+g):=by
 have h:S.h (CAT.plus x y)=0:=
  le_antisymm (by simpa [hf.1,hg.1] using S.h_plus x y) (S.h_nonneg _)
 obtain ⟨k,hk⟩:=exists_sound S r h
 suffices f+g=k from this.symm ▸ hk
 apply op_inj
 rw [Score.op_add,Score.add_eq_iff']
 intro a b
 obtain ⟨h₁,h₂⟩:=Score.add_eq_iff'.mp (score_plus x y).symm a b
 exact ⟨((hk.2 _).le_iff ((hf.2 _).inf (hg.2 _))).mpr h₁,
  (((hf.2 _).sup (hg.2 _)).le_iff (hk.2 _)).mpr h₂⟩
lemma ten {y:S.gen.pt Y} {g:Score (Cut (r.F.obj (op Y)))}
  (hf:Sound S r x f) (hg:Sound S r y g):
  Sound S r ((Device.ten _ x y)) ((BSD.P2.Score.slideIso (μIso r.F (op X) (op Y)) (((BSD.P2.Score.boxtimes f g))))):=by
 rw [Score.boxtimes,Score.slideIso_add]
 simpa [←Raw.ten_plus] using
  (hf.left Y).plus (hg.right X)
lemma zero:Sound S r (0:S.gen.pt X) 0:=by
 refine ⟨S.h_zero _,fun t=> ?_⟩
 rw [threshold_zero,Score.op_zero,Score.level_zero]
 split
 · exact r.matches_one _
 · exact r.matches_zero _
end Sound
end BSD.H2.Binary
namespace BSD.H2.Binary
open Obs P2 P2.H H.Bundles SharedCat Functor.LaxMonoidal
open scoped Score
variable {A:Arith.{0}}
abbrev asIso {α β:Type} [FinAlphabet α] [FinAlphabet β] (e:α ≃ β):
  Alphabet.of α ≅ Alphabet.of β:=
 Alphabet.iso e
def toRack (F:Alphabet ⥤ A.C) [F.Braided]
  (h : ∀ a,P2.H.mass (F.obj a)=1)
  (n : ∀ a,Neutral (F.obj a)):BitRack A where
 obj α _:=F.obj (.of α)
 move e:=F.mapIso (Alphabet.iso e)
 pair α β _ _:=μIso F (.of α) (.of β)
 unit:=εIso F
 mass_obj _ _:=h _
 neutral _ _:=n _
 move_refl _ _:=F.mapIso_refl _
 move_trans e d:=F.mapIso_trans (asIso e) (asIso d)
 pair_nat e d:=Iso.ext (μ_natural F (asIso e).hom (asIso d).hom).symm
 pair_assoc _ _ _ _ _ _:=Iso.ext (associativity ..)
 pair_comm _ _ _ _:=Iso.ext (Functor.Braided.braided ..)
 pair_left _ _:=Iso.ext (left_unitality ..).symm
 pair_right _ _:=Iso.ext (right_unitality ..).symm
variable {P:Places} {G:Rig} {σ:Count.Scale}
variable (S:Anchored P G σ) (r:Horizontal S.toSystem S.h A)
lemma wt_wire (a:Alphabet):wt ((Wire S).obj a)=1:=by
 change (cnt (S.F.obj (register σ a)):ℝ)=1
 simp
def rack:BitRack A:=
 toRack (turn ⋙ (Wire S).op ⋙ r.F)
  (fun a=> (r.mass_obj _).trans (wt_wire S a))
  (fun _=> r.neutral' _)
lemma rack_pair (α β:Type) [FinAlphabet α] [FinAlphabet β]:
  (rack S r).pair α β =
   μIso r.F _ _ ≪≫
    r.F.mapIso ((μIso (Wire S) (.of α) (.of β)).op.symm):=by
 apply Iso.ext
 have aux {X} {Y} (f:X ⟶ ((Wire S).op ⋙ r.F).obj Y):
   f ≫ ((Wire S).op ⋙ r.F).map (𝟙 Y)=f:=by
  rw [CategoryTheory.Functor.map_id,Category.comp_id]
 exact aux _
abbrev Reads {C:Alphabet} (x:Point S C)
  (f:Score (Cut ((rack S r).obj C))):=
 Sound S.toHSystem r x f
variable {S r} {C D:Alphabet}
lemma Reads.move {x:Point S C} {f} (h:Reads S r x f) (e:C ≃ D):
  Reads S r ((Device.act _ ((Wire S).mapIso (Alphabet.iso e)) x)) ((BSD.P2.Score.slideIso ((rack S r).move e) f)):=
 h.act ((Wire S).mapIso (Alphabet.iso e))
lemma Reads.pair {x:Point S C} {y:Point S D} {f g}
  (h:Reads S r x f) (j:Reads S r y g):
  Reads S r (C:=C ⊗ D) ((Device.act _ (μIso (Wire S) C D) (((Device.ten _ x y)))))
   ((BSD.P2.Score.slideIso ((rack S r).pair C D) (((BSD.P2.Score.boxtimes f g))))):=by
 rw [rack_pair]
 exact (Score.slideIso_trans ..).symm ▸ (h.ten j).act (μIso (Wire S) C D)
lemma build (Q:Bouquet S) (dyadic : ∀ X,HasDyadic (Q.set none X))
  (r:Horizontal S.toSystem S.h A):
  Nonempty (BitDeck A):=by
 choose read hr using fun (α:Alphabet) (o:Obs α) =>
  show ∃ f,Reads S r (sight S o) f from exists_sound _ _ (h_sight ..)
 choose minus hm using fun (α:Alphabet) =>
  show ∃ f,Reads S r (pole S (-1) α) f from exists_sound _ _ (h_pole ..)
 refine ⟨{
  toBitRack:=rack S r
  read:=fun {α} _ o=> read (.of α) o
  minus:=fun α _=> minus (.of α)
  read_hyaline:=fun {α} _ o=> (hr (.of α) o).hyaline
  minus_hyaline:=fun α _=> (hm (.of α)).hyaline
  read_law := ?_
  move_read := ?_
  pair_read := ?_
  minus_law := ?_
  move_minus := ?_
  pair_minus := ?_
  full_add_minus := ?_ }⟩
 · intro α _ o
   apply (hr (.of α) o).gaussian (wt_wire ..)
   rw [←norm_sight S (A := .of α) o]
   exact (dyadic _).gaussian (sight_mem S Q (A := .of α) o)
 · intro α β _ _ e o
   have h:=(hr (.of α) o).move (D := .of β) e
   rw [move_sight] at h
   exact h.uniq (hr _ _)
 · intro α β _ _ o p
   have h:=(hr (.of α) o).pair (hr (.of β) p)
   rw [pair_sight] at h
   exact h.uniq (hr _ _)
 · intro α _
   apply (hm (.of α)).gaussian (wt_wire ..)
   have hn:dist 0 (pole S (-1) (.of α))^2=Real.log (Nat.card α):=by
    rw [norm_pole,neg_sq,one_pow,one_mul]
   rw [←hn]
   exact (dyadic _).gaussian (pole_mem S Q (-1) (.of α))
 · intro α β _ _ e
   have h:=(hm (.of α)).move (D := .of β) e
   rw [move_pole] at h
   exact h.uniq (hm _)
 · intro α β _ _
   have h:=(hm (.of α)).pair (hm (.of β))
   rw [pair_pole] at h
   exact h.uniq (hm _)
 · intro α _
   have h:=(hr (.of α) full).plus (hm (.of α))
   rw [sight_full_plus] at h
   exact h.uniq Sound.zero
end BSD.H2.Binary
end CurveBSD
end
end
namespace CurveBSD.BSD.H2
open H.Bundles P2 P2.H
lemma Bouquet.nonempty_bitDeck {P:Places} {G:Rig} {σ:Count.Scale}
  {S:Anchored P G σ} (Q:Bouquet S)
  (h : ∀ X,HasDyadic (Q.set none X))
  {A:Arith.{0}} (r:Horizontal S.toSystem S.h A):
  Nonempty (BitDeck A):=by
 exact Binary.build Q h r
end CurveBSD.BSD.H2
