import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D009
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B032
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B042
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- Rank and polarity
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Dense.Polar
open NSA Growth Obj Runner
open NSA.Pin21 hiding ask im ad
open NSA.Pin25 NSA.ShelfModel
private lemma int26 {S T:NSA.Obj.{0}} (f:Arr (fixed ℕ) (Arr S (Arr T S))):
  IsInternal (fun x:ProdObj (fixed ℕ) S=>ipack (fun i:T=>ipair (ifst x-1) (f (ifst x-1) (isnd x) i))):=by
 obtain ⟨j,A,B,a,b⟩:=pair_rep_hy S T
 obtain ⟨r,F,h⟩:=(rep_arr (rep_std j ℕ) (rep_arr a (rep_arr b a))).exists_rep f
 have a:=a.reidx r
 have b:=b.reidx r
 have p:=rep_prod (rep_std r.stage ℕ) a
 obtain ⟨v,g⟩:=(rep_arr p (rep_arr b p)).exists_represented
  (fun i x t=>(x.1-1,F i (x.1-1) x.2 t))
 refine ⟨v,?_⟩
 funext x
 have e (i:T):ipair (ifst x-1) (f (ifst x-1) (isnd x) i)=v x i:=by
  obtain ⟨u,X,k⟩:=p.exists_rep x
  obtain ⟨m,I,l⟩:=(b.reidx u).exists_rep i
  have a:=(a.reidx u).reidx m
  have b:=(b.reidx u).reidx m
  have p:=rep_prod (rep_std m.stage ℕ) a
  have n:=rep_std m.stage ℕ
  have k:=k.reidx m
  have z:=ps (rep_ifst n a k) (po _)
  have y:=rep_isnd n a k
  have t:=rep_ieval n (rep_arr a (rep_arr b a)) ((h.reidx u).reidx m) z
  exact (rep_ipair n a z (rep_ieval b a (rep_ieval a (rep_arr b a) t y) l)).unique
   (rep_ieval b p (rep_ieval p (rep_arr b p) ((g.reidx u).reidx m) k) l)
 apply arr_ext;intro i
 exact (ipack_apply_of_internal ⟨v x,funext e⟩ i).trans (e i)
private lemma natpos26 (n:Hy ℕ):0≤(n:Hy ℝ):=by
 refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩;exact Nat.cast_nonneg _
private lemma nonempty26 {n:Hy ℕ} (p:0<n):Nonempty (HFin n):=by
 revert p;refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩ p;exact ⟨⟨0,p⟩⟩
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
def Fork {m:(fixed ℕ)} (hm:G.Mod m) (U:X.Sub) (f:Hom X X)
  (child:HFin m→(Hom X X)):Prop:=
 ∃a b z:Hom X X,z.image U≤U∧f=a+z.comp b∧
  ∀i,child i=a+num (hval i) (mod_val i hm)•b∧
   z.comp (child i)=(child i).comp z
def loss (U:X.Sub) (f:Hom X X):=(f.image U).leak U
lemma legal_loss:Legal (@loss G κ C):=
 legal_fun fun _ _ x=>plot_fun fun _ r _ a=>plot_fun fun _ t _ f=>
 let b:=(x.reindex r).reindex t
 let u:=a.reindex t
 ((Sub.legal_leak.map b).app ((((Hom.legal_image.map b).app b).app f).app u)).app u
lemma pick [Flat X] {m:(fixed ℕ)} {hm:G.Mod m} (mp:0< m)
  {U:X.Sub} {f:Hom X X} {child:HFin m→(Hom X X)}
  (h:Fork hm U f child) (lc:Legal child:=by assumption):
  ∃i,(G.res m-1)*loss U f≤ G.res m*loss U (child i):=by
 have:=Scale.small_hFin hm
 have:Nonempty (HFin m):=nonempty26 mp
 obtain ⟨a,b,z,hz,rfl,hc⟩:=h
 let t i:=Hom.scalar X (num (hval i) (mod_val i hm))
 have stable: ∀i W,(t i).image W≤W:=fun _ _=>
  Hom.image_le_iff.mpr fun _=>smul_mem _
 have inj: ∀i j,i≠j→(t i-t j).Injective:=by
  intro i j h
  unfold t;rw [←Hom.scalar_sub]
  apply Flat.inj;rw [sub_ne_zero]
  intro e
  have eq:hval i=hval j:=hnatCast_inj.mp (congrArg Subtype.val e)
  apply h
  revert eq;refine (ask (ad (ad (ad start m) i) j) _).use ?_;rintro ⟨⟨⟨_,m⟩,i⟩,j⟩ eq
  exact Fin.ext eq
 have q:=Pencil.eval U U a b t stable inj child (fun i=>(hc i).1) z 0 (by
  intro s _
  apply (Pencil.roughNoise U U child z z (fun i=>(hc i).2) s).trans
  rw [Sub.leak_eq_zero.mpr hz,add_zero,mul_zero])
 rw [hcard_hFin,sub_zero] at q
 have l:Legal (fun i=>loss U (child i)):=legal_fun fun _ _ b=>
  ((legal_loss.map (legal_all X).plot).app (legal_all U).plot).app (lc.map b)
 have:=Scale.Small.testable G (HFin m)
 obtain ⟨i,hi⟩:=l.exists_max
 refine ⟨i,q.trans ?_⟩
 simpa only [Scale.sum_const,loss,hcard_hFin] using Scale.sum_mono l (legal_fun fun _ _ _=>(legal_all _).plot) hi
private lemma faster {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y m M j j' :R} (hj' :0≤j') (hj:j'+1≤j) (hM:j<M) (hm:M< m)
  (hx:0<(M-j)*x) (h:(m-1)*x≤ m*y):
  (M-j)*x<(M-j')*y:=by
 have xp:0<x:=pos_of_mul_pos_right hx (by linarith)
 have s:(M-j)*m<(M-j')*(m-1):=by
  linarith only [hm,hj',mul_le_mul_of_nonneg_right hj (show 0≤ m by linarith)]
 rw [←mul_lt_mul_iff_right₀ (show 0< m by linarith)]
 linarith only [mul_lt_mul_of_pos_right s xp,
  mul_le_mul_of_nonneg_left h (show 0≤M-j' by linarith)]
def samples (k:(fixed ℕ)):=4*k+4
structure Ready (G:Scale) (k:(fixed ℕ)):Prop where
 mod:G.Mod k
 cost:Testable (Arr (HFin k) (HFin (samples k)))
lemma Ready.samples_mod {k} (r:Ready G k):G.Mod (samples k):=by
 have a:G.Mod 4:=B35.unif ⟨2,by norm_num⟩ G
 unfold samples
 rw [hnatCast_add,hnatCast_mul,hnatCast_ofNat]
 exact (a.mul r.mod).add a
set_option maxHeartbeats 800000 in
lemma stable [Flat X] {k} (r:Ready G k) (U:X.Sub) {S:NSA.Obj.{0}}
   (ok:(fixed ℕ)→S→Prop) (op:S→(Hom X X))
   (next:Arr (fixed ℕ) (Arr S (Arr (HFin (samples k)) S)))
   (base: ∀x,ok 0 x→(op x).image U≤U)
   (step: ∀j x,j<k→ ok (j+1) x→
     (∀i,ok j (next j x i))∧
     Fork r.samples_mod U (op x) (fun i=>op (next j x i)))
   (x) (hx:ok k x) (lok:Legal ok:=by assumption) (lop:Legal op:=by assumption):
   (op x).image U≤U:=by
 have smp:0<samples k:=by unfold samples;refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩;change 0<4*(k:ℕ)+4;exact Nat.succ_pos _
 have:=Scale.small_hFin (G:=G) (n:=k+1) (by rw [hnatCast_add,hnatCast_one];exact r.mod.add G.mod_one)
 have:=Scale.Small.testable G (HFin (k+1))
 have:Nonempty (HFin (samples k)):=nonempty26 smp
 have:=r.cost
 let pull:Arr (ProdObj (fixed ℕ) S) (Arr (HFin (samples k)) (ProdObj (fixed ℕ) S)):=
   (ipack (fun y=>ipack (fun i=>ipair (ifst y-1) (next (ifst y-1) (isnd y) i))))
 let live (y:ProdObj (fixed ℕ) S):=ifst y≤k∧ok (ifst y) (isnd y)
 let M:=G.res k+1
 have mg {j:(fixed ℕ)} (h:j≤k):G.Mod j:=by
   have:(j:(fixed ℝ))≤k:=hnatCast_le.mpr h
   exact B35.down r.mod (natpos26 j) this
 let merit (y:ProdObj (fixed ℕ) S) (_:live y):=
   (M-G.res (ifst y:(fixed ℕ)))*loss U (op (isnd y))
 suffices h:merit (ipair k x) (by simpa [live] using hx)≤0 by
   apply Sub.leak_eq_zero.mp
   have:loss U (op x)≤0:=by simpa [merit,M] using h
   exact le_antisymm this (Sub.leak_nonneg _ _)
 refine NSA.Dense.descend k pull ifst live merit ?_ (ipair k x) (by simpa [live] using hx) (by simp)
   legal_ifst (by
     refine legal_fun fun I _ a=>?_
     have j:=legal_ifst.map a
     exact (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun x y:ℕ=>x≤y) j (legal_auto k I)))).app
      ((lok.map j).app (legal_isnd.map a))) ?_
 · intro y
   obtain ⟨j,z,rfl⟩: ∃j z,y= ipair j z:=⟨_,_,(ipair_eta y).symm⟩
   intro hy pos
   obtain ⟨jk,oz⟩:j≤k∧ok j z:=by simpa [live] using hy
   simp only [merit,ifst_ipair,isnd_ipair] at pos
   rcases (show j=0∨ ∃l,j=l+1 from by
     by_cases e:j=0;exact Or.inl e;exact Or.inr ⟨j-1,by revert e;refine (ask (ad start j) _).use ?_;rintro ⟨_,j⟩ e;change (j:ℕ)≠0 at e;change (j:ℕ)=j-1+1;exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)).symm⟩) with
     rfl | ⟨l,rfl⟩
   · rw [loss,Sub.leak_eq_zero.mpr (base z oz),mul_zero] at pos
     exact False.elim (lt_irrefl _ pos)
   have lk:=hnat_lt.mpr jk
   obtain ⟨kids,fp⟩:=step l z lk oz
   obtain ⟨i,hi⟩:=pick smp fp (legal_fun fun _ _ a=>lop.map ((legal_ieval_const (next l z)).map a))
   refine ⟨i,?_⟩
   have:pull (ipair (l+1) z) i= ipair l (next l z i):=by
     unfold pull
     rw [ipack_apply_of_internal (int26 next),ifst_ipair,isnd_ipair]
     have a:l+1-1=l:=by refine (ask (ad start l) _).use ?_;rintro ⟨_,l⟩;change (l:ℕ)+1-1=l;exact Nat.add_sub_cancel _ _
     simp only [a]
     have:=Scale.small_hFin r.samples_mod
     have:=Scale.Small.testable G (HFin (samples k))
     exact ipack_apply (f:=fun j=>ipair l (next l z j)) (legal_fun fun _ _ b=>(legal_ipair.map (legal_all l).plot).app
      ((legal_ieval_const (next l z)).map b)) i
   rw [this]
   refine ⟨by simpa [live,lk.le] using kids i,by simp,?_⟩
   simp only [merit,ifst_ipair,isnd_ipair]
   refine faster (B35.nonneg (mg lk.le) (natpos26 l)) ?_ ?_ ?_ pos hi
   · rw [hnatCast_add,hnatCast_one,Scale.res_add (mg lk.le) G.mod_one,Scale.res_one]
   · have:G.res (↑(l+1:(fixed ℕ)))≤ G.res k:=by
      have:((l+1:(fixed ℕ)):(fixed ℝ))≤k:=hnatCast_le.mpr jk
      exact B35.res (mg jk) r.mod this
     exact this.trans_lt (lt_add_one _)
   · have:G.res (samples k)=4*G.res k+4:=by
      have a:G.Mod 4:=B35.unif ⟨2,by norm_num⟩ G
      unfold samples
      rw [hnatCast_add,hnatCast_mul,hnatCast_ofNat,Scale.res_add (a.mul r.mod) a,
       Scale.res_mul a r.mod,Scale.res_ofNat]
     have:0≤G.res k:=B35.nonneg r.mod (natpos26 k)
     unfold M
     linarith
 · change Legal (fun y (h:live y)=>
     (M-G.res' (ifst y:(fixed ℕ)) (mg h.1))*loss U (op (isnd y)))
   refine legal_fun fun I _ a=>plot_fun fun J t _ h=>?_
   have u:=a.reindex t
   exact (Scale.legal_mul.map ((Scale.legal_sub.map (legal_auto M J)).app
     ((G.legal_res'.map (PV.castN (legal_ifst.map u))).app (plot_proof _)))).app
      (((legal_loss.map (legal_auto X J)).app (legal_auto U J)).app (lop.map (legal_isnd.map u)))
end OAI.NumberTheory.RankCircuits.HX.Dense.Polar
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
structure Pattern (V:Type) where
 Y:Type
 [finiteY:Fintype Y]
 L:Layout V Y
 pat:Y→ℕ
 bit: ∀y,pat y≤1
 hits: ∃y,pat y=1
instance cabLaunchInst1305x1:(fun {t:Sort _} (_:t)=>t) (@Pattern.finiteY):= @Pattern.finiteY
structure Tune (V:Type) extends Pattern V where
 c:ℕ
 cpos:0<c
 m:ℝ
 mpos:0< m
 μ:ℝ
 μpos:0< μ
namespace Pattern
variable {V:Type} (P:Pattern V)
def C:ℕ:=max 1 (Nat.clog 2 (Fintype.card P.Y))
def rat (n) (yy:Fin n→P.Y):ℚ:=tpow (fun y=>(P.pat y:ℚ)) n yy
end Pattern
def res:ℝ →+UnitAddCircle:=QuotientAddGroup.mk' _
def resQ:ℚ →+UnitAddCircle:=res.comp (Rat.castHom ℝ).toAddMonoidHom
def err (τ:ℕ):ℝ:=(2^ τ)⁻¹
@[simp] lemma err_pos (τ):0<err τ:=by unfold err;positivity
variable {V X:Type}
namespace Pattern
open Modular
def Answers (P:Pattern V) (L:Layout V X) (u:X→UnitAddCircle)
  (τ n k r:ℕ):Prop:=
 ∃f:X×(Fin n→P.Y)→ℚ,Mixture k r (L.prod (P.L.pow n)) f∧
  ∀x, ‖u x-resQ (∑y,f (x,y)*P.rat n y)‖ ≤err τ
variable {P:Pattern V} {L:Layout V X} {u:X→UnitAddCircle} {τ n k r:ℕ}
 [Fintype V]
lemma Answers.succ (h:P.Answers L u τ n k r):P.Answers L u τ (n+1) k r:=by
 classical
 obtain ⟨y,hy⟩:=P.hits
 obtain ⟨f,hf,he⟩:=h
 let L' :=L.prod (P.L.pow (n+1))
 have ha:L'.Local (L.prod (P.L.pow n)) (fun a=>(a.1,Fin.tail a.2)):=
  fun _ _ _ e=>⟨e.1,fun _=>e.2 _⟩
 have hb:L'.Local P.L (fun a=>a.2 0):=fun _ _ _ e=>e.2 _
 have hc:L'.Local P.L (fun _=>y):=fun _ _ _ _=>Layout.refl ..
 refine ⟨_,(hf.pull ha).mul (Pure.eq hb hc).mix,fun x=> ?_⟩
 rw [←(Fin.consEquiv (fun _=>P.Y)).sum_comp,Fintype.sum_prod_type_right]
 simpa [rat,tpow_apply,Fin.prod_univ_succ,hy,Fin.consEquiv] using he x
lemma Answers.mono {n' k' r'} (h:P.Answers L u τ n k r)
  (hn:n≤n') (hk:k≤k') (hr:r≤r'):P.Answers L u τ n' k' r' :=by
 induction n',hn using Nat.le_induction with
 | base=>obtain ⟨f,hf,e⟩:=h;exact ⟨f,hf.mono hk hr,e⟩
 | succ n _ ih=>exact ih.succ
end Pattern
variable {I:Type} [Fintype I] {d τ:ℕ}
lemma err_sum {f:I→UnitAddCircle} (h: ∀i, ‖f i‖ ≤err (τ+d))
  (hd:Fintype.card I≤2^d): ‖∑i,f i‖ ≤err τ:=by
 refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _=>h i)).trans ?_)
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 unfold err
 rw [pow_add,mul_inv]
 have hc:(Fintype.card I:ℝ)≤2^d:=by exact_mod_cast hd
 refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
 field_simp
def Tiny (u:X→UnitAddCircle) (τ:ℕ):Prop:= ∀x, ‖u x‖ ≤err τ
namespace Tune
def Answer (P:Tune V) (L:Layout V X) (u:X→UnitAddCircle)
  (τ n:ℕ):Prop:=
 P.Answers L u τ n (τ+P.C*n) (n/P.c)
def Serves (P:Tune V) (L:Layout V X) (u:X→UnitAddCircle)
  (τ:ℕ) (b:ℝ):Prop:=
 Tiny u τ∨ ∃n:ℕ,P.m*n≤b∧P.Answer L u τ n
variable {P:Tune V} {L:Layout V X} {u:X→UnitAddCircle} {n:ℕ} {b:ℝ}
lemma Serves.mono {b'} (h:P.Serves L u τ b) (le:b≤b'):P.Serves L u τ b' :=by
 rcases h with h | ⟨n,c,h⟩
 · exact .inl h
 · exact .inr ⟨n,c.trans le,h⟩
lemma serves_limit (h: ∀b',b<b'→P.Serves L u τ b'):P.Serves L u τ b:=by
 classical
 by_cases ht:Tiny u τ
 · exact .inl ht
 obtain ⟨n,_,h'⟩:=(h (b+1) (by linarith)).resolve_left ht
 let hex: ∃n,P.Answer L u τ n:=⟨_,h'⟩
 refine .inr ⟨_, ?_,Nat.find_spec hex⟩
 refine le_of_forall_gt_imp_ge_of_dense (fun b' hb'=> ?_)
 obtain ⟨n',hn',ha'⟩:=(h b' hb').resolve_left ht
 exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.find_min' hex ha')) P.mpos.le).trans hn'
open Modular
variable [Fintype V] [Nonempty V]
lemma Serves.answer (h:P.Serves L u τ b) (hb:b<P.m*(n+(1:ℝ))):
   P.Answer L u τ n:=by
 rcases h with h | ⟨n',b',h⟩
 · refine ⟨_,((Pure.const _ Small.zero).mix.mono le_rfl (Nat.zero_le _)), ?_⟩
   simpa [Tiny] using h
 · have hle:n'≤n:=by
    have hh:=(mul_lt_mul_iff_right₀ P.mpos).mp (b'.trans_lt hb)
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
   exact Pattern.Answers.mono h hle (by gcongr) (by gcongr)
lemma serves_sum {u:I→X→UnitAddCircle}
   (hd:Fintype.card I≤2^d) (h: ∀i,P.Serves L (u i) (τ+d) b):
   P.Serves L (fun x=> ∑i,u i x) τ (b+P.m*P.c*d):=by
 rcases lt_or_ge b 0 with hb | hb
 · refine .inl (fun x=>err_sum (fun i=> ?_) hd)
   rcases h i with ht | ⟨n,c,_⟩
   · exact ht x
   · exact (hb.not_ge ((mul_nonneg P.mpos.le (Nat.cast_nonneg _)).trans c)).elim
 let n:= ⌊b/P.m⌋₊
 have m1:P.m*n≤b:=by
   rw [mul_comm]
   exact (le_div_iff₀ P.mpos).mp (Nat.floor_le (div_nonneg hb P.mpos.le))
 have m2:b<P.m*(n+(1:ℝ)):=by
   rw [mul_comm]
   exact (div_lt_iff₀ P.mpos).mp (Nat.lt_floor_add_one _)
 refine .inr ⟨n+P.c*d,by push_cast;linarith only [m1], ?_⟩
 have H i:P.Answer L (u i) (τ+d) n:=
   (h i).answer m2
 apply Pattern.Answers.mono (n:=n) (k:=τ+d+P.C*n) (r:=d+n/P.c)
 · choose f hf he using H
   refine ⟨fun a=> ∑i,f i a, ?_, ?_⟩
   · choose z hz e using fun i=>(hf i).padded
     refine ⟨I×Fin (2^(n/P.c)),inferInstance,_, ?_,fun i=>hz i.1 i.2, ?_⟩
     · rw [Fintype.card_prod,Fintype.card_fin,pow_add];gcongr
     · simp only [e,Fintype.sum_prod_type,implies_true]
   · intro x
     simp only [Finset.sum_mul]
     rw [Finset.sum_comm,map_sum, ←Finset.sum_sub_distrib]
     exact err_sum (fun i=>he i x) hd
 · omega
 · have hc:1≤P.C:=le_max_left _ _
   have hcd:d≤P.C*(P.c*d):=by
     simpa using Nat.mul_le_mul hc (Nat.mul_le_mul_right d (show 1≤P.c from P.cpos))
   rw [Nat.mul_add P.C]
   omega
 · rw [Nat.add_mul_div_left _ _ P.cpos]
   omega
end Tune
lemma bounded_factors [Fintype V] [Nonempty V]
   {L:Layout V X} {g:X→ℕ} {a:ℕ}
   (h:L.Pure g) (ha: ∀x,g x≤a):
   ∃f:V→X→ℕ,(∀i,L.At i (f i))∧(∀i x,f i x≤a)∧
     ∀x,g x= ∏i,f i x:=by
 obtain ⟨f,hf,e⟩:=h.factor_all
 refine ⟨fun i x=>min (f i x) a,fun i x y h=>by simp only [hf i x y h],
   fun _ _=>min_le_right ..,fun x=> ?_⟩
 rcases Nat.eq_zero_or_pos (g x) with h|h
 · refine le_antisymm (by omega) ?_
   rw [e]
   exact Finset.prod_le_prod (fun _ _=>min_le_left ..)
 rw [e]
 refine Finset.prod_congr rfl (fun i hi=>(min_eq_left ?_).symm)
 exact (Nat.le_of_dvd h (by rw [e];exact Finset.dvd_prod_of_mem _ hi)).trans (ha x)
def Box (L:Layout V X) (g:X→ℕ):Prop:=
 L.Pure g∧ ∀x,g x≤1
open Modular
lemma Box.small [Fintype V] [Nonempty V] {L:Layout V X} {g:X→ℕ} (h:Box L g):
  Pure 0 L (fun x=>g x):=by
 obtain ⟨f,hf,h1,e⟩:=bounded_factors h.1 h.2
 refine Pure.iff.mpr ⟨fun i x=>f i x,fun i x y h=>by simp only [hf i x y h],
  fun i x=>⟨by rw [abs_of_nonneg (Nat.cast_nonneg _),pow_zero];change (f i x:ℚ)≤1;exact_mod_cast h1 i x,f i x,by simp⟩,fun x=>by rw [e,Nat.cast_prod]⟩
lemma norm_res (r:ℝ): ‖res r‖ ≤ |r| :=by
 exact QuotientAddGroup.norm_mk_le_norm
lemma dyadic (u:UnitAddCircle) (τ:ℕ):
   ∃q:ℚ,Small τ q∧ ‖u-resQ q‖ ≤err τ:=by
 let r:ℝ:=AddCircle.equivIco 1 0 u
 have h:res r=u:=AddCircle.coe_equivIco
 have hr:0≤r∧r<0+1:=(AddCircle.equivIco 1 0 u).property
 let z:= ⌊r*2^τ⌋
 have h₁:1≤2^τ:=Nat.one_le_two_pow
 have hz:0≤z∧z≤2^τ:=by
   constructor
   · exact Int.floor_nonneg.mpr (mul_nonneg hr.1 (by positivity))
   · have hl:(z:ℝ)≤2^τ:=
      (Int.floor_le _).trans (mul_le_of_le_one_left (by positivity) (by linarith [hr.2]))
     exact_mod_cast hl
 refine ⟨z/2^τ,⟨?_,z,div_mul_cancel₀ _ (by positivity)⟩, ?_⟩
 · have h₂:(1:ℚ)≤2^τ:=by exact_mod_cast h₁
   have h₃:(z:ℚ)≤2^τ:=by exact_mod_cast hz.2
   have h₄:(0:ℚ)≤z:=by exact_mod_cast hz.1
   rw [abs_of_nonneg (div_nonneg h₄ (by positivity))]
   exact ((div_le_one (by positivity)).mpr h₃).trans h₂
 change ‖u-res (Rat.cast _)‖ ≤_
 rw [←h, ←map_sub]
 refine (norm_res _).trans ?_
 push_cast
 rw [←mul_div_cancel_right₀ r (by positivity:(2:ℝ)^τ≠0), ←sub_div]
 have h₅:(z:ℝ)≤r*2^τ:=Int.floor_le _
 have h₆:r*2^τ<(z:ℝ)+1:=Int.lt_floor_add_one _
 rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₅) (by positivity)),err,←one_div]
 exact div_le_div_of_nonneg_right (by linarith only [h₆]) (by positivity)
lemma Box.pull {Y} {L:Layout V X} {g:X→ℕ} (h:Box L g)
   {M:Layout V Y} {f:Y→X} (hf:M.Local L f):
   Box M (fun y=>g (f y)):=
 ⟨h.1.pull hf,fun _=>h.2 _⟩
namespace Pattern
def word (P:Pattern V) (n):(Fin n→P.Y)→ℕ:=tpow P.pat n
lemma word_le (P:Pattern V) (n y):P.word n y≤1:=by
 rw [word,tpow_apply]
 exact Finset.prod_le_one (fun _ _=>P.bit _)
lemma rat_eq (P:Pattern V) (n y):P.rat n y= ↑(P.word n y):=by
 simp [rat,word]
end Pattern
namespace Tune
variable [Fintype V] [Nonempty V] (P:Tune V)
lemma serves_pattern {L:Layout V X} {n} {g}
   (h:Box (L.prod (P.L.pow n)) g) (z:UnitAddCircle) (τ):
   P.Serves L (fun x=> ∑y,(g (x,y)*P.word n y)•z) τ (P.m*n):=by
 obtain ⟨q,hq,e⟩:=dyadic z (τ+P.C*n)
 refine .inr ⟨n,le_rfl,_,((Pure.const _ hq).mul h.small).mix.mono le_rfl
   (Nat.zero_le _),fun x=> ?_⟩
 rw [map_sum, ←Finset.sum_sub_distrib]
 apply err_sum (d:=P.C*n)
 · intro y
   rw [Pattern.rat_eq,mul_assoc, ←Nat.cast_mul,mul_comm q, ←nsmul_eq_mul,
     map_nsmul, ←smul_sub]
   have h' :g (x,y)*P.word n y≤1:=Nat.mul_le_mul (h.2 (x,y)) (P.word_le n y)
   rcases Nat.eq_zero_or_pos (g (x,y)*P.word n y) with hz|hz
   · simpa [hz] using (err_pos _).le
   · simpa [show g (x,y)*P.word n y=1 by omega] using e
 rw [pow_mul,Fintype.card_fun,Fintype.card_fin]
 apply Nat.pow_le_pow_left
 exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))
lemma serves_box {L:Layout V X} {g} (h:Box L g) (z:UnitAddCircle) (τ):
  P.Serves L (fun x=>g x•z) τ 0:=by
 have hf:(L.prod (P.L.pow 0)).Local L Prod.fst:=fun _ _ _ e=>e.1
 simpa [Pattern.word] using P.serves_pattern (h.pull hf) z τ
end Tune
end OAI.NumberTheory.RankCircuits.PF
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
namespace Dense
set_option synthInstance.maxSize 2048 in
omit [G.Small J] in
private lemma vanishing [Flat Y] (r:I→G.Integer) (hr:Function.Injective r)
   (τ:I→J) (a:J) (cover: ∀j,j=a∨ ∃i,j= τ i)
   (f:I→J→Y.El ⊤)
   (P: ∀i k,f i a+(r i-r k)•f i (τ k)=0)
   (Q: ∀k,(Obj.El.sum (fun i=>f i (τ k)))=0):
   ∀i j,f i j=0:=by
 have fa (i):f i a=0:=by simpa using P i i
 have off (k i) (h:i≠k):f i (τ k)=0:=by
   apply Flat.smul_inj (sub_ne_zero.mpr (hr.ne h))
   simpa [fa] using P i k
 intro i j
 rcases cover j with rfl | ⟨k,rfl⟩
 · exact fa i
 by_cases h:i=k
 · subst i;exact (El.sum_eq_single k (off k)).symm.trans (Q k)
 · exact off k i h
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
lemma row_recovery [Flat Y] (A:(OAI.NumberTheory.RankCircuits.HX.Hom X (Y.pow J))) (u v:(OAI.NumberTheory.RankCircuits.HX.Hom X (Y.pow I)))
  (r:I→G.Integer) (hr:Function.Injective r)
  (τ:I→J) (a:J) (cover: ∀j,j=a∨ ∃i,j= τ i)
  (hu: ∀x:X.El ⊤, ∀i,(u x).eval i=(A x).eval a-r i•(A x).eval (τ i))
  (hv: ∀x:X.El ⊤, ∀i,(v x).eval i=(A x).eval (τ i))
  (lr:Legal r:=by solve_by_elim [legal_auto]):
  G.res (hcard I)*A.rank≤(rows (fun i=>u+r i•v) v).rank:=by
 rw [←rank_pow]
 apply rank_kernel
 rw [Sub.le_iff]
 intro x hx
 rw [Hom.mem_ker,rows,Hom.pair_apply] at hx
 have hf:=congrArg El.fst hx
 have hg:=congrArg El.snd hx
 have lv:Legal (fun i=>u+r i•v):=by
  apply legal_fun
  intro D w l
  have a:=(((Hom.legal_add (C:=C)).app (legal_all X)).app (legal_all (Y.pow I))).app (legal_all u)
  have b:=((legal_hsmul (C:=C)).app (legal_all X)).app (legal_all (Y.pow I))
  exact a.map ((b.map (lr.map l)).app (legal_all v D))
 have P (i k):
   (A (x.eval i)).eval a+(r i-r k)•(A (x.eval i)).eval (τ k)=0:=by
  rw [sub_smul, ←add_sub_assoc,add_sub_right_comm]
  have e:=congrArg (fun z=>(z.eval i).eval k) hf
  simp only [El.fst_pair,El.fst_zero,El.eval_zero] at e
  rw [Hom.eval_block (legalK X) (legalK (Y.pow I)) lv] at e
  simpa only [Hom.add_apply,smul_apply,El.eval_add,eval_smul,hu,hv] using e
 have Q (k):(Obj.El.sum (fun i=>(A (x.eval i)).eval (τ k)))=0:=by
  have e:=congrArg (·.eval k) hg
  simp only [El.snd_pair,El.snd_zero,El.eval_zero] at e
  rw [Hom.copi_apply (legalK X) (legalK v)] at e
  have e1:Legal (fun j=>v (x.eval j)):=by
   have e0:Legal (fun j=>x.eval j):=
    ((((El.legal_eval (C:=C)).app (legal_all I)).app (legal_all _)).app (legalK X)).app (legal_all x)
   exact legal_fun fun _ _ g=>
    ((((Hom.legal_apply (C:=C)).app (legal_all X)).app (legal_all (Y.pow I))).app (legal_all v)).map (e0.map g)
  rw [El.eval_sum e1] at e
  simpa only [hv] using e
 rw [Hom.mem_ker]
 refine El.pi_ext (fun i=>El.pi_ext (fun j=> ?_))
 rw [Hom.eval_pow,El.eval_zero,El.eval_zero]
 exact vanishing r hr τ a cover (fun i j=>(A (x.eval i)).eval j) P Q i j
open Hom (single)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma col_recovery [Flat Y] (A:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow J) Y)) (u v:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow I) Y))
  (r:I→G.Integer) (hr:Function.Injective r)
  (τ:I→J) (a:J) (cover: ∀j,j=a∨ ∃i,j= τ i)
  (hu: ∀x:X.El ⊤, ∀i,
   u (single (fun _=>X) i x)=
   A (single (fun _=>X) a x)-r i•A (single (fun _=>X) (τ i) x))
  (hv: ∀x:X.El ⊤, ∀i,
   v (single (fun _=>X) i x)=A (single (fun _=>X) (τ i) x))
  (lr:Legal r:=by solve_by_elim [legal_auto]):
  G.res (hcard I)*A.rank≤(cols (fun i=>u+r i•v) v).rank:=by
 rw [←rank_pow]
 let C₀:=cols (fun i=>u+r i•v) v
 let π:=C₀.range.proj
 have:Flat C₀.range.quo:=Flat.instQuo ..
 have kill z:π (C₀ z)=(0:C₀.range.quo.El ⊤):=C₀.range.proj_eq_zero.mpr
  (Hom.mem_range.mpr ⟨_,rfl⟩)
 suffices h:π.comp (A.pow I)=0 by
  unfold Hom.rank
  apply Sub.dim_mono
  rw [Sub.le_iff]
  intro y hy
  obtain ⟨x,rfl⟩:=Hom.mem_range.mp hy
  rw [←C₀.range.proj_eq_zero, ←Hom.comp_apply]
  simpa only [Hom.zero_apply] using Hom.congr h x
 refine Hom.pi_left_ext (A:=fun _:I=>X.pow J) ?_ (legalK _)
 intro i
 refine Hom.pi_left_ext (A:=fun _:J=>X) ?_ (legalK _)
 intro j
 apply Hom.ext;intro x
 let f i j:=π (single (fun _=>Y) i (A (single (fun _=>X) j x)))
 have P (i k):f i a+(r i-r k)•f i (τ k)=0:=by
  rw [sub_smul, ←add_sub_assoc,add_sub_right_comm]
  have lv:Legal (fun i=>u+r i•v):=by
   apply legal_fun
   intro D w l
   have b:=((legal_hsmul (C:=C)).app (legal_all (X.pow I))).app (legal_all Y)
   have c:=(((Hom.legal_add (C:=C)).app (legal_all (X.pow I))).app (legal_all Y)).app (legal_all u)
   exact c.map ((b.map (lr.map l)).app (legal_all v D))
  have h:=kill ((single (fun _=>X.pow I) i (single (fun _=>X) k x)).pair 0)
  simp [C₀,cols,Hom.block_single (legalK (X.pow I)) (legalK Y) lv,hu,hv] at h
  erw [Hom.apply_add π,Hom.apply_sub π,map_smul _ π,map_smul _ π] at h
  exact h
 have Q (k):(Obj.El.sum (fun i=>f i (τ k)))=0:=by
  unfold f
  have lx:Legal (fun i:I=>(single (fun _=>Y) i) (A (single (fun _=>X) (τ k) x))):=by
   apply legal_fun
   intro D w l
   have s:=(((Hom.legal_single (C:=C)).app (legal_all I)).app
    (legal_all (inferInstance:G.Small I))).app (legalK Y)
   have b:=((Hom.legal_apply (C:=C) (s:=⊤)).app (legal_all Y)).app (legal_all (Y.pow I))
   exact (b.map (s.map l)).app (legal_all _ D)
  rw [←Hom.apply_sum π lx,El.sum_single (legalK Y) (legalK _)]
  have h:=kill (El.pair 0 (single (fun _=>X) k x))
  simp (disch:=solve_by_elim [legal_all,legal_auto,Legal.app]) [C₀,cols] at h
  refine (congrArg (fun z:(Y.pow I).El ⊤ =>π z) ?_).trans h
  apply El.pi_ext;intro j
  simp [El.eval_pi (legalK Y) (legalK _),Hom.eval_pi (legalK Y) (legalK v),hv]
 simpa using vanishing r hr τ a cover f P Q i j
variable {K:NSA.Obj.{0}} [G.Small K]
set_option synthInstance.maxSize 2048 in
lemma row_cost [Flat Y]
   (A:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow K) (Y.pow J))) (u v:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow K) (Y.pow I)))
   (r:I→G.Integer) (hr:Function.Injective r)
   (τ:I→J) (a:J) (cover: ∀j,j=a∨ ∃i,j= τ i)
   (hu: ∀i k,u.entry i k=A.entry a k-r i•A.entry (τ i) k)
   (hv: ∀i k,v.entry i k=A.entry (τ i) k)
   (lr:Legal r:=by solve_by_elim [legal_auto]):
   G.res (hcard I)*A.rank≤(rows (fun i=>u+r i•v) v).rank:=by
 refine row_recovery A u v r hr τ a cover ?_ ?_
 · intro x i
   have h:(Hom.eval _ i).comp u=
     (Hom.eval _ a).comp A-r i•(Hom.eval _ (τ i)).comp A:=by
    refine Hom.pi_left_ext (A:=fun _:K=>X) (fun k=> ?_) (legalK _)
    apply Hom.ext;intro y
    simpa [Hom.entry_apply] using Hom.congr (hu i k) y
   simpa using Hom.congr h x
 · intro x i
   rw [Hom.eval_eq v (hA:=legalK X) (hB:=legalK Y),Hom.eval_eq A (hA:=legalK X) (hB:=legalK Y)]
   simp [hv]
set_option synthInstance.maxSize 2048 in
lemma col_cost [Flat Y]
   (A:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow J) (Y.pow K))) (u v:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow I) (Y.pow K)))
   (r:I→G.Integer) (hr:Function.Injective r)
   (τ:I→J) (a:J) (cover: ∀j,j=a∨ ∃i,j= τ i)
   (hu: ∀i k,u.entry k i=A.entry k a-r i•A.entry k (τ i))
   (hv: ∀i k,v.entry k i=A.entry k (τ i))
   (lr:Legal r:=by solve_by_elim [legal_auto]):
   G.res (hcard I)*A.rank≤(cols (fun i=>u+r i•v) v).rank:=by
 refine col_recovery A u v r hr τ a cover ?_ ?_
 · intro x i
   apply El.pi_ext;intro k
   simpa [Hom.entry_apply] using Hom.congr (hu i k) x
 · intro x i
   apply El.pi_ext;intro k
   simpa [Hom.entry_apply] using Hom.congr (hv i k) x
end Dense
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
open Multiset
namespace Sheet
variable {s:Sheet} {A B:s.Basket} {a b:s.Pole} {f g:s.G→ℂ}
def word (s:Sheet) (a:s.Pole) (i j:ℕ):s.G→ℂ:=
 s.X a^i*s.Y a^j
inductive Key (A:s.Basket):(s.G→ℂ)→Prop where
 | one:Key A 1
 | zeta {a b:_}:a∈A→b∈A→Key A (s.η a-s.η b)
 | mon {a:_} {i j}:replicate (2*i+3*j) a≤A→0<2*i+3*j→j≤1→
  Key A (s.word a i j)
theorem Key.inflate (hf:Key A f) (h:A≤B):Key B f:=by
 cases hf with
 | one=>exact .one
 | zeta a b=>exact .zeta (mem_of_le h a) (mem_of_le h b)
 | mon hab pos j=>exact .mon (hab.trans h) pos j
private theorem coin {d:ℕ} (hd:2≤d): ∃i j,2*i+3*j=d∧j≤1:=
 ⟨d/2-d % 2,d % 2,by omega,by omega⟩
variable [Clean s]
theorem word_peak (a:s.Pole) (i j:ℕ):
  Peak (replicate (2*i+3*j) a) a (s.word a i j):=by
 rw [mul_comm 2,mul_comm 3,replicate_add, ←nsmul_replicate,←nsmul_replicate]
 exact ((Clean.x a).pow i).mul ((Clean.y a).pow j)
theorem Key.mild (hf:Key A f):Mild A f:=by
 cases hf with
 | one=>exact mild_one
 | zeta a b=>exact mild_zeta_mem a b
 | mon hab _ _=>exact (word_peak ..).mild.inflate hab
theorem mild_hull (hf:Hull s.p (Key A) f):Mild A f:=by
 induction hf with
 | zero=>exact mild_zero
 | basic h=>exact h.mild
 | add _ _ i j=>exact i.add j
 | smul _ h i=>exact i.smul h
theorem exists_peak (a:s.Pole) (h:A≠0):
   ∃g,Peak (a::ₘ A) a g∧Key (a::ₘ A) g:=by
 classical
 by_cases ha:a∈A
 · let D:=a::ₘ A
   obtain ⟨i,j,e,hj⟩:=coin (d:=count a D)
    (by simpa only [D,count_cons_self] using Nat.add_le_add_right (count_pos.mpr ha) 1)
   have le:replicate (2*i+3*j) a≤D:=le_count_iff_replicate_le.mp e.le
   obtain ⟨C,hC⟩:=exists_add_of_le le
   have pos:0<2*i+3*j:=by rw [e];exact count_pos.mpr (mem_cons_self _ _)
   refine ⟨_,?_,Key.mon le pos hj⟩
   change Peak D a _
   rw [hC] at e ⊢
   exact (word_peak ..).inflate (count_eq_zero.mp (by simpa using e))
 obtain ⟨b,hb⟩:=exists_mem_of_ne_zero h
 refine ⟨_,?_,Key.zeta (mem_cons_self a A) (mem_cons.mpr (.inr hb))⟩
 obtain ⟨C,rfl⟩:=Multiset.exists_cons_of_mem hb
 simp only [mem_cons,not_or] at ha
 simpa using (Clean.zeta a b ha.1).inflate ha.2
theorem Mild.dictionary (hf:Mild A f) (d:card A< s.M^2):
  Hull s.p (Key A) f:=by
 induction A using Multiset.induction_on generalizing f with
 | empty=>
  rw [show f= f 0•(1:s.G→ℂ) from funext fun t=>
    (hf.mer.const t 0).trans (mul_one _).symm]
  exact .smul (.basic .one) (hf.bd 0)
 | @cons a A ih=>
  have step {u} (hu:Mild A u):Hull s.p (Key (a::ₘ A)) u:=
    (ih hu (lt_trans (by simp) d)).mono fun hk=>hk.inflate (le_cons_self _ _)
  rcases eq_or_ne A 0 with rfl|h
  · exact step ⟨hf.mer.single,hf.bd⟩
  obtain ⟨g,hg,k⟩:=exists_peak a h
  obtain ⟨c,hc,m⟩:=hf.peel hg d
  simpa using (step m).add (.smul (.basic k) hc)
theorem Mild.word_hull {d} (hf:Mild (replicate d a) f) (hd:d< s.M^2):
  Hull s.p (fun u=> ∃i j,2*i+3*j≤d∧j≤1∧u= s.word a i j) f:=by
 refine (hf.dictionary (by simpa)).trans (fun {u} h=> ?_)
 cases h with
 | one=>exact .basic ⟨0,0,by simp,by decide,by simp [word]⟩
 | zeta hx hy=>
  rw [eq_of_mem_replicate hx,eq_of_mem_replicate hy,sub_self];exact .zero
 | @mon b i j le pos hj=>
  have:=eq_of_mem_replicate (mem_of_le le (mem_replicate.mpr ⟨pos.ne',rfl⟩))
  subst b
  exact .basic ⟨i,j,(replicate_le_replicate _).mp le,hj,rfl⟩
theorem Mild.simple (hf:Mild A f) (hd:card A< s.M^2) (nd:A.Nodup):
  Hull s.p (fun u=>u=1∨ ∃a∈A, ∃b∈A,u= s.η a-s.η b) f:=by
 classical
 refine (hf.dictionary hd).mono (fun {u} h=> ?_)
 cases h with
 | one=>exact .inl rfl
 | zeta a b=>exact .inr ⟨_,a,_,b,rfl⟩
 | mon le pos _=>
  have:=(le_count_iff_replicate_le.mpr le).trans (nodup_iff_count_le_one.mp nd _)
  omega
variable {n:ℕ}
theorem Mild.separate (hf:Mild (A+B) f) (aA:a∈A) (bB:b∈B) (disj:Disjoint A B)
  (d:card (A+B)< s.M^2):
  ∃u c,Mild A u∧s.p.B 0 c∧Mild B (f-u-c•(s.η a-s.η b)):=by
 obtain ⟨C,rfl⟩:=Multiset.exists_cons_of_mem aA
 clear aA
 induction C using Multiset.induction_on generalizing f with
 | empty=>
  have ab:=(Multiset.disjoint_cons_left.mp disj).1
  obtain ⟨B,rfl⟩:=Multiset.exists_cons_of_mem bB
  rw [mem_cons,not_or] at ab
  have pk:Peak (a::ₘ b::ₘ B) a (s.η a-s.η b):=by
   simpa using (Clean.zeta _ _ ab.1).inflate ab.2
  rw [cons_add,zero_add] at hf d
  obtain ⟨c,h,k⟩:=hf.peel pk d
  exact ⟨0,c,mild_zero,h,by simpa⟩
 | @cons x C ih=>
  rw [cons_swap a x] at hf d disj ⊢
  rw [cons_add] at hf d
  obtain ⟨hx,h⟩:=Multiset.disjoint_cons_left.mp disj
  obtain ⟨g,hg,_⟩:=exists_peak x (A:=a::ₘ C) (by simp)
  have k:=hg.inflate hx
  rw [cons_add] at k
  obtain ⟨r,hr,sm⟩:=hf.peel k d
  obtain ⟨u,c,mu,bc,rest⟩:=ih sm h (lt_trans (by simp) d)
  exact ⟨_,c,(hg.mild.smul hr).add (mu.inflate (le_cons_self _ _)),bc,by rwa [←sub_sub]⟩
theorem Approx.separate (hf:Approx n (A+B) f) (aA:a∈A) (bB:b∈B)
   (disj:Disjoint A B) (d:card (A+B)< s.M^2):
   ∃u c,Mild A u∧s.p.B 0 c∧Approx n B (f-u-c•(s.η a-s.η b)):=
 let ⟨_,h,v⟩:=hf
 let ⟨_,_,hu,bc,m⟩:=h.separate aA bB disj d
 ⟨_,_,hu,bc,_,m,fun t=>((v t).sub (.refl _)).sub (.refl _)⟩
theorem Approx.chop {C} (hf:Approx n (C+A) f) (hg:Approx n B f)
  (disj:Disjoint C B) (d:card (C+A)+card B< s.M^2):Approx n A f:=by
 induction C using Multiset.induction_on with
 | empty=>simpa using hf
 | @cons a C ih=>
  obtain ⟨ha,h⟩:=Multiset.disjoint_cons_left.mp disj
  rw [cons_add] at hf d
  refine ih ?_ h (lt_trans (by simp) d)
  rcases ne_or_eq (C+A) 0 with e|e
  · obtain ⟨g,k,_⟩:=exists_peak a e
    exact hf.peel k hg ha d
  · rw [e] at hf ⊢
    obtain ⟨g,m,v⟩:=hf
    exact ⟨_,⟨m.mer.single,m.bd⟩,v⟩
end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense
set_option synthInstance.maxSize 2048 in
lemma rank_left (f:(OAI.NumberTheory.RankCircuits.HX.Hom Y Z)) (g:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)):
  (f.comp g).rank≤ f.rank:=by
 unfold Hom.rank Hom.range
 rw [Hom.image_comp]
 exact Sub.dim_mono (f.image_mono le_top)
set_option synthInstance.maxSize 2048 in
lemma rank_right (f:(OAI.NumberTheory.RankCircuits.HX.Hom Y Z)) (g:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)):
  (f.comp g).rank≤ g.rank:=by
 unfold Hom.rank Hom.range
 rw [Hom.image_comp]
 exact f.dim_image_le _
set_option synthInstance.maxSize 2048 in
lemma rank_entry (f:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow J) (Y.pow I))) (i j):
  (f.entry i j).rank≤ f.rank:=
 (rank_right _ _).trans (rank_left ..)
set_option synthInstance.maxSize 2048 in
lemma recover_two {W:C.Obj} (A:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)) (B:(OAI.NumberTheory.RankCircuits.HX.Hom Z W))
  (pre:Bool→((OAI.NumberTheory.RankCircuits.HX.Hom X Z))) (post:Bool→((OAI.NumberTheory.RankCircuits.HX.Hom W Y)))
  (recover: ∀a b,(post a).comp (B.comp (pre b))= if a=b then A else 0):
  A.rank+A.rank≤B.rank:=by
 let read:=(post false).pair (post true)
 have h:A.range.prod A.range≤(read.comp B).range:=by
  rw [Sub.le_iff]
  intro y hy
  obtain ⟨x,hx⟩:=Hom.mem_range.mp (Sub.mem_prod.mp hy).1
  obtain ⟨t,ht⟩:=Hom.mem_range.mp (Sub.mem_prod.mp hy).2
  have eqn a b (x:X.El ⊤):
     post a (B (pre b x))=(if a=b then A else (0:(OAI.NumberTheory.RankCircuits.HX.Hom X Y))) x:=by
   rw [←recover];simp
  exact Hom.mem_range.mpr
   ⟨pre false x+pre true t,by apply El.ext<;> simp [read,eqn,hx,ht]⟩
 refine le_trans ?_ (rank_right read B)
 unfold Hom.rank
 rw [←Sub.dim_prod]
 exact Sub.dim_mono h
set_option synthInstance.maxSize 2048 in
def twin (f:Bool→Bool→((OAI.NumberTheory.RankCircuits.HX.Hom X Y)))
  (inlet:Bool→((OAI.NumberTheory.RankCircuits.HX.Hom X X))) (outlet:Bool→((OAI.NumberTheory.RankCircuits.HX.Hom Y Y))):(OAI.NumberTheory.RankCircuits.HX.Hom X Y):=
 let g r:=(outlet r).comp
  ((f r false).comp (inlet false)+(f r true).comp (inlet true))
 g false+g true
open Hom (single eval)
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
lemma double_bit {H K:NSA.Obj.{0}} [G.Small H] [G.Small K]
  (A:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow J) (Y.pow I))) (B:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow K) (Y.pow H)))
  (r:Bool→I→H) (c:Bool→J→K)
  (inlet:Bool→Bool→((OAI.NumberTheory.RankCircuits.HX.Hom X X))) (outlet:Bool→Bool→((OAI.NumberTheory.RankCircuits.HX.Hom Y Y)))
  (recovery: ∀a b i j,
   twin (fun s t=>B.entry (r s i) (c t j)) (inlet b) (outlet a)=
   if a=b then A.entry i j else 0)
  (lr: ∀b,Legal (r b)) (lc: ∀b,Legal (c b)):
  A.rank+A.rank≤B.rank:=by
 let pre b:(OAI.NumberTheory.RankCircuits.HX.Hom (X.pow J) (X.pow K)):=
  Hom.copi fun j=>
   (single (fun _=>X) (c false j)).comp (inlet b false)+
   (single (fun _=>X) (c true j)).comp (inlet b true)
 let post a:(OAI.NumberTheory.RankCircuits.HX.Hom (Y.pow H) (Y.pow I)):=
  Hom.pi fun i=>
   (outlet a false).comp (eval (fun _=>Y) (r false i))+
   (outlet a true).comp (eval (fun _=>Y) (r true i))
 refine recover_two A B pre post ?_
 intro a b
 refine Hom.entry_ext (hA:=legalK X) (fun i j=> ?_)
 have rc₀:=lr false
 have rc₁:=lr true
 have cc₀:=lc false
 have cc₁:=lc true
 apply Hom.ext;intro x
 rw [show (if a=b then A else 0).entry i j=(if a=b then A.entry i j else 0) by split<;> simp]
 rw [←recovery]
 have pr (t:Bool):Legal (fun j=>(single (fun _=>X) (c t j)).comp (inlet b t)):=by
  refine legal_fun fun D w l=> ?_
  have f:=(((Hom.legal_single (C:=C)).app (legal_all K)).app
   (legal_all (inferInstance:G.Small K))).app (legalK X)
  have g:=(((Hom.legal_comp (C:=C)).app (legal_all X)).app (legal_all X)).app (legal_all (X.pow K))
  exact (g.map (f.map ((lc t).map l))).app (legal_all _ D)
 have po (t:Bool):Legal (fun i=>(outlet a t).comp (eval (fun _=>Y) (r t i))):=by
  refine legal_fun fun D w l=> ?_
  have f:=(((Hom.legal_eval (C:=C)).app (legal_all H)).app
   (legal_all (inferInstance:G.Small H))).app (legalK Y)
  have g:=(((Hom.legal_comp (C:=C)).app (legal_all (Y.pow H))).app (legal_all Y)).app (legal_all Y)
  exact (g.app (legal_all _)).map (f.map ((lr t).map l))
 have p:Legal (fun j=>(single (fun _=>X) (c false j)).comp (inlet b false)+
   (single (fun _=>X) (c true j)).comp (inlet b true)):=
  legal_fun fun D w l=>((((Hom.legal_add (C:=C)).app (legal_all X)).app (legal_all (X.pow K))).map
   ((pr false).map l)).app ((pr true).map l)
 have q:Legal (fun i=>(outlet a false).comp (eval (fun _=>Y) (r false i))+
   (outlet a true).comp (eval (fun _=>Y) (r true i))):=
  legal_fun fun D w l=>((((Hom.legal_add (C:=C)).app (legal_all (Y.pow H))).app (legal_all Y)).map
   ((po false).map l)).app ((po true).map l)
 simp [Hom.entry_apply,twin,pre,post,Hom.copi_single (legalK X) p,Hom.eval_pi (legalK Y) q]
 exact add_add_add_comm ..
end Dense
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
open Multiset
namespace Sheet
variable {s:Sheet} {A B:s.Basket} {a b:s.Pole} {f g:s.G→ℂ}
open Series
def center (a:s.Pole):Series s.p s.G ℕ where
 At d:=Mild (replicate d a)
 valid h:=Mild.bd h
 inflate h le:=h.inflate ((replicate_le_replicate _).mpr le)
 addAt:=Mild.add
 mulAt:=by intros;rw [replicate_add];apply Mild.mul<;>assumption
 constAt:=mild_const
def bead (s:Sheet) (a:s.Pole):=s.p.s•s.η a
theorem bead_low [Clean s] (a:s.Pole) (t):s.p.B 1 (s.bead a t):=
 s.p.ts.down.rmul (Clean.eta a t)
def crystal [Clean s] (a:s.Pole):Series s.p s.G ℕ:=
 (center a).adjoin (s.bead a) (fun t=>(bead_low _ t).mono (by decide))
variable {d e:ℕ} {z w:Z}
structure Sample (s:Sheet) (d:ℤ) (z:Z) (f:s.G→ℂ):Prop where
 bd: ∀t,s.p.B 0 (f t)
 sec: ∃F,s.T.Sec d z F∧ ∀t,F t.val.up= f t
theorem Sample.mul {d e} (hf:s.Sample d z f) (hg:s.Sample e w g):
   s.Sample (d+e) (z+w) (f*g):=
 let ⟨_,h,v⟩:=hf.sec
 let ⟨_,k,t⟩:=hg.sec
 ⟨fun x=>(hf.bd x).lmul (hg.bd x),_,h.mul k,fun x=>by rw [v,t];rfl⟩
class Full (s:Sheet):Prop where
 fill: ∀{d:ℤ},2≤d→ ∀z, ∃f,s.Sample d z f∧ ∀t,s.p.Tight 0 (f t)
variable [Clean s]
theorem sample_center {d:ℤ} [Full s] (A:s.Basket)
  (hd:d+2≤card A) (z):
  ∃k:s.G→ℂ,(∀t,s.p.Tight 0 (k t))∧
   ∀{f},s.Sample d z f→Mild A (k*f):=by
 obtain ⟨g,h,u⟩:=Full.fill (s:=s) (d:=(card A:ℤ)-d) (by omega) (label A-z)
 let k:s.G→ℂ:=fun t=>g t/den A t.val.up
 have unit (t):s.p.Tight 0 (k t):=(u t).div (den_grid ..)
 refine ⟨_,unit,fun {f} hf=> ?_⟩
 obtain ⟨F,hF,v⟩:=(h.mul hf).sec
 rw [sub_add_cancel,sub_add_cancel] at hF
 exact ⟨⟨_,hF,fun t=>by
  rw [v];simp only [Pi.mul_apply,k]
  rw [mul_right_comm (_/_),div_mul_cancel₀ _ (den_grid _ _).ne]⟩,
  fun t=>(unit t).down.lmul (hf.bd t)⟩
theorem sample_ratio {d:ℤ} [Full s] {f g:s.G→ℂ}
  (hg:s.Sample d z g) (unit: ∀t,s.p.Tight 0 (g t)) (hf:s.Sample d z (g*f))
  (hd:d+2≤e):
  (center a).Fr e f:=by
 obtain ⟨k,u,h⟩:=sample_center (d:=d) (replicate e a) (by simpa) z
 exact ⟨k*g,fun t=>(u t).mul₀ (unit t),h hg,by rw [mul_assoc];exact h hf⟩
theorem shift_basket [Full s] (A B:s.Basket) (le:card A+2≤card B):
  ∃k:s.G→ℂ,(∀t,s.p.Tight 0 (k t))∧
   ∀{f},Mild A f→Mild B (k*f):=by
 obtain ⟨u,v,h⟩:=sample_center (d:=card A) B (by omega) (label A)
 let den' :s.G→ℂ:=fun t=>den A t.val.up
 refine ⟨u*den',fun t=>(v t).mul₀ (den_grid _ _),fun {f} hf=> ?_⟩
 rw [mul_assoc,mul_comm den']
 obtain ⟨_,hc⟩:=hf.mer
 exact h ⟨fun t=>(hf.bd t).lmul (den_grid _ _).down,_,hc.sec,hc.eq⟩
theorem Mild.center [Full s] (hf:Mild A f) (le:card A+2≤d):
  (Sheet.center a).Fr d f:=by
 obtain ⟨u,v,h⟩:=shift_basket A (replicate d a) (by simpa)
 exact ⟨_,v,mul_one u ▸ h mild_one,h hf⟩
theorem center_pull_crystal:(center a).Pull d id (crystal a) d:=pull_adjoin
theorem Approx.crystal [Full s] {n} (hf:Approx n A f) (le:card A+2≤d):
  ((Sheet.crystal a).soft n).Fr d f:=
 let ⟨_,h,v⟩:=hf
 ((h.center le).pull center_pull_crystal).soft.near v
theorem bead_at:(crystal a).At d (s.bead a):=adjoin_self
variable {X D:Type*}
variable [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
variable {S:Series s.p X D} {u v:D} {k:X→s.G}
theorem center_pull {f'}
  (hd:d< s.M^2)
  (hx: ∀i≤d/2,S.Pack u f' ((s.X a∘k)^i))
  (hy:S.Fr v (s.Y a∘k)):
  (center a).Pull d k S (u+v):=by
 obtain ⟨_,y⟩:=hy
 refine ⟨_,fun {f} h=>(Mild.word_hull h hd).pack_pull k
  ((hx 0 (by omega)).mul y).one ?_⟩
 rintro _ ⟨i,j,ij,jb,rfl⟩
 have z:=Pack.pow_of_le y jb
 rw [one_smul,pow_one] at z
 exact (hx i (by omega)).mul z
theorem center_pull_coarse
  (hd:d< s.M^2)
  (hx:S.Fr u (s.X a∘k))
  (hy:S.Fr v (s.Y a∘k)):
  (center a).Pull d k S (d•u+v):=by
 obtain ⟨_,h⟩:=hx
 exact center_pull hd (fun i hi=>Pack.pow_of_le h (by omega)) hy
theorem center_pull_sharp {n} {w:D}
  (hd:d< s.M^2)
  (hx:(S.soft n).Fr u (s.X a∘k))
  (hy:(S.soft n).Fr v (s.Y a∘k))
  (sharp:(S.soft 1).Fr (w+w) (s.X a∘k)):
  (center a).Pull d k (S.soft n) (d•w+(n•(u+(w+w))+v)):=by
 obtain ⟨_,h⟩:=column hx sharp (d/2)
 refine (center_pull hd h hy).inflate ?_
 rw [add_assoc,smul_add,←add_smul]
 exact add_le_add (nsmul_le_nsmul_left zero_le (by omega)) le_rfl
theorem crystal_pull {n}
  (h:(center a).Pull d k (S.soft n) u)
  (hv:(S.soft n).Fr v (s.bead a∘k)):
  ((crystal a).soft n).Pull d k (S.soft n) (u+n•v):=
 (h.adjoin (bead_low _) hv).soft_in
end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
open Multiset
namespace Sheet
variable {s:Sheet} {A B:s.Basket} {a b:s.Pole} {f g:s.G→ℂ}
def Pole.shift (a:s.Pole) (g:s.G):s.Pole where
 val:=g.val+a.val
 mem:=add_mem (s.inc g.property) a.mem
 outer:=by
  intro h;exact a.outer (by simpa using sub_mem h g.property)
@[simp] theorem Pole.shift_val (a:s.Pole) (g):
 (a.shift g).val= g.val+a.val:=rfl
def shift (A:s.Basket) (g):=A.map (Pole.shift · g)
@[simp] theorem shift_zero (A:s.Basket):shift A 0=A:=by
 have:(Pole.shift · (0:s.G))= id:=funext fun _=>Pole.ext (zero_add _)
 simp [shift,this]
theorem shift_shift (A:s.Basket) (g h):shift (shift A h) g= shift A (g+h):=by
 rw [shift,shift,shift,map_map]
 congr 1
 exact funext fun _=>Pole.ext (add_assoc g.val h.val _).symm
@[simp] theorem card_shift (A:s.Basket) (g):card (shift A g)=card A:=by simp [shift]
@[simp] theorem shift_add (A B:s.Basket) (g):
 shift (A+B) g= shift A g+shift B g:=by simp [shift]
theorem mem_shift (ha:a∈A) (g):a.shift g∈ shift A g:=
 mem_map.mpr ⟨_,ha,rfl⟩
def turnBy (g:s.G) (f:s.G→ℂ) (t:s.G):=f (t+g)
def diff (g:s.G) (f:s.G→ℂ):=turnBy g f-f
theorem turn_eta (g:s.G) (a:s.Pole):turnBy g (s.η a)= s.η (a.shift g):=
 funext fun _=>congrArg s.T.zeta (add_assoc _ _ _)
theorem Key.turn (hf:Key A f) (g):Key (shift A g) (turnBy g f):=by
 cases hf with
 | one=>exact Key.one
 | @zeta a b ha hb=>
  change Key _ (turnBy g (s.η a)-turnBy g (s.η b))
  rw [turn_eta,turn_eta]
  exact .zeta (mem_shift ha g) (mem_shift hb g)
 | @mon a i j le pos hj=>
  have:turnBy g (s.word a i j)= s.word (a.shift g) i j:=by
   funext t;simp [word,turnBy,X,Y,add_assoc]
  rw [this]
  exact .mon (by simpa [shift] using map_le_map (f:=(Pole.shift · g)) le) pos hj
@[simp] theorem diff_zero (f:s.G→ℂ):diff 0 f=0:=by
 funext t;simp [diff,turnBy]
theorem diff_add (g h:s.G) (f):
  diff (g+h) f= turnBy g (diff h f)+diff g f:=by
 funext t;simp [diff,turnBy,add_assoc]
theorem diff_rev (g:s.G) (f):
  diff g f= -turnBy g (diff (-g) f):=
 eq_neg_of_add_eq_zero_right (by rw [←diff_add];simp)
variable {n:ℕ}
private theorem diff_flat (unit:s.p.Tight 0 s.M)
  (flat: ∀g,Approx n 0 (diff g f)) (g):s.p.Same n (f g) (f 0):=by
 have h (k:ℕ):s.p.Same n (k•diff g f 0) (diff (k•g) f 0):=by
  induction k with
  | zero=>simp;exact Fog.Same.refl _
  | succ k ih=>
   rw [succ_nsmul,succ_nsmul,diff_add,Pi.add_apply,add_comm (turnBy ..)]
   exact ih.add ((flat g).const _ _)
 have H:=h s.M
 rw [Grid.killed,diff_zero,Pi.zero_apply,Fog.Same,sub_zero,nsmul_eq_mul] at H
 unfold Fog.Same
 simpa [unit.ne,diff,turnBy] using H.div₀ unit
variable [Clean s]
theorem Mild.turn (hf:Mild A f) (d:card A< s.M^2) (g):
  Mild (shift A g) (turnBy g f):=
 mild_hull ((hf.dictionary d).pull (·+g) (fun h=> .basic (h.turn g)))
theorem Approx.turn (hf:Approx n A f) (d:card A< s.M^2) (g):
  Approx n (shift A g) (turnBy g f):=
 let ⟨_,h,v⟩:=hf;⟨_,h.turn d g,fun _=>v _⟩
private theorem cancel
   (d:4*card A< s.M^2)
   (sep: ∀g:s.G,g≠0→Disjoint A (shift A g))
   (pair: ∀g,Approx n (A+shift A g) (diff g f))
   {b:s.G} (hb:b≠0) (lost:Approx n (shift A b) (diff b f))
   (g):Approx n 0 (diff g f):=by
 have single (x:s.G) (hx:x≠0):Approx n (shift A x) (diff x f):=by
   have step:=((pair (x-b)).turn (by simp only [card_add,card_shift];omega) b)
   rw [shift_add,shift_shift,add_sub_cancel] at step
   have second:=step.add (lost.inflate le_self_add)
   rw [←diff_add,add_sub_cancel] at second
   exact (pair x).chop second (disjoint_add_right.mpr ⟨sep _ hb,sep _ hx⟩)
     (by simp only [card_add,card_shift];omega)
 rcases eq_or_ne g 0 with rfl|h
 · rw [diff_zero];exact mild_zero.approx
 have rev:=((single _ (neg_ne_zero.mpr h)).turn (by rw [card_shift];omega) g).neg
 rw [shift_shift,add_neg_cancel,shift_zero, ←diff_rev] at rev
 exact Approx.chop (C:=A) (by simpa using rev) (single g h) (sep _ h)
   (by simp only [add_zero,card_shift];omega)
theorem primitive_pair (unit:s.p.Tight 0 s.M)
  (ha:a∈A) (d:4*card A< s.M^2)
  (sep: ∀g:s.G,g≠0→Disjoint A (shift A g))
  (bf: ∀t,s.p.B 0 (f t))
  (pair: ∀g,Approx n (A+shift A g) (diff g f)):
  ∃c:ℂ,s.p.B 0 c∧Approx n A (f-c•s.η a):=by
 have m:0<card A:=card_pos.mpr (by rintro rfl;simp at ha)
 have:NeZero s.M:=⟨fun h=>by rw [h] at d;simp at d⟩
 have:Nontrivial s.G:=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [Grid.card];omega)
 obtain ⟨b,hb⟩:=exists_ne (0:s.G)
 obtain ⟨u,c,hu,bc,rest⟩:=(pair b).separate ha (mem_shift ha b) (sep _ hb)
  (by rw [card_add,card_shift];omega)
 let w:=f+c•s.η a+u
 have id g:diff g w=
    diff g f-u-c•(s.η a-s.η (a.shift g))+turnBy g u:=by
  rw [←turn_eta,smul_sub]
  funext t
  simp only [w,diff,turnBy,Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
  abel
 have pair' g:Approx n (A+shift A g) (diff g w):=by
  rw [id]
  exact (((pair g).sub ((hu.inflate le_self_add).approx)).sub
    (((mild_zeta_mem (mem_add.mpr (.inl ha))
     (mem_add.mpr (.inr (mem_shift ha g)))).smul bc).approx)).add
    (((hu.turn (by omega) g).inflate le_add_self).approx)
 have lost:Approx n (shift A b) (diff b w):=by
  rw [id];exact rest.add (hu.turn (by omega) b).approx
 have bw:s.p.B 0 (w 0):=
  ((bf 0).add (bc.lmul (Clean.eta a 0))).add (hu.bd 0)
 have aw:Approx n A w:=
  ⟨_,mild_const bw,diff_flat unit (cancel d sep pair' hb lost)⟩
 refine ⟨-c,bc.neg,?_⟩
 simpa [w] using aw.sub hu.approx
theorem common_zero {G:Type*} [AddMonoid G] {x:G} {n m:ℕ}
  (hx:n•x=0) (hy:m•x=0) (co:n.Coprime m):x=0:=by
 have h:=Nat.eq_one_of_dvd_coprimes co (addOrderOf_dvd_of_nsmul_eq_zero hx)
  (addOrderOf_dvd_of_nsmul_eq_zero hy)
 simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h)
def triple (A:s.Basket) (g:s.G):=
 shift A (-g)+(A+shift A g)
theorem primitive
   (unit:s.p.Tight 0 s.M) (co:s.M.Coprime 6)
   (ha:a∈A) (d:6*card A< s.M^2)
   (sep: ∀g h:s.G,g≠h→Disjoint (shift A g) (shift A h))
   (bf: ∀t,s.p.B 0 (f t))
   (pair: ∀g,g≠0→Approx n (triple A g) (diff g f)):
   ∃c:ℂ,s.p.B 0 c∧Approx n A (f-c•s.η a):=by
 have sep0 g (h:g≠0):Disjoint A (shift A g):=by simpa using sep 0 g h.symm
 refine primitive_pair unit ha (by omega) sep0 bf ?_
 intro g
 rcases eq_or_ne g 0 with rfl|h
 · rw [diff_zero];exact mild_zero.approx
 unfold triple at pair
 have neg:=neg_ne_zero.mpr h
 have rev:=((pair (-g) neg).turn (by simp only [card_add,card_shift];omega) g).neg
 simp only [neg_neg,shift_add,shift_shift,add_neg_cancel,shift_zero, ←diff_rev] at rev
 refine (pair g h).chop rev ?_ (by simp only [card_add,card_shift];omega)
 rw [disjoint_add_right,disjoint_add_right]
 refine ⟨sep _ _ (fun e=>h ?_),sep _ _ (fun e=>h ?_),(sep0 _ neg).symm⟩
 · exact common_zero (Grid.killed g)
    (m:=3) (by rw [show (3:ℕ)•g= g+(g+g) by abel,←e];simp)
    (co.of_dvd_right (by decide))
 · exact common_zero (Grid.killed g)
    (m:=2) (by rw [two_smul];exact neg_eq_iff_add_eq_zero.mp e)
    (co.of_dvd_right (by decide))
end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense
set_option synthInstance.maxSize 2048 in
abbrev Letter:=List Bool→List Bool→ℤ
set_option synthInstance.maxSize 2048 in
abbrev Sheet:=ℕ→ℕ→Letter
set_option synthInstance.maxSize 2048 in
def bit (A:Letter) (s t:Bool):Letter:=fun i j=>A (s::i) (t::j)
set_option synthInstance.maxSize 2048 in
def hbit (A:Hy Letter) (s t:Bool):Hy Letter:=
 (Lift.map (fun w0=>HX.Dense.bit w0 s t) A)
set_option synthInstance.maxSize 2048 in
def parity (n:ℕ):Bool:=n % 2 == 1
set_option synthInstance.maxSize 2048 in
def unfoldBit (A:Sheet):Sheet:=
 fun i j=>bit (A (i/2) (j/2)) (parity i) (parity j)
set_option synthInstance.maxSize 2048 in
def packBit (m n t z:ℕ) (A B:Sheet):Sheet:=
 let U:Sheet:=fun i j=>
  (A m j-(i:ℤ)•A i j)+(t:ℤ)•(B i n-((m+j:ℕ):ℤ)•B i j)
 let V:Sheet:=fun i j=>A i j+(t:ℤ)•B i j
 if z=0 then V else U+((z-1:ℕ):ℤ)•V
set_option synthInstance.maxSize 2048 in
def letter (A:Hy Sheet) (i j:(fixed ℕ)):Hy Letter:=(Prog.read _ (fun ρ=>HX.Dense.Letter) (fun ρ=>ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>HX.Dense.Sheet) _ Prog.empty A) i) j) (fixed HX.Dense.Letter) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ A _ (rep_std _ HX.Dense.Sheet) (fun y4 h5=>dischargeFixed _ _ _ i _ (rep_std _ ℕ) (fun y6 h7=>dischargeFixed _ _ _ j _ (rep_std _ ℕ) (fun y8 h9=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7) h9) (rep_std _ HX.Dense.Letter))))))))
set_option synthInstance.maxSize 2048 in
def expandSheet (A:Hy Sheet):Hy Sheet:=(Lift.map (fun w0=>HX.Dense.unfoldBit w0) A)
set_option synthInstance.maxSize 2048 in
def shrinkSheet (m n t z:(fixed ℕ)) (A B:Hy Sheet):Hy Sheet:=
 (Prog.read _ (fun ρ=>HX.Dense.Sheet) (fun ρ=>HX.Dense.packBit ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>HX.Dense.Sheet) _ (Prog.push _ (fun ρ=>HX.Dense.Sheet) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty m) n) t) z) A) B) (fixed HX.Dense.Sheet) (doneClose _ _ (fun j6=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y7 h8=>dischargeFixed _ _ _ n _ (rep_std _ ℕ) (fun y9 h10=>dischargeFixed _ _ _ t _ (rep_std _ ℕ) (fun y11 h12=>dischargeFixed _ _ _ z _ (rep_std _ ℕ) (fun y13 h14=>dischargeFixed _ _ _ A _ (rep_std _ HX.Dense.Sheet) (fun y15 h16=>dischargeFixed _ _ _ B _ (rep_std _ HX.Dense.Sheet) (fun y17 h18=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h8) h10) h12) h14) h16) h18) (rep_std _ HX.Dense.Sheet)))))))))))
set_option synthInstance.maxSize 2048 in
def scaleLetter (t:(fixed ℤ)) (a:Hy Letter):Hy Letter:=(Lift.map₂ (fun w0 w1=>w0•w1) t a)
set_option synthInstance.maxSize 2048 in
structure Runner (X Y:C.Obj) where
 read:(fixed ℕ)→Hy Letter→(OAI.NumberTheory.RankCircuits.HX.Hom X Y)
 legal:Legal read
namespace Runner
variable (R:Runner X Y)
set_option synthInstance.maxSize 2048 in
structure Rules (k:(fixed ℕ)):Prop where
 zero (A):R.read 0 A=0
 add {d} (hd:d≤k) (A B):R.read d (A+B)=R.read d A+R.read d B
 scale {d} (hd:d≤k) (t:G.Integer) (A):
  R.read d (scaleLetter t A)= t•R.read d A
 recovery {d} (hd:d<k):
  ∃(inlet:Bool→Bool→((OAI.NumberTheory.RankCircuits.HX.Hom X X))) (outlet:Bool→Bool→((OAI.NumberTheory.RankCircuits.HX.Hom Y Y))), ∀(a b:Bool) (A:Hy Letter),
   twin (fun s t=>R.read d (hbit A s t)) (inlet b) (outlet a)=
    if a=b then R.read (d+1) A else 0
set_option synthInstance.maxSize 2048 in
def block (d m n:(fixed ℕ)) [G.Small (HFin m)] [G.Small (HFin n)] (A:Hy Sheet):
  (OAI.NumberTheory.RankCircuits.HX.Hom (X.pow (HFin n)) (Y.pow (HFin m))):=
 Hom.matrix fun i j=>R.read d (letter A (hval i) (hval j))
set_option maxHeartbeats 1000000 in
private lemma legEntries (d m n:fixed ℕ) (A:Hy Sheet):
   Legal (fun (i:HFin m) (j:HFin n)=>R.read d (letter A (hval i) (hval j))):=by
 apply legal_fun
 intro D w hw
 refine plot_fun fun J r u hu=> ?_
 apply (R.legal.app (legal_all d)).map
 unfold letter
 apply plot_read
 apply plot_push
 · apply plot_push
   · exact (legal_all _).plot
   · exact NSA.P743Read.indexLeg.map (hw.reindex r)
 · exact NSA.P743Read.indexLeg.map hu
set_option synthInstance.maxSize 2048 in
private lemma legalFin:Legal HFin:=by
 apply legal_fun
 intro D w h
 unfold HFin
 apply plot_readType
 exact plot_push _ _ (legal_all _ D) h
private lemma legalIndex:Legal (@hval):=by
 refine legal_fun fun D n h=>plot_fun fun J r u g=> ?_
 unfold hval
 apply plot_read
 exact plot_push _ _ (plot_push _ _ (legal_all _ J) (h.reindex r)) g
set_option maxHeartbeats 1550000 in
set_option synthInstance.maxSize 2048 in
lemma legal_block:Legal R.block:=by
 refine legal_fun fun D d hd=>plot_fun fun E a m hm=>plot_fun fun F b n hn=>
   plot_fun fun H c sm lm=>plot_fun fun J e sn ln=>plot_fun fun K f A ha=> ?_
 have i:=(((hm.reindex b).reindex c).reindex e).reindex f
 have j:=((hn.reindex c).reindex e).reindex f
 have k:=((((hd.reindex a).reindex b).reindex c).reindex e).reindex f
 refine ((((((Hom.legal_matrix (C:=C)).map (legalFin.map j)).app (legalFin.map i)).app
   (ln.reindex f)).app ((lm.reindex e).reindex f)).app
     (plot_fun fun Z _ _ _=>legal_all X Z)).app (plot_fun fun Z _ _ _=>legal_all Y Z) |>.app ?_
 refine plot_fun fun U r u x=>plot_fun fun V t v y=> ?_
 apply (R.legal.map ((k.reindex r).reindex t)).app
 unfold letter
 apply plot_read
 apply plot_push
 · apply plot_push
   · exact plot_push _ _ (legal_all _ V) ((ha.reindex r).reindex t)
   · exact ((legalIndex.map (i.reindex r)).app x).reindex t
 · exact (legalIndex.map ((j.reindex r).reindex t)).app y
variable {R} {k d m n:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
@[simp] lemma block_entry [G.Small (HFin m)] [G.Small (HFin n)] (A:Hy Sheet) (i j):
  (R.block d m n A).entry i j=R.read d (letter A (hval i) (hval j)):=
 Hom.entry_matrix (legalK _) (legalK _) (R.legEntries d m n A)
set_option synthInstance.maxSize 2048 in
def score (R:Runner X Y) (d m n:(fixed ℕ)) (hm:G.Mod m) (hn:G.Mod n)
  (A:Hy Sheet):G.R:=
 have:=Scale.small_hFin hm
 have:=Scale.small_hFin hn
 (R.block d m n A).rank
set_option synthInstance.maxSize 2048 in
lemma legal_score:Legal R.score:=by
 refine legal_fun fun D d hd=>plot_fun fun E a m hm=>plot_fun fun F b n hn=>
  plot_fun fun H c sm _=>plot_fun fun J e sn _=>plot_fun fun K f A ha=> ?_
 have i:=(((hm.reindex b).reindex c).reindex e).reindex f
 have j:=((hn.reindex c).reindex e).reindex f
 have k:=((((hd.reindex a).reindex b).reindex c).reindex e).reindex f
 have u:=plot_proof (fun l=>Scale.small_hFin (sm (e (f l))))
 have v:=plot_proof (fun l=>Scale.small_hFin (sn (f l)))
 have p:Plot (fun l:K=>have:=Scale.small_hFin (sn (f l));X.pow (HFin (n (c (e (f l)))))):=((Obj.legal_pi.map (legalFin.map j)).app v).app (plot_fun fun Z _ _ _=>legal_all X Z)
 have q:Plot (fun l:K=>have:=Scale.small_hFin (sm (e (f l)));Y.pow (HFin (m (b (c (e (f l))))))):=((Obj.legal_pi.map (legalFin.map i)).app u).app (plot_fun fun Z _ _ _=>legal_all Y Z)
 exact (((Hom.legal_rank (C:=C)).map p).app q).app
  (((((R.legal_block.map k).app i).app j).app u).app v |>.app ha)
set_option synthInstance.maxSize 2048 in
lemma nonneg (hm:G.Mod m) (hn:G.Mod n) (A:Hy Sheet):
 0≤R.score d m n hm hn A:=Hom.rank_nonneg _
set_option synthInstance.maxSize 2048 in
lemma score_zero (h:R.Rules k) (hm:G.Mod m) (hn:G.Mod n) (A:Hy Sheet):
  R.score 0 m n hm hn A=0:=by
 have:=Scale.small_hFin hm
 have:=Scale.small_hFin hn
 unfold score
 have hz:R.block 0 m n A=0:=Hom.entry_ext (hA:=legalK X) (fun i j=>by simp [h.zero])
 dsimp only
 rw [hz,Hom.rank,Sub.dim_eq_zero]
 apply Sub.ext;intro x;simp [Hom.mem_range];exact eq_comm
open NSA.Pin35
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
lemma score_double
  (h:R.Rules k) (hd:d<k) (hm:G.Mod m) (hn:G.Mod n)
  {m' n' :(fixed ℕ)} (hm' :G.Mod m') (hn' :G.Mod n') (me:2*m≤ m') (ne:2*n≤n')
  (A:Hy Sheet):
  2*R.score (d+1) m n hm hn A≤R.score d m' n' hm' hn' (expandSheet A):=by
 have:=Scale.small_hFin hm
 have:=Scale.small_hFin hn
 have:=Scale.small_hFin hm'
 have:=Scale.small_hFin hn'
 obtain ⟨inlet,outlet,recov⟩:=h.recovery hd
 have pair (a b:(fixed ℕ)) (hab:2*a≤b) (s:Bool):
    ∃r:Arr (HFin a) (HFin b), ∀i,hval (r i)=2*hval i+std s.toNat:=by
  cases s<;>revert hab<;>refine (ask (ad (ad start a) b) _).use ?_
  · rintro ⟨⟨_,a⟩,b⟩ hab
    change 2*a≤b at hab
    exact ⟨fun i:Fin a=>(⟨2*i.val+0,by exact lt_of_lt_of_le (by have:=i.isLt;omega:2*i.val+0<2*a) hab⟩:Fin b),fun _=>rfl⟩
  · rintro ⟨⟨_,a⟩,b⟩ hab
    change 2*a≤b at hab
    exact ⟨fun i:Fin a=>(⟨2*i.val+1,by exact lt_of_lt_of_le (by have:=i.isLt;omega:2*i.val+1<2*a) hab⟩:Fin b),fun _=>rfl⟩
 choose r hr using pair m m' me
 choose c hc using pair n n' ne
 rw [two_mul]
 refine double_bit _ _ (fun s i=>r s i) (fun s i=>c s i)
  inlet outlet ?_ (fun s=>legal_ieval_const (r s)) (fun s=>legal_ieval_const (c s))
 intro a b i j
 have g (s t:Bool):
    letter (expandSheet A) (hval (r s i)) (hval (c t j))=
    hbit (letter A (hval i) (hval j)) s t:=by
  rw [hr,hc]
  generalize hval i=u
  generalize hval j=v
  cases s<;>cases t<;>refine (ask (ad (ad (ad start A) u) v) _).use ?_
  all_goals
    rintro ⟨⟨⟨_,A⟩,u⟩,v⟩
    simp [unfoldBit,parity,Nat.mul_add_div]
 simp_rw [block_entry,g]
 exact recov ..
end Runner
end Dense
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Sheet
variable {s:Sheet}
abbrev GG (s:Sheet):=s.G×s.G
def Fiber (s:Sheet) (d k:ℤ) (z:Z) (f:s.GG→ℂ):Prop:=
 ∀t, ∃F,s.T.Sec d (z+k•t.val.up) F∧
  ∀x,F x.val.up= f (x,t)*phase (k•t.val.up) x.val.up
structure Quad (s:Sheet) (d e k:ℤ) (z w:Z) (f:s.GG→ℂ):Prop where
 fst:s.Fiber d k z f
 snd:s.Fiber e k w (f∘Prod.swap)
variable {d e d' e' k k' :ℤ} {z w z' w' :Z} {f g:s.GG→ℂ}
theorem Fiber.mul (h:s.Fiber d k z f) (h' :s.Fiber d' k' z' g):
  s.Fiber (d+d') (k+k') (z+z') (f*g):=by
 intro t
 obtain ⟨F,hF,v⟩:=h t
 obtain ⟨G,hG,u⟩:=h' t
 exact ⟨_,(hF.mul hG).adjust rfl (by rw [add_smul];abel),fun x=>by
  rw [v,u,add_smul,phase.add_left,Pi.mul_apply]
  exact mul_mul_mul_comm ..⟩
theorem Quad.mul (h:s.Quad d e k z w f) (h' :s.Quad d' e' k' z' w' g):
   s.Quad (d+d') (e+e') (k+k') (z+z') (w+w') (f*g):=
 ⟨h.fst.mul h'.fst,h.snd.mul h'.snd⟩
theorem Quad.adjust (h:s.Quad d e k z w f) (hd:d=d') (he:e=e')
  (hk:k=k') (hz:z=z') (hw:w=w'):s.Quad d' e' k' z' w' f:=by
 subst_vars;exact h
theorem Quad.swap (h:s.Quad d e k z w f):s.Quad e d k w z (f∘Prod.swap):=
 ⟨h.snd,h.fst⟩
theorem Quad.congr (h:s.Quad d e k z w f) (e' : ∀t,f t= g t):
 s.Quad d e k z w g:=funext e' ▸ h
def lin (s:Sheet) (a b:ℤ) (t:s.GG):Z:=
 a•t.1.val.up+b•t.2.val.up
def combine (s:Sheet) (a b:ℤ) (t:s.GG):s.G:=
 a•t.1+b•t.2
theorem pr_lin (a b) (t:s.GG):pr (s.lin a b t)=(s.combine a b t).val:=by
 simp [lin,combine]
theorem sec_line {F} (h:s.T.Sec d z F) (a b:ℤ) (t:s.G):
  s.T.Sec (a^2*d) (a•z+(a*b*d)•t.val.up)
   (fun x=>F (a•x+b•t.val.up)*phase ((a*b*d)•t.val.up) x):=by
 have H:=(h.translate (b•t.val.up)).pull a
 rw [show a*b*d=a*(d*b) by ring,mul_smul,mul_smul]
 refine (H.adjust rfl (smul_add ..)).congr fun x=> ?_
 rw [phase.zsmul_right,phase.zsmul_left a]
theorem quad_line {F} (h:s.T.Sec d z F) (a b:ℤ):
   s.Quad (a^2*d) (b^2*d) (a*b*d) (a•z) (b•z) (F∘s.lin a b):=by
 constructor
 · exact fun t=>⟨_,sec_line h a b t,fun _=>rfl⟩
 · rw [mul_comm a b]
   exact fun t=>⟨_,sec_line h b a t,fun _=>by rw [add_comm];rfl⟩
theorem quad_left {F} (h:s.T.Sec d z F):
  s.Quad d 0 0 z 0 (fun t=>F t.1.val.up):=by
 simpa [Function.comp_def,lin] using quad_line h 1 0
theorem quad_right {F} (h:s.T.Sec d z F):
  s.Quad 0 d 0 0 z (fun t=>F t.2.val.up):=
 (quad_left h).swap
theorem quad_const (c:ℂ):s.Quad 0 0 0 0 0 (fun _=>c):=
 quad_left (s.T.sec_const c)
theorem Fiber.sample (h:s.Fiber d 0 z f) (bd: ∀t,s.p.B 0 (f t)) (t:s.G):
   s.Sample d z (fun x=>f (x,t)):=
 ⟨fun x=>bd _,by simpa using h t⟩
variable {i j:ℕ} [Clean s] [Full s] [Finite s.G]
open Series
theorem quad_pad (a b:s.Pole)
   (hd:d+2≤ i) (he:e+2≤j) (z w:Z):
   ∃k,(∀t,s.p.Tight 0 (k t))∧
   ∀{f},s.Quad d e 0 z w f→(∀t,s.p.B 0 (f t))→
    ((center a).tensor (center b)).At (i,j) (k*f):=by
 obtain ⟨u,bu,hu⟩:=sample_center (d:=d) (Multiset.replicate i a) (by simpa) z
 obtain ⟨v,bv,hv⟩:=sample_center (d:=e) (Multiset.replicate j b) (by simpa) w
 let k:=fun t:s.GG=>u t.1*v t.2
 refine ⟨k,fun _=>(bu _).mul₀ (bv _),
   fun {f} hf bd=>tensor_of_row_column ?_ ?_ ?_⟩
 · intro g c h hg;exact ⟨(Mild.mer h).smul _,hg⟩
 · intro x
   have H:=(hv (hf.snd.sample (fun t=>bd _) x)).smul (bu x).down
   rw [show (fun y=>(k*f) (x,y))=
    u x•(v*(fun y=>f (x,y))) from funext fun y=>mul_assoc (u x) (v y) _]
   exact H
 · intro y
   rw [show (fun x=>(k*f) (x,y))=
    v y•(u*(fun x=>f (x,y))) from funext fun x=>
     (mul_assoc (u x) (v y) _).trans (mul_left_comm _ _ _)]
   exact (hu (hf.fst.sample bd y)).smul (bv y).down
variable {a b:s.Pole}
theorem quad_diag
  (hg:s.Quad d e 0 z w g) (unit: ∀t,s.p.Tight 0 (g t))
  (hf:s.Quad d e 0 z w (g*f)) (bd: ∀t,s.p.B 0 ((g*f) t))
  (hd:d+2≤ i) (he:e+2≤j):
  ((center a).tensor (center b)).Fr (i,j) f:=by
 obtain ⟨k,u,h⟩:=quad_pad a b hd he z w
 exact ⟨k*g,fun t=>(u t).mul₀ (unit t),h hg (fun t=>(unit t).down),
  by rw [mul_assoc];exact h hf bd⟩
omit [Full s] [Finite s.G] in
theorem psi_clean (a:s.Pole) {x} (h:pr x∈ grid s.M):
  s.p.Tight 0 (s.T.psi a.u x):=
 Clean.psi _ _ (s.inc h) (by simpa using a.mem) (by rw [a.pr_u];exact a.avoids ⟨_,h⟩)
theorem quad_ratio
  (hg:s.Quad d e k z w g) (unit: ∀t,s.p.Tight 0 (g t))
  (hf:s.Quad d e k z w (g*f)) (bd: ∀t,s.p.B 0 ((g*f) t))
  (r m:ℤ) (l:ℕ) (bal:r*m*l+k=0)
  (hd:r^2*l+d+2≤ i) (he:m^2*l+e+2≤j):
  ((center a).tensor (center b)).Fr (i,j) f:=by
 let F:=fun x=>s.T.psi a.u x^l
 have sec:s.T.Sec l (l•a.u) F:=
  ((s.T.sec_psi a.u).pow l).adjust (mul_one _) rfl
 have u (t):s.p.Tight 0 ((F∘s.lin r m) t):=
  (psi_clean a (by rw [pr_lin];exact (s.combine ..).property)).pow₀ _
 have q:=quad_line sec r m
 exact quad_diag ((q.mul hg).adjust rfl rfl bal rfl rfl)
  (fun t=>(u t).mul₀ (unit t))
  (by rw [mul_assoc];exact (q.mul hf).adjust rfl rfl bal rfl rfl)
  (by rw [mul_assoc];exact fun t=>(u t).down.lmul (bd t))
  hd he
structure Tile (s:Sheet) (d:ℤ) (t:s.G→ℂ):Prop where
 bd: ∀x,s.p.B 0 (t x)
 witness: ∃z G F,s.T.Sec d z G∧s.T.Sec d z F∧
  ∀(x:s.G) y,pr y=x.val→s.p.Tight 0 (G y)∧F y= G y*t x
variable {t:s.G→ℂ}
omit [Finite s.G] in
theorem Tile.fr (ht:s.Tile d t) (hd:d+2≤ i):(center a).Fr i t:=by
 obtain ⟨_,G,F,hg,hf,h⟩:=ht.witness
 have u x:=(h x _ (pr_up _)).1
 exact sample_ratio ⟨fun x=>(u x).down,_,hg,fun _=>rfl⟩ u
  ⟨fun x=>(u x).down.lmul (ht.bd x),_,hf,fun x=>(h x _ (pr_up _)).2⟩ hd
theorem Tile.combine {l:ℕ} (ht:s.Tile l t) (r m:ℤ) {a' b' :ℤ} (bal:r*m+a'*b'=0)
  (hi:(r^2+a'^2)*l+2≤ i) (hj:(m^2+b'^2)*l+2≤j):
  ((center a).tensor (center b)).Fr (i,j) (t∘s.combine a' b'):=by
 obtain ⟨_,G,F,hg,hf,h⟩:=ht.witness
 have u x:=(h _ _ (pr_lin a' b' x)).1
 exact quad_ratio (quad_line hg a' b') u
  ((quad_line hf _ _).congr (fun x=>(h _ _ (pr_lin a' b' x)).2))
  (fun x=>(u x).down.lmul (ht.bd _))
  r m l (by rw [←add_mul,bal,zero_mul]) (by rwa [←add_mul]) (by rwa [←add_mul])
omit [Finite s.G] [Full s] in
theorem Mild.tile {A:s.Basket} (ht:Mild A t):s.Tile (Multiset.card A) t:=by
 have tight (B:s.Basket) (y) (hy:pr y∈ grid s.M):s.p.Tight 0 (den B y):=by
  induction B using Multiset.induction_on with
  | empty=>rw [den_zero];exact s.p.t1
  | @cons a B ih=>rw [den_cons];exact (psi_clean a hy).mul₀ ih
 obtain ⟨F,h⟩:=ht.mer
 refine ⟨ht.bd,_,_,_,sec_den A,h.sec,fun x y hy=>
  ⟨tight A y (hy ▸ x.property),?_⟩⟩
 have z:=hy.trans (pr_up x.val).symm
 rw [h.sec.per.congr z,h.eq,(sec_den A).per.congr z]
 ac_rfl
end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense.Runner
open NSA.Pin35
open Growth
variable {k d m n l:(fixed ℕ)} {R:Runner X Y}
set_option synthInstance.maxSize 2048 in
def points (m:(fixed ℕ)) (hm:G.Mod m) (hn:G.Mod n) (i:HFin n):G.Integer:=
 num (m+hval i) (by rw [hnatCast_add];exact hm.add (mod_val i hn))
set_option synthInstance.maxSize 2048 in
lemma legal_points:Legal (@points G):=by
 refine legal_fun fun D n hn=>plot_fun fun E r m hm=>plot_fun fun F a _ _=>
  plot_fun fun H b _ _=>plot_fun fun J c i hi=> ?_
 have u:=(((hn.reindex r).reindex a).reindex b).reindex c
 have v:=((hm.reindex a).reindex b).reindex c
 refine (legal_num.map (Lift.plot_map₂ (· + ·) v ((legalIndex.map u).app hi))).app ?_
 exact plot_proof _
set_option synthInstance.maxSize 2048 in
lemma pts_inj (hm:G.Mod m) (hn:G.Mod n):
  Function.Injective (points m hm hn):=by
 intro i j h
 have he:m+hval i= m+hval j:=hnatCast_inj.mp (congrArg Subtype.val h)
 have eqv:=add_left_cancel he
 revert eqv
 refine (NSA.Pin35.ask (NSA.Pin35.ad (NSA.Pin35.ad (NSA.Pin35.ad NSA.Pin35.start n) i) j) _).use ?_
 rintro ⟨⟨⟨_,n⟩,i⟩,j⟩ h
 exact Fin.ext h
set_option synthInstance.maxSize 2048 in
lemma val_trop (i:HFin n):(hval i:(fixed ℝ))<n:=
 hnatCast_lt.mpr (val_lt i)
set_option synthInstance.maxSize 2048 in
lemma sub (h:R.Rules k) (hd:d≤k) (a b):
  R.read d (a-b)=R.read d a-R.read d b:=by
 apply eq_sub_of_add_eq
 rw [←h.add hd,sub_add_cancel]
set_option synthInstance.maxSize 2048 in
def endRow (m:(fixed ℕ)) (A:Hy Sheet):Hy Sheet:=
 (Lift.map₂ (fun w0 w1=>fun i=>fun j=>(w0 w1 j)-((↑(0+i):ℤ)•(w0 i j))) A m)
set_option synthInstance.maxSize 2048 in
def endCol (m n:(fixed ℕ)) (B:Hy Sheet):Hy Sheet:=
 (Prog.read _ (fun ρ=>ℕ→ℕ→HX.Dense.Letter) (fun ρ=>fun i=>fun j=>(ρ.1.1.2 i ρ.1.2)-((↑(ρ.2+j):ℤ)•(ρ.1.1.2 i j))) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>HX.Dense.Sheet) _ Prog.empty B) n) m) (fixed HX.Dense.Sheet) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ B _ (rep_std _ HX.Dense.Sheet) (fun y4 h5=>dischargeFixed _ _ _ n _ (rep_std _ ℕ) (fun y6 h7=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y8 h9=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7) h9) (rep_std _ HX.Dense.Sheet))))))))
set_option synthInstance.maxSize 2048 in
private lemma finStep (m:(fixed ℕ)):
   ∃(τ:(Arr (HFin m) (HFin (m+1)))) (a:HFin (m+1)),
    (∀j,j=a∨ ∃i,j= τ i)∧(∀i,hval (τ i)=hval i)∧hval a= m:=by
 refine (NSA.Pin35.ask (NSA.Pin35.ad NSA.Pin35.start m) _).use ?_
 rintro ⟨_,m⟩
 refine ⟨Fin.castSucc,Fin.last _,?_,fun _=>rfl,rfl⟩
 intro j
 by_cases h:j.val= m
 · exact Or.inl (Fin.ext h)
 · exact Or.inr ⟨⟨j.val,by change j.val< m;have p:j.val< m+1:=j.isLt;omega⟩,Fin.ext rfl⟩
set_option synthInstance.maxSize 2048 in
lemma zeroMod (G:Scale):G.Mod (↑(0:(fixed ℕ))):=by rw [hnatCast_zero];exact G.mod_zero
section
variable [G.Small (HFin m)] [G.Small (HFin n)]
set_option synthInstance.maxSize 2048 in
lemma row_bound [Flat Y] (h:R.Rules k) (hd:d≤k)
   (hm:G.Mod m) (hn:G.Mod n) (hm' :G.Mod (↑(m+1:(fixed ℕ)))) (A:Hy Sheet):
   G.res m*R.score d (m+1) n hm' hn A≤
   (rows (fun i=>
    R.block d m n (endRow m A)+points 0 (zeroMod G) hm i•R.block d m n A)
    (R.block d m n A)).rank:=by
 have:=Scale.small_hFin hm'
 obtain ⟨τ,a,cover,eqn,last⟩:=finStep m
 conv_lhs=>lhs;rw [←hcard_hFin m]
 refine row_cost (R.block d (m+1) n A) _ _ _ (pts_inj ..) _ _ cover ?_ ?_ ((((legal_points.app (legal_all m)).app (legal_all 0)).app (legal_all (zeroMod G))).app (legal_all hm))
 · intro i j
   rw [block_entry,block_entry,block_entry,last,eqn,←h.scale hd,←sub h hd]
   congr 1
   unfold points num
   dsimp
   generalize hval i=u,hval j=v
   refine (ask (ad (ad (ad (ad start A) m) u) v) _).use ?_
   rintro ⟨⟨⟨⟨_,A⟩,m⟩,u⟩,v⟩
   rfl
 · intro i j;rw [block_entry,block_entry,eqn]
set_option synthInstance.maxSize 2048 in
lemma col_bound [Flat Y] (h:R.Rules k) (hd:d≤k)
   (hm:G.Mod m) (hn:G.Mod n) (hn' :G.Mod (↑(n+1:(fixed ℕ)))) (B:Hy Sheet):
   G.res n*R.score d m (n+1) hm hn' B≤
   (cols (fun j=>
    R.block d m n (endCol m n B)+points m hm hn j•R.block d m n B)
    (R.block d m n B)).rank:=by
 have:=Scale.small_hFin hn'
 obtain ⟨τ,a,cover,eqn,last⟩:=finStep n
 conv_lhs=>lhs;rw [←hcard_hFin n]
 refine col_cost (R.block d m (n+1) B) _ _ _ (pts_inj ..) _ _ cover ?_ ?_ ((((legal_points.app (legal_all n)).app (legal_all m)).app (legal_all hm)).app (legal_all hn))
 · intro j i
   rw [block_entry,block_entry,block_entry,last,eqn,←h.scale hd,←sub h hd]
   congr 1
   unfold points num
   dsimp
   generalize hval i=u,hval j=v
   refine (ask (ad (ad (ad (ad (ad start B) m) n) u) v) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,B⟩,m⟩,n⟩,u⟩,v⟩
   rfl
 · intro j i;rw [block_entry,block_entry,eqn]
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
lemma expansion (h:R.Rules k) (hd:d≤k)
  {t z:(fixed ℕ)} (ht:G.Mod t) (hz:G.Mod z) (A B:Hy Sheet):
  R.block d m n (shrinkSheet m n t (z+1) A B)=
    R.block d m n (endRow m A)+num t ht•R.block d m n (endCol m n B)+
     num z hz•(R.block d m n A+num t ht•R.block d m n B):=by
 refine Hom.entry_ext (hA:=legalK X) (fun i j=> ?_)
 simp only [Hom.entry_add,entry_smul,block_entry,←h.scale hd,←h.add hd]
 congr 1
 unfold num
 dsimp
 generalize hval i=u,hval j=v
 refine (ask (ad (ad (ad (ad (ad (ad (ad (ad start m) n) t) z) A) B) u) v) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,m⟩,n⟩,t⟩,z⟩,A⟩,B⟩,u⟩,v⟩
 simp [packBit,mul_add]
set_option synthInstance.maxSize 2048 in
lemma expansion_zero (h:R.Rules k) (hd:d≤k)
  {t:(fixed ℕ)} (ht:G.Mod t) (A B:Hy Sheet):
  R.block d m n (shrinkSheet m n t 0 A B)=
    R.block d m n A+num t ht•R.block d m n B:=by
 refine Hom.entry_ext (hA:=legalK X) (fun i j=> ?_)
 simp only [Hom.entry_add,entry_smul,block_entry,←h.scale hd,←h.add hd]
 congr 1
 unfold num
 dsimp
 generalize hval i=u,hval j=v
 refine (ask (ad (ad (ad (ad (ad (ad (ad start m) n) t) A) B) u) v) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,m⟩,n⟩,t⟩,A⟩,B⟩,u⟩,v⟩
 simp [packBit]
end
set_option synthInstance.maxSize 2048 in
lemma succMod (hm:G.Mod m):G.Mod (↑(m+1:(fixed ℕ))):=by
 rw [hnatCast_add,hnatCast_one]
 exact hm.add G.mod_one
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
lemma score_step [Flat Y] (h:R.Rules k) (hd:d≤k)
   (hm:G.Mod m) (hn:G.Mod n)
   (A B:Hy Sheet) (hl:G.Mod l) (lp:0<l) (z:G.R)
   (hz: ∀t x:(fixed ℕ),t<l→x≤ m+n→
    R.score d m n hm hn (shrinkSheet m n t x A B)≤z):
   (G.res l-1)*(G.res m*R.score d (m+1) n (succMod hm) hn A+
    G.res n*R.score d m (n+1) hm (succMod hn) B)≤
    G.res l*((G.res m+G.res n+1)*z):=by
 have:=Scale.small_hFin hm
 have:=Scale.small_hFin hn
 have:=Scale.small_hFin hl
 have:Nonempty (HFin l):=by
   revert lp
   refine (ask (ad start l) _).use ?_
   rintro ⟨_,l⟩ lp
   exact ⟨⟨0,lp⟩⟩
 have l1:1≤(l:(fixed ℝ)):=by
   simpa using (hnatCast_le (α:=ℝ)).mpr (hnat_lt.mp lp)
 refine (mul_le_mul_of_nonneg_left
   (add_le_add (row_bound h hd hm hn (succMod hm) A)
    (col_bound h hd hm hn (succMod hn) B)) (sub_nonneg.mpr (by
     have h:=(Scale.res_le_iff G.mod_one hl).mpr (AlmostLE.of_le l1)
     rwa [Scale.res_one] at h))).trans ?_
 conv_rhs=>
   lhs;rw [←hcard_hFin l]
 conv_rhs=>
   rhs;lhs;rw [←hcard_hFin m,←hcard_hFin n]
 conv_lhs=>lhs;rw [←hcard_hFin l]
 have lp₀ {a b:fixed ℕ} (u:G.Mod a) (v:G.Mod b):Legal (points a u v):=
   (((legal_points.app (legal_all b)).app (legal_all a)).app (legal_all u)).app (legal_all v)
 refine compress _ _ _ _ _ _ ?_ (points 0 (zeroMod G) hl) (pts_inj ..) z ?_ ?_ ?_
   (lp₀ _ _) (lp₀ _ _) (lp₀ _ _)
 · intro i j e
   have eqn:0+hval i= m+hval j:=hnatCast_inj.mp (congrArg Subtype.val e)
   have h0:0≤hval j:=by
    refine (ask (ad (ad start n) j) _).use ?_
    rintro ⟨⟨_,n⟩,j⟩
    exact Nat.zero_le _
   rw [zero_add] at eqn
   exact (val_lt i).not_ge (eqn.symm ▸ le_add_of_nonneg_right h0)
 · intro p i
   unfold points
   rw [←expansion h hd]
   apply hz _ _ (by simpa using val_lt p)
   rw [zero_add]
   have e:=val_lt i
   revert e
   generalize hval i=x
   refine (ask (ad (ad (ad start x) m) n) _).use ?_
   rintro ⟨⟨⟨_,x⟩,m⟩,n⟩ g
   exact Nat.le_trans g (Nat.le_add_right _ _)
 · intro p j
   unfold points
   rw [←expansion h hd]
   apply hz _ _ (by simpa using val_lt p)
   rw [add_assoc]
   exact add_le_add_right (hnat_lt.mp (val_lt j)) _
 · intro p
   unfold points
   rw [←expansion_zero h hd]
   apply hz _ _ (by simpa using val_lt p)
   refine (ask (ad (ad start m) n) _).use ?_
   rintro ⟨⟨_,m⟩,n⟩
   exact Nat.zero_le _
end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Dense
open NSA Growth Glaze Matrix
open scoped Classical
set_option synthInstance.maxSize 2048 in
structure Mic (I:Type) where
 picks:I→Prop
 point:I→I
 inj {i j}:picks i→ picks j→ point i= point j→i=j
variable {I:Type}
namespace Mic
variable (m n:Mic I)
set_option synthInstance.maxSize 2048 in
def mat:Matrix I I ℤ:= .of fun i j=>if m.picks i∧j= m.point i then 1 else 0
variable [Fintype I]
set_option synthInstance.maxSize 2048 in
lemma left (A:Matrix I I ℤ) (i j):
  (m.mat*A) i j= if m.picks i then A (m.point i) j else 0:=by
 by_cases h:m.picks i<;> simp [mat,Matrix.mul_apply,h]
set_option synthInstance.maxSize 2048 in
lemma right (A:Matrix I I ℤ) (i j):
  (A*m.matᵀ) i j= if m.picks j then A i (m.point j) else 0:=by
 by_cases h:m.picks j<;> simp [mat,Matrix.mul_apply,h]
set_option synthInstance.maxSize 2048 in
lemma sandwich (A:Matrix I I ℤ) (i j):
  (m.mat*A*n.matᵀ) i j= if m.picks i∧n.picks j then A (m.point i) (n.point j) else 0:=by
 rw [right,left];split_ifs<;> grind
set_option synthInstance.maxSize 2048 in
lemma mat_guard:Guard 0 (pushZ m.mat):=by
 rw [Guard.iff];intro i
 by_cases h:m.picks i<;> simp [pushZ,mat,h]
 rw [Finset.sum_eq_single (m.point i)]
 · simp [weight]
 · intros;simp_all
 · simp
set_option synthInstance.maxSize 2048 in
lemma mat_guard' :Guard 0 (pushZ m.matᵀ):=by
 rw [Guard.iff];intro i
 simp only [pushZ,map_apply,transpose_apply,mat,of_apply]
 by_cases h: ∃j,m.picks j∧i= m.point j
 · obtain ⟨j,hj,rfl⟩:=h
   rw [Finset.sum_eq_single j]
   · simp [hj,weight]
   · intro k _ ne
     rw [ite_eq_right (fun g=>ne (m.inj g.1 hj g.2.symm))];simp
   · simp
 · have n (j): ¬(m.picks j∧i= m.point j):=fun p=>h ⟨j,p⟩
   simp [n]
end Mic
set_option synthInstance.maxSize 2048 in
structure Layout (I:Type) (k:ℕ) where
 side:I→Bool
 code:I→List Bool
 len (i):(code i).length=k
 inj {i j}:side i= side j→code i=code j→i=j
 find (w:List Bool):I
 found (w:List Bool):w.length=k→side (find w)= false∧code (find w)=w
namespace Layout
variable {k:ℕ}
set_option synthInstance.maxSize 2048 in
lemma exists_layout [Finite I] [Nonempty I]:
   Nonempty (Layout I (Nat.log 2 (Nat.card I))):=by
 let:=Fintype.ofFinite I
 rw [Nat.card_eq_fintype_card]
 generalize hk:Nat.log 2 (Fintype.card I)=k
 let W:=List.Vector Bool k
 have c:Fintype.card W=2^k:=by simp [W]
 have a:2^k≤ Fintype.card I:=hk ▸ Nat.pow_log_le_self _ Fintype.card_ne_zero
 have b:Fintype.card I<2^k*2:=by
   rw [←pow_succ,←hk]
   exact Nat.lt_pow_succ_log_self (by decide) _
 let t:=Fintype.card I-2^k
 let e:I≃W⊕Fin t:=Fintype.equivOfCardEq (by
   rw [Fintype.card_sum,c,Fintype.card_fin];omega)
 obtain ⟨f⟩:Nonempty (Fin t ↪ W):=Function.Embedding.nonempty_of_card_le (by
   rw [Fintype.card_fin,c];omega)
 refine ⟨⟨fun i=>(e i).isRight,fun i=>((e i).elim id f).1,
   fun i=>((e i).elim id f).2, ?_,
   fun w=>if h:w.length=k then e.symm (.inl ⟨w,h⟩) else Classical.ofNonempty, ?_⟩⟩
 · intro i j eq c
   apply e.injective
   revert eq c
   cases e i<;>cases e j<;> simp
   · exact fun h=>Subtype.ext h
   · exact fun h=>f.injective (Subtype.ext h)
 · intro w hw
   simp [hw]
   exact ⟨rfl,rfl⟩
variable (l:Layout I k)
set_option synthInstance.maxSize 2048 in
def tone (d:ℕ) (i:I):=(l.code i)[d]?.getD false
set_option synthInstance.maxSize 2048 in
def low (d:ℕ) (i:I):=((l.code i).take d).reverse
set_option synthInstance.maxSize 2048 in
def high (d:ℕ) (i:I):=(l.code i).drop d
set_option synthInstance.maxSize 2048 in
lemma low_succ {d} (hd:d<k) (i):
  l.low (d+1) i=l.tone d i::l.low d i:=by
 have h:d<(l.code i).length:=(l.len i).symm ▸ hd
 unfold low tone
 rw [List.take_succ_eq_append_getElem h,List.getElem?_eq_getElem h,List.reverse_append];rfl
set_option synthInstance.maxSize 2048 in
def run (d:ℕ) (A:Letter):Matrix I I ℤ:= .of fun i j=>
 if l.side i= false∧l.side j= false∧l.high d i=l.high d j
 then A (l.low d i) (l.low d j) else 0
set_option synthInstance.maxSize 2048 in
lemma run_add (d) (A B):l.run d (A+B)=l.run d A+l.run d B:=by
 ext;simp [run];split<;> simp
set_option synthInstance.maxSize 2048 in
lemma run_smul (d) (x:ℤ) (A):l.run d (x•A)=x•l.run d A:=by
 ext;simp [run]
set_option synthInstance.maxSize 2048 in
def endMic (s:Bool):Mic I where
 picks i:=l.side i= s
 point i:=l.find (l.code i)
 inj {i j} hi hj eq:=l.inj (hi.trans hj.symm) (by
  rw [←(l.found _ (l.len i)).2,eq,(l.found _ (l.len j)).2])
set_option synthInstance.maxSize 2048 in
lemma run_zero (A):
   l.run 0 A=(A [] [])•(l.endMic false).mat:=by
 ext i j
 by_cases hi:l.side i= false
 · have f:l.find (l.code i)= i:=l.inj ((l.found _ (l.len i)).1.trans hi.symm)
    (l.found _ (l.len i)).2
   have:(l.side j= false∧l.code i=l.code j)↔j= i:=
    ⟨fun h=>(l.inj (hi.trans h.1.symm) h.2).symm,by rintro rfl;exact ⟨hi,rfl⟩⟩
   simp [run,high,low,endMic,Mic.mat,hi,f,this]
 · simp [run,endMic,Mic.mat,hi]
set_option synthInstance.maxSize 2048 in
def flipMic (d:ℕ) (s a:Bool):Mic I where
 picks i:=l.side i= false∧l.tone d i= s
 point i:=l.find ((l.code i).set d a)
 inj {i j} hi hj eq:=by
  apply l.inj (hi.1.trans hj.1.symm)
  have g u:((l.code u).set d a).length=k:=by simp [l.len]
  have e:(l.code i).set d a=(l.code j).set d a:=by
   rw [←(l.found _ (g i)).2,eq,(l.found _ (g j)).2]
  have b u (hu:l.tone d u= s):((l.code u).set d a).set d s=l.code u:=by
   rw [List.set_set]
   rcases lt_or_ge d (l.code u).length with h | h
   · rw [←hu,tone,List.getElem?_eq_getElem h]
     exact List.set_getElem_self h
   · rw [List.set_eq_of_length_le h]
  rw [←b i hi.2,e,b j hj.2]
set_option synthInstance.maxSize 2048 in
lemma flipped {d} (hd:d<k) (s a) (i):
  let j:=(l.flipMic d s a).point i
  l.side j= false∧l.high d j=a::l.high (d+1) i∧l.low d j=l.low d i:=by
 have h:=l.found ((l.code i).set d a) (by simp [l.len])
 simp only [flipMic,high,low,h.1,true_and,h.2]
 have n:d<((l.code i).set d a).length:=by simpa [l.len]
 rw [List.drop_eq_getElem_cons n,List.getElem_set_self,List.drop_set,List.take_set,
  List.set_eq_of_length_le (l:=(l.code i).take d) (by simp)]
 simp
variable [Fintype I]
set_option synthInstance.maxSize 2048 in
lemma child {d} (hd:d<k) (s t a b) (A) (i j):
  ((l.flipMic d s a).mat*l.run d (bit A s t)*(l.flipMic d t b).matᵀ) i j=
   if l.tone d i= s∧l.tone d j= t∧a=b then l.run (d+1) A i j else 0:=by
 rw [Mic.sandwich]
 simp only [run,of_apply,l.low_succ hd,l.flipped hd,List.cons.injEq,bit,true_and]
 simp only [flipMic]
 split_ifs<;> grind
set_option synthInstance.maxSize 2048 in
lemma recovery {d} (hd:d<k) (a b) (A):
  let f:=fun s t=>
   (l.flipMic d s a).mat*l.run d (bit A s t)*(l.flipMic d t b).matᵀ
  (f false false+f false true)+(f true false+f true true)=
   if a=b then l.run (d+1) A else 0:=by
 ext i j
 simp only [Matrix.add_apply,l.child hd]
 cases l.tone d i<;>cases l.tone d j<;>by_cases h:a=b<;> simp [h]
set_option synthInstance.maxSize 2048 in
def input (s:Bool) (w:List Bool):I:=
 if h: ∃i,l.side i= s∧l.code i=w.reverse then h.choose else l.find []
set_option synthInstance.maxSize 2048 in
lemma input_eq (i):l.input (l.side i) (l.code i).reverse= i:=by
 rw [input];split_ifs with h
 · exact l.inj h.choose_spec.1 (h.choose_spec.2.trans (by simp))
 · exact (h ⟨i,rfl,by simp⟩).elim
set_option synthInstance.maxSize 2048 in
def spanLetter (M:Matrix I I ℤ) (s t:Bool):Letter:=
 fun u v=>M (l.input s u) (l.input t v)
set_option synthInstance.maxSize 2048 in
lemma span (M:Matrix I I ℤ):
  let f:=fun s t=>
   (l.endMic s).mat*l.run k (l.spanLetter M s t)*(l.endMic t).matᵀ
  (f false false+f false true)+(f true false+f true true)=M:=by
 ext i j
 have take (i):(l.code i).take k=l.code i:=List.take_of_length_le (l.len i).le
 have drop (i):(l.code i).drop k=[]:=List.drop_of_length_le (l.len i).le
 have g s t:
   ((l.endMic s).mat*l.run k (l.spanLetter M s t)*(l.endMic t).matᵀ) i j=
    if l.side i= s∧l.side j= t then M i j else 0:=by
  rw [Mic.sandwich];simp only [endMic]
  split<;> try rfl
  next h=>
   obtain ⟨rfl,rfl⟩:=h
   simp [run,l.found _ (l.len i),l.found _ (l.len j),low,high,drop,take,
    spanLetter,input_eq]
  next h=>exact if_neg h
 simp only [Matrix.add_apply,g]
 cases l.side i<;>cases l.side j<;> simp
end Layout
end OAI.NumberTheory.RankCircuits.HX.Dense
end
end
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter
private def expW (w:ℝ) (x:WithBot ℝ):=expBot (scaleBot w⁻¹ x)
private lemma expW_add (w x y):
  expW w (x+y)=expW w x*expW w y:=by
 simp only [expW,scaleBot_add,expBot_add]
private lemma expW_zero (w):expW w 0=1:=by simp [expW]
private lemma expW_bot (w):expW w ⊥ =0:=by simp [expW]
private lemma expW_nsmul (w) (n:ℕ) (x):expW w (n•x)=expW w x^n:=by
 induction n with
 | zero=>rw [zero_smul,expW_zero,pow_zero]
 | succ n ih=>rw [succ_nsmul,expW_add,ih,pow_succ]
private lemma expW_soft {w} (hw:0<w) {I:Type} [Fintype I] (f:I→WithBot ℝ):
  expW w (soft w f)= ∑i,expW w (f i):=
 expBot_soft hw.ne' _
private lemma expW_nonneg (w x):0≤expW w x:=expBot_nonneg _
private lemma expW_strictMono {w:ℝ} (hw:0<w):StrictMono (expW w):=
 expBot_strictMono.comp (scaleBot_strictMono (inv_pos.mpr hw))
variable {K S X Y:Type} [Field K] {v:AbsoluteValue K ℝ}
 (p:FlexPrice S v)
private abbrev chip [Finite X] (L:Layout S X) (T:X→K):=
 (Raw.of L T).obj
private lemma mul_chip [Finite X] [Finite Y] (L:Layout S X) (M:Layout S Y)
 (T:X→K) (U:Y→K):
 chip L T*chip M U=chip (L.prod M) (tmul T U):=rfl
private def rate (w:ℝ) [Finite X] (L:Layout S X):(X→K)→ℝ:=
 hull (fun T=>expW w (p.val L T))
private lemma rate_nonneg (w) [Finite X] (L:Layout S X) (T):
  0≤rate p w L T:=
 hull_nonneg (fun _=>expW_nonneg ..) _
private lemma rate_zero (w) [Finite X] (L:Layout S X):
  rate p w L 0=0:=
 hull_zero (fun _=>expW_nonneg ..)
variable {w:ℝ} (hw:0<w)
include hw
section
variable [Finite X] [Finite Y] {L:Layout S X} {M:Layout S Y}
private lemma rate_map (e:(X→K) →+(Y→K))
  (h: ∀T,p.val M (e T)≤ p.val L T) (T:X→K):
  rate p w M (e T)≤rate p w L T:=
 hull_map_le (fun _=>expW_nonneg ..) (fun _=>expW_nonneg ..) e
  (fun _=>(expW_strictMono hw).monotone (h _)) T
private lemma rate_map_mul (e:(X→K) →+(Y→K)) {a:WithBot ℝ}
  (h: ∀T,p.val M (e T)≤a+p.val L T) (T:X→K):
  rate p w M (e T)≤expW w a*rate p w L T:=
 hull_map_le_mul (fun _=>expW_nonneg ..) (fun _=>expW_nonneg ..) e (expW_nonneg ..)
  (fun _=>((expW_strictMono hw).monotone (h _)).trans_eq (expW_add ..)) T
private lemma rate_pull {f:Y→X} (hf:M.Local L f) (T:X→K):
  rate p w M (T∘f)≤rate p w L T:=
 rate_map p hw ⟨⟨fun T=>T∘f,rfl⟩,fun _ _=>rfl⟩
  (fun T=>p.val_pull_le T hf) T
private lemma rate_tmul (L:Layout S X) (M:Layout S Y) (T U):
  rate p w (L.prod M) (tmul T U)≤expW w (p.val L T)*rate p w M U:=
 rate_map_mul p hw
  ⟨⟨tmul T,funext fun _=>mul_zero _⟩,fun _ _=>funext fun _=>mul_add ..⟩
  (fun U=>(p.val_tmul L M T U).le) U
private lemma rate_smul (L:Layout S X) (c:K) (T:X→K):
   rate p w L (c•T)=expW w (logBot (v c))*rate p w L T:=by
 have h (d:K) (U:X→K):
    rate p w L (d•U)≤expW w (logBot (v d))*rate p w L U:=
   rate_map_mul p hw ⟨⟨(d• ·),smul_zero _⟩,smul_add _⟩
    (fun U=>(p.val_smul L d U).le) U
 by_cases hc:c=0
 · simp [hc,rate_zero,expW_bot]
 apply le_antisymm (h ..)
 have hh:=mul_le_mul_of_nonneg_left (h c⁻¹ (c•T)) (expW_nonneg w (logBot (v c)))
 rwa [inv_smul_smul₀ hc, ←mul_assoc, ←expW_add, ←logBot_mul, ←map_mul,
   mul_inv_cancel₀ hc,map_one,logBot_one,expW_zero,one_mul] at hh
end
private lemma rate_le_rel {r s:Raw K S} (h:r.Rel s):
   rate p w r.lay r.val≤rate p w s.lay s.val:=by
 rcases h with ⟨e,he,h⟩ | ⟨hr, -⟩
 · rw [funext h]
   exact rate_pull p hw he _
 · rw [hr,rate_zero]
   exact rate_nonneg ..
private def envelope:Obj K S→ℝ:=
 Quotient.lift (fun r=>rate p w r.lay r.val) fun _ _ h=>
  le_antisymm (rate_le_rel p hw h) (rate_le_rel p hw (Raw.Rel.symm h))
private lemma envelope_chip [Finite X] (L:Layout S X) (T):
 envelope p hw (chip L T)=rate p w L T:=rfl
private lemma envelope_nonneg (x):0≤envelope p hw x:=by
 induction x using Obj.induct
 exact rate_nonneg ..
private lemma envelope_one:envelope p hw 1=1:=by
 let L:=Layout.subsingle S Unit
 let T:Unit→K:=fun _=>1
 change hull (fun U=>expW w (p.val L U)) T=1
 apply le_antisymm
 · exact (hull_le (fun _=>expW_nonneg ..) _).trans_eq (by rw [p.val_one,expW_zero])
 apply (hull_glb (fun _=>expW_nonneg ..) _).2
 rintro _ ⟨I,_,U,h,rfl⟩
 have he:=congrFun h ()
 rw [Finset.sum_apply] at he
 rcases isEmpty_or_nonempty I with he' | hn
 · simp [T] at he
 obtain ⟨i, -,hi⟩:=p.ultra.finset_image_add_of_nonempty
   (fun i=>U i ()) Finset.univ_nonempty
 rw [he,show T ()=1 from rfl,map_one] at hi
 refine le_trans ?_ (Finset.single_le_sum (fun _ _=>expW_nonneg ..) (Finset.mem_univ i))
 rw [←expW_zero w]
 exact (expW_strictMono hw).monotone
   ((logBot_one.symm.trans_le (logBot_mono zero_le_one hi)).trans (p.entry_le_val ..))
private lemma envelope_bound [Finite X] (L:Layout S X) (T) (t:Obj K S):
  envelope p hw (chip L T*t)≤expW w (p.val L T)*envelope p hw t:=by
 induction t using Obj.induct
 exact rate_tmul p hw ..
section
variable {p} {hw} {q:Obj K S →* ℝ} (hq:OrbitCone (envelope p hw) q)
include hq
private lemma q_nonneg (x):0≤q x:=
 hq.nonneg (envelope_nonneg p hw) _
private lemma q_upper [Finite X] (L:Layout S X) (T):
  q (chip L T)≤expW w (p.val L T):=
 hq.bound (map_one q) (envelope_bound p hw L T)
private lemma q_eq_zero [Finite X] (L:Layout S X) (T):
   q (chip L T)=0↔T=0:=by
 constructor
 · intro h
   funext x
   have lower:expW w (logBot (v (T x)))*q 1≤1*q (chip L T):=by
    apply hq.coeff_le
    rintro t
    obtain ⟨@⟨Y,_,M,U⟩,rfl⟩:=t.exists_rep
    rw [one_mul,one_mul]
    change _*rate p w M U≤rate p w (L.prod M) (tmul T U)
    rw [←rate_smul p hw]
    exact rate_pull p hw ((M.local_const L x).prod M.local_id) (tmul T U)
   rw [map_one,mul_one,h,one_mul, ←expW_bot w,(expW_strictMono hw).le_iff_le,
    le_bot_iff,logBot_eq_bot,v.eq_zero] at lower
   exact lower
 · rintro rfl
   exact le_antisymm (by simpa [expW_bot] using q_upper hq L 0) (q_nonneg hq _)
private lemma q_smul [Finite X] (L:Layout S X) (c:K) (T):
  q (chip L (c•T))=expW w (logBot (v c))*q (chip L T):=by
 have he (t):envelope p hw (chip L (c•T)*t)=
   expW w (logBot (v c))*envelope p hw (chip L T*t):=by
  obtain ⟨@⟨Y,_,M,U⟩,rfl⟩:=t.exists_rep
  change rate p w (L.prod M) (tmul (c•T) U)=_*rate p w (L.prod M) (tmul T U)
  rw [show tmul (c•T) U=c•tmul T U from funext fun _=>mul_assoc ..,rate_smul p hw]
 apply le_antisymm (hq.le_mul fun t=>(he t).le)
 rw [←one_mul (q (chip L (c•T)))]
 exact hq.coeff_le fun t=>by rw [one_mul,he]
private lemma q_sum [Finite X] (L:Layout S X) {I:Type} [Fintype I] (T:I→X→K):
  q (chip L (∑i,T i))≤ ∑i,q (chip L (T i)):=by
 apply hq.le_sum
 intro t
 obtain ⟨@⟨Y,_,M,U⟩,rfl⟩:=t.exists_rep
 change rate p w (L.prod M) (tmul (∑i,T i) U)≤ ∑i,rate p w (L.prod M) (tmul (T i) U)
 rw [show tmul (∑i,T i) U= ∑i,tmul (T i) U by ext;simp [Finset.sum_mul]]
 exact hull_sum_le (fun _=>expW_nonneg ..) ..
private lemma q_mono [Fintype X] [Finite Y] {L:Layout S X} {M:Layout S Y} {T U}
  {f:X×Y→K} (hf:(L.prod M).Pure f) (hi: ∀i,v (f i)≤1)
  (h: ∀y,U y= ∑x,T x*f (x,y)):
  q (chip M U)≤q (chip L T):=by
 apply hq.le
 intro t
 obtain ⟨@⟨Z,_,N,V⟩,rfl⟩:=t.exists_rep
 change rate p w (M.prod N) (tmul U V)≤rate p w (L.prod N) (tmul T V)
 let e:(X×Z→K) →+(Y×Z→K):={
  toFun A yz:= ∑x,A (x,yz.2)*f (x,yz.1)
  map_zero' :=by ext;simp
  map_add' :=by intros;ext;simp [add_mul,Finset.sum_add_distrib]
 }
 rw [show tmul U V=e (tmul T V) from funext fun (y,z)=>by
  rw [tmul_apply,h,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _=>mul_right_comm ..]
 apply rate_map p hw e
 intro A
 have hl:((M.prod N).prod L).Local (L.prod M) (fun t=>(t.2,t.1.1)):=
  fun _ _ _ h=>⟨h.2,h.1.1⟩
 exact p.val_le_of_pull_contract L (fun t=>(t.2,t.1.2)) _
  (fun _ _ _ h=>⟨h.2,h.1.2⟩) (hf.pull hl) (fun _=>hi _) (fun _=>rfl)
private def minorant:FlexPrice S v where
 val L T:=scaleBot w (logBot (q (chip L T)))
 ultra:=p.ultra
 val_eq_bot:=by intros;rw [scaleBot_eq_bot,logBot_eq_bot,q_eq_zero hq]
 val_tmul L M T U:=by rw [←mul_chip,map_mul,logBot_mul,scaleBot_add]
 val_smul L c T:=by
  rw [q_smul hq,logBot_mul,scaleBot_add,expW,logBot_expBot,
   scaleBot_scaleBot,mul_inv_cancel₀ hw.ne',scaleBot_one]
 mono_kernel hf hi h:=scaleBot_mono hw.le (logBot_mono (q_nonneg hq _) (q_mono hq hf hi h))
private lemma expW_minorant [Finite X] (L:Layout S X) (T):
  expW w ((minorant hq).val L T)=q (chip L T):=by
 simp only [minorant,expW,scaleBot_scaleBot,inv_mul_cancel₀ hw.ne',
  scaleBot_one,expBot_logBot (q_nonneg hq _)]
end
theorem exists_minorant [Finite X] (L:Layout S X) (T:X→K):
   ∃m:FlexPrice S v,
    (∀{Y:Type} [Finite Y] (M:Layout S Y) (U),m.val M U≤ p.val M U)∧
    (∀{Y I:Type} [Finite Y] [Fintype I] (M:Layout S Y) (U:I→Y→K),
     m.val M (∑i,U i)≤ soft w (fun i=>m.val M (U i)))∧
    ∀b:WithBot ℝ,m.val L T<b→ ∀ᶠ n:ℕ in atTop,
     ∃(I:Type) (_:Fintype I) (U:I→(Fin n→X)→K),
      ∑i,U i= tpow T n∧soft w (fun i=>p.val (L.pow n) (U i))<n•b:=by
 have hbound: ∀x, ∃C, ∀t,envelope p hw (x*t)≤C*envelope p hw t:=by
   intro x
   induction x using Obj.induct with
   | mk r=>exact ⟨_,envelope_bound p hw r.lay r.val⟩
 obtain ⟨q,hq,hg⟩:=OrbitCone.extract (envelope_nonneg p hw) (envelope_one ..)
   hbound (chip L T)
 refine ⟨minorant hq,fun M U=> ?_,fun M U=> ?_,fun b hb=> ?_⟩
 · rw [←(expW_strictMono hw).le_iff_le,expW_minorant]
   exact q_upper hq ..
 · rw [←(expW_strictMono hw).le_iff_le,expW_soft hw]
   simp only [expW_minorant]
   exact q_sum hq ..
 rw [←(expW_strictMono hw).lt_iff_lt,expW_minorant] at hb
 filter_upwards [hg _ hb] with n hn
 have he:chip (L.pow n) (tpow T n)=chip L T^n:=(Raw.of L T).power_obj n
 rw [←expW_nsmul, ←he,envelope_chip,rate,hull] at hn
 obtain ⟨_,⟨I,_,U,hU,rfl⟩,h⟩:=exists_lt_of_csInf_lt (offers_nonempty ..) hn
 refine ⟨I,inferInstance,U,hU, ?_⟩
 rwa [←(expW_strictMono hw).lt_iff_lt,expW_soft hw]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y I:Type} [Field K] {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
 [Finite X] [Finite Y] [Fintype I] (P:Price W v)
 {L:Layout S X} {s:Finset S}
lemma direct_tags [DecidableEq Y] (hs:s.Nonempty) (hL:L.supp⊆ s)
   {M:Layout S Y} (hM:M.supp⊆ s)
   {f:I→Y} (hf: ∀a∈ s, ∀i j,M.rel a (f i) (f j)→i=j)
   (T:I→X→K):
   P.val (L.prod M) (∑i,tmul (T i) (fun y=>if y= f i then 1 else 0))=
     soft (W s) (fun i=>P.val L (T i)):=by
 rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
 · simp [P.val_tmul,P.val_delta]
 · intro a ha i j x y h hx hy
   simp at hx hy
   apply hf a ha
   rw [←hx.1, ←hy.1]
   exact h.2
lemma val_sum_le_soft (hs:s.Nonempty) (hL:L.supp⊆ s) (T:I→X→K):
  P.val L (∑i,T i)≤ soft (W s) (fun i=>P.val L (T i)):=by
 let M:=Layout.shared (Subtype.val:s→S) I
 let f (i:I):s→I:=fun _=>i
 have hM:M.supp⊆ s:=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun a=>
   (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
 rw [←P.direct_tags hs hL hM (f:=f) (fun a ha i j h=>h ⟨a,ha⟩ rfl) T]
 refine (P.val_contract_le L M _).trans_eq' ?_
 congr 1
 funext x
 simp only [Finset.sum_apply,tmul_apply]
 rw [Finset.sum_comm]
 simp
lemma val_label_soft [DecidableEq X] (hs:s.Nonempty) (hL:L.supp⊆ s)
   {f:I→X} (hf: ∀a∈ s, ∀i j,L.rel a (f i) (f j)→i=j):
   P.val L (∑i,fun x=>if x= f i then 1 else 0)=
     soft (W s) (fun _:I=>0):=by
 rw [P.direct hs hL]
 · simp [P.val_delta]
 · intro a ha i j x y h hx hy
   simp at hx hy
   apply hf a ha
   rwa [←hx, ←hy]
lemma val_shared_soft [DecidableEq S] [Nonempty I]
   (f:I→S) (X:Type) [Fintype X]:
   P.val (Layout.shared f X) (shared I X K)=
     soft (W (Finset.univ.image f)) (fun _:X=>0):=by
 let g (x:X):I→X:=fun _=>x
 have hd:shared I X K= ∑x,fun y=>if y= g x then 1 else 0:=by
   funext y
   rw [Finset.sum_apply]
   let i:I:=Classical.arbitrary I
   rw [Finset.sum_eq_single (y i)]
   · unfold shared
     have:(∀i j,y i=y j)↔y= g (y i):=
      ⟨fun h=>funext (fun _=>h ..),
       fun h i j=>(congrFun h i).trans (congrFun h j).symm⟩
     simp only [this]
   · exact fun x _ hx=>ite_eq_right (fun h=>hx (congrFun h i).symm)
   · simp
 rw [hd]
 apply P.val_label_soft (Finset.univ_nonempty.image f)
 · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i=>
     (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
 · intro a ha
   obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
   exact fun _ _ h=>h i rfl
lemma val_wire_soft [DecidableEq S] (a b:S) (X:Type) [Fintype X]:
   P.val (Layout.wire a b X) (wire X K)=
    soft (W {a,b}) (fun _:X=>0):=by
 have hd:wire X K= ∑x,fun y=>if y=(x,x) then 1 else 0:=by
   funext ⟨y,z⟩
   simp [wire,ite_and,eq_comm]
 rw [hd]
 apply P.val_label_soft (by simp)
 · exact (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (by simp))
    ((Layout.supp_atom _ _).trans (by simp)))
 · intro c hc x y h
   simp only [Finset.mem_insert,Finset.mem_singleton] at hc
   exact hc.elim h.1 h.2
lemma val_shared [DecidableEq S] [Nonempty I]
  (f:I→S) (X:Type) [Finite X] [Nonempty X]:
  P.val (Layout.shared f X) (shared I X K)=
   ↑(W (Finset.univ.image f)*Real.log (Nat.card X)):=by
 let:=Fintype.ofFinite X
 rw [P.val_shared_soft,soft_const,zero_add,Nat.card_eq_fintype_card]
lemma val_wire [DecidableEq S] (a b:S) (X:Type) [Finite X] [Nonempty X]:
  P.val (Layout.wire a b X) (wire X K)=
   ↑(W {a,b}*Real.log (Nat.card X)):=by
 let:=Fintype.ofFinite X
 rw [P.val_wire_soft,soft_const,zero_add,Nat.card_eq_fintype_card]
lemma val_sum_le (hs:s.Nonempty) (hL:L.supp⊆ s) {T:I→X→K}
  {b:WithBot ℝ} (h: ∀i,P.val L (T i)≤b):
  P.val L (∑i,T i)≤b+ ↑(W s*Real.log (Fintype.card I)):=
 (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)
lemma exists_term [Nonempty I] (hs:s.Nonempty) (hL:L.supp⊆ s)
  (T:I→X→K):
  ∃i,P.val L (∑j,T j)≤P.val L (T i)+ ↑(W s*Real.log (Fintype.card I)):=by
 obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ
  (fun j=>P.val L (T j)) Finset.univ_nonempty
 exact ⟨i,P.val_sum_le hs hL (fun j=>hi j (Finset.mem_univ _))⟩
lemma exists_term_real (hs:s.Nonempty) (hL:L.supp⊆ s)
  {T:I→X→K} (hT: ∑i,T i≠0):
  ∃i,T i≠0∧P.real L (∑j,T j)≤P.real L (T i)+W s*Real.log (Fintype.card I):=by
 have:Nonempty I:=not_isEmpty_iff.mp fun _=>hT (by simp)
 obtain ⟨i,hi⟩:=P.exists_term hs hL T
 rw [P.val_eq_real _ hT] at hi
 have hn:T i≠0:=fun h=>by simp [h] at hi
 exact ⟨i,hn,by rwa [P.val_eq_real _ hn, ←WithBot.coe_add,WithBot.coe_le_coe] at hi⟩
lemma val_add_le (hs:s.Nonempty) (hL:L.supp⊆ s) (T U:X→K):
  P.val L (T+U)≤ max (P.val L T) (P.val L U)+ ↑(W s*Real.log 2):=by
 simpa [Fin.sum_univ_succ] using
  P.val_sum_le hs hL (T:= ![T,U]) (b:=max (P.val L T) (P.val L U))
   (by intro i;fin_cases i<;> simp)
lemma val_le_of_entry_le (hs:s.Nonempty) (hL:L.supp⊆ s)
  {T:X→K} {b:WithBot ℝ} (h: ∀x,logBot (v (T x))≤b):
  P.val L T≤b+ ↑(W s*Real.log (Nat.card X)):=by
 let:=Fintype.ofFinite X
 let E (x:X):=T x•fun y=>if y=x then (1:K) else 0
 have hsum:T= ∑x,E x:=funext fun y=>by simp [E]
 rw [hsum,Nat.card_eq_fintype_card]
 refine P.val_sum_le hs hL (fun x=> ?_)
 simpa [E,P.val_smul,P.val_delta] using h x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Sheet
variable {s:Sheet}
private def num (a b c:s.Pole) (r m:ℤ) (t:s.GG):=
 s.T.psi c.u (s.lin r m t)*
 s.T.psi a.u t.1.val.up*
 s.T.psi b.u t.2.val.up
private def defect (a b c:s.Pole) (r m:ℤ) (t:s.GG):=
 s.η c (s.combine r m t)-((r:ℂ)*s.η a t.1+(m:ℂ)*s.η b t.2)
private theorem fiber_defect (a b c:s.Pole) (r m:ℤ):
  s.Fiber (r^2+1) (r*m) (r•c.u+a.u) (num a b c r m*defect a b c r m):=by
 intro t
 let g:=fun x=>(s.T.psi c.u (r•x+m•t.val.up)
  *phase ((r*m)•t.val.up) x)*s.T.psi a.u x*s.T.psi b.u t.val.up
 let z:=r•c.u+a.u+(r*m)•t.val.up
 have q:=sec_line (s:=s) (s.T.sec_psi c.u) r m t
 rw [mul_one,mul_one] at q
 have h:s.T.Sec (r^2+1) z g:=
  ((q.mul (s.T.sec_psi _)).mul_const _).adjust rfl (add_right_comm ..)
 have eq (x:s.G):g x.val.up=
   num a b c r m (x,t)*phase ((r*m)•t.val.up) x.val.up:=by
  dsimp only [num,g,lin]
  ac_rfl
 have left:=h.withZeta r (m•t.val+c.val) (fun y hy=>by
  have:s.T.psi c.u (r•y+m•t.val.up)=0:=by simpa [add_assoc]
  simp [g,this])
 have right:=(h.residue a.val (fun y hy=>by
  have:s.T.psi a.u y=0:=by simpa
  simp [g,this])).const_mul (r:ℂ)
 refine ⟨_,((left.sub right).sec (fun _=>sub_self _)).sub
  (h.const_mul ((m:ℂ)*s.η b t)),fun x=> ?_⟩
 have lin:r•pr x.val.up+(m•t.val+c.val)=
   (s.combine r m (x,t)).val+c.val:=by simp [combine,add_assoc]
 rw [s.T.withZeta_of_ne _ _ _ (lin.symm ▸ c.avoids _),lin,
  s.T.residue_eq,pr_up,ite_eq_right (a.avoids x),eq]
 simp only [Pi.mul_apply,defect,η]
 ring
private theorem quad_defect (a b c:s.Pole) (r m:ℤ):
  s.Quad (r^2+1) (m^2+1) (r*m) (r•c.u+a.u) (m•c.u+b.u)
   (num a b c r m*defect a b c r m):=by
 refine ⟨fiber_defect _ _ _ _ _,?_⟩
 have h:(num a b c r m*defect a b c r m)∘Prod.swap=
   num b a c m r*defect b a c m r:=by
  funext t;simp [num,defect,lin,combine,add_comm,mul_right_comm]
 rw [h,mul_comm]
 exact fiber_defect _ _ _ _ _
variable [Clean s]
open Series
abbrev stone (a b:s.Pole):=(crystal a).tensor (crystal b)
theorem stone_pull (a b:s.Pole) (i j):
  ((center a).tensor (center b)).Pull (i,j) id (stone a b) (i,j):=
 by
  have h:=(
   (center_pull_crystal (a:=a) (d:=i)).trans
    (pull_fst (T:=crystal b) (e:=0))).tensor
   ((center_pull_crystal (a:=b) (d:=j)).trans
    (pull_snd (S:=crystal a) (d:=0)))
  rwa [Prod.mk_add_mk,add_zero,zero_add] at h
end Sheet
theorem Fog.bint (p:Fog) (i:ℤ):p.B 0 i:=
 p.ble.mpr (p.nonarch.apply_intCast_le_one (by simp) (map_one _) p.v.map_neg)
namespace Sheet
open Series
variable {s:Sheet} [Clean s] [Full s] [Finite s.G]
theorem bead_combine (a b c:s.Pole) (r m:ℤ) {i j:ℕ}
  (hi:2*r^2+3≤ i) (hj:2*m^2+3≤j):
  (stone a b).Fr (i,j) (s.bead c∘s.combine r m):=by
 have unit (t):s.p.Tight 0 (num a b c r m t):=
  ((psi_clean c (by rw [pr_lin];exact (s.combine ..).property)).mul₀
    (psi_clean a (by rw [pr_up];exact t.1.property))).mul₀
    (psi_clean b (by rw [pr_up];exact t.2.property))
 have d:(stone a b).Fr (i,j) (defect a b c r m):=by
  refine Fr.pull (f:=defect a b c r m) ?_ (stone_pull a b i j)
  refine quad_ratio ?_ unit (quad_defect ..) ?_ (-r) m 1 (by ring)
    (by rw [neg_sq];omega) (by omega)
  · exact (((quad_line (s.T.sec_psi c.u) r m).mul (quad_left (s.T.sec_psi a.u))).mul
     (quad_right (s.T.sec_psi b.u))).adjust (by ring) (by ring) (by ring) (by abel) (by abel)
  · exact fun t=>(unit t).down.lmul ((Clean.eta _ _).sub
     (((s.p.bint r).lmul (Clean.eta _ _)).add
      ((s.p.bint m).lmul (Clean.eta _ _))))
 let f:=(r:ℂ)•(s.bead a∘Prod.fst)+(m:ℂ)•(s.bead b∘Prod.snd)
 have h:(stone a b).At 0 f:=
  (bead_at.fst.smul (s.p.bint r)).add (bead_at.snd.smul (s.p.bint m))
 rw [show s.bead c∘s.combine r m= s.p.s•defect a b c r m+f by
  funext t
  simp [defect,bead,f]
  ring]
 exact add_zero (i,j) ▸ (d.smul (s.p.ts.down.mono (by decide))).add h.fr
end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
structure Market (V S:Type) extends Tune V where
 ultra:Ultrafilter ℕ
 ρ:ℕ→ℝ
 ρpos: ∀n,0< ρ n
 ρsmall:Filter.Tendsto ρ ultra (nhds 0)
 inc:V→S
 split: ∃r,r∘inc= id
variable {V S A X Y Z K:Type} [Field K]
def Admits (v:AbsoluteValue K ℝ) (χ:K →+UnitAddCircle) (β:ℝ):Prop:=
 ∀z, ‖χ z‖ ≤exp β*v z
structure Session (P:Market V S) (K:Type) [Field K] where
 v:AbsoluteValue K ℝ
 na:Bool
 k:ℝ
 knn:0≤k
 kle:k≤P.μ
 nat:na= true→ ∀n:ℕ,v n≤1
 arch:na= false→ ∀n:ℕ,v n=n
 test: ∃χ:K →+UnitAddCircle,Admits v χ 0∧1/8< ‖χ 1‖
lemma log2pos:0<log 2:=Real.log_pos (by norm_num)
def bits (X:Type):ℕ:=Nat.clog 2 (Nat.card X)
def fmt (X:Type):ℝ:=log (Nat.card X)
lemma card_le_bits (X:Type) [Fintype X]:Fintype.card X≤2^bits X:=by
 rw [←Nat.card_eq_fintype_card]
 exact Nat.le_pow_clog (by decide) _
lemma fmt_nonneg (X:Type):0≤ fmt X:=by
 unfold fmt
 rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
 · simp [h]
 exact Real.log_nonneg (Nat.one_le_cast.mpr h)
lemma bits_le (X:Type):(bits X:ℝ)*log 2≤2*fmt X:=by
 rcases le_or_gt (Nat.card X) 1 with hx | hx
 · have:bits X≤0:=(Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa)
   rw [Nat.eq_zero_of_le_zero this,Nat.cast_zero,zero_mul]
   exact mul_nonneg (by norm_num) (fmt_nonneg X)
 have hlo:log 2≤ fmt X:=Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤Nat.card X from hx))
 let b:= ⌈fmt X/log 2⌉₊
 have he:fmt X≤b*log 2:=(div_le_iff₀ log2pos).mp (Nat.le_ceil _)
 have h:=Real.exp_le_exp.mpr he
 rw [fmt,Real.exp_log (Nat.cast_pos.mpr (by omega)),Real.exp_nat_mul,Real.exp_log (by norm_num)] at h
 have:bits X≤b:=(Nat.clog_le_iff_le_pow (by decide)).mpr (by exact_mod_cast h)
 have hceil:(b:ℝ)< fmt X/log 2+1:=
   Nat.ceil_lt_add_one (div_nonneg (fmt_nonneg X) log2pos.le)
 have ub:=mul_lt_mul_of_pos_right hceil log2pos
 rw [add_mul,div_mul_cancel₀ _ log2pos.ne',one_mul] at ub
 exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr this) log2pos.le).trans (by linarith only [ub,hlo])
lemma nonempty_tensor {T:X→K} (h:T≠0):Nonempty X:=by
 by_contra! hempty;exact h (Subsingleton.elim ..)
variable {P:Market V S}
namespace Session
variable (s:Session P K)
def ht (T:X→K):ℝ:=log (⨆ x,s.v (T x))
lemma ht_spec [Finite X] {T:X→K} (h:T≠0):
  (∀x,s.v (T x)≤exp (s.ht T))∧
   ∃x,T x≠0∧s.v (T x)=exp (s.ht T):=by
 have:=nonempty_tensor h
 obtain ⟨x,hx⟩:=Finite.exists_max (fun x=>s.v (T x))
 obtain ⟨y,hy⟩: ∃y,T y≠0:=Function.ne_iff.mp h
 have hp:0< s.v (T x):=(s.v.pos hy).trans_le (hx y)
 have he:(⨆ y,s.v (T y))= s.v (T x):=
  le_antisymm (ciSup_le hx) (le_ciSup (Set.finite_range (fun x=>s.v (T x))).bddAbove x)
 rw [ht,he,Real.exp_log hp]
 exact ⟨hx,x,fun h=>by simp [h] at hp,rfl⟩
end Session
def reply [Fintype X] (g:A×X→ℕ) (χ:K →+UnitAddCircle)
  (T:X→K) (a:A):UnitAddCircle:=
 ∑x,g (a,x)• χ (T x)
lemma Box.descend (P:Market V S) {M:Layout V A} {g}
  (h:Box (M.map P.inc) g):Box M g:=by
 obtain ⟨r,hr⟩:=P.split
 refine ⟨?_,h.2⟩
 simpa [←Layout.map_comp,hr,Layout.map_id] using h.1.map r
namespace Session
variable [Fintype X]
def Good (s:Session P K) (L:Layout S X) (T:X→K) (b:ℝ):Prop:=
 ∀ ⦃A:Type⦄ (M:Layout V A) {g},Box ((M.map P.inc).prod L) g→
  ∀{χ β},Admits s.v χ β→ ∀τ,
   P.Serves M (reply g χ T) τ (b+P.μ* τ*log 2+s.k* β)
def q (s:Session P K) (L:Layout S X) (T:X→K):ℝ:=
 sInf {b | s.Good L T b}
end Session
lemma Admits.mul {v:AbsoluteValue K ℝ} {χ β} (h:Admits v χ β)
  {z:K} {r:ℝ} (hz:v z≤exp r):
  Admits v (χ.comp (AddMonoidHom.mulLeft z)) (β+r):=by
 intro w
 refine (h (z*w)).trans ?_
 rw [map_mul,Real.exp_add]
 rw [←mul_assoc]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le) (v.nonneg _)
lemma box_eq [Finite Y] [DecidableEq Y] {L:Layout S X} {M:Layout S Y} {f g}
   (hf:L.Local M f) (hg:L.Local M g):
   Box L (fun x=>if f x= g x then 1 else 0):=
 ⟨Layout.pure_eq hf hg,fun _=>by dsimp;split<;>decide⟩
namespace Session
variable [Fintype X] {s:Session P K} {L:Layout S X} {T:X→K} {b:ℝ}
lemma Good.lower (h:s.Good L T b) (ht:T≠0):
   s.k*s.ht T-P.μ*3*log 2≤b:=by
 classical
 obtain ⟨χ,hχ,h1⟩:=s.test
 obtain ⟨x,hx,e⟩:=(s.ht_spec ht).2
 have hz:s.v (T x)⁻¹≤exp (-s.ht T):=by rw [map_inv₀,e,Real.exp_neg]
 let g (a:P.Y×X):=if x=a.2 then (1:ℕ) else 0
 have hb:Box ((P.L.map P.inc).prod L) g:=
   box_eq (M:=L) (fun _ _ _ _=>Layout.refl ..) (fun _ _ _ h=>h.2)
 rcases h P.L hb (hχ.mul hz) 3 with tiny | ⟨n,c,_⟩
 · have:=tiny P.hits.choose
   simp [reply,g,ite_smul,hx] at this
   norm_num [err] at this
   linarith only [h1,this]
 push_cast at c
 linarith only [c,mul_nonneg P.mpos.le (Nat.cast_nonneg (α:=ℝ) n)]
lemma Good.bound (h:s.Good L T b) (ht:T≠0):s.q L T≤b:=
 csInf_le ⟨_,fun _ hb=>Good.lower hb ht⟩ h
lemma fee {A:Type} {M:Layout V A} {g χ β} {τ:ℕ} (ht:T≠0)
   (hg:Box ((M.map P.inc).prod L) g) (hχ:Admits s.v χ β)
   (h: ¬Tiny (reply g χ T) τ):
   0≤ s.ht T+ β+ τ*log 2+fmt X:=by
 by_contra! hh
 apply h
 intro a
 refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (exp (β+s.ht T)) ?_).trans ?_)
 · intro x _
   have hp: ‖χ (T x)‖ ≤exp (β+s.ht T):=by
     rw [Real.exp_add]
     exact (hχ _).trans (mul_le_mul_of_nonneg_left ((s.ht_spec ht).1 x) (Real.exp_pos _).le)
   have:=hg.2 (a,x)
   interval_cases g (a,x)
   · simpa using (Real.exp_pos (β+s.ht T)).le
   · simpa
 · have:=nonempty_tensor ht
   have H:=Real.exp_le_exp.mpr (show fmt X+(β+s.ht T)≤ -(τ*log 2) from by linarith only [hh])
   rw [Finset.card_univ,nsmul_eq_mul]
   rwa [Real.exp_add,fmt,Nat.card_eq_fintype_card,Real.exp_log (by positivity),Real.exp_neg,
     Real.exp_nat_mul,Real.exp_log (by norm_num)] at H
variable [Fintype V] [Nonempty V]
lemma direct {M:Layout V A} {g} (hg:Box ((M.map P.inc).prod L) g)
  (χ:K →+UnitAddCircle) (T:X→K) (τ):
  P.Serves M (reply g χ T) τ (P.m*P.c*bits X):=by
 unfold reply
 rw [←zero_add (_*_*_)]
 refine Tune.serves_sum (card_le_bits _) (fun x=> ?_)
 have hf:(M.map P.inc).Local ((M.map P.inc).prod L) (fun a=>(a,x)):=
  fun _ _ _ h=>⟨h,Layout.refl ..⟩
 exact P.serves_box ((hg.pull hf).descend P) _ _
variable (s L)
lemma direct_good (ht:T≠0):
   s.Good L T (P.m*P.c*bits X+s.k*(s.ht T+fmt X)):=by
 intro A M g hg χ β hχ τ
 by_cases h:Tiny (reply g χ T) τ
 · exact .inl h
 refine (direct hg χ T τ).mono ?_
 have f:=mul_nonneg s.knn (fee ht hg hχ h)
 have k:=mul_le_mul_of_nonneg_right s.kle
   (mul_nonneg (Nat.cast_nonneg (α:=ℝ) τ) log2pos.le)
 linarith only [f,k]
lemma good (ht:T≠0):s.Good L T (s.q L T):=by
 intro A M g hg χ β hχ τ
 refine Tune.serves_limit (fun b hb=> ?_)
 have h:s.q L T<b-s.k* β-P.μ* τ*log 2:=by linarith only [hb]
 have hne:{a | s.Good L T a}.Nonempty:=⟨_,s.direct_good L ht⟩
 obtain ⟨a,ha,ha'⟩:=exists_lt_of_csInf_lt hne h
 change s.Good L T a at ha
 exact (ha M hg hχ τ).mono (by linarith only [ha'])
end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S K X Y Z:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
namespace ColumnBound
variable [Fintype Y] {c d:ℝ} {f:Y→K}
@[simp] lemma true_iff:ColumnBound v true c f↔ ∀y,v (f y)≤c:=Iff.rfl
@[simp] lemma false_iff:ColumnBound v false c f↔ ∑y,v (f y)≤c:=Iff.rfl
lemma mono (h:ColumnBound v na c f) (hle:c≤d):ColumnBound v na d f:=by
 cases na with
 | false=>exact false_iff.mpr ((false_iff.mp h).trans hle)
 | true=>exact true_iff.mpr fun y=>(true_iff.mp h y).trans hle
lemma of_sum (h: ∑y,v (f y)≤c):ColumnBound v na c f:=by
 cases na with
 | false=>exact false_iff.mpr h
 | true=>
  exact true_iff.mpr fun y=>
   (Finset.single_le_sum (f:=fun y=>v (f y))
    (fun _ _=>v.nonneg _) (Finset.mem_univ y)).trans h
lemma of_single (hc:0≤c) (h: ∀y,v (f y)≤c)
   (hu: ∀y z,f y≠0→f z≠0→y=z):
   ColumnBound v na c f:=by
 apply of_sum
 by_cases hall: ∀y,f y=0
 · simpa [hall]
 push Not at hall
 obtain ⟨y,hy⟩:=hall
 rw [Finset.sum_eq_single y]
 · exact h y
 · intro z _ ne
   rw [show f z=0 by by_contra hz;exact ne (hu z y hz hy),map_zero]
 · simp
end ColumnBound
namespace QPrice
open scoped Classical
variable (P:QPrice S v na k)
section
variable [Finite X] [Finite Y]
@[simp]
lemma val_zero (L:Layout S X):P.val L 0= ⊥ :=P.val_eq_bot.mpr rfl
@[simp]
lemma real_zero (L:Layout S X):P.real L 0=0:=by simp [real]
lemma val_eq_real (L:Layout S X) {T:X→K} (hT:T≠0):
   P.val L T= ↑(P.real L T):=by
 unfold real
 have h:P.val L T≠ ⊥ :=P.val_eq_bot.not.mpr hT
 cases e:P.val L T
 · exact (h e).elim
 · rfl
lemma val_le_real (L:Layout S X) (T):P.val L T≤ ↑(P.real L T):=by
 rcases eq_or_ne T 0 with rfl | h
 · simp
 rw [P.val_eq_real L h]
lemma val_le_of_pull_mul {L:Layout S X} {M:Layout S Y} {T:X→K} {U:Y→K}
   {f:Y→X} {g:Y→K}
   (hf:M.Local L f) (hinj:Function.Injective f) (hg:M.Pure g) (hi: ∀y,v (g y)≤1)
   (h: ∀y,U y=T (f y)*g y):
   P.val M U≤P.val L T:=by
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite Y
 refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
   (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
 · intro x
   refine ColumnBound.of_single zero_le_one ?_ ?_
   · intro y
     by_cases hxy:x= f y<;> simp [hxy,hi]
   · intro y z hy hz
     have ey:x= f y:=by by_contra hn;simp [hn] at hy
     have ez:x= f z:=by by_contra hn;simp [hn] at hz
     exact hinj (ey.symm.trans ez)
 · intro y
   simp [h]
lemma val_le_of_pull {L:Layout S X} {M:Layout S Y} {T:X→K} {U:Y→K}
  {f:Y→X}
  (hf:M.Local L f) (hinj:Function.Injective f)
  (h: ∀y,U y=T (f y)):P.val M U≤P.val L T:=
 P.val_le_of_pull_mul hf hinj (M.pure_const 1) (by simp) (by simpa)
lemma val_pull_le {L:Layout S X} {M:Layout S Y} (T:X→K)
  {f:Y→X} (hf:M.Local L f) (hinj:Function.Injective f):
  P.val M (T∘f)≤P.val L T:=
 P.val_le_of_pull hf hinj fun _=>rfl
lemma val_equiv {L:Layout S X} {M:Layout S Y} {T:X→K} {U:Y→K} (e:X≃Y)
  (he:L.Local M e) (h: ∀x,T x=U (e x)):
  P.val L T=P.val M U:=
 le_antisymm (P.val_le_of_pull he e.injective h)
  (P.val_le_of_pull he.symm e.symm.injective fun y=>by rw [h,e.apply_symm_apply])
lemma val_comap (L:Layout S X) (T) (e:Y≃X):
  P.val (L.comap e) (T∘e)=P.val L T:=
 P.val_equiv e (L.local_comap e) (fun _=>rfl)
lemma real_comap (L:Layout S X) (T) (e:Y≃X):
 P.real (L.comap e) (T∘e)=P.real L T:=by rw [real,val_comap];rfl
end
lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
  {L:Layout S X} {M:Layout S Y} {T:X→K} {U:Y→K} {f:X→Y}
  (hf:L.Local M f) (h: ∀y,U y= ∑x,if f x=y then T x else 0):
  P.val M U≤P.val L T:=by
 let:=Fintype.ofFinite Y
 exact P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
  (by intro x;apply ColumnBound.of_sum;simp) (by simp [h])
lemma val_contract_le [Finite X] [Fintype Y]
  (L:Layout S X) (M:Layout S Y) (T:X×Y→K):
  P.val L (fun x=> ∑y,T (x,y))≤P.val (L.prod M) T:=by
 let:=Fintype.ofFinite X
 refine P.val_le_of_push (L.local_fst M) (fun x=> ?_)
 rw [Fintype.sum_prod_type,Finset.sum_comm
  (s:=Finset.univ (α:=X))]
 simp
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
  {L:Layout S X} {M:Layout S Y} (N:Layout S Z) {T:X→K} {U:Y→K}
  (f:Y×Z→X) (g:Y×Z→K)
  (hf:(M.prod N).Local L f) (hinj:Function.Injective f)
  (hg:(M.prod N).Pure g) (hi: ∀i,v (g i)≤1)
  (h: ∀y,U y= ∑z,T (f (y,z))*g (y,z)):
  P.val M U≤P.val L T:=by
 rw [funext h]
 exact (P.val_contract_le M N (fun i=>T (f i)*g i)).trans
  (P.val_le_of_pull_mul hf hinj hg hi fun _=>rfl)
section
variable [Finite X]
lemma val_one (L:Layout S X) [Nonempty X] [Subsingleton X]:
  P.val L (fun _=>1)=0:=by
 let T:X→K:=fun _=>1
 change P.val L T=0
 have hT:T≠0:=fun h=>one_ne_zero (congrFun h (Classical.arbitrary X))
 have h:P.val (L.prod L) (tmul T T)=P.val L T:=
  le_antisymm
   (P.val_le_of_pull (L.local_fst L) (fun _ _ _=>Subsingleton.elim ..) fun _=>mul_one _)
   (P.val_le_of_pull (L.local_id.prod L.local_id)
    (fun _ _ _=>Subsingleton.elim ..) fun _=>(mul_one _).symm)
 rw [P.val_tmul,P.val_eq_real L hT, ←WithBot.coe_add,WithBot.coe_eq_coe] at h
 rw [P.val_eq_real L hT,add_eq_left.mp h]
 rfl
lemma val_const (L:Layout S X) (c:K) [Nonempty X] [Subsingleton X]:
  P.val L (fun _=>c)= scaleBot k (logBot (v c)):=by
 rw [show (fun _:X=>c)=c•fun _=>(1:K) from funext fun _=>(mul_one _).symm,
  P.val_smul,P.val_one,add_zero]
lemma entry_le_val (L:Layout S X) (T:X→K) (x:X):
  scaleBot k (logBot (v (T x)))≤P.val L T:=by
 rw [←P.val_const (Layout.subsingle S Unit)]
 exact P.val_pull_le T ((Layout.subsingle S Unit).local_const L x)
  (fun _ _ _=>Subsingleton.elim ..)
lemma val_delta_mul [DecidableEq X] (L:Layout S X) (x:X) (c:K):
  P.val L (fun y=>if y=x then c else 0)= scaleBot k (logBot (v c)):=
 le_antisymm (by
  let U:=Layout.subsingle S Unit
  rw [←P.val_const U]
  exact P.val_le_of_push (U.local_const L x) (by simp [eq_comm]))
  (by simpa using P.entry_le_val L (fun y=>if y=x then c else 0) x)
lemma val_delta [DecidableEq X] (L:Layout S X) (x:X):
  P.val L (fun y=>if y=x then 1 else 0)=0:=by
 rw [P.val_delta_mul]
 simp [scaleBot,logBot]
end
lemma val_tpi {I:Type} [Fintype I] {A:I→Type} [∀i,Finite (A i)]
   (L: ∀i,Layout S (A i)) (T):
   P.val (Layout.pi L) (tpi T)= ∑i,P.val (L i) (T i):=by
 rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
 · rw [Fintype.sum_empty]
   rw [show tpi T= fun _=>1 from funext (fun x=>Fintype.prod_empty _)]
   exact P.val_one _
 rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
   ←val_tpi (fun j:{j // j≠i}=>L j) (fun j=>T j),
   ←P.val_tmul]
 refine P.val_equiv (Equiv.piSplitAt i A)
   (fun _ _ _ h=>⟨h i,fun j=>h j⟩)
   (fun x=>Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x:=i) (· rfl)
lemma val_tpow [Finite X] (L:Layout S X) (T) (n:ℕ):
  P.val (L.pow n) (tpow T n)=n•P.val L T:=by
 simp [Layout.pow,tpow,val_tpi]
lemma real_tmul [Finite X] [Finite Y] (L:Layout S X) (M:Layout S Y)
  {T U} (hT:T≠0) (hU:U≠0):
  P.real (L.prod M) (tmul T U)=P.real L T+P.real M U:=by
 have h:=P.val_tmul L M T U
 rwa [P.val_eq_real _ (tmul_ne_zero hT hU),P.val_eq_real _ hT,P.val_eq_real _ hU,
  ←WithBot.coe_add,WithBot.coe_eq_coe] at h
lemma real_tpi {I:Type} [Fintype I] {A:I→Type} [∀i,Finite (A i)]
  (L: ∀i,Layout S (A i)) {T: ∀i,A i→K} (hT: ∀i,T i≠0):
  P.real (Layout.pi L) (tpi T)= ∑i,P.real (L i) (T i):=by
 apply WithBot.coe_eq_coe.mp
 rw [←P.val_eq_real _ (tpi_ne_zero hT),P.val_tpi,WithBot.coe_sum]
 exact Finset.sum_congr rfl (fun i _=>P.val_eq_real _ (hT i))
end QPrice
end OAI.NumberTheory.RankCircuits
end
end
section
namespace OAI.NumberTheory.RankCircuits.Scene
def ModularPrices (S:Scene):Prop:=
 ∀s:Finset S.Site, ∃d,Modular.Distances s d∧
  ∀(x y:s) (r:ℝ),Step x.val y.val r→d x y=r
end OAI.NumberTheory.RankCircuits.Scene
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y:Type} {W:Finset S→ℝ} {L:Layout S X} {M:Layout S Y}
 {w w' :X→ℝ} {T:X→K}
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
namespace SameHist
variable {x y z:I→X}
lemma refl (L:Layout S X) (x:I→X):L.SameHist x x:=
 fun s=>⟨.refl _,fun i=>L.refl s (x i)⟩
lemma symm (h:L.SameHist x y):L.SameHist y x:=fun s=>by
 obtain ⟨e,he⟩:=h s
 exact ⟨e.symm,fun i=>L.symm (by simpa using he (e.symm i))⟩
lemma trans (h:L.SameHist x y) (h' :L.SameHist y z):L.SameHist x z:=fun s=>by
 obtain ⟨e,he⟩:=h s
 obtain ⟨f,hf⟩:=h' s
 exact ⟨e.trans f,fun i=>L.trans (he i) (hf _)⟩
lemma of_map {f:S→S'} (h:(L.map f).SameHist x y):L.SameHist x y:=fun s=>by
 obtain ⟨e,he⟩:=h (f s)
 exact ⟨e,fun i=>he i s rfl⟩
lemma push {f:X→Y} (h:L.SameHist x y) (hf:L.Local M f):
  M.SameHist (fun i=>f (x i)) (fun i=>f (y i)):=fun s=>by
 obtain ⟨e,he⟩:=h s
 exact ⟨e,fun i=>hf s (he i)⟩
end SameHist
namespace IsScore
lemma const (L:Layout S X) (c:ℝ):L.IsScore (fun _=>c):=
 fun _ _ _ _ _=>rfl
lemma add (h:L.IsScore w) (h' :L.IsScore w'):
  L.IsScore (fun x=>w x+w' x):=fun _ _ _ _ e=>by
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h e,h' e]
lemma sub (h:L.IsScore w) (h' :L.IsScore w'):
  L.IsScore (fun x=>w x-w' x):=fun _ _ _ _ e=>by
 rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,h e,h' e]
lemma neg (h:L.IsScore w):L.IsScore (fun x=> -w x):=fun _ _ _ _ e=>by
 rw [Finset.sum_neg_distrib,Finset.sum_neg_distrib,h e]
lemma const_mul (h:L.IsScore w) (c:ℝ):L.IsScore (fun x=>c*w x):=fun _ _ _ _ e=>by
 rw [←Finset.mul_sum, ←Finset.mul_sum,h e]
lemma sum {J:Type*} {w:J→X→ℝ} {s:Finset J} (h: ∀j∈ s,L.IsScore (w j)):
  L.IsScore (fun x=> ∑j∈ s,w j x):=fun _ _ _ _ e=>
 Finset.sum_comm.trans ((Finset.sum_congr rfl fun j hj=>h j hj e).trans Finset.sum_comm)
lemma pull {f:Y→X} (h:L.IsScore w) (hf:M.Local L f):
 M.IsScore (fun y=>w (f y)):=fun _ _ _ _ e=>h (e.push hf)
lemma map (h:L.IsScore w) (f:S→S'):
 (L.map f).IsScore w:=fun _ _ _ _ e=>h e.of_map
end IsScore
lemma At.isScore {s:S} (h:L.At s w):L.IsScore w:=fun _ _ _ _ e=>by
 obtain ⟨σ,hσ⟩:=e s
 exact Fintype.sum_equiv σ _ _ fun i=>h _ _ (hσ i)
lemma isScore_atom (s:S) (w:X→ℝ):(atom s X).IsScore w:=
 (at_atom s w).isScore
lemma Pure.prod_of_sameHist [Fintype I] [CommMonoid K] (h:L.Pure T)
  {x y:I→X} (e:L.SameHist x y):
  ∏i,T (x i)= ∏i,T (y i):=by
 obtain ⟨s,c,f,hf,he⟩:=h
 simp only [he,Finset.prod_mul_distrib]
 congr 1
 refine Finset.prod_comm.trans ((Finset.prod_congr rfl ?_).trans Finset.prod_comm)
 intro i _
 obtain ⟨σ,hσ⟩:=e i
 exact Fintype.prod_equiv σ _ _ fun j=>hf i _ _ (hσ j)
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.RankCircuits.ScoreSector.Trial
lemma len_pos (t:Trial L):0< t.len:=Fintype.card_pos
lemma cast_len_pos (t:Trial L):0<(t.len:ℝ):=by exact_mod_cast t.len_pos
lemma local_word (t:Trial L):
 t.M.Local (Layout.pi fun _=>L) t.word:=fun _ _ _ h i=>t.loc i _ h
variable {t:Trial L}
lemma Hist.flat (h:t.Hist) (hw:L.IsScore w):t.Flat w:=
 fun a b=>hw (h a b)
lemma flat_const (t:Trial L) (c:ℝ):t.Flat (fun _=>c):=
 fun _ _=>rfl
lemma score_const (t:Trial L) (c:ℝ) (a:t.A):
 t.score (fun _=>c) a= t.len*c:=by simp [score,len]
lemma score_add (t:Trial L) (w w' :X→ℝ) (a:t.A):
  t.score (fun x=>w x+w' x) a= t.score w a+t.score w' a:=
 Finset.sum_add_distrib
lemma Flat.add (h:t.Flat w) (h' :t.Flat w'):t.Flat (fun x=>w x+w' x):=
 fun a b=>by rw [score_add,score_add,h a b,h' a b]
lemma Hist.read_eq [CommMonoid K] (h:t.Hist) (hT:L.Pure T) (a b:t.A):
 t.read T a= t.read T b:=hT.prod_of_sameHist (h a b)
lemma read_ne_zero_iff [Field K] {a:t.A}:
 t.read T a≠0↔ ∀i,T (t.word a i)≠0:=by simp [read,Finset.prod_ne_zero_iff]
def push (t:Trial L) {f:X→Y} (hf:L.Local M f):Trial M where
 I:=t.I
 A:=t.A
 M:=t.M
 word a i:=f (t.word a i)
 loc i:=hf.comp (t.loc i)
lemma Hist.push (h:t.Hist) {f:X→Y} (hf:L.Local M f):
 (t.push hf).Hist:=fun a b=>(h a b).push hf
def single [Finite X] (L:Layout S X):Trial L where
 I:=Unit
 A:=X
 M:=L
 word a _:=a
 loc _:=L.local_id
section
variable [Finite X]
lemma len_single (L:Layout S X):(single L).len=1:=by change Fintype.card Unit=1;exact Fintype.card_unique
lemma score_single (L:Layout S X) (w:X→ℝ):
 (single L).score w=w:=by funext a;change (∑_:Unit,w a)=w a;simp
lemma read_single [CommMonoid K] (L:Layout S X) (T:X→K):
 (single L).read T=T:=by funext a;change (∏_:Unit,T a)=T a;simp
lemma payoff_single [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
  (L:Layout S X) (w:X→ℝ) (T:X→K) (x:X):
  (single L).payoff P w T x=P.real L T+w x:=by
 unfold Trial.payoff
 simp only [score_single,read_single,len_single,Nat.cast_one,div_one]
 rfl
end
end OAI.NumberTheory.RankCircuits.ScoreSector.Trial
variable [Field K] {v:AbsoluteValue K ℝ}
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable (P:Price W v)
lemma sector_le {r:EReal}
  (h: ∀t:Trial L,t.Flat w→ ∀a,t.read T a≠0→ ↑(t.payoff P w T a)≤r):
  P.sector L w T≤r:=by
 unfold sector
 exact iSup_le fun t=>iSup_le fun ht=>iSup_le fun a=>iSup_le (h t ht a)
lemma payoff_le_sector {t:Trial L} {a:t.A} (ht:t.Flat w) (ha:t.read T a≠0):
  (t.payoff P w T a:EReal)≤P.sector L w T:=by
 unfold sector
 exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le a (le_iSup_of_le ha le_rfl)))
lemma sector_zero_tensor (L:Layout S X) (w:X→ℝ):
  P.sector L w 0= ⊥ :=by
 refine le_bot_iff.mp (P.sector_le fun t _ _ ha=>False.elim ?_)
 exact read_ne_zero_iff.mp ha (Classical.arbitrary t.I) rfl
lemma sector_le_of_pull {U:Y→K} {u:Y→ℝ} {f:Y→X}
  (hf:M.Local L f) (hT: ∀y,U y=T (f y)) (hw: ∀y,u y=w (f y)):
  P.sector M u U≤P.sector L w T:=by
 rw [show U=_ from funext hT,show u=_ from funext hw]
 exact P.sector_le fun t ht _ ha=>P.payoff_le_sector (t:=t.push hf) ht ha
lemma sector_pull_le (w:X→ℝ) (T:X→K) {f:Y→X} (hf:M.Local L f):
  P.sector M (fun y=>w (f y)) (fun y=>T (f y))≤P.sector L w T:=
 P.sector_le_of_pull hf (fun _=>rfl) (fun _=>rfl)
lemma sector_equiv {U:Y→K} {u:Y→ℝ} (e:X≃Y) (he:L.Local M e)
  (hT: ∀x,T x=U (e x)) (hw: ∀x,w x=u (e x)):
  P.sector L w T=P.sector M u U:=
 le_antisymm (P.sector_le_of_pull he hT hw) <|
  P.sector_le_of_pull he.symm (fun _=>by rw [hT,e.apply_symm_apply])
   (fun _=>by rw [hw,e.apply_symm_apply])
lemma sector_comap (L:Layout S X) (w:X→ℝ) (T:X→K) (e:Y≃X):
  P.sector (L.comap e) (fun y=>w (e y)) (fun y=>T (e y))=P.sector L w T:=
 P.sector_equiv e (L.local_comap e) (fun _=>rfl) (fun _=>rfl)
lemma sector_const_score [Finite X] (L:Layout S X) (c:ℝ) (hT:T≠0):
   P.sector L (fun _=>c) T= ↑(P.real L T+c):=by
 apply le_antisymm
 · refine P.sector_le fun t _ a ha=>EReal.coe_le_coe_iff.mpr ?_
   have h:=P.val_le_of_pull (T:=tpi fun _=>T) (U:=t.read T)
    t.local_word (fun _=>rfl)
   rw [P.val_eq_real _ (fun e=>ha (congrFun e a)),P.val_tpi] at h
   simp only [P.val_eq_real _ hT] at h
   rw [←WithBot.coe_sum,WithBot.coe_le_coe,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul, ←len] at h
   rw [payoff,score_const,div_le_iff₀ t.cast_len_pos,mul_comm (_+_),mul_add]
   gcongr
 · obtain ⟨x,hx⟩:=Function.ne_iff.mp hT
   rw [←payoff_single P L (fun _=>c) T x]
   exact P.payoff_le_sector (flat_const _ _) (by rw [read_single];exact hx)
lemma sector_zero_score [Finite X] (L:Layout S X) (hT:T≠0):
 P.sector L (fun _=>0) T= ↑(P.real L T):=by rw [P.sector_const_score L _ hT,add_zero]
lemma entry_le_sector (L:Layout S X) (w:X→ℝ) {x:X} (hx:T x≠0):
  (Real.log (v (T x))+w x:ℝ)≤P.sector L w T:=by
 let N:=Layout.subsingle S Unit
 let D:Unit→K:=fun _=>T x
 have hd:D≠0:=fun e=>hx (congrFun e ())
 have h:=P.val_const N (T x)
 rw [P.val_eq_real _ hd,logBot,ite_eq_right ((map_ne_zero v).mpr hx),WithBot.coe_eq_coe] at h
 rw [←h, ←P.sector_const_score N _ hd]
 exact P.sector_pull_le _ _ (N.local_const L x)
lemma sector_eq_bot:
  P.sector L w T= ⊥ ↔T=0:=by
 refine ⟨fun he=> ?_,fun h=>h ▸ P.sector_zero_tensor L w⟩
 by_contra h
 obtain ⟨x,hx⟩:=Function.ne_iff.mp h
 exact EReal.coe_ne_bot _ (le_bot_iff.mp ((P.entry_le_sector L w hx).trans_eq he))
lemma sector_add_const (L:Layout S X) (w:X→ℝ) (c:ℝ) (T:X→K):
  P.sector L (fun x=>w x+c) T=P.sector L w T+c:=by
 have hh (w:X→ℝ) (c:ℝ):
   P.sector L (fun x=>w x+c) T≤P.sector L w T+c:=by
  refine P.sector_le fun t ht a ha=> ?_
  have hw:t.Flat w:=fun a b=>by
   simpa only [score_add,score_const,add_left_inj] using ht a b
  refine le_trans ?_ (add_le_add (P.payoff_le_sector hw ha) le_rfl)
  rw [←EReal.coe_add,EReal.coe_le_coe_iff,payoff,payoff,score_add,score_const, ←add_assoc,
   (add_div),mul_comm _ c,mul_div_cancel_right₀ c t.cast_len_pos.ne']
 refine le_antisymm (hh w c) ?_
 have h:=add_le_add (hh (fun x=>w x+c) (-c)) (le_refl (c:EReal))
 rwa [add_assoc, ←EReal.coe_add,neg_add_cancel,EReal.coe_zero,add_zero,
  show (fun x=>w x+c+ -c)=w from funext fun _=>by simp] at h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S I K X Y:Type} {L:Layout S X}
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
def Rectangle (L:Layout S X) (s:Set X):Prop:=
 s.Nonempty→ ∀x,(∀a, ∃y∈ s,L.rel a x y)→x∈ s
namespace Rectangle
variable {s:Set X}
def layout (h:L.Rectangle s):Layout S s where
 rel a x y:=L.rel a x y
 equivalence _:=⟨fun _=>L.refl _ _,fun h=>L.symm h,fun h g=>L.trans h g⟩
 separate g:=Subtype.ext (L.separate g)
 glue x f:=by
  obtain ⟨y,hy⟩:=L.glue x (fun a=>f a)
  exact ⟨⟨y,h ⟨x,x.property⟩ y (fun a=>⟨f a,(f a).property,hy a⟩)⟩,hy⟩
lemma local_val (h:L.Rectangle s):h.layout.Local L Subtype.val:=fun _ _ _=>id
lemma supp_subset (h:L.Rectangle s):h.layout.supp⊆L.supp:=
 fun _ ⟨x,y,hxy⟩=>⟨x,y,hxy⟩
end Rectangle
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
variable [Field K] {v:AbsoluteValue K ℝ} [Finite X] (P:FlexPrice S v) {s:Set X}
lemma val_rectangle (h:L.Rectangle s) (T:X→K):
   P.val h.layout (fun x=>T x)=P.val L (s.indicator T):=by
 apply le_antisymm
 · exact P.val_le_of_pull h.local_val fun x=>(Set.indicator_of_mem x.property _).symm
 · let:=Fintype.ofFinite s
   refine P.val_le_of_push h.local_val fun x=> ?_
   by_cases hx:x∈ s
   · rw [Set.indicator_of_mem hx,Finset.sum_eq_single (⟨x,hx⟩:s)]
     · simp
     · exact fun _ _ ne=>ite_eq_right fun e=>ne (Subtype.ext e)
     · simp
   · rw [Set.indicator_of_notMem hx]
     symm
     apply Finset.sum_eq_zero
     intro y _
     exact ite_eq_right fun (e: ↑y=x)=>hx (e ▸ y.property)
lemma real_rectangle (h:L.Rectangle s) (T:X→K):
  P.real h.layout (fun x=>T x)=P.real L (s.indicator T):=by
 rw [real,val_rectangle];rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end
end
