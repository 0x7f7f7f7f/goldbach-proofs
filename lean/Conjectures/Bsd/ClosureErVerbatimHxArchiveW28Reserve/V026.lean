import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V026B
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 -/
namespace OAI.NumberTheory.RankCircuits
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA (Hy Arr ProdObj)
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→PMuch
noncomputable section
-- OAI.NumberTheory.RankCircuits.EC.Zeta
-- Reused from ClosureDotPort02.HwThetaZeta.
-- OAI.NumberTheory.RankCircuits.EC.Fourier
-- Reused from ClosureDotPort02.HwThetaFourier.
-- OAI.NumberTheory.RankCircuits.EC.RR
namespace EC
open Filter Function Module
namespace Theta
variable (T:Theta) {d:ℤ}
def sample (d:ℤ) (z:Z) {ι:Type*} (u:ι→Z):
  T.space d z→ₗ[ℂ] (ι→ℂ) where
 toFun f i:=f.val (u i)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma sample_apply {z} {ι:Type*} {u:ι→Z} (f:T.space d z) (i):
  T.sample d z u f i=f.val (u i):=rfl
instance (d z):FiniteDimensional ℂ (T.space d z):=by
 have ⟨s,hs⟩:=Infinite.exists_subset_card_eq Pt (d.toNat+1)
 refine FiniteDimensional.of_injective (T.sample d z (λ p:s ↦ p.val.up)) ?_
 intro f g h
 exact Subtype.ext ((space_sec f).ext_finset (space_sec g) s (by omega)
  (λ p hp ↦ ⟨p.up,pr_up p,congrFun h ⟨p,hp⟩⟩))
lemma exists_sample (n:ℕ) (z:Z) (hz:n=0→pr z≠0)
   (P:Z→Prop) (hP: ∀ᶠ x in generic,P x):
   ∃ u:Fin n→Z,Bijective (T.sample n z u)∧ ∀ i,P (u i):=by
 induction n generalizing z P with
 | zero=>
   rw[Nat.cast_zero]
   refine⟨Fin.elim0,⟨?_,λ _ ↦ ⟨0,Subsingleton.elim ..⟩⟩,λ i ↦ i.elim0⟩
   intro f g _
   exact Subtype.ext (funext λ x ↦
     ((space_sec f).zero_of_nonperiod (hz rfl) x).trans
       ((space_sec g).zero_of_nonperiod (hz rfl) x).symm)
 | succ n ih=>
   have ⟨a,ha,haz,ha0⟩:=(hP.and ((generic_psi_ne T z).and (generic_psi_ne T 0))).exists
   have nw:pr (z - -a)≠0:=by
     rw[sub_neg_eq_add,add_comm,map_add]
     exact (T.psi_eq_zero z a).not.mp haz
   have ⟨u,⟨inj,surj⟩,hu⟩:=ih (z - -a) (λ _ ↦ nw)
     (λ x ↦ P x∧T.psi (-a) x≠0) (hP.and (generic_psi_ne T (-a)))
   refine⟨Fin.cons a u,⟨?_,?_⟩,Fin.cases (by simpa) (λ i ↦ by simpa using (hu i).1)⟩
   · rw[injective_iff_map_eq_zero]
     intro f hf
     have ⟨v,hv,eq⟩:=(space_sec f).divide_psi (a:= -a)
       (by simpa only[sample_apply,Fin.cons_zero,Pi.zero_apply,neg_neg] using congrFun hf 0)
     rw[Nat.cast_succ,add_sub_cancel_right] at hv
     have e:(⟨v,hv⟩:T.space n (z - -a))=0:=by
       apply inj;rw[map_zero];funext i
       exact (mul_eq_zero_iff_left (hu i).2).mp (by
         simpa only[sample_apply,Fin.cons_succ,eq,Pi.zero_apply] using congrFun hf i.succ)
     exact Subtype.ext (funext λ x ↦ by
       rw[eq,show v x=0 from congrFun (congrArg Subtype.val e) x,mul_zero];rfl)
   · intro c
     let h:=λ x ↦ T.psi 0 x^n*T.psi z x
     let g:=λ x ↦ c 0/h a*h x
     have hg:T.Sec (n+1:ℕ) z g:=
       ((((T.sec_psi 0).pow n).mul (T.sec_psi z)).const_mul _).adjust (by simp) (by simp)
     have g0:g a=c 0:=div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero n ha0) haz)
     have ⟨v,hv⟩:=surj λ i ↦ (c i.succ - g (u i))/T.psi (-a) (u i)
     refine⟨⟨λ x ↦ v.val x*T.psi (-a) x+g x,
       ((((space_sec v).mul (T.sec_psi _)).adjust (by simp) (by abel)).add hg)⟩, ?_⟩
     funext i;rw[sample_apply]
     dsimp only
     cases i using Fin.cases with
     | zero=>
       rw[Fin.cons_zero,g0,show T.psi (-a) a=0 by simp,mul_zero,zero_add]
     | succ i=>
       rw[Fin.cons_succ, ←sample_apply T v i,hv]
       dsimp only
       rw[div_mul_cancel₀ _ (hu i).2,sub_add_cancel]
lemma exists_sample' (z:Z) (hd:0≤d) (hz:d=0→pr z≠0):
  ∃ u:Fin d.toNat→Z,Bijective (T.sample d z u):=by
 have ⟨u,hu,_⟩:=T.exists_sample d.toNat z (λ _ ↦ hz (by omega)) (λ _ ↦ True)
  (Eventually.of_forall λ _ ↦ trivial)
 rw[Int.toNat_of_nonneg hd] at hu
 exact⟨_,hu⟩
lemma finrank_space (z:Z) (hd:0≤d) (hz:d=0→pr z≠0):
  (finrank ℂ (T.space d z):ℤ)=d:=by
 have ⟨u,hu⟩:=T.exists_sample' z hd hz
 rw[(LinearEquiv.ofBijective _ hu).finrank_eq]
 simp[hd]
lemma rr (z:Z) (hd:0< d):(finrank ℂ (T.space d z):ℤ)=d:=
 T.finrank_space z hd.le (by omega)
lemma interpolation (z:Z) (hd:0< d):
  ∃ (u:Fin d.toNat→Z) (b:Fin d.toNat→Z→ℂ),
   (∀ i,T.Sec d z (b i))∧ ∀ f,T.Sec d z f→ ∀ x,f x= ∑ i,f (u i)*b i x:=by
 have ⟨u,hu⟩:=T.exists_sample' z hd.le (by omega)
 let e:=LinearEquiv.ofBijective _ hu
 let b:=λ i ↦ e.symm (Pi.single i 1)
 refine⟨u,λ i ↦ (b i).val,λ i ↦ space_sec _,λ f hf x ↦ ?_⟩
 have h:(⟨f,hf⟩:T.space d z)= ∑ i,f (u i)•b i:=by
  apply e.injective
  simp only[b,map_sum,map_smul,e.apply_symm_apply, ←Pi.single_smul,
   smul_eq_mul,mul_one,Finset.univ_sum_single]
  rfl
 simpa[Submodule.coe_sum,Finset.sum_apply] using congrArg (λ a ↦ a.val x) h
variable {T} {e:ℤ} {z w:Z} {s t f:Z→ℂ}
def multiply (hs:T.Sec d z s) {j:ℤ} {u:Z} (hd:d+e=j) (hz:z+w=u):
  T.space e w→ₗ[ℂ] T.space j u where
 toFun a:= ⟨_,(hs.mul (space_sec a)).adjust hd hz⟩
 map_add' _ _:=Subtype.ext <| funext λ x ↦ mul_add (s x) _ _
 map_smul' c _:=Subtype.ext <| funext λ x ↦ mul_left_comm (s x) c _
lemma pencil_trick (hs:T.Sec d z s) (ht:T.Sec d z t)
   (cover: ∀ x,s x≠0∨t x≠0) (hd:0< d)
   (he:d≤e) (hne:e=d→pr w≠pr z)
   (hf:T.Sec (d+e) (z+w) f):
   ∃ a b,T.Sec e w a∧T.Sec e w b∧ ∀ x,f x=s x*a x+t x*b x:=by
 let row:(T.space e w×T.space e w) →ₗ[ℂ] T.space (d+e) (z+w):=
   (multiply hs rfl rfl).coprod (multiply ht rfl rfl)
 let col:T.space (e-d) (w-z) →ₗ[ℂ] (T.space e w×T.space e w):=
   (multiply ht (add_sub_cancel ..) (add_sub_cancel ..)).prod
     (-multiply hs (add_sub_cancel ..) (add_sub_cancel ..))
 have le:LinearMap.ker row≤LinearMap.range col:=by
   rintro⟨a,b⟩ hab
   rw[LinearMap.mem_ker] at hab
   have eq (x):s x*a.val x+t x*b.val x=0:=
     congrArg (λ y ↦ y.val x) hab
   let g:Bool→Z→ℂ:=λ i ↦ if i then s else t
   let h:Bool→Z→ℂ:=λ i ↦ if i then (λ x ↦ -b.val x) else a.val
   have hg: ∀ i,T.Sec d z (g i):=by rintro (_|_);exact ht;exact hs
   have hh: ∀ i,T.Sec (e-d+d) (w-z+z) (h i):=by
     rw[sub_add_cancel,sub_add_cancel]
     rintro (_|_)
     · exact space_sec a
     · exact (space_sec b).neg
   have compat: ∀ i j x,h i x*g j x=h j x*g i x:=by
     rintro (_|_) (_|_) x <;> simp[h,g]
     · linear_combination eq x
     · linear_combination -eq x
   have ⟨v,hv,ev⟩:=sec_glue hg hh compat λ x ↦
     (cover x).elim (λ hx ↦ ⟨true,hx⟩) (λ hx ↦ ⟨false,hx⟩)
   refine⟨⟨v,hv⟩,Prod.ext (Subtype.ext (funext λ x ↦ ?_)) (Subtype.ext (funext λ x ↦ ?_))⟩
   · exact (mul_comm (t x) (v x)).trans (ev false x).symm
   · change -(s x*v x)=b.val x
     rw[neg_eq_iff_eq_neg,mul_comm]
     exact (ev true x).symm
 have surj:Surjective row:=by
   rw[←LinearMap.range_eq_top]
   refine Submodule.eq_top_of_finrank_eq (row.range.finrank_le.antisymm ?_)
   have h0:=(Submodule.finrank_mono le).trans col.finrank_range_le
   have h1:=row.finrank_range_add_finrank_ker
   rw[finrank_prod] at h1
   have h2:=T.finrank_space (w-z) (sub_nonneg.mpr he) λ h ↦ by
     rw[map_sub]
     exact sub_ne_zero.mpr (hne (by omega))
   have h3:=T.rr w (hd.trans_le he)
   have h4:=T.rr (z+w) (show 0 < d+e by omega)
   omega
 have ⟨⟨a,b⟩,e⟩:=surj ⟨f,hf⟩
 exact⟨_,_,space_sec a,space_sec b,λ x ↦ congrArg (λ y ↦ y.val x) e.symm⟩
end Theta
end EC
end
-- OAI.NumberTheory.RankCircuits.NSA.Step
section
namespace NSA.P743Read
open ShelfModel Transfer Transfer.Prog Filter
set_option maxHeartbeats 1500000 in
lemma liftPerm {A:Obj.{0}} {j:Stage} {a:Sample→Type} (ha:Rep j A a)
  (p: ∀ i,Equiv.Perm (a i)):
  ∃ f:Arr A A,Function.Bijective (ieval f)∧Rep j f (λ i=>(p i:a i→a i)):=by
 have ⟨f,hf⟩:=(rep_arr ha ha).exists_represented (λ i=>(p i:a i→a i))
 have ⟨g,hg⟩:=(rep_arr ha ha).exists_represented (λ i=>((p i).symm:a i→a i))
 have e (x:A):g (f x)=x∧f (g x)=x:=by
  have ⟨r,y,k⟩:=ha.exists_rep x
  have b:=ha.reidx r
  exact⟨((rep_ieval b b (hg.reidx r) (rep_ieval b b (hf.reidx r) k)).eq_iff k).mpr
   (.of_forall λ i=>(p (r i)).symm_apply_apply _),
   ((rep_ieval b b (hf.reidx r) (rep_ieval b b (hg.reidx r) k)).eq_iff k).mpr
   (.of_forall λ i=>(p (r i)).apply_symm_apply _)⟩
 have left:Function.LeftInverse (ieval g) (ieval f):=λ x=>(e x).1
 exact⟨f,⟨left.injective,λ y=>⟨_,(e y).2⟩⟩,hf⟩
lemma turn (n:Nat): ∃ p:Equiv.Perm (Fin n),
   ∀ i,(p i).val=if i.val+1=n then 0 else i.val+1:=by
 refine⟨Equiv.ofBijective (λ i:Fin n=>
   (⟨if i.val+1=n then 0 else i.val+1,by split <;> omega⟩:Fin n)) ?_,λ _=> rfl⟩
 apply Finite.injective_iff_bijective.mp
 intro i j e
 have w:=congrArg Fin.val e
 simp only at w
 split_ifs at w <;> omega
set_option maxHeartbeats 2500000 in
lemma orbit {n:fixed Nat} (hn:n≠0):
   ∃ f:Arr (HFin n) (HFin n),Function.Bijective (ieval f)∧
   ∃ l:HFin n,hval l+1=n∧hval (f l)=0∧
     ∀ i,l≠i→hval (f i)=hval i+1:=by
 have ⟨j,a,h⟩:=exists_rep_hy n
 have ⟨r,_,t⟩:=reindex_of_eventually (neq_std h 0 hn)
 have k:=h.reidx r
 let b:=λ i=>a (r i)
 have q:Rep r.stage (HFin n) (λ i=>Fin (b i)):=objRep Fin n k
 choose p hp using λ i=>turn (b i)
 have ⟨f,hf,hp'⟩:=liftPerm q p
 let m (i):Fin (b i):= ⟨b i - 1,Nat.sub_lt (Nat.pos_of_ne_zero (t i)) Nat.one_pos⟩
 have last (i):(m i).val+1=b i:=Nat.sub_add_cancel (Nat.pos_of_ne_zero (t i))
 have ⟨l,hl⟩:=q.exists_represented m
 refine⟨f,hf,l,?_,?_,?_⟩
 · exact ((mapRep₂ (· + ·) (rep_hval k hl) (rep_std r.stage 1)).eq_iff k).mpr
     (.of_forall last)
 · exact ((rep_hval k (rep_ieval q q hp' hl)).eq_iff (rep_std r.stage 0)).mpr
     (.of_forall λ i=>(hp i (m i)).trans (ite_eq_left (last i)))
 intro i hi
 have ⟨s,v,hv⟩:=q.exists_rep i
 have w:=k.reidx s
 have d:=q.reidx s
 apply ((rep_hval w (rep_ieval d d (hp'.reidx s) hv)).eq_iff
   (mapRep₂ (· + ·) (rep_hval w hv) (rep_std s.stage 1))).mpr
 apply ((tr_not _ _ ((hl.reidx s).eq_iff hv)).mp hi).mono
 intro u hu
 exact (hp (s u) (v u)).trans (ite_eq_right λ e=>
   hu (Fin.ext (Nat.add_right_cancel ((last (s u)).trans e.symm))))
end NSA.P743Read
namespace NSA
open P743Read
variable {G:Scale} {f:(Hy ℕ)→G.R}
set_option maxHeartbeats 2000000 in
lemma Legal.sum_step (hf:Legal f) (n:(Hy ℕ)) [G.Small (HFin n)]:
   Scale.sum (λ i:HFin n=>f (hval i+1) - f (hval i))=f n - f 0:=by
 classical
 have b:Legal (λ i:HFin n=>f (hval i)):=
   legal_fun λ _ _ hi=>hf.map (indexLeg.map hi)
 have c:Legal (λ i:HFin n=>f (hval i+1)):=
   legal_fun λ _ _ hi=>hf.map (indexSuccLeg.map hi)
 by_cases hn:n=0
 · have e:(λ i:HFin n=>f (hval i+1) - f (hval i))= λ _=>0:= by
     funext i
     have hi:hval i<0:=(ltIndex i).trans_le hn.le
     have ⟨j,a,h⟩:=exists_rep_hy (hval i)
     have ⟨s,hs⟩:=((predRep₂ (· < ·) h (rep_std j 0)).mp hi).exists
     exact (Nat.not_lt_zero _ hs).elim
   rw[e,Scale.sum_const,mul_zero,hn,sub_self]
 have ⟨p,hp,l,hl,hz,h⟩:=orbit hn
 have d:Legal (λ i=>f (hval (p i))):=
   legal_fun λ _ _ hi=>b.map ((legal_ieval_const p).map hi)
 have r:=Scale.sum_bij (ieval p) (legal_ieval_const p) hp
   (f:=λ i=>f (hval (p i))) b (λ _=>rfl)
 rw[Scale.sum_sub c b,← r,← Scale.sum_sub c d,← Scale.sum_spike l (f n - f 0)]
 apply congrArg (Scale.sum (I:=HFin n) (G:=G))
 funext i
 by_cases e:l=i
 · subst i;rw[hl,hz,ite_eq_left rfl]
 · rw[h i e,sub_self,ite_eq_right e]
set_option maxHeartbeats 1600000 in
lemma Legal.ascend (hf:Legal f) {n:(Hy ℕ)} (hn:G.Mod n)
   (h: ∀ i< n,f i≤f (i+1)):
   f 0≤f n:=by
 have:=Scale.small_hFin hn
 rw[← sub_nonneg, ← hf.sum_step]
 refine Scale.sum_nonneg (I:=HFin n) ?_ ?_
 · apply legal_fun
   intro I u hu
   exact (Scale.legal_sub.map (hf.map (indexSuccLeg.map hu))).app (hf.map (indexLeg.map hu))
 · intro i
   exact sub_nonneg.mpr (h (hval i) (ltIndex i))
lemma Legal.descend (hf:Legal f) {n:(Hy ℕ)} (hn:G.Mod n)
  (h: ∀ i< n,f (i+1)≤f i):
  f n≤f 0:=
 neg_le_neg_iff.mp (Legal.ascend (f:=λ i=> -f i)
  (legal_fun λ _ _ hi=>Scale.legal_neg.map (hf.map hi)) hn
  (λ i hi=>neg_le_neg (h i hi)))
end NSA
end
-- OAI.NumberTheory.RankCircuits.Rich.Move
section
noncomputable section
namespace HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} [C.Wealth] {I:NSA.Obj.{3}}
variable {v:I→C.Obj} {x y: ∀ i,(v i).Flag}
set_option synthInstance.maxSize 2048 in
lemma rich_move {w:I→C.Obj} {u: ∀ i,HX.Obj.Iso (v i) (w i)} (hw:Petit w)
  (hu:Richly (λ i=>(u i).hom.graph)) (hx:Richly x):
  Richly (λ i=>(u i).move (x i)):=by
 have:=petit_ambient hx
 refine rich_map (f:=λ i=>(u i).cutMap) hw ?_ hx
 change SendsRich (λ i=>(u i).hom.image)
 intro J r hr p hp
 exact Hom.rich_image ((petit_ambient hx).pull r hr) (hw.pull r hr) hp (hu.pull r hr)
variable {a: ∀ i,(v i).Aut}
set_option synthInstance.maxSize 2048 in
lemma rich_smul (ha:Richly (λ i=>(a i).hom.graph)) (hx:Richly x):
  Richly (λ i=>a i•x i):=rich_move (petit_ambient hx) ha hx
set_option synthInstance.maxSize 2048 in
lemma rich_sub_smul {p: ∀ i,(v i).Sub} (hv:Petit v)
  (ha:Richly (λ i=>(a i).hom.graph)) (hp:Richly p):
  Richly (λ i=>a i•p i):=Hom.rich_image hv hv hp ha
end HX.Obj.Flag
end
end
end OAI.NumberTheory.RankCircuits
