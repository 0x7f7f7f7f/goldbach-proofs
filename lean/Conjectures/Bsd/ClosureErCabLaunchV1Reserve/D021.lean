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
private lemma perm31 {Γ:Type*} {C:Context Γ} {S:Obj.{vv31}} {a:Γ→Type vv31} (h:Val C S a):
 Val C (HPerm S) (fun t=>Equiv.Perm (a t)):=⟨fun g=>rep_equiv (h.get g) (h.get g)⟩
private lemma fill31 {Γ:Type*} {D:Context Γ} {S:Obj} {s:Γ→Type}
 {x:Hy ℝ} {f:Γ→ℝ} (hs:Val D S s) (hx:Val D x (a:=fun _=>ℝ) f):
 Val D (iconst S x) (a:=fun t=>s t→ℝ) (fun t _=>f t):=
 ⟨fun h=>rep_iconst (hs.get h) (rep_std _ ℝ) (hx.get h)⟩
private lemma vec31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ→Type vv31}
   {A B E:Type} {op:A→B→E} {x:Arr S (fixed A)} {y:Arr S (fixed B)}
   {f:∀ t,s t→A} {g:∀ t,s t→B}
   (hs:Val D S s) (hx:Val D x (a:=fun t=>s t→A) f) (hy:Val D y (a:=fun t=>s t→B) g):
   Val D (arrLift op x y) (a:=fun t=>s t→E) (fun t i=>op (f t i) (g t i)):=
 ⟨fun h=>rep_arrLift (hs.get h) op (hx.get h) (hy.get h)⟩
private abbrev av31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  first|apply eqV|apply propV
  repeat' first
   | apply here | apply hereD | apply here1 | apply here1D | apply here2
   | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
   | apply constV | apply emptyV | apply pushV | apply dataD | apply typeV | apply vec31 | apply fill31 | apply mapV | apply mapV₂ | rfl):=d
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA NSA.Pin21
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
end OAI.NumberTheory.RankCircuits.Igneous
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Matrix
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev m31c:=ad start markerCount
private lemma ma31:Val m31c Marker (fun x=>Fin x.2):=(im m31c Marker).val
private lemma mf31:Val m31c (idxFin (I:=Marker)) (a:=fun x=>Fintype (Fin x.2)) (fun _=>inferInstance):=fi25 ma31 _
private lemma md31:Val m31c (idxDec (I:=Marker)) (a:=fun x=>DecidableEq (Fin x.2)) (fun _=>inferInstance):=de25 ma31 _
private abbrev pa31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply eqV|apply negV|apply impV|apply propV|apply trueV|apply here|apply here1|apply here2
   | (solve|repeat' first|apply hereD|exact here|exact ma31|exact mf31|exact md31|apply backV|rfl)
   | apply constV|apply emptyV|apply pushV|apply typeV|apply dataD|apply mapV|apply mapV₂|apply vec31|apply fill31|rfl):=d
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→m31,AlmostEq→e31,AlmostLE→l31
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
open Matrix NSA.Pin21
private abbrev ctx31:=Pin25.ad start markerCount
abbrev ScoreVec:=(NSA.Arr Marker ((fixed ℝ)))
private lemma lv31:Val ctx31 Marker (fun x=>Fin x.2):=⟨fun w=>rep_hfin w.2⟩
private abbrev vctx31 (x:ScoreVec):=ad ctx31 x (HMatrix.vecImage ℝ lv31)
def voice (x:ScoreVec):(fixed ℝ):=
 (im (vctx31 x) _).pick (fun u=>(Nat.card {i // u.2 i≠ 0}:ℝ))
def Apart (x y:ScoreVec):Prop:=
 ∀ i,x i=0∨ y i=0
def noteCap:(fixed ℝ):=hlog (Q 100)
lemma noteCap_size:
  (m31 2 1 noteCap)∧ (m31 noteCap 1 U)∧ 0≤noteCap:=by
 exact ⟨(logQ_large _).2.1,(logQ_large _).2.2,(logQ_large _).1.le⟩
def ScoreOK (k:(fixed ℕ)) (a:(fixed ℝ)) (x:ScoreVec):Prop:=
 voice x≤a∧ htotal x=0∧ (∀ i,i∉ pool k→ x i=0)∧ (∀ i,|x i| ≤ noteCap)
def scoreBudget:(fixed ℝ):=Q 475
@[simp] lemma voice_zero:voice 0=0:=by refine (av31 ctx31 _).use ?_;intro; simp
lemma voice_nonneg (x:ScoreVec):0≤voice x:=by
 refine (av31 (vctx31 x) _).use ?_;intro; positivity
@[simp] lemma voice_neg (x:ScoreVec):voice (-x)=voice x:=by refine (av31 (vctx31 x) _).use ?_;intro; simp
lemma voice_add (x y:ScoreVec):voice (x+y)≤voice x+voice y:=by
 refine (av31 (ad (vctx31 x) y (HMatrix.vecImage ℝ (prev lv31))) _).use ?_;rintro ⟨⟨⟨_,m⟩,x⟩,y⟩
 change Fin m→ℝ at x y
 change (Nat.card {i // (x+y) i≠0}:ℝ)≤Nat.card {i // x i≠0}+(Nat.card {i // y i≠0}:ℝ)
 norm_cast
 rw [← Nat.card_sum]
 classical
 let f:{i // (x+y) i≠ 0}→ {i // x i≠ 0}⊕ {i // y i≠ 0}:=
  fun ⟨i,h⟩=>if e:x i=0 then .inr ⟨i,by simpa [e] using h⟩ else .inl ⟨i,e⟩
 refine Nat.card_le_card_of_injective f ?_
 rintro ⟨i,_⟩ ⟨j,_⟩
 dsimp [f]; split<;> split<;> simp
lemma voice_sub (x y:ScoreVec):voice (x-y)≤voice x+voice y:=by
 simpa [sub_eq_add_neg] using voice_add x (-y)
lemma score_zero (k:(fixed ℕ)) {a:(fixed ℝ)} (ha:0≤a):ScoreOK k a 0:=by
 simp [ScoreOK,ha,noteCap_size.2.2]
variable {k:(fixed ℕ)} {a b c:(fixed ℝ)} {x y:ScoreVec}
lemma ScoreOK.mono (h:ScoreOK k a x) (le:a≤b):ScoreOK k b x:=
 ⟨h.1.trans le,h.2⟩
lemma Apart.symm (h:Apart x y):Apart y x:=fun i=>(h i).symm
lemma Apart.neg (h:Apart x y):Apart x (-y):=fun i=>by simpa using h i
lemma ScoreOK.neg (h:ScoreOK k a x):ScoreOK k a (-x):=by
 simpa [ScoreOK] using h
lemma ScoreOK.add (hx:ScoreOK k a x) (hy:ScoreOK k b y) (d:Apart x y)
   (le:voice x+voice y≤c):ScoreOK k c (x+y):=by
 refine ⟨(voice_add ..).trans le,by rw [htotal_add,hx.2.1,hy.2.1,add_zero],
   fun i hi=>by simp [hx.2.2.1 i hi,hy.2.2.1 i hi],fun i=>?_⟩
 rcases d i with e | e
 · simpa [e] using hy.2.2.2 i
 · simpa [e] using hx.2.2.2 i
lemma ScoreOK.sub (hx:ScoreOK k a x) (hy:ScoreOK k b y) (d:Apart x y)
  (le:voice x+voice y≤c):ScoreOK k c (x-y):=by
 rw [sub_eq_add_neg]; exact hx.add hy.neg d.neg (by simpa using le)
lemma ScoreOK.dil_off (hx:ScoreOK k a x):FixedOff (pool k) (dil x):=
 NSA.dil_off _ _ hx.2.2.1
private lemma pitch {t:(fixed ℝ)} (h: |t| ≤ noteCap):
  0≤hexp (t/ 2)∧ hexp (t/ 2)≤Q 100:=by
 have p:=Q_pos 100
 have le:t/2≤hlog (Q 100):=by unfold noteCap at h; linarith [abs_nonneg t,le_abs_self t]
 revert p le;generalize Q 100=q;refine (ask (ad (ad start t) q) _).use ?_;intro _ p le
 exact ⟨(Real.exp_pos _).le,(Real.exp_le_exp_of_le le).trans_eq (Real.exp_log p)⟩
lemma ScoreOK.exp (h:ScoreOK k a x) (i:Marker):
 0≤hexp (x i/ 2)∧ hexp (x i/ 2)≤Q 100:=pitch (h.2.2.2 i)
lemma ScoreOK.dil_mild (h:ScoreOK k a x):Mild gS (dil x):=by
 have hc:gS.Mod (hcard Marker):=by
  rw[card_marker];exact Bnd.power (Bnd.base (qB (by decide:500≤1000000)) (QS_cmp _).2) 1000
 have q:gS.Mod (Q 100):=Bnd.base (qB (by decide:100≤1000000)) (QS_cmp _).2
 have f (z:ScoreVec) (hz:ScoreOK k a z):gS.Mod (hfrob (hm (dil z))):=by
  refine hfrob_mod hc hc fun i j=>?_
  rw [dil_entry];split
  · exact Bnd.down q (hz.exp i).1 (hz.exp i).2
  exact Bnd.down q le_rfl (Q_pos _).le
 exact ⟨f x h,by rw [← dil_neg]; exact f _ h.neg⟩
lemma ScoreOK.dil_det (h:ScoreOK k a x):hdet (hm (dil x))=1:=by
 rw [NSA.dil_det,h.2.1,zero_div]
 exact (ask start _).use fun _=>Real.exp_zero
end OAI.NumberTheory.RankCircuits.Igneous
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
open Matrix NSA.Pin21
variable {k:(fixed ℕ)} {a b c:(fixed ℝ)} {x y:ScoreVec}
def reshuffle (r:HPerm Marker) (x:ScoreVec):ScoreVec:=
 (ipack (fun i=>x (r⁻¹ i)))
@[simp] lemma reshuffle_apply (r:HPerm Marker) (x:ScoreVec) (i:Marker):
  reshuffle r x i=x (r⁻¹ i):=by
 have p:(fun i=>x (r⁻¹ i))=(fun i=>hmvec (hm (reorder r)) x i):=funext fun _=>(reorder_apply ..).symm
 rw[reshuffle,p,ipack_apply (legal_ieval_const _),reorder_apply]
lemma reshuffle_eq (r:HPerm Marker) (x:ScoreVec):
  reshuffle r x=hmvec (hm (reorder r)) x:=
 arr_ext fun i=>by rw [reshuffle_apply,reorder_apply]
@[simp] lemma voice_reshuffle (r:HPerm Marker) (x:ScoreVec):
  voice (reshuffle r x)=voice x:=by
 let c:=ad (vctx31 x) r ⟨_,perm31 (prev lv31)⟩
 let v:=(im c ScoreVec (HMatrix.vecImage ℝ (prev (prev lv31)))).pick (fun u i=>u.1.2 (u.2.symm i))
 have e:reshuffle r x=v:=by
  apply arr_ext;intro i;rw[reshuffle_apply]
  exact (ask (ad c i ⟨_,prev (prev lv31)⟩) _).use fun _=>rfl
 rw [e]
 refine (ask c _).use ?_
 rintro ⟨⟨⟨_,m⟩,x⟩,r⟩
 change Equiv.Perm (Fin m) at r
 change (Nat.card {i // x (r.symm i)≠ 0}:ℝ)=Nat.card {i // x i≠ 0}
 exact congrArg _ (Nat.card_congr (r.symm.subtypeEquiv (fun _=>Iff.rfl)))
lemma ScoreOK.reshuffle (h:ScoreOK k a x) (r:HPerm Marker)
  (off: ∀ i,i∉ pool k→ r i=i):ScoreOK k a (reshuffle r x):=by
 refine ⟨(voice_reshuffle ..).trans_le h.1,by rw [reshuffle_eq,reorder_total,h.2.1],
  fun i hi=>?_,fun i=>by rw [reshuffle_apply]; exact h.2.2.2 _⟩
 rw [reshuffle_apply,← off i hi,HPerm.inv_apply_self]
 exact h.2.2.1 i hi
private lemma displace {I:Type*} [Finite I] (p:I→ Prop) (x y:I→ ℝ)
   (hy: ∀ i,¬p i→ y i=0)
   (room:Nat.card {i // x i≠ 0}+ Nat.card {i // y i≠ 0}≤ Nat.card (Subtype p)):
   ∃ r:I≃ I,(∀ i,¬p i→ r i=i)∧ (∀ i,x i=0∨ y (r.symm i)=0):=by
 classical
 let z (i:Subtype p):=x i≠ 0
 have le:Nat.card {i // z i}≤ Nat.card {i // x i≠ 0}:=
   Nat.card_le_card_of_injective (fun i=>⟨i.val,i.prop⟩)
     fun _ _ h=>by
      have h':=congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
 have c:Nat.card {i // y i≠ 0}≤ Nat.card {i // ¬z i}:=by
   rw [← Nat.card_congr (Equiv.sumCompl z),Nat.card_sum] at room
   omega
 let:=Fintype.ofFinite I
 rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at c
 obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le c
 let f (i:{i // y i≠ 0}):Subtype p:=
   ⟨i.val,by by_contra h; exact i.prop (hy i h)⟩
 have fi:Function.Injective f:=by
   intro i j h
   have h':=congrArg Subtype.val h
   exact Subtype.ext h'
 obtain ⟨s,hs⟩:=Equiv.Perm.exists_extending_pair f (Subtype.val∘ e) fi
   (Subtype.val_injective.comp e.injective)
 let r:=s.extendDomain (Equiv.refl (Subtype p))
 refine ⟨r,fun _ hi=>s.extendDomain_apply_not_subtype _ hi,?_⟩
 suffices a: ∀ i,x (r i)=0∨ y i=0 from fun i=>by simpa using a (r.symm i)
 intro i
 by_cases h:y i=0
 · exact Or.inr h
 left
 have g:r i=((e ⟨i,h⟩).val:I):=by
   have g:=s.extendDomain_apply_image (Equiv.refl (Subtype p)) (f ⟨i,h⟩)
   rw [hs] at g; exact g
 rw [g]
 exact not_not.mp (e ⟨i,h⟩).prop
lemma exists_apart_reshuffle (x:ScoreVec) (hk:RetireOK k) (hy:ScoreOK k a y)
  (room:voice x+voice y≤ m/2):
  ∃ r:HPerm Marker,(∀ i,i∉ pool k→ r i=i)∧ Apart x (reshuffle r y):=by
 have vol:=room.trans hk.plenty
 have off:=hy.2.2.1
 simp only [Apart,reshuffle_apply]
 revert vol off
 generalize pool k=p
 refine (ask (ad (ad (vctx31 x) y (HMatrix.vecImage ℝ (prev lv31))) p) _ (by
   constructor
   repeat' first
    | apply here | apply hereD | apply here1D | apply here1 | apply here2
    | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
    | apply constV | apply emptyV | apply pushV
    | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
    | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
    | apply everyV | apply someV
    | (intro;apply laterV)
    | (dsimp+instances only [im,Sigma.casesOn];rfl) | rfl
   all_goals try rfl
   all_goals try (simp only [Sigma.casesOn];rfl)
   all_goals try rfl)).use ?_
 rintro ⟨⟨⟨⟨_,m⟩,x⟩,y⟩,p⟩ vol off
 change Fin m→ℝ at x y
 change Fin m→Prop at p
 change (Nat.card {i // x i≠ 0}:ℝ)+Nat.card {i // y i≠ 0}≤Nat.card (Subtype p) at vol
 exact displace p x y off (by exact_mod_cast vol)
end OAI.NumberTheory.RankCircuits.Igneous
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Igneous
open NSA Growth
open NSA.Pin21
def variation (x:ScoreVec):fixed ℝ:=(im (vctx31 x) (fixed ℝ) ⟨_,constV⟩).pick (fun u=>(∑ i,|u.2 i|:ℝ))
@[simp] lemma variation_zero:variation 0=0:=by refine (av31 ctx31 _).use ?_;intro;simp
@[simp] lemma variation_neg (x):variation (-x)=variation x:=by refine (av31 (vctx31 x) _).use ?_;intro;simp
lemma variation_single (i z):variation (hsingle i z)= |z|:=by
 refine (Freeze.pa31 (ad (ad ctx31 i ⟨_,lv31⟩) z) _).use ?_
 rintro ⟨⟨⟨_,m⟩,i⟩,z⟩
 change Fin m at i
 change ℝ at z
 change ∑ j,|(Pi.single i z:Fin m→ℝ) j|=|z|
 rw [Finset.sum_eq_single i]
 · simp
 · intro j _ h; simp [h]
 simp
lemma variation_add (x y):variation (x+y)≤variation x+variation y:=by
 refine (av31 (ad (vctx31 x) y (HMatrix.vecImage ℝ (prev lv31))) _).use ?_
 rintro ⟨⟨⟨_,m⟩,x⟩,y⟩
 change Fin m→ℝ at x y
 change ∑ i,|x i+y i|≤(∑ i,|x i|)+∑ i,|y i|
 rw [← Finset.sum_add_distrib]
 exact Finset.sum_le_sum (fun _ _=>abs_add_le ..)
lemma variation_sub (x y):variation (x-y)≤variation x+variation y:=by
 rw [sub_eq_add_neg]
 exact (variation_add ..).trans_eq (by rw [variation_neg])
lemma variation_nonneg (x):0≤variation x:=by refine (ask (vctx31 x) _).use ?_;intro;exact Finset.sum_nonneg (fun _ _=>abs_nonneg _)
lemma entry_le_variation (x) (i:Marker):|x i| ≤ variation x:=by
 refine (ask (ad (vctx31 x) i ⟨_,prev lv31⟩) _).use ?_;rintro ⟨⟨⟨_,m⟩,x⟩,i⟩;change Fin m→ℝ at x;exact Finset.single_le_sum (f:=fun j=>|x j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)
lemma hvnorm_le_mass (x:ScoreVec) {c} (h: ∀ i,|x i| ≤ c):
  hvnorm x^ 2≤variation x*c:=by
 have e:hdot x x=(im (vctx31 x) (fixed ℝ) ⟨_,constV⟩).pick (fun u=>(∑ i,u.2 i*u.2 i:ℝ)):=by
  exact (Freeze.pa31 (vctx31 x) _).use fun _=>rfl
 rw [hvnorm_sq,e]
 revert h;refine (ask (ad (vctx31 x) c) _).use ?_
 rintro ⟨⟨⟨_,m⟩,x⟩,c⟩ h
 change Fin m→ℝ at x
 change ℝ at c
 change ∀ i,|x i|≤c at h
 change ∑ i,x i*x i≤(∑ i,|x i|)*c
 rw [Finset.sum_mul]
 refine Finset.sum_le_sum (fun i _=>?_)
 calc x i*x i
  _= |x i| * |x i|:=(abs_mul_abs_self _).symm
  _≤ |x i| * c:=mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
lemma hvnorm_le_variation (x:ScoreVec):hvnorm x≤variation x:=
 le_of_sq_le_sq (by rw [sq (variation x)]; exact hvnorm_le_mass x (entry_le_variation _))
  (variation_nonneg _)
lemma variation_le (x:ScoreVec) {c} (h: ∀ i,|x i| ≤ c):
   variation x≤voice x*c:=by
 revert h;refine (ask (ad (vctx31 x) c) _).use ?_
 rintro ⟨⟨⟨_,m⟩,x⟩,c⟩ h
 change Fin m→ℝ at x
 change ℝ at c
 change ∀ i,|x i|≤c at h
 change (∑ i,|x i|)≤(Nat.card {i//x i≠ 0}:ℝ)*c
 rw [← Fintype.sum_subtype_add_sum_subtype (fun i=>x i≠ 0)]
 refine add_le_of_le_of_nonpos ?_ ?_
 · exact (Finset.sum_le_sum (fun i _=>h i.val)).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card])
 apply Finset.sum_nonpos
 intro i _
 rw [not_ne_iff.mp i.property,abs_zero]
lemma ScoreOK.norm {k a x} (h:ScoreOK k a x):
  hvnorm x^ 2≤voice x*noteCap^ 2:=by
 rw [sq noteCap,← mul_assoc]
 exact (hvnorm_le_mass x h.2.2.2).trans (mul_le_mul_of_nonneg_right
  (variation_le x h.2.2.2) noteCap_size.2.2)
end Igneous
end OAI.NumberTheory.RankCircuits
end
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
namespace Strip
variable (q:Strip)
def f (x:ℝ):=q.m* exp (q.x-x)
def clipAt (x:ℝ):=q.C* exp ((x-q.x)/2)
def bankAt (x:ℝ):=q.b* exp ((x-q.x)/2)
def mass:= ∫ x in q.band,q.f x
def moment (a:ℝ):= ∫ x in q.band,q.f x* q.bankAt x* exp (a*x)
def meet (q' :Strip) (p:PPIdx):Set ℝ:=
 {x | x∈ q.band∧ x+ shift p∈ q'.band}
def pay (q' :Strip) (d:Recipe) (h x y u v:ℝ):=
 q.f x* q'.f y*
  (q.bankAt x* q'.bankAt y+
   h* (Window.clip (q.clipAt x) u* Window.clip (q'.clipAt y) v)+
   d.η^2/3* (Window.clip (q.clipAt x/d.η) u* Window.clip (q'.clipAt y/d.η) v))
def reward (q' :Strip) (d:Recipe) {S θ} (R:Tracks S θ) (χ:Color) (p:PPIdx):=
 Window.weight p* ∫ z,q.pay q' d (q.σ* q'.σ* hue χ p)
  z.1 (z.1+ shift p) z.2.1 (rot (ppAngle θ p) z.2).1
  ∂R.strip p.1 (q.meet q' p)
end Strip
structure Return where
 p:Nat.Primes
 k:ℕ
 ζ:ℝ
 hk:0< k
 sign:ζ= 1∨ ζ= -1
namespace Return
variable (e:Return)
def gap:=2* e.k* logp e.p
def error (d:Recipe) (θ:Nat.Primes→ ℝ):=
 √(1+ e.ζ* cos (2* e.k* θ e.p))+ (1-e.ζ)/2* d.η
structure Pair (q q' :Strip):Prop where
 x:q'.x= q.x- e.gap
 ℓ:q'.ℓ= q.ℓ
 m:q'.m= q.m* exp (-e.gap/2)
 C:q'.C= q.C
 b:q'.b= q.b
 σ:q'.σ= e.ζ* q.σ
end Return
structure Step (I:Type) where
 q:PPIdx
 low:I
 high:I
structure Layout (I E:Type) where
 d:Recipe
 ret:Return
 slot:I× Bool→ Strip
 step:E→ Step (I× Bool)
namespace Layout
variable {I E:Type} (L:Layout I E)
structure Legal (S:Set Nat.Primes):Prop where
 prime:L.ret.p∈ S
 pairs: ∀ i,L.ret.Pair (L.slot (i,false)) (L.slot (i,true))
 rank:L.d.rank= true→ L.ret.ζ= 1∧ ∀ j,(L.slot j).σ= 1
 separate: ∀ j j' x,x∈ (L.slot j).band→ x∈ (L.slot j').band→ j= j'
 span: ∀ i j,(L.slot (i,false)).x+ (L.slot (i,false)).ℓ<
  (L.slot (j,false)).x+ logp L.ret.p
 edges: ∀ a,(L.step a).q.1∈ S∧ (L.step a).q.1≠ L.ret.p
 injective:Function.Injective L.step
 route: ∀ a b,(L.step a).q.1= (L.step b).q.1→
  (L.step a).low≠ (L.step b).high∧
  ((L.step a).low= (L.step b).low∨ (L.step a).high= (L.step b).high→
   (L.step a).q= (L.step b).q)
variable [Fintype I] [Fintype E]
def reward {S θ} (R:Tracks S θ) (χ:Color):=
 ∑ a,(L.slot (L.step a).low).reward (L.slot (L.step a).high) L.d R χ (L.step a).q
def moment (a):= ∑ j,(L.slot j).moment a
def cover:=L.moment (-1/2)* L.moment (1/2)
def mass:= ∑ j,(L.slot j).mass
def cost:= ∑ j,(L.slot j).cost L.d
def debit {r} (G:Gear r):=
 if L.d.rank then (2- 2/L.d.N)* G.g* L.mass else 0
def Bound {r S θ} (G:Gear r) (R:Tracks S θ) (χ:Color) (K:ℝ):Prop:=
 L.reward R χ- L.cover≤
  G.charge* (1+ 30/L.d.N)- L.debit G+
  K* (L.cost+ L.ret.error L.d θ* L.cover)
end Layout
def Budget {r S θ} (G:Gear r) (R:Tracks S θ) (χ:Color) (K:ℝ):Prop:=
 ∀ {I E:Type} [Fintype I] [Fintype E] (L:Layout I E),
  L.Legal S→ (L.d.rank= true→ χ= clear)→ L.Bound G R χ K
def Budgets (S:Set Nat.Primes) (θ:Nat.Primes→ ℝ) (χ:Color) (r:ℝ):Prop:=
 ∀ G:Gear r, ∃ (R:Tracks S θ) (K:ℝ),
  1≤ K∧ Budget G R clear K∧ Budget G R χ K
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
open Leaf
section Standard
variable {n:ℕ}
def Covers (z:ZMod n) (x:ℝ):Prop:=
 ∃ i:ℤ,z= i∧ x= i
theorem covers_lift (z:ZMod n):Covers z (torLift z):=
 ⟨_,z.coe_valMinAbs.symm,rfl⟩
namespace Covers
variable {z z' :ZMod n} {x x' :ℝ}
theorem zero:Covers (0:ZMod n) 0:=⟨0,by simp⟩
theorem neg (h:Covers z x):Covers (-z) (-x):=
 let ⟨i,oz,ox⟩:=h; ⟨-i,by simp [oz,ox]⟩
theorem add (h:Covers z x) (h' :Covers z' x'):Covers (z+z') (x+x'):=by
 obtain ⟨i,rfl,rfl⟩:=h
 obtain ⟨j,rfl,rfl⟩:=h'
 exact ⟨i+j,by simp⟩
theorem sub (h:Covers z x) (h' :Covers z' x'):Covers (z-z') (x-x'):=by
 rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add h'.neg
theorem mul (h:Covers z x) (h' :Covers z' x'):Covers (z*z') (x*x'):=by
 obtain ⟨i,rfl,rfl⟩:=h
 obtain ⟨j,rfl,rfl⟩:=h'
 exact ⟨i*j,by simp⟩
theorem sum {ι:Type*} {s:Finset ι} {f:ι→ ZMod n} {g:ι→ ℝ}
  (h: ∀ i,Covers (f i) (g i)):
  Covers (∑ i∈ s,f i) (∑ i∈ s,g i):=by
 choose v p q using h
 exact ⟨∑ i∈ s,v i,by simp [p,q]⟩
theorem small (h:Covers z x) (b: |x| < n/ 2):torLift z= x:=by
 have:NeZero n:=⟨fun e=> by rw [e] at b; norm_num at b; exact (abs_nonneg _).not_gt b⟩
 obtain ⟨i,oz,rfl⟩:=h
 unfold torLift
 congr 1
 rw [ZMod.valMinAbs_spec]
 have lo: -(n:ℝ)< i*2:=by linarith [(abs_lt.mp b).1]
 have hi:(i:ℝ)*2≤ n:=by linarith [(abs_lt.mp b).2]
 exact ⟨oz,by exact_mod_cast lo,by exact_mod_cast hi⟩
end Covers
end Standard
open ShelfModel
variable {n:(fixed ℕ)}
private theorem zm48 {j:Stage} {a:Sample→ ℕ} (h:Rep j n a):
  Rep j (HZMod n) (fun i=> ZMod (a i)):=by
 unfold HZMod Pin21.obj Pin21.ad
 exact rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
def Wrap (z:HZMod n) (x:(fixed ℝ)):Prop:=(Prog.readProp _ (fun ρ=> Ramp.Covers ρ.1.2 ρ.2) (Prog.push _ (fun ρ=> ℝ) _ (Prog.push _ (fun ρ=> ZMod ρ.2) _ (Prog.push Unit (fun ρ=> ℕ) _ Prog.empty n) z) x))
def center (z:HZMod n):(fixed ℝ):=(Prog.read _ (fun ρ=> ℝ) (fun ρ=> Leaf.torLift ρ.2) (Prog.push _ (fun ρ=> ZMod ρ.2) _ (Prog.push Unit (fun ρ=> ℕ) _ Prog.empty n) z) (fixed ℝ) (doneClose _ _ (fun j2=> dischargeFixed _ _ _ n _ (rep_std _ ℕ) (fun y3 h4=> discharge _ _ _ z _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4)) (fun r5 y6 h7=> doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r5)) h7) (rep_std _ ℝ)))))))
private theorem center48 {j:Stage} {a:Sample→ ℕ} {z:HZMod n}
  {Z: ∀ i,ZMod (a i)} (h:Rep j n a) (u:Rep j z Z):
  Rep j (center z) (fun i=> torLift (Z i)):=by
 unfold center
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ models_empty h) u)
private theorem wrap48 {j:Stage} {a:Sample→ ℕ} {z:HZMod n} {x:fixed ℝ}
  {Z: ∀ i,ZMod (a i)} {X:Sample→ ℝ}
  (h:Rep j n a) (u:Rep j z Z) (v:Rep j x X):
  Tr j (Wrap z x) (fun i=> Covers (Z i) (X i)):=by
 unfold Wrap
 exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) u) v)
theorem wrap_center (z:HZMod n):Wrap z (center z):=by
 obtain ⟨j,_,h⟩:=exists_rep_hy n
 obtain ⟨r,Z,u⟩:=(zm48 h).exists_rep z
 exact (wrap48 (h.reidx r) u (center48 (h.reidx r) u)).mpr
  (Filter.Eventually.of_forall fun i=> covers_lift (Z i))
theorem Wrap.small {z:HZMod n} {x:(fixed ℝ)} (h:Wrap z x)
  (b: |x| < n/ 2):center z= x:=by
 obtain ⟨j,_,a⟩:=exists_rep_hy n
 obtain ⟨r,Z,u⟩:=(zm48 a).exists_rep z
 obtain ⟨s,X,v⟩:=(rep_std r.stage ℝ).exists_rep x
 have d:=(a.reidx r).reidx s
 have w:=u.reidx s
 have t:=(wrap48 d w v).mp h
 have e:=(plt (pmax v (pn v)) (pd (phnat d) (rep_std _ (2:ℝ)))).mp b
 exact ((center48 d w).eq_iff v).mpr ((t.and e).mono fun _ p=> p.1.small p.2)
universe w
variable {I:Obj.{w}}
def unwind (z:(Arr I (HZMod n))):(Arr I (fixed ℝ)):=
 (Prog.read _ (fun ρ=> ρ.1.1.2→ ℝ) (fun ρ=> fun i=> Leaf.torLift (ρ.2 i)) (Prog.push _ (fun ρ=> ρ.1.2→ ZMod ρ.2) _ (Prog.push _ (fun ρ=> ℕ) _ (Prog.push Unit (fun ρ=> Type w) _ Prog.empty I) n) z) (Arr I (fixed ℝ)) (doneClose _ _ (fun j3=> dischargeFixed _ _ _ I _ (rep_std _ (Type w)) (fun y4 h5=> dischargeFixed _ _ _ n _ (rep_std _ ℕ) (fun y6 h7=> discharge _ _ _ z _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h7)))) (fun r8 y9 h10=> doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (rep_std _ ℝ))))))))))
theorem unwind_small [HIdx I] {z:(Arr I (HZMod n))} {x:(Arr I (fixed ℝ))}
  (h: ∀ i,Wrap (z i) (x i))
  (b:hvnorm x< n/ 2):
  unwind z= x:=by
 apply arr_ext; intro i
 have:unwind z i= center (z i):=by
  obtain ⟨j,_,a⟩:=exists_rep_hy I
  obtain ⟨r,_,g⟩:=(rep_std j ℕ).exists_rep n
  obtain ⟨s,Z,u⟩:=(rep_arr (a.reidx r) (zm48 g)).exists_rep z
  obtain ⟨t,Y,v⟩:=((a.reidx r).reidx s).exists_rep i
  have c:=((a.reidx r).reidx s).reidx t
  have d:=(g.reidx s).reidx t
  have hZ:=u.reidx t
  have hW:Rep t.stage (unwind z) (fun l k=> torLift (Z (t l) k)):=by
   unfold unwind
   exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty c) d) hZ)
  exact (rep_ieval c (rep_std _ ℝ) hW v).unique
   (center48 d (rep_ieval c (zm48 d) hZ v))
 exact this.trans ((h i).small ((entry_le_hvnorm x i).trans_lt b))
open Matrix in
theorem covers_stir {n:ℕ} {ι κ:Type*} [Fintype ι]
  (A:Matrix κ ι ℤ) {z:ι→ ZMod n} {x:ι→ ℝ}
  (h: ∀ i,Covers (z i) (x i)) (i:κ):
  Covers (stir A z i) ((Frames.zm A*ᵥ x) i):=by
 refine Covers.sum (s:=Finset.univ) (fun j=> ?_)
 rw [zsmul_eq_mul]
 exact Covers.mul ⟨_,rfl,rfl⟩ (h j)
end OAI.NumberTheory.RankCircuits.Ramp
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
variable (S:Set Nat.Primes)
def mass (d:ℝ):ℝ:= ∑ q∈ patch S d,weight q
lemma mass_nonneg (d:ℝ):0≤ mass S d:=Finset.sum_nonneg fun _ _=> (weight_pos _).le
lemma kernel_sub (f g:PPIdx→ ℝ) (d:ℝ):
  kernel S f d- kernel S g d= kernel S (fun q=> f q- g q) d:=by
 simp [kernel,mul_sub,Finset.sum_sub_distrib]
lemma kernel_mul (f:PPIdx→ ℝ) (a d:ℝ):
  kernel S f d* a= kernel S (fun q=> f q* a) d:=by
 simp [kernel,Finset.sum_mul,mul_assoc]
lemma kernel_bound {f:PPIdx→ ℝ} {d B:ℝ} (h: ∀ q, |f q| ≤ B):
  |kernel S f d| ≤ mass S d* B:=by
 rw [mass,Finset.sum_mul]
 refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun q _=> ?_)
 rw [abs_mul,abs_of_nonneg (mul_nonneg (weight_pos _).le (tent_nonneg _))]
 exact mul_le_mul (mul_le_of_le_one_right (weight_pos _).le
  ((tent_le _).trans (by linarith [width_lt_half]))) (h q) (abs_nonneg _) (weight_pos _).le
lemma tent_lip (x y:ℝ): |tent x- tent y| ≤ |x- y| :=by
 have:=abs_le.mp (abs_abs_sub_abs_le_abs_sub x y)
 unfold tent
 rw [abs_le]
 grind [abs_nonneg]
lemma kernel_lip {f:PPIdx→ ℝ} {d d' B:ℝ} (h: ∀ q, |f q| ≤ B)
  (hd: |d-d'| ≤ 1/2):
  |kernel S f d- kernel S f d'| ≤ mass S d'* (|d-d'| * B):=by
 rw [kernel_eq_near S f hd,kernel, ← Finset.sum_sub_distrib,mass,Finset.sum_mul]
 refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun q _=> ?_)
 rw [← sub_mul, ← mul_sub,mul_assoc,abs_mul,abs_of_pos (weight_pos _),abs_mul]
 apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
 exact mul_le_mul ((tent_lip ..).trans (by rw [sub_sub_sub_cancel_right]))
  (h q) (abs_nonneg _) (abs_nonneg _)
lemma int_kernel {α:Type*} [MeasurableSpace α] {μ:Measure α}
  {f:α→ PPIdx→ ℝ} (h: ∀ q,Integrable (fun x=> f x q) μ) (d:ℝ):
  ∫ x,kernel S (f x) d ∂μ= kernel S (fun q=> ∫ x,f x q ∂μ) d:=by
 unfold kernel
 rw [integral_finsetSum _ (fun q _=> (h q).const_mul _)]
 simp_rw [integral_const_mul]
variable (θ:Nat.Primes→ ℝ)
def mixed (d a b:ℝ):ℝ:=kernel S (fun q=> clipCov (ppAngle θ q) a b) d
lemma mixed_bound (d a b:ℝ): |mixed S θ d a b| ≤ mass S d* 2:=
 kernel_bound S (fun _=> clipCov_le ..)
lemma K_bound (d:ℝ): |K S θ d| ≤ mass S d* 2:=by
 apply kernel_bound
 intro q
 rw [abs_mul,abs_of_pos (by norm_num)]
 exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)
lemma mixed_sub (d a b c e:ℝ):
  |mixed S θ d a b- mixed S θ d c e| ≤ mass S d* (2* (|a-c| + |b-e|)):=by
 rw [mixed,mixed,kernel_sub]
 exact kernel_bound S (fun q=> clipCov_sub ..)
lemma mixed_lip {d d' :ℝ} (hd: |d-d'| ≤ 1/2) (a b:ℝ):
  |mixed S θ d a b- mixed S θ d' a b| ≤ mass S d'* (|d-d'| * 2):=
 kernel_lip S (fun _=> clipCov_le ..) hd
lemma mixed_comm (d a b:ℝ):mixed S θ d a b= mixed S θ d b a:=by
 unfold mixed
 simp_rw [clipCov_comm _ a b]
lemma mixed_neg_left (d a b:ℝ):mixed S θ d (-a) b= -mixed S θ d a b:=by
 simp [mixed,kernel,clipCov_neg_left]
lemma mixed_neg_right (d a b:ℝ):mixed S θ d a (-b)= -mixed S θ d a b:=by
 simp [mixed,kernel,clipCov_neg_right]
lemma abs_mixed_abs (d a b:ℝ):
  |mixed S θ d (abs a) (abs b)| = |mixed S θ d a b| :=by
 rcases abs_cases a with h|h<;> rcases abs_cases b with k|k<;>
  simp [h.1,k.1,mixed_neg_left,mixed_neg_right]
lemma continuous_mixed:
   Continuous fun p:ℝ× ℝ× ℝ=> mixed S θ p.1 p.2.1 p.2.2:=by
 apply continuous_iff_continuousAt.mpr
 intro p
 refine ContinuousAt.congr (f:=fun x:ℝ× ℝ× ℝ=>
   ∑ q∈ patch S p.1,weight q* tent (x.1- shift q)*
    clipCov (ppAngle θ q) x.2.1 x.2.2) ?_ ?_
 · unfold tent
   apply Continuous.continuousAt
   apply continuous_finsetSum
   intro q _
   exact (show Continuous (fun x:ℝ× ℝ× ℝ=> weight q* max (width- |x.1- shift q|) 0) by fun_prop).mul ((continuous_clipCov (ppAngle θ q)).comp continuous_snd)
 · have hf:ContinuousAt Prod.fst p:=by fun_prop
   filter_upwards [hf.eventually (Metric.ball_mem_nhds _ (show (0:ℝ)<1/2 by norm_num))]
    with x hx
   rw [Real.dist_eq] at hx
   exact (kernel_eq_near S _ hx.le).symm
lemma measurable_mixed:
  Measurable fun p:ℝ× ℝ× ℝ=> mixed S θ p.1 p.2.1 p.2.2:=
 (continuous_mixed S θ).measurable
lemma mixed_tail (d:ℝ) {a:ℝ} (ha:0≤ a) (b:ℝ):
  |mixed S θ d a b- K S θ d* gain b| ≤ mass S d* (128* exp (-(a^2/16))):=by
 rw [mixed,K,kernel_mul,kernel_sub]
 exact kernel_bound S (fun q=> clipCov_tail _ ha _)
lemma mixed_sub_K (d:ℝ) {a b:ℝ} (ha:0≤ a) (hb:0≤ b):
  |mixed S θ d a b- K S θ d| ≤
   mass S d* (128* exp (-(a^2/16)))+ |K S θ d| * (64* exp (-(b^2/16))):=by
 apply (abs_sub_le _ (K S θ d* gain b) _).trans
 apply add_le_add (mixed_tail _ _ _ ha _)
 rw [← mul_sub_one,abs_mul]
 exact mul_le_mul_of_nonneg_left (gain_sub_one hb) (abs_nonneg _)
lemma mixed_heat (d a b t:ℝ) {u:ℝ} (hu:0< u) (hu' :u^2= 1+ t^2):
   ∫ x,mixed S θ d a (u*b+ t*x) ∂gauss=
    ∫ x,mixed S θ d (u*a+ t*x) b ∂gauss:=by
 unfold mixed
 rw [int_kernel,int_kernel]
 · simp_rw [clipCov_heat _ _ _ _ hu hu']
 all_goals
   intro q
   exact intable_c (by first | exact ((continuous_clipCov (ppAngle θ q)).comp (show Continuous (fun x:ℝ=> (a,u*b+t*x)) by fun_prop)).aestronglyMeasurable | exact ((continuous_clipCov (ppAngle θ q)).comp (show Continuous (fun x:ℝ=> (u*a+t*x,b)) by fun_prop)).aestronglyMeasurable) _ (fun _=> clipCov_le ..)
def MixedBound (d B:ℝ):Prop:=
 |K S θ d| ≤ B∧ ∀ a b, |mixed S θ d a b| ≤ B
def MixedPoly:Prop:=
 ∃ (C:ℝ) (n:ℕ),0< C∧ ∀ d,0≤ d→ MixedBound S θ d (C* (1+d)^n)
lemma MixedPoly.poly_K {S θ} (h:MixedPoly S θ):polyBound (K S θ):=by
 obtain ⟨C,n,hC,h⟩:=h
 exact ⟨C,n,hC,fun d hd=> (h d hd).1⟩
lemma mixed_extrapolate {d B:ℝ} (hd:0≤ d)
   (h: ∀ a∈ Set.Icc 0 d, ∀ b∈ Set.Icc 0 d, |mixed S θ d a b| ≤ B):
   MixedBound S θ d (B+ 512* mass S d* exp (-(d^2/16))):=by
 have hp:=mass_nonneg S d
 constructor
 · have htri (x y:ℝ): |y| ≤ |x| + |x-y| :=by
     simpa using abs_sub x (x-y)
   apply (htri (mixed S θ d d d) _).trans
   apply add_le_add (h d ⟨hd,le_rfl⟩ d ⟨hd,le_rfl⟩)
   apply (mixed_sub_K S θ d hd hd).trans
   have:=mul_le_mul_of_nonneg_right (K_bound S θ d) (exp_pos (-(d^2/16))).le
   linarith [mul_nonneg hp (exp_pos (-(d^2/16))).le]
 intro a b
 rw [← abs_mixed_abs]
 have hm (x:ℝ):min |x| d∈ Set.Icc 0 d:=⟨le_min (abs_nonneg _) hd,min_le_right ..⟩
 have hone (x y:ℝ):
     |mixed S θ d (abs x) y| ≤
     |mixed S θ d (min (abs x) d) y| + 256* mass S d* exp (-(d^2/16)):=by
   rcases le_total |x| d with hx|hx
   · rw [min_eq_left hx]
     exact le_add_of_nonneg_right (by positivity)
   rw [min_eq_right hx]
   have hx' :=(mixed_tail S θ d (abs_nonneg x) y).trans
     (show _≤ mass S d* (128* exp (-(d^2/16))) by gcongr)
   rw [abs_le]
   constructor<;> linarith only [
     abs_le.mp hx',abs_le.mp (mixed_tail S θ d hd y),
     abs_le.mp (le_refl |mixed S θ d d y|)]
 apply (hone a _).trans
 rw [mixed_comm]
 linarith only [hone b (min |a| d),h _ (hm b) _ (hm a)]
lemma MixedBound.mono {S θ d B B'} (h:MixedBound S θ d B) (hh:B≤ B'):
   MixedBound S θ d B' :=
 ⟨h.1.trans hh,fun a b=> (h.2 a b).trans hh⟩
lemma mixedPoly_of_eventually (hf:KernelFacts S) {C:ℝ} (hC:0≤ C) {n:ℕ}
   (h: ∀ᶠ d in atTop, ∀ a∈ Set.Icc 0 d, ∀ b∈ Set.Icc 0 d,
    |mixed S θ d a b| ≤ C* (1+d)^n):MixedPoly S θ:=by
 obtain ⟨T,hT⟩:=eventually_atTop.1 h
 obtain ⟨M,hM,hM'⟩:=hf.patch_mass
 change ∀ d,mass S d≤ _ at hM'
 refine ⟨C+ 512*M*exp 1+ M*exp (T/2)*2,n,by positivity,fun d hd=> ?_⟩
 have hp:1≤ (1+d)^n:=one_le_pow₀ (by linarith)
 rcases le_total T d with ht|ht
 · apply (mixed_extrapolate _ _ hd (hT d ht)).mono
   rw [add_mul]
   apply le_add_of_le_of_nonneg _ (by positivity)
   rw [add_mul]
   gcongr 1
   calc
    _≤ 512* (M* exp (d/2))* exp (-(d^2/16)):=by gcongr; exact hM' _
    _= 512* M* exp (d/2+ -(d^2/16)):=by rw [exp_add]; ring
    _≤ 512* M* exp 1:=by gcongr; linarith [sq_nonneg (d-4)]
    _≤ _:=le_mul_of_one_le_right (by positivity) hp
 · apply MixedBound.mono ⟨K_bound ..,mixed_bound S θ d⟩
   rw [add_mul]
   apply le_add_of_nonneg_of_le (by positivity)
   apply le_trans _ (le_mul_of_one_le_right (by positivity) hp)
   gcongr
   exact (hM' d).trans (by gcongr)
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
namespace Lap
def profiles (f g:ℝ→ ℝ) (a b:Bool):ℝ→ ℝ:=
 if a= b then f else g
def cut (U D:ℝ) (f:ℝ→ ℝ) (x:ℝ):=
 if 100< x∧ x≤ U then f x else-D
def score (t U D:ℝ) (f:ℝ→ ℝ):= ∫ x,cut U D f x ∂expo t
variable {f g:ℝ→ ℝ} {U D:ℝ}
lemma measurable_cut (hf:Continuous f):Measurable (cut U D f):=
 Measurable.ite measurableSet_Ioc hf.measurable measurable_const
lemma bounded_cut (U D:ℝ) (hf:Continuous f): ∃ C, ∀ x, |cut U D f x| ≤ C:=by
 obtain ⟨b,hb⟩:=(isCompact_Icc (a:=100) (b:=U)).bddAbove_image hf.abs.continuousOn
 refine ⟨max b |-D|,fun x=> ?_⟩
 unfold cut
 split
 · rename_i h
   exact le_max_of_le_left (hb ⟨x,⟨h.1.le,h.2⟩,rfl⟩)
 · exact le_max_right ..
lemma intable_cut (hf:Continuous f) (μ:Measure ℝ) [IsFiniteMeasure μ]:
  Integrable (cut U D f) μ:=by
 obtain ⟨C,h⟩:=bounded_cut U D hf
 exact intable_c (measurable_cut hf).aestronglyMeasurable C h
private lemma mixture {α:Type*} [MeasurableSpace α] (G:α× α→ ℝ)
  (hi: ∀ μ:Measure (α× α),[IsFiniteMeasure μ]→ Integrable G μ)
  (h: ∀ ρ:Measure α,[IsProbabilityMeasure ρ]→ ∫ z,G z ∂ρ.prod ρ≤ 0)
  (μ ν:Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]:
  (∫ z,G z ∂μ.prod μ)+ (∫ z,G z ∂μ.prod ν)+
  ((∫ z,G z ∂ν.prod μ)+ (∫ z,G z ∂ν.prod ν))≤ 0:=by
 have:IsProbabilityMeasure ((2:ENNReal)⁻¹• (μ+ν)):=by
  constructor
  simp only [smul_apply,add_apply,measure_univ,smul_eq_mul,one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
 specialize h ((2:ENNReal)⁻¹• (μ+ν))
 rw [Measure.prod_smul_right,Measure.prod_smul_left,integral_smul_measure,
  integral_smul_measure,smul_eq_mul,smul_eq_mul,ENNReal.toReal_inv,
  ENNReal.toReal_ofNat,
  Measure.add_prod,Measure.prod_add,Measure.prod_add,
  integral_add_measure (hi _) (hi _),integral_add_measure (hi _) (hi _),
  integral_add_measure (hi _) (hi _)] at h
 linarith
lemma law_test (hf:Continuous f) (hg:Continuous g)
  (h:LawBound (patchScore U D (profiles f g)))
  {s t:ℝ} (hs:0< s) (ht:0< t):
  score s U D f+ score t U D f+
    2* (s/(s+t)* score s U D g+ t/(s+t)* score t U D g)≤ 0:=by
 let G (z:(Bool× ℝ)× Bool× ℝ):=
  cut U D (profiles f g z.1.1 z.2.1) |z.1.2-z.2.2|
 have hi (μ:Measure _) [IsFiniteMeasure μ]:Integrable G μ:=by
  unfold G profiles
  simp_rw [apply_ite (cut U D),ite_apply]
  obtain ⟨C,hC⟩:=bounded_cut U D hf
  obtain ⟨B,hB⟩:=bounded_cut U D hg
  exact intable_c (Measurable.aestronglyMeasurable (Measurable.ite
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))
    ((measurable_cut hf).fun_comp (by fun_prop))
    ((measurable_cut hg).fun_comp (by fun_prop)))) (max C B) (by
     intro z; split
     · exact le_max_of_le_left (hC _)
     · exact le_max_of_le_right (hB _))
 let L a t:Measure (Bool× ℝ):=(expo t).map (Prod.mk a)
 have hp (a:Bool) {u} (hu:0< u):IsProbabilityMeasure (L a u):=by
  have:=prob hu
  infer_instance
 have eq {u v} (hu:0< u) (hv:0< v) (a b:Bool):
    ∫ z,G z ∂(L a u).prod (L b v)=
     u/(u+v)* score u U D (profiles f g a b)+
     v/(v+u)* score v U D (profiles f g a b):=by
  have:=prob hu
  have:=prob hv
  have:=hp a hu
  have:=hp b hv
  have hl a t:MeasurePreserving (Prod.mk a) (expo t) (L a t):=⟨by fun_prop,rfl⟩
  have hm:=(hl a u).prod (hl b v)
  rw [← int_map hm G (hi _).aestronglyMeasurable]
  exact int_distance hu hv (cut U D (profiles f g a b))
    (hm.integrable_comp_of_integrable (hi _))
 have:=hp false hs
 have:=hp true ht
 have hh:=mixture G hi (fun ρ _=> h ρ (hi _)) (L false s) (L true t)
 have half {x:ℝ} (hx:0< x):x/(x+x)= 1/2:=by field_simp; ring
 rw [eq hs hs,eq hs ht,eq ht hs,eq ht ht,
  half hs,half ht,add_comm t s] at hh
 simp only [profiles, ↓reduceIte,Bool.true_eq_false,Bool.false_eq_true] at hh
 linarith only [hh]
lemma law_rank (hf:Continuous f)
  (h:LawBound (patchScore U D (profiles f f)))
  {t:ℝ} (ht:0< t):score t U D f≤ 0:=by
 have hh:=law_test hf hf h ht ht
 rw [show t/(t+t)= 1/2 by field_simp; ring] at hh
 linarith
end Lap
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
private lemma quarter_avg {α:Type*} [MeasurableSpace α] {μ ν:Measure α}
  [IsFiniteMeasure μ]
  {f:α→ α} (h:MeasurePreserving f μ ν)
  {F:α→ ℝ} (hm:Measurable F) {c B:ℝ} (hb: ∀ x, |F x| ≤ B)
  (hc: ∀ x,F x+ F (f x)= 2*c):
  ((∫ x,F x ∂μ)+ ∫ x,F x ∂ν)/ 2= μ.real Set.univ* c:=by
 rw [← int_map h F hm.aestronglyMeasurable, ← integral_add
  (intable_c hm.aestronglyMeasurable _ hb)
  (intable_c (hm.fun_comp h.measurable).aestronglyMeasurable _ (fun _=> hb _))]
 simp_rw [hc,integral_const,smul_eq_mul]
 ring
open Set
lemma Rail.avg {p:Nat.Primes} {d θ:ℝ} (R:Rail d θ)
   (ht:TraceAngle p θ) {F:ℝ× ℝ→ ℝ} (hm:Measurable F)
   {B c:ℝ} (hb: ∀ v, |F v| ≤ B)
   (hc: ∀ u v,F (u,v)+ F (v,-u)= 2*c)
   {φ:ℝ} (hφ:φ= θ∨ φ= 2*θ) (a b:ℝ):
   ShiftMean
     (fun t=> ∫ z,F (pairAt φ z.2) ∂R.strip (Ioc (t+a) (t+b)))
     (max (b-a) 0* ∫ v,F v ∂pair φ):=by
 rw [← int_map (pair_mp φ) F hm.aestronglyMeasurable]
 have vol (t:ℝ):(volume.restrict (Ioc (t+a) (t+b))).real univ= max (b-a) 0:=by
   rw [measureReal_def,Measure.restrict_apply_univ, ← measureReal_def,
     volume_real_Ioc,add_sub_add_left_eq_sub]
 by_cases h:θ≠ π/2
 · apply ShiftMean.of_eq
   intro t
   rw [R.strip_gaussian (ht.irrational h) measurableSet_Ioc measure_Ioc_lt_top.ne,
     integral_fun_snd (fun v=> F (pairAt φ v)),vol,smul_eq_mul]
 push Not at h
 subst θ
 rcases hφ with rfl|rfl
 · have eq (v):pairAt (π/2) v= v:=by simp [pairAt]
   simp_rw [eq]
   have mp:MeasurePreserving (fun v=> (v.2,-v.1)) (gauss.prod gauss) (gauss.prod gauss):=by
     have swap:MeasurePreserving Prod.swap (gauss.prod gauss) (gauss.prod gauss):=
      ⟨by fun_prop,Measure.prod_swap⟩
     exact ((MeasurePreserving.id gauss).prod gauss_neg).comp swap
   have val:=quarter_avg mp hm hb (c:=c) (fun v=> hc v.1 v.2)
   rw [add_self_div_two,probReal_univ,one_mul] at val
   rw [val]
   apply ShiftMean.of_step d
   intro t
   have mps:=R.strip_step_Ioc 1 (t+a) (t+b)
   simp only [Nat.cast_one,one_mul,add_right_comm t _ d] at mps
   rw [quarter_avg mps (hm.fun_comp measurable_snd) (c:=c)
      (fun z=> hb z.2) (fun z=> by simpa [railShift,rot] using hc z.2.1 z.2.2)]
   rw [measureReal_def,R.strip_univ measurableSet_Ioc, ← measureReal_def,volume_real_Ioc,add_sub_add_left_eq_sub]
 · have eq (v):pairAt (2*(π/2)) v= (v.1,-v.1):=by
     rw [show 2*(π/2)= π by ring]
     simp [pairAt]
   simp_rw [eq]
   apply ShiftMean.of_eq
   intro t
   have hh:=int_map (R.strip_marginal (s:=Ioc (t+a) (t+b)) measurableSet_Ioc)
     (fun v=> F (v.2,-v.2)) (by exact (hm.fun_comp (by fun_prop)).aestronglyMeasurable)
   rw [integral_fun_snd (fun x=> F (x,-x)),vol,smul_eq_mul] at hh
   rw [integral_fun_fst (fun x=> F (x,-x)),probReal_univ,one_smul]
   exact hh
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
namespace Strip
variable (q:Strip) (d:Recipe)
def δ:=1/ (d.N* √q.s)
def D:=q.b* q.δ d
def ramp (j:ℕ):=(2* j* q.C/ d.N)* q.δ d
theorem δ_pos:0< q.δ d:=by
 unfold δ
 have hN:(0:ℝ)< d.N:=zero_lt_one.trans_le d.casts
 exact div_pos zero_lt_one (mul_pos hN (Real.sqrt_pos.2 q.s_pos))
theorem D_pos:0< q.D d:=by
 unfold D
 exact mul_pos (zero_lt_one.trans_le q.bank_one) (q.δ_pos d)
def paint (i u x v:ℝ):=
 let V:=exp ((q.x-x)/2)*v
 q.δ d* (-(q.σ*i)*Window.clip q.C V- d.η*u*Window.clip (q.C/d.η) V)
theorem paint_abs (i u x v:ℝ):
  |q.paint d i u x v| ≤ q.δ d* (q.C* (|i|+|u|)):=by
 let V:=exp ((q.x-x)/2)*v
 have hη:=d.jitter
 have h:=clip_le_left q.C V
 have h' :=clip_le_left (q.C/d.η) V
 dsimp only [paint]
 rw [abs_mul,abs_of_pos (q.δ_pos d)]
 apply mul_le_mul_of_nonneg_left _ (q.δ_pos d).le
 change |-(q.σ*i)*Window.clip q.C V- d.η*u*Window.clip (q.C/d.η) V| ≤ _
 apply (abs_sub _ _).trans
 rw [abs_mul,abs_neg,abs_mul,abs_mul,abs_mul]
 rw [abs_of_pos hη,show |q.σ| = 1 by rcases q.sign with e|e<;> simp [e],one_mul]
 rw [abs_of_pos q.clip] at h
 rw [abs_of_pos (div_pos q.clip hη:0< q.C/d.η)] at h'
 have hh:=(le_div_iff₀ hη).mp h'
 linear_combination |i| *h+ |u| *hh
theorem continuous_paint (i u x:ℝ):
 Continuous (q.paint d i u x):=by unfold paint; fun_prop [Window.clip]
theorem paint_zero (i u x:ℝ):
  ∫ v,q.paint d i u x v ∂gauss= 0:=by
 have h (v:ℝ):q.paint d i u x (-v)= -q.paint d i u x v:=by
  simp only [paint,mul_neg,clip_neg]; ring
 have p:=int_map gauss_neg (q.paint d i u x) (q.continuous_paint d i u x).aestronglyMeasurable
 simp_rw [h,integral_neg] at p
 linarith
theorem exp_transfer (x:ℝ):
  q.δ d* exp ((q.x-x)/2)= exp (-x/2)/ d.N:=by
 simp only [δ,s,← exp_half]
 rw [show (q.x-x)/2=q.x/2+ -x/2 by ring,exp_add]
 have hN:0< (d.N:ℝ):=by nlinarith [d.casts]
 field_simp
private theorem clip_norm (x:ℝ):
  exp ((q.x-x)/2)* q.clipAt x= q.C:=by
 rw [clipAt,mul_left_comm,← exp_add,show (q.x-x)/2+ (x-q.x)/2=0 by ring,exp_zero,mul_one]
theorem paint_band (i u x v:ℝ):
  q.paint d i u x v= exp (-x/2)/d.N*
   (-(q.σ*i)*Window.clip (q.clipAt x) v-
    d.η*u*Window.clip (q.clipAt x/d.η) v):=by
 have a:=clip_scale (exp_pos ((q.x-x)/2)).le
 have h:=a (q.clipAt x) v
 have j:=a (q.clipAt x/d.η) v
 rw [clip_norm] at h
 rw [← mul_div_assoc,clip_norm] at j
 simp only [paint,h,j,← q.exp_transfer d x]
 ring
theorem D_band (x:ℝ):
  q.D d= exp (-x/2)/d.N* q.bankAt x:=by
 rw [D,← q.exp_transfer d x,bankAt,mul_assoc,
  mul_left_comm (exp ((q.x-x)/2)), ← exp_add,
  show (q.x-x)/2+(x-q.x)/2=0 by ring,exp_zero]
 ring
private def P₀ (r:Strip) (h x y v w:ℝ):=
 q.D d* r.D d+ q.paint d 1 0 x v* r.paint d h 0 y w+
  (q.paint d 0 1 x v* r.paint d 0 1 y w)/3
private lemma pair₀ (r:Strip) (h x y v w:ℝ):
  q.P₀ d r h x y v w=
   exp (-x/2)/ d.N* (exp (-y/2)/ d.N)*
   (q.bankAt x* r.bankAt y+
    (q.σ* r.σ* h)*
     (Window.clip (q.clipAt x) v* Window.clip (r.clipAt y) w)+
    d.η^2/3*
     (Window.clip (q.clipAt x/d.η) v* Window.clip (r.clipAt y/d.η) w)):=by
 unfold P₀
 rw [q.D_band d x,r.D_band d y]
 simp only [paint_band]
 ring
private def factor (r:Strip) (p:PPIdx) (y:ℝ):=
 q.m*q.s* (r.m*r.s)* (logp p.1* exp (-y))
private lemma pair_pay (r:Strip) (h x y:ℝ) (p:PPIdx)
  (hxy:y= x+ shift p) (v w:ℝ):
  q.factor r p y* q.P₀ d r h x y v w=
   Window.weight p/ d.N^2* q.pay r d (q.σ*r.σ*h) x y v w:=by
 rw [pair₀,pay,← mul_assoc,← mul_assoc (Window.weight p/ _)]
 congr 1
 simp only [factor,s,Window.weight,f,div_eq_mul_inv,← mul_assoc]
 have e:exp q.x* exp r.x* exp (-y)* exp (-x* 2⁻¹)* exp (-y* 2⁻¹)=
   exp (-shift p* 2⁻¹)* exp (q.x-x)* exp (r.x-y):=by
  simp only [← exp_add,hxy]; congr 1; ring
 rw [← inv_pow]
 linear_combination q.m* r.m* logp p.1* ((d.N:ℝ)⁻¹)^2* e
private lemma paint_linear (i u x v:ℝ):
  q.paint d i u x v= i* q.paint d 1 0 x v+ u* q.paint d 0 1 x v:=by
 unfold paint
 ring
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
 {V W:Ω→ ℝ}
lemma paint_prod_int (r:Strip) (i u i' u' x y:ℝ)
   (hv:Measurable V) (hw:Measurable W):
   Integrable (fun z=> q.paint d i u x (V z)* r.paint d i' u' y (W z)) μ:=by
 have h:=
   ((q.continuous_paint d i u x).measurable.comp hv).mul
    ((r.continuous_paint d i' u' y).measurable.comp hw)
 apply intable_c
 · exact h.aestronglyMeasurable
 · intro z
   rw [abs_mul]
   exact mul_le_mul (q.paint_abs ..) (r.paint_abs ..) (abs_nonneg _)
    (mul_nonneg (q.δ_pos d).le (mul_nonneg q.clip.le (add_nonneg (abs_nonneg _) (abs_nonneg _))))
theorem polar_paint (r:Strip) (p:PPIdx) (h x y:ℝ)
  (hxy:y= x+ shift p) (hv:Measurable V) (hw:Measurable W):
  ∃ A B:ℝ, ∀ i u:ℝ,i= 1∨ i= -1→
   q.m*q.s* (r.m*r.s)* (logp p.1* exp (-y))*
   (q.D d* r.D d+
    ∫ z,q.paint d i u x (V z)* r.paint d (h*i) u y (W z) ∂μ)=
   Window.weight p/ d.N^2*
    (∫ z,q.pay r d (q.σ*r.σ*h) x y (V z) (W z) ∂μ)+
   i*u* A+ (u^2- 1/3)*B:=by
 let D:=q.D d* r.D d
 let F:=q.factor r p y
 let g (i u i' u' :ℝ) (z:Ω):=
  q.paint d i u x (V z)* r.paint d i' u' y (W z)
 have hg (i u i' u'):Integrable (g i u i' u') μ:=
  q.paint_prod_int d r i u i' u' x y hv hw
 let P z:=D+ g 1 0 h 0 z+ g 0 1 0 1 z/3
 let Y z:=g 0 1 0 1 z
 let X z:=g 1 0 0 1 z+ g 0 1 h 0 z
 have hP:Integrable P μ:=((integrable_const _).add (hg ..)).add ((hg ..).div_const _)
 have hY:Integrable Y μ:=hg ..
 have hX:Integrable X μ:=(hg ..).add (hg ..)
 refine ⟨F* ∫ z,X z ∂μ,F* ∫ z,Y z ∂μ, ?_⟩
 intro i u hi
 have ep:
   Window.weight p/ d.N^2*
    (∫ z,q.pay r d (q.σ*r.σ*h) x y (V z) (W z) ∂μ)=
   F* ∫ z,P z ∂μ:=by
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z=> (q.pair_pay d r h x y p hxy ..).symm)
 have eg z:
   D+ g i u (h*i) u z= P z+ i*u* X z+ (u^2- 1/3)*Y z:=by
  have e (v:ℝ):
    r.paint d (h*i) u y v= i* r.paint d h 0 y v+ u* r.paint d 0 1 y v:=by
   unfold paint
   ring
  unfold P X Y g
  rw [q.paint_linear d i u,e]
  rcases hi with rfl|rfl<;> ring
 have ec:D+ ∫ z,g i u (h*i) u z ∂μ=
   (∫ z,P z ∂μ)+ i*u* (∫ z,X z ∂μ)+ (u^2- 1/3)*(∫ z,Y z ∂μ):=by
  have e:=integral_congr_ae (μ:=μ) (Eventually.of_forall eg)
  rwa [integral_add (integrable_const _) (hg ..),integral_const,probReal_univ,one_smul,
   integral_add (show Integrable (fun z=> P z+ i*u*X z) μ from hP.add (hX.const_mul _)) (hY.const_mul _),
   integral_add hP (hX.const_mul _),integral_const_mul,integral_const_mul] at e
 rw [ep]
 change F* (D+ ∫ z,g i u (h*i) u z ∂μ)= _
 rw [ec]; ring
end Strip
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
lemma bank_nonneg (X:ℝ):0≤ bank X:=by unfold bank; positivity
lemma jitter_pos (X:ℝ):0< jitter X:=by unfold jitter; positivity
lemma jitWeight_nonneg (X:ℝ):0≤ jitWeight X:=by unfold jitWeight; positivity
namespace Palette
variable (P:Palette) (X:ℝ)
abbrev two:=P.law.prod P.law
lemma swap:MeasurePreserving Prod.swap P.two P.two:=⟨by fun_prop,Measure.prod_swap⟩
lemma meas_b:Measurable (P.b X):=by unfold b; have hz:=P.meas_z; fun_prop
lemma meas_fb:Measurable (P.fb X):=by unfold fb; have hf:=P.meas_f; have hb:=P.meas_b X; fun_prop
lemma meas_ff:Measurable P.ff:=by unfold ff; have hf:=P.meas_f; fun_prop
lemma ff_pos (a:Two):0< P.ff a:=mul_pos (P.f_pos _) (P.f_pos _)
lemma ff_int:Integrable P.ff P.two:=
 let i:Integrable (fun a:Style=> P.f a.1) P.law:=
  measurePreserving_fst.integrable_comp_of_integrable P.intable_f
 i.mul_prod i
lemma ff_le (a:Two):P.ff a≤ 2*2:=
 mul_le_mul (P.f_le _) (P.f_le _) (P.f_pos _).le (by norm_num)
lemma int_ff: ∫ a,P.ff a ∂P.two= 1:=by
 unfold ff
 rw [integral_prod_mul (fun a:Style=> P.f a.1) (fun a:Style=> P.f a.1),
  law_f,one_mul]
lemma abs_weighted {F:Two→ ℝ} {B:ℝ} (h: ∀ a, |F a| ≤ B):
   |∫ a,P.ff a* F a ∂P.two| ≤ B:=by
 apply abs_int_bound (fun a=> P.ff a* B) (P.ff_int.mul_const B)
 · intro a
   rw [abs_mul,abs_of_pos (P.ff_pos _)]
   exact mul_le_mul_of_nonneg_left (h a) (P.ff_pos _).le
 · rw [integral_mul_const,int_ff,one_mul]
lemma intable_weighted {F:Two→ ℝ} (hm:Measurable F) {B:ℝ} (h: ∀ a, |F a| ≤ B):
  Integrable (fun a=> P.ff a* F a) P.two:=by
 apply intable_of_bound _ (P.ff_int.mul_const B)
  (P.meas_ff.mul hm).aestronglyMeasurable
 intro a
 rw [Pi.mul_apply,abs_mul,abs_of_pos (P.ff_pos _)]
 exact mul_le_mul_of_nonneg_left (h _) (P.ff_pos _).le
lemma b_nonneg (a:Style):0≤ P.b X a:=
 mul_nonneg (bank_nonneg _) (zero_le_one.trans (P.z_lower _))
lemma abs_b (a:Style): |P.b X a| ≤ bank X* 2:=by
 rw [abs_of_nonneg (P.b_nonneg _ _)]
 exact mul_le_mul_of_nonneg_left (P.z_le _) (bank_nonneg _)
lemma abs_fb (a:Style): |P.fb X a| ≤ 2* (bank X* 2):=by
 rw [fb,abs_mul,abs_of_pos (P.f_pos _)]
 exact mul_le_mul (P.f_le _) (P.abs_b _ _) (abs_nonneg _) (by norm_num)
lemma fb_int:Integrable (P.fb X) P.law:=
 intable_c (P.meas_fb X).aestronglyMeasurable _ (P.abs_fb X)
def bankAvg:= ∫ a,P.fb X a ∂P.law
def zCoeff:=P.bankAvg X^ 2
lemma zCoeff_le: |P.zCoeff X| ≤ (2* (bank X* 2))^2:=by
 rw [zCoeff,abs_pow]
 gcongr
 exact abs_int_le (P.abs_fb X)
def covAvg (φ t:ℝ):=
 ∫ a,P.ff a* clipCov φ (P.C a.1/ t) (P.C a.2/ t) ∂P.two
lemma intable_cov (φ t:ℝ):
  Integrable (fun a=> P.ff a* clipCov φ (P.C a.1/ t) (P.C a.2/ t)) P.two:=
 P.intable_weighted (by have hc:=P.meas_C; exact (measurable_clipCov φ).fun_comp (f:=fun a:Two=> (P.C a.1/t,P.C a.2/t)) (by fun_prop)) (fun _=> clipCov_le ..)
lemma covAvg_le (φ t:ℝ): |P.covAvg φ t| ≤ 2:=
 P.abs_weighted (fun _=> clipCov_le ..)
variable (S:Set Nat.Primes) (θ:Nat.Primes→ ℝ)
def mixedAvg (t d:ℝ):=
 kernel S (fun q=> P.covAvg (ppAngle θ q) t) d
lemma cont_mixedAvg (t:ℝ):Continuous (P.mixedAvg S θ t):=continuous_kernel ..
lemma mixedAvg_le (t d:ℝ): |P.mixedAvg S θ t d| ≤ mass S d* 2:=
 kernel_bound S (fun _=> P.covAvg_le ..)
lemma mixedAvg_lip (t:ℝ) {d d' :ℝ} (hd: |d-d'| ≤ 1/2):
  |P.mixedAvg S θ t d- P.mixedAvg S θ t d'| ≤ mass S d'* (|d-d'| * 2):=
 kernel_lip S (fun _=> P.covAvg_le ..) hd
lemma mixedAvg_int (t d:ℝ):
  P.mixedAvg S θ t d=
   ∫ a,P.ff a* mixed S θ d (P.C a.1/ t) (P.C a.2/ t) ∂P.two:=by
 rw [mixedAvg]
 unfold covAvg
 rw [← int_kernel S (f:=fun a q=> P.ff a*
  clipCov (ppAngle θ q) (P.C a.1/ t) (P.C a.2/ t)) (fun q=> P.intable_cov _ _)]
 apply integral_congr_ae
 exact .of_forall fun a=> by
  dsimp only
  rw [mul_comm (P.ff a) (mixed ..),mixed,kernel_mul]
  simp_rw [mul_comm (P.ff a)]
lemma mixedAvg_bound (t:ℝ) {d B:ℝ} (h:MixedBound S θ d B):
  |P.mixedAvg S θ t d| ≤ B:=by
 rw [mixedAvg_int]
 exact P.abs_weighted fun _=> h.2 ..
def scalar (d:ℝ):=
 P.zCoeff X* Z S d+ jitWeight X* P.mixedAvg S θ (jitter X) d
def angular (χ:Color) (d:ℝ):=
 P.mixedAvg S (colored θ χ) 1 d
def cellAvg (χ:Color) (i d:ℝ):=
 P.scalar X S θ d+ i* P.angular S θ χ d
def echoAvg (χ:Color) (ζ g i d:ℝ):=
 P.cellAvg X S θ χ i d+ exp (-g/2)* (
  P.cellAvg X S θ χ (ζ*i) (g+d)+
  P.cellAvg X S θ χ (ζ*i) (g-d))
end Palette
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
def radius (X x:ℝ):ℝ:=3* X^4+ X^3* clip X x
lemma continuous_radius:Continuous fun p:ℝ× ℝ=> radius p.1 p.2:=by
 unfold radius; fun_prop [clip]
lemma measurable_radius:Measurable fun p:ℝ× ℝ=> radius p.1 p.2:=
 continuous_radius.measurable
lemma radius_mem {X:ℝ} (h:0≤ X) (x:ℝ):
  radius X x∈ Set.Icc (2* X^4) (4* X^4):=by
 have hc:=clip_le_left X x
 rw [abs_of_nonneg h,abs_le] at hc
 have hp:=pow_nonneg h 3
 unfold radius
 constructor<;> linarith only [
  mul_le_mul_of_nonneg_left hc.1 hp,mul_le_mul_of_nonneg_left hc.2 hp]
variable {S:Set Nat.Primes} {θ:Nat.Primes→ ℝ}
private lemma bulk {X d a b M B:ℝ} (hX:64≤ X) (hd:d≤ X^13)
   (ha:X^7≤ a) (hb:X≤ b)
   (hM:0≤ M) (hm:mass S d≤ M* exp (d/2)) (hk: |K S θ d| ≤ B):
   |mixed S θ d a b- K S θ d| ≤ (128*M+ 64*B)* exp (-X):=by
 have hX1:1≤ X:=by linarith
 have hx:=zero_le_one.trans hX1
 have hB:=(abs_nonneg _).trans hk
 apply (mixed_sub_K _ _ _ ((pow_nonneg hx 7).trans ha) (hx.trans hb)).trans
 rw [add_mul]
 apply add_le_add
 · apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
   calc
    _= 128*M* exp (d/2+ -(a^2/16)):=by rw [exp_add]; ring
    _≤ _:=by
     have h₁:X≤ X^13:=le_self_pow₀ hX1 (by decide)
     have h₂:(X^7)^2≤ a^2:=by gcongr
     gcongr
     linarith only [hd,h₁,h₂,mul_le_mul_of_nonneg_right hX (pow_nonneg hx 13),hx]
 · rw [← mul_assoc,mul_comm _ (64:ℝ)]
   gcongr
   have h₁:X^2≤ b^2:=by gcongr
   linarith only [h₁,hx,mul_le_mul_of_nonneg_right hX hx]
lemma transfer_bound {X d a z M B:ℝ} (hX:64≤ X) (hd:d≤ X^13)
  (ha:2* X^4≤ a) (hz:1≤ z)
  (hM:0≤ M) (hm:mass S d≤ M* exp (d/2)) (hk:MixedBound S θ d B):
  |(∫ x,mixed S θ d a (z* radius X x) ∂gauss)- K S θ d| ≤
    (128*M+ 72*B)* exp (-X):=by
 have h₁:1≤ X:=by linarith
 have hx:0< X:=by linarith
 have hB:=(abs_nonneg _).trans hk.1
 let t:=z* X^3
 let u:= √(1+t^2)
 have ht:X^3≤ t:=le_mul_of_one_le_left (by positivity) hz
 have ht' :=(one_le_pow₀ h₁).trans ht
 have hu:0< u:=by unfold u; positivity
 have hu' :u^2= 1+t^2:=sq_sqrt (by positivity)
 have tu:t≤ u:=by nlinarith only [hu,hu']
 have ut:u≤ 3*t:=by nlinarith only [hu,hu',ht']
 let b:=(3*t*X)/u
 have hub:u*b= 3*t*X:=mul_div_cancel₀ _ hu.ne'
 have hb:X≤ b:=(le_div_iff₀ hu).mpr (by rw [mul_comm X]; gcongr)
 let f (x:ℝ):=
  mixed S θ d a (z* radius X x)- mixed S θ d a (u*b+ t*x)
    + mixed S θ d (u*a+ t*x) b- K S θ d
 have heq: ∫ x,f x ∂gauss=
    (∫ x,mixed S θ d a (z* radius X x) ∂gauss)- K S θ d:=by
  have i₁:Integrable (fun x=> mixed S θ d a (z* radius X x)) gauss:=
    intable_c (by exact ((continuous_mixed S θ).comp (show Continuous (fun x:ℝ=> (d,a,z* radius X x)) by fun_prop [radius,clip])).aestronglyMeasurable) B (fun _=> hk.2 ..)
  have i₂:Integrable (fun x=> mixed S θ d a (u*b+ t*x)) gauss:=
    intable_c (by exact ((continuous_mixed S θ).comp (show Continuous (fun x:ℝ=> (d,a,u*b+t*x)) by fun_prop [radius,clip])).aestronglyMeasurable) B (fun _=> hk.2 ..)
  have i₃:Integrable (fun x=> mixed S θ d (u*a+ t*x) b) gauss:=
    intable_c (by exact ((continuous_mixed S θ).comp (show Continuous (fun x:ℝ=> (d,u*a+t*x,b)) by fun_prop [radius,clip])).aestronglyMeasurable) B (fun _=> hk.2 ..)
  unfold f
  rw [integral_sub _ (integrable_const _),integral_add _ i₃,
    integral_sub i₁ i₂,integral_const,probReal_univ,one_smul,
    mixed_heat S θ d a b t hu hu',sub_add_cancel]
  · exact i₁.sub i₂
  · exact (i₁.sub i₂).add i₃
 have hf (x:ℝ): |f x| ≤ 4*B:=by
  unfold f
  rw [abs_le]
  constructor<;> linarith only [abs_le.mp hk.1,
    abs_le.mp (hk.2 a (z* radius X x)),abs_le.mp (hk.2 a (u*b+ t*x)),
    abs_le.mp (hk.2 (u*a+ t*x) b)]
 have hf' (x:ℝ) (h: |x| ≤ X): |f x| ≤ (128*M+ 64*B)* exp (-X):=by
  have:z* radius X x= u*b+ t*x:=by
    rw [radius,clip_of_abs_le h,hub]
    unfold t
    ring
  unfold f
  rw [this,sub_self,zero_add]
  apply bulk hX hd _ hb hM hm hk.1
  have ht0:=zero_le_one.trans ht'
  calc
    _= X^3* X^4:=by ring
    _≤ t* X^4:=by gcongr
    _= t* (2* X^4)+ t* (-(X^4)):=by ring
    _≤ _:=by
     have: -(X^4)≤ x:=(neg_le_neg (le_self_pow₀ h₁ (by decide))).trans (abs_le.mp h).1
     gcongr
 rw [← heq]
 apply (gauss_split hx.le (by positivity) hf hf').trans
 have he:exp (-(X^2/8))≤ exp (-X):=by
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hX hx.le,hx]
 linarith only [mul_le_mul_of_nonneg_left he hB]
theorem transfer (hf:KernelFacts S) (hp:MixedPoly S θ) {ε:ℝ} (he:0< ε):
  ∀ᶠ X in atTop, ∀ d∈ Set.Icc 0 (X^13), ∀ a≥ 2* X^4, ∀ z≥ 1,
   |(∫ x,mixed S θ d a (z* radius X x) ∂gauss)- K S θ d| ≤ ε:=by
 obtain ⟨C,n,hC,hk⟩:=hp
 obtain ⟨M,hM,hm⟩:=hf.patch_mass
 have hp:PowGrowth (fun X=> 128*M+ 72*(C*(1+X^13)^n)):=by exact (PowGrowth.const (128*M)).add ((PowGrowth.const 72).mul ((PowGrowth.const C).mul (((PowGrowth.const 1).add (PowGrowth.self.pow 13)).pow n)))
 filter_upwards [eventually_ge_atTop 64,hp.decay.eventually (ge_mem_nhds he)]
  with X hX he d hd a ha z hz
 apply (transfer_bound hX hd.2 ha hz hM.le (hm d) _).trans he
 apply (hk d hd.1).mono
 have:=hd.1
 gcongr
 exact hd.2
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
namespace Lap
private lemma mgf_int {t a:ℝ} (ht:0< t) (ha:a< t⁻¹):
  Integrable (fun x=> exp (a*x)) (expo t):=by
 have:0< 1-a*t:=sub_pos.mpr ((lt_div_iff₀ ht).mp (by rwa [one_div]))
 by_contra h
 exact (by positivity:1/(1-a*t)≠ 0) ((mgf ht ha).symm.trans (integral_undef h))
variable {A B ε:ℝ}
lemma cut_approx (n p:ℕ) (hA:0≤ A) (hB:0≤ B) (he:0< ε):
  ∀ᶠ X:ℝ in atTop, ∀ {U D:ℝ} {f g:ℝ→ ℝ},Continuous f→ Continuous g→
    (∀ x,0≤ x→ |cut U D f x- g x| ≤ X^n* (A+ B*(1+x)^p))→
    (∀ x∈ Set.Ioc 100 (X^(n+2)), |cut U D f x- g x| ≤ ε)→
    Integrable g (expo (X^(n+1)))∧
     |score (X^(n+1)) U D f- ∫ x,g x ∂expo (X^(n+1))| ≤ 4*ε:=by
 let C:=(A+B*(1+100)^p)/ exp (-1*100)
 have hC:0≤ C:=by unfold C; positivity
 have hp:PowGrowth (fun y=> (2*y)^n* (A+ B*(1+2*y*(2*y)^(n+1))^p)):=by
  have q:=(PowGrowth.const 2).mul PowGrowth.self
  exact (q.pow n).mul ((PowGrowth.const A).add ((PowGrowth.const B).mul (((PowGrowth.const 1).add (q.mul (q.pow (n+1)))).pow p)))
 obtain ⟨M,hM⟩:=eventually_atTop.mp (hp.decay.eventually (ge_mem_nhds he))
 filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (C/ε),
  eventually_ge_atTop (2*M)] with X hX hC' hM'
 intro U D f g hf hg h h'
 let t:=X^(n+1)
 let a:=t⁻¹/2
 have ht:0< t:=by unfold t; positivity
 have ha:a< t⁻¹:=half_lt_self (by positivity)
 have hn: -1< t⁻¹:=(by norm_num:(-1:ℝ)< 0).trans (by positivity)
 have:=prob ht
 let H (x:ℝ):=X^n*C* exp (-1*x)+ ε+ ε* exp (a*x)
 have i₁:=(mgf_int ht hn).const_mul (X^n*C)
 have i₂:=(mgf_int ht ha).const_mul ε
 have i₃:Integrable (fun _=> ε) (expo t):=integrable_const ε
 have iH:Integrable H (expo t):=(i₁.add i₃).add i₂
 have hb: ∀ᵐ x ∂expo t, ‖cut U D f x- g x‖ ≤ H x:=by
  filter_upwards [ae_expo t] with x hx
  rw [Real.norm_eq_abs]
  unfold H
  rcases le_or_gt x 100 with hlo | hlo
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ he.le
    calc
     _≤ _:=h x hx.le
     _≤ X^n* (A+ B*(1+100)^p):=by gcongr
     _= X^n*C* exp (-1*100):=by
      rw [mul_assoc _ C]
      unfold C; rw [div_mul_cancel₀ _ (exp_ne_zero _)]
     _≤ _:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hlo]))
      (by positivity)
  rcases le_or_gt x (X^(n+2)) with hhi | hhi
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
     (h' x ⟨hlo,hhi⟩)) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  let y:=a*x
  have eq:x= 2*y*X^(n+1):=by
    change x= 2*(t⁻¹/2*x)*t
    field_simp
  have hy:X≤ 2*y:=by
    rw [eq,pow_succ' _ (n+1)] at hhi
    exact le_of_mul_le_mul_right hhi.le ht
  have hx' :x≤ 2*y*(2*y)^(n+1):=
    eq.le.trans (mul_le_mul_of_nonneg_left (by gcongr) (hX.le.trans hy))
  specialize hM y (by linarith only [hy,hM'])
  change _* exp (-y)≤ ε at hM
  rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hM
  apply (h x hx.le).trans (le_trans _ hM)
  gcongr
 have fi:=intable_cut (U:=U) (D:=D) hf (expo t)
 have diff:Integrable (fun x=> cut U D f x- g x) (expo t):=
  iH.mono' (fi.aestronglyMeasurable.sub hg.aestronglyMeasurable) hb
 have gi:Integrable g (expo t):=by simpa [Pi.sub_def] using fi.sub diff
 refine ⟨gi, ?_⟩
 rw [score, ← integral_sub fi gi]
 apply (norm_integral_le_of_norm_le iH hb).trans
 unfold H
 have i₄:Integrable (fun x=> X^n*C* exp (-1*x)+ ε) (expo t):=i₁.add i₃
 rw [integral_add i₄ i₂,integral_add i₁ i₃,integral_const_mul,
  integral_const_mul,integral_const,probReal_univ,one_smul,mgf ht hn,mgf ht ha,
  show a*t= 1/2 by unfold a; field_simp,neg_one_mul,sub_neg_eq_add]
 have:X^n*C* (1/(1+t))≤ ε:=by
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ he] at hC'
  calc
    _≤ X^n*(X*ε):=by gcongr
    _= ε*t:=by unfold t; ring
    _≤ _:=by gcongr; linarith only
 linarith only [this]
end Lap
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open MeasureTheory
lemma Recipe.fee_pos (d:Recipe):0< d.fee:=by
 unfold fee; split<;> nlinarith [d.jitter]
namespace Strip
variable (q:Strip) (d:Recipe)
def invWidth:=q.s⁻¹- (exp (q.x+q.ℓ))⁻¹
def vol:=q.amp* q.ℓ
def hor:=q.amp* q.invWidth
def blemish:=q.amp* q.hor* log (2/q.ℓ)
def α:= √q.s/ (8* q.b)
def buy:=q.m* q.s* q.ℓ
def store:=q.b/ √q.s
def premium:=d.N* q.amp/ q.s* q.taxLog d
def loss:=q.store* (q.premium d+ (q.b/d.N+ q.tail+ √d.η)/ √q.s)
lemma invWidth_bounds:0< q.invWidth∧ q.invWidth≤ q.ℓ/ q.s:=by
 rw [invWidth,exp_add, ← s,mul_inv,←exp_neg q.ℓ,div_eq_mul_inv]
 have hs:=inv_pos.mpr q.s_pos
 exact ⟨by linear_combination q.s⁻¹*
  (exp_lt_one_iff.mpr (neg_neg_of_pos q.pos)),
  by linear_combination q.s⁻¹* (add_one_le_exp (-q.ℓ))⟩
lemma log_pos:0< log (2/q.ℓ):=Real.log_pos ((one_lt_div q.pos).mpr (by linarith [q.short]))
lemma tax_ge:log (2/q.ℓ)≤ q.taxLog d:=
 log_le_log (div_pos (by norm_num) q.pos) (by
  apply (div_le_div_iff₀ q.pos (mul_pos d.jitter q.pos)).mpr
  have h:d.η≤ (d.N:ℝ):=by linarith [d.casts,d.small]
  have:=q.pos
  linear_combination 2* q.ℓ* h)
lemma tax_pos:0< q.taxLog d:=q.log_pos.trans_le (q.tax_ge d)
lemma tail_pos:0< q.tail:=by unfold tail; have:=q.clip; positivity
lemma premium_pos:0< q.premium d:=by
 exact mul_pos (div_pos (mul_pos (by linarith [d.casts]) q.amp_pos) q.s_pos) (q.tax_pos d)
lemma buy_pos:0< q.buy:=mul_pos (mul_pos q.weight q.s_pos) q.pos
lemma vol_pos:0< q.vol:=mul_pos q.amp_pos q.pos
lemma hor_pos:0< q.hor:=mul_pos q.amp_pos q.invWidth_bounds.1
lemma blemish_pos:0< q.blemish:=mul_pos (mul_pos q.amp_pos q.hor_pos) q.log_pos
lemma α_pos:0< q.α:=by unfold α; have:=q.s_pos; have:=q.bank_one; positivity
lemma store_pos:0< q.store:=by unfold store; have:=q.s_pos; have:=q.bank_one; positivity
lemma loss_pos:0< q.loss d:=by
 apply mul_pos q.store_pos
 apply add_pos_of_pos_of_nonneg (q.premium_pos d)
 have:=q.bank_one
 have:=q.tail_pos
 positivity
lemma scale:q.store= d.N* q.D d:=by
 have hN:0< (d.N:ℝ):=by linarith [d.casts]
 have:=q.s_pos
 unfold store D δ
 field_simp
lemma α_eq:q.α= (1/4)/(2*q.store):=by
 have hb:0< q.b:=by linarith [q.bank_one]
 have:=q.s_pos
 unfold α store
 field_simp
 <;> ring
lemma amp_α:q.α* q.amp= q.m* q.s:=by
 have hp:=q.s_pos
 have:0< q.b:=by nlinarith [q.bank_one]
 unfold α amp
 field_simp; rw [sq_sqrt hp.le]; ring
lemma vol_α:q.α* q.vol= q.buy:=by rw [vol, ←mul_assoc,amp_α,buy]
lemma loss_expand:q.buy* q.loss d= 8* (d.N* q.diag d)+ q.lin d:=by
 have hp:=q.s_pos
 have lhs:q.buy* q.store= q.ℓ* q.m* q.b* √q.s:=by
   unfold buy store
   field_simp; rw [sq_sqrt hp.le]; ring
 rw [loss, ←mul_assoc,lhs,mul_add]
 congr 1
 · unfold premium amp diag
   field_simp; rw [sq_sqrt hp.le]; ring
 · rw [lin,mul_assoc,mul_div_cancel₀ _ (by positivity)]
lemma loss_budget:q.buy* q.loss d+ d.fee≤ 8* q.cost d:=by
 rw [loss_expand,cost]
 have:0≤ q.lin d:=by
  have:=q.pos
  have:=q.weight
  have:=q.bank_one
  have:=q.tail_pos
  unfold lin
  positivity
 linarith [d.fee_pos]
lemma cost_pos:0< q.cost d:=by nlinarith [q.loss_budget d,d.fee_pos,q.buy_pos,q.loss_pos d]
lemma blemish_le:q.blemish/ q.vol≤ q.premium d:=by
 apply (div_le_iff₀ q.vol_pos).mpr
 calc
  q.blemish≤ q.amp* (q.amp* (q.ℓ/q.s))* q.taxLog d:=by
   unfold blemish hor
   have:=q.log_pos
   have:=q.amp_pos
   have:=q.s_pos
   have:=q.pos
   gcongr
   · exact q.invWidth_bounds.2
   · exact q.tax_ge d
  _= 1* q.amp/ q.s* q.taxLog d* q.vol:=by unfold vol; ring
  _≤ _:=by
   have:=q.vol_pos
   have:=q.amp_pos
   have:=q.s_pos
   have:=q.tax_pos d
   unfold premium
   gcongr
   exact d.casts
lemma loss_floor:q.store* (q.blemish/q.vol+ √d.η/ √q.s)≤ q.loss d:=by
 apply mul_le_mul_of_nonneg_left _ q.store_pos.le
 apply add_le_add (q.blemish_le d)
 apply div_le_div_of_nonneg_right _ (sqrt_nonneg q.s)
 exact le_add_of_nonneg_left (add_nonneg (div_nonneg
  (zero_le_one.trans q.bank_one) (Nat.cast_nonneg _)) q.tail_pos.le)
lemma blemish_budget:q.blemish≤ 64* q.cost d:=by
 have t:=q.loss_floor d
 have h:=q.vol_α
 rw [q.α_eq] at h
 have u:q.store* (q.blemish/q.vol)≤ q.loss d:=by
  exact le_trans (mul_le_mul_of_nonneg_left
   (le_add_of_nonneg_right (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) q.store_pos.le) t
 calc
  q.blemish= 8* (q.buy* (q.store* (q.blemish/q.vol))):=by
   rw [← h]
   field_simp [q.store_pos.ne',q.vol_pos.ne']
   ring
  _≤ 8* (q.buy* q.loss d):=by gcongr; exact q.buy_pos.le
  _≤ _:=by linarith [q.loss_budget d,d.fee_pos]
lemma sticky_budget:
  d.N* (1+q.C)* (q.δ d*q.premium d+ q.δ d^2*(1+q.C+d.N*q.tail))≤ q.loss d:=by
 have h:1+ q.C≤ q.b:=by nlinarith [q.bank,q.clip]
 have:=q.clip
 have:=q.δ_pos d
 have:=q.tail_pos
 have:=q.premium_pos d
 have:0< (d.N:ℝ):=by nlinarith [d.casts]
 have:=q.s_pos
 have:0< q.b:=by nlinarith
 calc
  _≤ d.N* q.b* (q.δ d*q.premium d+ q.δ d^2*(q.b+d.N*q.tail)):=by gcongr
  _= q.store* (q.premium d+ (q.b/d.N+q.tail)/ √q.s):=by
   unfold store δ; field_simp
  _≤ q.loss d:=by unfold loss store; gcongr 3; linarith [sqrt_nonneg d.η]
open intervalIntegral (integral_of_le integral_comp_neg)
lemma exp_integral: ∫ x in q.band,exp (-x)= q.invWidth:=by
 rw [band, ← integral_of_le (by linarith [q.pos]),integral_comp_neg,integral_exp]
 simp only [invWidth,exp_neg,s]
lemma mass_eq:q.mass= q.m* q.s* q.invWidth:=by
 simp_rw [mass,f,sub_eq_add_neg,exp_add, ← mul_assoc,integral_const_mul,exp_integral,s]
lemma mass_pos:0< q.mass:=by
 rw [mass_eq]; exact mul_pos (mul_pos q.weight q.s_pos) q.invWidth_bounds.1
lemma hor_buy:q.buy* (q.hor/ q.vol)= q.mass:=by
 rw [← vol_α,mul_assoc,mul_div_cancel₀ _ q.vol_pos.ne',hor, ← mul_assoc,amp_α,mass_eq]
private lemma moment_eq (a:ℝ):
  q.moment a= q.amp/8* ∫ x in q.band,exp (-x/2+a*x):=by
 rw [moment,← integral_const_mul]
 congr 1; ext x
 rw [f,bankAt,amp,s, ←exp_half]
 have e:exp (q.x-x)* exp ((x-q.x)/2)* exp (a*x)=
   exp (q.x/2)* exp (-x/2+a*x):=by
  simp only [← exp_add]; congr 1; ring
 linear_combination q.b* q.m* e
lemma moment_plus:q.moment (1/2)= q.vol/ 8:=by
 rw [moment_eq,band,← integral_of_le (by linarith [q.pos])]
 simp_rw [show ∀ x:ℝ, -x/2+1/2*x=0 by intro; ring,exp_zero,
  intervalIntegral.integral_const,smul_eq_mul]
 unfold vol; ring
lemma moment_minus:q.moment (-1/2)= q.hor/ 8:=by
 rw [moment_eq]
 simp_rw [show ∀ x:ℝ, -x/2+ -1/2*x= -x by intro; ring,exp_integral]
 unfold hor; ring
end Strip
namespace Return
variable {e:Return} {q q' :Strip}
lemma Pair.amp_eq (h:e.Pair q q'):
  q'.amp= exp (-e.gap)* q.amp:=by
 unfold Strip.amp Strip.s
 rw [h.x,h.m,h.b, ←exp_half, ←exp_half]
 have v:exp (-e.gap/2)*exp ((q.x-e.gap)/2)= exp (-e.gap)*exp (q.x/2):=by
  simp only [← exp_add]; congr 1; ring
 linear_combination 8* q.b* q.m* v
lemma Pair.hor_eq (h:e.Pair q q'):
  q'.hor= q.hor:=by
 simp only [Strip.hor,h.amp_eq,Strip.invWidth,Strip.s,h.x,h.ℓ]
 rw [show q.x-e.gap+q.ℓ=q.x+q.ℓ-e.gap by ring,exp_sub,exp_sub,exp_neg]
 field_simp
lemma error_nn (e:Return) (d:Recipe) (θ):0≤ e.error d θ:=by
 exact add_nonneg (sqrt_nonneg _) (mul_nonneg (div_nonneg
  (by rcases e.sign with h|h<;> rw [h]<;> norm_num) (by norm_num)) d.jitter.le)
end Return
namespace Layout
variable {I E:Type} [Fintype I] (L:Layout I E)
lemma cover_eq:L.cover=
  (∑ i,(L.slot i).hor/8)* (∑ i,(L.slot i).vol/8):=by
 simp only [cover,moment,Strip.moment_minus,Strip.moment_plus]
lemma cover_nn:0≤ L.cover:=by
 rw [L.cover_eq]
 exact mul_nonneg (Finset.sum_nonneg (fun i _=> div_nonneg (L.slot i).hor_pos.le (by norm_num)))
  (Finset.sum_nonneg (fun i _=> div_nonneg (L.slot i).vol_pos.le (by norm_num)))
lemma mass_nn:0≤ L.mass:=Finset.sum_nonneg (fun _ _=> (Strip.mass_pos _).le)
lemma cost_nn:0≤ L.cost:=Finset.sum_nonneg (fun _ _=> (Strip.cost_pos ..).le)
end Layout
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
def axis (θ:ℝ) (n:ℤ) (z:ℝ× ℝ):=(rot (n*θ) z).1
theorem axis_continuous (θ n):Continuous (axis θ n):=by unfold axis; fun_prop [rot]
theorem axis_measurable (θ n):Measurable (axis θ n):=
 (axis_continuous θ n).measurable
structure Vane (θ:ℝ) where
 μ:Measure (ℝ× ℝ)
 projects: ∀ n,MeasurePreserving (axis θ n) μ gauss
namespace Vane
variable {θ:ℝ} (R:Vane θ)
instance:IsProbabilityMeasure R.μ where
 measure_univ:=by
  have h:=(R.projects 0).measure_preimage (s:=Set.univ) .univ
  simpa using h
lemma int_sq (n:ℤ): ∫ z,(axis θ n z)^2 ∂R.μ= 2:=
 (int_map (R.projects n) (fun v=> v^2) (by fun_prop)).trans gauss_sq
lemma intable_sq (n:ℤ):Integrable (fun z=> (axis θ n z)^2) R.μ:=
 (R.projects n).integrable_comp_of_integrable gauss_intable_sq
lemma intable_combo (m n:ℤ) (ζ:ℝ):
   Integrable (fun z=> (axis θ n z+ ζ* axis θ m z)^2) R.μ:=by
 apply (((R.intable_sq n).add ((R.intable_sq m).const_mul (ζ^2))).const_mul (2:ℝ)).mono'
 · fun_prop [axis,rot]
 · apply Eventually.of_forall
   intro z
   rw [Pi.add_apply,norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
   nlinarith [sq_nonneg (axis θ n z- ζ* axis θ m z)]
theorem even_sq (n:ℤ) (k:ℕ) {ζ:ℝ} (hζ:ζ= 1∨ ζ= -1):
   ∫ z,(axis θ n z+ ζ* axis θ (n-2*k) z)^2 ∂R.μ=
    4*(1+ ζ* cos (2*k*θ)):=by
 have ek (z:ℝ× ℝ):
    axis θ n z+ axis θ (n-2*k) z= 2*cos (k*θ)*axis θ (n-k) z:=by
   have a:axis θ n z= axis θ ((n-k)+k) z:=by simp
   have b:(n-2*k:ℤ)= (n-k)-k:=by ring
   rw [a,b]
   generalize n-(k:ℤ)= m
   simp only [axis,rot,Int.cast_add,Int.cast_sub,Int.cast_natCast,add_mul,sub_mul,
    cos_add,cos_sub,sin_add,sin_sub]
   ring
 have e (z:ℝ× ℝ):
    (axis θ n z+ ζ* axis θ (n-2*k) z)^2=
    ((1-ζ)*axis θ n z^2+ (1-ζ)*axis θ (n-2*k) z^2)+
    (ζ*(2*cos (k*θ))^2)*axis θ (n-k) z^2:=by
   rw [mul_assoc ζ,← mul_pow,← ek]
   rcases hζ with rfl|rfl<;> ring
 simp_rw [e]
 rw [integral_add,integral_add]
 · rw [integral_const_mul,integral_const_mul,integral_const_mul,
    R.int_sq,R.int_sq,R.int_sq,mul_assoc (2:ℝ),cos_two_mul]
   ring
 all_goals first | apply Integrable.add | skip
 all_goals exact (R.intable_sq _).const_mul _
end Vane
namespace Return
variable (e:Return) {q r:Strip}
private theorem blem {a v w:ℝ} (ha:0≤ a) (ha' :a≤ 1) (c:ℝ):
  |Window.clip c (a*v)+ e.ζ*Window.clip c (a*w)| ≤ |v+e.ζ*w| :=by
 have eq:
    -(e.ζ*Window.clip c (a*w))= Window.clip c (-(e.ζ*(a*w))):=by
  rcases e.sign with h|h
  · rw [h]; simp [clip_neg]
  · rw [h]; simp
 rw [← sub_neg_eq_add,eq]
 calc
  _≤ |a*v- -(e.ζ*(a*w))| :=clip_sub_le ..
  _= a* |v+e.ζ*w| :=by
    rw [show a*v- -(e.ζ*(a*w))=a*(v+e.ζ*w) by ring,abs_mul,abs_of_nonneg ha]
  _≤ _:=mul_le_of_le_one_left (abs_nonneg _) ha'
private theorem twin (h:e.Pair q r) (d:Recipe) (x:ℝ) (hx:q.x≤ x)
   {i u:ℝ} (hi: |i| ≤ 1) (hu: |u| ≤ 1) (v w:ℝ):
   |q.paint d i u x v/q.δ d+ r.paint d i u (x-e.gap) w/r.δ d| ≤
     2* |v+e.ζ*w| + ((1-e.ζ)*d.η)*|w| :=by
 let a:=exp ((q.x-x)/2)
 have ha:=(exp_pos ((q.x-x)/2)).le
 have ha' :=exp_le_one_iff.mpr (show (q.x-x)/2≤ 0 by nlinarith)
 let c t:=Window.clip q.C (a*t)
 let c' t:=Window.clip (q.C/d.η) (a*t)
 have eq:q.paint d i u x v/q.δ d+ r.paint d i u (x-e.gap) w/r.δ d=
     -(q.σ*i)* (c v+ e.ζ*c w)- d.η*u* (c' v+ e.ζ*c' w)
      - (1-e.ζ)*d.η*u* c' w:=by
   dsimp only [Strip.paint,c,c',a]
   rw [mul_div_cancel_left₀ _ (q.δ_pos d).ne',mul_div_cancel_left₀ _ (r.δ_pos d).ne',
     h.x,h.σ,h.C,show q.x-e.gap-(x-e.gap)= q.x-x by ring]
   ring
 rw [eq]
 have hz:0≤ 1-e.ζ:=by rcases e.sign with k|k<;> rw [k]<;> norm_num
 rw [two_mul |v+e.ζ*w|]
 apply (abs_sub ..).trans
 refine add_le_add ((abs_sub ..).trans (add_le_add ?_ ?_)) ?_
 · rw [abs_mul]
   apply (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (e.blem ha ha' _)
   rw [abs_neg,abs_mul,show |q.σ| = 1 by rcases q.sign with k|k<;> simp [k],one_mul]
   exact hi
 · rw [abs_mul]
   apply (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (e.blem ha ha' _)
   rw [abs_mul,abs_of_pos d.jitter]
   exact mul_le_one₀ (by linarith [d.small]) (abs_nonneg _) hu
 · rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤ (1-e.ζ)*d.η from mul_nonneg hz d.jitter.le)]
   refine mul_le_mul (mul_le_of_le_one_right (mul_nonneg hz d.jitter.le) hu)
     ((clip_le ..).trans ?_) (abs_nonneg _) (mul_nonneg hz d.jitter.le)
   rw [abs_mul,abs_of_nonneg (show 0≤ a from ha)]
   exact mul_le_of_le_one_left (abs_nonneg _) ha'
theorem echo_paint (h:e.Pair q r)
   (d:Recipe) (θ:Nat.Primes→ ℝ) (R:Vane (θ e.p))
   (x:ℝ) (hx:q.x≤ x) (n:ℤ)
   {i u:ℝ} (hi: |i| ≤ 1) (hu: |u| ≤ 1)
   {t:ℝ} (ht₀:0≤ t) (ht₁:t≤ 1)
   (hw:(1-t)*q.D d= t*r.D d):
   ∫ z,((1-t)* q.paint d i u x (axis (θ e.p) n z)+
        t* r.paint d i u (x-e.gap) (axis (θ e.p) (n-2*e.k) z))^2 ∂R.μ
     ≤ (8* min (q.D d) (r.D d)* e.error d θ)^2:=by
 have eq:(1-t)*q.δ d= t*r.δ d:=by
   rw [Strip.D,Strip.D,h.b] at hw
   apply mul_left_cancel₀ (show q.b≠ 0 by nlinarith [q.bank_one])
   linear_combination hw
 let m:=min (q.D d) (r.D d)
 have w: |(1-t)*q.δ d| ≤ m:=by
   unfold m
   refine le_min ?_ ?_
   · rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (q.δ_pos d).le)]
     exact mul_le_mul_of_nonneg_right (by linarith [q.bank_one]) (q.δ_pos d).le
   rw [eq]
   rw [abs_of_nonneg (mul_nonneg ht₀ (r.δ_pos d).le)]
   exact mul_le_mul_of_nonneg_right (ht₁.trans r.bank_one) (r.δ_pos d).le
 let a:=(1-e.ζ)*d.η
 have ha:0≤ a:=mul_nonneg (by rcases e.sign with h|h<;> rw [h]<;> norm_num) d.jitter.le
 have qd:=q.δ_pos d
 have rd:=r.δ_pos d
 let g (v w:ℝ):=m^2* (8*(v+e.ζ*w)^2+ (2*a^2)*w^2)
 have b (v y:ℝ):
     ((1-t)* q.paint d i u x v+ t* r.paint d i u (x-e.gap) y)^2≤ g v y:=by
   have f:=e.twin h d x hx hi hu v y
   have f' : |(1-t)*q.paint d i u x v+ t*r.paint d i u (x-e.gap) y| ≤
       m* (2* |v+e.ζ*y| + a*|y|):=by
     apply le_of_eq_of_le _ (mul_le_mul w f (abs_nonneg _) ((abs_nonneg _).trans w))
     rw [← abs_mul,mul_add]
     congr 2
     · field_simp
     · rw [eq]; field_simp
   apply (sq_le_sq' (abs_le.mp f').1 (abs_le.mp f').2).trans
   unfold g
   rw [mul_pow]
   refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
   rw [← sq_abs y, ← sq_abs (v+e.ζ*y)]
   nlinarith only [sq_nonneg (2* |v+e.ζ*y| - a*|y|)]
 apply (integral_mono_of_nonneg (Eventually.of_forall (fun _=> sq_nonneg _)) ?_
   (Eventually.of_forall fun _=> b _ _)).trans
 · unfold g
   rw [integral_const_mul,integral_add ((R.intable_combo ..).const_mul _) ((R.intable_sq _).const_mul _),
     integral_const_mul,integral_const_mul,R.even_sq n e.k e.sign,R.int_sq]
   let c:=1+ e.ζ* cos (2*e.k*θ e.p)
   have hc:0≤ c:=by
     have p:=abs_le.mp (abs_cos_le_one (2*e.k*θ e.p))
     unfold c
     rcases e.sign with h|h<;> rw [h]<;> linarith [p.1,p.2]
   rw [show 8* min (q.D d) (r.D d)* e.error d θ= m* (8* (√c+a/2)) by
     unfold m c a error; ring,mul_pow m]
   change m^2* (8*(4*c)+2*a^2*2)≤ _
   refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
   nlinarith [mul_nonneg ha (sqrt_nonneg c),sq_sqrt hc,sq_nonneg a]
 · exact (((R.intable_combo ..).const_mul _).add ((R.intable_sq _).const_mul _)).const_mul _
end Return
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
lemma cov_colored (θ:Nat.Primes→ ℝ) (χ:Color) (q:PPIdx) (a b:ℝ):
   clipCov (ppAngle (colored θ χ) q) a b= hue χ q* clipCov (ppAngle θ q) a b:=by
 have eq (φ:ℝ):clipCov φ a b=
     ∫ v,clip a v.1* clip b (cos φ* v.1+ sin φ* v.2) ∂gauss.prod gauss:=
   (int_map (pair_mp φ) (fun v=> clip a v.1* clip b v.2) (by fun_prop [clip])).symm
 rw [eq,eq, ← integral_const_mul]
 congr 1
 ext v
 unfold hue ppAngle colored
 split
 · unfold ppow
   split
   · push_cast
     rw [mul_add,cos_add_two_pi,sin_add_two_pi]
     ring
   · simp [-neg_add_rev, ← neg_add,clip_neg]
 · simp
namespace Palette
variable (P:Palette) (X:ℝ)
lemma covAvg_colored (θ:Nat.Primes→ ℝ) (χ:Color) (q:PPIdx) (t:ℝ):
  P.covAvg (ppAngle (colored θ χ) q) t=
   hue χ q* P.covAvg (ppAngle θ q) t:=by
 unfold covAvg
 rw [← integral_const_mul]
 simp_rw [cov_colored,mul_left_comm (hue χ q) (P.ff _)]
lemma meas_payoff (h:ℝ):
  Measurable (fun x:Two× ℝ× ℝ=> P.payoff X h x.1 x.2.1 x.2.2):=by
 unfold payoff; have hf:=P.meas_ff; have hb:=P.meas_b X; have hc:=P.meas_C; fun_prop [clip]
lemma payoff_bdd (h:ℝ): ∃ B, ∀ a u v, |P.payoff X h a u v| ≤ B:=by
 have hb:=bank_nonneg X
 have hc:=P.cap_pos
 have hj:=jitter_pos X
 have hw:=jitWeight_nonneg X
 let b₀:=bank X* 2
 let c₀:=2*P.cap
 let d₀:=c₀/ jitter X
 refine ⟨(2*2)*(b₀*b₀+ |h| *(c₀*c₀)+ jitWeight X*(d₀*d₀)),fun a u v=> ?_⟩
 have hc' (s w): |clip (P.C s) w| ≤ c₀:=
   (clip_le_left ..).trans (by rw [abs_of_pos (P.C_pos _)]; exact P.C_le _)
 have hd' (s w): |clip (P.C s/ jitter X) w| ≤ d₀:=
   (clip_le_left ..).trans (by
     rw [abs_of_pos (div_pos (P.C_pos _) hj)]
     exact div_le_div_of_nonneg_right (P.C_le _) hj.le)
 rw [payoff,abs_mul,abs_of_pos (P.ff_pos _)]
 apply mul_le_mul (P.ff_le _) _ (abs_nonneg _) (by norm_num)
 apply (abs_add_le ..).trans
 apply add_le_add
 · apply (abs_add_le ..).trans
   rw [abs_mul,abs_mul,abs_mul]
   gcongr
   · exact P.abs_b ..
   · exact P.abs_b ..
   · exact hc' ..
   · exact hc' ..
 · rw [abs_mul,abs_mul,abs_of_nonneg hw]
   gcongr<;> exact hd' ..
lemma int_bankProd:
  ∫ a,P.fb X a.1* P.fb X a.2 ∂P.two= P.zCoeff X:=by
 rw [integral_prod_mul,zCoeff,bankAvg,sq]
def payMean (h:ℝ) (v:ℝ× ℝ):=
 ∫ a,P.payoff X h a v.1 v.2 ∂P.two
lemma pay_quarter (h u v:ℝ):
  P.payMean X h (u,v)+ P.payMean X h (v,-u)= 2* P.zCoeff X:=by
 obtain ⟨B,hB⟩:=P.payoff_bdd X h
 have hi u v:Integrable (fun a=> P.payoff X h a u v) P.two:=
  intable_c (Measurable.aestronglyMeasurable (by exact (P.meas_payoff X h).fun_comp (f:=fun a:Two=> (a,u,v)) (by fun_prop))) B (fun _=> hB ..)
 have hi' :Integrable (fun a=> P.payoff X h a.swap v (-u)) P.two:=
  P.swap.integrable_comp_of_integrable (hi _ _)
 unfold payMean
 dsimp only
 rw [← int_map P.swap _ (hi v (-u)).aestronglyMeasurable,
  ← integral_add (hi _ _) hi', ← int_bankProd, ← integral_const_mul]
 congr 1
 ext a
 simp only [payoff,ff,Prod.fst_swap,Prod.snd_swap,clip_neg,fb]
 ring
lemma measurable_payMean (h:ℝ):Measurable (P.payMean X h):=by
 unfold payMean
 apply StronglyMeasurable.measurable
 apply StronglyMeasurable.integral_prod_right
 apply Measurable.stronglyMeasurable
 unfold Function.uncurry
 exact (P.meas_payoff X h).fun_comp (f:=fun z:(ℝ× ℝ)× Two=> (z.2,z.1)) (by fun_prop)
lemma int_pay (h φ:ℝ):
   ∫ v,P.payMean X h v ∂pair φ=
     P.zCoeff X+ h* P.covAvg φ 1+ jitWeight X* P.covAvg φ (jitter X):=by
 let F (t:ℝ) (a:Two):=P.ff a* clipCov φ (P.C a.1/ t) (P.C a.2/ t)
 have eq (a:Two):
     ∫ v,P.payoff X h a v.1 v.2 ∂pair φ=
      P.fb X a.1* P.fb X a.2+ h* F 1 a+ jitWeight X* F (jitter X) a:=by
   unfold payoff F clipCov
   rw [integral_const_mul,integral_add _ ((clip_prod_int _ _).const_mul _),
     integral_add (integrable_const _) ((clip_prod_int _ _).const_mul _),
     integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
     div_one,div_one]
   · unfold fb ff; ring
   · exact (integrable_const _).add ((clip_prod_int _ _).const_mul _)
 have i₁:Integrable (fun a=> P.fb X a.1* P.fb X a.2) P.two:=
   (P.fb_int _).mul_prod (P.fb_int _)
 have i₂ (t):Integrable (F t) P.two:=P.intable_cov ..
 unfold payMean
 rw [integral_integral_swap]
 · simp_rw [eq]
   rw [integral_add _ ((i₂ _).const_mul _),integral_add i₁ ((i₂ 1).const_mul _),
     int_bankProd,integral_const_mul,integral_const_mul]
   · rfl
   · exact i₁.add ((i₂ _).const_mul _)
 · obtain ⟨B,hB⟩:=P.payoff_bdd X h
   exact intable_c (Measurable.aestronglyMeasurable
     (by unfold Function.uncurry; exact (P.meas_payoff X h).fun_comp (f:=fun z:(ℝ× ℝ)× Two=> (z.2,z.1)) (by fun_prop))) B (fun _=> hB ..)
variable {S:Set Nat.Primes} {θ:Nat.Primes→ ℝ}
lemma mean_reward (R:Tracks S θ) (χ:Color) (q:PPIdx) (hq:q.1∈ S)
  (ht:TraceAngle q.1 (θ q.1)) (x y i:ℝ):
  TwinMean P.law (P.reward X R χ q x y i)
   (tent (y-x-shift q)* (P.zCoeff X+ i* P.covAvg (ppAngle (colored θ χ) q) 1+
    jitWeight X* P.covAvg (ppAngle θ q) (jitter X))):=by
 let φ:=ppAngle θ q
 let h:=i* hue χ q
 obtain ⟨B,hB⟩:=P.payoff_bdd X h
 let lo:=max x (y-shift q)
 let hi:=min x (y-shift q)+ width
 let μ (t:ℝ):=(R.rail q.1 hq).strip (Set.Ioc (t+lo) (t+hi))
 have (t:ℝ):IsFiniteMeasure (μ t):=by unfold μ; infer_instance
 let F (t:ℝ) (a:Two) (z:RailPoint):=
  P.payoff X h
   (P.atStyle (z.1- (t+x)) a.1,P.atStyle (z.1+ shift q- (t+y)) a.2)
   z.2.1 (rot φ z.2).1
 have hF (t):Integrable (Function.uncurry (F t)) (P.two.prod (μ t)):=
  intable_c (Measurable.aestronglyMeasurable
   (by unfold Function.uncurry F; have hw:=P.measurable_wrap; exact (P.meas_payoff X h).fun_comp (f:=fun a:Two× RailPoint=> ((P.atStyle (a.2.1- (t+x)) a.1.1,P.atStyle (a.2.1+ shift q- (t+y)) a.1.2),a.2.2.1,(rot φ a.2.2).1)) (by fun_prop [atStyle,rot]))) B (fun _=> hB ..)
 rw [show P.reward X R χ q x y i=
   (fun t a=> ∫ z,F t a z ∂μ t) by
  funext t a
  rw [reward,Tracks.strip,dite_eq_left hq,stripe,add_assoc t (min _ _) width]]
 refine ⟨fun t=> (hF t).integral_prod_left, ?_⟩
 have hφ:φ= θ q.1∨ φ= 2* θ q.1:=by
  unfold φ ppAngle ppow; split<;> simp
 rw [covAvg_colored, ← mul_assoc, ← int_pay,
  show tent (y-x-shift q)= max (hi-lo) 0 by
   unfold hi lo tent; congr 1; grind]
 apply ((R.rail q.1 hq).avg ht (P.measurable_payMean X h)
  (fun _=> abs_int_le (fun _=> hB ..))
  (P.pay_quarter X h) hφ lo hi).congr
 intro t
 rw [integral_integral_swap (hF t)]
 apply integral_congr_ae
 exact .of_forall fun z=> int_map
  ((P.at_mp (z.1- (t+x))).prod (P.at_mp (z.1+ shift q- (t+y))))
  (fun a=> P.payoff X h a z.2.1 (rot φ z.2).1)
  (Measurable.aestronglyMeasurable (by exact (P.meas_payoff X h).fun_comp (f:=fun a:Two=> (a,z.2.1,(rot φ z.2).1)) (by fun_prop)))
end Palette
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
namespace Lap
variable (S:Set Nat.Primes)
def profile (X z c:ℝ) (J:ℝ→ ℝ) (i:ℝ) (d:ℝ):ℝ:=
 (z* Z S d+ (c-X⁻¹))+ i* J d
lemma cont_profile {J:ℝ→ ℝ} (h:Continuous J) (X z c i:ℝ):
  Continuous (profile S X z c J i):=
 (((continuous_Z _).const_mul _).add_const _).add (h.const_mul _)
variable {S}
lemma scalar_score (hf:KernelFacts S) (n:ℕ) (c:ℝ) {ε:ℝ} (he:0< ε):
  ∀ᶠ X in atTop, ∀ {U D z:ℝ} {J:ℝ→ ℝ},X^(n+2)≤ U→ |D| ≤ X^n→ |z| ≤ X^n→
    Continuous J→ ∀ i,c+ i* score (X^(n+1)) U 0 J≤
     score (X^(n+1)) U D (profile S X z c J i)+ 6*ε:=by
 obtain ⟨C,p,hC,hZ⟩:=hf.poly_Z
 obtain ⟨M,hM,hl⟩:=hf.lap_Z
 have htend:Tendsto (fun X:ℝ=> (X^(n+1))⁻¹) atTop (𝓝[>] 0):=
  tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by omega))
 filter_upwards [htend.eventually hl,eventually_ge_atTop 1,
  eventually_ge_atTop ε⁻¹,eventually_ge_atTop (M/ε),
  cut_approx n p (A:=2+|c|) (by positivity) hC.le he] with X hl hX hi hM' ha
 intro U D z J hU hD hz hJ i
 let t:=X^(n+1)
 have hx:=zero_lt_one.trans_le hX
 have ht:0< t:=by unfold t; positivity
 have:=prob ht
 let g (d:ℝ):=z* Z S d+ (c-X⁻¹)
 have hg:Continuous g:=((continuous_Z _).const_mul _).add_const _
 have hb (x:ℝ) (h:0≤ x):
    |cut U D g x- g x| ≤ X^n* (2+ |c| + C*(1+x)^p):=by
  unfold cut
  split
  · rw [sub_self,abs_zero]; positivity
  have hb₀: |c-X⁻¹| ≤ X^n* (|c|+1):=
    (abs_sub ..).trans ((add_le_add le_rfl (by
     rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hX)).trans
     (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hX)))
  unfold g
  apply (abs_sub ..).trans
  rw [abs_neg]
  calc
    _≤ X^n+ (X^n* (C*(1+x)^p)+ X^n* (|c|+1)):=add_le_add hD ((abs_add_le ..).trans (add_le_add
      (by rw [abs_mul]; gcongr; exact hZ x h) hb₀))
    _= _:=by ring
 obtain ⟨gi,herr⟩:=ha hg hg hb (by
  rintro x ⟨h,h'⟩
  rw [cut,ite_eq_left (And.intro h (h'.trans hU)),sub_self,abs_zero]
  exact he.le)
 have zi:Integrable (fun d=> z* Z S d) (expo t):=by
  simpa [g,Pi.sub_def] using gi.sub (integrable_const (c-X⁻¹))
 change |score t U D g- (∫ d,z* Z S d+ (c-X⁻¹) ∂expo t)| ≤ 4*ε at herr
 rw [integral_add zi (integrable_const _),integral_const,probReal_univ,
  one_smul,integral_const_mul,int_expo ht] at herr
 have herr' : |z* (t⁻¹* lap (Z S) t⁻¹)| ≤ ε:=calc
  _≤ X^n* (t⁻¹*M):=by
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr ht)]
    apply mul_le_mul hz (mul_le_mul_of_nonneg_left hl (by positivity))
     (by positivity) (by positivity)
  _= M/X:=by unfold t; rw [pow_succ]; field_simp
  _≤ ε:=(div_le_iff₀ hx).mpr (by rw [mul_comm]; exact (div_le_iff₀ he).mp hM')
 have eq:score t U D (profile S X z c J i)= score t U D g+ i* score t U 0 J:=by
  rw [score,score,score, ← integral_const_mul, ← integral_add
    (intable_cut hg (expo t)) ((intable_cut hJ (expo t)).const_mul _)]
  congr 1
  ext d
  unfold cut
  split
  · rfl
  · simp
 rw [eq]
 have hi' :X⁻¹≤ ε:=by simpa using one_div_le_one_div_of_le (inv_pos.mpr he) hi
 linarith only [hi',abs_le.mp herr,abs_le.mp herr']
end Lap
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
structure HeatAvg (S:Set Nat.Primes) (θ:Nat.Primes→ ℝ) (X:ℝ) (J:ℝ→ ℝ):Prop where
 cont:Continuous J
 bound: ∀ (d c B:ℝ),(∀ a≥ 2* X^4, ∀ z≥ 1,
  |(∫ x,mixed S θ d a (z* radius X x) ∂gauss)- c| ≤ B)→
  |J d- c| ≤ B
variable {S:Set Nat.Primes} {θ:Nat.Primes→ ℝ}
lemma HeatAvg.le {X d B:ℝ} {J} (hj:HeatAvg S θ X J) (h:MixedBound S θ d B): |J d| ≤ B:=by
 simpa using hj.bound d 0 B (fun _ _ _ _=> by
  rw [sub_zero]
  exact abs_int_le fun _=> h.2 ..)
namespace Lap
lemma short_score (hf:KernelFacts S) (hp:MixedPoly S θ) {ε:ℝ} (he:0< ε):
   ∀ᶠ X in atTop, ∀ {J U},HeatAvg S θ X J→ X^13≤ U→
     (X^12)⁻¹* lap (K S θ) (X^12)⁻¹≤ score (X^12) U 0 J+ 4*ε:=by
 have tr:=transfer hf hp he
 obtain ⟨C,n,hC,hb⟩:=hp
 filter_upwards [eventually_ge_atTop 1,tr,
   cut_approx 11 n (A:=0) (B:=2*C) le_rfl (by positivity) he] with X hX tr ha
 intro J U hj hU
 have hx:=zero_lt_one.trans_le hX
 have ht:0< X^12:=by positivity
 rw [← int_expo ht]
 apply sub_le_iff_le_add'.mp
 apply (le_abs_self _).trans
 rw [abs_sub_comm]
 refine (ha hj.cont (continuous_K _ _) ?_ ?_).2
 · intro d hd
   apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hX))
   rw [zero_add,mul_assoc,two_mul]
   apply (abs_sub ..).trans (add_le_add _ (hb d hd).1)
   unfold cut; split
   · exact hj.le (hb d hd)
   · rw [neg_zero,abs_zero]; positivity
 · rintro d ⟨hd,hd'⟩
   rw [cut,ite_eq_left (And.intro hd (hd'.trans hU))]
   exact hj.bound _ _ _ (tr d ⟨by linarith only [hd],hd'⟩)
end Lap
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Square ShelfModel Lift
def logBand (x l:ℝ):Band:=
 if h:0< l then ⟨exp x,exp (x+l),exp_pos _,exp_lt_exp.mpr (lt_add_of_pos_right _ h)⟩
 else ⟨1,2,by norm_num,by norm_num⟩
def fence (x l:(fixed ℝ)):HB:=(Lift.map₂ (fun w0 w1=> Assembly.logBand w0 w1) x l)
namespace fence
variable {x y l m:(fixed ℝ)}
lemma a (hl:0< l):(fence x l).a= hexp x:=by
 obtain ⟨j,X,L,u,v⟩:=pair_rep_hy x l
 have z:=(plt (pz j) v).mp hl
 have i:=Lift.rep_map₂ logBand u v
 apply ((rep_map Band.a i).eq_iff (rep_map exp u)).mpr
 filter_upwards [z] with r hr
 exact show (logBand (X r) (L r)).a= exp (X r) by simp [logBand,hr]
lemma b (hl:0< l):(fence x l).b= hexp (x+l):=by
 obtain ⟨j,X,L,u,v⟩:=pair_rep_hy x l
 have z:=(plt (pz j) v).mp hl
 have i:=Lift.rep_map₂ logBand u v
 apply ((rep_map Band.b i).eq_iff (rep_map exp (pa u v))).mpr
 filter_upwards [z] with r hr
 exact show (logBand (X r) (L r)).b= exp (X r+ L r) by simp [logBand,hr]
lemma ell (hl:0< l):(fence x l).ell= l:=by
 obtain ⟨j,X,L,u,v⟩:=pair_rep_hy x l
 have z:=(plt (pz j) v).mp hl
 have i:=Lift.rep_map₂ logBand u v
 apply ((rep_map Band.ell i).eq_iff v).mpr
 filter_upwards [z] with r hr
 change (logBand (X r) (L r)).ell= L r
 simp [Band.ell_eq,logBand,hr]
private lemma expMono48 {r s:Hy ℝ} (h:r≤ s):hexp r≤ hexp s:=by
 obtain ⟨_,_,_,a,b⟩:=pair_rep_hy r s
 exact (ple (rep_map exp a) (rep_map exp b)).mpr
  (((ple a b).mp h).mono fun _ p=> exp_le_exp.mpr p)
lemma subset (hl:0< l) (hp:y≤ x) (hq:x+l≤ y+m):
  fence x l⊆ fence y m:=by
 have hm:0< m:=by linarith
 rw [HB.subset,a hm,a hl,b hl,b hm]
 exact ⟨expMono48 hp,expMono48 hq⟩
lemma scale (hl:0< l):
   (fence x l).scale (hexp y)= fence (x+y) l:=by
 obtain ⟨j,X,L,Y,u,v,w⟩:=reps3 x l y
 apply ((rep_map₂ Band.scale (rep_map₂ logBand u v) (rep_map exp w)).eq_iff
   (rep_map₂ logBand (pa u w) v)).mpr
 filter_upwards [(plt (pz j) v).mp hl] with i hi
 change (logBand (X i) (L i)).scale (exp (Y i))= logBand (X i+ Y i) (L i)
 apply Band.ext
 · rw [Band.a_scale _ (exp_pos _)]
   simp [logBand,hi,exp_add,mul_comm]
 · rw [Band.b_scale _ (exp_pos _)]
   simp [logBand,hi,exp_add,mul_left_comm,mul_comm,mul_assoc]
lemma apart (hl:0< l) (hm:0< m)
   (h: ∀ t,x< t∧ t≤ x+l→ y< t∧ t≤ y+m→ False):
   (fence x l).Apart (fence y m):=by
 rw [HB.Apart,b hl,b hm,a hm,a hl]
 by_cases p:x+l≤ y
 · exact Or.inl (expMono48 p)
 right
 apply expMono48
 by_contra! e
 exact h (min (x+l) (y+m))
   ⟨lt_min (lt_add_of_pos_right x hl) e,min_le_left ..⟩
   ⟨lt_min (lt_of_not_ge p) (lt_add_of_pos_right y hm),min_le_right ..⟩
end fence
namespace Strip
variable (q:Strip)
def model (e:ℝ):Stamp where
 toBand:=logBand q.x q.ℓ
 t:=if 0< e then e* q.amp else 1
 t_pos:=by split; · exact mul_pos (by assumption) q.amp_pos
           norm_num
 b_le:=by
  rw [logBand,dite_eq_left q.pos]
  change exp (q.x+q.ℓ)≤ 2*exp q.x
  rw [add_comm,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply (le_log_iff_exp_le (by norm_num)).mp
  linarith [q.short,one_sub_inv_le_log_of_pos (x:=2) (by norm_num)]
def slot (ε:(fixed ℝ)):Slot:=(Lift.map (fun w0=> Assembly.Strip.model q w0) ε)
lemma slot_I (ε):(q.slot ε).I= fence (std q.x) (std q.ℓ):=by
 obtain ⟨j,_,h⟩:=exists_rep_hy ε
 exact (rep_map Stamp.toBand (rep_map (model q) h)).unique
  (rep_map₂ logBand (rep_std j q.x) (rep_std j q.ℓ))
lemma slot_a (ε):(q.slot ε).a= std q.s:=by
 rw [Slot.a,slot_I,fence.a (show 0< std q.ℓ from std_strictMono q.pos)]
 exact (rep_map exp (rep_std .first q.x)).unique (rep_std _ _)
lemma slot_b (ε):(q.slot ε).b= std (exp (q.x+q.ℓ)):=by
 rw [Slot.b,slot_I,fence.b (show 0< std q.ℓ from std_strictMono q.pos)]
 exact (rep_map exp (pa (rep_std .first q.x) (rep_std _ q.ℓ))).unique (rep_std _ _)
lemma slot_ell (ε):(q.slot ε).ell= std q.ℓ:=by
 rw [Slot.ell,slot_I,fence.ell (show 0< std q.ℓ from std_strictMono q.pos)]
variable {ε:(fixed ℝ)}
lemma slot_t (he:0< ε):(q.slot ε).t= ε*std q.amp:=by
 obtain ⟨j,X,h⟩:=exists_rep_hy ε
 apply ((rep_map Stamp.t (rep_map (model q) h)).eq_iff (pm h (rep_std j q.amp))).mpr
 filter_upwards [(plt (pz j) h).mp he] with i hi
 exact show (model q (X i)).t= X i* q.amp by simp [model,hi]
lemma slot_mu (he:0< ε):(q.slot ε).mu= ε*std q.vol:=by
 rw [Slot.mu,q.slot_t he,q.slot_ell,vol,std_mul,mul_assoc]
lemma slot_nu (he:0< ε):(q.slot ε).nu= ε*std q.hor:=by
 rw [Slot.nu,q.slot_t he,q.slot_a,q.slot_b,hor,invWidth]
 rw [std_mul,std_sub,std_inv,std_inv]
 ring!
lemma slot_self (he:0< ε):(q.slot ε).self= ε^2*std q.blemish:=by
 rw [Slot.self,q.slot_t he,q.slot_nu he,q.slot_ell,blemish]
 have f:hlog (2/ std q.ℓ)= std (log (2/ q.ℓ)):=
  (rep_map log (pd (rep_std .first (2:ℝ)) (rep_std _ q.ℓ))).unique (rep_std _ _)
 rw [f,std_mul,std_mul]
 ring!
lemma slot_good (he:0< ε) {G:Scale} (hm:G.Mod ε) (hp:G.Mod ε⁻¹):
  Slot.Good G (q.slot ε):=by
 rw [Slot.Good,Slot.Mod,q.slot_t he,q.slot_a,q.slot_ell]
 rw [mul_inv,← std_inv,← std_inv,← std_inv]
 exact ⟨⟨G.mod_std _,G.mod_std _,hm.mul (G.mod_std _)⟩,hp.mul (G.mod_std _),G.mod_std _⟩
end Strip
namespace Layout
variable {I E:Type} (L:Layout I E)
lemma stamps_apart {S} (h:L.Legal S) (ε) (i i') (ne:i≠ i'):
  ((L.slot i).slot ε).Apart ((L.slot i').slot ε):=by
 rw [Slot.Apart,Strip.slot_I,Strip.slot_I]
 refine fence.apart (show 0< _ from std_strictMono (L.slot i).pos)
  (show 0< _ from std_strictMono (L.slot i').pos) ?_
 intro t ht hu
 obtain ⟨j,T,r⟩:=exists_rep_hy t
 have a:=(plt (rep_std j _) r).mp ht.1
 have b:=(ple r (pa (rep_std j _) (rep_std j _))).mp ht.2
 have c:=(plt (rep_std j _) r).mp hu.1
 have d:=(ple r (pa (rep_std j _) (rep_std j _))).mp hu.2
 obtain ⟨l,⟨p,q⟩,s,u⟩:=((a.and b).and (c.and d)).exists
 exact ne (h.separate _ _ (T l) ⟨p,q⟩ ⟨s,u⟩)
end Layout
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
namespace Recipe
abbrev Run (d:Recipe):=Fin d.N
abbrev Reg (d:Recipe):=Option d.Run
variable (d:Recipe)
def tag (j:d.Run):ℝ:=j.val+ 1
def load (j:d.Run):=d.tag j/ d.N
def peak (j:d.Run):=(d.tag j+ 3)/ d.N
lemma tag_range (j:d.Run):1≤ d.tag j∧ d.tag j≤ d.N:=by
 unfold tag; exact ⟨by simp,by exact_mod_cast (show j.val+1≤ d.N from j.isLt)⟩
lemma load_range (j:d.Run):0< d.load j∧ d.load j≤ 1:=by
 have ht:=d.tag_range j
 exact ⟨div_pos (by linarith) (by linarith),div_le_one_of_le₀ ht.2 (by linarith)⟩
lemma peak_sq (j:d.Run):
  d.peak j^ 2≤ d.load j^ 2+ 15* d.tag j/ d.N^2:=by
 unfold peak load
 rw [div_pow,div_pow,← add_div]
 apply div_le_div_of_nonneg_right _ (sq_nonneg _)
 linarith [(d.tag_range j).1]
lemma sum_tag: ∑ j:d.Run,d.tag j= d.N* ((d.N:ℝ)+1)/2:=by
 suffices ∀ n:ℕ, ∑ j:Fin n,((j.val:ℝ)+1)= n* ((n:ℝ)+1)/2 from this _
 intro n
 induction n with
 | zero=> simp
 | succ n ih=>
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
  ring
def wind:ℝ:=(d.N+1)/(2*d.N)
lemma wind_eq: ∑ j:d.Run,(d.load j)^2/ d.tag j= d.wind:=by
 have:=d.casts
 have hn:0< (d.N:ℝ):=by linarith
 have e (j:d.Run):(d.load j)^2/ d.tag j= d.tag j/ d.N^2:=by
  unfold load
  have ht:0< d.tag j:=by linarith [(d.tag_range j).1]
  field_simp
 simp_rw [e,← Finset.sum_div,d.sum_tag]
 unfold wind; field_simp
lemma wind_bounds:1/2≤ d.wind∧ d.wind≤ 1∧ (2-2/d.N)*d.wind≤ 1:=by
 have h:(0:ℝ)< d.N:=by linarith [d.casts]
 unfold wind
 refine ⟨?_,?_,?_⟩<;> field_simp<;> linarith [d.casts]
lemma load_sum: ∑ j:d.Run,d.load j/ d.tag j= 1:=by
 have hn:(0:ℝ)< d.N:=by linarith [d.casts]
 have e (j:d.Run):d.load j/ d.tag j= 1/d.N:=by
  unfold load
  have ht:0< d.tag j:=by linarith [(d.tag_range j).1]
  field_simp
 simp_rw [e]
 simp [Run,mul_inv_cancel₀ hn.ne']
lemma peak_sum:
  ∑ j:d.Run,(d.peak j)^2/ d.tag j≤ d.wind* (1+ 30/ d.N):=by
 have hn:(0:ℝ)< d.N:=by linarith [d.casts]
 calc
  _≤ ∑ j:d.Run,((d.load j)^2/d.tag j+ 15/d.N* (d.load j/d.tag j)):=
   Finset.sum_le_sum fun j _=> by
    apply (div_le_div_of_nonneg_right (d.peak_sq j)
     (by linarith [(d.tag_range j).1])).trans
    unfold load
    apply le_of_eq
    ring
  _= d.wind+ 15/d.N* 1:=by rw [Finset.sum_add_distrib,wind_eq, ← Finset.mul_sum,load_sum]
  _≤ _:=by linear_combination (30/(d.N:ℝ))*d.wind_bounds.1
def pulse:d.Reg→ ℝ
 | none=> 1/4
 | some j=> d.load j/ 4
def radius (q:Strip):d.Reg→ ℝ
 | none=> q.store
 | some _=> q.D d
def alpha (q:Strip) (j:d.Reg):=d.pulse j/ (2* d.radius q j)
lemma pulse_range (j:d.Reg):0< d.pulse j∧ d.pulse j≤ 1/4:=by
 cases j with
 | none=> norm_num [pulse]
 | some j=> simp only [pulse]; constructor<;> linarith [d.load_range j]
lemma radius_pos (q:Strip) (j:d.Reg):0< d.radius q j:=by
 cases j
 · exact q.store_pos
 · exact q.D_pos d
lemma alpha_none (q:Strip):d.alpha q none= q.α:=q.α_eq.symm
lemma alpha_some (q:Strip) (j:d.Run):
  d.alpha q (some j)= d.tag j* q.α:=by
 rw [alpha,pulse,load,radius,q.α_eq,q.scale d]
 ring
def rush:d.Reg→ ℝ
 | none=> 16* d.fee
 | some j=> d.peak j^ 2
end Recipe
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open St Arena
namespace Strip
variable (q:Strip) (d:Recipe)
lemma store_s:1/ √q.s≤ q.store:=
 div_le_div_of_nonneg_right q.bank_one (sqrt_nonneg _)
lemma replay_loss {K:ℝ} (hK:1≤ K):
  2*((2*K*√d.η*q.store)* (2/√q.s)+ q.store* (K*d.η/√q.s))≤
   10*K*q.loss d:=by
 have a:=q.store_pos
 have i:d.η≤ √d.η:=by
  have u:=sq_sqrt d.jitter.le
  nlinarith [sqrt_nonneg d.η,d.jitter,d.small]
 have c:=q.blemish_pos
 have b:=q.vol_pos
 have h:0< K:=by nlinarith
 calc
  _≤ 10*K*(q.store* (√d.η/√q.s)):=by
   linear_combination (2*q.store*K/√q.s)*i
  _≤ _:=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact le_trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (div_nonneg c.le b.le)) a.le) (q.loss_floor d)
variable {g:Scale} {A:Arena g} {V:A.Obj}
variable {K:ℝ} {ε k:g.R}
variable (hK:1≤ K) (he:0< ε) (hk:0≤ k) (ks:Capped (k/ε) q.store)
include hK he hk ks
private lemma root {x:g.R} (hx:0≤ x) (m:Capped (x/ε) (K*d.η/√q.s)):
   Capped ((2*k*x).sqrt/ε) (2*K*√d.η*q.store):=by
 have s:=q.store_pos
 have j:=d.jitter
 have h:0< K:=by nlinarith
 apply Capped.root (by positivity)
 refine (ks.twice.both m ⟨mul_nonneg zero_le_two (div_nonneg hk he.le),div_nonneg hx he.le⟩).settle ?_ ?_
 · refine Growth.AlmostLE.of_le (le_of_eq ?_)
   rw [div_pow,(Scale.R.sqrt_props _).2]
   rw [max_eq_left (mul_nonneg (mul_nonneg zero_le_two hk) hx)]; ring
 calc
   _≤ 2*q.store*(2*K*K*d.η*q.store):=by
    rw [div_eq_mul_one_div]
    gcongr
    · nlinarith
    · exact q.store_s
   _= _:=by linear_combination-(2*K*q.store)^2* sq_sqrt j.le
lemma reserve (X Y T X' Y' T' F R:V.Pt)
  (y:Capped (Y.d₁ Y'/ε) (K*d.η/√q.s))
  (t:Capped (T.d₁ T'/ε) (K*d.η/√q.s))
  (step:Capped (X'.d T'/ε) (2/√q.s))
  (f:F≤ R.shift k) (r:R≤ F.shift k)
  (near:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (R.d Y') (ε))
  (xy:Y.d X= Y'.d X') (ty:Y.d T= Y'.d T'):
  Capped ((((Y.grab F k).d T^ 2- Y.d X^ 2)-
   (F.d T'^ 2- (F.grab Y k).d X'^ 2))/ε^2)
   (10*K*q.loss d):=by
 have a:Capped ((F.grab Y k).d Y'/ε) (2*K*√d.η*q.store):=by
  apply (q.root d hK he hk ks (Y.d₁_nonneg Y') y).down
  have p:=div_le_div_of_nonneg_right (grab_rest Y Y' F R hk f r) he.le
  rw [add_div] at p
  apply Growth.AlmostLE.trans (Growth.AlmostLE.of_le p)
  rw [Growth.AlmostLE,add_sub_cancel_left,max_eq_left
   (div_nonneg (mul_nonneg zero_le_two (R.d_nonneg Y')) he.le)]
  intro v
  apply near
  have w:=v.mul (Grow.refl ε)
  rw [one_mul,div_mul_cancel₀ _ he.ne'] at w
  apply w.trans
  rw [two_mul]
  exact (Grow.refl _).add (Grow.refl _)
 have u:=a.both step ⟨div_nonneg ((F.grab Y k).d_nonneg Y') he.le,
  div_nonneg (X'.d_nonneg T') he.le⟩
 have v:=ks.both t ⟨div_nonneg hk he.le,div_nonneg (T.d₁_nonneg T') he.le⟩
 refine (u.add v).twice.settle (Growth.AlmostLE.of_le ?_) (q.replay_loss d hK)
 have l:=replay_sq X Y T X' Y' T' F hk
 dsimp at l
 rw [xy,ty] at l
 rw [xy]
 linear_combination (1/ε^2)*l
end Strip
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
structure Shell (d θ:ℝ) where
 μ:Measure RailPoint
 finite:IsFiniteMeasure μ
 law (n:ℤ):
  MeasurePreserving (fun z=> (z.1,axis θ n z.2)) μ
   ((volume.restrict (Set.Ioc 0 d)).prod gauss)
instance {d θ:ℝ} (s:Shell d θ):IsFiniteMeasure s.μ:=s.finite
structure Dust (I:Type*) (d θ:ℝ) where
 pos:I→ ℝ
 range (i:I):pos i∈ Set.Icc 0 d
 wind:I→ Vane θ
 avg:Span I
 position (f:ℝ→ ℝ):Continuous f→
  avg.eval (f∘ pos)= ∫ x in Set.Ioc 0 d,f x
namespace Dust
variable {I:Type*} {d θ:ℝ} (B:Dust I d θ)
def sample (f:RailPoint→ ℝ) (i:I):= ∫ z,f (B.pos i,z) ∂(B.wind i).μ
def Blended (S:Shell d θ):Prop:=
 ∀ (f:RailPoint→ ℝ),Continuous f→ ∀ {C:ℝ},(∀ z, |f z| ≤ C)→
  ∫ z,f z ∂S.μ= B.avg.eval (B.sample f)
private def grain (i:I):Measure RailPoint:=
 (B.wind i).μ.map (Prod.mk (B.pos i))
private instance (i:I):IsProbabilityMeasure (B.grain i):=
 (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
private theorem grain_exp (i:I) (hθ:sin θ≠ 0):
   Integrable (‖·‖) (B.grain i)∧
   ∫ z, ‖z‖ ∂B.grain i≤ d+ (1+|sin θ|⁻¹)*4:=by
 let R:=B.wind i
 let c:=1+|sin θ|⁻¹
 have hc:1≤ c:=le_add_of_nonneg_right (inv_nonneg.mpr (abs_nonneg _))
 let f z:=d+ c* (|axis θ 0 z| + |axis θ 1 z|)
 have hx:=B.range i
 have cmp (z:ℝ× ℝ): ‖(B.pos i,z)‖ ≤ f z:=by
   rw [Prod.norm_def,Prod.norm_def]
   simp only [f,axis,rot,Int.cast_zero,Int.cast_one,zero_mul,one_mul,cos_zero,sin_zero,add_zero,norm_eq_abs]
   have hy: |z.2| ≤ |sin θ|⁻¹* (|z.1| + |cos θ*z.1+sin θ*z.2|):=by
     rw [le_inv_mul_iff₀ (by positivity),← abs_mul]
     have w:=abs_sub (cos θ*z.1+sin θ*z.2) (cos θ*z.1)
     rw [add_sub_cancel_left,abs_mul (cos θ)] at w
     linarith [mul_le_of_le_one_left (abs_nonneg z.1) (abs_cos_le_one θ)]
   have t:=abs_of_nonneg hx.1
   have n:=inv_nonneg.mpr (abs_nonneg (sin θ))
   have p:=abs_nonneg (cos θ*z.1+sin θ*z.2)
   have q:=abs_nonneg z.1
   rw [t]
   unfold c
   apply max_le
   · exact hx.2.trans (le_add_of_nonneg_right (by positivity))
   apply max_le
   · nlinarith [hx.1,hx.2,mul_nonneg n q,mul_nonneg n p]
   · linarith [hx.1,hx.2]
 have h (n:ℤ):Integrable (fun z=> |axis θ n z|) R.μ:=
   (R.projects n).integrable_comp_of_integrable gauss_intable.abs
 have hs:Integrable (fun z=> |axis θ 0 z| + |axis θ 1 z|) R.μ:=(h 0).add (h 1)
 have hf:Integrable f R.μ:=(integrable_const _).add (hs.const_mul _)
 have hi:Integrable (fun z=> ‖(B.pos i,z)‖) R.μ:=
   hf.mono' (by fun_prop) (Eventually.of_forall (fun z=> by simpa only [norm_norm] using cmp z))
 constructor
 · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hi
 · rw [grain,integral_map (by fun_prop) (by fun_prop)]
   apply (integral_mono hi hf cmp).trans
   rw [integral_add (integrable_const _) (hs.const_mul _),
     integral_const,probReal_univ,one_smul,integral_const_mul,integral_add (h 0) (h 1)]
   rw [int_map (R.projects 0) (|·|) (by fun_prop),int_map (R.projects 1) (|·|) (by fun_prop)]
   change _≤ d+c*4
   exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [gauss_abs])
     (zero_le_one.trans hc))
theorem exists_blended (hθ:sin θ≠ 0): ∃ S:Shell d θ,B.Blended S:=by
 obtain ⟨μ,hμ,sp⟩:=B.avg.mixture B.grain (fun i=> (B.grain_exp i hθ).1)
  (fun i=> (B.grain_exp i hθ).2)
 have s (f:RailPoint→ ℝ) (hf:Continuous f) {C} (hb: ∀ z, |f z| ≤ C):
   ∫ z,f z ∂μ= B.avg.eval (B.sample f):=by
  rw [sp f hf hb]
  refine congrArg _ (funext fun i=> ?_)
  rw [grain,integral_map (by fun_prop) hf.aestronglyMeasurable]; rfl
 refine ⟨⟨μ,hμ,?_⟩,s⟩
 intro n
 refine ⟨by fun_prop [axis,rot],ext_of_forall_integral_eq_of_IsFiniteMeasure fun f=> ?_⟩
 have c:Continuous (fun x=> ∫ v,f (x,v) ∂gauss):=
  continuous_of_dominated (by fun_prop)
   (fun _=> Eventually.of_forall fun _=> f.norm_coe_le_norm _)
   (integrable_const _) (Eventually.of_forall fun _=> by fun_prop)
 rw [integral_map (by fun_prop [axis,rot]) (by fun_prop),integral_prod f (f.integrable _),
  ← B.position _ c,s _ (by fun_prop [axis,rot]) (fun _=> f.norm_coe_le_norm _)]
 refine congrArg _ (funext fun i=> ?_)
 exact int_map ((B.wind i).projects n) (fun u=> f (B.pos i,u)) (by fun_prop)
theorem dominates {S:Shell d θ} (hS:B.Blended S) (a b:ℝ)
  (f:RailPoint→ ℝ) (hf:Continuous f)
  {C:ℝ} (hc: ∀ z,z.1∈ Set.Ioo a b→ |f z| ≤ C)
  (A:I→ ℝ) {K:ℝ} (hA: ∀ i,0≤ A i∧ A i≤ K)
  (h: ∀ i,B.pos i∈ Set.Ioo a b→ B.sample f i≤ A i):
  ∫ z in Prod.fst ⁻¹' Set.Ioo a b,f z ∂S.μ≤ B.avg.eval A:=by
 let w (n:ℕ) (x:ℝ):=min 1 (max 0 (n* min (x-a) (b-x)))
 let g (n:ℕ) (z:RailPoint):=w n z.1* f z
 have wn n x (hx:x∉ Set.Ioo a b):w n x= 0:=by
  have:min (x-a) (b-x)≤ 0:=le_of_not_gt fun p=>
    hx ⟨sub_pos.mp (lt_min_iff.mp p).1,sub_pos.mp (lt_min_iff.mp p).2⟩
  unfold w
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) this),min_eq_right zero_le_one]
 have bounds (n:ℕ) (x:ℝ):0≤ w n x∧ w n x≤ 1:=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
 have cont n:Continuous (g n):=by unfold g w; fun_prop
 have gb n z: |g n z| ≤ |C| :=by
  unfold g
  by_cases hz:z.1∈ Set.Ioo a b
  · rw [abs_mul,abs_of_nonneg (bounds n z.1).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bounds n z.1).2).trans
     ((hc z hz).trans (le_abs_self C))
  · rw [wn n _ hz,zero_mul,abs_zero]; exact abs_nonneg _
 have ge n i:B.sample (g n) i≤ A i:=by
  have e:B.sample (g n) i= w n (B.pos i)* B.sample f i:=
    integral_const_mul (μ:=(B.wind i).μ) (w n (B.pos i)) (fun z=> f (B.pos i,z))
  rw [e]
  by_cases hi:B.pos i∈ Set.Ioo a b
  · exact (mul_le_mul_of_nonneg_left (h i hi) (bounds n _).1).trans
     (mul_le_of_le_one_left (hA i).1 (bounds n _).2)
  · rw [wn n _ hi,zero_mul]; exact (hA i).1
 rw [← integral_indicator (measurable_fst measurableSet_Ioo)]
 have tend (z:RailPoint):
    Tendsto (fun n=> g n z) atTop (𝓝 ((Prod.fst ⁻¹' Set.Ioo a b).indicator f z)):=by
  by_cases hz:z∈ Prod.fst ⁻¹' Set.Ioo a b
  · rw [Set.indicator_of_mem hz]
    change a< z.1∧ _ at hz
    have ht:=(tendsto_natCast_atTop_atTop.atTop_mul_const
     (show 0< min (z.1-a) (b-z.1) from lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2))).eventually (eventually_ge_atTop 1)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with n hn
    simp only [g,w,min_eq_left (hn.trans (le_max_right (0:ℝ) _)),one_mul]
  · rw [Set.indicator_of_notMem hz]
    simp [g,show ∀ n,w n z.1= 0 from fun n=> wn n _ hz]
 apply le_of_tendsto' (tendsto_integral_of_dominated_convergence
  (fun _=> |C|) (fun n=> (cont n).aestronglyMeasurable) (integrable_const _)
  (fun n=> Eventually.of_forall (gb n)) (Eventually.of_forall tend))
 intro n
 rw [hS (g n) (cont n) (gb n)]
 refine B.avg.le (C:=K+|C|) _ _ fun i=> ⟨ge n i, ?_⟩
 have: |B.sample (g n) i| ≤ |C| :=abs_int_le (fun _=> gb n _)
 linarith [(hA i).2,(abs_le.mp this).1]
end Dust
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
structure Tile (P:Palette) (a:ℝ) where
 i:Fin (P.n+ 1)
 ok:
  let r:=i.val* P.period- P.wrap a
  max r 0< min (r+ P.period) width
namespace Tile
variable {P:Palette} {a:ℝ}
theorem inj:Function.Injective (i (P:=P) (a:=a)):=by
 rintro ⟨_,_⟩ ⟨_,_⟩ h
 cases h
 rfl
instance:Fintype (Tile P a):=Fintype.ofInjective i inj
theorem card:Fintype.card (Tile P a)≤ P.n+ 1:=by
 simpa using Fintype.card_le_of_injective (@i P a) inj
variable (t:Tile P a)
def base:=t.i.val* P.period- P.wrap a
def lo:=max t.base 0
def hi:=min (t.base+ P.period) width
def start:=t.lo- t.base
def tile:=Set.Ioc t.lo t.hi
theorem len:0< t.hi-t.lo∧ t.hi-t.lo≤ P.period:=by
 have h:t.lo< t.hi:=t.ok
 have hl:t.base≤ t.lo:=le_max_left _ _
 have hh:t.hi≤ t.base+P.period:=min_le_left _ _
 exact ⟨sub_pos.mpr h,by linarith only [hl,hh]⟩
theorem start_mem:0≤ t.start∧ t.start≤ width:=by
 have h:t.lo< t.hi:=t.ok
 have hl:t.base≤ t.lo:=le_max_left _ _
 have hh:t.hi≤ t.base+P.period:=min_le_left _ _
 unfold start
 exact ⟨sub_nonneg.mpr hl,by linarith only [h,hh,P.period_le]⟩
theorem mem {x} (h:x∈ t.tile):x∈ band∧ P.wrap (x+ a)= x- t.base:=by
 change t.lo< x∧ x≤ t.hi at h
 have hz₀:0≤ t.lo:=le_max_right _ _
 have hz₁:t.hi≤ width:=min_le_right _ _
 have hl:t.base≤ t.lo:=le_max_left _ _
 have hh:t.hi≤ t.base+P.period:=min_le_left _ _
 refine ⟨⟨hz₀.trans_lt h.1,h.2.trans hz₁⟩, ?_⟩
 obtain ⟨-,z,hz⟩:=(toIocMod_eq_iff P.period_pos).mp
  (show toIocMod P.period_pos 0 a= P.wrap a from rfl)
 apply (toIocMod_eq_iff P.period_pos).mpr
 refine ⟨⟨by linarith only [hl,h.1],by linarith only [hh,h.2]⟩,
  z+ t.i.val, ?_⟩
 rw [zsmul_eq_mul] at hz ⊢
 push_cast
 unfold base
 linarith only [hz]
theorem separate (u:Tile P a) {x} (ht:x∈ t.tile) (hu:x∈ u.tile):t= u:=by
 apply inj
 apply Fin.ext
 have he:t.base= u.base:=by linarith only [(t.mem ht).2,(u.mem hu).2]
 unfold base at he
 have hmul:(t.i.val:ℝ)*P.period= (u.i.val:ℝ)*P.period:=by
  linarith only [he]
 exact_mod_cast (mul_right_cancel₀ P.period_pos.ne' hmul)
theorem nper (P:Palette):P.n* P.period= width:=by
 unfold Palette.period
 have hn:(P.n:ℝ)≠ 0:=(lt_of_lt_of_le zero_lt_one P.n_real).ne'
 field_simp [hn]<;> ring
theorem cover (P:Palette) (a:ℝ) {x} (hx:x∈ band): ∃ t:Tile P a,x∈ t.tile:=by
 change 0< x∧ x≤ width at hx
 have ha:0< P.wrap a∧ P.wrap a≤ P.period:=P.wrap_mem a
 have hp:=P.period_pos
 let y:=(x+P.wrap a)/P.period
 have hy:0< y:=div_pos (add_pos hx.1 ha.1) hp
 let n:= ⌈y⌉₊ - 1
 have hc:1≤ ⌈y⌉₊ :=Nat.one_le_ceil_iff.mpr hy
 have hn:n+1= ⌈y⌉₊ :=Nat.sub_add_cancel hc
 have hlt:n< ⌈y⌉₊ :=by omega
 have h₀:(n:ℝ)*P.period< x+P.wrap a:=
  (lt_div_iff₀ hp).mp (Nat.lt_ceil.mp hlt)
 have hncast:(n:ℝ)+1= (⌈y⌉₊:ℝ):=by exact_mod_cast hn
 have h₁:x+P.wrap a≤ ((n:ℝ)+1)*P.period:=by
  apply (div_le_iff₀ hp).mp
  change y≤ _
  rw [hncast]
  exact Nat.le_ceil _
 have hyb:y≤ (P.n:ℝ)+1:=by
  apply (div_le_iff₀ hp).mpr
  rw [add_mul,nper,one_mul]
  linarith only [hx.2,ha.2]
 have hcb: ⌈y⌉₊ ≤ P.n+1:=by
  apply Nat.ceil_le.mpr
  simpa only [Nat.cast_add,Nat.cast_one] using hyb
 let i:Fin (P.n+1):=⟨n,by omega⟩
 have h₂:max (i.val*P.period-P.wrap a) 0< x:=by
  simpa [i,sub_lt_iff_lt_add] using And.intro h₀ hx.1
 have h₃:x≤ min (i.val*P.period-P.wrap a+P.period) width:=by
  apply le_min
  · change x≤ (n:ℝ)*P.period-P.wrap a+P.period
    linarith only [h₁]
  · exact hx.2
 exact ⟨⟨i,h₂.trans_le h₃⟩,h₂,h₃⟩
end Tile
structure Scene where
 X:ℝ
 big:1≤ X
 P:Palette
 cap:P.cap≤ 4*X^4
 count:P.n≤ exp (2*X)
theorem exp_two {t:ℝ} (ht:t≤ width):exp t≤ 2:=by
 rw [← le_log_iff_exp_le (by norm_num)]
 have hl:(1:ℝ)/2≤ log 2:=by
  linarith [one_sub_inv_le_log_of_pos (x:=2) (by norm_num)]
 unfold width at ht
 linarith only [ht,hl]
structure Cell where
 x:ℝ
 a:Style
 m:ℝ
 pos:0< m
 σ:ℝ
 sign:σ= 1∨ σ= -1
namespace Cell
variable (C:Cell)
def echo (e:Return):Cell where
 x:=C.x- e.gap
 a:=C.a
 m:=C.m* exp (-e.gap/2)
 pos:=mul_pos C.pos (exp_pos _)
 σ:=e.ζ* C.σ
 sign:=by rcases C.sign with h|h<;> rcases e.sign with k|k<;> simp [h,k]
def box (t:ℝ):=Set.Ioc (t+C.x) (t+C.x+width)
variable (S:Scene)
abbrev Tiles:=Tile S.P C.a.1
def strip (t:ℝ) (u:C.Tiles S):Strip where
 x:=t+ C.x+ u.lo
 ℓ:=u.hi- u.lo
 m:=C.m* (exp (-u.start)/ S.P.norm)
 C:=exp (u.start/2)* S.P.c C.a.2
 b:=bank S.X* exp (u.start/2)
 σ:=C.σ
 pos:=u.len.1
 short:=u.len.2.trans S.P.period_le
 weight:=mul_pos C.pos (div_pos (exp_pos _) S.P.norm_pos)
 clip:=mul_pos (exp_pos _) (S.P.mem _).1
 bank:=by
  have h:=one_le_exp (show 0≤ u.start/2 from div_nonneg u.start_mem.1 zero_le_two)
  have hX:=one_le_pow₀ (n:=4) S.big
  have hc:=(S.P.mem C.a.2).2.trans S.cap
  have he:=exp_pos (u.start/2)
  unfold Window.bank
  nlinarith only [h,mul_le_mul_of_nonneg_right hX he.le,
   mul_le_mul_of_nonneg_left hc he.le,he]
 sign:=C.sign
variable (t:ℝ) (u:C.Tiles S)
theorem strip_echo (e:Return):
  e.Pair (C.strip S t u) ((C.echo e).strip S t u) where
 x:=by simp [strip,echo]<;> ring
 ℓ:=rfl
 m:=by simp [strip,echo]<;> ring
 C:=rfl
 b:=rfl
 σ:=rfl
theorem strip_band (x):x∈ (C.strip S t u).band↔ x-(t+C.x)∈ u.tile:=by
 simp [Strip.band,strip,Tile.tile]
 constructor<;> rintro ⟨h₁,h₂⟩<;> constructor<;> linarith only [h₁,h₂]
theorem strip_sub:(C.strip S t u).band⊆ C.box t:=by
 intro x hx
 obtain ⟨h₁,h₂⟩:=(u.mem ((C.strip_band ..).mp hx)).1
 change 0< x-(t+C.x) at h₁
 change x-(t+C.x)≤ width at h₂
 change t+C.x< x∧ x≤ t+C.x+width
 exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
theorem strip_sep (v:C.Tiles S) {x}
  (hu:x∈ (C.strip S t u).band) (hv:x∈ (C.strip S t v).band):u= v:=
 u.separate _ ((C.strip_band ..).mp hu) ((C.strip_band ..).mp hv)
theorem strip_cover {x} (hx:x∈ C.box t):
  ∃ w,x∈ (C.strip S t w).band:=by
 obtain ⟨h₁,h₂⟩:=hx
 obtain ⟨w,hw⟩:=Tile.cover S.P C.a.1 (x:=x-(t+C.x)) (by
  change 0< x-(t+C.x)∧ x-(t+C.x)≤ width
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩)
 exact ⟨w,(C.strip_band ..).mpr hw⟩
theorem profiles {x} (hx:x∈ (C.strip S t u).band):
  let a:=S.P.atStyle (x-(t+C.x)) C.a
  (C.strip S t u).f x= C.m* S.P.f a.1∧
  (C.strip S t u).bankAt x= S.P.b S.X a∧
  (C.strip S t u).clipAt x= S.P.C a:=by
 have he:S.P.wrap (x-(t+C.x)+C.a.1)= u.start+ (x- (t+C.x+u.lo)):=by
  rw [(u.mem ((C.strip_band ..).mp hx)).2]
  unfold Tile.start
  ring
 simp only [Strip.f,Strip.bankAt,Strip.clipAt,strip,Palette.f,Palette.b,
  Palette.C,Palette.z,Palette.atStyle,Palette.wrap_wrap]
 rw [he,neg_add,neg_sub,add_div,exp_add,exp_add]
 exact ⟨by ring,by ring,by ring⟩
theorem strip_amp:
  (C.strip S t u).m≤ C.m* 2:=by
 have h:exp (-u.start)≤ 1:=exp_le_one_iff.mpr (neg_nonpos.mpr u.start_mem.1)
 change C.m* (exp (-u.start)/ S.P.norm)≤ _
 exact mul_le_mul_of_nonneg_left
  ((div_le_iff₀ S.P.norm_pos).mpr (by linarith only [h,S.P.norm_ge])) C.pos.le
theorem strip_bank:(C.strip S t u).b≤ bank S.X* 2:=
 mul_le_mul_of_nonneg_left (exp_two (by linarith only [u.start_mem.2,width_pos])) (bank_nonneg _)
theorem strip_C:S.P.c C.a.2≤ (C.strip S t u).C:=
 le_mul_of_one_le_left (S.P.mem _).1.le (one_le_exp (div_nonneg u.start_mem.1 (by norm_num)))
theorem strip_short:(C.strip S t u).ℓ≤ S.P.period:=u.len.2
theorem strip_ends:
   t+ C.x≤ (C.strip S t u).x∧
   (C.strip S t u).x+ (C.strip S t u).ℓ≤ t+ C.x+ width:=by
 simp only [strip,Tile.lo,Tile.hi]
 constructor
 · linarith only [le_max_right u.base (0:ℝ)]
 · linarith only [min_le_right (u.base+S.P.period) width]
end Cell
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
namespace Palette
variable (P:Palette) (X:ℝ)
lemma int_moment {g:ℝ→ ℝ} (hg:Continuous g):
  Integrable (fun a=> P.moment X a g) P.law∧
  ∫ a,P.moment X a g ∂P.law= P.bankAvg X* ∫ z in band,g z:=by
 have ig:Integrable g (volume.restrict band):=hg.integrableOn_Ioc
 have hi:Integrable (Function.uncurry (fun a z=> P.fb X (P.atStyle z a)* g z))
   (P.law.prod (volume.restrict band)):=
  intable_of_bound _ ((integrable_const (2* (bank X* 2))).mul_prod ig.abs)
   (Measurable.aestronglyMeasurable (by unfold Function.uncurry; have hw:=P.measurable_wrap; have hb:=P.meas_fb X; fun_prop [atStyle]))
   (fun ⟨a,z⟩=> by
    rw [Function.uncurry_apply_pair,abs_mul]
    exact mul_le_mul_of_nonneg_right (P.abs_fb _ _) (abs_nonneg _))
 refine ⟨hi.integral_prod_left, ?_⟩
 unfold moment
 rw [integral_integral_swap hi, ← integral_const_mul]
 congr 1
 ext z
 rw [integral_mul_const,int_map (P.at_mp z) _ (P.fb_int X).aestronglyMeasurable]
 rfl
lemma mean_charge (d:ℝ):
  TwinMean P.law (fun _ a=> P.charge X d a)
   (P.zCoeff X* (tentMoment* (exp (d/2)+ exp (-d/2)))):=by
 have h (g k:ℝ→ ℝ) (hg:Continuous g) (hk:Continuous k):
   TwinMean P.law (fun _ a=> P.moment X a.1 g* P.moment X a.2 k)
    (P.zCoeff X* ((∫ z in band,g z)* ∫ z in band,k z)):=by
  obtain ⟨ig,vg⟩:=P.int_moment X hg
  obtain ⟨ik,vk⟩:=P.int_moment X hk
  refine ⟨fun _=> ig.mul_prod ik,ShiftMean.of_eq (fun _=> ?_)⟩
  rw [integral_prod_mul (fun a=> P.moment X a g) (fun a=> P.moment X a k),
   vg,vk,zCoeff]
  ring
 let g (z:ℝ):=exp (z/2)
 let k (z:ℝ):=exp (-z/2)
 have hg:Continuous g:=by unfold g; fun_prop
 have hk:Continuous k:=by unfold k; fun_prop
 convert! ((h k g hk hg).mul (exp (d/2))).add ((h g k hg hk).mul (exp (-d/2))) using 1
 unfold tentMoment band g k
 ring
variable {S:Set Nat.Primes} {θ:Nat.Primes→ ℝ}
lemma mean_cellScore (R:Tracks S θ) (ht: ∀ p∈ S,TraceAngle p (θ p))
  (χ:Color) (x y i:ℝ):
  TwinMean P.law (P.cellScore X R χ x y i) (P.cellAvg X S θ χ i (y-x)):=by
 let d:=y-x
 have sum:=TwinMean.sum (s:=patch S d) (fun q hq=>
  (P.mean_reward X R χ q ((mem_patch S).mp hq).1
   (ht _ ((mem_patch S).mp hq).1) x y i).mul (weight q))
 convert! sum.sub (P.mean_charge X d) using 1
 change P.cellAvg X S θ χ i d= _
 rw [cellAvg,scalar,angular,Z,mixedAvg,mixedAvg,mul_sub]
 rw [sub_add_eq_add_sub,sub_add_eq_add_sub]
 congr 1
 simp only [kernel,Finset.mul_sum, ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro q _
 unfold d
 ring
lemma mean_echoScore (R:Tracks S θ) (ht: ∀ p∈ S,TraceAngle p (θ p))
  (χ:Color) (ζ g x y i:ℝ):
  TwinMean P.law (P.echoScore X R χ ζ g x y i)
   (P.echoAvg X S θ χ ζ g i (y-x)):=by
 have h:=P.mean_cellScore X R ht χ
 rw [echoAvg,show g+(y-x)= y-(x-g) by ring,show g-(y-x)= x-(y-g) by ring]
 exact (h x y i).add (((h (x-g) y (ζ*i)).add (h (y-g) x (ζ*i)).swap).mul _)
lemma mean_sortedScore (R:Tracks S θ) (ht: ∀ p∈ S,TraceAngle p (θ p))
   (χ:Color) (ζ g x y i:ℝ):
   TwinMean P.law (P.sortedScore X R χ ζ g x y i)
    (P.echoAvg X S θ χ ζ g i |x-y|):=by
 unfold sortedScore
 by_cases h:x< y
 · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
   simpa only [h, ↓reduceIte] using P.mean_echoScore X R ht χ ζ g x y i
 · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]
   simpa only [h, ↓reduceIte] using (P.mean_echoScore X R ht χ ζ g y x i).swap
end Palette
lemma LayoutBound.sep {S θ χ spin P X U D c ζ g}
  (h:LayoutBound S θ χ spin P X U D c ζ g)
  (ht: ∀ p∈ S,TraceAngle p (θ p)):
  SepBound U D (fun a b d=>
   P.echoAvg X S θ χ ζ g (mark spin a b) d+ (width^2*c- X⁻¹/4)):=by
 obtain ⟨R,hR⟩:=h
 intro n s x m σ hx hsep hm
 exact TwinMean.random (s:=s.offDiag) Prod.fst Prod.snd
  (fun _ hp=> (Finset.mem_offDiag.mp hp).2.2)
  (fun p _=>
   ((P.mean_sortedScore X R ht χ ζ g (x p.1) (x p.2)
    (mark spin (σ p.1) (σ p.2))).add (.const _ (width^2*c- X⁻¹/4))).mul
     (m p.1* m p.2)) (hR n s x m σ hx hsep hm)
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
namespace Palette
def hot {X:ℝ} (hx:0< X):Palette where
 n:=1
 np:=zero_lt_one
 c:=radius X
 meas:=by fun_prop [radius,clip]
 cap:=4*X^4
 mem:=fun x=> ⟨lt_of_lt_of_le (by positivity) (radius_mem hx.le x).1,
  (radius_mem hx.le x).2⟩
 base:=gauss
 prob:=inferInstance
private lemma tilted_bound {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
  {f w:Ω→ ℝ} {c B:ℝ} (hi:Integrable f μ)
  (hw:Integrable w μ) (hw' : ∫ a,w a ∂μ= 1)
  (h: ∀ a, |f a- w a* c| ≤ w a* B):
  |(∫ a,f a ∂μ)- c| ≤ B:=by
 have he: ∫ a,w a* c ∂μ= c:=by rw [integral_mul_const,hw',one_mul]
 rw [← he, ← integral_sub hi (hw.mul_const _)]
 exact abs_int_bound _ (hw.mul_const B) h (by rw [integral_mul_const,hw',one_mul])
variable (P:Palette)
lemma f_int:Integrable (fun a=> P.f a.1) P.law:=
 measurePreserving_fst.integrable_comp_of_integrable P.intable_f
lemma tilt_two {F:Style→ Style→ ℝ} {c B M:ℝ}
  (hm:Measurable (Function.uncurry F)) (hM: ∀ a b, |F a b| ≤ M)
  (h: ∀ a u, |(∫ v,F a (u,v) ∂P.base)- c| ≤ B):
  |(∫ p,P.ff p* F p.1 p.2 ∂P.two)- c| ≤ B:=by
 have hi:=P.intable_weighted (F:=fun p=> F p.1 p.2) hm (fun _=> hM ..)
 rw [integral_prod _ hi]
 apply tilted_bound hi.integral_prod_left P.f_int P.law_f
 intro a
 simp only [ff,mul_assoc,integral_const_mul]
 rw [← mul_sub,abs_mul,abs_of_pos (P.f_pos _)]
 apply mul_le_mul_of_nonneg_left _ (P.f_pos _).le
 have hm' :Measurable (F a):=hm.fun_comp (f:=fun b=> (a,b)) (by fun_prop)
 have hi' :Integrable (fun b=> P.f b.1* F a b) (P.unif.prod P.base):=
  intable_of_bound _ (P.f_int.mul_const M)
   (Measurable.aestronglyMeasurable ((P.meas_f.fun_comp measurable_fst).mul hm'))
   (fun b=> by
    rw [abs_mul,abs_of_pos (P.f_pos _)]
    exact mul_le_mul_of_nonneg_left (hM _ _) (P.f_pos _).le)
 rw [law,integral_prod _ hi']
 apply tilted_bound hi'.integral_prod_left P.intable_f P.int_f
 intro u
 dsimp only
 rw [integral_const_mul, ← mul_sub,abs_mul,abs_of_pos (P.f_pos _)]
 exact mul_le_mul_of_nonneg_left (h _ _) (P.f_pos _).le
lemma hot_mean (S:Set Nat.Primes) (θ:Nat.Primes→ ℝ) {X:ℝ} (hx:0< X):
  HeatAvg S θ X ((hot hx).mixedAvg S θ 1):=by
 refine ⟨cont_mixedAvg ..,fun d c B h=> ?_⟩
 rw [mixedAvg_int]
 simp_rw [div_one]
 let Q:=hot hx
 apply Q.tilt_two (F:=fun a b=> mixed S θ d (Q.C a) (Q.C b))
  (by unfold Function.uncurry; have hm:=Q.meas_C; exact (measurable_mixed S θ).fun_comp (f:=fun a:Style× Style=> (d,Q.C a.1,Q.C a.2)) (by fun_prop)) (fun _ _=> mixed_bound ..)
 intro a u
 exact h (Q.C a)
  (((radius_mem hx.le _).1).trans (le_mul_of_one_le_left (Q.mem _).1.le (Q.z_lower _)))
  (Q.z u) (Q.z_lower _)
end Palette
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
open Lap
variable (S:Set Nat.Primes)
def testProf (X z:ℝ) (J:ℝ→ ℝ):=
 profiles (profile S X z 0 J 1) (profile S X z 0 J (-1))
def rankProf (X z r:ℝ) (J:ℝ→ ℝ):=
 let f:=profile S X z (width^2*r) J 1
 profiles f f
def LargeBounds (θ:Nat.Primes→ ℝ) (r:ℕ):Prop:=
 ∀ c:ℝ,c< r→ ∃ c'≥ c, ∃ k:ℕ,11≤ k∧
  ∀ᶠ X in atTop, ∃ z J,HeatAvg S θ X J∧ |z| ≤ X^11∧
   SepBound (X^(k+3)) (X^10) (testProf S X z J)∧
   SepBound (X^(k+3)) (X^k) (rankProf S X z c' J)
private lemma combine {s t ε P Q R W I J:ℝ}
  (hs:0< s) (ht:4*s≤ t) (he:0< ε)
  (h:P+ Q+ 2* (s/(s+t)*R+ t/(s+t)*W)≤ 0)
  (hp:0+ 1*I≤ P+ 6*ε)
  (hq:0+ 1*J≤ Q+ 6*ε)
  (hr:0+ -1*I≤ R+ 6*ε)
  (hw:0+ -1*J≤ W+ 6*ε):
  I≤ J+ 48*ε:=by
 have hp' :0< t:=by linarith
 have hd:0< t-s:=by linarith
 field_simp at h
 apply le_of_mul_le_mul_left _ hd
 linarith only [h,
  mul_le_mul_of_nonneg_left (add_le_add hp hq) (add_nonneg hs.le hp'.le),
  mul_le_mul_of_nonneg_left hr hs.le,mul_le_mul_of_nonneg_left hw hp'.le,
  mul_le_mul_of_nonneg_right (show 3*s≤ t by linarith) he.le]
private lemma scaled {θ r} (hf:KernelFacts S) (hp:MixedPoly S θ) (hb:LargeBounds S θ r)
  {c ε:ℝ} (hc:c< r) (he:0< ε):
  ∀ᶠ X in atTop,(X^12)⁻¹* lap (K S θ) (X^12)⁻¹≤ -(width^2)*c+ 58*ε:=by
 obtain ⟨c',hc',k,hk,h⟩:=hb c hc
 filter_upwards [h,Thin.lift_law (k+3),short_score hf hp he,
  scalar_score hf 11 0 he,scalar_score hf (k+1) 0 he,scalar_score hf (k+1) (width^2*c') he,
  eventually_ge_atTop 4] with X h lift short testS testT rankT hX
 obtain ⟨z,J,hj,hz,htest,hrank⟩:=h
 have hx:0< X:=by linarith only [hX]
 have hx1:1≤ X:=by linarith only [hX]
 let s:=X^12
 let t:=X^(k+1+1)
 let U:=X^(k+3)
 have hs:0< s:=by unfold s; positivity
 have ht:0< t:=by unfold t; positivity
 have hu:X^13≤ U:=pow_le_pow_right₀ hx1 (by omega)
 have hpow:X^11≤ X^(k+1):=pow_le_pow_right₀ hx1 (by omega)
 have hst:4*s≤ t:=calc
  _≤ X*s:=by gcongr
  _= X^13:=by unfold s; ring
  _≤ t:=pow_le_pow_right₀ hx1 (by omega)
 have hD (n:ℕ): |X* X^n| ≤ X^(n+1):=by rw [abs_of_pos (by positivity), ← pow_succ']
 specialize testS hu (hD 10) hz hj.cont
 specialize testT (U:=U) le_rfl ((hD 10).trans hpow) (hz.trans hpow) hj.cont
 specialize rankT (U:=U) le_rfl (hD k) (hz.trans hpow) hj.cont 1
 have cont c i:=cont_profile S hj.cont X z c i
 have hs' :score s U 0 J≤ score t U 0 J+ 48*ε:=
  combine hs hst he
    (law_test (cont 0 1) (cont 0 (-1)) (lift _ (by positivity) _ htest) hs ht)
    (testS 1) (testT 1) (testS (-1)) (testT (-1))
 have ht' :=law_rank (cont (width^2*c') 1) (lift _ (by positivity) _ hrank) ht
 linarith only [hs',ht',rankT,short hj hu,mul_le_mul_of_nonneg_left hc' (sq_nonneg width)]
theorem radial_of_large {θ r} (hf:KernelFacts S) (hp:MixedPoly S θ) (hb:LargeBounds S θ r):
  RadialScores S θ r:=by
 refine ⟨hp.poly_K,fun c hc=> ?_⟩
 obtain ⟨c',hcc,hc'⟩:=exists_between hc
 have he:0< width^2*(c'-c)/58:=
  div_pos (mul_pos (pow_pos width_pos _) (sub_pos.mpr hcc)) (by norm_num)
 have hl:Tendsto (fun σ:ℝ=> σ⁻¹^ ((12:ℕ):ℝ)⁻¹) (𝓝[>] 0) atTop:=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_inv_nhdsGT_zero
 filter_upwards [hl.eventually (scaled S hf hp hb hc' he),self_mem_nhdsWithin] with σ h hσ
 rw [rpow_inv_natCast_pow (inv_nonneg.mpr (Set.mem_Ioi.mp hσ).le) (by decide),inv_inv] at h
 exact h.trans (by apply le_of_eq; ring)
end OAI.NumberTheory.RankCircuits.Window
end
end
end
