import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V022

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Explicit proof terms adapted from cadamcat/tate-shafarevich-finiteness-lean4
   at 7f684fc5d47bc2c0db67b59a84d9485c237994bf. -/

namespace OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v
variable {Γ:Type u} {C:Context Γ} {p:Prop} {q:Γ → Prop}
def hold (C:Context Γ) {p:Prop} (x:p) {q:Γ → Prop} (d:Rel C p q) :
   Context (Subtype q) where
 e:=assumeProof Γ q p C.e x
 valid j s:=C.valid j (fun i=> (s i).1)
 ok:=by
   obtain ⟨j,s,g⟩:=C.ok
   obtain ⟨r,_,w⟩:=reindex_of_eventually ((d.get g).mp x)
   exact ⟨r.stage,fun i=> ⟨s (r i),w i⟩,C.ext g r⟩
 sound:=fun {j s} w=> models_assumeProof _ _ _ _ _ _ (fun i=> (s i).2) (C.sound w)
 ext:=fun w r=> C.ext w r
lemma proofV {Δ:Type v} {P:Δ → Prop} {e:Env Δ} {s:Γ → Δ} {x:p}
   (he:Model C e s) (u:∀ t,P (s t)) :
   Model C (assumeProof Δ P p e x) (fun t=> ⟨s t,u t⟩):=
 ⟨fun w=> models_assumeProof _ _ _ _ _ _ _ (he.get w)⟩
lemma underV {x:p} {d:Rel C p q} {I:Obj.{v}} {y:I} {a:Γ → Type v}
   {f:∀ t,a t} {b:Subtype q → Type v} {z:∀ t,b t}
   (r:Val C y f) (h:(fun t:Subtype q=> a t.1)=b)
   (k:HEq (fun t:Subtype q=> f t.1) z) :
   Val (hold C x d) y z:=by
 subst b
 obtain rfl:=eq_of_heq k
 exact ⟨fun w=> r.get w⟩
lemma dependV {f:p → Prop} {g:Subtype q → Prop}
   (d:Rel C p q) (k:∀ x,Rel (hold C x d) (f x) g) :
   Rel C (∀ x,f x) (fun t=> ∀ h,g ⟨t,h⟩):=by
 constructor
 intro j s w
 exact tr_imp _ _ _ (fun i h=> g ⟨s i,h⟩) (d.get w)
   (fun x r u=> (k x).get (s:=fun i=> ⟨s (r i),u i⟩) (C.ext w r))
def Claim.keep (d:Claim C p) (x:p):=hold C x d.val
abbrev holdIm (C:Context Γ) (I:Obj.{v}) (d:Image C I:=by
 constructor
 repeat' first
   | apply underV | apply here | apply here1 | apply here2
   | apply constV | apply emptyV | apply pushV | apply dataV | apply typeV | apply backV
   | rfl
 all_goals try rfl):=d
abbrev liftC (C:Context Γ) (p:Prop) (d:Claim C p:=by
 constructor
 repeat' first
   | apply here | apply hereD | apply here1 | apply here2
   | (solve | repeat' first | apply here | apply backV | apply underV | rfl)
   | apply constV | apply emptyV | apply pushV | apply proofV
   | apply dataD | apply typeV | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
   | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
   | apply everyV | apply someV | apply dependV
   | apply backV | apply underV | (intro;apply laterV)
   | (intro t;first | exact t.2 | exact t.1.2 | exact t.1.1.2 | exact t.1.1.1.2)
   | rfl
 all_goals try rfl
 all_goals try (simp only [Sigma.casesOn,Subtype.casesOn];rfl)
 all_goals try rfl):=d
end NSA.Pin21
end
noncomputable section
namespace NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u
variable {Γ:Type u}
lemma finPair23 {A B:Type} (a:Finite A) (b:Finite B):Finite (A × B):=by
 letI:=a;letI:=b;infer_instance
abbrev prodAsk (C:Context Γ) (p:Prop) (d:Claim C p:=by
 constructor
 repeat' first
   | apply here | apply hereD | apply here1 | apply here2
   | (solve | repeat' first | apply here | apply backV | apply underV | rfl)
   | apply constV | apply emptyV | apply pushV | apply proofV
   | apply dataD | apply typeV | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
   | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
   | apply everyV | apply someV | apply dependV
   | apply backV | apply underV | (intro;apply laterV)
   | (intro t;first | exact t.2 | exact t.1.2 | exact t.1.1.2 | exact t.1.1.1.2 | exact finPair23 t.2 t.1.2 | exact finPair23 t.1.2 t.2)
   | rfl
 all_goals try rfl
 all_goals try (simp only [Sigma.casesOn,Subtype.casesOn];rfl)
 all_goals try rfl):=d
end NSA.Pin21
end
-- OAI.NumberTheory.RankCircuits.Freeze.Console
section
noncomputable section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square
variable (E:Env)
abbrev Sensor:=(Arr (fixed (Keys.Button E)) (GridM E))
abbrev KeysPad:=(Arr (Pixel E) (GridM E))
abbrev Wave:=(Arr (Sensor E) ((field E).K))
abbrev Strings:=(Arr (Pixel E) (fixed Z))
def console (L:Obj):Obj:=
 (obj (ad (ad start (job E)) L) (by rintro ⟨⟨_,uJob⟩,L⟩;exact Keys.Action uJob L))
abbrev Console (L:Obj):Type _:=console E L
variable {E}
def gauge (y:Strings E) (σ:(field E).Gal):Sensor E:=
 (by refine (im (ad (ad (ad start (job E)) y) σ) _).pick ?_;rintro ⟨⟨⟨_,uJob⟩,y⟩,σ⟩;exact Keys.gauge uJob y σ)
def chip (q:Sensor E):Wave E:=
 (by refine (im (ad (ad start (job E)) q) _).pick ?_;rintro ⟨⟨_,uJob⟩,q⟩;exact Keys.chip uJob q)
def mark (c:(fixed ℕ)) (y:Strings E):Wave E:=
 (by refine (im (ad (ad (ad start (job E)) c) y) _).pick ?_;rintro ⟨⟨⟨_,uJob⟩,c⟩,y⟩;exact Keys.mark uJob c y)
def tilt (c:(fixed ℕ)) (y:Strings E) (σ:(field E).Gal) (n:(fixed ℤ)):Wave E:=
 chip (n•gauge y σ)*mark c (n•y)
def listen (c:(fixed ℕ)) (v:(Arr (Pixel E) (fixed ℤ)))
   (t:(Arr (GridM E) ((field E).K))):Wave E:=
 (by refine (im (ad (ad (ad (ad start (job E)) c) v) t) _).pick ?_;rintro ⟨⟨⟨⟨_,uJob⟩,c⟩,v⟩,t⟩;exact Keys.listen uJob c v t)
def Stringed (y:Strings E):Prop:=∀ i,IsLabel E (y i)
def Lit (u:Wave E):Prop:=∀ p,u p≠0
lemma labels_stringed (l:Level):Stringed (labels E l):=labels_mem E l
lemma chip_lit (q:Sensor E):Lit (chip q):=by
 refine (ask (ad (ad start (job E)) q) _).use ?_;rintro ⟨⟨_,uJob⟩,q⟩;exact Keys.chip_ne _ _
lemma stringed_main (j:Job E) (y:Dot E → Z)
   (h:∀ i,pr (y i)∈E.level j.d) :
   ∀ i,pr (y i)∈j.main:=
 fun i=> E.level_mono j.d_dvd (h i)
lemma mark_lit (c:(fixed ℕ)) {y:Strings E} (h:Stringed y):Lit (mark c y):=by
 revert h;refine (ask (ad (ad (ad start (job E)) c) y) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,c⟩,y⟩ h;exact Keys.mark_ne _ _ (stringed_main _ _ h)
private lemma wave_nz {k:NF} {x y:k.K} (hx:x≠0) (hy:y≠0):x*y≠0:=by
 revert hx hy;refine (ask (ad (ad (ad start k) x) y) _).use ?_
 rintro ⟨⟨⟨_,k⟩,x⟩,y⟩ h t
 exact mul_ne_zero h t
private lemma wave_inv {k:NF} {x:k.K} (hx:x≠0):x⁻¹*x=1:=by
 revert hx;refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩ h
 exact inv_mul_cancel₀ h
private lemma wave_comm {k:NF} (x y:k.K):x*y=y*x:=by
 refine (ask (ad (ad (ad start k) x) y) _).use ?_
 rintro ⟨⟨⟨_,k⟩,x⟩,y⟩
 exact mul_comm x y
private lemma wave_one (k:NF):(1:k.K)*1=1:=by
 refine (ask (ad start k) _).use ?_
 rintro ⟨_,k⟩
 exact one_mul _
private lemma labels_smul23 (j:fixed ℤ) (y:Strings E) (i:Pixel E) :
   (j•y) i=j•y i:=by
 rw [grid_smul]
 generalize y i = t
 refine (ask (ad (ad start j) t) _).use ?_
 rintro ⟨⟨_,j⟩,t⟩;rfl
lemma tilt_lit (c:(fixed ℕ)) {y:Strings E} (h:Stringed y) (σ n):Lit (tilt c y σ n):=by
 intro p
 rw [tilt,NF.row_mul]
 refine wave_nz (chip_lit (n•gauge y σ) p) (mark_lit c (y:=n•y) ?_ p)
 intro i
 rw [labels_smul23]
 exact IsLabel.zsmul E n (h i)
lemma chip_zero:chip (0:Sensor E)=1:=by refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩;exact Keys.chip_zero _
lemma mark_zero (c:(fixed ℕ)):mark c (0:Strings E)=1:=by refine (ask (ad (ad start (job E)) c) _).use ?_;rintro ⟨⟨_,uJob⟩,c⟩;exact Keys.mark_zero ..
lemma tilt_zero (c:(fixed ℕ)) (y:Strings E) (σ):tilt c y σ 0=1:=by
 have a : (0:fixed ℤ) • gauge y σ = (0:Sensor E) := by
   generalize gauge y σ = q
   refine (ask (ad (ad start (job E)) q) _).use ?_
   rintro ⟨⟨_,J⟩,q⟩
   funext i
   exact zero_zsmul (q i)
 have b : (0:fixed ℤ) • y = (0:Strings E) := by
   apply arr_ext; intro i
   rw [grid_smul]
   refine (ask (ad (ad start y) i) _).use ?_
   rintro ⟨⟨_,y⟩,i⟩
   exact zero_zsmul (y i)
 rw [tilt,a,b,chip_zero,mark_zero]
 apply arr_ext; intro i; rw [NF.row_mul,NF.row_one,wave_one]
lemma chip_add (q s:Sensor E):chip (q+s)=chip q*chip s:=by
 apply arr_ext; intro i
 rw [NF.row_mul]
 refine (ask (ad (ad (ad (ad start (job E)) q) s) i) _).use ?_
 rintro ⟨⟨⟨⟨_,uJob⟩,q⟩,s⟩,i⟩
 exact congrFun (Keys.chip_add uJob q s) i
private abbrev prod23 (C L:Type) [Fintype C] [Fintype L]:Fintype (C × L):=inferInstance
private lemma bundle23 {C L R:Type} [Semiring R] [Fintype C] [Fintype L]
   (A B:C→Matrix L L R) [i:Fintype (C × L)] :
   Pas.bundle (fun c=>A c*B c)=Pas.bundle A*Pas.bundle B:=by
 have h:i=prod23 C L:=Subsingleton.elim ..
 subst i
 exact Pas.bundle_mul A B
namespace Console
variable {L:Obj} {C:Obj} (A:Console E L)
def mat (u:Wave E):(field E).mat L L:=
 (by refine (im (ad (ad (ad (ad start (job E)) L) A) u) _).pick ?_;rintro ⟨⟨⟨⟨_,uJob⟩,L⟩,A⟩,u⟩;exact Keys.mat A u)
def cast (u:(Arr C (Wave E))) :
   (field E).mat ((ProdObj C L)) ((ProdObj C L)):=
 (by refine (im (ad (ad (ad (ad (ad start (job E)) L) C) A) u) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,uJob⟩,L⟩,C⟩,A⟩,u⟩;exact Pas.bundle (fun c=> Keys.mat A (u c)))
lemma mat_one:A.mat 1=1:=by
 refine (ask (ad (ad (ad start (job E)) L) A) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,L⟩,A⟩
 classical
 exact Keys.mat_one _
lemma cast_one:A.cast (1:(Arr C (Wave E)))=1:=by
 refine (ask (ad (ad (ad (ad start (job E)) L) C) A) _).use ?_;rintro ⟨⟨⟨⟨_,uJob⟩,L⟩,C⟩,A⟩
 classical
 letI : DecidableEq (C × L) := Classical.typeDecidableEq _
 change Pas.bundle (fun _:C=>Keys.mat A 1)=(1:Matrix (C × L) (C × L) uJob.K)
 simp_rw [Keys.mat_one]
 ext ⟨i,j⟩ ⟨i',j'⟩
 by_cases a:i=i' <;> by_cases b:j=j' <;> simp [Pas.bundle_apply,Matrix.one_apply,a,b]
variable [fin:HFinite L]
private lemma full_of_leftInv {k:NF} {I:Obj} [f:HFinite I]
   {A B:k.mat I I} (h:A*B=1):NF.Full B:=by
 revert h
 refine (liftC ((ask (ad (ad (ad (ad start k) I) A) B) (HFinite I)).keep f) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,k⟩,I⟩,A⟩,B⟩,f⟩ h;letI:=f
 classical
 let:=Fintype.ofFinite I
 intro x y he
 have hx:=congrArg A.mulVec he
 simpa only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec] using hx
set_option maxHeartbeats 1600000 in
lemma mat_mul (u v:Wave E):A.mat (u*v)=A.mat u*A.mat v:=by
 let w:Wave E:=by
   refine (im (ad (ad (ad start (job E)) u) v) _).pick ?_
   rintro ⟨⟨⟨_,J⟩,u⟩,v⟩;exact u*v
 have he:u*v=w:=by
   apply arr_ext;intro i;rw [NF.row_mul]
   refine (ask (ad (ad (ad (ad start (job E)) u) v) i) _).use ?_
   rintro ⟨⟨⟨⟨_,J⟩,u⟩,v⟩,i⟩;rfl
 rw [he]
 refine (liftC ((ask (ad (ad (ad (ad (ad start (job E)) L) A) u) v) (HFinite L)).keep fin) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,uJob⟩,L⟩,A⟩,u⟩,v⟩,fin⟩;letI:=fin
 let:=Fintype.ofFinite L
 exact Keys.mat_mul ..
lemma mat_full {u:Wave E} (h:Lit u):NF.Full (A.mat u):=by
 have e:u⁻¹*u=1:=by
   apply arr_ext;intro p
   rw [NF.row_mul,NF.row_inv,NF.row_one,wave_inv (h p)]
 apply full_of_leftInv (A:=A.mat u⁻¹)
 rw [← mat_mul,e,mat_one]
variable [few:HFinite C]
set_option maxHeartbeats 2500000 in
lemma cast_mul (u v:(Arr C (Wave E))) :
   A.cast (u*v)=A.cast u*A.cast v:=by
 let w:Arr C (Wave E):=by
   refine (im (ad (ad (ad (ad start (job E)) C) u) v) _).pick ?_
   rintro ⟨⟨⟨⟨_,J⟩,C⟩,u⟩,v⟩;exact u*v
 have he:u*v=w:=by
   apply arr_ext;intro i;rw [NF.rows_mul]
   apply arr_ext;intro j;rw [NF.row_mul]
   refine (ask (ad (ad (ad (ad (ad (ad start (job E)) C) u) v) i) j) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨_,J⟩,C⟩,u⟩,v⟩,i⟩,j⟩;rfl
 rw [he]
 refine (prodAsk ((liftC ((ask (ad (ad (ad (ad (ad (ad start (job E)) L) C) A) u) v) (HFinite L)).keep fin) (HFinite C)).keep few) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,uJob⟩,L⟩,C⟩,A⟩,u⟩,v⟩,fin⟩,few⟩;letI:=fin;letI:=few
 let:=Fintype.ofFinite L
 let:=Fintype.ofFinite C
 letI : Fintype (C × L) := Fintype.ofFinite _
 change Pas.bundle (fun c:C=>Keys.mat A (u c*v c))=
   Pas.bundle (fun c:C=>Keys.mat A (u c))*Pas.bundle (fun c:C=>Keys.mat A (v c))
 simp_rw [Keys.mat_mul]
 exact bundle23 (fun c:C=>Keys.mat A (u c)) (fun c:C=>Keys.mat A (v c))
lemma cast_comm (u v:(Arr C (Wave E))) :
   A.cast u*A.cast v=A.cast v*A.cast u:=by
 rw [← cast_mul,← cast_mul]
 congr 1
 apply arr_ext;intro i;rw [NF.rows_mul,NF.rows_mul]
 apply arr_ext;intro j;rw [NF.row_mul,NF.row_mul,wave_comm]
lemma cast_inv {u:(Arr C (Wave E))} (h:∀ c,Lit (u c)) :
   A.cast u⁻¹*A.cast u=1:=by
 have e:u⁻¹*u=1:=by
   apply arr_ext;intro c;rw [NF.rows_mul,NF.rows_inv,NF.rows_one]
   apply arr_ext;intro p;rw [NF.row_mul,NF.row_inv,NF.row_one,wave_inv (h c p)]
 rw [← cast_mul,e,cast_one]
lemma cast_full {u:(Arr C (Wave E))} (h:∀ c,Lit (u c)) :
   NF.Full (A.cast u):=
 full_of_leftInv (cast_inv A h)
end Console
end Igneous.Freeze
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.HWard
section
noncomputable section
namespace Igneous
open NSA Growth ScaleSeq
open EC Square
variable (E:Env)
def Ward (n:(fixed ℕ)) (t:(fixed ℝ)) (x:(field E).K):Prop:=
 (pred (ad (ad (ad (ad start (job E)) n) t) x) (by rintro ⟨⟨⟨⟨_,uJob⟩,n⟩,t⟩,x⟩;exact uJob.Ward n t x))
def purge (n:(fixed ℕ)):(fixed ℕ):=(by refine (im (ad start n) _).pick ?_;rintro ⟨_,n⟩;exact E.purge n)
def apron (n:(fixed ℕ)):(fixed ℝ):=(by refine (im (ad start n) _).pick ?_;rintro ⟨_,n⟩;exact E.apron n)
lemma purge_pos (n):0<(purge E n:(fixed ℝ)):=by
 refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩;exact Nat.cast_pos.mpr (E.purge_pos _)
lemma apron_eq (n):0≤apron E n∧apron E n=(n:(fixed ℝ))*std (E.apron 1):=by
 refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩;exact ⟨E.apron_nonneg _,E.apron_eq _⟩
lemma purge_log (n) :
   0≤hlog (purge E n)∧hlog (purge E n)≤apron E n:=by
 refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩
 exact ⟨E.purge_log_nonneg _,le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
variable {E} {n m:(fixed ℕ)} {t s:(fixed ℝ)} {x y:(field E).K}
lemma Ward.mono (h:Ward E n t x) (a:n≤m) (b:t≤s) :
   Ward E m s x:=by revert h a b;refine (ask (ad (ad (ad (ad (ad (ad start (job E)) n) m) t) s) x) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,uJob⟩,n⟩,m⟩,t⟩,s⟩,x⟩ h a b;exact h.mono a b
lemma Ward.ne (h:Ward E n t x):x≠0:=by revert h;refine (ask (ad (ad (ad (ad start (job E)) n) t) x) _).use ?_;rintro ⟨⟨⟨⟨_,uJob⟩,n⟩,t⟩,x⟩ h;exact h.ne
lemma Ward.mul (h:Ward E n t x) (g:Ward E m s y) :
   Ward E (n+m) (t+s) (x*y):=by revert h g;refine (ask (ad (ad (ad (ad (ad (ad (ad start (job E)) n) m) t) s) x) y) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,uJob⟩,n⟩,m⟩,t⟩,s⟩,x⟩,y⟩ h g;exact h.mul g
lemma Ward.whole (h:Ward E n t x) :
   NF.Whole ((field E).nn (purge E n)*x):=by revert h;refine (ask (ad (ad (ad (ad start (job E)) n) t) x) _).use ?_;rintro ⟨⟨⟨⟨_,uJob⟩,n⟩,t⟩,x⟩ h;exact h.whole
end Igneous
end
end
-- OAI.NumberTheory.RankCircuits.Freeze.Watch
section
noncomputable section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square
abbrev watchN:=QN 210
variable (E:Env)
def rank:(fixed ℝ):=std (E.r:ℝ)
lemma rank_size:1≤rank E∧Growth.Grow (2) (rank E) (1):=by
 constructor
 · refine (ask start _).use ?_;rintro _
   exact_mod_cast E.r_pos
 · unfold rank;exact grow_std _
def ticket (l:Level) (c:(fixed ℕ)) (j:(fixed ℤ)):(fixed ℝ):=
 rank E*((j:(fixed ℝ))^2*labelCost E l c)*(1+1/S)
lemma ticket_eq (l:Level) (c:(fixed ℕ)) (j:(fixed ℤ)) :
   ticket E l c j=rank E*((j:(fixed ℝ))^2*labelCost E l c)*(1+1/S):=rfl
lemma labelCost_nonneg (l:Level) (c:(fixed ℕ)):0≤labelCost E l c:=by
 unfold labelCost;exact div_nonneg (sq_nonneg _) (Q_pos _).le
example (l:Level):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (labelCost E l (levelC E l ver)) (1):=by
 rw [labelCost_ver]
 have b:=levelPrice_pos E l ver
 have v:=(levelPrice_bound E l ver).2
 rw [targetPrice_ver] at v
 have p:=Q_pos 2000
 have r:=epU 5119
 intro z
 obtain ⟨n,h⟩:=z
 have g:=((((bsmall (((selfB (2:(fixed ℝ))).power n))).times (selfB (Q 2000))).times
   ((bsmall (primeBase_size E).2).power 2))).drop r (Q_expU_gap 2000 5119).2
 have a:=colBig 5119
 rw [abs_one,abs_of_pos (by positivity:0<1/shearBase^2/levelPrice E l ver),
   abs_of_pos (by norm_num:(0:(fixed ℝ))<2),max_self] at h
 rw [←one_div,div_lt_iff₀ p] at v
 field_simp at h
 nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg (primeBase E)) p.le),
   mul_lt_mul_of_pos_left v (pow_pos r 2)]
variable {E}
def Watch (r:(fixed ℝ)) (u:Wave E):Prop:=
 0≤r ∧ ∀ p,Ward E watchN (pencilWidth*r) (u p)
lemma Watch.nonneg {u:Wave E} {r} (h:Watch r u):0≤r:=h.1
lemma Watch.mono {u:Wave E} {r s} (h:Watch r u) (e:r≤s) :
   Watch s u:=
 ⟨h.1.trans e,fun p=> (h.2 p).mono le_rfl (mul_le_mul_of_nonneg_left e (by exact (Q_pos _).le))⟩
lemma Watch.lit {u:Wave E} {r} (h:Watch r u):Lit u:=
 fun p=> (h.2 p).ne
lemma Keys.chip_ward (j:Job E) (q p:Board j) :
   j.Ward 0 0 (chip j q p):=by
 refine ⟨?_,chip_ne _ _ _,fun _ σ=> Spectral.abs_chi (tone j) (Place.fin ⟨_,σ⟩).abs p q⟩
 intro v
 simp [chip,Spectral.abs_chi]
lemma chip_ward (q p:Sensor E):Ward E 0 0 (chip q p):=by
 refine (ask (ad (ad (ad start (job E)) q) p) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,q⟩,p⟩;exact Keys.chip_ward ..
lemma chip_watch (q:Sensor E):Watch 0 (chip q):=
 ⟨le_rfl,fun p=> (chip_ward q p).mono (by refine (ask (ad start watchN) _).use ?_;rintro ⟨_,watchN⟩;exact Nat.zero_le _) (by simp)⟩
lemma Watch.chipped {u:Wave E} {r} (h:Watch r u) (q:Sensor E) :
   Watch r (chip q*u):=by
 refine ⟨h.1,fun p=> ?_⟩
 have m:=(chip_ward q p).mul (h.2 p)
 rw [NF.row_mul];simpa using m
lemma Keys.mark_ward (j:Job E) (c:ℕ) (y:Dot E → Z)
   (hy:∀ i,pr (y i)∈E.level j.d) (t:ℝ)
   (b:∀ i,E.height (pr (resolution E j c (y i)))≤t) (p:Board j) :
   j.Ward (E.r*j.k^4) (E.r*t) (mark j c y p):=by
 have h (i:Dot E):=
   ((j.gate_stamp c (stringed_main j y hy i) (pad j p i)).mono (b i)).ward
 simpa [Dot,mark] using Job.ward_prod Finset.univ (fun i _=> h i)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
lemma mark_watch (c:(fixed ℕ)) (y:Strings E) (hy:Stringed y)
   (r:(fixed ℝ)) (hr:0≤r)
   (b:∀ i,hvHeight E (resolve E c (y i))/pencilWidth≤r) :
   Watch (rank E*r) (mark c y):=by
 refine ⟨by exact mul_nonneg (zero_le_one.trans (rank_size E).1) hr,fun p=> ?_⟩
 have n:rank E*(depthN E:(fixed ℝ))^4≤watchN:=by
   rw [depthN_cast]
   exact ((bsmall (rank_size E).2).times (((selfB J).power 8).power 4)).drop
     (Q_pos 210) (Q_gap (by decide)) |>.le
 have h (i):hvHeight E (resolve E c (y i))≤pencilWidth*r:=by
   rw [mul_comm,← div_le_iff₀ (by exact Q_pos 1000000000)]
   exact b i
 rw [mul_left_comm]
 revert hy h n;refine (ask (ad (ad (ad (ad (ad (ad (ad start (job E)) c) y) r) pencilWidth) watchN) p) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,uJob⟩,c⟩,y⟩,r⟩,pw⟩,watchN⟩,p⟩ hy n h
 change (E.r:ℝ)*(uJob.k:ℝ)^4 ≤ (watchN:ℝ) at n
 exact (Keys.mark_ward uJob c y hy (pw*r) h p).mono (by exact_mod_cast n) le_rfl
lemma Stringed.zsmul {y:Strings E} (h:Stringed y) (j:(fixed ℤ)) :
   Stringed (j•y):=by
 intro i
 rw [labels_smul23]
 exact IsLabel.zsmul E j (h i)
set_option maxHeartbeats 850000 in
lemma watch_mark_ticket (l:Level) {c:(fixed ℕ)} (hc:c∣masterN E) (j:(fixed ℤ)) :
   Watch (ticket E l c j) (mark c (j•labels E l)):=by
 rw [ticket_eq,mul_assoc]
 have pos : 0≤S := (expJ_large 3).1.le
 have b:0≤(j:(fixed ℝ))^2*labelCost E l c*(1+1/S):=
   mul_nonneg (mul_nonneg (sq_nonneg _) (labelCost_nonneg E l c))
     (add_nonneg zero_le_one (div_nonneg zero_le_one pos))
 refine mark_watch c (j•labels E l) (Stringed.zsmul (labels_stringed l) j) _ b ?_
 intro i
 rw [labels_smul23]
 exact (sub_le_iff_le_add.mp (abs_le.mp (labels_height_single E l hc i j)).2).trans_eq (by ring)
lemma watch_tilt_ticket (l:Level) {c:(fixed ℕ)} (hc:c∣masterN E)
   (σ:(field E).Gal) (j:(fixed ℤ)) :
   Watch (ticket E l c j) (tilt c (labels E l) σ j):=
 (watch_mark_ticket l hc j).chipped _
end Igneous.Freeze
end
end

-- OAI.NumberTheory.RankCircuits.Grid.Clears
section
noncomputable section
namespace Square.NF
open NSA
variable {k:NF} {I J:Obj}
def Clears (A:k.mat I J) (b:k.K) (r:(fixed ℝ)):Prop:=
 (pred (ad (ad (ad (ad (ad (ad start k) I) J) A) b) r) (by rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,b⟩,r⟩;exact Clear A b r))
variable {A:k.mat I J} {b:k.K} {r:(fixed ℝ)}
lemma Clears.ne (h:Clears A b r):b≠0:=by
 revert h;refine (ask (ad (ad (ad (ad (ad (ad start k) I) J) A) b) r) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,b⟩,r⟩ h
 exact h.ne
lemma Clears.whole (h:Clears A b r):Whole b:=by
 revert h;refine (ask (ad (ad (ad (ad (ad (ad start k) I) J) A) b) r) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,b⟩,r⟩ h
 exact h.whole
lemma Clears.integral (h:Clears A b r):OK (b•A):=by
 revert h;refine (ask (ad (ad (ad (ad (ad (ad start k) I) J) A) b) r) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,b⟩,r⟩ h
 exact h.integral
lemma Clears.home (h:Clears A b r):home b≤r:=by
 revert h;refine (ask (ad (ad (ad (ad (ad (ad start k) I) J) A) b) r) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,b⟩,r⟩ h
 exact h.house
lemma Clears.ht (h:Clears A b r):ht (b•A)≤r:=by
 revert h;refine (ask (ad (ad (ad (ad (ad (ad start k) I) J) A) b) r) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,b⟩,r⟩ h
 exact h.row
lemma Clears.nonneg (h:Clears A b r):0≤r:=by
 revert h;refine (ask (ad (ad (ad (ad (ad (ad start k) I) J) A) b) r) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,b⟩,r⟩ h
 exact h.nonneg
lemma Clears.price (h:Clears A b r):price A≤r:=by
 revert h;refine (ask (ad (ad (ad (ad (ad (ad start k) I) J) A) b) r) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,b⟩,r⟩ h
 exact h.rowPrice_le
lemma Clears.mono (h:Clears A b r) {s:(fixed ℝ)} (e:r≤s):Clears A b s:=by
 revert h e;refine (ask (ad (ad (ad (ad (ad (ad (ad start k) I) J) A) b) r) s) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,b⟩,r⟩,s⟩ h e;exact h.mono e
lemma total_le_of_clears {P:Obj} [w:Nonempty P] {F:(Arr P (k.mat I J))}
   (h:∀ i,Clears (F i) b r):total F≤r:=by
 have w0:=w;revert h;revert w0;refine (ask (ad (ad (ad (ad (ad (ad (ad start k) I) J) P) F) b) r) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,P⟩,F⟩,b⟩,r⟩ w h;letI:=w;exact commonPrice_le h
end Square.NF
end
end
-- OAI.NumberTheory.RankCircuits.Grid.Matrix
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v w z
variable {Γ:Type u} {C:Context Γ} {I:Obj.{v}} {a:Γ → Type v}
lemma here1D {x:I} {h:Val C I a} {J:Obj.{w}} {y:J}
   {b:Sigma a → Type w} {g:Val (extend C x h) J b} {d:Sigma b → Type v} {u:∀ t,d t}
   (e:(fun t:Sigma b=>a t.1.1)=d) (p:HEq (fun t:Sigma b=>t.1.2) u):
   Val (extend (extend C x h) y g) x u:=by
 subst d
 obtain rfl:=eq_of_heq p
 exact here1
abbrev askM (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here1D | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply here1 | apply here1D | apply backV | rfl)
       | apply constV | apply emptyV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
end NSA.Pin21
end
section
noncomputable section
namespace NSA
open Matrix
universe u v w
def HMatrix (I:Obj.{u}) (J:Obj.{v}) (R:Type w):Obj:=
 (obj (ad (ad start I) J) (by rintro ⟨⟨_,I⟩,J⟩;exact Matrix I J R))
namespace HMatrix
variable {I J K:Obj} {R:Type*}
def entry (x:HMatrix I J R) (i:I) (j:J):Hy R:=(by refine (im (ad (ad (ad (ad (ad start I) J) x) i) j) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,x⟩,i⟩,j⟩;exact x i j)
instance:CoeFun (HMatrix I J R) (fun _=> I → J → Hy R):=⟨entry⟩
lemma ext {x y:HMatrix I J R} (h:∀ i j,x i j=y i j):x=y:=by
 revert h;refine (askM (ad (ad (ad (ad start I) J) x) y) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,J⟩,x⟩,y⟩ h
 exact Matrix.ext h
instance [Zero R]:Zero (HMatrix I J R):=⟨(by refine (im (ad (ad start I) J) _).pick ?_;rintro ⟨⟨_,I⟩,J⟩;exact 0)⟩
instance [Add R]:Add (HMatrix I J R):=⟨fun a b=> (by refine (im (ad (ad (ad (ad start I) J) a) b) _).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,J⟩,a⟩,b⟩;exact a+b)⟩
instance [Neg R]:Neg (HMatrix I J R):=⟨fun a=> (by refine (im (ad (ad (ad start I) J) a) _).pick ?_;rintro ⟨⟨⟨_,I⟩,J⟩,a⟩;exact -a)⟩
instance [Sub R]:Sub (HMatrix I J R):=⟨fun a b=> (by refine (im (ad (ad (ad (ad start I) J) a) b) _).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,J⟩,a⟩,b⟩;exact a-b)⟩
end HMatrix
end NSA
end
end
noncomputable section
namespace NSA
open Matrix
namespace HMatrix
variable {I J K:Obj} {R:Type*}
set_option maxHeartbeats 1800000 in
instance [AddCommMonoid R]:AddCommMonoid (HMatrix I J R):=by
 refine { add_assoc:=?r0,add_comm:=?r1,add_zero:=?r2,zero_add:=?r3,nsmul:=fun k a=> (by refine (im (ad (ad (ad start I) J) a) _).pick ?_;rintro ⟨⟨⟨_,I⟩,J⟩,a⟩;exact k•a),nsmul_zero:=?r4,nsmul_succ:=?r5 }
 case r0 =>
   intro x y z
   refine (askM (ad (ad (ad (ad (ad start I) J) x) y) z) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,x⟩,y⟩,z⟩
   exact add_assoc x y z
 case r1 =>
   intro x y
   refine (askM (ad (ad (ad (ad start I) J) x) y) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,J⟩,x⟩,y⟩
   exact add_comm x y
 case r2 =>
   intro x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact add_zero x
 case r3 =>
   intro x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact zero_add x
 case r4 =>
   intro x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact zero_nsmul x
 case r5 =>
   intro k x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact AddMonoid.nsmul_succ k x
set_option maxHeartbeats 1800000 in
instance [AddCommGroup R]:AddCommGroup (HMatrix I J R) where
 neg_add_cancel:=by
   intro x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact neg_add_cancel x
 sub:=(· - ·)
 sub_eq_add_neg:=by
   intro x y
   refine (askM (ad (ad (ad (ad start I) J) x) y) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,J⟩,x⟩,y⟩
   exact sub_eq_add_neg x y
 zsmul k a:=(by refine (im (ad (ad (ad start I) J) a) _).pick ?_;rintro ⟨⟨⟨_,I⟩,J⟩,a⟩;exact k•a)
 zsmul_zero':=by
   intro x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact zero_zsmul x
 zsmul_succ':=by
   intro k x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact SubNegMonoid.zsmul_succ' k x
 zsmul_neg':=by
   intro k x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact SubNegMonoid.zsmul_neg' k x
end HMatrix
end NSA
end
noncomputable section
namespace NSA
open Matrix
namespace HMatrix
variable {I J K:Obj} {R:Type*}
open ShelfModel Transfer Transfer.Prog
universe u v w t
variable {Γ:Type t} {C:Context Γ}
variable {S:Obj.{u}} {T:Obj.{v}} {s:Γ → Type u} {r:Γ → Type v}
abbrev matImage (R:Type w) (hs:Val C S s) (hr:Val C T r):Image C (HMatrix S T R):=by
 constructor
 apply typeV
 apply pushV
 · apply pushV
   · exact emptyV
   · exact hs
 · exact hr
abbrev finImage (hs:Val C S s):Image C (FintObj S):=
 ⟨fun p=> Fintype (s p),⟨fun g=> rep_FintObj (hs.get g)⟩⟩
abbrev decImage (hs:Val C S s):Image C (DecEqObj S):=
 ⟨fun p=> DecidableEq (s p),⟨fun g=> rep_DecEqObj (hs.get g)⟩⟩
abbrev vecImage (R:Type w) (hs:Val C S s):Image C (Arr S (fixed R)):=
 ⟨fun p=> s p → R,⟨fun g=> rep_arr (hs.get g) (rep_std _ R)⟩⟩
end HMatrix
end NSA
end
noncomputable section
namespace NSA
open Matrix
namespace HMatrix
variable {I J K:Obj} {R:Type*}
variable {A:Type*}
instance [SMul A R]:SMul (Hy A) (HMatrix I J R):=⟨fun a b=> (by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) a ⟨_,constV⟩) b (matImage R here2 here1)) _ (matImage R (prev here2) here2)).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,J⟩,a⟩,b⟩;exact a•b)⟩
set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 120000 in
def mul [Semiring R] [HIdx J]
   (x:HMatrix I J R) (y:HMatrix J K R):HMatrix I K R:=
 (by refine (im (ad (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) K ⟨_,constV⟩) (idxFin (I:=J)) (finImage here1)) (idxDec (I:=J)) (decImage here2)) x (matImage R (prev (prev here2)) (prev here2))) y (matImage R (prev (prev here2)) (prev here2))) _ (matImage R (prev (prev (prev (prev here2)))) (prev (prev here2)))).pick ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,K⟩,fiJ⟩,deJ⟩,x⟩,y⟩;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;change Matrix I J R at x;change Matrix J K R at y;change Matrix I K R;exact x*y)
instance [Semiring R] [HIdx J]:HMul (HMatrix I J R) (HMatrix J K R) (HMatrix I K R):=
 ⟨mul⟩
section
variable [HIdx I]
instance [Zero R] [One R]:One (HMatrix I I R):=⟨(by refine (im (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (finImage here)) (idxDec (I:=I)) (decImage here1)) _ (matImage R here2 here2)).pick ?_;rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact 1)⟩
instance [Semiring R]:Mul (HMatrix I I R):=⟨mul⟩
instance [CommRing R]:Inv (HMatrix I I R):=⟨fun x=> (by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (finImage here)) (idxDec (I:=I)) (decImage here1)) x (matImage R here2 here2)) _ (matImage R (prev here2) (prev here2))).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact x⁻¹)⟩
end
end HMatrix
open HMatrix
variable {I J K:Obj} {R:Type*}
def hdot [HIdx I] [Semiring R] (x y:(Arr I (fixed R))):Hy R:=
 (by refine (im (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (finImage here)) (idxDec (I:=I)) (decImage here1)) x (vecImage R here2)) y (vecImage R (prev here2))) _ ⟨_,constV⟩).pick ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;change I → R at x y;change R;exact x ⬝ᵥ y)
def hcol (x:HMatrix I J R) (j:J):(Arr I (fixed R)):=
 (by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) x (matImage R here1 here)) j ⟨_,here1⟩) _ (vecImage R (prev here2))).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,J⟩,x⟩,j⟩;exact fun i=> x i j)
def hrow (x:HMatrix I J R) (i:I):(Arr J (fixed R)):=(by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) x (matImage R here1 here)) i ⟨_,here2⟩) _ (vecImage R here2)).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,J⟩,x⟩,i⟩;exact x i)
def htrans (x:HMatrix I J R):HMatrix J I R:=(by refine (im (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) x (matImage R here1 here)) _ (matImage R here1 here2)).pick ?_;rintro ⟨⟨⟨_,I⟩,J⟩,x⟩;exact xᵀ)
def hmvec [HIdx J] [Semiring R] (x:HMatrix I J R)
   (u:(Arr J (fixed R))):(Arr I (fixed R)):=
 (by refine (im (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) (idxFin (I:=J)) (finImage here)) (idxDec (I:=J)) (decImage here1)) x (matImage R (prev here2) here2)) u (vecImage R (prev here2))) _ (vecImage R (prev (prev (prev here2))))).pick ?_;rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiJ⟩,deJ⟩,x⟩,u⟩;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;exact x *ᵥ u)
def hsingle [HIdx I] [Zero R] (i:I) (c:Hy R):(Arr I (fixed R)):=
 (by refine (im (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (finImage here)) (idxDec (I:=I)) (decImage here1)) i ⟨_,here2⟩) c ⟨_,constV⟩) _ (vecImage R (prev (prev here2)))).pick ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,i⟩,c⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Pi.single i c)
def hdet [HIdx I] [CommRing R] (x:HMatrix I I R):Hy R:=
 (by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (finImage here)) (idxDec (I:=I)) (decImage here1)) x (matImage R here2 here2)) _ ⟨_,constV⟩).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact x.det)
end NSA
end
noncomputable section
namespace NSA
open Matrix
namespace HMatrix
variable {I J K:Obj} {R:Type*}
variable {A:Type*}
set_option maxHeartbeats 1800000 in
instance [Semiring A] [AddCommMonoid R] [Module A R] :
   Module (Hy A) (HMatrix I J R):=by
 refine { one_smul:=?r6,mul_smul:=?r7,smul_zero:=?r8,smul_add:=?r9,zero_smul:=?r10,add_smul:=?r11 }
 case r6 =>
   intro x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact one_smul A x
 case r7 =>
   intro a b x
   refine (askM (ad (ad (ad (ad (ad start I) J) a) b) x) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,a⟩,b⟩,x⟩
   exact mul_smul a b x
 case r8 =>
   intro a
   refine (askM (ad (ad (ad start I) J) a) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,a⟩
   change A at a
   change a•(0:Matrix I J R)=0
   exact smul_zero a
 case r9 =>
   intro a x y
   refine (askM (ad (ad (ad (ad (ad start I) J) a) x) y) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,a⟩,x⟩,y⟩
   exact smul_add a x y
 case r10 =>
   intro x
   refine (askM (ad (ad (ad start I) J) x) _).use ?_
   rintro ⟨⟨⟨_,I⟩,J⟩,x⟩
   exact zero_smul A x
 case r11 =>
   intro a b x
   refine (askM (ad (ad (ad (ad (ad start I) J) a) b) x) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,a⟩,b⟩,x⟩
   exact add_smul a b x
end HMatrix
end NSA
end
section
noncomputable section
namespace NSA
open Matrix HMatrix
variable {I J K:Obj} {R:Type*}
namespace HMatrix
set_option maxHeartbeats 950000 in
@[simp] lemma add_apply [Add R] (x y:HMatrix I J R) (i j) :
   (x+y) i j=x i j+y i j:=by
 refine (askM (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) x (matImage R here1 here)) y (matImage R here2 here1)) i ⟨_,(prev here2)⟩) j ⟨_,(prev here2)⟩) _ (by
   constructor
   apply eqV
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));exact (prev here2);exact here2;rfl;rfl;exact here1;exact here;rfl;rfl
   · apply mapV₂;apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));exact (prev here2);exact here1;exact here;rfl;rfl;apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));exact here2;exact here1;exact here;rfl;rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,x⟩,y⟩,i⟩,j⟩;rfl
set_option maxHeartbeats 950000 in
@[simp] lemma zero_apply [Zero R] (i:I) (j:J):(0:HMatrix I J R) i j=0:=by

 refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) i ⟨_,here1⟩) j ⟨_,here1⟩) _ (by
   constructor
   apply eqV
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev here2);exact here2;apply dataD;(repeat apply pushV);apply emptyV;exact (prev here2);exact here2;rfl;rfl;exact here1;exact here;rfl;rfl
   · apply constV)).use ?_
 rintro ⟨⟨⟨⟨_,I⟩,J⟩,i⟩,j⟩;rfl
set_option maxHeartbeats 950000 in
@[simp] lemma neg_apply [Neg R] (x:HMatrix I J R) (i j) :
   (-x) i j = -x i j:=by
 refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) x (matImage R here1 here)) i ⟨_,here2⟩) j ⟨_,here2⟩) _ (by
   constructor
   apply eqV
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));exact (prev here2);apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));exact (prev here2);exact here2;rfl;rfl;exact here1;exact here;rfl;rfl
   · apply mapV;apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));exact (prev here2);exact here2;exact here1;exact here;rfl;rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,x⟩,i⟩,j⟩;rfl
set_option maxHeartbeats 950000 in
@[simp] lemma sub_apply [Sub R] (x y:HMatrix I J R) (i j) :
   (x-y) i j=x i j - y i j:=by
 refine (askM (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) x (matImage R here1 here)) y (matImage R here2 here1)) i ⟨_,(prev here2)⟩) j ⟨_,(prev here2)⟩) _ (by
   constructor
   apply eqV
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));exact (prev here2);exact here2;rfl;rfl;exact here1;exact here;rfl;rfl
   · apply mapV₂;apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));exact (prev here2);exact here1;exact here;rfl;rfl;apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));exact here2;exact here1;exact here;rfl;rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,x⟩,y⟩,i⟩,j⟩;rfl
set_option maxHeartbeats 950000 in
lemma smul_apply [Semiring R] (a:Hy R) (x:HMatrix I J R) (i j) :
   (a•x) i j=a*x i j:=by
 refine (askM (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) a ⟨_,constV⟩) x (matImage R here2 here1)) i ⟨_,(prev here2)⟩) j ⟨_,(prev here2)⟩) _ (by
   constructor
   apply eqV
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));exact (prev here2);exact here2;rfl;rfl;exact here1;exact here;rfl;rfl
   · apply mapV₂;exact (prev here2);apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev here2)));exact (prev (prev here2));exact here2;exact here1;exact here;rfl;rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,a⟩,x⟩,i⟩,j⟩;rfl
end HMatrix
set_option maxHeartbeats 950000 in
@[simp] lemma htrans_apply (x:HMatrix I J R) (i j) :
   htrans x j i=x i j:=by
 refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) x (matImage R here1 here)) i ⟨_,here2⟩) j ⟨_,here2⟩) _ (by
   constructor
   apply eqV
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev here2);exact (prev (prev here2));apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));exact (prev here2);exact here2;rfl;rfl;exact here;exact here1;rfl;rfl
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));exact (prev here2);exact here2;exact here1;exact here;rfl;rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,x⟩,i⟩,j⟩;rfl
set_option maxHeartbeats 950000 in
@[simp] lemma hrow_apply (x:HMatrix I J R) (i j) :
   hrow x i j=x i j:=by
 refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) x (matImage R here1 here)) i ⟨_,here2⟩) j ⟨_,here2⟩) _ (by
   constructor
   apply eqV
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev here2);apply constV;apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));exact (prev here2);exact here2;exact here1;rfl;rfl;exact here;rfl;rfl
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));exact (prev here2);exact here2;exact here1;exact here;rfl;rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,x⟩,i⟩,j⟩;rfl
set_option maxHeartbeats 950000 in
@[simp] lemma hcol_apply (x:HMatrix I J R) (i j) :
   hcol x j i=x i j:=by
 refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) x (matImage R here1 here)) i ⟨_,here2⟩) j ⟨_,here2⟩) _ (by
   constructor
   apply eqV
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));apply constV;apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));exact (prev here2);exact here2;exact here;rfl;rfl;exact here1;rfl;rfl
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev here2));exact (prev here2);exact here2;exact here1;exact here;rfl;rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,x⟩,i⟩,j⟩;rfl
set_option maxHeartbeats 950000 in
lemma hmvec_mul [HIdx J] [HIdx K] [Semiring R]
   (x:HMatrix I J R) (y:HMatrix J K R) (u:(Arr K (fixed R))) :
   hmvec (x*y) u=hmvec x (hmvec y u):=by

 refine (askM (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) K ⟨_,constV⟩) (idxFin (I:=J)) (finImage here1)) (idxDec (I:=J)) (decImage here2)) (idxFin (I:=K)) (finImage here2)) (idxDec (I:=K)) (decImage (prev here2))) x (matImage R (prev (prev (prev (prev here2)))) (prev (prev (prev here2))))) y (matImage R (prev (prev (prev (prev here2)))) (prev (prev (prev here2))))) u (vecImage R (prev (prev (prev (prev here2)))))) _ (by
   constructor
   apply eqV
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev (prev (prev (prev (prev here2)))))));exact (prev (prev (prev (prev (prev here2)))));exact (prev (prev here2));exact (prev here2);apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev (prev (prev (prev (prev here2)))))));exact (prev (prev (prev (prev (prev (prev here2))))));exact (prev (prev (prev (prev (prev here2)))));exact (prev (prev (prev (prev here2))));exact (prev (prev (prev here2)));exact here2;exact here1;rfl;rfl;exact here;rfl;rfl
   · apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev (prev (prev (prev (prev here2)))))));exact (prev (prev (prev (prev (prev (prev here2))))));exact (prev (prev (prev (prev here2))));exact (prev (prev (prev here2)));exact here2;apply dataD;(repeat apply pushV);apply emptyV;exact (prev (prev (prev (prev (prev (prev here2))))));exact (prev (prev (prev (prev (prev here2)))));exact (prev (prev here2));exact (prev here2);exact here1;exact here;rfl;rfl;rfl;rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,K⟩,fiJ⟩,deJ⟩,fiK⟩,deK⟩,x⟩,y⟩,u⟩;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;letI:Fintype K:=fiK;letI:DecidableEq K:=deK
 change Matrix I J R at x
 change Matrix J K R at y
 change K → R at u
 change (x*y) *ᵥ u=x *ᵥ (y *ᵥ u)
 rw [mulVec_mulVec]
end NSA
end
end
noncomputable section
namespace NSA
open Matrix
namespace HMatrix
variable {I J K:Obj} {R:Type*}
variable [HIdx I]
set_option maxHeartbeats 3200000 in
instance [Semiring R]:Semiring (HMatrix I I R):=by
 refine { mul_assoc:=?r12,one_mul:=?r13,mul_one:=?r14,left_distrib:=?r15,right_distrib:=?r16,zero_mul:=?r17,mul_zero:=?r18,natCast:=fun n=> (by refine (im (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) _).pick ?_;rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact ↑n),natCast_zero:=?r19,natCast_succ:=?r20,npow:=fun k a=> (by refine (im (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) a) _).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,a⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact a^k),npow_zero:=?r21,npow_succ:=?r22 }
 case r12 =>
   intro x y z
   refine (askM (ad (ad (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) x) y) z) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩,z⟩
   letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact mul_assoc x y z
 case r13 =>
   intro x
   refine (askM (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) x) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩
   letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact one_mul x
 case r14 =>
   intro x
   refine (askM (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) x) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩
   letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact mul_one x
 case r15 =>
   intro x y z
   refine (askM (ad (ad (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) x) y) z) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩,z⟩
   letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact left_distrib x y z
 case r16 =>
   intro x y z
   refine (askM (ad (ad (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) x) y) z) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩,z⟩
   letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact right_distrib x y z
 case r17 =>
   intro x
   refine (askM (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) x) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩
   letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact zero_mul x
 case r18 =>
   intro x
   refine (askM (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) x) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩
   letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact mul_zero x
 case r19 =>
   refine (askM (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) _).use ?_;rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Nat.cast_zero
 case r20 =>
   intro k
   refine (askM (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) _).use ?_;rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Nat.cast_succ k
 case r21 =>
   intro x
   refine (askM (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) x) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩
   letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact pow_zero x
 case r22 =>
   intro k x
   refine (askM (ad (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) x) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩
   letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact pow_succ x k
set_option maxHeartbeats 1200000 in
instance [Ring R]:Ring (HMatrix I I R) where
 intCast k:=(by refine (im (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) _).pick ?_;rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact ↑k)
 intCast_ofNat k:=by refine (askM (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) _).use ?_;rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Int.cast_natCast k
 intCast_negSucc k:=by refine (askM (ad (ad (ad start I) (idxFin (I:=I))) (idxDec (I:=I))) _).use ?_;rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact AddGroupWithOne.intCast_negSucc k
end HMatrix
end NSA
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Axis.Port
section
namespace Pas
structure Port (S A:Type*) where
 get:S → A
 put:S → A → S
 get_put:∀ s a,get (put s a)=a
 put_get:∀ s,put s (get s)=s
 put_put:∀ s a b,put (put s a) b=put s b
namespace Port
@[simp] lemma simp_get_put {S A:Type*} (p:Port S A) (s a):p.get (p.put s a)=a:=p.get_put s a
@[simp] lemma simp_put_get {S A:Type*} (p:Port S A) (s):p.put s (p.get s)=s:=p.put_get s
@[simp] lemma simp_put_put {S A:Type*} (p:Port S A) (s a b):p.put (p.put s a) b=p.put s b:=p.put_put s a b
variable {S A B C D:Type*} (x:Port S A)
def Free (f:S → B):Prop:=∀ s a,f (x.put s a)=f s
structure Orth (y:Port S B):Prop where
 free:x.Free y.get
 other:y.Free x.get
 put:∀ s a b,y.put (x.put s a) b=x.put (y.put s b) a
def Fiber (s t:S):Prop:=x.put s (x.get t)=t
lemma fiber_refl (s:S):x.Fiber s s:=x.put_get s
lemma fiber_put (s:S) (a:A):x.Fiber s (x.put s a):=by simp [Fiber]
lemma put_injective (s:S):Function.Injective (x.put s):=
 Function.LeftInverse.injective (x.get_put s)
lemma surject [Nonempty S]:Function.Surjective x.get:=
 fun a=> ⟨_,x.get_put (Classical.ofNonempty) a⟩
variable {x} {y:Port S B} {s t u:S}
lemma Orth.symm (h:x.Orth y):y.Orth x:=
 ⟨h.other,h.free,fun _ _ _=> (h.put ..).symm⟩
lemma Fiber.put (h:x.Fiber s t) (a:A):x.put s a=x.put t a:=by
 nth_rw 1 [← h]
 simp
lemma Fiber.symm (h:x.Fiber s t):x.Fiber t s:=
 (h.put _).symm.trans (x.put_get _)
lemma Fiber.trans (h:x.Fiber s t) (g:x.Fiber t u):x.Fiber s u:=
 (h.put _).trans g
lemma Fiber.eq (h:x.Fiber s t) (he:x.get s=x.get t):s=t:=by
 simpa [Fiber,← he] using h
lemma Free.fiber {f:S → B} (hf:x.Free f) (h:x.Fiber s t):f t=f s:=by
 rw [← h];exact hf _ _
lemma free_const (b:B):x.Free (fun _=> b):=fun _ _=> rfl
lemma Free.map {f:S → B} (hf:x.Free f) (k:B → C) :
   x.Free (fun s=> k (f s)):=
 fun _ _=> congrArg k (hf ..)
lemma Free.map₂ {f:S → B} {g:S → C} (hf:x.Free f) (hg:x.Free g)
   (k:B → C → D):x.Free (fun s=> k (f s) (g s)):=by
 intro s a;dsimp only;rw [hf,hg]
lemma ext {x x':Port S A} (h:∀ s,x.get s=x'.get s)
   (k:∀ s a,x.put s a=x'.put s a):x=x':=by
 have hg:=funext h
 have hp:=funext (fun s=> funext (k s))
 cases x;cases x';cases hg;cases hp;rfl
variable (x y)
def split (a₀:A):S ≃ A × {s:S // x.get s=a₀} where
 toFun s:=(x.get s,⟨x.put s a₀,x.get_put ..⟩)
 invFun p:=x.put p.2.val p.1
 left_inv s:=by simp
 right_inv:=by rintro ⟨a,s,rfl⟩;simp
def full (e:S ≃ A):Port S A where
 get:=e
 put _:=e.symm
 get_put _:=e.right_inv
 put_get:=e.left_inv
 put_put _ _ _:=rfl
def trivial:Port S Unit where
 get _:=()
 put s _:=s
 get_put _ _:=rfl
 put_get _:=rfl
 put_put _ _ _:=rfl
lemma orth_trivial:x.Orth trivial:=
 ⟨fun _ _=> rfl,fun _ _=> rfl,fun _ _ _=> rfl⟩
def fst:Port (A×B) A where
 get:=Prod.fst
 put s a:=(a,s.2)
 get_put _ _:=rfl
 put_get _:=rfl
 put_put _ _ _:=rfl
def snd:Port (A×B) B where
 get:=Prod.snd
 put s b:=(s.1,b)
 get_put _ _:=rfl
 put_get _:=rfl
 put_put _ _ _:=rfl
lemma fst_orth_snd:(fst:Port (A×B) A).Orth snd:=
 ⟨fun _ _=> rfl,fun _ _=> rfl,fun _ _ _=> rfl⟩
def sub (z:Port A C):Port S C where
 get s:=z.get (x.get s)
 put s c:=x.put s (z.put (x.get s) c)
 get_put _ _:=by simp
 put_get _:=by simp
 put_put _ _ _:=by simp
lemma sub_get (z:Port A C) (s:S):(x.sub z).get s=z.get (x.get s):=rfl
lemma sub_put (z:Port A C) (s:S) (c:C) :
   (x.sub z).put s c=x.put s (z.put (x.get s) c):=rfl
lemma sub_fiber (z:Port A C) :
   (x.sub z).Fiber s t↔x.Fiber s t∧z.Fiber (x.get s) (x.get t):=by
 simp only [Fiber,sub_get,sub_put]
 constructor
 · intro h
   have hz:=congrArg x.get h
   rw [get_put] at hz
   rw [hz] at h
   exact ⟨h,hz⟩
 · rintro ⟨h,k⟩;rw [k,h]
lemma sub_assoc (z:Port A C) (w:Port C D):(x.sub z).sub w=x.sub (z.sub w):=rfl
variable {x y}
lemma Free.sub {f:S → B} (hf:x.Free f) (z:Port A C) :
   (x.sub z).Free f:=
 fun _ _=> hf ..
lemma Orth.sub_left (h:x.Orth y) (z:Port A C):(x.sub z).Orth y where
 free:=h.free.sub z
 other:=h.other.map z.get
 put _ _ _:=by rw [sub_put,sub_put,h.other,h.put]
lemma Orth.sub_right (h:x.Orth y) (z:Port B C):x.Orth (y.sub z):=
 (h.symm.sub_left z).symm
lemma Free.inside {z:Port A C} {f:A → D} (hf:z.Free f) (x:Port S A) :
   (x.sub z).Free (fun s=> f (x.get s)):=by
 intro s a;dsimp only;rw [sub_put,get_put];exact hf ..
lemma Orth.inside {z:Port A C} {w:Port A D} (h:z.Orth w) (x:Port S A) :
   (x.sub z).Orth (x.sub w) where
 free:=h.free.inside x
 other:=h.other.inside x
 put _ _ _:=by simp only [sub_put,get_put,put_put,h.put]
variable (x y)
def pair (h:x.Orth y):Port S (A×B) where
 get s:=(x.get s,y.get s)
 put s a:=x.put (y.put s a.2) a.1
 get_put _ _:=by rw [get_put,h.free,get_put]
 put_get _:=by simp
 put_put _ _ _:=by rw [h.put,put_put,put_put]
lemma pair_get (h:x.Orth y) (s:S) :
   (x.pair y h).get s=(x.get s,y.get s):=rfl
lemma pair_put (h:x.Orth y) (s:S) (a:A×B) :
   (x.pair y h).put s a=x.put (y.put s a.2) a.1:=rfl
lemma pair_sub_fst (h:x.Orth y):(x.pair y h).sub fst=x:=by
 refine ext (fun _=> rfl) (fun _ _=> ?_)
 simp [sub_put,pair_put,pair_get,fst]
lemma pair_sub_snd (h:x.Orth y):(x.pair y h).sub snd=y:=by
 refine ext (fun _=> rfl) (fun _ _=> ?_)
 simp [sub_put,pair_put,pair_get,snd,← h.put]
variable {x y}
lemma Free.pair {f:S → C} (hx:x.Free f) (hy:y.Free f) (h:x.Orth y) :
   (x.pair y h).Free f:=by
 intro s a;rw [pair_put,hx,hy]
lemma Orth.pair {z:Port S C} (hx:z.Orth x) (hy:z.Orth y) (h:x.Orth y) :
   z.Orth (x.pair y h) where
 free:=hx.free.map₂ hy.free Prod.mk
 other:=hx.other.pair hy.other h
 put _ _ _:=by rw [pair_put,pair_put,hy.put,hx.put]
def coord {ι:Type*} [DecidableEq ι] (T:ι → Type*) (i:ι) :
   Port ((k:ι) → T k) (T i) where
 get s:=s i
 put s a:=Function.update s i a
 get_put _ _:=by simp
 put_get _:=by simp
 put_put _ _ _:=Function.update_idem ..
lemma coord_orth {ι:Type*} [DecidableEq ι] (T:ι → Type*) {i j:ι} (h:i≠j) :
   (coord T i).Orth (coord T j) where
 free:=by simp [coord,Free,h.symm]
 other:=by simp [coord,Free,h]
 put _ _ _:=Function.update_comm h ..
lemma card_dvd (x:Port S A):Nat.card A∣Nat.card S:=by
 cases isEmpty_or_nonempty S with
 | inl h=> rw [Nat.card_eq_zero.mpr (.inl h)];exact dvd_zero _
 | inr h =>
   rw [Nat.card_congr (x.split (x.get (Classical.choice h))),Nat.card_prod]
   exact dvd_mul_right ..
lemma exists_port [Finite S] [Finite A] (h:Nat.card A∣Nat.card S) :
   Nonempty (Port S A):=by
 obtain ⟨n,hn⟩:=h
 let:=Fintype.ofFinite S
 let:=Fintype.ofFinite A
 let e:S ≃ A×Fin n:=Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hn)
 exact ⟨(full e).sub fst⟩
end Port
end Pas
end
-- OAI.NumberTheory.RankCircuits.Pas.Axis.Matrix
section
noncomputable section
namespace Pas.Port
open Matrix
variable {S A B R:Type*} (x:Port S A)
section
variable [Zero R]
open Classical in
def vary (M:S → Matrix A A R):Matrix S S R:=
 of fun s t=> if x.Fiber s t then M s (x.get s) (x.get t) else 0
def infM (M:Matrix A A R):Matrix S S R:=x.vary (fun _=> M)
variable (M:S → Matrix A A R) {s t:S}
lemma vary_of_fiber (h:x.Fiber s t) :
   x.vary M s t=M s (x.get s) (x.get t):=by
 simp [vary,h]
lemma vary_of_not (h:¬ x.Fiber s t):x.vary M s t=0:=by
 simp [vary,h]
lemma fiber_of_vary_ne (h:x.vary M s t≠0):x.Fiber s t:=
 of_not_not (fun he=> h (x.vary_of_not _ he))
lemma vary_put (s:S) (a:A) :
   x.vary M s (x.put s a)=M s (x.get s) a:=by
 rw [vary_of_fiber _ _ (fiber_put ..),get_put]
lemma vary_zero:x.vary (fun _=> (0:Matrix A A R))=0:=by
 ext;simp [vary]
lemma vary_map {T:Type*} [Zero T] (f:R → T) (hf:f 0=0) :
   x.vary (fun s=> (M s).map f)=(x.vary M).map f:=by
 ext;simp [vary,apply_ite f,hf]
lemma vary_subport (y:Port A B) (N:S → Matrix B B R) :
   (x.sub y).vary N=x.vary (fun s=> y.infM (N s)):=by
 classical
 ext s t
 simp [vary,infM,sub_fiber,sub_get,ite_and]
lemma infM_subport (y:Port A B) (N:Matrix B B R) :
   (x.sub y).infM N=x.infM (y.infM N):=
 x.vary_subport y _
lemma vary_diagonal [DecidableEq A] [DecidableEq S] (D:S → A → R) :
   x.vary (fun s=> diagonal (D s))=diagonal (fun s=> D s (x.get s)):=by
 ext s t
 by_cases hf:x.Fiber s t
 · simp [vary,hf,diagonal_apply,show x.get s=x.get t↔s=t from
     ⟨hf.eq,congrArg x.get⟩]
 simp [vary,hf,diagonal_apply,show s≠t from by rintro rfl;exact hf (x.fiber_refl s)]
end
lemma vary_add [AddMonoid R] (M N:S → Matrix A A R) :
   x.vary (fun s=> M s+N s)=x.vary M+x.vary N:=by
 ext s t
 by_cases h:x.Fiber s t <;> simp [vary,h]
lemma vary_one [Zero R] [One R] [DecidableEq A] [DecidableEq S] :
   x.vary (fun _=> (1:Matrix A A R))=1:=
 x.vary_diagonal (fun _ _=> 1)
section
variable [Semiring R] [Fintype S] [Fintype A]
lemma vary_mulVec (M:S → Matrix A A R) (v:S → R) (s:S) :
   ((x.vary M) *ᵥ v) s = ∑ a,M s (x.get s) a*v (x.put s a):=by
 symm
 simp only [mulVec,dotProduct]
 refine Fintype.sum_of_injective _ (x.put_injective s) _ _ ?_ ?_
 · intro t ht
   rw [x.vary_of_not M (fun h=> ht ⟨_,h⟩),zero_mul]
 · intro a;rw [vary_put]
lemma vary_mul (M N:S → Matrix A A R) (h:x.Free N) :
   x.vary (fun s=> M s*N s)=x.vary M*x.vary N:=by
 classical
 apply Matrix.ext_of_mulVec_single
 intro i;funext s
 rw [← mulVec_mulVec]
 simp only [vary_mulVec,h _ _,get_put,put_put,Matrix.mul_apply,Finset.sum_mul,
   mul_assoc,Finset.mul_sum]
 rw [Finset.sum_comm]
lemma infM_mul (M N:Matrix A A R) :
   x.infM (M*N)=x.infM M*x.infM N:=
 x.vary_mul _ _ (free_const N)
def infHom [DecidableEq S] [DecidableEq A]:Matrix A A R →+* Matrix S S R where
 toFun:=x.infM
 map_one':=x.vary_one
 map_zero':=x.vary_zero
 map_add' _ _:=x.vary_add _ _
 map_mul':=x.infM_mul
variable [Fintype B] {x} {y:Port S B}
lemma Orth.slide (h:x.Orth y)
   (M M':S → Matrix A A R) (N N':S → Matrix B B R)
   (hc:∀ s a b,M s (x.get s) a*N (x.put s a) (y.get s) b =
     N' s (y.get s) b*M' (y.put s b) (x.get s) a) :
   x.vary M*y.vary N=y.vary N' * x.vary M':=by
 classical
 apply Matrix.ext_of_mulVec_single
 intro i;funext s
 simp only [← mulVec_mulVec,vary_mulVec,Finset.mul_sum,h.free _ _,h.other _ _,
   ← mul_assoc,hc,h.put]
 rw [Finset.sum_comm]
end
section
variable [CommSemiring R] [Fintype S] [Fintype A] [Fintype B] {x} {y:Port S B}
lemma Orth.vary_comm (h:x.Orth y) {M:S → Matrix A A R} {N:S → Matrix B B R}
   (hM:y.Free M) (hN:x.Free N) :
   x.vary M*y.vary N=y.vary N*x.vary M:=by
 apply h.slide
 intro s a b;rw [hN,hM,mul_comm]
lemma Orth.intertwine (h:x.Orth y) (P:Matrix A A R) (N N':S → Matrix B B R)
   (hN:∀ s a,P (x.get s) a≠0 → N (x.put s a)=N' s) :
   x.infM P*y.vary N=y.vary N' * x.infM P:=by
 unfold infM
 apply h.slide
 intro s a b
 by_cases he:P (x.get s) a=0
 · rw [he,zero_mul,mul_zero]
 rw [hN _ _ he,mul_comm]
end
end Pas.Port
end
end
noncomputable section
namespace NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v
variable {Γ:Type u} {C:Context Γ}
lemma picked23 {I:Obj.{v}} {d:Image C I} {f:∀ t,d.ty t} :
   Val C (d.pick f) f:=
 ⟨fun g=>rep_read _ _ _ _ _ _ _ (C.sound g)⟩

end NSA.Pin21
end
-- OAI.NumberTheory.RankCircuits.Pas.Axis
section
noncomputable section
namespace Pas
open NSA
def HP (S A:Obj.{0}):Obj:=(obj (ad (ad start S) A) (by rintro ⟨⟨_,S⟩,A⟩;exact Port S A))
variable {S A B:Obj.{0}}
def hpGet (x:HP S A):(Arr S A):=(by refine (im (ad (ad (ad start S) A) x) _).pick ?_;rintro ⟨⟨⟨_,S⟩,A⟩,x⟩;exact x.get)
instance:CoeFun (HP S A) (fun _=> S → A):=
 ⟨fun x s=> hpGet x s⟩
def hpPut (x:HP S A) (s:S) (a:A):S:=(by refine (im (ad (ad (ad (ad (ad start S) A) x) s) a) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,s⟩,a⟩;exact x.put s a)
def hpFree (x:HP S A) {T:Obj} (f:(Arr S T)):Prop:=(pred (ad (ad (ad (ad (ad start S) A) T) x) f) (by rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,T⟩,x⟩,f⟩;exact x.Free f))
def hpOrth (x:HP S A) (y:HP S B):Prop:=(pred (ad (ad (ad (ad (ad start S) A) B) x) y) (by rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,x⟩,y⟩;exact x.Orth y))
def hpSub (x:HP S A) (y:HP A B):HP S B:=(by refine (im (ad (ad (ad (ad (ad start S) A) B) x) y) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,x⟩,y⟩;exact x.sub y)
def hpPair (x:HP S A) (y:HP S B) (h:hpOrth x y) :
   HP S ((ProdObj A B)):=(by refine (holdIm ((ask (ad (ad (ad (ad (ad start S) A) B) x) y) _).keep h) _).pick ?_;rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,x⟩,y⟩,h⟩;exact x.pair y h)
def hpFull (e:HEquiv S A):HP S A:=(by refine (im (ad (ad (ad start S) A) e) _).pick ?_;rintro ⟨⟨⟨_,S⟩,A⟩,e⟩;exact Port.full e)
def hpFst:HP ((ProdObj A B)) A:=(by refine (im (ad (ad start A) B) _).pick ?_;rintro ⟨⟨_,A⟩,B⟩;exact Port.fst)
def hpSnd:HP ((ProdObj A B)) B:=(by refine (im (ad (ad start A) B) _).pick ?_;rintro ⟨⟨_,A⟩,B⟩;exact Port.snd)
abbrev zMat (S:Obj.{0}):Obj:=HMatrix S S ℤ
def hpVary (x:HP S A) (M:(Arr S (zMat A))):zMat S:=
 (by refine (im (ad (ad (ad (ad start S) A) x) M) _).pick ?_;rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩;exact x.vary M)
def hpInf (x:HP S A) (M:zMat A):zMat S:=
 (by refine (im (ad (ad (ad (ad start S) A) x) M) _).pick ?_;rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩;exact x.infM M)
lemma hpOrth.symm {x:HP S A} {y:HP S B}:hpOrth x y → hpOrth y x:=by
 refine (ask (ad (ad (ad (ad (ad start S) A) B) x) y) _).use ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,x⟩,y⟩
 exact Port.Orth.symm
lemma hpSub_apply (x:HP S A) (y:HP A B) (s:S) :
   hpSub x y s=y (x s):=by refine (ask (ad (ad (ad (ad (ad (ad start S) A) B) x) y) s) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,x⟩,y⟩,s⟩;rfl
set_option maxHeartbeats 1100000 in
lemma hpPair_apply (x:HP S A) (y:HP S B) (h:hpOrth x y) (s:S) :
   hpPair x y h s=ipair (x s) (y s):=by
 revert s
 refine (liftC ((ask (ad (ad (ad (ad (ad start S) A) B) x) y) (hpOrth x y)).keep h) _ (by
   constructor
   refine everyV (a:=fun t=>t.val.1.1.1.1.2)
     (q:=fun t=>(t.1.val.1.2.get t.2,t.1.val.2.get t.2)=(t.1.val.1.2.get t.2,t.1.val.2.get t.2))
     ⟨fun g=>g.1.1.1.1.2⟩ ?_
   intro s
   apply laterV
   apply eqV
   repeat' first
     | apply picked23 | apply here | apply hereD | apply here1 | apply here2
     | (solve | repeat' first | apply picked23 | apply here | apply backV | apply underV | rfl)
     | apply constV | apply emptyV | apply pushV | apply proofV
     | apply dataD | apply typeV | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
     | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
     | apply everyV | apply someV | apply dependV
     | apply backV | apply underV | (intro;apply laterV)
     | (intro t;first | exact t.2 | exact t.1.2 | exact t.1.1.2 | exact t.1.1.1.2)
     | rfl
   all_goals try rfl
   all_goals try (simp only [Sigma.casesOn,Subtype.casesOn];rfl)
   all_goals try rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,x⟩,y⟩,h⟩ s;rfl
set_option maxHeartbeats 550000 in
example [HIdx S] [ha:HFinite A] [hb:HFinite B] (x:HP S A) (y:HP S B) (h:hpOrth x y)
   (P:zMat A) (M:(Arr S (zMat B))) (hM:hpFree x M) :
   hpInf x P*hpVary y M=hpVary y M*hpInf x P:=by
 have a:=ha;have b:=hb;revert a b;revert h hM;refine (askM (ad (ad (ad (ad (ad (ad (ad (ad (ad start S) A) B) (idxFin (I:=S))) (idxDec (I:=S))) x) y) P) M) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,fiS⟩,deS⟩,x⟩,y⟩,P⟩,M⟩ h hM ha hb;letI:Fintype S:=fiS;letI:DecidableEq S:=deS;letI:=ha;letI:=hb
 let:=Fintype.ofFinite A
 let:=Fintype.ofFinite B
 exact h.vary_comm (Port.free_const P) hM
end Pas
end
end

-- OAI.NumberTheory.RankCircuits.Pas.Mahler.Core
section
namespace Pas
open fwdDiff Function
variable {A B:Type*} [AddCommGroup A] [AddCommGroup B] {m n:ℕ} {f g:ℤ → A}
def IsMahler (m:ℕ) (f:ℤ → A):Prop:=Δ_[1]^[m] f=0
lemma isMahler_zero_iff:IsMahler 0 f↔f=0:=Iff.rfl
lemma isMahler_succ_iff:IsMahler (m+1) f↔IsMahler m (Δ_[1] f):=Iff.rfl
lemma diff_zero:Δ_[(1:ℤ)] (0:ℤ → A)=0:=
 fwdDiff_const 1 0
lemma diff_iter_map {F:Type*} [FunLike F A B] [AddMonoidHomClass F A B]
   (p:F) (m:ℕ) (f:ℤ → A) (x:ℤ) :
   Δ_[1]^[m] (fun z=> p (f z)) x=p (Δ_[1]^[m] f x):=by
 induction m generalizing x with
 | zero=> rfl
 | succ m ih=> rw [iterate_succ_apply',iterate_succ_apply',fwdDiff,fwdDiff,ih,ih,map_sub]
namespace IsMahler
lemma mono (hf:IsMahler m f) (h:m≤n):IsMahler n f:=by
 induction n,h using Nat.le_induction with
 | base=> assumption
 | succ n _ ih=> rw [IsMahler,iterate_succ_apply',ih,diff_zero]
lemma zero:IsMahler m (fun _=> (0:A)):=
 (isMahler_zero_iff.mpr rfl).mono (Nat.zero_le m)
lemma const (a:A):IsMahler 1 (fun _=> a):=
 fwdDiff_const 1 a
lemma congr (hf:IsMahler m f) (h:∀ x,f x=g x):IsMahler m g:=funext h ▸ hf
lemma add (hf:IsMahler m f) (hg:IsMahler m g):IsMahler m (fun x=> f x+g x):=by
 show Δ_[1]^[m] (f+g)=0
 rw [fwdDiff_iter_add,hf,hg,add_zero]
lemma map (hf:IsMahler m f) {F:Type*} [FunLike F A B] [AddMonoidHomClass F A B]
   (p:F):IsMahler m (fun x=> p (f x)):=by
 funext x
 rw [diff_iter_map,hf,Pi.zero_apply,map_zero]
 rfl
lemma post (hf:IsMahler m f) (p:A → B) (h:∀ a b,p (a+b)=p a+p b) :
   IsMahler m (fun x=> p (f x)):=
 hf.map (AddMonoidHom.mk' p h)
lemma neg (hf:IsMahler m f):IsMahler m (fun x=> -f x):=
 hf.post _ (fun _ _=> neg_add _ _)
lemma sub (hf:IsMahler m f) (hg:IsMahler m g):IsMahler m (fun x=> f x - g x):=by
 simp only [sub_eq_add_neg]
 exact hf.add hg.neg
lemma sum {ι:Type*} (s:Finset ι) {g:ι → ℤ → A}
   (h:∀ i∈s,IsMahler m (g i)):IsMahler m (fun x=> ∑ i∈s,g i x):=by
 have hm:IsMahler m (∑ i∈s,g i):=by
   rw [IsMahler,fwdDiff_iter_finsetSum,Finset.sum_eq_zero h]
 exact hm.congr (fun _=> Finset.sum_apply _ _ _)
lemma shift (hf:IsMahler m f) (a:ℤ):IsMahler m (fun x=> f (x+a)):=by
 funext x
 rw [fwdDiff_iter_comp_add,hf]
 rfl
lemma diff (hf:IsMahler (m+1) f):IsMahler m (Δ_[1] f):=hf
lemma diff_any (hf:IsMahler (m+1) f) (a:ℤ):IsMahler m (Δ_[a] f):=by
 induction a using Int.induction_on with
 | zero=> exact zero.congr (fun _=> by simp [fwdDiff])
 | succ i ih =>
   refine ((hf.diff.shift (i:ℤ)).add ih).congr (fun x=> ?_)
   simp [fwdDiff,add_assoc]
 | pred i ih =>
   refine (ih.sub (hf.diff.shift (-↑i - 1))).congr (fun x=> ?_)
   simp only [fwdDiff,add_assoc,sub_add_cancel]
   abel
lemma affine (hf:IsMahler m f) (a b:ℤ):IsMahler m (fun x=> f (a*x+b)):=by
 induction m generalizing f with
 | zero=> rw [isMahler_zero_iff.mp hf];exact zero
 | succ m ih =>
   rw [isMahler_succ_iff]
   refine (ih (hf.diff_any a)).congr (fun x=> ?_)
   rw [fwdDiff,fwdDiff,mul_add,mul_one,add_right_comm _ b a]
lemma eq_const_of_diff_zero (h:Δ_[1] f=0) (x:ℤ):f x=f 0:=by
 have H (i:ℤ):f (i+1)=f i:=sub_eq_zero.mp (congrFun h i)
 induction x using Int.induction_on with
 | zero=> rfl
 | succ i ih=> rw [H,ih]
 | pred i ih=> rw [← H,sub_add_cancel,ih]
lemma eq_zero (hf:IsMahler m f) (h:∀ i:Fin m,f i=0):f=0:=by
 induction m generalizing f with
 | zero=> exact hf
 | succ m ih =>
   have hd:=ih hf.diff (fun i=> by
     have h0:f i=0:=h i.castSucc
     have h1:f (i+1)=0:=by simpa using h i.succ
     rw [fwdDiff,h0,h1,sub_self])
   funext x
   rw [eq_const_of_diff_zero hd x]
   simpa using h 0
lemma ext (hf:IsMahler m f) (hg:IsMahler m g)
   (h:∀ i:Fin m,f i=g i):f=g:=
 sub_eq_zero.mp ((hf.sub hg).eq_zero (fun i=> sub_eq_zero.mpr (h i)))
variable {C:Type*} [AddCommGroup C]
lemma bi {g:ℤ → B} (hf:IsMahler m f) (hg:IsMahler n g)
   (p:A → B → C) (hl:∀ a a' b,p (a+a') b=p a b+p a' b)
   (hr:∀ a b b',p a (b+b')=p a b+p a b') :
   IsMahler (m+n-1) (fun x=> p (f x) (g x)):=by
 let L (b:B):=AddMonoidHom.mk' (fun a=> p a b) (fun a a'=> hl a a' b)
 let R (a:A):=AddMonoidHom.mk' (p a) (hr a)
 induction m generalizing f g n with
 | zero =>
   rw [isMahler_zero_iff.mp hf]
   exact zero.congr (fun x=> (map_zero (L (g x))).symm)
 | succ m ihm =>
   induction n generalizing f g with
   | zero =>
     rw [isMahler_zero_iff.mp hg]
     exact zero.congr (fun x=> (map_zero (R (f x))).symm)
   | succ n ihn =>
     rw [show m+1+(n+1)-1=(m+n)+1 by omega,isMahler_succ_iff]
     refine (((ihm hf.diff (hg.shift 1)).mono (by omega)).add ((ihn hf hg.diff).mono
       (by omega))).congr (fun x=> ?_)
     show L (g (x+1)) (f (x+1)-f x)+R (f x) (g (x+1)-g x)=_
     rw [map_sub,map_sub]
     exact sub_add_sub_cancel (p _ _) (p _ _) (p _ _)
variable {R:Type*} [Ring R]
lemma smul [Module R A] {f:ℤ → R} {g:ℤ → A}
   (hf:IsMahler m f) (hg:IsMahler n g) :
   IsMahler (m+n-1) (fun x=> f x•g x):=
 hf.bi hg _ add_smul smul_add
lemma mul {f g:ℤ → R} (hf:IsMahler m f) (hg:IsMahler n g) :
   IsMahler (m+n-1) (fun x=> f x*g x):=
 hf.smul hg
lemma smul_const [Module R A] {f:ℤ → R} (hf:IsMahler m f) (a:A) :
   IsMahler m (fun x=> f x•a):=
 hf.post (· • a) (fun _ _=> add_smul _ _ _)
lemma cast {f:ℤ → ℤ} (hf:IsMahler m f) (R:Type*) [Ring R] :
   IsMahler m (fun x=> (f x:R)):=
 hf.map (Int.castRingHom R)
end IsMahler
lemma diff_choose (j:ℕ) :
   Δ_[1] (fun x:ℤ=> Ring.choose x (j+1))=fun x=> Ring.choose x j:=by
 funext x
 rw [fwdDiff,Ring.choose_succ_succ,add_sub_cancel_right]
lemma isMahler_choose (j:ℕ):IsMahler (j+1) (fun x=> Ring.choose x j):=by
 induction j with
 | zero=> simp only [Ring.choose_zero_right];exact .const _
 | succ j ih=> rw [isMahler_succ_iff,diff_choose];exact ih
lemma isMahler_eval (a:Fin m → A) :
   IsMahler m (fun x=> ∑ j:Fin m,Ring.choose x j•a j):=
 .sum _ (fun j _=> ((isMahler_choose j).smul_const (a j)).mono j.isLt)
def mcoeff (f:ℤ → A) (j:ℕ):A:=Δ_[1]^[j] f 0
lemma IsMahler.coeff_eq_zero (hf:IsMahler m f) {j:ℕ} (h:m≤j) :
   mcoeff f j=0:=
 congrFun (hf.mono h) 0
lemma newton_nat (f:ℤ → A) (i:Fin m) :
   f i = ∑ j:Fin m,Ring.choose (i:ℤ) j•mcoeff f j:=by
 have h:=shift_eq_sum_fwdDiff_iter 1 f i 0
 rw [zero_add,nsmul_one] at h
 simp only [h,Ring.choose_natCast,natCast_zsmul]
 rw [Fin.sum_univ_eq_sum_range (fun j=> i.val.choose j•mcoeff f j)]
 refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
 intro j _ hj
 simp only [Finset.mem_range,not_lt] at hj
 rw [Nat.choose_eq_zero_of_lt hj,zero_smul]
lemma IsMahler.newton (hf:IsMahler m f) (x:ℤ) :
   f x = ∑ j:Fin m,Ring.choose x j•mcoeff f j:=
 congrFun (hf.ext (isMahler_eval (fun j:Fin m=> mcoeff f j)) (newton_nat f)) x
lemma mcoeff_eq_sum (f:ℤ → A) (i:Fin m) :
   mcoeff f i = ∑ j:Fin m,((-1:ℤ)^(i.val-j.val)*i.val.choose j)•f j:=by
 let g (j:ℕ):=((-1:ℤ)^(i.val-j)*i.val.choose j)•f j
 rw [mcoeff,fwdDiff_iter_eq_sum_shift]
 simp_rw [zero_add,nsmul_one]
 show ∑ j∈Finset.range (i.val+1),g j = ∑ j:Fin m,g j
 rw [Fin.sum_univ_eq_sum_range]
 refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
 intro j _ hj
 simp only [Finset.mem_range,not_lt] at hj
 simp [g,Nat.choose_eq_zero_of_lt hj]
lemma isMahler_periodic_one {p:ℕ} (hp:p.Prime)
   (h:∀ x,f (x+p)=f x) (ht:p•f=0):IsMahler p f:=by
 funext x
 have H:=shift_eq_sum_fwdDiff_iter 1 f p x
 rw [nsmul_one,h,Finset.sum_range_succ,Nat.choose_self,one_smul,
   Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos) ?_,Nat.choose_zero_right,
   one_smul,iterate_zero_apply] at H
 · simpa using H.symm
 intro j hj hj0
 obtain ⟨d,hd⟩:=hp.dvd_choose_self hj0 (Finset.mem_range.mp hj)
 have H':p•Δ_[1]^[j] f=0:=by
   rw [← fwdDiff_iter_const_smul,ht]
   exact IsMahler.zero
 rw [hd,mul_comm,mul_smul,show p•Δ_[1]^[j] f x=0 from congrFun H' x,smul_zero]
lemma isMahler_periodic {p e:ℕ} (hp:p.Prime)
   (h:∀ x,f (x+p)=f x) (ht:p^e•f=0):IsMahler (p*e) f:=by
 induction e generalizing f with
 | zero =>
   rw [pow_zero,one_smul] at ht
   rw [ht];exact .zero
 | succ e ih =>
   rw [Nat.mul_succ,add_comm,IsMahler,iterate_add_apply]
   apply isMahler_periodic_one hp
   · intro x;rw [← fwdDiff_iter_comp_add,funext h]
   rw [← fwdDiff_iter_const_smul]
   apply ih
   · simp only [Pi.smul_apply,h,implies_true]
   simpa only [pow_succ,mul_smul] using ht
end Pas
end
-- OAI.NumberTheory.RankCircuits.Pas.Mahler.Matrix
section
namespace Pas
open Matrix
variable {ι κ:Type*} {m:ℕ}
def binM (m:ℕ) (z:ι → ℤ):Matrix ι (Fin m) ℤ:=
 of fun i j=> Ring.choose (z i) j
def pasM (m:ℕ):Matrix (Fin m) (Fin m) ℤ:=
 binM m (fun i=> i)
def diffM (m:ℕ):Matrix (Fin m) (Fin m) ℤ:=
 of fun i j=> (-1)^(i.val-j.val)*i.val.choose j
def interpM (m:ℕ) (z:ι → ℤ):Matrix ι (Fin m) ℤ:=
 binM m z*diffM m
def shiftM (m:ℕ) (t:ℤ):Matrix (Fin m) (Fin m) ℤ:=
 interpM m (fun i=> i+t)
def cardPoly (j:Fin m) (x:ℤ):ℤ:=
 ∑ i:Fin m,Ring.choose x i*diffM m i j
def icast (R:Type*) [Ring R] (P:Matrix ι κ ℤ):Matrix ι κ R:=P.map (↑)
section icast
variable (R:Type*) [Ring R] (P Q:Matrix ι κ ℤ) {α:Type*}
lemma icast_apply (i:ι) (j:κ):icast R P i j=(P i j:R):=rfl
lemma icast_mul [Fintype κ] (B:Matrix κ α ℤ) :
   icast R (P*B)=icast R P*icast R B:=Matrix.map_mul (f:=Int.castRingHom R)
lemma icast_one [DecidableEq ι]:icast R (1:Matrix ι ι ℤ)=1:=by
 ext i j;simp [icast_apply,Matrix.one_apply]
lemma icast_zsmul (d:ℤ):icast R (d•P)=d•icast R P:=by
 ext i j;simp [icast_apply,Matrix.smul_apply,zsmul_eq_mul]
lemma icast_int:icast ℤ P=P:=by
 ext i j;simp [icast_apply]
end icast
lemma binM_apply (z:ι → ℤ) (i:ι) (j:Fin m) :
   binM m z i j=Ring.choose (z i) j:=rfl
lemma pasM_apply (i j:Fin m):pasM m i j=i.val.choose j:=
 Ring.choose_natCast ..
lemma diffM_apply (i j:Fin m):diffM m i j=(-1)^(i.val-j.val)*i.val.choose j:=rfl
lemma interpM_apply (z:ι → ℤ) (i:ι) (j:Fin m) :
   interpM m z i j=cardPoly j (z i):=rfl
lemma shiftM_apply (t:ℤ) (i j:Fin m) :
   shiftM m t i j=cardPoly j (i+t):=rfl
lemma isMahler_cardPoly (j:Fin m):IsMahler m (cardPoly j):=
 .sum _ (fun i _=> ((isMahler_choose i).post (· * diffM m i j)
   (fun _ _=> add_mul ..)).mono i.isLt)
section
variable {A:Type*} [AddCommGroup A]
lemma cardPoly_eval (f:ℤ → A) (x:ℤ) :
   ∑ j:Fin m,cardPoly j x•f j =
     ∑ j:Fin m,Ring.choose x j•mcoeff f j:=by
 simp only [cardPoly,Finset.sum_smul,mul_smul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl (fun i _=> ?_)
 rw [mcoeff_eq_sum f i,Finset.smul_sum]
 rfl
lemma IsMahler.interp {f:ℤ → A} (hf:IsMahler m f) (x:ℤ) :
   ∑ j:Fin m,cardPoly j x•f j=f x:=by
 rw [cardPoly_eval,← hf.newton]
end
lemma cardPoly_nat (j i:Fin m):cardPoly j i=if i=j then 1 else 0:=by
 let f (x:ℤ):=if x=j then (1:ℤ) else 0
 have h:=cardPoly_eval (m:=m) f i
 rw [← newton_nat] at h
 simpa [f,Fin.val_inj] using h
lemma pasM_mul_diffM (m:ℕ):pasM m*diffM m=1:=by
 ext i j;exact cardPoly_nat j i
lemma diffM_mul_pasM (m:ℕ):diffM m*pasM m=1:=
 mul_eq_one_comm.mp (pasM_mul_diffM m)
lemma interpM_mul_pasM (z:ι → ℤ) :
   interpM m z*pasM m=binM m z:=by
 rw [interpM,Matrix.mul_assoc,diffM_mul_pasM,Matrix.mul_one]
section
variable {R:Type*} [Ring R] {f:ℤ → R}
lemma IsMahler.interp_mul (hf:IsMahler m f) (x:ℤ) :
   ∑ j:Fin m,(cardPoly j x:R)*f j=f x:=by
 simpa only [zsmul_eq_mul] using hf.interp x
lemma IsMahler.interp_vec (hf:IsMahler m f) (z:ι → ℤ) :
   icast R (interpM m z) *ᵥ (fun j=> f j)=fun i=> f (z i):=by
 funext i
 exact hf.interp_mul _
lemma IsMahler.shift_vec (hf:IsMahler m f) (t:ℤ) :
   icast R (shiftM m t) *ᵥ (fun j=> f j)=fun i:Fin m=> f (i+t):=
 hf.interp_vec (fun i:Fin m=> i+t)
lemma IsMahler.interp_int {f:ℤ → ℤ} (hf:IsMahler m f) (x:ℤ) :
   ∑ j:Fin m,cardPoly j x*f j=f x:=by
 simpa using hf.interp_mul x
end
lemma interpM_mul_shiftM (z:ι → ℤ) (t:ℤ) :
   interpM m z*shiftM m t=interpM m (fun i=> z i+t):=by
 ext i j
 exact ((isMahler_cardPoly j).shift t).interp_int _
lemma shiftM_add (s t:ℤ) :
   shiftM m (s+t)=shiftM m s*shiftM m t:=by
 simpa [shiftM,add_assoc] using (interpM_mul_shiftM (m:=m) (fun i:Fin m=> i+s) t).symm
lemma shiftM_zero (m:ℕ):shiftM m 0=1:=by
 ext i j;rw [shiftM_apply,add_zero,cardPoly_nat,Matrix.one_apply]
open fwdDiff
lemma isMahler_matrix {A:Type*} [AddCommGroup A] (f:ℤ → Matrix ι κ A) :
   IsMahler m f ↔ ∀ i j,IsMahler m (fun x=> f x i j):=by
 refine ⟨fun h i j=> h.map (entryAddMonoidHom A i j),fun h=> ?_⟩
 funext x;ext i j
 exact (diff_iter_map (entryAddMonoidHom A i j) m f x).symm.trans (congrFun (h i j) x)
lemma isMahler_shiftM (m:ℕ):IsMahler m (shiftM m):=by
 rw [isMahler_matrix]
 intro i j
 exact ((isMahler_cardPoly j).shift i).congr (fun t=> by rw [shiftM_apply,add_comm])
lemma IsMahler.icast {f:ℤ → Matrix ι κ ℤ} (h:IsMahler m f) (R:Type*) [Ring R] :
   IsMahler m (fun x=> icast R (f x)):=
 h.post _ (fun _ _=> by ext;simp [icast_apply])
end Pas
end
-- OAI.NumberTheory.RankCircuits.Pas.Mahler.Bounds
section
namespace Pas
open Chebyshev
variable {m:ℕ}
noncomputable def denom (r:ℕ):ℤ:=Nat.lcmUpto r
lemma denom_pos (r:ℕ):0<denom r:=
 Int.natCast_pos.mpr (Nat.lcmUpto_pos r)
lemma padic_denom {p:ℕ} (hp:p.Prime) (r:ℕ) :
   padicValNat p (denom r).natAbs=Nat.log p r:=by
 rw [denom,Int.natAbs_natCast,Nat.padicValNat_def,← Nat.factorization_def _ hp,Nat.factorization_lcmUpto _ hp]
lemma natAbs_choose (x:ℤ) (j:ℕ) :
   ∃ n≤x.natAbs+j,(x<0∨(j:ℤ)≤x → j≤n) ∧
     (Ring.choose x j).natAbs=n.choose j:=by
 rcases lt_or_ge x 0 with hx | hx
 · let n:=(-x+j - 1).toNat
   refine ⟨n,by omega,by omega,?_⟩
   rw [show x = - -x by simp,Ring.choose_neg,show -x+j - 1=n by omega,
     Ring.choose_natCast,Units.smul_def,smul_eq_mul,Int.natAbs_mul,Int.units_natAbs,
     one_mul,Int.natAbs_natCast]
 · let n:=x.toNat
   refine ⟨n,by omega,by omega,?_⟩
   rw [show x=n by omega,Ring.choose_natCast,Int.natAbs_natCast]
lemma choose_dvd_denom {x:ℤ} {r:ℕ} (hx:x<0∨(m:ℤ)≤x)
   (h:x.natAbs+m≤r) :
   Ring.choose x m∣denom r:=by
 obtain ⟨n,hn,hmn,hc⟩:=natAbs_choose x m
 rw [← Int.natAbs_dvd_natAbs,hc,denom,Int.natAbs_natCast]
 exact (choose_dvd_lcmUpto (hmn hx)).trans (Finset.lcm_mono
   (Finset.Icc_subset_Icc_right (hn.trans h)))
open Real
lemma choose_exp_aux (n j:ℕ) (s:ℝ) :
   (n.choose j:ℝ)≤exp (n*exp (-s)+j*s):=by
 by_cases hj:j≤n
 · rw [exp_add,← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,← mul_neg,
     exp_nat_mul,exp_nat_mul,mul_comm]
   calc
     _≤(exp (-s)+1)^n:=by
       rw [add_pow]
       simp only [one_pow,mul_one]
       exact Finset.single_le_sum (f:=fun i=> exp (-s)^i*n.choose i)
         (fun _ _=> by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
     _≤_:=pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
 rw [Nat.choose_eq_zero_of_lt (by omega)]
 simp [exp_nonneg]
variable {s:ℝ}
lemma abs_bin_le (hs:0≤s) {x:ℤ} (hx:|(x:ℝ)| ≤ m*exp s)
   {j:ℕ} (hj:j≤m) :
   |((Ring.choose x j:ℤ):ℝ)| ≤ exp (m*(2+s)):=by
 obtain ⟨n,hn,-,hc⟩:=natAbs_choose x j
 have hn':(n:ℝ)≤2*m*exp s:=calc
   _≤(x.natAbs:ℝ)+j:=by exact_mod_cast hn
   _≤m*exp s+m*exp s:=by
     simp only [Nat.cast_natAbs,Int.cast_abs]
     gcongr
     exact le_trans (by exact_mod_cast hj:(j:ℝ)≤m)
       (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr hs))
   _=_:=by ring
 rw [← Int.cast_abs,← Nat.cast_natAbs,hc]
 apply (choose_exp_aux n j s).trans
 rw [exp_le_exp,mul_add,mul_comm (m:ℝ) 2]
 apply add_le_add
 · rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
   exact hn'
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs
lemma abs_binM_le (hs:0≤s) {ι:Type*} (z:ι → ℤ) (i:ι)
   (hx:|(z i:ℝ)| ≤ m*exp s) (j:Fin m) :
   |(binM m z i j:ℝ)| ≤ exp (m*(2+s)):=
 abs_bin_le hs hx j.isLt.le
lemma abs_diffM_le (i j:Fin m) :
   |(diffM m i j:ℝ)| ≤ exp m:=by
 simp only [diffM_apply,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
   Int.cast_natCast,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
   Nat.abs_cast]
 calc
   _≤(2:ℝ)^i.val:=by exact_mod_cast Nat.choose_le_two_pow _ _
   _≤exp 1^m:=by
     apply (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) i.isLt.le).trans
     exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp 1]) _
   _=_:=by rw [← exp_nat_mul,mul_one]
lemma abs_cardPoly_le (hs:0≤s) {x:ℤ} (hx:|(x:ℝ)| ≤ m*exp s)
   (j:Fin m):|(cardPoly j x:ℝ)| ≤ exp (m*(4+s)):=by
 simp only [cardPoly,Int.cast_sum,Int.cast_mul]
 calc
   _≤_:=Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ _i:Fin m,exp (m*(2+s))*exp m:=by
     apply Finset.sum_le_sum
     intro i _
     rw [abs_mul]
     exact mul_le_mul (abs_bin_le hs hx i.isLt.le) (abs_diffM_le ..) (abs_nonneg _) (exp_pos _).le
   _≤exp m*(exp (m*(2+s))*exp m):=by
     rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
     exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp m]) (by positivity)
   _=_:=by rw [← exp_add,← exp_add];ring_nf
lemma abs_interpM_le (hs:0≤s) {ι:Type*} (z:ι → ℤ) (i:ι)
   (hx:|(z i:ℝ)| ≤ m*exp s) (j:Fin m) :
   |(interpM m z i j:ℝ)| ≤ exp (m*(4+s)):=
 abs_cardPoly_le hs hx j
end Pas
end
-- OAI.NumberTheory.RankCircuits.Pas.Mahler.Twin
section
namespace Pas
open Matrix
abbrev Twin (m:ℕ):=Bool×Fin m
variable {m:ℕ}
def twinEquiv (m:ℕ):Twin m ≃ Fin (2*m):=
 (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv
def fstRow (i:Fin m):=twinEquiv m (false,i)
def sndRow (i:Fin m):=twinEquiv m (true,i)
lemma val_fstRow (i:Fin m):(fstRow i).val=i.val:=by
 show i.val+m*0=_
 simp
lemma val_sndRow (i:Fin m):(sndRow i).val=m+i.val:=by
 show i.val+m*1=_
 simp [add_comm]
lemma twinCases {P:Fin (2*m) → Prop} (h₁:∀ i,P (fstRow i))
   (h₂:∀ i,P (sndRow i)) (j:Fin (2*m)):P j:=by
 obtain ⟨⟨b,i⟩,rfl⟩:=(twinEquiv m).surjective j
 cases b
 · exact h₁ i
 · exact h₂ i
lemma sum_twin {A:Type*} [AddCommMonoid A] (f:Fin (2*m) → A) :
   ∑ i,f i = ∑ i,f (fstRow i) + ∑ i,f (sndRow i):=by
 rw [← (twinEquiv m).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
 rfl
def orient (r:Bool):Equiv.Perm (Fin m):=
 if r then Fin.revPerm else Equiv.refl _
def xorFlip (b:Bool):Equiv.Perm Bool:=
 ⟨Bool.xor b,Bool.xor b,by decide +revert,by decide +revert⟩
def twinOrder (b:Bool) (rev:Bool → Bool):Fin (2*m) ≃ Twin m:=
 (twinEquiv m).symm.trans ((xorFlip b).prodShear
   (fun a=> orient (rev (xorFlip b a))))
lemma twinOrder_first (b:Bool) (rev:Bool → Bool) (i:Fin m) :
   twinOrder b rev (fstRow i)=(b,orient (rev b) i):=by
 rw [fstRow,twinOrder,Equiv.trans_apply,Equiv.symm_apply_apply]
 cases b <;> rfl
lemma twinOrder_second (b:Bool) (rev:Bool → Bool) (i:Fin m) :
   twinOrder b rev (sndRow i)=((!b),orient (rev (!b)) i):=by
 rw [sndRow,twinOrder,Equiv.trans_apply,Equiv.symm_apply_apply]
 cases b <;> rfl
def twinNode (t:Bool → ℤ) (a:Twin m):ℤ:=a.2+t a.1
def graphM (m:ℕ) (x:ℤ):Matrix (Twin m) (Fin m) ℤ:=
 interpM m (twinNode (fun b=> if b then x else 0))
lemma graphM_false (x:ℤ) (i j:Fin m) :
   graphM m x (false,i) j=if i=j then 1 else 0:=by
 simp [graphM,interpM_apply,twinNode,cardPoly_nat]
lemma graphM_true (x:ℤ) (i j:Fin m) :
   graphM m x (true,i) j=shiftM m x i j:=rfl
lemma graphM_factor (m:ℕ) (t:Bool → ℤ) :
   ∃ Q:Matrix (Fin (2*m)) (Fin m) ℤ,
     binM (2*m) (twinNode t)*Q=graphM m (t true - t false) ∧
     (∀ i j,m ≤ i.val → Q i j=0):=by
 let f (j:Fin m) (x:ℤ):=cardPoly j (x + -t false)
 have hf (j):IsMahler m (f j):=(isMahler_cardPoly j).shift _
 refine ⟨of (fun i j=> mcoeff (f j) i),?_,fun i j h=> (hf j).coeff_eq_zero h⟩
 ext ⟨b,i⟩ j
 have he:graphM m (t true - t false) (b,i) j=f j (twinNode t (b,i)):=by
   cases b <;> simp [graphM,interpM_apply,f,twinNode,sub_eq_add_neg,add_assoc]
 rw [he]
 simpa only [zsmul_eq_mul,Int.cast_id,Matrix.mul_apply,binM_apply,of_apply] using
   (((hf j).mono (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)).newton (twinNode t (b,i))).symm
end Pas
end
-- OAI.NumberTheory.RankCircuits.Pas.Mahler.Compression
namespace Pas
open Matrix
variable {R:Type*} [Ring R] {m:ℕ}
def twistDefect (n:ℕ) (L M:ℤ → R) (t:ℤ) :
   Matrix (Fin n) (Fin n) R:=
 diagonal (fun i:Fin n=> M (i+t))*icast R (shiftM n t) *
   diagonal (fun i:Fin n=> L i) - icast R (shiftM n t)
namespace Compression
def low (m:ℕ):Matrix (Fin (2*m)) (Fin m) ℤ:=
 interpM m (fun i=> i - (m:ℤ))
lemma low_snd (i j:Fin m):low m (sndRow i) j=if i=j then 1 else 0:=by
 rw [low,interpM_apply,val_sndRow,Nat.cast_add,add_sub_cancel_left,cardPoly_nat]
def g (m:ℕ) (x:ℤ):=Ring.choose (x - (m:ℤ)) m
lemma g_snd (i:Fin m):g m (sndRow i)=0:=by
 rw [g,val_sndRow,Nat.cast_add,add_sub_cancel_left,Ring.choose_natCast,
   Nat.choose_eq_zero_of_lt i.isLt,Nat.cast_zero]
lemma g_dvd (i:Fin m):g m i∣denom (2*m):=
 choose_dvd_denom (.inl (by omega)) (by omega)
def high (m:ℕ):Matrix (Fin (2*m)) (Fin m) ℤ:=
 of fun i j=> if i=fstRow j then g m j else 0
lemma high_fst (i j:Fin m) :
   high m (fstRow i) j=if i=j then g m j else 0:=by
 simp [high,fstRow]
lemma high_snd (i j:Fin m):high m (sndRow i) j=0:=by
 simp [high,sndRow,fstRow]
lemma span (m:ℕ) :
   ∃ S T:Matrix (Fin m) (Fin (2*m)) ℤ,
     low m*S+high m*T=denom (2*m)•1:=by
 let S:Matrix (Fin m) (Fin (2*m)) ℤ:=
   of (fun i j=> (1:Matrix (Fin (2*m)) _ ℤ) (sndRow i) j)
 let A:=1 - low m*S
 have ha (i j):A (sndRow i) j=0:=by
   simp [A,Matrix.mul_apply,low_snd,S]
 choose q hq using fun i:Fin m=> g_dvd i
 let T:=of fun i j=> q i*A (fstRow i) j
 have ht:high m*T=denom (2*m)•A:=by
   ext i j
   rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
   induction i using twinCases with
   | h₁ i=> simp [high_fst,T,← mul_assoc,← hq]
   | h₂ i=> simp [high_snd,ha]
 refine ⟨denom (2*m)•S,T,?_⟩
 rw [ht,Matrix.mul_smul,← smul_add]
 simp [A]
variable {L M:ℤ → R}
lemma defect_low (hL:IsMahler (m+1) L) (hinv:∀ x,M x*L x=1) (t:ℤ) :
   twistDefect (2*m) L M t*icast R (low m)=0:=by
 rw [twistDefect,Matrix.sub_mul,sub_eq_zero,Matrix.mul_assoc,Matrix.mul_assoc]
 ext i j
 rw [diagonal_mul,Matrix.mul_apply,Matrix.mul_apply]
 simp only [diagonal_mul,icast_apply,shiftM_apply]
 let f (x:ℤ):R:=cardPoly j (x - (m:ℤ))
 have hf:IsMahler m f:=((isMahler_cardPoly j).shift (-(m:ℤ))).cast R
 have hLf:IsMahler (2*m) (fun x=> L x*f x):=(hL.mul hf).mono (by omega)
 change M (i+t)*(∑ k:Fin (2*m),(cardPoly k (i+t):R)*(L k*f k))
   = ∑ k:Fin (2*m),(cardPoly k (i+t):R)*f k
 rw [hLf.interp_mul,(hf.mono (show m≤2*m by omega)).interp_mul,
   ← mul_assoc,hinv,one_mul]
lemma card_weight (j:Fin m) (y:ℤ) :
   cardPoly (fstRow j) y*g m j=g m y*cardPoly j y:=by
 have hg:IsMahler (m+1) (g m):=(isMahler_choose m).shift (-(m:ℤ))
 have h:IsMahler (2*m) (fun x=> g m x*cardPoly j x):=
   (hg.mul (isMahler_cardPoly j)).mono (by omega)
 rw [← h.interp_int y,sum_twin]
 simp [val_fstRow,cardPoly_nat,g_snd]
def defectCol (L M:ℤ → R) (j:Fin m) (x:ℤ):R:=
 (cardPoly j x:R)*(M x*L j - 1)
lemma defect_apply (t:ℤ) (i j:Fin m) :
   twistDefect m L M t i j=defectCol L M j (i+t):=by
 rw [twistDefect,Matrix.sub_apply,mul_diagonal,diagonal_mul,icast_apply,shiftM_apply,
   defectCol,mul_sub,mul_one,← (Int.cast_commute _ (M (i+t))).eq,mul_assoc]
lemma defectCol_interp (hM:IsMahler (m+1) M) (hinv:∀ x,M x*L x=1)
   (j:Fin m) (y:ℤ) :
   defectCol L M j y =
     ∑ k:Fin m,(cardPoly (sndRow k) y:R)*twistDefect m L M m k j:=by
 have h:IsMahler (m+1) (fun x=> M x*L j - 1):=
   (hM.post (· * L j) (fun _ _=> add_mul ..)).sub ((IsMahler.const 1).mono (by omega))
 have hc:IsMahler (2*m) (defectCol L M j):=
   (((isMahler_cardPoly j).cast R).mul h).mono (by omega)
 have hz (k:Fin m):defectCol L M j (fstRow k)=0:=by
   rw [defectCol,val_fstRow,cardPoly_nat]
   split
   · subst k;rw [hinv,sub_self,mul_zero]
   · simp
 rw [← hc.interp_mul y,sum_twin]
 simp [hz,defect_apply,val_sndRow,add_comm]
lemma defectCol_high (j:Fin m) (y:ℤ) :
   defectCol L M (fstRow j) y*(g m j:R) =
     (g m y:R)*defectCol L M j y:=by
 rw [← (Int.cast_commute (g m j) _).eq,defectCol,defectCol,val_fstRow,
   ← mul_assoc,← mul_assoc,← Int.cast_mul,← Int.cast_mul,
   mul_comm (g m (j:ℤ)),card_weight]
def scatter (m:ℕ) (t:ℤ):Matrix (Fin (2*m)) (Fin m) ℤ:=
 of fun i k=> g m (i+t)*cardPoly (sndRow k) (i+t)
lemma defect_high (hM:IsMahler (m+1) M) (hinv:∀ x,M x*L x=1) (t:ℤ) :
   twistDefect (2*m) L M t*icast R (high m) =
     icast R (scatter m t)*twistDefect m L M m:=by
 ext i j
 rw [Matrix.mul_apply,Matrix.mul_apply]
 simp only [icast_apply,high,of_apply,apply_ite ((↑):ℤ → R),Int.cast_zero,
   mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
 rw [defect_apply,defectCol_high,defectCol_interp hM hinv]
 simp [Finset.mul_sum,scatter,mul_assoc]
end Compression
open Compression
universe u
lemma twistDefect_compression (m:ℕ) :
   ∃ B:Matrix (Fin m) (Fin (2*m)) ℤ,
   ∀ t:ℤ,∃ A:Matrix (Fin (2*m)) (Fin m) ℤ,
   ∀ {R:Type u} [Ring R] {L M:ℤ → R},
     IsMahler (m+1) L → IsMahler (m+1) M → (∀ x,M x*L x=1) →
       denom (2*m)•twistDefect (2*m) L M t =
         icast R A*twistDefect m L M m*icast R B:=by
 obtain ⟨S,B,h⟩:=span m
 refine ⟨B,fun t=> ⟨scatter m t,?_⟩⟩
 intro R _ L M hL hM hinv
 have cast_add (P Q:Matrix (Fin (2*m)) (Fin (2*m)) ℤ) :
     icast R (P+Q)=icast R P+icast R Q:=by
   ext;simp [icast_apply]
 rw [← Matrix.mul_one (twistDefect (2*m) L M t),← Matrix.mul_smul,
   ← icast_one R,← icast_zsmul,← h,cast_add,icast_mul,icast_mul,
   Matrix.mul_add,← Matrix.mul_assoc,defect_low hL hinv,Matrix.zero_mul,zero_add,
   ← Matrix.mul_assoc,defect_high hM hinv]
end Pas
-- OAI.NumberTheory.RankCircuits.Pas.Axis.Compress
section
noncomputable section
namespace Pas.Port
open Matrix
variable {S A B R:Type*}
lemma vary_sub_vary [Zero R] (x:Port S A) (y:Port A B)
   (N:A → Matrix B B R) :
   (x.sub y).vary (fun s=> N (x.get s))=x.infM (y.vary N):=by
 classical
 ext s t
 simp [vary,infM,sub_fiber,sub_get,ite_and]
lemma infM_icast [Ring R] (x:Port S A) (M:Matrix A A ℤ) :
   icast R (x.infM M)=x.infM (icast R M):=
 (x.vary_map (fun _=> M) (Int.cast (R:=R)) Int.cast_zero).symm
lemma infM_zsmul [AddCommGroup R] (x:Port S A) (M:Matrix A A R) (z:ℤ) :
   z•x.infM M=x.infM (z•M):=
 (x.vary_map (fun _=> M) (z • ·) (smul_zero z)).symm
variable {m:ℕ}
def half (m:ℕ):Port (Fin (2*m)) (Fin m):=
 (full (twinEquiv m).symm).sub snd
def coin (m:ℕ):Port (Fin (2*m)) Bool:=
 (full (twinEquiv m).symm).sub fst
lemma coin_orth_half (m:ℕ):(coin m).Orth (half m):=
 fst_orth_snd.inside _
lemma half_fst [Zero R] (N:Bool → Matrix (Fin m) (Fin m) R) (i j:Fin m) :
   (half m).vary (fun a=> N ((coin m).get a)) (fstRow i) (fstRow j) =
     N false i j:=by
 simp [vary,Fiber,half,coin,fstRow,sub_get,sub_put,full,snd,fst]
variable [Fintype S] [DecidableEq S] [Ring R]
def portDefect (x:Port S (Fin m)) (L M:ℤ → R) (t:S → ℤ) :
   Matrix S S R:=
 let E:=icast R (x.vary (fun s=> shiftM m (t s)))
 diagonal (fun s=> M (x.get s+t s))*E*diagonal (fun s=> L (x.get s)) - E
lemma portDefect_vary (x:Port S (Fin m)) (L M:ℤ → R) (t:S → ℤ) :
   portDefect x L M t=x.vary (fun s=> twistDefect m L M (t s)):=by
 ext s u
 by_cases h:x.Fiber s u <;>
   simp [portDefect,icast_apply,vary,h,twistDefect]
universe u
private lemma cut (m:ℕ) :
   ∃ C:Matrix (Fin m) (Fin (2*m)) ℤ,∀ {R:Type u} [Ring R] (D:Matrix (Fin (2*m)) (Fin (2*m)) R),
     icast R C*D*icast R Cᵀ=D.submatrix fstRow fstRow:=by
 refine ⟨of (fun i j=> if j=fstRow i then 1 else 0),?_⟩
 intro R _ D
 ext i j
 simp [Matrix.mul_apply,icast_apply]
def coinShift (m:ℕ) (b:Bool):ℤ:=if b then 0 else m
lemma portDefect_compression (x:Port S (Fin (2*m))) (t:ℤ) :
   ∃ A B:Matrix S S ℤ,
   ∀ {R:Type u} [Ring R] {L M:ℤ → R},
     IsMahler (m+1) L → IsMahler (m+1) M → (∀ z,M z*L z=1) →
     denom (2*m)•portDefect x L M (fun _=> t) =
       icast R A*portDefect (x.sub (half m)) L M
         (fun s=> coinShift m ((x.sub (coin m)).get s))*icast R B:=by
 obtain ⟨C,hC⟩:=cut.{u} m
 obtain ⟨B,hB⟩:=twistDefect_compression.{u} m
 obtain ⟨A,hA⟩:=hB t
 refine ⟨x.infM (A*C),x.infM (Cᵀ*B),?_⟩
 intro R _ L M hL hM hinv
 simp only [portDefect_vary,sub_get]
 let D b:=twistDefect m L M (coinShift m b)
 let DA a:=D ((coin m).get a)
 rw [show x.vary (fun _=> twistDefect _ L M t)=x.infM _ from rfl,
     x.vary_sub_vary (half m) DA,
     infM_icast,infM_icast,infM_zsmul,← infM_mul,← infM_mul]
 apply congrArg
 rw [hA hL hM hinv,icast_mul,icast_mul]
 have he:icast R C*(half m).vary DA*icast R Cᵀ=twistDefect m L M m:=by
   rw [hC]
   ext i j
   exact half_fst D i j
 rw [← he]
 simp only [Matrix.mul_assoc]
end Pas.Port
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Axis.Interpolate
section
noncomputable section
namespace Pas
open Matrix
def passM (m d:ℕ):Matrix (Fin m) (Fin m) ℤ:=
 pasM m*diagonal (fun i=> if i.val<m-d then 1 else 0)
lemma passM_apply (m d:ℕ) (i j:Fin m) :
   passM m d i j=if j.val<m-d then Ring.choose (i:ℤ) j else 0:=by
 rw [passM,mul_diagonal]
 split <;> simp only [mul_one,mul_zero]
 rfl
namespace Port
variable {S A R:Type*} [Ring R] [Fintype S] [Fintype A]
variable {m:ℕ} {x:Port S (Fin m)} {y:Port S A}
omit [Fintype A] in
lemma inf_mulVec_code (x:Port S (Fin m)) (M:Matrix (Fin m) (Fin m) ℤ)
   (v:S → R) (s:S) :
   (icast R (x.infM M) *ᵥ v) s = ∑ j,(M (x.get s) j:R)*v (x.put s j):=by
 have k:icast R (x.infM M)=x.vary (fun _=> icast R M):=
   (x.vary_map (fun _=> M) (Int.cast (R:=R)) (Int.cast_zero (R:=R))).symm
 rw [k,vary_mulVec]
 rfl
private lemma pass_code (x:Port S (Fin m)) (d:ℕ) (v:S → R) (s:S) :
   ∃ f:ℤ → R,IsMahler (m-d) f ∧ ∀ i,
     (icast R (x.infM (passM m d)) *ᵥ v) (x.put s i)=f i:=by
 refine ⟨fun z=> ∑ j:Fin m,((if j.val<m-d then Ring.choose z j else 0:ℤ):R) *
   v (x.put s j),.sum _ (fun j _=> ?_),fun i=> ?_⟩
 · apply IsMahler.post _ (· * v (x.put s j)) (fun _ _=> add_mul ..)
   apply IsMahler.cast
   by_cases h:j.val<m-d
   · simpa [h] using (isMahler_choose j).mono h
   · simp only [h,ite_false]
     exact IsMahler.zero
 · simp only [inf_mulVec_code,get_put,put_put,passM_apply]
lemma Orth.interpolate (h:x.Orth y)
   (F:S → ℤ → Matrix A A R) (hF:x.Free F)
   (d:ℕ) (hd:d≤m) (hdg:∀ s,IsMahler (d+1) (F s)) (t:ℤ) :
   (icast R (x.infM (shiftM m t))*y.vary (fun s=> F s (x.get s))) *
       icast R (x.infM (passM m d)) =
     (y.vary (fun s=> F s ((x.get s:ℤ)+t))*icast R (x.infM (shiftM m t))) *
       icast R (x.infM (passM m d)):=by
 classical
 apply Matrix.ext_of_mulVec_single
 intro i
 funext s
 simp only [← mulVec_mulVec]
 generalize hw:icast R (x.infM (passM m d)) *ᵥ Pi.single i 1=u
 simp only [inf_mulVec_code,vary_mulVec,hF _ _,get_put,h.free _ _,h.other _ _,h.put,
   shiftM_apply]
 conv_lhs=> simp only [Finset.mul_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl (fun a _=> ?_)
 obtain ⟨f,hf,hfu⟩:=pass_code x d (Pi.single i (1:R)) (y.put s a)
 rw [hw] at hfu
 simp_rw [hfu]
 rw [(hf.mono (Nat.sub_le _ _)).interp_mul]
 have hFg:=(isMahler_matrix _).mp (hdg s) (y.get s) a
 exact ((hFg.mul hf).mono (show _≤m by omega)).interp_mul _
lemma interpolate_diag (x:Port S (Fin m)) [DecidableEq S]
   (F:S → ℤ → R) (hF:x.Free F)
   (d:ℕ) (hd:d≤m) (hdg:∀ s,IsMahler (d+1) (F s)) (t:ℤ) :
   (icast R (x.infM (shiftM m t))*diagonal (fun s=> F s (x.get s))) *
       icast R (x.infM (passM m d)) =
     (diagonal (fun s=> F s ((x.get s:ℤ)+t))*icast R (x.infM (shiftM m t))) *
       icast R (x.infM (passM m d)):=by
 simpa only [vary_diagonal] using (x.orth_trivial.interpolate
   (fun s z=> diagonal (fun _=> F s z))
   (hF.map (fun f z=> diagonal (fun _:Unit=> f z))) d hd
   (fun s=> by rw [isMahler_matrix];intro i j;cases i;cases j;exact hdg _) t)
lemma Orth.interpolate_int (h:x.Orth y) (F:ℤ → Matrix A A ℤ)
   (d:ℕ) (hd:d≤m) (hdg:IsMahler (d+1) F) (t:ℤ) :
   (x.infM (shiftM m t)*y.vary (fun s=> F (x.get s)))*x.infM (passM m d) =
     (y.vary (fun s=> F ((x.get s:ℤ)+t))*x.infM (shiftM m t))*x.infM (passM m d):=by
 simpa only [icast_int] using h.interpolate (fun _=> F) (free_const F) d hd (fun _=> hdg) t
end Port
end Pas
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Board.Height
section
noncomputable section
namespace Pas
open Real Matrix Square
variable {S A:Type*}
def zHeight (P:Matrix S S ℤ):=rowHt (icast ℚ P)
lemma zHeight_nonneg (P:Matrix S S ℤ):0≤zHeight P:=rowHt_nonneg _
section
variable [Finite S] (P Q:Matrix S S ℤ)
lemma zHeight_neg:zHeight (-P)=zHeight P:=by
 have e:icast ℚ (-P) = - icast ℚ P:=by ext;simp [icast_apply]
 rw [zHeight,e,rowHt_neg,zHeight]
lemma zHeight_add:zHeight (P+Q)≤max (zHeight P) (zHeight Q)+1:=by
 have e:icast ℚ (P+Q)=icast ℚ P+icast ℚ Q:=by ext;simp [icast_apply]
 rw [zHeight,e]
 exact rowHt_add ..
lemma zHeight_zero:zHeight (0:Matrix S S ℤ)=0:=by
 have e:icast ℚ (0:Matrix S S ℤ)=0:=by ext;simp [icast_apply]
 rw [zHeight,e,rowHt_zero]
lemma zHeight_one [DecidableEq S]:zHeight (1:Matrix S S ℤ)=0:=by
 rw [zHeight,icast_one,rowHt_one]
end
section
variable [Fintype S]
lemma zHeight_mul (P Q:Matrix S S ℤ) :
   zHeight (P*Q)≤zHeight P+zHeight Q:=by
 rw [zHeight,icast_mul]
 exact rowHt_mul ..
lemma zHeight_le {P:Matrix S S ℤ} {r:ℝ} :
   zHeight P≤r↔0≤r ∧ ∀ i,(∑ j,|(P i j:ℝ)|)≤exp r:=by
 simp [zHeight,rowHt_le,icast_apply]
lemma icast_zHeight (K:Type*) [Field K] [NumberField K] (P:Matrix S S ℤ) :
   rowHt (icast K P)=zHeight P:=
 eq_of_forall_ge_iff (fun r=> by simp [zHeight_le,rowHt_le,icast_apply])
lemma zHeight_le_of_entry {P:Matrix S S ℤ} {r:ℝ} (hr:0≤r)
   (h:∀ i j,|(P i j:ℝ)| ≤ exp r) :
   zHeight P≤r+log (Fintype.card S):=by
 cases isEmpty_or_nonempty S
 · simpa [zHeight_le]
 have hc:(1:ℝ)≤Fintype.card S:=by exact_mod_cast Fintype.card_pos
 refine zHeight_le.mpr ⟨add_nonneg hr (log_nonneg hc),fun i=> ?_⟩
 apply (Finset.sum_le_sum (fun j _=> h i j)).trans
 rw [exp_add,exp_log (by positivity),mul_comm]
 simp
lemma zHeight_vary [Fintype A] (x:Port S A) (M:S → Matrix A A ℤ)
   {r:ℝ} (hr:0≤r) (h:∀ s,zHeight (M s)≤r) :
   zHeight (x.vary M)≤r:=by
 refine zHeight_le.mpr ⟨hr,fun s=> le_trans (le_of_eq ?_) ((zHeight_le.mp (h s)).2 (x.get s))⟩
 symm
 refine Fintype.sum_of_injective _ (x.put_injective s) _ _ ?_ ?_
 · intro t ht
   rw [x.vary_of_not M (fun h'=> ht ⟨_,h'⟩),Int.cast_zero,abs_zero]
 · intro a;rw [x.vary_put]
lemma zHeight_infM [Fintype A] (x:Port S A) (P:Matrix A A ℤ) :
   zHeight (x.infM P)≤zHeight P:=
 zHeight_vary _ _ (zHeight_nonneg _) (fun _=> le_rfl)
end
lemma integral_icast (K:Type*) [Field K] (P:Matrix S S ℤ) :
   Integral (icast K P):=by
 intro i j
 rw [icast_apply]
 exact isIntegral_algebraMap
private lemma zh_aux {m:ℕ} {P:Matrix (Fin m) (Fin m) ℤ} (r:ℝ) (hr:0≤r)
   (h:∀ i j,|(P i j:ℝ)| ≤ exp r) :
   zHeight P≤r+m:=by
 refine (zHeight_le_of_entry hr h).trans ?_
 rw [Fintype.card_fin]
 gcongr
 cases m with
 | zero=> simp
 | succ n=> exact log_le_self (by positivity)
lemma zHeight_diffM (m:ℕ):zHeight (diffM m)≤2*m:=
 (zh_aux m (by positivity) abs_diffM_le).trans_eq (by ring)
lemma zHeight_pasM (m:ℕ):zHeight (pasM m)≤3*m:=by
 apply (zh_aux ((m:ℝ)*(2+0)) (by positivity) _).trans_eq
 · ring
 intro i j
 exact abs_binM_le le_rfl (fun i:Fin m=> i) i (by simp) j
lemma zHeight_shiftM {m:ℕ} {t:ℤ} {s:ℝ} (hs:0≤s)
   (ht:|(t:ℝ)| ≤ m*exp s) :
   zHeight (shiftM m t)≤m*(6+s):=by
 apply (zh_aux (m*(4+(s+1))) (by positivity) _).trans_eq
 · ring
 intro i j
 refine abs_interpM_le (by positivity) _ i ?_ j
 push_cast
 apply (abs_add_le ..).trans
 rw [abs_of_nonneg (by positivity:(0:ℝ)≤(i:ℕ)),exp_add]
 apply (add_le_add (show ((i:ℕ):ℝ)≤m by exact_mod_cast i.isLt.le) ht).trans
 rw [← mul_one_add]
 gcongr
 nlinarith [one_le_exp hs,add_one_le_exp 1]
end Pas
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Board.Matrix
section
noncomputable section
namespace Pas
open NSA
variable {S:Obj.{0}} {m:(fixed ℕ)}
def zHt (P:zMat S):(fixed ℝ):=(by refine (im (ad (ad start S) P) _).pick ?_;rintro ⟨⟨_,S⟩,P⟩;exact zHeight P)
def zPas (m:(fixed ℕ)):zMat (HFin m):=(by refine (im (ad start m) _).pick ?_;rintro ⟨_,m⟩;exact pasM m)
def zDiff (m:(fixed ℕ)):zMat (HFin m):=(by refine (im (ad start m) _).pick ?_;rintro ⟨_,m⟩;exact diffM m)
def zShift (m:(fixed ℕ)) (z:(fixed ℤ)):zMat (HFin m):=(by refine (im (ad (ad start m) z) _).pick ?_;rintro ⟨⟨_,m⟩,z⟩;exact shiftM m z)
def hpShift (x:HP S (HFin m)) (z:(Arr S (fixed ℤ))):zMat S:=
 (by refine (im (ad (ad (ad (ad start S) m) x) z) _).pick ?_;rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,z⟩;exact x.vary (fun s=> shiftM m (z s)))
def hpNode (x:HP S (HFin m)):(Arr S (fixed ℤ)):=
 (by refine (im (ad (ad (ad start S) m) x) _).pick ?_;rintro ⟨⟨⟨_,S⟩,m⟩,x⟩;exact fun s=> x.get s)
def hpHalf (x:HP S (HFin (2*m))):HP S (HFin m):=
 hpSub x (by refine (im (ad start m) _).pick ?_;rintro ⟨_,m⟩;exact Port.half m)
def hpCoin (x:HP S (HFin (2*m))):HP S (fixed Bool):=
 hpSub x (by refine (im (ad start m) _).pick ?_;rintro ⟨_,m⟩;exact Port.coin m)
lemma zHt_nonneg (P:zMat S):0≤zHt P:=by
 refine (ask (ad (ad start S) P) _).use ?_;rintro ⟨⟨_,S⟩,P⟩
 exact zHeight_nonneg P
lemma hpCoin_orth_half (x:HP S (HFin (2*m))) :
   hpOrth (hpCoin x) (hpHalf x):=by
 refine (ask (ad (ad (ad start S) m) x) _).use ?_;rintro ⟨⟨⟨_,S⟩,m⟩,x⟩
 exact (Port.coin_orth_half m).inside x
variable [HIdx S]
lemma zHt_zero:zHt (0:zMat S)=0:=by
 have h:HFinite S:=inferInstance
 revert h;refine (ask (ad start S) _).use ?_;rintro ⟨_,S⟩ h;letI:=h
 exact zHeight_zero
lemma zHt_one:zHt (1:zMat S)=0:=by
 have h:HFinite S:=inferInstance
 revert h;refine (ask (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨_,S⟩,fiS⟩,deS⟩ h;letI:=fiS;letI:=deS;letI:=h
 exact zHeight_one
lemma zHt_neg (P:zMat S):zHt (-P)=zHt P:=by
 have h:HFinite S:=inferInstance
 revert h;refine (ask (ad (ad start S) P) _).use ?_;rintro ⟨⟨_,S⟩,P⟩ h;letI:=h
 exact zHeight_neg P
lemma zHt_add (P Q:zMat S):zHt (P+Q)≤max (zHt P) (zHt Q)+1:=by
 have h:HFinite S:=inferInstance
 revert h;refine (ask (ad (ad (ad start S) P) Q) _).use ?_;rintro ⟨⟨⟨_,S⟩,P⟩,Q⟩ h;letI:=h
 exact zHeight_add P Q
lemma zHt_mul (P Q:zMat S):zHt (P*Q)≤zHt P+zHt Q:=by
 refine (ask (ad (ad (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) P) Q) _).use ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,fiS⟩,deS⟩,P⟩,Q⟩;letI:=fiS;letI:=deS
 exact zHeight_mul P Q
lemma zHt_hpShift (x:HP S (HFin m)) (z:(Arr S (fixed ℤ))) {u:(fixed ℝ)}
   (hu:0≤u) (hz:∀ s,|(z s:(fixed ℝ))| ≤ m*hexp u) :
   zHt (hpShift x z)≤m*(6+u):=by
 have h:HFinite S:=inferInstance
 revert hu hz;revert h;refine (ask (ad (ad (ad (ad (ad start S) m) x) z) u) _).use ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,m⟩,x⟩,z⟩,u⟩ h hu hz;letI:=h
 let:=Fintype.ofFinite S
 exact zHeight_vary _ _ (by positivity) (fun s=> zHeight_shiftM hu (hz s))
set_option maxHeartbeats 1100000 in
lemma hpShift_add (x:HP S (HFin m)) (z w:(Arr S (fixed ℤ)))
   (hw:hpFree x w) :
   hpShift x (z+w)=hpShift x z*hpShift x w:=by
 let v:Arr S (fixed ℤ):=by
   refine (im (ad (ad (ad start S) z) w) _).pick ?_
   rintro ⟨⟨⟨_,S⟩,z⟩,w⟩;exact z+w
 have a:z+w=v:=by
   apply arr_ext;intro i
   rw [Arr.add_apply]
   refine (ask (ad (ad (ad (ad start S) z) w) i) _).use ?_
   rintro ⟨⟨⟨⟨_,S⟩,z⟩,w⟩,i⟩;rfl
 rw [a]
 revert hw;refine (ask (ad (ad (ad (ad (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) m) x) z) w) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,fiS⟩,deS⟩,m⟩,x⟩,z⟩,w⟩ hw;letI:=fiS;letI:=deS
 simp only [Pi.add_apply,shiftM_add]
 exact x.vary_mul _ _ (hw.map _)
lemma hpShift_zero (x:HP S (HFin m)):hpShift x 0=1:=by
 refine (ask (ad (ad (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) m) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,fiS⟩,deS⟩,m⟩,x⟩;letI:=fiS;letI:=deS
 simp only [Pi.zero_apply,shiftM_zero]
 exact x.vary_one
omit [HIdx S] in
lemma hpShift_const (x:HP S (HFin m)) (z:(fixed ℤ)) :
   hpShift x (iconst S z)=hpInf x (zShift m z):=by
 refine (ask (ad (ad (ad (ad start S) m) x) z) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,z⟩;rfl
end Pas
end
end

-- OAI.NumberTheory.RankCircuits.Pas.Block.Inside
section
noncomputable section
namespace Square.NF
open Pas NSA
variable (k:NF) {S I:Obj.{0}}
def bundle (A:(Arr S (k.mat I I))) :
   k.mat ((ProdObj S I)) ((ProdObj S I)):=(by refine (im (ad (ad (ad (ad start k) S) I) A) _).pick ?_;rintro ⟨⟨⟨⟨_,k⟩,S⟩,I⟩,A⟩;exact Pas.bundle A)
variable (I)
def strand (P:k.mat S S):k.mat ((ProdObj S I)) ((ProdObj S I)):=
 (by refine (im (ad (ad (ad (ad start k) S) I) P) _).pick ?_;rintro ⟨⟨⟨⟨_,k⟩,S⟩,I⟩,P⟩;exact Pas.strand I P)
def hawser (P:zMat S):k.mat ((ProdObj S I)) ((ProdObj S I)):=
 k.strand I (by refine (im (ad (ad (ad start k) S) P) _).pick ?_;rintro ⟨⟨⟨_,k⟩,S⟩,P⟩;exact icast k.K P)
lemma strand_add (P Q:k.mat S S) :
   k.strand I (P+Q)=k.strand I P+k.strand I Q:=by
 refine (ask (ad (ad (ad (ad (ad start k) S) I) P) Q) _).use ?_;rintro ⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,P⟩,Q⟩
 exact Pas.strand_add ..

lemma strand_one:k.strand I (1:k.mat S S)=1:=by
 refine (ask (ad (ad (ad start k) S) I) _).use ?_;rintro ⟨⟨⟨_,k⟩,S⟩,I⟩
 classical
 convert Pas.strand_one I (S:=S)

set_option maxHeartbeats 1100000 in
lemma strand_mul [HFinite S] [i:HFinite I] (P Q:k.mat S S) :
   k.strand I (P*Q)=k.strand I P*k.strand I Q:=by
 have finS:HFinite S:=inferInstance
 refine (prodAsk ((liftC ((ask (ad (ad (ad (ad (ad start k) S) I) P) Q) (HFinite S)).keep finS) (HFinite I)).keep i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,P⟩,Q⟩,finS⟩,i⟩;letI:=finS;letI:=i
 let:=Fintype.ofFinite I
 let:=Fintype.ofFinite S
 convert Pas.strand_mul I P Q

private lemma imul23 {T:Type} (R:Type) [Ring R] (P Q:Matrix T T ℤ) (a b:Fintype T) :
    icast R (letI:=a; P*Q)=(letI:=b; icast R P*icast R Q):=by
 obtain rfl:a=b:=Subsingleton.elim .. 
 letI:=a
 exact icast_mul R P Q
set_option maxHeartbeats 1100000 in
lemma hawser_add (P Q:zMat S) :
   k.hawser I (P+Q)=k.hawser I P+k.hawser I Q:=by
 rw [hawser,hawser,hawser,← strand_add]
 congr 1
 refine (ask (ad (ad (ad (ad start k) S) P) Q) _).use ?_
 rintro ⟨⟨⟨⟨_,k⟩,S⟩,P⟩,Q⟩
 change icast k.K (P+Q)=icast k.K P+icast k.K Q
 ext;simp [icast_apply]
set_option maxHeartbeats 1100000 in
lemma hawser_one [HIdx S]:k.hawser I (1:zMat S)=1:=by
 rw [hawser,← strand_one k (S:=S) I]
 congr 1
 refine (askM (ad (ad (ad (ad start k) S) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
 rintro ⟨⟨⟨⟨_,k⟩,S⟩,fiS⟩,deS⟩
 letI:Fintype S:=fiS;letI:DecidableEq S:=deS
 convert icast_one k.K (ι:=S)
set_option maxHeartbeats 1100000 in
lemma hawser_mul [HIdx S] [HFinite I] (P Q:zMat S) :
   k.hawser I (P*Q)=k.hawser I P*k.hawser I Q:=by
 rw [hawser,hawser,hawser,← strand_mul]
 congr 1
 have f:HFinite S:=inferInstance
 refine (liftC ((ask (ad (ad (ad (ad (ad (ad start k) S) (idxFin (I:=S))) (idxDec (I:=S))) P) Q) (HFinite S)).keep f) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,k⟩,S⟩,fiS⟩,deS⟩,P⟩,Q⟩,f⟩
 letI:Fintype S:=fiS;letI:DecidableEq S:=deS
 exact imul23 k.K P Q fiS (@Fintype.ofFinite S f)
lemma hawser_ok (P:zMat S):OK (k.hawser I P):=by
 refine (ask (ad (ad (ad (ad start k) S) I) P) _).use ?_;rintro ⟨⟨⟨⟨_,k⟩,S⟩,I⟩,P⟩
 exact integral_strand _ (integral_icast _ _)
lemma hawser_ht [s:HFinite S] [i:HFinite I] (P:zMat S) :
   ht (k.hawser I P)≤zHt P:=by
 have a:=s;have b:=i;revert a b;refine (ask (ad (ad (ad (ad start k) S) I) P) _).use ?_;rintro ⟨⟨⟨⟨_,k⟩,S⟩,I⟩,P⟩ s i;letI:=s;letI:=i
 let:=Fintype.ofFinite S
 exact (rowHt_strand ..).trans_eq (icast_zHeight ..)
private abbrev prodSlide23 (S I:Type) [Fintype S] [Fintype I]:Fintype (S × I):=inferInstance
private lemma slide23 {S I K:Type} [Field K] [Fintype S] [Fintype I]
   (P:Matrix S S ℤ) (A B:S→Matrix I I K) [d:Fintype (S × I)]
   (h:∀ i j,P i j≠0 → A j=B i) :
   Pas.strand I (icast K P)*Pas.bundle A=Pas.bundle B*Pas.strand I (icast K P):=by
 have e:d=prodSlide23 S I:=Subsingleton.elim ..
 subst d
 refine Pas.strand_slide _ _ _ ?_
 intro i j he;apply h;contrapose! he;simp [icast_apply,he]
set_option maxHeartbeats 1100000 in
lemma hawser_slide [s:HFinite S] [i:HFinite I]
   (P:zMat S) (A B:(Arr S (k.mat I I)))
   (h:∀ i j,P i j≠0 → A j=B i) :
   k.hawser I P*k.bundle A=k.bundle B*k.hawser I P:=by
 have g:pred (ad (ad (ad (ad (ad (ad start k) S) I) P) A) B)
   (by rintro ⟨⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,P⟩,A⟩,B⟩;exact ∀ i j,P i j≠0 → A j=B i):=by
   revert h
   refine (askM (ad (ad (ad (ad (ad (ad start k) S) I) P) A) B) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,P⟩,A⟩,B⟩ h;exact h
 revert g
 refine (prodAsk ((liftC ((ask (ad (ad (ad (ad (ad (ad start k) S) I) P) A) B) (HFinite S)).keep s) (HFinite I)).keep i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,P⟩,A⟩,B⟩,s⟩,i⟩ h;letI:=s;letI:=i
 let:=Fintype.ofFinite I
 let:=Fintype.ofFinite S
 exact slide23 (d:=Fintype.ofFinite (S × I)) P A B h
end Square.NF
end
end

-- OAI.NumberTheory.RankCircuits.Grid.ClearBlock
section
noncomputable section
namespace Square
open NSA
section
variable {K:Type*} [Field K] [NumberField K]
variable {S I:Type*} [Finite S] [Finite I] {b:K} {r:ℝ}
lemma clear_bundle [Nonempty S] {A:S → Matrix I I K}
   (h:∀ s,Clear (A s) b r) :
   Clear (Pas.bundle A) b r:=by
 have e:b•Pas.bundle A=Pas.bundle (fun s=> b•A s):=by
   classical
   ext i j;simp only [Matrix.smul_apply,Pas.bundle_apply]
   split <;> simp
 have g:=h (Classical.arbitrary S)
 exact ⟨g.ne,g.whole,e.symm ▸ Pas.integral_bundle (fun s=> (h s).integral),
   g.house,e.symm ▸ Pas.rowHt_bundle g.nonneg (fun s=> (h s).row)⟩
variable (I)
lemma Clear.strand {A:Matrix S S K} (h:Clear A b r) :
   Clear (Pas.strand I A) b r:=by
 have e:b•Pas.strand I A=Pas.strand I (b•A):=by
   classical
   ext i j;simp only [Matrix.smul_apply,Pas.strand_apply]
   split <;> simp
 exact ⟨h.ne,h.whole,e.symm ▸ Pas.integral_strand _ h.integral,h.house,
   e.symm ▸ (Pas.rowHt_strand ..).trans h.row⟩
end
namespace NF
variable {k:NF} {S I:Obj.{0}} [s:HFinite S] [i:HFinite I] {b:k.K} {r:(fixed ℝ)}
lemma clears_bundle [w:Nonempty S] {A:(Arr S (k.mat I I))}
   (h:∀ a,Clears (A a) b r) :
   Clears (k.bundle A) b r:=by have a:=s;have d:=i;have e:=w;revert h;revert a d e;refine (ask (ad (ad (ad (ad (ad (ad start k) S) I) b) r) A) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,b⟩,r⟩,A⟩ s i w h;letI:=s;letI:=i;letI:=w;exact clear_bundle h
variable (I)
lemma Clears.strand {A:k.mat S S} (h:Clears A b r) :
   Clears (k.strand I A) b r:=by have a:=s;have d:=i;revert h;revert a d;refine (ask (ad (ad (ad (ad (ad (ad start k) S) I) b) r) A) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,b⟩,r⟩,A⟩ s i h;letI:=s;letI:=i;exact h.strand _
end NF
end Square
end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Bill
section
noncomputable section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square
variable (E:Env)
def groupOrder:(fixed ℕ):=hcard (Sensor E)
lemma groupOrder_log :
   hlog (groupOrder E)=std ((E.r+2:ℕ):ℝ)*(2*hlog (master E)):=by
 refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩
 change Real.log (Nat.card (Keys.Board uJob):ℝ)=((E.r+2:ℕ):ℝ)*(2*Real.log uJob.d)
 rw [Nat.card_eq_fintype_card,Keys.board_card]
 simp [Real.log_pow]
lemma groupOrder_pos:0<groupOrder E:=by
 refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩;exact Nat.card_pos
lemma groupOrder_cost:0≤hlog (groupOrder E):=by
 have p:=groupOrder_pos E
 revert p;refine (ask (ad start (groupOrder E)) _).use ?_;rintro ⟨_,goE⟩ p;exact Real.log_nonneg (by exact_mod_cast p)
def denom:(fixed ℕ):=groupOrder E*purge E watchN
def bill:(field E).K:=(field E).nn (denom E)
def fee:(fixed ℝ):=2*hlog (groupOrder E)+apron E watchN
lemma denom_pos:0<denom E:=by
 have p:=groupOrder_pos E
 revert p;refine (ask (ad (ad start (groupOrder E)) watchN) _).use ?_;rintro ⟨⟨_,goE⟩,watchN⟩ p;exact Nat.mul_pos p (E.purge_pos _)
lemma fee_size:0≤fee E∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (fee E) (Q 211):=by
 refine ⟨add_nonneg (mul_nonneg zero_le_two (groupOrder_cost E)) (apron_eq E watchN).1,?_⟩
 rw [fee,groupOrder_log,log_master,(apron_eq E watchN).2]
 have b:Bnd watchN 2:=bsmall (selfB 2)
 have d:Bnd (Q 210) (J^8):=(qB (show 200≤210 by decide)).power _
 have a:=(b.times ((bsmall (grow_std (((E.r+2:ℕ):ℝ)))).times
   (b.times (d.times (bsmall (primeLog_size E).2))))).plus
   ((selfB (Q 210)).times (bsmall (grow_std (E.apron 1))))
 intro h
 exact Q_gap (i:=210) (j:=211) (by decide) ((Grow.weaken h).trans a)
lemma denom_bill:0≤hlog (denom E)∧hlog (denom E)≤fee E:=by
 have he:hlog (denom E)=hlog (groupOrder E)+hlog (purge E watchN):=by
   have p:=groupOrder_pos E
   revert p;refine (ask (ad (ad start (groupOrder E)) watchN) _).use ?_;rintro ⟨⟨_,goE⟩,watchN⟩ p
   rw [Nat.cast_mul,Real.log_mul (by positivity)
     (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (E.purge_pos _)))]
 rw [he,fee]
 exact ⟨add_nonneg (groupOrder_cost E) (purge_log _ _).1,add_le_add (by linarith only [groupOrder_cost E]) (purge_log _ _).2⟩
lemma bill_whole:NF.Whole (bill E):=by refine (ask (ad (ad start (job E)) (denom E)) _).use ?_;rintro ⟨⟨_,uJob⟩,denE⟩;exact isIntegral_natCast _
lemma bill_home:0≤NF.home (bill E)∧NF.home (bill E)≤fee E:=by
 refine ⟨?_,le_trans ?_ (denom_bill E).2⟩
 · refine (ask (ad (ad start (job E)) (denom E)) _).use ?_;rintro ⟨⟨_,uJob⟩,denE⟩;exact house_nonneg _
 · have p:=denom_pos E
   revert p;refine (ask (ad (ad start (job E)) (denom E)) _).use ?_;rintro ⟨⟨_,uJob⟩,denE⟩ p
   refine house_le.mpr ⟨Real.log_nonneg (by exact_mod_cast p),fun σ=> ?_⟩
   rw [map_natCast,Complex.norm_natCast,Real.exp_log (by positivity)]
namespace Console
variable {E} {L:Obj.{0}} (A:Console E L)
private lemma standardClear23 (j:Job E) {M:Type} [Finite M] (A:Keys.Action j M)
   (u:Keys.Board j→j.K) {n:ℕ} {t:ℝ} (g:0≤t) (w:∀ p,j.Ward n t (u p)) :
   Clear (Keys.mat A u) (↑(Nat.card (Keys.Board j)*E.purge n)) 
     (2*Real.log (Nat.card (Keys.Board j))+E.apron n+t):=by
 classical
 letI:=Fintype.ofFinite M
 have m:=(Keys.spec A).ward_clear g w
 rw [Keys.spec_mat] at m
 rw [Nat.card_eq_fintype_card]
 exact m
lemma mat_clear [f:HFinite L] {u:Wave E} {r} (h:Watch r u) :
   NF.Clears (A.mat u) (bill E) (fee E+pencilWidth*r):=by
 have g:0≤pencilWidth*r:=mul_nonneg (by exact (Q_pos _).le) h.nonneg
 have uWard:=h.2
 have fin:HFinite L:=f
 revert fin g uWard
 refine (ask (ad (ad (ad (ad (ad (ad (ad start (job E)) L) A) u) r) pencilWidth) watchN) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,j⟩,L⟩,A⟩,u⟩,r⟩,pw⟩,n⟩ g w fin
 letI:Finite L:=fin
 exact standardClear23 j A u g w
variable {C:Obj.{0}}
def mats (u:(Arr C (Wave E))):(Arr C ((field E).mat L L)):=
 (by refine (im (ad (ad (ad (ad (ad start (job E)) L) C) A) u) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,uJob⟩,L⟩,C⟩,A⟩,u⟩;exact fun c=> Keys.mat A (u c))
lemma mats_apply (u:(Arr C (Wave E))) (c:C):A.mats u c=A.mat (u c):=by
 refine (ask (ad (ad (ad (ad (ad (ad start (job E)) L) C) A) u) c) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,uJob⟩,L⟩,C⟩,A⟩,u⟩,c⟩;rfl
lemma cast_bundle (u:(Arr C (Wave E))) :
   A.cast u=(field E).bundle (A.mats u):=by refine (ask (ad (ad (ad (ad (ad start (job E)) L) C) A) u) _).use ?_;rintro ⟨⟨⟨⟨⟨_,uJob⟩,L⟩,C⟩,A⟩,u⟩;rfl
variable [HFinite L] [HFinite C]
lemma cast_hawser {u v:(Arr C (Wave E))} {P:Pas.zMat C}
   (h:∀ i j,P i j≠0 → u j=v i) :
   (field E).hawser L P*A.cast u=A.cast v*(field E).hawser L P:=by
 rw [cast_bundle,cast_bundle]
 apply NF.hawser_slide
 intro i j he
 rw [mats_apply,mats_apply,h i j he]
lemma cast_clear [Nonempty C] {u:(Arr C (Wave E))} {r} (h:∀ i,Watch r (u i)) :
   NF.Clears (A.cast u) (bill E) (fee E+pencilWidth*r):=by
 rw [cast_bundle]
 apply NF.clears_bundle
 intro i
 rw [mats_apply]
 exact A.mat_clear (h i)
end Console
end Igneous.Freeze
end
end

-- OAI.NumberTheory.RankCircuits.Grid.Adelic
section
noncomputable section
namespace Square
open NSA
lemma adelicCost_nonneg (K:Type) [Field K] [NumberField K] :
   0≤adelicCost K:=add_nonneg (by positivity) (rdLog_nonneg K)
lemma rowPrice_scalar_le [PlaceAPI]
   (I:Type) [Finite I] [DecidableEq I]
   {K:Type} [Field K] [NumberField K] (x:K) :
   rowPrice (x•(1:Matrix I I K))≤ht x+adelicCost K:=by
 obtain ⟨a,b,ne,eq,r,s⟩:=exists_num_den x
 have h:=add_nonneg (ht_nonneg x) (adelicCost_nonneg K)
 apply Clear.rowPrice_le (b:=(b:K))
 refine ⟨?_,b.prop,?_,?_,?_⟩
 · exact fun hh=> ne (Subtype.ext hh)
 · rw [← mul_smul,← eq]
   exact integral_one.smul a.prop
 · exact house_le.mpr ⟨h,s⟩
 · rw [← mul_smul,← eq]
   apply (rowHt_smul _ _).trans
   rw [rowHt_one,add_zero]
   exact house_le.mpr ⟨h,r⟩
namespace NF
variable {k:NF}
def weil (x:k.K):(fixed ℝ):=(by refine (im (ad (ad start k) x) _).pick ?_;rintro ⟨⟨_,k⟩,x⟩;exact OAI.NumberTheory.RankCircuits.ht x)
def adelic (k:NF):(fixed ℝ):=(by refine (im (ad start k) _).pick ?_;rintro ⟨_,k⟩;exact adelicCost k.K)
lemma adelic_eq:k.adelic=100*(1+hlog k.dg)^2+k.rd:=by
 refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩;rfl
lemma weil_nonneg (x:k.K):0≤weil x:=by refine (ask (ad (ad start k) x) _).use ?_;rintro ⟨⟨_,k⟩,x⟩;exact ht_nonneg x
lemma weil_zero:weil (0:k.K)=0:=by refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩;exact ht_zero
lemma weil_one:weil (1:k.K)=0:=by refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩;exact ht_one
lemma weil_neg (x:k.K):weil (-x)=weil x:=by refine (ask (ad (ad start k) x) _).use ?_;rintro ⟨⟨_,k⟩,x⟩;exact ht_neg x
lemma weil_inv (x:k.K):weil x⁻¹=weil x:=by refine (ask (ad (ad start k) x) _).use ?_;rintro ⟨⟨_,k⟩,x⟩;exact ht_inv x
lemma weil_mul_le (x y:k.K):weil (x*y)≤weil x+weil y:=by
 refine (ask (ad (ad (ad start k) x) y) _).use ?_;rintro ⟨⟨⟨_,k⟩,x⟩,y⟩;exact ht_mul_le x y
lemma weil_div_le (x y:k.K):weil (x/y)≤weil x+weil y:=by
 refine (ask (ad (ad (ad start k) x) y) _).use ?_;rintro ⟨⟨⟨_,k⟩,x⟩,y⟩;exact ht_div_le x y
lemma weil_add_le (x y:k.K):weil (x+y)≤weil x+weil y+1:=by
 refine (ask (ad (ad (ad start k) x) y) _).use ?_;rintro ⟨⟨⟨_,k⟩,x⟩,y⟩
 refine (ht_add_le x y).trans (add_le_add le_rfl ?_)
 rw [show (1:ℝ)=2-1 by norm_num];exact Real.log_le_sub_one_of_pos (x:=2) (by norm_num)
end NF
open Growth
namespace Params
variable [PlaceAPI] (z:Params) (x:z.k.K)
lemma price_scalar_le_weil_add :
   z.price (z.scalar x)≤(NF.weil x+z.k.adelic)/z.n:=by
 unfold price
 refine div_le_div_of_nonneg_right ?_ (by exact z.on_n.1.le)
 have f:=z.finite
 revert f;refine (ask (ad (ad (ad start z.k) z.L) x) _).use ?_;rintro ⟨⟨⟨_,zK⟩,zL⟩,x⟩ f
 let:=f
 classical
 exact rowPrice_scalar_le _ _
lemma price_scalar_le_weil :
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.v) (z.price (z.scalar x)) (NF.weil x/z.n):=by
 have h:=z.price_scalar_le_weil_add x
 rw [add_div] at h
 have ur:z.u≤z.r:=le_of_not_ge fun e =>
   z.gaps.2.1 (z.gaps.2.2.2.1.mono e)
 have ug:=ur.trans (z.on_h.2.le.trans z.on_G.2.1.le)
 have m:z.G.Mod z.k.adelic:=by
   rw [NF.adelic_eq]
   refine Scale.Mod.mono ?_ ug
   exact (Scale.Mod.mul (show z.u.Mod 100 from Igneous.smallNat z.u.v 100)
     (((z.u.mod_one).add z.fits.log_dg).pow 2)).add z.fits.rd
 have p:=z.on_n.1
 have n:1≤(z.T:(fixed ℝ)):=by
   have b:=Growth.Much.abs_lt z.bounds.1
   rw [abs_one,abs_of_nonneg (trop_hnatCast _)] at b
   exact b.le
 let a:=z.price (z.scalar x) - NF.weil x/z.n
 have f:a≤z.k.adelic/z.n:=sub_le_iff_le_add'.mpr h
 by_cases d:a≤0
 · change z.G.Tiny (max a 0)
   rw [max_eq_right d];exact z.G.tiny_zero
 have r:=lt_of_not_ge d
 change z.G.Tiny (max a 0)
 rw [max_eq_left r.le]
 intro k
 obtain ⟨j,hj⟩:=k
 rw [abs_one,abs_of_pos r] at hj
 have q:=hj.trans (mul_le_mul_of_nonneg_left f (pow_nonneg (scale_pos _).le _))
 rw [←mul_div_assoc,le_div_iff₀ p,one_mul] at q
 have b:Igneous.Bnd z.G.v (z.n:(fixed ℝ)):=
   Igneous.Bnd.down ((Igneous.Bnd.power (Grow.scale_self z.G.v) j).times m) p.le q
 exact z.on_n.2 ((Scale.Mod.mono b z.sharp_ge).trans (Igneous.bn zero_le_one (one_le_pow₀ n)))
end Params
end Square
end
end
-- OAI.NumberTheory.RankCircuits.Freeze.Thin
section
noncomputable section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square
variable {E:Env}
namespace Surf
private lemma f_add_assoc {k:NF} (x y z:k.K):(x+y)+z=x+(y+z):=by
 refine (ask (ad (ad (ad (ad start k) x) y) z) _).use ?_
 rintro ⟨⟨⟨⟨_,k⟩,x⟩,y⟩,z⟩;exact add_assoc x y z
private lemma f_add_comm {k:NF} (x y:k.K):x+y=y+x:=by
 refine (ask (ad (ad (ad start k) x) y) _).use ?_
 rintro ⟨⟨⟨_,k⟩,x⟩,y⟩;exact add_comm x y
private lemma f_add_zero {k:NF} (x:k.K):x+0=x:=by
 refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩;exact add_zero x
private lemma f_zero_add {k:NF} (x:k.K):0+x=x:=by
 refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩;exact zero_add x
private lemma f_mul_assoc {k:NF} (x y z:k.K):(x*y)*z=x*(y*z):=by
 refine (ask (ad (ad (ad (ad start k) x) y) z) _).use ?_
 rintro ⟨⟨⟨⟨_,k⟩,x⟩,y⟩,z⟩;exact mul_assoc x y z
private lemma f_mul_comm {k:NF} (x y:k.K):x*y=y*x:=by
 refine (ask (ad (ad (ad start k) x) y) _).use ?_
 rintro ⟨⟨⟨_,k⟩,x⟩,y⟩;exact mul_comm x y
private lemma f_one_mul {k:NF} (x:k.K):1*x=x:=by
 refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩;exact one_mul x
private lemma f_mul_one {k:NF} (x:k.K):x*1=x:=by
 refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩;exact mul_one x
scoped instance:AddCommMonoid (Wave E):={ add_assoc x y z:=by apply arr_ext;intro i;simp only [NF.row_add];exact f_add_assoc _ _ _, add_comm x y:=by apply arr_ext;intro i;simp only [NF.row_add];exact f_add_comm _ _, add_zero x:=by apply arr_ext;intro i;simp only [NF.row_add,NF.row_zero];exact f_add_zero _, zero_add x:=by apply arr_ext;intro i;simp only [NF.row_add,NF.row_zero];exact f_zero_add _, nsmul:=nsmulRec}
scoped instance:CommMonoid (Wave E) where
 mul_assoc x y z:=by
   apply arr_ext;intro i;simp only [NF.row_mul];exact f_mul_assoc _ _ _
 mul_comm x y:=by
   apply arr_ext;intro i;simp only [NF.row_mul];exact f_mul_comm _ _
 one_mul x:=by
   apply arr_ext;intro i;simp only [NF.row_mul,NF.row_one];exact f_one_mul _
 mul_one x:=by
   apply arr_ext;intro i;simp only [NF.row_mul,NF.row_one];exact f_mul_one _
 npow k a:=(by refine (im (ad (ad start (job E)) a) _).pick ?_;rintro ⟨⟨_,uJob⟩,a⟩;exact a^k)
 npow_zero a:=by
   refine (ask (ad (ad start (job E)) a) _).use ?_
   rintro ⟨⟨_,uJob⟩,a⟩;exact pow_zero a
 npow_succ k a:=by
   apply arr_ext;intro i;rw [NF.row_mul]
   refine (ask (ad (ad (ad start (job E)) a) i) _).use ?_
   rintro ⟨⟨⟨_,uJob⟩,a⟩,i⟩;exact congrFun (pow_succ a k) i
end Surf
open scoped Surf
def foam (a:(field E).K):Wave E:=iconst _ a
lemma foam_zero:foam 0=(0:Wave E):=by refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩;rfl
lemma foam_one:foam 1=(1:Wave E):=by refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩;rfl
abbrev breeze:=Q 27000000
abbrev allot:=pencilWidth*breeze
def Light (a:(field E).K):Prop:=Growth.Grow (2) (NF.weil a) (allot)
inductive Thin:Wave E → Prop where
| watch {w r}:Watch r w → Growth.Grow (2) (r) (breeze) → Thin w
| salt {a}:Light a → Thin (foam a)
| add {w v}:Thin w → Thin v → Thin (w+v)
| mul {w v}:Thin w → Thin v → Thin (w*v)
variable {w v:Wave E} {a b:(field E).K}
lemma Light.zero:Light (E:=E) 0:=by unfold Light;rw [NF.weil_zero];exact Grow.zero _
lemma Light.one:Light (E:=E) 1:=by unfold Light;rw [NF.weil_one];exact Grow.zero _
lemma Light.mul (h:Light a) (g:Light b):Light (a*b):=(bn (NF.weil_nonneg _) (NF.weil_mul_le a b)).trans (Grow.add h g)
lemma Light.add (h:Light a) (g:Light b):Light (a+b):=(bn (NF.weil_nonneg _) (NF.weil_add_le a b)).trans ((Grow.add h g).add
     (bn zero_le_one (one_le_mul_of_one_le_of_one_le (qlow _) (qlow _))))
lemma Light.div (h:Light a) (g:Light b):Light (a/b):=(bn (NF.weil_nonneg _) (NF.weil_div_le a b)).trans (Grow.add h g)
lemma Thin.zero:Thin (0:Wave E):=foam_zero ▸ salt Light.zero
lemma Thin.one:Thin (1:Wave E):=foam_one ▸ salt Light.one
lemma Thin.pow (h:Thin w) (n:ℕ):Thin (w^n):=by
 induction n with
 | zero=> rw [pow_zero];exact one
 | succ n ih=> rw [pow_succ];exact ih.mul h
lemma Thin.sum {ι:Type*} {f:ι → Wave E} (h:∀ i,Thin (f i)) (s:Finset ι) :
   Thin (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction with
 | empty=> rw [Finset.sum_empty];exact zero
 | insert i s hi ih=> rw [Finset.sum_insert hi];exact (h i).add ih
open Divisor in
lemma ward_height {n t} (h:Ward E n t a) (pos:0≤t) :
   NF.weil a≤t+(n:(fixed ℝ))*std (1+2*(E.C:ℝ)^2):=by
 revert h pos;refine (ask (ad (ad (ad (ad start (job E)) n) t) a) _).use ?_;rintro ⟨⟨⟨⟨_,uJob⟩,n⟩,t⟩,a⟩ h pos
 refine (h.cost.ht_le ?_).trans ?_
 · exact add_nonneg ((map_zero arch).symm.le.trans (arch_mono pos))
     (nsmul_nonneg (Job.reserve_nonneg _) _)
 · rw [Job.floatCost,deg_add,deg_arch]
   refine add_le_add le_rfl ?_
   change degree _≤_
   rw [map_nsmul,nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_left (Job.reserve_deg _) (by positivity)
lemma Thin.light (h:Thin w) (p:Sensor E):Light (w p):=by
 induction h with
 | @watch w r hw hm =>
   have h:=ward_height (hw.2 p) (mul_nonneg (Q_pos _).le hw.nonneg)
   refine (bn (NF.weil_nonneg _) h).trans (Grow.add ((Grow.refl _).mul hm) ?_)
   have h0:(watchN:(fixed ℝ))≤pencilWidth:=Q_strictMono.monotone (show 210≤1000000000 by decide)
   exact (bn (Q_pos 210).le h0).mul ((grow_std _).trans (bn zero_le_one (qlow _)))
 | salt h=> rw [foam,iconst_apply];exact h
 | add _ _ ih jh=> rw [NF.row_add];exact ih.add jh
 | mul _ _ ih jh=> rw [NF.row_mul];exact ih.mul jh
structure Buoy (w:Wave E):Prop where
 thin:Thin w
 lit:Lit w
namespace Buoy
lemma one:Buoy (1:Wave E):=
 ⟨.one,by refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩;exact fun _=> one_ne_zero⟩
lemma mul (h:Buoy w) (g:Buoy v):Buoy (w*v):=by
 refine ⟨h.thin.mul g.thin,?_⟩
 intro p;rw [NF.row_mul]
 exact wave_nz (h.lit p) (g.lit p)
lemma pow (h:Buoy w) (n:ℕ):Buoy (w^n):=by
 induction n with
 | zero=> rw [pow_zero];exact one
 | succ n ih=> rw [pow_succ];exact ih.mul h
lemma prod {ι:Type*} {f:ι → Wave E} (h:∀ i,Buoy (f i)) (s:Finset ι) :
   Buoy (∏ i∈s,f i):=by
 classical
 induction s using Finset.induction with
 | empty=> rw [Finset.prod_empty];exact one
 | insert i s hi ih=> rw [Finset.prod_insert hi];exact (h i).mul ih
lemma watch {r} (h:Watch r w) (hm:Growth.Grow (2) (r) (breeze)):Buoy w:=⟨.watch h hm,h.lit⟩
lemma salt (h:Light a) (ha:a≠0):Buoy (foam a):=
 ⟨.salt h,by intro;rw [foam,iconst_apply];exact ha⟩
end Buoy
end Igneous.Freeze
end
end
end OAI.NumberTheory.RankCircuits
