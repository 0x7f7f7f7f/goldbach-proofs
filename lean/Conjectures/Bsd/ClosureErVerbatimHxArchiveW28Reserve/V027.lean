import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V026
import Mathlib.NumberTheory.Multiplicity
/- SPDX-License-Identifier: Apache-2.0
  Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
namespace OAI.NumberTheory.RankCircuits
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA (Hy Arr ProdObj)
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→PMuch
-- Unit OAI.NumberTheory.RankCircuits.EC.Localize
noncomputable section
namespace NSA.P743Read
open ShelfModel Transfer Transfer.Prog Filter
variable {A B:Type*} (F:A→Type*) (x:Hy A)
def test (p:∀ a,F a→Prop) (u:typeOf F x):Prop:=
 readProp _ (λ s:Ext F=>p s.1.2 s.2) (extend F x u)
lemma test_index (p:∀ a,F a→Prop) (f:∀ a,B→F a) (y:Hy B)
  (hp:∀ a b,p a (f a b)):test F x p (atIndex F x f y):=by
 have⟨j,a,b,h,k⟩:=pair_rep_hy x y
 have u:Rep j (atIndex F x f y) (λ i=>f (a i) (b i)):=
  rep_read _ (λ s:(Σ _:Root A,B)=>F s.1.2) (λ s=>f s.1.2 s.2)
   (env₂ x y) (typeOf F x) (fits _ _ _ _ _ _ (model₂ h k) (objRep F x h)) _ (model₂ h k)
 exact (tr_readProp _ (λ s:Ext F=>p s.1.2 s.2) (extend F x _) _
  (extModel h u)).mpr (.of_forall λ _=>hp _ _)
end NSA.P743Read
namespace NSA.P743Read
open ShelfModel Transfer Transfer.Prog Filter
variable {A B C D:Type*}
section
variable {R S:Type}
lemma fixedArrEq (R S:Type):Arr (fixed R) (fixed S)=fixed (R→S):=
 Rep.unique (rep_arr (rep_std .first R) (rep_std .first S)) (rep_std .first _)
def fixedArrow (f:Hy (R→S)):Arr (fixed R) (fixed S):=
 (fixedArrEq R S).symm ▸ f
end
lemma mapStd (f:A→B) (x:A):map f (std x)=std (f x):=
 Rep.unique (mapRep f (rep_std .first x)) (rep_std .first _)
lemma mapStd₂ (f:A→B→C) (x:A) (y:B):
  map₂ f (std x) (std y)=std (f x y):=
 Rep.unique (mapRep₂ f (rep_std .first x) (rep_std .first y)) (rep_std .first _)
lemma pairMap (f:A→B→C) (x:Hy A) (y:Hy B):
  map₂ f x y=map (λ p:A×B=>f p.1 p.2) (map₂ Prod.mk x y):=by
 have⟨j,a,b,h,k⟩:=pair_rep_hy x y
 exact Rep.unique (mapRep₂ f h k)
  (mapRep (λ p:A×B=>f p.1 p.2) (mapRep₂ Prod.mk h k))
lemma reps₃ (x:Hy A) (y:Hy B) (z:Hy C):
  ∃ j,∃ a:Sample→A,∃ b:Sample→B,∃ c:Sample→C,
   Rep j x a∧Rep j y b∧Rep j z c:=by
 have⟨j,a,b,h,k⟩:=pair_rep_hy x y
 have⟨r,c,m⟩:=(rep_std j C).exists_rep z
 exact⟨r.stage,_,_,c,h.reidx r,k.reidx r,m⟩
def env₃ (x:Hy A) (y:Hy B) (z:Hy C):=
 push _ (λ _=>C) (fixed C) (env₂ x y) z
lemma model₃ {j:Stage} {x:Hy A} {y:Hy B} {z:Hy C}
  {a:Sample→A} {b:Sample→B} {c:Sample→C}
  (h:Rep j x a) (k:Rep j y b) (l:Rep j z c):
  Models j (env₃ x y z) (λ i=>⟨⟨⟨(),a i⟩,b i⟩,c i⟩):=
 models_push _ (λ _=>C) (fixed C) (env₂ x y) z _ c (model₂ h k) l
abbrev Env₃ (A B C:Type*):=Σ _:(Σ _:(Σ _:Unit,A),B),C
def map₃ (f:A→B→C→D) (x:Hy A) (y:Hy B) (z:Hy C):Hy D:=
 read _ (λ _=>D) (λ p:Env₃ A B C=>f p.1.1.2 p.1.2 p.2)
  (env₃ x y z) (fixed D) (by
   have⟨j,a,b,c,ha,hb,hc⟩:=reps₃ x y z
   exact fits _ _ _ _ _ _ (model₃ ha hb hc) (rep_std j D))
set_option maxHeartbeats 1000000 in
lemma mapRep₃ {j:Stage} {x:Hy A} {y:Hy B} {z:Hy C}
  {a:Sample→A} {b:Sample→B} {c:Sample→C}
  (f:A→B→C→D) (h:Rep j x a) (k:Rep j y b) (l:Rep j z c):
  Rep j (map₃ f x y z) (λ i=>f (a i) (b i) (c i)):=
 rep_read _ (λ _=>D) (λ p:Env₃ A B C=>f p.1.1.2 p.1.2 p.2)
  (env₃ x y z) (fixed D) (fits _ _ _ _ _ _ (model₃ h k l) (rep_std j D)) _ (model₃ h k l)
lemma mapStd₃ (f:A→B→C→D) (x:A) (y:B) (z:C):
  map₃ f (std x) (std y) (std z)=std (f x y z):=
 Rep.unique (mapRep₃ f (rep_std .first x) (rep_std .first y) (rep_std .first z)) (rep_std .first _)
lemma tripleMap (f:A→B→C→D) (x:Hy A) (y:Hy B) (z:Hy C):
  map₃ f x y z=map (λ p:A×B×C=>f p.1 p.2.1 p.2.2)
   (map₂ Prod.mk x (map₂ Prod.mk y z)):=by
 have⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 exact Rep.unique (mapRep₃ f h k l)
  (mapRep (λ p:A×B×C=>f p.1 p.2.1 p.2.2)
   (mapRep₂ Prod.mk h (mapRep₂ Prod.mk k l)))
lemma reps₄ (x:Hy A) (y:Hy B) (z:Hy C) (w:Hy D):
  ∃ j,∃ a:Sample→A,∃ b:Sample→B,∃ c:Sample→C,∃ d:Sample→D,
   Rep j x a∧Rep j y b∧Rep j z c∧Rep j w d:=by
 have⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 have⟨r,d,m⟩:=(rep_std j D).exists_rep w
 exact⟨r.stage,_,_,_,d,h.reidx r,k.reidx r,l.reidx r,m⟩
lemma fixedMid (f:A→B→C→D) (x:Hy A) (y:B) (z:Hy C):
  map₃ f x (std y) z=map (λ q:A×C=>f q.1 y q.2) (map₂ Prod.mk x z):=by
 have⟨j,a,c,h,k⟩:=pair_rep_hy x z
 exact Rep.unique (mapRep₃ f h (rep_std j y) k)
  (mapRep (λ q:A×C=>f q.1 y q.2) (mapRep₂ Prod.mk h k))
lemma project₁ (f:A→B→C→D) (g:D→A) (x:Hy A) (y:Hy B) (z:Hy C)
  (e:∀ a b c,g (f a b c)=a):map g (map₃ f x y z)=x:=by
 have⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 exact ((mapRep g (mapRep₃ f h k l)).eq_iff h).mpr (.of_forall λ _=>e ..)
lemma project₂ (f:A→B→C→D) (g:D→B) (x:Hy A) (y:Hy B) (z:Hy C)
  (e:∀ a b c,g (f a b c)=b):map g (map₃ f x y z)=y:=by
 have⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 exact ((mapRep g (mapRep₃ f h k l)).eq_iff k).mpr (.of_forall λ _=>e ..)
lemma project₃ (f:A→B→C→D) (g:D→C) (x:Hy A) (y:Hy B) (z:Hy C)
  (e:∀ a b c,g (f a b c)=c):map g (map₃ f x y z)=z:=by
 have⟨j,a,b,c,h,k,l⟩:=reps₃ x y z
 exact ((mapRep g (mapRep₃ f h k l)).eq_iff l).mpr (.of_forall λ _=>e ..)
lemma rightConst (f:A→B→C→A) (x:Hy A) (y:Hy B) (z:C)
  (e:∀ a b,f a b z=a):map₃ f x y (std z)=x:=by
 have⟨j,a,b,h,k⟩:=pair_rep_hy x y
 exact ((mapRep₃ f h k (rep_std j z)).eq_iff h).mpr (.of_forall λ _=>e ..)
lemma leftConst (f:A→B→C→B) (x:Hy A) (y:Hy B) (z:C)
  (e:∀ a b,f a b z=b):map₃ f x y (std z)=y:=by
 have⟨j,a,b,h,k⟩:=pair_rep_hy x y
 exact ((mapRep₃ f h k (rep_std j z)).eq_iff k).mpr (.of_forall λ _=>e ..)
lemma congrArgRep {j:Stage} {x y:Hy A} {a b:Sample→A}
  (h:Rep j x a) (k:Rep j y b) (e:∀ i,a i=b i):x=y:=
 (h.eq_iff k).mpr (.of_forall e)
end NSA.P743Read
namespace EC
def fourier {n:ℕ} [NeZero n] (f:Grid n→ℂ) (k:Grid n):=
 ∑ x,Grid.chi n x k*f x
namespace Theta
variable (T:Theta) {n:ℕ} [NeZero n]
def Localizes (d:ℕ) (f:Grid n→ℂ):Prop:=
 ∀ p:Pt,∃ L R:Fin d→Grid n→ℂ,∀ u v:Grid n,u≠v→
  (u-p=0∨T.x (u-p)≠0)→(v:Pt)-p≠0→
  (1 - (T.x (u-p))⁻¹*T.x (v-p))*fourier f (u-v) =
   ∑ i,L i u*R i v
lemma localizes_const (d) (c:ℂ):T.Localizes d (λ _:Grid n ↦ c):=by
 classical
 refine λ _ ↦ ⟨λ _ _ ↦ 0,λ _ _ ↦ 0,λ u v huv _ _ ↦ ?_⟩
 simp [fourier, ←Finset.sum_mul,(Grid.perfect n).sum_col,sub_ne_zero.mpr huv]
variable {T} {d e:ℕ} {f g:Grid n→ℂ}
lemma Localizes.add (hf:T.Localizes d f) (hg:T.Localizes e g):
  T.Localizes (d+e) λ x ↦ f x+g x:=by
 intro p
 have⟨L,R,h⟩:=hf p
 have⟨L',R',h'⟩:=hg p
 refine⟨Fin.addCases L L',Fin.addCases R R',λ u v huv hu hv ↦ ?_⟩
 rw[Fin.sum_univ_add]
 simp only [Fin.addCases_left,Fin.addCases_right, ←h u v huv hu hv, ←h' u v huv hu hv,
  fourier,mul_add,Finset.sum_add_distrib]
lemma Localizes.const_mul (hf:T.Localizes d f) (c:ℂ):
  T.Localizes d λ x ↦ c*f x:=by
 intro p
 have⟨L,R,h⟩:=hf p
 refine⟨λ i u ↦ c*L i u,R,λ u v huv hu hv ↦ ?_⟩
 simp only [mul_assoc c, ←Finset.mul_sum, ←h u v huv hu hv]
 rw[mul_left_comm c]
 congr 1
 unfold fourier
 rw[Finset.mul_sum]
 exact Finset.sum_congr rfl (λ _ _ ↦ mul_left_comm ..)
lemma Localizes.add_const (hf:T.Localizes d f) (c:ℂ):
  T.Localizes d λ x ↦ f x+c:=
 hf.add (T.localizes_const 0 c)
lemma Localizes.neg (hf:T.Localizes d f):T.Localizes d λ x ↦ -f x:=by
 simpa using hf.const_mul (-1)
lemma Localizes.sub (hf:T.Localizes d f) (hg:T.Localizes e g):
  T.Localizes (d+e) λ x ↦ f x - g x:=by
 simpa only [sub_eq_add_neg] using hf.add hg.neg
variable (T)
lemma X_mul_inv {u} (h:pr u=0∨T.x (pr u)≠0):
   T.X u≠0∧T.X u*(T.x (pr u))⁻¹=T.sigma u^2:=by
 by_cases hu:pr u=0
 · simp [T.X_period hu,hu,(T.sigma_eq_zero _).mpr hu]
 · simp [T.X_of_ne hu,h.resolve_left hu,hu]
private lemma sec_kernel (z v):
  T.Sec 2 z (λ u ↦ T.sigma (u+v)*T.psi z (u-v)):=by
 have a:=(T.sec_psi v).mul ((T.sec_psi z).translate (-v))
 refine (a.adjust rfl (by simp)).congr λ u ↦ ?_
 rw[one_smul,psi,phase.neg_left,sub_eq_add_neg]
 field_simp [phase.ne_zero]
set_option maxHeartbeats 1300000 in
lemma localizes_zeta {p:Pt} (hp:n•p≠0):
   T.Localizes 2 λ x:Grid n ↦ T.zeta (x+p):=by
 let b:=p.up
 let z:=n•b
 have hz:pr z≠0:=by simpa [z,b] using hp
 have⟨a,h,_,ih⟩:=T.interpolation z (show (0:ℤ)<2 by norm_num)
 intro q
 let l:=λ x:Grid n ↦ ((x:Pt)-q).up
 let G:=λ (v:Grid n) u ↦ T.sigma (u+l v)*T.psi z (u-l v)
 let C:= -(n:ℂ)/T.sigma z
 refine⟨λ i u ↦ h i (l u)/T.X (l u),
   λ i v ↦ G v (a i)*C/T.sigma (l v)^2,λ u v huv hu hv ↦ ?_⟩
 have d:pr (l u - l v)=((u-v:Grid n):Pt):=by simp [l]
 have ff:fourier (λ x:Grid n ↦ T.zeta (x+p)) (u-v) =
     n*T.psi z (l u-l v)/(T.sigma z*T.sigma (l u-l v)):=by
   rw[← T.fourier_zeta _ (sub_ne_zero.mpr huv) d hz]
   simp [fourier,b,add_comm p]
 rw[ff]
 rw[←show pr (l u)=_ from pr_up _,←show pr (l v)=_ from pr_up _]
 have⟨xn,xe⟩:=T.X_mul_inv (u:=l u) (by simpa [l])
 have vn:pr (l v)≠0:=by simpa [l]
 have dn:T.sigma (l u-l v)≠0:=by
   rw[Ne,sigma_eq_zero,d]
   exact λ h ↦ sub_ne_zero.mpr huv (Subtype.ext h)
 have disp:1 - (T.x (pr (l u)))⁻¹*T.x (pr (l v)) =
     -(T.sigma (l u+l v)*T.sigma (l u-l v))/(T.X (l u)*T.sigma (l v)^2):=by
   rw[eq_div_iff (by simp [xn,vn]),add_sigma,T.X_of_ne vn, ←xe]
   ring
 rw[disp]
 trans G v (l u)*C/(T.X (l u)*T.sigma (l v)^2)
 · dsimp [G,C]
   simp only [div_eq_mul_inv,mul_inv_rev]
   field_simp [dn] <;> ring
 rw[ih (G v) (T.sec_kernel _ _),Finset.sum_mul,Finset.sum_div]
 refine Finset.sum_congr rfl λ _ _ ↦ ?_
 ring
lemma localizes_pair {a b:Z} (hab:pr a≠pr b) (ha:n•pr a≠0) (hb:n•pr b≠0)
  {s:Z→ℂ} (hs:T.Sec 2 (a+b) s):
  T.Localizes 4 λ x:Grid n ↦ s x.up/(T.psi a x.up*T.psi b x.up):=by
 have⟨c,h⟩:=hs.zeta_pair hab
 let k:=s (-a)/T.psi b (-a)
 have e (x:Grid n):s x.up/(T.psi a x.up*T.psi b x.up) =
   k*(T.zeta (x+pr a) - T.zeta (x+pr b))+c:=by
  have hv (P) (hp: n•P≠0): pr x.up+P≠0:=by
   rw[Grid.pr_up];intro he
   rw[eq_neg_of_add_eq_zero_right he,smul_neg,x.val_killed,neg_zero] at hp
   contradiction
  rw[h _ (hv _ ha) (hv _ hb),Grid.pr_up,add_comm c]
 rw[funext e]
 exact (((T.localizes_zeta ha).sub (T.localizes_zeta hb)).const_mul k).add_const c
end Theta
namespace Geo
variable (E:Geo)
lemma Cgeo_one: (1:ℝ)≤E.Cgeo:=by exact_mod_cast E.Cgeo_pos
variable (g:ℂ ≃+*ℂ)
private lemma dist_scale {P Q} (lt:(2*(E.Cgeo:ℝ)^3)* ‖E.auto g P‖ < ‖E.auto g Q‖):
   P≠Q∧(P=0∨E.T.x P≠0)∧Q≠0∧
     ‖g ((E.T.x P)⁻¹*E.T.x Q)‖ ≤1/2:=by
 let C:ℝ:=E.Cgeo
 let δ:=E.delta (.inf g)
 have c1:1≤C:=E.Cgeo_one
 have cp:0< C:=zero_lt_one.trans_le c1
 have lt' : ‖E.auto g P‖ < ‖E.auto g Q‖ :=
   lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (by
     change 1≤2*C^3
     exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ c1))) lt
 have qne:Q≠0:=by rintro rfl;simpa using (norm_nonneg _).trans_lt lt'
 refine⟨ne_of_apply_ne (λ p ↦ ‖E.auto g p‖) lt'.ne,?_⟩
 by_cases pn:P=0
 · subst P
   exact⟨.inl rfl,qne,by simp⟩
 let F:=λ P ↦ max 1 ‖g (E.T.x P)‖
 have b:1/C≤δ P^2*F P:=(E.x_metric (.inf g) _ pn).1
 have a:δ Q^2*F Q≤C:=(E.x_metric (.inf g) _ qne).2
 have pos:0<δ P:=pos_of_mul_pos_right
   ((norm_pos_iff.mpr ((map_ne_zero_iff _ (E.auto g).injective).mpr pn)).trans_le
     (E.arch_lower g P)) cp.le
 have h:2*C*δ P<δ Q:=by
   apply lt_of_mul_lt_mul_left _ cp.le
   calc
     C*(2*C*δ P)≤C*(2*C*(C*‖E.auto g P‖)):=by
       gcongr;exact E.arch_upper g P
     _=2*C^3*‖E.auto g P‖ :=by ring
     _<_:=lt.trans_le (E.arch_lower g Q)
 have ff:4*F Q≤F P:=by
   apply le_of_mul_le_mul_left _ (show 0 < C^2*(δ P)^2 by positivity)
   calc
     _= (2*C*δ P)^2*F Q:=by ring
     _≤δ Q^2*F Q:=by
       have f: 0 ≤F Q:= (le_max_left 1 _).trans' (by norm_num)
       gcongr
     _≤C:=a
     _=C^2* (1/C):=by field_simp
     _≤_:=by rw[mul_assoc];exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
 have fq:1≤F Q:=le_max_left ..
 unfold F at ff
 rw[le_max_iff] at ff
 have fx:=ff.resolve_left (by linarith)
 have xn:0 < ‖g (E.T.x P)‖ :=by linarith
 refine⟨.inr (by simpa using xn),qne,?_⟩
 rw[map_mul,map_inv₀,norm_mul,norm_inv,inv_mul_eq_div,div_le_iff₀ xn]
 linarith [le_max_right (1:ℝ) ‖g (E.T.x Q)‖]
lemma localize {n d:ℕ} [NeZero n] {f:Grid n→ℂ}
   (hf:E.T.Localizes d f) (p:Pt) (t:ℕ) (c:ℂ):
   ∃ L R:(Fin t×Fin d)→Grid n→ℂ,∀ u v:Grid n,
     2*(E.Cgeo:ℝ)^3*dist (E.auto g u) p< dist (E.auto g v) p→
     ‖c*g (fourier f (u-v)) - ∑ i,L i u*R i v‖ ≤
       (1/2)^t* ‖c*g (fourier f (u-v))‖ :=by
 obtain⟨p,rfl⟩:=(E.auto g).surjective p
 have⟨L,R,h⟩:=hf p
 let x:=λ u:Grid n ↦ g ((E.T.x (u-p))⁻¹)
 let y:=λ v:Grid n ↦ g (E.T.x (v-p))
 let F:=λ u v:Grid n ↦ c*g (fourier f (u-v))
 refine⟨λ (j,i) u ↦ (x u^j.val)*c*g (L i u),
   λ (j,i) v ↦ (y v^j.val)*g (R i v),λ u v huv ↦ ?_⟩
 rw[dist_eq_norm,dist_eq_norm,←map_sub,←map_sub] at huv
 have⟨ne,hu,hv,small⟩:=E.dist_scale g huv
 let z:=x u*y v
 rw[map_mul] at small
 have key:(1-z)*g (fourier f (u-v)) = ∑ i,g (L i u)*g (R i v):=by
   have a:=congrArg g (h u v (by rintro rfl;contradiction) hu hv)
   simp only [map_mul,map_sub,map_one,map_sum] at a
   exact a
 rw[Fintype.sum_prod_type]
 have term (j:Fin t):
     (∑ i,x u^j.val*c*g (L i u)*(y v^j.val*g (R i v))) =
     z^j.val*(1-z)*F u v:=by
   trans z^j.val*c*((1-z)*g (fourier f (u-v)))
   · rw[key,Finset.mul_sum]
     exact Finset.sum_congr rfl λ _ _ ↦ by dsimp [z];ring
   · dsimp [F];ring
 simp only [term,← Finset.sum_mul]
 have geo:(∑ j:Fin t,z^j.val)*(1-z)=1 - z^t:=by
   simpa [Finset.sum_range] using geom_sum_mul_neg z t
 change ‖F u v - _‖ ≤_* ‖F u v‖
 rw[geo,sub_mul,one_mul,sub_sub_cancel,norm_mul,norm_pow]
 exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) small t) (norm_nonneg _)
end Geo
end EC
-- Unit OAI.NumberTheory.RankCircuits.Spectral.Pencil
namespace Spectral
open EC Module
structure Pencil (T:Theta) where
 label:Z
 den:Z→ℂ
 num:Z→ℂ
 den_sec:T.Sec 2 label den
 num_sec:T.Sec 2 label num
 cover:∀ x,den x≠0∨num x≠0
namespace Pencil
variable {T:Theta} (p:Pencil T)
def flip:Pencil T where
 label:= -p.label
 den x:=p.den (-x)
 num x:=p.num (-x)
 den_sec:=p.den_sec.flip
 num_sec:=p.num_sec.flip
 cover x:=p.cover (-x)
def val (x:Pt):=p.num x.up/p.den x.up
lemma val_pr (x:Z):p.val (pr x)=p.num x/p.den x:=by
 rw[val,p.num_sec.per.congr (pr_up (pr x)),p.den_sec.per.congr (pr_up (pr x))]
 exact mul_div_mul_left _ _ (zpow_ne_zero _ (mult_ne _ _))
lemma span:T.space 2 p.label=Submodule.span ℂ {p.den,p.num}:=by
 let V:=T.space 2 p.label
 let d:V:=⟨p.den,p.den_sec⟩
 let n:V:=⟨p.num,p.num_sec⟩
 let L:(ℂ × ℂ) →ₗ[ℂ] V:=
   (LinearMap.toSpanSingleton ℂ V d).coprod (LinearMap.toSpanSingleton ℂ V n)
 have dim:finrank ℂ (ℂ × ℂ)=finrank ℂ V:=by
   have: (finrank ℂ V:ℤ)=2:=T.rr _ (by decide)
   simpa using show 2=finrank ℂ V by omega
 have inj:Function.Injective L:=by
   rw[injective_iff_map_eq_zero]
   rintro⟨a,b⟩ h
   have e x:a*p.den x+b*p.num x=0:=
     congrArg (λ v:V=>v.val x) h
   apply Prod.ext
   · have⟨x, hx⟩:= p.num_sec.exists_zero (by decide)
     simpa [hx,(p.cover x).resolve_right (not_not.mpr hx)] using e x
   · have⟨x, hx⟩:= p.den_sec.exists_zero (by decide)
     simpa [hx,(p.cover x).resolve_left (not_not.mpr hx)] using e x
 apply le_antisymm
 · intro v hv
   have⟨⟨a,b⟩,e⟩:=
     (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj ⟨v,hv⟩
   exact Submodule.mem_span_pair.mpr ⟨a,b,congrArg Subtype.val e⟩
 · exact Submodule.span_le.mpr (Set.pair_subset p.den_sec p.num_sec)
lemma mul_space {d:ℤ} {z:Z} (hd:2≤d) (hne:d=2→pr z≠pr p.label):
   T.space 2 p.label*T.space d z=T.space (2+d) (p.label+z):=by
 apply le_antisymm
 · exact Submodule.mul_le.mpr λ _ ha _ hb=>Theta.Sec.mul ha hb
 · intro f hf
   have⟨a,b,ha,hb,e⟩:=
     Theta.pencil_trick p.den_sec p.num_sec p.cover (by decide) hd hne hf
   rw[show f=p.den*a+p.num*b from funext e]
   exact Submodule.add_mem _ (Submodule.mul_mem_mul p.den_sec ha)
     (Submodule.mul_mem_mul p.num_sec hb)
lemma pow_space (q:Pencil T) (hne:pr q.label≠pr p.label) (k:ℕ):
   T.space 2 p.label^k*T.space 2 q.label=
     T.space (2*k+2) (k•p.label+q.label):=by
 induction k with
 | zero=> simp
 | succ k ih=>
   rw[pow_succ',mul_assoc,ih,p.mul_space (by omega)]
   · rw[show 2 * (k+1: ℕ) + 2 = (2 + (2*k + 2): ℤ) by omega,
       succ_nsmul',add_assoc]
   · intro h
     have: k=0:=by omega
     subst k;simpa
end Pencil
variable {T:Theta}
lemma space_zero:T.space 0 0=1:=by
 apply le_antisymm
 · intro f hf
   exact Submodule.mem_one.mpr ⟨f 0,funext λ x=>Theta.Sec.constant hf 0 x⟩
 · intro _ h
   obtain⟨a,rfl⟩:=Submodule.mem_one.mp h
   exact T.sec_const a
lemma Pencil.pairs (p q:Pencil T) (hne:pr q.label≠pr p.label) (k:ℕ):
   (T.space 2 p.label*T.space 2 q.label)^k=
     T.space (4*k) (k•(p.label+q.label)):=by
 induction k with
 | zero=> simp [space_zero]
 | succ k ih=>
   by_cases hk:k=0
   · subst k
     rw[Nat.zero_add,pow_one,p.mul_space le_rfl (λ _=>hne),
         Nat.cast_one,one_smul,mul_one];rfl
   rw[pow_succ', ih, mul_assoc, q.mul_space (by omega) (by omega),
     p.mul_space (by omega) (by omega),
     show 4* (k+1: ℕ) = (2+ (2+4*k): ℤ) by omega,
     succ_nsmul',add_assoc]
open Filter
lemma exists_nonzero (T:Theta) {d:ℤ} (hd:2≤d) (z:Z)
  {I:Type*} [Finite I] (x:I→Z):
  ∃ f,T.Sec d z f∧ ∀ i,f (x i)≠0:=by
 have h₁:∀ᶠ a in generic,∀ i,T.psi a (x i)≠0:=by
  refine eventually_all.mpr λ i=> ?_
  filter_upwards [generic_ne (-pr (x i))] with a ha
  rw[Ne,T.psi_eq_zero,add_comm,eq_neg_iff_add_eq_zero.symm]
  exact ha
 have⟨a,ha⟩:=h₁.exists
 let k:=(d-2).toNat
 let y:=z - k•a
 have h₂:∀ᶠ b in generic,∀ i,T.psi (y-b) (x i)≠0:=by
  refine eventually_all.mpr λ i=> ?_
  filter_upwards [generic_ne (pr (x i)+pr y)] with b hb
  rw[Ne,T.psi_eq_zero,map_sub, ← add_sub_assoc,sub_eq_zero]
  exact Ne.symm hb
 have⟨b,hb,hc⟩:=(h₁.and h₂).exists
 refine⟨_,(((T.sec_psi a).pow k).mul ((T.sec_psi b).mul (T.sec_psi (y-b)))).adjust
  (by dsimp [k];omega) (by dsimp [y];abel),λ i=> ?_⟩
 exact mul_ne_zero (pow_ne_zero _ (ha i)) (mul_ne_zero (hb i) (hc i))
end Spectral
-- Unit OAI.NumberTheory.RankCircuits.Spectral.Series
namespace Spectral
open EC
variable {X Y:Type*} {T:Theta}
def series (T:Theta) (d:ℤ) (z:Z) (x:X→Z):=
 pull x (T.space d z)
variable {d e:ℤ} {z w:Z} {x:X→Z} {u:X→ℂ}
lemma mem_series:
  u∈series T d z x↔ ∃ f,T.Sec d z f∧(λ i=>f (x i))=u:=Iff.rfl
lemma mem_series_of {f} (hf:T.Sec d z f) (x:X→Z):
  (λ i=>f (x i))∈series T d z x:=mem_series.mpr ⟨_,hf,rfl⟩
lemma series_zero:series T 0 0 x=1:=by
 rw[series,space_zero,map_one]
lemma pull_series (p:Y→X):
  pull p (series T d z x)=series T d z (x ∘ p):=pull_pull ..
lemma series_mul:
  series T d z x*series T e w x≤series T (d+e) (z+w) x:=by
 unfold series
 rw[← map_mul]
 exact pull_mono _ (Submodule.mul_le.mpr λ _ h₁ _ h₂=>Theta.Sec.mul h₁ h₂)
lemma series_mono [Finite X] (gap:d+2≤e):
  Below (series T d z x) (series T e w x):=by
 have⟨f,hf,n⟩:=exists_nonzero T (d:=e-d) (by omega) (w-z) x
 refine⟨λ i=>f (x i),n,λ v hv=> ?_⟩
 have h:=series_mul (Submodule.mul_mem_mul (mem_series_of hf x) hv)
 rwa [sub_add_cancel,sub_add_cancel] at h
lemma series_lift {y:X→Z} (e:∀ i,pr (x i)=pr (y i)):
  Below (series T d z x) (series T d z y):=by
 refine⟨λ i=>mult (y i - x i) (x i)^d,
  λ _=>zpow_ne_zero _ (mult_ne _ _),λ v hv=> ?_⟩
 obtain⟨f,hf,rfl⟩:=mem_series.mp hv
 exact mem_series.mpr ⟨_,hf,funext λ i=>hf.per.congr (e i).symm⟩
lemma series_label (e:pr z=pr w):
  Below (series T d z x) (series T d w x):=by
 refine⟨λ i=>phase (w-z) (x i)^2,
  λ _=>pow_ne_zero _ (phase.ne_zero _ _),λ v hv=> ?_⟩
 obtain⟨f,hf,rfl⟩:=mem_series.mp hv
 exact mem_series.mpr ⟨_,hf.relabel e.symm,funext λ _=>mul_comm ..⟩
namespace Pencil
def Reads (p:Pencil T) (x:X→Z) (u:X→ℂ):Prop:=
 ∀ i,p.den (x i)≠0∧p.num (x i)=p.den (x i)*u i
variable {p q:Pencil T}
lemma Reads.pullback (h:p.Reads x u) (r:Y→X):
  p.Reads (x ∘ r) (u ∘ r):=λ _=>h _
lemma Reads.lift (h:p.Reads x u) {y} (e:∀ i,pr (y i)=pr (x i)):
  p.Reads y u:=by
 intro i
 rw[p.den_sec.per.congr (e i),p.num_sec.per.congr (e i),(h i).2, ← mul_assoc]
 exact⟨mul_ne_zero (zpow_ne_zero _ (mult_ne _ _)) (h i).1,rfl⟩
lemma Reads.below (h:p.Reads x u):
  Below (cell u) (series T 2 p.label x):=
 below_cell.mpr ⟨_,λ i=>(h i).1,mem_series_of p.den_sec x,
  mem_series.mpr ⟨_,p.num_sec,funext λ i=>(h i).2⟩⟩
lemma Reads.above (h:p.Reads x u):
   Below (series T 2 p.label x) (cell u):=by
 rw[series,p.span,pull_span,Set.image_pair]
 let k:=λ i=>(p.den (x i))⁻¹
 refine Below.of_span (k:=k) (λ i=>inv_ne_zero (h i).1) ?_
 intro v hv
 rcases Set.mem_insert_iff.mp hv with rfl | hv
 · have e:k*(p.den ∘ x)=1:=funext λ i=>inv_mul_cancel₀ (h i).1
   rw[e];exact one_mem_cell _
 · rw[Set.mem_singleton_iff.mp hv]
   have e: k*(p.num ∘ x) =u:=funext λ i=>by
     simp only [Pi.mul_apply,Function.comp_apply,k,(h i).2]
     rw[inv_mul_cancel_left₀ (h i).1]
   rw[e];exact mem_cell _
lemma Reads.cover [Finite X] {v:X→ℂ}
  (hu:p.Reads x u) (hv:q.Reads x v) (hne:pr q.label≠pr p.label)
  {k:ℕ} (gap:d≤2*k):
  Below (series T d z x) (cell u^k*cell v):=by
 refine Below.trans ?_ ((hu.above.pow k).mul hv.above)
 unfold series
 rw[← map_pow, ← map_mul,p.pow_space q hne]
 exact series_mono (by omega)
lemma Reads.pairs {v:X→ℂ}
  (hu:p.Reads x u) (hv:q.Reads x v) (hne:pr q.label≠pr p.label) (k:ℕ):
  Below (series T (4*k) (k•(p.label+q.label)) x) ((cell u*cell v)^k):=by
 rw[series, ← p.pairs q hne,map_pow,map_mul]
 exact (hu.above.mul hv.above).pow _
end Pencil
end Spectral
-- Unit OAI.NumberTheory.RankCircuits.Spectral.Test
namespace Spectral
open EC
variable {E:Env}
structure Test (J:Job E) extends Pencil E.T where
 read:Grid J.d→J.K
 read_ne:∀ p,read p≠0
 agree:∀ p:Grid J.d,toPencil.val p=J.incl (read p)
namespace Test
variable {J:Job E}
lemma eval (t:Test J) (p:Grid J.d) (x:Z) (hx:pr x=p):
  t.num x/t.den x=J.incl (t.read p):=by
 rw[← Pencil.val_pr,hx,t.agree]
lemma reads {S:Type*} (t:Test J) (p:S→Grid J.d) (x:S→Z)
  (hx:∀ s,pr (x s)=p s):
  t.toPencil.Reads x (J.incl ∘ t.read ∘ p):=by
 intro s
 have eq:=t.eval _ _ (hx s)
 have h:t.den (x s)≠0:=λ hn=>by
  rw[hn,div_zero] at eq
  exact (map_ne_zero J.incl).mpr (t.read_ne _) eq.symm
 exact⟨h,by rw[mul_comm];exact (div_eq_iff h).mp eq⟩
def flip (t:Test J):Test J where
 toPencil:=t.toPencil.flip
 read p:=t.read (-p)
 read_ne p:=t.read_ne _
 agree p:=t.eval _ _ (by rw[map_neg,pr_up];rfl)
@[simp] lemma flip_label (t:Test J):t.flip.label= -t.label:=rfl
@[simp] lemma flip_read (t:Test J) (p:Grid J.d):
  t.flip.read p=t.read (-p):=rfl
def scale (t:Test J) (a:J.K) (h:a≠0):Test J where
 label:=t.label
 den:=t.den
 num x:=J.incl a*t.num x
 den_sec:=t.den_sec
 num_sec:=t.num_sec.const_mul _
 cover x:=(t.cover x).imp_right (mul_ne_zero ((map_ne_zero _).mpr h))
 read p:=a*t.read p
 read_ne p:=mul_ne_zero h (t.read_ne p)
 agree p:=by
  rw[Pencil.val,map_mul, ← t.agree,Pencil.val, ← mul_div_assoc]
def Blue (t:Test J):Prop:=
 ∀ p,E.TwoWay ((J.k:ℝ)^100) (J.incl (t.read p))
lemma Blue.flip {t:Test J} (h:Blue t):Blue t.flip:=λ _=>h _
end Test
end Spectral
-- Unit OAI.NumberTheory.RankCircuits.Spectral.Weft
namespace Spectral
open EC
variable {E:Env}
def Fresh (J:Job E) (a:Z):Prop:=pr a∈J.full∧pr a ∉ J.main
structure Weft (J:Job E) where
 (a b c d:Z)
 ha:Fresh J a
 hb:Fresh J b
 hc:Fresh J c
 hd:Fresh J d
 eqn:pr (a+b)=pr (c+d)
 disj₁:pr a≠pr c
 disj₂:pr a≠pr d
variable {J:Job E} {a:Z}
lemma grid_le_main (J:Job E):grid J.d≤J.main:=
 (grid_mono J.d_dvd).trans (E.grid_level _)
lemma Fresh.nonzero (h:Fresh J a) (x:Grid J.d):
  E.T.psi a x.up≠0:=by
 intro hz
 apply h.2
 rw[eq_neg_of_add_eq_zero_right ((E.T.psi_eq_zero _ _).mp hz)]
 exact J.main.neg_mem (grid_le_main J x.up_mem)
lemma Fresh.add_right (h:Fresh J a) {z:Z} (hz:pr z∈J.main):
  Fresh J (a+z):=by
 rw[Fresh,map_add]
 exact⟨J.full.add_mem h.1 (J.main_full hz),
  mt (J.main.add_mem_cancel_right hz).mp h.2⟩
lemma Fresh.add_left (h:Fresh J a) {z:Z} (hz:pr z∈J.main):
  Fresh J (z+a):=add_comm a z ▸ h.add_right hz
lemma fresh_multiple (J:Job E) (n:ℤ) (hn:n≠0) (hn' :n.natAbs≤100):
  Fresh J (n•J.b.up):=by
 rw[Fresh,map_zsmul,pr_up]
 exact⟨J.full.zsmul_mem J.b_full _,J.b_zsmul hn (hn'.trans <|
  J.d_large.trans <| Nat.le_self_pow (by decide) _)⟩
lemma Fresh.neg (h:Fresh J a):Fresh J (-a):=by
 simpa [Fresh] using h
namespace Weft
variable (w:Weft J)
def gap:Z:=w.a+w.b - (w.c+w.d)
lemma gap_period:pr w.gap=0:=by rw[gap,map_sub,w.eqn,sub_self]
def pencil:Pencil E.T where
 label:=w.a+w.b
 den x:=E.T.psi w.a x*E.T.psi w.b x
 num x:=E.T.psi w.c x*E.T.psi w.d x*phase w.gap x^2
 den_sec:=(E.T.sec_psi _).mul (E.T.sec_psi _)
 num_sec:=((E.T.sec_psi _).mul (E.T.sec_psi _)).relabel w.eqn
 cover x:=by
   by_contra! h
   rw[mul_eq_zero,mul_eq_zero,mul_eq_zero,or_iff_left
     (pow_ne_zero _ (phase.ne_zero _ _))] at h
   simp only [E.T.psi_eq_zero] at h
   have eqn:=w.eqn
   rw[map_add,map_add] at eqn
   rcases h with ⟨(ha|hb),(hc|hd)⟩
   · exact w.disj₁ (add_left_cancel (ha.trans hc.symm))
   · exact w.disj₂ (add_left_cancel (ha.trans hd.symm))
   · rw[add_left_cancel (hb.trans hc.symm),add_comm (pr w.c)] at eqn
     exact w.disj₂ (add_right_cancel eqn)
   · rw[add_left_cancel (hb.trans hd.symm)] at eqn
     exact w.disj₁ (add_right_cancel eqn)
lemma val_mem (x:Grid J.d):w.pencil.val x∈J.S:=by
 have hx:=J.main_full (grid_le_main J x.up_mem)
 have hg:pr w.gap∈J.full:=w.gap_period.symm ▸ J.full.zero_mem
 exact J.S.div_mem
  (J.S.mul_mem (J.S.mul_mem (J.psi_mem w.hc.1 hx) (J.psi_mem w.hd.1 hx))
   (J.S.pow_mem (J.phase_mem hg hx) _))
  (J.S.mul_mem (J.psi_mem w.ha.1 hx) (J.psi_mem w.hb.1 hx))
def test:Test J where
 toPencil:=w.pencil
 read x:=J.read (w.pencil.val x)
 read_ne x:=by
  rw[← map_ne_zero J.incl,J.incl_read (w.val_mem x)]
  exact div_ne_zero
   (mul_ne_zero (mul_ne_zero (w.hc.nonzero x) (w.hd.nonzero x))
    (pow_ne_zero _ (phase.ne_zero _ _)))
   (mul_ne_zero (w.ha.nonzero x) (w.hb.nonzero x))
 agree x:=(J.incl_read (w.val_mem x)).symm
lemma incl_read (x:Grid J.d):J.incl (w.test.read x) =
  E.T.psi w.c x.up*E.T.psi w.d x.up*phase w.gap x.up^2/
   (E.T.psi w.a x.up*E.T.psi w.b x.up):=
 (w.test.agree x).symm
end Weft
end Spectral
-- Unit OAI.NumberTheory.RankCircuits.Spectral.Basic
namespace Spectral
open EC
variable {E:Env} {J:Job E}
def Weft.neg (w:Weft J):Weft J where
 a:= -w.a
 b:= -w.b
 c:= -w.c
 d:= -w.d
 ha:=w.ha.neg
 hb:=w.hb.neg
 hc:=w.hc.neg
 hd:=w.hd.neg
 eqn:=by rw[← neg_add, ← neg_add,map_neg,map_neg,w.eqn]
 disj₁:=by rw[map_neg,map_neg];exact neg_injective.ne w.disj₁
 disj₂:=by rw[map_neg,map_neg];exact neg_injective.ne w.disj₂
lemma Fresh.smul_ne {a:Z} (h:Fresh J a) {n:ℕ} (hn:n∣ J.d):
  n•pr a≠0:=
 λ hz=>h.2 (grid_le_main J (grid_mono hn (mem_grid.mpr hz)))
lemma Weft.localizes (w:Weft J) (ne:pr w.a≠pr w.b) {n} [NeZero n] (hn:n∣ J.d):
  E.T.Localizes 4 (λ x:Grid n=>w.pencil.val x):=by
 exact E.T.localizes_pair ne (w.ha.smul_ne hn) (w.hb.smul_ne hn) w.pencil.num_sec
variable (J:Job E)
lemma fresh_multiple_ne {n m:ℤ} (hne:n-m≠0) (h:(n-m).natAbs≤100):
  pr (n•J.b.up)≠pr (m•J.b.up):=by
 rw[Ne, ← sub_eq_zero, ← map_sub, ← sub_smul]
 simpa using (fresh_multiple J _ hne h).smul_ne (one_dvd _)
def primary:Weft J where
 a:=(-4:ℤ)•J.b.up
 b:=(2:ℤ)•J.b.up
 c:=(-3:ℤ)•J.b.up
 d:=(1:ℤ)•J.b.up
 ha:=fresh_multiple J _ (by decide) (by decide)
 hb:=fresh_multiple J _ (by decide) (by decide)
 hc:=fresh_multiple J _ (by decide) (by decide)
 hd:=fresh_multiple J _ (by decide) (by decide)
 eqn:=by rw[← add_smul, ← add_smul];rfl
 disj₁:=fresh_multiple_ne J (by decide) (by decide)
 disj₂:=fresh_multiple_ne J (by decide) (by decide)
def basicWeft:Bool→Weft J
 | true=> primary J
 | false=> (primary J).neg
def basic (s:Bool):Test J:=(basicWeft J s).test
lemma basic_label (s:Bool):
   (basic J s).label=(if s then -2 else (2:ℤ))•J.b.up:=by
 cases s
 · change -((-4:ℤ)•_)+ -((2:ℤ)•_)=_
   rw[← neg_add, ← add_smul, ← neg_smul]
   rfl
 · change (-4:ℤ)•_+(2:ℤ)•_=_
   rw[← add_smul]
   rfl
lemma basic_label_ne:
  pr (basic J true).label≠pr (basic J false).label:=by
 rw[basic_label,basic_label]
 exact fresh_multiple_ne J (by decide) (by decide)
lemma basic_label_neg:
  (basic J false).label= -(basic J true).label:=by
 rw[basic_label,basic_label, ← neg_smul]
 rfl
lemma basic_localizes (s:Bool) {n} [NeZero n] (hn:n∣ J.d):
   E.T.Localizes 4 (λ x:Grid n=>(basic J s).toPencil.val x):=by
 apply (basicWeft J s).localizes _ hn
 have h:pr (primary J).a≠pr (primary J).b:=
   fresh_multiple_ne (n:= -4) (m:=2) J (by decide) (by decide)
 cases s
 · change pr (-_)≠pr (-_)
   rw[map_neg,map_neg]
   exact neg_injective.ne h
 · exact h
instance:Nonempty (Test J):=⟨basic J true⟩
end Spectral
-- Unit OAI.NumberTheory.RankCircuits.Spectral.Inoculate
namespace EC.Job
variable {E:Env} (J:Job E)
def inocDepth:=J.d^(256+E.ℓ)
instance:NeZero J.inocDepth:=by unfold inocDepth;infer_instance
lemma deep_order {p r:ℕ} (h:1< p) (hp:p≤J.d)
   (hc:p.Coprime E.ℓ) (pos:0< r) (hr:r≤J.d^256):
   ¬ J.inocDepth∣ p^r - 1:=by
 intro hd
 let m:=E.ℓ.totient
 have hm:0< m:=Nat.totient_pos.mpr E.ell.prop.pos
 have hx:1< p^m:=one_lt_pow₀ h hm.ne'
 have ht:1^r<(p^m)^r:=Nat.pow_lt_pow_left hx pos.ne'
 have e:=((Nat.modEq_iff_dvd' (one_lt_pow₀ h pos.ne').le).mpr hd).pow m
 rw[← pow_mul,mul_comm r m,pow_mul,one_pow, ← one_pow r (M:=ℕ)] at e
 have d:=(Nat.modEq_iff_dvd' ht.le).mp e
 rw[inocDepth,Job.d, ← pow_mul,
   padicValNat_dvd_iff_le (Nat.sub_pos_of_lt ht).ne',
   padicValNat.pow_sub_pow E.ell_odd hx
     ((Nat.modEq_iff_dvd' hx.le).mp (Nat.ModEq.pow_totient hc).symm)
     ((E.ell.prop.coprime_iff_not_dvd).mp (hc.symm.pow_right m)) pos.ne'] at d
 have lt:p^m - 1< J.d^E.ℓ:=calc
   _< p^m:=Nat.sub_lt (zero_lt_one.trans hx) Nat.one_pos
   _≤J.d^m:=Nat.pow_le_pow_left hp _
   _≤_:=Nat.pow_le_pow_right J.d_pos (Nat.totient_le _)
 apply not_lt_of_ge (Nat.pow_le_pow_right E.ell.prop.pos d)
 rw[pow_add,pow_mul,show E.ℓ^J.k=J.d from rfl,
   (add_comm) 256,pow_add]
 exact lt_of_le_of_lt
   (Nat.mul_le_mul (Nat.le_of_dvd (Nat.sub_pos_of_lt hx) (pow_multiplicity_dvd _ _))
     (Nat.le_of_dvd pos (pow_multiplicity_dvd _ _)))
   (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt pos)
      (Nat.mul_le_mul_left _ hr))
def inoculant:J.K:=J.read (Complex.exp (2*Real.pi*Complex.I/J.inocDepth))
lemma inoculant_primitive:IsPrimitiveRoot J.inoculant J.inocDepth:=by
 have h:=Complex.isPrimitiveRoot_exp J.inocDepth (NeZero.ne _)
 exact IsPrimitiveRoot.of_map_of_injective
  (by rw[inoculant,J.incl_read (J.adequate.roots _ h.pow_eq_one)];exact h)
  J.incl.injective
lemma inoculant_pow:J.inoculant^J.inocDepth=1:=J.inoculant_primitive.pow_eq_one
private lemma separate_one {n:ℕ} (w:World) [Mist.Ultra w.v]
   (u:w.v (n:ℂ)=1) {z:ℂ} (h:z^n=1) (near:w.v (z-1)<1):z=1:=by
 have near' {a b:ℂ} (ha:w.v a<1) (hb:w.v b<1):
     w.v (a+b)<1:=
   lt_of_le_of_lt (Mist.Ultra.na ..) (max_lt ha hb)
 have uz:w.v z=1:=w.v_of_pow
   (Nat.pos_of_ne_zero λ e=> by simp [e] at u) h
 have p (i:ℕ):w.v (z^i-1)<1:=by
   induction i with
   | zero=> simp
   | succ i ih =>
     rw[pow_succ,show z^i*z-1=z*(z^i-1)+(z-1) by ring]
     exact near' (by rwa [map_mul,uz,one_mul]) near
 have it (m:ℕ):w.v (∑ i∈Finset.range m,(z^i-1))<1:=by
   induction m with
   | zero=> simp
   | succ m ih=> rw[Finset.sum_range_succ];exact near' ih (p m)
 specialize it n
 by_contra hz
 simp [Finset.sum_sub_distrib,geom_sum_eq hz,h,u] at it
variable {p:Nat.Primes}
lemma root_separate (v:FinEmb J.K p) {n:ℕ} (hn: ¬ p.val∣ n)
   {x y:J.K} (hx:x^n=1) (hy:y^n=1) (near: ‖v x - v y‖ < 1):
   x=y:=by
 let w:=World.fin (J.fin v)
 have pos:0 < n:=Nat.pos_of_ne_zero (λ e=> hn (by rw[e];exact dvd_zero _))
 have h:J.incl y^n=1:=by rw[← map_pow,hy,map_one]
 have nz:J.incl y≠0:=λ e=> by rw[e,zero_pow pos.ne'] at h;simp at h
 apply J.incl.injective
 apply (div_eq_one_iff_eq nz).mp
 refine separate_one w ((World.v_nat_unit _ _).mpr hn) ?_ ?_
 · rw[div_pow,h,← map_pow,hx,map_one,div_one]
 · rw[div_sub_one nz,map_div₀,w.v_of_pow pos h,div_one,
     World.v_fin,map_sub,fin_incl,fin_incl]
   exact near
variable [PlaceAPI]
lemma frob_root (v:FinEmb J.K p) {n:ℕ} (hn: ¬ p.val∣ n)
   {x:J.K} (hx:x^n=1):
   frobeniusAt v x=x^p.val:=by
 have pos:0 < n:=Nat.pos_of_ne_zero (λ e=> hn (by rw[e];exact dvd_zero _))
 apply J.root_separate v hn
 · rw[← map_pow,hx,map_one]
 · rw[pow_right_comm,hx,one_pow]
 · have hi: ‖v x‖ = 1:= by
     apply (pow_left_inj₀ (norm_nonneg _) zero_le_one pos.ne').mp
     rw[← norm_pow, ← map_pow,hx,map_one,norm_one,one_pow]
   rw[map_pow]
   exact PlaceAPI.frobeniusAt_spec v x hi.le
lemma lower_inoculated (hp:p.val≤J.d) (hc:p.val.Coprime E.ℓ)
   (v:FinEmb J.K p) (x:J.K)
   (orbit:∀ σ:J.Gal,∃ r:ℕ,0< r∧r≤J.d^256∧(σ^r) x=x):
   1≤ ‖v (x+J.inoculant)‖ :=by
 have hn: ¬ p.val∣ J.inocDepth:=
   p.prop.coprime_iff_not_dvd.mp ((hc.pow_right J.k).pow_right _)
 let σ:=frobeniusAt v
 have⟨r,pos,hr,e⟩:=orbit σ
 have f (i:ℕ):(σ^i) J.inoculant=J.inoculant^(p.val^i):=by
   induction i with
   | zero=> simp
   | succ i ih =>
     rw[pow_succ,AlgEquiv.mul_apply,J.frob_root v hn J.inoculant_pow,map_pow,
       ih, ← pow_mul,pow_succ]
 by_contra! h
 have g (i:ℕ): ‖v ((σ^i) (x+J.inoculant))‖ < 1:=by
   induction i with
   | zero=> rw[pow_zero];exact h
   | succ i ih=> rwa [pow_succ',AlgEquiv.mul_apply,PlaceAPI.frobeniusAt_norm]
 have eq:(σ^r) J.inoculant=J.inoculant:=by
   apply J.root_separate v hn (by rw[← map_pow,J.inoculant_pow,map_one]) J.inoculant_pow
   specialize g r
   rw[map_add (σ^r),e] at g
   rw[← map_sub, ← add_sub_add_left_eq_sub _ _ x,map_sub,sub_eq_add_neg]
   exact (PadicComplex.isNonarchimedean ..).trans_lt (max_lt g (by rwa [norm_neg]))
 apply J.deep_order p.prop.one_lt hp hc pos hr
 apply J.inoculant_primitive.dvd_of_pow_eq_one
 have nz:=J.inoculant_primitive.ne_zero (NeZero.ne _)
 rw[pow_sub₀ _ nz (one_lt_pow₀ p.prop.one_lt pos.ne').le,pow_one, ← f,eq,mul_inv_cancel₀ nz]
lemma inoculated_ne (x:J.K)
  (orbit:∀ σ:J.Gal,∃ r:ℕ,0< r∧r≤J.d^256∧(σ^r) x=x):
  x+J.inoculant≠0:=by
 intro e
 have⟨v⟩:=(inferInstance:Nonempty (FinEmb J.K ⟨2,Nat.prime_two⟩))
 have h:=J.lower_inoculated ((by decide:2≤100).trans J.d_large)
  E.ell_odd.coprime_two_left v x orbit
 norm_num [e] at h
end EC.Job
-- Unit OAI.NumberTheory.RankCircuits.Spectral.Drop
namespace EC.Job
variable {E:Env} (J:Job E)
def bar:= ⌈Real.exp ((J.k:ℝ)^64)⌉₊ +2
def float:J.K:=J.bar+J.inoculant
def drop (x:Grid J.d):J.K:=J.read (E.T.zeta (x+J.b))+J.float
lemma drop_input_grid (x:Grid J.d):x+J.b∈grid (J.d^8):=
 (grid _).add_mem
  (grid_mono (dvd_pow_self _ (by decide:8≠0)) x.property) J.b_grid
lemma small_grid_full:grid (J.d^8)≤grid J.fullN:=
 grid_mono (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _)
private lemma mem (x:Grid J.d):E.T.zeta (x+J.b)∈J.S:=
 J.zeta_mem (E.grid_level _ (J.small_grid_full (J.drop_input_grid x)))
  (torsion_of_grid (J.drop_input_grid x))
lemma incl_drop (x:Grid J.d):
  J.incl (J.drop x)=E.T.zeta (x+J.b)+J.incl J.float:=by
 rw[drop,map_add,J.incl_read (mem ..)]
lemma drop_localizes {n:ℕ} [NeZero n] (h:n∣ J.d):
  E.T.Localizes 2 (λ x:Grid n=>
   J.incl (J.drop ⟨_,grid_mono h x.property⟩)):=by
 simp only [incl_drop]
 exact (E.T.localizes_zeta (λ e=>J.b_not_main
  (E.grid_level _ (grid_mono (h.trans J.d_dvd) (mem_grid.mpr e))))).add_const _
private def pre (x:Grid J.d):=J.read (E.T.zeta (x+J.b))+J.bar
private lemma orbit (x:Grid J.d) (σ:J.Gal):
  ∃ r:ℕ,0< r∧r≤J.d^256∧(σ^r) (pre J x)=pre J x:=by
 let f (i:Fin (J.d^256+1)):Grid (J.d^8):=
  ⟨_,(E.auto_grid (J.act (σ^i.val))).mpr (J.drop_input_grid x)⟩
 have lt:Fintype.card (Grid (J.d^8))< Fintype.card (Fin (J.d^256+1)):=by
  rw[Grid.card,Fintype.card_fin, ← pow_mul]
  exact Nat.lt_succ_of_le (Nat.pow_le_pow_right J.d_pos (by decide))
 have loss:∃ i j,i< j∧f i=f j:=by
  have⟨i,j,ne,e⟩:=Fintype.exists_ne_map_eq_of_card_lt f lt
  exact (lt_or_gt_of_ne ne).elim (λ h=>⟨_,_,h,e⟩) (λ h=>⟨_,_,h,e.symm⟩)
 have read (i:Fin (J.d^256+1)):J.incl ((σ^i.val) (pre J x))=E.T.zeta (f i)+J.bar:=by
  rw[pre,map_add,map_natCast,map_add,map_natCast,J.act_read _ (mem ..),
   ← E.auto_zeta _ (torsion_of_grid (J.drop_input_grid x))]
 have⟨i,j,ij,e⟩:=loss
 refine⟨j.val-i.val,by omega,by omega, ?_⟩
 apply (σ^i.val).injective
 apply J.incl.injective
 rw[← AlgEquiv.mul_apply, ← pow_add,show i.val+(j.val-i.val)=j.val by omega,
  read,read,e]
lemma drop_ne [PlaceAPI] (x:Grid J.d):J.drop x≠0:=by
 rw[drop,float, ← add_assoc]
 exact J.inoculated_ne _ (orbit J x)
lemma drop_lower [PlaceAPI] (x:Grid J.d)
  {p:Nat.Primes} (hp:J.Test p) (v:FinEmb J.K p):
  1≤ ‖v (J.drop x)‖ :=by
 rw[drop,float, ← add_assoc]
 exact J.lower_inoculated hp.2 (E.clean_coprime hp.1) v _ (orbit J x)
lemma inoculant_unit (w:World):w.v (J.incl J.inoculant)=1:=
 w.v_of_pow (NeZero.pos J.inocDepth) (by rw[← map_pow,J.inoculant_pow,map_one])
lemma clear_float:E.Clear (4+(J.k:ℝ)^64) (J.incl J.float):=by
 let t:=(J.k:ℝ)^64
 have pos:0≤t:=by unfold t;positivity
 rw[float,map_add,map_natCast,show 4+t=1+(3+t) by ring]
 apply Base.Clear.add
 · intro w
   cases w with
   | fin=> exact (OAI_S2Pin.NumberTheory.RankCircuits.Mist.Ultra.nat ..).trans (E.one_le_allow _ (by positivity))
   | inf =>
     rw[OAI_S2Pin.NumberTheory.RankCircuits.EC.World.inf_nat,Base.allow_inf,bar,Real.exp_add]
     push_cast
     change (⌈Real.exp t⌉₊ :ℝ)+_≤_
     nlinarith [Nat.ceil_lt_add_one (Real.exp_pos t).le,Real.one_le_exp pos,
       Real.add_one_le_exp 3]
 · intro w
   rw[inoculant_unit]
   exact E.one_le_allow _ (by positivity)
variable (x:Grid J.d) (hz:E.Clear ((J.k:ℝ)^64) (E.T.zeta (x+J.b)))
include hz
lemma clear_drop:E.Clear ((J.k:ℝ)^100) (J.incl (J.drop x)):=by
 rw[incl_drop]
 refine ((hz.mono ?_).add J.clear_float).mono ?_
 · exact le_add_of_nonneg_left (by norm_num)
 · have h: (100:ℝ)≤J.k:=by exact_mod_cast J.k_large
   have o: (1:ℝ)≤J.k:=by linarith
   apply le_trans _ (pow_le_pow_right₀ o (by decide:64+1≤100))
   rw[pow_succ _ 64]
   nlinarith [one_le_pow₀ (n:=64) o]
lemma drop_unit [PlaceAPI] {p:Nat.Primes} (hp:J.Test p) (v:FinEmb J.K p):
  ‖v (J.drop x)‖ =1:=by
 have h:=J.clear_drop x hz (.fin (J.fin v))
 rw[World.v_fin,fin_incl,Base.allow_fin,ite_eq_right hp.1] at h
 exact h.antisymm (J.drop_lower x hp v)
lemma drop_arch (v:Arch J.K):1≤ ‖v (J.drop x)‖ :=by
 let w:=World.inf (J.arch v)
 have e:(J.bar:ℂ) =
   J.incl (J.drop x) - E.T.zeta (x+J.b) - J.incl J.inoculant:=by
  rw[incl_drop,float,map_add,map_natCast];abel
 have key:(J.bar:ℝ)≤ ‖v (J.drop x)‖ +w.v (E.T.zeta (x+J.b))+1:=by
  rw[← OAI_S2Pin.NumberTheory.RankCircuits.EC.World.inf_nat (J.arch v),e, ← J.inoculant_unit w, ← J.arch_incl v,
   ← World.v_inf]
  have sub (a b):w.v (a-b)≤w.v a+w.v b:=by simpa using w.v.sub_le a 0 b
  exact (sub ..).trans (by gcongr;exact sub ..)
 have h:=hz w
 rw[Base.allow_inf] at h
 rw[bar] at key
 push_cast at key
 linarith [Nat.le_ceil (Real.exp ((J.k:ℝ)^64))]
end EC.Job
end
-- Unit OAI.NumberTheory.RankCircuits.Spectral.Blue
section
section
open EC
variable {E:Env}
namespace Spectral
variable {J:Job E}
lemma Fresh.twoWay {a:Z} (h:Fresh J a) (x:Grid J.d)
  (g:IsOfFinAddOrder (pr a)):
  E.TwoWay ((J.k:ℝ)^4) (E.T.psi a x.up):=
 J.psi_twoWay ((grid _).add_mem
  (grid_mono (J.d_dvd.trans J.main_dvd) x.up_mem)
  (E.grid_of_level h.1 g)) (mt (E.T.psi_eq_zero ..).mpr (h.nonzero x))
lemma Weft.blue (w:Weft J) (ga:IsOfFinAddOrder (pr w.a))
  (gb:IsOfFinAddOrder (pr w.b)) (gc:IsOfFinAddOrder (pr w.c))
  (gd:IsOfFinAddOrder (pr w.d)):
  w.test.Blue:=by
 intro x
 rw[incl_read]
 refine ((((w.hc.twoWay x gc).mul (w.hd.twoWay x gd)).mul
  ((E.twoWay_phase ..).pow 2)).div ((w.ha.twoWay x ga).mul (w.hb.twoWay x gb))).mono ?_
 have h: (100:ℝ)≤J.k:=by exact_mod_cast J.k_large
 apply le_trans _ (pow_le_pow_right₀ (by linarith: (1:ℝ)≤J.k) (by decide:5≤100))
 nlinarith [show (0:ℝ)≤(J.k:ℝ)^4 by positivity]
lemma basic_blue (J:Job E) (s:Bool):(basic J s).Blue:=by
 apply Weft.blue
 all_goals cases s <;>
   simp only [basicWeft,primary,Weft.neg,map_zsmul,map_neg,pr_up]
 all_goals first | exact J.b_tors.zsmul | exact J.b_tors.zsmul.neg
lemma basic_localizes_read (J:Job E) (s:Bool) {n} [NeZero n] (hn:n∣ J.d):
  E.T.Localizes 4 (λ x:Grid n=>
   J.incl ((basic J s).read ⟨_,grid_mono hn x.property⟩)):=by
 simp only [← Test.agree]
 exact basic_localizes J s hn
end Spectral
namespace EC.Job
variable (J:Job E) (x:Grid J.d)
private lemma zeta_drop:E.Clear ((J.k:ℝ)^64) (E.T.zeta (x+J.b)):=
 (J.zeta_clear (J.small_grid_full (J.drop_input_grid x))).mono
  (pow_le_pow_right₀ (by exact_mod_cast J.k_pos) (by decide))
lemma drop_clear:E.Clear ((J.k:ℝ)^100) (J.incl (J.drop x)):=
 J.clear_drop x (J.zeta_drop x)
lemma drop_test [PlaceAPI] {p:Nat.Primes} (hp:J.Test p) (v:FinEmb J.K p):
  ‖v (J.drop x)‖ =1:=
 J.drop_unit x (J.zeta_drop x) hp v
lemma drop_inf (v:Arch J.K):1≤ ‖v (J.drop x)‖ :=
 J.drop_arch x (J.zeta_drop x) v
end EC.Job
end
end
-- Unit OAI.NumberTheory.RankCircuits.Harp.Sample
noncomputable section
namespace Harp
open Igneous EC Square NSA
section
variable {k:NF} {I:Obj}
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.P743Read
scoped instance:Pow k.K (Hy ℕ):=
 ⟨λ x n=>action StationField.K k (λ _ m t=>t^m) n x⟩
private lemma powRep {j:Stage} {a:Sample→StationField} {x:k.K} {n:Hy ℕ}
  {b:∀ i,(a i).K} {m:Sample→ℕ} (h:Rep j k a) (e:Rep j n m) (t:Rep j x b):
  Rep j (x^n) (λ i=>b i^m i):=by
 have c:=extModel (F:=StationField.K) h t
 have d:=models_push _ (λ _=>ℕ) (fixed ℕ) _ n _ m c e
 exact rep_read _ (λ r:(Σ _:Ext StationField.K,ℕ)=>r.1.1.2.K)
  (λ r=>r.1.2^r.2) _ _ (fits _ _ _ _ _ _ d (NF.rep_K h)) _ d
private lemma intPow (u:Arr I k.K) (n:Hy ℕ):
  IsInternal (λ p=>u p^n):=by
 have⟨j,a,b,m,h,e,t⟩:=reps₃ k I n
 have⟨r,f,g⟩:=(rep_arr e (NF.rep_K h)).exists_rep u
 have l:=NF.rep_K (h.reidx r)
 have d:=e.reidx r
 have⟨v,hv⟩:=(rep_arr d l).exists_represented (λ i p=>f i p^m (r i))
 refine⟨v,?_⟩
 funext p
 have⟨s,w,y⟩:=d.exists_rep p
 have i:=d.reidx s
 have q:=l.reidx s
 symm
 exact Rep.unique (rep_ieval i q (hv.reidx s) y)
  (powRep ((h.reidx r).reidx s) ((t.reidx r).reidx s) (rep_ieval i q (g.reidx s) y))
scoped instance:Pow (Arr I k.K) (Hy ℕ):=
 ⟨λ x n=>opack (λ p=>x p^n)⟩
lemma row_pow (u:Arr I k.K) (n:(Hy ℕ)) (p:I):(u^n) p=u p^n:=
 ipack_apply_of_internal (intPow u n) p
private lemma pointPow {x:k.K} (h:x≠0) (n:Hy ℕ):x^n≠0:=by
 have⟨j,a,m,k',t⟩:=pair_rep_hy k n
 have⟨r,b,u⟩:=(NF.rep_K k').exists_rep x
 have e:=k'.reidx r
 have z:=NF.rep_fieldZero e
 apply (tr_not _ _ ((powRep e (t.reidx r) u).eq_iff z)).mpr
 exact ((tr_not _ _ (u.eq_iff z)).mp h).mono λ i d=>pow_ne_zero _ d
end

def Pick (E:Env):Obj:=P743Read.typeOf Spectral.Test (job E)
variable {E:Env}
def Blue (t:Pick E):=P743Read.test Spectral.Test (job E) (λ _ a=>Spectral.Test.Blue a) t
def pickRead (t:Pick E):Arr (GridM E) (field E).K:=
 (by refine (im (ad (ad sx (job E)) t) _).pick ?_;rintro⟨⟨_,je⟩,t⟩;exact Spectral.Test.read t)
lemma pickRead_ne (t:Pick E) (p:GridM E):pickRead t p≠0:=
 by refine (ask (ad (ad (ad sx (job E)) t) p) _).use ?_;rintro⟨⟨⟨_,je⟩,t⟩,p⟩;exact t.read_ne p
def basicPick (E:Env) (s:Hy Bool):Pick E:=
 P743Read.atIndex Spectral.Test (job E) Spectral.basic s
lemma basic_blue (E:Env) (s):Blue (basicPick E s):=by
 exact P743Read.test_index Spectral.Test (job E) (λ _ t=>Spectral.Test.Blue t)
  Spectral.basic s Spectral.basic_blue
instance:Nonempty (Pick E):=⟨basicPick E (std true)⟩
def dew (E:Env):Arr (GridM E) (field E).K:=
 (by refine (im (ad sx (job E)) _).pick ?_;rintro⟨_,je⟩;exact je.drop)
private lemma drop_ne (j:Job E) (p:Grid j.d):j.drop p≠0:=by
 have h:=j.drop_inf p j.incl
 intro h'
 rw[h',map_zero,norm_zero] at h
 exact not_le_of_gt zero_lt_one h
lemma dew_ne (E:Env) (p):dew E p≠0:=
 by refine (ask (ad (ad sx (job E)) p) _).use ?_;rintro⟨⟨_,je⟩,p⟩;exact drop_ne _ _
def colorant (E:Env) (i:NoteTag):Arr (GridM E) (field E).K:=
 (by refine (im (ad (ad (ad sx (job E)) tiltLen) i) _).pick ?_;rintro⟨⟨⟨_,je⟩,tl⟩,i⟩;exact Sum.elim (λ s=>(Spectral.basic je s).read) (λ k=>je.drop^(2^k.val:ℕ)) i)
def noteLine (a:Note E):Line E:=
 pluck (ifst a) (colorant E (isnd a))
def probeLine (u:Rod E) (t:Pick E):Line E:=
 pluck u (pickRead t)
def tiltLine (u:Rod E):Line E:=
 pluck u (dew E)
@[simp] lemma noteLine_probe (u:Rod E) (s):
  noteLine (probeNote u s)=probeLine u (basicPick E s):=by
 unfold noteLine probeLine
 apply congrArg₂ (pluck (E:=E))
 · exact (ask (ad (ad (ad (ad (ad sx rack) (job E)) tiltLen) u) s) _).use fun _=>rfl
 · exact (ask (ad (ad (ad (ad (ad sx rack) (job E)) tiltLen) u) s) _).use fun _=>rfl
@[simp] lemma noteLine_tilt (u:Rod E) (i):
  noteLine (tiltNote u i)=tiltLine u^checkPower i:=by
 have a:ifst (tiltNote u i)=u:=by
  exact (ask (ad (ad (ad (ad (ad sx rack) (job E)) tiltLen) u) i) _).use fun _=>rfl
 apply arr_ext
 intro p
 unfold noteLine tiltLine
 rw[row_pow,pluck_apply,pluck_apply,a]
 generalize u p=x
 exact (ask (ad (ad (ad (ad (ad (ad sx rack) (job E)) tiltLen) u) i) x) _).use fun _=>rfl
lemma ringing_probe (u:Rod E) (t):Ringing (probeLine u t):=by
 intro p;rw[probeLine,pluck_apply];exact pickRead_ne _ _
lemma ringing_tilt (u:Rod E):Ringing (tiltLine u):=by
 intro p;rw[tiltLine,pluck_apply];exact dew_ne _ _
lemma Ringing.pow {u:Line E} (hu:Ringing u) (n:(Hy ℕ)):Ringing (u^n):=by
 intro p;rw[row_pow];exact pointPow (hu p) _
lemma ringing_note (a:Note E):Ringing (noteLine a):=by
 rcases note_cases a with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
 · rw[noteLine_probe];exact ringing_probe _ _
 · rw[noteLine_tilt];exact (ringing_tilt _).pow _
abbrev noteMat (a:Note E):ActiveMat E:=
 awaken E (play (noteLine a))
lemma full_note (a:Note E):NF.Full (noteMat a):=
 (awaken_clone E).full (ringing_note a).full
end Harp
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Query
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Harp
open scoped Surf
variable {E:Env}
abbrev SensorDial (E:Env):=Arr (Sensor E) (GridM E)
abbrev Dir (E:Env):=Arr (Pixel E) (fixed ℤ)
def pixel (i:Pixel E):SensorDial E:=
 (by refine (im (ad (ad sx (job E)) i) _).pick ?_;rintro⟨⟨_,je⟩,i⟩;exact λ p=>p (.inl i))
def aim (v:Dir E):SensorDial E:=
 (by refine (im (ad (ad sx (job E)) v) _).pick ?_;rintro⟨⟨_,je⟩,v⟩;exact Keys.sense je v)
def spike (i:Pixel E):Dir E:=
 (by refine (im (ad sx i) _).pick ?_;rintro⟨_,i⟩;exact Pi.single i (1:ℤ))
lemma aim_spike (i:Pixel E):aim (spike i)=pixel i:=by
 refine (ask (ad (ad sx (job E)) i) _).use ?_;rintro⟨⟨_,je⟩,i⟩;funext;simp [Keys.sense,Pi.single_apply,ite_smul,Keys.pad]
def query (x:SensorDial E) (t:Pick E):Wave E:=
 icomp (pickRead t) x
def test (c:(Hy ℕ)) (v:Dir E) (t:Pick E):Wave E:=
 query (c•aim v) t
lemma query_apply (x:SensorDial E) (t:Pick E) (p):
  query x t p=pickRead t (x p):=icomp_apply (pickRead t) x p
lemma test_eq_listen (c:(Hy ℕ)) (v:Dir E) (t:Pick E):
  test c v t=listen c v (pickRead t):=by exact (ask (ad (ad (ad (ad sx (job E)) c) v) t) _).use fun _=>rfl
lemma test_spike (c:(Hy ℕ)) (i:Pixel E) (t:Pick E):
  test c (spike i) t=query (c•pixel i) t:=by rw[test,aim_spike]
private lemma depthWatch (n:ℕ):(Q 200)^n≤Q 210:=by
 have h:Grow (Q 200) (Q 200) 1:=
  ⟨1,by rw[pow_one,abs_one,mul_one];exact le_max_right _ _⟩
 have k:Grow (Q 200) (Q 200^n) 1:=by simpa only [one_pow] using h.pow n
 exact (le_abs_self _).trans (by simpa only [abs_of_pos (Q_pos 210)] using
  (k.trans_much (Q_gap (by decide:200 < 210))).abs_lt.le)
lemma query_watch (x:SensorDial E) {t:Pick E} (h:Blue t):Watch 0 (query x t):=by
 have b: (depthN E: (Hy ℝ))^100≤watchN:=by rw[depthN_cast,←pow_mul];exact depthWatch (8*100)
 refine⟨le_rfl,λ p=> ?_⟩
 rw[query_apply,mul_zero]
 revert h b;refine (ask (ad (ad (ad (ad (ad sx (job E)) watchN) x) t) p) _).use ?_;rintro⟨⟨⟨⟨⟨_,je⟩,wn⟩,x⟩,t⟩,p⟩ h b
 exact Job.ward_of_twoWay _ ((h _).mono b)
lemma test_watch (c:(Hy ℕ)) (v:Dir E) {t:Pick E} (h:Blue t):
  Watch 0 (test c v t):=query_watch _ h
lemma query_buoy (x:SensorDial E) {t:Pick E} (h:Blue t):Buoy (query x t):=
 .watch (query_watch _ h) (Grow.zero _)
def pin (c:(Hy ℕ)) (i:Pixel E) (s:Hy Bool):=
 test c (spike i) (basicPick E s)
lemma pin_buoy (c:(Hy ℕ)) (i:Pixel E) (s):Buoy (pin c i s):=
 query_buoy _ (basic_blue ..)
end Igneous.Freeze
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Wick
namespace EC.Job
open Spectral
variable {S:Type*} {E:Env}
def Wick (J:Job E) (x:S→Z) (d:ℤ) (z:Z) (u:S→J.K):Prop:=
 ∃ t f g,E.T.Sec d (t+z) f∧E.T.Sec d t g∧
  (∀ i,f (x i)≠0)∧(∀ i,g (x i)≠0)∧
  ∀ i,J.incl (u i)=f (x i)/g (x i)
variable {J:Job E} {x:S→Z} {d e:ℤ} {z w:Z} {u v:S→J.K}
lemma Wick.mul (h:J.Wick x d z u) (k:J.Wick x e w v):
  J.Wick x (d+e) (z+w) (u*v):=by
 have⟨t,f,g,a,b,c,d₀,p⟩:=h
 have⟨s,f',g',a',b',c',d₁,q⟩:=k
 have af:=a.mul a'
 rw[add_add_add_comm t z s w] at af
 exact⟨_,_,_,af,b.mul b',
  λ i=>mul_ne_zero (c i) (c' i),
  λ i=>mul_ne_zero (d₀ i) (d₁ i),
  λ i=> by rw[Pi.mul_apply,map_mul,p,q,div_mul_div_comm]⟩
lemma Wick.inv (h:J.Wick x d z u):J.Wick x d (-z) u⁻¹:=by
 have⟨t,f,g,a,b,c,d₀,p⟩:=h
 exact⟨_,g,_,by simpa,a,d₀,c,λ i=> by rw[Pi.inv_apply,map_inv₀,p,inv_div]⟩
lemma Wick.div (h:J.Wick x d z u) (k:J.Wick x e w v):
  J.Wick x (d+e) (z-w) (u/v):=by
 rw[div_eq_mul_inv,sub_eq_add_neg];exact h.mul k.inv
lemma Wick.below (h:J.Wick x d 0 u):
  ∃ t,Below (cell (J.incl ∘ u)) (series E.T d t x):=by
 have⟨t,f,g,a,b,_,n,p⟩:=h
 rw[add_zero] at a
 refine⟨t,below_cell.mpr ⟨_,n,mem_series_of b x,mem_series.mpr
  ⟨_,a,funext λ i=> ?_⟩⟩⟩
 simp only [Pi.mul_apply,Function.comp_apply,p]
 field_simp [n]
lemma wick_lamp {y:Z} (hy:pr y∈J.main) (hx:∀ i,pr (x i)∈J.main):
   J.Wick x 1 y (λ i=>J.lamp y (pr (x i))):=by
 refine⟨-J.b.up,E.T.psi (y-J.b.up),_,?_,E.T.sec_psi _,λ i=>J.psi_guard hy (hx i),
   λ i=>J.psi_guard_zero (hx i),?_⟩
 · rw[add_comm, ← sub_eq_add_neg];exact E.T.sec_psi _
 · intro i
   dsimp only
   rw[J.lamp_pr,J.incl_candle (J.main_full hy) (J.main_full (hx i))]
lemma Wick.pull (n:ℕ) (h:J.Wick (λ i=>n•x i) d z u):
  J.Wick x ((n:ℤ)^2*d) (n•z) u:=by
 have⟨t,f,g,a,b,c,d₀,p⟩:=h
 have af:=a.pull_nat n
 rw[smul_add] at af
 exact⟨_,_,_,af,b.pull_nat n,c,d₀,p⟩
lemma wick_gate {y:Z} (hy:pr y∈J.main) (c:ℕ) (p:S→Grid J.d)
  (e:∀ i,pr (x i)=c•(p i).val):
  J.Wick x 1 ((J.d/c)•y) (J.gate c y ∘ p):=by
 have h:pr ((J.d/c)•y)∈J.main:=by
  rw[map_nsmul];exact J.main.nsmul_mem hy _
 simpa only [e] using! wick_lamp h (x:=x) (λ i=>by
  rw[e];exact J.main.nsmul_mem (J.grid_main _) _)
lemma wick_pair {y z:Z} (hy:pr y∈J.main) (hz:pr z∈J.main)
  (c:ℕ) (p:S→Grid J.d) (e:∀ i,pr (x i)=c•(p i).val):
  J.Wick x 3 0 ((J.gate c y ∘ p)*(J.gate c z ∘ p)/(J.gate c (y+z) ∘ p)):=by
 have h:pr (y+z)∈J.main:=by rw[map_add];exact J.main.add_mem hy hz
 have r:=((wick_gate hy c p e).mul (wick_gate hz c p e)).div (wick_gate h c p e)
 rw[smul_add,sub_self] at r
 exact r
lemma wick_step {y:Z} (hy:pr y∈J.main)
   {n c:ℕ} (hc:c*n∣ J.d)
   (p:S→Grid J.d) (e:∀ i,pr (x i)=c•(p i).val):
   J.Wick x (1+(n:ℤ)^2) 0 ((J.gate c y ∘ p)/(J.gate (c*n) y ∘ p)):=by
 have e' :∀ i,pr (n•x i)=(c*n)•(p i).val:=by
   intro;rw[map_nsmul,e,mul_comm,mul_smul]
 have r:=(wick_gate hy c p e).div (.pull n (wick_gate hy (c*n) p e'))
 have d:n∣ J.d/c:=by
   have⟨k,hk⟩:=hc
   rw[hk,mul_assoc]
   by_cases h:c=0
   · simp [h]
   · rw[Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)]
     exact dvd_mul_right _ _
 rw[mul_one,← Nat.div_div_eq_div_mul,← mul_smul,Nat.mul_div_cancel' d,sub_self] at r
 exact r
end EC.Job
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Slat
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Harp Spectral
open scoped Surf
variable {E:Env}
def slat (c:(Hy ℕ)) (i:Pixel E) (y:Hy Z):Wave E:=
 (by refine (im (ad (ad (ad (ad sx (job E)) c) i) y) _).pick ?_;rintro⟨⟨⟨⟨_,je⟩,c⟩,i⟩,y⟩;exact λ p=>je.gate c y (p (.inl i)))
lemma slat_zero (c: (Hy ℕ)) (i:Pixel E):slat c i 0=1:=by refine (ask (ad (ad (ad sx (job E)) c) i) _).use ?_;rintro⟨⟨⟨_,je⟩,c⟩,i⟩;funext;simp
private def course (c:(Hy ℕ)) (y:Strings E) (s:Finset (Dot E)):Wave E:=
 (by refine (im (ad (ad (ad sx (job E)) c) y) _).pick ?_;rintro⟨⟨⟨_,je⟩,c⟩,y⟩;exact λ p=> ∏ i∈s,je.gate c (y i) (p (.inl i)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma mark_prod (c:(Hy ℕ)) (y:Strings E):
   mark c y= ∏ i:Dot E,slat c (std i) (y (std i)):=by
 suffices h:∀ s:Finset (Dot E),course c y s= ∏ i∈s,slat c (std i) (y (std i)) by
   rw[← h]
   unfold course;exact (ask (ad (ad (ad sx (job E)) c) y) _).use fun _=>rfl
 intro s
 induction s using Finset.induction with
 | empty=>
   rw[Finset.prod_empty]
   unfold course;refine (ask (ad (ad (ad sx (job E)) c) y) _).use ?_;rintro⟨⟨⟨_,je⟩,c⟩,y⟩;funext;simp
 | insert i s hi ih=>
   rw[Finset.prod_insert hi, ← ih]
   apply arr_ext
   intro p
   rw[NF.row_mul]
   unfold course
   refine (ask (ad (ad (ad (ad sx (job E)) c) y) p) _).use ?_
   rintro⟨⟨⟨⟨_,je⟩,c⟩,y⟩,p⟩
   exact Finset.prod_insert hi
def Batten (c:(Hy ℕ)) (y:Strings E):=
 Stringed y∧ ∀ i,hvHeight E (resolve E c (y i))≤allot
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma Batten.watch_slat {c:(Hy ℕ)} {y:Strings E} (h:Batten c y) (i):
  Watch breeze (slat c i (y i)):=by
 refine⟨(Q_pos _).le,λ p=> ?_⟩
 have k:depthN E^4≤watchN:=by
  have e: (depthN E: (Hy ℝ)) ^ 4≤watchN:=by rw[depthN_cast,←pow_mul];exact depthWatch (8*4)
  rw[← hnatCast_pow] at e;exact hnatCast_le.mp e
 refine Ward.mono ?_ k (h.2 i)
 have l:=h.1 i
 generalize y i=v at l ⊢
 revert l
 refine (ask (ad (ad (ad (ad (ad sx (job E)) c) i) v) p) _).use ?_
 rintro⟨⟨⟨⟨⟨_,je⟩,c⟩,i⟩,v⟩,p⟩ l
 exact (Job.gate_stamp je c (E.level_mono je.d_dvd l) _).ward
lemma Batten.slat_buoy {c:(Hy ℕ)} {y:Strings E} (h:Batten c y) (i):
  Buoy (slat c i (y i)):=
 .watch (h.watch_slat i) (Grow.refl _)
lemma Batten.mark_buoy {c:(Hy ℕ)} {y:Strings E} (h:Batten c y):
  Buoy (mark c y):=by rw[mark_prod];exact .prod (λ _=> h.slat_buoy _) _
open Keys
private lemma stamp {j:Job E} {p:Board j→Grid j.d} {d:ℤ} {u v:Board j→j.K}
  (w:j.Wick (λ i=>(p i).val.up) d 0 (u/v)) (k:ℕ) (g:d≤2*k):
  Cuts k ((basic j false).read ∘ p) ((basic j true).read ∘ p) 1 1 u v:=by
 have⟨z,h⟩:=w.below
 have r (b):=(basic j b).reads p (λ i=>(p i).val.up) (λ _=>pr_up _)
 exact cuts_unary (h.trans ((r false).cover (r true) (basic_label_ne _) g))
def rungDeg (E:Env):=3+E.ℓ^2
private lemma pair_stamp {j:Job E} (c:ℕ) {y z:Z}
  (hy:pr y∈j.main) (hz:pr z∈j.main) (p:Board j→Grid j.d):
  Cuts (rungDeg E) ((basic j false).read ∘ (c•p)) ((basic j true).read ∘ (c•p)) 1 1
   ((j.gate c y ∘ p)*(j.gate c z ∘ p)) (j.gate c (y+z) ∘ p):=
 stamp (d:=3) (Job.wick_pair hy hz c p (λ _=> pr_up _)) _ (by unfold rungDeg;omega)
private lemma step_stamp {j:Job E} {c:ℕ} {y:Z}
  (hy:pr y∈j.main) (hc:c*E.ℓ∣ j.d) (p:Board j→Grid j.d):
  Cuts (rungDeg E) ((basic j false).read ∘ (c•p)) ((basic j true).read ∘ (c•p)) 1 1
   (j.gate c y ∘ p) (j.gate (c*E.ℓ) y ∘ p):=
 stamp (Job.wick_step hy hc p (λ _=> pr_up _)) _ (by unfold rungDeg;push_cast;linarith [sq_nonneg (E.ℓ:ℤ)])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma cut_pair (c:(Hy ℕ)) (i:Pixel E) {y z:Strings E}
  (hy:Stringed y) (hz:Stringed z):
  Cut (rungDeg E) (pin c i (std false)) (pin c i (std true)) 1 1
   (slat c i (y i)*slat c i (z i)) (slat c i ((y+z) i)):=by
 rw[pin,pin,test_spike,test_spike]
 rw[Arr.add_apply]
 revert hy hz;refine (ask (ad (ad (ad (ad (ad sx (job E)) c) i) y) z) _).use ?_;rintro⟨⟨⟨⟨⟨_,je⟩,c⟩,i⟩,y⟩,z⟩ hy hz
 exact pair_stamp c (stringed_main _ _ hy i) (stringed_main _ _ hz i) (λ p=>p (.inl i))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma cut_step (c:(Hy ℕ)) (i:Pixel E) {y:Strings E} (hy:Stringed y)
  (hc:c*std E.ℓ∣ masterN E):
  Cut (rungDeg E) (pin c i (std false)) (pin c i (std true)) 1 1
   (slat c i (y i)) (slat (c*std E.ℓ) i (y i)):=by
 rw[pin,pin,test_spike,test_spike]
 rw[internal_dvd] at hc
 revert hy hc;refine (ask (ad (ad (ad (ad sx (job E)) c) i) y) _).use ?_;rintro⟨⟨⟨⟨_,je⟩,c⟩,i⟩,y⟩ hy hc
 exact step_stamp (stringed_main _ _ hy i) hc (λ p=>p (.inl i))
end Igneous.Freeze
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Rung
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf
variable {E:Env}
variable {g:Scale} {A:Arena g} {V:A.Obj}
def shill (E:Env):ℕ:=rungDeg E+2*(1+Fintype.card (Recto (rungDeg E)))
def ballast (E:Env):ℕ:=E.r*shill E
namespace Reef
variable (R:Reef E V) (X:V.Pt)
def Paid (c:(Hy ℕ)) (r:g.R):=
 R.Calm X r∧ ∀ i s,R.splash X (pin c i s)≤r
variable {R X} {c:(Hy ℕ)} {r:g.R}
lemma Paid.one (p:R.Paid X c r)
   (i) {u v:Wave E} (hu:Buoy u) (hv:Buoy v)
   (cut:Cut (rungDeg E) (pin c i (std false)) (pin c i (std true)) 1 1 u v):
   R.spray X u v≤shill E*r:=by
 apply (R.cut_bound_unary X (pin_buoy ..) (pin_buoy ..) p.1 hu hv cut).trans
 unfold shill
 push_cast
 rw[add_mul,mul_assoc,add_mul,one_mul]
 gcongr <;> apply p.2
variable {y z:Strings E}
lemma Paid.step (p:R.Paid X c r) (hc:c*std E.ℓ∣ masterN E)
  (hy:Batten c y) (hy' :Batten (c*std E.ℓ) y):
  R.spray X (mark c y) (mark (c*std E.ℓ) y)≤ballast E*r:=by
 rw[mark_prod,mark_prod]
 apply (R.spray_prod X (λ _=>hy.slat_buoy _) (λ _=>hy'.slat_buoy _) _).trans
 refine (Finset.sum_le_sum (λ i _=>p.one _ (hy.slat_buoy (std i))
  (hy'.slat_buoy _) (cut_step _ _ hy.1 hc))).trans_eq ?_
 simp [Dot,ballast,mul_assoc]
lemma Paid.jitter (p:R.Paid X c r)
  (hy:Batten c y) (hz:Batten c z) (hp:Batten c (y+z)):
  R.spray X (mark c y*mark c z) (mark c (y+z))≤ballast E*r:=by
 rw[mark_prod,mark_prod,mark_prod,← Finset.prod_mul_distrib]
 apply (R.spray_prod X (λ _=>(hy.slat_buoy _).mul (hz.slat_buoy _))
  (λ _=>hp.slat_buoy _) _).trans
 refine (Finset.sum_le_sum (λ i _=>p.one _ ((hy.slat_buoy (std i)).mul (hz.slat_buoy _))
  (hp.slat_buoy _) (cut_pair _ _ hy.1 hz.1))).trans_eq ?_
 simp [Dot,ballast,mul_assoc]
end Reef
end Igneous.Freeze
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Climb
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf
variable {E:Env}
variable {g:Scale} {A:Arena g} {V:A.Obj}
open NSA.P743Read NSA.ShelfModel
private lemma succLE {i n:Hy ℕ} (h:i< n):i+1≤n:=by
 have⟨j,_,_,a,b⟩:=pair_rep_hy i n
 exact (predRep₂ (· ≤ ·) (mapRep₂ (· + ·) a (rep_std j 1)) b).mpr
   ((predRep₂ (· < ·) a b).mp h)
private lemma natP (n:Hy ℕ):0≤(hnatCast n:Hy ℝ):=by
 rw[← show (hnatCast 0:Hy ℝ)=0 from hnatCast_zero,hnatCast_le]
 exact zero_le
private lemma ladder_aux (f:(Hy ℕ)→g.R) (t:(Hy ℕ)→(Hy ℝ)) (lt:Legal t)
  (lf:Legal f) (n:(Hy ℕ)) (hn:g.Mod n)
  (m:∀ i≤n,g.Mod (t i))
  (step:∀ i< n,f (i+1)≤f i+g.res (t (i+1) - t i)):
  f n - g.res (t n)≤f 0 - g.res (t 0):=by
 let u (i:(Hy ℕ)):=g.res (t (min i n))
 have lu:Legal u:=
  Scale.legal_res_of_mod (by
   refine legal_fun λ _ i hi=>lt.map ?_
   exact Lift.plot_map₂ (min:ℕ→ℕ→ℕ) hi (legal_all n).plot) λ i=>m _ (min_le_right ..)
 have e (i) (h:i≤n):u i=g.res (t i):=by unfold u;rw[min_eq_left h]
 rw[← e n le_rfl, ← e 0 zero_le]
 exact Legal.descend (f:=λ i=>f i - u i)
  (legal_fun λ _ _ h=>(Scale.legal_sub.map (lf.map h)).app (lu.map h)) hn λ i h=>by
  have hi:i+1≤n:=succLE h
  rw[e i h.le,e _ hi]
  have r:=step i h
  rw[Scale.res_sub (m _ hi) (m _ h.le)] at r
  linarith
open NSA.Transfer
private lemma hp_add (p:ℕ) (m n:Hy ℕ):
   (std p:Hy ℕ)^(m+n)=std p^m*std p^n:=by
 have⟨j,x,y,a,b⟩:=pair_rep_hy m n
 have s:=rep_std j p
 exact ((mapRep₂ (· ^ ·) s (mapRep₂ (· + ·) a b)).eq_iff
   (mapRep₂ (· * ·) (mapRep₂ (· ^ ·) s a) (mapRep₂ (· ^ ·) s b))).mpr
   (.of_forall λ _=>pow_add ..)
private lemma factor {p:ℕ} (hp:p.Prime) {m n:Hy ℕ}
   (h:m∣(std p:Hy ℕ)^n):∃ i:Hy ℕ,i≤n∧m=std p^i:=by
 have⟨j,x,y,a,b⟩:=pair_rep_hy m n
 have s:=rep_std j p
 have e:=mapRep₂ (· ^ ·) s b
 rw[internal_dvd] at h
 have d:=(predRep₂ (· ∣ ·) a e).mp h
 refine (tr_ex _ _ _ (λ s i=>i≤y s∧x s=p^i) (rep_std j ℕ) (λ i r _ l=>
   tr_and _ _ _ _ (predRep₂ (· ≤ ·) l (b.reidx r))
     ((a.reidx r).eq_iff (mapRep₂ (· ^ ·) (s.reidx r) l)))).mpr ?_
 exact d.mono λ _ t=>(Nat.dvd_prime_pow hp).mp t
private lemma limDvd {r b:Hy ℕ} (h:r∣ b) (hb:b≠0):
   (hnatCast r:Hy ℝ)≤hnatCast b:=by
 have⟨j,_,_,a,b'⟩:=pair_rep_hy r b
 rw[internal_dvd] at h
 rw[hnatCast_le]
 exact (predRep₂ (· ≤ ·) a b').mpr
   (((predRep₂ (· ∣ ·) a b').mp h).and (neq_std b' 0 hb) |>.mono λ _ ⟨p,q⟩ =>
     Nat.le_of_dvd (Nat.pos_of_ne_zero q) p)
private lemma mulPowDvd (p:ℕ) (a:Hy ℕ) {i n:Hy ℕ} (h:i≤n):a*std p^i∣ a*std p^n:=by
 apply mul_dvd_mul_left
 have⟨j,_,_,b,c⟩:=pair_rep_hy i n
 have s:=rep_std j p
 rw[internal_dvd]
 exact (predRep₂ (· ∣ ·) (mapRep₂ (· ^ ·) s b) (mapRep₂ (· ^ ·) s c)).mpr
   (((predRep₂ (· ≤ ·) b c).mp h).mono λ _ x=>pow_dvd_pow p x)
private lemma down {x y:Hy ℝ} (p:0≤x) (e:x≤y) (m:g.Mod y):g.Mod x:=
 (Grow.of_abs_le (g:=g.v) (by rw[abs_of_nonneg p];exact e.trans (le_abs_self _))).trans m
private lemma depthEq27 (E:Env):masterN E=std E.ℓ^depthN E:=by
 exact (ask (ad sx (job E)) _).use fun _=>rfl
private def rung (E:Env) (a i:(Hy ℕ)):=a*std E.ℓ^i
variable {a b:(Hy ℕ)}
private lemma climb_to (ab:a∣ b) (hb:b∣ masterN E):
  ∃ n:(Hy ℕ),n≤depthN E∧rung E a n=b:=by
 have eq:masterN E=std E.ℓ^depthN E:=depthEq27 E
 obtain⟨m,rfl⟩:=ab
 have hm:=dvd_trans (dvd_mul_left m a) hb
 rw[eq] at hm
 obtain⟨n,s,rfl⟩:=factor E.ell.prop hm
 exact⟨n,s,rfl⟩
lemma rung_le {r:(Hy ℕ)} (h:r∣ b) (hb:b∣ masterN E):(r:(Hy ℝ))≤b:=by
 exact limDvd h (λ e=> (masterN_pos E).ne' (by rw[e,zero_dvd_iff] at hb;exact hb))
def levelCharge (ρ:(Hy ℝ)) (c:(Hy ℕ)):=
 ρ*(c:(Hy ℝ))^2
private lemma doubles {ρ:(Hy ℝ)} (p:0≤ρ) (c:(Hy ℕ)):
  2*levelCharge ρ c≤levelCharge ρ (c*std E.ℓ):=by
 have e:(2:Hy ℝ)≤(E.ℓ:Hy ℝ):=by
  exact_mod_cast E.ell.prop.two_le
 rw[levelCharge,levelCharge,hnatCast_mul,hnatCast_std,mul_pow,← mul_assoc ρ,mul_comm (2:Hy ℝ)]
 exact mul_le_mul_of_nonneg_left (by nlinarith only [e]) (mul_nonneg p (sq_nonneg _))
open NSA.Transfer.Prog
private abbrev j27 (E:Env):=Σ _:Unit,Job E
private abbrev c27 (E:Env):=Σ _:j27 E,ℕ
private abbrev t27 (E:Env):=Σ _:c27 E,Dot E→Z
private abbrev ctx27 {E:Env} (y:Strings E) (c:Hy ℕ):Context (t27 E):=
 ad (ad (ad sx (job E)) c) y
private abbrev w27 {E:Env} (t:t27 E):=Keys.Board t.1.1.2→t.1.1.2.K
private def wt27 {E:Env} (y:Strings E) (c:Hy ℕ):Val (ctx27 y c) (Wave E) w27:=
 (im (ctx27 y c) (Wave E)).val
private def m27 {E:Env} (t:t27 E):w27 t:=Keys.mark t.1.1.2 t.1.2 t.2
private def envJ27 (E:Env):NSA.Transfer.Prog.Env (j27 E):=(ad sx (job E)).e
private def envC27 (E:Env) (c:Hy ℕ):NSA.Transfer.Prog.Env (c27 E):=push _ (fun _=>ℕ) (fixed ℕ) (envJ27 E) c
private def envT27 {E:Env} (y:Strings E) (c:Hy ℕ):NSA.Transfer.Prog.Env (t27 E):=push _ (fun _=>Dot E→Z) (Strings E) (envC27 E c) y
private theorem plotC27 {P:Probe} (E:Env) {t:P→Hy ℕ} (h:Plot t):
 Plot (fun i=>envC27 E (t i)):=by
 unfold envC27
 exact plot_push (I:=P) (j27 E) (fun _=>ℕ) (A:=fun _=>fixed ℕ) (x:=t) (e:=fun _=>envJ27 E) (legal_all (envJ27 E) P) h
private theorem plotT27 {P:Probe} {E:Env} (y:Strings E) {t:P→Hy ℕ} (h:Plot t):
 Plot (fun i=>envT27 y (t i)):=by
 unfold envT27
 exact plot_push (I:=P) (c27 E) (fun _=>Dot E→Z) (A:=fun _=>Strings E) (x:=fun _=>y)
  (e:=fun i=>envC27 E (t i)) (plotC27 E h) (legal_all y P)
private theorem plot27 {P:Probe} {E:Env} (y:Strings E) {t:P→Hy ℕ} (h:Plot t):
 Plot (fun i=>(ctx27 y (t i)).e):=by
 rw[show (fun i=>(ctx27 y (t i)).e)=(fun i=>envT27 y (t i)) from funext fun _=>rfl]
 exact plotT27 y h
private theorem legalMark27 {E:Env} (y:Strings E):Legal (fun c:Hy ℕ=>mark c y):=by
 refine legal_fun fun P t h=>?_
 exact plot_read (t27 E) w27 m27 (A:=fun _=>Wave E) (e:=fun i=>(ctx27 y (t i)).e) (h:=fun i=>by
   obtain⟨j,s,g⟩:=(ctx27 y (t i)).ok
   exact fits _ _ _ _ _ _ ((ctx27 y (t i)).sound g) ((wt27 y (t i)).get g)) (plot27 y h)
namespace Reef
variable (R:Reef E V) (X:V.Pt)
set_option maxHeartbeats 2000000 in
lemma climb {ρ δ:(Hy ℝ)} (depth:g.Mod (depthN E))
   (ab:a∣ b) (hb:b∣ masterN E)
   (pr:0≤ρ) (pd:0≤δ) (mr:g.Mod (levelCharge ρ b)) (md:g.Mod δ)
   (pay:∀ r,a∣ r→ r∣ b→R.Paid X r (g.res (δ+levelCharge ρ r)))
   (y:Strings E) (hy:∀ r,a∣ r→ r∣ b→Batten r y):
   R.spray X (mark a y) (mark b y)≤
     g.res (ballast E*(depthN E*δ+levelCharge ρ b)):=by
 have⟨n,t,e⟩:=climb_to ab hb
 let r (i):=rung E a i
 have r0:r 0=a:=by
   unfold r rung
   have u:=mapStd₂ (λ a b:ℕ=>a^b) E.ℓ 0
   rw[show (std E.ℓ:Hy ℕ)^(0:Hy ℕ)=1 from u.trans (congrArg std (pow_zero _)),mul_one]
 have rs (i):r (i+1)=r i*std E.ℓ:=by
   unfold r rung
   rw[hp_add,mul_assoc]
   have u:=mapStd₂ (λ a b:ℕ=>a^b) E.ℓ 1
   rw[show (std E.ℓ:Hy ℕ)^(1:Hy ℕ)=std E.ℓ from u.trans (congrArg std (pow_one _))]
 have ar (i):a∣ r i:=dvd_mul_right _ _
 have rb {i} (h:i≤n):r i∣ b:=by
   rw[← e];exact mulPowDvd E.ℓ a h
 let F i:=R.spray X (mark a y) (mark (r i) y)
 let B:(Hy ℝ):=ballast E
 let tkn (i:(Hy ℕ)):=B*(i*δ+levelCharge ρ (r i))
 have td (i) (h:i≤n):0≤(i:(Hy ℝ))∧(i:(Hy ℝ))≤depthN E:=by
   exact⟨natP i,hnatCast_le.mpr (h.trans t)⟩
 have bp0:0≤(ballast E:Hy ℝ):=Nat.cast_nonneg _
 have bm:g.Mod (ballast E:Hy ℝ):=g.mod_std (ballast E:ℝ)
 have nn (i):0≤(r i:Hy ℝ):=natP _
 have im (i) (h:i≤n):g.Mod i:=down (td i h).1 (td i h).2 depth
 have jm (i) (h:i≤n):g.Mod (levelCharge ρ (r i)):=
   down (mul_nonneg pr (sq_nonneg _))
     (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn i) (rung_le (rb h) hb) 2) pr) mr
 have tm (i) (h:i≤n):g.Mod (tkn i):=bm.mul (((im i h).mul md).add (jm i h))
 have step (i) (h:i< n):F (i+1)≤F i+g.res (tkn (i+1) - tkn i):=by
   have h' :i+1≤n:=succLE h
   apply (R.triangle X _ (mark (r i) y) _).trans
   have bp:=pay _ (ar i) (rb h.le)
   have h₁:=hy _ (ar i) (rb h.le)
   have h₂:=hy _ (ar _) (rb h')
   have h₃: r (i+1)∣ masterN E:=by
     have v:=rb h'
     exact dvd_trans v hb
   refine add_le_add le_rfl ?_
   rw[rs] at h₂ h₃ ⊢
   apply (bp.step h₃ h₁ h₂).trans
   have diff: B*(δ+levelCharge ρ (r i))≤tkn (i+1) - tkn i:=by
     unfold tkn
     rw[← mul_sub,rs,hnatCast_add,hnatCast_one]
     apply mul_le_mul_of_nonneg_left _ bp0
     linarith only [doubles (E:=E) pr (r i)]
   unfold B at diff
   have mm:g.Mod (δ+levelCharge ρ (r i)):=md.add (jm i h.le)
   rw[← g.res_natCast, ← g.res_mul bm mm]
   exact (Scale.res_le_iff (bm.mul mm) ((tm _ h').sub (tm _ h.le))).mpr (.of_le diff)
 have lr:Legal r:=by
   refine legal_fun λ _ i hi=> ?_
   unfold r rung
   exact Lift.plot_map₂ (· * ·) (legal_all a).plot
     (Lift.plot_map₂ (· ^ ·) (legal_all (std E.ℓ)).plot hi)
 have ltkn:Legal tkn:=by
   refine legal_fun λ _ i hi=> ?_
   have hr:=lr.map hi
   unfold tkn levelCharge
   simp only [sq]
   have f:=Lift.plot_map (λ j:ℕ=>(j:ℝ)) hr
   exact Lift.plot_map₂ (· * ·) (legal_all B).plot
     (Lift.plot_map₂ (· + ·) (Lift.plot_map₂ (· * ·)
       (Lift.plot_map (λ j:ℕ=>(j:ℝ)) hi) (legal_all δ).plot)
       (Lift.plot_map₂ (· * ·) (legal_all ρ).plot (Lift.plot_map₂ (· * ·) f f)))
 have lF:Legal F:=by
   refine legal_fun λ _ i hi=> ?_
   have hr:=lr.map hi
   unfold F
   refine ((R.legal_spray.app (legal_all X)).app (legal_all (mark a y))).map ?_
   exact (legalMark27 y).map hr
 have h:=ladder_aux F tkn ltkn lF n
   (im n le_rfl) tm step
 have f0:F 0=0:=by unfold F;rw[r0,R.spray_self]
 have fn:F n=R.spray X (mark a y) (mark b y):=by unfold F r;rw[e]
 have z:0≤n:=zero_le
 have t0:0≤tkn 0:=mul_nonneg bp0
   (add_nonneg (mul_nonneg (td _ z).1 pd) (mul_nonneg pr (sq_nonneg _)))
 have tn:tkn n≤ballast E*(depthN E*δ+levelCharge ρ b):=by
   unfold tkn B r;rw[e]
   exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (td n le_rfl).2 pd) le_rfl) bp0
 rw[← fn];rw[f0] at h
 have e0:=(Scale.res_le_iff g.mod_zero (tm 0 z)).mpr (.of_le t0)
 rw[Scale.res_zero] at e0
 exact (show F n≤g.res (tkn n) by linarith only [h,e0]).trans
   ((Scale.res_le_iff (tm _ le_rfl) (bm.mul ((depth.mul md).add mr))).mpr (.of_le tn))
end Reef
end Igneous.Freeze
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Torch
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square
namespace BrEval
open NF NSA.Transfer.Prog NSA.P743Read NSA.ShelfModel NSA.Transfer
abbrev D:=Σ _:(Σ _:Root StationField,Type),Type
abbrev M (r:D):=r.1.2→Matrix r.2 r.2 r.1.1.2.K
variable {z:Params}
set_option maxHeartbeats 2500000 in
private lemma mul (A B:z.branch) (σ:z.k.Gal):(A*B) σ=A σ*B σ:=by
 have⟨j,k,l,a,b⟩:=pair_rep_hy z.k z.L
 have⟨r,_,d⟩:=reindex_of_eventually ((rep_finite b).mp z.finite.out)
 have G:=rep_Gal (a.reidx r)
 have T:=rep_arr G (rep_mat (a.reidx r) (b.reidx r) (b.reidx r))
 have⟨s,u,x⟩:=T.exists_rep A
 have⟨t,v,y⟩:=(T.reidx s).exists_rep B
 have⟨w,_,e⟩:=((G.reidx s).reidx t).exists_rep σ
 have h:=(((a.reidx r).reidx s).reidx t).reidx w
 have i:=(((b.reidx r).reidx s).reidx t).reidx w
 have g:=rep_Gal h
 have m:=rep_mat h i i
 have f:=models_push _ (λ _=>Type) _ _ z.L _ _ (model₂ h g) i
 have o:=models_push D M _ _ A _ _ f ((x.reidx t).reidx w)
 have p:=models_push _ (λ r:Sigma M=>M r.1) _ _ B _ _ o (y.reidx w)
 let N:=Σ r:Sigma M,M r.1
 let W:= {r:N//Finite r.1.1.2}
 let d' :=λ a=>d (s (t (w a)))
 have q:=models_assumeProof N (λ r=>Finite r.1.1.2) _ _ z.finite.out _ d' p
 have u:=rep_read _ (λ r:W=>M r.val.1.1)
  (λ r=>letI:=r.property;letI:=Fintype.ofFinite r.val.1.1.2;r.val.1.2*r.val.2)
  _ _ (fits _ _ _ _ _ _ q (rep_arr g m)) _ q
 exact Rep.unique (rep_ieval g m u e) (rep_mmul h i i i
  (rep_ieval g m ((x.reidx t).reidx w) e) (rep_ieval g m (y.reidx w) e) z.finite.out d')
set_option maxHeartbeats 2000000 in
private lemma smul (q:z.k.K) (A:z.branch) (σ:z.k.Gal):(q•A) σ=q•A σ:=by
 have⟨j,k,l,a,b⟩:=pair_rep_hy z.k z.L
 have G:=rep_Gal a
 have⟨s,_,x⟩:=(rep_K a).exists_rep q
 have⟨t,_,y⟩:=((rep_arr G (rep_mat a b b)).reidx s).exists_rep A
 have⟨w,_,e⟩:=((G.reidx s).reidx t).exists_rep σ
 have h:=((a.reidx s).reidx t).reidx w
 have i:=((b.reidx s).reidx t).reidx w
 have g:=rep_Gal h
 have m:=rep_mat h i i
 have f:=models_push _ (λ _=>Type) _ _ z.L _ _ (model₂ h g) i
 let C (r:D):=r.1.1.2.K
 have o:=models_push D C _ _ q _ _ f ((x.reidx t).reidx w)
 have p:=models_push _ (λ r:Sigma C=>M r.1) _ _ A _ _ o (y.reidx w)
 have u:=rep_read _ (λ r:(Σ r:Sigma C,M r.1)=>M r.1.1) (λ r=>r.1.2•r.2)
  _ _ (fits _ _ _ _ _ _ p (rep_arr g m)) _ p
 exact Rep.unique (rep_ieval g m u e) (rep_matrixSMul h i i ((x.reidx t).reidx w) (rep_ieval g m (y.reidx w) e))
private lemma ht (A:z.branch) (t:Hy ℝ) (h:∀ σ,NF.ht (A σ)≤t):NF.heightAll A≤t:=by
 have⟨j,k,l,a,b⟩:=pair_rep_hy z.k z.L
 have g:=rep_Gal a
 have m:=rep_mat a b b
 have⟨r,x,f⟩:=(rep_arr g m).exists_rep A
 have⟨s,y,u⟩:=(rep_std r.stage ℝ).exists_rep t
 have p:=(a.reidx r).reidx s
 have q:=(b.reidx r).reidx s
 have e:=rep_Gal p
 have v:=f.reidx s
 have c:=(tr_all _ _ (λ σ=>NF.ht (A σ)≤t)
   (λ i σ=>rowHt (x (s i) σ)≤y i) e (λ _ w _ hw=>
     predRep₂ (· ≤ ·) (rep_ht (p.reidx w) (q.reidx w) (q.reidx w)
       (rep_ieval (e.reidx w) ((rep_mat p q q).reidx w) (v.reidx w) hw)) (u.reidx w))).mp h
 exact (predRep₂ (· ≤ ·) (rep_heightAll p q v) u).mpr (c.mono λ _ b=>ciSup_le b)
end BrEval
variable (z:Archive)
abbrev Rest:=ProdObj (Active z.E) (Pack z.E)
abbrev Vibe:=Arr z.Spect (Wave z.E)
abbrev Swarm:=Arr z.k.Gal (Vibe z)
abbrev Steps:=Arr z.Spect (fixed ℤ)
structure Torch where
 level:Level
 keys:Console z.E (Rest z)
variable {z}
def uniform (v:Vibe z):Swarm z:=iconst _ v
lemma uniform_apply (v:Vibe z) (σ):uniform v σ=v:=iconst_apply ..
namespace Torch
variable (T:Torch z)
def y:Strings z.E:=labels z.E T.level
def c:(Hy ℕ):=levelC z.E T.level ver
def eta:(Hy ℝ):=levelPrice z.E T.level ver
lemma y_good:Stringed T.y:=labels_stringed _
lemma c_dvd:T.c∣ masterN z.E:=levelC_dvd ..
lemma eta_pos:0< T.eta:=levelPrice_pos ..
def vertical (v:Vibe z):z.main.mat:=T.keys.cast v
def branch (u:Swarm z):z.main.branch:=
 (by refine (im (ad (ad (ad (ad (ad sx (job z.E)) z.Spect) (Rest z)) T.keys) u) _).pick ?_;rintro⟨⟨⟨⟨⟨_,jz⟩,spc⟩,rest⟩,az⟩,u⟩;exact λ σ=>Pas.bundle (λ i=>Keys.mat az (u σ i)))
open NSA.Transfer NSA.ShelfModel NSA.Transfer.Prog NSA.P743Read in
set_option maxHeartbeats 1500000 in
lemma branch_apply (u:Swarm z) (σ):T.branch u σ=T.vertical (u σ):=by
 let a:=ad sx (job z.E)
 let b:=ad a z.Spect
 let c:=ad b (Rest z)
 let d:=ad (ad c T.keys) u
 obtain⟨j,s,h⟩:=d.ok
 have g:=(im a (field z.E).Gal).val.get (s:=fun i=>(s i).1.1.1.1) h.1.1.1.1
 have v:=(im b (Vibe z)).val.get (s:=fun i=>(s i).1.1.1) h.1.1.1
 have m:=(im c z.main.mat).val.get (s:=fun i=>(s i).1.1) h.1.1
 have t:Rep j (T.branch u) (fun i σ=>Pas.bundle (fun x=>Keys.mat (s i).1.2 ((s i).2 σ x))):=by
  unfold branch Image.pick
  exact rep_read _ _ _ _ _ _ _ (d.sound h)
 obtain⟨r,f,e⟩:=g.exists_rep σ
 have w:=d.ext h r
 have y:=rep_ieval (g.reidx r) (v.reidx r) w.2 e
 refine (rep_ieval (g.reidx r) (m.reidx r) (t.reidx r) e).unique ?_
 let l:=ad (ad (ad (ad a (Rest z)) z.Spect) T.keys) (u σ)
 unfold vertical Console.cast Image.pick
 exact rep_read _ _ _ _ _ _ _ (l.sound
  (s:=fun i=>⟨⟨⟨⟨(s (r i)).1.1.1.1,(s (r i)).1.1.2⟩,(s (r i)).1.1.1.2⟩,(s (r i)).1.2⟩,(s (r i)).2 (f i)⟩)
  ⟨⟨⟨⟨w.1.1.1.1,w.1.1.2⟩,w.1.1.1.2⟩,w.1.2⟩,y⟩)
lemma branch_uniform (v:Vibe z):
  T.branch (uniform v)=z.main.vert (T.vertical v):=by
 exact arr_ext λ σ=> by rw[branch_apply,uniform_apply,Params.vert_apply]
lemma branch_mul (u v:Swarm z):
  T.branch (u*v)=T.branch u*T.branch v:=by
 refine arr_ext λ σ=> ?_
 rw[branch_apply,NF.stack_mul]
 have e:(T.branch u*T.branch v) σ=T.branch u σ*T.branch v σ:=BrEval.mul ..
 rw[e,branch_apply,branch_apply]
 exact T.keys.cast_mul ..
lemma branch_one:T.branch 1=1:=by
 refine arr_ext λ σ=> ?_
 rw[branch_apply,NF.stack_one]
 have e:(1:z.main.branch) σ=1:=iconst_apply _ _
 rw[e];exact T.keys.cast_one
lemma branch_comm (u v:Swarm z):
  T.branch u*T.branch v=T.branch v*T.branch u:=by
 rw[← branch_mul,← branch_mul,show u*v=v*u from
  arr_ext λ a=>arr_ext λ b=>arr_ext λ c=>by
   simp only [NF.stack_mul,NF.rows_mul,NF.row_mul]
   exact Harp.readMulComm ..]
def pivot (k:Steps z):Swarm z:=
 (by refine (im (ad (ad (ad (ad sx (job z.E)) z.Spect) T.y) k) _).pick ?_;rintro⟨⟨⟨⟨_,jz⟩,spc⟩,yy⟩,k⟩;exact λ σ i=>Keys.chip jz (k i•Keys.gauge jz yy σ))
def flagAt (c:(Hy ℕ)) (k:Steps z):Vibe z:=
 (by refine (im (ad (ad (ad (ad (ad sx (job z.E)) z.Spect) T.y) c) k) _).pick ?_;rintro⟨⟨⟨⟨⟨_,jz⟩,spc⟩,yy⟩,c⟩,k⟩;exact λ i=>Keys.mark jz c (k i•yy))
def flag (k:Steps z):=T.flagAt T.c k
def rock (k:Steps z):Swarm z:=
 T.pivot k*uniform (T.flag k)
lemma pivot_apply (k:Steps z) (σ i):
  T.pivot k σ i=chip (k i•gauge T.y σ):=by exact (ask (ad (ad (ad (ad (ad (ad sx (job z.E)) z.Spect) T.y) k) σ) i) _).use fun _=>rfl
lemma flagAt_apply (c) (k:Steps z) (i):
  T.flagAt c k i=mark c (k i•T.y):=by
 let q:Strings z.E:=by
  refine (im (ad (ad sx T.y) (k i)) _).pick ?_
  rintro⟨⟨_,y⟩,j⟩;exact j•y
 have e:k i•T.y=q:=by
  apply arr_ext;intro r;rw[grid_smul]
  refine (ask (ad (ad (ad sx T.y) (k i)) r) _).use ?_
  rintro⟨⟨⟨_,y⟩,j⟩,r⟩;rfl
 rw[e]
 exact (ask (ad (ad (ad (ad (ad (ad sx (job z.E)) z.Spect) T.y) c) k) i) _).use fun _=>rfl
lemma flag_apply (k:Steps z) (i):
  T.flag k i=mark T.c (k i•T.y):=T.flagAt_apply ..
lemma rock_apply (k:Steps z) (σ i):
  T.rock k σ i=tilt T.c T.y σ (k i):=by
 rw[rock,NF.stack_mul,NF.rows_mul,pivot_apply,uniform_apply,flag_apply,tilt]
lemma pivot_zero:T.pivot 0=1:=by
 refine arr_ext λ σ=>arr_ext λ i=>?_
 rw[pivot_apply,NF.stack_one,NF.rows_one,Arr.zero_apply,←chip_zero]
 congr 1
 generalize gauge T.y σ=q
 refine (ask (ad (ad sx (job z.E)) q) _).use ?_
 rintro⟨⟨_,j⟩,q⟩;funext i;exact zero_zsmul (q i)
lemma pivot_add (k m):T.pivot (k+m)=T.pivot k*T.pivot m:=by
 refine arr_ext λ σ=>arr_ext λ i=>?_
 rw[pivot_apply,NF.stack_mul,NF.rows_mul,pivot_apply,pivot_apply,Arr.add_apply,←chip_add]
 congr 1
 generalize gauge T.y σ=q;generalize k i=a;generalize m i=b
 refine (ask (ad (ad (ad (ad sx (job z.E)) q) a) b) _).use ?_
 rintro⟨⟨⟨⟨_,j⟩,q⟩,a⟩,b⟩;funext i;exact add_zsmul (q i) a b
lemma flag_zero:T.flag 0=1:=by
 refine arr_ext λ i=>?_
 rw[flag_apply,Arr.zero_apply,zero_smul,mark_zero,NF.rows_one]
lemma rock_zero:T.rock 0=1:=by
 apply arr_ext;intro σ
 apply arr_ext;intro i
 rw[rock_apply,NF.stack_one,NF.rows_one]
 rw[Arr.zero_apply]
 exact tilt_zero ..
lemma branch_hawser (P:Pas.zMat z.Spect) (u v:Swarm z)
  (h:∀ i j,P i j≠0→ ∀ σ,u σ j=v σ i):
  z.main.vert (z.k.hawser (Rest z) P)*T.branch u=
  T.branch v*z.main.vert (z.k.hawser (Rest z) P):=by
 refine arr_ext λ σ=> ?_
 have g (A B:z.main.branch):(A*B) σ=A σ*B σ:=BrEval.mul ..
 rw[g,g,branch_apply,branch_apply,Params.vert_apply]
 exact T.keys.cast_hawser (λ i j n=>h i j n σ)
end Torch
end Igneous.Freeze
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Safe
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Square
variable {z:Archive}
def Signal (r:(Hy ℝ)) (u:Swarm z):Prop:=
 ∀ σ i,Watch r (u σ i)
def Safe (u:Swarm z):Prop:=Signal (Q 100000000) u
variable {r:(Hy ℝ)} {u:Swarm z} (T:Torch z)
lemma Signal.mono (h:Signal r u) {s:(Hy ℝ)} (e:r≤s):Signal s u:=
 λ σ i=>(h σ i).mono e
lemma Signal.safe (h:Signal r u) (e:r≤Q 100000000):Safe u:=h.mono e
lemma signal_uniform {v:Vibe z} (h:∀ i,Watch r (v i)):
  Signal r (uniform v):=by intro σ i;rw[uniform_apply];exact h i
lemma Signal.full (h:Signal r u) (σ):
  z.main.Full (T.branch u σ):=by
 rw[T.branch_apply];exact T.keys.cast_full λ i=>(h σ i).lit
lemma Signal.clear (h:Signal r u) (σ):
  NF.Clears (T.branch u σ) (bill z.E) (fee z.E+pencilWidth*r):=by
 rw[T.branch_apply];exact T.keys.cast_clear (h σ)
lemma Signal.price (h:Signal r u):
  z.main.priceB (T.branch u)≤r+fee z.E/pencilWidth:=by
 have w:0< pencilWidth:=Q_pos _
 unfold Params.priceB
 rw[z.main_n,pencilWidthN_cast]
 exact (div_le_div_of_nonneg_right (NF.total_le_of_clears (h.clear T)) w.le).trans_eq
  (by field_simp;ring)
private lemma addFee {x y f:Hy ℝ} (p:0≤f) (e:Much 2 f (Q 211))
  (h:x≤y+f/Q 1000000000):AlmostLE (SlackS 600000000).v x y:=by
 let s:=SlackS 600000000
 have k:Grow (Q 510000000) (scale s.v) 1:=by
  rw[scale,abs_of_nonneg ((by norm_num: (0:Hy ℝ)≤2).trans s.two_le),max_eq_right s.two_le]
  have l:=(SlackS_cmp 600000000).1
  have u: Slack 600000000≤Q 510000000:=by
   have j:Grow (Slack 600000000) (Slack 600000000) 1:=
    ⟨1,by rw[abs_one,pow_one,mul_one];exact le_max_right _ _⟩
   exact (le_abs_self _).trans (by simpa only [Slack_zero,abs_of_pos (Q_pos _)] using
    (j.trans_much (Slack_gap (by decide:0 < 600000000))).abs_lt.le)
  apply l.mono_scale
  refine (Grow.of_abs_le ?_).trans (Grow.scale_self _)
  rw[abs_of_pos (scale_pos _),abs_of_pos (scale_pos _)]
  exact max_le_max le_rfl (by rw[abs_of_pos (Slack_positive _),abs_of_pos (Q_pos _)];exact u)
 have t:Much s.v (f/Q 1000000000) 1:=by
  intro r
  apply Q_gap (by decide:510000000 < 1000000000)
  have b:=(r.mono_scale k).mul (Grow.refl (Q 1000000000))
  rw[one_mul,div_mul_cancel₀ _ (Q_pos _).ne'] at b
  refine b.trans (e.grow.weaken.trans ⟨1,?_⟩)
  rw[abs_of_pos (Q_pos _),pow_one,abs_one,mul_one]
  exact (Q_strictMono.monotone (by decide : 211 ≤510000000)).trans
   ((le_abs_self _).trans (le_max_right _ _))
 have b:Grow s.v (max (x-y) 0) (f/Q 1000000000):=by
  apply Grow.of_abs_le
  rw[abs_of_nonneg (le_max_right _ _),abs_of_nonneg (div_nonneg p (Q_pos _).le)]
  exact max_le (sub_le_iff_le_add'.mpr h) (div_nonneg p (Q_pos _).le)
 exact b.trans_much t
lemma Signal.price_st (h:Signal r u):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.v) (z.main.priceB (T.branch u)) (r):=addFee (fee_size z.E).1 (fee_size z.E).2 (h.price T)
private lemma qm {i j:ℕ} (h:i≤j):(QS j).Mod (Q i):=
 (Scale.of_le (h:=Q_below i)).mp (QS_strictMono.monotone h)
private lemma qmle {i j:ℕ} (h:i<j) {x:Hy ℝ} (m:(QS i).Mod x):x≤Q j:=by
 by_contra! a
 apply (QS_strictMono h).not_ge
 apply (Scale.of_le (h:=Q_below j)).mpr
 exact Grow.trans (Grow.of_abs_le (by rw[abs_of_pos (Q_pos _)];exact a.le.trans (le_abs_self _))) m
private lemma fare {i j:ℕ} (a:2000 ≤ i) (b:i<j)
  {x w r e p s:Hy ℝ} (u:0<w) (h:|x|≤w*Q i)
  (m:Grow 2 r 1) (n:Grow 2 p 1) (f:0< e) (k:(Q 2000)⁻¹< e*p^2) (l:1≤s):
  r*(x/w)^2/e*(1+1/s)≤Q j:=by
 have t:(QS i).Mod (x/w):=by
  refine Grow.trans (Grow.of_abs_le ?_) (qm le_rfl)
  rw[abs_div,abs_of_pos u,abs_of_pos (Q_pos _)]
  exact (div_le_iff₀' u).mpr h
 have v:(QS i).Mod e⁻¹:=by
  refine Grow.trans (Grow.of_abs_le ?_) ((qm a).mul ((show (QS i).Mod p from n.weaken).pow 2))
  rw[abs_of_pos (inv_pos.mpr f)]
  apply le_trans _ (le_abs_self _)
  rw[←one_div,div_le_iff₀ f]
  rw[←one_div,div_lt_iff₀ (Q_pos _)] at k
  exact k.le.trans_eq (by ring)
 have d:(QS i).Mod (1/s):=by
  rw[one_div]
  refine Grow.of_abs_le ?_
  rw[abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le l)),abs_one]
  exact inv_le_one_of_one_le₀ l
 rw[div_eq_mul_inv (r*_)]
 exact qmle b ((((show (QS i).Mod r from m.weaken).mul (t.pow 2)).mul v).mul
  (((QS i).mod_one).add d))
lemma Safe.price (h:Safe u):
  z.main.priceB (T.branch u)≤z.main.d.v:=by
 have h:=Signal.price T h
 have ef:=(fee_size z.E).2
 have d:QS 200000000< z.main.d:=z.main.gaps_d.1
 have g:(QS 200000000).Mod (fee z.E):=
  ef.grow.weaken.trans (qm (by decide))
 have j:(QS 200000000).Mod (fee z.E/Q 1000000000):=by
  refine Grow.trans (Grow.of_abs_le ?_) g
  rw[abs_div,abs_of_pos (Q_pos _)]
  exact div_le_self (abs_nonneg _) (by simpa [abs_of_pos (Q_pos _)] using (Q_large 1000000000).2.abs_lt.le)
 have a:=((qm (by decide:100000000≤200000000)).add j)
 have y:=(Grow.trans_much a (Scale.lt_def.mp d)).abs_lt
 rw[abs_of_pos (zero_lt_two.trans_le z.main.d.two_le)] at y
 exact h.trans ((le_abs_self _).trans y.le)
lemma Safe.cheap (h:Safe u):z.main.CheapB (T.branch u):=by
 apply (Grow.of_abs_le (g:=z.main.d.v) ?_).trans (Grow.scale_self _)
 rw[abs_of_nonneg (z.main.priceB_nonneg _),abs_of_pos (Growth.scale_pos _)]
 exact (h.price T).trans ((le_abs_self _).trans (le_max_right _ _))
lemma Signal.cleared_ok (h:Signal r u):
  z.main.OkB (bill z.E•T.branch u):=by
 intro σ
 have e:(bill z.E•T.branch u) σ=bill z.E•T.branch u σ:=BrEval.smul (z:=z.main.toParams) ..
 rw[e]
 exact (h.clear T σ).integral
private lemma htB_le (s:Station) (b:s.k.K) (A:s.branch) (t:(Hy ℝ))
  (h:∀ σ,NF.ht (b•A σ)≤t):s.htB (b•A)≤t/s.n:=by
 unfold Params.htB
 exact div_le_div_of_nonneg_right (BrEval.ht _ _ λ σ=> by rw[BrEval.smul];exact h σ) (natP _)
lemma Signal.cleared_ht (h:Signal r u):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.v) (z.main.htB (bill z.E•T.branch u)) (r):=by
 have g:=htB_le z.main _ _ _ (λ σ=>(h.clear T σ).ht)
 rw[z.main_n,pencilWidthN_cast] at g
 have w:0< pencilWidth:=Q_pos _
 rw[add_div,mul_div_cancel_left₀ _ w.ne'] at g
 rw[add_comm] at g
 exact addFee (fee_size z.E).1 (fee_size z.E).2 g
def Tunable (k:Steps z):Prop:=
 ∀ i, |(k i:(Hy ℝ))| ≤shearBase*Q 80000000
namespace Torch
def stub (j:(Hy ℤ)):(Hy ℝ):=ticket z.E T.level T.c j
lemma stub_formula (j:(Hy ℤ)):
  T.stub j=(rank z.E*((j:(Hy ℝ))/shearBase)^2/T.eta)*(1+1/S):=by
 unfold stub c eta
 rw[ticket_eq,labelCost_ver];ring
lemma stub_small {k:Steps z} (h:Tunable k) (i):
  T.stub (k i)≤Q 100000000:=by
 rw[stub_formula]
 have k:=(levelPrice_bound z.E T.level ver).2
 rw[targetPrice_ver] at k
 exact fare (by decide:2000≤80000000) (by decide) (expU_large 5119).1 (h i) (rank_size z.E).2
  (primeBase_size z.E).2 T.eta_pos k (P743Read.simpleMono (expJ_large 3).1 (expJ_large 3).2)
lemma pivot_signal (k:Steps z):Signal 0 (T.pivot k):=by
 intro σ i;rw[pivot_apply];exact chip_watch _
lemma flag_signal {k:Steps z} (h:∀ i,T.stub (k i)≤r):
  Signal r (uniform (T.flag k)):=
 signal_uniform λ i=>by
  rw[flag_apply];exact (watch_mark_ticket _ T.c_dvd _).mono (h i)
lemma rock_signal {k:Steps z} (h:∀ i,T.stub (k i)≤r):
  Signal r (T.rock k):=by
 intro σ i
 rw[rock_apply];exact (watch_tilt_ticket _ T.c_dvd _ _).mono (h i)
lemma pivot_safe (k:Steps z):Safe (T.pivot k):=
 (T.pivot_signal k).safe (Q_pos _).le
lemma flag_safe {k:Steps z} (h:Tunable k):Safe (uniform (T.flag k)):=
 T.flag_signal (T.stub_small h)
lemma rock_safe {k:Steps z} (h:Tunable k):Safe (T.rock k):=
 T.rock_signal (T.stub_small h)
end Torch
lemma watch_one {E:EC.Env}:Watch 0 (1:Wave E):=
 chip_zero (E:=E) ▸ chip_watch 0
lemma safe_one:Safe (1:Swarm z):=by
 intro σ i
 rw[NF.stack_one,NF.rows_one]
 exact watch_one.mono (Q_pos _).le
end Igneous.Freeze
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Swell
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Square
variable {z:Archive}
open EC
variable {E:Env}
def Keys.tor (j:Job E) (t:Pad j):Dot E→Z:=
 λ i=>(t i).val.up
def padLift (t:KeysPad E):Strings E:=
 (by refine (im (ad (ad sx (job E)) t) _).pick ?_;rintro⟨⟨_,je⟩,t⟩;exact Keys.tor je t)
def padKey (t:KeysPad E):Sensor E:=
 (by refine (im (ad (ad sx (job E)) t) _).pick ?_;rintro⟨⟨_,je⟩,t⟩;exact Keys.join je t 0)
def pixelChip (t:KeysPad E):Wave E:=
 chip (padKey t)
lemma padLift_zero:padLift (0:KeysPad E)=0:=by
 refine (ask (ad sx (job E)) _).use ?_;rintro⟨_,je⟩;funext i;exact Pt.up_zero
lemma padKey_add (s t:KeysPad E):padKey (s+t)=padKey s+padKey t:=by
 refine (ask (ad (ad (ad sx (job E)) s) t) _).use ?_;rintro⟨⟨⟨_,je⟩,s⟩,t⟩;funext i;cases i <;> simp [Keys.join]
lemma pixelChip_add (s t:KeysPad E):
  pixelChip (s+t)=pixelChip s*pixelChip t:=by
 rw[pixelChip,padKey_add,chip_add];rfl
lemma Stringed.add {y t:Strings E} (hy:Stringed y) (ht:Stringed t):
  Stringed (y+t):=by
 intro i
 rw[Arr.add_apply]
 suffices h:∀ u v:Hy Z,IsLabel E u→IsLabel E v→IsLabel E (u+v) from h _ _ (hy i) (ht i)
 intro u v
 refine (ask (ad (ad (ad sx (masterN E)) u) v) _).use ?_
 rintro⟨⟨⟨_,d⟩,u⟩,v⟩ a b
 change pr (u+v)∈E.level d
 rw[map_add]
 exact add_mem a b
lemma padLift_stringed (t:KeysPad E):Stringed (padLift t):=by
 refine (ask (ad (ad sx (job E)) t) _).use ?_;rintro⟨⟨_,je⟩,t⟩
 intro i
 change pr (t i).val.up∈E.level je.d
 rw[pr_up]
 exact E.grid_level _ (t i).prop
lemma padLift_height (y:Strings E) (t:KeysPad E) (i) (c):
  hvHeight E (resolve E c ((y+padLift t) i)) =
   hvHeight E (resolve E c (y i)):=by
 rw[Arr.add_apply]
 generalize y i=u
 refine (ask (ad (ad (ad (ad (ad sx (job E)) u) t) i) c) _).use ?_
 rintro⟨⟨⟨⟨⟨_,je⟩,u⟩,t⟩,i⟩,c⟩
 change E.height (pr (resolution E je c (u+(t i).val.up)))=E.height (pr (resolution E je c u))
 rw[resolution,smul_add,map_add]
 exact E.height_add_tors _ (by
  rw[map_nsmul,pr_up];exact (torsion_of_grid (t i).prop).nsmul)
private lemma mulAt27 {E:EC.Env} (j:Hy ℤ) (y:Strings E) (i) :
 (j•y) i=j•y i:=by
 rw[grid_smul]
 generalize y i=u
 refine (ask (ad (ad sx j) u) _).use ?_
 rintro⟨⟨_,j⟩,u⟩;rfl
lemma watch_mark_pad (l:Level) {c:(Hy ℕ)} (hc:c∣ masterN E) (j:(Hy ℤ)) (t:KeysPad E):
  Watch (ticket E l c j) (mark c (j•labels E l+padLift t)):=by
 rw[ticket_eq,mul_assoc]
 apply mark_watch _ _ (((labels_stringed l).zsmul _).add (padLift_stringed _)) _ (by have hl:=labelCost_nonneg E l c;have hp:0< S:=(expJ_large 3).1;positivity)
 intro i
 rw[padLift_height,mulAt27]
 exact (sub_le_iff_le_add.mp (abs_le.mp (labels_height_single E l hc i j)).2).trans_eq (by ring)
abbrev Spins (z:Archive):=Arr z.Spect (KeysPad z.E)
def flashPad (t:Spins z):Vibe z:=
 (by refine (im (ad (ad (ad sx (job z.E)) z.Spect) t) _).pick ?_;rintro⟨⟨⟨_,jz⟩,spc⟩,t⟩;exact λ i=>Keys.chip jz (Keys.join jz (t i) 0))
lemma flashPad_apply (t:Spins z) (i):flashPad t i=pixelChip (t i):=by
 exact (ask (ad (ad (ad (ad sx (job z.E)) z.Spect) t) i) _).use fun _=>rfl
lemma flashPad_signal (t:Spins z):Signal 0 (uniform (flashPad t)):=
 signal_uniform λ i=> by rw[flashPad_apply];exact chip_watch _
lemma flashPad_safe (t:Spins z):Safe (uniform (flashPad t)):=
 (flashPad_signal t).safe (Q_pos _).le
lemma flashPad_add (t u:Spins z):flashPad (t+u)=flashPad t*flashPad u:=by
 apply arr_ext;intro i
 rw[flashPad_apply,NF.rows_mul,flashPad_apply,flashPad_apply, ←pixelChip_add]
 rw[show (t+u) i=t i+u i by refine (ask (ad (ad (ad (ad (ad sx (job z.E)) z.Spect) t) u) i) _).use ?_;rintro⟨⟨⟨⟨⟨_,jz⟩,spc⟩,t⟩,u⟩,i⟩;rfl]
namespace Torch
variable (T:Torch z)
def flagWith (k:Steps z) (t:Spins z):Vibe z:=
 (by refine (im (ad (ad (ad (ad (ad (ad sx (job z.E)) z.Spect) T.c) T.y) k) t) _).pick ?_;rintro⟨⟨⟨⟨⟨⟨_,jz⟩,spc⟩,cam⟩,yy⟩,k⟩,t⟩;exact λ i=>Keys.mark jz cam (k i•yy+Keys.tor jz (t i)))
open NSA.Transfer NSA.ShelfModel NSA.Transfer.Prog in
private lemma pick27 {G:Type} {C:Context G} {I:Obj.{0}} (d:Image C I) (f:∀ t,d.ty t)
 {j:Stage} {s:Sample→G} (h:C.valid j s):Rep j (d.pick f) (fun i=>f (s i)):=
 rep_read _ _ _ _ _ _ _ (C.sound h)
open NSA.Transfer NSA.ShelfModel NSA.Transfer.Prog in
set_option maxHeartbeats 2500000 in
lemma flagWith_apply (k:Steps z) (t:Spins z) (i):
  T.flagWith k t i=mark T.c (k i•T.y+padLift (t i)):=by
 let q:Strings z.E:=by
  refine (im (ad (ad (ad (ad sx (job z.E)) T.y) (k i)) (t i)) _).pick ?_
  rintro⟨⟨⟨⟨_,d⟩,y⟩,j⟩,u⟩;exact j•y+Keys.tor d u
 have e:k i•T.y+padLift (t i)=q:=by
  apply arr_ext;intro r;rw[Arr.add_apply,grid_smul]
  exact (ask (ad (ad (ad (ad (ad sx (job z.E)) T.y) (k i)) (t i)) r) _).use fun _=>rfl
 rw[e]
 let a:=ad sx (job z.E)
 let d:=ad (ad (ad (ad (ad a z.Spect) T.c) T.y) k) t
 obtain⟨j,s,h⟩:=d.ok
 have p:=h.1.1.1.1.2
 have b:=(im a (Wave z.E)).val.get (s:=fun x=>(s x).1.1.1.1.1) h.1.1.1.1.1
 have l:=(im a (KeysPad z.E)).val.get (s:=fun x=>(s x).1.1.1.1.1) h.1.1.1.1.1
 have m:Rep j (T.flagWith k t) (fun x u=>Keys.mark (s x).1.1.1.1.1.2 (s x).1.1.1.2
   ((s x).1.2 u•(s x).1.1.2+Keys.tor (s x).1.1.1.1.1.2 ((s x).2 u))):=by
  unfold flagWith Image.pick
  exact rep_read _ _ _ _ _ _ _ (d.sound h)
 obtain⟨r,f,g⟩:=p.exists_rep i
 have w:=d.ext h r
 let v:=fun x=>s (r x)
 have y:=rep_ieval (p.reidx r) (rep_std r.stage ℤ) w.1.2 g
 have u:=rep_ieval (p.reidx r) (l.reidx r) w.2 g
 refine (rep_ieval (p.reidx r) (b.reidx r) (m.reidx r) g).unique ?_
 let o:=ad (ad (ad a T.y) (k i)) (t i)
 have t1:Rep r.stage q (fun x=>(v x).1.2 (f x)•(v x).1.1.2+Keys.tor (v x).1.1.1.1.1.2 ((v x).2 (f x))):=by
  unfold q Image.pick
  exact rep_read _ _ _ _ _ _ _ (o.sound
   (s:=fun x=>⟨⟨⟨(v x).1.1.1.1.1,(v x).1.1.2⟩,(v x).1.2 (f x)⟩,(v x).2 (f x)⟩)
   ⟨⟨⟨w.1.1.1.1.1,w.1.1.2⟩,y⟩,u⟩)
 let d1:Image (ctx27 q T.c) (Wave z.E):=⟨w27,wt27 q T.c⟩
 exact pick27 d1 m27
  (s:=fun x=>⟨⟨(v x).1.1.1.1.1,(v x).1.1.1.2⟩,(v x).1.2 (f x)•(v x).1.1.2+Keys.tor (v x).1.1.1.1.1.2 ((v x).2 (f x))⟩)
  ⟨⟨w.1.1.1.1.1,w.1.1.1.2⟩,t1⟩
lemma flagWith_signal {r} {k:Steps z} (h:∀ i,T.stub (k i)≤r) (t:Spins z):
  Signal r (uniform (T.flagWith k t)):=
 signal_uniform λ i=>by
  rw[flagWith_apply];exact (watch_mark_pad _ T.c_dvd _ _).mono (h i)
lemma flagWith_safe {k:Steps z} (h:Tunable k) (t:Spins z):
  Safe (uniform (T.flagWith k t)):=
 T.flagWith_signal (T.stub_small h) t
lemma flagWith_zero (k:Steps z):T.flagWith k 0=T.flag k:=by
 apply arr_ext;intro i
 rw[flagWith_apply,flag_apply,show (0:Spins z) i=0 by refine (ask (ad (ad (ad sx (job z.E)) z.Spect) i) _).use ?_;rintro⟨⟨⟨_,jz⟩,spc⟩,i⟩; rfl,
  padLift_zero,add_zero]
end Torch
end Igneous.Freeze
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Badge
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Square
variable {z:Archive}
def Jet (j:(Hy ℤ)):=
 |(j:(Hy ℝ))| ≤shearBase*Q 26000000
namespace Torch
variable (T:Torch z)
def badgeAt (r:(Hy ℕ)) (j:(Hy ℤ)):Wave z.E:=
 mark r (j•T.y)
def badge (j:(Hy ℤ)):=T.badgeAt T.c j
def badgeWith (j:(Hy ℤ)) (t:KeysPad z.E):Wave z.E:=
 mark T.c (j•T.y+padLift t)
lemma flag_badge (k:Steps z) (i):T.flag k i=T.badge (k i):=T.flag_apply ..
lemma flagWith_badge (k:Steps z) (t:Spins z) (i):
  T.flagWith k t i=T.badgeWith (k i) (t i):=T.flagWith_apply ..
def baseHeat:(Hy ℝ):=baseDensity z.E T.level ver
def heat (r:(Hy ℕ)):=T.baseHeat*(r:(Hy ℝ))^2
lemma heat_eq:T.baseHeat=baseDensity z.E T.level ver:=rfl
lemma heat_unfold (r:(Hy ℕ)):T.heat r=T.baseHeat*(r:(Hy ℝ))^2:=rfl
lemma heat_c:T.heat T.c=T.eta:=rfl
def High (r:(Hy ℕ)):=T.c∣ r∧r∣ masterN z.E
lemma high:T.High T.c:=⟨dvd_refl _,T.c_dvd⟩
def billAt (r:(Hy ℕ)) (j:(Hy ℤ)):=ticket z.E T.level r j
lemma billAt_formula (r:(Hy ℕ)) (j:(Hy ℤ)):
  T.billAt r j=(rank z.E*((j:(Hy ℝ))/shearBase)^2/T.heat r)*(1+1/S):=by
 have wp:0< pencilWidth:=Q_pos _
 rw[billAt,ticket_eq,labelCost,div_pow,(ySpan_spec ..).2,heat,heat_eq]
 field_simp
lemma billAt_c (j):T.billAt T.c j=T.stub j:=rfl
variable {r:(Hy ℕ)} {j:(Hy ℤ)}
lemma badgeAt_watch (h:T.High r) (j:(Hy ℤ)):
  Watch (T.billAt r j) (T.badgeAt r j):=watch_mark_ticket _ h.2 j
lemma badge_watch (j:(Hy ℤ)):Watch (T.stub j) (T.badge j):=T.badgeAt_watch T.high j
lemma badgeWith_watch (j:(Hy ℤ)) (t:KeysPad z.E):Watch (T.stub j) (T.badgeWith j t):=
 watch_mark_pad _ T.c_dvd j t
variable {T}
lemma High.c_le (h:T.High r):(T.c:(Hy ℝ))≤r:=rung_le h.1 h.2
private lemma ratePos {x y:Hy ℝ} (h:0< x*y^2):0< x:=
 pos_of_mul_pos_left h (sq_nonneg _)
private lemma heatPos (T:Torch z):0< T.baseHeat:=
 ratePos (y:=(T.c:Hy ℝ)) T.eta_pos
lemma High.bill_le (h:T.High r) (s:Jet j):T.billAt r j≤breeze:=by
 rw[billAt_formula]
 have k:=(levelPrice_bound z.E T.level ver).2
 rw[targetPrice_ver] at k
 have e:T.eta≤T.heat r:=by
  rw[←T.heat_c,heat_unfold,heat_unfold]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (trop_hnatCast _) h.c_le _) T.heatPos.le
 exact fare (by decide:2000≤26000000) (by decide:26000000<27000000) (expU_large 5119).1 s (rank_size z.E).2
  (primeBase_size z.E).2 (T.eta_pos.trans_le e)
  (k.trans_le (mul_le_mul_of_nonneg_right e (sq_nonneg _))) (P743Read.simpleMono (expJ_large 3).1 (expJ_large 3).2)
lemma High.buoy (h:T.High r) (s:Jet j):Buoy (T.badgeAt r j):=
 .watch (T.badgeAt_watch h j) (Grow.of_abs_le (by rw[abs_of_nonneg (T.badgeAt_watch h j).nonneg];exact (h.bill_le s).trans (le_abs_self _)))
lemma High.batten (h:T.High r) (s:Jet j):Batten r (j•T.y):=by
 refine⟨T.y_good.zsmul _,λ i=> ?_⟩
 have w:=(abs_le.mp (labels_height_single z.E T.level h.2 i j)).2
 rw[mulAt27]
 have cost:=h.bill_le s
 rw[billAt,ticket_eq] at cost
 have rn:=(rank_size z.E).1
 have lc:=labelCost_nonneg z.E T.level r
 have sp:0< S:=(expJ_large 3).1
 have wp:0< pencilWidth:=Q_pos _
 have v:=mul_le_mul_of_nonneg_right rn (mul_nonneg (mul_nonneg (sq_nonneg (j:Hy ℝ)) lc)
   (add_nonneg zero_le_one (div_nonneg zero_le_one sp.le)))
 rw[one_mul] at v
 apply (div_le_iff₀' wp).mp
 refine le_trans ?_ (v.trans (le_trans ?_ cost))
 · rw[mul_add,mul_one,←mul_div_assoc,mul_one];exact sub_le_iff_le_add'.mp w
 · exact (mul_assoc ..).symm.le
variable (T)
def select (x:(Hy ℝ)):(Hy ℕ):=encode z.E T.baseHeat x
open NSA.Transfer NSA.ShelfModel NSA.P743Read
private lemma primeStep {p:ℕ} (hp:p.Prime) {a b n:Hy ℕ}
   (s:a∣ std p^n) (t:b∣ std p^n)
   (e:(hnatCast a:Hy ℝ)< hnatCast b):
   (hnatCast a:Hy ℝ)*(p:Hy ℝ)≤hnatCast b:=by
 rw[← hnatCast_std,← hnatCast_mul,hnatCast_le]
 rw[hnatCast_lt] at e
 have⟨j,_,_,_,x,y,z⟩:=reps₃ a b n
 have h:=rep_std j p
 have u:=mapRep₂ (· ^ ·) h z
 rw[internal_dvd] at s t
 apply (predRep₂ (· ≤ ·) (mapRep₂ (· * ·) x h) y).mpr
 filter_upwards [(predRep₂ (· ∣ ·) x u).mp s,(predRep₂ (· ∣ ·) y u).mp t,
   (predRep₂ (· < ·) x y).mp e] with i r q l
 have⟨m,_,h₁⟩:=(Nat.dvd_prime_pow hp).mp r
 have⟨k,_,h₂⟩:=(Nat.dvd_prime_pow hp).mp q
 rw[h₁,h₂] at l ⊢
 rw[← pow_succ]
 exact (pow_le_pow_iff_right₀ hp.one_lt).mpr ((pow_lt_pow_iff_right₀ hp.one_lt).mp l)

lemma select_limited {x:(Hy ℝ)} (lo:T.eta≤x) (hi:Growth.Grow (2) (x) (1)):
  T.High (T.select x)∧T.heat (T.select x)≤x∧
   x< T.heat (T.select x)*primeBase z.E^2:=by
 have⟨u,b⟩:=encode_spec z.E (base:=T.baseHeat) (target:=x)
  (by
   have p:=succLE (show 0< T.c from levelC_pos ..)
   rw[zero_add] at p
   have v: (1:Hy ℝ) ≤T.c:=by rw[← hnatCast_one];exact hnatCast_le.mpr p
   exact (le_mul_of_one_le_right T.heatPos.le (show 1≤(T.c:Hy ℝ)^2 from one_le_pow₀ v)).trans lo)
  (by
   have large:=(master_size z.E).2.1
   have ap:=master_pos z.E
   have hp:=(depthRate_size z.E T.level).1
   have bp:=(boost_size ver).1
   have cp:=P743Read.simpleMono (expU_large 6143).1 (expU_large 6143).2
   rw[T.heat_eq,baseDensity_eq]
   have d:=hi.trans_much (show Much 2 1 (master z.E) from λ q=>large q.weaken)
   have k:=(le_abs_self _).trans_lt d.abs_lt
   rw[abs_of_pos ap] at k
   rw[div_mul_eq_mul_div,sq (master z.E),← mul_assoc _ (master z.E) (master z.E),mul_div_cancel_right₀ _ ap.ne']
   exact k.trans_le (le_mul_of_one_le_left ap.le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hp bp) (one_le_pow₀ cp))))
 have d:=encode_dvd z.E T.baseHeat x
 suffices s:(T.c:(Hy ℝ))≤T.select x from ⟨⟨dvd_of_le z.E T.c_dvd d s,d⟩,u,b⟩
 by_contra! e
 have ca:=T.c_dvd
 have da:T.select x∣ masterN z.E:=d
 have r:(T.select x:(Hy ℝ))*primeBase z.E≤T.c:=by
  have eq:masterN z.E=std z.E.ℓ^depthN z.E:=
   depthEq27 z.E
  rw[eq] at ca da
  exact primeStep z.E.ell.prop da ca e
 rw[mul_assoc,← mul_pow] at b
 rw[← T.heat_c,T.heat_unfold] at lo
 have nn:0≤(T.select x:(Hy ℝ))*primeBase z.E:=mul_nonneg (natP _) (Nat.cast_nonneg _)
 exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn r 2) T.heatPos.le).not_gt
  (lt_of_le_of_lt lo b)
lemma select_spec {x:(Hy ℝ)} (lo:T.eta≤x) (hi:x≤1):
  T.High (T.select x)∧T.heat (T.select x)≤x∧
   x< T.heat (T.select x)*primeBase z.E^2:=
 T.select_limited lo (Grow.of_abs_le (by rw[abs_of_pos (T.eta_pos.trans_le lo),abs_one];exact hi))
end Torch
end Igneous.Freeze
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Glowstick
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf
variable {E:Env}
variable {g:Scale} {A:Arena g} {V:A.Obj}
variable {z:Archive}
abbrev chill:=(Q 1800)⁻¹
abbrev drip:=(Q 1700)⁻¹
namespace Reef
open Torch
variable (R:Reef z.E V) (T:Torch z) (X:V.Pt)
def Banked:Prop:=
 QS 3000≤g∧ ∃ K:(Hy ℝ),0≤K∧Growth.Grow (2) (K) (1)∧
  ∀ r,r∣ masterN z.E→T.heat r≤1→
  R.Paid X r (g.res (chill+K*T.heat r))
variable {R T X}
namespace Banked
private lemma scaleQ {i:ℕ} (hi:i≤3000) (hg:QS 3000≤g):g.Mod (Q i):=
 (Scale.of_le (h:=Q_below i)).mp ((QS_strictMono.monotone hi).trans hg)

private lemma lowRes {x y:Hy ℝ} (hg:QS 3000≤g) (p:(Q 1800)⁻¹≤y) (m:Grow 2 x y):
   Grow 2 (g.res x).val y:=by
 by_cases u:g.Mod x
 · have h:Much g.v (x - (g.res x).val) 1:=Scale.res_approx u
   have s:=scaleQ (i:=1800) (by decide) hg
   have c: Much g.v ((x - (g.res x).val)*Q 1800) 1:=by
     intro q
     apply h
     simpa only [mul_one] using (q.trans ((Grow.refl _).mul s))
   have d:=c.abs_lt.le
   rw[abs_mul,abs_of_pos (Q_pos _),abs_one,← le_div_iff₀ (Q_pos 1800),one_div] at d
   have e:Grow 2 ((g.res x).val - x) y:=
     Grow.of_abs_le (by rw[abs_sub_comm];exact d.trans (p.trans (le_abs_self _)))
   simpa only [sub_add_cancel] using e.add m
 · rw[Scale.res_of_not_mod u,Scale.R.val_zero];exact Grow.zero _

private lemma qgrow {i j:ℕ} (e:i< j):Much 2 (Q j)⁻¹ (Q i)⁻¹:=by
 intro h
 apply Q_gap e
 have k:=h.mul (Grow.refl (Q j*Q i))
 rw[mul_left_comm (Q i)⁻¹,inv_mul_cancel₀ (Q_pos i).ne',mul_one,← mul_assoc,
  inv_mul_cancel₀ (Q_pos j).ne',one_mul] at k
 exact k.weaken.trans ⟨1,by rw[pow_one,abs_one,mul_one];exact le_max_right _ _⟩
private lemma oneQ (j:ℕ):1≤Q j:=by
 simpa only [abs_one,abs_of_pos (Q_pos j)] using (Q_large j).2.abs_lt.le

private lemma chargeBound {K y:Hy ℝ} (b:ℕ) {a:g.R} (hg:QS 3000≤g)
  (m:Grow 2 K 1) (p:0≤y) (d:0≤a)
  (h:a≤g.res (b*((Q 200)^8*(Q 1800)⁻¹+K*y))):
  Grow 2 a.val ((Q 200)^8*(Q 1800)⁻¹+y):=by
 have l:=Scale.R.val_le.mpr d
 rw[Scale.R.val_zero] at l
 have u:=Scale.R.val_le.mpr h
 refine (Grow.of_abs_le (by rw[abs_of_nonneg l];exact u.trans (le_abs_self _)):
  Grow 2 a.val (g.res (b*((Q 200)^8*(Q 1800)⁻¹+K*y))).val).trans ?_
 have t:=le_mul_of_one_le_left (inv_pos.mpr (Q_pos 1800)).le (show 1≤Q 200^8 from one_le_pow₀ (oneQ _))
 apply lowRes hg (t.trans (le_add_of_nonneg_right p))
 have n:Grow 2 (b:Hy ℝ) 1:=by simpa using Grow.nsmul (g:=(2:Hy ℝ)) 1 b
 have r:=(inv_pos.mpr (Q_pos 1800)).le.trans t
 have c:=add_nonneg r p
 have v:Grow 2 y (Q 200^8*(Q 1800)⁻¹+y):=
  Grow.of_abs_le (by rw[abs_of_nonneg p,abs_of_nonneg c];exact le_add_of_nonneg_left r)
 have w:Grow 2 (Q 200^8*(Q 1800)⁻¹) (Q 200^8*(Q 1800)⁻¹+y):=
  Grow.of_abs_le (by rw[abs_of_nonneg r,abs_of_nonneg c];exact le_add_of_nonneg_right p)
 have z:=m.mul v
 rw[one_mul] at z
 simpa only [one_mul] using n.mul (w.add z)
private lemma dripLE (y:Hy ℝ) (p:0≤y):
   Grow 2 (Q 200^8*(Q 1800)⁻¹+y) ((Q 1700)⁻¹+y):=by
 have a:Grow (Q 1700) (Q 1700) 1:=
   ⟨1,by rw[pow_one,abs_one,mul_one];exact le_max_right _ _⟩
 have b:Grow (Q 1700) (Q 200) 1:=
   (Grow.of_abs_le (by rw[abs_of_pos (Q_pos 200),abs_of_pos (Q_pos 1700)]
                       exact Q_strictMono.monotone (by decide))).trans a
 have c:Grow (Q 1700) (Q 200^8*Q 1700) 1:=by
   simpa only [one_pow,one_mul] using (b.pow 8).mul a
 have v:Q 200^8*Q 1700≤Q 1800:=
   (le_abs_self _).trans (by simpa only [abs_of_pos (Q_pos 1800)] using
     (c.trans_much (Q_gap (by decide:1700 < 1800))).abs_lt.le)
 apply Grow.of_abs_le
 rw[abs_of_nonneg (add_nonneg (mul_nonneg (pow_nonneg (Q_pos _).le _) (inv_pos.mpr (Q_pos _)).le) p),
   abs_of_nonneg (add_nonneg (inv_pos.mpr (Q_pos _)).le p)]
 apply add_le_add _ le_rfl
 rw[← div_eq_mul_inv,← one_div (Q 1700),div_le_div_iff₀ (Q_pos _) (Q_pos _),one_mul]
 exact v
private lemma fixedCost {K y:Hy ℝ} (hg:QS 3000≤g) (p:0≤y) (e:y≤(Q 1800)⁻¹)
  (m:Grow 2 K 1):Grow 2 (g.res ((Q 1800)⁻¹+K*y)).val (Q 1800)⁻¹:=by
 apply lowRes hg le_rfl
 apply (Grow.refl _).add
 have k:Grow 2 y (Q 1800)⁻¹:=Grow.of_abs_le (by rw[abs_of_nonneg p];exact e.trans (le_abs_self _))
 simpa only [one_mul] using m.mul k
private lemma closeCost {a r:g.R} (b:ℕ) (p:0≤a) (h:a≤b*r)
  (k:Grow 2 r.val (Q 1800)⁻¹):Much 2 a.val (Q 1700)⁻¹:=by
 have e:=Scale.R.val_le.mpr h
 have d:=Scale.R.val_le.mpr p
 rw[Scale.R.val_zero] at d
 rw[Scale.R.val_mul,Scale.R.val_natCast] at e
 have m:Grow 2 (b:Hy ℝ) 1:=by simpa using Grow.nsmul (g:=(2:Hy ℝ)) 1 b
 have u:Grow 2 a.val ((b:Hy ℝ)*r.val):=
  Grow.of_abs_le (by rw[abs_of_nonneg d];exact e.trans (le_abs_self _))
 have z:=m.mul k
 rw[one_mul] at z
 exact (u.trans z).trans_much (qgrow (by decide))
lemma standard (h:R.Banked T X):
  ∃ r:g.R,Growth.Grow (2) (r.val) (chill)∧R.Paid X T.c r:=by
 have⟨hg,K,n,k,h⟩:=h
 have e:T.eta≤chill:=(levelPrice_bound z.E T.level ver).1.trans (by
  rw[targetPrice_ver];exact inv_anti₀ (Q_pos _) (Q_strictMono.monotone (by decide)))
 specialize h T.c T.c_dvd (T.heat_c.le.trans (e.trans (inv_le_one_of_one_le₀ (oneQ _))))
 rw[T.heat_c] at h
 exact⟨_,fixedCost hg T.eta_pos.le e k,h⟩
private lemma ball_cast (E:Env):
  (ballast E:(Hy ℝ))=std (ballast E:ℝ):=rfl
lemma jitter (h:R.Banked T X)
  {y w} (hy:Batten T.c y) (hw:Batten T.c w) (hp:Batten T.c (y+w)):
  PMuch (2) ((R.spray X (mark T.c y*mark T.c w) (mark T.c (y+w))).val) (drip):=by
 have⟨r,t,p⟩:=h.standard
 exact closeCost (ballast z.E) (R.spray_nonneg X _ _) (p.jitter hy hw hp) t
lemma badge_add (h:R.Banked T X) {i j} (hi:Jet i) (hj:Jet j) (hp:Jet (i+j)):
  PMuch (2) ((R.spray X (T.badge i*T.badge j) (T.badge (i+j))).val) (drip):=by
 have p:=T.high.batten hp
 unfold badge badgeAt
 rw[show (i+j)•T.y=i•T.y+j•T.y by exact add_smul ..] at p ⊢
 exact h.jitter (T.high.batten hi) (T.high.batten hj) p
lemma climb_small (h:R.Banked T X) {a b}
  (ab:a∣ b) (hb:b∣ masterN z.E) (heat:T.heat b≤1)
  (y) (hy:∀ r,a∣ r→ r∣ b→Batten r y):
  Growth.Grow (2) ((R.spray X (mark a y) (mark b y)).val) (((depthN z.E:(Hy ℝ))*chill+T.heat b)):=by
 have⟨hg,K,n,k,p⟩:=h
 have e (r):levelCharge (K*T.baseHeat) r=K*T.heat r:=by
  unfold levelCharge Torch.heat;rw[mul_assoc]
 have pos:0≤T.baseHeat:=T.heatPos.le
 have tn:0≤T.heat b:=by rw[T.heat_unfold];positivity
 have pr (r) (_:a∣ r) (rb:r∣ b):
   R.Paid X r (g.res (chill+levelCharge (K*T.baseHeat) r)):=by
  rw[e]
  refine p r (dvd_trans rb hb) (le_trans ?_ heat)
  rw[T.heat_unfold,T.heat_unfold]
  have nn:0≤(r:(Hy ℝ)):=natP r
  gcongr
  exact rung_le rb hb
 have d:g.Mod (depthN z.E):=by rw[depthN_cast];exact (scaleQ (by decide) hg).pow 8
 have c:g.Mod chill:=down (inv_pos.mpr (Q_pos _)).le (inv_le_one_of_one_le₀ (oneQ _)) g.mod_one
 have m:g.Mod (K*T.heat b):=(show g.Mod K from k.weaken).mul (down tn heat g.mod_one)
 have s:=R.climb X d ab hb (mul_nonneg n pos) (inv_pos.mpr (Q_pos _)).le
  (by rw[e];exact m) c pr y hy
 rw[e,depthN_cast] at s
 rw[depthN_cast]
 exact chargeBound (ballast z.E) hg k tn (R.spray_nonneg X _ _) s
lemma badge_coarse (h:R.Banked T X) {j} (s:Jet j) {b} (hb:T.High b)
  (heat:T.heat b≤1):
  Growth.Grow (2) ((R.spray X (T.badge j) (T.badgeAt b j)).val) (drip+T.heat b):=by
 have p:=h.climb_small hb.1 hb.2 heat (j•T.y) (λ r ar rb=>by
  have b1:=hb.2
  have e:T.High r:=⟨ar,dvd_trans rb b1⟩
  exact e.batten s)
 have nn:0≤T.heat b:=mul_nonneg T.heatPos.le (sq_nonneg _)
 rw[depthN_cast] at p
 exact p.trans (dripLE _ nn)
end Banked
end Reef
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.Flags.UI
section
namespace Arena.Pt
open Growth NSA
variable {g:Scale} {A:Arena g} {V:A.Obj}
variable {X Y U W:V.Pt}
def UITail (X Y:V.Pt):Prop:=
 ∀ ⦃a:g.R⦄,0≤a→PMuch (2) (1) (a)→PMuch (2) (X.tail Y (-a)) (1)
structure UI (X Y:V.Pt):Prop where
 pos:X.UITail Y
 neg:Y.UITail X
namespace TailCalc
section
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y a b c z:K}
private lemma leG (p:0≤x) (q:x≤y):Grow 2 x y:=
 Grow.of_abs_le (by rw[abs_of_nonneg p];exact q.trans (le_abs_self _))
private lemma flip (h:Grow 2 x 1):Grow 2 (-x) 1:=
 (Grow.of_abs_le (abs_neg x).le).trans h
private lemma unit (p:0≤x) (q:x≤1):Grow 2 x 1:=leG p q
private lemma doubleG:Grow 2 (2:K) 1:=by
 simpa only [one_add_one_eq_two] using (Grow.refl (g:=(2:K)) 1).add (Grow.refl 1)
private lemma mult (h:Grow 2 x 1) (k:Grow 2 y 1):Grow 2 (x*y) 1:=by
 simpa only [one_mul] using h.mul k
private lemma times (h:Grow 2 x 1) (k:Much 2 y 1):Much 2 (x*y) 1:=by
 have e:=h.mul (Grow.refl y)
 rw[one_mul] at e
 exact e.trans_much k
private lemma huge (p:0≤a) (h:Much 2 1 a) (m:Grow 2 b 1): |b| < a:=by
 simpa only [abs_of_nonneg p] using (m.trans_much h).abs_lt
private lemma divide (h:Much 2 1 a) (m:Grow 2 c 1) (p:0< c):Much 2 1 (a/c):=by
 intro k
 apply h
 simpa only [div_mul_cancel₀ _ p.ne',one_mul] using k.mul m
private lemma half (h:Grow 2 1 x):Grow 2 1 (x/2):=by
 have t:=Grow.refl (g:=(2:K)) (x/2)
 exact h.trans (by simpa only [add_halves] using t.add t)
private lemma smallSq (h:Much 2 x 1):Much 2 (x^2) 1:=by
 rw[sq];exact times h.grow h
private lemma root (m:Much 2 y 1) (h:x^2≤y):Much 2 x 1:=by
 intro b
 have e:Grow 2 1 (x^2):=by simpa only [one_pow] using b.pow 2
 exact m (e.trans (leG (sq_nonneg _) h))
private lemma sqrtG (p:0≤x) (m:Grow 2 (x^2) 1):Grow 2 x 1:=
 (leG p (by linarith only [sq_nonneg (x-1),p]:x≤x^2+1)).trans (m.add (Grow.refl 1))
private lemma sorted (h:Much 2 a 1) (k:Much 2 b 1) (q:x^2+y^2≤a^2+b^2):
  Much 2 x 1∧Much 2 y 1:=
 let r:=(smallSq h).add (smallSq k)
 ⟨root r ((le_add_of_nonneg_right (sq_nonneg _)).trans q),
  root r ((le_add_of_nonneg_left (sq_nonneg _)).trans q)⟩
private lemma pos (p:0≤x) (h:Grow 2 1 x):0< x:=
 lt_of_le_of_ne p (h.nonzero one_ne_zero).symm
private lemma slope (m:Grow 2 a 1) (w:Much 2 z 1)
  (s:x^2≤y^2+2*a*z) (u:y^2≤(x/2)^2):Much 2 x 1:=by
 have k:=times (mult doubleG m) w
 exact root (k.add k) (by linarith only [s,u,sq_nonneg x])
private lemma splitG (t:K):
  Grow 2 (1 - min (max t 0) 1) 1∧Grow 2 (min (max t 0) 1) 1:=by
 have p:=le_min (le_max_right t 0) zero_le_one
 have q:=min_le_right (max t 0) 1
 exact⟨unit (sub_nonneg.mpr q) (sub_le_self _ p),unit p q⟩
end
end TailCalc
open TailCalc
namespace UITail
lemma of_tiny (h:PMuch (2) (X.tail Y 0) (1)):X.UITail Y:=by
 intro a p _
 exact (leG (X.tail_nonneg Y _) (X.tail_mono Y X Y le_rfl le_rfl (neg_nonpos.mpr p))).trans_much h
lemma of_shift {b:g.R} (h:X.shift b≤Y) (m:Growth.Grow (2) (b) (1)):X.UITail Y:=by
 intro a p t
 have e: -a≤b:=by linarith only [huge p t m,neg_le_abs b]
 rw[(X.tail_eq_zero Y (-a)).mpr ((shift_mono le_rfl e).trans h)]
 exact λ k=>k.nonzero one_ne_zero rfl
lemma of_le (h:X≤Y):X.UITail Y:=of_shift (b:=0) (by simpa) (Grow.zero _)
lemma refl (X:V.Pt):X.UITail X:=of_le le_rfl
lemma trans (h:X.UITail Y) (k:Y.UITail U):X.UITail U:=by
 intro a p t
 have q:=X.tail_triangle Y U (-(a/2)) (-(a/2))
 rw[show -(a/2)+-(a/2) = -a by ring] at q
 have d:=TailCalc.divide t doubleG zero_lt_two
 have r:=div_nonneg p zero_lt_two.le
 exact (leG (tail_nonneg ..) q).trans_much ((h r d).add (k r d))
lemma add (h:X.UITail Y) (k:U.UITail W):(X+U).UITail (Y+W):=by
 intro a p t
 have q:=X.tail_add Y U W (-(a/2)) (-(a/2))
 rw[show -(a/2)+-(a/2) = -a by ring] at q
 have d:=TailCalc.divide t doubleG zero_lt_two
 have r:=div_nonneg p zero_lt_two.le
 exact (leG (tail_nonneg ..) q).trans_much ((h r d).add (k r d))
lemma inf (h:X.UITail Y) (k:U.UITail W):(X ⊓ U).UITail (Y ⊓ W):=by
 intro a p t
 exact (TailCalc.sorted (h p t) (k p t) (X.tail_sort U Y W (-a))).1
lemma sup (h:X.UITail Y) (k:U.UITail W):(X ⊔ U).UITail (Y ⊔ W):=by
 intro a p t
 exact (TailCalc.sorted (h p t) (k p t) (X.tail_sort U Y W (-a))).2
lemma smul (h:X.UITail Y) {c:g.R} (m:Growth.Grow (2) (c) (1)):(c•X).UITail (c•Y):=by
 rcases lt_or_ge 0 c with cp | cp
 · intro a p t
   have q:=X.tail_smul Y (-(a/c)) cp.le
   rw[mul_neg,mul_div_cancel₀ _ cp.ne'] at q
   rw[q]
   exact TailCalc.times m (h (div_nonneg p cp.le) (TailCalc.divide t m cp))
 · apply of_le
   let j:=X.joint Y
   apply (j.rep_le (j.rep_smul c j.rep_X) (j.rep_smul c j.rep_Y)).mpr
   exact j.of_all λ _ _=> by simp only [max_eq_right cp,zero_mul,le_refl]
lemma seg (h:X.UITail Y) (k:U.UITail W) (t:g.R):(X.seg U t).UITail (Y.seg W t):=
 (h.smul (splitG t).1).add (k.smul (splitG t).2)
lemma cut (h:X.UITail Y) {r:g.R} (p:0< r) (m:Growth.Grow (2) (1) (r)):
  ∃ a,0≤a∧Growth.Grow (2) (a) (1)∧X.tail Y (-a)≤r:=by
 refine Legal.cut (f:=λ a=>X.tail Y (-a))
  (legal_fun λ _ _ ha=>
   (((Pt.legal_tail.map (legal_all V).plot).app (legal_all X).plot).app
    (legal_all Y).plot).app (Scale.legal_neg.map ha)) (λ _ p=>h p) ?_ p m
 have⟨b,pb,hb⟩:=X.exists_box
 have⟨c,pc,hc⟩:=Y.exists_box
 exact⟨b+c,add_nonneg pb pc,(hb.tail_zero hc (add_neg_cancel _).le).le⟩
lemma of_cut (cut:∀ r:g.R,0< r→Growth.Grow (2) (1) (r) →
  ∃ a,Growth.Grow (2) (a) (1)∧X.tail Y (-a)≤r):X.UITail Y:=by
 intro a p t
 by_contra k
 have l:Grow 2 1 (X.tail Y (-a)):=not_not.mp k
 have r:=TailCalc.pos (X.tail_nonneg Y _) l
 have⟨b,bm,bt⟩:=cut _ (half_pos r) (TailCalc.half l)
 have d:=neg_le_neg ((le_abs_self b).trans (huge p t bm).le)
 exact (not_le.mpr (half_lt_self r)) ((X.tail_mono Y X Y le_rfl le_rfl d).trans bt)
lemma bdd (h:X.UITail Y) (m:Growth.Grow (2) (V.mass) (1)):Growth.Grow (2) (X.tail Y 0) (1):=by
 have⟨a,ap,am,at'⟩:=h.cut (r:=1) zero_lt_one (Grow.refl 1)
 have q:=X.tail_triangle Y Y (-a) a
 rw[neg_add_cancel] at q
 have s:Y.tail Y a^2=a^2*V.mass:=by
  let j:=Y.joint Y
  exact j.stat_eq (j.stat_tail a j.rep_X j.rep_X) (j.stat_mul _ j.stat_mass)
   (j.of_all λ _ _=> by rw[sub_self,zero_add,max_eq_left ap,mul_one])
 apply (leG (X.tail_nonneg Y _) q).trans
 refine (leG (X.tail_nonneg Y _) at').add (sqrtG (Y.tail_nonneg Y _) ?_)
 rw[s,sq]
 exact mult (mult am am) m
lemma sq_bound {a:g.R} (p:0≤a):
  X.tail Y 0^2≤X.tail Y (-a)^2+2*a*X.owe Y 0:=by
 let j:=X.joint Y
 apply j.stat_le (j.stat_tail 0 j.rep_X j.rep_Y)
  (j.stat_add (j.stat_tail (-a) j.rep_X j.rep_Y)
   (j.stat_mul (2*a) (j.stat_owe 0 j.rep_X j.rep_Y)))
 apply j.of_all
 intro x y
 simp only [add_zero,← sub_eq_add_neg]
 let t:=max (x-y) 0
 let w:=max (x-y-a) 0
 have b:t≤w+a:=max_le (by linarith only [show x-y-a≤w from le_max_left ..])
  (add_nonneg (le_max_right ..) p)
 change t^2≤w^2+2*a*t
 linarith only [mul_le_mul_of_nonneg_right b (show 0≤t from le_max_right ..),sq_nonneg (w-t)]
lemma tiny (h:X.UITail Y) (w:PMuch (2) (X.owe Y 0) (1)):PMuch (2) (X.tail Y 0) (1):=by
 by_contra k
 have l:Grow 2 1 (X.tail Y 0):=not_not.mp k
 have⟨a,p,m,t⟩:=h.cut (half_pos (TailCalc.pos (X.tail_nonneg Y _) l)) (TailCalc.half l)
 exact k (TailCalc.slope m w (sq_bound p) (pow_le_pow_left₀ (X.tail_nonneg Y _) t 2))
end UITail
namespace UI
lemma refl (X:V.Pt):X.UI X:=⟨.refl X, .refl X⟩
lemma symm (h:X.UI Y):Y.UI X:=⟨h.neg,h.pos⟩
lemma trans (h:X.UI Y) (k:Y.UI U):X.UI U:=⟨h.pos.trans k.pos,k.neg.trans h.neg⟩
lemma of_tiny (h:PMuch (2) (X.d Y) (1)):X.UI Y:=
 ⟨.of_tiny ((leG (X.tail_nonneg Y _) (X.tail_le_d Y)).trans_much h),
  .of_tiny ((leG (Y.tail_nonneg X _) (Y.tail_le_d X)).trans_much (by rwa [Y.d_comm X]))⟩
lemma add (h:X.UI Y) (k:U.UI W):(X+U).UI (Y+W):=
 ⟨h.pos.add k.pos,h.neg.add k.neg⟩
lemma inf (h:X.UI Y) (k:U.UI W):(X ⊓ U).UI (Y ⊓ W):=
 ⟨h.pos.inf k.pos,h.neg.inf k.neg⟩
lemma sup (h:X.UI Y) (k:U.UI W):(X ⊔ U).UI (Y ⊔ W):=
 ⟨h.pos.sup k.pos,h.neg.sup k.neg⟩
lemma seg (h:X.UI Y) (k:U.UI W) (t:g.R):(X.seg U t).UI (Y.seg W t):=
 ⟨h.pos.seg k.pos t,h.neg.seg k.neg t⟩
lemma smul (h:X.UI Y) {c:g.R} (m:Growth.Grow (2) (c) (1)):(c•X).UI (c•Y):=
 ⟨h.pos.smul m,h.neg.smul m⟩
lemma shift (X:V.Pt) {c:g.R} (m:Growth.Grow (2) (c) (1)):(X.shift c).UI X:=
 ⟨.of_shift (X.shift_neg_shift c).le (TailCalc.flip m), .of_shift le_rfl m⟩
lemma of_box {c:g.R} (h:X.box c) (m:Growth.Grow (2) (c) (1)):X.UI 0:=by
 have p:X.shift (-c)≤0:=by
  have k:=shift_mono h.2 (le_refl (-c))
  rw[← zero_shift,shift_neg_shift] at k
  exact k
 exact⟨.of_shift p (TailCalc.flip m), .of_shift (by simpa using h.1) (TailCalc.flip m)⟩
lemma bdd (h:X.UI Y) (m:Growth.Grow (2) (V.mass) (1)):Growth.Grow (2) (X.d Y) (1):=by
 have q:=X.tail_sum Y 0
 rw[shift_zero,neg_zero] at q
 apply sqrtG (X.d_nonneg Y)
 rw[← q,sq,sq]
 exact (mult (h.pos.bdd m) (h.pos.bdd m)).add (mult (h.neg.bdd m) (h.neg.bdd m))
lemma tiny (h:X.UI Y) (w:PMuch (2) (X.d₁ Y) (1)):PMuch (2) (X.d Y) (1):=by
 have q:=X.tail_sum Y 0
 rw[shift_zero,neg_zero] at q
 unfold d₁ at w
 have a:=h.pos.tiny ((leG (X.owe_nonneg Y _) (le_add_of_nonneg_right (Y.owe_nonneg X _))).trans_much w)
 have b:=h.neg.tiny ((leG (Y.owe_nonneg X _) (le_add_of_nonneg_left (X.owe_nonneg Y _))).trans_much w)
 exact TailCalc.root ((smallSq a).add (smallSq b)) q.ge
end UI
end Arena.Pt
end
-- Unit OAI.NumberTheory.RankCircuits.Flags.Envelope
noncomputable section
namespace Arena
open NSA Dynamo Tally
variable {g:Scale} {A:Arena g} {V:A.Obj}
structure Envelope (V:A.Obj) where
 P:V.Pt→V.Pt
 rent:V.Pt→g.R
 lp:Legal P
 lr:Legal rent
 rep:∃ L:Tariff V,∀ X,L.Best .unary (λ _=>X) (P X) (rent X)
 penalty (J:NSA.Obj.{3}) (x:J→V.Pt):Richly x→
  Penalty (λ j=>rent (x j)+(P (x j)).d (x j)^2/2)
namespace Envelope
variable (E:Envelope V) (X Y:V.Pt)
lemma rent_nonneg:0≤E.rent X:=
 let ⟨L,b⟩:=E.rep
 L.nonneg (b X).rate
@[simp] lemma P_zero:E.P 0=0:=
 let ⟨L,b⟩:=E.rep
 ((b _).unique (L.best_zero _)).1
@[simp] lemma rent_zero:E.rent 0=0:=
 let ⟨L,b⟩:=E.rep
 ((b _).unique (L.best_zero _)).2
@[simp] lemma P_shift (a):E.P (X.shift a)=(E.P X).shift a:=
 let ⟨_,b⟩:=E.rep
 ((b _).unique ((b X).shift a)).1
@[simp] lemma rent_shift (a):E.rent (X.shift a)=E.rent X:=
 let ⟨_,b⟩:=E.rep
 ((b _).unique ((b X).shift a)).2
@[simp] lemma P_const (a):E.P (V.const a)=V.const a:=by simpa using E.P_shift 0 a
@[simp] lemma tr:(E.P X).tr=X.tr:=
 let ⟨_,b⟩:=E.rep
 (b X).tr.trans (Weights.E_const ..)
lemma mono:Monotone E.P:=
 let ⟨_,b⟩:=E.rep
 λ _ _ h=>(b _).mono (b _) (λ _=>h)
lemma d:(E.P X).d (E.P Y)≤X.d Y:=
 let ⟨_,b⟩:=E.rep
 ((b X).d (b Y)).trans (Weights.E_const ..).le
lemma stable:Stable .unary (λ x=>E.P (x .a)) where
 zero:=E.P_zero
 tr _:=by rw[E.tr,Weights.E_unary]
 mono h:=E.mono (h _)
 d _ _:=by rw[Weights.E_unary];exact E.d ..
lemma box {X:V.Pt} {a:g.R} (h:X.box a):(E.P X).box a:=
 E.stable.box _ (λ _=>h)
lemma norm: (E.P X).norm≤X.norm:=by simpa using E.d X 0
lemma owe (a):(E.P X).owe (E.P Y) a≤X.owe Y a:=by
 simpa [Weights.E_const] using E.stable.owe (λ _=>X) (λ _=>Y) a
lemma tail (a):(E.P X).tail (E.P Y) a≤X.tail Y a:=by
 simpa [Weights.E_const] using E.stable.tail (λ _=>X) (λ _=>Y) a
lemma d₁:(E.P X).d₁ (E.P Y)≤X.d₁ Y:=by
 simpa [Weights.E_const] using E.stable.d₁ (λ _=>X) (λ _=>Y)
def cost:=E.rent X+(E.P X).d X^2/2
private lemma gain_cost {t:g.R} (p:0≤t) (q:t≤1):
  E.cost (X.seg Y t)+
   (E.P (X.seg Y t)).d ((E.P X).seg (E.P Y) t)^2/2+
   t*(1-t)*((E.P X).d (E.P Y) - X.d Y)^2/2
   ≤(1-t)*E.cost X+t*E.cost Y:=by
 have⟨L,b⟩:=E.rep
 have⟨z,r,u⟩:=L.seg (b X).rate (b Y).rate p q
 have g:=(b (X.seg Y t)).gap r
 simp only [fid_diag] at g
 unfold cost
 linarith only [g,u,(E.P X).d_seg_diag_sq_gap (E.P Y) X Y p q]
def D:Loss V where
 toFun:=E.cost
 legal_to:=by
  suffices ∀ (p:V.Pt→V.Pt) (r:V.Pt→g.R),Legal p→Legal r→
    Legal (λ X=>r X+(p X).d X^2/2) from this _ _ E.lp E.lr
  intro p r hp hr
  refine legal_fun λ _ x hx=> ?_
  have hd:=((Pt.legal_d.map (legal_all V).plot).app (hp.map hx)).app hx
  exact (Scale.legal_add.map (hr.map hx)).app
   ((Scale.legal_div_const (G:=g) 2).map ((Scale.legal_pow 2).map hd))
 penalty:=E.penalty
 convex X Y t p q:=by
  have c:=mul_nonneg (mul_nonneg p (sub_nonneg.mpr q)) (sq_nonneg ((E.P X).d (E.P Y) - X.d Y))
  linarith only [E.gain_cost X Y p q,c,sq_nonneg ((E.P (X.seg Y t)).d ((E.P X).seg (E.P Y) t))]
 shift _ _:=by simp [cost]
 sort X Y:=by
  have⟨L,b⟩:=E.rep
  have⟨_,_,r,s,u⟩:=L.sort (b X).rate (b Y).rate
  have x:=(b (X ⊓ Y)).le r
  have y:=(b (X ⊔ Y)).le s
  simp only [fid_diag] at x y
  unfold cost
  linarith only [x,y,u,(E.P X).d_sort (E.P Y) X Y]
 nonneg X:=add_nonneg (E.rent_nonneg X) (div_nonneg (sq_nonneg _) (by norm_num))
 zero:=by simp [cost]
def space (A:Arena g):=
 (A.ptSpace.hom A.ptSpace).prod
  ((A.ptSpace.hom (Space.witness (internalSpace Dyn.{0}))).prod (Loss.space A))
instance:Law (Envelope V) (space A):=Law.pull (λ E=>(E.P,E.rent,E.D))
instance:AllLegal (Envelope V):=⟨λ E I=>⟨E.lp I,E.lr I,legal_all E.D I⟩⟩
lemma legal_P:Legal (@P _ A):=by
 refine legal_fun λ scopeI0 origI0 hypI0=> ?_
 refine plot_fun λ I viaI1 e he=> ?_
 let v:=λ i₀:I=>origI0 (viaI1 i₀)
 have _hv:Plot v:=(hypI0.reindex viaI1)
 exact he.1
lemma legal_rent:Legal (@rent _ A):=by
 refine legal_fun λ scopeI0 origI0 hypI0=> ?_
 refine plot_fun λ I viaI1 e he=> ?_
 let v:=λ i₀:I=>origI0 (viaI1 i₀)
 have _hv:Plot v:=(hypI0.reindex viaI1)
 exact he.2.1
lemma legal_D:Legal (@D _ A):=by
 refine legal_fun λ scopeI0 origI0 hypI0=> ?_
 refine plot_fun λ I viaI1 e he=> ?_
 let v:=λ i₀:I=>origI0 (viaI1 i₀)
 have _hv:Plot v:=(hypI0.reindex viaI1)
 exact he.2.2
lemma plot {I:Probe} {v:I→A.Obj} {e:∀ i,Envelope (v i)} (hv:Plot v)
  (p:Plot (λ i=>(e i).P)) (r:Plot (λ i=>(e i).rent))
  (pn:∀ (J:NSA.Obj.{3}) (u:Arr J I) (x:∀ j,(v (u j)).Pt),Richly x→
   Penalty (λ j=>(e (u j)).rent (x j)+((e (u j)).P (x j)).d (x j)^2/2)):
  Plot e:=by
 have d:Plot (λ i=>(e i).D):=
  Loss.plot (by
   dsimp only [D]
   unfold cost
   refine plot_fun λ _ u x hx=> ?_
   have hd:=((Pt.legal_d.map (hv.reindex u)).app ((p.reindex u).app hx)).app hx
   exact (Scale.legal_add.map ((r.reindex u).app hx)).app
    ((Scale.legal_div_const (G:=g) 2).map ((Scale.legal_pow 2).map hd))) pn
 exact⟨p,r,d⟩
lemma D_eq:E.D X=E.rent X+(E.P X).d X^2/2:=rfl
lemma gain {t:g.R} (p:0≤t) (q:t≤1):
  E.D (X.seg Y t)+
   (E.P (X.seg Y t)).d ((E.P X).seg (E.P Y) t)^2/2+
   t*(1-t)*((E.P X).d (E.P Y) - X.d Y)^2/2
   ≤(1-t)*E.D X+t*E.D Y:=
 E.gain_cost X Y p q
lemma gap:
  E.D X+(E.P X).d (E.P Y)^2/2≤E.rent Y+(E.P Y).d X^2/2:=by
 have⟨_,b⟩:=E.rep
 rw[E.D_eq];simpa using (b X).gap (b Y).rate
lemma movement: (E.P X).d X^2≤2*E.D X:=by linarith only [E.D_eq X,E.rent_nonneg X]
lemma fixed_of_zero (h:E.D X=0):E.P X=X:=by
 rw[← Pt.d_eq_zero];nlinarith only [h,E.movement X,sq_nonneg ((E.P X).d X)]
lemma D_bound:2*E.D X+(E.P X).norm^2≤X.norm^2:=by
 have u:=E.gap X 0
 simp at u;linarith only [u]
lemma fixed_iff:E.P X=X↔E.D X=0:=by
 refine⟨λ h=> ?_,E.fixed_of_zero X⟩
 have b:=E.D_bound X
 rw[h] at b
 linarith only [b,E.D.nonneg X]
lemma change_upper:
  2*(E.D Y - E.D X)≤(E.P X).d Y^2 - (E.P X).d X^2:=by
 linarith only [E.gap Y X,E.D_eq X,sq_nonneg ((E.P Y).d (E.P X))]
lemma change_lower_move:
  (E.P X).d Y^2 - (E.P X).d X^2 - X.d Y^2+
   ((E.P X).d X - (E.P Y).d Y)^2≤2*(E.D Y - E.D X):=by
 have u:=X.d_quad (E.P X) Y (E.P Y)
 rw[X.d_comm (E.P X),Y.d_comm (E.P Y),X.d_comm (E.P Y)] at u
 linarith [E.gap X Y,E.D_eq Y]
lemma change_lower_d:
  (E.P X).d Y^2 - (E.P X).d X^2 - X.d Y^2+
   (X.d Y - (E.P X).d (E.P Y))^2≤2*(E.D Y - E.D X):=by
 linarith [E.gap X Y,E.D_eq Y,(E.P X).d_quad (E.P Y) X Y]
lemma change_lower:
  (E.P X).d Y^2 - (E.P X).d X^2 - X.d Y^2≤2*(E.D Y - E.D X):=by
 linarith only [E.change_lower_move X Y,sq_nonneg ((E.P X).d X - (E.P Y).d Y)]
def radius:=(2*E.D X).sqrt
lemma legal_radius:Legal (@radius _ A):=by
 unfold radius
 refine legal_fun λ scopeI0 origI0 hypI0=> ?_
 refine plot_fun λ scopeI1 viaI1 origI1 hypI1=> ?_
 refine plot_fun λ I viaI2 x hx=> ?_
 let v:=λ i₀:I=>origI0 (viaI1 (viaI2 i₀))
 have hv:Plot v:=((hypI0.reindex viaI1).reindex viaI2)
 let e:=λ i₀:I=>origI1 (viaI2 i₀)
 have he:Plot e:=(hypI1.reindex viaI2)
 have hd:=(legal_D.map hv).app he
 have ht:=((Loss.legal_toFun.map hv).app hd).app hx
 exact Scale.legal_sqrt.map ((Scale.legal_mul.map (legal_all (2:g.R)).plot).app ht)
lemma radius_props:0≤E.radius X∧E.radius X^2=2*E.D X:=by
 simpa only [radius,max_eq_left (show 0≤2*E.D X from mul_nonneg (by norm_num) (E.D.nonneg X))] using (2*E.D X).sqrt_props
lemma radius_le:E.radius X≤X.norm:=by
 refine le_of_sq_le_sq ?_ X.norm_nonneg
 rw[(E.radius_props X).2]
 linarith only [E.D_bound X,sq_nonneg (E.P X).norm]
lemma movement_le:(E.P X).d X≤E.radius X:=by
 refine le_of_sq_le_sq ?_ (E.radius_props X).1
 rw[(E.radius_props X).2]
 exact E.movement X
lemma radius_triangle:E.radius Y≤E.radius X+X.d Y:=by
 refine le_of_sq_le_sq ?_ (add_nonneg (E.radius_props X).1 (X.d_nonneg Y))
 have ht:=pow_le_pow_left₀ ((E.P X).d_nonneg Y) ((E.P X).d_triangle X Y) 2
 linarith only [E.change_upper X Y,ht,(E.radius_props X).2,(E.radius_props Y).2,
  mul_le_mul_of_nonneg_right (E.movement_le X) (X.d_nonneg Y)]
lemma abs_radius_sub: |E.radius X - E.radius Y| ≤X.d Y:=by
 rw[abs_le]
 constructor <;> linarith only [E.radius_triangle X Y,E.radius_triangle Y X,X.d_comm Y]
lemma abs_D_sub: |E.D X - E.D Y| ≤(E.radius X+E.radius Y)/2*X.d Y:=by
 rw[show E.D X - E.D Y=(E.radius X+E.radius Y)/2*(E.radius X - E.radius Y)
   by linarith only [(E.radius_props X).2,(E.radius_props Y).2],abs_mul,
  abs_of_nonneg (div_nonneg (add_nonneg (E.radius_props X).1 (E.radius_props Y).1) (by norm_num))]
 exact mul_le_mul_of_nonneg_left (E.abs_radius_sub X Y)
  (div_nonneg (add_nonneg (E.radius_props X).1 (E.radius_props Y).1) (by norm_num))
section
variable (w:Weights) (Z:Pin→V.Pt)
lemma innovation_gap:
  E.D X+fid w Z (E.P X) - fid w Z X - X.d (E.P X)^2/2
   ≤w.E (λ i=>E.D (Z i)):=by
 have h (i:Pin):E.D X+(E.P X).d (Z i)^2/2 - X.d (Z i)^2/2 - X.d (E.P X)^2/2≤E.D (Z i):=by
  rw[X.d_comm (E.P X)]
  linarith only [E.change_lower X (Z i)]
 have⟨a,b,c,s⟩:=w.res_spec g
 unfold fid Weights.E
 linarith only [mul_le_mul_of_nonneg_left (h .a) a,mul_le_mul_of_nonneg_left (h .b) b,
  mul_le_mul_of_nonneg_left (h .c) c,congrArg (λ d=>d*(E.D X - X.d (E.P X)^2/2)) s]
lemma innovation (h:fid w Z X+X.d (E.P X)^2/2≤fid w Z (E.P X)):
  E.D X≤w.E (λ i=> E.D (Z i)):=by linarith [E.innovation_gap X w Z]
lemma prox_innovation [A.BoxCompact] (L:Loss V) (h:∀ x,L (E.P x)≤L x):
  E.D (L.prox w Z)≤w.E (λ i=>E.D (Z i)):=
 E.innovation _ w Z (by linarith [h (L.prox w Z),L.gap w Z (E.P (L.prox w Z))])
end
end Envelope
namespace Loss
private lemma tinyConst {J:NSA.Obj.{3}} {α:Type*} {S:Space}
  [Law α S] (v:α) [AllLegal α]:Petit (λ _:J=>v):=
 ⟨legal_fun λ _ _ _=>(legal_all v).plot,OnKernel.all λ _ _=>HEq.rfl⟩
private lemma tinyPull {J:NSA.Obj.{3}} {I:Probe} {α:I→Type*} {S:Space}
  [∀ i,Law (α i) S] {l:∀ i,α i} (u:Arr J I) (hl:Plot l):
  Petit (λ i=>l (u i)):=
 (plot_iff_legal.mp hl).petit.pull u ⟨u,rfl⟩
variable [A.BoxCompact] (L:Loss V)
lemma penalty_envelope {I:NSA.Obj.{3}} {v:I→A.Obj} {l:∀ i,Loss (v i)}
   {x:∀ i,(v i).Pt} (hl:Petit l) (hx:Richly x):
   Penalty (λ i=>
     l i ((l i).prox .unary (λ _=>x i))+
       ((l i).prox .unary (λ _=>x i)).d (x i)^2/2):=by
 have hv:=Pt.petit_ambient hx
 have⟨b,p,m⟩:=Pt.bounded_large hv.legal hx.legal
 refine (minted_box_petit v (λ _=>b) hv (tinyConst b) (λ _=>p)).stocked.penalty
   (λ i Y=>l i Y+Y.val.d (x i)^2/2) (λ i Y=> ?_) (λ i=> ?_) ?_
 · simpa only [fid_diag] using (l i).prox_le .unary (λ _=>x i) Y
 · exact⟨⟨_,((l i).stable .unary).box _ (λ _=>m i)⟩,rfl⟩
 · intro J u hu y hy
   have h:=hy.subtype_val
   refine (penalty_toFun (hv.pull u hu) (hl.pull u hu) h).add ?_
   exact RichRules.div_penalty (g:=λ _=>(2:g.R)) (λ _=>zero_lt_two.le)
     (Global.const _) (Pt.twoway_d_sq h (hx.pull u hu)).2
def envelope:Envelope V where
 P X:=L.prox .unary (λ _=>X)
 rent X:=L (L.prox .unary (λ _=>X))
 lp:=by
  refine legal_fun λ I _ hx=> ?_
  have h:=((legal_prox.map (I:=I) (legal_all V).plot).app (legal_all L).plot).app
   (legal_all Weights.unary).plot
  exact h.app (plot_fun λ _ u _ _=>hx.reindex u)
 lr:=by
  refine legal_fun λ I _ hx=> ?_
  have h:=((legal_prox.map (I:=I) (legal_all V).plot).app (legal_all L).plot).app
   (legal_all Weights.unary).plot
  exact L.legal_to.map (h.app (plot_fun λ _ u _ _=>hx.reindex u))
 penalty _ _ hx:=penalty_envelope (l:=λ _=>L) (tinyConst L) hx
 rep:=⟨_,λ _=>L.prox_best ..⟩
lemma legal_envelope:
   Legal (λ (v:A.Obj) (l:Loss v)=>l.envelope):=by
 refine legal_fun λ scopeI0 origI0 hypI0=> ?_
 refine plot_fun λ I viaI1 l hl=> ?_
 let v:=λ i₀:I=>origI0 (viaI1 i₀)
 have hv:Plot v:=(hypI0.reindex viaI1)
 have h:=((legal_prox.map hv).app hl).app (legal_all Weights.unary).plot
 apply Envelope.plot hv <;> dsimp only [envelope]
 · refine plot_fun λ _ u _ hx=> ?_
   exact (h.reindex u).app (plot_fun λ _ t _ _=>hx.reindex t)
 · refine plot_fun λ _ u _ hx=> ?_
   exact (((legal_toFun.map hv).app hl).reindex u).app
     ((h.reindex u).app (plot_fun λ _ t _ _=>hx.reindex t))
 · intro _ u _ hx
   exact penalty_envelope (tinyPull u hl) hx
variable (X Y:V.Pt)
@[simp] lemma rent_eq:L.envelope.rent X=L (L.envelope.P X):=rfl
lemma envelope_eq:
  L.envelope.D X=L (L.envelope.P X)+(L.envelope.P X).d X^2/2:=rfl
lemma envelope_gap:
  L.envelope.D X+(L.envelope.P X).d Y^2/2≤L Y+Y.d X^2/2:=by
 rw[envelope_eq]
 simp only [envelope]
 simpa using L.gap .unary (λ _=>X) Y
lemma envelope_le:
  L.envelope.D X≤L Y+Y.d X^2/2:=by linarith only [L.envelope_gap X Y,sq_nonneg ((L.envelope.P X).d Y)]
lemma envelope_le_self:L.envelope.D X≤L X:=by simpa using L.envelope_le X X
@[simp] lemma envelope_zero:L.envelope.D X=0↔L X=0:=by
 constructor
 · intro h
   rw[L.envelope_eq,L.envelope.fixed_of_zero X h] at h
   simpa using h
 · intro h;exact le_antisymm ((L.envelope_le_self X).trans_eq h) (L.envelope.D.nonneg X)
lemma prox_diag (w:Weights):
  L.prox w (λ _=>X)=L.envelope.P X:=by
 apply prox_eq
 rw[fid_diag,fid_diag,← envelope_eq]
 exact L.envelope_le ..
lemma prox_unary (Z:Pin→V.Pt):
  L.prox .unary Z=L.envelope.P (Z .a):=by
 apply prox_eq
 rw[fid_unary,fid_unary,← envelope_eq]
 exact L.envelope_le ..
section
variable {B:Arena g} [B.BoxCompact] {U:B.Obj}
  (M:Loss U) (i:V.Iso U) (e:∀ Y,M (i Y)=L Y)
include e
lemma envelope_P_map:M.envelope.P (i X)=i (L.envelope.P X):=
 (L.map_prox .unary (λ _=>X) M i e).symm
lemma envelope_map:M.envelope.D (i X)=L.envelope.D X:=by
 rw[envelope_eq,envelope_eq,L.envelope_P_map _ _ _ e,e,i.d]
end
end Loss
end Arena
end
-- Unit OAI.NumberTheory.RankCircuits.NSA.Transport
section
noncomputable section
namespace NSA
universe u v w
open Filter
def transport {A:Sort u} (B:A→Sort v) {a b} (h:a=b) (x:B a):B b:=
 h ▸ x
@[simp] lemma transport_rfl {A:Sort u} {B:A→Sort v} (a:A) (x:B a):
  transport B (rfl (a:=a)) x=x:=rfl
lemma plot_transport {I:Probe} {A:I→Sort u}
  (B:∀ i,A i→Sort v) {S:Space} [∀ i t,Law (B i t) S]
  {a b:∀ i,A i} (h:∀ i,a i=b i) (x:∀ i,B i (a i)) (hx:Plot x):
  Plot (λ i=>transport (B i) (h i) (x i)):=by
 obtain rfl:a=b:=funext h
 exact hx
end NSA
end
end
end OAI.NumberTheory.RankCircuits
