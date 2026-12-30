import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P080
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Rise
open Apex
open scoped Classical
variable {p:Stage} (r:Rise p)
abbrev StateSpace (p:Stage):=Fin (4*p.A)
abbrev Stamp (p:Stage):=Option (StateSpace p)
set_option maxRecDepth 4096 in
lemma stamp_bound (p:Stage) :
  (Fintype.card (Stamp p):ℝ)<=p.precision:=by
 rw [Fintype.card_option,Fintype.card_fin]
 push_cast
 apply le_trans (b:= 5*(p.A:ℝ)^1)
 · rw [pow_one];linarith only [p.A1]
 exact p.Apay (by norm_num) (by decide)
abbrev Face (p:Stage):=Fin p.tests×Fin p.e.d×StateSpace p×Fin p.K×Bool
set_option maxRecDepth 4096 in
lemma face_bound (p:Stage) :
  (Fintype.card (Face p):ℝ)<=(p.A:ℝ)^950:=by
 simp only [Face,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
 push_cast
 rw [p.cast_tests,p.cast_K]
 have d:(p.e.d:ℝ)<=p.A:=by linarith only [p.A_d,p.d_posR]
 apply le_trans (b:=(p.A:ℝ)^400*(p.A*(4*(p.A:ℝ)*((p.A:ℝ)^500*2))))
 · gcongr
 apply le_trans (b:=8*(p.A:ℝ)^902)
 · exact le_of_eq (by ring)
 exact p.Apay (by norm_num) (by decide)
def faceLoc (S:Suite p):Face p->ℝ
  | (t,i,s,k,b)=>r.xmid (S t) i s k+(if b then r.side/2 else -(r.side/2))
def Clear (S:Suite p) (x:Fin p.e.d->ℝ) :=
 ¬ ∃ f:Face p, |x f.2.1 - r.faceLoc S f| <= p.precision⁻¹
def Good (S:Suite p) (a:r.Pass) (x:Fin p.e.d->ℝ) :=
 (∀ i, |x i| <= 1/2)/\r.Clear S x/\r.Covered S a x
def boosted (a:r.Pass) (x:Fin p.e.d->ℝ) (i:Fin p.e.d):=x i+4*(r.probe a i).val
variable {n:ℕ} {S:Suite p} {x y:Fin p.e.d->ℝ} {a b:r.Pass} {i:Fin p.e.d}
set_option maxRecDepth 4096 in
lemma unclear (h:Fine p n) (S:Suite p) :
  freq (λg:Pad p.e.d n=>¬ r.Clear S (knots 1 g))<=1/(p.A:ℝ)^130:=by
 let:NeZero n:=⟨h.pos.ne'⟩
 have per (f:Face p) :
    freq (λg:Pad p.e.d n => |knots 1 g f.2.1 - r.faceLoc S f| <= p.precision⁻¹) ≤
     1/(p.A:ℝ)^2000:=by
  rw [show p.precision⁻¹=2*p.precision⁻¹/2 by ring]
  apply (freq_eval f.2.1
    (λj:Fin n => |knot 1 j - r.faceLoc S f| <= 2*p.precision⁻¹/2)).trans_le
  apply (knot_occ h.pos zero_lt_one (mul_nonneg (show (0:ℝ)<=2 by norm_num) (inv_nonneg.mpr (zero_le_one.trans p.precision1))) _).1.trans
  have u:p.e.s<=1/p.L:=by simpa only [pow_one] using p.s_rule_any 1 (by norm_num)
  have ps:p.e.s<=1:=u.trans ((div_le_one p.L_pos).mpr p.L1)
  have v:1/(n:ℝ)<=p.e.s^450:=by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos p.s_rule.1 450)) h
  have w:1/(n:ℝ)<=1/p.precision:=v.trans ((pow_le_of_le_one p.s_rule.1.le ps (by decide)).trans
    (u.trans (p.invApow (by decide:4000<=10000) p.gap_A)))
  rw [div_one, <-one_div]
  rw [p.precision_eq] at w ⊢
  linarith only [w,p.AScale (by norm_num:(3:ℝ)<=2^40) (by decide:2000<4000)]
 simp only [Clear,not_not]
 exact (freq_exists_le _ per).trans (by
  apply le_trans (mul_le_mul_of_nonneg_right (face_bound p) (one_div_pos.mpr (pow_pos p.A_pos' _)).le)
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos p.A_pos' _) (pow_pos p.A_pos' _),one_mul,←pow_add]
  exact pow_le_pow_right₀ p.A1 (by decide))
set_option maxRecDepth 4096 in
lemma loss (h:Fine p n) (hs:r.Regular n S) (a) :
  freq (λg:Pad p.e.d n=>¬ r.Good S a (knots 1 g))<=1/(p.A:ℝ)^120:=by
 have m (g:Pad p.e.d n):¬ r.Good S a (knots 1 g) →
   ¬ r.Clear S (knots 1 g) \/ ¬ r.Covered S a (knots 1 g):=by
  contrapose!
  exact λh=>⟨λ _=>knot_bound zero_lt_one _,h⟩
 apply ((freq_mono m).trans (freq_or _ _)).trans
 exact (add_le_add (r.unclear h S) (r.uncovered h hs a)).trans (by rw [←two_mul];exact p.AScale (by norm_num) (by decide))
set_option maxRecDepth 4096 in
lemma boosted_bound (a i) (hx : |x i| <= 1) : |r.boosted a x i| <= 5:=by
 have hp:((r.probe a i).val:ℝ)<=1:=by exact_mod_cast Nat.le_of_lt_succ (r.probe a i).isLt
 unfold boosted
 rw [abs_le]
 constructor <;> linarith only [abs_le.mp hx,hp,Nat.cast_nonneg (α:=ℝ) (r.probe a i).val]
set_option maxRecDepth 4096 in
lemma boosted_probe (hx:r.Good S a x) (hy:r.Good S b y)
    (h : |r.boosted a x i - r.boosted b y i| <= p.precision⁻¹) :
    r.probe a i=r.probe b i /\ |x i - y i| <= p.precision⁻¹:=by
  have e:r.probe a i=r.probe b i:=by
    apply Fin.ext
    have h0:=abs_le.mp (h.trans p.precision_inv)
    unfold boosted at h0
    rcases lt_trichotomy (r.probe a i).val (r.probe b i).val with hl | he | hl
    · have h1:((r.probe a i).val:ℝ)+1<=(r.probe b i).val:=by exact_mod_cast hl
      linarith only [h1,h0,abs_le.mp (hx.1 i),abs_le.mp (hy.1 i)]
    · exact he
    · have h1:((r.probe b i).val:ℝ)+1<=(r.probe a i).val:=by exact_mod_cast hl
      linarith only [h1,h0,abs_le.mp (hx.1 i),abs_le.mp (hy.1 i)]
  rw [boosted,boosted,e,add_sub_add_right_eq_sub] at h
  exact ⟨e,h⟩
set_option maxRecDepth 4096 in
lemma robust (hx:r.Clear S x) {t s k} (hs:s<4*p.A)
  (h : |x i-y i| <= p.precision⁻¹)
  (g : |x i - r.xmid (S t) i s k| <= r.side/2) :
  |y i - r.xmid (S t) i s k| <= r.side/2:=by
 have h':=not_exists.mp hx
 have f:=h' (t,i,⟨s,hs⟩,k,false)
 have b:=h' (t,i,⟨s,hs⟩,k,true)
 simp only [faceLoc,Bool.false_eq_true,↓reduceIte] at f b
 grind
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open Flow HX DeskTheory
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open Classical
open Classical
private abbrev NibAxis:=(_:Rod.InkHub)×Type
lemma nib_one:z.nib (p:=p) 1=1:=by
 let D:Context NibAxis:=z.landAxis p z.L
 have hg:Model D (z.landSpace p).e (λt=>t.1):=modelStepLand selfModelLand
 have hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1):=prev (prev (prev here2))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.2):=here
 have hm:=z.matrixOneVal (g:=λt=>t.1) hk hi
 have h₁:=z.nibVal hg hi hm
 have hf:=z.finite.out
 revert hf
 refine Claim.use (C:=D) ⟨_,impV (finiteAt hi) (eqV h₁ (Rod.inkValId hg hi))⟩ ?_
 intro t hf
 letI:=hf
 letI:=Fintype.ofFinite t.2
 rw [nibChecked_eq]
 funext c
 rw [Atlas.nib,float_one,penNib_one]
 rfl
lemma matrixPowVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {q:HPrime} {Q:Γ->Nat.Primes} {a:fixed ℤ} {A:Γ->ℤ}
   (hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hq:Val D q (a:=λ _=>Nat.Primes) Q)
   (ha:Val D a (a:=λ _=>ℤ) A) :
   Val D (z.powMat q a) (a:=λt=>MatrixAt (g t) (i t))
     (λt=>((Q t).val:(FieldAt (g t)).K)^ (A t)•(1:MatrixAt (g t) (i t))):=by
 have hx:Val D (z.k.primePow q a) (a:=λt=>(FieldAt (g t)).K)
     (λt=>((Q t).val:(FieldAt (g t)).K)^ (A t)):=by
   apply dataD
   · apply pushV
     · apply pushV
       · apply pushV
         · exact emptyV
         · exact hk
       · exact hq
     · exact ha
   all_goals rfl
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · exact emptyV
           · exact hk
         · exact hi
       · exact hi
     · exact hx
   · exact z.matrixOneVal (g:=g) hk hi
 all_goals rfl
private abbrev NibPower:=(_:(_:NibAxis)×Nat.Primes)×ℤ
lemma nib_pow (q e):z.nib (p:=p) (z.powMat q e)=(z.jib q e).pen:=by
 let D:Context NibPower:=adLand (adLand (z.landAxis p z.L) q) e
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand selfModelLand))
 have hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1) :=
  prev (prev (prev (prev (prev here2))))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hq:Val D q (a:=λ _=>Nat.Primes) (λt=>t.1.2):=here1
 have he:Val D e (a:=λ _=>ℤ) (λt=>t.2):=here
 have hm:=z.matrixPowVal (g:=λt=>t.1.1.1) hk hi hq he
 have h₁:=z.nibVal hg hi hm
 have h₂:=Wind.inkPen hg hi (z.jibVal hg hq he)
 have hf:=z.finite.out
 revert hf
 refine Claim.use (C:=D) ⟨_,impV (finiteAt hi) (eqV h₁ h₂)⟩ ?_
 intro t hf
 letI:=hf
 letI:=Fintype.ofFinite t.1.1.2
 rw [nibChecked_eq]
 funext c
 rw [Atlas.nib,float_pow,penNib_smul,penNib_one]
 rfl
lemma nib_p (e):z.nib (p:=p) (z.powMat p e)=(z.ballast e).pen:=by
 rw[nib_pow,jib_p]
variable {M:z.mat}
private abbrev NibChoice:=(t:NibAxis)×MatrixAt t.1 t.2
lemma nib_earth (h:z.OK M):(z.nib (p:=p) M).Sends z.earth z.earth:=by
 rw [← Rod.pull_iff]
 let D:Context NibChoice:=adLand (z.landAxis p z.L) M
 have hg:Model D (z.landSpace p).e (λt=>t.1.1) :=
  modelStepLand (modelStepLand selfModelLand)
 have hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1) :=
  prev (prev (prev (prev here2)))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.2):=here1
 have hm:Val D M (a:=λt=>MatrixAt t.1.1 t.1.2) (λt=>t.2):=here
 have hX:=z.earthVal hg hi
 have hY:=Rod.inkValPull hg hi hi (z.nibVal hg hi hm) hX
 have hf:=z.finite.out
 revert h hf
 refine Claim.use (C:=D) ⟨_,impV (z.okVal (g:=λt=>t.1.1) hk hi hm)
   (impV (finiteAt hi) (Rod.inkLE hg hi hX hY))⟩ ?_
 intro t h hf
 letI:=hf
 letI:=Fintype.ofFinite t.1.2
 rw [nibChecked_eq]
 exact λc=>(Rod.InkChart t.1.1).nib_le t.2 h c _
lemma nib_sea (h:z.OK M):(z.nib (p:=p) M).Sends z.sea z.sea:=by
 rw [← Rod.pull_iff]
 let D:Context NibChoice:=adLand (z.landAxis p z.L) M
 have hg:Model D (z.landSpace p).e (λt=>t.1.1) :=
  modelStepLand (modelStepLand selfModelLand)
 have hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1) :=
  prev (prev (prev (prev here2)))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.2):=here1
 have hm:Val D M (a:=λt=>MatrixAt t.1.1 t.1.2) (λt=>t.2):=here
 have hX:=z.seaVal hg hi
 have hY:=Rod.inkValPull hg hi hi (z.nibVal hg hi hm) hX
 have hf:=z.finite.out
 revert h hf
 refine Claim.use (C:=D) ⟨_,impV (z.okVal (g:=λt=>t.1.1) hk hi hm)
   (impV (finiteAt hi) (Rod.inkLE hg hi hX hY))⟩ ?_
 intro t h hf
 letI:=hf
 letI:=Fintype.ofFinite t.1.2
 rw [nibChecked_eq]
 exact λc=>(Rod.InkChart t.1.1).nib_le t.2 h c _
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Growth
variable {p:(NSA.fixed Stage)}
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def width (p:(NSA.fixed Stage)) (i:Color):(NSA.fixed ℕ):=(by refine (im (ad (ad start p) i) _).pick ?_;exact λρ=>ρ.1.2.full ρ.2)
namespace Scene
variable (s:Scene p)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def fill (i:Color):Scene p:=s.push i (width p i)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
@[simp] theorem push_zero (i):s.push i 0=s:=by (refine (ask (ad (ad (ad start p) s) i) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,i⟩);exact Board.push_zero ..
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma push_add (i k l):(s.push i k).push i l=s.push i (k+l):=by
 (refine (ask (ad (ad (ad (ad (ad start p) s) i) k) l) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,s⟩,i⟩,k⟩,l⟩);exact Board.push_add ..
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma push_comm (i k j l):(s.push i k).push j l=(s.push j l).push i k:=by
 (refine (ask (ad (ad (ad (ad (ad (ad start p) s) i) k) j) l) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,p⟩,s⟩,i⟩,k⟩,j⟩,l⟩);exact Board.push_comm ..
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma push_fixed (i k) (h:¬s.Pending i):s.push i k=s:=by
 (revert h;refine (ask (ad (ad (ad (ad start p) s) i) k) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,s⟩,i⟩,k⟩ h);apply Board.push_self;exact le_antisymm (s.le _) (not_lt.mp h)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma push_pending (i k j) (ne:j≠i) :
  (s.push i k).Pending j↔s.Pending j:=by
 (revert ne;refine (ask (ad (ad (ad (ad (ad start j) i) p) s) k) _).use ?_;rintro ⟨⟨⟨⟨⟨_,j⟩,i⟩,p⟩,s⟩,k⟩ ne);rw[Board.push_off _ _ _ _ ne]
end Scene
end OAI.NumberTheory.EllipticRank.FW
end
noncomputable section
namespace OAI.NumberTheory
namespace EllipticRank.Geo
open scoped Classical
open FW Housing
variable {p:Stage}
open Rise
def Node.loc (x:Node p) (w:ℝ):=knots w x.grid
set_option maxRecDepth 4096 in
lemma Node.loc_bound (x:Node p) (i) {w} (hw:0<w) : |x.loc w i| <= w/2 :=
 knot_bound hw _
namespace Step
variable (f:Step p)
def clip (s:Board p) (k:ℕ):Mask p :=
 λx=>x.s=s/\f.a.read x.tape<k
def flag (s:Board p) (k:ℕ) (w:ℝ) (T:f.r.Pass->Point p.e.d->Prop):Mask p :=
 λx=>f.clip s k x/\T (f.pass x.tape) (x.loc w)
def head:=f.clip f.s f.r.good
def input:=f.clip f.s f.r.C
def output:=f.clip f.t f.r.R
def testX (σ:Design p):=f.flag f.s f.r.C 1 (f.r.keepX σ)
def testZ (σ:Design p):=f.flag f.t f.r.R f.r.h (λ _=>f.r.keepZ σ)
def lost (S:Suite p):=f.flag f.s f.r.C 1 (λa x=>¬ f.r.Good S a x)
open Finset
open scoped BigOperators
set_option maxRecDepth 4096 in
private lemma fin_head {k n:ℕ} (le:k<=n) :
  freq (λi:Fin n=>i.val<k)=k/(n:ℝ):=by
 let E:Fin k ≃ {i:Fin n // i.val<k} :=
  ⟨λi=>⟨Fin.castLE le i,i.isLt⟩,
   λi=>⟨i.val.val,i.property⟩,
   λ _=>rfl,λ _=>rfl⟩
 rw [freq,Fintype.expect_eq_sum_div_card,sum_yn_card,
  <-Fintype.card_congr E,Fintype.card_fin,Fintype.card_fin]
variable {s:Board p} {k n:ℕ}
set_option maxRecDepth 4096 in
lemma flag_stake (c:Cylinder s f.a n (pool f.s f.i)) (le:k<=n)
  (w:ℝ) (T:f.r.Pass->Point p.e.d->Prop) :
  stake (f.flag s k w T)=stake (scene s)*(k/(n:ℝ)) *
   (𝔼 a,freq λg:Grid s=>T a (knots w g)):=by
 rw [stake_freq s (X:=f.flag s k w T) (λ _ h=>h.1.1),mul_assoc]
 congr 1
 let e:=(f.chart c).prodCongr (Equiv.refl (Phase p×Grid s))
 let Q:=λv:(f.r.Pass×Fin n)×Phase p×Grid s =>
  v.1.2.val<k/\T v.1.1 (knots w v.2.2)
 rw [freq_equiv e (Q:=Q) (by
  rintro ⟨l,t,g⟩
  change (_/\f.a.read l.val<k)/\_ ↔
   (f.chart c l).2.val<k/\T (f.chart c l).1 (knots w g)
  rw [chart_read,chart_pass]
  exact and_congr (and_iff_right rfl) Iff.rfl)]
 have prod (v:f.r.Pass×Fin n) :
   freq (λy=>Q (v,y)) =
   yn (v.2.val<k)*freq (λg:Grid s=>T v.1 (knots w g)):=by
  rw [freq_prod]
  unfold Q
  dsimp only
  rw [Fintype.expect_const]
  simp only [freq,yn_and,←mul_expect]
 rw [freq_prod]
 simp only [prod]
 rw [← univ_product_univ,expect_product,←fin_head le]
 simp only [← expect_mul,←mul_expect]
 rfl
set_option maxRecDepth 4096 in
lemma clip_stake (c:Cylinder s f.a n (pool f.s f.i)) (le:k<=n) :
  stake (f.clip s k)=stake (scene s)*(k/(n:ℝ)):=by
 have eq:f.clip s k=f.flag s k 0 (λ _ _=>True):=by funext x;simp [flag]
 rw [eq]
 simpa using f.flag_stake c le 0 (λ _ _=>True)
set_option maxRecDepth 4096 in
lemma input_stake:stake f.input<=(p.A:ℝ)/p.rows:=by
 rw [input,f.clip_stake f.source f.r.C_fit]
 have c:(f.r.C:ℝ)<=f.r.R:=f.r.C_le.trans
  (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by linarith only [f.r.t_pos]:1<=1+f.r.t)))
 have v:=mul_le_mul ((p.stake_rule (scene f.s)).2) (div_le_div_of_nonneg_right (c.trans f.r.R_le) f.r.Ipos.le)
  (div_nonneg (Nat.cast_nonneg _) f.r.Ipos.le) (by norm_num)
 apply v.trans
 have ir:=f.r.Ipos
 have rr:=p.rowsR
 field_simp
 linarith only[p.A1]
set_option maxRecDepth 4096 in
lemma head_stake:stake (scene f.t) <= stake f.head+1/(p.A:ℝ)^30:=by
 have c:Close (1/(p.A:ℝ)^35) (stake f.head) (stake (scene f.t)):=by
  rw [head,f.clip_stake f.source f.r.good_fit]
  have g:=f.r.good_price.mul_left p.scale_pos.le
  rw [mul_comm _ f.r.src.price,←mul_assoc] at g
  exact ((((valuation f.s).mul_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans g).trans
   (valuation f.t).symm).widen (by
    have u:p.e.s<=1/p.L:=by simpa only [pow_one] using p.s_rule_any 1 (by norm_num)
    have a:=(pow_le_of_le_one p.s_rule.1.le p.s1 (by decide:450≠0)).trans
      (u.trans (p.invApow (by decide:38<=10000) p.gap_A))
    linarith only [a,p.AScale (by norm_num:(3:ℝ)<=2^40) (by decide:35<38)])
 apply sub_le_iff_le_add.mp
 have ge:=c.down.lower
 have:1/(p.A:ℝ)^35*stake (scene f.t)<=1/(p.A:ℝ)^30:=by
  have a:=mul_le_mul_of_nonneg_left (p.stake_rule (scene f.t)).2 (one_div_pos.mpr (pow_pos p.A_pos' 35)).le
  linarith only [a,p.AScale (by norm_num:(1:ℝ)<=2^40) (by decide:30<35),one_div_pos.mpr (pow_pos p.A_pos' 35)]
 linarith
end Step
end Geo
end OAI.NumberTheory.EllipticRank
end
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X:Type} [Primcodable X]
variable {D Y Z:Type}
def total (l:List D) (R:D->Y->Prop) :=
 (∀ x∈l, ∃ y,R x y) /\ ∀ y, ∃ x∈l,R x y
lemma total.any {l:List D} {R:D->Y->Prop} (h:total l R) {b:D->Bool} {P:Y->Prop}
   (e:∀ x y,R x y->(b x=true↔P y)):l.any b=true ↔ ∃ y,P y:=by
 rw [List.any_eq_true]
 constructor
 · rintro ⟨x,hx,k⟩
   obtain ⟨y,hy⟩:=h.1 _ hx
   exact ⟨y,(e x y hy).mp k⟩
 rintro ⟨y,k⟩
 obtain ⟨x,hx,hy⟩:=h.2 y
 exact ⟨x,hx,(e x y hy).mpr k⟩
lemma total.all {l:List D} {R:D->Y->Prop} (h:total l R) {b:D->Bool} {P:Y->Prop}
   (e:∀ x y,R x y->(b x=true↔P y)):l.all b=true ↔ ∀ y,P y:=by
 rw [List.all_eq_true]
 constructor
 · intro k y
   obtain ⟨x,hx,hy⟩:=h.2 y
   exact (e x y hy).mp (k x hx)
 intro k x hx
 obtain ⟨y,hy⟩:=h.1 _ hx
 exact (e x y hy).mpr (k y)
def arrays (l:List D) (n:ℕ) :=
 listYes (RankPlane.tuples l n) (λa=>decide (a.length=n))
lemma arraysC [Primcodable D]:Computable₂ (@arrays D):=by
 have f:=(RankPlane.tuplesP (Y:=D)).to_comp
 have g:Computable₂ (λu:List D×ℕ=>λa:List D=>decide (a.length=u.2)) :=
  (Primrec.eq.decide.to_comp.comp (list_length.comp snd) (snd.comp fst)).to₂
 exact (filterC (f.comp fst snd) g).to₂
lemma arrays_spec {l t:List D} {n:ℕ} :
    t∈arrays l n↔t.length=n /\ ∀ y∈t,y∈l:=by
  simp only [arrays,listYes,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨e,?_⟩
    clear e
    induction n generalizing t with
    | zero =>
      have ht:t=[]:=List.mem_singleton.mp h
      simp [ht]
    | succ n ih =>
      rcases List.mem_cons.mp h with rfl|h
      · simp
      obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp h
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
      simpa using And.intro ha (ih hu)
  exact λ⟨e,h⟩=>⟨RankPlane.in_tuples l t n e.le h,e⟩
def atI [Inhabited D] (l:List D) (i:ℕ):=l.getD i default
lemma atIC [Inhabited D] [Primcodable D]:Computable₂ (@atI D _) :=
 (Primrec.list_getD _).to_comp
lemma inside [Inhabited D] {l t:List D} {n:ℕ} (h:t∈arrays l n) (i:Fin n) :
  atI t i∈l:=by
 obtain ⟨e,g⟩:=arrays_spec.mp h
 unfold atI;rw [List.getD_eq_getElem _ _ (by rw [e];exact i.isLt)]
 exact g _ (List.getElem_mem _)
lemma array_of [Inhabited D] {n:ℕ} (f:Fin n->D) (i:Fin n) :
  atI (List.ofFn f) i=f i:=by
 unfold atI;rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
lemma make_array {n:ℕ} {l:List D} {f:Fin n->D} (h:∀ i,f i∈l) :
  List.ofFn f∈arrays l n:=by
 rw [arrays_spec]
 refine ⟨List.length_ofFn,?_⟩
 intro y hy;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hy;exact h i
lemma total.arrays [Inhabited D] {l:List D} {R:D->Y->Prop} (h:total l R) (n:ℕ) :
   total (Code.arrays l n) (λt (f:Fin n->Y)=>∀ i:Fin n,R (atI t i) (f i)):=by
 constructor
 · intro t ht
   choose f hf using λi=>h.1 _ (inside ht i)
   exact ⟨f,hf⟩
 intro f
 choose g hg he using λi=>h.2 (f i)
 exact ⟨_,make_array hg,λi=>by rw [array_of];exact he i⟩
def matrix (l:List A):Rows A:=λi j=>atI l (finProdFinEquiv (i,j))
lemma matrixC {l:X->List A} (h:Computable l) (i j:Idx) :
 Computable λx=>matrix (l x) i j:=atIC.comp h (const _)
def matrices (s:List A) (b:Rows A->Bool) :=
 (arrays s 9).any λt=>b (matrix t)
lemma matricesC {s:X->List A} {b:X->Rows A->Bool} (hs:Computable s)
  (hb:Computable λv:X×List A=>b v.1 (matrix v.2)) :
  Computable λx=>matrices (s x) (b x) :=
 anyC (arraysC.comp hs (const 9)) hb.to₂
lemma matrices_spec {F:Type} [Field F] [NumberField F] (a:F) (s:List A)
   (b:Rows A->Bool) (P:Rows F->Prop)
   (h:∀ U,b U=true↔P (move (val a) U)) :
   matrices s b=true ↔ ∃ U,InBox (box a s) U/\P U:=by
 rw [matrices,List.any_eq_true]
 constructor
 · rintro ⟨t,ht,e⟩
   exact ⟨_,λi j=>⟨_,inside ht (finProdFinEquiv (i,j)),rfl⟩,(h _).mp e⟩
 rintro ⟨U,hu,hp⟩
 unfold InBox box at hu
 choose f hf he using hu
 let g:Fin 9->A:=λi=>Function.uncurry f (finProdFinEquiv.symm i)
 have eq:move (val a) (matrix (List.ofFn g))=U:=by
   funext i j
   rw [move,matrix,array_of]
   simp [g,he]
 exact ⟨_,make_array (f:=g) (λi=>hf _ _),(h _).mpr (eq.symm ▸ hp)⟩
end Code
end Witness
end
end PRank
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open Classical
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
private abbrev Ftmsgnote_poem0:=(_:BerthAxis)×Stamp
private abbrev Ftmsgnote_poem1:=(a:Ftmsgnote_poem0)×MsgAt a.1.1 a.1.2
set_option maxHeartbeats 400000 in
lemma note_poem (s) (A:z.localMat p):z.Note s (z.poem s A) A:=by
 let C0:=z.landAxis p z.L
 let C1:Context Ftmsgnote_poem0:=adLand C0 s
 let D:Context Ftmsgnote_poem1:=Pin21.extend C1 A (z.msgAxisVal (D:=C1) (p:=p) (g:=λt=>t.1.1) (i:=λt=>t.1.2) ⟨λw=>w.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.1.2⟩ ⟨λw=>w.1.2⟩)
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hA: Val D A (a:=λt=>MsgAt t.1.1.1 t.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.2⟩
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt t.1.1.1):=⟨λw=>w.1.1.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>hi.get w⟩
 have hf:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.2):=⟨λt=>t.2⟩
 refine Claim.use (C:=E) ⟨_,z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (z.poemVal g₀ i₀ hf (z.keepMessage hi hs) (z.keepMessage hi hA)) (z.keepMessage hi hA)⟩ ?_
 intro ρ
 letI:=ρ.2
 letI:=Fintype.ofFinite ρ.1.1.1.2
 intro c;exact Cabin.letter_poem ..
private abbrev Ftmsgnote_nib0:=(_:BerthAxis)×Stamp
private abbrev Ftmsgnote_nib1:=(a:Ftmsgnote_nib0)×MatrixAt a.1.1 a.1.2
set_option maxHeartbeats 400000 in
lemma note_nib (s) (A:z.mat):z.Note s (z.nib A) (z.vertical p A):=by
 let D:Context Ftmsgnote_nib1:=adLand (adLand (z.landAxis p z.L) s) A
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hA: Val D A (a:=λt=>MatrixAt t.1.1.1 t.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.2⟩
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt t.1.1.1):=⟨λw=>w.1.1.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>hi.get w⟩
 have hf:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.2):=⟨λt=>t.2⟩
 refine Claim.use (C:=E) ⟨_,z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (z.nibVal g₀ i₀ (z.keepMessage hi hA)) (z.verticalVal (g:=λt=>t.1.1.1.1) (z.keepMessage hi hk) (z.keepMessage hi hp) i₀ (z.keepMessage hi hA))⟩ ?_
 intro ρ
 letI:=ρ.2
 letI:=Fintype.ofFinite ρ.1.1.1.2
 let I:=ρ.1.1.1.2
 let B:=Rod.InkChart ρ.1.1.1.1
 let M:=ρ.1.2
 change Atlas.Note B ρ.1.1.2
  (if h:Finite I then (letI := @Fintype.ofFinite _ h;Atlas.nib B M) else Atlas.Rod.zero)
  (λ _ _=>M)
 rw [dif_pos ρ.2]
 intro c
 exact Cabin.letter_float ..
private abbrev Ftmsgnote_zero0:=(_:BerthAxis)×Stamp
set_option maxHeartbeats 400000 in
lemma note_zero (s):z.Note (p:=p) s 0 0:=by
 rw [← z.vertical_zero p]
 let D:Context Ftmsgnote_zero0:=adLand (z.landAxis p z.L) s
 have hg: Model D (z.landSpace p).e (λt=>t.1.1):=⟨λw=>(z.landSpace p).sound w.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.2):=⟨λw=>w.2⟩
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1):=⟨λw=>w.1.1.1.1.1.1.2⟩
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt t.1.1):=⟨λw=>w.1.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>hi.get w⟩
 have hf:Held E (IsHFinite z.L) (λt=>Finite t.1.1.2):=⟨λt=>t.2⟩
 refine Claim.use (C:=E) ⟨_,z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (Rod.inkValZeroR g₀ i₀ i₀) (z.verticalVal (g:=λt=>t.1.1.1) (z.keepMessage hi hk) (z.keepMessage hi hp) i₀ (z.matZeroVal (g:=λt=>t.1.1.1) (z.keepMessage hi hk) i₀))⟩ ?_
 intro ρ
 letI:=ρ.2
 letI:=Fintype.ofFinite ρ.1.1.2
 intro c;exact Cabin.letter_zero _
lemma note_one (s):z.Note (p:=p) s 1 1:=by
 simpa only [nib_one,z.vertical_one p] using z.note_nib (p:=p) s 1
namespace Note
variable {z}
variable {s t:Slot} {A B:z.localMat p} {r q:z.Pen p}
variable (h:z.Note s r A)
include h
private abbrev Ftmsgadd0:=(_:BerthAxis)×Stamp
private abbrev Ftmsgadd1:=(a:Ftmsgadd0)×(Rod.InkChart a.1.1).Rod a.1.2 a.1.2
private abbrev Ftmsgadd2:=(a:Ftmsgadd1)×MsgAt a.1.1.1 a.1.1.2
private abbrev Ftmsgadd3:=(a:Ftmsgadd2)×(Rod.InkChart a.1.1.1.1).Rod a.1.1.1.2 a.1.1.1.2
private abbrev Ftmsgadd4:=(a:Ftmsgadd3)×MsgAt a.1.1.1.1.1 a.1.1.1.1.2
set_option maxHeartbeats 400000 in
private lemma arithmetic (k:z.Note s q B) :
  z.Note s (r+q) (A+B)/\z.Note s (r-q) (A-B)/\z.Note s (r*q) (A*B):=by
 let C0:=z.landAxis p z.L
 let C1:Context Ftmsgadd0:=adLand C0 s
 let C2:Context Ftmsgadd1:=Pin21.extend C1 r (z.penAxisVal (D:=C1) (p:=p) (g:=λt=>t.1.1) (i:=λt=>t.1.2) ⟨λw=>(z.landSpace p).sound w.1.1⟩ ⟨λw=>w.1.2⟩)
 let C3:Context Ftmsgadd2:=Pin21.extend C2 A (z.msgAxisVal (D:=C2) (p:=p) (g:=λt=>t.1.1.1) (i:=λt=>t.1.1.2) ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.2⟩)
 let C4:Context Ftmsgadd3:=Pin21.extend C3 q (z.penAxisVal (D:=C3) (p:=p) (g:=λt=>t.1.1.1.1) (i:=λt=>t.1.1.1.2) ⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩ ⟨λw=>w.1.1.1.2⟩)
 let D:Context Ftmsgadd4:=Pin21.extend C4 B (z.msgAxisVal (D:=C4) (p:=p) (g:=λt=>t.1.1.1.1.1) (i:=λt=>t.1.1.1.1.2) ⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.2⟩)
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hr: Val D r (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hA: Val D A (a:=λt=>MsgAt t.1.1.1.1.1.1 t.1.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hq: Val D q (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hB: Val D B (a:=λt=>MsgAt t.1.1.1.1.1.1 t.1.1.1.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.1.1.2⟩
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt t.1.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>hi.get w⟩
 have hf:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.1.1.1.2):=⟨λt=>t.2⟩
 revert h k
 refine Claim.use (C:=E) ⟨_,impV (z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (z.keepMessage hi hr) (z.keepMessage hi hA)) (impV (z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (z.keepMessage hi hq) (z.keepMessage hi hB)) (andV (z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (Rod.inkValAddR g₀ i₀ i₀ (z.keepMessage hi hr) (z.keepMessage hi hq)) (z.msgAddVal (g:=λt=>t.1.1.1.1.1.1.1) (z.keepMessage hi hk) (z.keepMessage hi hp) i₀ (z.keepMessage hi hA) (z.keepMessage hi hB))) (andV (z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (Rod.inkValSubR g₀ i₀ i₀ (z.keepMessage hi hr) (z.keepMessage hi hq)) (z.msgSubVal (g:=λt=>t.1.1.1.1.1.1.1) (z.keepMessage hi hk) (z.keepMessage hi hp) i₀ (z.keepMessage hi hA) (z.keepMessage hi hB))) (z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (Rod.inkValComp g₀ i₀ i₀ i₀ (z.keepMessage hi hr) (z.keepMessage hi hq)) (z.msgMulVal (g:=λt=>t.1.1.1.1.1.1.1) (z.keepMessage hi hk) (z.keepMessage hi hp) i₀ hf (z.keepMessage hi hA) (z.keepMessage hi hB))))))⟩ ?_
 intro ρ h k
 letI:=ρ.2
 letI:=Fintype.ofFinite ρ.1.1.1.1.1.1.2
 exact ⟨λc=>(h c).add (k c),λc=>(h c).sub (k c),λc=>(h c).mul (k c)⟩
lemma add (k:z.Note s q B):z.Note s (r+q) (A+B):=(arithmetic h k).1
lemma sub (k:z.Note s q B):z.Note s (r-q) (A-B):=(arithmetic h k).2.1
lemma mul (k:z.Note s q B):z.Note s (r*q) (A*B):=(arithmetic h k).2.2
private abbrev Ftmsgmono0:=(_:BerthAxis)×Stamp
private abbrev Ftmsgmono1:=(a:Ftmsgmono0)×(Rod.InkChart a.1.1).Rod a.1.2 a.1.2
private abbrev Ftmsgmono2:=(a:Ftmsgmono1)×MsgAt a.1.1.1 a.1.1.2
private abbrev Ftmsgmono3:=(_:Ftmsgmono2)×Stamp
set_option maxHeartbeats 400000 in
lemma mono (l:t <= s):z.Note t r A:=by
 let C0:=z.landAxis p z.L
 let C1:Context Ftmsgmono0:=adLand C0 s
 let C2:Context Ftmsgmono1:=Pin21.extend C1 r (z.penAxisVal (D:=C1) (p:=p) (g:=λt=>t.1.1) (i:=λt=>t.1.2) ⟨λw=>(z.landSpace p).sound w.1.1⟩ ⟨λw=>w.1.2⟩)
 let C3:Context Ftmsgmono2:=Pin21.extend C2 A (z.msgAxisVal (D:=C2) (p:=p) (g:=λt=>t.1.1.1) (i:=λt=>t.1.1.2) ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.2⟩)
 let D:Context Ftmsgmono3:=adLand C3 t
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hr: Val D r (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Rod t.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hA: Val D A (a:=λt=>MsgAt t.1.1.1.1.1 t.1.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.2):=⟨λw=>w.2⟩
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt t.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>hi.get w⟩
 have hf:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.1.1.2):=⟨λt=>t.2⟩
 revert h l
 refine Claim.use (C:=E) ⟨_,impV (z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (z.keepMessage hi hr) (z.keepMessage hi hA)) (impV (leAt (z.keepMessage hi ht) (z.keepMessage hi hs)) (z.noteVal g₀ i₀ hf (z.keepMessage hi ht) (z.keepMessage hi hr) (z.keepMessage hi hA)))⟩ ?_
 intro ρ h l
 letI:=ρ.2
 letI:=Fintype.ofFinite ρ.1.1.1.1.1.2
 exact λc=>(h c).mono (c.room_part l)
private abbrev Ftmsgagree0:=(_:BerthAxis)×Stamp
private abbrev Ftmsgagree1:=(a:Ftmsgagree0)×(Rod.InkChart a.1.1).Rod a.1.2 a.1.2
private abbrev Ftmsgagree2:=(a:Ftmsgagree1)×MsgAt a.1.1.1 a.1.1.2
private abbrev Ftmsgagree3:=(a:Ftmsgagree2)×(Rod.InkChart a.1.1.1.1).Rod a.1.1.1.2 a.1.1.1.2
private abbrev Ftmsgagree4:=(a:Ftmsgagree3)×(Rod.InkChart a.1.1.1.1.1).Land a.1.1.1.1.2
set_option maxHeartbeats 400000 in
lemma agree (k:z.Note s q A) (K):(r-q).Sends K (z.ghost s):=by
 rw [←Rod.pull_iff]
 let C0:=z.landAxis p z.L
 let C1:Context Ftmsgagree0:=adLand C0 s
 let C2:Context Ftmsgagree1:=Pin21.extend C1 r (z.penAxisVal (D:=C1) (p:=p) (g:=λt=>t.1.1) (i:=λt=>t.1.2) ⟨λw=>(z.landSpace p).sound w.1.1⟩ ⟨λw=>w.1.2⟩)
 let C3:Context Ftmsgagree2:=Pin21.extend C2 A (z.msgAxisVal (D:=C2) (p:=p) (g:=λt=>t.1.1.1) (i:=λt=>t.1.1.2) ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.2⟩)
 let C4:Context Ftmsgagree3:=Pin21.extend C3 q (z.penAxisVal (D:=C3) (p:=p) (g:=λt=>t.1.1.1.1) (i:=λt=>t.1.1.1.2) ⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩ ⟨λw=>w.1.1.1.2⟩)
 let D:Context Ftmsgagree4:=adLand C4 K
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hr: Val D r (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hA: Val D A (a:=λt=>MsgAt t.1.1.1.1.1.1 t.1.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hq: Val D q (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hK: Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.1.1.2⟩
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt t.1.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>hi.get w⟩
 have hf:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.1.1.1.2):=⟨λt=>t.2⟩
 revert h k
 refine Claim.use (C:=E) ⟨_,impV (z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (z.keepMessage hi hr) (z.keepMessage hi hA)) (impV (z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (z.keepMessage hi hq) (z.keepMessage hi hA)) (Rod.inkLE g₀ i₀ (z.keepMessage hi hK) (Rod.inkValPull g₀ i₀ i₀ (Rod.inkValSubR g₀ i₀ i₀ (z.keepMessage hi hr) (z.keepMessage hi hq)) (z.ghostVal g₀ i₀ (z.keepMessage hi hs)))))⟩ ?_
 intro ρ h k
 letI:=ρ.2
 letI:=Fintype.ofFinite ρ.1.1.1.1.1.1.2
 intro c x _;exact (h c).agree (k c) x
private abbrev Ftmsgstable0:=(_:BerthAxis)×Stamp
private abbrev Ftmsgstable1:=(a:Ftmsgstable0)×(Rod.InkChart a.1.1).Rod a.1.2 a.1.2
private abbrev Ftmsgstable2:=(a:Ftmsgstable1)×MsgAt a.1.1.1 a.1.1.2
private abbrev Ftmsgstable3:=(_:Ftmsgstable2)×Gauge
set_option maxHeartbeats 400000 in
lemma stable (a:Mode) (int:z.OkLocal A) (co:a.IsSep\/z.Coherent A) :
  r.Sends (z.berth s a) (z.berth s a):=by
 rw [←Rod.pull_iff]
 let C0:=z.landAxis p z.L
 let C1:Context Ftmsgstable0:=adLand C0 s
 let C2:Context Ftmsgstable1:=Pin21.extend C1 r (z.penAxisVal (D:=C1) (p:=p) (g:=λt=>t.1.1) (i:=λt=>t.1.2) ⟨λw=>(z.landSpace p).sound w.1.1⟩ ⟨λw=>w.1.2⟩)
 let C3:Context Ftmsgstable2:=Pin21.extend C2 A (z.msgAxisVal (D:=C2) (p:=p) (g:=λt=>t.1.1.1) (i:=λt=>t.1.1.2) ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.2⟩)
 let D:Context Ftmsgstable3:=adLand C3 a
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hr: Val D r (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Rod t.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hA: Val D A (a:=λt=>MsgAt t.1.1.1.1.1 t.1.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.2):=⟨λw=>w.2⟩
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt t.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>hi.get w⟩
 have hf:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.1.1.2):=⟨λt=>t.2⟩
 revert h int co
 refine Claim.use (C:=E) ⟨_,impV (z.noteVal g₀ i₀ hf (z.keepMessage hi hs) (z.keepMessage hi hr) (z.keepMessage hi hA)) (impV (z.okLocalVal (g:=λt=>t.1.1.1.1.1.1) (z.keepMessage hi hk) (z.keepMessage hi hp) i₀ (z.keepMessage hi hA))
  (impV (orV (leAt (mapV (u:=Gauge.shape) (constV (x:=(⟨1,0⟩:Gauge)))) (mapV (u:=Gauge.shape) (z.keepMessage hi ha))) (z.coherentVal (g:=λt=>t.1.1.1.1.1.1) (z.keepMessage hi hk) (z.keepMessage hi hp) i₀ (z.keepMessage hi hA)))
   (Rod.inkLE g₀ i₀ (z.berthVal g₀ i₀ (z.keepMessage hi hs) (z.keepMessage hi ha)) (Rod.inkValPull g₀ i₀ i₀ (z.keepMessage hi hr) (z.berthVal g₀ i₀ (z.keepMessage hi hs) (z.keepMessage hi ha))))))⟩ ?_
 intro ρ h int co
 letI:=ρ.2
 letI:=Fintype.ofFinite ρ.1.1.1.1.1.2
 exact λc=>(h c).stable _ (int _) (co.imp_right (λt=>t _))
end Note
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def polaris {I:Type} (s t:Stamp):A.Rod I I :=
 λc=>(c.room s).polar (c.room t)•LinearMap.id
lemma polaris_comm {I:Type} (s t:Stamp) (r:A.Rod I I) :
  Rod.comp (A.polaris s t) r=Rod.comp r (A.polaris s t):=by
 funext c;apply LinearMap.ext;intro x
 exact ((IsLocalization.linearMap_compatibleSMul (.powers c.P.pivot) _ _ _).map_smul
  (r c) ((c.room s).polar (c.room t)) x).symm
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def polaris (s t:Slot):z.Pen p:=(by refine (imLand (adLand (adLand (z.landAxis p z.L) s) t) _).pick ?_;exact (λρ=>Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2))
lemma polarisVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {s:Slot} {S:∀ t:Γ,Stamp}
   {t:Slot} {T:∀ t:Γ,Stamp}
   (hg: Model D (z.landSpace p).e g)
   (hI: Val D z.L (a:=λ _=>Type) i)
   (hs: Val D s (a:=λt=>Stamp) S)
   (ht: Val D t (a:=λt=>Stamp) T)
  : Val D (z.polaris (p:=p) s t) (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t))
       (λt=>(Rod.InkChart (g t)).polaris (I:=i t) (S t) (T t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hI
     · exact hs
   · exact ht
 all_goals rfl
private abbrev Ftpolariscomm0:=(_:BerthAxis)×Stamp
private abbrev Ftpolariscomm1:=(_:Ftpolariscomm0)×Stamp
private abbrev Ftpolariscomm2:=(a:Ftpolariscomm1)×(Rod.InkChart a.1.1.1).Rod a.1.1.2 a.1.1.2
lemma polaris_comm (s t) (r:z.Pen p):z.polaris s t*r=r*z.polaris s t:=by
 let D:Context Ftpolariscomm2:=adLand (adLand (adLand (z.landAxis p z.L) s) t) r
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=(prev here2)
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have hr: Val D r (a:=λt=>(Rod.InkChart t.1.1.1.1).Rod t.1.1.1.2 t.1.1.1.2) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,eqV (Rod.inkValComp hg hi hi hi (z.polarisVal hg hi hs ht) hr) (Rod.inkValComp hg hi hi hi hr (z.polarisVal hg hi hs ht))⟩ ?_
 rintro ⟨⟨⟨_,s⟩,t⟩,r⟩
 exact Atlas.polaris_comm _ s t r
variable {z} {s t:Slot}
namespace SplitJoint
open Land
variable (h:z.SplitJoint s t p) {c:z.Cell p}
include h
private abbrev Ftresidue0:=(_:BerthAxis)×Stamp
private abbrev Ftresidue1:=(_:Ftresidue0)×Stamp
private abbrev Ftresidue2:=(a:Ftresidue1)×Rod.InkCell a.1.1.1
private abbrev Ftresidue3:=(a:Ftresidue2)×a.2.Vec a.1.1.1.2
set_option maxHeartbeats 350000 in
lemma residue (x:z.yarn c) :
  (Land.Holds (z.ghost s) (x - (z.polaris s t).hit x)):=by
 let D:Context Ftresidue3:=adLand (adLand (adLand (adLand (z.landAxis p z.L) s) t) c) x
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=(prev (prev here2))
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=(prev here2)
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have hc: Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.1.2):=here1
 have hx: Val D x (a:=λt=>t.1.2.Vec t.1.1.1.1.2) (λt=>t.2):=here
 revert h
 refine Claim.use (C:=D) ⟨_,impV (z.splitVal hg hs ht) (Rod.inkHolds hg hi hc (z.ghostVal hg hi hs) (Rod.inkValSub hg hi hc hx (Rod.inkValHit hg hi hi (z.polarisVal hg hi hs ht) hc hx)))⟩ ?_
 rintro ⟨⟨⟨⟨_,s⟩,t⟩,c⟩,x⟩ h
 refine mem_lanes.mpr (λi=>c.P.mem_I.mpr ?_)
 change c.P.atX _ (_ - c.P.focusOn _ _*x i)=_
 rw [map_sub,map_mul,(Fork.focus (h c)).1,one_mul,sub_self]
private abbrev Ftresidue'0:=(_:BerthAxis)×Stamp
private abbrev Ftresidue'1:=(_:Ftresidue'0)×Stamp
private abbrev Ftresidue'2:=(a:Ftresidue'1)×Rod.InkCell a.1.1.1
private abbrev Ftresidue'3:=(a:Ftresidue'2)×a.2.Vec a.1.1.1.2
set_option maxHeartbeats 350000 in
lemma residue' (x:z.yarn c) :
  (Land.Holds (z.ghost t) ((z.polaris s t).hit x)):=by
 let D:Context Ftresidue'3:=adLand (adLand (adLand (adLand (z.landAxis p z.L) s) t) c) x
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=(prev (prev here2))
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=(prev here2)
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have hc: Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.1.2):=here1
 have hx: Val D x (a:=λt=>t.1.2.Vec t.1.1.1.1.2) (λt=>t.2):=here
 revert h
 refine Claim.use (C:=D) ⟨_,impV (z.splitVal hg hs ht) (Rod.inkHolds hg hi hc (z.ghostVal hg hi ht) (Rod.inkValHit hg hi hi (z.polarisVal hg hi hs ht) hc hx))⟩ ?_
 rintro ⟨⟨⟨⟨_,s⟩,t⟩,c⟩,x⟩ h
 refine mem_lanes.mpr (λi=>c.P.mem_I.mpr ?_)
 change c.P.atX _ (c.P.focusOn _ _*x i)=_
 rw [map_mul,(Fork.focus (h c)).2,zero_mul]
private abbrev Ftpullpolaris0:=(_:BerthAxis)×Stamp
private abbrev Ftpullpolaris1:=(_:Ftpullpolaris0)×Stamp
lemma pull_polaris:(z.polaris s t).pull (z.joint (p:=p) s t)=z.slit s t:=by
 let D:Context Ftpullpolaris1:=adLand (adLand (z.landAxis p z.L) s) t
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.2):=here
 revert h
 refine Claim.use (C:=D) ⟨_,impV (z.splitVal hg hs ht) (eqV (Rod.inkValPull hg hi hi (z.polarisVal hg hi hs ht) (z.jointVal hg hi hs ht)) (z.slitVal hg hi hs ht))⟩ ?_
 rintro ⟨⟨_,s⟩,t⟩ h
 funext c;apply Submodule.ext;intro x
 change _∈lanes _ _↔_∈lanes _ _
 rw [mem_lanes,mem_lanes]
 exact forall_congr' (λ _=>Fork.lands (h c))
lemma sends_polaris :
  (z.polaris (p:=p) s t).Sends (z.plain s) (z.freejoint s t):=by
 intro _ x hx
 refine holds_inf.mpr ⟨?_,(h.residue' x).mono (z.ghost_le ..)⟩
 simpa using hx.sub ((h.residue x).mono (z.ghost_le ..))
lemma sends_sum :
  (z.polaris (p:=p) s t+z.polaris t s).Sends (z.joint s t) (z.joint s t):=by
 intro _ x hx;rw [Rod.add_hit]
 have d:(Land.Holds (z.ghost s⊓z.ghost t) (x - ((z.polaris s t).hit x+(z.polaris t s).hit x))):=by
  rw [holds_inf]
  constructor
  · rw [← sub_sub];exact (h.residue x).sub (h.swap.residue' x)
  · rw [add_comm,← sub_sub];exact (h.swap.residue x).sub (h.residue' x)
 simpa using hx.sub (d.mono (by rw [h.joint_eq];exact le_sup_right))
lemma slit_fill:z.slit (p:=p) s t<=z.ghost s⊔(z.joint s t⊓z.ghost t):=by
 rw [← h.pull_polaris,le_iff]
 intro _ x hx
 exact holds_sup.mpr ⟨_,_,h.residue x,
  holds_inf.mpr ⟨(z.polaris s t).from_pull _ hx,h.residue' x⟩,sub_add_cancel ..⟩
lemma polaris_onto :
   z.freejoint (p:=p) s t<=z.joint s t⊔(z.polaris s t).send (z.plain s):=by
 rw [le_iff]
 intro _ x hx
 obtain ⟨xs,xt⟩:=holds_inf.mp hx
 rw [z.plain_eq,holds_sup] at xt
 obtain ⟨a,b,ea,tb,rfl⟩:=xt
 have ja:=ea.mono (z.earth_joint s t)
 have bs:(Land.Holds (z.plain s) b):=by simpa using xs.sub (ja.mono (z.joint_plain ..))
 have jb:=holds_inf.mpr ⟨h.residue b,tb.sub (h.residue' b)⟩
 exact holds_sup.mpr ⟨_,_,ja.add (jb.mono (by rw [h.joint_eq];exact le_sup_right)),
   (z.polaris s t).into _ bs,by abel⟩
lemma polaris_mono {a b} (l:a <= s) (m:b<=t) (g:z.SplitJoint a b p) (K) :
   (z.polaris (p:=p) s t - z.polaris a b).Sends K (z.joint a b):=by
 intro _ x _;rw [Rod.sub_hit,g.joint_eq]
 refine Holds.mono (holds_inf.mpr ⟨?_,?_⟩) le_sup_right
 · convert (g.residue x).sub ((h.residue x).mono (z.ghost_mono l)) using 1
   abel
 · exact ((h.residue' x).mono (z.ghost_mono m)).sub (g.residue' x)
end SplitJoint
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
lemma spring_chip (s:Stamp) (q:ℕ)
  (e:(s.notch n q).m n=min (s.m n) (max q 1)) (c:A.Chip) :
  (c.room (s.notch n q)).ghost=(c.room s).spring q:=by
 rw [Cabin.ghost,Cabin.code,Cabin.spring]
 have j:(c.room (s.notch n q)).j=(c.room s).j:=rfl
 rw [j]
 by_cases l:c.Lit s
 · rw [Chip.room_on (s:=s.notch n q) l,e,Chip.room_on l]
 · rw [Chip.room_off (s:=s.notch n q) l,Chip.room_off l,Nat.zero_min]
def trim {I J:Type} [Fintype I] (s:Stamp) (f:J->Gal(k₀.K/ℚ)->k₀.K)
  (l:I->J) (k:I->ℤ):A.Rod I I :=
 λc=>(c.room s).trimNib f l k
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {J:NSA.Obj.{0}}
variable (f:(Arr J ((Arr z.k.Gal z.k.K)))) (l:(Arr z.L J)) (k:(Arr z.L (fixed ℤ)))
open Classical
abbrev TwistAt (x:Rod.InkHub) (J:Type):=J->Gal((FieldAt x).K/ℚ)->(FieldAt x).K
open NSA.ShelfModel NSA.Transfer
section
variable {Γ:Type*} {D:Context Γ} {G:Γ->StationField} {i j:Γ->Type}
omit [PrismAPI] in
lemma twistAxisVal (hk: Val D z.k (a:=λ _=>StationField) G)
  (hj: Val D J (a:=λ _=>Type) j) :
  Val D (Arr J (Arr z.k.Gal z.k.K)) (a:=λ _=>Type)
   (λt=>j t->Gal((G t).K/ℚ)->(G t).K) :=
 ⟨λw=>rep_arr (hj.get w) (rep_arr (NF.rep_Gal (hk.get w)) (NF.rep_K (hk.get w)))⟩
lemma intAxisVal (hi: Val D z.L (a:=λ _=>Type) i) :
   Val D z.intSquare (a:=λ _=>Type) (λt=>Matrix (i t) (i t) ℤ):=by
 apply Rod.inkTypeD
 · apply pushV
   · exact emptyV
   · exact hi
 all_goals rfl
omit [PrismAPI] in
lemma arrowAxisVal {I:NSA.Obj.{0}}
  (hi: Val D I (a:=λ _=>Type) i)
  (hj: Val D J (a:=λ _=>Type) j) :
  Val D (Arr I J) (a:=λ _=>Type) (λt=>i t->j t) :=
 ⟨λw=>rep_arr (hi.get w) (hj.get w)⟩
end
private def trimRead (x:Rod.InkHub) (I:Type) (s:Stamp)
  {J:Type} (f:TwistAt x J) (l:I->J) (k:I->ℤ):(Rod.InkChart x).Rod I I :=
 if h:Finite I then
  letI := @Fintype.ofFinite _ h
  Atlas.trim (Rod.InkChart x) s f l k
 else Atlas.Rod.zero
def trim (s:Slot) (p:HPrime)
   (f:Arr J (Arr z.k.Gal z.k.K)) (l:Arr z.L J) (k:Arr z.L (fixed ℤ)):z.Pen p :=
 (by let C1:=adLand (z.landAxis p z.L) J
     let C2:=adLand C1 s
     let C3:=Pin21.extend C2 f (z.twistAxisVal (D:=C2) (J:=J)
      (G:=λt=>FieldAt t.1.1.1) (j:=λt=>t.1.2) ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.2⟩)
     let C4:=Pin21.extend C3 l (arrowAxisVal (D:=C3) (I:=z.L) (J:=J)
      (i:=λt=>t.1.1.1.2) (j:=λt=>t.1.1.2) ⟨λw=>w.1.1.1.2⟩ ⟨λw=>w.1.1.2⟩)
     let D:=Pin21.extend C4 k (arrowAxisVal (D:=C4) (I:=z.L) (J:=fixed ℤ)
      (i:=λt=>t.1.1.1.1.2) (j:=λ _=>ℤ) ⟨λw=>w.1.1.1.1.2⟩ (constV (x:=ℤ)))
     have hv: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1) :=
      ⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
     have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2) :=
      ⟨λw=>w.1.1.1.1.1.2⟩
     let T:Image D (z.rods p z.L z.L):=⟨_,z.penAxisVal hv hi⟩
     refine T.pick ?_
     exact λt=>trimRead t.1.1.1.1.1.1 t.1.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.1.2 t.2)
def antiskew (k:Arr z.L (fixed ℤ)):Arr z.L (fixed ℤ) :=
 (by refine (imLand (adLand (adLand start z.L) k) _).pick ?_;exact λt=>-t.2)
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i j:Γ->Type}
 {F:∀ t,TwistAt (g t) (j t)} {L:∀ t,i t->j t} {K:∀ t,i t->ℤ}
 {s:Slot} {S:Γ->Stamp} {f:Arr J (Arr z.k.Gal z.k.K)} {l:Arr z.L J} {k:Arr z.L (fixed ℤ)}
lemma antiskewVal (hi: Val D z.L (a:=λ _=>Type) i)
   (hk: Val D k (a:=λt=>i t->ℤ) K) :
   Val D (z.antiskew k) (a:=λt=>i t->ℤ) (λt=>-K t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact emptyV
     · exact hi
   · exact hk
 all_goals rfl
lemma trimVal (hg: Model D (z.landSpace p).e g)
   (hi: Val D z.L (a:=λ _=>Type) i)
   (hf:Held D (IsHFinite z.L) (λt=>Finite (i t)))
   (hj: Val D J (a:=λ _=>Type) j)
   (hs: Val D s (a:=λ _=>Stamp) S)
   (hF: Val D f (a:=λt=>TwistAt (g t) (j t)) F)
   (hl: Val D l (a:=λt=>i t->j t) L)
   (hk: Val D k (a:=λt=>i t->ℤ) K) :
   Val D (z.trim s p f l k) (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t))
     (λt=>letI := @Fintype.ofFinite _ (hf.get t);
              Atlas.trim (Rod.InkChart (g t)) (S t) (F t) (L t) (K t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · apply pushV
             · exact hg
             · exact hi
           · exact hj
         · exact hs
       · exact hF
     · exact hl
   · exact hk
 · rfl
 · apply heq_of_eq
   funext t
   simp only [trimRead,dif_pos (hf.get t)]
end
private abbrev ShiftAtT0:=(_:BerthAxis)×Type
private abbrev ShiftAtT1:=(_:ShiftAtT0)×Stamp
private abbrev ShiftAtT2:=(a:ShiftAtT1)×TwistAt a.1.1.1 a.1.2
private abbrev ShiftAtT3:=(a:ShiftAtT2)×(a.1.1.1.2->a.1.1.2)
private abbrev ShiftAtT4:=(a:ShiftAtT3)×(a.1.1.1.1.2->ℤ)
lemma trim_cancel (s p):z.trim s p f l k*z.trim s p f l (z.antiskew k)=1:=by
 let C0:=z.landAxis p z.L
 let C1:Context ShiftAtT0:=adLand C0 J
 let C2:Context ShiftAtT1:=adLand C1 s
 let C3:Context ShiftAtT2:=Pin21.extend C2 f (z.twistAxisVal (D:=C2) (J:=J) (G:=λt=>FieldAt t.1.1.1) (j:=λt=>t.1.2) ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.2⟩)
 let C4:Context ShiftAtT3:=Pin21.extend C3 l (arrowAxisVal (D:=C3) (I:=z.L) (J:=J) (i:=λt=>t.1.1.1.2) (j:=λt=>t.1.1.2) ⟨λw=>w.1.1.1.2⟩ ⟨λw=>w.1.1.2⟩)
 let D:Context ShiftAtT4:=Pin21.extend C4 k (arrowAxisVal (D:=C4) (I:=z.L) (J:=fixed ℤ) (i:=λt=>t.1.1.1.1.2) (j:=λ _=>ℤ) ⟨λw=>w.1.1.1.1.2⟩ (constV (x:=ℤ)))
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hJ: Val D J (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hf: Val D f (a:=λt=>TwistAt t.1.1.1.1.1.1 t.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hl: Val D l (a:=λt=>(t.1.1.1.1.1.2->t.1.1.1.1.2)) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hk: Val D k (a:=λt=>(t.1.1.1.1.1.2->ℤ)) (λt=>t.2):=⟨λw=>w.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>hi.get w⟩
 have hfin:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.1.1.1.2):=⟨λt=>t.2⟩
 have J₀:=z.keepMessage hi hJ
 have s₀:=z.keepMessage hi hs
 have f₀:=z.keepMessage hi hf
 have l₀:=z.keepMessage hi hl
 have k₀:=z.keepMessage hi hk
 have hr:=z.trimVal g₀ i₀ hfin J₀ s₀ f₀ l₀ k₀
 have hw:=z.trimVal g₀ i₀ hfin J₀ s₀ f₀ l₀ (z.antiskewVal i₀ k₀)
 refine Claim.use (C:=E) ⟨_,eqV (Rod.inkValComp g₀ i₀ i₀ i₀ hr hw) (Rod.inkValId g₀ i₀)⟩ ?_
 intro τ
 letI := @Fintype.ofFinite _ τ.2
 funext c
 exact Cabin.trim_cancel ..
private abbrev ShiftAtU0:=(_:BerthAxis)×Type
private abbrev ShiftAtU1:=(_:ShiftAtU0)×Stamp
private abbrev ShiftAtU2:=(a:ShiftAtU1)×TwistAt a.1.1.1 a.1.2
private abbrev ShiftAtU3:=(a:ShiftAtU2)×(a.1.1.1.2->a.1.1.2)
private abbrev ShiftAtU4:=(a:ShiftAtU3)×(a.1.1.1.1.2->ℤ)
private abbrev ShiftAtU5:=(_:ShiftAtU4)×Stamp
private abbrev ShiftAtU6:=(_:ShiftAtU5)×Gauge
lemma trim_preserves (s p t a) :
  (z.trim s p f l k).Sends (z.berth t a) (z.berth t a):=by
 rw [←Rod.pull_iff]
 let C0:=z.landAxis p z.L
 let C1:Context ShiftAtU0:=adLand C0 J
 let C2:Context ShiftAtU1:=adLand C1 s
 let C3:Context ShiftAtU2:=Pin21.extend C2 f (z.twistAxisVal (D:=C2) (J:=J) (G:=λt=>FieldAt t.1.1.1) (j:=λt=>t.1.2) ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.2⟩)
 let C4:Context ShiftAtU3:=Pin21.extend C3 l (arrowAxisVal (D:=C3) (I:=z.L) (J:=J) (i:=λt=>t.1.1.1.2) (j:=λt=>t.1.1.2) ⟨λw=>w.1.1.1.2⟩ ⟨λw=>w.1.1.2⟩)
 let C5:Context ShiftAtU4:=Pin21.extend C4 k (arrowAxisVal (D:=C4) (I:=z.L) (J:=fixed ℤ) (i:=λt=>t.1.1.1.1.2) (j:=λ _=>ℤ) ⟨λw=>w.1.1.1.1.2⟩ (constV (x:=ℤ)))
 let C6:Context ShiftAtU5:=adLand C5 t
 let D:Context ShiftAtU6:=adLand C6 a
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.2⟩
 have hJ: Val D J (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hf: Val D f (a:=λt=>TwistAt t.1.1.1.1.1.1.1.1 t.1.1.1.1.1.1.2) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hl: Val D l (a:=λt=>(t.1.1.1.1.1.1.1.2->t.1.1.1.1.1.1.2)) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hk: Val D k (a:=λt=>(t.1.1.1.1.1.1.1.2->ℤ)) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.2):=⟨λw=>w.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.1.1.2):=⟨λw=>hi.get w⟩
 have hfin:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.1.1.1.1.1.2):=⟨λt=>t.2⟩
 have J₀:=z.keepMessage hi hJ
 have s₀:=z.keepMessage hi hs
 have f₀:=z.keepMessage hi hf
 have l₀:=z.keepMessage hi hl
 have k₀:=z.keepMessage hi hk
 have t₀:=z.keepMessage hi ht
 have a₀:=z.keepMessage hi ha
 have hr:=z.trimVal g₀ i₀ hfin J₀ s₀ f₀ l₀ k₀
 have hx:=z.berthVal g₀ i₀ t₀ a₀
 refine Claim.use (C:=E) ⟨_,Rod.inkLE g₀ i₀ hx (Rod.inkValPull g₀ i₀ i₀ hr hx)⟩ ?_
 intro τ
 letI := @Fintype.ofFinite _ τ.2
 intro c
 exact Cabin.trim_preserves ..
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {Γ:Type*} {D:Context Γ} {G:Γ->StationField} {P:Γ->Nat.Primes}
 {i j:Γ->Type} {F:∀ t,j t->Gal((G t).K/ℚ)->(G t).K}
 {L:∀ t,i t->j t} {K:∀ t,i t->ℤ} {T:Γ->ℕ}
 {f:Arr J (Arr z.k.Gal z.k.K)} {l:Arr z.L J} {k:Arr z.L (fixed ℤ)}
 {A B:z.intSquare} {U V:∀ t,Matrix (i t) (i t) ℤ} {h:fixed ℕ}
omit [PrismAPI] in
private lemma twistProp {Δ:Type*} {m:Δ->Prop} {e:Env Δ}
 {s:Γ->Δ} {q:Γ->Prop} (h: Model D e s) (eq:(λt=>m (s t))=q) :
 Pin21.Rel D (readProp Δ m e) q:=eq ▸ propV h
omit [PrismAPI] in
lemma twistAllVal (hg: Val D z.k (a:=λ _=>StationField) G)
   (hp: Val D p (a:=λ _=>Nat.Primes) P)
   (hj: Val D J (a:=λ _=>Type) j)
   (hf: Val D f (a:=λt=>j t->Gal((G t).K/ℚ)->(G t).K) F) :
   Pin21.Rel D (∀ x,z.k.TensorUnit p (f x))
     (λt=>∀ x,Square.TensorUnit (P t) (F t x)):=by
 apply everyV (q:=λt=>Square.TensorUnit (P t.1) (F t.1 t.2)) hj
 intro x
 have he: Val (Pin21.extend D x hj) (f x)
     (a:=λt=>Gal((G t.1).K/ℚ)->(G t.1).K) (λt=>F t.1 t.2) :=
   ⟨λw=>rep_ieval (hj.get w.1)
     (rep_arr (NF.rep_Gal (hg.get w.1)) (NF.rep_K (hg.get w.1))) (hf.get w.1) w.2⟩
 apply twistProp
 · apply pushV
   · apply pushV
     · apply pushV
       · exact emptyV
       · exact prev hg
     · exact prev hp
   · exact he
 all_goals rfl
omit [PrismAPI] in
lemma spinAtVal (hg: Val D z.k (a:=λ _=>StationField) G)
  (hp: Val D p (a:=λ _=>Nat.Primes) P)
  (hi: Val D z.L (a:=λ _=>Type) i)
  (hj: Val D J (a:=λ _=>Type) j)
  (hf: Val D f (a:=λt=>j t->Gal((G t).K/ℚ)->(G t).K) F)
  (hl: Val D l (a:=λt=>i t->j t) L)
  (hk: Val D k (a:=λt=>i t->ℤ) K) :
  Val D (z.atPrime p (z.spin f l k))
    (a:=λt=>Atlas.Msg (G t) (P t) (i t))
    (λt _=>Cabin.whirl (F t) (L t) (K t)):=by
 have h: Val D (z.spin f l k)
    (a:=λt=>Gal((G t).K/ℚ)->Matrix (i t) (i t) (G t).K)
    (λt=>Cabin.whirl (F t) (L t) (K t)):=by
  apply dataD
  · apply pushV
    · apply pushV
      · apply pushV
        · apply pushV
          · apply pushV
            · apply pushV
              · exact emptyV
              · exact hg
            · exact hi
          · exact hj
        · exact hf
      · exact hl
    · exact hk
  all_goals rfl
 exact ⟨λw=>rep_iconst (NF.rep_fin (hg.get w) (hp.get w))
  (rep_arr (NF.rep_Gal (hg.get w)) (NF.rep_mat (hg.get w) (hi.get w) (hi.get w))) (h.get w)⟩
lemma fromIntVal (hg: Val D z.k (a:=λ _=>StationField) G)
   (hi: Val D z.L (a:=λ _=>Type) i)
   (hA: Val D A (a:=λt=>Matrix (i t) (i t) ℤ) U) :
   Val D (z.fromInt A) (a:=λt=>Matrix (i t) (i t) (G t).K)
     (λt=>(U t).map (Int.castRingHom (G t).K)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact emptyV
       · exact hi
     · exact hg
   · exact hA
 all_goals rfl
lemma orderVal (hi: Val D z.L (a:=λ _=>Type) i)
   (hj: Val D J (a:=λ _=>Type) j)
   (hA: Val D A (a:=λt=>Matrix (i t) (i t) ℤ) U)
   (hB: Val D B (a:=λt=>Matrix (i t) (i t) ℤ) V)
   (hl: Val D l (a:=λt=>i t->j t) L)
   (hk: Val D k (a:=λt=>i t->ℤ) K)
   (ht: Val D h (a:=λ _=>ℕ) T)
   (hf:Held D (IsHFinite z.L) (λt=>Finite (i t))) :
   Pin21.Rel D (z.HasOrder A B l k h)
     (λt=>letI:=hf.get t;UniversalOrder (U t) (V t) (L t) (K t) (T t)):=by
 apply Rod.inkPropD
 · apply heldModel (x:=z.finite.out)
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · apply pushV
             · apply pushV
               · apply pushV
                 · exact emptyV
                 · exact hi
               · exact hj
             · exact hA
           · exact hB
         · exact hl
       · exact hk
     · exact ht
   · exact hf
 all_goals rfl
lemma notchVal {s:Slot} {S:Γ->Stamp} {N:Γ->ℕ}
   (hs: Val D s (a:=λ _=>Stamp) S)
   (hn: Val D z.n (a:=λ _=>ℕ) N)
   (ht: Val D h (a:=λ _=>ℕ) T) :
   Val D (z.notch s h) (a:=λ _=>Stamp) (λt=>(S t).notch (N t) (T t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact emptyV
       · exact hs
     · exact hn
   · exact ht
 all_goals rfl
end
lemma nibFinVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
  {M:z.mat} {m:∀ t,MatrixAt (g t) (i t)}
  (hg: Model D (z.landSpace p).e g)
  (hi: Val D z.L (a:=λ _=>Type) i)
  (hf:Held D (IsHFinite z.L) (λt=>Finite (i t)))
  (hm: Val D M (a:=λt=>MatrixAt (g t) (i t)) m) :
  Val D (z.nib (p:=p) M) (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t))
   (λt=>letI := @Fintype.ofFinite _ (hf.get t);
     Atlas.nib (Rod.InkChart (g t)) (m t)):=by
 refine laterValMass (z.nibVal hg hi hm) ?_
 funext t
 let A:=Rod.InkChart (g t)
 change (if h:Finite (i t) then letI := @Fintype.ofFinite _ h;Atlas.nib A (m t)
    else Atlas.Rod.zero)=_
 rw [dif_pos (hf.get t)]
private lemma springMark (s:Stamp) (n i:ℕ) (h:0<n) :
   (s.notch n i).m n=min (s.m n) (max i 1):=by
 simp only [Stamp.m,Stamp.notch,max_eq_left (show 1<=n from h)]
 rw [mul_min_of_nonneg _ _ (by positivity),mul_div_cancel₀ _ (by positivity),
   Monotone.map_min Nat.ceil_mono,Nat.ceil_natCast]
private abbrev ShiftAtV0:=(_:BerthAxis)×Type
private abbrev ShiftAtV1:=(_:ShiftAtV0)×Stamp
private abbrev ShiftAtV2:=(a:ShiftAtV1)×TwistAt a.1.1.1 a.1.2
private abbrev ShiftAtV3:=(a:ShiftAtV2)×(a.1.1.1.2->a.1.1.2)
private abbrev ShiftAtV4:=(a:ShiftAtV3)×(a.1.1.1.1.2->ℤ)
private abbrev ShiftAtV5:=(a:ShiftAtV4)×Matrix a.1.1.1.1.1.2 a.1.1.1.1.1.2 ℤ
private abbrev ShiftAtV6:=(a:ShiftAtV5)×Matrix a.1.1.1.1.1.1.2 a.1.1.1.1.1.1.2 ℤ
private abbrev ShiftAtV7:=(_:ShiftAtV6)×ℕ
private abbrev ShiftAtV8:=(a:ShiftAtV7)×(Rod.InkChart a.1.1.1.1.1.1.1.1.1).Rod a.1.1.1.1.1.1.1.1.2 a.1.1.1.1.1.1.1.1.2
private abbrev ShiftAtV9:=(_:ShiftAtV8)×ℕ
variable {f} (u:∀ j,z.k.TensorUnit p (f j))
include u
omit [PrismAPI] in
set_option maxHeartbeats 425000 in
lemma whirl_ok:z.OkLocal (z.atPrime p (z.spin f l k)):=by
 let C1:=adLand start z.k
 let C2:=adLand C1 p
 let C3:=adLand C2 z.L
 let C4:=adLand C3 J
 let C5:=Pin21.extend C4 f (z.twistAxisVal (D:=C4) (J:=J)
  (G:=λt=>t.1.1.1.2) (j:=λt=>t.2) ⟨λw=>w.1.1.1.2⟩ ⟨λw=>w.2⟩)
 let C6:=Pin21.extend C5 l (arrowAxisVal (D:=C5) (I:=z.L) (J:=J)
  (i:=λt=>t.1.1.2) (j:=λt=>t.1.2) ⟨λw=>w.1.1.2⟩ ⟨λw=>w.1.2⟩)
 let D:=Pin21.extend C6 k (arrowAxisVal (D:=C6) (I:=z.L) (J:=fixed ℤ)
  (i:=λt=>t.1.1.1.2) (j:=λ _=>ℤ) ⟨λw=>w.1.1.1.2⟩ (constV (x:=ℤ)))
 have hg: Val D z.k (a:=λ _=>StationField) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.2⟩
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hj: Val D J (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hf: Val D f (a:=λt=>t.1.1.1.2->Gal(t.1.1.1.1.1.1.2.K/ℚ)->t.1.1.1.1.1.1.2.K)
   (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hl: Val D l (a:=λt=>t.1.1.1.1.2->t.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hk: Val D k (a:=λt=>t.1.1.1.1.2->ℤ) (λt=>t.2):=⟨λw=>w.2⟩
 have hspin:=z.spinAtVal hg hp hi hj hf hl hk
 have hO:Pin21.Rel D (z.OkLocal (z.atPrime p (z.spin f l k)))
   (λt=>∀ (v:FinEmb t.1.1.1.1.1.1.2.K t.1.1.1.1.1.2) (σ:Gal(t.1.1.1.1.1.1.2.K/ℚ)) i j,
    ‖v (σ (Cabin.whirl t.1.1.2 t.1.2 t.2 σ i j))‖ <= 1) :=
  ⟨λw=>FlightRep.ol (hg.get w) (hi.get w) (hp.get w) (hspin.get w)⟩
 revert u
 refine Claim.use (C:=D) ⟨_,impV (z.twistAllVal hg hp hj hf) hO⟩ ?_
 intro τ hv v σ i j
 exact Cabin.whirl_ok τ.1.2 τ.2 hv σ i j v
set_option maxHeartbeats 535000 in
private lemma boostFrom {A B h} (uh:z.HasOrder A B l k h) (s) {r}
  (w:z.Note s r (z.atPrime p (z.spin f l k))) (q)
  {Γ:Type*} {E:Context Γ} {g:Γ->Rod.InkHub} {i j:Γ->Type}
  {S:Γ->Stamp} {F:∀ t,TwistAt (g t) (j t)} {L:∀ t,i t->j t} {K:∀ t,i t->ℤ}
  {U V:∀ t,Matrix (i t) (i t) ℤ} {H Q:Γ->ℕ}
  {R:∀ t,(Rod.InkChart (g t)).Rod (i t) (i t)}
  (g₀: Model E (z.landSpace p).e g)
  (i₀: Val E z.L (a:=λ _=>Type) i)
  (hfin:Held E (IsHFinite z.L) (λt=>Finite (i t)))
  (J₀: Val E J (a:=λ _=>Type) j)
  (s₀: Val E s (a:=λ _=>Stamp) S)
  (f₀: Val E f (a:=λt=>TwistAt (g t) (j t)) F)
  (l₀: Val E l (a:=λt=>i t->j t) L)
  (k₀: Val E k (a:=λt=>i t->ℤ) K)
  (A₀: Val E A (a:=λt=>Matrix (i t) (i t) ℤ) U)
  (B₀: Val E B (a:=λt=>Matrix (i t) (i t) ℤ) V)
  (h₀: Val E h (a:=λ _=>ℕ) H)
  (r₀: Val E r (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t)) R)
  (q₀: Val E q (a:=λ _=>ℕ) Q)
  (fld: Val E z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (pr: Val E p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (cnt: Val E z.n (a:=λ _=>ℕ) (λt=>(g t).1.1.2)) :
  (z.nib (z.fromInt A)*(z.trim s p f l k*(r*z.nib (z.fromInt B)))).Sends
   (z.ghost (z.notch s q)) (z.ghost (z.notch s (q+h))):=by
 rw [← Rod.pull_iff]
 have htwist:=z.twistAllVal fld pr J₀ f₀
 have horder:=z.orderVal i₀ J₀ A₀ B₀ l₀ k₀ h₀ hfin
 have hspin:=z.spinAtVal fld pr i₀ J₀ f₀ l₀ k₀
 have hnote:=z.noteVal g₀ i₀ hfin s₀ r₀ hspin
 have hleft:=z.nibFinVal g₀ i₀ hfin (z.fromIntVal fld i₀ A₀)
 have hright:=z.nibFinVal g₀ i₀ hfin (z.fromIntVal fld i₀ B₀)
 have htrim:=z.trimVal g₀ i₀ hfin J₀ s₀ f₀ l₀ k₀
 have hx:=z.ghostVal g₀ i₀ (z.notchVal s₀ cnt q₀)
 have hy:=z.ghostVal g₀ i₀ (z.notchVal s₀ cnt (mapV₂ (u:=λx y:ℕ=>x+y) q₀ h₀))
 have h₁:=Rod.inkValComp g₀ i₀ i₀ i₀ r₀ hright
 have h₂:=Rod.inkValComp g₀ i₀ i₀ i₀ htrim h₁
 have h₃:=Rod.inkValComp g₀ i₀ i₀ i₀ hleft h₂
 have h₄:=Rod.inkValPull g₀ i₀ i₀ h₃ hy
 have hn:=z.n_pos
 revert u uh w hn
 refine Claim.use (C:=E) ⟨_,impV htwist (impV horder (impV hnote
  (impV (ltAt (constV (x:=(0:ℕ))) cnt) (Rod.inkLE g₀ i₀ hx h₄))))⟩ ?_
 intro τ u uh w hn
 letI:=(hfin.get τ)
 letI := @Fintype.ofFinite _ (hfin.get τ)
 intro c
 change lanes _ (c.room _).ghost<=(lanes _ (c.room _).ghost).comap _
 rw [Atlas.spring_chip _ _ _ (springMark _ _ _ hn),Atlas.spring_chip _ _ _ (springMark _ _ _ hn)]
 exact Cabin.boost_ghost _ uh u (Q τ) (w c)
set_option maxHeartbeats 590000 in
lemma boost_ghost {A B h} (uh:z.HasOrder A B l k h) (s) {r}
  (w:z.Note s r (z.atPrime p (z.spin f l k))) (q) :
  (z.nib (z.fromInt A)*(z.trim s p f l k*(r*z.nib (z.fromInt B)))).Sends
   (z.ghost (z.notch s q)) (z.ghost (z.notch s (q+h))):=by
 let C0:=z.landAxis p z.L
 let C1:Context ShiftAtV0:=adLand C0 J
 let C2:Context ShiftAtV1:=adLand C1 s
 let C3:Context ShiftAtV2:=Pin21.extend C2 f (z.twistAxisVal (D:=C2) (J:=J) (G:=λt=>FieldAt t.1.1.1) (j:=λt=>t.1.2) ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.2⟩)
 let C4:Context ShiftAtV3:=Pin21.extend C3 l (arrowAxisVal (D:=C3) (I:=z.L) (J:=J) (i:=λt=>t.1.1.1.2) (j:=λt=>t.1.1.2) ⟨λw=>w.1.1.1.2⟩ ⟨λw=>w.1.1.2⟩)
 let C5:Context ShiftAtV4:=Pin21.extend C4 k (arrowAxisVal (D:=C4) (I:=z.L) (J:=fixed ℤ) (i:=λt=>t.1.1.1.1.2) (j:=λ _=>ℤ) ⟨λw=>w.1.1.1.1.2⟩ (constV (x:=ℤ)))
 let C6:Context ShiftAtV5:=Pin21.extend C5 A (z.intAxisVal (D:=C5) (i:=λt=>t.1.1.1.1.1.2) ⟨λw=>w.1.1.1.1.1.2⟩)
 let C7:Context ShiftAtV6:=Pin21.extend C6 B (z.intAxisVal (D:=C6) (i:=λt=>t.1.1.1.1.1.1.2) ⟨λw=>w.1.1.1.1.1.1.2⟩)
 let C8:Context ShiftAtV7:=adLand C7 h
 let C9:Context ShiftAtV8:=Pin21.extend C8 r (z.penAxisVal (D:=C8) (p:=p) (g:=λt=>t.1.1.1.1.1.1.1.1.1) (i:=λt=>t.1.1.1.1.1.1.1.1.2) ⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1.1.1.1⟩ ⟨λw=>w.1.1.1.1.1.1.1.1.2⟩)
 let D:Context ShiftAtV9:=adLand C9 q
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1.1.1.1.1.1⟩
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.1.2⟩
 have hJ: Val D J (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hf: Val D f (a:=λt=>TwistAt t.1.1.1.1.1.1.1.1.1.1.1 t.1.1.1.1.1.1.1.1.1.2) (λt=>t.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.2⟩
 have hl: Val D l (a:=λt=>(t.1.1.1.1.1.1.1.1.1.1.2->t.1.1.1.1.1.1.1.1.1.2)) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.2⟩
 have hk: Val D k (a:=λt=>(t.1.1.1.1.1.1.1.1.1.1.2->ℤ)) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hA: Val D A (a:=λt=>Matrix t.1.1.1.1.1.1.1.1.1.1.2 t.1.1.1.1.1.1.1.1.1.1.2 ℤ) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hB: Val D B (a:=λt=>Matrix t.1.1.1.1.1.1.1.1.1.1.2 t.1.1.1.1.1.1.1.1.1.1.2 ℤ) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hh: Val D h (a:=λ _=>ℕ) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hr: Val D r (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1.1.1.1.1.1).Rod t.1.1.1.1.1.1.1.1.1.1.2 t.1.1.1.1.1.1.1.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hq: Val D q (a:=λ _=>ℕ) (λt=>t.2):=⟨λw=>w.2⟩
 have hField: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1.1.1.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
 have hPrime: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt t.1.1.1.1.1.1.1.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
 have hCount: Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hi⟩
 have g₀: Model E (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1.1.1.1.1.1):=⟨λw=>hg.get w⟩
 have i₀: Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.1.1.1.1.1.2):=⟨λw=>hi.get w⟩
 have hfin:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.1.1.1.1.1.1.1.1.2):=⟨λt=>t.2⟩
 have J₀:=z.keepMessage hi hJ
 have s₀:=z.keepMessage hi hs
 have f₀:=z.keepMessage hi hf
 have l₀:=z.keepMessage hi hl
 have k₀:=z.keepMessage hi hk
 have A₀:=z.keepMessage hi hA
 have B₀:=z.keepMessage hi hB
 have h₀:=z.keepMessage hi hh
 have r₀:=z.keepMessage hi hr
 have q₀:=z.keepMessage hi hq
 have fld:=z.keepMessage hi hField
 have pr:=z.keepMessage hi hPrime
 have cnt:=z.keepMessage hi hCount
 exact z.boostFrom (l:=l) (k:=k) (u:=u) uh s w q g₀ i₀ hfin J₀ s₀ f₀ l₀ k₀ A₀ B₀ h₀ r₀ q₀ fld pr cnt
end Params
namespace Params
variable (z:Params) {p:HPrime}
def Tax (a b:Mode) (A:z.localMat p) :=
 z.OkLocal (z.vertical p (z.powMat p (a.shift - b.shift))*A)
lemma OK.integralMsg {z A} (h:OK z A) (p):z.OkLocal (z.vertical p A) :=
 z.okLocal_vertical.mpr (h.integralAt p)
lemma integralMsg_one (p):z.OkLocal (p:=p) 1 :=
 z.vertical_one p ▸ z.ok_one.integralMsg p
variable {a b d:Mode} {A B:z.localMat p}
open IsUltrametricDist
open NSA.ShelfModel NSA.Transfer NF FlightRep Filter Classical
lemma integralMsg_add (h:z.OkLocal A) (k:z.OkLocal B):z.OkLocal (A+B):=by
 obtain ⟨_,_,L,_,X,Y,_,g,l,m,u,v,_,_⟩:=getL z p A B B
 apply (ol g l m (addL g l m u v)).mpr
 filter_upwards [(ol g l m u).mp h,(ol g l m v).mp k] with r f t
 intro w σ i j
 simp only [Pi.add_apply,Matrix.add_apply,map_add]
 exact (norm_add_le_max ..).trans (max_le (f ..) (t ..))
lemma integralMsg_mul (h:z.OkLocal A) (k:z.OkLocal B):z.OkLocal (A*B):=by
 obtain ⟨_,_,L,_,X,Y,_,g,l,m,u,v,_,d⟩:=getL z p A B B
 apply (ol g l m (loc g l m u v z.finite.out d)).mpr
 filter_upwards [(ol g l m u).mp h,(ol g l m v).mp k] with r f t
 intro w σ i j
 letI:=d r
 letI:=Fintype.ofFinite (L r)
 letI:Nonempty (L r):=⟨i⟩
 simp only [FlightRep.prod,Pi.mul_apply,Matrix.mul_apply,map_sum,map_mul]
 refine norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty (λa _ => ?_)
 rw [norm_mul]
 exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (f ..) (norm_nonneg _) (t ..)
lemma mulmsg_assoc (A B C:z.localMat p):(A*B)*C=A*(B*C):=by
 obtain ⟨_,_,L,_,X,Y,Z,g,l,m,u,v,w,d⟩:=getL z p A B C
 have t:=loc g l m (loc g l m u v z.finite.out d) w z.finite.out d
 have q:=loc g l m u (loc g l m v w z.finite.out d) z.finite.out d
 exact (t.eq_iff q).mpr (.of_forall λi=>by
  letI:=d i
  letI:=Fintype.ofFinite (L i)
  exact mul_assoc (X i) (Y i) (Z i))
lemma integralMsg_zero (p):z.OkLocal (p:=p) 0:=by
 obtain ⟨_,_,L,_,_,_,_,g,l,m,_,_,_,_⟩:=getL z p 0 0 0
 have o:=rep_iconst (rep_fin g m) (rep_arr (rep_Gal g) (rep_mat g l l))
  (rep_iconst (rep_Gal g) (rep_mat g l l) (rep_matrixZero g l l))
 apply (ol g l m o).mpr
 exact .of_forall λ _ _ _ _ _=>by simp
lemma mulmsg_zero (X:z.localMat p):X*0=0:=by
 obtain ⟨_,_,L,_,Y,_,_,g,l,m,u,_,_,d⟩:=getL z p X X X
 have o:=rep_iconst (rep_fin g m) (rep_arr (rep_Gal g) (rep_mat g l l))
  (rep_iconst (rep_Gal g) (rep_mat g l l) (rep_matrixZero g l l))
 exact ((loc g l m u o z.finite.out d).eq_iff o).mpr (.of_forall λi=>by
  letI:=d i
  letI:=Fintype.ofFinite (L i)
  exact mul_zero (Y i))
lemma tax_zero (a b):z.Tax (p:=p) a b 0:=by
 rw [Tax,z.mulmsg_zero]
 exact z.integralMsg_zero p
lemma tax_ok (h:z.OkLocal A) (l:b.shift<=a.shift):z.Tax a b A:=by
 obtain ⟨e,t⟩:∃ e:(fixed ℕ),a.shift - b.shift=e:=by
  (revert l;refine (askMass (adLand (adLand start b) a) _).use ?_;rintro ⟨⟨_,b⟩,a⟩ l);exact ⟨_,(Int.toNat_of_nonneg (sub_nonneg.mpr l)).symm⟩
 rw [Tax,t]
 exact z.integralMsg_mul ((z.ok_powMat p e).integralMsg p) h
lemma tax_twist (a e):z.Tax a (a.twist e) (z.vertical p (z.powMat p e)):=by
 rw [Tax,← vertical_mul,← z.powMat_add,Mode.shift_twist,show a.shift - (a.shift+e)+e=0
  by abel,powMat_zero,vertical_one]
 exact z.integralMsg_one p
variable {z}
lemma Tax.add (h:z.Tax a b A) (k:z.Tax a b B):z.Tax a b (A+B):=by
 have dist (X:z.localMat p):X*(A+B)=X*A+X*B:=by
  obtain ⟨_,_,L,_,U,V,W,g,l,m,u,v,w,d⟩:=getL z p X A B
  have t:=loc g l m u (addL g l m v w) z.finite.out d
  have q:=addL g l m (loc g l m u v z.finite.out d) (loc g l m u w z.finite.out d)
  exact (t.eq_iff q).mpr (.of_forall λi=>by
   letI:=d i
   letI:=Fintype.ofFinite (L i)
   exact mul_add (U i) (V i) (W i))
 rw [Tax,dist];exact z.integralMsg_add h k
lemma Tax.neg (h:z.Tax a b A):z.Tax a b (-A):=by
 have d (X:z.localMat p):X*(-A) = -(X*A):=by
  obtain ⟨_,_,L,_,U,V,_,g,l,m,u,v,_,e⟩:=getL z p X A A
  have t:=loc g l m u (negL g l m v) z.finite.out e
  have q:=negL g l m (loc g l m u v z.finite.out e)
  exact (t.eq_iff q).mpr (.of_forall λi=>by
   letI:=e i
   letI:=Fintype.ofFinite (L i)
   exact mul_neg (U i) (V i))
 have n (X:z.localMat p):z.OkLocal X->z.OkLocal (-X):=by
  intro f
  obtain ⟨_,_,_,_,_,_,_,g,l,m,u,_,_,_⟩:=getL z p X X X
  apply (ol g l m (negL g l m u)).mpr
  filter_upwards [(ol g l m u).mp f] with i hv
  intro w σ a b
  simpa using hv w σ a b
 rw [Tax,d];exact n _ h
lemma Tax.mul (h:z.Tax b d A) (k:z.Tax a b B):z.Tax a d (A*B):=by
 rw [Tax,show a.shift - d.shift=b.shift - d.shift+(a.shift - b.shift) by
   abel,
  powMat_add,vertical_mul,z.mulmsg_assoc, <- z.mulmsg_assoc _ A _,z.powComm _ A,
  z.mulmsg_assoc A, <- z.mulmsg_assoc]
 exact z.integralMsg_mul h k
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def Visa (s:Slot) (a b:Mode) (A:z.localMat p):Prop :=
 z.Tax a b A /\ ∃ r,z.Note s r A/\r.Sends (z.berth s a) (z.berth s b)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Classical
private abbrev BaseK:=(ρ:(_:(_:(_:Unit)×StationField)×ℕ)×ℝ) ×
 ((p:Nat.Primes)->Atlas ρ.1.1.2 p ρ.1.2 ρ.2)
private abbrev PrefixK:=(_:BaseK)×Type
private def visaPlain (g:BaseK) (I:Type):FlightRep.Book g.1.1.1.2 I :=
 λs p a b A =>
  if h:Finite I then
   letI := @Fintype.ofFinite _ h
   let G:=g.2 p
   let M:=λ(_:FinEmb g.1.1.1.2.K p) (_:Gal(g.1.1.1.2.K/ℚ)) =>
    (p.val:g.1.1.1.2.K)^(a.shift-b.shift)•(1:Matrix I I g.1.1.1.2.K)
   (∀ (v:FinEmb g.1.1.1.2.K p) (σ:Gal(g.1.1.1.2.K/ℚ)) i j, ‖v (σ ((M*A) v σ i j))‖ <= 1) ∧
    ∃ r:G.Rod I I,G.Note s r A/\G.berth s a<=r.pull (G.berth s b)
  else False
def permits:z.Passports:=by
 let C1:=adLand start z.k
 let C2:=adLand C1 z.n
 let C3:=adLand C2 z.bar
 let C4:Context BaseK:=adLand C3 z.maps
 let D:Context PrefixK:=adLand C4 z.L
 have hk:Val D z.k (a:=λ _=>StationField) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.2):=⟨λw=>w.2⟩
 have ht:Val D z.Passports (a:=λ _=>Type) (λt=>FlightRep.Book t.1.1.1.1.2 t.2) :=
  ⟨λw=>rep_passportsCore (hk.get w) (hi.get w)⟩
 let T:Image D z.Passports:=⟨_,ht⟩
 exact T.pick (λt=>visaPlain t.1 t.2)
abbrev readsPermit (F:z.Passports) (s:Slot) (p:HPrime) (a b:Mode) (A:z.localMat p):Prop :=
 Plates.fliesCore z.k z.L F s p a b A
private abbrev stateBase (g:Rod.InkHub):BaseK :=
 ⟨⟨⟨⟨(),FieldAt g⟩,g.1.1.2⟩,g.1.2⟩,g.2⟩
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {s:Slot} {S:Γ->Stamp} {a b:Mode} {U V:Γ->Gauge}
 {A:z.localMat p} {M:∀ t,MsgAt (g t) (i t)}
 {e:fixed ℤ} {T:Γ->ℤ}
lemma primePowerVal (hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hp:Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
   (he:Val D e (a:=λ _=>ℤ) T) :
   Val D (z.k.primePow p e) (a:=λt=>(FieldAt (g t)).K)
     (λt=>((PrimeAt (g t)).val:(FieldAt (g t)).K)^T t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact emptyV
       · exact hk
     · exact hp
   · exact he
 all_goals rfl
lemma powMatVal (hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hp:Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (hi:Val D z.L (a:=λ _=>Type) i)
  (he:Val D e (a:=λ _=>ℤ) T) :
  Val D (z.powMat p e) (a:=λt=>MatrixAt (g t) (i t))
   (λt=>((PrimeAt (g t)).val:(FieldAt (g t)).K)^T t•(1:MatrixAt (g t) (i t))):=by
 have hP:=z.primePowerVal (g:=g) hk hp he
 exact ⟨λw=>NF.rep_matrixSMul (hk.get w) (hi.get w) (hi.get w)
  (hP.get w) (NF.rep_matrixOne (hk.get w) (hi.get w))⟩
lemma readPermitVal (hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hp:Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
   (hn:Val D z.n (a:=λ _=>ℕ) (λt=>(g t).1.1.2))
   (hb:Val D z.bar (a:=λ _=>ℝ) (λt=>(g t).1.2))
   (hm:Val D z.maps (a:=λt=>∀ q:Nat.Primes,Atlas (FieldAt (g t)) q (g t).1.1.2 (g t).1.2)
       (λt=>(g t).2))
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hs:Val D s (a:=λ _=>Stamp) S)
   (hu:Val D a (a:=λ _=>Gauge) U) (hv:Val D b (a:=λ _=>Gauge) V)
   (hA:Val D A (a:=λt=>MsgAt (g t) (i t)) M) :
   Pin21.Rel D (z.readsPermit z.permits s p a b A)
     (λt=>visaPlain (stateBase (g t)) (i t) (S t) (PrimeAt (g t)) (U t) (V t) (M t)):=by
 have hF:Val D z.permits (a:=λt=>FlightRep.Book (FieldAt (g t)) (i t))
     (λt=>visaPlain (stateBase (g t)) (i t)):=by
   apply dataD
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · apply pushV
             · exact emptyV
             · exact hk
           · exact hn
         · exact hb
       · exact hm
     · exact hi
   all_goals rfl
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · apply pushV
             · apply pushV
               · apply pushV
                 · exact emptyV
                 · exact hk
               · exact hi
             · exact hF
           · exact hs
         · exact hp
       · exact hu
     · exact hv
   · exact hA
 all_goals rfl
lemma writesPermitVal (hg:Model D (z.landSpace p).e g)
  (hi:Val D z.L (a:=λ _=>Type) i)
  (hf:Held D (IsHFinite z.L) (λt=>Finite (i t)))
  (hs:Val D s (a:=λ _=>Stamp) S)
  (hu:Val D a (a:=λ _=>Gauge) U) (hv:Val D b (a:=λ _=>Gauge) V)
  (hA:Val D A (a:=λt=>MsgAt (g t) (i t)) M) :
  Pin21.Rel D (∃ r,z.Note s r A/\z.berth s a<=r.pull (z.berth s b))
   (λt=>letI := @Fintype.ofFinite _ (hf.get t);
    let G:=Rod.InkChart (g t)
    ∃ r:G.Rod (i t) (i t),G.Note (S t) r (M t)/\G.berth (S t) (U t) ≤
     r.pull (G.berth (S t) (V t))):=by
 have hR:=z.penAxisVal hg hi
 apply someV (q:=λt=>letI := @Fintype.ofFinite _ (hf.get t.1)
      let G:=Rod.InkChart (g t.1)
      G.Note (S t.1) t.2 (M t.1)/\G.berth (S t.1) (U t.1) ≤
       Atlas.Rod.pull t.2 (G.berth (S t.1) (V t.1))) hR
 intro r
 let E:=Pin21.extend D r hR
 have g₀:Model E (z.landSpace p).e (λt=>g t.1):=⟨λw=>hg.get w.1⟩
 have i₀:Val E z.L (a:=λ _=>Type) (λt=>i t.1):=⟨λw=>hi.get w.1⟩
 have r₀:Val E r (a:=λt=>(Rod.InkChart (g t.1)).Rod (i t.1) (i t.1))
   (λt=>t.2):=⟨λw=>w.2⟩
 have s₀:Val E s (a:=λ _=>Stamp) (λt=>S t.1):=⟨λw=>hs.get w.1⟩
 have f₀:Held E (IsHFinite z.L) (λt=>Finite (i t.1)):=⟨λt=>hf.get t.1⟩
 have hN:=z.noteVal g₀ i₀ f₀ s₀ r₀ (prev (x:=r) (h:=hR) hA)
 have hL:=z.berthVal g₀ i₀ s₀ (prev (x:=r) (h:=hR) hu)
 have hT:=z.berthVal g₀ i₀ s₀ (prev (x:=r) (h:=hR) hv)
 exact andV hN (Rod.inkLE g₀ i₀ hL (Rod.inkValPull g₀ i₀ i₀ r₀ hT))
end
set_option maxHeartbeats 540000 in
private lemma permitTransfer (s:Slot) (p) (a b:Mode) (A:z.localMat p)
  {Γ:Type*} {E:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
  {S:Γ->Stamp} {U V:Γ->Gauge}
  {M:∀ t,MsgAt (g t) (i t)}
  (hg:Model E (z.landSpace p).e g)
  (hk:Val E z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hp:Val E p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (hn:Val E z.n (a:=λ _=>ℕ) (λt=>(g t).1.1.2))
  (hb:Val E z.bar (a:=λ _=>ℝ) (λt=>(g t).1.2))
  (hm:Val E z.maps (a:=λt=>∀ q:Nat.Primes,Atlas (FieldAt (g t)) q (g t).1.1.2 (g t).1.2)
   (λt=>(g t).2))
  (hi:Val E z.L (a:=λ _=>Type) i)
  (hf:Held E (IsHFinite z.L) (λt=>Finite (i t)))
  (hs:Val E s (a:=λ _=>Stamp) S)
  (hu:Val E a (a:=λ _=>Gauge) U) (hv:Val E b (a:=λ _=>Gauge) V)
  (hA:Val E A (a:=λt=>MsgAt (g t) (i t)) M) :
  z.readsPermit z.permits s p a b A↔z.Visa s a b A:=by
 refine Iff.trans (b:=z.Tax a b A /\ ∃ r,z.Note s r A/\z.berth s a<=r.pull (z.berth s b)) ?_
  (and_congr_right λ _=>exists_congr λr=>and_congr_right λ _=>Rod.pull_iff r)
 have hread:=z.readPermitVal (g:=g) hk hp hn hb hm hi hs hu hv hA
 have hwrite:=z.writesPermitVal hg hi hf hs hu hv hA
 have he:=mapV₂ (u:=λx y:ℤ=>x-y) (mapV (u:=Gauge.shift) hu) (mapV (u:=Gauge.shift) hv)
 have hpow:=z.powMatVal (g:=g) hk hp hi he
 have hM:=z.verticalVal (g:=g) hk hp hi hpow
 have hprod:=z.msgMulVal (g:=g) hk hp hi hf hM hA
 have htax:=z.okLocalVal (g:=g) hk hp hi hprod
 refine Claim.use (C:=E) ⟨_,iffV hread (andV htax hwrite)⟩ ?_
 intro t
 dsimp only [visaPlain]
 rw [dif_pos (hf.get t)] <;> rfl
set_option maxHeartbeats 540000 in
lemma permits_spec (s:Slot) (p) (a b:Mode) (A:z.localMat p) :
  z.readsPermit z.permits s p a b A↔z.Visa s a b A:=by
 let C0:=z.landAxis p z.L
 let C1:=adLand C0 s
 let C2:=adLand C1 a
 let C3:=adLand C2 b
 let D:=Pin21.extend C3 A (z.msgAxisVal (D:=C3) (p:=p)
  (g:=λt=>t.1.1.1.1) (i:=λt=>t.1.1.1.2)
  ⟨λw=>w.1.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.2⟩)
 have l:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt l⟩
 have hg:Model E (z.landSpace p).e (λt=>t.1.1.1.1.1.1) :=
  ⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
 have hk:Val E z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1.1.1) :=
  ⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hp:Val E p (a:=λ _=>Nat.Primes) (λt=>PrimeAt t.1.1.1.1.1.1) :=
  ⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hn:Val E z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.1.2) :=
  ⟨λw=>w.1.1.1.1.1.1.1.2⟩
 have hb:Val E z.bar (a:=λ _=>ℝ) (λt=>t.1.1.1.1.1.1.1.2) :=
  ⟨λw=>w.1.1.1.1.1.1.2⟩
 have hm:Val E z.maps (a:=λt=>∀ q:Nat.Primes,Atlas (FieldAt t.1.1.1.1.1.1) q
   t.1.1.1.1.1.1.1.1.2 t.1.1.1.1.1.1.1.2) (λt=>t.1.1.1.1.1.1.2) :=
  ⟨λw=>w.1.1.1.1.1.2⟩
 have hi:Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>l.get w⟩
 have hf:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.1.1.2):=⟨λt=>t.2⟩
 have hs:Val E s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hu:Val E a (a:=λ _=>Gauge) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.2⟩
 have hv:Val E b (a:=λ _=>Gauge) (λt=>t.1.1.2):=⟨λw=>w.1.2⟩
 have hA:Val E A (a:=λt=>MsgAt t.1.1.1.1.1.1 t.1.1.1.1.1.2)
   (λt=>t.1.2):=⟨λw=>w.2⟩
 exact z.permitTransfer s p a b A hg hk hp hn hb hm hi hf hs hu hv hA
variable {s t:Slot} {A B:z.localMat p} {r q:z.Pen p}
variable {a b d:Mode} {z}
lemma Visa.sends (h:z.Visa s a b A) (n:z.Note s r A) :
  r.Sends (z.berth s a) (z.berth s b):=by
 obtain ⟨q,m,k⟩:=h.2
 intro c x hx
 have e:=(n.agree m (z.berth s a)).to (z.ghost_le s b) hx
 rw [Rod.sub_hit] at e
 simpa only [sub_add_cancel] using e.add (k hx)
lemma Visa.le (h:z.Visa (p:=p) s a b 1):z.berth (p:=p) s a<=z.berth s b :=
 Rod.sends_one.mp (h.sends (z.note_one s))
lemma zero_sends (K L:z.soil p):(0:z.Pen p).Sends K L:=by
 intro _ _ _;rw [Rod.zero_hit];simp
lemma Visa.add (h:z.Visa s a b A) (k:z.Visa s a b B):z.Visa s a b (A+B) :=
 let ⟨u,_,n,r⟩:=h
 let ⟨v,_,m,t⟩:=k
 ⟨u.add v,_,n.add m,r.add t⟩
lemma Visa.mul (h:z.Visa s b d A) (k:z.Visa s a b B):z.Visa s a d (A*B) :=
 let ⟨u,_,n,r⟩:=h
 let ⟨v,_,m,t⟩:=k
 ⟨u.mul v,_,n.mul m,r.mul t⟩
lemma Visa.neg (h:z.Visa s a b A):z.Visa s a b (-A):=by
 obtain ⟨u,r,n,k⟩:=h
 refine ⟨u.neg,0-r, ?_,(zero_sends ..).sub k⟩
 have nh : -A=0-A:=by
  obtain ⟨j,_,_,_,X,_,_,g,l,m,u,_,_,_⟩:=FlightRep.getL z p A A A
  have t:=NF.rep_Gal g
  have n:=NF.rep_fin g m
  have R:=NF.rep_mat g l l
  have o:=rep_iconst n (rep_arr t R) (rep_iconst t R (NF.rep_matrixZero g l l))
  have d:Rep j (NF.locSub z.k (z.k.fin p) z.k.Gal z.L 0 A) (λt=>0 - X t) :=
   rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (NSA.Pin27.model₂ g n) t) l) o) u)
  exact ((FlightRep.negL g l m u).eq_iff d).mpr (.of_forall λt=>(zero_sub _).symm)
 rw [nh]
 exact (z.note_zero s).sub n
lemma Visa.mono (h:z.Visa s a b A) (l:t <= s):z.Visa t a b A:=by
 obtain ⟨u,r,n,k⟩:=h
 refine ⟨u,r,n.mono l,?_⟩
 rw [← z.berth_pad l,← z.berth_pad l]
 exact (k.to le_sup_left).sup ((z.ghost_sends r t).to le_sup_right)
variable (z)
lemma visa_zero (s p a b):z.Visa (p:=p) s a b 0 :=
 ⟨z.tax_zero ..,0,z.note_zero s,zero_sends ..⟩
lemma visa_one (l:b.shift<=a.shift) (le:z.berth (p:=p) s a<=z.berth s b) :
  z.Visa (p:=p) s a b 1 :=
 ⟨z.tax_ok (z.integralMsg_one p) l,1,z.note_one s,Rod.sends_one.mpr le⟩
lemma visa_ok (int:z.OkLocal A) (co:b.IsSep\/z.Coherent A)
  (e:a.shape<=b.shape) (l:b.shift<=a.shift) (s) :
  z.Visa s a b A:=by
 have n:=z.note_poem s A
 refine ⟨z.tax_ok int l,_,n, ?_⟩
 rw [← Rod.pull_iff]
 exact (z.berth_shape e l s).trans (n.stable b int co).pull
lemma visa_twist (s p a e):z.Visa s a (a.twist e) (z.vertical p (z.powMat p e)):=by
 refine ⟨z.tax_twist ..,_,z.note_nib .., ?_⟩
 rw [berth_twist,nib_p]
 exact Rod.into ..
lemma visa_shape (e:a.shape<=b.shape) (l:b.shift<=a.shift) (s p) :
  z.Visa (p:=p) s a b 1 :=
 z.visa_one l (z.berth_shape e l s)
lemma visa_sep (s p) :
  z.Visa (p:=p) s (Mode.sep.twist (z.sepBill s p)) .canon 1 :=
 z.visa_one (by simp;(refine (askMass (adLand (adLand (adLand (adLand start s) z.n) z.k) p) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,cap1⟩,cap2⟩,p⟩);positivity) (z.berth_sep s)
lemma visa_ratio (s p) :
  z.Visa (p:=p) s (Mode.ratio.twist (z.ratioBill s)) .sep 1 :=
 z.visa_one (by simp;(refine (askMass (adLand (adLand start s) z.n) _).use ?_;rintro ⟨⟨_,s⟩,cap1⟩);positivity) (z.berth_ratio s)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank
namespace Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open Classical
variable {s:AlphabetH}
def messages (s:AlphabetH):NSA.Obj.{1}:=(obj (ad start s) (λρ=>Alphabet.Message ρ.2))
abbrev Message (s:AlphabetH):Type 1:=messages s
def Store.owner (x:Store s):Owner s:=(by refine (im (ad (ad start s) x) _).pick ?_;exact (λρ=>ρ.2.owner))
@[simp] theorem clk_owner (x:Store s) (d):(clk d x).owner=x.owner.tick d:=by
 (refine (ask (ad (ad (ad start s) d) x) _).use ?_;rintro ⟨⟨⟨_,s⟩,d⟩,x⟩);rfl
namespace Owner
variable (j:Owner s)
def time:(fixed ℝ):=(by refine (im (ad (ad start s) j) _).pick ?_;exact (λρ=>ρ.2.time))
def level:(fixed ℕ):=(by refine (im (ad (ad start s) j) _).pick ?_;exact (λρ=>ρ.2.level))
def nonce:(fixed ℕ):=(by refine (im (ad (ad start s) j) _).pick ?_;exact (λρ=>ρ.2.nonce))
def socket:Socket s:=(by refine (im (ad (ad start s) j) _).pick ?_;exact (λρ=>Alphabet.Owner.socket ρ.2))
@[simp] theorem socket_owner (x):(j.socket x).owner=j:=by (refine (ask (ad (ad (ad start s) j) x) _).use ?_;rintro ⟨⟨⟨_,s⟩,j⟩,x⟩);rfl
def readout:Message s:=(by refine (im (ad (ad start s) j) _).pick ?_;exact (λρ => @Function.invFun (Alphabet.Message ρ.1.2) (Alphabet.Fund ρ.1.2) (((λhpb0=>(by (exact @instNonemptyOfInhabited (Alphabet.Message hpb0.fst.snd) Alphabet.instInhabitedMessage))):∀ (ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Owner ρ.2),Nonempty (Alphabet.Message ρ.1.2)) ρ) (DFunLike.coe (Alphabet.messageCode ρ.1.2)) ρ.2.handle))
@[simp] theorem time_tick (d):(j.tick d).time=d+j.time:=by (refine (ask (ad (ad (ad start s) j) d) _).use ?_;rintro ⟨⟨⟨_,s⟩,j⟩,d⟩);rfl
@[simp] theorem level_tick (d):(j.tick d).level=j.level:=by (refine (ask (ad (ad (ad start s) j) d) _).use ?_;rintro ⟨⟨⟨_,s⟩,j⟩,d⟩);rfl
@[simp] theorem readout_tick (d):(j.tick d).readout=j.readout:=by (refine (ask (ad (ad (ad start s) j) d) _).use ?_;rintro ⟨⟨⟨_,s⟩,j⟩,d⟩);rfl
end Owner
def Board.nextLevel (D:Board s):(fixed ℕ) :=
 (by refine (im (ad (ad start s) D) _).pick ?_;exact (λρ=>Finset.sup ρ.2 Alphabet.Owner.level+1))
lemma Board.level_lt {D:Board s} {j:Owner s} (m:j∈D) :
  j.level<D.nextLevel:=by
 (revert m;refine (ask (ad (ad (ad start s) D) j) _).use ?_;rintro ⟨⟨⟨_,s⟩,D⟩,j⟩ m);exact Nat.lt_succ_of_le (Finset.le_sup (f:=Alphabet.Owner.level) m)
namespace Message
variable (m:Message s) (n:(fixed ℕ))
def parents:Board s:=(by refine (im (ad (ad start s) m) _).pick ?_;exact (λρ=>ρ.2.parents))
def job (f:Socket s):Guard s:=(by refine (im (ad (ad (ad start s) m) f) _).pick ?_;exact (λρ=>Alphabet.Message.job ρ.1.2 ρ.2))
def birth:Owner s :=
 let l:=m.parents.nextLevel
 (by refine (im (ad (ad (ad start s) m) n) _).pick ?_;exact (λρ=>{ time:=0,level:=Finset.sup ρ.1.2.parents Alphabet.Owner.level+1,nonce:=ρ.2,handle:=DFunLike.coe (Alphabet.messageCode ρ.1.1.2) ρ.1.2 }))
@[simp] theorem time_birth:(m.birth n).time=0:=by (refine (ask (ad (ad (ad start s) m) n) _).use ?_;rintro ⟨⟨⟨_,s⟩,m⟩,n⟩);rfl
@[simp] theorem level_birth:(m.birth n).level=m.parents.nextLevel:=by (refine (ask (ad (ad (ad start s) m) n) _).use ?_;rintro ⟨⟨⟨_,s⟩,m⟩,n⟩);rfl
@[simp] theorem nonce_birth:(m.birth n).nonce=n:=by (refine (ask (ad (ad (ad start s) m) n) _).use ?_;rintro ⟨⟨⟨_,s⟩,m⟩,n⟩);rfl
@[simp] theorem readout_birth:(m.birth n).readout=m:=by
 (refine (ask (ad (ad (ad start s) m) n) _).use ?_;rintro ⟨⟨⟨_,s⟩,m⟩,n⟩);exact Function.leftInverse_invFun s.messageCode.injective _
end Message
namespace Owner
variable (j:Owner s)
def parents:Board s :=
 j.readout.parents.tick j.time
def job:Guard s :=
 (j.readout.job (j.tick (-j.time)).socket).tick j.time
lemma parents_tick (d):(j.tick d).parents=j.parents.tick d:=by
 simp [parents,Board.tick_tick]
lemma job_tick (d):(j.tick d).job=j.job.tick d:=by
 simp [job,Guard.tick_tick,tick_tick]
@[simp] theorem parents_birth (m:Message s) (n):(m.birth n).parents=m.parents:=by
 simp [parents]
@[simp] theorem job_birth (m:Message s) (n) :
 (m.birth n).job=m.job (m.birth n).socket:=by simp [job]
end Owner
end Engine
end EllipticRank
end NumberTheory
end OAI
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance rinst893de9c6:rankInstanceType (@topSmall) := @topSmall
namespace Cable
variable {r:Reel}
def send (a:Cable r) {w} (f:r.K.Arr a.w w):Cable r :=
 ⟨_,_,f.comp a.plug⟩
lemma legal_send:Legal (@send r):=by unfold send;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a_1=>plot_fun λJ_2 r_3 x_2 a_2=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (legal_J J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_2) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_2) (Plot.app (legal_J J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (plot_proof λi=>r.K.arity)) (plot_fun λJ_3 r_4 x_3 a=>legal_auto r.tape.wire J_3))) (Plot.app (legal_w J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) a_2) (Plot.app (legal_plug J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))))) (plot_proof λi=>(x (ieval r_2 (ieval r_3 i))).small)
lemma send_edge (a:Cable r) {w} (f:r.K.Arr a.w w) (Z) :
  (send a f).edge Z=(a.edge Z).image f:=by
 dsimp only [send,edge]
 apply Zone.ext;intro x
 simp [Zone.mem_image,HX.act_comp]
abbrev Two:=fixed Bool
abbrev west:Two:=std false
abbrev east:Two:=std true
lemma west_ne_east:west≠east:=λh=>Bool.false_ne_true (std_inj.mp h)
lemma cases_two (i:Two):i=west\/i=east:=by (refine (ask (ad start i) _).use ?_;rintro ⟨_,i⟩);cases i <;> simp
def both (c:Two->Cable r):Cable r :=
 (pi c).send
  ((Knobs.eval (λi=>(c i).w) west).pair (Knobs.eval _ east))
lemma legal_both:Legal (@both r):=by unfold both;exact λI=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (Plot.app (legal_send J) (Plot.app (Plot.app (Plot.app (legal_pi J) (legal_auto Two J)) (plot_proof λi=>Scale.instSmallFixedOfFinite Bool)) a)) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J) (Plot.app (legal_w J) (Plot.app a (legal_auto west J)))) (Plot.app (legal_w J) (Plot.app a (legal_auto east J))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J) (Plot.app (legal_w J) (Plot.app a (legal_auto west J)))) (Plot.app (legal_w J) (Plot.app a (legal_auto east J)))) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (legal_auto Two J)) (plot_proof λi=>r.K.arity)) (plot_fun λJ_1 r_2 x_1 a_1=>Plot.app (legal_w J_1) (Plot.app (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))) a_1)))) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J) (legal_auto Two J)) (plot_proof λi=>r.K.arity)) (plot_fun λJ_1 r_2 x_1 a_1=>Plot.app (legal_w J_1) (Plot.app (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))) a_1))) (legal_auto west J))) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J) (legal_auto Two J)) (plot_proof λi=>r.K.arity)) (plot_fun λJ_1 r_2 x_1 a_1=>Plot.app (legal_w J_1) (Plot.app (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))) a_1))) (legal_auto east J)))
lemma both_edge {c:Two->Cable r} (hc:Legal c) (Z) :
    (both c).edge Z=((c west).edge Z).prod ((c east).edge Z):=by
  apply (send_edge (pi c)
    ((Knobs.eval (λi=>(c i).w) west).pair (Knobs.eval _ east)) Z).trans
  simp only [pi_edge _ hc]
  change (Zone.pi (λi=>(c i).edge Z)).image
    ((Knobs.eval _ west).pair (Knobs.eval _ east))=_
  apply Zone.ext;intro y
  have p:Legal (λi=>(c i).w):=legal_fun λ _ _ a=>legal_w.map (hc.map a)
  have q:Legal (λi=>(c i).edge Z) :=
    legal_fun λT _ a=>(legal_edge.map (hc.map a)).app (legal_auto Z T)
  simp (disch:=assumption) [Zone.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩;simp [hx]
  · rintro ⟨h,k⟩
    refine ⟨r.C.act (Knobs.single _ west) y.fst+r.C.act (Knobs.single _ east) y.snd,
      λi => ?_,?_⟩
    · rcases cases_two i with rfl|rfl
      <;> simp (disch:=first | exact west_ne_east | exact west_ne_east.symm | assumption) [h,k]
    · simp (disch:=first | exact west_ne_east | exact west_ne_east.symm | assumption)
open Classical
def laid (a b:Cable r) (i:Two):Cable r:=if i=west then a else b
lemma legal_laid:Legal (@laid r):=by unfold laid;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a_1=>plot_fun λJ_2 r_3 x_2 a_2=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto Two J_2)) a_2) (legal_auto west J_2)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))
lemma laid_w (a b:Cable r):laid a b west=a:=by simp [laid]
lemma laid_e (a b:Cable r):laid a b east=b:=by simp [laid,Ne.symm west_ne_east]
def prod (a b:Cable r):Cable r :=
 (both (laid a b)).force (Knobs.prod a.w b.w) (by
  change Knobs.prod (laid a b west).w (laid a b east).w=_
  rw [laid_w,laid_e])
lemma legal_prod:Legal (@prod r):=by unfold prod;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a_1=>Plot.app (Plot.app (Plot.app (legal_force J_1) (Plot.app (legal_both J_1) (Plot.app (Plot.app (legal_laid J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_1) (Plot.app (legal_w J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (legal_w J_1) a_1))) (plot_proof λi=>(λ{r:Reel} (a b:Cable r)=>id (Eq.mpr (id (congrArg (λ _a=>Knobs.prod _a.w (laid a b east).w=Knobs.prod a.w b.w) (laid_w a b))) (Eq.mpr (id (congrArg (λ _a=>Knobs.prod a.w _a.w=Knobs.prod a.w b.w) (laid_e a b))) (Eq.refl (Knobs.prod a.w b.w))))) (x (ieval r_2 i)) (x_1 i))
lemma prod_edge (a b:Cable r) (Z) :
  (prod a b).edge Z=(a.edge Z).prod (b.edge Z):=by
 refine eq_of_heq ((edge_congr _ (both <| laid a b) (force_eq ..) Z).trans ?_)
 refine (heq_of_eq (both_edge (c:=laid a b) (by exact λI=>Plot.app (Plot.app (legal_laid I) (legal_auto a I)) (legal_auto b I)) Z)).trans ?_
 suffices ∀ a' b':Cable r,a'=a->b'=b →
   HEq ((a'.edge Z).prod (b'.edge Z)) ((a.edge Z).prod (b.edge Z)) from
  this _ _ (laid_w a b) (laid_e a b)
 rintro _ _ rfl rfl;rfl
end Cable
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} (t:Tape S)
class Low:Prop where
 digit:t.digit=S.low
 digAct:t.digAct=S.lowAct
variable [t.Register] (q:Nat.Primes) (d:ℝ) {X Y:t.Cut} {f:D.R}
lemma len_sample_sat_small (h:t.Small X) :
  len (S.sample q d (t.sat X))=max d 0*len X:=by
 rcases le_total 0 d with hd|hd
 · rw [t.len_sample_sat q hd,t.generic_sat' h,max_eq_left hd]
 · rw [S.zero_len_V hd,max_eq_right hd,zero_mul]
lemma gap_lowAct_sample (hf:f.Good D.n) (h:t.Small X) (k:t.Small Y) :
  gap ((S.lowAct q d f).map (S.sample q d (t.sat X))) (S.sample q d (t.sat Y)) ≤
   max d 0*gap ((t.act f).map X) Y:=by
 rw [gap_eq_sup,gap_eq_sup,mul_sub,← t.len_sample_sat_small q d (t.small_grade hf h k).2,
  <- t.len_sample_sat_small q d k]
 exact sub_le_sub_right (len_mono (sup_le (t.lowAct_sample_sat q d hf le_sup_left)
  (t.sample_sat_mono q d le_sup_right))) _
lemma sample_lip:LipschitzOnWith ⟨max d 0,le_max_right ..⟩
    (λX=>S.sample q d (t.sat X)) {X | t.Small X}:=by
  refine .of_dist_le_mul λ _ h _ k => ?_
  rw [dist_eq_d1,dist_eq_d1]
  simpa only [S.lowAct_one,t.act_one,Stage.Obj.Hom.one_map,d1,mul_add] using!
    (add_le_add (t.gap_lowAct_sample q d Op.good_one h k) (t.gap_lowAct_sample q d Op.good_one k h))
variable [t.Low]
lemma tendsto_sample (h:t.Adm X) :
    Tendsto (λY=>S.sample q d (t.sat Y)) (𝓝[{Y | t.Small Y}] X) (𝓝 (t.read q d X)):=by
  have:=mem_closure_iff_nhdsWithin_neBot.mp h
  have hc:Cauchy (𝓝[{Y | t.Small Y}] X) :=
    cauchy_iff_exists_le_nhds.mpr ⟨X,nhdsWithin_le_nhds⟩
  rw [read,Low.digit]
  exact (hc.map_of_le (t.sample_lip q d).uniformContinuousOn inf_le_right).le_nhds_lim
lemma read_eq_sample (h:t.Small X):t.read q d X=S.sample q d (t.sat X):=by
 rw [read,Low.digit]
 have:=mem_closure_iff_nhdsWithin_neBot.mp h.adm
 exact ((t.sample_lip q d).continuousOn _ h).tendsto.limUnder_eq
lemma read_seq (h:t.Adm X) :
  ∃ x:ℕ->t.Cut,(∀ n,t.Small (x n))/\Tendsto x atTop (𝓝 X) ∧
   ∀ p a,Tendsto (λn=>S.sample p a (t.sat (x n))) atTop (𝓝 (t.read p a X)):=by
 obtain ⟨x,hx,l⟩:=mem_closure_iff_seq_limit.mp h
 exact ⟨x,hx,l,λ _ _=>(t.tendsto_sample _ _ h).comp
  (tendsto_nhdsWithin_iff.mpr ⟨l,.of_forall hx⟩)⟩
lemma neutral_read' (h:t.Adm X):(S.V d).Neutral (t.read q d X):=by
 obtain ⟨x,_,_,l⟩:=t.read_seq h
 exact (S.neutral d).isClosed_neutral.mem_of_tendsto (l q d)
  (.of_forall λ _=>(t.neutral_sat _).sample q d)
lemma len_read_any (h:t.Adm X):len (t.read q d X)=max d 0*len X:=by
 obtain ⟨x,hx,e,l⟩:=t.read_seq h
 exact tendsto_nhds_unique_of_eventuallyEq (l q d).len (e.len.const_mul _)
  (.of_forall λn=>t.len_sample_sat_small q d (hx n))
lemma gap_lowAct_read (hf:f.Good D.n) (h:t.Adm X) (k:t.Adm Y) :
  gap ((S.lowAct q d f).map (t.read q d X)) (t.read q d Y) ≤
   max d 0*gap ((t.act f).map X) Y:=by
 obtain ⟨x,hx,e,l⟩:=t.read_seq h
 obtain ⟨y,hy,g,m⟩:=t.read_seq k
 exact le_of_tendsto_of_tendsto'
  ((((S.lowAct q d f).continuous_map.tendsto _).comp (l q d)).gap (m q d))
  (((((t.act f).continuous_map.tendsto _).comp e).gap g).const_mul _)
  (λn=>t.gap_lowAct_sample q d hf (hx n) (hy n))
lemma lowAct_read (hf:f.Good D.n) (h:t.Adm X) (k:t.Adm Y)
  (l:(t.act f).map X<=Y) :
  (S.lowAct q d f).map (t.read q d X)<=t.read q d Y:=by
 have e:=t.gap_lowAct_read q d hf h k
 rw [gap_eq_zero.mpr l,mul_zero] at e
 exact gap_eq_zero.mp (e.antisymm (gap_nonneg ..))
lemma read_mono' (h:t.Adm X) (k:t.Adm Y) (l:X<=Y) :
  t.read q d X<=t.read q d Y:=by
 simpa [S.lowAct_one] using t.lowAct_read q d Op.good_one h k (by simpa [t.act_one])
lemma low_read {a} (ha:a<=d) (h:t.Adm X) :
  (S.low q a d).map (t.read q d X)=t.read q a X:=by
 obtain ⟨x,_,_,l⟩:=t.read_seq h
 exact tendsto_nhds_unique_of_eventuallyEq (((S.low q a d).continuous_map.tendsto _).comp
  (l q d)) (l q a) (.of_forall λ _=>S.low_sample q d ha _)
lemma low_sat_le_read (h:t.Small X) (w) :
  (S.low q d w).map (t.sat X w)<=t.read q d X:=by
 rw [t.read_eq_sample q d h]
 exact S.low_le_sample ..
open scoped Proof
lemma read_cheap' (h:t.Cheap X):t.read q d X=t.sat X d:=by
 rcases le_total 0 d with hd|hd
 · rw [t.read_eq_sample q d h.small]
   refine (eq_of_len_eq (S.le_sample q d _) ?_).symm
   rw [t.len_sat_cheap h hd,t.len_sample_sat_small q d h.small,max_eq_left hd]
 · exact (S.bot_V hd _).trans (S.bot_V hd _).symm
lemma read_sup_cheap' (h:t.Cheap X) (k:t.Cheap Y) :
  t.read q d (X⊔Y)=t.read q d X⊔t.read q d Y:=by
 rw [t.read_cheap' q d (t.cheap_sup' h k),t.read_cheap' q d h,t.read_cheap' q d k,
  t.sat_sup_cheap h k]
 rfl
end OAI.NumberTheory.RFS.Tape
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance rinst7df694ad:rankInstanceType (@topSmall) := @topSmall
section
variable {I:NSA.Obj.{0}} {G:Scale} [G.Small I]
open IPred
def restrictPredicate (q p:IPred I):IPred I :=
 (by refine (im (ad (ad (ad start I) q) p) _).pick ?_;exact (λρ i=>ρ.1.2 i/\ρ.2 i))
lemma telescope_to (q:IPred I) (μ:IPred I->G.R)
   (h:∀ p i,i∉p->μ (plus i p)<=μ p)
   (hm:Legal μ) :
   μ q<=μ emptyP:=by
 have:=G.small_hFinite I
 have left:restrictPredicate q fullP=q:=by (refine (ask (ad (ad start I) q) _).use ?_;rintro ⟨⟨_,I⟩,q⟩);simp
 have right:restrictPredicate q emptyP=emptyP:=by (refine (ask (ad (ad start I) q) _).use ?_;rintro ⟨⟨_,I⟩,q⟩);simp
 conv_lhs=>rw [← left]
 rw [← right]
 refine ipred_telescope (hμ:=by exact λI_1=>plot_fun λJ r x a=>Plot.app (hm J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>ρ.2->Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q) J) ‹Plot x›))) (λp=>μ (restrictPredicate q p)) ?_
 intro p i hi
 have:restrictPredicate q (plus i p)=restrictPredicate q p ∨
    restrictPredicate q (plus i p)=plus i (restrictPredicate q p):=by
   (refine (ask (ad (ad (ad (ad start I) q) i) p) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,q⟩,i⟩,p⟩)
   by_cases s:q i
   · right;ext;grind
   · left;ext;grind
 rcases this with e|e
 · exact le_of_eq (congrArg μ e)
 · rw [e]
   exact h _ _ (by (revert hi;refine (ask (ad (ad (ad (ad start I) p) i) q) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,p⟩,i⟩,q⟩ hi);change ¬p i at hi;simp [hi])
open Zone
set_option synthInstance.maxSize 2048 in
lemma image_subtotal_le {K:Sig G} {C:HX G K} {A:K.Wire} (U:C.Zone A)
  (q:IPred I) :
  (pi (λ _:I=>U)).image (Knobs.subtotal A q)<=U:=by
 have:=G.small_hFinite I
 let P:=pi (λ _:I=>U)
 let Z (p:IPred I):=U⊔P.image (Knobs.subtotal A p)
 have step (p:IPred I) (i:I) (hi:i∉p):Z (IPred.plus i p)<=Z p:=by
  apply sup_le le_sup_left
  rw [image_le_iff]
  intro x hx
  rw [Knobs.Coherent.subtotal_plus A hi,act_add_map,Pin.act_eval]
  exact mem_sup.mpr ⟨_,eval_mem hx i,_,act_mem_image _ hx,rfl⟩
 have bot:Z IPred.emptyP<=U:=by
  apply sup_le le_rfl
  rw [image_le_iff]
  intro x _;rw [Knobs.Coherent.subtotal_empty,act_zero_map];exact U.zero_mem
 have eq:U=Z q:=by
  apply eq_of_le_of_dim_ge le_sup_left
  exact (telescope_to (hm:=by exact λI_1=>plot_fun λJ r x a=>Plot.app (Plot.app (legal_dim J) (legal_auto A J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto (Knobs.prod A A) J)) (legal_auto A J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J) (legal_auto A J)) (legal_auto A J)) (legal_auto U J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto (Knobs.pi λx=>A) J)) (legal_auto A J)) (legal_auto P J)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_subtotal J) (legal_auto I J)) (plot_proof λi=>K.arity)) (legal_auto A J)) ‹Plot x›)))) (legal_auto (Knobs.add A) J))) q (λp=>(Z p).dim)
    (λp i hi=>dim_mono (step p i hi))).trans (dim_mono bot)
 exact le_trans (b:=Z q) le_sup_right eq.ge
end
namespace Cable
variable {r:Reel} {a b c:Cable r} {I:NSA.Obj.{0}}
def Takes (a b:Cable r) (f:r.K.Arr a.w b.w):Prop :=
 ∀ Z:r.C.Zone r.tape.wire,Z=r.tape.num\/Z=r.tape.den →
  ∀ x:r.C.Pin ⊤ a.w,((a.edge Z).contains x)->((b.edge Z).contains (r.C.act f x))
def taking (a b:Cable r):AddSubgroup (r.K.Arr a.w b.w):={
  carrier:={ f | Takes a b f }
  zero_mem':=by intro Z h x hx;simp
  , add_mem' {f g} hf hg Z h x hx:=by
    rw [HX.act_add_map]
    exact Zone.add_mem _ (hf Z h x hx) (hg Z h x hx)
  neg_mem' {f} hf Z h x hx:=by
    simpa using (hf Z h x hx)
}
abbrev Link (a b:Cable r):Type:=taking a b
def baseMap (f:Link a b):r.K.Arr a.w b.w:=f.1
lemma baseTakes (f:Link a b):Takes a b (baseMap f):=f.2
lemma byBase {f g:Link a b} (e:baseMap f=baseMap g) :
 f=g:=Subtype.ext e
lemma legal_base:Legal (@baseMap r):=by unfold baseMap;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>plot_fun λJ_2 r_3 x_2 a=>plot_val ‹Plot x_2›
def clasp (a b:Cable r) (f:r.K.Arr a.w b.w) (h:Takes a b f):Link a b:=⟨f,h⟩
def id (a:Cable r):Link a a :=
 clasp _ _ (Knobs.id _) (by intro Z h x hx;simpa)
def comp (g:Link b c) (f:Link a b):Link a c :=
 clasp _ _ ((baseMap g).comp (baseMap f)) (by
  intro Z h x hx;rw [HX.act_comp];exact baseTakes g Z h _ (baseTakes f Z h x hx))
lemma prod_w (a b:Cable r):(prod a b).w=Knobs.prod a.w b.w:=rfl
lemma pi_w (c:I->Cable r):(pi c).w=Knobs.pi (λi=>(c i).w):=rfl
def pair (f:Link c a) (g:Link c b):Link c (prod a b) :=
 clasp _ _ ((baseMap f).pair (baseMap g)) (by
  intro Z h x hx
  rw [prod_edge]
  dsimp only [prod_w]
  simpa using And.intro (baseTakes f Z h x hx) (baseTakes g Z h x hx))
def fst (a b:Cable r):Link (prod a b) a :=
 clasp _ _ (Knobs.fst a.w b.w) (by intro Z h x hx;rw [prod_edge] at hx;exact (Zone.mem_prod.mp hx).1)
def snd (a b:Cable r):Link (prod a b) b :=
 clasp _ _ (Knobs.snd a.w b.w) (by intro Z h x hx;rw [prod_edge] at hx;exact (Zone.mem_prod.mp hx).2)
def inl (a b:Cable r):Link a (prod a b) :=
 clasp _ _ (Knobs.inl a.w b.w) (by intro Z h x hx;rw [prod_edge];dsimp only [prod_w];simpa)
def inr (a b:Cable r):Link b (prod a b) :=
 clasp _ _ (Knobs.inr a.w b.w) (by intro Z h x hx;rw [prod_edge];dsimp only [prod_w];simpa)
open Classical in
def touch (a b:Cable r) (f:r.K.Arr a.w b.w):Link a b :=
 if h:Takes a b f then clasp a b f h else 0
lemma touch_map {f} (h:Takes a b f):baseMap (touch a b f)=f:=by
 rw [touch,dite_eq_left h];rfl
variable {A:I->Cable r}
def tuple (f:∀ i,Link a (A i)):Link a (pi A) :=
 touch _ _ (Knobs.tuple (λi=>baseMap (f i)))
def eval (A:I->Cable r) (i:I):Link (pi A) (A i) :=
 touch _ _ (Knobs.eval (λi=>(A i).w) i)
def single (A:I->Cable r) (i:I):Link (A i) (pi A) :=
 touch _ _ (Knobs.single (λi=>(A i).w) i)
def diag (I:NSA.Obj.{0}) (a:Cable r):Link a (pi (λ _:I=>a)) :=
 touch _ _ (Knobs.diag I _)
def subtotal (a:Cable r) (p:IPred I):Link (pi (λ _:I=>a)) a :=
 touch _ _ (Knobs.subtotal a.w p)
variable [r.L.Small I]
lemma tuple_map {f:∀ i,Link a (A i)} (hA:Legal A) (hf:Legal f) :
  baseMap (tuple f)=Knobs.tuple (λi=>baseMap (f i)):=by
 refine touch_map ?_
 intro Z h x hx
 rw [pi_edge _ hA]
 dsimp only [pi_w]
 rw [Zone.mem_pi (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›)) (hU:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (legal_edge J) (Plot.app (hA J) ‹Plot x›)) (legal_auto Z J))]
 intro i
 rw [Pin.eval_act_tuple (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›)) (hf:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (legal_base J) (legal_auto a J)) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›))]
 exact baseTakes (f i) Z h x hx
lemma eval_map (hA:Legal A) (i:I) :
  baseMap (eval A i)=Knobs.eval (λi=>(A i).w) i:=by
 refine touch_map ?_
 intro Z h x hx
 rw [pi_edge _ hA] at hx
 exact Zone.eval_mem hx i
lemma single_map (hA:Legal A) (i:I) :
   baseMap (single A i)=Knobs.single (λi=>(A i).w) i:=by
 refine touch_map ?_
 intro Z h x hx
 rw [pi_edge _ hA]
 dsimp only [pi_w]
 rw [Zone.mem_pi (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›)) (hU:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (legal_edge J) (Plot.app (hA J) ‹Plot x›)) (legal_auto Z J))]
 intro j
 by_cases e:j=i
 · subst j
   rw [Pin.eval_act_single_self (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›))]
   exact hx
 · rw [Pin.eval_act_single_of_ne (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (legal_w J) (Plot.app (hA J) ‹Plot x›)) e]
   simp
lemma diag_map:baseMap (diag I a)=Knobs.diag I a.w:=by
 refine touch_map ?_
 intro Z h x hx
 rw [pi_edge _ (by exact λI_1=>plot_fun λJ r_1 x a_1=>legal_auto a J)]
 dsimp only [pi_w]
 rw [Zone.mem_pi (hW:=by exact λI_1=>plot_fun λJ r_1 x a_1=>legal_auto a.w J) (hU:=by exact λI_1=>plot_fun λJ r_1 x a_1=>legal_auto (edge a Z) J)]
 intro i
 rwa [← Pin.act_eval, <- HX.act_comp,Knobs.Coherent.eval_diag,HX.act_id]
lemma subtotal_map (p:IPred I) :
  baseMap (subtotal a p)=Knobs.subtotal a.w p:=by
 refine touch_map ?_
 intro Z h x hx
 rw [pi_edge _ (by exact λI_1=>plot_fun λJ r_1 x a_1=>legal_auto a J)] at hx
 exact image_subtotal_le _ p (Zone.act_mem_image _ hx)
end Cable
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
variable {D:Script} {S:Square D}
namespace Square
variable (S)
def lowObs (q:Nat.Primes) (d:ℝ):S.Observe where
 obj:=(S.V d).obj
 e:=S.low q d
 pre:=S.low_prefix q d
 mod:=by
  intro f hf _ v w hw
  rw [Hom.gc]
  change _<=((S.low q d w).comp (S.send f v w)).ker
  rw [S.low_send q d hf hw]
  intro x hx
  rw [Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp hx,map_zero]
lemma lowObs_separates {p q} (hp:p≠q) (d e) :
   (S.lowObs p d).Separates (S.lowObs q e):=by
 obtain ⟨g,hg,hs,l,r⟩:=S.low_separate hp d e
 refine Observe.separates_scalar _ _ hg hs (λ _ _ hw => ?_) (λ _ _ hw => ?_)
 · change (S.low ..).comp _=_
   rw [S.low_send p d hg hw,l]
   rfl
 · change (S.low ..).comp _=_
   rw [S.low_send q e hg hw,r,Hom.zero_comp]
   rfl
end Square
namespace Tape
variable (t:Tape S) [t.Register] [t.Low]
open Square.Observe
lemma rebate (s:Finset Nat.Primes) {f:D.R} (hf:f.Good D.n) {X Y}
  (hX:t.Small X) (hY:t.Small Y) (d:Nat.Primes->ℝ) :
  let I:=(t.act f).map X⊔Y
  (∑ q∈s,gap (t.read q (d q) I)
    ((S.lowAct q (d q) f).map (t.read q (d q) X)⊔t.read q (d q) Y))
   <= t.ht X+t.ht Y+f.cost D.n:=by
 intro I
 let P q:=S.lowObs q (d q)
 let U q:=(S.lowAct q (d q) f).map (t.read q (d q) X)⊔t.read q (d q) Y
 have eqI q:t.read q (d q) I=(P q).image (t.sat I) :=
  t.read_eq_sample q (d q) (t.small_grade hf hX hY).2
 simp only [eqI]
 refine le_of_tendsto ((tendsto_tests P (t.sat_module I) s (λ _ _ _ _ h =>
  S.lowObs_separates h _ _) U).comp
  (tendsto_atTop_add_const_right (f:=λx=>x) _ (f.cost D.n) tendsto_id)) ?_
 filter_upwards [eventually_ge_atTop 0] with w hw
 refine le_trans ?_ (t.grade_parts hf hX hY hw).2.2
 dsimp only [Function.comp_apply]
 refine gap_anti_right _ ?_
 erw [le_tests]
 intro q _
 change (S.low q (d q) _).map _<=U q
 rw [Hom.map_sup, <- Hom.comp_map,S.low_send q (d q) hf le_rfl,Hom.comp_map]
 exact sup_le_sup (Hom.map_mono _ (t.low_sat_le_read q (d q) hX _))
  (t.low_sat_le_read q (d q) hY _)
end Tape
end RFS
namespace RFS
namespace Square
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} (S:Square D)
variable {p:Nat.Primes} (v:VPlace D.K p) {d:ℝ}
lemma len_spot_sample_le (hd:0<=d) {T} (hm:S.Module T) {r}
  (hi:∀ a b:ℝ,a<=b->len (T b)<=len (T a)+(b-a)*r) :
  len ((S.spot v d).map (S.sample p d T))<=v.weight*d*r:=by
 obtain ⟨f,hne,hsc,hf,hc,hv⟩:=Op.small_scalar (S:=D.S) (G:=Gate) v.rep D.n hd
 rw [VPlace.mk_rep] at hc
 rw [Square.sample,Hom.map_iSup]
 refine Tape.rank_iSup_le ((S.spot v d).map_mono.comp (hm.mono_low p d)) (λw => ?_)
 let u:=w - v.weight*d
 have hu:u+f.cost D.n<=w:=by dsimp [u];linarith
 have k:((S.spot v d).comp (S.low p d w)).comp (S.send f u w)=0:=by
  rw [Hom.assoc,S.low_send p d hf hu,← Hom.assoc]
  change (_*_:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V d).obj) ((S.V d).obj))).comp _=_
  rw [S.spot_zero v hf hv,Hom.zero_comp]
 have le:(S.send f u w).map (T u) ≤
   T w⊓((S.spot v d).comp (S.low p d w)).ker:=by
  refine le_inf (hm hf hsc hu) ?_
  intro x hx
  obtain ⟨y,_,rfl⟩:=Hom.mem_map.mp hx
  exact Hom.mem_ker.mpr (DFunLike.congr_fun k y)
 have l:=len_mono le
 rw [Hom.len_map_of_injective (S.send_scalar_inj hf hsc hne hu)] at l
 have e:=hi u w (by linarith [hf.cost_nonneg])
 rw [show w-u=v.weight*d by dsimp [u];ring] at e
 rw [Function.comp_apply,← Hom.comp_map,Hom.len_map,gap_eq]
 exact (sub_le_sub_left l _).trans (by linarith)
lemma len_spot_sample (hd:0<=d) {T} (hm:S.Module T) {r}
  (hi:∀ a b:ℝ,a<=b->len (T b)<=len (T a)+(b-a)*r)
  (he:len (S.sample p d T)=d*r) :
  len ((S.spot v d).map (S.sample p d T))=v.weight*d*r:=by
 refine (Finset.sum_eq_sum_iff_of_le (λz (_:z∈Finset.univ) =>
  S.len_spot_sample_le z hd hm hi)).mp ?_ v (Finset.mem_univ v)
 rw [← (S.ortho_spot p d).len_eq_sum (S.sum_spot p d)
   (λz=>hm.stable_sample p d (D.spotGood z d) (D.spotScalar z d)),
  he, <- Finset.sum_mul, <- Finset.sum_mul,
  VPlace.sum_weight,one_mul]
lemma len_spot_range (hd:0<=d):len (S.spot v d).range=v.weight*d:=by
 have h:S.sample p d ⊤ = ⊤ := top_unique (S.le_sample p d ⊤)
 rw [← Hom.map_top, <- h,S.len_spot_sample v hd S.module_top (r:=1),mul_one]
 · intro a b hab
   change (S.V b).obj.vol<=(S.V a).obj.vol+_
   rw [S.V_vol,S.V_vol]
   cases max_choice b 0 <;> linarith [le_max_left a 0,le_max_right a 0]
 · rw [h,mul_one]
   exact S.V_vol_eq hd
end Square
namespace Tape
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D} (t:Tape S) [t.Register]
variable {p:Nat.Primes} (v:VPlace D.K p) {d:ℝ}
lemma len_spot_sample (hd:0<=d) {X} (h:t.Small X) :
  len ((S.spot v d).map (S.sample p d (t.sat X)))=v.weight*d*len X :=
 S.len_spot_sample v hd (t.sat_module X) (λ _ _ k=>t.len_sat_increment k _)
  (by rw [t.len_sample_sat_small p d h,max_eq_left hd])
variable [t.Low] {X:t.Cut}
lemma len_spot_read (hd:0<=d) (h:t.Adm X) :
  len ((S.spot v d).map (t.read p d X))=v.weight*d*len X:=by
 obtain ⟨x,hx,e,l⟩:=t.read_seq h
 exact tendsto_nhds_unique_of_eventuallyEq
  ((((S.spot v d).continuous_map.tendsto _).comp (l p d)).len) (e.len.const_mul _)
  (.of_forall λn=>t.len_spot_sample v hd (hx n))
open scoped Proof
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
lemma cs_of_quad {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {a b c:K} (h:∀ t,2*t*a<=(t*t)*b+c) :
  a^2<=b*c:=by
 have q:discrim b (-(2*a)) c<=0:=discrim_le_zero (λt=>by linarith only [h t])
 unfold discrim at q;linarith
namespace Ray
variable (X Y Z W:E.Ray)
lemma pair_comm:X.pair Y=Y.pair X:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (X.val w) (Y.val w)=Flag.pair (Y.val w) (X.val w) from (by exact Stat.same (@stat_pair G κ C E X Y) (@stat_pair G κ C E Y X) (id q0)));intro;exact Flag.pair_comm ..
@[simp] theorem pair_zero:X.pair 0=0:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (X.val w) 0=0 from (by exact Stat.same (@stat_pair G κ C E X 0) (@stat_zero G κ C E) (id q0)));intro;exact Flag.pair_zero ..
@[simp] theorem zero_pair:(0:E.Ray).pair X=0:=by rw [pair_comm,pair_zero]
lemma pair_super:X.pair Z+Y.pair Z<=(X+Y).pair Z:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (X.val w) (Z.val w)+Flag.pair (Y.val w) (Z.val w)<=Flag.pair (X.val w+Y.val w) (Z.val w) from (by have q1:=Stat.add (@stat_pair G κ C E X Z) (@stat_pair G κ C E Y Z);exact Stat.le q1 (@stat_pair G κ C E (X+Y) Z) (id q0)));intro;exact Flag.pair_superadd ..
lemma sum_pair:(X+Y).pair Y=X.pair Y+Y.energy:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (X.val w+Y.val w) (Y.val w)=Flag.pair (X.val w) (Y.val w)+Flag.pair (Y.val w) (Y.val w) from (by have q1:=Stat.add (@stat_pair G κ C E X Y) (@stat_energy G κ C E Y);exact Stat.same (@stat_pair G κ C E (X+Y) Y) q1 (id q0)));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(x+y)*y=x*y+y*y from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q3:=Stage.Val.add (Stage.Eval.pair q1 q2) (Stage.Eval.pair q2 q2);have q4:=Stage.eq (Stage.Eval.pair (Stage.Eval.add q1 q2) q2) q3;exact Stage.finish _ q4 q0));intros;ring
lemma d2_formula:X.d2 Y=X.energy+Y.energy - 2*X.pair Y:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.d (X.val w) (Y.val w)^2=Flag.pair (X.val w) (X.val w)+Flag.pair (Y.val w) (Y.val w) - 2*Flag.pair (X.val w) (Y.val w) from (by exact Stat.same (@stat_d2 G κ C E X Y) (@Stat.sub G κ C E _ _ _ _ (@Stat.add G κ C E _ _ _ _ (@stat_energy G κ C E X) (@stat_energy G κ C E Y)) (@Stat.mul G κ C E _ _ (@stat_pair G κ C E X Y) _)) (id q0)));intro;exact Flag.d_sq_pair ..
lemma energy_add:(X+Y).energy=X.energy+Y.energy+2*X.pair Y:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (X.val w+Y.val w) (X.val w+Y.val w)=Flag.pair (X.val w) (X.val w)+Flag.pair (Y.val w) (Y.val w)+2*Flag.pair (X.val w) (Y.val w) from (by exact Stat.same (@stat_energy G κ C E (X+Y)) (@Stat.add G κ C E _ _ _ _ (@Stat.add G κ C E _ _ _ _ (@stat_energy G κ C E X) (@stat_energy G κ C E Y)) (@Stat.mul G κ C E _ _ (@stat_pair G κ C E X Y) _)) (id q0)));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(x+y)*(x+y)=x*x+y*y+2*(x*y) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q3:=Stage.Eval.pair (Stage.Eval.add q1 q2) (Stage.Eval.add q1 q2);have q4:=Stage.Val.add (Stage.Eval.pair q1 q1) (Stage.Eval.pair q2 q2);have q6:=Stage.Val.mul_l (Stage.Eval.pair q1 q2) (@Stage.scalar_default G 2);have q7 := @id (∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @Eq (NSA.Obj.El (fixed ℝ)) ((x+y)*(x+y)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (x*x+y*y) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (x*y)))) q0;exact Stage.finish _ (Stage.eq q3 (Stage.Val.add q4 q6)) q7));intros;ring
lemma d2_comm:X.d2 Y=Y.d2 X:=by rw [d2_formula,d2_formula,pair_comm];ring
@[simp] theorem energy_zero:(0:E.Ray).energy=0:=pair_zero _
@[simp] theorem d2_zero:X.d2 0=X.energy:=by simp [d2_formula]
@[simp] theorem d2_self:X.d2 X=0:=by rw [d2_formula,energy];ring
lemma d2_nonneg:0<=X.d2 Y:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),0<=Flag.d (X.val w) (Y.val w)^2 from (by exact Stat.le (@stat_zero G κ C E) (@stat_d2 G κ C E X Y) (id q0)));intro;exact sq_nonneg _
lemma energy_nonneg:0<=X.energy:=X.d2_zero ▸ (X.d2_nonneg 0)
lemma quad_cs :
   (X.pair Z+Y.pair W - X.pair W - Y.pair Z)^2<=X.d2 Y*Z.d2 W:=by
 apply cs_of_quad
 intro t
 (suffices qqq0:∀ (w:NSA.Obj.El E.Ω),2*t*(Flag.pair (X.val w) (Z.val w)+Flag.pair (Y.val w) (W.val w) - Flag.pair (X.val w) (W.val w) - Flag.pair (Y.val w) (Z.val w))<=t*t*Flag.d (X.val w) (Y.val w)^2+Flag.d (Z.val w) (W.val w)^2 from (by have qq1:=Stat.sub (@Stat.sub G κ C E _ _ _ _ (@Stat.add G κ C E _ _ _ _ (@stat_pair G κ C E X Z) (@stat_pair G κ C E Y W)) (@stat_pair G κ C E X W)) (@stat_pair G κ C E Y Z);exact Stat.le (Stat.mul qq1 (2*t)) (@Stat.add G κ C E _ _ _ _ (@Stat.mul G κ C E _ _ (@stat_d2 G κ C E X Y) _) (@stat_d2 G κ C E Z W)) (id qqq0)))
 intro w
 have h:=(X w).pair_diff_cs (Y w) (Z w) (W w)
 have k:=(Y w).pair_diff_cs (X w) (Z w) (W w)
 rw [Flag.d_comm (Y w)] at k
 rcases le_total 0 t with hp|hp
 · nlinarith only [mul_le_mul_of_nonneg_left h hp,
    sq_nonneg (t*(X w).d (Y w) - (Z w).d (W w))]
 · nlinarith only [mul_le_mul_of_nonneg_left k (neg_nonneg.mpr hp),
    sq_nonneg (t*(X w).d (Y w)+(Z w).d (W w))]
lemma pair_diff:(X.pair Z - Y.pair Z)^2<=X.d2 Y*Z.energy:=by
 simpa using X.quad_cs Y Z 0
lemma pair_diff':(X.pair Y - X.pair Z)^2<=X.energy*Y.d2 Z:=by
 rw [X.pair_comm,X.pair_comm,mul_comm];exact Y.pair_diff Z X
lemma cs:X.pair Y^2<=X.energy*Y.energy:=by simpa using X.pair_diff 0 Y
lemma plus_comm:X+Y=Y+X:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),X.val w+Y.val w=Y.val w+X.val w from (by exact @pilot_eq G κ C E (X+Y) (Y+X) (id q0)));intro;exact Flag.plus_comm ..
@[simp] theorem plus_zero:X+0=X:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),X.val w+0=X.val w from (by exact @pilot_eq G κ C E (X+0) X (id q0)));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->x+0=x from (by let q1:=X.val w;have q2 := @Stage.Eval.x G κ C (E.V w) q1 q1 (stageOf q1 q1);have q3 := @Stage.Eval.zero G κ C (E.V w) q1 q1 (stageOf q1 q1);have q4:=Stage.Two.goal (Stage.Eval.eq_iff (Stage.Eval.add q2 q3) q2);exact Stage.finish _ q4 q0));simp
@[simp] theorem zero_plus:0+X=X:=by rw [plus_comm,plus_zero]
lemma triangle:X.d2 Z<=2*(X.d2 Y+Y.d2 Z):=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.d (X.val w) (Z.val w)^2<=2*(Flag.d (X.val w) (Y.val w)^2+Flag.d (Y.val w) (Z.val w)^2) from (by exact Stat.le (@stat_d2 G κ C E X Z) (@Stat.mul G κ C E _ _ (@Stat.add G κ C E _ _ _ _ (@stat_d2 G κ C E X Y) (@stat_d2 G κ C E Y Z)) _) (id q0)));intro w
 refine le_trans (pow_le_pow_left₀ ((X w).d_nonneg (Z w)) ((X w).d_triangle (Y w) (Z w)) _) ?_
 linarith only [sq_nonneg ((X w).d (Y w) - (Y w).d (Z w))]
lemma add_d2:(X+Z).d2 (Y+W)<=2*(X.d2 Y+Z.d2 W):=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.d (X.val w+Z.val w) (Y.val w+W.val w)^2<=2*(Flag.d (X.val w) (Y.val w)^2+Flag.d (Z.val w) (W.val w)^2) from (by exact Stat.le (@stat_d2 G κ C E (X+Z) (Y+W)) (@Stat.mul G κ C E _ _ (@Stat.add G κ C E _ _ _ _ (@stat_d2 G κ C E X Y) (@stat_d2 G κ C E Z W)) _) (id q0)));intro w
 refine le_trans (pow_le_pow_left₀ (Flag.d_nonneg ..) ((X w).d_add (Y w) (Z w) (W w)) _) ?_
 linarith only [sq_nonneg ((X w).d (Y w) - (Z w).d (W w))]
lemma ep_add:(X+Y).energy<=2*(X.energy+Y.energy):=by
 simpa using X.add_d2 0 Y 0
lemma tr_diff:(X.tr - Y.tr)^2<=X.d2 Y:=by
 rw [← mul_one (X.d2 Y)]
 apply cs_of_quad
 intro t;(suffices q0:∀ (w:NSA.Obj.El E.Ω),2*t*(Flag.tr (X.val w) - Flag.tr (Y.val w))<=t*t*Flag.d (X.val w) (Y.val w)^2+dim (E.V w) from (by exact Stat.le (@Stat.mul G κ C E _ _ (@Stat.sub G κ C E _ _ _ _ (@stat_tr G κ C E X) (@stat_tr G κ C E Y)) _) (@Stat.add G κ C E _ _ _ _ (@Stat.mul G κ C E _ _ (@stat_d2 G κ C E X Y) _) (@stat_one G κ C E)) (id q0)));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->2*Scale.R.val t*(x - y)<=Scale.R.val t*Scale.R.val t*(x - y)^2+1 from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q3:=Stage.Val.sub (Stage.Eval.tr q1) (Stage.Eval.tr q2);have q5:=Stage.Scalar.mul (@Stage.scalar_default G 2) (@Stage.scalar_default G t);have q6:=Stage.le (Stage.Val.mul_l q3 q5) (@Stage.Val.add G κ C _ _ _ _ _ _ _ _ (@Stage.Val.mul_l G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.d G κ C _ _ _ _ _ _ _ _ q1 q2) (@Stage.Scalar.mul G t t _ _ (@Stage.scalar_default G t) (@Stage.scalar_default G t))) (@Stage.dim G κ C _ _ _ _));have q7 := @id (∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val t)) (x - y)) (Scale.R.val t*Scale.R.val t*(x - y)^2+1)) q0;exact Stage.finish _ q6 q7))
 intro x y _ _
 linarith only [sq_nonneg (t.val*(x-y)-1)]
@[simp] theorem tr_add:(X+Y).tr=X.tr+Y.tr:=by (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.tr (X.val w+Y.val w)=Flag.tr (X.val w)+Flag.tr (Y.val w) from (by have q1:=Stat.add (@stat_tr G κ C E X) (@stat_tr G κ C E Y);exact Stat.same (@stat_tr G κ C E (X+Y)) q1 (id q0)));intro;exact Flag.tr_add ..
@[simp] theorem tr_zero:(0:E.Ray).tr=0:=by
 have:=tr_add (0:E.Ray) 0;simpa using this
lemma sharp :
  (X+Y).d2 Z ≤
   X.energy+Y.energy+Z.energy+2*X.pair Y - 2*X.pair Z - 2*Y.pair Z:=by
 rw [d2_formula,energy_add]
 (linarith only [pair_super X Y Z])
lemma sharp_self :
  (X+Y).d2 Z ≤
   Z.d2 X+Y.energy+2*(X.pair Y - Z.pair Y):=by
 rw [Z.d2_formula,Z.pair_comm X,Z.pair_comm Y]
 linarith only [X.sharp Y Z]
def Near (p:G.R) (X Y:E.Ray):=(Much p (X.d2 Y) 1)
def Mild (p:G.R) (X:E.Ray):=(Grow p X.energy 1)
end Ray
namespace Ray
variable {X Y Z W:E.Ray} {p q:G.R}
lemma tinySq {x y:G.R} (t:Much p y 1) (b:x^2<=y):Much p x 1:=by
 have a:=(Grow.of_nonneg_le (sq_nonneg x) b).trans_much t
 intro g
 apply a
 simpa only [one_mul, <- sq,one_pow] using (Grow.mul g g)
lemma pairedTiny {x y z:G.R} (t:Much p y 1) (m:Grow p z 1)
  (b:x^2<=y*z):Much p x 1 :=
 tinySq (t.mul_bounded m) b
lemma Near.refl (X:E.Ray):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X X):=by rw [Near,d2_self];exact Much.zero_one _
lemma Near.symm (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p Y X):=by rw [Near,d2_comm];exact h
lemma Near.trans (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (k:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p Y Z)):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Z):=by
 refine (Grow.of_nonneg_le (X.d2_nonneg _) (X.triangle Y Z)).trans_much ?_
 rw [mul_comm];exact (Much.add h k).mul_bounded (.twoBound _)
instance:Trans (Near (E:=E) p) (Near p) (Near p):=⟨Near.trans⟩
lemma Near.mono (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (g:(Grow p q 1)):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near q X Y):=by exact Much.shrink h g
lemma Near.add (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (k:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p Z W)):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X+Z) (Y+W)):=by
 refine (Grow.of_nonneg_le (d2_nonneg ..) (X.add_d2 Y Z W)).trans_much ?_
 rw [mul_comm];exact (Much.add h k).mul_bounded (.twoBound _)
lemma near_zero:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X 0)↔(Much p X.energy 1):=by rw [Near,d2_zero]
lemma Mild.zero:(0:E.Ray).Mild p:=by rw [Mild,energy_zero];exact Grow.zero _
lemma Mild.add (h:X.Mild p) (k:Y.Mild p):(X+Y).Mild p:=by
 exact (Grow.of_nonneg_le (energy_nonneg _) (X.ep_add Y)).trans
  ((Grow.twoBound _).mulOne (Grow.add h k))
lemma Mild.pair (h:X.Mild p) (k:Y.Mild p):(Grow p (X.pair Y) 1):=by
 have c:=(Grow.of_nonneg_le (sq_nonneg _) (X.cs Y)).trans (Grow.mulOne h k)
 refine (Grow.of_abs_le (y := |X.pair Y|) (by simp)).trans ?_
 exact c.sqrtBound (abs_nonneg _) (by rw [sq_abs,max_eq_left (sq_nonneg _)])
lemma Mild.near (h:X.Mild p) (k:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)):Y.Mild p:=by
 have d:=Y.triangle X 0
 rw [Y.d2_zero,X.d2_zero] at d
 exact (Grow.of_nonneg_le (energy_nonneg _) d).trans
  ((Grow.twoBound _).mulOne (Grow.add (Much.grow k.symm) h))
lemma Near.pair_l (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (k:Z.Mild p):(AlmostEq p (X.pair Z) (Y.pair Z)):=by
 exact pairedTiny h k (X.pair_diff Y Z)
lemma Near.pair_r (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (k:Z.Mild p):(AlmostEq p (Z.pair X) (Z.pair Y)):=by
 apply tinySq (Much.mul_bounded h k)
 rw [mul_comm]
 exact Z.pair_diff' X Y
lemma Near.pair (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (k:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p Z W)) (a:X.Mild p) (b:Z.Mild p) :
  (AlmostEq p (X.pair Z) (Y.pair W)) :=
 (h.pair_l b).trans (k.pair_r (a.near h))
lemma Near.energy (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (a:X.Mild p):(AlmostEq p X.energy Y.energy) :=
 h.pair h a a
lemma Near.tr (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)):(AlmostEq p X.tr Y.tr):=by exact tinySq h (X.tr_diff Y)
end Ray
end Lab
end XTR
end RankCircuits
end NumberTheory
end OAI
end
