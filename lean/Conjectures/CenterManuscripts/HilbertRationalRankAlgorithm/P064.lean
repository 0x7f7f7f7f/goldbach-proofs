import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P027
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P062
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P063
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits EC NSA Growth
structure ActData (E:Geo) (u:Param) extends Spectator where
  K:Amb
  [nf:NumberField K]
  [gal:IsGalois ℚ K]
  arena:Arena E u K
instance rinsta5ebdb60:rankInstanceType (@ActData.nf) := @ActData.nf
instance rinst5f0902ba:rankInstanceType (@ActData.gal) := @ActData.gal
abbrev ActData.script {E:Geo} {u:Param} (a:ActData E u):Script where
  K:=a.K
  S:=a.S
  n:=a.n
def upDySpec (x:ℝ) :
    { k:ℕ // (∃ l:ℕ,k=2^l)∧x≤k∧k≤2*max 1 x }:=by
  apply Classical.choice
  obtain ⟨l,h₁,h₂⟩:=exists_nat_pow_near (le_max_left 1 x) (show (1:ℝ)<2 by norm_num)
  refine ⟨2^(l+1),⟨_,rfl⟩, ?_, ?_⟩
  · push_cast
    exact (le_max_right ..).trans h₂.le
  · push_cast
    rw [pow_succ']
    gcongr
def upDy (x:ℝ):ℕ:=upDySpec x
def dyLen (n:(fixed ℕ)) (x:ℝ):(fixed ℕ):=(by refine (im (ad start n) _).pick ?_;exact (fun ρ=>upDy (Nat.cast ρ.2*x)))
structure Sized (n k:(fixed ℕ)) (x:ℝ):Prop where
  precision:(Much 2 1 ((n:(fixed ℝ))))
  pos:0<x
  dyadic:PowTwo k
  lower:(n:(fixed ℝ))*std x≤k
  upper:(k:(fixed ℝ))≤2*((n:(fixed ℝ))*std x)
section
variable {n k:(fixed ℕ)} {x:ℝ}
lemma Sized.large (h:Sized n k x):(Much 2 1 ((k:(fixed ℝ)))):=by
  have hp:(0:(fixed ℝ))<std x:=std_strictMono h.pos
  exact (large_product h.precision hp).trans_grow (Grow.of_nonneg_le (mul_nonneg (trop_hnatCast n) hp.le) h.lower)
lemma Sized.bdd (h:Sized n k x):(Grow 2 ((k:(fixed ℝ))) ((n:(fixed ℝ)))):=by
  exact small_double (trop_hnatCast k) h.upper
set_option maxRecDepth 5000 in
lemma Sized.le_sq (h:Sized n k x):k≤n^2:=by
  exact (hnatCast_le (α:=ℝ)).mp ((h.bdd.belowSq h.precision).trans_eq (hnatCast_pow n 2).symm)
lemma Sized.small (h:Sized n k x):SmallPort (HFin k) n:=by
  constructor <;> rw [hcard_hFin]
  · exact h.dyadic
  · exact ⟨_,h.le_sq⟩
lemma dyLen_powTwo (n:(fixed ℕ)) (x:ℝ):PowTwo (dyLen n x):=by
  (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩)
  simpa only [ask,im,upDy,Nat.cast_ofNat] using (upDySpec ((n:ℝ)*x)).2.1
lemma dyLen_spec (hn:(Much 2 1 ((n:(fixed ℝ))))) (hx:0<x):Sized n (dyLen n x) x:=by
  have h:1≤(n:(fixed ℝ))*std x:=by
    have hp:(0:fixed ℝ)<std x:=std_strictMono hx
    exact (large_product hn hp).le_one (mul_pos (large_nat hn) hp)
  refine ⟨hn,hx,dyLen_powTwo ..,?_,?_⟩
  · (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);exact (upDySpec _).2.2.1
  · (revert h;refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩ h)
    simpa [upDy,max_eq_right h] using (upDySpec (n*x)).2.2.2
end
namespace Param
variable {n:(fixed ℕ)}
def k (u:Param) (n:(fixed ℕ)) (s:ℝ):=dyLen n (s*u.L^2)
def jScale (u:Param) (s:ℝ):u.Index→ℝ
  | none=>s*u.L^5
  | some _=>s*u.P^C/(u.D:ℝ)^2
def j (u:Param) (n:(fixed ℕ)) (s:ℝ) (i:u.Index):=dyLen n (u.jScale s i)
variable (u:Param) {s:ℝ}
lemma k_sized (hn:(Much 2 1 ((n:(fixed ℝ))))) (hs:0<s):Sized n (u.k n s) (s*u.L^2) :=
  dyLen_spec hn (mul_pos hs (pow_pos u.L_pos _))
set_option maxRecDepth 9000 in
lemma j_sized (hn:(Much 2 1 ((n:(fixed ℝ))))) (hs:0<s) (i:u.Index) :
    Sized n (u.j n s i) (u.jScale s i):=by
  apply dyLen_spec hn
  have hL:=u.L_pos
  have hP:=u.P_pos
  have hD:=u.D_pos
  cases i <;> unfold jScale <;> positivity
instance:Nonempty (HFin (u.k n s)):=(dyLen_powTwo ..).hfin_ne
instance (i:u.Index):Nonempty (HFin (u.j n s i)):=(dyLen_powTwo ..).hfin_ne
end Param
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
universe u
variable {Γ:Type u}
lemma asMenuRelay {C:Context Γ} {x:Oracle.Menu} {a:Γ→Oracle.Reader→Prop} (h:Val C x a) :
    Val C (Oracle.asMenu x) a:=⟨fun g=>Oracle.repr_menu (h.get g)⟩
abbrev askRe (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelB1)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply asMenuRelay | apply stepReader | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply stepTruth | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [imB1,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try (solve | exact here1 | exact here2 | exact prev here | exact prev (prev here) | exact prev (prev (prev here)) | exact prev (prev (prev (prev here))))
     all_goals try rfl):=d
end OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Run
open ShelfModel Oracle
def lost (f:Read):Event :=
  (by refine (imB1 (adB1 (adB1 start f) dial) _).pick ?_;exact (fun ρ x=>¬(1<x ρ.1.2∧x ρ.1.2<ρ.2.M)))
def won (a f:Read):Event :=
  (by refine (imB1 (adB1 (adB1 (adB1 start a) dial) f) _).pick ?_;exact (fun ρ x=>x ρ.1.1.2≤(1+ρ.1.2.e)*x ρ.2))
namespace Trail
variable {r} {t:Trail r} {a f:Read}
set_option maxHeartbeats 720000 in
lemma loses (h:t.Knows (lost f)):¬Box (t.observer.eval f):=by
  obtain ⟨x,e,b⟩:=consistent (P:=atCost f (t.residual f)) (Q:=lost f) (t:=t) (t.exactCost f) h
  unfold lost dial at b
  unfold Box ceiling
  rw [show precision - t.observer.eval f=t.residual f from sub_sub_cancel ..]
  (revert e b;refine (askRe (adB1 (adB1 (adB1 (adB1 (adB1 start f) (residual t f)) x) precision) size) _).use ?_;try dsimp only [askRe,imB1];rintro ⟨⟨⟨⟨⟨_,f⟩,cap1⟩,x⟩,cap4⟩,cap5⟩ e b)
  rw [←e];exact b
set_option maxHeartbeats 720000 in
lemma wins (h:t.Knows (won a f)):Wins (t.observer.eval a) (t.observer.eval f):=by
  obtain ⟨x,e,g,b⟩:=consistent3 (P:=atCost a (t.residual a)) (Q:=atCost f (t.residual f)) (R:=won a f) (t:=t) (t.exactCost a) (t.exactCost f) h
  unfold won dial at b
  have eq (x):precision - t.observer.eval x=t.residual x:=sub_sub_cancel ..
  unfold Wins
  rw [eq,eq]
  (revert e g b;refine (askRe (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start a) (residual t a)) x) f) (residual t f)) precision) size) _).use ?_;try dsimp only [askRe,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨_,a⟩,cap1⟩,x⟩,f⟩,cap5⟩,cap7⟩,cap8⟩ e g b)
  rw [←e,←g];exact b
end Trail
def Won (A:Book) (m:Menu) (a:Read) :=
  a∈m ∧ ∀ f∈m,ded A (won a f)
def Escape (r:(fixed ℕ)) (s:Anchor) (v:Vector) (m:Menu) :=
  ∃ B:Book,incl origin B∧viable B (cost r)∧ded B (pin s v) ∧
    ∃ f∈m,ded B (lost f)
set_option maxHeartbeats 720000 in
lemma reply {s:Anchor} {q:Calls} {A:Book} {r}
    (h:response A r ((by refine (imB1 (adB1 (adB1 start s) q) _).pick ?_;exact (fun ρ=>(ρ.1.2,ρ.2))))) :
    ∃ v,ded A (pin s v) ∧
      ∀ m:Menu,inSet (asMenu m) q→(∃ f,f∈m) →
        (∃ a,Won A m a)∨Escape r s v m:=by
  (revert h;refine (askRe (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start desk) dial) origin) A) r) s) q) _).use ?_;try dsimp only [askRe,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,A⟩,r⟩,s⟩,q⟩ h);exact h
lemma witness {s v m} (e:Escape capacity s v m) :
    ∃ u:Observer True,(∀ f:Read,inSet (asReader f) s→u.eval f=precision - v f) ∧
      ∃ a∈m, ¬Box (u.eval a):=by
  obtain ⟨B,b,g,p,f,hf,l⟩:=e
  obtain ⟨t,lift⟩:=trail 0 B b (by simpa)
  refine ⟨_,?_,f,hf,Trail.loses (Trail.learns lift l)⟩
  intro a ha
  exact congrArg (precision - ·) (t.at_pin (Trail.learns lift p) a ha)
set_option maxHeartbeats 720000 in
lemma Trail.spec (t:Trail capacity):Spec t.observer where
  opt q hq h:=by
    obtain ⟨s,hs,guard⟩:=h
    obtain ⟨i,g⟩:=t.query hs hq
    obtain ⟨v,p,b⟩:=reply g
    have all (m:Menu) (hm:inSet (asMenu m) q):∃ a,Won (t.stage i) m a:=by
      apply (b m hm (guard t.observer (fun _ _=>rfl) m hm).1).resolve_right
      intro e
      obtain ⟨u,r,a,ha,no⟩:=witness e
      refine no ((guard u ?_ m hm).2 a ha)
      intro f hf
      rw [r f hf, ← t.at_pin ⟨i,p⟩ f hf];rfl
    obtain ⟨pick,w⟩:∃ pick:(Arr Menu Read),
        ∀ m:Menu,inSet (asMenu m) q→Won (t.stage i) m (pick m):=by
      (revert all;refine (askRe (adB1 (adB1 (adB1 (adB1 start q) desk) (t.stage i)) dial) _).use ?_;try dsimp only [askRe,imB1];rintro ⟨⟨⟨⟨_,q⟩,cap1⟩,cap2⟩,cap3⟩ all)
      choose! f hf using all;exact ⟨f,hf⟩
    exact ⟨pick,fun m hm=>⟨(w m hm).1,fun f hf =>
      Trail.wins ⟨i,(w m hm).2 f hf⟩⟩⟩
end Run
end OAI.NumberTheory.EllipticRank.Particle
namespace OAI.NumberTheory.RankCircuits.NSA.Oracle
open OAI.NumberTheory.EllipticRank.Particle
lemma ready:Ready :=
  let ⟨t⟩:=Run.first;⟨t.observer,t.spec⟩
end OAI.NumberTheory.RankCircuits.NSA.Oracle
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
variable {n:(fixed ℕ)}
lemma cast_nonneg (n:(fixed ℕ)):0≤(n:(fixed ℝ)):=trop_hnatCast n
lemma cast_pos (h:(Much 2 1 ((n:(fixed ℝ))))):0<(n:(fixed ℝ)):=by
  exact large_nat h
lemma st_div_of_small {x:(fixed ℝ)} (_hn:(Much 2 1 ((n:(fixed ℝ))))) (hx:(Much 2 x ((n:(fixed ℝ))))) :
    HasSt (x/n) 0:=by
  exact HasSt.zero.of_approx (AlmostEq.ofTiny hx.ratio)
lemma st_std_div (hn:(Much 2 1 ((n:(fixed ℝ))))) (x:ℝ):HasSt (std x/(n:(fixed ℝ))) 0 :=
  st_div_of_small hn (by (exact Much.lower hn (trop_std x).left))
variable [NumberField K]
lemma Good.hasSt (h:A.Good n):HasSt (A.logHouse/n) (A.cost n):=by
  exact has_sts h.bound.ratio
lemma Good.cost_nonneg (h:A.Good n):0≤A.cost n :=
  (HasSt.zero.le h.hasSt).mpr (.of_le (div_nonneg A.logHouse_nonneg (cast_nonneg n)))
lemma From.good {S':NSA.Obj.{0}} {G':Type} [Group G'] [HIdx S'] {C:Op S' K G'}
    (h:A.From C) (hs:A.FiniteSupport) (k:C.Good n):A.Good n:=by
  refine ⟨hs,h.integral k.integral, ?_⟩
  exact (Grow.of_nonneg_le A.logHouse_nonneg h.logHouse_le).trans k.bound
lemma Binary.good (h:A.Binary) (hs:A.FiniteSupport):A.Good n :=
  ⟨hs,h.integral,by rw [h.logHouse];(exact Grow.zero _)⟩
lemma Binary.cost (h:A.Binary) (n:(fixed ℕ)):A.cost n=0:=by
  rw [Op.cost,h.logHouse,zero_div]
  exact HasSt.zero.sts_eq
lemma Good.piece (h:A.Good n) (g:G):(A.piece g).Good n :=
  (piece_from A g).good (pure_piece A g).supp h
lemma Good.neg (h:A.Good n):(-A).Good n :=
  ⟨h.supp.neg,h.integral.neg,by rw [logHouse_neg];exact h.bound⟩
@[simp] theorem cost_neg (A:Op S K G) (n:(fixed ℕ)):(-A).cost n=A.cost n:=by simp [cost]
@[simp] theorem good_zero:(0:Op S K G).Good n :=
  (binary_zero).good pure_zero.supp
@[simp] theorem cost_zero (n:(fixed ℕ)):(0:Op S K G).cost n=0 :=
  (binary_zero).cost n
@[simp] theorem good_one:(1:Op S K G).Good n :=
  (binary_one).good pure_one.supp
@[simp] theorem cost_one (n:(fixed ℕ)):(1:Op S K G).cost n=0 :=
  (binary_one).cost n
@[simp] theorem good_mask (f:IPred S):(mask f:Op S K G).Good n :=
  (binary_mask f).good (pure_mask f).supp
@[simp] theorem cost_mask (n:(fixed ℕ)) (f:IPred S):(mask f:Op S K G).cost n=0 :=
  (binary_mask f).cost n
@[simp] theorem good_gate (g:G):(gate g:Op S K G).Good n :=
  (binary_gate g).good (finiteSupport_gate g)
@[simp] theorem cost_gate (n:(fixed ℕ)) (g:G):(gate g:Op S K G).cost n=0 :=
  (binary_gate g).cost n
variable [Fits S n]
lemma Bdd.good {x:(fixed ℝ)} {c:ℝ} (h:A.Bdd x) (hs:A.FiniteSupport)
    (hi:A.Integral) (hx:HasSt (x/n) c) (hc:0≤c) :
    A.Good n∧A.cost n≤c:=by
  have hn:=cast_pos (Fits.large S (n:=n))
  have hm:HasSt (max x 0/n) c:=by
    simpa [←max_div_div_right hn.le,hc] using hx.max HasSt.zero
  have le:=(h.mono (le_max_left x 0)).logHouse_le (le_max_right ..)
  have hg:A.Good n:=⟨hs,hi,(Grow.of_nonneg_le A.logHouse_nonneg le).trans (hm.bdd.fromRatio hn.ne')⟩
  exact ⟨hg,(hg.hasSt.le hm).mpr (.of_le (div_le_div_of_nonneg_right le hn.le))⟩
private lemma add_aux (h:A.Good n) (k:B.Good n) :
    (A+B).Good n∧(A+B).cost n ≤ max (A.cost n) (B.cost n):=by
  apply (A.bdd_logHouse.add B.bdd_logHouse).good (h.supp.add k.supp) (h.integral.add k.integral)
  · rw [add_div, ←max_div_div_right (cast_nonneg n)]
    have hn:=Fits.large S (n:=n)
    simpa using (h.hasSt.max k.hasSt).add (st_div_of_small hn hn)
  · exact h.cost_nonneg.trans (le_max_left ..)
private lemma mul_aux (h:A.Good n) (k:B.Good n) :
    (A*B).Good n∧(A*B).cost n≤A.cost n+B.cost n:=by
  obtain ⟨s,hs⟩:=h.supp.finset
  apply (A.bdd_logHouse.mul B.bdd_logHouse hs).good (h.supp.mul k.supp) (h.integral.mul k.integral)
  · simp only [add_div]
    have hn:=Fits.large S (n:=n)
    simpa using ((h.hasSt.add k.hasSt).add (st_std_div hn (s.card:ℝ))).add
      (st_div_of_small hn Fits.small)
  · exact add_nonneg h.cost_nonneg k.cost_nonneg
lemma Good.add (h:A.Good n) (k:B.Good n):(A+B).Good n:=(add_aux h k).1
lemma Good.cost_add_le (h:A.Good n) (k:B.Good n) :
    (A+B).cost n ≤ max (A.cost n) (B.cost n):=(add_aux h k).2
lemma Good.mul (h:A.Good n) (k:B.Good n):(A*B).Good n:=(mul_aux h k).1
lemma Good.cost_mul_le (h:A.Good n) (k:B.Good n) :
    (A*B).cost n≤A.cost n+B.cost n:=(mul_aux h k).2
lemma Good.sub (h:A.Good n) (k:B.Good n):(A-B).Good n:=by
  rw [sub_eq_add_neg];exact h.add k.neg
lemma Good.cost_sub_le (h:A.Good n) (k:B.Good n) :
    (A-B).cost n ≤ max (A.cost n) (B.cost n):=by
  simpa [sub_eq_add_neg] using h.cost_add_le k.neg
variable {ι:Type*} {s:Finset ι} {f:ι→Op S K G}
lemma good_sum (h:∀ i∈s,(f i).Good n):(∑ i∈s,f i).Good n:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj=>h j (by simp [hj]))
lemma cost_sum_le {c:ℝ} (h:∀ i∈s,(f i).Good n) (hc:0≤c)
    (k:∀ i∈s,(f i).cost n≤c):(∑ i∈s,f i).cost n≤c:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h k
    exact (h.1.cost_add_le (good_sum h.2)).trans (max_le k.1 (ih h.2 k.2))
end OAI.NumberTheory.RFS.Op
end
section
section
section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits EC
structure Account {E:Geo} {u:Param} (d:ActData E u) where
  bill:ℚ→(Fee d.script→ℝ)→ℝ
  isFee q:IsFee (bill q)
  congr {q f f'} :
    (∀ b:Fee d.script,b.Valid targetMenu→f b=f' b)→bill q f=bill q f'
  opening {C f} :
    1e30*C≤u.L→Opening C d.script f → ∀ q,bill q f≤1
end OAI.NumberTheory.RFS
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
variable [NumberField K] {n:(fixed ℕ)}
lemma Good.rat (h:A.Good n):A.Rat n :=
  ⟨1,one_ne_zero,by simp,by simpa⟩
lemma Rat.supp (h:A.Rat n):A.FiniteSupport:=by
  obtain ⟨x,hx,_,k⟩:=h
  simpa [←mul_assoc, ←scalar_mul,hx] using (pure_scalar x⁻¹).supp.mul k.supp
@[simp] theorem rat_zero:(0:Op S K G).Rat n:=(good_zero).rat
@[simp] theorem rat_one:(1:Op S K G).Rat n:=(good_one).rat
@[simp] theorem rat_mask (f:IPred S):(mask f:Op S K G).Rat n:=(good_mask f).rat
@[simp] theorem rat_gate (g:G):(gate g:Op S K G).Rat n:=(good_gate g).rat
lemma Rat.neg (h:A.Rat n):(-A).Rat n:=by
  obtain ⟨x,hx,g,k⟩:=h
  exact ⟨x,hx,g,by rw [mul_neg];exact k.neg⟩
lemma Rat.piece (h:A.Rat n) (g:G):(A.piece g).Rat n:=by
  obtain ⟨x,hx,hg,k⟩:=h
  exact ⟨x,hx,hg,by rw [←piece_scalar_mul];exact k.piece g⟩
variable [Fits S n]
lemma Rat.add (h:A.Rat n) (k:B.Rat n):(A+B).Rat n:=by
  obtain ⟨x,hx,gx,a⟩:=h
  obtain ⟨y,hy,gy,b⟩:=k
  refine ⟨x*y,mul_ne_zero hx hy,by rw [scalar_mul];exact gx.mul gy, ?_⟩
  rw [mul_add,scalar_mul,mul_assoc,mul_assoc,(scalar_commute x _).left_comm A]
  exact (gy.mul a).add (gx.mul b)
lemma Rat.sub (h:A.Rat n) (k:B.Rat n):(A-B).Rat n:=by
  rw [sub_eq_add_neg];exact h.add k.neg
lemma Rat.mul (h:A.Rat n) (k:B.Rat n):(A*B).Rat n:=by
  obtain ⟨x,hx,gx,a⟩:=h
  obtain ⟨y,hy,gy,b⟩:=k
  refine ⟨x*y,mul_ne_zero hx hy,by rw [scalar_mul];exact gx.mul gy, ?_⟩
  rw [scalar_mul,mul_assoc,(scalar_commute y A).left_comm B, ←mul_assoc]
  exact a.mul b
lemma Rat.inv {x:Hy K} (h:(scalar x:Op S K G).Rat n) :
    (scalar x⁻¹:Op S K G).Rat n:=by
  by_cases hx:x=0
  · simp [hx]
  obtain ⟨y,hy,gy,a⟩:=h
  exact ⟨y*x,mul_ne_zero hy hx,by rw [scalar_mul];exact a,
    by rw [←scalar_mul,mul_assoc,mul_inv_cancel₀ hx,mul_one];exact gy⟩
variable {ι:Type*} {s:Finset ι} {f:ι→Op S K G}
lemma rat_sum (h:∀ i∈s,(f i).Rat n):(∑ i∈s,f i).Rat n:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi];exact h.1.add (ih h.2)
lemma rat_common (h:∀ i∈s,(f i).Rat n) :
    ∃ x:Hy K,x≠0∧(scalar x:Op S K G).Good n ∧ ∀ i∈s,(scalar x*f i).Good n:=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨1,one_ne_zero,by simp,by simp⟩
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨x,hx,gx,a⟩:=ih h.2
    obtain ⟨y,hy,gy,b⟩:=h.1
    refine ⟨x*y,mul_ne_zero hx hy,by rw [scalar_mul];exact gx.mul gy, ?_, ?_⟩
    · rw [scalar_mul,mul_assoc];exact gx.mul b
    · intro j hj
      rw [mul_comm x,scalar_mul,mul_assoc];exact gy.mul (a j hj)
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA
open Classical
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
def perm (π:HPerm S):Op S K G :=
  (by refine (imB1 (adB1 (adB1 (adB1 start S) π) (idxDec (I:=S))) _).pick ?_;exact (fun ρ => @DFunLike.coe ((ρ.1.1.2→ρ.1.1.2→MonoidAlgebra K G) ≃ Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (ρ.1.1.2→ρ.1.1.2→MonoidAlgebra K G) (fun x=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) _ Matrix.of (fun (i:ρ.1.1.2)=>fun (j:ρ.1.1.2) => @ite (MonoidAlgebra K G) (i=DFunLike.coe ρ.1.2 j) (ρ.2 i (DFunLike.coe ρ.1.2 j)) 1 0)))
lemma coeff_perm_mul (π:HPerm S) (A:Op S K G) (i j:S) (g:Hy G) :
    (perm π*A).coeff i j g=A.coeff (π⁻¹ i) j g:=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) π) (idxDec (I:=S))) A) i) j) g) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,cap1⟩,π⟩,cap3⟩,A⟩,i⟩,j⟩,g⟩;letI:=cap1;letI:=cap3)
  simp [Matrix.mul_apply, ← Equiv.symm_apply_eq]
lemma coeff_mul_perm (π:HPerm S) (A:Op S K G) (i j:S) (g:Hy G) :
    (A*perm π).coeff i j g=A.coeff i (π j) g:=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) A) π) (idxDec (I:=S))) i) j) g) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,cap1⟩,A⟩,π⟩,cap4⟩,i⟩,j⟩,g⟩;letI:=cap1;letI:=cap4)
  simp [Matrix.mul_apply]
lemma coeff_perm (π:HPerm S) (i j:S) (g:Hy G) :
    (perm π:Op S K G).coeff i j g=if i=π j∧1=g then 1 else 0:=by
  rw [← one_mul (perm π),coeff_mul_perm,coeff_one]
@[simp] theorem perm_one:perm 1=(1:Op S K G):=by
  exact ext fun i j g=>by simp [coeff_perm,coeff_one]
lemma perm_mul (π σ:HPerm S) :
    perm (π*σ)=perm π*(perm σ:Op S K G):=by
  exact ext fun i j g=>by simp [coeff_mul_perm,coeff_perm]
@[simp] theorem perm_inv_mul (π:HPerm S) :
    perm π⁻¹*perm π=(1:Op S K G):=by rw [← perm_mul];simp
lemma perm_mask (π:HPerm S) (f g:IPred S)
    (h:∀ i,i∈f↔π i∈g) :
    perm π*mask f=mask g*(perm π:Op S K G):=by
  refine ext fun i j k => ?_
  rw [coeff_mul_mask,coeff_mask_mul,coeff_perm]
  by_cases hij:i=π j
  · rw [hij,h]
  · simp [hij]
@[simp] theorem pure_perm (π:HPerm S):(perm π:Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h=>by simp [coeff_perm,Ne.symm h]
@[simp] theorem binary_perm (π:HPerm S):(perm π:Op S K G).Binary :=
  fun _ _ _=>by rw [coeff_perm];split <;> simp
variable [NumberField K]
@[simp] theorem good_perm (π:HPerm S) (n:(fixed ℕ)):(perm π:Op S K G).Good n :=
  (binary_perm π).good (pure_perm π).supp
@[simp] theorem rat_perm (π:HPerm S) (n:(fixed ℕ)):(perm π:Op S K G).Rat n :=
  (good_perm π n).rat
@[simp] theorem cost_perm (π:HPerm S) (n:(fixed ℕ)):(perm π:Op S K G).cost n=0 :=
  (binary_perm π).cost n
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA
namespace Op
section Matrix
open Matrix Classical
variable {K I:Type} [Field K] [Fintype I] [DecidableEq I]
private lemma mask_cols (A:Matrix I I K) :
    ∃ f:I→Prop,let M:Matrix I I K:=diagonal (fun i=>if f i then 1 else 0)
    M.rank=A.rank∧(A*M).rank=A.rank:=by
  obtain ⟨κ,c,hci,hcsp,hcli⟩:=exists_linearIndependent' K A.col
  let:=Fintype.ofInjective c hci
  refine ⟨(· ∈ Set.range c), ?_, ?_⟩
  · rw [A.rank_eq_finrank_span_cols, ← hcsp,finrank_span_eq_card hcli,rank_diagonal]
    simp
    exact Fintype.card_congr (Equiv.ofInjective c hci).symm
  · apply le_antisymm (rank_mul_le_left ..)
    rw [A.rank_eq_finrank_span_cols, ← hcsp,rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨c i, ?_⟩
    funext j
    simp [Matrix.col]
    rfl
private lemma mask_rows (A:Matrix I I K) :
    ∃ f:I→Prop,let M:Matrix I I K:=diagonal (fun i=>if f i then 1 else 0)
    M.rank=A.rank∧(M*A).rank=A.rank:=by
  obtain ⟨f,hm,hr⟩:=mask_cols Aᵀ
  rw [rank_transpose] at hm hr
  refine ⟨f,hm, ?_⟩
  rw [← rank_transpose,transpose_mul,diagonal_transpose,hr]
end Matrix
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
open Classical in
private lemma leftMaskPortR {I:Type} [Fintype I] [DecidableEq I] (A:Matrix I I (MonoidAlgebra K G)) :
    ∃ f:I→Prop,let M:Matrix I I (MonoidAlgebra K G):=Matrix.diagonal (fun i=>if f i then 1 else 0)
    (M.map (fun a=>a.coeff 1)).rank=(A.map (fun a=>a.coeff 1)).rank ∧
    ((A*M).map (fun a=>a.coeff 1)).rank=(A.map (fun a=>a.coeff 1)).rank:=by
  classical
  obtain ⟨f,h₁,h₂⟩:=mask_cols (A.map (fun a=>a.coeff 1))
  refine ⟨f, ?_, ?_⟩
  · rw [← h₁]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · refine Eq.trans ?_ h₂
    congr 1
    ext i j
    simp
    split_ifs <;> simp
open Classical in
private lemma rightMaskPortR {I:Type} [Fintype I] [DecidableEq I] (A:Matrix I I (MonoidAlgebra K G)) :
    ∃ f:I→Prop,let M:Matrix I I (MonoidAlgebra K G):=Matrix.diagonal (fun i=>if f i then 1 else 0)
    (M.map (fun a=>a.coeff 1)).rank=(A.map (fun a=>a.coeff 1)).rank ∧
    ((M*A).map (fun a=>a.coeff 1)).rank=(A.map (fun a=>a.coeff 1)).rank:=by
  classical
  obtain ⟨f,h₁,h₂⟩:=mask_rows (A.map (fun a=>a.coeff 1))
  refine ⟨f, ?_, ?_⟩
  · rw [← h₁]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · refine Eq.trans ?_ h₂
    congr 1
    ext i j
    simp
    split_ifs <;> simp
open ShelfModel Transfer Transfer.Prog
private lemma rawRankOpR {Γ:Type*} {C:Context Γ} {T:Γ→Type}
    {F:∀ t,Fintype (T t)} {M:Op S K G}
    {B:∀ t,Matrix (T t) (T t) (MonoidAlgebra K G)}
    (h:Val C S T)
    (u:Val C (idxFin (I:=S)) (a:=fun t=>Fintype (T t)) F)
    (q:Val C M (a:=fun t=>Matrix (T t) (T t) (MonoidAlgebra K G)) B) :
    Val C M.rawRank (a:=fun _=>ℕ)
      (fun t=>letI:=F t;((B t).map fun a=>a.coeff (1:G)).rank) :=
  ⟨fun d=>rep_read _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty (h.get d)) (u.get d)) (q.get d))⟩
private lemma maskValR {Γ:Type*} {C:Context Γ} {T:Γ→Type}
    {D:∀ t,DecidableEq (T t)} {f:IPred S} {B:∀ t,T t→Prop}
    (h:Val C S T)
    (d:Val C (idxDec (I:=S)) (a:=fun t=>DecidableEq (T t)) D)
    (q:Val C f (a:=fun t=>T t→Prop) B) :
    Val C (mask f:Op S K G) (a:=fun t=>Matrix (T t) (T t) (MonoidAlgebra K G))
      (fun t=>letI:=D t;Matrix.diagonal fun i => @ite _ (B t i) (Classical.propDecidable _) 1 0) :=
  ⟨fun w=>rep_read _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty (h.get w)) (d.get w)) (q.get w))⟩
private lemma mulValR {Γ:Type*} {C:Context Γ} {T:Γ→Type}
    {F:∀ t,Fintype (T t)} {M N:Op S K G}
    {B D:∀ t,Matrix (T t) (T t) (MonoidAlgebra K G)}
    (h:Val C S T)
    (u:Val C (idxFin (I:=S)) (a:=fun t=>Fintype (T t)) F)
    (p:Val C M (a:=fun t=>Matrix (T t) (T t) (MonoidAlgebra K G)) B)
    (q:Val C N (a:=fun t=>Matrix (T t) (T t) (MonoidAlgebra K G)) D) :
    Val C (M*N) (a:=fun t=>Matrix (T t) (T t) (MonoidAlgebra K G))
      (fun t=>letI:=F t;B t*D t) :=
  ⟨fun d=>rep_read _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty (h.get d)) (h.get d)) (h.get d)) (u.get d)) (p.get d)) (q.get d))⟩
private lemma predValR {Γ:Type*} {C:Context Γ} {T:Γ→Type} (h:Val C S T) :
    Val C (IPred S) (fun t=>T t→Prop) :=
  ⟨fun w=>rep_arr (h.get w) (rep_std _ Prop)⟩
lemma exists_mul_mask (A:Op S K G) :
    ∃ f:IPred S,(mask f:Op S K G).rank=A.rank∧(A*mask f).rank=A.rank:=by
  suffices ∃ f:IPred S,
      (mask f:Op S K G).rawRank=A.rawRank∧(A*mask f).rawRank=A.rawRank by
    obtain ⟨f,h₁,h₂⟩:=this
    exact ⟨f,congrArg (fun n:(fixed ℕ)=>sts ((n:(fixed ℝ))/hcard S)) h₁,congrArg (fun n:(fixed ℕ)=>sts ((n:(fixed ℝ))/hcard S)) h₂⟩
  let D:=adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) (idxDec (I:=S))) A
  refine Claim.use (C:=D) ?_ ?_
  · constructor
    apply someV (predValR (C:=D) (S:=S) (T:=fun t=>t.1.1.1.2) (prev here2))
    intro f
    apply andV
    · apply eqV
      · apply rawRankOpR
        · exact prev (prev here2)
        · exact prev here2
        · apply maskValR;exact prev (prev here2);exact here2;exact here
      · apply rawRankOpR;exact prev (prev here2);exact prev here2;exact here1
    · apply eqV
      · apply rawRankOpR
        · exact prev (prev here2)
        · exact prev here2
        · apply mulValR
          · exact prev (prev here2)
          · exact prev here2
          · exact here1
          · apply maskValR;exact prev (prev here2);exact here2;exact here
      · apply rawRankOpR;exact prev (prev here2);exact prev here2;exact here1
  · intro t;letI:=t.1.2;letI:=t.1.1.2;exact leftMaskPortR t.2
lemma exists_mask_mul (A:Op S K G) :
    ∃ f:IPred S,(mask f:Op S K G).rank=A.rank∧(mask f*A).rank=A.rank:=by
  suffices ∃ f:IPred S,
      (mask f:Op S K G).rawRank=A.rawRank∧(mask f*A).rawRank=A.rawRank by
    obtain ⟨f,h₁,h₂⟩:=this
    exact ⟨f,congrArg (fun n:(fixed ℕ)=>sts ((n:(fixed ℝ))/hcard S)) h₁,congrArg (fun n:(fixed ℕ)=>sts ((n:(fixed ℝ))/hcard S)) h₂⟩
  let D:=adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) (idxDec (I:=S))) A
  refine Claim.use (C:=D) ?_ ?_
  · constructor
    apply someV (predValR (C:=D) (S:=S) (T:=fun t=>t.1.1.1.2) (prev here2))
    intro f
    apply andV
    · apply eqV
      · apply rawRankOpR
        · exact prev (prev here2)
        · exact prev here2
        · apply maskValR;exact prev (prev here2);exact here2;exact here
      · apply rawRankOpR;exact prev (prev here2);exact prev here2;exact here1
    · apply eqV
      · apply rawRankOpR
        · exact prev (prev here2)
        · exact prev here2
        · apply mulValR
          · exact prev (prev here2)
          · exact prev here2
          · apply maskValR;exact prev (prev here2);exact here2;exact here
          · exact here1
      · apply rawRankOpR;exact prev (prev here2);exact prev here2;exact here1
  · intro t;letI:=t.1.2;letI:=t.1.1.2;exact rightMaskPortR t.2
private lemma disj_perm {I:Type} [Finite I] (f:I→Prop)
    (h:Nonempty ({i // f i} ↪ {i // ¬ f i})) :
    ∃ e:Equiv.Perm I, ∀ i,f i → ¬ f (e i):=by
  obtain ⟨u⟩:=h
  obtain ⟨e,he⟩:=Equiv.Perm.exists_extending_pair Subtype.val (Subtype.val ∘ u)
    Subtype.val_injective (Subtype.val_injective.comp u.injective)
  exact ⟨e,fun i hi↦show ¬ f (e (Subtype.val ⟨i,hi⟩)) by
    rw [he]
    exact (u ⟨i,hi⟩).2⟩
private lemma disj_perm' {I:Type} [Fintype I] (f:I→Prop) :
    ∃ (f':I→Prop) (e:Equiv.Perm I),
      (f'=f∨f'=(¬ f ·)) ∧ ∀ i,f' i → ¬ f' (e i):=by
  classical
  rcases le_total (Fintype.card {i // f i}) (Fintype.card {i // ¬ f i}) with h|h
  · obtain ⟨e,he⟩:=disj_perm f (Function.Embedding.nonempty_of_card_le h)
    exact ⟨_,e, .inl rfl,he⟩
  · obtain ⟨e,he⟩:=disj_perm (¬ f ·)
      (Function.Embedding.nonempty_of_card_le (by simpa using h))
    exact ⟨_,e, .inr rfl,he⟩
private lemma disjPermStd {I:Type} [Fintype I] (f:I→Prop) :
    ∃ f':I→Prop,(f'=f∨f'=(¬ f ·)) ∧ ∃ e:Equiv.Perm I, ∀ i,f' i → ¬ f' (e i):=by
  obtain ⟨f',e,h0,h⟩:=disj_perm' f
  exact ⟨f',h0,e,h⟩
private lemma disjPortR (f:IPred S) :
    ∃ (f':IPred S),(f'=f∨f'=((by refine (imB1 (adB1 (adB1 start S) f) _).pick ?_;exact (fun ρ i=>¬ρ.2 i)):IPred S)) ∧
      ∃ π:HPerm S, ∀ i,i∈f'→π i∉f':=by
  (refine (askSt (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) f) _).use ?_)
  intro t;letI:=t.1.2;exact disjPermStd t.2
private lemma permPortR (f:IPred S) (π:HPerm S) :
    ∃ g:IPred S, ∀ i,i∈g↔π i∈f:=by
  (refine (askSt (adB1 (adB1 (adB1 start S) f) π) _).use ?_;try dsimp only [askSt,imB1];rintro ⟨⟨⟨_,S⟩,f⟩,π⟩)
  exact ⟨f ∘ π,fun _=>Iff.rfl⟩
private lemma unionPortR (f g:IPred S) :
    ∃ r:IPred S, ∀ i,i∈r↔i∈f∨i∈g:=by
  (refine (askSt (adB1 (adB1 (adB1 start S) f) g) _).use ?_;try dsimp only [askSt,imB1];rintro ⟨⟨⟨_,S⟩,f⟩,g⟩)
  exact ⟨fun i=>f i∨g i,fun _=>Iff.rfl⟩
lemma mask_double (f:IPred S) :
    ∃ f' g r,(f'=f∨f'=((by refine (imB1 (adB1 (adB1 start S) f) _).pick ?_;exact (fun ρ i=>¬ρ.2 i)):IPred S)) ∧
      mask r=mask f'+(mask g:Op S K G) ∧
      mask f'*(mask g:Op S K G)=0 ∧
      ∃ P Q:Op S K G,P.Pure∧P.Binary∧Q.Pure∧Q.Binary ∧
        mask g=P*mask f'*Q∧mask f'=Q*mask g*P:=by
  classical
  obtain ⟨f',he,π,hf⟩:=disjPortR f
  obtain ⟨g,hπ⟩:=permPortR f' π
  obtain ⟨r,hr⟩:=unionPortR f' g
  have hd:∀ i,i∈f'→i∉g:=fun i hi hg=>hf i hi ((hπ i).mp hg)
  have h:=perm_mask (K:=K) (G:=G) π g f' hπ
  refine ⟨f',g,r,he,?_,?_,perm π⁻¹,perm π,pure_perm _,binary_perm _,pure_perm _,binary_perm _,?_,?_⟩
  · refine ext fun i j k => ?_
    rw [coeff_add,coeff_mask,coeff_mask,coeff_mask]
    by_cases hi:i∈f'
    · simp [hr,hi,hd i hi]
    · simp [hr,hi]
  · refine ext fun i j k => ?_
    rw [coeff_mask_mul,coeff_mask,coeff_zero]
    by_cases hi:i∈f'
    · simp [hi,hd i hi]
    · simp [hi]
  · rw [mul_assoc,←h,←mul_assoc,perm_inv_mul,one_mul]
  · rw [h,mul_assoc,←perm_mul,mul_inv_cancel,perm_one,mul_one]
end Op
open Op Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {C:Stage} {V:C.Obj}
structure SpecAction (n:(fixed ℕ)) (act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))):Prop where
  add {A B}:A.Rat n→B.Rat n→act (A+B)=act A+act B
  mul {A B}:A.Rat n→B.Rat n→act (A*B)=act A*act B
  one:act 1=1
structure SpecRank (n:(fixed ℕ)) (act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))):Prop extends SpecAction n act where
  range {A}:A.Rat n→A.Pure→len (act A).range=V.vol*A.rank
namespace SpecAction
def Stable (n:(fixed ℕ)) (act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))) (X:V.Cut):Prop :=
  ∀ ⦃A⦄, A.Rat n→A.Pure→(act A).map X≤X
variable {n:(fixed ℕ)} {act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))} (h:SpecAction n act)
variable [NumberField K]
include h
lemma zero:act 0=0:=by
  have e:=h.add rat_zero rat_zero
  simpa using e.symm
variable {X:V.Cut} (hx:Stable n act X)
include hx
private lemma len_mask_add (f g:IPred S) (hfg:mask f*(mask g:Op S K G)=0) :
    len ((act (mask f+mask g)).map X) =
      len ((act (mask f)).map X)+len ((act (mask g)).map X):=by
  have hf:(mask f:Op S K G).Rat n:=(good_mask f).rat
  have hg:(mask g:Op S K G).Rat n:=(good_mask g).rat
  rw [h.add hf hg]
  apply Hom.len_add_map
  · rw [← h.mul hf hf,mask_idem]
  · rw [← h.mul hf hg,hfg,h.zero]
  · rw [← h.mul hg hf,(mask_commute g f).eq,hfg,h.zero]
  · exact hx hf (pure_mask f)
variable [Fits S n]
private lemma sandwich {A P Q:Op S K G}
    (ha:A.Rat n) (hp:P.Rat n) (hq:Q.Rat n) (hq':Q.Pure) :
    len ((act (P*A*Q)).map X)≤len ((act A).map X):=by
  rw [h.mul (hp.mul ha) hq,h.mul hp ha,Hom.mul_map,Hom.mul_map]
  exact (Hom.len_map_le ..).trans (len_mono ((act A).map_mono (hx hq hq')))
variable [Nonempty S]
private lemma discrepancy_double (f:IPred S) :
    let d (A:Op S K G):=len ((act A).map X) - len X*A.rank
    ∃ r:IPred S, |d (mask r)| = |d (mask f)| * 2:=by
  intro d
  have hadd (f g:IPred S) (hfg:mask f*(mask g:Op S K G)=0) :
      d (mask f+mask g)=d (mask f)+d (mask g):=by
    unfold d
    rw [h.len_mask_add hx f g hfg,mask_rank_add _ _ hfg]
    ring
  obtain ⟨f',g,r,he,hr,hfg,P,Q,hp',hpb,hq',hqb,hg,hf'⟩:=mask_double (K:=K) (G:=G) f
  have hp:P.Rat n:=(hpb.good hp'.supp).rat
  have hq:Q.Rat n:=(hqb.good hq'.supp).rat
  have hsame:d (mask g)=d (mask f'):=by
    unfold d
    congr 1
    · apply le_antisymm
      · rw [hg]
        exact h.sandwich hx (good_mask _).rat hp hq hq'
      · rw [hf']
        exact h.sandwich hx (good_mask _).rat hq hp hp'
    congr 1
    apply le_antisymm
    · rw [hg]
      exact ((hp'.mul (pure_mask _)).rank_mul_le_left hq').trans
        (hp'.rank_mul_le_right (pure_mask _))
    · rw [hf']
      exact ((hq'.mul (pure_mask _)).rank_mul_le_left hp').trans
        (hq'.rank_mul_le_right (pure_mask _))
  have hcompl : |d (mask f')| = |d (mask f)| := by
    rcases he with rfl|he
    · rfl
    have hcompl:mask f*(mask f':Op S K G)=0:=by
      rw [he,mask_mul, ← mask_false]
      congr 1;(refine (askB1 (adB1 (adB1 start S) f) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨_,S⟩,f⟩);simp
    have hone:(1:Op S K G)=mask f+mask f':=by
      rw [← mask_true,he]
      (refine (askB1 (adB1 (adB1 (adB1 start S) (idxDec (I:=S))) f) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨_,S⟩,cap1⟩,f⟩;letI:=cap1)
      rw [Matrix.diagonal_add]
      congr 1;funext i;by_cases hi:f i <;> simp [hi]
    have hd:d (mask f') = - d (mask f):=by
      rw [eq_neg_iff_add_eq_zero,add_comm, ← hadd f f' hcompl, ← hone]
      simp [d,h.one]
    rw [hd,abs_neg]
  use r
  rw [hr,hadd _ _ hfg,hsame, ← mul_two,abs_mul,hcompl,
    abs_of_pos (by norm_num:(0:ℝ)<2)]
lemma mask_formula (f:IPred S) :
    len ((act (mask f)).map X)=len X*(mask f:Op S K G).rank:=by
  let d (f:IPred S) := |len ((act (mask f)).map X) - len X*(mask f:Op S K G).rank|
  have hbd:BddAbove (Set.range d):=by
    use len X
    rintro _ ⟨g,rfl⟩
    unfold d
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_le_self _ (mul_nonneg X.len_nonneg (rank_nonneg _))).trans
        (Hom.len_map_le ..)
    · exact (sub_le_self _ (Cut.len_nonneg _)).trans
        (mul_le_of_le_one_right X.len_nonneg (rank_le_one _))
  let:Nonempty (IPred S).El:=⟨f⟩
  have hhalf:iSup d ≤ iSup d/2:=by
    refine ciSup_le fun g => ?_
    obtain ⟨r,hr:d r=d g*2⟩:=h.discrepancy_double hx g
    rw [le_div_iff₀ (by norm_num:(0:ℝ)<2), ← hr]
    exact le_ciSup hbd r
  have hz:d f≤0:=(le_ciSup hbd f).trans (by linarith only [hhalf])
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
end SpecAction
namespace SpecRank
variable [NumberField K] [Nonempty S] {n:(fixed ℕ)} [Fits S n] {act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))}
  (h:SpecRank n act) {X:V.Cut} (hx:SpecAction.Stable n act X)
include h hx
lemma len_map {T:Op S K G} (ht:T.Rat n) (ht':T.Pure) :
    len ((act T).map X)=len X*T.rank ∧
      len (X⊓(act T).range)=len X*T.rank:=by
  have lower:len X*T.rank≤len ((act T).map X):=by
    obtain ⟨f,hf,hf'⟩:=exists_mul_mask T
    have hfm:(mask f:Op S K G).Rat n:=(good_mask f).rat
    have inj:len ((act T).map (act (mask f)).range)=len (act (mask f)).range:=by
      rw [← Hom.map_top, ← Hom.mul_map, ← h.mul ht hfm,Hom.map_top,Hom.map_top,
        h.range (ht.mul hfm) (ht'.mul (pure_mask _)),h.range hfm (pure_mask _),hf',hf]
    rw [← hf, ← h.mask_formula hx,
      ← Hom.len_map_eq_of_le inj ((act (mask f)).map_le_range X)]
    exact len_mono ((act T).map_mono (hx hfm (pure_mask _)))
  have upper:len (X⊓(act T).range)≤len X*T.rank:=by
    obtain ⟨f,hf,hf'⟩:=exists_mask_mul T
    have hfm:(mask f:Op S K G).Rat n:=(good_mask f).rat
    have inj:len ((act (mask f)).map (act T).range)=len (act T).range:=by
      rw [← Hom.map_top, ← Hom.mul_map, ← h.mul hfm ht,Hom.map_top,Hom.map_top,
        h.range (hfm.mul ht) ((pure_mask _).mul ht'),h.range ht ht',hf']
    rw [← Hom.len_map_eq_of_le inj inf_le_right, ← hf, ← h.mask_formula hx]
    exact len_mono ((act _).map_mono inf_le_left)
  have mid:len ((act T).map X)≤len (X⊓(act T).range) :=
    len_mono (le_inf (hx ht ht') ((act T).map_le_range _))
  exact ⟨le_antisymm (mid.trans upper) lower,le_antisymm upper (lower.trans mid)⟩
lemma map_eq_inf [C.Strict] {T:Op S K G} (ht:T.Rat n) (ht':T.Pure) :
    (act T).map X=X⊓(act T).range :=
  eq_of_len_eq (le_inf (hx ht ht') ((act T).map_le_range _))
    ((h.len_map hx ht ht').1.trans (h.len_map hx ht ht').2.symm)
end SpecRank
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
variable {H:Type} [Group H] (f:G →* H)
@[simp] theorem rename_zero:rename f (0:Op S K G)=0:=by
  (refine (askB1 (adB1 start S) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨_,S⟩);apply Matrix.ext;intro i j;exact MonoidAlgebra.mapDomain_zero _
lemma rename_add (A B:Op S K G):rename f (A+B)=rename f A+rename f B:=by
  (refine (askB1 (adB1 (adB1 (adB1 start S) A) B) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨_,S⟩,A⟩,B⟩);apply Matrix.ext;intro i j;exact MonoidAlgebra.mapDomain_add ..
lemma rename_mul (A B:Op S K G):rename f (A*B)=rename f A*rename f B:=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) A) B) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨_,S⟩,cap1⟩,A⟩,B⟩;letI:=cap1);exact Matrix.map_mul (f:=MonoidAlgebra.mapDomainRingHom K f)
@[simp] theorem rename_ofMatrix (M:HMatrix S S K) :
    rename f (ofMatrix M)=ofMatrix M:=by
  (refine (askB1 (adB1 (adB1 start S) M) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨_,S⟩,M⟩)
  apply Matrix.ext;intro i j
  rw [Matrix.map_apply,Matrix.map_apply,Matrix.map_apply,MonoidAlgebra.mapDomain_single,map_one]
@[simp] theorem rename_one:rename f (1:Op S K G)=1:=by
  rw [←ofMatrix_one,rename_ofMatrix,ofMatrix_one]
def renameHom:Op S K G →+* Op S K H where
  toFun:=rename f
  map_zero':=rename_zero f
  map_one':=rename_one f
  map_add':=rename_add f
  map_mul':=rename_mul f
lemma rename_pure (f:G →* G) (h:A.Pure):rename f A=A:=by
  rw [←h.ofMatrix_matrix,rename_ofMatrix]
@[simp] theorem rename_gate (g:G):rename f (gate g:Op S K G)=gate (f g):=by
  (refine (askB1 (adB1 (adB1 start S) (idxDec (I:=S))) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨_,S⟩,cap1⟩;letI:=cap1)
  apply Matrix.ext;intro i j
  rw [Matrix.map_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
  split
  · exact MonoidAlgebra.mapDomain_single
  · exact MonoidAlgebra.mapDomain_zero _
@[simp] theorem rename_scalar (x:Hy K) :
    rename f (scalar x:Op S K G)=scalar x:=by
  (refine (askB1 (adB1 (adB1 (adB1 start S) (idxDec (I:=S))) x) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨_,S⟩,cap1⟩,x⟩;letI:=cap1)
  apply Matrix.ext;intro i j
  rw [Matrix.map_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
  split
  · rw [MonoidAlgebra.mapDomain_single,map_one]
  · exact MonoidAlgebra.mapDomain_zero _
lemma Supported.rename {s:Set G} (h:A.Supported s) :
    (rename f A).Supported (f '' s):=by
  (revert h;refine (askB1 (adB1 (adB1 start S) A) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨_,S⟩,A⟩ h)
  intro i j g hg
  classical
  change ((A i j).coeff.mapDomain f) g≠0 at hg
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.mpr hg))
  exact ⟨_,h i j x (Finsupp.mem_support_iff.mp hx),rfl⟩
lemma FiniteSupport.rename (h:A.FiniteSupport):(rename f A).FiniteSupport:=by
  obtain ⟨_,hs,h⟩:=h
  exact ⟨_,hs.image f,h.rename f⟩
variable {f}
lemma coeff_rename (hf:Function.Injective f) (A:Op S K G) (i j:S) (g:Hy G) :
    (rename f A).coeff i j (by refine (imB1 (adB1 start g) _).pick ?_;exact (fun ρ=>DFunLike.coe f ρ.2))=A.coeff i j g:=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) i) j) g) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,i⟩,j⟩,g⟩)
  exact Finsupp.mapDomain_apply_of_injective hf _ _
lemma rename_from (hf:Function.Injective f) (A:Op S K G):(rename f A).From A:=by
  intro i j g
  suffices (rename f A).coeff i j g=0 ∨ ∃ x:Hy G,(rename f A).coeff i j g=A.coeff i j x by
    rcases this with h | ⟨x,h⟩
    · exact .inl h
    · exact .inr ⟨i,j,x,h⟩
  (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) i) j) g) _).use ?_;try dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,i⟩,j⟩,g⟩)
  by_cases hg:g∈Set.range f
  · obtain ⟨x,rfl⟩:=hg
    exact Or.inr ⟨x,Finsupp.mapDomain_apply_of_injective hf _ _⟩
  · exact Or.inl (Finsupp.mapDomain_of_notMem_range _ _ hg)
lemma from_rename (hf:Function.Injective f) (A:Op S K G):A.From (rename f A) :=
  fun i j g=>Or.inr ⟨_,_,_,(coeff_rename hf A i j g).symm⟩
lemma IntegralAt.rename {p:Nat.Primes} {v:FinEmb K p}
    (h:A.IntegralAt v) (hf:Function.Injective f):(rename f A).IntegralAt v :=
  (rename_from hf A).integralAt h
variable [NumberField K] {n:(fixed ℕ)}
lemma cost_rename (hf:Function.Injective f) (A:Op S K G) :
    (rename f A).cost n=A.cost n:=by
  rw [cost,cost,(rename_from hf A).logHouse_le.antisymm (from_rename hf A).logHouse_le]
lemma Good.rename (h:A.Good n) (hf:Function.Injective f):(rename f A).Good n :=
  (rename_from hf A).good (h.supp.rename f) h
lemma Rat.rename (h:A.Rat n) (hf:Function.Injective f):(rename f A).Rat n:=by
  obtain ⟨x,hx,hg,k⟩:=h
  exact ⟨x,hx,by simpa using hg.rename hf,by simpa [rename_mul] using k.rename hf⟩
end OAI.NumberTheory.RFS.Op
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Op Stage Obj Function Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C:Stage} {V:C.Obj}
lemma Stage.Obj.Hom.bijective_of_len_range [C.Strict] {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V)}
    (h:len f.range=V.vol):Bijective f:=by
  have e:len f.range+len f.ker=V.vol:=by simpa using f.rank ⊤
  refine ⟨ker_eq_bot.mp ?_,range_eq_top.mp (eq_of_len_eq le_top h)⟩
  symm
  refine eq_of_len_eq bot_le ?_
  symm
  simpa [h] using e.symm
variable {S:NSA.Obj.{0}} [HIdx S] {K G:Type} [Field K] [Group G]
  {n:(fixed ℕ)} {act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))} (h:SpecAction n act) {a b:Op S K G}
include h in
lemma SpecAction.commute (ha:a.Rat n) (hb:b.Rat n) (hc:Commute a b) :
    Commute (act a) (act b):=by
  rw [Commute,SemiconjBy, ← h.mul ha hb, ← h.mul hb ha,hc.eq]
lemma SpecRank.bijective [Nonempty S] [C.Strict] (r:SpecRank n act)
    (ha:a.Rat n) (hp:a.Pure) (hu:IsUnit a):Bijective (act a) :=
  Hom.bijective_of_len_range <| by rw [r.range ha hp,hp.rank_one hu,mul_one]
variable [NumberField K]
include h
lemma SpecAction.neg (ha:a.Rat n):act (-a) = -act a:=by
  rw [eq_neg_iff_add_eq_zero, ← h.add ha.neg ha,neg_add_cancel,h.zero]
lemma SpecAction.sub (ha:a.Rat n) (hb:b.Rat n) :
    act (a-b)=act a - act b:=by
  rw [sub_eq_add_neg,h.add ha hb.neg,h.neg hb,sub_eq_add_neg]
variable [Fits S n]
lemma SpecAction.sum {ι:Type*} {f:ι→Op S K G} {s:Finset ι}
    (hf:∀ i∈s,(f i).Rat n):act (∑ i∈s,f i) = ∑ i∈s,act (f i):=by
  classical
  induction s using Finset.induction with
  | empty=>simp [h.zero]
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      h.add hf.1 (rat_sum hf.2),ih hf.2]
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
def block (u:Param) (k:ℕ):ℕ :=
  Param.pow2Aux (u.t*k)
lemma block_eq (u:Param) (k:ℕ) :
    (block u k:ℝ)=u.X^k:=by
  unfold block Param.X
  rw [(Param.pow2Aux _).property,pow_mul,Nat.cast_pow,u.r_eq]
def firstDeg (u:Param):ℕ:=block u 30000
def stageDeg (u:Param):ℕ:=8*firstDeg u
private lemma stageDeg_eqR (u:Param):(stageDeg u:ℝ)=8*u.P^300:=by
  rw [stageDeg,firstDeg,Nat.cast_mul,block_eq,Param.P,←pow_mul,show 100*300=30000 by decide]
  norm_num only [Nat.cast_ofNat]
set_option maxRecDepth 6500 in
lemma stageDeg_min (u:Param):3 ≤ stageDeg u:=by (have hp:=u.P_pos;have e:(stageDeg u:ℝ)=8*u.P^300:=stageDeg_eqR u;apply Nat.cast_le (α:=ℝ) |>.mp;rw [e];push_cast;linarith only [one_le_pow₀ u.P0 (n:=300)])
variable {E:Geo} {S:Finset Nat.Primes} {u:Param} {p q:Nat.Primes}
  {M:ℕ} {T:Twist E} {c:ℝ} {U:Pt}
  {K:Amb} [NumberField K]
set_option maxRecDepth 6500 in
lemma Game.stageDeg_le (h:Game E S u p M T c q U):stageDeg u≤p.val:=by
  (have hp:=u.P_pos;have e:(stageDeg u:ℝ)=8*u.P^300:=stageDeg_eqR u;have a:Real.log (stageDeg u)≤1000*u.L:=(by rw [e,Real.log_mul (by norm_num) (by positivity),Real.log_pow,u.logP_eq];push_cast;linarith only [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<8),u.L0]);apply Nat.cast_le (α:=ℝ) |>.mp;rw [Real.log_le_log_iff (by rw [e];positivity) (by exact_mod_cast p.property.pos) |>.symm];have z:=u.coefLN (a:=1) (b:=2) (c:=1000) (by decide) (by norm_num);rw [pow_one] at z;exact a.trans (z.trans ((u.LpowP (by norm_num)).trans h.low)))
set_option maxRecDepth 6500 in
private lemma stage_budget (h:Game E S u p M T c q U)
    (r:Ready S u p T U K) {b:ℝ} (hb:1≤b) :
    log (stageDeg u)+(adelicCost K+(3*log p.val+3*log q.val)) +
      1e6*stageDeg u*b ≤ stageDeg u*(1e9*b):=by
  grw [r.cost,h.high,h.qsmall]
  (have hp:=u.P_pos;have e:(stageDeg u:ℝ)=8*u.P^300:=stageDeg_eqR u;have a:Real.log (stageDeg u)≤1000*u.L:=(by rw [e,Real.log_mul (by norm_num) (by positivity),Real.log_pow,u.logP_eq];push_cast;linarith only [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<8),u.L0]);have k:=le_mul_of_one_le_right (show (0:ℝ)≤ stageDeg u by positivity) hb;have b1:=pow_le_pow_right₀ u.P0 (show 1≤230 by decide);rw [pow_one] at b1;linarith only [k,b1,a,e,u.LP,hp,u.coefP (a:=230) (b:=300) (c:=1e5) (by decide) (by norm_num)])
set_option maxRecDepth 6500 in
private lemma stage_disc (h:Game E S u p M T c q U)
    (r:Ready S u p T U K) {b:ℝ} (hb:b≤u.P)
    {n:ℕ} (hn:log n≤log u.D) :
    2*(2*(c*stageDeg u+stageDeg u*(1e9*b))+(adelicCost K+1) +
      (log (stageDeg u)+log (finrank ℚ K))) +
      ∑ s∈S,(log s.val+2*log n)≤u.P^900:=by
  have:0≤log u.D:=log_nonneg (Nat.one_le_cast.mpr u.D_pos)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  grw [h.csmall,hb,r.cost,r.deg,h.logs,hn,h.card]
  apply u.stage_disc_bound
  rw [stageDeg,firstDeg,Nat.cast_mul,block_eq,Param.P,←pow_mul]
  push_cast
  rfl
variable [Pads]
set_option maxRecDepth 6500 in
private lemma stage_fine (h:Game E S u p M T c q U)
    (r:Ready S u p T U K) {L:Amb} [NumberField L] {X:Pt}
    (hKL:K≤L) (hd:T.Defined L X) (hu:Unram L p)
    {n:ℕ} [NeZero n] (hn:log n≤log u.D)
    (hdeg:finrank ℚ L≤(n^2*stageDeg u)*finrank ℚ K)
    (hr:rdLog L≤u.P^900) :
    Fine E S u p T L X:=by
  have hn':(n:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hj:(stageDeg u:ℝ)≠0 :=
    (Nat.cast_pos.mpr ((by decide:0<3).trans_le (stageDeg_min u))).ne'
  have hm:(↑(n^2*stageDeg u):ℝ)≠0:=by push_cast;exact mul_ne_zero (pow_ne_zero _ hn') hj
  have hl:log (↑(n^2*stageDeg u):ℝ)≤2*log u.D+log (stageDeg u):=by
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (pow_ne_zero _ hn') hj,log_pow,Nat.cast_ofNat]
    gcongr
  refine ⟨hd,r.grid.trans (Defined.mono hKL),hu, ?_,hr,fun s hs e => ?_⟩
  · apply (log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr hdeg)).trans
    rw [Nat.cast_mul,log_mul hm (Nat.cast_pos.mpr finrank_pos).ne']
    grw [hl,r.deg]
    (have hp:=u.P_pos;have e:(stageDeg u:ℝ)=8*u.P^300:=stageDeg_eqR u;have a:Real.log (stageDeg u)≤1000*u.L:=(by rw [e,Real.log_mul (by norm_num) (by positivity),Real.log_pow,u.logP_eq];push_cast;linarith only [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<8),u.L0]);have d:Real.log u.D≤2e10*u.L:=(by rw [u.D_real,Real.log_pow,show (↑(100*Param.B:ℕ):ℝ)=2e10 by norm_num [Param.B],show Real.log u.X=u.h from rfl];linarith only [u.hL]);have b1:=pow_le_pow_right₀ u.P0 (show 1≤104 by decide);rw [pow_one] at b1;linarith only [a,d,b1,u.LP,hp,u.coefP (a:=104) (b:=110) (c:=1e15) (by decide) (by norm_num)])
  · apply (Pads.localDiff_extension e hKL hdeg).trans
    grw [r.exc s hs,h.log_le hs,hl]
    (have hp:=u.P_pos;have e:(stageDeg u:ℝ)=8*u.P^300:=stageDeg_eqR u;have a:Real.log (stageDeg u)≤1000*u.L:=(by rw [e,Real.log_mul (by norm_num) (by positivity),Real.log_pow,u.logP_eq];push_cast;linarith only [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<8),u.L0]);have d:Real.log u.D≤2e10*u.L:=(by rw [u.D_real,Real.log_pow,show (↑(100*Param.B:ℕ):ℝ)=2e10 by norm_num [Param.B],show Real.log u.X=u.h from rfl];linarith only [u.hL]);have x:1e20 ≤ √u.L:=(Real.le_sqrt_of_sq_le (by norm_num;linarith only [u.ubL]));linarith only [a,d,u.L_pos,mul_le_mul_of_nonneg_left x u.L_pos.le])
set_option maxRecDepth 8000 in
private lemma twiceHelpR {J D b:ℕ} {X:ℝ}
    (h:20*X^300≤X^(b*2)) (hp:0<X)
    (e:(J:ℝ)=8*X^300) (k:(D:ℝ)=X^b):2*J<D^2:=by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,e,k, ← pow_mul X b 2]
  have aux (a b:ℝ) (p:0<a) (h:20*a≤b):2*(8*a)<b:=by linarith
  have p:0<X^(300:ℕ):=by positivity
  exact aux (X^(300:ℕ)) (X^(b*2)) p h
set_option maxRecDepth 8000 in
private lemma twiceStageR (u:Param):2*stageDeg u<u.D^2:=by
  have k:(u.D:ℝ)=u.P^Param.B:=by rw [u.D_real,Param.P,←pow_mul]
  have h:=u.coefP (a:=300) (b:=Param.B*2) (c:=20) (by decide) (by norm_num)
  exact twiceHelpR (J:=stageDeg u) (D:=u.D) (b:=Param.B) (X:=u.P) h u.P_pos (stageDeg_eqR u) k
set_option maxRecDepth 6500 in
lemma Game.stage (h:Game E S u p M T c q U)
    (r:Ready S u p T U K)
    {n k:ℕ} [NeZero n] (hn:n≤u.D)
    (hclean:∀ s∉S, ¬ s.val ∣ n)
    {ι:Type} [Fintype ι] {t:ι→Pt}
    (hi:Function.Injective t) (ht:∀ i,t i∈grid u.D)
    (hk:k ≤ stageDeg u) (hcard:Fintype.card ι*k+2 ≤ stageDeg u)
    {b:ℝ} (hb:1≤b) (hb':b≤u.P)
    (hs:TightSpan E K (pins (p:=p) T U n t) k (stageDeg u)
      (1e6*stageDeg u*b)) :
    ∃ (L:Amb) (_:NumberField L) (X:Pt),
      Fine E S u p T L X ∧
      height E X≤2*(exp (-u.P)+1e9*b/(n:ℝ)^2) ∧
      ∀ i,Often L ((k:ℝ)/stageDeg u) (fun e:Pad p =>
        E.rho (.fin e) (n•(X - T.ctr e) - t i)<1):=by
  have hd:=good_not_dvd_D h.pgood u
  have marks:=marks_pins r.defined n hd r.grid hi ht
  obtain ⟨P,hP⟩:=harvest h.pgood h.qgood h.ne marks
    (hk.trans h.stageDeg_le) hd r.grid (twiceStageR u) hcard
    ((by decide:Even 8).mul_right _) hs (stage_budget h r hb)
  obtain ⟨L,_,X,hKL,hX,hu,hdeg,hr,hht,ho⟩ :=
    hP.release r.unram h.cheap (stageDeg_min u) r.defined S h.good h.clean hclean
  have hl:=log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (Nat.cast_le.mpr hn)
  exact ⟨L,inferInstance,X,stage_fine h r hKL hX hu hl hdeg
    (hr.trans (stage_disc h r hb' hl)),hht.trans (by grw [h.tiny]),ho⟩
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Stage Obj
variable {S:NSA.Obj.{0}} [HIdx S] {K G:Type} [Field K] [Group G]
  {n:(fixed ℕ)} {f:Op S K G} {H H':Set G}
namespace Op
omit [HIdx S] [Group G] in
lemma Supported.inter (h:f.Supported H) (h':f.Supported H'):f.Supported (H ∩ H'):=by
  (revert h h';refine (askB1 (adB1 (adB1 start S) f) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨_,S⟩,f⟩ h h')
  exact fun _ _ _ hz=>⟨h _ _ _ hz,h' _ _ _ hz⟩
omit [HIdx S] [Group G] in
lemma Supported.finset (h:f.Supported H) (hf:f.FiniteSupport) :
    ∃ s:Finset G, ↑s ⊆ H∧f.Supported s:=by
  obtain ⟨s,hs,h'⟩:=hf
  exact ⟨(hs.inter_of_right H).toFinset,by simp,by simpa using h.inter h'⟩
lemma Supported.commute_gate (h:f.Supported H) (hf:f.FiniteSupport)
    {g:G} (hg:∀ g'∈H,Commute g' g) :
    Commute f (gate g):=by
  obtain ⟨s,hs,he⟩:=h.finset hf
  rw [he.expand]
  apply Commute.sum_left
  intro g' hg'
  apply ((pure_piece f g').commute g).mul_left
  rw [Commute,SemiconjBy, ← gate_mul, ← gate_mul,(hg g' (hs hg')).eq]
end Op
open Op
variable [NumberField K] [Fits S n] {C:Stage} {V:C.Obj}
  {act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))}
lemma SpecAction.Stable.supported {U:V.Cut} (h:Stable n act U) (ha:SpecAction n act)
    (hf:f.Rat n) (hs:f.Supported H)
    (hg:∀ g∈H,(act (gate g)).Stable U) :
    (act f).Stable U:=by
  obtain ⟨s,hsub,he⟩:=hs.finset hf.supp
  rw [he.expand,ha.sum (fun _ _=>(hf.piece _).mul (rat_gate _))]
  apply Hom.Stable.sum
  intro g hgs
  rw [ha.mul (hf.piece g) (rat_gate _)]
  exact Hom.Stable.mul (h (hf.piece _) (pure_piece ..)) (hg g (hsub hgs))
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
def stdPair:GermKit.D.{1}×GermKit.D.{1} ≃ GermKit.D.{1}:=by
  have:Infinite GermKit.D.{1}:=Infinite.of_injective
    (fun x:ULift.{1} ℕ=>GermKit.D.mk _ x)
    GermKit.dyn_inj
  exact Classical.choice <| Cardinal.eq.mp <|
    Cardinal.mul_eq_self (Cardinal.aleph0_le_mk GermKit.D.{1})
def zip (x y:Dyn.{1}):Dyn.{1} :=
  (Prog.read ((_:(_:PUnit.{1})×GermKit.D)×GermKit.D) (fun ρ=>GermKit.D) (fun ρ=>stdPair (ρ.1.2,ρ.2)) (Prog.push _ (fun ρ=>GermKit.D) _ (Prog.push _ (fun ρ=>GermKit.D) _ Prog.empty (x)) (y)) _ (zc (fun w0=>(zx (x) (zs (GermKit.D)) (fun w1 w2=>(zx (y) (zs (GermKit.D)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (GermKit.D)))))))))))
private lemma zip_internal {P:Probe} {x y:P→Dyn.{1}} :
    IsInternal (fun p=>zip (x p) (y p))↔IsInternal x∧IsInternal y:=by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨⟨(Prog.read ((ρ:(_:PUnit.{1})×Type 3)×(ρ.2→GermKit.D)) (fun ρ=>ρ.1.2→GermKit.D) (fun ρ p=>(stdPair.symm (ρ.2 p)).1) (Prog.push _ (fun ρ=>ρ.2→GermKit.D) _ (Prog.push _ (fun ρ=>Type 3) _ Prog.empty (P.1)) (f)) _ (zc (fun w0=>(zx (P.1) (zs (Type 3)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (GermKit.D))) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (rep_arr (w2.reidx w3) (zs (GermKit.D)))))))))))),funext fun p => ?_⟩,
      ⟨(Prog.read ((ρ:(_:PUnit.{1})×Type 3)×(ρ.2→GermKit.D)) (fun ρ=>ρ.1.2→GermKit.D) (fun ρ p=>(stdPair.symm (ρ.2 p)).2) (Prog.push _ (fun ρ=>ρ.2→GermKit.D) _ (Prog.push _ (fun ρ=>Type 3) _ Prog.empty (P.1)) (f)) _ (zc (fun w0=>(zx (P.1) (zs (Type 3)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (GermKit.D))) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (rep_arr (w2.reidx w3) (zs (GermKit.D)))))))))))),funext fun p => ?_⟩⟩
    all_goals
      have e:zip (x p) (y p)=f p:=congrFun h p
      generalize x p=a,y p=b at *
      (first | ((suffices q7:∀ (a b:GermKit.D) (capture:Type 3) (f:capture→GermKit.D) (p:capture),stdPair (a,b)=f p→a=(fun (p:capture)=>(stdPair.symm (f p)).1) p by exact (zc (fun w0=>(zx (a) (zs (GermKit.D)) (fun w1 w2=>(zx (b) (zs (GermKit.D)) (fun w3 w4=>(zx (P.1) (zs (Type 3)) (fun w5 w6=>(zd (f) (rep_arr w6 (zs (GermKit.D))) (fun w7 w8 w9=>(zd (p) (w6.reidx w7) (fun w10 w11 w12=>(zp (e) (ze (by exact zr (zm (zm zk ((w2.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10))) (rep_ieval ((w6.reidx w7).reidx w10) (zs (GermKit.D)) (w9.reidx w10) w12)) (fun w13 w14=>(zb (zf (ze (((w2.reidx w7).reidx w10).reidx w13) (rep_ieval (((w6.reidx w7).reidx w10).reidx w13) (zs (GermKit.D)) (by exact zr (zm (zm zk (((w6.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13))) (w12.reidx w13))) (fun w15=>(@q7 ((fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w13.run w15)) ((fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w13.run w15)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run w15)) ((fun i=>w8 (w10.run i)) (w13.run w15)) (w11 (w13.run w15)) (w14 w15))))))))))))))))))));intro a b capture f p e) | ((suffices q7:∀ (a b:GermKit.D) (capture:Type 3) (f:capture→GermKit.D) (p:capture),stdPair (a,b)=f p→b=(fun (p:capture)=>(stdPair.symm (f p)).2) p by exact (zc (fun w0=>(zx (a) (zs (GermKit.D)) (fun w1 w2=>(zx (b) (zs (GermKit.D)) (fun w3 w4=>(zx (P.1) (zs (Type 3)) (fun w5 w6=>(zd (f) (rep_arr w6 (zs (GermKit.D))) (fun w7 w8 w9=>(zd (p) (w6.reidx w7) (fun w10 w11 w12=>(zp (e) (ze (by exact zr (zm (zm zk ((w2.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10))) (rep_ieval ((w6.reidx w7).reidx w10) (zs (GermKit.D)) (w9.reidx w10) w12)) (fun w13 w14=>(zb (zf (ze (((w4.reidx w7).reidx w10).reidx w13) (rep_ieval (((w6.reidx w7).reidx w10).reidx w13) (zs (GermKit.D)) (by exact zr (zm (zm zk (((w6.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13))) (w12.reidx w13))) (fun w15=>(@q7 ((fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w13.run w15)) ((fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w13.run w15)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run w15)) ((fun i=>w8 (w10.run i)) (w13.run w15)) (w11 (w13.run w15)) (w14 w15))))))))))))))))))));intro a b capture f p e))
      simp [← e]
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    refine ⟨(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Type 3)×(ρ.2→GermKit.D))×(ρ.1.2→GermKit.D)) (fun ρ=>ρ.1.1.2→GermKit.D) (fun ρ p=>stdPair (ρ.1.2 p,ρ.2 p)) (Prog.push _ (fun ρ=>ρ.1.2→GermKit.D) _ (Prog.push _ (fun ρ=>ρ.2→GermKit.D) _ (Prog.push _ (fun ρ=>Type 3) _ Prog.empty (P.1)) (x)) (y)) _ (zc (fun w0=>(zx (P.1) (zs (Type 3)) (fun w1 w2=>(zd (x) (rep_arr w2 (zs (GermKit.D))) (fun w3 w4 w5=>(zd (y) (rep_arr (w2.reidx w3) (zs (GermKit.D))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (rep_arr ((w2.reidx w3).reidx w6) (zs (GermKit.D)))))))))))))),funext fun p => ?_⟩
    (suffices q7:∀ (capture:Type 3) (x:capture→GermKit.D) (p:capture) (y:capture→GermKit.D),stdPair (x p,y p)=(fun (p:capture)=>stdPair (x p,y p)) p by exact (zc (fun w0=>(zx (P.1) (zs (Type 3)) (fun w1 w2=>(zd (x) (rep_arr w2 (zs (GermKit.D))) (fun w3 w4 w5=>(zd (p) (w2.reidx w3) (fun w6 w7 w8=>(zd (y) (rep_arr ((w2.reidx w3).reidx w6) (zs (GermKit.D))) (fun w9 w10 w11=>(zb (zf (ze (by exact zr (zm (zm zk (rep_ieval (((w2.reidx w3).reidx w6).reidx w9) (zs (GermKit.D)) ((w5.reidx w6).reidx w9) (w8.reidx w9))) (rep_ieval (((w2.reidx w3).reidx w6).reidx w9) (zs (GermKit.D)) w11 (w8.reidx w9)))) (rep_ieval (((w2.reidx w3).reidx w6).reidx w9) (zs (GermKit.D)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) w11)) (w8.reidx w9))) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w12)) ((fun i=>w4 (w6.run i)) (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))));intro capture x p y;rfl
structure Reel where
  G:Scale
  L:Scale
  le:L≤G
  K:Sig G
  C:HX G K
  tape:C.Obj
variable {r:Reel}
scoped instance (priority:=low) reelSmall {I:NSA.Obj} [h:r.L.Small I]:r.G.Small I:=h.mono r.le
structure Cable (r:Reel) where
  w:r.K.Wire
  J:NSA.Obj.{0}
  plug:r.K.Arr (Knobs.pi (fun _:J=>r.tape.wire)) w
  [small:r.L.Small J]
namespace Cable
instance rinstf8cf42a1:rankInstanceType (@small) := @small
instance:Law (Cable r) (internalSpace Dyn.{1}) :=
  ⟨fun a=>zip (Law.code a.w) <| zip (Law.code a.J) <|
    ibox (A:=Dyn.{0}) (Law.code a.plug)⟩
lemma plot_iff {P:Probe} (a:P→Cable r) :
    Plot a↔Plot (fun p=>(a p).w)∧Plot (fun p=>(a p).J) ∧
      Plot (fun p=>(a p).plug) :=
  zip_internal.trans <| and_congr_right fun _ =>
  zip_internal.trans <| and_congr_right fun _ =>
  plot_internal (A:=Dyn.{0}) _
instance:AllLegal (Cable r) :=
  ⟨fun _ P=>isInternal_const P (B:=Dyn.{1}) _⟩
lemma legal_w:Legal (@w r):=legal_fun fun _ _ h=>((plot_iff _).mp h).1
lemma legal_J:Legal (@J r):=legal_fun fun _ _ h=>((plot_iff _).mp h).2.1
lemma legal_plug:Legal (@plug r):=legal_fun fun _ _ h=>((plot_iff _).mp h).2.2
lemma legal_mk:Legal (@mk r):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun _ bR2 bX2 bH2=>plot_fun fun T bR3 _s _hs => ?_;let w:=fun j=>bX0 (bR1 (bR2 (bR3 j)));have hw:Plot w:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let J:=fun j=>bX1 (bR2 (bR3 j));have hJ:Plot J:=((bH1.reindex bR2).reindex bR3);let p:=fun j=>bX2 (bR3 j);have hp:Plot p:=(bH2.reindex bR3)
  rw [plot_iff]
  constructor
  · assumption
  constructor <;> assumption
def edge (a:Cable r) (Z:r.C.Zone r.tape.wire):r.C.Zone a.w :=
  (Zone.pi (fun _:a.J=>Z)).image a.plug
lemma legal_edge:Legal (@edge r):=by unfold edge;exact (fun _=>(plot_fun (fun _ _ w3 w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image w5) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi w5) (Plot.app (legal_J w5) (w4.reindex w6))) (plot_proof fun j => @Sig.arity _ r.K _ (@reelSmall r _ (@small r (w3 (ieval w6 j)))))) (plot_fun (fun w9 w10 w11 _=>(legal_auto r.tape.wire w9))))) (Plot.app (legal_w w5) (w4.reindex w6))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi w5) (Plot.app (legal_J w5) (w4.reindex w6))) (plot_proof fun j => @reelSmall r _ (@small r (w3 (ieval w6 j))))) (plot_fun (fun w9 w10 w11 _=>(legal_auto r.tape.wire w9)))) (plot_fun (fun w9 w10 w11 _=>(w8.reindex w10))))) (Plot.app (legal_plug w5) (w4.reindex w6))))))))
lemma edge_mono (a:Cable r) {U V} (h:U≤V):a.edge U≤a.edge V :=
  Zone.image_mono _ (Zone.pi_mono (fun _=>h) (legal_fun fun P _ _=>legal_auto r.tape.wire P) (legal_fun fun P _ _=>legal_auto V P))
def tin (r:Reel):Cable r where
  w:=r.tape.wire
  J:=fixed Unit
  plug:=Knobs.eval _ (std ())
@[simp] theorem tin_edge (Z):(tin r).edge Z=Z:=by
  change (Zone.pi (fun _:fixed Unit=>Z)).image (Knobs.eval _ (std ()))=_
  apply Zone.ext;intro x
  have hW:Legal (fun _:fixed Unit=>r.tape.wire):=legal_fun fun P _ _=>legal_auto r.tape.wire P
  have hZ:Legal (fun _:fixed Unit=>Z):=legal_fun fun P _ _=>legal_auto Z P
  have hxP:Legal (fun _:fixed Unit=>x):=legal_fun fun P _ _=>legal_auto x P
  simp (disch:=assumption) only [Zone.mem_image,Zone.mem_pi,Pin.act_eval]
  refine ⟨?_,?_⟩
  · rintro ⟨y,hy,rfl⟩;exact hy _
  · exact fun hx=>⟨Pin.pi (fun _=>x),fun i=>by rw [Pin.eval_pi i hW hxP];exact hx,
      Pin.eval_pi (std ()) hW hxP⟩
end Cable
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
open Scale
namespace Hom
variable {D:Scale} (h:D≤G) (X:C.Obj)
variable [G.Small I] [G.Small J] [G.Small K] [relI:D.Small I] [relJ:D.Small J] [relK:D.Small K]
def actZ (A:D.MatZ I J):(HX.Hom (X.pow J) (X.pow I)) :=
  matrix fun i j=>scalar X ((A i j).widen h)
set_option maxHeartbeats 580000 in
lemma legal_actZ:Legal (fun I J h X => @actZ G kx C I J D h X):=by unfold actZ;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>plot_fun fun J_5 r_4 x_5 a_5=>plot_fun fun J_6 r_5 x_6 a_6=>plot_fun fun J_7 r_6 x_7 a_7=>plot_fun fun J_8 r_7 x_8 a_8=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_matrix J_8) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5) r_6) r_7)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5) r_6) r_7)) (plot_proof fun i=>x_5 (ieval r_5 (ieval r_6 (ieval r_7 i))))) (plot_proof fun i=>x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) (plot_fun fun J r x a=>Plot.app (Plot.asLegal a_3 J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r J) (plot_id J))))))))) (plot_fun fun J_9 r_8 x_9 a=>Plot.app (Plot.asLegal a_3 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (plot_fun fun J_9 r_8 x_9 a_9=>plot_fun fun J_10 r_9 x_10 a_10=>Plot.app (Plot.app (legal_scalar J_10) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_3 r_3) r_4) r_5) r_6) r_7) r_8) r_9)) (Plot.app (Plot.app (Integer.legal_widen J_10) (plot_proof fun i=>x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 (ieval r_9 i)))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_10) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5) r_6) r_7) r_8) r_9)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5) r_6) r_7) r_8) r_9)) (plot_proof fun i=>x_6 (ieval r_6 (ieval r_7 (ieval r_8 (ieval r_9 i)))))) (plot_proof fun i=>x_7 (ieval r_7 (ieval r_8 (ieval r_9 i))))) (Plot.reindex (Plot.reindex a_8 r_8) r_9)) (Plot.reindex a_9 r_9)) a_10)))
set_option maxHeartbeats 580000 in
@[simp] theorem entry_actZ (A:D.MatZ I J) (i j) :
    (actZ h X A).entry i j=scalar X ((A i j).widen h):=entry_matrix (legal_fun fun J _ _=>legal_auto X J) (legal_fun fun J _ _=>legal_auto X J) (by exact legal_fun fun P x hx=>plot_fun fun Q r y hy=>((legal_scalar Q).app (legal_auto X Q)).app (((Integer.legal_widen Q).app (plot_proof (fun _=>h))).app ((((((((MatZ.legal_entry Q).app (legal_auto I Q)).app (legal_auto J Q)).app (plot_proof _)).app (plot_proof _)).app (legal_auto A Q)).app (hx.reindex r)).app hy)))
@[simp] theorem actZ_zero:actZ h X (0:D.MatZ I J)=0:=by
  refine entry_ext (hA:=legal_fun fun P _ _=>legal_auto X P) fun i j => ?_
  rw [entry_actZ,entry_zero,MatZ.zero_entry,←scalar_zero X];rfl
set_option maxHeartbeats 580000 in
@[simp] theorem actZ_add (A B:D.MatZ I J) :
    actZ h X (A+B)=actZ h X A+actZ h X B:=by
  refine entry_ext (hA:=legal_fun fun P _ _=>legal_auto X P) fun i j => ?_
  rw [entry_actZ,entry_add,entry_actZ,entry_actZ,MatZ.add_entry,←scalar_add];rfl
set_option maxHeartbeats 580000 in
@[simp] theorem actZ_sub (A B:D.MatZ I J) :
    actZ h X (A - B)=actZ h X A - actZ h X B:=by
  refine entry_ext (hA:=legal_fun fun P _ _=>legal_auto X P) fun i j => ?_
  rw [entry_actZ,entry_sub,entry_actZ,entry_actZ,←scalar_sub,MatZ.sub_entry];rfl
@[simp] theorem actZ_neg (A:D.MatZ I J):actZ h X (-A) = -(actZ h X A):=by
  rw [←zero_sub A,actZ_sub,actZ_zero,zero_sub]
set_option maxHeartbeats 580000 in
@[simp] theorem actZ_comp (A:D.MatZ I J) (B:D.MatZ J K) :
    actZ h X (A.comp B)=(actZ h X A).comp (actZ h X B):=by
  refine entry_ext (hA:=legal_fun fun P _ _=>legal_auto X P) fun i k => ?_
  have hu:Legal (fun j=>A i j*B j k):=by exact fun I_1=>plot_fun fun J_1 r x a=>(Plot.app (Plot.app (Integer.legal_mul J_1) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_1) (legal_auto I J_1)) (legal_auto J J_1)) (plot_proof fun i=>relI)) (plot_proof fun i=>relJ)) (legal_auto A J_1)) (legal_auto i J_1)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_1) (legal_auto J J_1)) (legal_auto K J_1)) (plot_proof fun i=>relJ)) (plot_proof fun i=>relK)) (legal_auto B J_1)) a) (legal_auto k J_1)))
  rw [entry_actZ,entry_comp (legal_fun fun P _ _=>legal_auto X P) (legal_fun fun P _ _=>legal_auto X P) (legal_fun fun P _ _=>legal_auto X P),MatZ.comp_entry,scalar_widen_sum (hu:=hu)]
  refine sum_congr fun j => ?_
  rw [entry_actZ,entry_actZ,←scalar_mul];rfl
set_option maxHeartbeats 580000 in
lemma actZ_natural {X Y:C.Obj} (f:(HX.Hom X Y)) (A:D.MatZ I J) :
    (f.pow I).comp (actZ h X A)=(actZ h Y A).comp (f.pow J):=by
  refine entry_ext (hA:=legal_fun fun P _ _=>legal_auto X P) fun i j => ?_
  rw [entry_pow_comp,entry_comp_pow,entry_actZ,entry_actZ,scalar_natural]
set_option maxHeartbeats 580000 in
@[simp] theorem eval_actZ_pick_comp (p:I→J) (hp:Legal p) (i:I) :
    (eval _ i).comp (actZ h X (MatZ.pick D p hp))=eval _ (p i):=by
  refine pi_left_ext (hA:=legal_fun fun P _ _=>legal_auto X P) fun j => ?_
  rw [comp_assoc]
  change entry _ _ _=_
  rw [entry_actZ,MatZ.pick_entry]
  classical
  apply Hom.ext;intro x
  simp (disch:=(first | assumption | exact byPlot _)) [eval_single]
  split <;> simp [show Integer.widen h 0=0 from rfl,show Integer.widen h 1=1 from rfl]
@[simp] theorem eval_actZ_pick (p:I→J) (hp:Legal p) (x:(X.pow J).El s) (i:I) :
    (actZ h X (MatZ.pick D p hp) x).eval i=x.eval (p i):=by
  have e:=eval_actZ_pick_comp h X p hp i
  simpa [-eval_actZ_pick_comp] using congrArg (fun a:(HX.Hom _ X)=>a x) e
set_option maxHeartbeats 580000 in
@[simp] theorem actZ_id:actZ h X (MatZ.id D I)=id _:=by apply Hom.ext;intro x;apply Obj.El.pi_ext;intro i;simp [MatZ.id]
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX.Spell
variable {G:Scale} {kx:Sig G} {C:HX G kx} {I J:NSA.Obj.{0}}
variable {X Y:C.Obj}
def sub {f g:HX.Hom X Y} (p:Spell f) (q:Spell g):Spell (f-g) :=
  (p.add q.neg).move (sub_eq_add_neg _ _).symm
def sum [G.Small I] {f:I→HX.Hom X Y} (p:∀ i,Spell (f i)) (hp:Legal p) :
    Spell (Hom.sum f) :=
  (codiag I Y).comp (pi p (legalK Y) hp)
open Knobs.Coherent
private lemma plotSum {P:Probe} {R:P→NSA.Obj.{0}} [m:∀ t,G.Small (R t)]
    {f:∀ t,R t→HX.Hom X Y} {p:∀ t i,Spell (f t i)}
    (hr:Plot R) (hp:Plot p):Plot (fun t=>sum (p t) (hp.legal t)):=by
  have a:=legal_auto X.wire P
  have b:=legal_auto Y.wire P
  have z:=plot_proof (fun t=>letI:=m t;kx.arity (I:=R t))
  have w:Plot (fun t=>fun _:R t=>Y.wire):=plot_fun fun T _ _ _=>legal_auto _ T
  have kn:=((Knobs.Coherent.legal_pi.map hr).app z).app w
  have co:=((Knobs.legal_codiag.map hr).app z).app b
  exact ((((Knobs.Coherent.legal_comp.map a).app kn).app b).app co).app
    (((((Knobs.Coherent.legal_tuple.map a).app hr).app z).app w).app
      (plot_fun fun _ r _ hi=>plot_val ((hp.reindex r).app hi)))
def copies (X:C.Obj) (n:fixed ℕ) [G.Small (HFin n)]:Spell (Hom.copies X n) :=
  sum (fun _ => .id X) (legalK _)
def scalar (X:C.Obj) (a:G.Integer):Spell (Hom.scalar X a) :=
  (copies X a.pos).sub (copies X (Scale.Integer.pos (-a)))
private lemma plotCopies {P:Probe} {n:P→fixed ℕ} [∀ t,G.Small (HFin (n t))]
    (X:C.Obj) (hn:Plot n):Plot (fun t=>copies X (n t)):=by
  have h:Plot (fun t=>HFin (n t)):=Transfer.Prog.plot_readType _ _
    (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty P) hn)
  exact plotSum (X:=X) (Y:=X) (f:=fun t (_:HFin (n t))=>Hom.id X)
    (p:=fun _ _=>Spell.id X) h (plot_fun fun T _ _ _=>legal_auto _ T)
private lemma plotScalar {P:Probe} (X:C.Obj) {a:P→G.Integer} (ha:Plot a) :
    Plot (fun t=>scalar X (a t)):=by
  have w:=legal_auto X.wire P
  have c:=plot_val (plotCopies X (Scale.Integer.legal_pos.map ha))
  have d:=plot_val (plotCopies X (Scale.Integer.legal_pos.map (Scale.Integer.legal_neg.map ha)))
  exact (((Knobs.Coherent.legal_hadd.map w).app w).app c).app
    (((Knobs.Coherent.legal_neg.map w).app w).app d)
def actZ [G.Small I] [G.Small J] {D:Scale} (h:D≤G) (X:C.Obj) [D.Small I] [D.Small J]
    (F:D.MatZ I J):Spell (Hom.actZ h X F):=by
  let p (i:I) (j:J):=(scalar X ((F i j).widen h)).comp (eval (fun _:J=>X) j)
  have hp:Legal p:=by
    refine legal_fun fun _ _ hi=>plot_fun fun T r _ hj => ?_
    have w:=legal_auto X.wire T
    have t:=plot_val (plotScalar X (((Scale.Integer.legal_widen T).app
      (plot_proof (fun _:T=>h))).app (((F.legal T).app (hi.reindex r)).app hj)))
    have e:=plot_val ((((legal_eval T).app (legal_auto J T)).app
      (plot_proof (fun _=>(inferInstance:G.Small J)))).app (legalK X T) |>.app hj)
    exact ((((Knobs.Coherent.legal_comp.map (legal_auto (X.pow J).wire T)).app w).app w).app t).app e
  refine pi (fun i=>sum (p i) (hp.app (legal_auto i))) (legalK X) ?_
  refine legal_fun fun T x hx => ?_
  haveI:∀ _:T,G.Small J:=fun _=>inferInstance
  exact plotSum (R:=fun _:T=>J) (X:=X.pow J) (Y:=X)
    (f:=fun t j=>(Hom.scalar X ((F (x t) j).widen h)).comp (Hom.eval (fun _:J=>X) j))
    (p:=fun t=>p (x t)) (legal_auto J T) (hp.map hx)
end OAI.NumberTheory.RankCircuits.HX.Spell
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense
omit [G.Small I] in
private lemma rankDF {p:I→HX.Hom X Y} (hp:Legal p) :
    Legal fun i=>(p i).rank :=
  legal_fun fun T _ h=>(((Hom.legal_rank T).app (legal_auto X T)).app (legal_auto Y T)).app (hp.map h)
omit [G.Small I] in
private lemma affDF {p q:I→HX.Hom X Y} {a:I→G.Integer}
    (hp:Legal p) (ha:Legal a) (hq:Legal q) :
    Legal fun i=>p i+a i•q i :=
  legal_fun fun T _ h=>((((Hom.legal_add T).app (legal_auto X T)).app (legal_auto Y T)).app (hp.map h)).app
    (((((legal_hsmul T).app (legal_auto X T)).app (legal_auto Y T)).app (ha.map h)).app (hq.map h))
private lemma linDF (u v:HX.Hom X Y) {a:I→G.Integer} (ha:Legal a) :
    Legal fun i=>u+a i•v:=affDF (legalK u) ha (legalK v)
private lemma evDF (v:HX.Hom X Y) (x:(X.pow I).El s) :
    Legal fun i=>v (x.eval i) :=
  legal_fun fun T _ h=>((((@Hom.legal_apply G κ C s T).app (legal_auto X T)).app (legal_auto Y T)).app
    (legal_auto v T)).app ((((El.legal_eval T).app (legal_auto I T)).app
      (plot_proof fun _ => ‹G.Small I›)).app ((legalK (X:=I.El) X) T) |>.app (legal_auto x T) |>.app h)
lemma rank_pair (f:(HX.Hom X Y)) (g:(HX.Hom X Z)) :
    (f.pair g).rank=f.rank+(g.image f.ker).dim:=by
  have h:=(f.pair g).dim_ker_add_range
  rw [show (f.pair g).ker=f.ker⊓g.ker by apply Sub.ext;intro x;simp] at h
  unfold Hom.rank
  linarith only [h,f.dim_ker_add_range,g.dim_inf_ker_add_image f.ker]
lemma range_copair (f:(HX.Hom X Z)) (g:(HX.Hom Y Z)) :
    (f.copair g).range=f.range⊔g.range:=by
  apply Sub.ext;intro z
  simp only [Sub.mem_sup,Hom.mem_range]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,by rw [Hom.copair_apply]⟩
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    exact ⟨x.pair y,by simp⟩
lemma rank_block (f:I→((HX.Hom X Y))) (lf:Legal f:=by exact byPlot _) :
    (Hom.block f).rank=Scale.sum (fun i=>(f i).rank):=by
  unfold Hom.rank
  have lrange:Legal fun i=>(f i).range :=
    legal_fun fun T _ h=>(((Hom.legal_range T).app (legal_auto X T)).app (legal_auto Y T)).app (lf.map h)
  rw [Hom.range_block (legalK X) (legalK Y) lf,Sub.dim_pi (fun i=>(f i).range)]
  all_goals first | assumption | exact legalK _
lemma rank_pow (f:(HX.Hom X Y)) (I:NSA.Obj.{0}) [G.Small I] :
    (f.pow I).rank=G.res (hcard I)*f.rank:=by
  rw [Hom.pow,rank_block (fun _:I=>f),Scale.sum_const]
lemma rank_kernel {f:(HX.Hom X Y)} {g:(HX.Hom X Z)} (h:f.ker≤g.ker):g.rank≤f.rank:=by
  unfold Hom.rank
  linarith only [Sub.dim_mono h,g.dim_ker_add_range,f.dim_ker_add_range]
def rows (p:I→((HX.Hom X Y))) (v:(HX.Hom X Y)) :
    (HX.Hom (X.pow I) ((HX.Obj.prod (Y.pow I) Y))) :=
  (Hom.block p).pair (Hom.copi (fun _=>v))
def cols (p:J→((HX.Hom X Y))) (v:(HX.Hom X Y)) :
    (HX.Hom (((HX.Obj.prod (X.pow J) X))) (Y.pow J)) :=
  (Hom.block p).copair (Hom.pi (fun _=>v))
lemma split_capacity
    (p:I→((HX.Hom X Y))) (q:J→((HX.Hom X Y))) (v:(HX.Hom X Y))
    (compat:∀ i j,v.image (p i).ker≤(q j).range)
    (lp:Legal p:=by exact byPlot _) (lq:Legal q:=by exact byPlot _) :
    (rows p v).rank+(cols q v).rank ≤
      Scale.sum (fun i=>(p i).rank)+Scale.sum (fun j=>(q j).rank)+v.rank:=by
  let W:=(Hom.copi (fun _:I=>v)).image (Hom.block p).ker
  rw [rows,rank_pair,←rank_block p,←rank_block q,cols]
  let copy:=Hom.pi (fun _:J=>Hom.id Y)
  have sub {Z:Y.Sub} (hz:∀ i,v.image (p i).ker≤Z):W≤Z:=by
    rw [Sub.le_iff]
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp hy
    have lk:Legal fun i=>(p i).ker :=
      legal_fun fun T _ h=>(((Hom.legal_ker T).app (legal_auto X T)).app (legal_auto Y T)).app (lp.map h)
    rw [Hom.ker_block (legalK X) (legalK Y) lp,Sub.mem_pi (legalK X) lk] at hx
    rw [Hom.copi_apply (legalK X) (legalK v)]
    exact Z.sum_mem (fun i=>hz i (Hom.mem_image.mpr ⟨_,hx i,rfl⟩)) (evDF v x)
  have h₁:W≤v.range:=sub fun i=>v.image_mono le_top
  have h₂:copy.image W≤(Hom.block q).range:=by
    rw [Hom.range_block (legalK X) (legalK Y) lq,Sub.le_iff]
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp hy
    have lrange:Legal fun i=>(q i).range :=
      legal_fun fun T _ h=>(((Hom.legal_range T).app (legal_auto X T)).app (legal_auto Y T)).app (lq.map h)
    rw [Sub.mem_pi (legalK Y) lrange]
    intro j
    simpa (disch:=(first | assumption | exact legalK _)) [copy] using sub (fun i=>compat i j) hx
  have h₃:W.dim+(copy.image v.range).dim≤(copy.image W).dim+v.range.dim:=by
    linarith only [copy.dim_inf_ker_add_image W,copy.dim_inf_ker_add_image v.range,
      Sub.dim_mono (inf_le_inf_right copy.ker h₁)]
  change _+W.dim+_≤_
  unfold Hom.rank
  rw [range_copair,
    show Hom.pi (fun _:J=>v)=copy.comp v by
      apply Hom.ext;intro x;apply El.pi_ext;intro i;simp (disch:=exact legalK _) [copy],
    show (copy.comp v).range=copy.image v.range from Hom.image_comp ..]
  linarith only [h₃,(Hom.block q).range.dim_inf_add_sup (copy.image v.range),
    Sub.dim_mono (le_inf h₂ (copy.image_mono h₁))]
lemma row_affine (p q:I→((HX.Hom X Y))) (u v:(HX.Hom X Y)) (a:G.Integer)
    (lp:Legal p:=by exact byPlot _) (lq:Legal q:=by exact byPlot _) :
    rows (fun i=>p i+a•q i) (u+a•v)=rows p u+a•rows q v:=by
  have h:=affDF lp (legalK a) lq
  refine Hom.pi_left_ext ?_ (legalK X)
  intro i
  apply Hom.ext;intro x
  apply El.ext
  · simp (disch:=(first | assumption | exact legalK _)) [rows]
  · simp (disch:=(first | assumption | exact legalK _)) [rows]
lemma col_affine (p q:J→((HX.Hom X Y))) (u v:(HX.Hom X Y)) (a:G.Integer)
    (lp:Legal p:=by exact byPlot _) (lq:Legal q:=by exact byPlot _) :
    cols (fun i=>p i+a•q i) (u+a•v)=cols p u+a•cols q v:=by
  have h:=affDF lp (legalK a) lq
  apply Hom.ext;intro x;apply El.pi_ext;intro j
  simp (disch:=(first | assumption | exact legalK _)) [cols,smul_add]
  abel
lemma rank_affine [Flat Y] [Nonempty I] (A B:(HX.Hom X Y)) (t:I→G.Integer)
    (p:I→((HX.Hom X Y))) (hp:∀ i,p i=A+t i•B) (ht:Function.Injective t)
    (lp:Legal p:=by exact byPlot _) :
    (G.res (hcard I)-1)*A.rank≤Scale.sum (fun i=>(p i).rank) ∧
    (G.res (hcard I)-1)*B.rank≤Scale.sum (fun i=>(p i).rank):=by
  let T i:=Hom.scalar Y (t i)
  have h₀:∀ i W,(T i).image W≤W:=fun i W =>
    Hom.image_le_iff.mpr fun _=>smul_mem _
  have h₁:∀ i j,i≠j→(T i - T j).Injective:=by
    intro i j h
    unfold T
    rw [← Hom.scalar_sub]
    exact Flat.inj (sub_ne_zero.mpr (ht.ne h))
  have he:∀ i,p i=A+(T i).comp B:=hp
  constructor
  · have h:=Pencil.eval ⊤ ⊥ A B T h₀ h₁ p he 0 0 (by
      intro s _ W
      refine le_of_eq (Sub.leak_eq_zero.mpr ?_)
      rw [Hom.image_le_iff];intro;simp)
    simpa [Hom.rank,show Hom.comp (0:(HX.Hom Y Y)) B=0 by apply Hom.ext;intro x;simp] using h
  · have h:=Pencil.leading ⊤ ⊥ B p (Pencil.diff_affine _ _ _ _ _ _ he h₀ h₁)
    simpa [Hom.rank] using h
lemma split_affine [Flat Y] (u v:(HX.Hom X Y)) (r:I→G.Integer) (c:J→G.Integer)
    (disj:∀ i j,r i≠c j) (z:G.R)
    (a:∀ i,(u+r i•v).rank≤z)
    (b:∀ j,(u+c j•v).rank≤z) (d:v.rank≤z)
    (lr:Legal r:=by exact byPlot _) (lc:Legal c:=by exact byPlot _) :
    (rows (fun i=>u+r i•v) v).rank+(cols (fun j=>u+c j•v) v).rank ≤
      (G.res (hcard I)+G.res (hcard J)+1)*z:=by
  have hr:=linDF u v lr
  have hc:=linDF u v lc
  refine (split_capacity _ _ v ?_ hr hc).trans ?_
  · intro i j
    rw [Hom.image_le_iff]
    intro x hx
    apply Flat.unsmul_mem (sub_ne_zero.mpr (disj i j).symm)
    refine Hom.mem_range.mpr ⟨x,?_⟩
    have h:=Hom.mem_ker.mp hx
    simp [sub_smul] at h ⊢
    rw [eq_neg_of_add_eq_zero_left h]
    abel
  · rw [add_mul,add_mul,one_mul,← Scale.sum_const,← Scale.sum_const]
    exact add_le_add (add_le_add
      (Scale.sum_mono (rankDF hr) (legalK z) a)
      (Scale.sum_mono (rankDF hc) (legalK z) b)) d
lemma shuffle (a b:G.Integer) (u p v q:(HX.Hom X Y)) :
    u+a•p+b•(v+a•q)=u+b•v+a•(p+b•q):=by
  rw [smul_add,smul_add,smul_comm b]
  abel
lemma compress {K:NSA.Obj.{0}} [G.Small K] [Nonempty K] [Flat Y]
    (u v p q:(HX.Hom X Y)) (r:I→G.Integer) (c:J→G.Integer)
    (disj:∀ i j,r i≠c j) (t:K→G.Integer) (ht:Function.Injective t)
    (z:G.R)
    (a:∀ k i,(u+t k•p+r i•(v+t k•q)).rank≤z)
    (b:∀ k j,(u+t k•p+c j•(v+t k•q)).rank≤z)
    (d:∀ k,(v+t k•q).rank≤z)
    (lr:Legal r:=by exact byPlot _) (lc:Legal c:=by exact byPlot _) (lt:Legal t:=by exact byPlot _) :
    (G.res (hcard K)-1) *
      ((rows (fun i=>u+r i•v) v).rank+(cols (fun j=>p+c j•q) q).rank) ≤
      G.res (hcard K)*((G.res (hcard I)+G.res (hcard J)+1)*z):=by
  let row (u v:(HX.Hom X Y)):=rows (fun i=>u+r i•v) v
  let col (u v:(HX.Hom X Y)):=cols (fun j=>u+c j•v) v
  have:Flat ((HX.Obj.prod (Y.pow I) Y)):=Flat.instProd
  have hr':=linDF (row u v) (row p q) lt
  have hc':=linDF (col u v) (col p q) lt
  have hr:=(rank_affine (row u v) (row p q) t _ (fun _=>rfl) ht hr').1
  have hc:=(rank_affine (col u v) (col p q) t _ (fun _=>rfl) ht hc').2
  rw [mul_add]
  refine (add_le_add hr hc).trans ?_
  rw [←Scale.sum_const,←Scale.sum_add (rankDF hr') (rankDF hc')]
  · refine Scale.sum_mono (legal_fun fun T _ h=>((Scale.legal_add T).app ((rankDF hr').map h)).app ((rankDF hc').map h))
      (legalK _) fun k => ?_
    dsimp [row,col]
    rw [← row_affine _ _ _ _ (t k) (linDF u v lr) (linDF p q lr),
        ← col_affine _ _ _ _ (t k) (linDF u v lc) (linDF p q lc)]
    have h:=split_affine (u+t k•p) (v+t k•q) r c disj z
      (a k) (b k) (d k)
    simp only [shuffle (t k) _ u p v q] at h
    exact h
end Dense
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense
private lemma singleVecDF (x:Y.El s) :
    Legal (fun i:I=>Hom.single (fun _=>Y) i x) :=
  legal_fun fun T _ h =>
    (((Hom.legal_apply T).app (legal_auto Y T)).app (legal_auto (Y.pow I) T) |>.app
      ((((Hom.legal_single T).app (legal_auto I T)).app (plot_proof fun _ => ‹G.Small I›)).app
         (legalK (X:=I.El) Y T) |>.app h)).app (legal_auto x T)
omit [G.Small J] in
private lemma vanishing [Flat Y] (r:I→G.Integer) (hr:Function.Injective r)
    (τ:I→J) (a:J) (cover:∀ j,j=a ∨ ∃ i,j=τ i)
    (f:I→J→Y.El ⊤)
    (P:∀ i k,f i a+(r i - r k)•f i (τ k)=0)
    (Q:∀ k,(El.sum fun i=>f i (τ k))=0) :
    ∀ i j,f i j=0:=by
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
lemma row_recovery [Flat Y] (A:(HX.Hom X (Y.pow J))) (u v:(HX.Hom X (Y.pow I)))
    (r:I→G.Integer) (hr:Function.Injective r)
    (τ:I→J) (a:J) (cover:∀ j,j=a ∨ ∃ i,j=τ i)
    (hu:∀ x:X.El ⊤, ∀ i,(u x).eval i=(A x).eval a - r i•(A x).eval (τ i))
    (hv:∀ x:X.El ⊤, ∀ i,(v x).eval i=(A x).eval (τ i))
    (lr:Legal r:=by exact byPlot _) :
    G.res (hcard I)*A.rank≤(rows (fun i=>u+r i•v) v).rank:=by
  rw [← rank_pow]
  apply rank_kernel
  rw [Sub.le_iff]
  intro x hx
  rw [Hom.mem_ker,rows,Hom.pair_apply] at hx
  have hl:=linDF u v lr
  have hf:=congrArg El.fst hx
  have hg:=congrArg El.snd hx
  have P (i k) :
      (A (x.eval i)).eval a+(r i - r k)•(A (x.eval i)).eval (τ k)=0:=by
    rw [sub_smul, ← add_sub_assoc,add_sub_right_comm]
    simpa (disch:=(first | assumption | exact legalK _)) [hu,hv] using congrArg (fun z=>(z.eval i).eval k) hf
  have Q (k):(El.sum fun i=>(A (x.eval i)).eval (τ k))=0:=by
    have hvx:=evDF v x
    simpa (disch:=(first | assumption | exact legalK _)) [Hom.copi_apply,El.eval_sum,hv] using congrArg (·.eval k) hg
  rw [Hom.mem_ker]
  apply El.pi_ext;intro i;apply El.pi_ext;intro j
  simpa (disch:=exact legalK _) using vanishing r hr τ a cover _ P Q i j
open Hom (single)
lemma col_recovery [Flat Y] (A:(HX.Hom (X.pow J) Y)) (u v:(HX.Hom (X.pow I) Y))
    (r:I→G.Integer) (hr:Function.Injective r)
    (τ:I→J) (a:J) (cover:∀ j,j=a ∨ ∃ i,j=τ i)
    (hu:∀ x:X.El ⊤, ∀ i,
      u (single (fun _=>X) i x) =
      A (single (fun _=>X) a x) - r i•A (single (fun _=>X) (τ i) x))
    (hv:∀ x:X.El ⊤, ∀ i,
      v (single (fun _=>X) i x)=A (single (fun _=>X) (τ i) x))
    (lr:Legal r:=by exact byPlot _) :
    G.res (hcard I)*A.rank≤(cols (fun i=>u+r i•v) v).rank:=by
  rw [← rank_pow]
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
    rw [← C₀.range.proj_eq_zero, ← Hom.comp_apply]
    simpa only [Hom.zero_apply] using Hom.congr h x
  have hl:=linDF u v lr
  refine Hom.pi_left_ext ?_ (legalK (X.pow J))
  intro i
  refine Hom.pi_left_ext ?_ (legalK X)
  intro j
  apply Hom.ext;intro x
  let f i j:=π (single (fun _=>Y) i (A (single (fun _=>X) j x)))
  have P (i k):f i a+(r i - r k)•f i (τ k)=0:=by
    rw [sub_smul, ← add_sub_assoc,add_sub_right_comm]
    have hh:=kill
      ((single (fun _=>X.pow I) i (single (fun _=>X) k x)).pair 0)
    simp (disch:=(first | assumption | exact legalK _)) [C₀,cols,hu,hv] at hh
    let y (j:J):(Y.pow I).El ⊤ := single (fun _=>Y) i (A (single (fun _=>X) j x))
    change π (y a - r k•y (τ k)+r i•y (τ k))=0 at hh
    rw [Hom.apply_add π,Hom.apply_sub π,map_smul _ π,map_smul _ π] at hh
    exact hh
  have Q (k):(El.sum fun i=>f i (τ k))=0:=by
    unfold f
    rw [← Hom.apply_sum π (singleVecDF (I:=I) (A (single (fun _=>X) (τ k) x))),
      El.sum_single (legalK Y) (legalK _)]
    have h:=kill (El.pair 0 (single (fun _=>X) k x))
    simp (disch:=(first | assumption | exact legalK _)) [C₀,cols] at h
    refine (congrArg (fun z:(Y.pow I).El ⊤ => π z) ?_).trans h
    apply El.pi_ext;intro l
    simp (disch:=(first | assumption | exact legalK _)) [hv]
  simpa (disch:=exact legalK _) using vanishing r hr τ a cover f P Q i j
variable {K:NSA.Obj.{0}} [G.Small K]
lemma row_cost [Flat Y]
    (A:(HX.Hom (X.pow K) (Y.pow J))) (u v:(HX.Hom (X.pow K) (Y.pow I)))
    (r:I→G.Integer) (hr:Function.Injective r)
    (τ:I→J) (a:J) (cover:∀ j,j=a ∨ ∃ i,j=τ i)
    (hu:∀ i k,u.entry i k=A.entry a k - r i•A.entry (τ i) k)
    (hv:∀ i k,v.entry i k=A.entry (τ i) k)
    (lr:Legal r:=by exact byPlot _) :
    G.res (hcard I)*A.rank≤(rows (fun i=>u+r i•v) v).rank:=by
  refine row_recovery A u v r hr τ a cover ?_ ?_
  · intro x i
    have h:(Hom.eval _ i).comp u =
        (Hom.eval _ a).comp A - r i•(Hom.eval _ (τ i)).comp A:=by
      refine Hom.pi_left_ext (fun k => ?_) (legalK X)
      apply Hom.ext;intro y
      simpa [Hom.entry_apply] using Hom.congr (hu i k) y
    simpa using Hom.congr h x
  · intro x i
    rw [Hom.eval_eq (hA:=legalK X) (hB:=legalK Y),Hom.eval_eq A (hA:=legalK X) (hB:=legalK Y)]
    simp [hv]
lemma col_cost [Flat Y]
    (A:(HX.Hom (X.pow J) (Y.pow K))) (u v:(HX.Hom (X.pow I) (Y.pow K)))
    (r:I→G.Integer) (hr:Function.Injective r)
    (τ:I→J) (a:J) (cover:∀ j,j=a ∨ ∃ i,j=τ i)
    (hu:∀ i k,u.entry k i=A.entry k a - r i•A.entry k (τ i))
    (hv:∀ i k,v.entry k i=A.entry k (τ i))
    (lr:Legal r:=by exact byPlot _) :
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
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense
lemma rank_left (f:(HX.Hom Y Z)) (g:(HX.Hom X Y)) :
    (f.comp g).rank≤f.rank:=by
  unfold Hom.rank Hom.range
  rw [Hom.image_comp]
  exact Sub.dim_mono (f.image_mono le_top)
lemma rank_right (f:(HX.Hom Y Z)) (g:(HX.Hom X Y)) :
    (f.comp g).rank≤g.rank:=by
  unfold Hom.rank Hom.range
  rw [Hom.image_comp]
  exact f.dim_image_le _
lemma rank_entry (f:(HX.Hom (X.pow J) (Y.pow I))) (i j) :
    (f.entry i j).rank≤f.rank :=
  (rank_right _ _).trans (rank_left ..)
lemma recover_two {W:C.Obj} (A:(HX.Hom X Y)) (B:(HX.Hom Z W))
    (pre:Bool→((HX.Hom X Z))) (post:Bool→((HX.Hom W Y)))
    (recover:∀ a b,(post a).comp (B.comp (pre b))=if a=b then A else 0) :
    A.rank+A.rank≤B.rank:=by
  let read:=(post false).pair (post true)
  have h:A.range.prod A.range≤(read.comp B).range:=by
    rw [Sub.le_iff]
    intro y hy
    obtain ⟨x,hx⟩:=Hom.mem_range.mp (Sub.mem_prod.mp hy).1
    obtain ⟨t,ht⟩:=Hom.mem_range.mp (Sub.mem_prod.mp hy).2
    have eqn a b (x:X.El ⊤) :
        post a (B (pre b x))=(if a=b then A else (0:(HX.Hom X Y))) x:=by
      rw [← recover];simp
    exact Hom.mem_range.mpr
      ⟨pre false x+pre true t,by apply El.ext <;> simp [read,eqn,hx,ht]⟩
  refine le_trans ?_ (rank_right read B)
  unfold Hom.rank
  rw [← Sub.dim_prod]
  exact Sub.dim_mono h
def twin (f:Bool→Bool→((HX.Hom X Y)))
    (inlet:Bool→((HX.Hom X X))) (outlet:Bool→((HX.Hom Y Y))):(HX.Hom X Y) :=
  let g r:=(outlet r).comp
    ((f r false).comp (inlet false)+(f r true).comp (inlet true))
  g false+g true
open Hom (single eval)
omit [G.Small I] in
private lemma cmpDF {f:I→HX.Hom Y Z} {g:I→HX.Hom X Y}
    (hf:Legal f) (hg:Legal g):Legal fun i=>(f i).comp (g i) :=
  legal_fun fun T _ h=>(((((Hom.legal_comp T).app (legal_auto X T)).app (legal_auto Y T)).app
    (legal_auto Z T)).app (hf.map h)).app (hg.map h)
omit [G.Small I] in
private lemma addDF {f g:I→HX.Hom X Y}
    (hf:Legal f) (hg:Legal g):Legal fun i=>f i+g i :=
  legal_fun fun T _ h=>((((Hom.legal_add T).app (legal_auto X T)).app (legal_auto Y T)).app
    (hf.map h)).app (hg.map h)
lemma double_bit {H K:NSA.Obj.{0}} [G.Small H] [G.Small K]
    (A:(HX.Hom (X.pow J) (Y.pow I))) (B:(HX.Hom (X.pow K) (Y.pow H)))
    (r:Bool→I→H) (c:Bool→J→K)
    (inlet:Bool→Bool→((HX.Hom X X))) (outlet:Bool→Bool→((HX.Hom Y Y)))
    (recovery:∀ a b i j,
      twin (fun s t=>B.entry (r s i) (c t j)) (inlet b) (outlet a) =
      if a=b then A.entry i j else 0)
    (lr:∀ b,Legal (r b)) (lc:∀ b,Legal (c b)) :
    A.rank+A.rank≤B.rank:=by
  let pre b:(HX.Hom (X.pow J) (X.pow K)) :=
    Hom.copi fun j =>
      (single (fun _=>X) (c false j)).comp (inlet b false) +
      (single (fun _=>X) (c true j)).comp (inlet b true)
  let post a:(HX.Hom (Y.pow H) (Y.pow I)) :=
    Hom.pi fun i =>
      (outlet a false).comp (eval (fun _=>Y) (r false i)) +
      (outlet a true).comp (eval (fun _=>Y) (r true i))
  refine recover_two A B pre post ?_
  intro a b
  refine Hom.entry_ext (fun i j => ?_) (hA:=legalK X)
  have rc₀:=lr false
  have rc₁:=lr true
  have cc₀:=lc false
  have cc₁:=lc true
  apply Hom.ext;intro x
  rw [show (if a=b then A else 0).entry i j=(if a=b then A.entry i j else 0) by split <;> simp]
  rw [← recovery]
  have ls (e:Bool):Legal fun j:J=>single (fun _=>X) (c e j) :=
    legal_fun fun T _ h =>
      ((((Hom.legal_single T).app (legal_auto K T)).app (plot_proof fun _ => ‹G.Small K›)).app
         (legalK (X:=K.El) X T)).app ((lc e).map h)
  have le (e:Bool):Legal fun i:I=>eval (fun _=>Y) (r e i) :=
    legal_fun fun T _ h =>
      ((((Hom.legal_eval T).app (legal_auto H T)).app (plot_proof fun _ => ‹G.Small H›)).app
         (legalK (X:=H.El) Y T)).app ((lr e).map h)
  have hpre:=addDF (cmpDF (ls false) (legalK (inlet b false))) (cmpDF (ls true) (legalK (inlet b true)))
  have hpost:=addDF (cmpDF (legalK (outlet a false)) (le false)) (cmpDF (legalK (outlet a true)) (le true))
  simp (disch:=(first | assumption | exact legalK _)) [Hom.entry_apply,twin,pre,post]
  exact add_add_add_comm ..
end Dense
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
def Sends {G L} (_:Tune G L) (P Q:Prop):=P→Q
lemma Sends.atHigh {G L} (t:Tune G L) {P Q:Prop} (p:P) (s:Sends t P Q):Q:=s p
end OAI.NumberTheory.EllipticRank.Low
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX HX.Obj Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
abbrev Temp (I:NSA.Obj.{0}):=(Arr I (fixed ℝ))
variable {I:NSA.Obj.{0}}
def tempZero (I:NSA.Obj.{0}):Temp I :=
  (by refine (im (ad start I) _).pick ?_;exact (fun ρ x=>0))
open Classical in
def indicator (s:HFinset I) (c:(fixed ℝ):=1):Temp I :=
  (by refine (im (ad (ad (ad start I) s) c) _).pick ?_;exact (fun ρ i=>if i∈ρ.1.2 then ρ.2 else 0))
def spin (g:HPerm I) (v:Temp I):Temp I :=
  (by refine (im (ad (ad (ad start I) v) g) _).pick ?_;exact (fun ρ i=>ρ.1.2 (DFunLike.coe (Equiv.symm ρ.2) i)))
def sigma (v w:Temp I):(fixed ℝ) :=
  (by refine (im (ad (ad (ad start I) v) w) _).pick ?_;exact (fun ρ => @Real.sqrt (@HMul.hMul ℝ ℝ ℝ _ (@Real.log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by (exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)))))) (∑' (i:ρ.1.1.2),(ρ.1.2 i - ρ.2 i)^2))))
structure Cert (V:C.Obj) [HFinite I] (f:Scale) (rms:(fixed ℝ)) (n:(fixed ℕ)) (menu:Menu I) where
  flag:Temp I→Lane I n→V.Flag
  legal:Legal flag
  zero (l):flag (tempZero I) l=0
  box (v l):(flag v l).box rms
  law {v w:Temp I} {a:(fixed ℝ)}
      (mv:∀ i,f.Mod (v i)) (mw:∀ i,f.Mod (w i)) (ma:f.Mod a) :
    (AlmostEq f.v (((ravg fun l=>((flag v l).tail (flag w l) (G.res a))^2)/V.dim).val) (Normal.htail (sigma v w) a^2))
  cov {v:Temp I} (mv:∀ i,f.Mod (v i)) (g:HPerm I) :
    f.Tiny ((ravg fun l =>
      ((flag (spin g v) (relay (sew g) l)).d (flag v l))^2)/V.dim).val
  keep_pos (s g) (want:g∈menu) (k:Preserves g s) :
    f.Tiny ((ravg fun l =>
      ((flag (indicator s) (relay g l)).d (flag (indicator s) l))^2)/V.dim).val
  keep_neg (s g) (want:g∈menu) (k:Preserves g (oppSet s)) :
    f.Tiny ((ravg fun l =>
      ((flag (indicator s (-1)) (relay g l)).d (flag (indicator s (-1)) l))^2)/V.dim).val
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX ScaleSeq
abbrev accuracy:=QS 503000000
abbrev certRadius:=Q 508000000
abbrev lanes:=SlackN 690000000
variable {G:Scale} {κ:HX.Sig G} {E:HX G κ}
def Output (P:Recipient E):Prop :=
  ∀ (I:NSA.Obj.{0}) [HFinite I],accuracy.Mod (hcard I) →
  ∀ menu:Menu I,accuracy.Mod (hlog (HFinset.card menu+1)) →
    ∃ (V:E.Obj) (ok:V.Sub→Prop)
      (cert:Cert V accuracy certRadius lanes menu),
      P V ok∧0<V.dim ∧
      ∀ v l t,ok ((cert.flag v l).cut t)
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ}
structure Lab (C:HX G κ) where
  Ω:NSA.Obj.{0}
  [fin:HFinite Ω]
  [test:Testable Ω]
  [ne:Nonempty Ω]
  V:Ω→C.Obj
  legal_V:Legal V
  pos:0<ravg (fun w=>(V w).dim)
instance rinstba226a58:rankInstanceType (@Lab.fin) := @Lab.fin
instance rinst42254261:rankInstanceType (@Lab.test) := @Lab.test
instance rinstd572b5a3:rankInstanceType (@Lab.ne) := @Lab.ne
namespace Lab
variable (E:Lab C)
def mass:=ravg (fun w=>(E.V w).dim)
def mean (f:E.Ω→G.R):=ravg f/E.mass
lemma mass_pos:0<E.mass:=E.pos
lemma legal_mean:Legal E.mean:=by
  unfold mean
  simp only [div_eq_mul_inv]
  exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto E.Ω J)) (plot_proof fun i=>E.test)) (plot_proof fun i=>E.fin)) (plot_proof fun i=>E.ne)) ‹Plot x›)) (legal_auto (mass E)⁻¹ J)
structure Stat (a:G.R) (f:E.Ω→G.R):Prop where
  leg:Legal f
  eq:a=E.mean f
lemma stat_mean (f) (l:Legal f:=by exact byPlot _) :
    E.Stat (E.mean f) f:=⟨l,rfl⟩
lemma stat_const (a:G.R) :
    E.Stat a (fun w=>a*(E.V w).dim) :=
  ⟨by exact fun I=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Scale.legal_mul J) (legal_auto a J)) (Plot.app (legal_dim J) (Plot.app (E.legal_V J) ‹Plot x›)),by
    rw [mean,ravg_mul _ (legal_fun fun P x h=>(legal_dim P).app ((E.legal_V P).app h))]
    change a=a*E.mass/_
    rw [mul_div_cancel_right₀ _ E.mass_pos.ne']⟩
lemma stat_zero:E.Stat 0 (fun _=>0):=by
  simpa using E.stat_const 0
lemma stat_one:E.Stat 1 (fun w=>(E.V w).dim):=by simpa using E.stat_const 1
def Goal (_E:Lab C) (p:Prop) (q:_E.Ω→Prop):=(∀ w,q w)→p
variable {E} {a b:G.R} {f g:E.Ω→G.R}
lemma Stat.add (h:E.Stat a f) (k:E.Stat b g) :
    E.Stat (a+b) (fun w=>f w+g w):=by
  rcases h with ⟨l,rfl⟩
  rcases k with ⟨m,rfl⟩
  exact ⟨by exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Scale.legal_add J) (Plot.app (l J) ‹Plot x›)) (Plot.app (m J) ‹Plot x›),by unfold mean;rw [ravg_add l m,add_div]⟩
lemma Stat.sub (h:E.Stat a f) (k:E.Stat b g) :
    E.Stat (a-b) (fun w=>f w - g w):=by
  rcases h with ⟨l,rfl⟩
  rcases k with ⟨m,rfl⟩
  exact ⟨by exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (l J) ‹Plot x›)) (Plot.app (m J) ‹Plot x›),by unfold mean;rw [ravg_sub l m,sub_div]⟩
lemma Stat.mul (h:E.Stat a f) (x:G.R) :
    E.Stat (x*a) (fun w=>x*f w):=by
  rcases h with ⟨l,rfl⟩
  exact ⟨by exact fun I=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Scale.legal_mul J) (legal_auto x J)) (Plot.app (l J) ‹Plot x_1›),by unfold mean;rw [ravg_mul x l,mul_div_assoc]⟩
lemma Stat.neg (h:E.Stat a f):E.Stat (-a) (fun w => -f w):=by
  simpa using h.mul (-1)
lemma Stat.div (h:E.Stat a f) (x:G.R) :
    E.Stat (a/x) (fun w=>f w/x):=by
  simpa only [div_eq_inv_mul] using h.mul x⁻¹
lemma Stat.le (h:E.Stat a f) (k:E.Stat b g) :
    E.Goal (a≤b) (fun w=>f w≤g w):=by
  intro e
  rw [h.eq,k.eq]
  exact div_le_div_of_nonneg_right (ravg_mono h.leg k.leg e) E.mass_pos.le
lemma Stat.same (h:E.Stat a f) (k:E.Stat b g) :
    E.Goal (a=b) (fun w=>f w=g w) :=
  fun e=>by rw [h.eq,k.eq,funext e]
lemma Stat.abs (h:E.Stat a f) (k:E.Stat b g) :
    E.Goal (|a| ≤ b) (fun w => |f w| ≤ g w) :=
  fun e=>abs_le.mpr ⟨k.neg.le h (fun w=>(abs_le.mp (e w)).1),
    h.le k (fun w=>(abs_le.mp (e w)).2)⟩
def stat (E:Lab C) (f:E.Ω→G.R) (_:Legal f:=by exact byPlot _):G.R :=
  E.mean f
lemma eval_stat (l:Legal f):E.Stat (E.stat f l) f:=E.stat_mean f l
end Lab
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing.Env.Valid
variable {e:Env} (v:e.Valid)
include v
lemma ds:e.d*e.s≤(1:ℝ) :=
  le_trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith [v.d_lo]:1≤(e.d:ℝ)) (by decide:2≠(0:ℕ))) v.s_pos.le) v.s_hi
lemma s6:1000000*e.s≤1:=by
  apply le_trans _ v.s_hi
  exact mul_le_mul_of_nonneg_right (by nlinarith only [v.d_lo]) v.s_pos.le
lemma s1:e.s≤1:=by linarith only [v.s6]
lemma pow1 (n:ℕ):e.s^n≤1:=pow_le_one₀ v.s_pos.le v.s1
lemma pw {a b:ℕ} (h:b≤a):e.s^a≤e.s^b :=
  pow_le_pow_of_le_one v.s_pos.le v.s1 h
lemma coeff {a b:ℕ} (h:b<a) {c:ℝ} (hc:c≤1000000):c*e.s^a≤e.s^b:=by
  calc
    _≤1000000*e.s^(b+1):=mul_le_mul hc (v.pw h) (pow_pos v.s_pos _).le (by norm_num)
    _=(1000000*e.s)*e.s^b:=by rw [pow_succ];ring
    _≤1*e.s^b:=mul_le_mul_of_nonneg_right v.s6 (pow_pos v.s_pos _).le
    _=_:=one_mul _
set_option maxRecDepth 20000 in
lemma inv_bnd:1/e.s≤e.M:=by
  apply le_trans _ (v.z_lo.trans v.m_lo)
  have h:=one_div_le_one_div_of_le (pow_pos v.s_pos 1000) (v.pw (by decide:1≤1000))
  rw [pow_one] at h
  exact h
lemma M1:1≤e.M:=((le_div_iff₀ v.s_pos).mpr (by simpa using v.s1:(1:ℝ)*e.s≤1)).trans v.inv_bnd
set_option maxRecDepth 20000 in
lemma eps_small:e.eps*e.M^2≤e.s^20:=by
  apply (mul_le_mul_iff_left₀ (pow_pos v.M_pos 8)).mp
  rw [mul_assoc, ←pow_add]
  apply le_trans v.eps_hi
  have h:1/e.s^20≤e.M^8:=(one_div_le_one_div_of_le (pow_pos v.s_pos _) (v.pw (by decide:20≤1000))).trans
    ((v.z_lo.trans v.m_lo).trans (le_self_pow₀ v.M1 (by decide:8≠(0:ℕ))))
  rwa [mul_comm,← div_le_iff₀ (pow_pos v.s_pos 20)]
lemma eps1:e.eps≤1 :=
  (le_mul_of_one_le_right v.eps_pos.le (one_le_pow₀ v.M1 (n:=10))).trans v.eps_hi
lemma eps_bnd:e.eps*e.s^9≤e.s^4/4:=by
  have h:=v.coeff (by decide:4<9) (by norm_num:(4:ℝ)≤1000000)
  linarith only [h,mul_le_mul_of_nonneg_right v.eps1 (pow_pos v.s_pos 9).le]
lemma k_half {k:ℝ} (h : |k-1| ≤ e.eps*e.s^9):1/2≤k:=by
  linarith only [(abs_le.mp (h.trans v.eps_bnd)).1,v.pow1 4]
lemma k_pos {k:ℝ} (h : |k-1| ≤ e.eps*e.s^9):0<k :=
  lt_of_lt_of_le (by norm_num) (v.k_half h)
lemma narrow:e.eps*e.s^50≤e.eps*e.s^9 :=
  mul_le_mul_of_nonneg_left (v.pw (by decide)) v.eps_pos.le
lemma one_inv {n:ℕ}:1≤1/e.s^n:=by
  rw [le_div_iff₀ (pow_pos v.s_pos _),one_mul];exact v.pow1 n
lemma inv_div {n:ℕ} (hn:1<n) {c:ℝ} (hc:c≤1000000):c/e.s≤1/e.s^n:=by
  rw [div_le_div_iff₀ v.s_pos (pow_pos v.s_pos _),one_mul]
  simpa only [pow_one] using v.coeff hn hc
lemma d_inv:(e.d:ℝ)≤1/e.s:=(le_div_iff₀ v.s_pos).mpr v.ds
lemma inv3:2*(e.d:ℝ)≤1/e.s^3:=by
  apply le_trans (mul_le_mul_of_nonneg_left v.d_inv (by norm_num:(0:ℝ)≤2))
  rw [←mul_div_assoc,mul_one]
  exact v.inv_div (by decide) (by norm_num)
lemma inv_half:2≤1/e.s:=by
  rw [le_div_iff₀ v.s_pos]
  linarith only [v.s6,v.s_pos]
lemma center_bound {c z:ℝ} (hc : |c-z| ≤ 1/e.s)
    (hz:z≤e.M/e.s^10) (hz0:0≤z) : |c| ≤ 2*(e.M/e.s^10):=by
  have hm:e.M≤e.M/e.s^10:=(le_div_iff₀ (pow_pos v.s_pos 10)).mpr (mul_le_of_le_one_right v.M_pos.le (v.pow1 10))
  have h:=v.inv_bnd.trans hm
  rw [abs_le] at hc ⊢
  constructor <;> linarith only [hc,h,hz,hz0]
lemma small_center {k c z w:ℝ} (hk : |k-1| ≤ e.eps*e.s^9) (hc : |c-z| ≤ 1/e.s)
    (hz:z≤e.M/e.s^10) (hz0:0≤z) (hw:e.s^10/e.M≤w) :
    |(k-1)*c| ≤ e.s^4*w/4:=by
  have s:=v.s_pos
  have p:=v.eps_pos
  have m:=v.M_pos
  rw [abs_mul]
  apply (mul_le_mul hk (v.center_bound hc hz hz0) (abs_nonneg _) (by positivity)).trans
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (pow_pos s 4).le) (by norm_num:(0:ℝ)≤4))
  have hh:8*(e.eps*e.M^2)≤e.s^15 :=
    (mul_le_mul_of_nonneg_left v.eps_small (by norm_num:(0:ℝ)≤8)).trans (v.coeff (by decide) (by norm_num))
  field_simp
  linarith only [hh]
lemma small_tag {k c:ℝ} (hk : |k-1| ≤ e.eps*e.s^9) (hc : |c| ≤ e.d) :
    |(k-1)*c| ≤ e.s^4*e.eps/4:=by
  have s:=v.s_pos
  have p:=v.eps_pos
  rw [abs_mul]
  apply (mul_le_mul hk (hc.trans v.d_inv) (abs_nonneg _) (by positivity)).trans
  field_simp
  simpa only [pow_zero,mul_comm] using v.coeff (by decide:0<4) (by norm_num:(4:ℝ)≤1000000)
lemma thin_aux {k a c:ℝ} (hk : |k-1| ≤ e.eps*e.s^50)
    (ha : |a| ≤ e.eps*e.s^50) (hc : |c| ≤ 2/e.s) :
    |a - (k-1)*c| ≤ k*e.eps*e.s^30:=by
  have s:=v.s_pos
  have p:=v.eps_pos
  apply (abs_sub a ((k-1)*c)).trans
  rw [abs_mul]
  refine (add_le_add ha (mul_le_mul hk hc (abs_nonneg _) (by positivity))).trans ?_
  have g:1+2/e.s≤3/e.s:=by field_simp;linarith only [v.s1]
  have a1:e.eps*e.s^50*(1+2/e.s)≤(1/2:ℝ)*e.eps*e.s^30:=by
    apply (mul_le_mul_of_nonneg_left g (by positivity:0≤e.eps*e.s^50)).trans
    field_simp
    linarith only [v.coeff (by decide:0<19) (by norm_num:(6:ℝ)≤1000000)]
  have a2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (v.k_half (hk.trans v.narrow)) p.le) (pow_pos s 30).le
  linarith only [a1,a2]
lemma ball_aux {x c z w:ℝ} (hc : |c-z| ≤ 1/e.s)
    (hb : |x-c| ≤ (1-e.s^4)*w/2) (hw:w≤1/e.s) (hw0:0≤w) :
    |x-z| ≤ e.s⁻¹^10:=by
  have h:=(abs_sub_le x c z).trans (add_le_add hb hc)
  have hh:=v.inv_div (by decide:1<10) (by norm_num:(2:ℝ)≤1000000)
  rw [inv_pow, ←one_div]
  rw [show (2:ℝ)=1+1 by norm_num,add_div] at hh
  linarith only [h,hw,hh,mul_nonneg (pow_pos v.s_pos 4).le hw0,hw0]
lemma tag_aux {x t:ℝ} (ht : |t| ≤ 1/e.s^3)
    (ha : |x-t| ≤ (1-e.s^4)*e.eps/2) : |x| ≤ e.s⁻¹^10:=by
  have h:=(abs_sub_abs_le_abs_sub x t).trans ha
  have hh:2/e.s^3≤1/e.s^10:=by
    rw [div_le_div_iff₀ (pow_pos v.s_pos _) (pow_pos v.s_pos _),one_mul]
    exact v.coeff (by decide) (by norm_num)
  rw [inv_pow, ←one_div]
  rw [show (2:ℝ)=1+1 by norm_num,add_div] at hh
  linarith only [h,ht,hh,v.eps1,v.one_inv (n:=3),mul_nonneg (pow_pos v.s_pos 4).le v.eps_pos.le]
lemma mx {w:ℝ} (h:1/e.M≤w):0<w :=
  (one_div_pos.mpr v.M_pos).trans_le h
lemma decomp {a:ℝ} (lo:e.s≤a) (hi:a≤11)
    {z:ℝ} (lz:e.zmin≤z) (hz:z≤e.M) :
    e.s^10*e.zmin≤a*z∧a*z≤e.M/e.s^10:=by
  have s:=v.s_pos
  constructor
  · have h:e.s^10≤e.s:=by simpa only [pow_one] using v.pw (by decide:1≤10)
    exact mul_le_mul (h.trans lo) lz v.z_pos.le (s.le.trans lo)
  · apply (mul_le_mul hi hz (v.z_pos.le.trans lz) (by norm_num)).trans
    rw [le_div_iff₀ (pow_pos s _),mul_right_comm]
    exact mul_le_of_le_one_left v.M_pos.le (by simpa only [pow_zero] using v.coeff (by decide:0<10) (by norm_num:(11:ℝ)≤1000000))
lemma wd {a w:ℝ} (lo:e.s≤a) (hi:a≤11)
    (lw:1/e.M≤w) (hw:w≤1):e.s^10/e.M≤a*w∧a*w≤1/e.s:=by
  constructor
  · rw [div_eq_mul_one_div]
    have h:e.s^10≤e.s:=by simpa only [pow_one] using v.pw (by decide:1≤10)
    exact mul_le_mul (h.trans lo) lw (one_div_pos.mpr v.M_pos).le (v.s_pos.le.trans lo)
  · calc
      _≤11*1:=mul_le_mul hi hw (v.mx lw).le (by norm_num)
      _≤1/e.s:=(le_div_iff₀ v.s_pos).mpr (by linarith only [v.s6,v.s_pos])
end OAI.NumberTheory.EllipticRank.Housing.Env.Valid
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
open scoped Classical
variable {p:Stage}
abbrev Phase (p:Stage):=Fin p.half
abbrev Grid (s:Board p):=Pad p.e.d s.gridN
abbrev FloorPop (s:Board p):=Lane s×Phase p×Grid s
abbrev Node (p:Stage):=Σ s:Board p,FloorPop s
namespace Node
variable (x:Node p)
abbrev s:=x.1
abbrev lane:=x.2.1
abbrev tape:=x.lane.val
abbrev phase:=x.2.2.1
abbrev grid:=x.2.2.2
abbrev run (s:Board p) (l:Lane s) (k:Phase p) (g:Grid s):Node p :=
  ⟨s,l,k,g⟩
set_option maxRecDepth 4096 in
lemma on:On x.s x.tape:=x.lane.property
end Node
abbrev Share (p:Stage):=Σ x:Node p,Fin x.s.shares
abbrev Fork (p:Stage):=Σ j:Layer p,Fin j.echo
abbrev Batch (p:Stage):=Fork p×Fin p.copies
abbrev Slot (p:Stage):=(Fork p×Share p) ⊕ (Batch p×Node p)
def Slot.node:Slot p→Node p:=Sum.elim (fun u=>u.2.1) Prod.snd
def Slot.fork:Slot p→Fork p:=Sum.elim Prod.fst (fun u=>u.1.1)
def Slot.layer (t:Slot p):Layer p:=t.fork.1
abbrev hub (f:Fork p) (s:Share p):Slot p := .inl (f,s)
abbrev stageSlot (b:Batch p) (x:Node p):Slot p := .inr (b,x)
set_option maxRecDepth 4096 in
instance (s:Board p):Nonempty (Lane s) :=
  Fintype.card_pos_iff.mp (by rw [card_lane];exact s.lanes_pos)
set_option maxRecDepth 4096 in
instance:Nonempty (Node p):=⟨Node.run p.blank (Classical.ofNonempty) 0 0⟩
set_option maxRecDepth 4096 in
instance:Nonempty (Share p):=⟨⟨Classical.ofNonempty,0⟩⟩
set_option maxRecDepth 4096 in
instance:Nonempty (Fork p):=⟨⟨0,0⟩⟩
set_option maxRecDepth 4096 in
instance:Nonempty (Slot p):=by infer_instance
set_option maxRecDepth 4096 in
lemma card_sigma_le {ι:Type} [Fintype ι] {X:ι→Type} [∀ i,Fintype (X i)]
    (w:ℝ) (h:∀ i,(Fintype.card (X i):ℝ)≤w) :
    (Fintype.card (Σ i,X i):ℝ)≤Fintype.card ι*w:=by
  rw [Fintype.card_sigma,Nat.cast_sum]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)
set_option maxRecDepth 4096 in
lemma Stage.card_pad_le {n:ℕ} (h:(n:ℝ)≤1/p.e.s^10000) :
    (Fintype.card (Pad p.e.d n):ℝ)≤p.e.zmin:=by
  rw [card_pad,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) h _).trans p.grid_budget
namespace Stage
set_option maxRecDepth 4096 in
lemma Lz (p:Stage):p.L≤p.e.zmin:=by
  rw [p.zmin_exp]
  linarith only [Real.add_one_le_exp p.L]
set_option maxRecDepth 4096 in
lemma zBig (p:Stage):(2:ℝ)^40≤p.e.zmin:=p.Lbig.trans p.Lz
set_option maxRecDepth 4096 in
lemma zPay (p:Stage) {c:ℝ} {a b:ℕ} (hc:c≤2^40) (h:a<b) :
    c*p.e.zmin^a≤p.e.zmin^b:=by
  apply (mul_le_mul_of_nonneg_right (hc.trans p.zBig) (pow_pos p.zPos _).le).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ p.z1 h
set_option maxRecDepth 4096 in
lemma zMul (p:Stage) {x y:ℝ} {a b c:ℕ}
    (hx:x≤p.e.zmin^a) (hy:y≤p.e.zmin^b) (hy0:0≤y) (h:a+b≤c) :
    x*y≤p.e.zmin^c:=by
  apply (mul_le_mul hx hy hy0 (pow_pos p.zPos _).le).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ p.z1 h
set_option maxRecDepth 4096 in
lemma zPow1 (p:Stage) {x:ℝ} (h:x≤p.e.zmin):x≤p.e.zmin^1:=by simpa only [pow_one] using h
set_option maxRecDepth 4096 in
lemma copiesZ (p:Stage):(p.copies:ℝ)≤p.e.zmin^2 :=
  p.copies_rule.2.trans (by simpa only [pow_one] using p.zPay (by norm_num:(2:ℝ)≤2^40) (by decide:1<2))
set_option maxRecDepth 4096 in
lemma heightZ (p:Stage):(p.height:ℝ)≤p.e.zmin^2 :=
  p.height_rule.2.trans ((mul_le_mul_of_nonneg_left p.Lz (by norm_num)).trans
    (by simpa only [pow_one] using p.zPay (by norm_num:(17:ℝ)≤2^40) (by decide:1<2)))
set_option maxRecDepth 4096 in
lemma gridScale (s:Shape p):(s.gridN:ℝ)≤1/p.e.s^10000:=by
  apply s.grid_rule.2.trans
  rw [←mul_div_assoc,div_le_div_iff₀ (mul_pos p.meshPos s.P_pos) (pow_pos p.s_rule.1 _),one_mul,p.mesh_eq]
  exact (p.sPay (by linarith only [s.B_rule.2]) (by decide:500<10000)).trans
    (le_mul_of_one_le_right (pow_pos p.s_rule.1 _).le (by linarith only [s.P_rule.1]))
set_option maxRecDepth 4096 in
lemma sharesZ (s:Shape p):(s.shares:ℝ)≤p.e.zmin^3:=by
  apply s.shares_rule.2.trans
  have h:1 ≤ s.P^8:=one_le_pow₀ (by linarith only [s.P_rule.1])
  apply (mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg _) h) zero_le_two).trans
  exact (mul_le_mul_of_nonneg_left p.copiesZ zero_le_two).trans (p.zPay (by norm_num) (by decide))
set_option maxRecDepth 4096 in
lemma card_grid (s:Board p) :
    (Fintype.card (Grid s):ℝ)≤p.e.zmin :=
  card_pad_le (gridScale s.toShape)
set_option maxRecDepth 4096 in
lemma card_node (p:Stage) :
    (Fintype.card (Node p):ℝ)≤p.e.zmin^10:=by
  apply le_trans (card_sigma_le (p.e.zmin^5) (fun s => ?_)) (by
    have h:=p.card_board.2.trans ((pow_le_pow_right₀ p.A1 (by decide:2≤10000)).trans (p.gap_A.trans p.Lz))
    exact p.zMul (p.zPow1 h) le_rfl (pow_pos p.zPos _).le (by decide))
  rw [Fintype.card_prod,card_lane,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.cast_mul,Nat.cast_mul]
  have h:=p.zMul (p.zPow1 (p.half_le.trans p.Lz)) (p.zPow1 (card_grid s))
    (Nat.cast_nonneg _) (by decide:1+1≤2)
  exact p.zMul (p.zPow1 s.lanes_bound) h (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by decide)
set_option maxRecDepth 4096 in
lemma card_share (p:Stage) :
    (Fintype.card (Share p):ℝ)≤p.e.zmin^20:=by
  apply le_trans (card_sigma_le (p.e.zmin^3) (fun x => ?_)) (p.zMul p.card_node le_rfl (pow_pos p.zPos _).le (by decide))
  rw [Fintype.card_fin]
  exact sharesZ x.s.toShape
set_option maxRecDepth 4096 in
lemma card_fork (p:Stage) :
    (Fintype.card (Fork p):ℝ)≤p.e.zmin^400:=by
  refine le_trans (card_sigma_le (p.e.zmin^350) ?_) ?_
  · intro j
    rw [Fintype.card_fin]
    rw [j.echo_eq]
    have b:=pow_le_pow_left₀ (zero_le_one.trans j.lift_rule.1) j.lift_rule.2 8
    rw [←pow_mul] at b
    exact b.trans (pow_le_pow_right₀ p.z1 (by decide))
  · rw [Fintype.card_fin]
    exact p.zMul p.heightZ le_rfl (pow_pos p.zPos _).le (by decide)
set_option maxRecDepth 4096 in
lemma card_batch (p:Stage) :
    (Fintype.card (Batch p):ℝ)≤p.e.zmin^450:=by
  rw [Fintype.card_prod,Fintype.card_fin]
  rw [Nat.cast_mul]
  exact p.zMul p.card_fork p.copiesZ (Nat.cast_nonneg _) (by decide)
set_option maxRecDepth 4096 in
lemma card_slot (p:Stage) :
    (Fintype.card (Slot p):ℝ)≤p.e.zmin^500:=by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  have a:=p.zMul p.card_fork p.card_share (Nat.cast_nonneg _) (by decide:400+20≤460)
  have b:=p.zMul p.card_batch p.card_node (Nat.cast_nonneg _) (by decide:450+10≤460)
  linarith only [a,b,p.zPay (by norm_num:(2:ℝ)≤2^40) (by decide:460<500)]
end Stage
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank.Wind
def ballast {d:ℕ} (p:Momentum d):Point d:=fun i=>p (some (.inl i))
@[simp] theorem ballast_add {d:ℕ} (p q:Momentum d) :
    ballast (p+q)=ballast p+ballast q:=rfl
lemma continuous_ballast {d:ℕ} :
    Continuous (ballast (d:=d)):=by unfold ballast;fun_prop
namespace Frame
def radius (e:Env) (z:ℝ):=(1+e.s^500)*(Real.sqrt e.d*z)
structure Good (e:Env) (R:Rect e.d) (z:ℝ):Prop where
  z_lo:e.s^10*e.zmin≤z
  z_hi:z≤e.M/e.s^10
  c (i) : |R.c i - z| ≤ 1/e.s
  lo (i):e.s^10/e.M≤R.w i
  hi (i):R.w i≤1/e.s
structure Envelope (e:Env) (p:Momentum e.d) (R:Rect e.d) (t:Tags):Prop where
  vert : |p none| ≤ 1/e.s
  tags (i) : |p (some (.inr i)) - t i| ≤ (1 - e.s^4)*e.eps/2
  ball (i) : |ballast p i - R.c i| ≤ (1 - e.s^4)*R.w i/2
structure Wide (e:Env) (p:Momentum e.d) (R:Rect e.d) (t:Tags)
    : Prop extends Envelope e p R t where
  height : |p none - 1| ≤ e.eps*e.s^9
structure Thin (e:Env) (p:Momentum e.d) (R:Rect e.d) (t:Tags)
    : Prop extends Envelope e p R t where
  height : |p none - e.delta| ≤ e.eps*e.s^50
  strict (i) : |p (some (.inr i)) - t i| ≤ e.eps*e.s^50
variable {e:Env} {R:Rect e.d} {z:ℝ} {p:Momentum e.d} {t:Tags}
variable (v:e.Valid)
include v
lemma Good.width (h:Good e R z) (i):0<R.w i:=by (exact (div_pos (pow_pos v.s_pos 10) v.M_pos).trans_le (h.lo i))
lemma Good.center (h:Good e R z):(R.core e.margin).Mem R.c:=by
  intro i;simp only [Rect.core,sub_self,abs_zero];(exact div_nonneg (mul_nonneg (sub_nonneg.mpr (v.pow1 100)) (h.width v i).le) (by norm_num))
lemma dens (hz:0≤z) :
    Close (e.s^498) (Wind.dens (Axis e.d) (radius e z))
      (Wind.dens (Axis e.d) (Real.sqrt e.d*z)):=by
  apply dens_close v
  unfold radius
  (rw [add_mul,one_mul,add_sub_cancel_left,abs_of_nonneg];have u:=v.s_pos;positivity)
lemma radius_pos (hz:0<z):0<radius e z:=by
  unfold radius;(have d:=v.d_real_pos;have s:=v.s_pos;positivity)
lemma Envelope.radius_le (hp:Envelope e p R t) (h:Good e R z)
    (ht:∀ i, |t i| ≤ 1/e.s^3) :
    Wind.radius p≤radius e z:=by
  have hr:=radius_abs (p:=p) (z:=z) v (by (exact (mul_le_mul_of_nonneg_right (v.pw (by decide:10≤50)) v.z_pos.le).trans h.z_lo))
    (fun i=>by
      change |ballast p i - _| ≤ _
      (exact v.ball_aux (h.c i) (hp.ball i) (h.hi i) (h.width v i).le))
    (fun i=>by (exact v.tag_aux (ht i) (hp.tags i))) (by (rw [inv_pow,←one_div];exact hp.vert.trans (v.inv_div (by decide) (by norm_num))))
  unfold radius;grind
set_option maxRecDepth 12000 in
lemma shift {x c w k:ℝ} (hw:0≤w)
    (hx : |x-c| ≤ (1-e.s^4)*w/2)
    (hk : |k-1| ≤ e.eps*e.s^9)
    (hc : |(k-1)*c| ≤ e.s^4*w/4) :
    |x-k*c| ≤ k*((1-e.margin)*w/2):=by
  have:1-e.s^4/2≤k*(1-e.margin):=by
    have hk' : |k-1| ≤ e.s^4/4:=hk.trans (by (exact v.eps_bnd))
    have hm:e.margin≤e.s^4/4:=by (unfold Env.margin;linarith only [v.coeff (by decide:4<100) (by norm_num:(4:ℝ)≤1000000)])
    (simp only [abs_le] at *; nlinarith [hk',hm,v.margin_pos,show e.margin≤1 from by (exact v.pow1 100)])
  (simp only [abs_le] at *; constructor <;> nlinarith [hx,hc,this,hw])
def normal (p:Momentum e.d) (k:ℝ):Point e.d:=fun i=>ballast p i/k
omit v in
lemma normal_mem {k:ℝ} (hk:0<k) :
    R.Mem (normal p k) ↔ ∀ i, |ballast p i - k*R.c i| ≤ k*(R.w i/2):=by
  unfold Rect.Mem normal
  apply forall_congr';intro i
  rw [← mul_le_mul_iff_right₀ hk, ← abs_of_pos hk, ← abs_mul,
    abs_of_pos hk,mul_sub,mul_div_cancel₀ _ hk.ne']
lemma Envelope.normal_core (hp:Envelope e p R t) (h:Good e R z)
    {k:ℝ} (hk : |k - 1| ≤ e.eps*e.s^9) :
    (R.core e.margin).Mem (normal p k):=by
  rw [normal_mem (by (exact v.k_pos hk))]
  intro i
  exact shift (c:=R.c i) v (h.width v i).le (hp.ball i) hk (by (exact v.small_center hk (h.c i) h.z_hi ((mul_pos (pow_pos v.s_pos 10) v.z_pos).le.trans h.z_lo) (h.lo i)))
lemma Envelope.core (hp:Envelope e p R t) (h:Good e R z) :
    (R.core e.margin).Mem (ballast p):=by
  have he:normal p 1=ballast p:=by ext;simp [normal]
  rw [←he];exact hp.normal_core v h (by (rw [sub_self,abs_zero];exact mul_nonneg v.eps_pos.le (pow_pos v.s_pos _).le))
set_option maxRecDepth 12000 in
lemma Wide.cell (hp:Wide e p R t)
    {x:Cell e.d} (hx:GoodCell e x) (ht:x.tag=t)
    (hm:x.box.Mem (normal p (p none))) :
    p∈(cellSector e x).cone:=by
  subst t
  have pos:0<p none:=by (exact v.k_pos hp.height)
  rw [hx.cone v]
  refine ⟨pos.le,fun i => ?_,(normal_mem pos).mp hm⟩
  apply (shift v v.eps_pos.le (hp.tags i) hp.height
    (by (exact v.small_tag hp.height (hx.tag_bdd i)))).trans
  bound [pos,v.margin_pos,v.eps_pos]
omit v in
lemma Thin.pin (hp:Thin e p R t) (a:Tag) (ha : |t a| = 1) :
    |p (some (.inr a))*t a - 1| ≤ e.eps*e.s^50:=by
  (have q:t a*t a=1:=(by rw [←sq,←sq_abs,ha,one_pow]);rw [←q,←sub_mul,abs_mul,ha,mul_one];exact hp.strict a)
lemma Thin.brick (hp:Thin e p R t)
    {b:Brick e.d} (hb:GoodBrick e b) (ht:b.shift=t)
    (hm:b.box.Mem (normal p (b.travel p))) :
    p∈(brickSector e b).cone:=by
  subst t
  have hk : |b.travel p - 1| ≤ e.eps*e.s^50:=hp.pin b.active hb.step
  have pos:0<b.travel p:=by (exact v.k_pos (hk.trans v.narrow))
  rw [hb.cone v]
  refine ⟨pos.le, ?_,fun i => ?_,(normal_mem pos).mp hm⟩
  · rw [show p none - b.travel p*e.delta=(p none - e.delta) - (b.travel p - 1)*e.delta by ring]
    (have h : |e.delta| ≤ 2/e.s:=by
      rw [abs_of_pos v.delta_pos]
      exact (mul_le_one₀ v.eps1 (pow_pos v.s_pos 20).le (v.pow1 20)).trans (by field_simp [v.s_pos];linarith only [v.s1])
     apply (v.thin_aux hk hp.height h).trans
     unfold Env.delta
     exact le_of_eq (by ring))
  · rw [show p (some (.inr i)) - b.travel p*b.shift i =
      (p (some (.inr i)) - b.shift i) - (b.travel p - 1)*b.shift i by ring]
    (have h : |b.shift i| ≤ 2/e.s:=by
      apply (hb.shift_bdd i).trans
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left v.d_inv (by norm_num)
     apply (v.thin_aux hk (hp.strict i) h).trans
     exact mul_le_mul_of_nonneg_left (v.pw (by decide)) (mul_pos pos v.eps_pos).le)
end Frame
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
namespace Panel
variable {e:Env} {S:Stock e.d}
def tagH (A:Panel e S) (H:ℝ) (i:Tag):ℝ:=if i=0 then H else A.tag i
namespace Valid
variable {P:Piece S} {A:Panel e S} (ha:A.Valid P) (v:e.Valid)
include ha v
lemma t_pos:0<A.t:=v.s_pos.trans_le ha.t_lo
lemma z_pos:0<A.z:=v.z_pos.trans_le ha.z_lo
lemma w_pos (i):0<A.w i:=by (exact v.mx (ha.w_lo i))
lemma payload_pos:0<A.payload :=
  div_pos (Finset.prod_pos (fun i _=>ha.w_pos v i)) (pow_pos (ha.z_pos v) _)
lemma gx (j):Frame.Good e (A.rx j) A.z where
  z_lo:=by (simpa only [one_mul] using (v.decomp v.s1 (by norm_num) ha.z_lo ha.z_hi).1)
  z_hi:=by (simpa only [one_mul] using (v.decomp v.s1 (by norm_num) ha.z_lo ha.z_hi).2)
  c i:=(ha.c_near j i).trans (by (simpa only [pow_one] using v.one_inv (n:=1)))
  lo i:=le_trans (by (exact div_le_div_of_nonneg_right (v.pow1 10) v.M_pos.le)) (ha.w_lo i)
  hi i:=(ha.w_hi i).trans (by (simpa only [pow_one] using v.one_inv (n:=1)))
lemma gy (u):Frame.Good e (A.ry u) (A.t*A.z) where
  z_lo:=by (exact (v.decomp ha.t_lo (by linarith [ha.t_hi]) ha.z_lo ha.z_hi).1)
  z_hi:=by (exact (v.decomp ha.t_lo (by linarith [ha.t_hi]) ha.z_lo ha.z_hi).2)
  c i:=(ha.b_near u i).trans (by (simpa only [pow_one] using v.one_inv (n:=1)))
  lo i:=by dsimp [ry];(exact (v.wd ha.t_lo (by linarith [ha.t_hi]) (ha.w_lo i) (ha.w_hi i)).1)
  hi i:=by dsimp [ry];(exact (v.wd ha.t_lo (by linarith [ha.t_hi]) (ha.w_lo i) (ha.w_hi i)).2)
lemma gz (j):Frame.Good e (A.rz j) (A.z+A.t*A.z) where
  z_lo:=by
    rw [← one_add_mul]
    (exact (v.decomp (a:=1+A.t) (by linarith [ha.t_lo]) (by linarith [ha.t_hi]) ha.z_lo ha.z_hi).1)
  z_hi:=by (rw [← one_add_mul];exact (v.decomp (a:=1+A.t) (by linarith [ha.t_lo]) (by linarith [ha.t_hi]) ha.z_lo ha.z_hi).2)
  c i:=by
    dsimp [rz]
    rw [add_sub_add_comm]
    (exact (abs_add_le ..).trans ((add_le_add (ha.c_near j i) (ha.b_near (A.tile j) i)).trans (by linarith only [v.inv_half])))
  lo i:=by dsimp [rz];(exact (v.wd (a:=1+A.t) (by linarith [ha.t_lo]) (by linarith [ha.t_hi]) (ha.w_lo i) (ha.w_hi i)).1)
  hi i:=by dsimp [rz];(exact (v.wd (a:=1+A.t) (by linarith [ha.t_lo]) (by linarith [ha.t_hi]) (ha.w_lo i) (ha.w_hi i)).2)
lemma x_nonempty (i j):(A.X i j).Nonempty:=by
  obtain ⟨x,h,_⟩:=ha.cover_x i j _ ((ha.gx v j).center v)
  exact ⟨x,h⟩
lemma y_nonempty (r i u):(A.Y r i u).Nonempty:=by
  obtain ⟨y,h,_⟩:=ha.cover_y r i u _ ((ha.gy v u).center v)
  exact ⟨y,h⟩
lemma z_nonempty (r j):(A.Z r j).Nonempty:=by
  obtain ⟨z,h,_⟩:=ha.cover_z r j _ ((ha.gz v j).center v)
  exact ⟨z,h⟩
variable {p:Momentum e.d} {j:A.J} {u:A.T} {H:ℝ}
lemma tagH_bdd (hh : |H| ≤ 1) (i) : |A.tagH H i| ≤ 1/e.s^3:=by
  unfold tagH
  split <;> (first | exact hh.trans v.one_inv | exact (ha.tag_bdd i).trans (by linarith only [v.inv3,v.d_lo]))
lemma shift_coarse (i) : |A.shift i| ≤ 1/e.s^3:=by (exact (ha.shift_bdd i).trans v.inv3)
lemma wide_x (hf:Fits e S) (hh : |H| ≤ 1)
    (hp:Frame.Wide e p (A.rx j) (A.tagH H)) (i) :
    ∃ x∈A.X i j,p∈(cellSector e ((S.place x).withH H)).cone:=by
  obtain ⟨x,hx,ht,hm⟩:=ha.cover_x i j _ (hp.normal_core v (ha.gx v j) hp.height)
  exact ⟨x,hx,hp.cell v (hf.good v hh x) (by ext;simp [tagH,ht]) hm⟩
lemma wide_z (hf:Fits e S) (hh : |H| ≤ 1)
    (hp:Frame.Wide e p (A.rz j) (A.tagH H+A.shift)) (r) :
    ∃ z∈A.Z r j,p∈(cellSector e ((S.place z).withH H)).cone:=by
  obtain ⟨z,hz,ht,hm⟩:=ha.cover_z r j _ (hp.normal_core v (ha.gz v j) hp.height)
  refine ⟨z,hz,hp.cell v (hf.good v hh z) ?_ hm⟩
  ext i
  by_cases h:i=0 <;> simp [h,tagH,ht,ha.shift_zero]
lemma thin (hf:Fits e S) (hp:Frame.Thin e p (A.ry u) A.shift) (r i) :
    ∃ y∈A.Y r i u,p∈(brickSector e (S.brick y)).cone:=by
  obtain ⟨y,hy,ac,ht,hm⟩:=ha.cover_y r i u _
    (hp.normal_core v (ha.gy v u) ((hp.pin _ ha.shift_step).trans (by (exact v.narrow))))
  refine ⟨y,hy,hp.brick v (hf.bricks y) ht ?_⟩
  simpa only [Brick.travel,ac,ht]
end Valid
end Panel
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
variable {p:Stage}
namespace Hue
set_option maxRecDepth 4096 in
instance:Nonempty Hue:=⟨red⟩
def tag:Hue→Tag
  | red=>2
  | blue=>3
  | mark=>4
  | fog=>5
set_option maxRecDepth 4096 in
lemma inj:Function.Injective tag:=by intro a b;cases a <;> cases b <;> decide
set_option maxRecDepth 4096 in
lemma ne_zero (i):tag i≠0:=by cases i <;> decide
set_option maxRecDepth 4096 in
lemma ne_one (i):tag i≠1:=by cases i <;> decide
set_option maxRecDepth 4096 in
lemma cases_tag (j:Tag):j=0∨j=1 ∨ ∃ i,tag i=j:=by
  revert j
  decide
def stripe (i:Hue):Tags:=fun j=>if j=i.tag then 1 else 0
@[simp] theorem stripe_self (i):stripe i (tag i)=1:=ite_eq_left rfl
@[simp] theorem stripe_zero (i):stripe i 0=0:=ite_eq_right (ne_zero i).symm
end Hue
namespace Layer
def paint (j:Layer p):Tags :=
  fun i=>if i=Hue.red.tag then (j.val % 2:ℕ) else 0
@[simp] theorem paint_zero (j:Layer p):j.paint 0=0 :=
  ite_eq_right Hue.red.ne_zero.symm
@[simp] theorem paint_one (j:Layer p):j.paint 1=0 :=
  ite_eq_right Hue.red.ne_one.symm
set_option maxRecDepth 4096 in
lemma paint_bound (j:Layer p) (i) : |j.paint i| ≤ p.e.d:=by
  have:j.val % 2≤1:=by omega
  unfold paint;split
  · exact (show _≤(1:ℝ) by rw [abs_of_nonneg (by positivity)];exact_mod_cast this).trans
      (by linarith only [p.d1000])
  · simp
set_option maxRecDepth 4096 in
lemma paint_next (j:Layer p) (h) : |(j.next h).paint Hue.red.tag - j.paint Hue.red.tag| = 1:=by
  rw [paint,paint,ite_eq_left rfl,ite_eq_left rfl]
  have:(j.next h).val=j.val+1:=rfl
  have z:((j.next h).val % 2:ℕ)=0∧j.val % 2=1 ∨
      ((j.next h).val % 2:ℕ)=1∧j.val % 2=0:=by omega
  rcases z with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] <;> norm_num
end Layer
namespace Shape
variable (s:Shape p)
def paint:Tags:=fun j =>
  if j=0 then 0 else if j=1 then 1 else s.n (Function.invFun Hue.tag j)
@[simp] theorem paint_zero:s.paint 0=0:=ite_eq_left rfl
@[simp] theorem paint_one:s.paint 1=1:=by simp [paint]
@[simp] theorem paint_tag (i:Hue):s.paint i.tag=s.n i:=by
  rw [paint,ite_eq_right i.ne_zero,ite_eq_right i.ne_one,Function.leftInverse_invFun Hue.inj]
set_option maxRecDepth 4096 in
lemma paint_bound (i) : |s.paint i| ≤ p.e.d:=by
  unfold paint
  split_ifs
  · rw [abs_zero];exact p.d_posR.le
  · rw [abs_one];linarith only [p.d1000]
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    apply (Nat.cast_le.mpr (s.kspec _)).trans
    rw [p.cast_spec,p.cast_d]
    exact pow_le_pow_right₀ p.N1 (by decide)
end Shape
set_option maxRecDepth 4096 in
lemma Step.paint (f:Step p):f.t.paint=f.s.paint+f.i.stripe:=by
  funext j
  rw [Pi.add_apply]
  rcases Hue.cases_tag j with rfl|rfl|⟨k,rfl⟩
  · simp
  · simp [Hue.stripe,f.i.ne_one.symm]
  · rw [Shape.paint_tag,Shape.paint_tag]
    by_cases e:k=f.i
    · subst k
      have:f.t.n f.i=f.s.n f.i+1:=f.r.dst_bit
      simp [this]
    rw [Hue.stripe,ite_eq_right (fun eq=>e (Hue.inj eq)),add_zero]
    exact congrArg Nat.cast (f.s.push_off _ _ _ e)
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX
abbrev precision:=QS 502900000
structure Concert where
  I:NSA.Obj.{0}
  [finite:HFinite I]
  size:precision.Mod (hcard I)
  menu:Menu I
  bound:precision.Mod (hlog (HFinset.card menu+1))
instance rinst484abeee:rankInstanceType (@Concert.finite) := @Concert.finite
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ}
abbrev Concert.Book (p:Concert) (V:C.Obj) :=
  Cert V precision certRadius lanes p.menu
end OAI.NumberTheory.RankCircuits.XTR
end
