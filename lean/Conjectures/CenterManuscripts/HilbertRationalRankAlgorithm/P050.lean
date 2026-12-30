import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_XTR_Lookup_Compile
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P024
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P048
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P049
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.SetTheory.Cardinal.Finite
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
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
variable {G H:Scale}
set_option maxHeartbeats 700000 in
def intRing (G:Scale):Subring (fixed ℤ):={
  carrier:={a | G.Mod a}
  zero_mem':=by change G.Mod (((0:fixed ℤ)):fixed ℝ);rw [hintCast_zero];exact G.mod_zero
  one_mem':=by change G.Mod (((1:fixed ℤ)):fixed ℝ);rw [hintCast_one];exact G.mod_one
  , add_mem' {a b} ha hb:=by change G.Mod ↑(a+b);rw [hintCast_add];exact Mod.add ha hb
  neg_mem' {a} ha:=by change G.Mod ↑(-a);rw [hintCast_neg];exact Mod.neg ha
  mul_mem' {a b} ha hb:=by change G.Mod ↑(a*b);rw [hintCast_mul];exact Mod.mul ha hb
}
abbrev Integer (G:Scale) := ↥G.intRing
namespace Integer
variable (a b:G.Integer)
lemma mod:G.Mod (a:(fixed ℤ)):=a.property
lemma legal_add:Legal (fun a b:G.Integer=>a+b):=by
  change Legal (fun a b:G.Integer =>
    (⟨a.val+b.val,(a+b).property⟩:G.Integer))
  exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_subtype_mk (Lift.plot_map₂ (· + ·) (plot_val (w4.reindex w6)) (plot_val w8))))))))
lemma legal_mul:Legal (fun a b:G.Integer=>a*b):=by
  change Legal (fun a b:G.Integer =>
    (⟨a.val*b.val,(a*b).property⟩:G.Integer))
  exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_subtype_mk (Lift.plot_map₂ (· * ·) (plot_val (w4.reindex w6)) (plot_val w8))))))))
lemma legal_neg:Legal (fun a:G.Integer => -a):=by
  change Legal (fun a:G.Integer =>
    (⟨-a.val,(-a).property⟩:G.Integer))
  exact legal_fun fun _ _ h=>plot_subtype_mk (Lift.plot_map (fun a:ℤ => -a) (plot_val h))
def widen (h:G≤H) (a:G.Integer):H.Integer:=⟨a.val,a.mod.mono h⟩
lemma legal_widen:Legal (@widen G H):=by
  refine fun _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ a ha => ?_
  exact plot_val ha
universe u
variable {I:Obj.{u}} [G.Small I]
def real (a:G.Integer):(fixed ℝ):=(a:(fixed ℤ))
lemma legal_real:Legal (@real G) :=
  legal_fun fun _ _ h=>Lift.plot_map (fun a:ℤ=>(a:ℝ)) (plot_val h)
lemma real_mod:G.Mod (real a):=a.mod
open Filter HMeasure
private lemma floor_rep {j:Stage} {x:Hy ℝ} {a:Sample→ℝ} (hx:Rep j x a) :
    Rep j (hfloor x) (fun i => ⌊a i⌋) :=
  zr (zm zk hx)
lemma round_sum {f:I→G.Integer} (hf:Legal f) :
    (haveI:=G.small_hFinite I
     let r:=hsum (fun i=>real (f i))
     (hfloor r:(fixed ℝ))=r):=by
  have:=G.small_hFinite I
  have fi:Legal (fun i=>(f i:(fixed ℤ))):=by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(plot_val (Plot.app (hf w1) w4)))))
  letI:Testable I:=Scale.Small.testable G I
  obtain ⟨g,hg⟩:=fi.internal
  unfold real
  simp_rw [fun i=>congrFun hg i]
  obtain ⟨j,X,hI⟩:=exists_rep_hy I
  obtain ⟨r,u,hu⟩:=(rep_arr hI (rep_std j ℤ)).exists_rep g
  obtain ⟨s,_,hs⟩:=reindex_of_eventually
    ((rep_finite (hI.reidx r)).mp (G.small_hFinite I).out)
  have hi:=(hI.reidx r).reidx s
  have h:=rep_heval hi (rep_count hi (HFinset.rep_allS hi (G.small_hFinite I).out hs))
    (fun x=>(g x:Hy ℝ)) (fun i x=>(u (s i) x:ℝ))
    (fun _ v _ hx=>phint (rep_ieval (hi.reidx v) (rep_std _ ℤ) ((hu.reidx s).reidx v) hx))
  apply ((phint (α:=ℝ) (floor_rep h)).eq_iff h).mpr
  apply Eventually.of_forall
  intro i
  simp only [FMeasure.eval_count]
  rw [← Int.cast_sum,Int.floor_intCast]
open Classical in
def sum (f:I→G.Integer):G.Integer :=
 if hf:Legal f then
  haveI:=G.small_hFinite I
  ⟨hfloor (hsum (fun i=>real (f i))),by
    change G.Mod (hfloor _)
    rw [round_sum hf]
    have:=count_slim G (HFinset.univ I)
    exact heval_mod _ (legal_fun fun _ _ hx=>legal_real.map (hf.map hx))
      (fun i _=>(f i).mod)⟩
 else 0
private lemma sumVal {f:I→G.Integer} (hf:Legal f) :
    (haveI:=G.small_hFinite I
     (sum f).val=hfloor (hsum (fun i=>real (f i)))):=by
  rw [sum,dif_pos hf]
private lemma plotFSum {T:Probe} {J:T→Obj.{u}} (hJ:Plot J)
    [∀ i,G.Small (J i)] {f:∀ i,J i→G.Integer} (hf:Plot f) :
    Plot (fun i=>(sum (f i)).val):=by
  have:∀ i,HFinite (J i):=fun _=>G.small_hFinite _
  have:∀ i,SlimSupport (count (HFinset.univ (J i))):=fun _=>count_slim G _
  rw [funext fun i=>sumVal (hf.legal i)]
  have hl:Plot (fun i=>fun x:J i=>real (f i x)) :=
    plot_fun fun _ v _ hx=>legal_real.map ((hf.reindex v).app hx)
  exact plot_read ((_:PUnit.{1})×ℝ) (fun _=>ℤ) (fun ρ => ⌊ρ.2⌋)
    (plot_push PUnit.{1} (fun _=>ℝ) (legal_auto Prog.empty T)
      (plot_heval hJ (plot_count hJ (plot_univ hJ)) hl))
private lemma intPlot {T:Probe} {x:T→G.Integer}
    (h:Plot (fun i=>(x i).val)):Plot x:=h
lemma legal_sum:Legal (@sum G):=by
  refine legal_fun fun P A hA=>plot_fun fun Q r m0 hm0=>plot_fun fun T t f hf => ?_
  have:∀ i,G.Small (A (r (t i))):=fun i=>m0 (t i)
  apply intPlot
  exact plotFSum ((hA.reindex r).reindex t) hf
lemma real_sum {f:I→G.Integer} (hf:Legal f:=by assumption) :
    (haveI:=G.small_hFinite I;real (sum f)=hsum (fun i=>real (f i))):=by rw [sum,dite_eq_left hf];exact round_sum hf
lemma real_inj:Function.Injective (@real G):=by
  intro a b h
  apply Subtype.ext
  unfold real at h
  exact hintCast_inj.mp h
@[simp] theorem real_add:real (a+b)=real a+real b:=hintCast_add _ _
@[simp] theorem real_sub:real (a - b)=real a - real b:=hintCast_sub _ _
@[simp] theorem real_mul:real (a*b)=real a*real b:=hintCast_mul _ _
@[simp] theorem real_zero:real (0:G.Integer)=0:=by simp [real]
@[simp] theorem real_one:real (1:G.Integer)=1:=by simp [real]
@[simp] theorem sum_zero:sum (fun _:I=>(0:G.Integer))=0:=by
  apply real_inj;have:=G.small_hFinite I
  rw [real_sum (legalK (0:G.Integer))]
  simp only [real_zero,hsum,hsumOn,heval_zero]
lemma sum_congr {f g:I→G.Integer}
    (h:∀ i,f i=g i):sum f=sum g:=by cases funext h;rfl
lemma sum_eq_single (i:I) (f:I→G.Integer)
    (h:∀ j,j≠i→f j=0) (hf:Legal f:=by assumption) :
    sum f=f i:=by
  apply real_inj;have:=G.small_hFinite I
  rw [real_sum hf]
  classical
  rw [show (fun j=>(f j).real)=fun j=>if j=i then (f i).real else 0 from
    funext (fun j=>by by_cases e:j=i <;> simp [e,h])]
  generalize (f i).real=r
  obtain ⟨j,X,hI⟩:=exists_rep_hy I
  obtain ⟨u,Y,hY⟩:=(rep_hFinset hI).exists_rep (HFinset.univ I)
  obtain ⟨v,k,hk⟩:=(hI.reidx u).exists_rep i
  obtain ⟨w,a,ha⟩:=(rep_std v.stage ℝ).exists_rep r
  have hi:=((hI.reidx u).reidx v).reidx w
  have hy:=(hY.reidx v).reidx w
  have hp:=hk.reidx w
  have h:=rep_heval hi (rep_count hi hy) (fun j=>if j=i then r else 0)
    (fun t l=>if l=k (w t) then a t else 0) (by
      intro l z x hx
      rw [ite_internal]
      exact rep_icond (rep_std _ ℝ) (rep_truthData _ _ (hx.eq_iff (hp.reidx z))) (ha.reidx z) (pz _))
  apply (h.eq_iff ha).mpr
  filter_upwards [(HFinset.rep_mem hi hy hp).mp (HFinset.mem_univ i)] with t ht
  simp [ht]
lemma sum_add {f g:I→G.Integer}
    (hf:Legal f:=by assumption) (hg:Legal g:=by assumption) :
    sum (fun i=>f i+g i)=sum f+sum g:=by
  apply real_inj;have:=G.small_hFinite I
  have hh:Legal (fun i=>f i+g i) :=
    legal_fun fun _ _ x=>(legal_add.map (hf.map x)).app (hg.map x)
  rw [real_sum hh,real_add,real_sum hf,real_sum hg]
  simp only [real_add]
  have:=count_slim G (HFinset.univ I)
  exact heval_add _ (legal_fun fun _ _ x=>legal_real.map (hf.map x))
    (legal_fun fun _ _ x=>legal_real.map (hg.map x))
lemma sum_ite_eq [DecidableEq I] (i:I) (a:G.Integer) :
    sum (fun j=>if j=i then a else 0)=a:=by
  have h:Legal (fun j=>if j=i then a else 0) :=
    legal_fun fun P _ hx=>plot_ite (((legal_internal_eq.map (legal_auto I P)).app hx).app (legal_auto i P))
      (legal_auto a P) (legal_auto _ P)
  rw [sum_eq_single i _ (by simp +contextual) h,ite_eq_left rfl]
open Classical in
def partSum (f:I→G.Integer) (p:IPred I):G.Integer :=
  sum (fun i=>if i∈p then f i else 0)
open Classical in
lemma legal_partSum:Legal (@partSum G):=by unfold partSum;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ _=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (legal_sum w13) (((w4.reindex w6).reindex w10).reindex w14)) (plot_proof _)) (plot_fun (fun w17 w18 _ w20=>(plot_ite (Plot.app (legal_truth w17) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (legal_auto _ w17)) (w16.reindex w18)) w20)) (Plot.app ((w12.reindex w14).reindex w18) w20) (legal_auto _ w17))))))))))))))
@[simp] theorem partSum_emptyP (f:I→G.Integer):partSum f IPred.emptyP=0:=by simp [partSum]
@[simp] theorem partSum_fullP (f:I→G.Integer):partSum f IPred.fullP=sum f:=by simp [partSum]
lemma partSum_plus (f:I→G.Integer) {p:IPred I} {i:I} (hi:i∉p)
    (hf:Legal f:=by assumption):partSum f (IPred.plus i p)=f i+partSum f p:=by
  classical
  unfold partSum
  have ha:Legal (fun j=>if j=i then f i else 0) :=
    legal_fun fun P _ hx=>plot_ite (((legal_internal_eq.map (legal_auto I P)).app hx).app (legal_auto i P))
      (legal_auto (f i) P) (legal_auto _ P)
  have hb:Legal (fun j=>if j∈p then f j else 0) :=
    legal_fun fun P _ hx=>plot_ite (legal_truth.map ((legal_ieval_const p).map hx))
      (hf.map hx) (legal_auto _ P)
  rw [←sum_ite_eq i (f i), ←sum_add ha hb]
  apply sum_congr;intro j
  by_cases h:j=i
  · subst j;simp [hi]
  · simp [h]
def posZ (a:(fixed ℤ)):(fixed ℕ):=(Prog.read ((_:PUnit.{1})×ℤ) (fun ρ=>ℕ) (fun ρ=>ρ.2.toNat) (push _ (fun ρ=>ℤ) _ Prog.empty (a)) _ (zc (fun w0=>(zx (a) (zs (ℤ)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℕ)))))))))
def pos (a:G.Integer):(fixed ℕ):=posZ a.val
lemma legal_pos:Legal (@pos G):=by unfold pos;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w1) (plot_val w4))))))
lemma pos_real:(pos a:(fixed ℝ))=max (real a) 0:=by
  unfold pos real;generalize (a:(fixed ℤ))=z
  obtain ⟨j,a,h⟩:=exists_rep_hy z
  have hz:Rep j (posZ z) (fun i=>(a i).toNat):=zr (zm zk h)
  apply ((phnat (α:=ℝ) hz).eq_iff (pmax (phint h) (pz _))).mpr
  exact Eventually.of_forall fun i=>by norm_cast;omega
lemma mod_pos:G.Mod (pos a):=by
  rw [pos_real];exact a.real_mod.max (by (exact Scale.mod_std _ _))
instance small_pos:G.Small (HFin (pos a)):=small_hFin a.mod_pos
lemma real_pos_sum :
    real (sum (fun _:HFin (pos a)=>(1:G.Integer)))=pos a:=by
  rw [real_sum (legalK (1:G.Integer))]
  simp only [real_one,hsum,hsumOn,heval_one,mass_count,HFinset.card_univ,hcard_hFin]
lemma pos_sub_neg :
    sum (fun _:HFin (pos a)=>(1:G.Integer)) -
    sum (fun _:HFin (pos (-a))=>(1:G.Integer))=a:=by
  apply real_inj
  rw [real_sub,real_pos_sum,real_pos_sum]
  unfold pos real;rw [Subring.coe_neg];generalize (a:(fixed ℤ))=z
  obtain ⟨j,u,h⟩:=exists_rep_hy z
  have hp:Rep j (posZ z) (fun i=>(u i).toNat):=zr (zm zk h)
  have hn:Rep j (posZ (-z)) (fun i=>(-u i).toNat):=zr (zm zk (pn h))
  apply ((ps (phnat (α:=ℝ) hp) (phnat hn)).eq_iff (phint h)).mpr
  apply Eventually.of_forall
  intro i
  exact_mod_cast (show ((u i).toNat:ℤ) - (-u i).toNat=u i by omega)
end Integer
end OAI.NumberTheory.RankCircuits.NSA.Scale
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv
open scoped Classical
open NSA
variable {A S X Y:Obj.{0}} {m n:(fixed ℕ)}
def hword (f:(Arr (HFin n) (HPerm X))):HPerm X :=
  (Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×ℕ)×(Fin ρ.2→ρ.1.2 ≃ ρ.1.2)) (fun ρ=>ρ.1.1.2 ≃ ρ.1.1.2) (fun ρ=>word ρ.2) (push _ (fun ρ=>Fin ρ.2→ρ.1.2 ≃ ρ.1.2) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ Prog.empty (X)) (n)) (f)) _ (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (X) (zs (Type)) (fun w3 w4=>(zd (f) (rep_arr (rep_hfin w2) (zt (zm (zm zk w4) w4))) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w4.reidx w5)) (w2.reidx w5)) w7) (zt (zm (zm zk (w4.reidx w5)) (w4.reidx w5))))))))))))))
def hproduct (f:(Arr (HFin n) ((Arr A (HPerm X))))) (a:A):HPerm X :=
  (Prog.read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×ℕ)×Type)×(Fin ρ.1.2→ρ.2→ρ.1.1.2 ≃ ρ.1.1.2))×ρ.1.2) (fun ρ=>ρ.1.1.1.1.2 ≃ ρ.1.1.1.1.2) (fun ρ=>word fun i=>ρ.1.2 i ρ.2) (push _ (fun ρ=>ρ.1.2) _ (push _ (fun ρ=>Fin ρ.1.2→ρ.2→ρ.1.1.2 ≃ ρ.1.1.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ Prog.empty (X)) (n)) (A)) (f)) (a)) _ (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zx (X) (zs (Type)) (fun w5 w6=>(zd (f) (rep_arr (rep_hfin w2) (rep_arr w4 (zt (zm (zm zk w6) w6)))) (fun w7 w8 w9=>(zd (a) (w4.reidx w7) (fun w10 w11 w12=>(zb (zg (zm (zm (zm (zm (zm zk ((w6.reidx w7).reidx w10)) ((w2.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10)) (w9.reidx w10)) w12) (zt (zm (zm zk ((w6.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10))))))))))))))))))
def hdirty (p:HPerm S):HPerm ((ProdObj S X)) :=
  (Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2 ≃ ρ.1.2)) (fun ρ=>Perm (ρ.1.1.2×ρ.1.2)) (fun ρ=>dirty ρ.2) (push _ (fun ρ=>ρ.1.2 ≃ ρ.1.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (X)) (p)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (p) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zx (X) (zs (Type)) (fun w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w3)) w7) w5) (zt (zm (zm zk (rep_prod (w2.reidx w3) w7)) (rep_prod (w2.reidx w3) w7))))))))))))))
def hask (p:(Arr S (HPerm X))):HPerm ((ProdObj S X)) :=
  (Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2→ρ.2 ≃ ρ.2)) (fun ρ=>Perm (ρ.1.1.2×ρ.1.2)) (fun ρ=>ask ρ.2) (push _ (fun ρ=>ρ.1.2→ρ.2 ≃ ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (X)) (p)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (X) (zs (Type)) (fun w3 w4=>(zd (p) (rep_arr w2 (zt (zm (zm zk w4) w4))) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7) (zt (zm (zm zk (rep_prod (w2.reidx w5) (w4.reidx w5))) (rep_prod (w2.reidx w5) (w4.reidx w5)))))))))))))))
def hpayload (p:HPerm X):HPerm ((ProdObj S X)) :=
  (Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2 ≃ ρ.1.2)) (fun ρ=>Perm (ρ.1.2×ρ.1.1.2)) (fun ρ=>payload ρ.2) (push _ (fun ρ=>ρ.1.2 ≃ ρ.1.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (X)) (S)) (p)) _ (zc (fun w0=>(zx (X) (zs (Type)) (fun w1 w2=>(zd (p) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zx (S) (zs (Type)) (fun w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w3)) w7) w5) (zt (zm (zm zk (rep_prod w7 (w2.reidx w3))) (rep_prod w7 (w2.reidx w3)))))))))))))))
def HPres (k:(Arr X Y)) (strong:Bit) (p:HPerm X) :=
  (∀ x y,k (p x)=k (p y)↔k x=k y) ∧
    (strong=std true → ∀ x,k (p x)=k x)
def HGate (k:(Arr X Y)) (strong:Bit) (f:(Arr A (HPerm ((ProdObj S X))))) :=
  (∃ g:HPerm S, ∀ a,f a=1∨f a=hdirty g) ∨
  (∃ q:(Arr S (HPerm X)),(∀ s,HPres k strong (q s)) ∧ ∀ a,f a=hask q)
abbrev hlength (m n:(fixed ℕ)):=(4*n)*((m+1)*(m+1+m))
def hsuffix (f:(Arr (HFin n) (HPerm X))) (i:(fixed ℕ)):HPerm X :=
  (Prog.read ((ρ:(_:(_:(_:PUnit.{1})×Type)×ℕ)×ℕ)×(Fin ρ.2→ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ=>ρ.1.1.1.2 ≃ ρ.1.1.1.2) (fun ρ=>(List.drop ρ.1.1.2 (List.ofFn ρ.2)).prod) (push _ (fun ρ=>Fin ρ.2→ρ.1.1.2 ≃ ρ.1.1.2) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ Prog.empty (X)) (i)) (n)) (f)) _ (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (X) (zs (Type)) (fun w3 w4=>(zd (f) (rep_arr (rep_hfin w2) (zt (zm (zm zk w4) w4))) (fun w5 w6 w7=>(zx (i) (zs (ℕ)) (fun w8 w9=>(zb (zg (zm (zm (zm (zm zk (w4.reidx w5)) w9) (w2.reidx w5)) w7) (zt (zm (zm zk (w4.reidx w5)) (w4.reidx w5))))))))))))))))
lemma hsuffix_zero (f:(Arr (HFin n) (HPerm X))):hsuffix f 0=hword f:=by
  (suffices q7:∀ {X:Type} {n:ℕ} (f:Fin n→X ≃ X),(List.drop 0 (List.ofFn f)).prod=word f by exact (zc (fun w0=>(zx (X) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zd (f) (rep_arr (rep_hfin w4) (zt (zm (zm zk w2) w2))) (fun w5 w6 w7=>(zb (zf (ze (by exact zr (zm (zm (zm (zm zk (w2.reidx w5)) (zs (0))) (w4.reidx w5)) w7)) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7))) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro X n f;simp [word]
lemma hsuffix_end (f:(Arr (HFin n) (HPerm X))):hsuffix f n=1:=by
  (suffices q7:∀ {X:Type} {n:ℕ} (f:Fin n→X ≃ X),(List.drop n (List.ofFn f)).prod=Equiv.refl X by exact (zc (fun w0=>(zx (X) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zd (f) (rep_arr (rep_hfin w4) (zt (zm (zm zk w2) w2))) (fun w5 w6 w7=>(zb (zf (ze (by exact zr (zm (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) (w4.reidx w5)) w7)) (by exact zr (zm zk (w2.reidx w5)))) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro X n f
  rw [List.drop_eq_nil_of_le (by simp)]
  rfl
lemma hsuffix_mul (f:(Arr (HFin n) (HPerm X))) (i) :
    hsuffix f (hval i)=f i*hsuffix f (hval i+1):=by
  (suffices q7:∀ {X:Type} {n:ℕ} (i:Fin n) (f:Fin n→X ≃ X),(List.drop (↑i) (List.ofFn f)).prod=(List.drop (↑i+1) (List.ofFn f)).prod.trans (f i) by exact (zc (fun w0=>(zx (X) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zd (i) (rep_hfin w4) (fun w5 w6 w7=>(zd (f) (rep_arr (rep_hfin (w4.reidx w5)) (zt (zm (zm zk (w2.reidx w5)) (w2.reidx w5)))) (fun w8 w9 w10=>(zb (zf (ze (by exact zr (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) (rep_hval ((w4.reidx w5).reidx w8) (w7.reidx w8))) ((w4.reidx w5).reidx w8)) w10)) (by exact zr (zm (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w2.reidx w5).reidx w8)) ((w2.reidx w5).reidx w8)) (by exact zr (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) (pa (rep_hval ((w4.reidx w5).reidx w8) (w7.reidx w8)) (zs (1)))) ((w4.reidx w5).reidx w8)) w10))) (rep_ieval (rep_hfin ((w4.reidx w5).reidx w8)) (zt (zm (zm zk ((w2.reidx w5).reidx w8)) ((w2.reidx w5).reidx w8))) w10 (w7.reidx w8))))) (fun w11=>(@q7 ((fun i=>w1 (w5.run i)) (w8.run w11)) ((fun i=>w3 (w5.run i)) (w8.run w11)) (w6 (w8.run w11)) (w9 w11))))))))))))))));intro X n i f
  rw [List.drop_eq_getElem_cons (by simp)]
  rw [List.prod_cons,List.getElem_ofFn];rfl
end Lookup
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G:Scale} {P:NSA.Obj.{0}} {s:HFinset P} [G.Light s] {D:G.R}
    {K:Sig G} {A B:K.Wire}
section
variable {C:HX G K}
def rink (U V:C.Zone A):=U.leak V+V.leak U
lemma rink_nonneg (U V:C.Zone A):0≤rink U V:=add_nonneg (U.leak_nonneg V) (V.leak_nonneg U)
@[simp] theorem rink_self (U:C.Zone A):rink U U=0:=by simp [rink]
lemma rink_prod (U V:C.Zone A) (W Z:C.Zone B) :
    rink (U.prod W) (V.prod Z)=rink U V+rink W Z:=by
  simp only [rink,Zone.leak_prod]
  ring
lemma rink_tri (U V W:C.Zone A):rink U W≤rink U V+rink V W:=by
  unfold rink
  linarith [U.leak_triangle V W,W.leak_triangle V U]
lemma leak_grade (U V:C.Zone A) (f:K.Arr A B) :
    (U.ker f).leak (V.ker f)+(U.image f).leak (V.image f)≤U.leak V:=by
  have k:(U⊓V).ker f≤U.ker f⊓V.ker f:=by
    rw [Zone.le_iff]
    simp only [Zone.mem_inf,Zone.mem_ker]
    rintro _ ⟨⟨h,w⟩,e⟩;exact ⟨⟨h,e⟩,w,e⟩
  have i:(U⊓V).image f≤U.image f⊓V.image f:=le_inf
    (Zone.image_mono _ inf_le_left) (Zone.image_mono _ inf_le_right)
  unfold Zone.leak
  linarith [Zone.dim_mono k,Zone.dim_mono i,U.dim_ker_add_image f,(U⊓V).dim_ker_add_image f]
lemma rink_grade (U V:C.Zone A) (f:K.Arr A B) :
    rink (U.ker f) (V.ker f)+rink (U.image f) (V.image f)≤rink U V:=by
  unfold rink;linarith [leak_grade U V f,leak_grade V U f]
end
def back (q:QBar G P s D K) (U:q.C.Zone A) (f:K.Arr A B) :=
  Scale.sumOn s (fun p=>D*(U.image f).dim - ((q.red p U).image f).dim)
def factor (_q:QBar G P s D K):=Scale.sumOn s (fun _=>D)
lemma factor_nonneg (q:QBar G P s D K):0≤factor q :=
  Scale.sumOn_nonneg s (by exact (fun _=>(plot_fun (fun w1 _ _ _=>(legal_auto D w1))))) fun _ _=>q.depth_nonneg
lemma back_lip (q:QBar G P s D K) (U V:q.C.Zone A) (f:K.Arr A B) :
    back q U f≤back q V f+factor q*rink U V:=by
  unfold back factor
  rw [mul_comm (Scale.sumOn _ _), ← Scale.sumOn_mul, ← Scale.sumOn_add]
  · refine Scale.sumOn_mono s (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (legal_auto _ w1)) (Plot.app (Plot.app (Zone.legal_dim w1) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image w1) (legal_auto A w1)) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (QBar.legal_red q w1) w4) (legal_auto A w1)) (legal_auto U w1))) (legal_auto f w1)))))))) (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_add w1) (Plot.app (Plot.app (Scale.legal_sub w1) (legal_auto _ w1)) (Plot.app (Plot.app (Zone.legal_dim w1) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image w1) (legal_auto A w1)) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (QBar.legal_red q w1) w4) (legal_auto A w1)) (legal_auto V w1))) (legal_auto f w1))))) (legal_auto _ w1)))))) fun p hp => ?_
    have cold:=((U.image f).dim_le_add_leak (V.image f)).trans
      (add_le_add le_rfl (U.leak_image_le V f))
    have vc:=q.leak_red_le p V U
    rw [QBar.active,ite_eq_left hp] at vc
    have hot:=(((q.red p V).image f).dim_le_add_leak ((q.red p U).image f)).trans
      (add_le_add le_rfl ((Zone.leak_image_le ..).trans vc))
    unfold rink
    linarith [mul_le_mul_of_nonneg_left cold q.depth_nonneg]
  all_goals (first | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (legal_auto _ w1)) (Plot.app (Plot.app (Zone.legal_dim w1) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image w1) (legal_auto A w1)) (legal_auto B w1)) (Plot.app (Plot.app (Plot.app (QBar.legal_red q w1) w4) (legal_auto A w1)) (legal_auto V w1))) (legal_auto f w1)))))))) | (exact (fun _=>(plot_fun (fun w1 _ _ _=>(legal_auto _ w1))))) | (exact (fun _=>(plot_fun (fun w1 _ _ _=>(legal_auto D w1))))))
structure Pool (q:QBar G P s D K) (τ δ:G.R) where
  Bid {A:K.Wire} (U:q.C.Zone A) (x:G.R):Prop
  ht {A:K.Wire} (U:q.C.Zone A):G.R
  legal_ht:Legal (@ht)
  lip_nn:0≤τ
  pct_nn:0≤δ
  minimum {A:K.Wire} (U:q.C.Zone A) :
    ∃ V x,Bid V x∧ht U=x+τ*rink U V
  offered {A:K.Wire} (U:q.C.Zone A) {V:q.C.Zone A} {x} :
    Bid V x→ht U≤x+τ*rink U V
  nonneg {A:K.Wire} {U:q.C.Zone A} {x}:Bid U x→0≤x
  prod {A B:K.Wire} {U:q.C.Zone A} {V:q.C.Zone B} {x y} :
    Bid U x→Bid V y → ∃ z,Bid (U.prod V) z∧z≤x+y
  grade {A B:K.Wire} {U:q.C.Zone A} {x} (f:K.Arr A B):Bid U x → ∃ y z,
    Bid (U.ker f) y∧Bid (U.image f) z∧y+z≤x ∧
    y+z+back q U f≤(1+δ)*x
namespace Pool
variable {q:QBar G P s D K} {τ δ:G.R} (p:Pool q τ δ)
lemma weight:IsWeight (@p.ht) where
  isLegal:=p.legal_ht
  nonneg U:=by
    obtain ⟨_,_,k,e⟩:=p.minimum U
    rw [e];exact add_nonneg (p.nonneg k) (mul_nonneg p.lip_nn (rink_nonneg ..))
  prod_le U V:=by
    obtain ⟨_,_,k,e⟩:=p.minimum U
    obtain ⟨_,_,j,d⟩:=p.minimum V
    obtain ⟨_,t,w⟩:=p.prod k j
    apply (p.offered _ t).trans
    rw [e,d,rink_prod]
    linarith
  grade U f:=by
    obtain ⟨V,_,k,e⟩:=p.minimum U
    obtain ⟨_,_,h,g,le,-⟩:=p.grade f k
    rw [e]
    apply (add_le_add (p.offered _ h) (p.offered _ g)).trans
    linarith [mul_le_mul_of_nonneg_left (rink_grade U V f) p.lip_nn]
lemma pay (μ:G.R) (m:δ≤μ) (n:factor q≤μ*τ)
    (U:q.C.Zone A) (f:K.Arr A B) :
    p.ht (U.ker f)+p.ht (U.image f)+back q U f≤(1+μ)*p.ht U:=by
  obtain ⟨V,x,k,e⟩:=p.minimum U
  obtain ⟨_,_,h,g,-,le⟩:=p.grade f k
  rw [e]
  apply (add_le_add (add_le_add (p.offered _ h) (p.offered _ g)) (back_lip q U V f)).trans
  linarith [mul_le_mul_of_nonneg_left (rink_grade U V f) p.lip_nn,
    mul_le_mul_of_nonneg_right m (p.nonneg k),mul_le_mul_of_nonneg_right n (rink_nonneg U V)]
lemma change (U V:q.C.Zone A):p.ht U≤p.ht V+τ*rink U V:=by
  obtain ⟨W,_,k,e⟩:=p.minimum V
  rw [e]
  apply (p.offered U k).trans
  linarith [mul_le_mul_of_nonneg_left (rink_tri U V W) p.lip_nn]
abbrev gauge (μ:G.R) (m:δ≤μ) (n:factor q≤μ*τ):QGauge G P s D K where
  toQBar:=q
  δ:=μ
  δ_nonneg:=p.pct_nn.trans m
  lip:=τ
  lip_nonneg:=p.lip_nn
  ht:=p.ht
  ht_isWeight:=p.weight
  ht_grade:=p.pay μ m n
  ht_change:=p.change
end Pool
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
abbrev Trace (X X':C.Obj):=((HX.Obj.prod X X')).Sub
def Match (r:Trace X X') (x:X.El o) (x':X'.El o):=((r).contains (x.pair x'))
def DomLower (f:(HX.Hom X Y)) (r:Trace X X') (s:Trace Y Y') :=
  f.image r.dom ≤ s.dom∧f.image r.ker ≤ s.ker
structure Partial (r:Trace X X'):Prop where
  vert:r.vert = ⊥
  range:r.range = ⊤
structure Frames (r:Trace X X') (L U:X.Sub):Prop extends Partial r where
  ker:r.ker=L
  dom:r.dom=U
structure Sends (r:Trace X X') (s:Trace Y Y') (f:(HX.Hom X Y)) (f':(HX.Hom X' Y')):Prop where
  source:Partial r
  target:Partial s
  sends {o:Obs G} {x:X.El o} {x':X'.El o} :
    Match r x x'→Match s (f x) (f' x')
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
namespace Match
variable {x y:X.El o} {x' y':X'.El o}
lemma zero:Match r (0:X.El o) 0:=by simp [Match]
lemma add (h:Match r x x') (k:Match r y y'):Match r (x+y) (x'+y') :=
  by rw [Match,show (x+y).pair (x'+y')=x.pair x'+y.pair y' by apply El.ext <;> simp];exact r.add_mem h k
lemma neg (h:Match r x x'):Match r (-x) (-x') :=
  by rw [Match,show (-x).pair (-x') = -(x.pair x') by apply El.ext <;> simp];exact r.neg_mem h
lemma sub (h:Match r x x') (k:Match r y y'):Match r (x-y) (x'-y'):=by
  simpa [sub_eq_add_neg] using h.add k.neg
lemma dom (h:Match r x x'):((r.dom).contains x):=Sub.mem_dom.mpr ⟨_,h⟩
lemma diff (h:Match r x x') (k:Match r y x'):((r.ker).contains (x-y)) :=
  Sub.mem_ker.mpr (show Match r (x-y) 0 by simpa using h.sub k)
end Match
namespace Partial
variable (h:Partial r)
include h
lemma lift (x':X'.El o):∃ x,Match r x x' :=
  Sub.mem_range.mp (by simp [h.range])
lemma eq {x:X.El o} {x' y'} (m:Match r x x') (n:Match r x y'):x'=y' :=
  sub_eq_zero.mp <| Sub.mem_bot.mp <| h.vert.le <|
    Sub.mem_vert.mpr (show Match r 0 (x'-y') by simpa using m.sub n)
lemma frame:Frames r r.ker r.dom:=⟨h,rfl,rfl⟩
lemma pull_iff {x:X.El o} {x'} (m:Match r x x') (D:X'.Sub) :
    ((r.relPreimage D).contains x)↔((D).contains x'):=by
  rw [Sub.mem_relPreimage]
  refine ⟨?_,fun k=>⟨_,k,m⟩⟩
  rintro ⟨y',k,e⟩
  rwa [h.eq m e]
end Partial
def Trace.down (r:Trace X X'):=r.relImage
lemma Trace.legal_down:Legal (@Trace.down G κ C):=by unfold down;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Sub.legal_relImage w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12))))))))
lemma mem_down {x':X'.El o} :
    ((r.down U).contains x') ↔ ∃ x,(U).contains x∧Match r x x':=Sub.mem_relImage
lemma Match.down {x:X.El o} {x'} (m:Match r x x') (a:((U).contains x)):((r.down U).contains x') :=
  mem_down.mpr ⟨_,a,m⟩
lemma down_mono (r:Trace X X'):Monotone r.down:=by
  intro _ _ h _ _ k
  obtain ⟨_,l,m⟩:=mem_down.mp k
  exact m.down (h l)
namespace Frames
lemma of_match
    (uniq:∀ {x:X.El ⊤} {x' y'},Match r x x'→Match r x y'→x'=y')
    (lift:∀ x':X'.El ⊤, ∃ x,Match r x x')
    (lower:∀ x:X.El ⊤, Match r x 0↔((L).contains x))
    (upper:∀ x:X.El ⊤, (∃ x',Match r x x')↔((U).contains x)) :
    Frames r L U:=by
  refine ⟨⟨?_,?_⟩,Sub.ext (fun x=>Sub.mem_ker.trans (lower x)),
    Sub.ext (fun x=>Sub.mem_dom.trans (upper x))⟩
  · apply Sub.ext;intro x
    rw [Sub.mem_vert,Sub.mem_bot]
    exact ⟨fun h=>uniq h Match.zero,by rintro rfl;exact Match.zero⟩
  · apply Sub.ext;intro x
    exact iff_of_true (Sub.mem_range.mpr (lift x)) (by simp)
variable (h:Frames r L U)
include h
lemma lower {x:X.El o}:Match r x 0↔((L).contains x) :=
  by rw [← h.ker];exact Sub.mem_ker.symm
lemma upper {x:X.El o} {x'} (m:Match r x x'):((U).contains x) :=
  by rw [← h.dom];exact m.dom
lemma post {x:X.El o} (a:((U).contains x)):∃ x',Match r x x' :=
  Sub.mem_dom.mp (h.dom.ge a)
lemma lower_iff {x:X.El o} {x'} (m:Match r x x'):((L).contains x)↔x'=0 :=
  ⟨fun a=>h.eq m (h.lower.mpr a),by rintro rfl;exact h.lower.mp m⟩
lemma down:r.down U = ⊤ := by
  apply top_unique
  intro _ x _
  obtain ⟨_,m⟩:=h.lift x
  exact m.down (h.upper m)
lemma down_iff {x:X.El o} {x'} (m:Match r x x') (D:X.Sub) :
    ((r.down D).contains x')↔((D⊔L).contains x):=by
  rw [mem_down,Sub.mem_sup]
  constructor
  · rintro ⟨y,k,j⟩
    exact ⟨_,k,_,h.ker.le (m.diff j),by abel⟩
  · rintro ⟨y,k,l,a,rfl⟩
    exact ⟨_,k,by simpa using m.sub (h.lower.mpr a)⟩
lemma dim_down (D:X.Sub) :
    (r.down D).dim=(D⊓U).dim - (D⊓L).dim:=by
  let t:=r⊓D.prod ⊤
  have k:t.ker=D⊓L:=by
    apply Sub.ext;intro x;rw [← h.ker];simp [t,and_comm]
  have d:t.dom=D⊓U:=by
    apply Sub.ext;intro x;rw [← h.dom];simp [t,Sub.mem_dom,and_comm]
  have v:t.vert = ⊥ := by
    rw [← h.vert]
    apply Sub.ext;intro x;simp [t]
  have g:=t.dim_vert_add_dom.trans t.dim_ker_add_range.symm
  rw [v,d,k,Sub.dim_bot] at g
  change t.range.dim=_
  linarith
lemma dim:X'.dim=U.dim - L.dim:=by
  have g:=r.dim_vert_add_dom.trans r.dim_ker_add_range.symm
  rw [h.vert,h.range,h.dom,h.ker,Sub.dim_bot,Sub.dim_top] at g
  linarith
end Frames
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G:Scale} {K:Sig G} {C:HX G K}
namespace Compiler
variable {q:Compiler C} {I:Obj.{3}} {d:I→(fixed ℝ)}
lemma Fast.pull {a:I→K.Wire} {U:∀ i,C.Zone (a i)} (hU:q.Fast d U)
    {J:Obj.{3}} (g:J→I) (hg:IsInternal g:=by assumption) :
    q.Fast (fun j=>d (g j)) (fun j=>U (g j)) :=
  q.pull g hg hU
lemma Fast.relax {a:I→K.Wire} {U:∀ i,C.Zone (a i)} (hU:q.Fast d U)
    {e:I→(fixed ℝ)} (le:∀ i,d i≤e i):q.Fast e U :=
  q.mono hU le
lemma Fast.legal {a:I→K.Wire} {U:∀ i,C.Zone (a i)} (hU:q.Fast d U)
    (ha:Legal a:=by assumption):Legal U:=by
  refine legal_fun fun P g hg => ?_
  apply plot_iff_legal.mpr
  exact q.sparse (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (ha w1) (Plot.app (Plot.asLegal hg w1) w4)))))) (hU.pull g hg.internal)
variable {P:Probe} (g:I→P)
  (a b:P→K.Wire) {U:∀ i,C.Zone (a (g i))}
lemma Fast.product {V:∀ i,C.Zone (b (g i))}
    (hU:q.Fast d U) (hV:q.Fast d V)
    (hg:IsInternal g:=by assumption)
    (ha:Legal a:=by exact (fun w0=>(ha w0))) (hb:Legal b:=by (first | (exact (fun w0=>(ha w0))) | (exact (fun w0=>(hb w0))))) :
    q.Fast (fun i=>d i+4) (fun i=>(U i).prod (V i)) :=
  q.prod g hg ha hb hU hV
lemma Fast.image (f:∀ p,K.Arr (a p) (b p)) (hU:q.Fast d U)
    (hg:IsInternal g:=by assumption)
    (ha:Legal a:=by (first | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Knobs.Coherent.legal_prod w1) (Plot.app (ha w1) w4)) (Plot.app (ha w1) w4)))))) | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Knobs.Coherent.legal_prod w1) (Plot.app (ha w1) w4)) (Plot.app (hb w1) w4)))))))) (hb:Legal b:=by exact (fun w0=>(ha w0)))
    (hf:Legal f:=by (first | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Knobs.legal_add w1) (Plot.app (ha w1) w4)))))) | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Knobs.Coherent.legal_fst w1) (Plot.app (ha w1) w4)) (Plot.app (ha w1) w4)))))) | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Knobs.Coherent.legal_fst w1) (Plot.app (ha w1) w4)) (Plot.app (hb w1) w4)))))))) :
    q.Fast (fun i=>d i+4) (fun i=>(U i).image (f (g i))) :=
  (q.imageKer g f hg ha hb hf hU).1
lemma Fast.ker (f:∀ p,K.Arr (a p) (b p)) (hU:q.Fast d U)
    (hg:IsInternal g:=by assumption)
    (ha:Legal a:=by (first | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Knobs.Coherent.legal_prod w1) (Plot.app (ha w1) w4)) (Plot.app (ha w1) w4)))))) | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Knobs.Coherent.legal_prod w1) (Plot.app (ha w1) w4)) (Plot.app (hb w1) w4)))))))) (hb:Legal b:=by (first | (exact (fun w0=>(ha w0))) | (exact (fun w0=>(hb w0)))))
    (hf:Legal f:=by (first | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Knobs.legal_sub w1) (Plot.app (ha w1) w4)))))) | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_hsub w1) (Plot.app (Plot.app (Knobs.Coherent.legal_prod w1) (Plot.app (ha w1) w4)) (Plot.app (hb w1) w4))) (Plot.app (hb w1) w4)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp w1) (Plot.app (Plot.app (Knobs.Coherent.legal_prod w1) (Plot.app (ha w1) w4)) (Plot.app (hb w1) w4))) (Plot.app (ha w1) w4)) (Plot.app (hb w1) w4)) (Plot.app (hf w1) w4)) (Plot.app (Plot.app (Knobs.Coherent.legal_fst w1) (Plot.app (ha w1) w4)) (Plot.app (hb w1) w4)))) (Plot.app (Plot.app (Knobs.Coherent.legal_snd w1) (Plot.app (ha w1) w4)) (Plot.app (hb w1) w4))))))))) :
    q.Fast (fun i=>d i+4) (fun i=>(U i).ker (f (g i))) :=
  (q.imageKer g f hg ha hb hf hU).2
lemma Fast.sup {V:∀ i,C.Zone (a (g i))}
    (hU:q.Fast d U) (hV:q.Fast d V)
    (hg:IsInternal g:=by assumption) (ha:Legal a:=by assumption) :
    q.Fast (fun i=>d i+8) (fun i=>U i⊔V i) :=
  ((hU.product g a a hV).image g _ a (fun _=>Knobs.add _)).relax (by intro;linarith)
lemma Fast.inf {V:∀ i,C.Zone (a (g i))}
    (hU:q.Fast d U) (hV:q.Fast d V)
    (hg:IsInternal g:=by assumption) (ha:Legal a:=by assumption) :
    q.Fast (fun i=>d i+12) (fun i=>U i⊓V i) :=
  (((hU.product g a a hV).ker g _ a (fun _=>Knobs.sub _)).image
    g (fun p=>Knobs.prod (a p) (a p)) a (fun _=>Knobs.fst _ _)).relax (by intro;linarith)
lemma Fast.whereIn (f:∀ p,K.Arr (a p) (b p)) {V:∀ i,C.Zone (b (g i))}
    (hU:q.Fast d U) (hV:q.Fast d V)
    (hg:IsInternal g:=by assumption)
    (ha:Legal a:=by assumption) (hb:Legal b:=by assumption)
    (hf:Legal f:=by assumption) :
    q.Fast (fun i=>d i+12) (fun i=>(U i).whereIn (f (g i)) (V i)) :=
  (((hU.product g a b hV).ker g _ b
    (fun p=>(f p).comp (Knobs.fst ..) - Knobs.snd _ _)).image
    g (fun p=>Knobs.prod (a p) (b p)) a (fun _=>Knobs.fst _ _)).relax (by intro;linarith)
lemma fast_pi (q:Compiler C) {D:P→Obj.{0}} [∀ p,G.Small (D p)]
    (A:∀ p,D p→K.Wire) (U:∀ i k,C.Zone (A (g i) k))
    (hd:∀ i,0≤d i)
    (h:∀ {J:Obj.{3}} (u:J→I) (_:IsInternal u)
       (k:∀ j,D (g (u j))),Boxed k →
       q.Fast (fun j=>d (u j)) (fun j=>U (u j) (k j)))
    (hg:IsInternal g:=by assumption)
    (hD:Legal D:=by assumption) (hA:Legal A:=by assumption) :
    q.Fast (fun i=>d i+4) (fun i=>Zone.pi (U i)):=by
  have leg (i):Legal (U i):=by
    refine legal_fun fun Q k hk => ?_
    exact plot_iff_legal.mpr
      ((h (fun _=>i) (isInternal_const _ i) k hk.asLegal.isBoxed).legal (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (hA w1) (legal_auto _ w1)) (Plot.app (Plot.asLegal hk w1) w4)))))))
  simp only [Zone.pi,ite_eq_left (And.intro
    (show Legal (A (g _)) from by exact (fun w0=>(Plot.app (hA w0) (legal_auto _ w0)))) (leg _))]
  exact q.pi g U hg hD hA hd h
end Compiler
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS.Init
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} {I:NSA.Obj.{0}} [G.Small I] {X Y:C.Obj}
def mux (p:I→((HX.Hom X X))) (U:I→X.Sub):X.Sub :=
  (HX.Obj.Sub.join (fun i=>(p i).image (U i)))
private lemma rankImageLegal {p:I→HX.Hom X Y} {U:I→X.Sub}
    (hp:Legal p) (hu:Legal U):Legal (fun i=>(p i).image (U i)) :=
  fun _=>plot_fun fun J _ _ a =>
    Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J)
      (legal_auto X J)) (legal_auto Y J)) (Plot.app (hp J) a)) (Plot.app (hu J) a)
lemma image_mux_le {p:I→((HX.Hom X X))} {q:I→((HX.Hom Y Y))}
    {U:I→X.Sub} {V:I→Y.Sub}
    (f:(HX.Hom X Y)) (g:I→I)
    (inter:∀ i,f.comp (p i)=(q (g i)).comp f)
    (acts:∀ i,f.image (U i)≤V (g i))
    (lp:Legal p:=by assumption) (lu:Legal U:=by assumption) :
    f.image (mux p U) ≤ mux q V:=by
  have l:=rankImageLegal lp lu
  rw [mux,mux,f.image_join l]
  have lf:Legal (fun _:I=>f) :=
    fun _=>plot_fun fun J _ _ _=>legal_auto f J
  refine Sub.join_le (hU:=rankImageLegal lf l) fun i => ?_
  rw [← Hom.image_comp,inter,Hom.image_comp]
  exact ((q _).image_mono (acts i)).trans <| Sub.le_join (fun i=>(q i).image (V i)) (g i)
structure Stereo (p:I→((HX.Hom X X))) (g:I→I→((HX.Hom X X))):Prop where
  legal_p:Legal p
  full:((HX.Hom.sum (fun i=>p i)))=Hom.id X
  square (i):(p i).comp (p i)=p i
  disj {i j}:i≠j→(p i).comp (p j)=0
  inj (i j):(g i j).Injective
  move (i j):(g i j).comp (p i)=(p j).comp (g i j)
structure MonoTrack (p:I→((HX.Hom X X))) (g:I→I→((HX.Hom X X))) (W:X.Sub):Prop where
  lane (i):(p i).image W≤W
  stable (i j):(g i j).image W≤W
variable {p:I→((HX.Hom X X))} {g:I→I→((HX.Hom X X))} {U V:I→X.Sub} {W Z:X.Sub}
omit [G.Small I] in
lemma MonoTrack.sup (h:MonoTrack p g W) (k:MonoTrack p g Z):MonoTrack p g (W⊔Z) where
  lane i:=by rw [Hom.image_sup];exact sup_le_sup (h.lane i) (k.lane i)
  stable i j:=by rw [Hom.image_sup];exact sup_le_sup (h.stable i j) (k.stable i j)
namespace Stereo
variable (h:Stereo p g)
include h
lemma parts_inj:(Hom.pi p).Injective:=by
  have full:(Hom.codiag I X).comp (Hom.pi p)=Hom.id _:=h.full
  intro s x y e
  simpa [← Hom.comp_apply,full] using congrArg (fun z=>Hom.codiag I X z) e
lemma dim_mux (lu:Legal U:=by (first | (exact (fun _=>(plot_fun (fun w1 _ _ _=>(legal_auto W w1))))) | (exact (fun w0=>(lu w0))))) :
    (mux p U).dim=Scale.sum fun i=>((p i).image (U i)).dim:=by
  have lp:=h.legal_p
  have lA:Legal (fun _:I=>X) :=
    fun _=>plot_fun fun J _ _ _=>legal_auto X J
  have li:=rankImageLegal lp lu
  have sing (i) :
      (Hom.pi p).comp (p i)=(Hom.single (fun _:I=>X) i).comp (p i):=by
    refine Hom.ext fun x=>Obj.El.pi_ext fun j => ?_
    rw [Hom.comp_apply,Hom.comp_apply,Hom.eval_pi lA lp, ← Hom.comp_apply]
    by_cases e:j=i
    · subst j;rw [h.square,Hom.eval_single_self lA]
    · rw [h.disj e,Hom.zero_apply,Hom.eval_single_of_ne e lA]
  rw [← h.parts_inj.dim_image,mux,(Hom.pi p).image_join li,
    ← Sub.dim_pi (A:=fun _:I=>X) (fun i=>(p i).image (U i)) lA li,
    Sub.pi_eq_join lA li]
  simp only [← Hom.image_comp,sing]
lemma mux_const (k:MonoTrack p g W):mux p (fun _=>W)=W:=by
  have lp:=h.legal_p
  have lc:Legal (fun _:I=>W) :=
    fun _=>plot_fun fun J _ _ _=>legal_auto W J
  apply le_antisymm (Sub.join_le k.lane (rankImageLegal lp lc))
  rw [Sub.le_iff]
  intro x hx
  rw [← Hom.id_apply x, ← h.full,Hom.sum_apply lp]
  have la:Legal (fun i=>p i x) :=
    fun _=>plot_fun fun J _ _ a =>
      Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J)
        (legal_auto X J)) (legal_auto X J)) (Plot.app (lp J) a)) (legal_auto x J)
  exact Sub.sum_mem_join (fun i=>(p i).mem_image_of_mem hx) la
lemma dim_lanes (k:MonoTrack p g W) (i:I) :
    W.dim=G.res (hcard I)*((p i).image W).dim:=by
  have le i j:((p i).image W).dim≤((p j).image W).dim:=by
    rw [← (h.inj i j).dim_image, ← Hom.image_comp,h.move,Hom.image_comp]
    exact Sub.dim_mono ((p j).image_mono (k.stable i j))
  conv_lhs =>
    rw [← h.mux_const k,h.dim_mux (U:=fun _=>W)
      (fun _=>plot_fun fun J _ _ _=>legal_auto W J)]
  rw [← Scale.sum_const]
  congr 1
  funext j
  exact le_antisymm (le j i) (le i j)
variable [HFinite I] [Nonempty I]
lemma dim_avg (k:∀ i,MonoTrack p g (U i)) (lu:Legal U:=by (first | (exact (fun w0=>(lu w0))) | (exact (fun w0=>(lv w0))) | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Sub.legal_sup w1) (legal_auto X w1)) (Plot.app (lu w1) w4)) (Plot.app (lv w1) w4)))))))) :
    (mux p U).dim=ravg fun i=>(U i).dim:=by
  letI:Testable I:=Scale.Small.testable G I
  have lp:=h.legal_p
  have n:G.res (hcard I)≠0:=by
    intro e
    have t:=ravg_const (I:=I) (1:G.R)
    rw [ravg,rexpect_unif (by exact (fun _=>(plot_fun (fun w1 _ _ _=>(legal_auto _ w1))))),e,div_zero] at t
    exact zero_ne_one t
  rw [h.dim_mux,ravg,rexpect_unif (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto X w1)) (Plot.app (lu w1) w4)))))),eq_div_iff n,mul_comm, ← Scale.sum_mul _ (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto X w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w1) (legal_auto X w1)) (legal_auto X w1)) (Plot.app (lp w1) w4)) (Plot.app (lu w1) w4)))))))]
  congr 1
  exact funext fun i=>(h.dim_lanes (k i) i).symm
lemma dim_inf (k:∀ i,MonoTrack p g (U i)) (l:∀ i,MonoTrack p g (V i))
    (lu:Legal U:=by assumption) (lv:Legal V:=by assumption) :
    (mux p U⊓mux p V).dim=ravg fun i=>(U i⊓V i).dim:=by
  letI:Testable I:=Scale.Small.testable G I
  have lp:=h.legal_p
  have s:mux p U⊔mux p V=mux p (fun i=>U i⊔V i):=by
    unfold mux;simp only [Hom.image_sup]
    exact (Sub.join_sup (rankImageLegal lp lu) (rankImageLegal lp lv)).symm
  apply add_right_cancel (b:=(mux p U⊔mux p V).dim)
  rw [Sub.dim_inf_add_sup,s,
    h.dim_avg k,h.dim_avg l,h.dim_avg (U:=fun i=>U i⊔V i) (fun i=>(k i).sup (l i)),
    ← ravg_add (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto X w1)) (Plot.app (lu w1) w4)))))) (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto X w1)) (Plot.app (lv w1) w4)))))), ← ravg_add (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto X w1)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf w1) (legal_auto X w1)) (Plot.app (lu w1) w4)) (Plot.app (lv w1) w4))))))) (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto X w1)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup w1) (legal_auto X w1)) (Plot.app (lu w1) w4)) (Plot.app (lv w1) w4)))))))]
  simp only [Sub.dim_inf_add_sup]
end Stereo
end OAI.NumberTheory.RFS.Init
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Run
open Oracle ShelfModel Filter
def size:(fixed ℕ):=horizonN^capacity
def dial:Hy Clock :=
  (Prog.read ((_:(_:PUnit.{1})×ℝ)×ℕ) (fun ρ=>Clock) (fun ρ=>schedule ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>ℝ) _ Prog.empty (precision)) (size)) _ (zc (fun w0=>(zx (size) (zs (ℕ)) (fun w1 w2=>(zx (precision) (zs (ℝ)) (fun w3 w4=>(zb (zg (zm (zm zk w4) w2) (zs (Clock)))))))))))
private def sampleN (i:Sample):=max i.idx (horizonCount i.idx)
private lemma sampleN_rep:Rep .first horizonN sampleN :=
  SimpleLift.u1 (fun x=>max x (horizonCount x)) repr_idx
private lemma size_rep :
    Rep .first size (fun i=>sampleN i^i.head.budget) :=
  ppow sampleN_rep repr_capacity
lemma size_bound {α:Type} {s:Hy (Finset α)} (h:Fits s) :
    (readProp ((_:(_:PUnit.{1})×Finset α)×ℕ) (fun ρ => #ρ.1.2≤ρ.2) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>Finset α) _ Prog.empty (s)) (size))):=by
  obtain ⟨k,h⟩:=h
  rw [abs_of_pos horizon_inf.1,max_eq_right (by (exact Much.le_two horizon_inf.right horizon_inf.left)),abs_one,mul_one] at h
  obtain ⟨r,X,hX⟩:=(rep_std .first (Finset α)).exists_rep s
  have hn:=sampleN_rep.reidx r
  have hc:=repr_capacity.reidx r
  have h1:=(ple (card_rep hX) (pnp k (phnat hn))).mp ((le_abs_self _).trans h)
  have h2:=(ple (rep_std _ k) hc).mp (capacity_large k)
  have h3:=(plt (rep_std _ 1) hn).mp (horizonN_gt 1)
  apply (zq (Γ:=((_:(_:PUnit.{1})×Finset α)×ℕ)) (F:=fun ρ => #ρ.1.2≤ρ.2)
    (zm (zm zk hX) (size_rep.reidx r))).mpr
  filter_upwards [h1,h2,h3] with i a g p
  exact le_trans (by exact_mod_cast a) (Nat.pow_le_pow_right (by omega) g)
lemma horizon:horizonN ≤ size:=by
  apply (ple sampleN_rep size_rep).mpr
  filter_upwards [(ple (rep_std _ 1) repr_capacity).mp (capacity_large 1)] with i h
  exact Nat.le_self_pow (by omega) _
private def sampleL (i:Sample):=Real.log (Real.log (sampleN i))
private def sampleP (i:Sample) :=
  max 2 (Real.exp (sampleL i/Real.log (Real.log (sampleL i))))
private lemma sampleL_rep :
    Rep .first (hlog (hlog horizonH)) sampleL :=
  Lift.rep_map Real.log (Lift.rep_map Real.log (phnat sampleN_rep))
private lemma sampleP_rep:Rep .first precision sampleP :=
  pmax (rep_std _ (2:ℝ)) (Lift.rep_map Real.exp
    (pd sampleL_rep (Lift.rep_map Real.log (Lift.rep_map Real.log sampleL_rep))))
private lemma dial_rep :
    Rep .first dial (fun i=>schedule (sampleP i) (sampleN i^i.head.budget)) :=
  zr (zm (zm zk sampleP_rep) size_rep)
private lemma width_rep :
    Rep .first width (fun i=>Real.exp (Real.exp (17/16*sampleL i))) :=
  Lift.rep_map Real.exp (Lift.rep_map Real.exp
    (pm (pd (rep_std _ (17:ℝ)) (rep_std _ (16:ℝ))) sampleL_rep))
lemma window :
    (readProp ((_:PUnit.{1})×Clock) (fun ρ=>ρ.2.OK) (Prog.push _ (fun ρ=>Clock) _ Prog.empty (dial))) ∧
    (readProp ((_:(_:(_:(_:PUnit.{1})×Clock)×ℕ)×ℕ)×ℝ) (fun ρ => ↑(ρ.1.1.1.2.span (ρ.1.1.2+ρ.1.1.2)) * ↑ρ.1.2≤ρ.2) (Prog.push _ (fun ρ=>ℝ) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>Clock) _ Prog.empty (dial)) (capacity)) (size)) (width))):=by
  let tower:=fun k:ℕ => ⌈Real.exp (Real.exp (Real.exp (Real.exp (1000*(k:ℝ)))))⌉₊
  have h:=(ple (SimpleLift.u1 tower repr_capacity) repr_idx).mp (capacity_small tower)
  have g:=(ple (rep_std _ 1) repr_capacity).mp (capacity_large 1)
  apply (za (zq (Γ:=((_:PUnit.{1})×Clock)) (F:=fun ρ=>ρ.2.OK) (zm zk dial_rep))
    (zq (Γ:=((_:(_:(_:(_:PUnit.{1})×Clock)×ℕ)×ℕ)×ℝ))
      (F:=fun ρ => ↑(ρ.1.1.1.2.span (ρ.1.1.2+ρ.1.1.2)) * ↑ρ.1.2≤ρ.2)
      (zm (zm (zm (zm zk dial_rep) repr_capacity) size_rep) width_rep))).mpr
  filter_upwards [g,h] with i hk hi
  exact scheduled hk (sampleN i) (hi.trans (le_max_left _ _))
end Run
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj}
namespace Sizes
end Sizes
open scoped Sizes
namespace Obj.Sub
def delta (U V:X.Sub):G.R:=U.leak V+V.leak U
lemma legal_delta:Legal (@delta G _ C):=by unfold delta;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Scale.legal_add w9) (Plot.app (Plot.app (Plot.app (legal_leak w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12)) (Plot.app (Plot.app (Plot.app (legal_leak w9) ((w4.reindex w6).reindex w10)) w12) (w8.reindex w10))))))))))
variable (U V W:X.Sub)
lemma delta_comm:U.delta V=V.delta U:=add_comm ..
lemma delta_nonneg:0≤U.delta V:=by exact add_nonneg (U.leak_nonneg V) (V.leak_nonneg U)
@[simp] theorem delta_self:U.delta U=0:=by simp [delta]
@[simp] theorem delta_bot:U.delta ⊥ = U.dim:=by simp [delta]
@[simp] theorem bot_delta:(⊥ : X.Sub).delta U=U.dim:=by simp [delta]
lemma delta_eq:U.delta V=(U⊔V).dim - (U⊓V).dim:=by
  rw [delta,leak_eq,leak,inf_comm V]
  abel
lemma delta_le_dim:U.delta V≤X.dim:=by rw [delta_eq];exact (sub_le_self _ (U⊓V).dim_nonneg).trans (U⊔V).dim_le
lemma delta_triangle:U.delta W≤U.delta V+V.delta W:=by
  (simp only [delta] at *; linarith [U.leak_triangle V W,W.leak_triangle V U])
@[simp] theorem delta_eq_zero:U.delta V=0↔U=V:=by
  rw [delta,add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..),
    leak_eq_zero,leak_eq_zero]
  exact le_antisymm_iff.symm
end Obj.Sub
namespace Sizes
end Sizes
namespace Hom
variable (f:(HX.Hom X Y)) (U U':X.Sub) (V V':Y.Sub)
def stop (U:X.Sub) (V:Y.Sub):X.Sub:=U⊓f.preimage V
def pass (U:X.Sub) (V:Y.Sub):Y.Sub:=f.image U⊔V
lemma legal_pass:Legal (@pass G _ C):=by unfold pass;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Sub.legal_sup w17) (((w8.reindex w10).reindex w14).reindex w18)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) (w16.reindex w18))) w20))))))))))))
lemma dim_stop_pass:(f.stop U V).dim+(f.pass U V).dim=U.dim+V.dim:=by
  have e:=f.leak_image U V
  rw [Sub.leak_eq,Sub.leak] at e
  (simp only [stop,pass] at *; linarith )
lemma stop_mono {U U':X.Sub} {V V':Y.Sub} (h:U≤U') (k:V≤V') :
    f.stop U V≤f.stop U' V' :=
  inf_le_inf h (f.preimage_mono k)
lemma pass_mono {U U':X.Sub} {V V':Y.Sub} (h:U≤U') (k:V≤V') :
    f.pass U V≤f.pass U' V' :=
  sup_le_sup (f.image_mono h) k
lemma leak_stop_pass :
    (f.stop U V).leak (f.stop U' V')+(f.pass U V).leak (f.pass U' V') ≤
      U.leak U'+V.leak V':=by
  have h:f.stop (U⊓U') (V⊓V')≤f.stop U V⊓f.stop U' V' :=
    le_inf (f.stop_mono inf_le_left inf_le_left) (f.stop_mono inf_le_right inf_le_right)
  have k:f.pass (U⊓U') (V⊓V')≤f.pass U V⊓f.pass U' V' :=
    le_inf (f.pass_mono inf_le_left inf_le_left) (f.pass_mono inf_le_right inf_le_right)
  (simp only [Sub.leak] at *; linarith [Sub.dim_mono h,Sub.dim_mono k,f.dim_stop_pass (U⊓U') (V⊓V'),f.dim_stop_pass U V])
lemma delta_stop_pass :
    (f.stop U V).delta (f.stop U' V')+(f.pass U V).delta (f.pass U' V') ≤
      U.delta U'+V.delta V':=by
  (simp only [Sub.delta] at *; linarith [f.leak_stop_pass U U' V V',f.leak_stop_pass U' U V' V])
lemma stop_le:f.stop U V≤U:=inf_le_left
lemma image_stop:f.image (f.stop U V)≤V:=image_le.mpr inf_le_right
@[simp] theorem mem_stop {U:X.Sub} {V:Y.Sub} {s:Obs G} {x:X.El s} :
    ((f.stop U V).contains x)↔((U).contains x)∧((V).contains (f x)):=by simp [stop]
@[simp] theorem stop_bot:f.stop U ⊥ = U⊓f.ker:=by simp [stop]
@[simp] theorem pass_bot:f.pass U ⊥ = f.image U:=by simp [pass]
@[simp] theorem id_stop:(id X).stop U U'=U⊓U':=by apply Obj.Sub.ext;intro x;simp
@[simp] theorem id_pass:(id X).pass U U'=U⊔U':=by
  have h:(id X).image U=U:=by apply Obj.Sub.ext;intro x;simp [Hom.mem_image]
  rw [pass,h]
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open HX Obj NSA
namespace Crochet
variable {G:Scale} {k:Sig G} {C:HX G k} {A B:k.Wire}
abbrev via (Y T:C.Zone B):C.Obj:=⟨_,Y⊔T,T,le_sup_right⟩
lemma legal_via:Legal (@via G k C):=by unfold via;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_mk w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (Plot.app (Zone.legal_sup w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12)) w12) (plot_proof _)))))))))
lemma enter (Y T:C.Zone B):Descends Y.obj (via Y T) (Knobs.id _) :=
  ⟨Zone.image_le_iff.mpr (fun _ h=>by erw [HX.act_id];exact (show Y≤(via Y T).num from le_sup_left) h),
    by simp [Zone.obj]⟩
lemma approach {X:C.Zone A} {Y T:C.Zone B} {f:k.Arr A B} (h:X.image f≤Y⊔T) :
    Descends X.obj (via Y T) f:=⟨h,by simp [Zone.obj]⟩
lemma access {Y T:C.Zone B} (e:Y⊓T = ⊥):(enter Y T).hom.Bijective:=by
  apply Hom.Injective.bijective
  · rw [Hom.injective_iff]
    intro x
    induction x using El.ind
    rename_i p h
    erw [Descends.hom_view,Obj.view_eq_zero,Obj.view_eq_zero,HX.act_id]
    intro t
    exact (show Y⊓T≤Y.obj.den from e.le) (Zone.mem_inf.mpr ⟨h,t⟩)
  · rw [Zone.dim_obj]
    change (Y⊔T).dim - T.dim≤Y.dim
    have d:=Y.dim_inf_add_sup T
    rw [e,Zone.dim_bot] at d
    linarith
def baste (X:C.Zone A) (Y T:C.Zone B) (f:k.Arr A B)
    (e:Y⊓T = ⊥) (h:X.image f≤Y⊔T) :
    (HX.Hom X.obj Y.obj) :=
  ((enter Y T).hom.inv (access e)).comp (approach h).hom
lemma legal_baste:Legal (@baste G k C):=by unfold baste;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun _ w22 _ w24=>(plot_fun (fun _ w26 _ _=>(plot_fun (fun w29 w30 _ _=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp w29) (Plot.app (Plot.app (Zone.legal_obj w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (legal_via w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30)) (((w20.reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Zone.legal_obj w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_inv w29) (Plot.app (Plot.app (Zone.legal_obj w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (legal_via w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30)) (((w20.reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom w29) (Plot.app (Plot.app (Zone.legal_obj w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (legal_via w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30)) (((w20.reindex w22).reindex w26).reindex w30))) (Plot.app (Knobs.Coherent.legal_id w29) (Plot.app (legal_wire w29) (Plot.app (Plot.app (Zone.legal_obj w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30))))) (plot_proof _))) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom w29) (Plot.app (Plot.app (Zone.legal_obj w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (legal_via w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30)) (((w20.reindex w22).reindex w26).reindex w30))) ((w24.reindex w26).reindex w30)) (plot_proof _))))))))))))))))))))
lemma baste_eq {X:C.Zone A} {Y T:C.Zone B} {f:k.Arr A B}
    (e:Y⊓T = ⊥) (h:X.image f≤Y⊔T) (l:X.image f≤Y) :
    baste X Y T f e h=X.map Y f l:=by
  refine Hom.ext fun x => ?_
  apply (access e).1
  simp only [baste,Hom.comp_apply,Hom.apply_inv]
  induction x using El.ind
  unfold Zone.map
  erw [Descends.hom_view,Descends.hom_view,Descends.hom_view,Obj.view_eq,HX.act_id,sub_self]
  exact Zone.zero_mem _
end Crochet
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Growth
structure Script where
  K:Type
  [field:Field K]
  [numberField:NumberField K]
  [galois:IsGalois ℚ K]
  S:NSA.Obj.{0}
  n:(fixed ℕ)
  [idx:HIdx S]
  [ne:Nonempty S]
  [fits:Fits S n]
instance rinst3ea620a3:rankInstanceType (@Script.field) := @Script.field
instance rinst163f3362:rankInstanceType (@Script.numberField) := @Script.numberField
instance rinst4506fc9a:rankInstanceType (@Script.galois) := @Script.galois
instance rinst6943aa9e:rankInstanceType (@Script.idx) := @Script.idx
instance rinsta0af253e:rankInstanceType (@Script.ne) := @Script.ne
instance rinst54a61a28:rankInstanceType (@Script.fits) := @Script.fits
def qExponent (n:(fixed ℕ)) (p:Nat.Primes):ℝ →+ (fixed ℤ) :=
  Classical.epsilon fun f=>∀ d:ℝ,
    HasSt ((f d:(fixed ℝ))/n) (d/Real.log p.val)
def qScalar {K:Type} [Field K] (n:(fixed ℕ)) (p:Nat.Primes) (d:ℝ):Hy K :=
  (Prog.read ((_:PUnit.{1})×ℤ) (fun ρ=>K) (fun ρ=>(p.val:K)^ρ.2) (Prog.push _ (fun ρ=>ℤ) _ Prog.empty (qExponent n p d)) _ (zc (fun w0=>(dischargeFixed _ _ _ (qExponent n p d) _ (zs (ℤ)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (K)))))))))
namespace Op
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
def qpow (n:(fixed ℕ)) (p:Nat.Primes) (d:ℝ):Op S K G:=scalar (qScalar n p d)
def DivAt (n:(fixed ℕ)) {p:Nat.Primes} (v:FinEmb K p) (d:ℝ) (A:Op S K G):Prop :=
  (qpow n p (-d)*A).IntegralAt v
end Op
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Script
open OAI.NumberTheory.RankCircuits
variable (D:Script)
abbrev R:=Op D.S D.K Gate
abbrev Br:=Gal(D.K/ℚ)
def g:ℝ:=Module.finrank ℚ D.K
lemma g_pos:0<D.g:=Nat.cast_pos.mpr Module.finrank_pos
def wt (_:FinPlace D.K):ℝ:=D.g⁻¹
lemma wt_pos (u:FinPlace D.K):0<D.wt u:=inv_pos.mpr D.g_pos
def emb {q:Nat.Primes} (u:FinEmb D.K q) (σ:D.Br):FinEmb D.K q:=u.comp σ
def Block {q:Nat.Primes} (u:FinEmb D.K q) (σ τ:D.Br):Prop :=
  IsInertia u (σ*τ⁻¹)
abbrev Bop:=D.Br→D.R
abbrev pow (q:Nat.Primes) (d:ℝ):D.R:=Op.qpow D.n q d
def lift:D.R →+* D.Bop where
  toFun T _:=T
  map_one':=rfl
  map_zero':=rfl
  map_add' _ _:=rfl
  map_mul' _ _:=rfl
@[simp] theorem lift_apply (T:D.R) (σ:D.Br):D.lift T σ=T:=rfl
def proj (s:Set D.Br):D.Bop:=s.indicator 1
def single (σ:D.Br) (T:D.R):D.Bop:=D.proj {σ}*D.lift T
namespace Bop
variable {D}
def Good (T:D.Bop):Prop:=∀ σ,(T σ).Good D.n
def Costs (T:D.Bop) (c:ℝ):Prop:=∀ σ,(T σ).cost D.n≤c
def Rat (T:D.Bop):Prop:=∀ σ,(T σ).Rat D.n
def Pure (T:D.Bop):Prop:=∀ σ,(T σ).Pure
def Scalar (T:D.Bop):Prop:=∀ σ,(T σ).Scalar
def IntegralAt (T:D.Bop) {q:Nat.Primes} (u:FinEmb D.K q):Prop :=
  ∀ σ,(T σ).IntegralAt (D.emb u σ)
def BlockConst (T:D.Bop) {q:Nat.Primes} (u:FinEmb D.K q):Prop :=
  ∀ σ τ,D.Block u σ τ→T σ=T τ
def Local (T:D.Bop) {q:Nat.Primes} (u:FinEmb D.K q):Prop :=
  ∀ σ,(T σ).Local (D.emb u σ)
def DivAt (T:D.Bop) {q:Nat.Primes} (u:FinEmb D.K q) (d:ℝ):Prop :=
  ∀ σ,(T σ).DivAt D.n (D.emb u σ) d
end Bop
end OAI.NumberTheory.RFS.Script
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA
open OAI.NumberTheory.RankCircuits.Square (Stamp)
namespace Fee
variable (D:Script)
abbrev BranchMat:=Gal(D.K/ℚ)→Op D.S D.K Gate
def OkMat (A:BranchMat D):Prop:=∀ g,(A g).Good D.n∧(A g).Pure
structure Probe where
  N:ℕ
  block:(Arr D.S (fixed (Fin N)))
  thinner:Fin N→Option Stamp
  A:BranchMat D
  B:BranchMat D
  extra:Finset (BranchMat D)
  okA:OkMat D A
  okB:OkMat D B
  okExtra:∀ x∈extra,OkMat D x
  inv₁:B*A=1
  inv₂:A*B=1
end Fee
structure Fee (D:Script) where
  slot:Stamp
  probe:Option (Fee.Probe D)
namespace Fee
variable {D:Script}
def ordinary (s:Stamp):Fee D:=⟨s,none⟩
structure Valid (M:Menu) (f:Fee D):Prop where
  mem:f.slot∈M
  thinner {p}:f.probe=some p → ∀ i t,p.thinner i=some t→t∈M∧t.Thin f.slot
variable {M M':Menu} {f:Fee D} {s:Stamp}
lemma valid_ordinary (hs:s∈M):(ordinary s:Fee D).Valid M where
  mem:=hs
  thinner h:=by cases h
lemma Valid.mono (h:f.Valid M) (hm:M≤M'):f.Valid M' where
  mem:=hm h.mem
  thinner e i t he:=⟨hm (h.thinner e i t he).1,(h.thinner e i t he).2⟩
end Fee
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Init
open OAI.NumberTheory.RankCircuits NSA ScaleSeq
structure Invites (d:Script):Prop where
  complex:∃ i:d.K,i^2 = -1
  precision:d.n=QN 1000000000
  spectators:(hcard d.S:(fixed ℝ))≤Cloud 650000000
end OAI.NumberTheory.RFS.Init
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA
variable {S:Obj.{0}} {m:(fixed ℕ)}
def zHt (P:zMat S):(fixed ℝ):=(Prog.read ((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 ℤ) (fun ρ=>ℝ) (fun ρ=>zHeight ρ.2) (Prog.push _ (fun ρ=>Matrix ρ.2 ρ.2 ℤ) _ (Prog.push _ (fun ρ=>Type) _ Prog.empty (S)) (P)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (P) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=fun ρ=>Matrix ρ.1.2 ρ.2 ℤ) (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zs (ℝ)))))))))))
variable [HIdx S]
lemma zHt_zero:zHt (0:zMat S)=0:=by
  have h:HFinite S:=inferInstance
  (suffices q7:∀ {S:Type},Finite S→zHeight (0:Matrix S S ℤ)=0 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zp (h) (zy (rep_finite w2)) (fun w3 w4=>(zb (zf (ze (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 ℤ)) (α:=fun _=>ℝ) (f:=fun ρ=>zHeight ρ.2) (zm (zm zk (w2.reidx w3)) (by exact zr (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (α:=fun ρ=>Matrix ρ.1.2 ρ.2 ℤ) (f:=fun _=>0) (zm (zm zk (w2.reidx w3)) (w2.reidx w3))))) (zs (0))) (fun w5=>(@q7 (w1 (w3.run w5)) (w4 w5))))))))))));intro S h
  exact zHeight_zero
end OAI.NumberTheory.RankCircuits.Pas
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA Classical
variable (k:NF) {I:Obj.{0}}
open Classical in
def pm (f:HPerm I):k.mat I I :=
  (Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×StationField)×(ρ.1.2 ≃ ρ.1.2)) (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ=>Matrix.of fun i j=>if i=ρ.2 j then (1:ρ.1.2.K) else 0) (Prog.push _ (fun ρ=>ρ.1.2 ≃ ρ.1.2) _ (Prog.push _ (fun ρ=>StationField) _ (Prog.push _ (fun ρ=>Type) _ Prog.empty (I)) (k)) (f)) _ (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zd (f) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>ρ.1.2 ≃ ρ.2)) (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zx (k) (zs (StationField)) (fun w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w3)) w7) w5) (rep_mat w7 (w2.reidx w3) (w2.reidx w3)))))))))))))
private lemma repPmx {j:NSA.ShelfModel.Stage} {k:NF} {ak:Sample→StationField}
    {I:NSA.Obj.{0}} {aI:Sample→Type} {f:HPerm I} {af:∀ i,aI i ≃ aI i}
    (hk:Rep j k ak) (hi:Rep j I aI) (hf:Rep j f af) :
    Rep j (k.pm f) (fun t=>Matrix.of fun (i l:aI t)=>if i=af t l then (1:(ak t).K) else 0) :=
  zr (zm (zm (zm zk hi) hk) hf)
lemma ok_pm (f:HPerm I):OK (k.pm f):=by
  (suffices q7:∀ (k:StationField) {I:Type} (f:I ≃ I),Integral (Matrix.of fun (i j:I)=>if i=f j then (1:k.K) else 0) by exact (zc (fun w0=>(zx (k) (zs (StationField)) (fun w1 w2=>(zx (I) (zs (Type)) (fun w3 w4=>(zd (f) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>ρ.1.2 ≃ ρ.2)) (zm (zm zk w4) w4)) (fun w5 w6 w7=>(zb (zf (rep_OK (w2.reidx w5) (w4.reidx w5) (w4.reidx w5) (repPmx (w2.reidx w5) (w4.reidx w5) w7)) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro k I f;intro i j;simp only [Matrix.of_apply];split
  · exact isIntegral_one
  · exact isIntegral_zero
variable [h:HFinite I]
lemma ht_pm (f:HPerm I):ht (k.pm f)=0:=by
  (suffices q7:∀ {I:Type} [h:Finite I] (k:StationField) (f:I ≃ I),rowHt (Matrix.of fun (i j:I)=>if i=f j then (1:k.K) else 0)=0 by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zp (h) (zy (rep_finite w2)) (fun w3 w4=>(zx (k) (zs (StationField)) (fun w5 w6=>(zd (f) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>ρ.1.2 ≃ ρ.2)) (zm (zm zk (w2.reidx w3)) (w2.reidx w3))) (fun w7 w8 w9=>(zb (zf (ze (rep_ht (w6.reidx w7) ((w2.reidx w3).reidx w7) ((w2.reidx w3).reidx w7) (repPmx (w6.reidx w7) ((w2.reidx w3).reidx w7) w9)) (zs (0:ℝ))) (fun w10=>(@q7 ((fun i=>w1 (w3.run i)) (w7.run w10)) (w4 (w7.run w10)) (w5 (w7.run w10)) (w8 w10))))))))))))))));intro I h k f;classical
  let:=Fintype.ofFinite I
  refine le_antisymm (rowHt_le.mpr ⟨le_rfl, ?_⟩) (rowHt_nonneg _)
  intro φ i
  simp only [Matrix.of_apply]
  obtain ⟨j,rfl⟩:=f.surjective i
  simp [apply_ite]
omit h in
lemma pm_one:k.pm (1:HPerm I)=1:=by
  (suffices q7:∀ {I:Type} (k:StationField),(Matrix.of fun (i j:I)=>if i=(Equiv.refl I) j then (1:k.K) else 0)=1 by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (k) (zs (StationField)) (fun w3 w4=>(zb (zf (ze (repPmx w4 w2 (f:=(1:HPerm I)) (af:=fun i=>Equiv.refl (w1 i)) (by exact zr (zm zk w2))) (rep_matrixOne w4 w2)) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro I k;classical
  ext i j
  by_cases hij:i=j <;> simp [Matrix.one_apply,hij]
variable {k}
variable (k)
lemma pm_mul (f g:HPerm I):k.pm (f*g)=k.pm f*k.pm g:=by
  (suffices q7:∀ {I:Type} [h:Finite I] (k:StationField) (g f:I ≃ I),letI:=Fintype.ofFinite I;(Matrix.of fun (i j:I)=>if i=(g.trans f) j then (1:k.K) else 0)=(Matrix.of fun (i j:I)=>if i=f j then (1:k.K) else 0)*Matrix.of fun (i j:I)=>if i=g j then (1:k.K) else 0 by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zp (h) (zy (rep_finite w2)) (fun w3 w4=>(zx (k) (zs (StationField)) (fun w5 w6=>(zd (g) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>ρ.1.2 ≃ ρ.2)) (zm (zm zk (w2.reidx w3)) (w2.reidx w3))) (fun w7 w8 w9=>(zd (f) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>ρ.1.2 ≃ ρ.2)) (zm (zm zk ((w2.reidx w3).reidx w7)) ((w2.reidx w3).reidx w7))) (fun w10 w11 w12=>(zb (zf (ze (repPmx ((w6.reidx w7).reidx w10) (((w2.reidx w3).reidx w7).reidx w10) (f:=f*g) (af:=fun i=>(w8 (w10 i)).trans (w11 i)) (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w7).reidx w10)) (((w2.reidx w3).reidx w7).reidx w10)) (((w2.reidx w3).reidx w7).reidx w10)) (w9.reidx w10)) w12))) (rep_mmul ((w6.reidx w7).reidx w10) (((w2.reidx w3).reidx w7).reidx w10) (((w2.reidx w3).reidx w7).reidx w10) (((w2.reidx w3).reidx w7).reidx w10) (repPmx ((w6.reidx w7).reidx w10) (((w2.reidx w3).reidx w7).reidx w10) w12) (repPmx ((w6.reidx w7).reidx w10) (((w2.reidx w3).reidx w7).reidx w10) (w9.reidx w10)) h.out (fun i=>w4 (w7 (w10 i))))) (fun w13=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w7.run i)) (w10.run w13)) ((fun i=>w4 (w7.run i)) (w10.run w13)) ((fun i=>w5 (w7.run i)) (w10.run w13)) (w8 (w10.run w13)) (w11 w13))))))))))))))))));intro I h k g f;classical
  let:=Fintype.ofFinite I
  ext i j
  by_cases hij:i=f (g j) <;> simp [Matrix.mul_apply,hij]
end OAI.NumberTheory.RankCircuits.Square.NF
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Obj
variable {G:Scale} {K:Sig G} {C:HX G K} {A B:K.Wire}
structure Band (C:HX G K) (A:K.Wire) where
  n:C.Zone A
  d:C.Zone A
  le:d≤n
namespace Band
abbrev obj (X:Band C A):C.Obj:=⟨A,X.n,X.d,X.le⟩
instance:Law (Band C A) (C.zoneSpace.prod C.zoneSpace) :=
  Law.pull (fun X=>(X.n,X.d))
instance:AllLegal (Band C A):=⟨fun X=>(show Legal (X.n,X.d) from by exact (fun w0=>(legal_auto _ w0)))⟩
lemma legal_mk:Legal (@mk G K C):=by
  exact legal_fun fun _ _ _=>plot_fun fun _ _ _ hn=>plot_fun fun _ t _ hd =>
    plot_fun fun _ r _ _=>⟨(hn.reindex t).reindex r,hd.reindex r⟩
lemma legal_n:Legal (@n G K C):=by
  exact legal_fun fun _ _ _=>plot_fun fun _ _ _ hX=>hX.1
lemma legal_d:Legal (@d G K C):=by
  exact legal_fun fun _ _ _=>plot_fun fun _ _ _ hX=>hX.2
lemma legal_obj:Legal (@obj G K C):=by unfold obj;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk w5) (w4.reindex w6)) (Plot.app (Plot.app (legal_n w5) (w4.reindex w6)) w8)) (Plot.app (Plot.app (legal_d w5) (w4.reindex w6)) w8)) (plot_proof _)))))))
variable {X:Band C A} {U:C.Zone A}
def Has (X:Band C A) (U:C.Zone A):=X.d≤U∧U≤X.n
abbrev box (h:X.Has U):X.obj.Sub:=⟨U,h.1,h.2⟩
lemma zone_hull (h:X.Has U):(X.obj.hull U).zone=U:=by
  change (U⊓X.n)⊔X.d=U
  rw [inf_eq_left.mpr h.2,sup_eq_left.mpr h.1]
lemma prod_mono {Z:C.Zone A} {V W:C.Zone B} (k:U≤Z) (w:V≤W) :
    U.prod V≤Z.prod W:=by
  intro s p h;obtain ⟨a,b⟩:=Zone.mem_prod.mp h;exact Zone.mem_prod.mpr ⟨k a,w b⟩
abbrev product (X:Band C A) (Y:Band C B):Band C (Knobs.prod A B) :=
  ⟨X.n.prod Y.n,X.d.prod Y.d,prod_mono X.le Y.le⟩
abbrev sub (X:Band C A) (U:X.obj.Sub):Band C A:=⟨U.zone,X.d,U.lo⟩
abbrev quo (X:Band C A) (U:X.obj.Sub):Band C A:=⟨X.n,U.zone,U.hi⟩
lemma legal_sub:Legal (@sub G K C):=by unfold sub;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_mk w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (Sub.legal_zone w9) (Plot.app (Plot.app (legal_obj w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10))) w12)) (Plot.app (Plot.app (legal_d w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10))) (plot_proof _)))))))))
lemma legal_quo:Legal (@quo G K C):=by unfold quo;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_mk w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (legal_n w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10))) (Plot.app (Plot.app (Sub.legal_zone w9) (Plot.app (Plot.app (legal_obj w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10))) w12)) (plot_proof _)))))))))
end Band
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {e:(fixed Env)} {S:(readType ((_:PUnit.{1})×Env) (fun ρ=>Stock ρ.2.d) (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)))} {U:C.Obj}
abbrev Key (e:(fixed Env)) (S:(readType ((_:PUnit.{1})×Env) (fun ρ=>Stock ρ.2.d) (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)))):=((readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))) ⊕ ((readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S))))
def atKey (a:Action e S V):Key e S→((HX.Hom V V)):=Sum.elim a.scalar a.gate
def Stable (a:Action e S V) (X:V.Sub):=∀ k,(a.atKey k).image X≤X
variable (a:Action e S V) (i:(HX.Hom U V)) (hi:i.Injective) (ha:a.Stable i.range)
def pullback (hi:i.Injective) (ha:a.Stable i.range):Action e S U:={
  scalar t:=i.monoLift ((a.scalar t).comp i) hi (by
    unfold Hom.range
    rw [Hom.image_comp];exact ha (.inl t))
  gate t:=i.monoLift ((a.gate t).comp i) hi (by
    unfold Hom.range
    rw [Hom.image_comp];exact ha (.inr t))
  legal_scalar:=by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_monoLift w1) (legal_auto U w1)) (legal_auto V w1)) (legal_auto U w1)) (legal_auto i w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp w1) (legal_auto U w1)) (legal_auto V w1)) (legal_auto V w1)) (Plot.app (legal_scalar a w1) w4)) (legal_auto i w1))) (plot_proof _)) (plot_proof _)))))
  legal_gate:=by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_monoLift w1) (legal_auto U w1)) (legal_auto V w1)) (legal_auto U w1)) (legal_auto i w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp w1) (legal_auto U w1)) (legal_auto V w1)) (legal_auto V w1)) (Plot.app (legal_gate a w1) w4)) (legal_auto i w1))) (plot_proof _)) (plot_proof _)))))
  identity:=by apply Hom.ext;intro x;apply hi;simp [a.identity]
  mul h0 h1:=by
    refine Hom.ext fun x => ?_
    apply hi
    simpa using Hom.congr (a.mul h0 h1) (i x)
  scalarAdd h0 h1 h2:=by
    refine Hom.ext fun x => ?_
    apply hi
    simpa using Hom.congr (a.scalarAdd h0 h1 h2) (i x)
  gateAdd h0 h1 h2:=by
    refine Hom.ext fun x => ?_
    apply hi
    simpa using Hom.congr (a.gateAdd h0 h1 h2) (i x)
  post h0 h1:=by
    refine Hom.ext fun x => ?_
    apply hi
    simpa using Hom.congr (a.post h0 h1) (i x)
  pre h0 h1:=by
    refine Hom.ext fun x => ?_
    apply hi
    simpa using Hom.congr (a.pre h0 h1) (i x)
  missing h0 h1:=by
    refine Hom.ext fun x => ?_
    apply hi
    simpa using Hom.congr (a.missing h0 h1) (i x)
  square h0 h1 h2 h3 h4:=by
    refine Hom.ext fun x => ?_
    apply hi
    simpa using Hom.congr (a.square h0 h1 h2 h3 h4) (i x)
}
lemma apply_pullback {s:Obs G} (k) (x:U.El s) :
    i ((a.pullback i hi ha).atKey k x)=a.atKey k (i x):=by
  cases k <;> simp [pullback,atKey]
lemma ker_pullback_le (k) :
    ((a.pullback i hi ha).atKey k).ker.dim≤(a.atKey k).ker.dim:=by
  rw [← hi.dim_image]
  apply Sub.dim_mono
  rw [Hom.image_le_iff]
  intro x hx
  rw [Hom.mem_ker,← a.apply_pullback i hi ha,Hom.mem_ker.mp hx,Hom.apply_zero]
end OAI.NumberTheory.EllipticRank.Housing.Action
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Sector
def pair (l r:V.Sub):V.Sector :=
  ⟨l⊓r,r,inf_le_right⟩
lemma legal_pair:Legal (@pair G κ C):=by unfold pair;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_mk w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12)) w12) (plot_proof _)))))))))
@[simp] theorem pair_eta (x:V.Sector):pair x.lo x.hi=x :=
  Sector.ext (inf_eq_left.mpr x.le) rfl
variable {I:NSA.Obj.{0}} [G.Small I]
def join (x:I→V.Sector):V.Sector :=
  pair ((HX.Obj.Sub.join (fun i=>(x i).lo))) ((HX.Obj.Sub.join (fun i=>(x i).hi)))
lemma legal_join:Legal (@join G κ C):=by unfold join;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (legal_pair w13) (((w4.reindex w6).reindex w10).reindex w14)) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_join w13) ((w8.reindex w10).reindex w14)) (plot_proof _)) (((w4.reindex w6).reindex w10).reindex w14)) (plot_fun (fun w17 w18 w19 w20=>(Plot.app (Plot.app (legal_lo w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Plot.app (w16.reindex w18) w20)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_join w13) ((w8.reindex w10).reindex w14)) (plot_proof _)) (((w4.reindex w6).reindex w10).reindex w14)) (plot_fun (fun w17 w18 w19 w20=>(Plot.app (Plot.app (legal_hi w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Plot.app (w16.reindex w18) w20)))))))))))))))
lemma le_join (x:I→V.Sector) (i:I):x i≤join x :=
  ⟨le_inf (Sub.le_join (fun j=>(x j).lo) i)
    ((x i).le.trans (Sub.le_join (fun j=>(x j).hi) i)),
    Sub.le_join (fun j=>(x j).hi) i⟩
variable {x:I→V.Sector} {w:V.Sector}
lemma join_le (h:∀ i,x i≤w) (lx:Legal x:=by exact (fun w0=>(lx w0))) :
    join x≤w :=
  ⟨inf_le_left.trans (Sub.join_le (fun i=>(h i).1) (legal_fun fun _ _ a=>(legal_lo.map (legal_auto V _)).app (lx.map a))),Sub.join_le (fun i=>(h i).2) (legal_fun fun _ _ a=>(legal_hi.map (legal_auto V _)).app (lx.map a))⟩
lemma join_le_iff (lx:Legal x:=by assumption) :
    join x≤w ↔ ∀ i,x i≤w :=
  ⟨fun h i=>(le_join _ _).trans h,fun h=>join_le h⟩
end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA
namespace Param
def C0:ℝ:=1e20
def r0:ℝ:=64*C0
end Param
open Param
def tilt (N:ℕ) (i:Fin N):ℝ :=
  -(r0*i.val/N)
def bucketStd (N:ℕ) [NeZero N] (k:ℕ) (j:Fin k):Fin N :=
  ⟨j.val*N/k,by
    have hk:0<k:=Fin.pos j
    rw [Nat.div_lt_iff_lt_mul hk,Nat.mul_comm N k]
    exact Nat.mul_lt_mul_of_pos_right j.isLt (NeZero.pos _)⟩
def bucket (N:ℕ) [NeZero N] (k:(fixed ℕ)) :
    (Arr (HFin k) (fixed (Fin N))) :=
  (Prog.read ((_:PUnit.{1})×ℕ) (fun ρ=>Fin ρ.2→Fin N) (fun ρ=>bucketStd N ρ.2) (Prog.push _ (fun ρ=>ℕ) _ Prog.empty (k)) _ (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zb (zg (zm zk w2) (rep_arr (rep_hfin w2) (zs (Fin N))))))))))
variable {N:ℕ}
lemma tilt_nonpos (i:Fin N):tilt N i≤0:=by
  rw [tilt,neg_nonpos]
  unfold r0 C0
  positivity
lemma tilt_large (i:Fin N) : -r0<tilt N i:=by
  have:(0:ℝ)<N:=by exact_mod_cast Fin.pos i
  rw [tilt,neg_lt_neg_iff,div_lt_iff₀ this]
  gcongr
  · unfold r0 C0;norm_num
  · exact i.isLt
lemma tilt_strictAnti:StrictAnti (tilt N):=by
  intro i j h
  unfold tilt
  have:=Fin.pos i
  gcongr
  · unfold r0 C0;norm_num
  · exact h
variable [NeZero N] {k:ℕ}
lemma bucketStd_mono:Monotone (bucketStd N k):=by
  intro i j h
  unfold bucketStd
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
lemma bucketStd_bounds (N:ℕ) [NeZero N] (j:Fin k) :
    (bucketStd N k j).val*k≤j.val*N ∧
      j.val*N<((bucketStd N k j).val+1)*k:=by
  refine ⟨Nat.div_mul_le_self .., ?_⟩
  rw [← Nat.div_lt_iff_lt_mul (Fin.pos j)]
  exact Nat.lt_succ_self _
lemma bucketStd_tilt_bounds (N:ℕ) [NeZero N] (j:Fin k) :
    -(r0*j.val/k)≤tilt N (bucketStd N k j) ∧
      tilt N (bucketStd N k j) ≤ -(r0*j.val/k)+r0/N:=by
  generalize hi:bucketStd N k j=i
  have h:=bucketStd_bounds N j
  rw [hi] at h
  have h₁:(i.val:ℝ)*k≤j.val*N:=by exact_mod_cast h.1
  have h₂:(j.val:ℝ)*N<(i.val+1:ℝ)*k:=by exact_mod_cast h.2
  have hN:=NeZero.pos N
  have hk:=Fin.pos j
  have:0<r0:=by unfold r0 C0;norm_num
  unfold tilt
  constructor
  · field_simp
    linarith
  · field_simp
    linarith
lemma bucketStd_prod (n:ℕ) (j:Fin (N*n)) :
    bucketStd N _ j=(finProdFinEquiv.symm j).1:=by
  apply Fin.ext
  change j.val*N/(N*n)=j.val/n
  rw [Nat.mul_comm _ N,Nat.mul_div_mul_left _ _ (NeZero.pos N)]
lemma bucketStd_perm (hk:N ∣ k) (p:Equiv.Perm (Fin N)) :
    ∃ e:Equiv.Perm (Fin k), ∀ j,bucketStd N k (e j)=p (bucketStd N k j):=by
  obtain ⟨n,rfl⟩:=hk
  refine ⟨(finProdFinEquiv.symm.trans (p.prodCongr (.refl (Fin n)))).trans finProdFinEquiv,
    fun j ↦ ?_⟩
  simp [bucketStd_prod]
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj} {s:Obs G}
def graphOver (f:(HX.Hom X Y)) (U:X.Sub):((HX.Obj.prod X Y)).Sub:=f.graph⊓U.prod ⊤
lemma legal_graphOver:Legal (@graphOver G _ C):=by unfold graphOver;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Sub.legal_inf w13) (Plot.app (Plot.app (Obj.legal_prod w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (Plot.app (Plot.app (Plot.app (legal_graph w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_prod w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) w16) (Plot.app (Sub.legal_top w13) ((w8.reindex w10).reindex w14)))))))))))))
@[simp] theorem mem_graphOver {f:(HX.Hom X Y)} {U:X.Sub} {z:((HX.Obj.prod X Y)).El s} :
    ((f.graphOver U).contains z)↔((U).contains z.fst)∧f z.fst=z.snd:=by
  simp [graphOver];exact and_comm
variable (f:(HX.Hom X Y)) (U:X.Sub)
@[simp] theorem graphOver_top:f.graphOver ⊤ = f.graph:=by apply Obj.Sub.ext;intro x;simp
lemma graphOver_eq_image :
    f.graphOver U=((id X).pair f).image U:=by
  apply Obj.Sub.ext;intro x
  simp [Hom.mem_image,El.ext_iff]
@[simp] theorem fst_image_graphOver :
    (fst X Y).image (f.graphOver U)=U:=by apply Obj.Sub.ext;intro x;simp [Hom.mem_image,El.exists_pair]
@[simp] theorem snd_image_graphOver :
    (snd X Y).image (f.graphOver U)=f.image U:=by apply Obj.Sub.ext;intro x;simp [Hom.mem_image,El.exists_pair]
@[simp] theorem dim_graphOver:(f.graphOver U).dim=U.dim:=by
  refine le_antisymm ?_ ?_
  · rw [graphOver_eq_image];exact dim_image_le _ _
  · simpa using dim_image_le (fst X Y) (f.graphOver U)
lemma graphOver_comp (g:(HX.Hom Y Z)) :
    (g.comp f).graphOver U=((id X).prod g).image (f.graphOver U):=by
  apply Obj.Sub.ext;intro x;simp [Hom.mem_image,El.exists_pair,El.ext_iff]
lemma graph_comp_eq_image (g:(HX.Hom Y Z)) :
    (g.comp f).graph=((id X).prod g).image f.graph:=by
  simpa using f.graphOver_comp ⊤ g
end OAI.NumberTheory.RankCircuits.HX.Hom
end
section
section
section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth
universe u
variable {G:Scale} {I:Obj.{u}} {ι:Type*}
section
variable {f:I→G.R} {e:ι→I} (hf:Legal f)
include hf
lemma exists_sumOn (he:Function.Injective e) (F:Finset ι) :
    ∃ t:HFinset I, ∃ _:G.Light t,(∀ i,i∈t ↔ ∃ x∈F,i=e x) ∧
      Scale.sumOn t f = ∑ x∈F,f (e x):=by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅,inferInstance,?_,?_⟩
    · intro i
      simp
      (suffices q7:∀ {I:Type u} (i:I),i∉(∅ : Finset I) by exact (zc (fun w0=>(zx (I) (zs (Type u)) (fun w1 w2=>(zd (i) w2 (fun w3 w4 w5=>(zb (zf (zn (zq (zm (zm (zm zk (w2.reidx w3)) (by exact zr (zm zk (w2.reidx w3)))) w5))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I i;simp
    · rw [Scale.sumOn_empty hf,Finset.sum_empty]
  | insert x F h ih =>
    obtain ⟨t,l,k,u⟩:=ih
    refine ⟨insert (e x) t,inferInstance,?_,?_⟩
    · simp [k]
    · rw [Scale.sumOn_insert _ _ hf,u,Finset.sum_insert h]
      simpa [k,he.eq_iff]
variable {s:HFinset I} [G.Light s]
lemma sumOn_eq (he:Function.Injective e) (F:Finset ι)
    (h:∀ x∈F,e x∈s)
    (supp:∀ i∈s,(∀ x∈F,i≠e x)→f i=0) :
    Scale.sumOn s f = ∑ x∈F,f (e x):=by
  obtain ⟨t,l,k,r⟩:=exists_sumOn hf he F
  rw [← r]
  refine (Scale.sumOn_subset hf ?_ ?_).symm
  · intro i hi
    obtain ⟨x,hx,rfl⟩:=(k i).mp hi
    exact h x hx
  · simpa only [k,not_exists,not_and] using supp
lemma sum_le_sumOn (he:Function.Injective e) (F:Finset ι)
    (h:∀ x∈F,e x∈s) (nn:∀ i∈s,0≤f i) :
    ∑ x∈F,f (e x)≤Scale.sumOn s f:=by
  obtain ⟨t,l,k,r⟩:=exists_sumOn hf he F
  rw [← r]
  refine Scale.sumOn_le_of_subset hf ?_ (fun i hi _=>nn i hi)
  intro i hi
  obtain ⟨x,hx,rfl⟩:=(k i).mp hi
  exact h x hx
end
section
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
lemma st_sum (s:Finset ι) {f:ι→K} {r:ι→ℝ}
    (h:∀ i∈s,HasSt (f i) (r i)) :
    HasSt (∑ i∈s,f i) (∑ i∈s,r i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>rw [Finset.sum_empty,Finset.sum_empty];exact HasSt.zero
  | insert i s hn ih =>
    rw [Finset.sum_insert hn,Finset.sum_insert hn]
    exact (h i (by simp)).add <| ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
end
end OAI.NumberTheory.RFS.RC
end
end
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Reader
open OAI.NumberTheory.EllipticRank.Inv Palette OAI.NumberTheory.RankCircuits NSA
variable {P:Palette} {E:P.Extra}
lemma exists_reader [Countable P.C.Key] (a:Space 6 P.C.Aux)
    {b:Book P.K} (s:Spines b) (c:Contract E):Nonempty (Reader P E b):=by
  classical
  let screen (t:P.Ticket):Set (Data s):=digest E s '' {x | wins E x t}
  obtain ⟨enc⟩:Nonempty (Set (Data s) ↪ ShelfModel.Alphabet 32) :=
    (space s a).set.mono (by decide)
  let post (t:P.Ticket):Oracle.Ticket:=⟨enc (screen t)⟩
  have:Nonempty P.Ticket:=⟨.menu ⟨∅,by simp,by simp⟩⟩
  let pre:=Function.invFun post
  have obtain_state (w:Oracle.World) :
      ∃ x:State P,w.card≤P.s.M → ∀ i∈w,wins E x (pre i):=by
    by_cases h:w.card≤P.s.M
    · obtain ⟨p,f,u,v,g⟩:=c (w.image pre) (Finset.card_image_le.trans h)
      exact ⟨⟨p,f,u,v⟩,fun _ _ hi=>g _ (Finset.mem_image_of_mem _ hi)⟩
    · obtain ⟨p,f,u,v,_⟩:=c ∅ (by simp)
      exact ⟨⟨p,f,u,v⟩,fun h'=>(h h').elim⟩
  choose x wx using obtain_state
  refine ⟨⟨_,_,fun w=>(x w).blanket,fun w=>(x w).cap,fun t u=>⟨post t,fun w h m => ?_⟩⟩⟩
  have show_mem:digest E s (x w)∈screen t:=by
    have eq:post (pre (post t))=post t:=Function.invFun_eq ⟨t,rfl⟩
    have eq':screen (pre (post t))=screen t :=
      enc.injective (congrArg Oracle.Ticket.code eq)
    rw [← eq']
    exact ⟨_,wx w h _ m,rfl⟩
  obtain ⟨y,hy,g⟩:=show_mem
  exact Same.winning g t u hy
end Reader
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS.Init
open OAI.NumberTheory.RankCircuits NSA ScaleSeq
structure Hall where
  I:Obj.{0}
  [idx:HIdx I]
  [ne:Nonempty I]
  bound:(hcard I:(fixed ℝ))≤Q 100000000
  move:(Arr (fixed Gate) (HPerm I))
  move_one:move (std 1)=1
  move_mul (g h:Gate):move (std (g*h))=move (std g)*move (std h)
instance rinst67bb9ad2:rankInstanceType (@Hall.idx) := @Hall.idx
instance rinst36165026:rankInstanceType (@Hall.ne) := @Hall.ne
end OAI.NumberTheory.RFS.Init
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
variable {V I:Type} {wt:V→ℝ}
abbrev BundleFam (W:I→WC wt):=∀ i,(W i).Bundle
variable {W:I→WC wt}
namespace BundleFam
abbrev obj (A:BundleFam W):ObFam (fun i=>(W i).C):=fun i=>(A i).obj
abbrev loc (A:BundleFam W) (v):TowerFam (fun i=>(W i).motion v):=fun i=>(A i).loc v
abbrev prod (A B:BundleFam W):BundleFam W:=fun i=>(A i).prod (B i)
def Scores (A:BundleFam W) (s:ScoreScale I) (X:A.obj.Cuts) (r:ℝ):Prop :=
  (∀ᶠ i in s.filter,(A i).Good (X i))∧s.Reads (fun i=>(A i).price (X i)) r
end BundleFam
structure ScoreScale.FitsBundle (s:ScoreScale I) (A:BundleFam W):Prop where
  vol:s.Fits A.obj
  mass:s.Bound fun i=>(A i).mass
  upper:∃ g:I→ℝ,s.Bound g ∧ ∀ᶠ i in s.filter, ∀ X,(A i).deg X ≤ ↑(g i)
variable {C:Stage} {H:V→Stage} {s:ScoreScale I}
def BundleFam.Cap (A:BundleFam W)
    {P:StagePortal s (fun i=>(W i).C) C} {x} (c:P.Link A.obj x)
    (u:x.Cut) (r:ℝ):Prop :=
  ∃ X,c.cut X=u∧A.Scores s X r
structure PortalFrame (s:ScoreScale I) (W:I→WC wt)
    (C:Stage) {H:V→Stage} (M:∀ v,(H v).Motion) where
  cold:StagePortal s (fun i=>(W i).C) C
  hot (v):StagePortal s (fun i=>(W i).H v) (H v)
  swing (v):(hot v).Swing (fun i=>(W i).motion v) (M v)
  unit (v):(M v).unit=1
namespace PortalFrame
variable {M:∀ v,(H v).Motion} (P:PortalFrame s W C M)
structure Ready (A:BundleFam W) (F:Contour C M)
    (c:P.cold.Link A.obj F.obj)
    (h:∀ v,(P.swing v).TLink (A.loc v) (F.loc v)):Prop where
  fits:ScoreScale.FitsBundle s A
  join (v):(h v).Join (fun i=>(A i).base v) (F.base v)
  track (v X):(h v).sub (fun i=>(A i).red v (X i))=F.red v (c.cut X)
end PortalFrame
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing
structure Grid (S:P.Swing M N) {X:TowerFam M} {x:Tower N}
    (R:X.Lats) (R':x.Lat) where
  cell (a b):P.Link ((R.down a).window (R.down b)) ((R'.down a).window (R'.down b))
  resonant (t) {a b c d} (ha:c≤a+t) (hb:d≤b+t) :
    S.Resonant (cell a b) (cell c d) t
end StagePortal.Swing
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace TowerFam.Lats
variable {X:TowerFam M} {L K A:X.Lats}
lemma Near.lower (h:L.Near s K) :
    ∀ᶠ b in atTop, ∀ᶠ i in s.filter,(K i).down b≤L i :=
  let ⟨b,hb⟩:=h.2
  (eventually_ge_atTop b).mono fun _ hc=>hb.mono fun i he=>((K i).down_anti hc).trans he
lemma Near.upper (h:L.Near s K) :
    ∀ᶠ a in atBot, ∀ᶠ i in s.filter,L i≤(K i).down a :=
  let ⟨a,ha⟩:=h.1
  (eventually_le_atBot a).mono fun _ hc=>ha.mono fun i he=>he.trans ((K i).down_anti hc)
lemma Near.refl (L:X.Lats):L.Near s L :=
  ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
lemma Near.symm (h:L.Near s K):K.Near s L:=by
  obtain ⟨⟨a,ha⟩,b,hb⟩:=h
  exact ⟨⟨-b,hb.mono fun i e=>by simpa [Lat.down_down] using Lat.down_mono (-b) e⟩,
    ⟨-a,ha.mono fun i e=>by simpa [Lat.down_down] using Lat.down_mono (-a) e⟩⟩
lemma Near.trans (h:L.Near s K) (k:K.Near s A):L.Near s A:=by
  obtain ⟨⟨a,ha⟩,b,hb⟩:=h
  obtain ⟨⟨c,hc⟩,d,hd⟩:=k
  refine ⟨⟨c+a, ?_⟩,⟨d+b, ?_⟩⟩
  · filter_upwards [ha,hc] with i u v
    rw [← Lat.down_down]
    exact u.trans (Lat.down_mono a v)
  · filter_upwards [hb,hd] with i u v
    rw [← Lat.down_down]
    exact (Lat.down_mono b v).trans u
lemma down_near (L:X.Lats) (t:ℝ):(L.down t).Near s L :=
  ⟨⟨t,Eventually.of_forall fun _=>le_rfl⟩,⟨t,Eventually.of_forall fun _=>le_rfl⟩⟩
end TowerFam.Lats
namespace StagePortal.Swing.TLink
variable {X Y Z:TowerFam M} {x y z:Tower N}
variable {l:S.TLink X x} {m:S.TLink Y y} {n:S.TLink Z z}
variable {L K:X.Lats} {L' K':x.Lat} {A B:Y.Lats} {A' B':y.Lat}
variable {f g:X.Arrow Y} {f' g':(OAI.NumberTheory.RFS.Tower.Hom x y)}
lemma bound_root (l:S.TLink X x):l.Bound l.root := .refl _
lemma Bound.join (h:l.Bound L):l.Join L (l.lat L):=by
  rw [lat,dite_eq_left h]
  exact ((l.domain L).mpr h).choose_spec
lemma Join.bound (h:l.Join L L'):l.Bound L:=(l.domain L).mp ⟨_,h⟩
lemma join_root (l:S.TLink X x):l.Join l.root (l.lat l.root):=l.bound_root.join
lemma Join.down (h:l.Join L L') (t:ℝ) :
    l.Join (fun i=>(L i).down t) (L'.down t):=l.slide h t
lemma Bound.down (h:l.Bound L) (t:ℝ):l.Bound (fun i=>(L i).down t) :=
  (h.join.down t).bound
lemma Bound.root_near (h:l.Bound L):L.Near s l.root:=h
lemma Bound.near (h:l.Bound L) (k:l.Bound K):L.Near s K :=
  h.root_near.trans k.root_near.symm
lemma Join.near (h:l.Join L L') (k:l.Join K K'):L.Near s K :=
  h.bound.near k.bound
lemma Bound.between {R:X.Lats} (h:l.Bound L) (k:l.Bound K)
    (u:∀ᶠ i in s.filter,L i≤R i) (v:∀ᶠ i in s.filter,R i≤K i):l.Bound R :=
  let ⟨a,ha⟩:=k.1
  let ⟨b,hb⟩:=h.2
  ⟨⟨a,(v.and ha).mono fun _ e=>e.1.trans e.2⟩,
    ⟨b,(hb.and u).mono fun _ e=>e.1.trans e.2⟩⟩
lemma Bound.congr (h:l.Bound L) (e:∀ᶠ i in s.filter,L i=K i):l.Bound K :=
  h.between h (e.mono fun _ he=>he.le) (e.mono fun _ he=>he.ge)
lemma Join.le (h:l.Join L L') (k:l.Join K K')
    (u:∀ᶠ i in s.filter,L i≤K i):L'≤K':=l.mono h k u
lemma Join.eq (h:l.Join L L') (k:l.Join K K')
    (e:∀ᶠ i in s.filter,L i=K i):L'=K' :=
  (h.le k (e.mono fun _ he=>he.le)).antisymm (k.le h (e.mono fun _ he=>he.ge))
lemma Join.unique (h:l.Join L L') (k:l.Join L K'):L'=K' :=
  h.eq k (Eventually.of_forall fun _=>rfl)
lemma Join.congr (h:l.Join L L') (e:∀ᶠ i in s.filter,L i=K i):l.Join K L' :=
  let k:=(h.bound.congr e).join
  h.eq k e ▸ k
lemma Join.lat (h:l.Join L L'):l.lat L=L':=h.bound.join.unique h
lemma join_iff:l.Join L L'↔l.Bound L∧l.lat L=L' :=
  ⟨fun h=>⟨h.bound,h.lat⟩,by rintro ⟨h,rfl⟩;exact h.join⟩
lemma Bound.inf (h:l.Bound L) (k:l.Bound K) :
    l.Bound (fun i=>L i⊓K i):=by
  obtain ⟨u,hu⟩:=((h.near k).lower.and (eventually_ge_atTop (0:ℝ))).exists
  exact (k.down u).between k (hu.1.mono fun i hi=>le_inf hi ((K i).down_le hu.2))
    (Eventually.of_forall fun _=>inf_le_right)
lemma Bound.sup (h:l.Bound L) (k:l.Bound K) :
    l.Bound (fun i=>L i⊔K i):=by
  obtain ⟨u,hu⟩:=((h.near k).upper.and (eventually_le_atBot (0:ℝ))).exists
  exact k.between (k.down u) (Eventually.of_forall fun _=>le_sup_right)
    (hu.1.mono fun i hi=>sup_le hi (by simpa using (K i).down_anti hu.2))
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace Tower.Hom
variable {H:Stage} {M:H.Motion} {T S:Tower M}
variable {f:(OAI.NumberTheory.RFS.Tower.Hom T S)} {L:T.Lat} {N:S.Lat}
namespace Onto
variable (h:f.Onto L N)
include h
variable {U:T.Sub}
omit h in
private lemma mem_subImage_iff (hk:∀ x,f x=0→x∈U) (x) :
    f x∈U.sg.map f.toAdd↔x∈U:=by
  constructor
  · rintro ⟨y,hy,e:f y=f x⟩
    simpa using U.add_mem (hk (x-y) (by simp [e])) hy
  exact fun hx=>⟨x,hx,rfl⟩
def subImage (h:f.Onto L N) (hk:∀ x,f x=0→x∈U):S.Sub where
  sg:=U.sg.map f.toAdd
  adm a b:=by
    obtain ⟨s,hs⟩:=((S.tail a).ev_le_down N).exists
    obtain ⟨c,hc⟩:=(L.down s).upper
    refine (U.adm.project ((Reads.see a b).pre f.safe) c).congr (fun z => ?_)
    constructor
    · rintro ⟨x,hx,_,e⟩;exact ⟨_,⟨x,hx,rfl⟩,e⟩
    rintro ⟨⟨y,hy⟩,hu,e⟩
    obtain ⟨x,hx,rfl⟩:=(h.down s).lift _ (hs hy)
    exact ⟨⟨x,hc hx⟩,(mem_subImage_iff hk x).mp hu,hy,e⟩
  closed y hy:=by
    obtain ⟨x,rfl⟩:=h.surjective y
    refine (mem_subImage_iff hk x).mpr (U.closed x (fun a => ?_))
    obtain ⟨s,hs⟩:=(L.ev_down_le (T.tail a)).exists
    obtain ⟨b,hb⟩:=(N.down s).lower
    obtain ⟨z,hz,e⟩:=hy b
    obtain ⟨d,hd,k⟩:=(h.down s).lift _ (hb e)
    exact ⟨x-d,(mem_subImage_iff hk _).mp (by simpa [k] using hz),by simpa using hs hd⟩
  rolls:=by
    rintro s _ ⟨x,hx,rfl⟩
    exact ⟨_,U.rolls s hx,f.map_roll ..⟩
lemma mem_subImage (hk:∀ x,f x=0→x∈U) (x) :
    f x∈h.subImage hk↔x∈U :=
  mem_subImage_iff hk x
end Onto
end Tower.Hom
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower.Hom
open Stage Filter
variable {D:Stage} {M:D.Motion} {T S:Tower M}
def Reflects (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (L:T.Lat) (K:S.Lat):Prop :=
  ∀ x,f x∈K↔x∈L
variable {f:(OAI.NumberTheory.RFS.Tower.Hom T S)} {L:T.Lat} {K:S.Lat}
lemma Sends.reflects (hf:f.Sends L K)
    (h:∀ d,0≤d → ∀ x∈L,f x∈K.down d→x∈L.down d) :
    f.Reflects L K:=by
  intro x
  refine ⟨fun hx => ?_,fun e=>hf e⟩
  obtain ⟨a,xa,ha⟩:=((L.ev_mem_down x).and (eventually_le_atBot 0)).exists
  obtain ⟨y,hy,rfl⟩:=Lat.mem_down.mp xa
  rw [f.map_roll] at hx
  have t:f y∈K.down (-a):=by
    rw [← Lat.roll_mem_down (s:=a),Lat.down_down,neg_add_cancel,Lat.down_zero]
    exact hx
  have:=h _ (neg_nonneg.mpr ha) _ hy t
  rwa [← Lat.roll_mem_down (s:=a),Lat.down_down,neg_add_cancel,Lat.down_zero] at this
namespace Reflects
lemma down (h:f.Reflects L K) (d) :
    f.Reflects (L.down d) (K.down d):=by
  intro x
  obtain ⟨x,rfl⟩:=(T.roll d).surjective x
  rw [f.map_roll,Lat.roll_mem_down,Lat.roll_mem_down,h x]
lemma injective (h:f.Reflects L K):Function.Injective f:=by
  intro x y e
  apply sub_eq_zero.mp
  exact L.sep_down fun b=>(h.down b _).mp (by simp [e])
def range (h:f.Reflects L K):S.Sub where
  sg:=f.toAdd.range
  rolls:=by
    rintro s _ ⟨x,rfl⟩
    exact ⟨_,f.map_roll ..⟩
  adm a b:=by
    obtain ⟨d,k⟩:=((S.tail a).ev_le_down K).exists
    obtain ⟨c,l⟩:=(L.down d).upper
    refine (Adm.top.project ((Reads.see a b).pre f.safe) c).congr (fun _ => ?_)
    constructor
    · rintro ⟨x,_,_,e⟩
      exact ⟨_,⟨x,rfl⟩,e⟩
    · rintro ⟨⟨y,hy⟩,⟨x,rfl⟩,e⟩
      exact ⟨⟨x,l ((h.down d x).mp (k hy))⟩,trivial,hy,e⟩
  closed y t:=by
    have e (n:ℕ):∃ x,y - f x∈K.down n:=by
      obtain ⟨a,k⟩:=(K.down n).lower
      obtain ⟨_,⟨x,rfl⟩,hy⟩:=t a
      exact ⟨x,k hy⟩
    choose x hx using e
    have step (n:ℕ):x (n+1) - x n∈L.down n:=by
      rw [← h.down,map_sub]
      simpa using (K.down n).sub_mem (hx n)
        (K.down_anti (Nat.cast_le.mpr n.le_succ) (hx (n+1)))
    obtain ⟨u,hu⟩:=L.complete x step
    refine ⟨u,show f u=y from sub_eq_zero.mp (K.sep_down fun b => ?_)⟩
    obtain ⟨n,hn⟩:=exists_nat_gt b
    apply K.down_anti hn.le
    simpa using (K.down n).sub_mem ((h.down n _).mpr (hu n)) (hx n)
lemma mem_range (h:f.Reflects L K) {y}:y∈h.range ↔ ∃ x,f x=y:=Iff.rfl
end OAI.NumberTheory.RFS.Tower.Hom.Reflects
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
structure Slices (V:C.Obj) (n:(fixed ℕ)) where
  U:(fixed ℕ)→V.Sub
  desc (j):U (j+1)≤U j
  start:U 0 = ⊤
  stop:U n = ⊥
  leg:Legal U
namespace Slices
variable {n:(fixed ℕ)}
instance:Law (Slices V n) (internalSpace Dyn.{0} |>.hom C.zoneSpace):=Law.pull U
instance:AllLegal (Slices V n):=⟨fun s=>s.leg⟩
lemma legal_mk:Legal (@Slices.mk G κ C):=by
  refine legal_fun fun _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ h =>
    plot_fun fun _ r _ _=>plot_fun fun _ u _ _=>plot_fun fun _ v _ _ =>
    plot_fun fun _ w _ _ => ?_
  exact (((h.reindex r).reindex u).reindex v).reindex w
lemma legal_U:Legal (@U G κ C):=by
  exact legal_fun fun _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ h=>h
variable (s:Slices V n)
def atLevel (j:(fixed ℕ)):V.Sector:=⟨_,_,s.desc j⟩
def slice (i:HFin n):=s.atLevel (hval i)
lemma legal_atLevel:Legal (@atLevel G κ C):=by unfold atLevel;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_mk w13) (((w4.reindex w6).reindex w10).reindex w14)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_U w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14)) (Lift.plot_map₂ (· + ·) w16 (legal_auto _ w13)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_U w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14)) w16)) (plot_proof _)))))))))))
lemma legal_slice:Legal (@slice G κ C):=by unfold slice;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_atLevel w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w13) ((w8.reindex w10).reindex w14)) w16))))))))))))
variable [G.Small (HFin n)]
lemma sum_drop (f:V.Sub→G.R) (l:Legal f:=by assumption) :
    Scale.sum (fun i=>f (s.slice i).hi - f (s.slice i).lo)=f ⊤ - f ⊥ := by
  have hf:Legal (fun j => -f (s.U j)):=legal_fun fun _ _ h=>Scale.legal_neg.map (l.map (s.leg.map h))
  have h:=hf.sum_step n
  simp only [s.stop,s.start,neg_sub_neg] at h
  exact h
lemma dim:Scale.sum (fun i=>(s.slice i).obj.dim)=V.dim:=by
  simp only [Sector.dim_obj,s.sum_drop Sub.dim (Sub.legal_dim.app (legal_auto V)),Sub.dim_top,Sub.dim_bot,sub_zero]
private lemma lowerLegal {W:C.Obj} (A:W.Sub):Legal (fun T:W.Sub=>(A⊓T).dim) :=
  legal_fun fun P _ h=>(Sub.legal_dim P).app (legal_auto W P) |>.app
    ((((Sub.legal_inf P).app (legal_auto W P)).app (legal_auto A P)).app h)
lemma dim_down (A:V.Sub):Scale.sum (fun i=>((s.slice i).down A).dim)=A.dim:=by
  simp only [Sector.dim_down,s.sum_drop (fun T=>(A⊓T).dim) (lowerLegal A)]
  simp
lemma tr (X:V.Flag):Scale.sum (fun i=>((s.slice i).see X).tr)=X.tr:=by
  simp only [Sector.tr_see,s.sum_drop X.moment ((Flag.legal_moment.app (legal_auto V)).app (legal_auto X))]
  simp
abbrev page:C.Obj:=Obj.pi fun i=>(s.slice i).obj
lemma slicePlot:Legal s.slice:=((legal_slice.app (legal_auto V)).app (legal_auto n)).app (legal_auto s)
lemma objPlot:Legal (fun i=>(s.slice i).obj) :=
  legal_fun fun P _ hi=>((Sector.legal_obj P).app (legal_auto V P)).app (s.slicePlot.map hi)
lemma downPlot (A:V.Sub):Legal (fun i=>(s.slice i).down A) :=
  legal_fun fun P _ hi =>
    (((Sector.legal_down P).app (legal_auto V P)).app (s.slicePlot.map hi)).app (legal_auto A P)
lemma seePlot (X:V.Flag):Legal (fun i=>(s.slice i).see X) :=
  legal_fun fun P _ hi =>
    (((Sector.legal_see P).app (legal_auto V P)).app (s.slicePlot.map hi)).app (legal_auto X P)
def printCut (A:V.Sub):s.page.Sub:=Sub.pi (fun i=>(s.slice i).down A)
lemma printCut_dim (A:V.Sub):(s.printCut A).dim=A.dim:=by
  rw [printCut,Sub.dim_pi (fun i=>(s.slice i).down A) s.objPlot (s.downPlot A),s.dim_down]
def showMap:CutMap V s.page where
  toFun:=s.printCut
  mono:=fun _ _ h=>Sub.pi_mono (fun i=>(s.slice i).down_mono h) s.objPlot (s.downPlot _)
  bot:=by simp [printCut]
  top:=by simp only [printCut,Sector.down_top];exact Sub.pi_top s.objPlot
  legal:=by unfold printCut;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi w1) (legal_auto _ w1)) (plot_proof _)) (plot_fun (fun w5 _ w7 w8=>(Plot.app (Plot.app (Sector.legal_obj w5) (legal_auto V w5)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice w5) (legal_auto V w5)) (legal_auto n w5)) (legal_auto s w5)) w8))))) (plot_fun (fun w5 w6 w7 w8=>(Plot.app (Plot.app (Plot.app (Sector.legal_down w5) (legal_auto V w5)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice w5) (legal_auto V w5)) (legal_auto n w5)) (legal_auto s w5)) w8)) (w4.reindex w6))))))))
lemma leak (A B:V.Sub) :
    (s.showMap A).leak (s.showMap B)≤A.leak B:=by
  rw [Sub.leak,Sub.leak]
  change (s.printCut A).dim - _≤_
  rw [printCut_dim]
  gcongr
  rw [← s.printCut_dim (A⊓B)]
  exact Sub.dim_mono (le_inf (s.showMap.mono inf_le_left) (s.showMap.mono inf_le_right))
def issue:=s.showMap.map
lemma issue_eq (X:V.Flag) :
    s.issue X=Flag.pi (fun i=>(s.slice i).see X) s.objPlot (s.seePlot X):=by
  apply Flag.ext;intro t;rfl
variable (X Y:V.Flag)
lemma issueOver:(s.issue X).over (s.issue Y)≤X.over Y:=by
  rw [Flag.over_layer,Flag.over_layer]
  apply Piece.integral_le
  intro t
  rw [Flag.overDensity_val,Flag.overDensity_val]
  exact s.leak (X.cut t) (Y.cut t)
lemma owe (t:G.R):(s.issue X).owe (s.issue Y) t≤X.owe Y t:=by
  rw [← Scale.res_val t,Flag.owe_eq _ _ t.mod,Flag.owe_eq _ _ t.mod,issue, ← CutMap.map_shift]
  exact s.issueOver ..
lemma excess (r:G.R):Scale.sum
    (fun i=>((s.slice i).see X).excess ((s.slice i).see Y) r)≤X.excess Y r:=by
  suffices (s.issue X).excess (s.issue Y) r≤X.excess Y r from by
    rwa [issue_eq,issue_eq,Flag.excess_pi] at this
  exact add_le_add
    (pow_le_pow_left₀ (Arena.Pt.tail_nonneg ..)
      (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ (fun _ _=>s.owe X Y _)) 2)
    (pow_le_pow_left₀ (Arena.Pt.tail_nonneg ..)
      (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ (fun _ _=>s.owe Y X _)) 2)
lemma d_sq:Scale.sum
    (fun i=>((s.slice i).see X).d ((s.slice i).see Y)^2)≤X.d Y^2:=by
  have e:(s.issue X).d (s.issue Y)≤X.d Y :=
    Arena.Pt.d_le_of_owe_le _ _ _ _ (fun _ _=>s.owe ..) (fun _ _=>s.owe ..)
  have:=pow_le_pow_left₀ (Flag.d_nonneg ..) e 2
  rwa [issue_eq,issue_eq,Flag.d_sq_pi] at this
private def onChain (Z:V.Flag) (A:V.Sub):Prop:=A = ⊤ ∨ A = ⊥ ∨ ∃ t,A=Z.cut t
private lemma comparable {A B:V.Sub} (a:onChain X A) (b:onChain X B) :
    A≤B∨B≤A:=by
  rcases a with rfl|rfl|⟨t,rfl⟩
  · exact .inr le_top
  · exact .inl bot_le
  rcases b with rfl|rfl|⟨u,rfl⟩
  · exact .inl le_top
  · exact .inr bot_le
  exact (le_total u t).imp (fun e=>X.antitone e) (fun e=>X.antitone e)
private lemma lift_issue (f:V.Sub→G.R) (g:s.page.Sub→G.R)
    (lf:Legal f) (lg:Legal g)
    (h:∀ A,onChain X A → g (s.printCut A)=f A) :
    (s.issue X).lift g=X.lift f:=by
  rw [Flag.lift_layer _ _ lg,Flag.lift_layer _ _ lf]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.density_val,Flag.density_val]
  have hz:(0:s.page.Flag).cut t=s.printCut ((0:V.Flag).cut t):=by
    rw [← s.showMap.map_zero];rfl
  rw [hz,h _ (by rw [Flag.cut_zero];split <;> simp [onChain])]
  exact congrArg (fun q=>q - f ((0:V.Flag).cut t)) (h _ (.inr (.inr ⟨t,rfl⟩)))
lemma issue_pair:(s.issue X).pair (s.issue X)=X.pair X:=by
  unfold Flag.pair
  refine s.lift_issue X _ _ ((Flag.legal_moment.app (legal_auto V)).app (legal_auto X))
    ((Flag.legal_moment.app (legal_auto s.page)).app (legal_auto (s.issue X))) ?_
  intro A ha
  unfold Flag.moment
  refine s.lift_issue X _ _ (lowerLegal A) (lowerLegal (s.printCut A)) ?_
  intro B hb
  rcases comparable X ha hb with h|h
  · rw [inf_eq_left.mpr h,inf_eq_left.mpr (show s.printCut A ≤ s.printCut B from s.showMap.mono h),s.printCut_dim]
  · rw [inf_eq_right.mpr h,inf_eq_right.mpr (show s.printCut B ≤ s.printCut A from s.showMap.mono h),s.printCut_dim]
lemma norm_sq:Scale.sum
    (fun i=>((s.slice i).see X).norm^2)=X.norm^2:=by
  simp only [← Flag.d_zero,Flag.d_sq_pair,Flag.pair_zero,add_zero,mul_zero,sub_zero]
  have h:=s.issue_pair X
  rw [s.issue_eq X,Flag.pair_pi] at h
  exact h
end Slices
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Slices
variable {n:(fixed ℕ)} [G.Small (HFin n)] (s:Slices V n)
variable (X Y Z W:V.Flag)
def loss:=X.d Y^2 - Scale.sum
    (fun i=>((s.slice i).see X).d ((s.slice i).see Y)^2)
lemma legal_loss:Legal (@loss G κ C):=by unfold loss;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Scale.legal_sub w21) (Plot.app (Scale.legal_pow _ w21) (Plot.app (Plot.app (Plot.app (Flag.legal_d w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (w20.reindex w22)) w24))) (Plot.app (Plot.app (Plot.app (Scale.legal_sum w21) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)))) (plot_proof _)) (plot_fun (fun w25 w26 _ w28=>(Plot.app (Scale.legal_pow _ w25) (Plot.app (Plot.app (Plot.app (Flag.legal_d w25) (Plot.app (Plot.app (Sector.legal_obj w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (((w16.reindex w18).reindex w22).reindex w26)) w28))) (Plot.app (Plot.app (Plot.app (Sector.legal_see w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (((w16.reindex w18).reindex w22).reindex w26)) w28)) ((w20.reindex w22).reindex w26))) (Plot.app (Plot.app (Plot.app (Sector.legal_see w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_slice w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (((w16.reindex w18).reindex w22).reindex w26)) w28)) (w24.reindex w26)))))))))))))))))))))
lemma loss_nonneg:0 ≤ s.loss X Y:=sub_nonneg.mpr (s.d_sq X Y)
private lemma d_issue:(s.issue X).d (s.issue Y)^2 =
    Scale.sum (fun i=>((s.slice i).see X).d ((s.slice i).see Y)^2):=by
  rw [s.issue_eq,s.issue_eq,Flag.d_sq_pi]
lemma sum_quadGap :
    Scale.sum (fun i=>((s.slice i).see X).quadGap ((s.slice i).see Y)
      ((s.slice i).see Z) ((s.slice i).see W)) =
    X.quadGap Y Z W+s.loss X Z+s.loss Y W -
      s.loss X Y - s.loss Y Z - s.loss Z W - s.loss W X:=by
  rw [← Flag.quadGap_pi (l:=s.objPlot) (lx:=s.seePlot X) (ly:=s.seePlot Y)
    (lz:=s.seePlot Z) (lw:=s.seePlot W),
    ← s.issue_eq,← s.issue_eq,← s.issue_eq,← s.issue_eq]
  simp only [loss,Flag.quadGap,s.d_issue]
  ring
lemma loss_edge :
    s.loss X Y≤X.quadGap Y Z W+s.loss X Z+s.loss Y W:=by
  have h:0≤X.quadGap Y Z W+s.loss X Z+s.loss Y W -
      s.loss X Y - s.loss Y Z - s.loss Z W - s.loss W X:=by
    rw [← sum_quadGap,← Flag.quadGap_pi (l:=s.objPlot) (lx:=s.seePlot X) (ly:=s.seePlot Y)
      (lz:=s.seePlot Z) (lw:=s.seePlot W)]
    exact Flag.quadGap_nonneg ..
  linarith only [h,s.loss_nonneg Y Z,s.loss_nonneg Z W,s.loss_nonneg W X]
private lemma legal_gainX:Legal (fun i=>(s.slice i).gain X Y) :=
  legal_fun fun P _ h=>((((Sector.legal_gain P).app (legal_auto V P)).app
    (s.slicePlot.map h)).app (legal_auto X P)).app (legal_auto Y P)
private lemma legal_nX (T:V.Flag):Legal (fun i=>((s.slice i).see T).norm^2) :=
  legal_fun fun _ _ h=>(Scale.legal_pow 2).map
    ((Flag.legal_norm.map (s.objPlot.map h)).app ((s.seePlot T).map h))
lemma sum_gain :
    s.loss X Y=4*Scale.sum (fun i=>(s.slice i).gain X Y):=by
  have d:X.d Y^2=2*(X.norm^2+Y.norm^2) - 4*(X.mid Y).norm^2:=by
    rw [Flag.mid_norm];ring
  have u:=s.legal_nX X
  have v:=s.legal_nX Y
  have w:=s.legal_nX (X.mid Y)
  have z:Legal (fun i=>((s.slice i).see X).d ((s.slice i).see Y)^2) :=
    legal_fun fun _ _ h=>(Scale.legal_pow 2).map
      (((Flag.legal_d.map (s.objPlot.map h)).app ((s.seePlot X).map h)).app ((s.seePlot Y).map h))
  have q:=legal_bin Scale.legal_add u v
  have t:=legal_bin Scale.legal_mul (legalK 2) q
  have b:=legal_bin Scale.legal_mul (legalK 4) w
  rw [loss,d,← s.norm_sq X,← s.norm_sq Y,← s.norm_sq (X.mid Y),← Scale.sum_add u v,
    ← Scale.sum_mul 2 q,← Scale.sum_mul 4 w,← Scale.sum_sub t b,
    ← Scale.sum_sub (legal_bin Scale.legal_sub t b) z,← Scale.sum_mul 4 (s.legal_gainX X Y)]
  apply congrArg Scale.sum
  funext i
  rw [Sector.gain,Flag.mid_norm];ring
lemma loss_bound (c:(fixed ℕ)→(fixed ℝ)) (m:∀ j,G.Mod (c j))
    (mc:∀ j,c j≤c (j+1)) {r:G.R} (hr:0≤r) (lc:Legal c:=by assumption) :
    s.loss X Y ≤
      16*r*Scale.sum (fun i=>X.fat Y (s.slice i).lo) +
      2*Scale.sum (fun i=>(s.slice i).charge X _ (m (hval i)) r) +
      2*Scale.sum (fun i=>(s.slice i).charge Y _ (m (hval i)) r):=by
  let f j:=8*(G.res' _ (m j) - r)*X.fat Y (s.U j)
  have lf:Legal f:=by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (Plot.app (Scale.legal_mul w1) (legal_auto _ w1)) (Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (Plot.app (Scale.legal_res' w1) (Plot.app (lc w1) w4)) (plot_proof _))) (legal_auto r w1)))) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_fat w1) (legal_auto V w1)) (legal_auto X w1)) (legal_auto Y w1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_U w1) (legal_auto V w1)) (legal_auto n w1)) (legal_auto s w1)) w4))))))
  have e:f n - f 0=0:=by simp [f,s.start,s.stop]
  rw [← sub_zero (s.loss _ _), ← e, ← lf.sum_step,sum_gain]
  have lv:Legal (fun i=>X.fat Y (s.slice i).lo) :=
    legal_fun fun P _ h=>((((Flag.legal_fat P).app (legal_auto V P)).app
      (legal_auto X P)).app (legal_auto Y P)).app
      (((Sector.legal_lo P).app (legal_auto V P)).app (s.slicePlot.map h))
  have ld (T:V.Flag):Legal (fun i=>(s.slice i).charge T _ (m (hval i)) r) :=
    legal_fun fun P _ h=>((((((Sector.legal_charge P).app (legal_auto V P)).app
      (s.slicePlot.map h)).app (legal_auto T P)).app
      (lc.map (legal_hval.map h))).app (plot_proof _)).app (legal_auto r P)
  have lu:Legal (fun i:HFin n=>f (hval i+1) - f (hval i)):=by
    refine legal_fun fun P _ h => ?_
    have e:=legal_hval.map h
    exact (Scale.legal_sub.map (lf.map (Lift.plot_map₂ (· + ·) e
      (legal_auto (1:fixed ℕ) P)))).app (lf.map e)
  have k:=legal_bin Scale.legal_mul (legalK (16*r)) lv
  have x:=legal_bin Scale.legal_mul (legalK 2) (ld X)
  have y:=legal_bin Scale.legal_mul (legalK 2) (ld Y)
  rw [← Scale.sum_mul 4 (s.legal_gainX X Y),
    ← Scale.sum_sub (legal_bin Scale.legal_mul (legalK 4) (s.legal_gainX X Y)) lu,
    ← Scale.sum_mul (16*r) lv, ← Scale.sum_mul 2 (ld X), ← Scale.sum_mul 2 (ld Y),
    ← Scale.sum_add k x, ← Scale.sum_add (legal_bin Scale.legal_add k x) y]
  refine Scale.sum_mono (legal_bin Scale.legal_sub
    (legal_bin Scale.legal_mul (legalK 4) (s.legal_gainX X Y)) lu)
    (legal_bin Scale.legal_add (legal_bin Scale.legal_add k x) y) ?_
  intro i
  have d:=(s.slice i).gain_bound X Y _ (m (hval i)) hr
  have g:G.res' _ (m (hval i))≤G.res' _ (m (hval i+1)) :=
    (Scale.res_le_iff (m _) (m _)).mpr (.of_le (mc (hval i)))
  dsimp only [f,slice,atLevel] at d ⊢
  linarith only [d,mul_le_mul_of_nonneg_right g (X.fat_nonneg Y (s.U (hval i+1)))]
private lemma charge_zero (r) :
    Scale.sum (fun i=>(s.slice i).charge X 0 G.mod_zero r)≤X.excess 0 r:=by
  have h:=s.excess X 0 r
  simp only [Sector.see_zero] at h
  exact h
lemma loss_bound_zero {r:G.R} (hr:0≤r) :
    s.loss X Y ≤
      16*r*Scale.sum (fun i=>X.fat Y (s.slice i).lo) +
      2*X.excess 0 r+2*Y.excess 0 r:=by
  apply (s.loss_bound X Y (fun _=>0) (fun _=>G.mod_zero) (fun _=>le_rfl) hr (legalK _)).trans
  exact add_le_add (add_le_add le_rfl (by gcongr;exact s.charge_zero ..))
    (by gcongr;exact s.charge_zero ..)
end Slices
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
structure Bins (G:Scale) where
  n:(fixed ℕ)
  k:(fixed ℕ)
  a:(fixed ℝ)
  h:(fixed ℝ)
  mn:G.Mod n
  mk':G.Mod k
  ma:G.Mod a
  mh:G.Mod h
  pos:0<k
  nn:0≤h
namespace Bins
variable (g:Bins G)
abbrev Row:=HFin (g.n+1)
abbrev Shift:=HFin g.k
instance:G.Small g.Row:=Scale.small_hFin (by rw [hnatCast_add,hnatCast_one];exact g.mn.add G.mod_one)
instance:G.Small g.Shift:=Scale.small_hFin g.mk'
instance:Nonempty g.Row:=by (suffices q7:∀ (capture:ℕ),Nonempty (Fin (capture+1)) by exact (zc (fun w0=>(zx (g.1) (zs (ℕ)) (fun w1 w2=>(zb (zf (zj (rep_hfin (pa w2 (zs (1))))) (fun w3=>(@q7 (w1 w3))))))))));intro capture;infer_instance
instance:Nonempty g.Shift:=by
  have a:=g.pos;(suffices q7:∀ (capture:ℕ),0<capture→Nonempty (Fin capture) by exact (zc (fun w0=>(zx (g.2) (zs (ℕ)) (fun w1 w2=>(zp (a) (plt (zs (0)) w2) (fun w3 w4=>(zb (zf (zj (rep_hfin (w2.reidx w3))) (fun w5=>(@q7 (w1 (w3.run w5)) (w4 w5))))))))))));intro capture a
  exact ⟨⟨0,a⟩⟩
def b:=g.a+g.n*g.h
def error:=g.h/g.k
def ht:=G.res' g.h g.mh
lemma mb:G.Mod g.b:=g.ma.add (g.mn.mul g.mh)
lemma ab:g.a≤g.b:=le_add_of_nonneg_right (mul_nonneg (trop_hnatCast _) g.nn)
lemma k_ge:(1:(fixed ℝ))≤g.k:=by
  obtain ⟨j,k,hk⟩:=exists_rep_hy g.k
  exact (ple (po _) (phnat (α:=ℝ) hk)).mpr
    (((plt (pz _) hk).mp g.pos).mono fun i h=>by exact_mod_cast Nat.succ_le_of_lt h)
lemma kp:0<(g.k:fixed ℝ):=zero_lt_one.trans_le g.k_ge
lemma nk:¬ G.Tiny g.k :=
  fun h=>h (Grow.of_abs_le (by rw [abs_one,abs_of_pos g.kp];exact g.k_ge))
lemma me:G.Mod g.error:=by
  rw [error,div_eq_mul_inv]
  exact g.mh.mul (Scale.mod_inv_of_nontiny g.nk)
def err:=G.res' g.error g.me
lemma ht_nn:0≤g.ht:=by
  change 0≤G.res g.h
  rw [← G.res_zero]
  exact (Scale.res_le_iff G.mod_zero g.mh).mpr (.of_le g.nn)
lemma error_nn:0≤g.error:=div_nonneg g.nn g.kp.le
lemma err_nn:0≤g.err:=by
  change 0≤G.res g.error
  rw [← G.res_zero]
  exact (Scale.res_le_iff G.mod_zero g.me).mpr (.of_le g.error_nn)
def center (j:(fixed ℕ)):=g.a+(min j g.n:(fixed ℕ))*g.h
def line (p:g.Shift) (j:(fixed ℕ)):(fixed ℝ) :=
  g.a+j*g.h+hval p*g.error
lemma legal_center:Legal g.center :=
  legal_fun fun P _ h=>Lift.plot_map₂ (· + ·) (legal_auto g.a P)
    (Lift.plot_map₂ (· * ·)
      (Lift.plot_map (fun x:ℕ=>(x:ℝ)) (Lift.plot_map₂ min h (legal_auto g.n P)))
      (legal_auto g.h P))
lemma legal_line:Legal g.line :=
  legal_fun fun _ _ hp=>plot_fun fun P r _ hj =>
    Lift.plot_map₂ (· + ·)
      (Lift.plot_map₂ (· + ·) (legal_auto g.a P)
        (Lift.plot_map₂ (· * ·) (Lift.plot_map (fun x:ℕ=>(x:ℝ)) hj) (legal_auto g.h P)))
      (Lift.plot_map₂ (· * ·)
        (Lift.plot_map (fun x:ℕ=>(x:ℝ)) (legal_hval.map (hp.reindex r))) (legal_auto g.error P))
lemma center_mod (j):G.Mod (g.center j):=by
  have hm:=Scale.Mod.of_between g.mn (trop_hnatCast (min j g.n)) (hnatCast_le.mpr (min_le_right j g.n))
  exact g.ma.add (hm.mul g.mh)
lemma center_step (j):g.center j≤g.center (j+1):=by
  unfold center
  have:((min j g.n:(fixed ℕ)):(fixed ℝ))≤((min (j+1) g.n:(fixed ℕ)):(fixed ℝ)):=by
    apply hnatCast_le.mpr
    apply min_le_min_right
    obtain ⟨q,J,d⟩:=exists_rep_hy j
    exact (ple d (pa d (po _))).mpr (Filter.Eventually.of_forall fun _=>Nat.le_succ _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this g.nn)
lemma finBound {n:Hy ℕ} (i:HFin n):hval i<n∧hval i+1≤n:=by
  obtain ⟨j,N,a⟩:=exists_rep_hy n
  obtain ⟨r,Y,h⟩:=(rep_hfin a).exists_rep i
  have b:=a.reidx r
  have m:=rep_hval b h
  exact ⟨(plt m b).mpr (Filter.Eventually.of_forall fun k=>(Y k).isLt),
    (ple (pa m (po _)) b).mpr (Filter.Eventually.of_forall fun k=>(Y k).isLt)⟩
lemma error_range (p:g.Shift):0≤(hval p:(fixed ℝ))*g.error ∧
    (hval p:(fixed ℝ))*g.error≤g.h:=by
  have u:(hval p:(fixed ℝ))≤g.k:=hnatCast_le.mpr (finBound p).1.le
  unfold error
  rw [← mul_div_assoc]
  constructor
  · exact div_nonneg (mul_nonneg (trop_hnatCast _) g.nn) g.kp.le
  · rw [div_le_iff₀ g.kp,mul_comm g.h]
    exact mul_le_mul_of_nonneg_right u g.nn
def post (p:g.Shift) (Z:V.Flag) (j:(fixed ℕ)):V.Sub :=
  if j=0 then ⊤ else if j≤g.n then Z.cut (g.line p (j-1)) else ⊥
lemma legal_post :
    Legal (fun V:C.Obj=>g.post (V:=V)):=by unfold post;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq w13) (legal_auto _ w13)) w16) (legal_auto _ w13)) (Plot.app (Sub.legal_top w13) (((w4.reindex w6).reindex w10).reindex w14)) (plot_ite (Plot.app (legal_truth _) (Lift.plot_map₂ (· ≤ ·) w16 (legal_auto _ w13))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) (Plot.app (Plot.app (legal_line g w13) ((w8.reindex w10).reindex w14)) (Lift.plot_map₂ (· - ·) w16 (legal_auto _ w13)))) (Plot.app (Sub.legal_bot w13) (((w4.reindex w6).reindex w10).reindex w14)))))))))))))
lemma post_succ (p) (Z:V.Flag) (j) :
    g.post p Z (j+1)=if j<g.n then Z.cut (g.line p j) else ⊥ := by
  rw [post,ite_eq_right (by (suffices q7:∀ (j:ℕ), ¬j+1=0 by exact (zc (fun w0=>(zx (j) (zs (ℕ)) (fun w1 w2=>(zb (zf (zn (ze (pa w2 (zs (1))) (zs (0)))) (fun w3=>(@q7 (w1 w3))))))))));intro j;simp)]
  simp only [show (j+1≤g.n)↔(j<g.n) by (suffices q7:∀ (j capture:ℕ),j+1≤capture↔j<capture by exact (zc (fun w0=>(zx (j) (zs (ℕ)) (fun w1 w2=>(zx (g.1) (zs (ℕ)) (fun w3 w4=>(zb (zf (zi (ple (pa w2 (zs (1))) w4) (plt w2 w4)) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro j capture;rfl,
    show j+1-1=j by (suffices q7:∀ (j:ℕ),j+1 - 1=j by exact (zc (fun w0=>(zx (j) (zs (ℕ)) (fun w1 w2=>(zb (zf (ze (ps (pa w2 (zs (1))) (zs (1))) w2) (fun w3=>(@q7 (w1 w3))))))))));intro j;omega]
def slices (p:g.Shift) (Z:V.Flag):Slices V (g.n+1) where
  U:=g.post p Z
  desc j:=by
    rw [post_succ]
    split <;> try exact bot_le
    rename_i h
    rw [post,ite_eq_left h.le]
    split <;> try exact le_top
    apply Z.antitone
    unfold line;gcongr
    · exact g.nn
    · apply hnatCast_le.mpr
      obtain ⟨q,J,d⟩:=exists_rep_hy j
      exact (ple (ps d (po _)) d).mpr (Filter.Eventually.of_forall fun _=>Nat.sub_le _ _)
  start:=by simp [post]
  stop:=by simp [post_succ]
  leg:=by exact (fun w0=>(Plot.app (Plot.app (Plot.app (legal_post g w0) (legal_auto V w0)) (legal_auto p w0)) (legal_auto Z w0)))
lemma legal_slices :
    Legal (fun V:C.Obj=>g.slices (V:=V)):=by unfold slices;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Slices.legal_mk w9) ((w4.reindex w6).reindex w10)) (legal_auto _ w9)) (Plot.app (Plot.app (Plot.app (legal_post g w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12)) (plot_proof _)) (plot_proof _)) (plot_proof _)) (plot_proof _)))))))))
abbrev part (p) (Z:V.Flag) (i:g.Row):=(g.slices p Z).slice i
lemma legal_part :
    Legal (fun V:C.Obj=>g.part (V:=V)):=by unfold part;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (Slices.legal_slice w13) (((w4.reindex w6).reindex w10).reindex w14)) (legal_auto _ w13)) (Plot.app (Plot.app (Plot.app (legal_slices g w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) w16))))))))))
abbrev trim (Z:V.Flag):=Z.clamp g.a g.b g.ma g.mb
lemma legal_trim :
    Legal (fun V:C.Obj=>g.trim (V:=V)):=by unfold trim;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_clamp w5) (w4.reindex w6)) w8) (legal_auto _ w5)) (legal_auto _ w5)) (plot_proof _)) (plot_proof _)))))))
lemma within (p) (Z:V.Flag) (i:g.Row) :
    (g.trim ((g.part p Z i).see Z)).Within (g.center (hval i) - g.h)
      (g.center (hval i)+g.h):=by
  have h:hval i≤g.n:=by (suffices q7:∀ (capture:ℕ) (i:Fin (capture+1)), ↑i≤capture by exact (zc (fun w0=>(zx (g.1) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin (pa w2 (zs (1)))) (fun w3 w4 w5=>(zb (zf (ple (rep_hval (pa (w2.reidx w3) (zs (1))) w5) (w2.reidx w3)) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro capture i;exact Nat.le_of_lt_succ i.isLt
  have d:=g.error_range p
  unfold trim center;rw [min_eq_left h]
  constructor
  · intro t e
    have u:t≤g.b:=by
      apply le_trans e
      unfold b
      apply le_trans (sub_le_self _ g.nn)
      gcongr
      · exact g.nn
      · exact hnatCast_le.mpr h
    rw [Flag.cut_clamp,ite_eq_right u.not_gt]
    split;rfl
    rw [Sector.cut_see]
    apply top_unique
    rw [← Sector.up_le_up,Sector.up_down,Sector.up_top]
    apply le_trans _ le_sup_left
    refine le_inf ?_ le_rfl
    change g.post p Z (hval i)≤_
    rw [post,ite_eq_left h]
    split
    · rename_i f;rw [f,hnatCast_zero] at e;exfalso;linarith only [e,g.nn,‹¬ t≤g.a›]
    · rename_i f
      apply Z.antitone
      unfold line
      rw [show ((hval i - 1:(fixed ℕ)):(fixed ℝ))=hval i - (1:(fixed ℝ)) by
        obtain ⟨q,I,d⟩:=exists_rep_hy (hval i)
        refine ((phnat (α:=ℝ) (ps d (po _))).eq_iff (ps (phnat (α:=ℝ) d) (po _))).mpr ?_
        exact ((zn (ze d (pz _))).mp f).mono fun r hr=>by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hr),Nat.cast_one]]
      linarith only [e,d.1]
  · intro t e
    have u:g.a<t :=
      lt_of_le_of_lt ((le_add_of_nonneg_right (mul_nonneg (trop_hnatCast _) g.nn)).trans
        (le_add_of_nonneg_right g.nn)) e
    rw [Flag.cut_clamp,ite_eq_right u.not_ge]
    split;rfl
    rename_i f
    have l:hval i<g.n:=by
      rcases h.lt_or_eq with l|l;exact l
      rw [l] at e;unfold b at f;linarith only [g.nn,e,not_lt.mp f]
    rw [Sector.cut_see]
    apply bot_unique
    rw [← Sector.up_le_up,Sector.up_down,Sector.up_bot]
    refine sup_le (inf_le_left.trans ?_) le_rfl
    change _≤g.post p Z (hval i+1)
    rw [post_succ,ite_eq_left l]
    apply Z.antitone
    unfold line;linarith only [e,d.2]
end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
namespace FinSum
variable {ι κ:Type*} [Finite ι] [Finite κ]
lemma const (r:ℝ) : ∑ᶠ _:ι,r=Nat.card ι*r:=by
  cases nonempty_fintype ι
  simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
lemma prod (f:ι×κ→ℝ) : ∑ᶠ i,f i = ∑ᶠ i, ∑ᶠ j,f (i,j):=by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
lemma sigma {J:ι→Type*} [∀ i,Finite (J i)]
    (f:Sigma J→ℝ) : ∑ᶠ i,f i = ∑ᶠ i, ∑ᶠ j,f ⟨i,j⟩:=by
  cases nonempty_fintype ι
  let (i:ι):=Fintype.ofFinite (J i)
  simp [finsum_eq_sum_of_fintype,Fintype.sum_sigma]
lemma comm (f:ι→κ→ℝ) : ∑ᶠ i, ∑ᶠ j,f i j = ∑ᶠ j, ∑ᶠ i,f i j:=by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_comm
variable {f g:ι→ℝ}
lemma le (h:∀ i,f i≤g i) : ∑ᶠ i,f i ≤ ∑ᶠ i,g i:=by
  cases nonempty_fintype ι
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _=>h i
lemma nonneg (h:∀ i,0≤f i):0 ≤ ∑ᶠ i,f i:=by simpa using le h
lemma single_le (h:∀ i,0≤f i) (i:ι):f i ≤ ∑ᶠ i,f i:=by
  cases nonempty_fintype ι
  rw [finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (fun j _=>h j) (Finset.mem_univ i)
end FinSum
variable {ι:Type*} [Finite ι] {f g:ι→ℝ} {a:ℝ}
lemma Up.fsum (h:∀ i,Up a (f i) (g i)) :
    Up a (∑ᶠ i,f i) (∑ᶠ i,g i):=by
  cases nonempty_fintype ι
  simp only [finsum_eq_sum_of_fintype]
  exact Up.sum (fun i _=>h i)
lemma Close.fsum (h:∀ i,Close a (f i) (g i)) :
    Close a (∑ᶠ i,f i) (∑ᶠ i,g i) :=
  ⟨Up.fsum fun i=>(h i).up,Up.fsum fun i=>(h i).down⟩
end OAI.NumberTheory.EllipticRank.Housing
end
