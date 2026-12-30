import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P037
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P060
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P062
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P065
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Logic.Equiv.PartialEquiv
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
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {t:Tilt G}
section
variable {I J:NSA.Obj.{0}}
private def freshOp (i:I):Arr (Arr I J) (Arr J (Arr I J)) :=
  (by refine (imSelDi (adSelDi (adSelDi (adSelDi start I) J) i) _).pick ?_
      exact fun ρ x y k=>if k=ρ.2 then y else x k)
def fresh (x:Arr I J) (i:I) (y:J):Arr I J:=freshOp i x y
lemma fresh_hit (x:(Arr I J)) (i:I) (y:J):fresh x i y i=y:=by (refine (askSelDi (adSelDi (adSelDi (adSelDi (adSelDi (adSelDi start J) I) i) y) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,J⟩,I⟩,i⟩,y⟩,x⟩);simp
private lemma fresh_miss (x:Arr I J) (j k:I) (y:J) (h:k≠j):fresh x j y k=x k:=by
  revert h
  refine (askSelDi (adSelDi (adSelDi (adSelDi (adSelDi (adSelDi (adSelDi start J) I) j) k) y) x) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,J⟩,I⟩,j⟩,k⟩,y⟩,x⟩ h
  simp [h]
variable [HFinite I] [HFinite J] [Testable J] [Nonempty J] [Testable ((Arr I J))]
omit [HFinite I] [HFinite J] [Testable J] [Nonempty J] [Testable ((Arr I J))] in
private lemma dPair:Legal (@ipair I J):=by
  unfold ipair
  refine legal_fun fun _ _ h=>plot_fun fun P r _ l => ?_
  exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
    (legal_auto _ P) (h.reindex r)) l)
private lemma dFresh (i:I):Legal (fun z:ProdObj (Arr I J) J=>fresh (ifst z) i (isnd z)):=by
  refine legal_fun fun P _ h => ?_
  have x:=(show Legal (@ifst (Arr I J) J) from legal_fun fun P _ k =>
    Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) k)).map h
  have y:=(show Legal (@isnd (Arr I J) J) from legal_fun fun P _ k =>
    Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) k)).map h
  exact ((((legal_ieval P).app (legal_auto J P)).app (legal_auto (Arr I J) P)).app
    ((legal_ieval_const (freshOp (J:=J) i)).map x)).app y
lemma dMeanLeg (G:Scale) (K:NSA.Obj.{0}) [HFinite K] [Testable K] [Nonempty K] :
    Legal (@ravg G K _ _) :=
  (((legal_ravg.app (legal_auto K)).app (fun _=>plot_proof
    (fun _=>(inferInstance:Testable K)))).app (fun _=>plot_proof _)).app (fun _=>plot_proof _)
private lemma dCoord (x:I):Legal (fun y:Arr I J=>y x) :=
  legal_fun fun P _ k=>((((legal_ieval P).app (legal_auto I P)).app (legal_auto J P)).app k).app (legal_auto x P)
private lemma swapAverage {A B:NSA.Obj.{0}} [Testable A] [Testable B] [HFinite A] [HFinite B]
    [Nonempty A] [Nonempty B] (s:ProdObj A B→ProdObj A B)
    (l:Legal s) (bij:Function.Bijective s) {f:A→G.R} (lf:Legal f) :
    ravg f=ravg (fun x=>ravg (fun y=>f (ifst (s (ipair x y))))):=by
  have hbase:Legal (fun z:ProdObj A B=>f (ifst z)) :=
    legal_fun fun P _ h=>lf.map (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) h))
  have hc:Legal (fun z=>f (ifst (s z))):=legal_fun fun _ _ k=>hbase.map (l.map k)
  refine Eq.trans ?_ ((ravg_reindex s l bij hbase).symm.trans (ravg_prod hc))
  refine Eq.trans ?_ (ravg_prod hbase).symm
  congr 1;funext x;simp only [ifst_ipair,ravg_const]
private lemma freshId (x:Arr I J) (i:I) (y:J):fresh (fresh x i y) i (x i)=x:=by
  apply arr_ext
  intro k
  by_cases e:k=i
  · subst k;exact fresh_hit _ _ _
  · rw [fresh_miss _ _ _ _ e,fresh_miss _ _ _ _ e]
set_option maxHeartbeats 160000 in
lemma ravg_fresh (i:I) (f:((Arr I J))→G.R) (l:Legal f) :
    ravg f=ravg fun x=>ravg fun y=>f (fresh x i y):=by
  let swap (z:(ProdObj (((Arr I J))) J)):=ipair (fresh (ifst z) i (isnd z)) ((ifst z) i)
  have e:Function.Involutive swap:=by
    intro z
    simp only [swap,ifst_ipair,isnd_ipair,fresh_hit,freshId,ipair_eta]
  have hs:Legal swap:=by
    have h:=dFresh (J:=J) i
    have e:Legal (fun z:ProdObj (Arr I J) J=>ifst z i) :=
      legal_fun fun P _ k=>(dCoord i).map (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) k))
    exact legal_fun fun P _ k=>(dPair.map (h.map k)).app (e.map k)
  refine (swapAverage swap hs e.bijective l).trans ?_
  congr 1;funext x;congr 1;funext y
  simp only [swap,ifst_ipair,isnd_ipair]
lemma ravg_coord (i:I) (f:J→G.R) (l:Legal f) :
    ravg (fun x:(Arr I J)=>f (x i))=ravg f:=by
  refine (ravg_fresh i _ (legal_fun fun _ _ h=>l.map ((dCoord i).map h))).trans ?_
  simp only [fresh_hit,ravg_const]
end
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
structure Stable (T:Ω→V.Sub) (ε:G.R):Prop where
  leg:Legal T
  mass:V.dim/2 - ε≤ravg (fun x=>(T x).dim)
  test (Z:V.Sub):ravg (fun x=>(T x⊓Z).dim)≤Z.dim/2+ε
private lemma dDim {f:Ω→V.Sub} (h:Legal f):Legal (fun x=>(f x).dim) :=
  legal_fun fun P _ hx=>(Sub.legal_dim.map (legal_auto V P)).app (h.map hx)
private lemma dSup {f g:Ω→V.Sub} (h:Legal f) (l:Legal g) :
    Legal (fun x=>(f x⊔g x).dim) :=
  dDim (legal_fun fun P _ hx =>
    ((Sub.legal_sup.map (legal_auto V P)).app (h.map hx)).app (l.map hx))
private lemma dInf {f g:Ω→V.Sub} (h:Legal f) (l:Legal g) :
    Legal (fun x=>(f x⊓g x).dim) :=
  dDim (legal_fun fun P _ hx =>
    ((Sub.legal_inf.map (legal_auto V P)).app (h.map hx)).app (l.map hx))
namespace Stable
variable {T:Ω→V.Sub} {ε:G.R} (s:Stable T ε)
include s
omit [Testable Ω] in
lemma upper:ravg (fun x=>(T x).dim)≤V.dim/2+ε:=by simpa using s.test ⊤
omit [Testable Ω] in
lemma nonneg:0≤ε:=by (linarith only [s.mass,upper s])
lemma sup (Z:V.Sub) :
    V.dim/2 - 2*ε+Z.dim/2≤ravg (fun x=>(T x⊔Z).dim):=by
  have lT:Legal T:=s.leg
  have e :
      ravg (fun x=>(T x⊓Z).dim)+ravg (fun x=>(T x⊔Z).dim) =
      ravg (fun x=>(T x).dim)+Z.dim:=by
    refine Sums.pointwise _ _ false (Sums.add _
      (Sums.self _ _ (dInf lT (legalK Z))) (Sums.self _ _ (dSup lT (legalK Z))))
      (Sums.add _ (Sums.self _ _ (dDim lT)) (Display.probability _ _ _ rfl)) True.intro ?_
    exact fun x=>Sub.dim_inf_add_sup ..
  (linarith only [e,s.mass,s.test Z])
end Stable
abbrev Tilt.Hand (t:Tilt G) (Ω:NSA.Obj.{0}):=(Arr t.Col Ω)
def probe (T:Ω→V.Sub) (A:t.Mat) (i j:(fixed ℕ)) :=
  ravg (fun x:t.Hand Ω=>through (fan A (fun k=>T (x k)) j) i)
variable [Testable (t.Hand Ω)]
omit [Testable Ω] in
lemma legal_probe:Legal (probe (V:=V) (Ω:=Ω) (t:=t)):=by
  refine legal_fun fun _ _ hT=>plot_fun fun _ z _ hA =>
    plot_fun fun _ y _ hi=>plot_fun fun P r _ hj => ?_
  refine (dMeanLeg G (t.Hand Ω)).map (plot_fun fun W u _ hx => ?_)
  have v:=(((hT.reindex z).reindex y).reindex r).reindex u
  refine (legal_through.map (((legal_fan.map (((hA.reindex y).reindex r).reindex u)).app
    ?_).app (hj.reindex u))).app ((hi.reindex r).reindex u)
  refine plot_fun fun Q m _ k => ?_
  exact (v.reindex m).app (((((legal_ieval Q).app (legal_auto t.Col Q)).app
    (legal_auto Ω Q)).app (hx.reindex m)).app k)
private lemma dTake {T:Ω→V.Sub} (l:Legal T) (x:t.Hand Ω) :
    Legal (fun k=>T (x k)):=legal_fun fun _ _ h=>l.map ((legal_ieval_const x).map h)
private lemma dThrough {T:Ω→V.Sub} (l:Legal T) (A:t.Mat) (i j:fixed ℕ) :
    Legal (fun x:t.Hand Ω=>through (fan A (fun k=>T (x k)) j) i):=by
  refine legal_fun fun P _ hx => ?_
  refine (legal_through.map (((legal_fan.map (legal_auto A P)).app
    ?_).app (legal_auto j P))).app (legal_auto i P)
  refine plot_fun fun Q m _ k => ?_
  exact l.map (((((legal_ieval Q).app (legal_auto t.Col Q)).app
    (legal_auto Ω Q)).app (hx.reindex m)).app k)
private lemma dProbe {T:Ω→V.Sub} (l:Legal T) (i j:fixed ℕ) :
    Legal (fun A:t.Mat=>probe T A i j) :=
  legal_fun fun P _ h=>(((legal_probe.map (l P)).app h).app
    (legal_auto i P)).app (legal_auto j P)
omit [HFinite Ω] [Testable Ω] [Nonempty Ω] [Testable (t.Hand Ω)] in
lemma dInput {T:Ω→V.Sub} (l:Legal T) :
    Legal (fun x:t.Hand Ω=>Sub.pi (A:=fun _:t.Col=>V) (fun k=>T (x k))):=by
  refine legal_fun fun P _ hx=>((((Sub.legal_pi P).app (legal_auto t.Col P)).app
    (plot_proof _)).app (legalK V P)).app ?_
  refine plot_fun fun Q m _ k => ?_
  exact l.map (((((legal_ieval Q).app (legal_auto t.Col Q)).app
    (legal_auto Ω Q)).app (hx.reindex m)).app k)
private lemma dOutput {T:Ω→V.Sub} (l:Legal T) :
    Legal (fun A:t.Mat=>fun x:t.Hand Ω=>((fold V A).image (Sub.pi fun k=>T (x k))).dim):=by
  refine legal_fun fun _ _ a=>plot_fun fun P r _ x => ?_
  exact (Sub.legal_dim.map (legal_auto (t.Goal V) P)).app
    ((((Hom.legal_image.map (legal_auto (t.Deck V) P)).app (legal_auto (t.Goal V) P)).app
      ((legal_fold.map (legal_auto V P)).app (a.reindex r))).app ((dInput l).map x))
namespace Stable
variable {T:Ω→V.Sub} {ε:G.R} (s:Stable T ε)
include s
set_option maxHeartbeats 345000 in
lemma shift (A:t.Mat) (i:t.Row) (j:t.Col) :
    V.dim/2 - 2*ε+(probe T A (hval i+1) (hval j) - probe T A (hval i) (hval j))/2 ≤
      (probe T A (hval i+1) (hval j+1) - probe T A (hval i) (hval j+1)) +
      (probe T (toggle i j A) (hval i+1) (hval j+1) - probe T A (hval i+1) (hval j)):=by
  have lT:Legal T:=s.leg
  let Z (x:t.Hand Ω):=line (fan A (fun k=>T (x k)) (hval j)) i
  have lZ:Legal Z:=by unfold Z;exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_line J) (Plot.app (Plot.app (Plot.app (legal_fan J) (legal_auto A J)) (plot_fun fun J_1 r x_1 a_1=>Plot.app (lT J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (Tilt.Col t) J_1)) (legal_auto Ω J_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (legal_auto (hval j) J))) (legal_auto i J)
  unfold probe
  refine le_trans (b:=ravg (fun x:t.Hand Ω=>(T (x j)⊔Z x).dim)) ?_ ?_
  · have z (x y):Z (fresh x j y)=Z x:=by
      unfold Z
      congr 1
      apply fan_early
      intro k hk
      congr 1
      have h:k≠j:=by rintro rfl;exact lt_irrefl _ hk
      exact fresh_miss x j k y h
    have lc:Legal (fun x:t.Hand Ω=>T (x j)) :=
      legal_fun fun _ _ h=>lT.map ((dCoord j).map h)
    conv_rhs=>rw [ravg_fresh j _ (dSup lc lZ)]
    simp_rw [z,fresh_hit]
    have ls:Legal (fun x=>ravg (fun y=>(T y⊔Z x).dim)):=by
      refine legal_fun fun _ _ u=>(dMeanLeg G Ω).map (plot_fun fun P r _ w => ?_)
      exact (Sub.legal_dim.map (legal_auto V P)).app
        (((Sub.legal_sup.map (legal_auto V P)).app (lT.map w)).app ((lZ.map u).reindex r))
    refine Sums.pointwise _ _ false (Sums.add _ (Display.probability _ _ _ rfl) (Sums.div _ _
      (Sums.sub _ (Sums.self _ _ (dThrough lT A _ _)) (Sums.self _ _ (dThrough lT A _ _)))))
      (Sums.self _ _ ls) True.intro ?_
    intro x
    rw [jump]
    exact s.sup (Z x)
  · have lc:Legal (fun x:t.Hand Ω=>T (x j)) :=
      legal_fun fun _ _ h=>lT.map ((dCoord j).map h)
    refine Sums.pointwise _ _ false (Sums.self _ _ (dSup lc lZ))
      (Sums.add _ (Sums.sub _ (Sums.self _ _ (dThrough lT A _ _)) (Sums.self _ _ (dThrough lT A _ _)))
       (Sums.sub _ (Sums.self _ _ (dThrough lT (toggle i j A) _ _)) (Sums.self _ _ (dThrough lT A _ _)))) True.intro ?_
    intro x
    exact corner A (T:=fun k=>T (x k)) (dTake lT x) i j
end Stable
lemma exists_hval {n i:(fixed ℕ)} (h:i<n):∃ j:HFin n,hval j=i:=by
  (revert h;refine (askSelDi (adSelDi (adSelDi start i) n) _).use ?_;rintro ⟨⟨_,i⟩,n⟩ h);exact ⟨⟨i,h⟩,rfl⟩
set_option maxHeartbeats 160000 in
private lemma toggleLegal {X Y:NSA.Obj.{0}} (i:X) (j:Y):Legal (toggle i j):=by
  unfold toggle
  exact legal_fun fun P _ k =>
    Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) k)
variable [Testable t.Mat]
private lemma dAvgStep {K:NSA.Obj.{0}} [Testable K] [Nonempty K]
    {a b c d e:K→G.R} {u:G.R} (ha:Legal a) (hb:Legal b) (hc:Legal c) (hd:Legal d) (he:Legal e)
    (p:∀ i,u+(a i - b i)/2≤(c i - d i)+(e i - a i)) :
    u+(ravg a - ravg b)/2≤(ravg c - ravg d)+(ravg e - ravg a):=by
  refine Sums.pointwise _ _ false (Sums.add _ (Display.probability _ _ _ rfl)
    (Sums.div _ _ (Sums.sub _ (Sums.self _ _ ha) (Sums.self _ _ hb))))
    (Sums.add _ (Sums.sub _ (Sums.self _ _ hc) (Sums.self _ _ hd))
      (Sums.sub _ (Sums.self _ _ he) (Sums.self _ _ ha))) True.intro p
private lemma dLow {K:NSA.Obj.{0}} [Testable K] [Nonempty K]
    {f:K→G.R} (l:Legal f) (lo:∀ i,0≤f i):0≤ravg f:=by
  simpa only [ravg_const] using ravg_mono (legalK (0:G.R)) l lo
private lemma dInc {K:NSA.Obj.{0}} [Testable K] [Nonempty K]
    {f g:K→G.R} {D:G.R} (l:Legal f) (m:Legal g)
    (b:∀ i,0≤f i - g i∧f i - g i≤D) :
    0≤ravg f - ravg g∧ravg f - ravg g≤D:=by
  rw [← ravg_sub l m]
  have u:=legal_bin Scale.legal_sub l m
  exact ⟨dLow u (fun i=>(b i).1),by
    simpa only [ravg_const] using ravg_mono u (legalK D) (fun i=>(b i).2)⟩
section
variable {T:Ω→V.Sub} (lT:Legal T)
include lT
private lemma meanLeg :
    Legal (fun i j=>ravg (fun A:t.Mat=>probe T A i j)):=by
  refine legal_fun fun _ _ x=>plot_fun fun _ r _ y =>
    (dMeanLeg G t.Mat).map (plot_fun fun P q _ a => ?_)
  exact ((((legal_probe (t:=t)).map (lT P)).app a).app
    ((x.reindex r).reindex q)).app (y.reindex q)
private lemma meanLower (i j:fixed ℕ) :
    0≤ravg (fun A:t.Mat=>probe T A i j):=by
  refine dLow (dProbe (t:=t) lT i j) fun A => ?_
  exact dLow (dThrough lT A i j) (fun x=>Sub.leak_nonneg ..)
private lemma meanUpper (j:fixed ℕ) :
    ravg (fun A:t.Mat=>probe T A t.m j)≤ravg (fun A:t.Mat=>probe T A t.m (2*t.m)):=by
  refine ravg_mono (dProbe (t:=t) lT t.m j) (dProbe (t:=t) lT t.m (2*t.m)) fun A => ?_
  refine ravg_mono (dThrough lT A t.m j) (dThrough lT A t.m (2*t.m)) fun x => ?_
  exact Sub.leak_mono_left (fan_cap A (T:=fun k=>T (x k)) (dTake lT x) j) _
private lemma meanBump (i:t.Row) (j:fixed ℕ) :
    let f u:=ravg fun A:t.Mat=>probe T A u j
    0≤f (hval i+1) - f (hval i)∧f (hval i+1) - f (hval i)≤V.dim:=by
  refine dInc (dProbe (t:=t) lT (hval i+1) j) (dProbe (t:=t) lT (hval i) j) fun A => ?_
  refine dInc (dThrough lT A (hval i+1) j) (dThrough lT A (hval i) j) fun x => ?_
  rw [jump]
  exact ⟨Sub.dim_nonneg _,Sub.dim_le _⟩
private lemma meanShift {ε:G.R} (s:Stable T ε) (i:t.Row) (j:t.Col) :
    let f u v:=ravg fun A:t.Mat=>probe T A u v
    V.dim/2 - 2*ε+(f (hval i+1) (hval j) - f (hval i) (hval j))/2 ≤
      (f (hval i+1) (hval j+1) - f (hval i) (hval j+1)) +
      (f (hval i+1) (hval j+1) - f (hval i+1) (hval j)):=by
  dsimp only
  have e:=toggleLegal i j
  have l:Legal (fun A:t.Mat=>probe T (toggle i j A) (hval i+1) (hval j+1)) :=
    legal_fun fun _ _ h=>(dProbe (t:=t) lT (hval i+1) (hval j+1)).map (e.map h)
  have b:=dAvgStep (u:=V.dim/2-2*ε) (dProbe (t:=t) lT (hval i+1) (hval j))
    (dProbe (t:=t) lT (hval i) (hval j))
    (dProbe (t:=t) lT (hval i+1) (hval j+1))
    (dProbe (t:=t) lT (hval i) (hval j+1)) l (fun A=>s.shift A i j)
  rwa [ravg_reindex (toggle i j) e (toggle_bij i j)
    (dProbe (t:=t) lT (hval i+1) (hval j+1))] at b
private lemma meanFinal (A:t.Mat):probe T A t.m (2*t.m)=ravg (fun x:t.Hand Ω =>
    ((fold V A).image (Sub.pi fun k=>T (x k))).dim):=by
  unfold probe
  congr 1;funext x
  rw [final_rank,fan_last A (dTake lT x)]
end
lemma Stable.rank {T:Ω→V.Sub} {ε} (s:Stable T ε) :
    t.M*(V.dim - 2*(2*ε)) - 4*t.B*V.dim≤ravg (fun A:t.Mat =>
      ravg (fun x:t.Hand Ω=>((fold V A).image (Sub.pi fun k=>T (x k))).dim)):=by
  have lT:Legal T:=s.leg
  refine le_trans (cone t (fun i j=>ravg (fun A:t.Mat=>probe T A i j))
    (meanLeg (t:=t) lT) V.dim (2*ε) (mul_nonneg (by norm_num) s.nonneg)
    (meanLower (t:=t) lT) (meanUpper (t:=t) lT) ?_ ?_) ?_
  · intro i hi j
    obtain ⟨i,rfl⟩:=exists_hval hi
    exact meanBump (t:=t) lT i j
  · intro i hi j hj
    obtain ⟨i,rfl⟩:=exists_hval hi
    obtain ⟨j,rfl⟩:=exists_hval hj
    exact meanShift (t:=t) lT s i j
  · rw [funext (meanFinal (t:=t) lT)]
lemma Tilt.dim_goal (t:Tilt G) (V:C.Obj):(t.Goal V).dim=t.M*V.dim:=by
  rw [Tilt.Goal,HX.Obj.dim_pi (fun _:t.Row=>V) (legalK V),Scale.sum_const,hcard_hFin];rfl
lemma Tilt.count (t:Tilt G):G.res (hcard t.Col)=2*t.M:=by
  unfold Tilt.Col Tilt.M
  rw [hcard_hFin]
  rw [hnatCast_mul,hnatCast_ofNat,Scale.res_mul (Grow.twoBound _) t.mod_m,Scale.res_ofNat]
variable {W:C.Obj}
def cost (f:(HX.Hom V W)) (U:V.Sub) :=
  (U.dim - (f.image U).dim)+(W.dim - (f.image U).dim)
lemma legal_cost:Legal (@cost G κ C):=by unfold cost;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app (Plot.app (Sub.legal_dim J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) a_3)) (Plot.app (Plot.app (Sub.legal_dim J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)))) (Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app (legal_dim J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Sub.legal_dim J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)))
lemma cost_nonneg (f:(HX.Hom V W)) (U:V.Sub):0≤cost f U:=add_nonneg (sub_nonneg.mpr (f.dim_image_le U)) (sub_nonneg.mpr (Sub.dim_le _))
omit [Testable t.Mat] in
lemma input_dim (T:Ω→V.Sub) (lT:Legal T) :
    ravg (fun x:t.Hand Ω=>(Sub.pi fun k=>T (x k)).dim)
      = 2*t.M*ravg (fun x=>(T x).dim):=by
  letI:Testable t.Col:=Scale.Small.testable G _
  have h:Legal (fun x:t.Hand Ω=>fun j=>(T (x j)).dim):=by
    refine legal_fun fun _ _ l=>plot_fun fun P r _ v => ?_
    exact (dDim lT).map (((((legal_ieval P).app (legal_auto t.Col P)).app
      (legal_auto Ω P)).app (l.reindex r)).app v)
  have d:Legal (fun j:t.Col=>fun x:t.Hand Ω=>(T (x j)).dim):=by
    refine legal_fun fun _ _ l=>plot_fun fun P r _ v => ?_
    exact (h.map v).app (l.reindex r)
  simp_rw [fun x:t.Hand Ω=>Sub.dim_pi (fun k=>T (x k)) (legalK V) (dTake lT x)]
  rw [← t.count, ← Scale.sum_const]
  refine Sums.pointwise _ _ false
    (Sums.exchange _ _ _ _ (fun x=>(Sums.self _ _ (h.app (legal_auto x)))) h)
    (Sums.self _ _ (legalK _)) True.intro ?_
  intro i
  exact ravg_coord i (fun x=>(T x).dim) (dDim lT)
lemma Stable.cost_bound {T:Ω→V.Sub} {ε} (s:Stable T ε) :
    ravg (fun A:t.Mat=>ravg (fun x:t.Hand Ω =>
      cost (fold V A) (Sub.pi fun k=>T (x k))))≤8*t.B*V.dim+10*t.M*ε:=by
  have lT:Legal T:=s.leg
  have lX:=dDim (dInput (t:=t) lT)
  let Y (A:t.Mat) (x:t.Hand Ω):=((fold V A).image (Sub.pi fun k=>T (x k))).dim
  have lY:Legal (fun A:t.Mat=>ravg (Y A)) :=
    legal_fun fun _ _ h=>(dMeanLeg G (t.Hand Ω)).map ((dOutput lT).map h)
  let u:=ravg (fun x:t.Hand Ω=>(Sub.pi fun k=>T (x k)).dim)
  have b (A:t.Mat):ravg (fun x:t.Hand Ω =>
      cost (fold V A) (Sub.pi fun k=>T (x k))) =
      (u - ravg (Y A))+((t.Goal V).dim - ravg (Y A)):=by
    have q:Legal (Y A):=(dOutput lT).app (legal_auto A)
    unfold cost
    rw [ravg_add (legal_bin Scale.legal_sub lX q)
      (legal_bin Scale.legal_sub (legalK _) q),ravg_sub lX q,
      ravg_sub (legalK _) q,ravg_const]
  rw [funext b]
  rw [ravg_add (legal_bin Scale.legal_sub (legalK _) lY)
    (legal_bin Scale.legal_sub (legalK _) lY),ravg_sub (legalK _) lY,
    ravg_sub (legalK _) lY,ravg_const,ravg_const,Tilt.dim_goal]
  unfold u Y
  rw [input_dim T lT]
  linarith only [s.rank (t:=t),mul_le_mul_of_nonneg_left s.upper t.M_pos.le]
end OAI.NumberTheory.RankCircuits.XTR.Dither
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {t:Tilt G}
variable {W:C.Obj} (f:(HX.Hom V W)) (s:V.Sector)
def send (U:V.Sub):s.obj.Sub :=
  s.down (f.preimage (f.image U))
lemma legal_send:Legal (@send G κ C):=by unfold send;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>Plot.app (Plot.app (Plot.app (Sector.legal_down J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›))
lemma send_mono:Monotone (send f s) :=
  fun _ _ h=>s.down_mono (f.preimage_mono (f.image_mono h))
lemma cost_bounds (U:V.Sub) :
    (U⊓f.ker).dim≤cost f U∧W.dim - (f.image U).dim≤cost f U ∧
      |U.dim - W.dim| ≤ cost f U:=by
  unfold cost
  rw [abs_le]
  constructor
  · linarith only [f.dim_inf_ker_add_image U,(f.image U).dim_le]
  exact ⟨by linarith only [f.dim_image_le U],
    by constructor <;> linarith only [f.dim_image_le U,(f.image U).dim_le]⟩
lemma leak_send (A B:V.Sub):(send f s A).leak (send f s B)≤A.leak B:=by
  rw [← s.leak_up,send,send,s.up_down,s.up_down]
  apply (Sub.leak_sup_le ..).trans
  rw [Sub.leak_self,add_zero]
  apply (Sub.leak_inf_le ..).trans
  rw [Sub.leak_self,add_zero]
  exact (f.leak_preimage_le ..).trans (f.leak_image_le ..)
lemma leak_image {A B U:V.Sub} (a:A≤U) (b:B≤U) :
    A.leak B≤(f.image A).leak (f.image B)+cost f U:=by
  rw [Sub.leak_eq,Sub.leak_eq,← f.image_sup]
  have h:((A⊔B)⊓f.ker).dim≤cost f U :=
    (Sub.dim_mono (inf_le_inf (sup_le a b) le_rfl)).trans (cost_bounds f U).1
  (linarith only [h,Hom.dim_inf_ker_add_image f (A⊔B),Hom.dim_image_le f B])
lemma leak_send_lower {A B L U:V.Sub} (a:A≤U) (b:B≤U)
    (l:L≤A) (m:L≤B) (low:s.lo≤L) :
    A.leak B≤(send f s A).leak (send f s B)+(cost f U+cost f (L⊔s.hi)):=by
  let M:=f.image (L⊔s.hi)
  have la:L≤f.preimage (f.image A):=Hom.image_le.mp (f.image_mono l)
  have lb:L≤f.preimage (f.image B):=Hom.image_le.mp (f.image_mono m)
  have sb:s.up (send f s B)≤f.preimage (f.image B):=by
    rw [send,s.up_down];exact sup_le inf_le_left (low.trans lb)
  have h:(f.image A⊓M).leak (f.image B)≤(send f s A).leak (send f s B):=by
    unfold M
    rw [inf_comm,← Hom.image_inf_preimage,f.leak_image,sup_inf_assoc_of_le _ la]
    rw [Sub.sup_leak,Sub.leak_eq_zero.mpr (lb.trans le_sup_right),zero_add,← s.leak_up]
    refine le_trans ?_ (Sub.leak_anti_right _ sb)
    apply Sub.leak_mono_left
    rw [send,s.up_down,inf_comm]
    exact le_sup_left
  have q:=Sub.leak_anti_right (f.image A)
    (inf_le_right (a:=M) (b:=f.image B))
  rw [Sub.leak_inf] at q
  have h':(f.image A).leak M≤cost f (L⊔s.hi):=by
    apply (Sub.leak_mono_left le_top _).trans
    rw [Sub.top_leak]
    exact (cost_bounds ..).2.1
  (linarith only [leak_image f a b,h,q,h'])
end OAI.NumberTheory.RankCircuits.XTR.Dither
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {t:Tilt G}
variable {Ω:NSA.Obj.{0}}
abbrev Half (Ω:NSA.Obj.{0}):=(ProdObj Coin Ω)
abbrev Draw (Ω:NSA.Obj.{0}):=(ProdObj (Half Ω) Ω)
def src (y:Half Ω):Prop:=ifst y=std true
lemma legal_src:Legal (src (Ω:=Ω)):=by unfold src;exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto Coin J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J) a))) (legal_auto (std true) J)
def deal (L D:Ω→V.Sub) (z:Draw Ω):V.Sub :=
  if src (ifst z) then L (isnd z) else D (isnd (ifst z))
lemma legal_deal:Legal (deal (Ω:=Ω) (V:=V)):=by unfold deal;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_ite (Plot.app (legal_src J_2) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Half Ω)) Ω) J_2) a_2))) (Plot.app (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Half Ω)) Ω) J_2) a_2))) (Plot.app (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Coin) Ω) J_2) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj Coin Ω)) Ω) J_2) a_2)))))
private def zipOp {I J K:NSA.Obj.{0}}:Arr (Arr I J) (Arr (Arr I K) (Arr I (ProdObj J K))) :=
  (by refine (imSelDi (adSelDi (adSelDi (adSelDi start I) J) K) _).pick ?_
      exact fun _ y x i=>(y i,x i))
def zip {I J K:NSA.Obj.{0}}
    (y:(Arr I J)) (x:(Arr I K)):(Arr I (((ProdObj J K)))) :=
  zipOp y x
lemma zip_eq {I J K:NSA.Obj.{0}}
    (y:(Arr I J)) (x:(Arr I K)) (i:I):zip y x i=ipair (y i) (x i):=by (refine (askSelDi (adSelDi (adSelDi (adSelDi (adSelDi (adSelDi (adSelDi start J) K) I) y) x) i) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,J⟩,K⟩,I⟩,y⟩,x⟩,i⟩);rfl
lemma ravg_coin (f:Coin→G.R) (l:Legal f) :
    ravg f=(f (std true)+f (std false))/2:=by
  let s (x:Coin):Coin:=(by refine (imSelDi (adSelDi start x) _).pick ?_;exact (fun ρ => !ρ.2))
  have ls:Legal s:=by unfold s;exact fun I=>plot_fun fun J r x a=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J) a)
  have b:Function.Bijective s:=by
    apply Function.Involutive.bijective
    intro x;unfold s;(refine (askSelDi (adSelDi start x) _).use ?_;rintro ⟨_,x⟩);simp
  suffices (ravg (fun x=>f (s x))+ravg f)/2=(f (std true)+f (std false))/2 by
    rw [ravg_reindex s ls b l] at this
    (linarith only [this])
  refine Sums.pointwise _ _ false (Sums.div _ _ (Sums.add _ (Sums.self _ _ (legal_fun fun _ _ h=>l.map (ls.map h))) (Sums.self _ _ l))) (Display.probability _ _ _ rfl) True.intro ?_
  intro x
  rcases (show x=std true∧s x=std false∨x=std false∧s x=std true by
          unfold s;(refine (askSelDi (adSelDi start x) _).use ?_;rintro ⟨_,x⟩);cases x <;> simp)
    with ⟨h,g⟩|⟨h,g⟩ <;> rw [g,h]
  ring
section
variable [HFinite Ω] [Testable Ω] [Nonempty Ω]
private lemma splitMean {I J:NSA.Obj.{0}} [HFinite J] [Testable J] [Nonempty J]
    {f:ProdObj I J→G.R} (l:Legal f):Legal (fun x=>ravg (fun y=>f (ipair x y))) :=
  legal_fun fun _ _ h=>(dMeanLeg G J).map (plot_fun fun P k _ m =>
    l.map (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
      (legal_auto _ P) (h.reindex k)) m)))
lemma deal_mean (L D:Ω→V.Sub) (f:V.Sub→G.R)
    (lL:Legal L) (lD:Legal D) (lf:Legal f) :
    ravg (fun z=>f (deal L D z)) =
      ravg (fun x=>f (L x)+f (D x)) /2:=by
  have u:Legal (fun z=>f (deal L D z)):=by
    have w:=(legal_deal.app lL).app lD
    exact legal_fun fun _ _ k=>lf.map (w.map k)
  rw [ravg_prod u,ravg_prod (splitMean u),ravg_coin _ (splitMean (splitMean u))]
  have h:std false≠std true:=by refine (askSelDi start _).use ?_;intro;change false≠true;decide
  simp [deal,src,h]
  rw [ravg_add (legal_fun fun _ _ h=>lf.map (lL.map h))
    (legal_fun fun _ _ h=>lf.map (lD.map h))]
lemma stable_deal {L D:Ω→V.Sub} (lL:Legal L) (lD:Legal D) (ε:G.R)
    (m:V.dim/2 - ε≤ravg (fun x=>(L x).dim+(D x).dim) /2)
    (b:∀ Z,ravg (fun x=>(L x⊓Z).dim+(D x⊓Z).dim) /2≤Z.dim/2+ε) :
    Stable (deal L D) ε:=by
  refine ⟨(legal_deal.app lL).app lD,?_,fun Z => ?_⟩
  · rwa [deal_mean L D Sub.dim lL lD (Sub.legal_dim.app (legal_auto V))]
  · rw [deal_mean L D (fun A=>(A⊓Z).dim) lL lD
      (legal_fun fun P _ a=>(Sub.legal_dim.map (legal_auto V P)).app
        (((Sub.legal_inf.map (legal_auto V P)).app a).app (legal_auto Z P)))]
    exact b Z
end
abbrev Tilt.Key (t:Tilt G) (Ω:NSA.Obj.{0}):=t.Hand (Half Ω)
def joinDeal (y:t.Key Ω) (L D:Ω→V.Sub) (x:t.Hand Ω):(t.Deck V).Sub :=
  Sub.pi fun i=>if src (y i) then L (x i) else D (isnd (y i))
lemma legal_join:Legal (joinDeal (t:=t) (Ω:=Ω) (V:=V)):=by
  refine legal_fun fun _ _ hy=>plot_fun fun _ a _ hL =>
    plot_fun fun _ b _ hD=>plot_fun fun P c _ hx => ?_
  refine ((((Sub.legal_pi P).app (legal_auto t.Col P)).app (plot_proof _)).app (legalK V P)).app ?_
  refine plot_fun fun Q d _ k => ?_
  have y:=((((legal_ieval Q).app (legal_auto t.Col Q)).app (legal_auto (Half Ω) Q)).app
    ((((hy.reindex a).reindex b).reindex c).reindex d)).app k
  have x:=((((legal_ieval Q).app (legal_auto t.Col Q)).app (legal_auto Ω Q)).app (hx.reindex d)).app k
  exact plot_ite (legal_src.map y)
    ((((hL.reindex b).reindex c).reindex d).app x)
    (((hD.reindex c).reindex d).app (Transfer.Prog.plot_read _ _ _
      (Transfer.Prog.plot_push _ _ (legal_auto _ Q) y)))
private lemma legalForm (y:t.Key Ω) {L D:Ω→V.Sub} (lL:Legal L) (lD:Legal D) (x:t.Hand Ω) :
    Legal (fun i=>if src (y i) then L (x i) else D (isnd (y i))):=by
  refine legal_fun fun P _ h => ?_
  have k:=(legal_ieval_const y).map h
  exact plot_ite (legal_src.map k) (lL.map ((legal_ieval_const x).map h))
    (lD.map (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) k)))
variable (S P:Ω→V.Sector)
abbrev hi (F:Ω→V.Sector) (x:Ω):=(F x).hi
abbrev lo (F:Ω→V.Sector) (x:Ω):=(F x).lo
def damage (A:t.Mat) (y:t.Key Ω) (x:t.Hand Ω) :=
  cost (fold V A) (joinDeal y (hi S) (lo P) x) +
  cost (fold V A) (joinDeal y (lo S) (hi P) x)
lemma legal_hi:Legal (hi (Ω:=Ω) (V:=V)):=by unfold hi;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Sector.legal_hi J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))) a_1)
lemma legal_lo:Legal (lo (Ω:=Ω) (V:=V)):=by unfold lo;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Sector.legal_lo J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))) a_1)
lemma legal_damage:Legal (damage (t:=t) (Ω:=Ω) (V:=V)):=by unfold damage;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>plot_fun fun J_2 r_1 x_2 a_2=>plot_fun fun J_3 r_2 x_3 a_3=>plot_fun fun J_4 r_3 x_4 a_4=>Plot.app (Plot.app (Scale.legal_add J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_4) (legal_auto (Tilt.Deck t V) J_4)) (legal_auto (Tilt.Goal t V) J_4)) (Plot.app (Plot.app (legal_fold J_4) (legal_auto V J_4)) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_join J_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (legal_hi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (legal_lo J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) a_4))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_4) (legal_auto (Tilt.Deck t V) J_4)) (legal_auto (Tilt.Goal t V) J_4)) (Plot.app (Plot.app (legal_fold J_4) (legal_auto V J_4)) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_join J_4) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (legal_lo J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (legal_hi J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) a_4))
def copies (y:t.Key Ω):G.R :=
  Scale.sum fun i=>if src (y i) then 1 else 0
def invert {I:NSA.Obj.{0}} (y:(Arr I (Half Ω))):(Arr I (Half Ω)) :=
  (by refine (imSelDi (adSelDi (adSelDi (adSelDi start I) Ω) y) _).pick ?_;exact (fun ρ i=>(!((ρ.2 i).1),((ρ.2 i).2))))
lemma invert_bij:Function.Bijective (invert:t.Key Ω→_):=by
  apply Function.Involutive.bijective
  intro y;(refine (askSelDi (adSelDi (adSelDi (adSelDi start (Tilt.m t)) Ω) y) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,Ω⟩,y⟩);funext;simp
private lemma legalCopies (y:t.Key Ω) :
    Legal (fun i=>if src (y i) then (1:G.R) else 0) :=
  legal_fun fun P _ h=>plot_ite (legal_src.map ((legal_ieval_const y).map h))
    (legal_auto _ P) (legal_auto _ P)
lemma copies_add_invert (y:t.Key Ω) :
    copies y+copies (invert y)=2*t.M:=by
  rw [← t.count]
  unfold copies
  rw [← Scale.sum_add (legalCopies _) (legalCopies _)]
  calc
    _=Scale.sum (fun _:t.Col=>(1:G.R)):=by
      congr 1;funext i
      have e:src (invert y i) ↔ ¬ src (y i):=by unfold src;(refine (askSelDi (adSelDi (adSelDi (adSelDi (adSelDi start Ω) (Tilt.m t)) y) i) _).use ?_;rintro ⟨⟨⟨⟨_,Ω⟩,m⟩,y⟩,i⟩);simp
      rw [if_congr e rfl rfl]
      split_ifs <;> simp
    _=_:=by rw [Scale.sum_const,mul_one]
lemma copies_bound (y:t.Key Ω):copies y≤2*t.M:=by
  rw [← t.count]
  unfold copies
  exact le_trans (Scale.sum_mono (legalCopies y) (legalK (1:G.R))
    (by intro i;split_ifs <;> simp)) (le_of_eq (by rw [Scale.sum_const,mul_one]))
private lemma below {I:NSA.Obj.{0}} [Testable I] [HFinite I] [Nonempty I] {f:I→G.R}
    (l:Legal f) {x} (h:ravg f≤x):∃ i,f i≤x:=by
  obtain ⟨i,g⟩:=l.exists_min
  exact ⟨i,le_trans (by refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ l) True.intro ?_;exact g) h⟩
private lemma costLegal {L D:Ω→V.Sub} (lL:Legal L) (lD:Legal D) :
    Legal (fun (A:t.Mat) (y:t.Key Ω) x=>cost (fold V A) (joinDeal y L D x)):=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ k=>plot_fun fun P z _ x => ?_
  have f:=(legal_fold.map (legal_auto V P)).app ((a.reindex r).reindex z)
  have u:=(((legal_join.map (k.reindex z)).app (lL P)).app (lD P)).app x
  exact ((((legal_cost P).app (legal_auto (t.Deck V) P)).app (legal_auto (t.Goal V) P)).app f).app u
private lemma splitThree {I J K:NSA.Obj.{0}}
    [HFinite I] [Testable I] [Nonempty I] [HFinite J] [Testable J] [Nonempty J]
    [HFinite K] [Testable K] [Nonempty K]
    {f g:I→J→K→G.R} (u:Legal f) (v:Legal g) :
    ravg (fun i=>ravg (fun j=>ravg (fun k=>f i j k+g i j k))) =
    ravg (fun i=>ravg (fun j=>ravg (f i j)))+ravg (fun i=>ravg (fun j=>ravg (g i j))):=by
  have d {a:I→J→K→G.R} (l:Legal a) :
      Legal (fun i=>ravg (fun j=>ravg (a i j))) :=
    legal_fun fun _ _ h=>(dMeanLeg G J).map
      (plot_fun fun _ r _ y=>(dMeanLeg G K).map (((l.map h).reindex r).app y))
  rw [← ravg_add (d u) (d v)]
  congr 1;funext i
  have e {a:I→J→K→G.R} (l:Legal a) :
      Legal (fun j=>ravg (a i j)) :=
    legal_fun fun _ _ h=>(dMeanLeg G K).map ((l.app (legal_auto i)).map h)
  rw [← ravg_add (e u) (e v)]
  congr 1;funext j
  exact ravg_add ((u.app (legal_auto i)).app (legal_auto j))
    ((v.app (legal_auto i)).app (legal_auto j))
variable [HFinite Ω] [Testable Ω] [Nonempty Ω] [Testable (t.Hand Ω)]
  [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))]
private def zipL {I J K:NSA.Obj.{0}} (x:Arr I (ProdObj J K)):Arr I J :=
  (by refine (imSelDi (adSelDi (adSelDi (adSelDi (adSelDi start I) J) K) x) _).pick ?_
      exact fun ρ i=>(ρ.2 i).1)
private def zipR {I J K:NSA.Obj.{0}} (x:Arr I (ProdObj J K)):Arr I K :=
  (by refine (imSelDi (adSelDi (adSelDi (adSelDi (adSelDi start I) J) K) x) _).pick ?_
      exact fun ρ i=>(ρ.2 i).2)
private lemma zipL_apply {I J K:NSA.Obj.{0}} (x:Arr I (ProdObj J K)) (i:I) :
    zipL x i=ifst (x i):=by
  refine (askSelDi (adSelDi (adSelDi (adSelDi (adSelDi (adSelDi start I) J) K) x) i) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,K⟩,x⟩,i⟩
  rfl
private lemma zipR_apply {I J K:NSA.Obj.{0}} (x:Arr I (ProdObj J K)) (i:I) :
    zipR x i=isnd (x i):=by
  refine (askSelDi (adSelDi (adSelDi (adSelDi (adSelDi (adSelDi start I) J) K) x) i) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,K⟩,x⟩,i⟩
  rfl
private lemma zipBij {I J K:NSA.Obj.{0}} :
    Function.Bijective (fun z:ProdObj (Arr I J) (Arr I K)=>zip (ifst z) (isnd z)):=by
  let u (x:Arr I (ProdObj J K)):=ipair (zipL x) (zipR x)
  constructor
  · suffices Function.LeftInverse u (fun z:ProdObj (Arr I J) (Arr I K) =>
      zip (ifst z) (isnd z)) from this.injective
    intro z
    have a:zipL (zip (ifst z) (isnd z))=ifst z:=by
      apply arr_ext
      intro i;rw [zipL_apply,zip_eq,ifst_ipair]
    have b:zipR (zip (ifst z) (isnd z))=isnd z:=by
      apply arr_ext
      intro i;rw [zipR_apply,zip_eq,isnd_ipair]
    simp only [u,a,b,ipair_eta]
  · intro x
    refine ⟨u x,?_⟩
    apply arr_ext
    intro i
    simp only [u,ifst_ipair,isnd_ipair,zip_eq,zipL_apply,zipR_apply,ipair_eta]
omit [Testable Ω] in
lemma cost_split (L D:Ω→V.Sub) (lL:Legal L) (lD:Legal D) (A:t.Mat) :
    ravg (fun z:t.Hand (Draw Ω) =>
        cost (fold V A) (Sub.pi fun i=>deal L D (z i))) =
      ravg (fun y=>ravg (fun x=>cost (fold V A) (joinDeal y L D x))):=by
  have b:Function.Bijective (fun p:(ProdObj (t.Key Ω) (t.Hand Ω))=>zip (ifst p) (isnd p)):=by
    exact zipBij
  have hz:Legal (fun p:ProdObj (t.Key Ω) (t.Hand Ω)=>zip (ifst p) (isnd p)):=by
    have a:Legal (@ifst (t.Key Ω) (t.Hand Ω)) :=
      legal_fun fun P _ h=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) h)
    have b:Legal (@isnd (t.Key Ω) (t.Hand Ω)) :=
      legal_fun fun P _ h=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) h)
    refine legal_fun fun P _ k => ?_
    exact ((((legal_ieval P).app (legal_auto (t.Hand Ω) P)).app
      (legal_auto (t.Hand (Draw Ω)) P)).app
      ((legal_ieval_const (zipOp (I:=t.Col) (J:=Half Ω) (K:=Ω))).map (a.map k))).app (b.map k)
  have q:Legal (fun z:t.Hand (Draw Ω)=>cost (fold V A) (Sub.pi fun i=>deal L D (z i))):=by
    have v:=(((legal_cost.app (legal_auto (t.Deck V))).app (legal_auto (t.Goal V))).app
      (legal_auto (fold V A)))
    exact legal_fun fun _ _ h=>v.map ((dInput ((legal_deal.app lL).app lD)).map h)
  rw [← ravg_reindex _ hz b q,ravg_prod (legal_fun fun _ _ h=>q.map (hz.map h))]
  simp [zip_eq,deal,joinDeal]
lemma freeze [Testable t.Mat] {ε:G.R} (lS:Legal S) (lP:Legal P)
    (s:Stable (deal (hi S) (lo P)) ε)
    (p:Stable (deal (lo S) (hi P)) ε) :
    ∃ (A:t.Mat) (y:t.Key Ω),t.M≤copies y ∧
      ravg (damage S P A y)≤4*(8*t.B*V.dim+10*t.M*ε):=by
  let d (A:t.Mat) (y:t.Key Ω):=ravg (damage S P A y)
  have ld:Legal d:=legal_fun fun _ _ a=>plot_fun fun _ z _ h =>
    (dMeanLeg G (t.Hand Ω)).map ((((legal_damage.app lS).app lP).map (a.reindex z)).app h)
  let b:=8*t.B*V.dim+10*t.M*ε
  have h:ravg (fun A=>ravg (d A))≤b+b:=by
    unfold d damage
    rw [splitThree (costLegal (t:=t) (legal_hi.app lS) (legal_lo.app lP))
      (costLegal (t:=t) (legal_lo.app lS) (legal_hi.app lP))]
    apply add_le_add
    · have g:=s.cost_bound (t:=t)
      simpa only [cost_split (hi S) (lo P) (legal_hi.app lS) (legal_lo.app lP)] using g
    · have g:=p.cost_bound (t:=t)
      simpa only [cost_split (lo S) (hi P) (legal_lo.app lS) (legal_hi.app lP)] using g
  obtain ⟨A,hA⟩:=below (legal_fun fun _ _ k=>(dMeanLeg G (t.Key Ω)).map (ld.map k)) h
  have li:Legal (invert:t.Key Ω→_):=by
    unfold invert
    exact legal_fun fun P _ k=>Transfer.Prog.plot_read _ _ _
      (Transfer.Prog.plot_push _ _ (legal_auto _ P) k)
  have la:=ld.app (legal_auto A)
  have lb:Legal (fun y=>d A (invert y)):=legal_fun fun _ _ k=>la.map (li.map k)
  have q:ravg (fun y=>d A y+d A (invert y))≤4*b:=by
    rw [ravg_add la lb,ravg_reindex _ li invert_bij la]
    (linarith only [hA])
  obtain ⟨y,hy⟩:=below (legal_bin Scale.legal_add la lb) q
  have n (y):0≤d A y:=by
    unfold d
    refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl)
      (Sums.self _ _ ((((legal_damage.app lS).app lP).app (legal_auto A)).app (legal_auto y))) True.intro ?_
    exact fun _=>add_nonneg (cost_nonneg ..) (cost_nonneg ..)
  by_cases h:t.M≤copies y
  · exact ⟨A,y,h,(le_add_of_nonneg_right (n _)).trans hy⟩
  · exact ⟨A,invert y,by (linarith only [h,copies_add_invert y]),
      (le_add_of_nonneg_left (n _)).trans hy⟩
end OAI.NumberTheory.RankCircuits.XTR.Dither
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {t:Tilt G}
variable {Ω:NSA.Obj.{0}}
structure Codec (t:Tilt G) [HFinite Ω] [Nonempty Ω]
    (S:Ω→V.Sector) (δ:G.R) where
  out:(t.Deck V).Sector
  push:(Ω→V.Sub)→t.Hand Ω → out.obj.Sub
  legal_push:Legal push
  mono {X Y} (lX:Legal X) (lY:Legal Y) (h:∀ o,X o≤Y o) (x):push X x≤push Y x
  natural (X:Ω→V.Sub) (g:Ω→Ω) (x y:t.Hand Ω)
      (h:∀ i,g (x i)=y i):push (fun o=>X (g o)) x=push X y
  n:G.R
  many:t.M≤n
  few:n≤2*t.M
  size :
    |out.obj.dim - n*ravg (fun o=>(S o).obj.dim)| ≤ δ
  upper {X Y} (lX:Legal X) (lY:Legal Y) :
    ravg (fun x=>(push X x).leak (push Y x))≤n*ravg (fun o=>(X o).leak (Y o))
  lower {X Y} (lX:Legal X) (lY:Legal Y)
      (bX:∀ o,(S o).lo≤X o∧X o≤(S o).hi)
      (bY:∀ o,(S o).lo≤Y o∧Y o≤(S o).hi) :
    n*ravg (fun o=>(X o).leak (Y o))≤ravg (fun x=>(push X x).leak (push Y x))+δ
variable {S P:Ω→V.Sector} (lP:Legal P) (y:t.Key Ω)
variable {X Y:Ω→V.Sub}
private lemma lPad {D:Ω→V.Sub} (lD:Legal D) (y:t.Key Ω) :
    Legal (fun i=>if src (y i) then ⊥ else D (isnd (y i))):=by
  refine legal_fun fun P _ h => ?_
  have k:=(legal_ieval_const y).map h
  exact plot_ite (legal_src.map k) (legal_auto _ P)
    (lD.map (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) k)))
private lemma dLeak {A:NSA.Obj.{0}} {f g:A→V.Sub} (a:Legal f) (b:Legal g) :
    Legal (fun x=>(f x).leak (g x)) :=
  legal_fun fun P _ h =>
    ((Sub.legal_leak.map (legal_auto V P)).app (a.map h)).app (b.map h)
private lemma lDim {A:NSA.Obj.{0}} {f:A→V.Sub} (a:Legal f) :
    Legal (fun x=>(f x).dim) :=
  legal_fun fun P _ h=>(Sub.legal_dim.map (legal_auto V P)).app (a.map h)
def pad (lP:Legal P) (y:t.Key Ω):(t.Deck V).Sector where
  lo:=Sub.pi fun i=>if src (y i) then ⊥ else lo P (isnd (y i))
  hi:=Sub.pi fun i=>if src (y i) then ⊥ else hi P (isnd (y i))
  le:=Sub.pi_mono (by intro;split_ifs;exact le_rfl;exact Sector.le _) (legalK V) (lPad (legal_hi.app lP) y)
lemma pad_le (lX:Legal X) (x:t.Hand Ω) :
    (pad lP y).lo≤joinDeal y X (lo P) x :=
  Sub.pi_mono (by intro;split_ifs;exact bot_le;exact le_rfl) (legalK V) (legalForm y lX (legal_lo.app lP) x)
lemma pad_sup (lX:Legal X) (x:t.Hand Ω) :
    joinDeal y X (lo P) x⊔(pad lP y).hi=joinDeal y X (hi P) x:=by
  unfold joinDeal pad;dsimp
  rw [← Sub.pi_sup (legalK V) (legalForm y lX (legal_lo.app lP) x) (lPad (legal_hi.app lP) y)]
  congr 1;funext i
  split_ifs
  · simp
  · exact sup_eq_right.mpr (Sector.le _)
lemma pad_dim (lX:Legal X) (x:t.Hand Ω) :
    (pad lP y).obj.dim =
      (joinDeal y X (hi P) x).dim - (joinDeal y X (lo P) x).dim:=by
  rw [Sector.dim_obj]
  unfold joinDeal pad;dsimp
  have ph:=lPad (legal_hi.app lP) y
  have pl:=lPad (legal_lo.app lP) y
  have sh:=legalForm y lX (legal_hi.app lP) x
  have sl:=legalForm y lX (legal_lo.app lP) x
  rw [Sub.dim_pi _ (legalK V) ph,Sub.dim_pi _ (legalK V) pl,Sub.dim_pi _ (legalK V) sh,
    Sub.dim_pi _ (legalK V) sl,← Scale.sum_sub (lDim ph) (lDim pl),
    ← Scale.sum_sub (lDim sh) (lDim sl)]
  congr 1;funext i;split_ifs
  · simp
  · rfl
include lP
lemma join_mono (lY:Legal Y) (h:∀ o,X o≤Y o) (x:t.Hand Ω) :
    joinDeal y X (lo P) x≤joinDeal y Y (lo P) x :=
  Sub.pi_mono (by intro;split_ifs;exact h _;exact le_rfl) (legalK V) (legalForm y lY (legal_lo.app lP) x)
variable [HFinite Ω] [Testable Ω] [Nonempty Ω] [Testable (t.Hand Ω)]
lemma join_leak (lX:Legal X) (lY:Legal Y) :
    ravg (fun x=>(joinDeal y X (lo P) x).leak (joinDeal y Y (lo P) x)) =
      copies y*ravg (fun o=>(X o).leak (Y o)):=by
  unfold joinDeal copies
  letI:Testable t.Col:=Scale.Small.testable G _
  let f (X:Ω→V.Sub) (x:t.Hand Ω) (i:t.Col) :=
    if src (y i) then X (x i) else lo P (isnd (y i))
  have lf {X:Ω→V.Sub} (l:Legal X):Legal (f X):=by
    refine legal_fun fun _ _ a=>plot_fun fun Q r _ i => ?_
    have k:=(legal_ieval_const y).map i
    have u:=((((legal_ieval Q).app (legal_auto t.Col Q)).app (legal_auto Ω Q)).app (a.reindex r)).app i
    exact plot_ite (legal_src.map k) (l.map u)
      ((legal_lo.app lP).map
        (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ Q) k)))
  have q:Legal (fun x=>fun i=>(f X x i).leak (f Y x i)):=by
    refine legal_fun fun _ _ a=>plot_fun fun Q r _ i => ?_
    exact ((Sub.legal_leak.map (legal_auto V Q)).app
      ((((lf lX).map a).reindex r).app i)).app ((((lf lY).map a).reindex r).app i)
  simp_rw [fun x=>Sub.leak_pi _ _ (legalK V)
    (legalForm y lX (legal_lo.app lP) x) (legalForm y lY (legal_lo.app lP) x)]
  refine Sums.pointwise _ _ false (Sums.exchange _ _ _ _
    (fun x=>Sums.self _ _ (q.app (legal_auto x))) q)
    (Sums.mul_right _ _ (Sums.self _ _ (legalCopies y))) True.intro ?_
  intro i
  by_cases h:src (y i)
  · simpa [h] using ravg_coord i (fun o=>(X o).leak (Y o)) (dLeak lX lY)
  · simp [h]
lemma encode (lS:Legal S) (A:t.Mat) (many:t.M≤copies y)
    (δ) (h:ravg (damage S P A y)≤δ) :
    Nonempty (Codec t S δ):=by
  let f:=fold V A
  let s:=pad lP y
  have ll:Legal (lo S):=by exact fun I=>Plot.app (legal_lo I) (lS I)
  have lh:Legal (hi S):=by exact fun I=>Plot.app (legal_hi I) (lS I)
  have ld:=(((legal_damage.app lS).app lP).app (legal_auto A)).app (legal_auto y)
  have lj:=(legal_join (V:=V)).app (legal_auto y)
  have lt:=(legal_lo.app lP)
  have ls:=((((legal_send.app (legal_auto (t.Deck V))).app
    (legal_auto (t.Goal V))).app (legal_auto f)).app (legal_auto s))
  have k:Legal (fun (X:Ω→V.Sub) (x:t.Hand Ω) =>
      send f s (joinDeal y X (lo P) x)) :=
    legal_fun fun _ _ a=>plot_fun fun Q r _ b =>
      ls.map ((((lj Q).app (a.reindex r)).app (lt Q)).app b)
  refine ⟨⟨s,fun X x=>send f s (joinDeal y X (lo P) x),k, ?_, ?_,
    copies y,many,copies_bound y, ?_, ?_, ?_⟩⟩
  · intro X Y lX lY g x;exact send_mono _ _ (join_mono lP y lY g x)
  · intro X g x z e;simp [joinDeal,e]
  · apply le_trans _ h
    have e (o):(S o).obj.dim=(hi S o).leak (lo S o):=by
      rw [Sub.leak,inf_eq_right.mpr (S o).le,Sector.dim_obj]
    simp_rw [e]
    rw [← join_leak lP y lh ll]
    have g (x) : |s.obj.dim - (joinDeal y (hi S) (lo P) x).leak (joinDeal y (lo S) (lo P) x)|
        ≤ damage S P A y x:=by
      have l:=join_mono lP y (X:=lo S) lh (fun o=>(S o).le) x
      unfold s damage
      rw [pad_dim lP y ll x,Sub.leak,inf_eq_right.mpr l]
      have a:=abs_le.mp (cost_bounds (fold V A) (joinDeal y (lo S) (hi P) x)).2.2
      have b:=abs_le.mp (cost_bounds (fold V A) (joinDeal y (hi S) (lo P) x)).2.2
      rw [abs_le]
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    rw [abs_le]
    constructor
    · refine Sums.pointwise _ _ false (Sums.neg _ (Sums.self _ _ ld)) (Sums.sub _ (Display.probability _ _ _ rfl) (Sums.self _ _ (dLeak ((lj.app lh).app lt) ((lj.app ll).app lt)))) True.intro ?_;exact fun x=>(abs_le.mp (g x)).1
    · refine Sums.pointwise _ _ false (Sums.sub _ (Display.probability _ _ _ rfl) (Sums.self _ _ (dLeak ((lj.app lh).app lt) ((lj.app ll).app lt)))) (Sums.self _ _ ld) True.intro ?_;exact fun x=>(abs_le.mp (g x)).2
  · intro X Y lX lY
    rw [← join_leak lP y lX lY]
    refine Sums.pointwise _ _ false (Sums.self _ _ (dLeak (k.app lX) (k.app lY))) (Sums.self _ _ (dLeak ((lj.app lX).app lt) ((lj.app lY).app lt))) True.intro ?_
    exact fun x=>leak_send ..
  · intro X Y lX lY bx by'
    rw [← join_leak lP y lX lY]
    refine le_trans ?_ (add_le_add le_rfl h)
    refine Sums.pointwise _ _ false (Sums.self _ _ (dLeak ((lj.app lX).app lt) ((lj.app lY).app lt))) (Sums.add _ (Sums.self _ _ (dLeak (k.app lX) (k.app lY))) (Sums.self _ _ ld)) True.intro ?_;intro x
    unfold damage
    rw [← pad_sup lP y ll]
    exact leak_send_lower f s
      (join_mono lP y lh (fun o=>(bx o).2) x)
      (join_mono lP y lh (fun o=>(by' o).2) x)
      (join_mono lP y lX (fun o=>(bx o).1) x)
      (join_mono lP y lY (fun o=>(by' o).1) x)
      (pad_le lP y ll x)
lemma codec [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))] [Testable t.Mat]
    (lS:Legal S) (ε)
    (s:Stable (deal (hi S) (lo P)) ε)
    (p:Stable (deal (lo S) (hi P)) ε) :
    Nonempty (Codec t S (4*(8*t.B*V.dim+10*t.M*ε))):=by
  obtain ⟨A,y,m,h⟩:=freeze (t:=t) S P lS lP s p
  exact encode lP y lS A m _ h
end OAI.NumberTheory.RankCircuits.XTR.Dither
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
variable {I J:NSA.Obj.{0}} [Testable I] [Testable J] [Nonempty I] [Nonempty J]
open Filter ShelfModel Transfer Transfer.Prog HMeasure
private def dProb (A:Type) [Finite A] [Nonempty A]:FProb A :=
  letI:=Fintype.ofFinite A
  FProb.uniform Finset.univ Finset.univ_nonempty
private lemma dUniform {j:Stage} {A:Sample→Type}
    (hi:Rep j I A) (fi:∀ i,Finite (A i)) (ne:∀ i,Nonempty (A i)) :
    Rep j (HDist.unif I) (fun i => @dProb (A i) (fi i) (ne i)):=by
  have f:=HFinset.rep_allS hi (inferInstance:HFinite I).out fi
  exact HDist.rep_uniform hi f ⟨Classical.ofNonempty,HFinset.mem_univ _⟩
    (fun i=>by
      letI:=fi i
      letI:=ne i
      letI:=Fintype.ofFinite (A i)
      exact Finset.univ_nonempty)
private lemma dAverage (I J:Type) [Finite I] [Finite J] [Nonempty I] [Nonempty J]
    (p:J→I) (q:I→J) (a:I→ℝ)
    (g:p ∘ q=id) (r:Nat.card J≤2*Nat.card I) :
    (dProb I).eval (fun i=>max (a i) 0)≤2*(dProb J).eval (fun j=>max (a (p j)) 0):=by
  have g:Function.LeftInverse p q:=fun i=>congrFun g i
  letI:=Fintype.ofFinite I
  letI:=Fintype.ofFinite J
  unfold dProb
  rw [FProb.eval_uniform,FProb.eval_uniform]
  simp only [Finset.card_univ]
  simp only [Nat.card_eq_fintype_card] at r
  let e:I ↪ J:=⟨q,g.injective⟩
  have u:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
    (f:=fun j=>max (a (p j)) 0) (fun _ _ _=>le_max_right ..)
  simp [e,show ∀ i,p (q i)=i from g] at u
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,
    mul_comm _ (∑ j,max (a (p j)) 0)]
  exact mul_le_mul u (by exact_mod_cast r) (by positivity) (by positivity)
private lemma dAverageLift (p:Arr J I) (q:Arr I J) (hp:icomp p q=iid I)
    (r:hcard J≤2*hcard I) (a:Arr I (fixed ℝ)) :
    hexpect (HDist.unif I) (fun i=>max (a i) 0) ≤
      2*hexpect (HDist.unif J) (fun j=>max (a (p j)) 0):=by
  obtain ⟨j,A,B,hi,hj⟩:=pair_rep_hy I J
  obtain ⟨r1,P,lp⟩:=(rep_arr hj hi).exists_rep p
  obtain ⟨r2,Q,lq⟩:=(rep_arr (hi.reidx r1) (hj.reidx r1)).exists_rep q
  have hi:=(hi.reidx r1).reidx r2
  have hj:=(hj.reidx r1).reidx r2
  obtain ⟨r3,X,lx⟩:=(rep_arr hi (rep_std _ ℝ)).exists_rep a
  have hi:=hi.reidx r3
  have hj:=hj.reidx r3
  obtain ⟨s,_,z⟩:=reindex_of_eventually
    ((((rep_finite hi).mp (inferInstance:HFinite I).out).and
      ((tr_nonempty I _ hi).mp inferInstance)).and
      (((rep_finite hj).mp (inferInstance:HFinite J).out).and
      ((tr_nonempty J _ hj).mp inferInstance)))
  have hi:=hi.reidx s
  have hj:=hj.reidx s
  have u:=dUniform hi (fun i=>(z i).1.1) (fun i=>(z i).1.2)
  have v:=dUniform hj (fun i=>(z i).2.1) (fun i=>(z i).2.2)
  have lp:=((lp.reidx r2).reidx r3).reidx s
  have lq:=(lq.reidx r3).reidx s
  have lx:=lx.reidx s
  have left:=rep_heval hi (HDist.rep_measure hi u) (fun i=>max (a i) 0)
    (fun i x=>max (X (s i) x) 0) (by
      intro k m x h
      exact pmax (rep_ieval (hi.reidx m) (rep_std _ ℝ) (lx.reidx m) h) (rep_std _ 0))
  have right:=rep_heval hj (HDist.rep_measure hj v) (fun i=>max (a (p i)) 0)
    (fun i x=>max (X (s i) (P (r2 (r3 (s i))) x)) 0) (by
      intro k m x h
      exact pmax (rep_ieval (hi.reidx m) (rep_std _ ℝ) (lx.reidx m)
        (rep_ieval (hj.reidx m) (hi.reidx m) (lp.reidx m) h)) (rep_std _ 0))
  apply (ple left (pm (rep_std _ (2:ℝ)) right)).mpr
  have n:=(ple (rep_hcard hj) (pm (rep_std _ (2:ℕ)) (rep_hcard hi))).mp r
  have g:=((rep_icomp hi hj hi lp lq).eq_iff (rep_iid hi)).mp hp
  filter_upwards [g,n] with i a b
  exact @dAverage _ _ (z i).1.1 (z i).2.1 (z i).1.2 (z i).2.2
    (P (r2 (r3 (s i)))) (Q (r3 (s i))) (X (s i)) a b
private lemma avg_lift (p:(Arr J I)) (q:Arr I J) (hp:icomp p q=iid I)
    (r:hcard J≤2*hcard I)
    {f:I→G.R} (lf:Legal f) (nn:∀ i,0≤f i) :
    ravg f≤2*ravg (fun j=>f (p j)):=by
  obtain ⟨a,h⟩:=lf.approxRes
  have k i:AlmostEq G.v (max (a i) 0) (f i).val:=by
    have l:0≤(f i).val:=nn i
    simpa only [max_eq_left l] using (h i).max (AlmostEq.refl 0)
  have l:(AlmostEq G.v (hexpect (HDist.unif I) (fun i=>max (a i) 0)) ((ravg f).val)) :=
    reval_approx _ (legal_fun fun P _ h =>
      Lift.plot_map₂ max ((legal_ieval_const a).map h) (legal_auto (0:fixed ℝ) P)) k
  have l':(AlmostEq G.v (hexpect (HDist.unif J) (fun j=>max (a (p j)) 0)) ((ravg fun j=>f (p j)).val)) :=
    reval_approx _ (legal_fun fun P _ h =>
      Lift.plot_map₂ max ((legal_ieval_const a).map ((legal_ieval_const p).map h))
        (legal_auto (0:fixed ℝ) P)) (fun j=>k _)
  have:hexpect (HDist.unif I) (fun i=>max (a i) 0) ≤
      2*hexpect (HDist.unif J) (fun j=>max (a (p j)) 0):=by
    exact dAverageLift p q hp r a
  apply Scale.R.le_iff.mpr
  have z:=l'.mul_right (Grow.twoBound _)
  rw [mul_comm _ 2,mul_comm _ 2] at z
  exact l.symm.le.trans ((AlmostLE.of_le this).trans z.le)
def Room (c:Clock G) (I J:NSA.Obj.{0}):Prop :=
  ∃ h s:(fixed ℕ),2^50≤h∧h≤c.q∧2^40*s≤h ∧
    hcard I=2^h∧hcard J≤2^s
private lemma dyad {m s:(fixed ℕ)} (p:0 < m) (b:m≤2^s) :
    ∃ t:(fixed ℕ),t ≤ s∧m≤2^t∧2^t≤2*m:=by
  (revert p b;refine (askSelDi (adSelDi (adSelDi start m) s) _).use ?_;rintro ⟨⟨_,m⟩,s⟩ p b);norm_num at *
  refine ⟨min s ((Nat.log 2 m)+1),min_le_left .., ?_, ?_⟩
  · cases min_choice s ((Nat.log 2 m)+1) <;>
      simp [*, (Nat.lt_pow_succ_log_self (by decide:1<2) m).le]
  · refine (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 p.ne')
private lemma surj {K:NSA.Obj.{0}} [k:HFinite K] (r:hcard J≤hcard K) :
    ∃ (p:Arr K J) (q:Arr J K),icomp p q=iid J:=by
  obtain ⟨j,A,B,hj,hk⟩:=pair_rep_hy J K
  refine (tr_ex (Arr K J) _ _ (fun i p=>∃ q:A i→B i,p ∘ q=id) (rep_arr hk hj) ?_).mpr ?_
  · intro p s P hp
    refine tr_ex _ _ _ _ (rep_arr (hj.reidx s) (hk.reidx s)) ?_
    intro q w Q hq
    have h:=(hj.reidx s).reidx w
    exact (rep_icomp h ((hk.reidx s).reidx w) h (hp.reidx w) hq).eq_iff (rep_iid h)
  · filter_upwards [(rep_finite hj).mp (inferInstance:HFinite J).out,
      (rep_finite hk).mp k.out,(tr_nonempty J _ hj).mp inferInstance,
      (ple (rep_hcard hj) (rep_hcard hk)).mp r] with i f g n r
    letI:=Fintype.ofFinite (A i)
    letI:=Fintype.ofFinite (B i)
    obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le
      (show Fintype.card (A i)≤Fintype.card (B i) by simpa using r)
    exact ⟨Function.invFun e,e,funext (Function.leftInverse_invFun e.injective)⟩
lemma Room.witness {c:Clock G} (r:Room c I J) (fail:¬ Port c V)
    (g:Net I J) :
    ∃ F:I→V.Flag,Legal F∧(∀ i,(F i).Within 0 1) ∧
      ¬ (AlmostLE c.d (variance F) (50*edge g F)):=by
  obtain ⟨h,s,a,b,z,w,m⟩:=r
  have jp:0<hcard J:=by
    have n:Nonempty J:=inferInstance
    have f:HFinite J:=inferInstance
    (revert n f;refine (askSelDi (adSelDi start J) _).use ?_;rintro ⟨_,J⟩ n f);exact Nat.card_pos
  obtain ⟨t,l,lo,hi⟩:=dyad jp m
  let K:=HFin (2^t)
  have ek:hcard K=2^t:=hcard_hFin _
  rw [← ek] at lo hi
  have:Testable K:=by
    rw [testable_iff_card]
    have v:=(hnatCast_le (α:=ℝ)).mpr hi
    rw [hnatCast_mul,hnatCast_ofNat] at v
    exact (Grow.of_nonneg_le (trop_hnatCast _) v).trans
      ((Grow.twoBound _).mulOne (testable_card J))
  have:Nonempty K:=by unfold K;(refine (askSelDi (adSelDi start t) _).use ?_;rintro ⟨_,t⟩);exact ⟨⟨0,by positivity⟩⟩
  obtain ⟨p,q,hp⟩:=surj lo
  have nf:¬ Expands c.d V (icomp g p) :=
    fun e=>fail ⟨I,K,inferInstance,inferInstance,inferInstance,inferInstance,h,t,a,b,
      le_trans (by gcongr) z,w,ek,_,e⟩
  unfold Expands at nf
  push Not at nf
  obtain ⟨F,lf,wf,d⟩:=nf
  refine ⟨F,lf,wf,?_⟩
  have:edge g F≤2*edge (icomp g p) F:=by
    unfold edge
    simp only [icomp_apply]
    have q':Legal (fun j=>fun i=>(F i).d (F (g j i))^2):=by
      refine legal_fun fun _ _ a=>plot_fun fun P r _ b => ?_
      refine (Scale.legal_pow 2).map ((((Flag.legal_d P).app (legal_auto V P)).app
        (lf.map b)).app (lf.map ?_))
      exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
        (Transfer.Prog.plot_push _ _ (legal_auto _ P) ((legal_ieval_const g).map (a.reindex r))) b)
    refine avg_lift p q hp hi (legal_fun fun _ _ a=>(Dither.dMeanLeg G I).map (q'.map a)) ?_
    intro j;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl)
      (Sums.self _ _ (q'.app (legal_auto j))) True.intro ?_;intro;exact sq_nonneg _
  exact fun e=>d (e.trans (AlmostLE.of_le (by linarith only [this])))
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
abbrev base:=SlackN 700000000
abbrev root:=SlackS 700000000
class Air (I:NSA.Obj.{0}):Prop where
  finite:HFinite I
  size:∃ n:(fixed ℕ),root.Mod n∧hcard I≤2^n
namespace Air
private lemma exp_bound (i n:(fixed ℕ)) (h:i≤2^n):(i:(fixed ℝ))≤hexp n:=by
  (revert h;refine (askSelDi (adSelDi (adSelDi start i) n) _).use ?_;rintro ⟨⟨_,i⟩,n⟩ h)
  change i≤2^n at h
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact le_trans (show (i:ℝ)≤2^n by
    have v:(i:ℝ)≤((2^n:ℕ):ℝ):=Nat.cast_le.mpr h
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using v)
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
lemma log (I:NSA.Obj.{0}) [Air I]:root.Mod (hlog (hcard I)):=by
  obtain ⟨n,m,h⟩:=Air.size (I:=I)
  have b (i:(fixed ℕ)) (e:(i:(fixed ℝ))≤hexp n):0≤hlog i∧hlog i≤n:=by
    (revert e;refine (askSelDi (adSelDi (adSelDi start i) n) _).use ?_;rintro ⟨⟨_,i⟩,n⟩ e)
    cases i with
    | zero=>simp
    | succ _=>exact ⟨Real.log_nonneg (by simp),(Real.log_le_iff_le_exp (by positivity)).mpr e⟩
  (exact Grow.boundedBy m ((b (hcard I) (exp_bound (hcard I) n h)).1) ((b (hcard I) (exp_bound (hcard I) n h)).2))
end Air
scoped instance (priority:=10) (I:NSA.Obj.{0}) [Air I]:Testable I:=by
  have:=Air.finite (I:=I)
  obtain ⟨n,m,h⟩:=Air.size (I:=I)
  have b:(n:fixed ℝ)≤Slack 1 :=
    ((Slack_gap (by decide:1<700000000)).lt_of_mod
      (m.expand (SlackS_cmp _).1) (Slack_positive _).le).le
  have d:hexp n≤Cloud 1:=by unfold Cloud;(revert b;refine (askSelDi (adSelDi (adSelDi start n) (Slack 1)) _).use ?_;rintro ⟨⟨_,n⟩,cap1⟩ b);exact Real.exp_le_exp.mpr b
  rw [testable_iff_card]
  exact (Grow.of_nonneg_le (trop_hnatCast _) ((Air.exp_bound _ _ h).trans d)).trans
    (Grow.of_not_flip (Cloud_below (by decide:0<1)))
variable {I J:NSA.Obj.{0}}
instance (priority:=low) [root.Small I]:Air I :=
  ⟨root.small_hFinite I,hcard I,root.small_mod I,by
    (refine (askSelDi (adSelDi start I) _).use ?_;rintro ⟨_,I⟩);exact (Nat.lt_two_pow_self).le⟩
instance [Air I] [Air J]:Air ((ProdObj I J)):=by
  obtain ⟨m,r,b⟩:=Air.size (I:=I)
  obtain ⟨n,s,d⟩:=Air.size (I:=J)
  refine ⟨inferInstance,m+n,by rw [hnatCast_add];exact Scale.Mod.add r s,?_⟩
  (revert b d;refine (askSelDi (adSelDi (adSelDi (adSelDi (adSelDi start I) m) J) n) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,m⟩,J⟩,n⟩ b d)
  rw [Nat.card_prod,pow_add];gcongr
instance [root.Small I] [Air J]:Air ((Arr I J)):=by
  obtain ⟨n,s,d⟩:=Air.size (I:=J)
  refine ⟨inferInstance,n*hcard I,by rw [hnatCast_mul];(exact Scale.Mod.mul s (Scale.small_mod root I)),?_⟩
  have i:HFinite I:=inferInstance
  have j:HFinite J:=inferInstance
  (revert d i j;refine (askSelDi (adSelDi (adSelDi (adSelDi start J) n) I) _).use ?_;rintro ⟨⟨⟨_,J⟩,n⟩,I⟩ d i j)
  rw [Nat.card_fun,pow_mul];gcongr
instance [root.Small I]:Air (HFinset I):=by
  have i:HFinite I:=inferInstance
  refine ⟨by (revert i;refine (askSelDi (adSelDi start I) _).use ?_;rintro ⟨_,I⟩ i);let:=Fintype.ofFinite I;infer_instance,hcard I,root.small_mod I,?_⟩
  (revert i;refine (askSelDi (adSelDi start I) _).use ?_;rintro ⟨_,I⟩ i)
  let:=Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
lemma pen (I:Type) [Finite I]:Nat.card (I ≃ I)≤2^(Nat.card I)^2:=by
  calc
    _≤Nat.card (I→I):=Nat.card_le_card_of_injective _ DFunLike.coe_injective
    _≤(2^Nat.card I)^Nat.card I:=by rw [Nat.card_fun];gcongr;exact Nat.lt_two_pow_self.le
    _=2^(Nat.card I)^2:=by rw [← pow_mul];ring_nf
instance [root.Small I]:Air (HPerm I):=by
  have i:HFinite I:=inferInstance
  refine ⟨by (revert i;refine (askSelDi (adSelDi start I) _).use ?_;rintro ⟨_,I⟩ i);infer_instance,(hcard I)^2,
    by rw [hnatCast_pow];exact Scale.Mod.pow (root.small_mod I) 2,?_⟩
  (revert i;refine (askSelDi (adSelDi start I) _).use ?_;rintro ⟨_,I⟩ i)
  exact pen I
class Breeze (G:Scale):Prop where
  le:root≤G
lemma lift_small (G:Scale) [b:Breeze G] (I:NSA.Obj.{0}) [root.Small I]:G.Small I :=
  ⟨inferInstance,(root.small_mod I).mono b.le⟩
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
def e (x y:V.Flag):=x.d y^2
lemma legal_e:Legal (@e G κ C):=by unfold e;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
@[simp] theorem e_self (x:V.Flag):e x x=0:=by simp [e]
lemma e_comm (x y:V.Flag):e x y=e y x:=by unfold e;rw [Flag.d_comm]
lemma e_nonneg (x y:V.Flag):0≤e x y:=sq_nonneg _
lemma e_via (x y z:V.Flag):e x z≤2*e x y+2*e y z:=by
  unfold e
  refine (pow_le_pow_left₀ (x.d_nonneg z) (x.d_triangle y z) 2).trans ?_
  linarith only [sq_nonneg (x.d y - y.d z)]
private lemma bracketSqD {X Y:V.Flag} {a:(fixed ℝ)} (m:G.Mod a)
    (l:X≤Y.shift a m) (r:Y≤X.shift a m) :
    X.d Y^2≤G.res a^2*V.dim:=by
  obtain ⟨F,x,y,_⟩:=X.frame Y
  rw [x.d_sq y, ← F.sum_mass]
  have ll:=legal_bin Scale.legal_sub x.legal_res y.legal_res
  have z:=legal_fun (f:=fun i=>(x.res i - y.res i)^2) fun _ _ h =>
    (Scale.legal_pow 2).map (ll.map h)
  rw [← Scale.sum_mul _ F.legal_mass]
  refine Scale.sum_mono (legal_bin Scale.legal_mul z F.legal_mass)
    (legal_bin Scale.legal_mul (legalK _) F.legal_mass) ?_
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e];simp
  apply mul_le_mul_of_nonneg_right _ e.le
  have p:=(x.le_iff (y.shift _ m)).mp l i e
  have q:=(y.le_iff (x.shift _ m)).mp r i e
  simp only [Frame.Code.val_shift] at p q
  rw [Frame.Code.res_eq,Frame.Code.res_eq]
  have u:=(Scale.res_le_iff (x.mod i) ((y.mod i).add m)).mpr (.of_le p)
  have v:=(Scale.res_le_iff (y.mod i) ((x.mod i).add m)).mpr (.of_le q)
  rw [Scale.res_add (y.mod i) m] at u
  rw [Scale.res_add (x.mod i) m] at v
  exact sq_le_sq.mpr ((abs_le.mpr (by constructor <;> linarith only [u,v])).trans (le_abs_self _))
private lemma unitSqD {X Y:V.Flag} (x:X.Within 0 1) (y:Y.Within 0 1) :
    X.d Y^2≤V.dim:=by
  have h {X Y:V.Flag} (x:X.Within 0 1) (y:Y.Within 0 1):X≤Y.shift 1 G.mod_one:=by
    intro t;rw [Flag.cut_shift]
    rcases lt_or_ge 1 t with l|l
    · rw [x.high l];exact bot_le
    · rw [y.low (sub_nonpos.mpr l)];exact le_top
  simpa using bracketSqD G.mod_one (h x y) (h y x)
variable (dim:V.dim=1) {x y z w:V.Flag}
include dim
lemma e_unit (hx:x.Within 0 1) (hy:y.Within 0 1):e x y≤1:=by
  rw [← dim]
  exact unitSqD hx hy
lemma perturb (hx:x.Within 0 1) (hy:y.Within 0 1) {ε:G.R}
    (h:x.d z+y.d w≤ε) :
    e x y≤e z w+2*ε:=by
  have a:x.d y≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    simpa [e] using e_unit dim hx hy
  unfold e
  have b:x.d y - z.d w≤ε:=by
    linarith only [x.d_triangle z y,z.d_triangle w y,w.d_comm y,h]
  linarith only [mul_le_mul_of_nonneg_left b (x.d_nonneg y),
    mul_le_mul_of_nonneg_right a ((add_nonneg (x.d_nonneg z) (y.d_nonneg w)).trans h),
    sq_nonneg (x.d y - z.d w)]
lemma step_one (hx:x.Within 0 1) (hw:w.Within 0 1) {ε:G.R}
    (h:x.d (y.mid z)≤ε) :
    e x w≤(e y w+e z w)/2 - e y z/4+2*ε :=
  (perturb dim hx hw (by simpa using h)).trans
    (add_le_add_left (y.d_mid_sq z w) _)
omit dim
variable {I:NSA.Obj.{0}} [Testable I] [Nonempty I]
private lemma d_ldSq {F H:I→V.Flag} (lf:Legal F) (lh:Legal H) :
    Legal (fun i=>(F i).d (H i)^2):=legal_fun fun P _ h =>
  (Scale.legal_pow 2).map ((((Flag.legal_d P).app (legal_auto V P)).app (lf.map h)).app (lh.map h))
private lemma d_ldSq2 {F H:I→V.Flag} (lf:Legal F) (lh:Legal H) :
    Legal (fun i j=>(F i).d (H j)^2):=legal_fun fun _ _ h=>plot_fun fun P r _ k =>
  (Scale.legal_pow 2).map ((((Flag.legal_d P).app (legal_auto V P)).app
    ((lf.map h).reindex r)).app (lh.map k))
private lemma d_lavg {J:NSA.Obj.{0}} {f:J→I→G.R} (l:Legal f) :
    Legal (fun j=>ravg (f j)) :=
  legal_fun fun P _ h=>(((((legal_ravg P).app (legal_auto I P)).app
    (plot_proof (fun _=>(inferInstance:Testable I)))).app (plot_proof _)).app (plot_proof _)).app (l.map h)
private lemma d_legalPerm (g:HPerm I):Legal (fun i=>g i) :=
  legal_fun fun P _ h=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) h)
def cost (X:I→V.Flag) (g:HPerm I):=ravg fun i=>e (X i) (X (g i))
lemma legal_cost:Legal (@cost G κ C):=by unfold cost;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>plot_fun fun J_4 r_3 x_4 a=>plot_fun fun J_5 r_4 x_5 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_proof fun i=>x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (plot_proof fun i=>instHFiniteOfTestable)) (plot_proof fun i=>x_3 (ieval r_3 (ieval r_4 i)))) (plot_fun fun J_6 r_5 x_6 a=>Plot.app (Plot.app (Plot.app (legal_e J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J_6) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›))))
private lemma dRight (g:HPerm I) {T:Sort _} {s:Space} [Law T s] {f:I→T}
    (l:Legal f):Legal (fun i=>f (g i)) :=
  legal_fun fun _ _ h=>l.map ((d_legalPerm g).map h)
private lemma dFlip {X Y:I→V.Flag} (lx:Legal X) (ly:Legal Y) :
    Legal (fun i j=>e (X j) (Y i)):=by
  refine legal_fun fun _ _ a=>plot_fun fun P r _ b => ?_
  exact ((legal_e.map (legal_auto V P)).app (lx.map b)).app ((ly.map a).reindex r)
private lemma costLeg {K:NSA.Obj.{0}} {X:I→V.Flag} (lx:Legal X)
    {g:K→HPerm I} (lg:Legal g):Legal (fun i=>cost X (g i)) :=
  legal_fun fun P _ k=>((((((legal_cost.map (legal_auto V P)).app (legal_auto I P)).app
    (plot_proof (fun _=>(inferInstance:Testable I)))).app (plot_proof _)).app (lx P)).app (lg.map k))
lemma variance_via {X Y:I→V.Flag} (lx:Legal X) (ly:Legal Y) :
    variance X≤4*variance Y+6*ravg (fun i=>e (Y i) (X i)):=by
  let f i:=e (Y i) (X i)
  have lf:Legal f:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (ly J) ‹Plot x›)) (Plot.app (lx J) ‹Plot x›)
  change _≤4*variance Y+6*ravg f
  rw [show 6*ravg f=2*ravg f+4*ravg f by ring]
  conv_rhs =>
    rhs;rhs;rw [← ravg_const (I:=I) (4*ravg f)]
  unfold variance
  refine Sums.pointwise _ _ false (Sums.self _ _ (d_lavg (d_ldSq2 lx lx))) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (d_lavg (d_ldSq2 ly ly)))) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ lf)) (Sums.self _ _ (legalK _)))) True.intro ?_;intro i
  refine Sums.pointwise _ _ false (Sums.self _ _ (d_ldSq (legalK (X i)) lx)) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (d_ldSq (legalK (Y i)) ly))) (Sums.add _ (Display.probability _ _ _ rfl) (Sums.mul_left _ _ (Sums.self _ _ lf)))) True.intro ?_;intro j
  change e (X i) (X j)≤4*e (Y i) (Y j)+_
  unfold f
  rw [e_comm (Y i) (X i)]
  (linarith only [e_via (X i) (Y i) (X j),e_via (Y i) (Y j) (X j)])
include dim
lemma variance_step {X Y:I→V.Flag} (lx:Legal X) (ly:Legal Y)
    (wx:∀ i,(X i).Within 0 1) (wy:∀ i,(Y i).Within 0 1)
    {ε:G.R} {g:HPerm I} (h:∀ i,(Y i).d ((X i).mid (X (g i)))≤ε) :
    variance Y≤variance X - cost X g/2+4*ε:=by
  let c:=cost X g/4 - 2*ε
  have one (w:V.Flag) (m:w.Within 0 1) :
      ravg (fun i=>e w (Y i))≤ravg (fun i=>e (X i) w) - c:=by
    rw [show ravg (fun i=>e (X i) w)=(ravg (fun i=>e (X i) w) +
        ravg (fun i=>e (X (g i)) w))/2 from by
      rw [ravg_equiv g (fun i=>e (X i) w) (d_ldSq lx (legalK w))];ring]
    unfold c cost
    refine Sums.pointwise _ _ false (Sums.self _ _ (d_ldSq (legalK w) ly)) (Sums.sub _ (Sums.div _ _ (Sums.add _ (Sums.self _ _ (d_ldSq lx (legalK w))) (Sums.self _ _ (d_ldSq (dRight g lx) (legalK w))))) (Sums.sub _ (Sums.div _ _ (Sums.self _ _ (d_ldSq lx (dRight g lx)))) (Display.probability _ _ _ rfl))) True.intro ?_;intro i
    rw [e_comm w, ← sub_add]
    exact step_one dim (wy i) m (h i)
  have A:variance Y≤ravg (fun i=>ravg (fun j=>e (X j) (Y i))) - c:=by
    unfold variance;refine Sums.pointwise _ _ false (Sums.self _ _ (d_lavg (d_ldSq2 ly ly))) (Sums.sub _ (Sums.self _ _ (d_lavg (dFlip lx ly))) (Display.probability _ _ _ rfl)) True.intro ?_;intro i;exact one _ (wy i)
  rw [ravg_swap _ (dFlip lx ly)] at A
  have B:ravg (fun j=>ravg (fun i=>e (X j) (Y i)))≤variance X - c:=by
    unfold variance
    rw [ravg_swap (fun i j=>(X i).d (X j)^2) (d_ldSq2 lx lx)]
    refine Sums.pointwise _ _ false (Sums.self _ _ (d_lavg (d_ldSq2 lx ly))) (Sums.sub _ (Sums.self _ _ (d_lavg (dFlip lx lx))) (Display.probability _ _ _ rfl)) True.intro ?_;intro j;exact one _ (wx j)
  unfold c at *
  linarith only [A,B]
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
variable {I:NSA.Obj.{0}} [Nonempty I] [Testable I] {X:I→V.Flag} (lx:Legal X)
@[simp] theorem cost_one:cost X 1=0:=by simp [cost]
include lx
lemma cost_nonneg (g:HPerm I):0≤cost X g:=by
  unfold cost;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (d_ldSq lx (dRight g lx))) True.intro ?_;intro;exact e_nonneg ..
lemma cost_inv (g:HPerm I):cost X g⁻¹=cost X g:=by
  unfold cost;conv_lhs=>rw [← ravg_equiv g (fun i=>e (X i) (X (g⁻¹ i))) (d_ldSq lx (dRight g⁻¹ lx))]
  refine Sums.pointwise _ _ false (Sums.self _ _ (dRight g (d_ldSq lx (dRight g⁻¹ lx)))) (Sums.self _ _ (d_ldSq lx (dRight g lx))) True.intro ?_;intro;simp;rw [e_comm]
lemma cost_comp (g h:HPerm I) :
    cost X (g*h)≤2*cost X g+2*cost X h:=by
  rw [add_comm]
  unfold cost;conv_rhs=>rhs;rw [← ravg_equiv h (fun i=>e (X i) (X (g i))) (d_ldSq lx (dRight g lx))]
  refine Sums.pointwise _ _ false (Sums.self _ _ (d_ldSq lx (dRight (g*h) lx))) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (d_ldSq lx (dRight h lx)))) (Sums.mul_left _ _ (Sums.self _ _ (dRight h (d_ldSq lx (dRight g lx)))))) True.intro ?_;intro;rw [HPerm.mul_apply]
  exact e_via ..
lemma cost_enflo (g h:HPerm I)
    (inv:∀ i,h (h i)=i)
    (comm:∀ i,h (g i)=g (h i)) :
    cost X (g*h)≤cost X g+cost X h:=by
  have m:cost X (g*h)+cost X (g*h) ≤
      cost X g+cost X h+cost X g+cost X h:=by
    unfold cost
    conv_lhs=>rhs;rw [← ravg_equiv h (fun i=>e (X i) (X ((g*h) i))) (d_ldSq lx (dRight (g*h) lx))]
    conv_rhs=>lhs;lhs;rhs;rw [← ravg_equiv g (fun i=>e (X i) (X (h i))) (d_ldSq lx (dRight h lx))]
    conv_rhs=>lhs;rhs;rw [← ravg_equiv h (fun i=>e (X i) (X (g i))) (d_ldSq lx (dRight g lx))]
    refine Sums.pointwise _ _ false (Sums.add _ (Sums.self _ _ (d_ldSq lx (dRight (g*h) lx))) (Sums.self _ _ (dRight h (d_ldSq lx (dRight (g*h) lx))))) (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (d_ldSq lx (dRight g lx))) (Sums.self _ _ (dRight g (d_ldSq lx (dRight h lx))))) (Sums.self _ _ (dRight h (d_ldSq lx (dRight g lx))))) (Sums.self _ _ (d_ldSq lx (dRight h lx)))) True.intro ?_;intro i
    simp only [HPerm.mul_apply,inv,comm]
    rw [e_comm (X (h i)) (X (g (h i))),e_comm (X i) (X (h i)),e_comm (X (h i)) (X (g i))]
    have z:=(X i).quadGap_nonneg (X (g i)) (X (g (h i))) (X (h i))
    unfold Flag.quadGap at z
    unfold e
    linarith only [z]
  linarith only [m]
open OAI.NumberTheory.RankCircuits.NSA.IPred hiding cost
lemma cost_sections {J:NSA.Obj.{0}} [G.Small J] (g:IPred J→HPerm I) (h:J→HPerm I)
    (z:g emptyP=1) (inv:∀ j i,h j (h j i)=i)
    (c:∀ s j,j∉s → ∀ i,
      g (plus j s) i=g s (h j i)∧g (plus j s) i=h j (g s i))
    (lg:Legal g:=by assumption) (lh:Legal h:=by assumption) :
    cost X (g fullP)≤Scale.sum (fun j=>cost X (h j)):=by
  have b:=ipred_le_sum (fun s=>cost X (g s)) (fun j=>cost X (h j)) ?_
    (costLeg lx lg) (costLeg lx lh)
  · simpa [z] using b
  · intro s j m
    rw [show g (plus j s)=g s*h j from HEquiv.ext fun i=>by simp [(c s j m i).1]]
    exact cost_enflo lx _ _ (inv j) fun i=>by rw [← (c s j m i).2,(c s j m i).1]
lemma cost_shift {J:NSA.Obj.{0}} [Testable J] [Nonempty J]
    (g:J→HPerm I) (p:HPerm J) (h:HPerm I) (c:∀ j,g (p j)=h*g j)
    (lg:Legal g:=by assumption) :
    cost X h≤4*ravg (fun j=>cost X (g j)):=by
  rw [show 4=(2:G.R)+2 by norm_num,add_mul]
  have lp:=costLeg lx lg
  conv_rhs=>lhs;rw [← ravg_equiv p _ lp]
  refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (dRight p lp))) (Sums.mul_left _ _ (Sums.self _ _ lp))) True.intro ?_;intro j
  have a:=cost_comp lx (g (p j)) (g j)⁻¹
  rw [cost_inv lx,show g (p j)*(g j)⁻¹=h by rw [c,mul_inv_cancel_right]] at a
  exact a
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower Filter Function
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
lemma Sync.rightInverse {A B:W.Bundle} {v f f' g g'}
    (a:A.Sync B f v f') (b:B.Sync A g v g')
    (k:Function.RightInverse g f):Function.RightInverse g' f':=by
  have e:f.comp g=B.obj.id:=Stage.Obj.Hom.ext k
  have h:f'.comp g'=(B.loc v).id:=(a.comp b).unique (e.symm ▸ (B.spec_id v).sync)
  exact fun x=>DFunLike.congr_fun h x
lemma spanning {A B C:W.Bundle}
    (ha:A.Semistable) (hb:B.Semistable) (hc:C.Semistable)
    {v f f' g g'}
    (i:A.Integral C f) (j:B.Integral C g)
    (h:A.Sync C f v f') (k:B.Sync C g v g')
    (bij:Bijective (fun a:(OAI.NumberTheory.RFS.Stage.Obj.prod A.obj B.obj)=>f a.1+g a.2)) (c:C.loc v) :
    ∃ a b,f' a+g' b=c:=by
  let r:(OAI.NumberTheory.RFS.Stage.Obj.Iso ((A.prod B).obj) C.obj) :=
    ⟨f.comp (A.obj.fst B.obj)+g.comp (A.obj.snd B.obj),bij⟩
  let s:=f'.comp ((A.loc v).fst (B.loc v))+g'.comp ((A.loc v).snd (B.loc v))
  have rs:(A.prod B).Sync C r.hom v s :=
    (h.comp (A.spec_fst B v).sync).add (k.comp (A.spec_snd B v).sync)
  have m:(A.prod B).Integral C r.hom :=
    (i.comp (A.integral_fst B)).add (j.comp (A.integral_snd B))
  have n:C.Integral (A.prod B) r.symm.hom :=
    m.inverse r.symm_apply_apply r.apply_symm_apply (by rw [hc.mass,(ha.prod hb).mass])
  obtain ⟨x,hx⟩:=(rs.rightInverse (n.specialize v).sync r.apply_symm_apply).surjective c
  exact ⟨_,_,hx⟩
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
variable {V I:Type} {wt:V→ℝ} {s:ScoreScale I} {W:I→WC wt}
variable {C:Stage} {H:V→Stage} {M:∀ v,(H v).Motion}
namespace PortalFrame
variable {P:PortalFrame s W C M}
variable [∀ i,(W i).Sound] {A:BundleFam W}
section
variable {x:C.Obj} (c:P.cold.Link A.obj x)
variable {v:V} {y:Tower (M v)} (l:(P.swing v).TLink (A.loc v) y)
private lemma rank (X:A.obj.Cuts) :
    (l.sub (fun i=>(A i).red v (X i))).rank=len (c.cut X):=by
  have h:=l.reads_sub_rank (fun i=>(A i).red v (X i))
  rw [P.unit,one_mul] at h
  refine h.unique ((c.reads_len X).congr fun i => ?_)
  rw [(W i).unit,one_mul,(A i).rank_red]
variable [(H v).Strict]
private lemma mono {X Y:A.obj.Cuts} (h:c.cut X≤c.cut Y) :
    l.sub (fun i=>(A i).red v (X i))≤l.sub (fun i=>(A i).red v (Y i)):=by
  let Z:=fun i=>X i⊓Y i
  refine le_trans ?_ (l.sub_mono (.of_forall fun i=>(A i).red_mono v (show Z i≤_ from inf_le_right)))
  apply le_of_eq
  symm
  apply Tower.Sub.eq_of_rank
  · exact l.sub_mono (.of_forall fun i=>(A i).red_mono v inf_le_left)
  · rw [rank c l,rank c l,c.cut_inf X Y,inf_eq_left.mpr h]
private lemma exists_red :
    ∃ red:x.Cut→y.Sub,Monotone red ∧
      ∀ X,l.sub (fun i=>(A i).red v (X i))=red (c.cut X):=by
  choose lift eq using c.cut_surj
  refine ⟨fun u=>l.sub (fun i=>(A i).red v (lift u i)), ?_, ?_⟩
  · exact fun u v h=>mono c l (by rwa [eq,eq])
  · exact fun X=>le_antisymm (mono c l (by rw [eq])) (mono c l (by rw [eq]))
end
variable [∀ v,(H v).Strict]
lemma contour (ha:ScoreScale.FitsBundle s A)
    {x:C.Obj} {y:∀ v,Tower (M v)} {L:∀ v,(y v).Lat}
    (c:P.cold.Link A.obj x) (h:∀ v,(P.swing v).TLink (A.loc v) (y v))
    (base:∀ v,(h v).Join (fun i=>(A i).base v) (L v)) :
    ∃ red mono,P.Ready A ⟨⟨x,y,red,mono⟩,L⟩ c h:=by
  choose red mono track using fun v=>exists_red c (h v)
  exact ⟨red,mono,ha,base,track⟩
lemma has (P:PortalFrame s W C M) (ha:ScoreScale.FitsBundle s A) :
    ∃ F c h,P.Ready A F c h:=by
  have fits (v):ScoreScale.FitsTower s (A.loc v) :=
    ha.vol.congr fun i=>by rw [(W i).unit,one_mul,(A i).rank_loc]
  choose y h bd using fun v =>
    (P.swing v).hasTower (fits v) (fun i=>(A i).base v)
  obtain ⟨_,_,hx⟩:=contour ha (P.cold.root ha.vol) h (fun v=>(bd v).join)
  exact ⟨_,_,_,hx⟩
namespace Ready
variable {F c h} (e:P.Ready A F c h)
omit [∀ v,(H v).Strict]
include e
lemma rank_red (v X):(F.red v X).rank=len X:=by
  obtain ⟨U,rfl⟩:=c.cut_surj X
  rw [← e.track]
  exact rank c (h v) U
lemma red_bot (v):F.red v ⊥ = ⊥ := by
  rw [← c.cut_bot, ← e.track]
  simp [WC.Bundle.red_bot]
lemma red_top (v):F.red v ⊤ = ⊤ := by
  rw [← c.cut_top, ← e.track]
  simp [WC.Bundle.red_top]
end Ready
end PortalFrame
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally
open scoped ComplexConjugate
def center (u:ℝ):ℂ:=⟨1/2,u⟩
lemma center_neg (u):center (-u)=conj (center u):=rfl
lemma tone_neg (u t:ℝ):tone (-u) t=conj (tone u t):=by
  rw [tone,tone,← Complex.exp_conj]
  simp
lemma flash_conj (A:Band) (z:ℂ):flash A (conj z)=conj (flash A z):=by
  simp [flash,ph,← Complex.exp_conj]
lemma flash_center_ne (A:Band) (u):flash A (center u)≠0 :=
  flash_ne _ (by change (0:ℝ)<1/2;positivity)
def sound (A:Band) (u i:ℝ) :=
  flash (exactBand A i) (center u)*tone (-u) i
lemma sound_zero (A:Band) (u):sound A u 0=flash A (center u):=by
  simp [sound,exactBand,tone]
def chord (A:Band) (t:Finset ℝ) (f:ℝ→ℝ) (u:ℝ) :=
  ∑ i∈insert 0 t,f i*sound A u i
variable (K:Type) [Field K] [NumberField K]
def power (A:Band) (t:Finset ℝ) (f:ℝ→ℝ) :=
  ∑ i∈insert 0 t, ∑ j∈insert 0 t,f i*f j*ping K A i j
def energy (g:ℝ→ℂ) :=
  ∑' w:Spectrum K,w.mass * ‖g w.z.im‖^2
variable {K} [IsGalois ℚ K]
lemma sound_sum (rh:RH K) (A:Band) (i j:ℝ) :
    HasSum (fun w:Spectrum K =>
      w.mass*sound A w.z.im i*conj (sound A w.z.im j)) (ping K A i j:ℂ):=by
  refine (kernel_sum K (exactBand A i) (exactBand A j) i j).congr_fun (fun w => ?_)
  have eq:center w.z.im=w.z:=Complex.ext (rh w).symm rfl
  have dual:1-w.z=conj w.z:=by
    apply Complex.ext
    · rw [Complex.sub_re,Complex.one_re,Complex.conj_re];linarith [rh w]
    · simp
  have coinEq:coin w.z=w.mass:=by
    rw [coin,Spectrum.mass,dual,Complex.mul_conj,Complex.norm_conj,
      ← sq,← Complex.normSq_eq_norm_sq,one_div,Complex.ofReal_inv]
  have car:carrier w.z (j-i)=tone (-w.z.im) i*tone w.z.im j:=by
    have half:w.z-1/2=w.z.im*Complex.I:=by
      apply Complex.ext <;> simp [rh w]
    rw [carrier,half,tone,tone,← Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
    congr 1;ring
  rw [sound,sound,eq,toll,dual,flash_conj,coinEq,car,map_mul, ← tone_neg,neg_neg]
  ac_rfl
lemma ping_diag (rh:RH K) (A:Band) (i):0≤ping K A i i:=by
  apply HasSum.nonneg (L := .unconditional _) (g:=fun w:Spectrum K=>w.mass * ‖sound A w.z.im i‖^2)
    (fun w=>mul_nonneg w.mass_pos.le (sq_nonneg _))
  apply Complex.hasSum_ofReal.mp
  exact (sound_sum rh A i i).congr_fun (fun w=>by
    rw [mul_assoc,Complex.mul_conj,Complex.ofReal_mul,Complex.normSq_eq_norm_sq])
lemma power_eq (rh:RH K) (A:Band) (t:Finset ℝ) (f:ℝ→ℝ) :
    power K A t f=energy K (chord A t f):=by
  symm
  apply HasSum.tsum_eq
  apply Complex.hasSum_ofReal.mp
  rw [power,Complex.ofReal_sum]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  refine (hasSum_sum (fun i _=>hasSum_sum
    (fun j _=>(sound_sum rh A i j).mul_left ((f i:ℂ)*f j)))).congr_fun (fun w => ?_)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,chord,
    map_sum,Finset.sum_mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul,Complex.conj_ofReal]
  ac_rfl
local instance rinstfd68b0e4:rankInstanceType (@ratGal) := @ratGal
omit [IsGalois ℚ K] in
lemma ping_symm (A:Band) (i j:ℝ):ping K A i j=ping K A j i :=
  kernel_symm ..
omit [IsGalois ℚ K] in
lemma ideal_symm (A:Band) (a:ℝ→ℝ) (i j:ℝ) :
    ideal K A a i j=ideal K A a j i:=by
  rw [ideal,mul_comm (a i),ping_symm (K:=K),ping_symm (K:=ℚ)]
  rfl
lemma power_bound (rat:RH ℚ) (rh:RH K) (A:Band) (t:Finset ℝ)
    (f a:ℝ→ℝ) (h:∀ i∈insert 0 t,Hue K (a i)) (one:a 0=1)
    {m:ℕ} (low:f 0=m) :
    2*(down K A m+payPairs t f (ideal K A a)) ≤
      power ℚ A t f+power K A t (a*f) - power ℚ A t (a*f):=by
  let r (i j):=f i*f j*ideal K A a i j
  have total :
      power ℚ A t f+power K A t (a*f) - power ℚ A t (a*f) =
      ∑ i∈insert 0 t, ∑ j∈insert 0 t,r i j:=by
    unfold power
    refine Sums.pointwise _ _ false (Sums.sub _ (Sums.add _ (Sums.self _ _ True.intro) (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro) True.intro ?_;intro i
    refine Sums.pointwise _ _ false (Sums.sub _ (Sums.add _ (Sums.self _ _ True.intro) (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro) True.intro ?_;intro j
    dsimp [r,ideal,blend]
    ring
  rw [total, ← pairs_expand,add_comm (down ..),mul_add]
  apply add_le_add
  · unfold payPairs r
    refine Sums.pointwise _ _ false (Sums.mul_left _ _ (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro) True.intro ?_;intro p
    rw [ideal_symm A a p.2 p.1];linarith
  · have nn (i) (hi:i∈insert 0 t):0≤r i i:=by
      (dsimp only [r,ideal,blend];have u:=(h i hi).abs;have v:a i*a i≤1:=(by nlinarith [abs_le.mp u]);exact mul_nonneg (mul_self_nonneg _) (add_nonneg (mul_nonneg (mul_self_nonneg _) (ping_diag rh A i)) (mul_nonneg (sub_nonneg.mpr v) (ping_diag rat A i))))
    apply le_trans _ (Finset.single_le_sum nn (Finset.mem_insert_self 0 t))
    simp only [r,low,ideal,one,blend,ping,exactBand,ite_true,down]
    linarith
open scoped Topology
variable (K)
lemma energy_limit {I:Type} {l:Filter I} {g:I→ℝ→ℂ} {z:ℝ→ℂ} {M:ℝ}
    (bound:∀ᶠ i in l, ∀ u, ‖g i u‖ ≤ M)
    (lim:∀ w:Spectrum K,Tendsto (fun i=>g i w.z.im) l (𝓝 (z w.z.im))) :
    Tendsto (fun i=>energy K (g i)) l (𝓝 (energy K z)):=by
  apply tendsto_tsum_of_dominated_convergence ((summable_mass K).mul_right (M^2))
  · intro w
    exact ((lim w).norm.pow 2).const_mul _
  · filter_upwards [bound] with i h w
    rw [Real.norm_of_nonneg (mul_nonneg w.mass_pos.le (sq_nonneg _))]
    gcongr
    · exact w.mass_pos.le
    · exact h _
omit [IsGalois ℚ K] in
lemma energy_zero:energy K (fun _=>0)=0:=by simp [energy]
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Anchor
variable {W:WC wt} (R:Anchor W) [R.Law] {A B C D E:W.Bundle}
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
include R
lemma defect_le_snd {v g} (q:A.Spec B f v g) (X Y d) :
    q.defect X Y d≤(A.prod B).defect B.face (A.obj.snd B.obj)
      ((R.snd A B).sends v) (f.graphOn X) Y d:=by
  rw [Bundle.Spec.defect,Contour.defect,f.snd_map_graphOn]
  apply sub_le_sub_left
  apply len_mono
  apply sup_le_sup_right
  apply Obj.Hom.map_le.mpr
  intro t ht
  obtain ⟨x,hx,rfl⟩:=Tower.Sub.mem_cut.mp ht
  obtain ⟨hx,e⟩:=(R.red_graphOn q.sync X x.val.1 x.val.2).mp hx
  exact Obj.Hom.mem_map.mpr
    ⟨(A.base v).cls _ ⟨x.val.1,x.property.1⟩,Tower.Sub.mem_cut.mpr ⟨_,hx,rfl⟩,by
      rw [Bundle.Spec.bar,Contour.barMap,Tower.Hom.win_cls,Tower.Hom.win_cls]
      apply congrArg
      exact Subtype.ext e⟩
lemma rebate {k} (h:A.Fee B f k) (X Y) (s:Finset V) (z:V→ℝ)
    (hz:∀ v∈s, ∃ g d, ∃ q:A.Spec B f v g,z v≤q.defect X Y d) :
    A.deg X+B.deg Y + ↑(∑ v∈s,wt v*z v) ≤
      A.deg (X⊓f.comap Y)+B.deg (f.map X⊔Y) + ↑k:=by
  have hd v (hv:v∈s):∃ d,z v≤(A.prod B).defect B.face (A.obj.snd B.obj)
      ((R.snd A B).sends v) (f.graphOn X) Y d:=by
    obtain ⟨g,d,q,hq⟩:=hz v hv
    exact ⟨d,hq.trans (R.defect_le_snd q X Y d)⟩
  choose! d hd using hd
  have e:f.graphOn X⊓(A.obj.snd B.obj).comap Y =
      f.graphOn (X⊓f.comap Y):=by
    apply Obj.Cut.ext;rintro ⟨x,y⟩
    change (x∈X∧f x=y)∧y∈Y↔(x∈X∧f x∈Y)∧f x=y
    constructor
    · rintro ⟨⟨hx,rfl⟩,hy⟩;exact ⟨⟨hx,hy⟩,rfl⟩
    · rintro ⟨⟨hx,hy⟩,rfl⟩;exact ⟨⟨hx,rfl⟩,hy⟩
  have hr:=(R.snd A B).rebate (f.graphOn X) Y s d
  rw [e,f.snd_map_graphOn] at hr
  refine le_trans ?_ (add_le_add (hr.trans (add_le_add (R.graphOn_le _) le_rfl)) le_rfl)
  rw [add_right_comm _ _ (↑k:WithBot ℝ),add_right_comm _ _ (↑k:WithBot ℝ)]
  exact add_le_add (add_le_add (attach h (R.id A) X) le_rfl)
    (WithBot.coe_le_coe.mpr (Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hd v hv) (W.pos v).le))
end Anchor
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Anchor
variable {W:WC wt} (R:Anchor W) [R.Law] {A B C D E:W.Bundle}
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
include R
variable {R}
private lemma dense (h:R.Wire A B f g) (X)
    (hi:X⊓f.ker = ⊥) (hm:f.map X = ⊤)
    (hd:B.deg ⊤ ≤ A.deg X) (v d) (y) (hy:y∈B.base v) :
    ∃ x∈A.base v,x∈A.red v X∧g v x - y∈(B.base v).down d:=by
  have r:=h.rebate X ⊥ {v} (fun _=>d)
  rw [Finset.sum_singleton,R.deg_bot,add_zero,Obj.Hom.comap_bot,hi,
    R.deg_bot,zero_add,hm,sup_bot_eq] at r
  let D:=A.defect B.face f (h.sends v) X ⊥ d
  have e:wt v*D≤0:=by
    apply WithBot.coe_le_coe.mp
    apply (WithBot.add_le_add_iff_left (R.good_top B)).mp
    rw [WithBot.coe_zero,add_zero]
    exact (add_le_add hd le_rfl).trans r
  replace e:D≤0:=nonpos_of_mul_nonpos_right e (W.pos v)
  have t:B.trace v d ⊤ = ⊤ := by simp [Contour.trace,R.red_top]
  have b:B.trace v d ⊥ = ⊥ := by simp [Contour.trace,R.red_bot]
  dsimp only [D,Contour.defect] at e
  rw [hm,sup_bot_eq,t,b,sup_bot_eq,sub_nonpos] at e
  have m:=eq_of_len_eq le_top (le_antisymm (len_mono le_top) e)
  obtain ⟨z,hz,ez⟩:=Obj.Hom.mem_map.mp
    (m.ge (Cut.mem_top (x:=(B.base v).cls _ ⟨y,hy⟩)))
  obtain ⟨x,hx,rfl⟩:=Tower.Sub.mem_cut.mp hz
  rw [Contour.barMap,Tower.Hom.win_cls,Lat.cls_eq_cls] at ez
  exact ⟨x,x.property,hx,ez⟩
variable (R)
lemma specialize (h:A.Integral B f) (v) :
    A.Spec B f v (A.hot B f v):=by
  let G:=(A.prod B).red v f.graph
  let L:=G.subLat ((A.prod B).base v)
  let p:=((A.loc v).fst (B.loc v)).comp G.incl
  have hp:p.Sends L (A.base v):=fun _ hx=>hx.1
  have hr:G.sub.rank=(A.loc v).rank:=by
    change ((A.prod B).red v f.graph).rank=_
    rw [R.rank_red,Obj.Hom.len_graph,R.rank_loc]
  have hm:(A.obj.fst B.obj).map f.graph = ⊤ := by
    rw [← f.graphOn_top,Obj.Hom.fst_map_graphOn]
  have hi:f.graph⊓(A.obj.fst B.obj).ker = ⊥ := by
    have r:=(A.obj.fst B.obj).rank f.graph
    rw [hm,len_top,Obj.Hom.len_graph,add_eq_left] at r
    exact (eq_of_len_eq bot_le (by rw [r,Cut.len_bot])).symm
  rw [Bundle.Integral,Bundle.Fee,WithBot.coe_zero,add_zero] at h
  have onto:p.Onto L (A.base v):=hp.onto (by
    intro y hy
    obtain ⟨x,hx,hxG,e⟩:=dense (R.fst A B) _ hi hm h v 1 y hy
    refine ⟨⟨x,hxG⟩,hx,?_⟩
    rw [← neg_sub]
    exact Lat.neg_mem _ e)
  obtain ⟨j,hj,_⟩:=onto.iso hr
  let i:=j.inv
  have he x:p (i x)=x:=by rw [← hj];exact j.right x
  have hs:i.Sends (A.base v) L:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=onto.lift y hy
    rw [← hj,show i (j.hom x)=x from j.left x]
    exact hx
  let g:=((A.loc v).snd (B.loc v)).comp (G.incl.comp i)
  have hg:A.Spec B f v g:=by
    refine ⟨R.sync_of_all ?_,fun _ hx=>(hs hx).2⟩
    intro x
    rw [show (x,g x)=(i x).val from Prod.ext (he x).symm rfl]
    exact (i x).property
  rwa [hg.hot]
end Anchor
end WC
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS.WC.Coat.Matches
open Filter
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
lemma modify_of_ge (A:W.Bundle) (L:A.Bases)
    (h:∀ᶠ v in cofinite,L v=A.base v)
    (d:W.Coat (A.modify L h).face)
    (i:d.bundle.Integral A A.obj.id)
    (s:∀ v,d.bundle.Sync A A.obj.id v (A.loc v).id)
    (m:(A.modify L h).mass≤d.bundle.mass) :
    (A.modify L h).coat.Matches d:=by
  have j:=i.modify_right L h (fun v=>by rw [(s v).hot];exact fun _ hu=>hu)
  exact symm ⟨j,j.inverse (fun _=>rfl) (fun _=>rfl) m,s⟩
end OAI.NumberTheory.RFS.WC.Coat.Matches
end
end
end
section
section
section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound] {A B:W.Bundle} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)}
lemma Integral.rebate_shortfall (hf:A.Integral B f)
    {X Y} (hx:A.Good X) (hy:B.Good Y)
    (s:Finset V) (d:ℝ) {P:∀ v,(B.bar v d).Cut}
    (hp:∀ v,(hf.barArrow v d).map (A.trace v d X)⊔B.trace v d Y≤P v) :
    A.price X+B.price Y +
      ∑ v∈s,wt v*gap (B.trace v d (f.map X⊔Y)) (P v) ≤
      A.price (X⊓f.comap Y)+B.price (f.map X⊔Y):=by
  obtain ⟨hc,hp'⟩:=hf.rational.grade hx hy
  have h:=hf.rebate X Y s (fun v=>gap (B.trace v d (f.map X⊔Y)) (P v))
    (fun v _=>⟨_,d,hf.specialize v,by
      refine (gap_anti_right _ (hp v)).trans_eq ?_
      exact gap_of_ge ((hf.specialize v).pass_le X Y d)⟩)
  rwa [hx.price,hy.price,hc.price,hp'.price,WithBot.coe_zero,add_zero,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,WithBot.coe_le_coe] at h
lemma Integral.trace_pre_le (hf:A.Integral B f) (v d Y) :
    A.trace v d (f.comap Y)≤(hf.barArrow v d).comap (B.trace v d Y):=by
  rw [← Hom.gc]
  exact (hf.specialize v).bar_map_le d ((f.gc ..).mpr le_rfl)
end OAI.NumberTheory.RFS.WC.Bundle
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cross
open Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage Stage.Obj
variable {V:Type} {wt:V→ℝ} {W:WC wt} {n:ℕ}
structure Sweep (S:W.Face) (D:W.Bundle) (B:Fin (n+1)→W.Bundle)
    extends Scan S.obj D.obj (fun j=>(B j).obj) where
  coat:Fin (n+1)→W.Coat S
  neutral (j):(B j).Semistable
  neutral_target:D.Semistable
  integral_ev (j):(B j).Integral (coat j).bundle (ev j)
  integral_insert (i:Fin n):(B i.succ).Integral (B i.castSucc) (insert i)
  integral_digit (i:Fin n):(B i.castSucc).Integral D (digit i)
namespace Sweep
variable {S:W.Face} {D:W.Bundle} {B:Fin (n+1)→W.Bundle}
    (A:Sweep S D B)
abbrev slot (j):=(A.coat j).bundle
def balance (m:Fin (n+1)→S.obj.Cut):ℝ :=
  ∑ i:Fin n,((A.slot i.castSucc).price (m i.castSucc) - (A.slot i.castSucc).price (m i.succ))
structure Schedule (M:S.obj.Cut) (m:Fin (n+1)→S.obj.Cut):Prop where
  anti:Antitone m
  zero:m 0 = ⊤
  last:m (.last _)=M
  stable (j):A.Stable (m j)
  good (j k):(A.slot j).Good (m k)
  hit (i:Fin n) :
    (A.ev i.castSucc).map ((A.ev i.castSucc).comap (m i.castSucc))⊔m i.succ=m i.castSucc
namespace Schedule
variable {A} {M:S.obj.Cut} {m:Fin (n+1)→S.obj.Cut} (h:A.Schedule M m)
include h
lemma sum_len_output : ∑ i,len (A.output m i)=A.ideal M:=by
  simp [A.sum_output h.anti h.stable h.zero,h.last,Scan.defect,h.hit]
variable [W.Sound]
lemma good_pre (j k):(B j).Good ((A.ev j).comap (m k)) :=
  (A.integral_ev j).rational.comap (h.good j k)
lemma good_output (i:Fin n):D.Good (A.output m i) :=
  (A.integral_digit i).rational.map (h.good_pre i.castSucc i.succ)
end Schedule
variable [W.Sound]
def bar (v) {d} (hd:0≤d) :
    Scan (S.bar v d) (D.bar v d) (fun j=>(B j).bar v d) where
  ev j:=(A.integral_ev j).barArrow v d
  digit i:=(A.integral_digit i).barArrow v d
  insert i:=(A.integral_insert i).barArrow v d
  inj i:=by
    rw [← Hom.ker_eq_bot,
      (A.integral_insert i).barArrow_ker (A.neutral _) (A.neutral _) v hd,
      Hom.ker_eq_bot.mpr (A.inj i),(B i.succ).trace_bot]
  ker i:=by
    rw [(A.integral_digit i).barArrow_ker (A.neutral _) A.neutral_target v hd,
      (A.integral_insert i).barArrow_range (A.neutral _) (A.neutral _) v hd,A.ker]
  start:=by
    let j:=Fin.last n
    have h:=(B j).len_trace v hd ⊤
    rw [(B j).trace_top,Obj.len_top,Obj.len_top,A.start,zero_mul] at h
    exact h
def charge (M:S.obj.Cut) (m:Fin (n+1)→S.obj.Cut) (v:V) {d:ℝ} (hd:0≤d):ℝ :=
  (A.bar v hd).penalty (S.trace v d M) (fun i=>D.trace v d (A.output m i))
lemma charge_nonneg (M m v) {d} (hd:0≤d):0≤A.charge M m v hd :=
  Scan.penalty_nonneg ..
namespace Schedule
variable {A} {M:S.obj.Cut} {m:Fin (n+1)→S.obj.Cut}
lemma sum_len_trace (h:A.Schedule M m) (v) {d} (hd:0≤d) :
    ∑ i,len (D.trace v d (A.output m i))=(A.bar v hd).ideal (S.trace v d M):=by
  simp_rw [D.len_trace v hd, ← Finset.sum_mul,h.sum_len_output]
  rw [Scan.ideal,Scan.ideal]
  have aux (E:W.Bundle):(E.bar v d).vol=E.obj.vol*d:=by
    simpa using E.len_trace v hd ⊤
  rw [aux (B 0),show (S.bar v d).vol=S.obj.vol*d from aux (A.slot 0),
    show len (S.trace v d M)=len M*d from (A.slot 0).len_trace v hd M]
  ring
end Schedule
end Sweep
end OAI.NumberTheory.RFS.Cross
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
variable {p:Stage}
open Apex
namespace Stage
variable (p:Stage)
def grits := ⌈(1:ℝ)/p.e.s^100⌉₊
set_option maxRecDepth 4096 in
lemma grits_rule :
    1/p.e.s^100≤(p.grits:ℝ)∧(p.grits:ℝ)≤2/p.e.s^100:=by
  refine ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (one_div_pos.mpr (pow_pos p.s_rule.1 _)).le).le.trans ?_⟩
  rw [show (2:ℝ)=1+1 by norm_num,add_div]
  exact add_le_add le_rfl ((le_div_iff₀ (pow_pos p.s_rule.1 _)).mpr (by rw [one_mul];exact p.sPow _))
set_option maxRecDepth 4096 in
lemma grits_pos:(0:ℝ)<p.grits :=
  (one_div_pos.mpr (pow_pos p.s_rule.1 _)).trans_le p.grits_rule.1
set_option maxRecDepth 4096 in
instance:NeZero p.grits:=⟨(Nat.cast_pos.mp p.grits_pos).ne'⟩
set_option maxRecDepth 4096 in
lemma gritsZ:(p.grits:ℝ)≤p.e.zmin:=by
  apply p.grits_rule.2.trans
  apply le_trans _ (p.sz (by decide:101≤100000))
  rw [div_le_div_iff₀ (pow_pos p.s_rule.1 _) (pow_pos p.s_rule.1 _),one_mul]
  exact p.sPay (by norm_num) (by decide)
end Stage
namespace Rise
variable (r:Rise p)
set_option maxRecDepth 4096 in
lemma t1:r.t≤1 :=
  r.t_rule.2.trans ((div_le_one p.d_posR).mpr (by linarith only [p.d1000]))
set_option maxRecDepth 4096 in
lemma u1:r.u≤1 :=
  r.u_rule.2.trans ((div_le_one p.d_posR).mpr (by linarith only [p.d1000]))
set_option maxRecDepth 4096 in
lemma Kz:(p.K:ℝ)≤p.e.zmin:=by
  rw [p.cast_K]
  exact (pow_le_pow_right₀ p.A1 (by decide:500≤10000)).trans (p.gap_A.trans p.Lz)
set_option maxRecDepth 4096 in
lemma sideZ:1/p.e.zmin^2≤r.side:=by
  have h:1/8≤r.side*p.K:=by
    have w:1/4≤r.h/(1+r.t):=(le_div_iff₀ r.plus_t).mpr (by linarith only [r.h_rule.1,r.t1])
    rw [r.side_K]
    exact (by norm_num:(1:ℝ)/8≤1/2*(1/4)).trans (mul_le_mul p.band_rule.1 w (by norm_num) (band_pos (p:=p)).le)
  have b:=h.trans (mul_le_mul_of_nonneg_left (Kz (p:=p)) r.side_pos.le)
  rw [div_le_iff₀ (pow_pos p.zPos _),pow_two,←mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right b p.zPos.le,p.zBig]
set_option maxRecDepth 4096 in
lemma spanZ:1/p.e.zmin^(1+2:ℕ)≤r.span:=by
  have t:1/p.e.zmin^1≤r.t:=by
    rw [pow_one]
    apply le_trans _ r.t_rule.1
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) p.d_posR)
      (by linarith only [p.A_d,p.AK,Kz (p:=p),p.d_posR])
  exact p.invMul t r.sideZ
set_option maxRecDepth 4096 in
lemma span1:r.span≤1:=by
  have h:(1:ℝ)≤p.K:=p.A1.trans p.AK
  exact (le_mul_of_one_le_right r.span_pos.le h).trans r.span_K
end Rise
abbrev DustID (p:Stage):=Pad p.e.d p.grits
namespace Step
variable (f:Step p) (j:Layer p)
def hop:=f.r.t*f.s.level j
def bite:=f.r.u*f.s.total j
def spark:=f.s.total j*f.r.span
def grain:=f.spark j/p.grits
set_option maxRecDepth 4096 in
lemma hop_eq:f.hop j=f.r.t*f.s.level j:=rfl
set_option maxRecDepth 4096 in
lemma bite_eq:f.bite j=f.r.u*f.s.total j:=rfl
set_option maxRecDepth 4096 in
lemma spark_eq:f.spark j=f.s.total j*f.r.span:=rfl
set_option maxRecDepth 4096 in
lemma grain_eq:f.grain j=f.spark j/p.grits:=rfl
set_option maxRecDepth 4096 in
lemma sparkPos:0<f.spark j:=mul_pos (f.s.totalPos j) f.r.span_pos
set_option maxRecDepth 4096 in
lemma grainPos:0<f.grain j:=div_pos (f.sparkPos j) p.grits_pos
set_option maxRecDepth 4096 in
lemma sparkLo:1/p.e.zmin^(100+(1+2):ℕ)≤f.spark j:=p.invMul (f.s.totalLo j) f.r.spanZ
set_option maxRecDepth 4096 in
lemma grainLo:1/p.e.M≤f.grain j :=
  (p.invM (by decide:(100+(1+2))+1≤100000)).trans
    (p.invDiv (f.sparkLo j) (p.zPow1 p.gritsZ) p.grits_pos)
set_option maxRecDepth 4096 in
lemma grainHi:f.grain j≤p.e.dust:=by
  have a:(1:ℝ)≤p.grits:=by exact_mod_cast NeZero.pos p.grits
  apply (div_le_self (f.sparkPos j).le a).trans
  exact (mul_le_of_le_one_right (f.s.totalPos j).le f.r.span1).trans ((f.s.totalHi j).trans (p.zDust (by decide)))
set_option maxRecDepth 4096 in
lemma level_hop:f.t.level j=f.s.level j+f.hop j:=by
  have e:f.t.P=(1+f.r.t)*f.s.P:=f.r.P_mul.symm
  rw [hop,Shape.level,e,Shape.level]
  ring
set_option maxRecDepth 4096 in
lemma total_h:f.t.total j=f.r.h*f.s.total j:=by
  have e:f.t.B=f.r.h*f.s.B:=f.r.B_mul.symm
  rw [Shape.total,e,Shape.total]
  ring
set_option maxRecDepth 4096 in
lemma total_bite:f.s.total j=f.t.total j+f.bite j:=by
  rw [f.total_h,Rise.h,bite]
  ring
set_option maxRecDepth 4096 in
lemma hop_bit:f.hop j=j.Q*(p.q f.id.bit*p.x 1):=by
  change (p.q f.id.bit*p.x 1/f.s.P)*(j.Q*f.s.P)=_
  rw [mul_left_comm,div_mul_cancel₀ _ f.s.P_pos.ne']
set_option maxRecDepth 4096 in
lemma bite_bit:f.bite j=j.W*((p.q f.id.bit)⁻¹*p.y 1):=by
  change ((p.q f.id.bit)⁻¹*p.y 1/f.s.B)*(j.W*f.s.B)=_
  rw [mul_left_comm,div_mul_cancel₀ _ f.s.B_pos.ne']
def ysignal (v:f.r.YID) (d:DustID p) (i):=f.r.cy v i+knot f.r.span (d i)
def sparkCenter (v:f.r.YID) (i):=f.hop j - f.s.total j*f.r.cy v i
def aim (v:f.r.YID) (d:DustID p) (i):=f.hop j - f.s.total j*f.ysignal v d i
def light (v:f.r.YID) (d:DustID p):Brick p.e.d :=
  ⟨f.i.tag,f.i.stripe,⟨f.aim j v d,fun _=>f.grain j⟩⟩
set_option maxRecDepth 4096 in
lemma aim_eq (v d i):f.aim j v d i=f.sparkCenter j v i - knot (f.spark j) (d i):=by
  rw [aim,ysignal,sparkCenter,spark,knot_mul,mul_add,sub_add_eq_sub_sub]
set_option maxRecDepth 4096 in
lemma ysignal_bound (v d i) : |f.ysignal v d i| ≤ 1:=by
  have h:(1-p.cut)*f.r.u/2≤1:=by
    linarith only [f.r.u1,mul_pos p.cut_pos f.r.u_pos]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl (knot_bound f.r.span_pos (d i))).trans
    ((f.r.cy_bound v i).trans h))
set_option maxRecDepth 4096 in
lemma spark_bound (v i) :
    |f.sparkCenter j v i - f.hop j| + f.spark j/2≤(1-p.cut)*f.bite j/2:=by
  have nn:=(f.s.totalPos j).le
  rw [sparkCenter,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg nn]
  (simp only [spark,bite] at *; linarith [mul_le_mul_of_nonneg_left (f.r.cy_bound v i) nn])
set_option maxRecDepth 4096 in
lemma aim_bound (v d i) :
    |f.aim j v d i - f.hop j| + f.grain j/2≤(1-p.cut)*f.bite j/2:=by
  rw [aim_eq]
  have e:=abs_knot_add (f.sparkPos j) (d i)
  unfold grain
  rw [sub_right_comm]
  linarith only [abs_sub (f.sparkCenter j v i - f.hop j) (knot (f.spark j) (d i)),e,f.spark_bound j v i]
set_option maxRecDepth 4096 in
lemma spark_cover (v) {x:Point p.e.d} (hx:∀ i, |x i - f.sparkCenter j v i| ≤ f.spark j/2) :
    ∃ d,(f.light j v d).box.Mem x:=by
  choose d hd using fun i=>knot_cover (f.sparkPos j) (NeZero.pos p.grits)
    ((abs_sub_comm _ _).trans_le (hx i))
  refine ⟨d,fun i => ?_⟩
  change |x i - f.aim j v d i| ≤ f.grain j/2
  rw [aim_eq,abs_sub_comm,sub_right_comm]
  exact hd i
set_option maxRecDepth 4096 in
lemma light_good (v d):GoodBrick p.e (f.light j v d) where
  step:=by change |f.i.stripe f.i.tag| = 1;simp
  shift_bdd i:=by
    change |f.i.stripe i| ≤ _
    unfold Hue.stripe
    split <;> norm_num <;> linarith only [p.d1000]
  far i:=by
    change |f.aim j v d i| ≤ _
    unfold aim
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (f.s.totalPos j),hop,abs_of_pos (mul_pos f.r.t_pos (f.s.levelPos j))]
    have a:=(mul_le_of_le_one_left (f.s.levelPos j).le f.r.t1).trans (f.s.levelHi j)
    have b:=(mul_le_of_le_one_right (f.s.totalPos j).le (f.ysignal_bound v d i)).trans (f.s.totalHi j)
    have c:1/p.e.zmin^59≤1:=(div_le_one (pow_pos p.zPos _)).mpr (one_le_pow₀ p.z1)
    linarith only [a,b,c,one_le_pow₀ p.z1 (n:=42),p.zPay (by norm_num:(2:ℝ)≤2^40) (by decide:42<43),p.zM (by decide:43≤100000)]
  lo _:=by change _≤f.grain j;exact f.grainLo j
  hi _:=by change f.grain j≤_;exact f.grainHi j
end Step
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
variable {p:Stage}
open scoped Classical
abbrev Pitch (f:Step p):=(Fin f.r.R×Fin f.r.C)×f.r.YID×DustID p
abbrev Flash (p:Stage):=Batch p×Σ f:Step p,Pitch f
abbrev Cable (p:Stage):=Slot p×Slot p×Tag
abbrev Label (p:Stage):=Cable p ⊕ Flash p
def flashBrick (y:Flash p) :=
  y.2.1.light y.1.1.1 y.2.2.2.1 y.2.2.2.2
namespace Cable
def plug (x z:Cell p.e.d) (a:Tag):Brick p.e.d where
  active:=a
  shift:=z.tag - x.tag
  box:=⟨z.box.c - x.box.c,fun i=>(z.z/x.z - 1)*x.box.w i⟩
def plugOf (y:Cable p) :=
  plug y.1.booth y.2.1.booth y.2.2
def dummy (p:Stage):Brick p.e.d :=
  ⟨1,(fun i=>if i=1 then 1 else 0),⟨0,fun _=>p.e.dust⟩⟩
def box (y:Cable p) :=
  if GoodBrick p.e (plugOf y) then plugOf y else dummy p
set_option maxRecDepth 4096 in
lemma good (y:Cable p):GoodBrick p.e (box y):=by
  unfold box
  split
  · assumption
  · refine ⟨by simp [dummy],fun i => ?_,fun i => ?_,fun i => ?_,fun i=>le_rfl⟩
    · simp only [dummy]
      split <;> norm_num <;> linarith only [p.d1000]
    · change |(0:ℝ)| ≤ _;rw [abs_zero];exact (pow_pos p.zPos 1).le.trans (p.zM (by decide))
    · change _≤p.e.dust;exact (p.invM (by decide:1≤100000)).trans (p.zDust (by decide))
set_option maxRecDepth 4096 in
lemma zero (y:Cable p):(box y).shift 0=0:=by
  unfold box
  split
  · simp [plugOf,plug,Slot.booth_zero]
  · simp [dummy]
end Cable
def labelBrick:Label p→Brick p.e.d:=Sum.elim Cable.box flashBrick
abbrev Stage.stock (p:Stage):Stock p.e.d where
  C:=Set.range (@Slot.booth p)
  cell:=Subtype.val
  Y:=Label p
  brick:=labelBrick
  slot:=Slot p
  color x:=⟨x.booth,x,rfl⟩
@[simp] theorem stock_place (x:Slot p):p.stock.place x=x.booth:=rfl
set_option maxRecDepth 4096 in
lemma color_of {x z:Slot p} (e:z.booth=x.booth):p.stock.color z=p.stock.color x :=
  Subtype.ext e
set_option maxRecDepth 4096 in
lemma cable_eq (x z:Slot p) (a) (h:GoodBrick p.e (Cable.plug x.booth z.booth a)) :
    p.stock.brick (.inl (x,z,a):Label p)=Cable.plug x.booth z.booth a :=
  ite_eq_left h
@[simp] theorem flash_eq (y:Flash p) :
    p.stock.brick (.inr y:Label p)=flashBrick y:=rfl
namespace Stage
set_option maxRecDepth 4096 in
lemma Tsmall (r:Rise p):(r.T:ℝ)≤1/p.e.s^10000:=by
  have ht:(0:ℝ)<r.T:=Nat.cast_pos.mpr (NeZero.pos _)
  have h:(r.T:ℝ)≤2*p.K:=by linarith only [(le_div_iff₀ ht).mp r.rate_rule.1,ht]
  have k:(p.K:ℝ)≤1/p.e.s:=by
    rw [p.cast_K,le_div_iff₀ p.s_rule.1,mul_comm]
    exact (le_div_iff₀ (pow_pos p.A_pos' 500)).mp (by
      simpa only [pow_one] using p.sA (by decide:500≤10000) (by decide:0<1))
  apply (h.trans (mul_le_mul_of_nonneg_left k zero_le_two)).trans
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ p.s_rule.1 (pow_pos p.s_rule.1 _),one_mul]
  simpa only [pow_one] using p.sPay (by norm_num:(2:ℝ)≤2^40) (by decide:1<10000)
set_option maxRecDepth 4096 in
lemma gritsSmall (p:Stage):(p.grits:ℝ)≤1/p.e.s^10000:=by
  apply p.grits_rule.2.trans
  rw [div_le_div_iff₀ (pow_pos p.s_rule.1 _) (pow_pos p.s_rule.1 _),one_mul]
  exact p.sPay (by norm_num) (by decide)
set_option maxRecDepth 4096 in
lemma stepZ (p:Stage):(Fintype.card (Step p):ℝ)≤p.e.zmin :=
  p.card_step.trans ((pow_le_pow_right₀ p.A1 (by decide:3≤10000)).trans (p.gap_A.trans p.Lz))
set_option maxRecDepth 4096 in
lemma card_pitch (f:Step p) :
    (Fintype.card (Pitch f):ℝ)≤p.e.zmin^10:=by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have y:(Fintype.card f.r.YID:ℝ)≤p.e.zmin:=card_pad_le (Tsmall f.r)
  have d:(Fintype.card (DustID p):ℝ)≤p.e.zmin:=card_pad_le p.gritsSmall
  have a:(f.r.R:ℝ)≤p.e.zmin^2:=by
    have h:(f.r.R:ℝ)≤2*f.r.I:=by exact_mod_cast f.r.R_fit
    exact h.trans ((mul_le_mul_of_nonneg_left f.r.I_bound zero_le_two).trans
      (by simpa only [pow_one] using p.zPay (by norm_num:(2:ℝ)≤2^40) (by decide:1<2)))
  have b:(f.r.C:ℝ)≤p.e.zmin:=(Nat.cast_le.mpr f.r.C_fit).trans f.r.I_bound
  have v:=p.zMul a (p.zPow1 b) (Nat.cast_nonneg _) (by decide:2+1≤3)
  have w:=p.zMul (p.zPow1 y) (p.zPow1 d) (Nat.cast_nonneg _) (by decide:1+1≤2)
  exact p.zMul v w (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by decide)
set_option maxRecDepth 4096 in
lemma card_flash (p:Stage) :
    (Fintype.card (Flash p):ℝ)≤p.e.zmin^500:=by
  rw [Fintype.card_prod,Nat.cast_mul]
  have a:=(card_sigma_le _ (@card_pitch p)).trans (p.zMul (p.zPow1 p.stepZ) le_rfl
    (pow_pos p.zPos _).le (by decide:1+10≤11))
  exact p.zMul p.card_batch a (Nat.cast_nonneg _) (by decide)
set_option maxRecDepth 4096 in
lemma fits (p:Stage):Fits p.e p.stock where
  cells
    | ⟨_,x,rfl⟩=>x.booth_good
  bricks
    | .inl y=>Cable.good y
    | .inr y=>Step.light_good ..
  tag_h
    | ⟨_,x,rfl⟩=>x.booth_zero
  shift_h
    | .inl y=>Cable.zero y
    | .inr y=>y.2.1.i.stripe_zero
  inhabited:=inferInstanceAs (Nonempty (Slot p))
  count_cell:=by
    have h:Nat.card p.stock.C≤Nat.card (Slot p) :=
      Nat.card_le_card_of_surjective p.stock.color (by rintro ⟨_,x,rfl⟩;exact ⟨x,rfl⟩)
    apply (Nat.cast_le (α:=ℝ)).mpr h |>.trans
    rw [Nat.card_eq_fintype_card]
    exact p.card_slot.trans (p.zM (by decide))
  count_brick:=by
    change (Nat.card (Label p):ℝ)≤_
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have a:=p.zMul p.card_slot (p.zPow1 (by linarith only [p.zBig]:(6:ℝ)≤p.e.zmin))
      (by norm_num) (by decide:500+1≤501)
    have b:=p.zMul p.card_slot a (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (by decide:500+501≤1001)
    have c:=p.card_flash.trans (pow_le_pow_right₀ p.z1 (by decide:500≤1001))
    linarith only [b,c,p.zPay (by norm_num:(2:ℝ)≤2^40) (by decide:1001<1002),p.zM (by decide:1002≤100000)]
  count_slot:=by
    change (Nat.card (Slot p):ℝ)≤_
    rw [Nat.card_eq_fintype_card]
    exact p.card_slot.trans (p.zM (by decide))
end Stage
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
open scoped Classical
variable {p:Stage}
abbrev Scope (p:Stage):=Slot p→Prop
abbrev ChipScalar (p:Stage):=p.stock.Scalar
abbrev Gates (p:Stage):=p.stock.Table
def diag (P:Scope p):ChipScalar p :=
  fun z x=>if P x∧z=x then 1 else 0
structure Switch (p:Stage) extends PartialEquiv (Slot p) (Slot p) where
  booth:∀ {x},x∈source→(toFun x).booth=x.booth
namespace Switch
variable (S:Switch p)
abbrev src:Scope p:=fun x=>x∈S.source
abbrev dst:Scope p:=fun x=>x∈S.target
def rev:Switch p where
  toPartialEquiv:=S.toPartialEquiv.symm
  booth {x} h:=by
    have e:=(S.booth (S.map_target' h)).symm
    rw [S.right_inv' h] at e
    exact e
@[simp] theorem rev_rev:S.rev.rev=S:=rfl
def op:ChipScalar p :=
  fun z x=>if S.src x∧z=S.toFun x then 1 else 0
variable {x z:Slot p}
set_option maxRecDepth 4096 in
lemma hit (h:S.src x):S.op (S.toFun x) x=1:=ite_eq_left ⟨h,rfl⟩
set_option maxRecDepth 4096 in
lemma op_ne:S.op z x≠0↔S.src x∧z=S.toFun x:=by simp [op]
set_option maxRecDepth 4096 in
lemma op_ne':S.op z x≠0↔S.dst z∧x=S.invFun z:=by
  rw [op_ne]
  constructor
  · rintro ⟨hx,rfl⟩;exact ⟨S.map_source' hx,(S.left_inv' hx).symm⟩
  · rintro ⟨hz,rfl⟩;exact ⟨S.map_target' hz,(S.right_inv' hz).symm⟩
set_option maxRecDepth 4096 in
lemma hit' (h:S.dst z):S.op z (S.invFun z)=1 :=
  ite_eq_left ⟨S.map_target' h,(S.right_inv' h).symm⟩
set_option maxRecDepth 4096 in
lemma scalar:Scalar p.stock S.op where
  trit z x:=by unfold op;split <;> simp
  row h h':=(S.op_ne'.mp h).2.trans (S.op_ne'.mp h').2.symm
  col h h':=(S.op_ne.mp h).2.trans (S.op_ne.mp h').2.symm
  color h:=by
    obtain ⟨hx,rfl⟩:=S.op_ne.mp h
    exact color_of (S.booth hx)
set_option maxRecDepth 4096 in
lemma pre (g:Gates p) (z x y) :
    p.stock.pre g S.op z x y=if S.src x then g z (S.toFun x) y else 0:=by
  split
  · rename_i h
    rw [S.scalar.pre_apply ((S.hit h).trans_ne one_ne_zero),S.hit h,mul_one]
  · by_contra e
    obtain ⟨_,_,a⟩:=Stock.edge_pre e
    exact absurd (S.op_ne.mp a).1 (by assumption)
set_option maxRecDepth 4096 in
lemma post (g:Gates p) (z x y) :
    p.stock.post S.op g z x y=if S.dst z then g (S.invFun z) x y else 0:=by
  split
  · rename_i h
    rw [S.scalar.post_apply ((S.hit' h).trans_ne one_ne_zero),S.hit' h,one_mul]
  · by_contra e
    obtain ⟨_,a,_⟩:=Stock.edge_post e
    exact absurd (S.op_ne'.mp a).1 (by assumption)
set_option maxRecDepth 4096 in
lemma mul_left (u:ChipScalar p) (z x) :
    p.stock.mul S.op u z x=if S.dst z then u (S.invFun z) x else 0:=by
  split
  · rename_i h
    rw [S.scalar.mul_left ((S.hit' h).trans_ne one_ne_zero),S.hit' h,one_mul]
  · by_contra e
    obtain ⟨_,a,_⟩:=Stock.edge_mul e
    exact absurd (S.op_ne'.mp a).1 (by assumption)
set_option maxRecDepth 4096 in
lemma mul_right (u:ChipScalar p) (z x) :
    p.stock.mul u S.op z x=if S.src x then u z (S.toFun x) else 0:=by
  split
  · rename_i h
    rw [S.scalar.mul_right ((S.hit h).trans_ne one_ne_zero),S.hit h,mul_one]
  · by_contra e
    obtain ⟨_,_,a⟩:=Stock.edge_mul e
    exact absurd (S.op_ne.mp a).1 (by assumption)
set_option maxRecDepth 4096 in
lemma undo:p.stock.mul S.rev.op S.op=diag S.src:=by
  funext z x
  rw [mul_right]
  by_cases h:S.src x
  · rw [ite_eq_left h]
    change (if S.toFun x∈S.target∧z=S.invFun (S.toFun x) then (1:ℤ) else 0)=_
    simp [S.map_source' h,S.left_inv' h,diag,h]
  simp [diag,h]
set_option maxRecDepth 4096 in
lemma redo:p.stock.mul S.op S.rev.op=diag S.dst:=S.rev.undo
def mask (P:Scope p):Switch p where
  toPartialEquiv:=PartialEquiv.ofSet {x | P x}
  booth _:=rfl
end Switch
namespace diag
variable (P:Scope p)
set_option maxRecDepth 4096 in
lemma scalar:Scalar p.stock (diag P):=(Switch.mask P).scalar
set_option maxRecDepth 4096 in
lemma left (u:ChipScalar p) (z x) :
    p.stock.mul (diag P) u z x=if P z then u z x else 0:=(Switch.mask P).mul_left ..
set_option maxRecDepth 4096 in
lemma right (u:ChipScalar p) (z x) :
    p.stock.mul u (diag P) z x=if P x then u z x else 0:=(Switch.mask P).mul_right ..
set_option maxRecDepth 4096 in
lemma pre (g:Gates p) (z x y) :
    p.stock.pre g (diag P) z x y=if P x then g z x y else 0:=(Switch.mask P).pre ..
set_option maxRecDepth 4096 in
lemma post (g:Gates p) (z x y) :
    p.stock.post (diag P) g z x y=if P z then g z x y else 0:=(Switch.mask P).post ..
set_option maxRecDepth 4096 in
lemma identity (h:∀ x,P x):diag P=p.stock.identity:=by
  funext z x
  simp [diag,Stock.identity,h]
set_option maxRecDepth 4096 in
lemma zero (h:∀ x, ¬ P x):diag P=0:=by
  funext z x
  simp [diag,h]
variable {P Q R:Scope p}
set_option maxRecDepth 4096 in
lemma mul (eq:∀ x,R x↔P x∧Q x) :
    p.stock.mul (diag P) (diag Q)=diag R:=by
  funext z x
  rw [right]
  by_cases h:Q x <;> simp [diag,eq,h]
set_option maxRecDepth 4096 in
lemma add (eq:∀ x,R x↔P x∨Q x) (disj:∀ x,P x → ¬ Q x) :
    diag R=diag P+diag Q:=by
  funext z x
  by_cases h:P x
  · simp [diag,eq,h,disj x h]
  · simp [diag,eq,h]
end diag
def onGate (Q:Scope p) (g:Gates p) (P:Scope p) :=
  p.stock.post (diag Q) (p.stock.pre g (diag P))
set_option maxRecDepth 4096 in
lemma onGate_eval (Q:Scope p) (g:Gates p) (P:Scope p) (z x y) :
    onGate Q g P z x y=if P x∧Q z then g z x y else 0:=by
  rw [onGate,diag.post,diag.pre]
  split_ifs <;> grind
set_option maxRecDepth 4096 in
lemma gate_fix {Q:Scope p} {g:Gates p} {P:Scope p}
    (h:∀ z x y,g z x y≠0→P x∧Q z):onGate Q g P=g:=by
  funext z x y
  rw [onGate_eval]
  by_cases e:g z x y=0
  · simp [e]
  · rw [ite_eq_left (h _ _ _ e)]
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
variable {p:Stage}
structure Bobbin (p:Stage) where
  xs:Set (Slot p)
  cell:Cell p.e.d
  same (x):x∈xs→x.booth=cell
  good:GoodCell p.e cell
  zero:cell.tag 0=0
  bound:cell.z≤p.e.zmin^50
  width (i):Close (p.e.s^480) (cell.box.w i) (p.dust*p.mesh/p.e.zmin*cell.z)
  many:xs.Nonempty→1≤p.e.s^21000*Nat.card xs
namespace Bobbin
variable (X Z:Bobbin p)
def jump:=Z.cell.z/X.cell.z - 1
structure Sends (a:Tag):Prop where
  lo:1/4≤X.jump Z
  hi:X.jump Z≤10
  active : |Z.cell.tag a - X.cell.tag a| = 1
  rows:Close (p.e.s^10) (Nat.card X.xs*(1+X.jump Z)^8) (Nat.card Z.xs)
set_option maxRecDepth 4096 in
lemma z_rule:p.e.zmin≤X.cell.z∧X.cell.z≤p.e.zmin^50 :=
  ⟨X.good.z_lo,X.bound⟩
set_option maxRecDepth 4096 in
lemma width_rule (i) :
    factor2 (X.cell.box.w i) (p.dust*p.mesh/p.e.zmin*X.cell.z) :=
  (X.width i).coarse (p.sHalf (by decide))
set_option maxRecDepth 4096 in
lemma zPos:0<X.cell.z:=p.zPos.trans_le X.good.z_lo
set_option maxRecDepth 4096 in
lemma widthLo (i):1/p.e.zmin^(100+1:ℕ)≤2*X.cell.box.w i:=by
  have h:1/p.e.zmin^1≤p.mesh:=by rw [pow_one,p.mesh_eq];exact p.zs (by decide)
  have a:=p.invMul (le_rfl:1/p.e.zmin^100≤p.dust) h
  have b:=mul_le_mul_of_nonneg_left X.good.z_lo (div_pos (mul_pos p.dustPos p.meshPos) p.zPos).le
  rw [div_mul_cancel₀ _ p.zPos.ne'] at b
  exact (a.trans b).trans (by linarith only [(X.width_rule i).1])
set_option maxRecDepth 4096 in
lemma widthHi (i):X.cell.box.w i≤2*(1/p.e.zmin^51):=by
  apply (X.width_rule i).2.trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  have a:=mul_le_of_le_one_right p.dustPos.le (p.sPow 500)
  rw [←p.mesh_eq] at a
  apply (mul_le_mul (div_le_div_of_nonneg_right a p.zPos.le) X.bound X.zPos.le (div_pos p.dustPos p.zPos).le).trans
  rw [p.dust_eq,div_div,div_mul_eq_mul_div,one_mul,←pow_succ]
  rw [div_le_div_iff₀ (pow_pos p.zPos _) (pow_pos p.zPos _),one_mul,←pow_add]
set_option maxRecDepth 4096 in
lemma center_rule (i) :
    X.cell.z - p.e.dust≤X.cell.box.c i∧X.cell.box.c i≤X.cell.z+p.e.dust:=by
  constructor <;> linarith only [(abs_le.mp (X.good.near i)).1,(abs_le.mp (X.good.near i)).2]
set_option maxRecDepth 4096 in
lemma ratio:1+X.jump Z=Z.cell.z/X.cell.z:=by unfold jump;ring
set_option maxRecDepth 4096 in
lemma width_ge (i) :
    (1-p.e.margin)*((1+X.jump Z)*X.cell.box.w i)≤Z.cell.box.w i:=by
  have c:=(X.width i).mul_left (show 0≤1+X.jump Z by rw [ratio];exact (div_pos Z.zPos X.zPos).le)
  have e (w:ℝ):(1+X.jump Z)*(w*X.cell.z)=w*Z.cell.z:=by
    rw [ratio]
    rw [mul_left_comm,div_mul_cancel₀ _ X.zPos.ne']
  rw [e] at c
  exact ((c.trans (Z.width i).symm).widen (by rw [p.margin_rule];linarith only [p.sPay (by norm_num:(2:ℝ)≤2^40) (by decide:100<480)])).up.lower
set_option maxRecDepth 4096 in
lemma shift_near (i) :
    |(Z.cell.box.c - X.cell.box.c) i - X.jump Z*X.cell.z| ≤ 1:=by
  rw [Pi.sub_apply,jump,sub_mul,div_mul_cancel₀ _ X.zPos.ne']
  have e:p.e.dust≤1/2:=by rw [p.dust_rule];exact p.sHalf (by decide)
  rw [abs_le]
  constructor <;> linarith only [e,(X.center_rule i).1,(X.center_rule i).2,(Z.center_rule i).1,(Z.center_rule i).2]
def line (a:Tag):Piece p.stock where
  xs:=X.xs
  zs:=Z.xs
  ys:={y | ∃ x∈X.xs, ∃ z∈Z.xs,y=Sum.inl (x,z,a)}
  edge x y z:=x∈X.xs∧z∈Z.xs∧y=Sum.inl (x,z,a)
namespace Sends
variable {X Z:Bobbin p} {a:Tag} (h:X.Sends Z a)
include h
set_option maxRecDepth 4096 in
lemma plug:GoodBrick p.e (Cable.plug X.cell Z.cell a) where
  step:=h.active
  shift_bdd i:=by
    change |Z.cell.tag i - X.cell.tag i| ≤ _
    exact (abs_sub _ _).trans ((add_le_add (Z.good.tag_bdd i) (X.good.tag_bdd i)).trans_eq (by ring))
  far i:=by
    change |Z.cell.box.c i - X.cell.box.c i| ≤ _
    have e:p.e.dust≤1:=by rw [p.dust_rule];exact p.sPow _
    have u:0<X.cell.z:=X.zPos
    have v:0<Z.cell.z:=Z.zPos
    have b:=p.zPay (by norm_num:(3:ℝ)≤2^40) (by decide:50<51)
    rw [abs_le]
    constructor <;> linarith only [e,u,v,b,p.zM (by decide:51≤100000),
      one_le_pow₀ p.z1 (n:=50),X.bound,Z.bound,(X.center_rule i).1,(X.center_rule i).2,
      (Z.center_rule i).1,(Z.center_rule i).2]
  lo i:=by
    change _≤X.jump Z*X.cell.box.w i
    have a:=X.widthLo i
    have b:=one_div_pos.mpr (pow_pos p.zPos (100+1:ℕ))
    have c:=mul_le_mul_of_nonneg_right h.lo (by linarith only [a,b]:0≤X.cell.box.w i)
    apply (p.invM (by decide:(100+1)+1≤100000)).trans
    rw [pow_succ,←div_div]
    exact (div_le_div_of_nonneg_left b.le (by norm_num:(0:ℝ)<8)
      (by linarith only [p.zBig]:(8:ℝ)≤p.e.zmin)).trans (by linarith only [a,c])
  hi i:=by
    change X.jump Z*X.cell.box.w i≤_
    have c:=mul_le_mul h.hi (X.widthHi i)
      ((one_div_pos.mpr (p.zPos.trans_le ((le_self_pow₀ p.z1 (by decide:1≠0)).trans (p.zM (by decide))))).le.trans (X.good.lo i)) (by norm_num)
    apply c.trans
    apply le_trans _ (p.zDust (by decide:0<50))
    rw [←mul_assoc,←mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos p.zPos _) (pow_pos p.zPos _),one_mul]
    exact p.zPay (by norm_num) (by decide)
set_option maxRecDepth 4096 in
lemma brick {x z} (hx:x∈X.xs) (hz:z∈Z.xs) :
    p.stock.brick (.inl (x,z,a):Label p)=Cable.plug X.cell Z.cell a:=by
  rw [cable_eq,X.same _ hx,Z.same _ hz]
  rw [X.same _ hx,Z.same _ hz]
  exact h.plug
set_option maxRecDepth 4096 in
lemma good:(X.line Z a).Good where
  x g:=g.1
  z g:=g.2.1
  y g:=⟨_,g.1,_,g.2.1,g.2.2⟩
  tags:=by
    rintro x _ z ⟨hx,hz,rfl⟩ i
    rw [h.brick hx hz,stock_place,stock_place,Z.same _ hz,X.same _ hx]
    rfl
end Sends
end Bobbin
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower Filter Function
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable {A B:W.Bundle} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)}
variable {c:W.Coat B.face}
omit [W.Sound] in
lemma Rebind.spec (h:A.Rebind B f c) (v) :
    c.bundle.Spec B B.obj.id v (B.loc v).id :=
  ⟨h.sync v,fun _ hx=>hx⟩
lemma Rebind.inv (h:A.Rebind B f c) (v) :
    B.Spec c.bundle B.obj.id v (B.loc v).id :=
  ⟨(h.sync v).inverse (fun _=>rfl) (fun _=>rfl) (fun _=>rfl),fun _ hx=>hx⟩
omit [W.Sound] in
lemma Rebind.fee (h:A.Rebind B f c) {k} (hf:A.Fee B f k) :
    c.bundle.Fee B B.obj.id k :=
  h.test (fun v=>⟨_,h.spec v⟩) hf
lemma Rebind.mass (h:A.Rebind B f c) {k} (hf:A.Fee B f k) :
    c.bundle.mass≤B.mass+k:=by
  have hi:=(h.fee hf).map ⊤
  have b:Bijective B.obj.id:=bijective_id
  rw [Obj.Hom.map_top,Obj.Hom.range_eq_top.mpr b.2,Obj.Hom.ker_eq_bot.mpr b.1,
      top_inf_eq,deg_bot,deg_top,deg_top,zero_add] at hi
  exact_mod_cast hi
lemma rebind (hf:Surjective f)
    (L:B.Bases) (n:∀ᶠ v in cofinite,L v=B.base v)
    (hl:∀ v, ∃ g,A.Spec B f v g ∧ ∀ y∈L v, ∃ x∈A.base v,g x=y)
    (hr:A.Rational B f) :
    ∃ c,Rebind A B f c:=by
  choose g hs ho using hl
  have le (v):L v≤B.base v:=by
    intro y hy
    obtain ⟨_,hx,rfl⟩:=ho v y hy
    exact (hs v).sends hx
  let K:A.Bases:=fun v=>(A.base v).impose (g v) (L v)
  have le' (v):K v≤A.base v:=fun _ hx=>(Lat.mem_impose.mp hx).1
  have n':∀ᶠ v in cofinite,K v=A.base v:=by
    filter_upwards [n] with v he
    refine le_antisymm (le' v) fun _ hx=>Lat.mem_impose.mpr ⟨hx, ?_⟩
    rw [he];exact (hs v).sends hx
  obtain ⟨d,h⟩:=rebind_of_onto (A:=A.modify K n') (B:=B.modify L n) hf (fun v =>
    ⟨_,⟨(hs v).sync,fun _ hx=>(Lat.mem_impose.mp hx).2⟩,by
      intro y hy
      obtain ⟨_,hx,rfl⟩:=ho v y hy
      exact ⟨_,Lat.mem_impose.mpr ⟨hx,hy⟩,rfl⟩⟩) ((rational_modify_iff ..).mpr hr)
  let c:W.Coat B.face:=(d.bundle.modify B.base (n.mono fun _=>Eq.symm)).coat
  refine ⟨c,h.sync, ?_, ?_⟩
  · refine (fee_modify_iff (B:=c.bundle) K L n' n ?_).mp h.integral
    intro v
    exact .inr ⟨g v,⟨(h.inv v).sync.comp
      (show (A.modify K n').Sync (B.modify L n) f v (g v) from (hs v).sync),(hs v).sends⟩,
      fun _ hx=>(Lat.mem_impose.mp hx).2⟩
  · intro X g' k s e
    choose l sl using s
    have sm (v):d.bundle.Spec X g' v (l v) :=
      ⟨(sl v).sync,fun _ hx=>(sl v).sends (le v hx)⟩
    exact (fee_modify_iff (A:=c.bundle) L X.base n (Eventually.of_forall fun _=>rfl)
      (fun v => .inr ⟨_,sl v,(sm v).sends⟩)).mp
      (h.test (fun v=>⟨_,sm v⟩) (e.comp_integral (A.integral_shrink K n' le')))
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
abbrev topS:=QS 1260000
lemma spire_cloud (i:ℕ) :
    (Much (expJ 1000000) 1 (Cloud i)):=by
  unfold expJ Cloud
  simp only [Nat.reduceAdd]
  have b:=(Slack_growth i).2.1
  apply expGap _ (Slack_positive i) b.toWeaker
  have j:Grow (Q 509999999) J 1:=Grow.of_not_flip (Q_gap (by decide:200<509999999))
  exact ((j.powOne 1000001).trans_much b).toWeaker
end OAI.NumberTheory.RankCircuits.Igneous
end
