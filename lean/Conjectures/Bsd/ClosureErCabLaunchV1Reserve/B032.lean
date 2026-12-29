import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE→pinLE,Much→pinMuch
noncomputable section
namespace OAI.NumberTheory
section
namespace EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq
inductive View
| mid
| high
deriving DecidableEq
abbrev View.level:View→Scale
 | .mid=>EjS 17
 | .high=>EjS 50
lemma View.range (v):EjS 17≤View.level v∧View.level v≤EjS 50:=by
 have h:EjS 17≤EjS 50:=by
  apply Scale.of_le.mpr
  exact Growth.Grow.change (show Growth.Grow (Ej 50) (Ej 17) 1 from by
   refine ⟨1,?_⟩
   rw[pow_one,abs_one,mul_one]
   apply le_trans _ (le_max_right ..)
   exact le_of_not_gt fun t=>Ej_gap (by decide:17<50)
    (Growth.Grow.base_of_le t.le)) (EjS_cmp 50).2
 cases v
 ·exact ⟨le_rfl,h⟩
 ·exact ⟨h,le_rfl⟩
namespace StageSize
abbrev U:=QS 200000000
abbrev R:=QS 300000000
abbrev H:=QS 400000000
abbrev floorG:=SlackS 600000000
abbrev ceilG:=EjS 54
abbrev rolls:=QN 500000000
end StageSize
open StageSize
private lemma stageEj {i j:ℕ}(h:i<j):EjS i<EjS j:=
 fun k=>Ej_gap h (Grow.change (Grow.change (EjS_cmp j).2 k) (EjS_cmp i).1)
private lemma stageFloor (j:ℕ):floorG≤EjS j:=by
 apply Scale.of_le.mpr
 have t:=(Slack_growth 600000000).2.2.1
 rw[Slack_zero,←Ej_zero] at t
 exact Grow.change (Grow.base_of_le (by
  rw[abs_of_pos (Slack_positive _),abs_of_pos (zero_lt_two.trans_le (Ej_two_le j))]
  exact t.trans (Ej_trigger j).1)) (EjS_cmp j).2
private lemma stageRoof:ceilG<QS 510000001:=
 fun e=>(Ej_trigger 54).2.2 (Grow.change (Grow.change (QS_cmp _).2 e) (EjS_cmp 54).1)
private lemma stageRoom:H<floorG:=by
 apply lt_trans (QS_strictMono (by decide:400000000<509999999))
 exact fun e=>Q_Slack_gap _ (Grow.change (Grow.change (SlackS_cmp _).2 e) (QS_cmp _).1)
private lemma stageBig {g:Scale}(h:g≤ceilG):
  Much g.v 1 (Q 700000000)∧Much g.v (Q 700000000 ^ 4) (Q 1000000000):=by
 have e:g≤QS 510000001:=h.trans stageRoof.le
 have u:Grow (Q 510000001) g.v 1:=Grow.change (Scale.le_def.mp e) (QS_cmp _).1
 have t:Grow (Q 700000000) g.v 1:=
  Grow.change u (Grow.base_of_le (by
   rw[abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)]
   exact (Q_strictMono (by decide:510000001<700000000)).le))
 refine ⟨fun a=>Q_gap (by decide:510000001<700000000) (Grow.change a u),?_⟩
 intro k
 apply Q_gap (by decide:700000000<1000000000)
 apply (Grow.change k t).trans
 simpa only[one_pow] using
  (Grow.base_of_le (le_refl |Q 700000000|)).pow 4
structure StageData where
 k:NF
 kit:k.kits
 K0:(fixed ℝ)
 n:(fixed ℕ)
 bar:(fixed ℝ)
 L:Obj.{0}
 primes:HFinset hPrimes
 q:HPrime
 [fin:HFinite L]
 [nonempty:Nonempty L]
instance cabLaunchInst0373x1:(fun {t:Sort _}(_:t)=>t) (@StageData.fin):= @StageData.fin
instance cabLaunchInst0373x2:(fun {t:Sort _}(_:t)=>t) (@StageData.nonempty):= @StageData.nonempty
structure StageLimits (z:StageData):Prop where
 complex:Transfer.Prog.readProp ((_:Unit)×StationField) (fun r=>NumberField.IsTotallyComplex r.2.K)
  (Transfer.Prog.push Unit (fun _=>StationField) (fixed StationField) Transfer.Prog.empty z.k)
 bound_K0:10^12≤z.K0∧(OAI.NumberTheory.RankCircuits.Growth.Grow 2 z.K0 1)
 bar:z.bar=R.v
 n:z.n=QN 1000000000
 lanes:(hcard z.L:(fixed ℝ))≤Cloud 640000000
 q_mem:z.q∈z.primes
 small:U.Light z.primes
 num (p:HPrime):p∈z.primes→p.num≤Q 100000000
 log_dg:U.Mod (hlog z.k.dg)
 rd:U.Mod z.k.rd
 kit:U.Mod (z.k.kitCost z.kit)
 ram (p:HPrime):z.k.Ram p→p∈z.primes
structure Soundstage extends StageData where
 size:StageLimits toStageData
namespace Soundstage
variable (z:Soundstage)
abbrev ambient:Ambient where
 k:=z.k
 kit:=z.kit
 complex:=z.size.complex
 K0:=z.K0
 bound_K0:=⟨le_trans (by norm_num) z.size.bound_K0.1,z.size.bound_K0.2⟩
abbrev params (G sharp:Scale)(roomy:Bool)
  (hG:floorG≤G)(h:G≤ sharp)(h':sharp≤ceilG):Params where
 toAmbient:=z.ambient
 G:=G
 sharp:=sharp
 sharp_ge:=h
 h:=H
 r:=R
 bar:=z.bar
 u:=U
 gaps:=by
  rw[z.size.bar]
  refine ⟨?_,QS_strictMono (by decide:200000000<300000000),R.v_pos,
   Grow.base_of_le le_rfl,QS_strictMono (by decide:300000000<400000000),
   stageRoom.trans_le hG⟩
  intro t
  have a:=Grow.change (QS_cmp 200000000).2 (Scale.le_def.mp t)
  rw[Scale.v_bot] at a
  exact (Q_large _).2 a
 n:=z.n
 T:=QN 700000000
 bounds:=by rw[z.size.n];exact stageBig h'
 L:=z.L
 primes:=z.primes
 small:=z.size.small
 q:=z.q
 q_mem:=z.size.q_mem
 log_mod p hp:=by
  apply Scale.Mod.of_between (y:=Q 100000000)
  ·exact Scale.of_le.mp (QS_strictMono (by decide:100000000<200000000)).le
  ·exact le_trans (by norm_num) p.log_bounds.1
  ·exact p.log_bounds.2.trans (z.size.num p hp)
 roomy:=roomy
 fits:=⟨z.size.log_dg,z.size.rd,z.size.kit,z.size.ram⟩
abbrev raw (v:View):Params:=
 z.params v.level v.level true ((stageFloor 17).trans v.range.1) le_rfl
  (v.range.2.trans (stageEj (by decide:50<54)).le)
abbrev finish:Params:=
 z.params floorG ceilG false le_rfl (stageFloor 54) le_rfl
lemma facts:
  (z.bar=R.v)∧((z.n:(fixed ℝ))=Q 1000000000) ∧
  (hcard z.L:(fixed ℝ))≤Cloud 640000000∧10^12≤z.K0:=
 ⟨z.size.bar,by rw[z.size.n];rfl,z.size.lanes,z.size.bound_K0.1⟩
instance test_L:Testable z.L:=by
 rw[testable_iff_card]
 apply Grow.trans (y:=Cloud 640000000)
 ·apply Grow.of_abs_le
  rw[abs_of_nonneg (trop_hnatCast _),abs_of_pos (Cloud_pos _)]
  exact z.size.lanes
 ·exact Grow.base_of_le
   (Much.abs_lt (Grow.trans_much (Grow.base_of_le le_rfl)
    (Cloud_below (by decide:0<640000000)))).le
example (v:View):((z.raw v).n:(fixed ℝ))≥Q 900000000 ∧
  (z.raw v).bar≤Q 350000000∧EjS 15<(z.raw v).G:=by
 change Q 900000000≤(z.n:fixed ℝ)∧z.bar≤Q 350000000∧EjS 15<v.level
 rw[z.facts.2.1,z.size.bar]
 refine ⟨(Q_strictMono (by decide:900000000<1000000000)).le,?_,
  (stageEj (by decide:15<17)).trans_le v.range.1⟩
 have a:=Much.abs_lt (Grow.trans_much (QS_cmp 300000000).1
  (Q_gap (by decide:300000000<350000000)))
 simpa only[abs_of_pos (QS 300000000).v_pos,abs_of_pos (Q_pos _)] using a.le
example:Testable z.finish.L:=inferInstance
instance light_u:U.Light z.primes:=z.size.small
instance light_r:R.Light z.primes:=z.finish.r_small
instance light_finish:floorG.Light z.primes:=z.finish.g_small
instance light_raw (v:View):v.level.Light z.primes:=(z.raw v).g_small
instance light_high:(EjS 50).Light z.primes:=z.light_raw .high
instance light_mid:(EjS 17).Light z.primes:=z.light_raw .mid
end Soundstage
end EllipticRank.Casting
end
section
namespace EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Usher
open NumberField
open scoped Classical
variable {K L J:Type} [Field K] [NumberField K]
abbrev Cols (K L J:Type) [Field K] [NumberField K]:=
 J→Gal(K/ℚ)→Matrix L L K
abbrev Letter (K L J:Type) [Field K]:=
 (J→L→𝓞 K)×(L→𝓞 K)
variable (A:Cols K L J)(d:𝓞 K)
def Coherent:Prop:=
 d≠0 ∧ ∀ j σ,Integral ((d:K)• A j σ)
variable [Fintype J] [Fintype L](σ:Gal(K/ℚ))
def columns:(J→L→𝓞 K) →+ (L→𝓞 K) where
 toFun x:= ∑ j,Track.act ((d:K)• A j σ) (x j)
 map_zero':=by simp
 map_add' x y:=by simp[Finset.sum_add_distrib]
def form:Letter K L J →+ (L→𝓞 K) where
 toFun xy:=d• xy.2-columns A d σ xy.1
 map_zero':=by simp
 map_add':=by intros;simp[smul_add];abel
variable {A d}
lemma form_value (ok:Coherent A d)(p:Letter K L J)(i:L):
  (form A d σ p i:K) =
   d*((p.2 i:K) - ∑ j,(A j σ).mulVec (fun a=>p.1 j a) i):=by
 rw[mul_sub,Finset.mul_sum]
 have h (j):=congrFun (Track.coe_act (ok.2 j σ) (p.1 j)) i
 simp[Matrix.smul_mulVec] at h
 simp[form,columns,h]
 rfl
end Usher
end EllipticRank.Casting
end
namespace RankCircuits
section
namespace HX.Obj
open NSA Growth Tally
variable {G:Scale}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
namespace Flag.Rect
private lemma corner_leak {a b u v:V.Sub}(l:u≤a)(k:v≤b):
  (a⊓b).leak (u⊔v)=a.leak v+u.leak b-u.leak v-a.leak b:=by
 unfold Sub.leak
 rw[corner l k]
 have t:=Sub.dim_inf_add_sup (u⊓b) (a⊓v)
 rw[inf_inf_inf_comm u b a v,inf_eq_left.mpr l,inf_eq_right.mpr k] at t
 linarith only [t]
variable {X Y:V.Flag} {s r:Grain G}
def cell (X Y:V.Flag)(p:grid s r):=
 (lo X Y p).leak (high X Y p)
lemma legal_cell:Legal (cell (V:=V) (s:=s) (r:=r)):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ j _ b=>plot_fun fun P k _ t=> ?_
 have l:=(((((legal_lo.map (legal_all V P)).app (legal_all s P)).app (legal_all r P)).app
  ((a.reindex j).reindex k)).app (b.reindex k)).app t
 have h:=(((((legal_high.map (legal_all V P)).app (legal_all s P)).app (legal_all r P)).app
  ((a.reindex j).reindex k)).app (b.reindex k)).app t
 exact ((Sub.legal_leak.map (legal_all V P)).app l).app h
lemma cell_mass (hx:X.On s)(hy:Y.On r)(p:grid s r):
  cell X Y p=(frame hx hy).mass p:=by
 change _=(post X Y p).dim-(pre X Y p).dim
 rw[←meet hx hy,←Sub.leak,cell,Sub.leak_eq,Sub.leak_eq,←step,
  sup_comm (pre X Y p),sup_assoc,sup_eq_right.mpr pre_le_high]
def eval (s r:Grain G) (X Y:V.Flag)(f:G.R→G.R→G.R):=
 Scale.sum fun p:grid s r=>
  f (G.res' _ (x_mod p)) (G.res' _ (y_mod p))*cell X Y p
lemma cell_pair (hx:X.On s)(hy:Y.On r):
  X.pair Y=eval s r X Y (· * ·):=by
 unfold eval
 simp_rw [cell_mass hx hy]
 exact (left hx hy).pair (right hx hy)
lemma cell_tail (hx:X.On s)(hy:Y.On r)(t:G.R):
  X.tail Y t ^ 2=eval s r X Y (fun a b=>(max (a+t) b-b) ^ 2):=by
 unfold eval
 simp_rw [cell_mass hx hy]
 let u:=left hx hy
 let v:=right hx hy
 change _=Scale.sum (fun i=>(max (u.res i+t) (v.res i)-v.res i)^2*_)
 let p:=(u.shift t t.mod).sup v
 rw[tail_eq_val,d_sq_pair,p.pair p,v.pair v,p.pair v]
 have l (a b:(frame hx hy).index→G.R) (ha:Legal a) (hb:Legal b):=
  legal_bin Scale.legal_mul (legal_bin Scale.legal_mul ha hb) (frame hx hy).legal_mass
 have a:=l _ _ p.legal_res p.legal_res
 have b:=l _ _ v.legal_res v.legal_res
 have c:=l _ _ p.legal_res v.legal_res
 rw[←Scale.sum_add a b,←Scale.sum_mul 2 c,←Scale.sum_sub (legal_bin Scale.legal_add a b)
  (legal_bin Scale.legal_mul (legalK _) c)]
 apply congrArg
 apply funext
 intro i
 simp only[p,Frame.Code.res_sup,Frame.Code.res_shift,Scale.res_val]
 ring
lemma through {I:NSA.Obj.{0}} [Testable I] [HFinite I] [Nonempty I]
  (hx:X.On s)(hy:Y.On r) {u v:I→V.Flag}
  (hu: ∀ i,(u i).On s)(hv: ∀ i,(v i).On r)
  (lu:Legal u)(lv:Legal v)
  (h: ∀ a b,(X.cut a).leak (Y.cut b)=ravg fun i=>
   ((u i).cut a).leak ((v i).cut b)):
  X.pair Y=ravg (fun i=>(u i).pair (v i)) ∧
  ∀ t,X.tail Y t ^ 2=ravg (fun i=>(u i).tail (v i) t ^ 2):=by
 have c (p:grid s r):cell X Y p=ravg fun i=>cell (u i) (v i) p:=by
  simp only[cell,lo,high,corner_leak after_le_cut after_le_cut]
  simp only[hx.after,hy.after,fun i=>(hu i).after,fun i=>(hv i).after,h]
  have l (a b):Legal (fun i=>((u i).cut a).leak ((v i).cut b)):=
   legal_fun fun _ _ t=>((Sub.legal_leak.map (legal_all V).plot).app
    (((legal_cut.map (legal_all V).plot).app (lu.map t)).app (legal_all a).plot)).app
    (((legal_cut.map (legal_all V).plot).app (lv.map t)).app (legal_all b).plot)
  have m:=legal_bin Scale.legal_add (l (x p) (above r (y p))) (l (above s (x p)) (y p))
  rw[ravg_sub (legal_bin Scale.legal_sub m (l _ _)) (l _ _),ravg_sub m (l _ _),
   ravg_add (l _ _) (l _ _)]
 have e (f) (lf:Legal f):
   eval s r X Y f=ravg (fun i=>eval s r (u i) (v i) f):=by
  have t:Legal (fun i=>fun p:grid s r=>
    f (G.res' _ (x_mod p)) (G.res' _ (y_mod p))*cell (u i) (v i) p):=by
   refine legal_fun fun _ _ a=>plot_fun fun _ j _ b=> ?_
   have r:=(lf.map ((left hx hy).legal_res.map b)).app ((right hx hy).legal_res.map b)
   exact (Scale.legal_mul.map r).app (((legal_cell.map ((lu.map a).reindex j)).app
    ((lv.map a).reindex j)).app b)
  unfold eval ravg rexpect Scale.sum Scale.sumOn
  have:=G.small_hFinite (grid s r)
  have:=Scale.count_slim G (HFinset.univ (grid s r))
  rw[reval_comm _ _ t]
  congr 1
  funext p
  rw[c]
  exact (ravg_mul _ (legal_fun fun _ _ d=>((legal_cell.map (lu.map d)).app
   (lv.map d)).app (legal_all p).plot)).symm
 simp only[cell_pair hx hy,cell_tail hx hy,fun i=>cell_pair (hu i) (hv i),
  fun i=>cell_tail (hu i) (hv i)]
 refine ⟨e _ Scale.legal_mul,fun t=>e _ ?_⟩
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=> ?_
 have j:=(Scale.legal_add.map (a.reindex r)).app (legal_all t).plot
 exact (Scale.legal_pow 2).map ((Scale.legal_sub.map ((Scale.legal_max.map j).app b)).app b)
end Flag.Rect
end HX.Obj
end
section
namespace NSA.Dense
open Growth
variable {G:Scale}{n:(fixed ℕ)}
open ShelfModel Transfer Transfer.Prog
private def finStep {m:fixed ℕ}(i:HFin n)(f:ℕ→ℕ)
  (hf: ∀ {j:Stage}{a:Sample→ℕ},Rep j n a→Rep j m (fun k=>f (a k)))
  (g: ∀ d,Fin d→Fin (f d)):HFin m:=
 Prog.read ((r:((_:Unit)×ℕ))×Fin r.2) (fun r=>Fin (f r.1.2)) (fun r=>g r.1.2 r.2)
  (push _ (fun r=>Fin r.2) (HFin n) (push Unit (fun _=>ℕ) (fixed ℕ) empty n) i)
  (HFin m) (by
   obtain ⟨j,a,hn⟩:=exists_rep_hy n
   obtain ⟨r,b,hi⟩:=(rep_hfin hn).exists_rep i
   exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty (hn.reidx r)) hi) (rep_hfin (hf (hn.reidx r))))
private def finEdge (n:fixed ℕ)(g: ∀ d,Fin (d+1)):HFin (n+1):=
 Prog.read ((_:Unit)×ℕ) (fun r=>Fin (r.2+1)) (fun r=>g r.2)
  (push Unit (fun _=>ℕ) (fixed ℕ) empty n) (HFin (n+1)) (by
   obtain ⟨j,a,hn⟩:=exists_rep_hy n
   exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hn) (rep_hfin (pa hn (po j))))
private lemma stepRep {m:fixed ℕ}{i:HFin n}{j:Stage}
  {a:Sample→ℕ}{b: ∀ k,Fin (a k)}(hn:Rep j n a)(hi:Rep j i b)
  (f:ℕ→ℕ)(hf: ∀ {l:Stage}{v:Sample→ℕ},Rep l n v→Rep l m (fun k=>f (v k)))
  (g: ∀ d,Fin d→Fin (f d)):
  Rep j (finStep i f hf g) (fun k=>g (a k) (b k)):=by
 unfold finStep
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ models_empty hn) hi)
private lemma edgeRep {j:Stage}{a:Sample→ℕ}(hn:Rep j n a)
  (g: ∀ d,Fin (d+1)):Rep j (finEdge n g) (fun k=>g (a k)):=by
 unfold finEdge
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hn)
def low (i:HFin n):HFin (n+1):=finStep i (·+1) (fun h=>pa h (po _)) (fun _ x=>x.castSucc)
def high (i:HFin n):HFin (n+1):=finStep i (·+1) (fun h=>pa h (po _)) (fun _ x=>x.succ)
def first (n:(fixed ℕ)):HFin (n+1):=finEdge n (fun _=>0)
def last (n:(fixed ℕ)):HFin (n+1):=finEdge n Fin.last
@[simp] lemma low_val (i:HFin n):hval (low i)=hval i:=by
 obtain ⟨j,a,ha⟩:=exists_rep_hy n
 obtain ⟨r,b,hb⟩:=(rep_hfin ha).exists_rep i
 have hn:=ha.reidx r
 have hi₀:=rep_hval hn hb
 have h:=rep_hval (pa hn (po _)) (stepRep hn hb (·+1) (fun h=>pa h (po _)) (fun _ x=>x.castSucc))
 exact h.unique hi₀
@[simp] lemma high_val (i:HFin n):hval (high i)=hval i+1:=by
 obtain ⟨j,a,ha⟩:=exists_rep_hy n
 obtain ⟨r,b,hb⟩:=(rep_hfin ha).exists_rep i
 have hn:=ha.reidx r
 have hi₀:=rep_hval hn hb
 have h:=rep_hval (pa hn (po _)) (stepRep hn hb (·+1) (fun h=>pa h (po _)) (fun _ x=>x.succ))
 exact h.unique (pa hi₀ (po _))
private lemma sumRep {j:Stage}{a:Sample→ℕ}(hn:Rep j n a)
  (f:HFin n→fixed ℝ)(F: ∀ k,Fin (a k)→ℝ)
  (e: ∀ (i:HFin n)(r:Reidx j)(b: ∀ k,Fin (a (r k))),Rep r.stage i b →
   Rep r.stage (f i) (fun k=>F (r k) (b k))):
  Rep j (hsum f) (fun k=> ∑ i,F k i):=by
 have h:=rep_hfin hn
 have u:=HFinset.rep_allS h (inferInstance:HFinite (HFin n)).out (fun k=>inferInstance)
 have t:=rep_heval h (HMeasure.rep_count h u) f F e
 have d (k:Sample): @Finset.univ (Fin (a k)) (Fintype.ofFinite _)=Finset.univ:=by
  ext;simp
 simp only[FMeasure.eval_count,d] at t
 exact t
private lemma legalStep {m:fixed ℕ}(f:ℕ→ℕ)
  (hf: ∀ {j:Stage}{a:Sample→ℕ},Rep j n a→Rep j m (fun k=>f (a k)))
  (g: ∀ d,Fin d→Fin (f d)):Legal (fun i:HFin n=>finStep i f hf g):=by
 unfold finStep
 exact legal_fun fun P _ h=>plot_read _ _ _
  (plot_push _ _ (plot_push _ _ (legal_all empty P) (legal_all n P)) h)
lemma sum_first [G.Small (HFin n)] [G.Small (HFin (n+1))]
  (f:HFin (n+1)→G.R)(lf:Legal f:=by solve_by_elim [legal_auto]):
  Scale.sum f=f (first n)+Scale.sum (fun i=>f (high i)):=by
 have:=Scale.Small.testable G (HFin (n+1))
 obtain ⟨g,h,rfl⟩:=lf.liftRes
 set a:=fun i=>g (high i)
 have eqn:hsum g=g (first n)+hsum a:=by
  obtain ⟨j,N,hn⟩:=exists_rep_hy n
  obtain ⟨r,F,hg⟩:=(rep_arr (rep_hfin (pa hn (po j))) (rep_std j ℝ)).exists_rep g
  have t:=hn.reidx r
  have u:=rep_hfin (pa t (po _))
  have w:=sumRep (pa t (po _)) g F fun _ s _ k=>
   rep_ieval (u.reidx s) (rep_std _ ℝ) (hg.reidx s) k
  have e:=rep_ieval u (rep_std _ ℝ) hg (edgeRep t (fun _=>0))
  have v:=sumRep t a (fun k i=>F k i.succ) fun _ s _ b=>
   rep_ieval (u.reidx s) (rep_std _ ℝ) (hg.reidx s)
    (stepRep (t.reidx s) b (·+1) (fun h=>pa h (po _)) (fun _ x=>x.succ))
  apply (w.eq_iff (pa e v)).mpr
  exact Filter.Eventually.of_forall fun k=>by exact Fin.sum_univ_succ (F k)
 have la:Legal a:=legal_fun fun _ _ p=>
  (legal_ieval_const g).map ((show Legal (@high n) from legalStep (·+1) (fun h=>pa h (po _)) (fun _ x=>x.succ)).map p)
 have ha: ∀ i,G.Mod (a i):=fun i=>h _
 have:=Scale.count_slim G (HFinset.univ (HFin n))
 have ha':G.Mod (hsum a):=heval_mod _ la (fun i _=>ha i)
 rw[Scale.sum_res (legal_ieval_const g) h,Scale.sum_res la ha,eqn]
 exact Scale.res_add (h _) ha'
lemma sum_last [G.Small (HFin n)] [G.Small (HFin (n+1))]
  (f:HFin (n+1)→G.R)(lf:Legal f:=by solve_by_elim [legal_auto]):
  Scale.sum f=f (last n)+Scale.sum (fun i=>f (low i)):=by
 have:=Scale.Small.testable G (HFin (n+1))
 obtain ⟨g,h,rfl⟩:=lf.liftRes
 set a:=fun i=>g (low i)
 have eqn:hsum g=g (last n)+hsum a:=by
  obtain ⟨j,N,hn⟩:=exists_rep_hy n
  obtain ⟨r,F,hg⟩:=(rep_arr (rep_hfin (pa hn (po j))) (rep_std j ℝ)).exists_rep g
  have t:=hn.reidx r
  have u:=rep_hfin (pa t (po _))
  have w:=sumRep (pa t (po _)) g F fun _ s _ k=>
   rep_ieval (u.reidx s) (rep_std _ ℝ) (hg.reidx s) k
  have e:=rep_ieval u (rep_std _ ℝ) hg (edgeRep t Fin.last)
  have v:=sumRep t a (fun k i=>F k i.castSucc) fun _ s _ b=>
   rep_ieval (u.reidx s) (rep_std _ ℝ) (hg.reidx s)
    (stepRep (t.reidx s) b (·+1) (fun h=>pa h (po _)) (fun _ x=>x.castSucc))
  apply (w.eq_iff (pa e v)).mpr
  exact Filter.Eventually.of_forall fun k=>by rw[add_comm (F k _)] ;exact Fin.sum_univ_castSucc (F k)
 have la:Legal a:=legal_fun fun _ _ p=>
  (legal_ieval_const g).map ((show Legal (@low n) from legalStep (·+1) (fun h=>pa h (po _)) (fun _ x=>x.castSucc)).map p)
 have ha: ∀ i,G.Mod (a i):=fun i=>h _
 have:=Scale.count_slim G (HFinset.univ (HFin n))
 have ha':G.Mod (hsum a):=heval_mod _ la (fun i _=>ha i)
 rw[Scale.sum_res (legal_ieval_const g) h,Scale.sum_res la ha,eqn]
 exact Scale.res_add (h _) ha'
def even (i:HFin n):HFin (n*2):=finStep i (·*2) (fun h=>pm h (rep_std _ (2:ℕ))) (fun _ x=>finProdFinEquiv (x,(0:Fin 2)))
def odd (i:HFin n):HFin (n*2):=finStep i (·*2) (fun h=>pm h (rep_std _ (2:ℕ))) (fun _ x=>finProdFinEquiv (x,(1:Fin 2)))
lemma even_val (i:HFin n):hval (even i)=hval i*2:=by
 obtain ⟨j,a,ha⟩:=exists_rep_hy n
 obtain ⟨r,b,hb⟩:=(rep_hfin ha).exists_rep i
 have hn:=ha.reidx r
 have hi₀:=rep_hval hn hb
 have h:=rep_hval (pm hn (rep_std _ (2:ℕ))) (stepRep hn hb (·*2) (fun h=>pm h (rep_std _ (2:ℕ))) (fun _ x=>finProdFinEquiv (x,(0:Fin 2))))
 apply (h.eq_iff (pm hi₀ (rep_std _ (2:ℕ)))).mpr
 exact Filter.Eventually.of_forall fun k=>by simp[mul_comm,add_comm]
lemma odd_val (i:HFin n):hval (odd i)=hval i*2+1:=by
 obtain ⟨j,a,ha⟩:=exists_rep_hy n
 obtain ⟨r,b,hb⟩:=(rep_hfin ha).exists_rep i
 have hn:=ha.reidx r
 have hi₀:=rep_hval hn hb
 have h:=rep_hval (pm hn (rep_std _ (2:ℕ))) (stepRep hn hb (·*2) (fun h=>pm h (rep_std _ (2:ℕ))) (fun _ x=>finProdFinEquiv (x,(1:Fin 2))))
 apply (h.eq_iff (pa (pm hi₀ (rep_std _ (2:ℕ))) (po _))).mpr
 exact Filter.Eventually.of_forall fun k=>by simp[mul_comm,add_comm]
lemma sum_two [G.Small (HFin n)] [G.Small (HFin (n*2))]
  (f:HFin (n*2)→G.R)(lf:Legal f:=by solve_by_elim [legal_auto]):
  Scale.sum f=Scale.sum (fun i=>f (even i))+Scale.sum (fun i=>f (odd i)):=by
 have:=Scale.Small.testable G (HFin (n*2))
 obtain ⟨g,h,rfl⟩:=lf.liftRes
 set a:=fun i=>g (even i)
 set b:=fun i=>g (odd i)
 have eqn:hsum g=hsum a+hsum b:=by
  obtain ⟨j,N,hn⟩:=exists_rep_hy n
  obtain ⟨r,F,hg⟩:=(rep_arr (rep_hfin (pm hn (rep_std j (2:ℕ)))) (rep_std j ℝ)).exists_rep g
  have t:=hn.reidx r
  have q:=pm t (rep_std _ (2:ℕ))
  have u:=rep_hfin q
  have w:=sumRep q g F fun _ s _ k=>rep_ieval (u.reidx s) (rep_std _ ℝ) (hg.reidx s) k
  have d:=sumRep t a (fun k i=>F k (finProdFinEquiv (i,(0:Fin 2)))) fun _ s _ c=>
   rep_ieval (u.reidx s) (rep_std _ ℝ) (hg.reidx s)
    (stepRep (t.reidx s) c (·*2) (fun h=>pm h (rep_std _ (2:ℕ)))
     (fun _ x=>finProdFinEquiv (x,(0:Fin 2))))
  have v:=sumRep t b (fun k i=>F k (finProdFinEquiv (i,(1:Fin 2)))) fun _ s _ c=>
   rep_ieval (u.reidx s) (rep_std _ ℝ) (hg.reidx s)
    (stepRep (t.reidx s) c (·*2) (fun h=>pm h (rep_std _ (2:ℕ)))
     (fun _ x=>finProdFinEquiv (x,(1:Fin 2))))
  apply (w.eq_iff (pa d v)).mpr
  refine Filter.Eventually.of_forall fun k=> ?_
  have e:=(finProdFinEquiv (n:=2)).sum_comp (F k)
  simp_rw [Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib] at e
  exact e.symm
 have la:Legal a:=legal_fun fun _ _ p=>(legal_ieval_const g).map
  ((show Legal (@even n) from legalStep (·*2) (fun h=>pm h (rep_std _ (2:ℕ)))
   (fun _ x=>finProdFinEquiv (x,(0:Fin 2)))).map p)
 have lb:Legal b:=legal_fun fun _ _ p=>(legal_ieval_const g).map
  ((show Legal (@odd n) from legalStep (·*2) (fun h=>pm h (rep_std _ (2:ℕ)))
   (fun _ x=>finProdFinEquiv (x,(1:Fin 2)))).map p)
 have ha: ∀ i,G.Mod (a i):=fun i=>h _
 have:=Scale.count_slim G (HFinset.univ (HFin n))
 have ha':G.Mod (hsum a):=heval_mod _ la (fun i _=>ha i)
 have hb: ∀ i,G.Mod (b i):=fun i=>h _
 have hb':G.Mod (hsum b):=heval_mod _ lb (fun i _=>hb i)
 rw[Scale.sum_res (legal_ieval_const g) h,Scale.sum_res la ha,Scale.sum_res lb hb,eqn]
 exact Scale.res_add ha' hb'
lemma urn [G.Small (HFin n)] [G.Small (HFin (n+1))]
  (f:HFin (n+1)→G.R)(fn: ∀ i,0≤f i)
  (g:HFin n→G.R) (u v:G.R)(un:0≤u)
  (step: ∀ i,u*(G.res (hval i)*f (high i) +
   (G.res n-1-G.res (hval i))*f (low i))≤v*g i)
  (lf:Legal f:=by solve_by_elim [legal_auto])(lg:Legal g:=by solve_by_elim [legal_auto]):
  u*((G.res n-2)*Scale.sum f)≤v*Scale.sum g:=by
 have mn:G.Mod n:=by simpa using G.small_mod (HFin n)
 have mh {m:(fixed ℕ)} (hm:G.Mod m) (i:HFin m):G.Mod (hval i):=by
  have h:(hval i:(fixed ℝ))< m:=by
   apply hnatCast_strictMono
   obtain ⟨j,a,h⟩:=exists_rep_hy m
   obtain ⟨r,b,hb⟩:=(rep_hfin h).exists_rep i
   exact (plt (rep_hval (h.reidx r) hb) (h.reidx r)).mpr
    (Filter.Eventually.of_forall fun k=>(b k).isLt)
  apply hm.of_between _ h.le
  obtain ⟨j,a,ha⟩:=exists_rep_hy (hval i)
  exact (ple (pz j) (phnat ha)).mpr (Filter.Eventually.of_forall fun _=>Nat.cast_nonneg _)
 let x (i:HFin (n+1)):=G.res (hval i)
 have ma:G.Mod ((n+1:fixed ℕ):fixed ℝ):=by
  rw[hnatCast_add,hnatCast_one];exact mn.add G.mod_one
 have lx:Legal x:=by
  refine Scale.legal_res_of_mod ?_ (mh ma)
  refine legal_fun fun W _ h=>Lift.plot_map (fun a:ℕ=>(a:ℝ)) ?_
  unfold hval
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_all empty W) (legal_all (n+1) W)) h)
 let p i:=(x i-1)*f i
 let q i:=(G.res n-1-x i)*f i
 have lp:Legal p:=legal_bin Scale.legal_mul (legal_bin Scale.legal_sub lx (legalK _)) lf
 have lq:Legal q:=legal_bin Scale.legal_mul (legal_bin Scale.legal_sub (legalK _) lx) lf
 have p₀:p (first n)≤0:=by
  unfold p x
  rw[show hval (first n)=0 by obtain ⟨j,a,h⟩:=exists_rep_hy n;exact (rep_hval (pa h (po j)) (edgeRep h (fun _=>0))).unique (pz j)]
  simpa using fn (first n)
 have q₀:q (last n)≤0:=by
  unfold q x
  rw[show hval (last n)=n by obtain ⟨j,a,h⟩:=exists_rep_hy n;exact (rep_hval (pa h (po j)) (edgeRep h Fin.last)).unique h]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith only) (fn _)
 have eqn:(G.res n-2)*Scale.sum f=Scale.sum p+Scale.sum q:=by
  rw[←Scale.sum_mul _ lf,←Scale.sum_add lp lq]
  congr 1
  funext i
  unfold p q
  ring
 have ph:Legal (fun i=>p (high i)):=legal_fun fun _ _ a=>lp.map
  ((show Legal (@high n) from legalStep (·+1) (fun h=>pa h (po _)) (fun _ x=>x.succ)).map a)
 have ql:Legal (fun i=>q (low i)):=legal_fun fun _ _ a=>lq.map
  ((show Legal (@low n) from legalStep (·+1) (fun h=>pa h (po _)) (fun _ x=>x.castSucc)).map a)
 rw[eqn,sum_first p lp,sum_last q lq]
 refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_of_nonpos_left p₀)
  (add_le_of_nonpos_left q₀)) un).trans ?_
 have l:=legal_bin Scale.legal_add ph ql
 rw[←Scale.sum_add ph ql,←Scale.sum_mul _ l,←Scale.sum_mul _ lg]
 ·refine Scale.sum_mono (legal_bin Scale.legal_mul (legalK _) l)
   (legal_bin Scale.legal_mul (legalK _) lg) (fun i=> ?_)
  have h:x (high i)-1=G.res (hval i):=by
   unfold x
   rw[high_val]
   rw[hnatCast_add,hnatCast_one,Scale.res_add (mh mn i) G.mod_one,Scale.res_one,add_sub_cancel_right]
  unfold p q
  rw[h]
  unfold x
  rw[low_val]
  exact step i
end NSA.Dense
end
section
namespace HX.IsWeight
open NSA
variable {G:Scale}{kx:Sig G}{C:HX G kx} {A B:kx.Wire}
variable {w: ∀ {A},C.Zone A→G.R}
variable (hw:IsWeight (@w))
include hw
lemma ker_le (U:C.Zone A)(f:kx.Arr A B):w (U.ker f)≤w U:=
 (le_add_of_nonneg_right (hw.nonneg _)).trans (hw.grade U f)
lemma grade_whereIn (U:C.Zone A)(f:kx.Arr A B)(V:C.Zone B):
  w (U.whereIn f V)+w (U.image f⊔V)≤w U+w V:=by
 let g:=f.comp (Knobs.fst A B)-Knobs.snd A B
 have e:(U.prod V).image g=U.image f⊔V:=by
  apply Zone.ext;intro x
  rw[Zone.mem_image,Pin.exists_pair,Zone.mem_sup];simp only[g,Zone.mem_prod];simp
  constructor
  ·rintro ⟨a,b,⟨ha,hb⟩,rfl⟩
   exact ⟨_,Zone.mem_image.mpr ⟨a,ha,rfl⟩,_,V.neg_mem hb,(sub_eq_add_neg ..).symm⟩
  ·rintro ⟨y,hy,b,hb,rfl⟩;obtain ⟨a,ha,rfl⟩:=Zone.mem_image.mp hy
   exact ⟨_,_,⟨ha,V.neg_mem hb⟩,by simp⟩
 rw[←e,←hw.prod U V]
 refine le_trans (add_le_add ?_ le_rfl) (hw.grade _ g)
 exact hw.image_le _ (Knobs.fst A B)
lemma whereIn_le (U:C.Zone A)(f:kx.Arr A B)(V:C.Zone B):
  w (U.whereIn f V)≤w U+w V:=
 (le_add_of_nonneg_right (hw.nonneg _)).trans (hw.grade_whereIn U f V)
lemma submod (U V:C.Zone A):
  w (U⊓V)+w (U⊔V)≤w U+w V:=by
 have e:U⊓V=U.whereIn (Knobs.id A) V:=by apply Zone.ext;intro x;simp
 rw[e]
 have j:U.image (Knobs.id A)=U:=by apply Zone.ext;intro x;simp[Zone.mem_image]
 simpa only[j] using hw.grade_whereIn U (Knobs.id A) V
lemma inf_le (U V:C.Zone A):w (U⊓V)≤w U+w V:=
 (le_add_of_nonneg_right (hw.nonneg _)).trans (hw.submod U V)
lemma sup_le (U V:C.Zone A):w (U⊔V)≤w U+w V:=
 (le_add_of_nonneg_left (hw.nonneg _)).trans (hw.submod U V)
lemma image_zero {U:C.Zone A}(hu:w U=0)(f:kx.Arr A B):
  w (U.image f)=0:=(hw.nonneg _).antisymm' ((hw.image_le ..).trans_eq hu)
lemma ker_zero {U:C.Zone A}(hu:w U=0)(f:kx.Arr A B):
  w (U.ker f)=0:=(hw.nonneg _).antisymm' ((hw.ker_le ..).trans_eq hu)
lemma prod_zero {U:C.Zone A}{V:C.Zone B}(hu:w U=0)(hv:w V=0):
  w (U.prod V)=0:=by rw[hw.prod,hu,hv,add_zero]
lemma whereIn_zero {U:C.Zone A}{V:C.Zone B}(hu:w U=0)(hv:w V=0)
  (f:kx.Arr A B):w (U.whereIn f V)=0:=
 (hw.nonneg _).antisymm' ((hw.whereIn_le ..).trans_eq (by rw[hu,hv,add_zero]))
lemma inf_zero {U V:C.Zone A}(hu:w U=0)(hv:w V=0):w (U⊓V)=0:=
 (hw.nonneg _).antisymm' ((hw.inf_le ..).trans_eq (by rw[hu,hv,add_zero]))
lemma sup_zero {U V:C.Zone A}(hu:w U=0)(hv:w V=0):w (U⊔V)=0:=
 (hw.nonneg _).antisymm' ((hw.sup_le ..).trans_eq (by rw[hu,hv,add_zero]))
lemma pi_zero {I:NSA.Obj.{0}} [G.Small I]{W:I→kx.Wire}
  {U: ∀ i,C.Zone (W i)}(h: ∀ i,w (U i)=0)
  (hW:Legal W:=by solve_by_elim [legal_auto])(hU:Legal U:=by solve_by_elim [legal_auto]):
  w (Zone.pi U)=0:=by rw[hw.pi U hW hU];simp only[h,Scale.sum_const,mul_zero]
end HX.IsWeight
end
section
namespace HX
open NSA
variable {G:Scale}{kx:Sig G}{C:HX G kx}{s:Obs G} {I J K:NSA.Obj.{0}}
variable {A B D H:kx.Wire}
namespace Zone
variable {U V:C.Zone A}
def travel (U V:C.Zone A):G.R:=U.leak V+V.leak U
lemma legal_travel:Legal (@travel G kx C):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ c=> ?_
 have d:=(legal_leak (C:=C)).map ((a.reindex r).reindex u)
 exact (Scale.legal_add.map ((d.app (b.reindex u)).app c)).app ((d.app c).app (b.reindex u))
lemma travel_nonneg (U V:C.Zone A):0≤U.travel V:=add_nonneg (leak_nonneg ..) (leak_nonneg ..)
lemma travel_comm (U V:C.Zone A):U.travel V=V.travel U:=add_comm ..
@[simp] lemma travel_zero:U.travel V=0↔U=V:=by
 rw[travel,add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..),leak_eq_zero,
  leak_eq_zero,le_antisymm_iff.symm]
@[simp] lemma travel_self (U:C.Zone A):U.travel U=0:=travel_zero.mpr rfl
@[simp] lemma travel_bot (U:C.Zone A):U.travel ⊥ = U.dim:=by simp[travel]
lemma travel_sup (U V:C.Zone A):
  U.travel V=2*(U⊔V).dim-U.dim-V.dim:=by
 rw[travel,leak_eq,leak_eq,sup_comm V]
 ring
lemma travel_inf (U V:C.Zone A):
  U.travel V=U.dim+V.dim-2*(U⊓V).dim:=by
 rw[travel,leak,leak,inf_comm V]
 ring
lemma travel_triangle (U V W:C.Zone A):U.travel W≤U.travel V+V.travel W:=by
 unfold travel
 linarith[leak_triangle U V W,leak_triangle W V U]
lemma travel_sort (U V W Z:C.Zone A):
  (U⊓V).travel (W⊓Z)+(U⊔V).travel (W⊔Z)≤U.travel W+V.travel Z:=by
 simp only[travel_inf]
 rw[inf_inf_inf_comm U V W Z]
 have d:(U⊓W)⊔(V⊓Z)≤(U⊔V)⊓(W⊔Z):=
  sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
 linarith[dim_inf_add_sup U V,dim_inf_add_sup W Z,dim_inf_add_sup (U⊓W) (V⊓Z),dim_mono d]
lemma travel_prod (U:C.Zone A)(V:C.Zone B)(W:C.Zone A)(Z:C.Zone B):
  (U.prod V).travel (W.prod Z)=U.travel W+V.travel Z:=by
 simp only[travel,leak_prod]
 ring
end Zone
namespace Obj.Sub
variable {X Y:C.Obj}
variable {U V:X.Sub}
def travel (U V:X.Sub):G.R:=U.leak V+V.leak U
lemma legal_travel:Legal (@travel G kx C):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ c=> ?_
 have d:=(legal_leak (C:=C)).map ((a.reindex r).reindex u)
 exact (Scale.legal_add.map ((d.app (b.reindex u)).app c)).app ((d.app c).app (b.reindex u))
lemma travel_nonneg (U V:X.Sub):0≤U.travel V:=add_nonneg (leak_nonneg ..) (leak_nonneg ..)
lemma travel_comm (U V:X.Sub):U.travel V=V.travel U:=add_comm ..
@[simp] lemma travel_zero:U.travel V=0↔U=V:=by
 rw[travel,add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..),leak_eq_zero,
  leak_eq_zero,le_antisymm_iff.symm]
@[simp] lemma travel_self (U:X.Sub):U.travel U=0:=travel_zero.mpr rfl
@[simp] lemma travel_bot (U:X.Sub):U.travel ⊥ = U.dim:=by simp[travel]
lemma travel_sup (U V:X.Sub):
  U.travel V=2*(U⊔V).dim-U.dim-V.dim:=by
 rw[travel,leak_eq,leak_eq,sup_comm V]
 ring
lemma travel_inf (U V:X.Sub):
  U.travel V=U.dim+V.dim-2*(U⊓V).dim:=by
 rw[travel,leak,leak,inf_comm V]
 ring
lemma travel_triangle (U V W:X.Sub):U.travel W≤U.travel V+V.travel W:=by
 unfold travel
 linarith[leak_triangle U V W,leak_triangle W V U]
@[simp] lemma travel_zone (U V:X.Sub):
  U.zone.travel V.zone=U.travel V:=by rw[Zone.travel,leak_zone,leak_zone];rfl
lemma travel_sort (U V W Z:X.Sub):
  (U⊓V).travel (W⊓Z)+(U⊔V).travel (W⊔Z)≤U.travel W+V.travel Z:=by
 simpa only[←zone_inf,←zone_sup,travel_zone] using
  Zone.travel_sort U.zone V.zone W.zone Z.zone
lemma travel_prod (U:X.Sub)(V:Y.Sub)(W:X.Sub)(Z:Y.Sub):
  (U.prod V).travel (W.prod Z)=U.travel W+V.travel Z:=by
 simp only[travel,leak_prod]
 ring
@[simp] lemma travel_top (U:X.Sub):U.travel ⊤ = X.dim-U.dim:=by simp[travel]
lemma travel_of_le (h:U≤V):U.travel V=V.dim-U.dim:=by
 rw[travel_inf,inf_eq_left.mpr h]
 ring
lemma travel_inf_le (U V W Z:X.Sub):
  (U⊓V).travel (W⊓Z)≤U.travel W+V.travel Z:=
 (le_add_of_nonneg_right (travel_nonneg ..)).trans (travel_sort U V W Z)
lemma travel_sup_le (U V W Z:X.Sub):
  (U⊔V).travel (W⊔Z)≤U.travel W+V.travel Z:=
 (le_add_of_nonneg_left (travel_nonneg ..)).trans (travel_sort U V W Z)
end Obj.Sub
namespace Hom
variable {X Y:C.Obj}
lemma travel_image_le (f:(HX.Hom X Y)) (U V:X.Sub):
  (f.image U).travel (f.image V)≤U.travel V:=add_le_add (leak_image_le ..) (leak_image_le ..)
lemma travel_preimage_le (f:(HX.Hom X Y)) (U V:Y.Sub):
  (f.preimage U).travel (f.preimage V)≤U.travel V:=add_le_add (leak_preimage_le ..) (leak_preimage_le ..)
lemma Injective.travel_image {f:(HX.Hom X Y)}(h:f.Injective) (U V:X.Sub):
  (f.image U).travel (f.image V)=U.travel V:=by
 simp[Obj.Sub.travel,h.leak_image]
lemma Surjective.travel_preimage {f:(HX.Hom X Y)}(h:f.Surjective) (U V:Y.Sub):
  (f.preimage U).travel (f.preimage V)=U.travel V:=by
 simp[Obj.Sub.travel,h.leak_preimage]
end Hom
end HX
end
section
namespace Butterfly.Benes
open Equiv
open scoped Classical
section
variable {X:Type}
def toggle (z:X→Bool):Perm (X×Bool) where
 toFun x:=(x.1,x.2 ^^ z x.1)
 invFun x:=(x.1,x.2 ^^ z x.1)
 left_inv _:=Prod.ext rfl (by simp)
 right_inv _:=Prod.ext rfl (by simp)
lemma toggle_twice (z:X→Bool) (x):toggle z (toggle z x)=x:=
 (toggle z).left_inv _
variable [Fintype X]
lemma pairing (p:Perm (X×Bool)):
  ∃ l r:X→Bool,∀ x,(toggle r (p (toggle l x))).2=x.2:=by
 classical
 let U:=(Finset.univ:Finset Bool)
 let near (x:X):=U.image fun b=>(p (x,b)).1
 have hall (s:Finset X):s.card≤(s.biUnion near).card:=by
  have h:(s ×ˢ U).card≤(s.biUnion near ×ˢ U).card:=by
   refine Finset.card_le_card_of_injOn p ?_ p.injective.injOn
   rintro ⟨x,b⟩ hb
   obtain ⟨hx,_⟩:=Finset.mem_product.mp hb
   exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,
    Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩,Finset.mem_univ _⟩
  simp[U] at h
  omega
 obtain ⟨f,i,t⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
 let g:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp i)
 choose l _ m using fun x=>Finset.mem_image.mp (t x)
 let out x:=p (x,l x)
 have fst (x):(out x).1=g x:=m x
 let r (y):=(out (g.symm y)).2
 let core:=(toggle l).trans (p.trans (toggle r))
 have first (x):core (x,false)=(g x,false):=by
  change toggle r (p (x,false ^^ l x))=_
  rw[Bool.false_xor]
  change ((out x).1,(out x).2 ^^ r (out x).1)=_
  simp[r,fst]
 refine ⟨l,r,?_⟩
 change ∀ x,(core x).2=x.2
 rintro ⟨x,_|_⟩
 ·rw[first]
 cases h:(core (x,true)).2 with
 | true=>rfl
 | false=>
  let y:=(core (x,true)).1
  have:(x,true)=(g.symm y,false):=core.injective (by
   rw[first,apply_symm_apply];exact Prod.ext rfl h)
  exact Bool.noConfusion (congrArg Prod.snd this)
end
abbrev Box (n:ℕ):=Fin n→Bool
variable {n:ℕ}
def Layer (p:Perm (Box n)):Prop:=
 ∃ z:Box n,∀ x,p x=x∨p x=fun i=>z i ^^ x i
lemma of_agree (p:Perm (Box n))(i:Fin n)
  (e: ∀ x j,j≠i→p x j=x j):Layer p:=by
 refine ⟨fun j=>decide (j=i),fun x=> ?_⟩
 by_cases h:p x i=x i
 ·exact .inl (funext (fun j=>if a:j=i then by rw[a,h] else e _ _ a))
 ·right
  funext j
  by_cases g:j=i
  ·subst j
   simp
   revert h;cases p x i <;> cases x i <;> simp
  ·simp[g,e x j g]
def Tail (k:ℕ)(p:Perm (Box n)):Prop:= ∀ x i,k≤ i.val→p x i=x i
lemma peel (k:Fin n)(p:Perm (Box n))(h:Tail (k.val+1) p):
  ∃ l r,Layer l∧Layer r∧Tail k.val (r*p*l):=by
 let X:={j // j≠k}→Bool
 let e:Box n ≃ X×Bool:=(funSplitAt k Bool).trans (prodComm ..)
 let back (z:X→Bool):Perm (Box n):=e.symm.permCongr (toggle z)
 have work z x:e (back z x)=toggle z (e x):=e.apply_symm_apply _
 have agree z x j (a:j≠k):back z x j=x j:=
  congrFun (congrArg Prod.fst (work z x)) ⟨j,a⟩
 obtain ⟨l,r,b⟩:=pairing (e.permCongr p)
 refine ⟨back l,back r,of_agree _ _ (agree l),of_agree _ _ (agree r),fun x i hi=> ?_⟩
 change back r (p (back l x)) i=x i
 by_cases a:i=k
 ·subst i
  change (e (back r _)).2=(e x).2
  rw[work]
  exact b _
 ·rw[agree _ _ _ a,h _ _ (by omega),agree _ _ _ a]
lemma Layer.inv {p:Perm (Box n)}(a:Layer p):Layer p⁻¹:=by
 obtain ⟨z,g⟩:=a
 refine ⟨z,fun x=> ?_⟩
 specialize g (p⁻¹ x)
 rw[show p (p⁻¹ x)=x from p.apply_symm_apply x] at g
 rcases g with g | g
 ·exact .inl g.symm
 ·right
  funext i
  exact (by simp:p⁻¹ x i=(z i ^^ (z i ^^ p⁻¹ x i))).trans
   (congrArg (fun y=>z i ^^ y i) g.symm)
lemma path (k)(hk:k≤n)(p:Perm (Box n))(h:Tail k p):
  ∃ a:ℕ→Perm (Box n),a 0=1∧a (2*k)=p ∧
   ∀ j<2*k,∃ g,Layer g∧a (j+1)=g*a j:=by
 induction k generalizing p with
 | zero=>
  refine ⟨fun _=>1,rfl,?_,by simp⟩
  exact Equiv.ext fun x=>funext fun i=>(h x i (Nat.zero_le _)).symm
 | succ k ih=>
  obtain ⟨l,r,hl,hr,d⟩:=peel ⟨k,hk⟩ p h
  obtain ⟨a,b,e,w⟩:=ih (by omega) _ d
  refine ⟨fun j=>if j=0 then 1 else if j<2*(k+1) then a (j-1)*l⁻¹ else p,
   by simp,by simp,fun j hj=> ?_⟩
  dsimp only
  rw[ite_eq_right (show j+1≠0 by omega),ite_eq_left hj]
  by_cases z:j=0
  ·subst j;exact ⟨_,hl.inv,by rw[ite_eq_left (by omega),ite_eq_left rfl];simp[b]⟩
  rw[ite_eq_right z]
  split_ifs
  ·obtain ⟨g,s,t⟩:=w (j-1) (by omega)
   exact ⟨g,s,by rw[show j+1-1=j-1+1 by omega,t,mul_assoc]⟩
  ·exact ⟨_,hr.inv,by rw[show j-1=2*k by omega,e];simp⟩
end Butterfly.Benes
end
section
namespace Butterfly.Sorter
open Equiv
open scoped Classical
variable {A X R T:Type} [Finite A]
private lemma rotate {n i:ℕ}(h:i+1<n):
  finRotate n ⟨i,by omega⟩=⟨i+1,h⟩:=by
 cases n with
 | zero=>omega
 | succ n=>exact finRotate_of_lt (by omega)
lemma belts (tag:A→T):
  ∃ (σ:Perm A) (p:A→ℕ),(∀ a,p a≤Nat.card A)∧(∀ a,tag (σ a)=tag a) ∧
   ∀ s≥Nat.card A,∀ a b,tag a=tag b →
    (σ ^ (s-p a)) a=(σ ^ (s-p b)) b:=by
 let:=Fintype.ofFinite A
 let D (t):={a // tag a=t}
 let n t:=Fintype.card (D t)
 let e t:D t ≃ Fin (n t):=Fintype.equivFin _
 let σ:Perm A:=ofFiberEquiv (f:=tag) (g:=tag)
  fun t=>(e t).symm.permCongr (finRotate _)
 let p a:=(e (tag a) ⟨a,rfl⟩).val
 have hp (a):p a≤Nat.card A:=by
  rw[Nat.card_eq_fintype_card]
  exact (e _ ⟨a,rfl⟩).isLt.le.trans (Fintype.card_subtype_le _)
 have act (t a) (h:tag a=t):
   σ a=((e t).symm (finRotate _ (e t ⟨a,h⟩))).val:=by subst t;rfl
 have path (t) (z:0<n t) (i:ℕ) (h:i<n t):
   (σ ^ i) ((e t).symm ⟨0,z⟩).val=((e t).symm ⟨i,h⟩).val:=by
  induction i with
  | zero=>simp
  | succ i ih=>
   rw[pow_succ',Perm.mul_apply,ih (by omega),act t _ ((e t).symm ⟨i,by omega⟩).property]
   simp only[Subtype.coe_eta,apply_symm_apply,rotate h]
 refine ⟨σ,p,hp,fun a=>ofFiberEquiv_map _ a,fun s hs a b h=> ?_⟩
 have tag_pos:0<n (tag b):=Fin.pos (e _ ⟨b,rfl⟩)
 have run (t) (z:0<n t) (x) (g:tag x=t):
   (σ ^ s) ((e t).symm ⟨0,z⟩).val=(σ ^ (s-p x)) x:=by
  subst t
  conv_lhs=>rw[←Nat.sub_add_cancel (show p x≤ s from (hp x).trans hs)]
  rw[pow_add,Perm.mul_apply,path _ _ _ (e _ ⟨x,rfl⟩).isLt]
  simp[p]
 rw[←run _ tag_pos a h,←run _ tag_pos b rfl]
variable {m:ℕ}
private lemma sub (p:ℕ):
  ∃ σ:Perm (Fin m),∀ i,p≤ i.val→(σ i).val=i.val-p:=by
 let S:={i:Fin m // p≤ i.val}
 let f (i:S):Fin m:=⟨i.val.val-p,by omega⟩
 have:Function.Injective f:=by
  intro i j e
  have:i.val.val-p=j.val.val-p:=congrArg Fin.val e
  have:=i.property
  have:=j.property
  exact Subtype.ext (Fin.ext (by omega))
 exact (Perm.exists_extending_pair Subtype.val f Subtype.val_injective this).imp
  fun σ g i h=>congrArg Fin.val (g ⟨i,h⟩)
def pre (q:A→Perm (Fin m)):Perm (A×Fin m×R) where
 toFun x:=(x.1,q x.1 x.2.1,x.2.2)
 invFun x:=(x.1,(q x.1).symm x.2.1,x.2.2)
 left_inv _:=by simp
 right_inv _:=by simp
def dial (q:Fin m→Perm A):Perm (A×Fin m×R) where
 toFun x:=(q x.2.1 x.1,x.2)
 invFun x:=((q x.2.1).symm x.1,x.2)
 left_inv _:=by simp
 right_inv _:=by simp
lemma path (e:X ≃ A×Fin m×R)(tag:A→T)(d:ℕ)(h:m≤2^d):
  ∃ (π:Perm X) (q:ℕ→Perm X),
   (∀ x,(e (π x)).1=(e x).1)∧q 0=1 ∧
   (∀ k,∃ α:Perm A,(∀ a,tag (α a)=tag a) ∧ ∀ x,
    q (k+1) x=q k x ∨
     q (k+1) x=e.symm.permCongr (α.prodCongr (Equiv.refl _)) (q k x)) ∧
   ∀ x y,Nat.card A≤(e x).2.1.val →
    tag (e x).1=tag (e y).1→(e x).2.1=(e y).2.1 →
    (e (q d (π x))).1=(e (q d (π y))).1:=by
 obtain ⟨σ,p,b,t,w⟩:=belts tag
 choose u drop using fun a=>sub (m:=m) (p a)
 let π:=e.symm.permCongr (pre u)
 let q (k:ℕ):=e.symm.permCongr (dial fun i=>σ ^ (i.val % 2^k))
 have P x:e (π x)=((e x).1,u (e x).1 (e x).2.1,(e x).2.2):=e.apply_symm_apply _
 have Q k x:e (q k x)=((σ ^ ((e x).2.1.val % 2^k)) (e x).1,(e x).2):=
  e.apply_symm_apply _
 refine ⟨π,q,fun x=>by rw[P],Equiv.ext (fun x=>e.injective (by simp[Q,Nat.mod_one])),fun k=> ?_,?_⟩
 ·have T n a:tag ((σ ^ n) a)=tag a:=by
   induction n with
   | zero=>simp
   | succ n ih=>rw[pow_succ',Perm.mul_apply,t,ih]
  refine ⟨_,T (2^k),fun x=> ?_⟩
  rcases Nat.mod_two_eq_zero_or_one ((e x).2.1.val/2^k) with b|b
  ·left
   exact e.injective (by rw[Q,Q,pow_succ,Nat.mod_mul,b,Nat.mul_zero,Nat.add_zero])
  ·right
   change _=e.symm ((σ ^ (2^k:ℕ)) (e (q k x)).1,(e (q k x)).2)
   apply e.injective
   rw[apply_symm_apply,Q,Q,pow_succ,Nat.mod_mul,b,Nat.mul_one,Nat.add_comm _ (2^k),
    pow_add,Perm.mul_apply]
 ·have endpt x (g:Nat.card A≤(e x).2.1.val):
    (e (q d (π x))).1=(σ ^ ((e x).2.1.val-p (e x).1)) (e x).1:=by
   rw[Q,Nat.mod_eq_of_lt ((e (π x)).2.1.isLt.trans_le h),P]
   simpa using congrArg (fun k=>(σ ^ k) (e x).1)
    (drop _ _ ((b (e x).1).trans g))
  intro x y g a z
  rw[endpt x g,endpt y (by rwa[←z]),←z]
  exact w _ g _ _ a
end Butterfly.Sorter
end
section
namespace Square
open NSA Growth HX
open OAI.NumberTheory.RankCircuits.HX.Obj NSA.Transfer.Prog
namespace Plates
variable {plain:Bool}(z:Plates plain)
set_option maxHeartbeats 1250000 in
lemma cold_balance {I:NSA.Obj.{0}} [z.G.Small I]
  (dim: ∀ {x},z.Width x→(z.V x).dim=z.unit*z.G.res x)
  (band: ∀ {s t x},z.Live s→t≤ s→z.Width x →
   (z.res s t).comp (z.ev s x)=z.ev t x)
  (inc: ∀ {s x y},z.Live s→z.Width x→z.Width y→x≤y →
   (z.ev s y).comp (z.vx x y 1)=z.ev s x)
  (balanced: ∀ {x}{s:I→Slot},z.Width x→Legal s→(∀ i,z.Live (s i)) →
   (∀ i j,i≠j→(s i).Apart (s j)) →
   z.G.res x=Scale.sum (fun i=>z.G.res (s i).mu) →
   (Hom.pi (fun i=>z.ev (s i) x)).Surjective)
  {x}{s:I→Slot}(hx:z.Width x)(leg:Legal s)(live: ∀ i,z.Live (s i))
  (apart: ∀ i j,i≠j→(s i).Apart (s j)):
  (Hom.pi (fun i=>z.ev (s i) x)).range.dim =
   z.unit*min (z.G.res x) (Scale.sum (fun i=>z.G.res (s i).mu)):=by
 have lx {u:I→Slot} (hu:Legal u):Legal (fun i=>z.X (u i)):=
  legal_fun fun _ _ h=>z.toSheets.legal_X.map (hu.map h)
 have leval {u:I→Slot} (hu:Legal u) (w:(fixed Real)):Legal (fun i=>z.ev (u i) w):=
  legal_fun fun J _ h=>Plot.app (z.legal_ev.map (hu.map h)) (legal_auto w J)
 have dG:z.d≤z.G:=by
  have m:=Scale.le_def.mp (le_refl z.d)
  exact (Scale.le_def.mpr ((Grow.of_abs_le (m.trans_much z.gaps_d.2).abs_lt.le).trans
   z.on_r.2)).trans z.rG.le
 have nn {a} (b:z.Width a):0≤z.G.res a:=by
  rw[←z.G.res_zero]
  exact (Scale.res_le_iff z.G.mod_zero (b.2.mono dG)).mpr (AlmostLE.of_le b.1)
 have lm {t:I→Slot} (lt:Legal t) (h: ∀ i,z.Live (t i)):
   Legal (fun i=>z.G.res (t i).mu):=
  Scale.legal_res_of_mod (legal_fun fun _ _ a=>
   Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t (lt.map a))
    (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand (lt.map a))))
   (fun i=>(h i).mu.2.mono dG)
 have volume {t:I→Slot} (lt:Legal t) (h: ∀ i,z.Live (t i)):
   (OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun i=>z.X (t i))).dim=z.unit*Scale.sum (fun i=>z.G.res (t i).mu):=by
  rw[dim_pi (fun i=>z.X (t i)) (lx lt),←Scale.sum_mul _ (lm lt h)]
  exact congrArg Scale.sum (funext (fun i=>dim (h i).mu))
 have n:=Scale.sum_nonneg (lm leg live) (fun i=>nn (live i).mu)
 rcases le_or_gt (z.G.res x) 0 with w|w
 ·have e:=w.antisymm (nn hx)
  rw[min_eq_left (w.trans n),←dim hx]
  apply le_antisymm (Hom.rank_le_left _)
  rw[dim hx,e,mul_zero]
  exact Sub.dim_nonneg _
 rcases le_total (Scale.sum (fun i=>z.G.res (s i).mu)) (z.G.res x) with k|k
 ·obtain ⟨c,nc,vc,e⟩: ∃ c:z.G.R,0≤c∧c≤1 ∧
    c*z.G.res x=Scale.sum (fun i=>z.G.res (s i).mu):=
   ⟨_,div_nonneg n w.le,(div_le_one w).mpr k,div_mul_cancel₀ _ w.ne'⟩
  let y:=c.val*x
  have p:0≤y:=mul_nonneg (show 0≤c.val from nc) hx.1
  have hy:z.Width y:=⟨p,hx.2.of_between p (mul_le_of_le_one_left hx.1 vc)⟩
  have l:y≤x:=mul_le_of_le_one_left hx.1 vc
  have j:=balanced hy leg live apart (by
   unfold y;rw[Scale.res_mul c.mod (hx.2.mono dG),Scale.res_val,e])
  rw[min_eq_right k,←volume leg live]
  refine le_antisymm (Hom.rank_le_right _) ((Hom.surjective_iff_dim_le_rank).mp ?_)
  have r:(Hom.pi (fun i=>z.ev (s i) x)).comp (z.vx y x 1)=Hom.pi (fun i=>z.ev (s i) y):=by
   apply Hom.ext;intro a;apply El.pi_ext;intro i
   rw[Hom.comp_apply,Hom.eval_pi (hA:=lx leg) (hf:=leval leg x),Hom.eval_pi (hA:=lx leg) (hf:=leval leg y),←Hom.comp_apply,inc (live i) hy hx l]
  rw[←r] at j
  intro _ a
  obtain ⟨b,rfl⟩:=j a
  exact ⟨_,(Hom.comp_apply ..).symm⟩
 have u:=w.trans_le k
 obtain ⟨c,nc,vc,e⟩: ∃ c:z.G.R,0<c∧c≤1 ∧
   c*Scale.sum (fun i=>z.G.res (s i).mu)=z.G.res x:=
  ⟨_,div_pos w u,(div_le_one u).mpr k,div_mul_cancel₀ _ u.ne'⟩
 let t (i):=Slot.mk (s i).I (c.val*(s i).t) (mul_pos (show 0<c.val from nc) (s i).t_pos) (s i).b_le
 have l (i):t i≤ s i:=by
  simp[t,Slot.le_def,HB.subset]
  exact mul_le_of_le_one_left (s i).t_pos.le vc
 have lt:Legal t:=by
  refine legal_fun fun W _ a=> ?_
  have j:=leg.map a
  unfold t Slot.mk Slot.mkCore
  exact plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _
    (plot_push _ _ (legal_all empty W) (Lift.plot_map Stamp.toBand j))
    (Lift.plot_map₂ (· * ·) (legal_all c.val W) (Lift.plot_map Stamp.t j))))
 have h (i):=(live i).mono (l i)
 have v:z.G.res x=Scale.sum (fun i=>z.G.res (t i).mu):=by
  rw[←e,←Scale.sum_mul _ (lm leg live)]
  apply congrArg Scale.sum;funext i
  rw[show (t i).mu=c.val*(s i).mu by simp[t,Slot.mu,Slot.ell,mul_assoc],
   Scale.res_mul c.mod ((live i).mu.2.mono dG),Scale.res_val]
 have j:=(balanced hx lt h (by simpa[Slot.Apart,t] using apart) v).bijective
  (by rw[dim hx,volume lt h,v])
 rw[min_eq_left k,←dim hx]
 refine le_antisymm (Hom.rank_le_left _) (Hom.injective_iff_dim_le_rank.mp ?_)
 have lr:Legal (fun i=>z.res (s i) (t i)):=
  legal_fun fun _ _ h=>Plot.app (z.legal_res.map (leg.map h)) (lt.map h)
 have r:(Hom.block (fun i=>z.res (s i) (t i))).comp (Hom.pi (fun i=>z.ev (s i) x)) =
   Hom.pi (fun i=>z.ev (t i) x):=by
  apply Hom.ext;intro a;apply El.pi_ext;intro i
  rw[Hom.comp_apply,Hom.eval_block (hA:=lx leg) (hB:=lx lt) (hg:=lr),Hom.eval_pi (hA:=lx leg) (hf:=leval leg x),Hom.eval_pi (hA:=lx lt) (hf:=leval lt x),←Hom.comp_apply,band (live i) (l i) hx]
 rw[←r] at j
 intro _ _ _ f
 exact j.1 (by rw[Hom.comp_apply,Hom.comp_apply,f])
end Plates
end Square
end
section
namespace Square
open NSA Growth HX
open ScaleSeq NF Filter NSA.ShelfModel NSA.Transfer
open Real NumberField Module
private lemma trunc_entry {K:Type} [Field K] [NumberField K](k:Kit K)
  (p:Nat.Primes) (n d:ℕ){x:K}(hx:IsIntegral ℤ x):
  ∃ a b:K,IsIntegral ℤ a∧IsIntegral ℤ b ∧
   house a≤log (finrank ℚ K)+k.cost+((n:ℝ)+d)*log p.val ∧
   a+(p.val:K)^n*((p.val:K)^d*b)=x:=by
 obtain ⟨a,e,h⟩:=SQ.trunc_lift K k (pow_pos p.property.pos (n+d))
  (SQ.trunc K _ ⟨x,hx⟩)
 obtain ⟨b,hb,eq⟩:=SQ.agrees_quo K e.symm
 rw[Nat.cast_pow,Real.log_pow,Nat.cast_add] at h
 refine ⟨a,b,a.2,hb,h,?_⟩
 rw[Nat.cast_pow,pow_add,mul_assoc] at eq
 rw[←eq,add_sub_cancel]
 rfl
namespace Params
variable (z:Params)
def fieldCost:=hlog z.k.dg+z.k.kitCost z.kit
def peelCost (p:HPrime)(d:(fixed ℕ)):=
 (hlog (hcard z.L)+(z.fieldCost+((z.n:(fixed ℝ))+d)*p.log))/z.n
abbrev liftPow (p:HPrime)(e:(fixed ℕ))(A:z.branch):=
 z.vert (z.powMat p e)*A
set_option maxHeartbeats 550000 in
lemma ok_liftPow (p d) {A}(h:z.OkB A):z.OkB (z.liftPow p d A):=by
 intro σ
 have eq:z.liftPow p d A σ=z.powMat p d*A σ:=by
  let B:=z.vert (z.powMat p d)
  obtain ⟨j,K,L,X,Y,g,l,u,v,w⟩:=FlightRep.getB z B A
  obtain ⟨r,s,t⟩:=(rep_Gal g).exists_rep σ
  have e:=(rep_Gal g).reidx r
  have m:=(rep_mat g l l).reidx r
  have b:=rep_ieval e m (u.reidx r) t
  change Rep _ (z.vert (z.powMat p d) σ) _ at b
  rw[z.vert_apply] at b
  exact (rep_ieval e m ((FlightRep.mulB g l u v z.finite.out w).reidx r) t).unique
   (rep_mmul (g.reidx r) (l.reidx r) (l.reidx r) (l.reidx r)
    b (rep_ieval e m (v.reidx r) t) z.finite.out (fun i=>w (r i)))
 rw[eq]
 exact (z.ok_powMat p d).mul (h σ)
def Peels (p:HPrime)(d:(fixed ℕ)) (A B:z.branch):=
 (∃ F,z.OkB F∧B=z.liftPow p d F) ∧
 ∃ C,z.OkB C∧z.htB C≤z.peelCost p d∧A=C+z.liftPow p z.n B
private lemma peelRows (fld:StationField)(kit:Kit fld.K)(L:Type)(p:Nat.Primes)
  (n d:ℕ)(A:FlightRep.Row fld L)(f:Finite L)
  (h:∀ σ i j,IsIntegral ℤ (A σ i j))(ne:Nonempty L)(hn:0<n):
  letI:=f
  letI:=Fintype.ofFinite L
  letI:=Classical.typeDecidableEq L
  let P (e:ℕ):FlightRep.Row fld L:=fun _=>((↑(p.val^e):fld.K)• (1:Matrix L L fld.K))
  let ok (x:FlightRep.Row fld L):=∀ σ i j,IsIntegral ℤ (x σ i j)
  ∃ B,(∃ F,ok F∧B=P d*F) ∧ ∃ C,ok C ∧
   (⨆ σ,rowHt (C σ))/(n:ℝ)≤(log (Nat.card L)+
    (log (finrank ℚ fld.K)+kit.cost+((n:ℝ)+d)*log p.val))/n∧A=C+P n*B:=by
 classical
 letI:=f
 letI:=ne
 letI:=Fintype.ofFinite L
 dsimp only
 let C:=log (finrank ℚ fld.K)+kit.cost+((n:ℝ)+d)*log p.val
 choose a b ia ib small e using fun σ i j=>trunc_entry kit p n d (h σ i j)
 let Y σ:=Matrix.of (b σ)
 refine ⟨_,⟨Y,ib,rfl⟩,fun σ=>Matrix.of (a σ),ia,?_,?_⟩
 ·apply div_le_div_of_nonneg_right _ (by positivity)
  refine ciSup_le (fun σ=> ?_)
  have c₀:0≤C:=
   (house_nonneg _).trans (small σ (Classical.arbitrary L) (Classical.arbitrary L))
  have pos:(1:ℝ)≤Nat.card L:=by exact_mod_cast Nat.card_pos
  refine rowHt_le.mpr ⟨add_nonneg (log_nonneg pos) c₀,?_⟩
  intro τ i
  rw[exp_add,exp_log (by linarith),Nat.card_eq_fintype_card]
  apply le_trans (Finset.sum_le_sum (fun j _=>(house_le.mp (small σ i j)).2 τ))
  simp
 ·funext σ
  ext i j
  simpa[Pi.mul_apply,Matrix.smul_mul,Y] using (e σ i j).symm
open FlightRep NSA.Lift NSA.Pin21
private def pok {k:StationField}{L:Type}(A:Row k L):=∀ σ i j,IsIntegral ℤ (A σ i j)
private def pe {k:StationField}{L:Type}(f:Finite L)(n:ℕ)(c:ℝ) (D N A B:Row k L):=
 letI:=f
 letI:=Fintype.ofFinite L
 (∃ F,pok F∧B=D*F) ∧ ∃ C,pok C∧(⨆ σ,rowHt (C σ))/(n:ℝ)≤c∧A=C+N*B
private lemma chain {X:Type}{ok:X→Prop}{p:X→X→Prop}
  (step: ∀ x,ok x → ∃ y,p x y∧ok y)
  {x}(h:ok x): ∃ f:ℕ→X,f 0=x ∧ ∀ i,p (f i) (f (i+1)):=by
 choose g e v using fun x:{x // ok x}=>step x x.2
 let f:ℕ→{x // ok x}:=Nat.rec ⟨x,h⟩ fun _ y=>⟨g y,v y⟩
 exact ⟨fun i=>(f i).val,rfl,fun i=>e (f i)⟩
section
variable {z:Params}{j:Stage}{k:Sample→StationField}{L:Sample→Type}
 {A B:z.branch} {x y:∀ i,Row (k i) (L i)}
 (g:Rep j z.k k)(l:Rep j z.L L)
include g l
private lemma pOK (u:Rep j A x):Tr j (z.OkB A) (fun i=>pok (x i)):=
 tr_all _ _ (fun σ=>z.OK (A σ)) (fun i σ=>Integral (x i σ)) (rep_Gal g)
  (fun _ r _ w=>rep_OK (g.reidx r) (l.reidx r) (l.reidx r)
   (rep_ieval ((rep_Gal g).reidx r) ((rep_mat g l l).reidx r) (u.reidx r) w))
variable {p:HPrime}{d:Hy ℕ}{n:Sample→ℕ}{c:Sample→ℝ}
  {D N:∀ i,Row (k i) (L i)}(f:∀i,Finite (L i))
  (m:Rep j z.n n)(b:Rep j (z.peelCost p d) c)
  (a:Rep j (z.vert (z.powMat p d)) D)(t:Rep j (z.vert (z.powMat p z.n)) N)
include f m b a t
set_option maxHeartbeats 515000 in
private lemma pStep (u:Rep j A x)(v:Rep j B y):
  Tr j (z.Peels p d A B) (fun i=>pe (f i) (n i) (c i) (D i) (N i) (x i) (y i)):=by
 have R:=rep_arr (rep_Gal g) (rep_mat g l l)
 unfold Peels pe
 refine tr_and _ _ _ _ ?_ ?_
 ·refine tr_ex _ _ _ _ R ?_
  intro F r X h
  have G:=g.reidx r
  have U:=l.reidx r
  exact tr_and _ _ _ _ (pOK G U h) ((v.reidx r).eq_iff
   (mulB G U (a.reidx r) h z.finite.out (fun i=>f (r i))))
 ·refine tr_ex _ _ _ _ R ?_
  intro C r X h
  have G:=g.reidx r
  have U:=l.reidx r
  exact tr_and _ _ _ _ (pOK G U h) (tr_and _ _ _ _
   (ple (pd (rep_heightAll G U h) (phnat (m.reidx r))) (b.reidx r))
   ((u.reidx r).eq_iff (addB G U h (mulB G U (t.reidx r) (v.reidx r)
    z.finite.out (fun i=>f (r i))))))
private lemma pEx (u:Rep j A x):
  Tr j (∃ B,z.Peels p d A B) (fun i=>∃ Y,pe (f i) (n i) (c i) (D i) (N i) (x i) Y):=
 tr_ex _ _ _ _ (rep_arr (rep_Gal g) (rep_mat g l l)) (fun _ r _ v=>
  pStep (g.reidx r) (l.reidx r) (fun i=>f (r i)) (m.reidx r) (b.reidx r)
   (a.reidx r) (t.reidx r) (u.reidx r) v)
set_option maxHeartbeats 700000 in
private lemma pLoop (u:Rep j A x)(h:z.OkB A)
  (step:∀ X,z.OkB X→∃ Y,z.Peels p d X Y∧z.OkB Y):
  ∃ F:Arr (fixed ℕ) z.branch,F 0=A ∧ ∀ i,z.Peels p d (F i) (F (i+1)):=by
 have R:=rep_arr (rep_Gal g) (rep_mat g l l)
 let P i:=pe (f i) (n i) (c i) (D i) (N i)
 have go:∀ᶠ i in base j,∀ X,pok X→∃ Y,P i X Y∧pok Y:=by
  refine (tr_all _ _ _ (fun i X=>pok X→∃ Y,P i X Y∧pok Y) R ?_).mp step
  intro X r U v
  have G:=g.reidx r
  have H:=l.reidx r
  refine tr_arrow _ _ _ _ (pOK G H v) (tr_ex _ _ _ _ (R.reidx r) ?_)
  intro Y s V w
  exact tr_and _ _ _ _ (pStep (G.reidx s) (H.reidx s) (fun i=>f (r (s i)))
   ((m.reidx r).reidx s) ((b.reidx r).reidx s) ((a.reidx r).reidx s)
   ((t.reidx r).reidx s) (v.reidx s) w) (pOK (G.reidx s) (H.reidx s) w)
 refine (tr_ex _ _ _ (fun i F=>F 0=x i ∧ ∀ u,P i (F u) (F (u+1)))
  (rep_arr (rep_std j ℕ) R) ?_).mpr ?_
 ·intro F r U v
  have I:=rep_std r.stage ℕ
  have T:=R.reidx r
  refine tr_and _ _ _ _ ((rep_ieval I T v (pz _)).eq_iff (u.reidx r))
   (tr_all _ _ _ _ I ?_)
  intro i s J w
  have J':=I.reidx s
  have T':=T.reidx s
  have v':=v.reidx s
  exact pStep ((g.reidx r).reidx s) ((l.reidx r).reidx s) (fun i=>f (r (s i)))
   ((m.reidx r).reidx s) ((b.reidx r).reidx s) ((a.reidx r).reidx s)
   ((t.reidx r).reidx s) (rep_ieval J' T' v' w) (rep_ieval J' T' v' (pa w (po _)))
 ·filter_upwards [go,(pOK g l u).mp h] with i hi v
  exact chain hi v
end
set_option maxHeartbeats 530000 in
private lemma pRows {z:Params}{p:HPrime}{d:Hy ℕ}{A:z.branch}{j:Stage}
  {k:Sample→StationField}{L:Sample→Type}{K:∀i,Kit (k i).K}{P:Sample→Nat.Primes}
  {n r:Sample→ℕ}{x:∀i,Row (k i) (L i)}
  (g:Rep j z.k k)(hK:Rep j z.kit K)(l:Rep j z.L L)(q':Rep j p P)
  (m:Rep j z.n n)(e:Rep j d r)(u:Rep j A x)
  (f:∀i,Finite (L i))(h:z.OkB A):∃ B,z.Peels p d A B:=by
 have q:=rep_map (fun a:Nat.Primes=>a.val) q'
 have W:=rep_matrixOne g l
 have a:=rep_iconst (rep_Gal g) (rep_mat g l l)
  (rep_matrixSMul g l l (rep_nn g (ppow q e)) W)
 have t:=rep_iconst (rep_Gal g) (rep_mat g l l)
  (rep_matrixSMul g l l (rep_nn g (ppow q m)) W)
 change Rep j (z.vert (z.natMat (p.nat^d))) _ at a
 change Rep j (z.vert (z.natMat (p.nat^z.n))) _ at t
 rw[←powMat_ofNat] at a t
 have M:=phnat (α:=ℝ) m
 have b:=pd (pa (rep_map Real.log (phnat (rep_hcard l))) (pa
  (pa (rep_map Real.log (rep_map (fun K:StationField=>(finrank ℚ K.K:ℝ)) g)) (rep_kitCost g hK))
  (pm (pa M (phnat e)) (rep_map Real.log (phnat q))))) M
 apply (pEx (z:=z) (p:=p) (d:=d) g l f m b a t u).mpr
 filter_upwards [(pOK g l u).mp h,(tr_nonempty _ _ l).mp (inferInstance:Nonempty z.L),
  (plt (pz j) m).mp z.n_pos] with i hi ne hn
 exact peelRows (k i) (K i) (L i) (P i) (n i) (r i) (x i) (f i) hi ne hn
set_option maxHeartbeats 650000 in
set_option maxRecDepth 4096 in
lemma peel_step (p d) {A}(h:z.OkB A): ∃ B,z.Peels p d A B:=by
 classical
 let C:=ad (ad (ad (ad (ad (ad (ad start z.k) z.kit) z.L) p) z.n) d) A
 obtain ⟨j,s,w⟩:=((ask C (HFinite z.L)).keep z.finite).ok
 exact pRows (z:=z) (p:=p) (d:=d) w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2
  w.1.1.1.2 w.1.1.2 w.1.2 w.2 (fun i=>(s i).2) h
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
lemma peel_chain (p d) {A}(h:z.OkB A):
  ∃ f:(Arr (fixed ℕ) z.branch),f 0=A ∧ ∀ i,z.Peels p d (f i) (f (i+1)):=by
 have step: ∀ X,z.OkB X → ∃ Y,z.Peels p d X Y∧z.OkB Y:=by
  intro X hx
  obtain ⟨Y,hy⟩:=z.peel_step p d hx
  refine ⟨Y,hy,?_⟩
  obtain ⟨F,hf,rfl⟩:=hy.1
  exact z.ok_liftPow p d hf
 let C:=ad (ad (ad (ad (ad (ad (ad start z.k) z.L) z.n)
  (z.vert (z.powMat p d))) (z.vert (z.powMat p z.n))) (z.peelCost p d)) A
 obtain ⟨j,s,w⟩:=((ask C (HFinite z.L)).keep z.finite).ok
 exact pLoop w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 (fun i=>(s i).2)
  w.1.1.1.1.2 w.1.2 w.1.1.1.2 w.1.1.2 w.2 h step
end Params
lemma Plates.cheap_peel (z:Plates true) [Rooted z] {p d}(hp:z.Has p)
  (hd:z.d.Mod (z.load (d:(fixed ℕ)))) {A}(a:z.OkB A)
  (h:z.htB A≤z.peelCost p d):z.CheapB A:=by
 unfold Params.peelCost Params.fieldCost at h
 rw[Params.load,hintCast_hnatCast] at hd
 have u:=z.gaps_d.1.le
 have v:1≤(z.n:Hy ℝ):=by
  obtain ⟨j,N,t⟩:=exists_rep_hy z.n
  apply (ple (po j) (phnat t)).mpr
  filter_upwards [(plt (pz _) t).mp z.n_pos] with i hi
  exact_mod_cast (show 1≤N i from hi)
 have q:=z.on_n.1
 have l:z.d.Mod (hlog (hcard z.L)/(z.n:Hy ℝ)):=by
  apply z.d.mod_one.entry24
  rw[abs_div,abs_of_pos q,div_le_one q]
  exact (Much.abs_lt (Rooted.lanes (z:=z))).le.trans (abs_of_pos q).le
 apply Scale.Mod.of_between _ (z.priceB_nonneg _) ((z.priceB_le a).trans h)
 rw[add_div,add_div,mul_div_right_comm,add_div (z.n:Hy ℝ),div_self q.ne',
  div_eq_mul_inv (hlog z.k.dg+_)]
 exact l.add ((((z.fits.log_dg.add z.fits.kit).mono u).mul
  (z.d.mod_one.of_between (inv_pos.mpr q).le (inv_le_one_of_one_le₀ v))).add
   ((z.d.mod_one.add hd).mul ((z.log_mod p hp).mono u)))
end Square
end
section
namespace ScaleSeq
open NSA Growth Filter NSA.Lift NSA.ShelfModel NSA.Transfer
private lemma gl {a b:Hy ℝ}(p:0≤a)(h:a≤b):Grow 2 a b:=
 Grow.of_abs_le ((abs_of_nonneg p).le.trans (h.trans (le_abs_self b)))
private lemma gl2 {a b:Hy ℝ}(p:0≤a)(q:0≤b)(h:a≤2*b):Grow 2 a b:=
 ⟨1,by rw[pow_one,abs_of_nonneg p,abs_of_nonneg q,abs_of_pos zero_lt_two,max_self];exact h⟩
private lemma g2 {a b:Hy ℝ}(p:0<a)(h:Much b 1 a):2≤a:=by
 have w:Grow b 2 1:=Grow.weaken (Grow.base_of_le le_rfl)
 exact (le_abs_self _).trans ((w.trans_much h).abs_lt.le.trans (abs_of_pos p).le)
private lemma ep (x:Hy ℝ):0<hexp x:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 exact (plt (pz j) (rep_map Real.exp h)).mpr (Eventually.of_forall fun _=>Real.exp_pos _)
private lemma lg (x:Hy ℝ):hlog (hexp x)=x:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 exact ((rep_map Real.log (rep_map Real.exp h)).eq_iff h).mpr
  (Eventually.of_forall fun _=>Real.log_exp _)
private lemma glog {a b:Hy ℝ}(p:0<a)(q:0<b)
  (u:Much 2 1 b)(r:Grow 2 a b):hlog a≤2*hlog b:=by
 obtain ⟨n,l⟩:=r
 rw[abs_of_pos p,abs_of_pos q,abs_of_pos zero_lt_two,max_self] at l
 have k:Grow 2 ((2:Hy ℝ)^n) 1:=by simpa using
  (Grow.base_of_le (x:=(2:Hy ℝ)) (y:=2) le_rfl).pow n
 have d:=(k.trans_much u).abs_lt
 rw[abs_of_pos q] at d
 have w:=l.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans d.le) q.le)
 obtain ⟨j,A,B,i,t⟩:=pair_rep_hy a b
 apply (ple (rep_map Real.log i) (pm (rep_std j (2:ℝ)) (rep_map Real.log t))).mpr
 filter_upwards [(plt (pz _) i).mp p,(plt (pz _) t).mp q,(ple i (pm t t)).mp w] with m x y z
 simpa only[Real.log_mul y.ne' y.ne',two_mul] using Real.log_le_log x z
variable {x y:(fixed ℝ)}
private lemma step (h:Grow 2 x (hexp y))(k:Grow 2 (hexp y) x)(p:0<x)
  (q:0<y)(w:Much 2 1 y):
  (Grow 2 (hlog x) y)∧(Grow 2 y (hlog x))∧0<hlog x:=by
 have m:Much 2 1 (hexp y):=fun e=>hexp_fast y q w (Grow.weaken e)
 have l:=glog (ep y) p (m.trans_grow k) k
 have r:=glog p (ep y) m h
 rw[lg] at l r
 have a:0<hlog x:=by linarith
 exact ⟨gl2 a.le q.le r,gl2 q.le a.le l,a⟩
lemma log_horizon:(Grow 2 (hlog horizonH) logHorizonCore) ∧
  (Grow 2 logHorizonCore (hlog horizonH))∧0<hlog horizonH:=by
 have p:=logHorizonCore_pos
 have w:Much 2 1 logHorizonCore:=fun e=>Slack_horizon_gap (i:=1) (by decide) (Grow.weaken e)
 obtain ⟨l,r⟩:=horizonH_bounds
 have a:=ep logHorizonCore
 have b:=a.trans_le l
 exact step ((gl b.le r).trans ((Grow.refl _).add (Much.grow
  (show Much 2 1 (hexp logHorizonCore) from fun e=>hexp_fast _ p w (Grow.weaken e)))))
  (gl a.le l) b p w
lemma log2_horizon:
  (Grow 2 (hlog (hlog horizonH)) (Qbits 510000000:(fixed ℝ))) ∧
  (Grow 2 (Qbits 510000000:(fixed ℝ)) (hlog (hlog horizonH))) ∧
  0<hlog (hlog horizonH):=by
 have h:=log_horizon
 unfold logHorizonCore at h
 have q:=logQ_large 510000000
 have p:=mul_pos (by norm_num:(0:Hy ℝ)<57/100000) q.1
 have a:Grow 2 (hlog (Q 510000000)) (57/100000*hlog (Q 510000000)):=by
  refine ⟨11,?_⟩
  rw[abs_of_pos q.1,abs_of_pos p,abs_of_pos zero_lt_two,max_self]
  linarith only [q.1]
 have t:=step h.1 h.2.1 h.2.2 p (q.2.1.trans_grow a)
 have c:=Qbits_cmp 510000000
 exact ⟨t.1.trans (gl p.le ((mul_le_of_le_one_left q.1.le (by norm_num)).trans c.1)),
  (gl2 (trop_hnatCast _) q.1.le c.2).trans (a.trans t.2.1),t.2.2⟩
lemma log3_horizon:
  (Grow 2 (idx:(fixed ℝ)) (hlog (hlog (hlog horizonH)))) ∧
  (Grow (idx:(fixed ℝ)) (hlog (hlog (hlog horizonH))) 1) ∧
  0<hlog (hlog (hlog horizonH)):=by
 have h:=log2_horizon
 have et (n:Hy ℕ):hexp ((n:Hy ℝ)*hlog 2)=((2^n:Hy ℕ):Hy ℝ):=by
  obtain ⟨j,a,q⟩:=exists_rep_hy n
  apply ((rep_map Real.exp (pm (phnat (α:=ℝ) q) (rep_map Real.log (rep_std j (2:ℝ))))).eq_iff
   (phnat (α:=ℝ) (ppow (rep_std j (2:ℕ)) q))).mpr
  refine Eventually.of_forall fun i=> ?_
  rw[Real.exp_nat_mul,Real.exp_log (by norm_num)]
  norm_cast
 have ex (i:ℕ):hexp ((idx:Hy ℝ)^(i+1)*hlog 2)=Qbits i:=by
  rw[←hnatCast_pow];exact et _
 have hi:=idx_growth
 have p:=hi.1
 have b:=g2 p hi.2.1
 have z (i:ℕ):Grow 2 (idx:Hy ℝ) ((idx:Hy ℝ)^(i+1)*hlog 2) ∧
   Grow (idx:Hy ℝ) ((idx:Hy ℝ)^(i+1)*hlog 2) 1∧0<(idx:Hy ℝ)^(i+1)*hlog 2:=by
  have u:=pow_pos p (i+1)
  have v:=mul_pos u (lt_of_lt_of_le (by norm_num:(0:Hy ℝ)<1/2) hlog_two.1)
  have r:=le_self_pow₀ (one_le_two.trans b) (Nat.succ_ne_zero i)
  refine ⟨gl2 p.le v.le (r.trans ?_),(gl v.le (mul_le_of_le_one_right u.le hlog_two.2)).weaken.trans ?_,v⟩
  ·change (idx:Hy ℝ)^(i+1)≤ _
   linarith only [mul_le_mul_of_nonneg_left hlog_two.1 u.le]
  ·simpa using (Grow.base_of_le (x:=(idx:Hy ℝ)) le_rfl).pow (i+1)
 rw[←ex] at h
 have w:=z 510000000
 have d:=step h.1 h.2.1 h.2.2 w.2.2 (hi.2.1.trans_grow w.1)
 exact ⟨w.1.trans d.2.1,d.1.weaken.trans w.2.1,d.2.2⟩
private lemma slow (hx:1<x)(k:(Grow (idx:(fixed ℝ)) x 1)):0<hlog x∧(pinMuch 2 (hlog x) (idx:(fixed ℝ))):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 have p:0<hlog x:=by
  apply (plt (pz j) (rep_map Real.log h)).mpr
  filter_upwards [(plt (po j) h).mp hx] with i e
  exact Real.log_pos e
 have e:hexp (hlog x)=x:=by
  apply ((rep_map Real.exp (rep_map Real.log h)).eq_iff h).mpr
  filter_upwards [(plt (po j) h).mp hx] with i b
  exact Real.exp_log (zero_lt_one.trans b)
 refine ⟨p,fun h=> ?_⟩
 have m:=hexp_fast _ p (idx_growth.2.1.trans_grow h)
 rw[e] at m
 exact m (k.change (h.weaken.trans (Grow.base_of_le le_rfl)))
open Oracle
lemma slack_precision:(pinMuch (Slack 1) 1 precision):=by
 let l:=hlog (hlog horizonH)
 have f:=log2_horizon
 change (Grow 2 l _)∧(Grow 2 _ l)∧0<l at f
 have m:=log3_horizon
 change (Grow 2 _ (hlog l))∧(Grow _ (hlog l) 1)∧0<hlog l at m
 have a:=idx_growth
 have s:=slow (lt_of_lt_of_le one_lt_two (g2 m.2.2 (a.2.1.trans_grow m.1))) m.2.1
 have pos:=ep (l/hlog (hlog l))
 have g:(pinMuch (Slack 1) 1 (hexp (l/hlog (hlog l)))):=by
  rw[←exp_ln_Slack]
  apply hexp_gap
  ·rw[exp_ln_Slack];exact g2 (Slack_positive _) (Q_Slack_gap _)
  ·exact div_pos f.2.2 s.1
  ·intro e
   have w:=ln_Slack_bound 1
   rw[pow_one] at w
   have q:=(le_div_iff₀ a.1).mp w.1
   have v:=(Slackbits_growth 1).2
   have p:0≤hlog (Slack 1):=by linarith only [v,trop_hnatCast (Slackbits 1)]
   have b:=(gl (mul_nonneg p a.1.le) (q.trans (Qbits_cmp _).1)).trans f.2.1
   have d:=(e.mul (Grow.refl (idx:Hy ℝ))).trans b
   obtain ⟨n,t⟩:=d
   apply s.2
   refine ⟨n,?_⟩
   rw[abs_mul,abs_of_pos (div_pos f.2.2 s.1),abs_of_pos f.2.2,
    div_mul_eq_mul_div,div_le_iff₀ s.1] at t
   rw[abs_of_pos s.1]
   apply (mul_le_mul_iff_right₀ f.2.2).mp
   rw[mul_left_comm,←mul_assoc]
   exact t
 change (pinMuch (Slack 1) 1 (max 2 (hexp (l/hlog (hlog l)))))
 exact Much.trans_grow g (Grow.weaken (gl pos.le (le_max_right ..)))
lemma low_slack {j}(h:0<j):Oracle.Low (SlackS j):=by
 rcases Nat.eq_or_lt_of_le (show 1≤j from h) with rfl|k
 ·exact fun e=>slack_precision (Grow.change e (SlackS_cmp _).1)
 ·exact fun e=>slack_precision (Grow.change (Grow.change e (SlackS_cmp _).1)
   (Grow.base_of_le (Growth.Much.abs_lt
    (Grow.trans_much (Grow.base_of_le le_rfl) (Slack_gap k))).le))
lemma cloud_thin:Oracle.Thin (Cloud 1):=by
 have:2≤precision:=le_max_left ..
 apply hexp_gap
 ·change 2≤Cloud 1
  exact g2 (Cloud_pos _) (Q_Cloud_gap 0 _)
 ·exact zero_lt_two.trans_le this
 ·exact fun v=>slack_precision ((Grow.weaken v).trans (Grow.base_of_le le_rfl))
end ScaleSeq
end
end RankCircuits
section
namespace ExtendedRiemannHypothesis.Envelope
variable {A B:Type*} [AddCommMonoid A] [AddCommMonoid B]
def offers (f:A→ℝ)(x:A):Set ℝ:=
 {r | ∃ (I:Type)(_:Fintype I)(y:I→A),∑ i,y i=x ∧
  r = ∑ i,f (y i)}
def hull (f:A→ℝ)(x:A):=sInf (offers f x)
lemma single_mem_offers (f:A→ℝ)(x:A):f x∈offers f x:=
 ⟨Unit,inferInstance,fun _=>x,by rw[Fintype.sum_unique],by rw[Fintype.sum_unique]⟩
lemma offers_nonempty (f:A→ℝ)(x:A):(offers f x).Nonempty:=
 ⟨_,single_mem_offers ..⟩
variable {f:A→ℝ}{g:B→ℝ}(hf: ∀ x,0≤f x)
include hf
lemma offers_lower (x:A):0∈lowerBounds (offers f x):=by
 rintro _ ⟨I,_,y,_,rfl⟩
 exact Finset.sum_nonneg fun _ _=>hf _
lemma hull_glb (x:A):IsGLB (offers f x) (hull f x):=
 isGLB_csInf (offers_nonempty ..) ⟨_,offers_lower hf _⟩
lemma hull_nonneg (x:A):0≤hull f x:=(hull_glb hf _).2 (offers_lower hf _)
lemma hull_le (x:A):hull f x≤f x:=(hull_glb hf _).1 (single_mem_offers ..)
lemma hull_zero:hull f 0=0:=by
 refine le_antisymm ((hull_glb hf _).1 ?_) (hull_nonneg hf _)
 exact ⟨Empty,inferInstance,0,by simp,by simp⟩
lemma hull_add_le (x y:A):
  hull f (x+y)≤hull f x+hull f y:=by
 apply ((hull_glb hf _).add (hull_glb hf _)).2
 rintro _ ⟨_,⟨I,_,z,rfl,rfl⟩,_,⟨J,_,u,rfl,rfl⟩,rfl⟩
 exact (hull_glb hf _).1 ⟨I ⊕ J,inferInstance,Sum.elim z u,by simp,by simp⟩
lemma hull_sum_le {I:Type*}(s:Finset I)(x:I→A):
  hull f (∑ i∈s,x i) ≤ ∑ i∈s,hull f (x i):=
 Finset.apply_prod_le_sum_apply (α:=Multiplicative A) (f:=fun i=> .ofAdd (x i)) s
  (fun x=>hull f x.toAdd) (hull_zero hf).le (fun _ _=>hull_add_le hf ..)
lemma hull_map_le_mul (hg: ∀ y,0≤g y)(e:A →+ B){r:ℝ}
  (hr:0≤r)(h: ∀ x,g (e x)≤r*f x)(x:A):
  hull g (e x)≤r*hull f x:=by
 apply ((hull_glb hf _).mul_left hr).2
 rintro _ ⟨_,⟨I,_,y,rfl,rfl⟩,rfl⟩
 dsimp only
 rw[map_sum,Finset.mul_sum]
 exact (hull_sum_le hg ..).trans <| Finset.sum_le_sum fun _ _=>
  (hull_le hg _).trans (h _)
lemma hull_map_le (hg: ∀ y,0≤g y)(e:A →+ B)
  (h: ∀ x,g (e x)≤f x)(x:A):
  hull g (e x)≤hull f x:=by
 rw[←one_mul (hull f x)]
 exact hull_map_le_mul hf hg e zero_le_one (by simpa) x
end ExtendedRiemannHypothesis.Envelope
end
namespace RankCircuits
section
namespace Crystal.Deck
structure Burst where
 q:ℕ
 tr:ℤ
 hasse:tr^2+1≤4*(q:ℤ)
namespace Burst
variable (b:Burst)
abbrev Order:=QuadraticAlgebra ℤ (-(b.q:ℤ)) b.tr
abbrev gen:b.Order:=QuadraticAlgebra.omega
def root:ℂ:=
 ⟨b.tr/2,Real.sqrt (4*b.q-b.tr^2)/2⟩
lemma hasse':1≤4*(b.q:ℝ)-b.tr^2:=by
 rw[le_sub_iff_add_le,add_comm]
 exact_mod_cast b.hasse
lemma q_pos:0<b.q:=by
 by_contra! e
 have:=b.hasse
 rw[Nat.eq_zero_of_le_zero e] at this
 norm_num at this
 linarith[sq_nonneg b.tr]
lemma root_root:
  b.root*b.root = -(b.q:ℤ)• (1:ℂ)+b.tr• b.root:=by
 apply Complex.ext <;> simp[root]
 ·linarith[Real.sq_sqrt (show 0≤4*(b.q:ℝ)-b.tr^2 by linarith[b.hasse'])]
 ·ring
def cast:b.Order →+* ℂ:=
 (QuadraticAlgebra.lift ⟨b.root,b.root_root⟩).toRingHom
lemma cast_apply (x:b.Order):
  b.cast x=x.re+x.im*b.root:=by
 change x.re• (1:ℂ)+x.im• b.root=_
 simp
@[simp] lemma cast_gen:b.cast b.gen=b.root:=by simp[cast_apply,gen]
@[simp] lemma cast_star (x:b.Order):
  b.cast (star x)=star (b.cast x):=by
 apply Complex.ext <;> simp[cast_apply,root]
 ring
lemma order_norm (x:b.Order):
  ((QuadraticAlgebra.norm x:ℤ):ℝ) = ‖b.cast x‖ ^ 2:=by
 have h:((QuadraticAlgebra.norm x:ℤ):b.Order)=x*star x:=by
  exact QuadraticAlgebra.algebraMap_norm_eq_mul_star x
 apply Complex.ofReal_injective
 simp only[Complex.ofReal_intCast,←map_intCast b.cast,h,map_mul,cast_star]
 simp[Complex.mul_conj,Complex.normSq_eq_norm_sq]
def size (x:b.Order):ℕ:=(QuadraticAlgebra.norm x).toNat
lemma size_int (x:b.Order):(b.size x:ℤ)=QuadraticAlgebra.norm x:=
 Int.toNat_of_nonneg (by
  apply Int.cast_nonneg_iff (R:=ℝ) |>.mp
  rw[order_norm]
  exact sq_nonneg _)
lemma size_real (x:b.Order):(b.size x:ℝ) = ‖b.cast x‖ ^ 2:=by
 rw[←order_norm,←b.size_int x,Int.cast_natCast]
@[simp] lemma size_gen:b.size b.gen=b.q:=by
 apply Int.natCast_inj.mp
 simp[size_int,QuadraticAlgebra.norm_def,gen]
lemma root_im:1/2≤b.root.im:=
 div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr b.hasse') (by norm_num)
lemma root_norm: ‖b.root‖ = Real.sqrt b.q:=by
 rw[←b.size_gen,b.size_real,b.cast_gen]
 exact (Real.sqrt_sq (norm_nonneg _)).symm
lemma im_le (x:b.Order): |(x.im:ℝ)| ≤ 2 * ‖b.cast x‖ := by
 have h:=Complex.abs_im_le_norm (b.cast x)
 have e:(b.cast x).im=x.im*b.root.im:=by simp[cast_apply]
 rw[e,abs_mul] at h
 linarith[mul_le_mul_of_nonneg_left (b.root_im.trans (le_abs_self _))
  (abs_nonneg (x.im:ℝ))]
lemma re_le (x:b.Order): |(x.re:ℝ)| ≤ (1+2*Real.sqrt b.q) * ‖b.cast x‖ := by
 have e:(x.re:ℂ)=b.cast x-x.im*b.root:=by simp[cast_apply]
 rw[←Complex.norm_intCast,e]
 refine le_trans (norm_sub_le ..) ?_
 rw[norm_mul,Complex.norm_intCast,root_norm]
 linarith[mul_le_mul_of_nonneg_right (b.im_le x) (Real.sqrt_nonneg b.q)]
lemma cast_injective:Function.Injective b.cast:=by
 intro x y h
 have him:=b.im_le (x-y)
 have hre:=b.re_le (x-y)
 rw[map_sub,h,sub_self,norm_zero,mul_zero,abs_nonpos_iff] at him hre
 ext
 ·simpa[sub_eq_zero] using hre
 ·simpa[sub_eq_zero] using him
lemma size_star (x:b.Order):b.size (star x)=b.size x:=by simp[size]
lemma dense (z:ℂ):
  ∃ x,‖z-b.cast x‖ ≤ 1+Real.sqrt b.q:=by
 have pos:b.root.im≠0:=by linarith[b.root_im]
 let u:=z.im/b.root.im
 let v:=z.re-u*b.root.re
 have e:z=v+u*b.root:=by
  apply Complex.ext
  ·simp[v]
  ·simp[u,pos]
 refine ⟨⟨⌊v⌋,⌊u⌋⟩,?_⟩
 have h:z-b.cast ⟨⌊v⌋,⌊u⌋⟩ =
   (Int.fract v:ℝ)+(Int.fract u:ℝ)*b.root:=by
  rw[e,cast_apply];simp only[Int.fract,Complex.ofReal_sub,Complex.ofReal_intCast];ring
 rw[h]
 refine le_trans (norm_add_le ..) ?_
 rw[norm_mul,Complex.norm_real,Complex.norm_real,
  Real.norm_of_nonneg (Int.fract_nonneg _),Real.norm_of_nonneg (Int.fract_nonneg _),root_norm]
 exact add_le_add (Int.fract_lt_one _).le
  (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Int.fract_lt_one _).le)
end Burst
end Crystal.Deck
end
section
namespace DeskTheory.Proof
variable {R:Type*} [AddCommMonoid R]
structure Admissible (B m:R→ℝ):Prop where
 nonneg (x):0≤ m x
 le (x):m x≤B x
 add (x y):m x+m y≤ m (x+y)
structure Credit (B m:R→ℝ):Prop extends Admissible B m where
 tight (x:R) (ε:ℝ) (hε:0< ε):
  ∃ (n:ℕ) (y:R),0<n∧B (n• x+y)<n*(m x+ε)+m y
namespace Credit
variable {B m:R→ℝ}
private lemma envelope (P:R→ℝ→Prop)
  (nonneg: ∀ x,∃ t≥0,P x t)
  (le: ∀ {x t},P x t→t≤B x)
  (add: ∀ {x y t s},P x t→P y s → ∃ u≥t+s,P (x+y) u):
  ∃ m,Admissible B m ∧ ∀ {x t},P x t→t≤ m x:=by
 let m (x:R):=sSup {t | P x t}
 have hi {x t} (h:P x t):t≤ m x:=le_csSup ⟨B x,fun _=>le⟩ h
 have lo {x t} (h: ∀ s,P x s→s≤t):m x≤t:=by
  obtain ⟨s,_,hs⟩:=nonneg x
  exact csSup_le ⟨s,hs⟩ h
 refine ⟨m,⟨?_,fun _=>lo (fun _=>le),?_⟩,hi⟩
 ·intro x
  obtain ⟨t,pos,h⟩:=nonneg x
  exact pos.trans (hi h)
 ·intro x y
  apply add_le_of_le_sub_right
  apply lo
  intro t ht
  rw[le_sub_iff_add_le,←le_sub_iff_add_le']
  apply lo
  intro s hs
  rw[le_sub_iff_add_le']
  obtain ⟨_,h,h'⟩:=add ht hs
  exact h.trans (hi h')
private lemma adjoin (h:Admissible B m)(x:R)(t:ℝ)
  (hB: ∀ (n:ℕ)(y:R),n*t+m y≤B (n• x+y)):
  ∃ m',Admissible B m' ∧ m≤ m' ∧ t≤ m' x:=by
 let P (z:R) (s:ℝ):=
  ∃ (n:ℕ) (y:R),z=n• x+y∧s=n*t+m y
 have base (y):P y (m y):=⟨0,y,by simp⟩
 obtain ⟨m',h',u⟩:=envelope (B:=B) P
  (fun y=>⟨_,h.nonneg y,base y⟩)
  (by rintro _ _ ⟨n,y,rfl,rfl⟩;apply hB) (by
   rintro _ _ _ _ ⟨n,y,rfl,rfl⟩ ⟨n',y',rfl,rfl⟩
   refine ⟨(↑(n+n'):ℝ)*t+m (y+y'),?_,n+n',y+y',?_,rfl⟩
   ·rw[Nat.cast_add,add_mul,add_add_add_comm]
    exact add_le_add le_rfl (h.add _ _)
   ·rw[add_smul,add_add_add_comm])
 have w:t+m 0≤ m' x:=u ⟨1,0,by simp⟩
 exact ⟨m',h',fun y=>u (base y),(le_add_of_nonneg_right (h.nonneg 0)).trans w⟩
private lemma of_maximal (h:Maximal (Admissible B) m):Credit B m:=by
 refine ⟨h.1,fun x ε hε=> ?_⟩
 by_contra! h'
 obtain ⟨m',ok,le,u⟩:=adjoin h.1 x (m x+ε) (by
  rintro (_|n) y
  ·simpa using h.1.le y
  ·exact h' _ _ (Nat.succ_pos _))
 exact (lt_add_of_pos_right _ hε).not_ge (u.trans (h.2 ok le x))
lemma exists_credit (hB: ∀ x,0≤B x): ∃ m,Credit B m:=by
 let s:={m | Admissible B m}
 have chain (c) (sub:c⊆ s) (ord:IsChain (· ≤ ·) c) (m₀) (h₀:m₀∈c):
   ∃ u∈s,∀ v∈c,v≤u:=by
  let P (x:R) (t):= ∃ m∈c,t=m x
  obtain ⟨u,h,g⟩:=envelope (B:=B) P
   (fun x=>⟨_,(sub h₀).nonneg x,m₀,h₀,rfl⟩)
   (by rintro x _ ⟨m,hm,rfl⟩;exact (sub hm).le x)
   (by
    rintro x y _ _ ⟨m,hm,rfl⟩ ⟨m',hm',rfl⟩
    obtain ⟨k,hk,h,j⟩:=ord.directedOn _ hm _ hm'
    exact ⟨_,(add_le_add (h x) (j y)).trans ((sub hk).add x y),k,hk,rfl⟩)
  exact ⟨u,h,fun m hm _=>g ⟨m,hm,rfl⟩⟩
 obtain ⟨m,_,h⟩:=zorn_le_nonempty₀ s chain (fun _=>0)
  ⟨fun _=>le_rfl,hB,by simp⟩
 exact ⟨m,of_maximal h⟩
lemma nsmul (h:Credit B m)(x:R)(n:ℕ):
  n*m x≤ m (n• x):=by
 induction n with
 | zero=>simpa using h.nonneg 0
 | succ n ih=>
  rw[Nat.cast_succ,add_mul,one_mul,succ_nsmul]
  exact (add_le_add ih le_rfl).trans (h.add ..)
lemma mono (h:Credit B m) {x y}(hB: ∀ z,B (x+z)≤B (y+z)):
  m x≤ m y:=by
 have L (n:ℕ) (z:R):B (n• x+z)≤B (n• y+z):=by
  induction n generalizing z with
  | zero=>simp
  | succ n ih=>
   rw[succ_nsmul,add_assoc,succ_nsmul,add_assoc]
   refine (ih (x+z)).trans ?_
   rw[add_left_comm,add_left_comm _ y]
   exact hB _
 refine le_of_forall_pos_le_add fun ε hε=> ?_
 obtain ⟨n,z,pos,t⟩:=h.tight y ε hε
 refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr pos:(0:ℝ)<n)
 apply le_of_add_le_add_right (a:=m z)
 exact le_trans (add_le_add (h.nsmul x n) le_rfl) <|
  (h.add ..).trans ((h.le _).trans ((L n z).trans t.le))
end Credit
end DeskTheory.Proof
end
section
namespace DeskTheory.Proof
open Real Filter PNT
open scoped Topology
namespace Reciprocal
def window (x y t:ℝ):= ∑ p∈primesOC (t+x) (t+y),logp p/p.val
variable {x y z:ℝ}
lemma add (xy:x≤y)(yz:y≤z)(t:ℝ):
  window x z t=window x y t+window y z t:=by
 have join:primesOC (t+x) (t+z) =
   primesOC (t+x) (t+y) ∪ primesOC (t+y) (t+z):=by
  ext p
  simp only[Finset.mem_union,mem_primesOC]
  constructor
  ·intro h
   rcases le_or_gt (logp p) (t+y) with le|gt
   ·exact .inl ⟨h.1,le⟩
   ·exact .inr ⟨gt,h.2⟩
  ·rintro (h|h) <;> constructor <;> linarith
 unfold window
 rw[join,Finset.sum_union (Finset.disjoint_left.mpr ?_)]
 exact fun _ a b=>(mem_primesOC.mp a).2.not_gt (mem_primesOC.mp b).1
lemma empty (yx:y≤x)(t:ℝ):window x y t=0:=
 Finset.sum_eq_zero fun _ h=>by rw[mem_primesOC] at h;linarith
def Bandwidth (C x y:ℝ):=
 ∀ᶠ t in atTop,(y-x)/C≤window x y t∧window x y t≤(y-x)*C
lemma short (pnt:Basic)(xy:x<y){C:ℝ}(h:exp (y-x)<C):
  Bandwidth C x y:=by
 have u:=exp_pos x
 have v:=exp_pos y
 have d:=sub_pos.mpr xy
 have cp:=(exp_pos _).trans h
 have e:(y-x)*exp x≤exp y-exp x:=by
  have q:=add_one_le_exp (y-x)
  rw[exp_sub,le_div_iff₀ u] at q
  linarith
 have e':exp y-exp x≤(y-x)*exp y:=by
  have q:=add_one_le_exp (x-y)
  rw[exp_sub,le_div_iff₀ v] at q
  linarith
 rw[exp_sub,div_lt_iff₀ u] at h
 have low:(y-x)/C<(exp y-exp x)/exp y:=
  (div_lt_div_iff₀ cp v).mpr ((mul_lt_mul_of_pos_left h d).trans_le
   (by linarith[mul_le_mul_of_nonneg_right e cp.le]))
 have high:(exp y-exp x)/exp x<(y-x)*C:=
  (div_lt_iff₀ u).mpr (e'.trans_lt (by rw[mul_assoc];exact mul_lt_mul_of_pos_left h d))
 have lim:=pnt.tendsto_add_sum xy.le
 filter_upwards [(lim.div_const _).eventually (le_mem_nhds low),
  (lim.div_const _).eventually (ge_mem_nhds high)] with t lo hi
 refine ⟨lo.trans ?_,le_trans ?_ hi⟩
 ·rw[←div_mul_eq_div_div,←exp_add,Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have pos:0<(p.val:ℝ):=by exact_mod_cast p.property.pos
  exact div_le_div_of_nonneg_left (logp_pos p).le pos
   ((log_le_iff_le_exp pos).mp (mem_primesOC.mp hp).2)
 ·rw[←div_mul_eq_div_div,←exp_add,Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have pos:0<(p.val:ℝ):=by exact_mod_cast p.property.pos
  exact div_le_div_of_nonneg_left (logp_pos p).le (exp_pos _)
   ((le_log_iff_exp_le pos).mp (mem_primesOC.mp hp).1.le)
lemma full (pnt:Basic)(xy:x<y){C:ℝ}(h:1<C):Bandwidth C x y:=by
 obtain ⟨δ,d,e⟩:=exists_between (log_pos h)
 rw[lt_log_iff_exp_lt (zero_lt_one.trans h)] at e
 obtain ⟨n,hn⟩:=exists_nat_gt ((y-x)/δ)
 rw[div_lt_iff₀ d] at hn
 induction n generalizing x with
 | zero=>simp only[Nat.cast_zero,zero_mul] at hn;linarith
 | succ n ih=>
  rcases le_or_gt (y-x) δ with le|gt
  ·exact short pnt xy ((exp_le_exp.mpr le).trans_lt e)
  have gt':x+δ<y:=by linarith
  have mid:=lt_add_of_pos_right x d
  filter_upwards [short pnt mid (by simpa using e:exp ((x+δ)-x)<C),
   ih gt' (by push_cast at hn;linarith)] with t l r
  rw[add mid.le gt'.le,
   show y-x=((x+δ)-x)+(y-(x+δ)) by ring,add_div,add_mul]
  exact ⟨add_le_add l.1 r.1,add_le_add l.2 r.2⟩
lemma tendsto_window (pnt:Basic) (x y:ℝ):
  Tendsto (window x y) atTop (𝓝 (max 0 (y-x))):=by
 rcases le_or_gt y x with le|gt
 ·rw[max_eq_left (sub_nonpos.mpr le),show window x y=fun _=>0 from funext (empty le)]
  exact tendsto_const_nhds
 rw[max_eq_right (sub_nonneg.mpr gt.le)]
 have lim:Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1):=tendsto_id'.mpr nhdsWithin_le_nhds
 apply tendsto_order.2
 constructor
 ·intro b hb
  have l:=(tendsto_const_nhds (x:=y-x)).div lim one_ne_zero
  rw[div_one] at l
  obtain ⟨C,h,lt⟩:=(eventually_mem_nhdsWithin.and (l.eventually (lt_mem_nhds hb))).exists
  exact (full pnt gt h).mono fun _ a=>lt.trans_le a.1
 ·intro b hb
  have l:=lim.const_mul (y-x)
  rw[mul_one] at l
  obtain ⟨C,h,lt⟩:=(eventually_mem_nhdsWithin.and (l.eventually (gt_mem_nhds hb))).exists
  exact (full pnt gt h).mono fun _ a=>a.2.trans_lt lt
end Reciprocal
end DeskTheory.Proof
end
section
namespace Arena.Pt
open NSA
variable {G:Scale}{A:Arena G}{V:A.Obj}
def Near (g:Scale) (X Y:V.Pt):Prop:=g.Tiny (X.d Y).val
namespace Near
variable {g:Scale} {X Y Z W:V.Pt}
lemma refl (X:V.Pt):X.Near g X:=by
 unfold Near;rw[d_self];exact g.tiny_zero
lemma symm (h:X.Near g Y):Y.Near g X:=by
 unfold Near;rw[d_comm];exact h
lemma trans (h:X.Near g Y)(k:Y.Near g Z):X.Near g Z:=by
 exact (Scale.Tiny.add h k).smaller24 (d_nonneg X Z) (d_triangle X Y Z)
instance:Trans (Near (V:=V) g) (Near g) (Near g):=⟨trans⟩
lemma weaken (h:X.Near g Y) {k}(w:k≤g):X.Near k Y:=Scale.Tiny.mono h w
lemma eq (h:X.Near g Y)(w:G≤g):X=Y:=by
 rw[←d_eq_zero]
 apply Scale.R.eq_iff.mpr
 change G.Tiny ((X.d Y).val-0)
 rw[sub_zero]
 exact Scale.Tiny.mono h w
lemma add (h:X.Near g Y)(k:Z.Near g W):(X+Z).Near g (Y+W):=by
 exact (Scale.Tiny.add h k).smaller24 (d_nonneg ..) (d_add X Y Z W)
lemma smul (h:X.Near g Y){a:G.R}(m:g.Mod a.val):
  (a• X).Near g (a• Y):=by
 unfold Near
 rw[d_smul]
 rw[mul_comm,Scale.R.val_mul,Scale.R.val_max,Scale.R.val_zero]
 exact Scale.Tiny.mul_mod h (m.max g.mod_zero)
lemma seg (h:X.Near g Y)(k:Z.Near g W)(a:G.R):
  (X.seg Z a).Near g (Y.seg W a):=
 let u:=min (max a 0) 1
 have m:g.Mod u.val:=g.mod_one.of_between
  (show (0:G.R)≤u from le_min (le_max_right ..) zero_le_one) (min_le_right ..)
 show ((1-u)• X+u• Z).Near g ((1-u)• Y+u• W) from
  (h.smul (a:=1-u) (g.mod_one.sub m)).add (k.smul m)
lemma clip (h:X.Near g Y)(a:G.R):
  (X.clip a).Near g (Y.clip a):=Scale.Tiny.smaller24 h (d_nonneg ..) (d_clip X Y a)
lemma iso (h:X.Near g Y){B:Arena G}{U:B.Obj}(i:V.Iso U):
  (i X).Near g (i Y):=by unfold Near;rw[i.d];exact h
lemma d (h:X.Near g Y)(k:Z.Near g W):
  g.Tiny ((X.d Z-Y.d W).val):=by
 exact (Scale.Tiny.add h k).entry24 (abs_d_sub_pair X Y Z W)
lemma norm (h:X.Near g Y):
  g.Tiny ((X.norm-Y.norm).val):=h.d (refl _)
lemma norm_mod (h:X.Near g Y)(m:g.Mod X.norm.val):
  g.Mod Y.norm.val:=Growth.AlmostEq.bounded h.symm.norm m
lemma norm_sq (h:X.Near g Y)(m:g.Mod X.norm.val):
  g.Tiny ((X.norm^2-Y.norm^2).val):=by
 exact Growth.AlmostEq.pow h.norm m 2
lemma d_sq (h:X.Near g Y)(k:Z.Near g W)(m:g.Mod (X.d Z).val):
  g.Tiny ((X.d Z ^ 2-Y.d W ^ 2).val):=by
 exact Growth.AlmostEq.pow (h.d k) m 2
lemma pair_one (h:X.Near g Y)(n:g.Mod Z.norm.val):
  g.Tiny ((X.pair Z-Y.pair Z).val):=by
 exact (Scale.Tiny.mul_mod h n).entry24 (abs_pair_sub X Y Z)
lemma pair (h:X.Near g Y)(k:Z.Near g W)
  (m:g.Mod X.norm.val)(n:g.Mod Z.norm.val):
  g.Tiny ((X.pair Z-Y.pair W).val):=by
 have e:=k.pair_one (h.norm_mod m)
 rw[pair_comm Z Y,pair_comm W Y] at e
 exact Growth.AlmostEq.trans (h.pair_one n) e
lemma tr (h:X.Near g Y)(m:g.Mod V.mass.val):
  g.Tiny ((X.tr-Y.tr).val):=by
 have q:g.Mod V.mass.sqrt.val:=by rw[Scale.R.val_sqrt];exact m.root24
 exact (Scale.Tiny.mul_mod h q).entry24 (abs_tr_sub X Y)
lemma d₁ (h:X.Near g Y)(m:g.Mod V.mass.val):
  g.Tiny (X.d₁ Y).val:=by
 have q:g.Mod V.mass.sqrt.val:=by rw[Scale.R.val_sqrt];exact m.root24
 exact (Scale.Tiny.mul_mod h q).smaller24
  ((owe_nonneg ..).trans (owe_le_d₁ X Y)) (d₁_le_d X Y)
lemma owe (h:X.Near g Y)(k:Z.Near g W)(m:g.Mod V.mass.val)(a:G.R):
  g.Tiny ((X.owe Z a-Y.owe W a).val):=by
 exact ((h.d₁ m).add (k.d₁ m)).entry24 (abs_owe_sub X Z Y W a)
lemma tail (h:X.Near g Y)(k:Z.Near g W)(a:G.R):
  g.Tiny ((X.tail Z a-Y.tail W a).val):=by
 exact (Scale.Tiny.add h k).entry24 (abs_tail_sub X Z Y W a)
end Near
end Arena.Pt
end
section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable {E:Env}
variable {g:Scale}{A:Arena g}{V:A.Obj}
private lemma gate_pad (j:Job E)(t:Grid j.d):
  ∃ a,∀ x,j.gate 1 t.val.up x=j.bow x t*a:=by
 obtain ⟨a,_,h⟩:=j.gate_torsion (y:=0) (by simp) t t.val.up (pr_up _)
 simp only[zero_add,Job.gate_zero,mul_one] at h
 exact ⟨a,fun x=>(h x).trans (mul_comm ..)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma pad_foam (t:KeysPad E):
  ∃ a,mark 1 (padLift t)=pixelChip t*foam a:=by
 classical
 let a:(field E).K:=by
  refine (im (ad (ad sx (job E)) t) _).pick ?_
  rintro ⟨⟨_,j⟩,t⟩
  exact ∏ i,(gate_pad j (t i)).choose
 refine ⟨a,arr_ext fun p=> ?_⟩
 rw[NF.row_mul,foam,iconst_apply]
 unfold a
 refine (ask (ad (ad (ad sx (job E)) t) p) _).use ?_
 rintro ⟨⟨⟨_,j⟩,t⟩,p⟩
 have h (i):=(gate_pad j (t i)).choose_spec
 change Keys.mark j 1 (Keys.tor j t) p=Keys.chip j (Keys.join j t 0) p * ∏ i,(gate_pad j (t i)).choose
 rw[Keys.mark,Keys.chip,Keys.tone_join]
 refine (Finset.prod_congr rfl (fun i _=>h i (Keys.pad j p i))).trans ?_
 rw[Finset.prod_mul_distrib]
 simp
lemma Batten.pad {c}{y:Strings E}(h:Batten c y)(t:KeysPad E):
  Batten c (y+padLift t):=by
 refine ⟨h.1.add (padLift_stringed _),fun i=> ?_⟩
 rw[padLift_height];exact h.2 i
lemma Batten.zero (c):Batten c (0:Strings E):=by
 have n:0≤allot:=mul_nonneg (Q_pos _).le (Q_pos _).le
 refine ⟨by simpa only[padLift_zero] using padLift_stringed (E:=E) 0,fun i=> ?_⟩
 apply le_trans _ n
 refine (ask (ad (ad (ad sx (job E)) c) i) _).use ?_
 rintro ⟨⟨⟨_,j⟩,c⟩,i⟩
 simp[resolution]
lemma batten_pad (c)(t:KeysPad E):Batten c (padLift t):=by
 simpa only[zero_add] using (Batten.zero c).pad t
lemma pixelChip_buoy (t:KeysPad E):Buoy (pixelChip t):= .watch (chip_watch _) (Grow.zero _)
variable {z:Archive}
open Torch
namespace Reef.Banked
variable {R:Reef z.E V}{T:Torch z}{X:V.Pt}
private lemma loose {x y:Hy ℝ}(p:0≤x)(l:x≤y):Grow 2 x y:=
 Grow.of_abs_le ((abs_of_nonneg p).le.trans (l.trans (le_abs_self _)))
private lemma coldGap:Much 2 (Q 200^8*chill) drip:=by
 have m:Grow (Q 1700) (Q 1700) 1:=Grow.base_of_le le_rfl
 have n:=(loose (Q_pos _).le (Q_strictMono.monotone (by decide:200≤1700))).weaken.trans m
 intro w
 have k:=w.mul (Grow.refl (Q 1700*Q 1800))
 have u:drip*(Q 1700*Q 1800)=Q 1800:=inv_mul_cancel_left₀ (Q_pos _).ne' _
 have v:Q 200^8*chill*(Q 1700*Q 1800)=Q 200^8*Q 1700:=by
  unfold chill
  rw[mul_assoc,mul_comm (Q 1700),inv_mul_cancel_left₀ (Q_pos _).ne']
 rw[u,v] at k
 exact Q_gap (by decide:1700<1800)
  (k.weaken.trans (by simpa only[one_pow,one_mul] using (n.pow 8).mul m))
lemma at_pad (h:R.Banked T X)(t:KeysPad z.E):
  pinMuch (2) ((R.spray X (mark T.c (padLift t)) (pixelChip t)).val) (drip):=by
 let u:=mark T.c (padLift t)
 let v:=mark 1 (padLift t)
 let w:=pixelChip t
 obtain ⟨r,tr,p⟩:=h.standard
 have q: ∀ i,1≤Q i:=fun i=>(by
  have v:=(Q_large i).2.abs_lt.le
  rwa[abs_one,abs_of_pos (Q_pos _)] at v)
 have e:T.eta≤chill:=(levelPrice_bound z.E T.level ver).1.trans (by
  rw[targetPrice_ver];exact inv_anti₀ (Q_pos _) (Q_strictMono.monotone (by decide)))
 have l:=(loose (inv_pos.mpr (Q_pos 1800)).le
  (le_mul_of_one_le_left (inv_pos.mpr (Q_pos 1800)).le (one_le_pow₀ (q 200)))).trans_much coldGap
 have a:Much 2 (R.spray X v u).val drip:=by
  have d:1 ∣ T.c:=⟨T.c,(one_mul _).symm⟩
  have b:=h.climb_small d T.c_dvd
   (T.heat_c.le.trans (e.trans (inv_le_one_of_one_le₀ (q _)))) (padLift t) (fun r _ _=>batten_pad r t)
  rw[T.heat_c] at b
  rw[depthN_cast] at b
  exact b.trans_much (coldGap.add ((loose T.eta_pos.le e).trans_much l))
 rw[R.spray_comm _ v u] at a
 have b:R.spray X v w≤r:=
  R.spray_le_of_scalar X p.1 (batten_pad _ t).mark_buoy (pixelChip_buoy _) (pad_foam _)
 change pinMuch (2) ((R.spray X u w).val) (drip)
 exact (loose (R.spray_nonneg X u w) ((R.triangle X u v w).trans (add_le_add le_rfl b))).trans_much
  (a.add (tr.trans_much l))
lemma badge_pad (h:R.Banked T X) {j}(s:Jet j)(t:KeysPad z.E):
  pinMuch (2) ((R.spray X (T.badgeWith j t) (T.badge j*pixelChip t)).val) (drip):=by
 let v:=T.badge j*mark T.c (padLift t)
 have m:=T.high.batten s
 have a:pinMuch (2) ((R.spray X v (T.badgeWith j t)).val) (drip):=
  h.jitter m (batten_pad _ _) (m.pad t)
 rw[R.spray_comm] at a
 have b:pinMuch (2) ((R.spray X v (T.badge j*pixelChip t)).val) (drip):=by
  rw[R.cancel]
  ·exact h.at_pad _
  ·exact m.mark_buoy
  ·exact (batten_pad _ _).mark_buoy
  ·exact pixelChip_buoy _
 exact (loose (R.spray_nonneg X _ _) (R.triangle X _ v _)).trans_much (Growth.Much.add a b)
end Reef.Banked
end Igneous.Freeze
end
section
namespace Square
open NSA HX Growth
open RateGrid
open scoped Tally
variable {g G:Scale}{κC:HX.Sig G}{C:HX G κC}{s:Slot}
namespace RadialView
variable {X Y:C.Obj}
namespace On
variable {P:RadialView X}{Q:RadialView Y} {U V:X.Sub}
variable {f:CellMass G}
lemma cell_lower (p:P.On s.a s.b)(hs:s.Warm g G)(m:g.Mod U.dim.val)
  (hf:f.Super s g)
  (lo: ∀ {x y},s.Cell x y →
   (AlmostLE g.v (y⁻¹*((P.slice x y).image U).dim.val) ((f x y).val)))
  (lf:Legal f:=by solve_by_elim [legal_auto]):
  ∀ {x y},s.Cell x y →
   (AlmostLE g.v ((P.hl s ((P.slice x y).image U)).val) ((f x y).val)):=by
 refine (p.hlMass_upper hs m).compare hs hf ?_ lf
 intro x y c
 have h:=c.1.trans c.2.1
 have py:=s.a_pos.trans_le h
 have my:=(hs.1.1.add hs.1.1).of_between py.le
  ((c.2.2.trans s.b_le).trans_eq (two_mul _))
 have e:(AlmostLE g.v ((P.dimMass U x y).val) (y*(f x y).val)):=
  (scale_iff py my (hs.1.2.1.of_between (inv_nonneg.mpr py.le)
   (by simpa only[one_div] using one_div_le_one_div_of_le s.a_pos h))).1.mp (lo c)
 exact AlmostLE.trans (p.hlMass_ratio hs m c).1 e
lemma cell_split (p:P.On s.a s.b)(hs:s.Warm g G)
  (hf:f.Super s g)
  (lo: ∀ {x y},s.Cell x y →
   (AlmostLE g.v ((P.hl s ((P.slice x y).image U)).val) ((f x y).val)))
  (eq:(AlmostLE g.v ((f s.a s.b).val) ((P.hl s U).val))):
  P.Split g U:=by
 intro x
 rcases le_total x s.a with e | e
 ·rw[p.of_le e]
  apply HX.LeAt.of_le
  rw[Hom.image_le]
  intro s z _
  simp
 rcases le_total s.b x with j | j
 ·rw[p.of_ge j]
  apply HX.LeAt.of_le
  rw[Hom.image_le]
  intro s z hz
  simpa
 have c:s.Cell s.a x:=⟨le_rfl,e,j⟩
 have d:s.Cell x s.b:=⟨e,j,le_rfl⟩
 apply (p.hl_cut_iff hs (p.proj _) (fun _=>p.comm _ _) U).mpr
 have e₂:P.slice x s.b=Hom.id X-P x:=by rw[slice,p.right]
 rw[←e₂,←p.slice_left x]
 have e₃:=p.hl_slice_le_add U e j
 rw[p.slice_image_all] at e₃
 exact AlmostLE.antisymm (((lo c).add (lo d)).trans (AlmostLE.trans (hf c d) eq))
  (AlmostLE.of_le e₃)
lemma cell_eq (p:P.On s.a s.b)
  (hf:f.Super s g)
  (lo: ∀ {x y},s.Cell x y →
   (AlmostLE g.v ((P.hl s ((P.slice x y).image U)).val) ((f x y).val)))
  (eq:(AlmostLE g.v ((f s.a s.b).val) ((P.hl s U).val))):
  ∀ {x y},s.Cell x y →
   (AlmostEq g.v ((P.hl s ((P.slice x y).image U)).val) ((f x y).val)):=by
 intro x y c
 have d:s.Cell s.a x:=⟨le_rfl,c.1,c.2.1.trans c.2.2⟩
 have e:s.Cell s.a y:=⟨le_rfl,c.1.trans c.2.1,c.2.2⟩
 have j:s.Cell y s.b:=⟨e.2.1,c.2.2,le_rfl⟩
 rw[←p.slice_image_all U] at eq
 apply AlmostLE.antisymm (lo c)
 have a:=((lo d).add (AlmostLE.refl (f x y).val)).trans (hf d c)
 have b:=((a.add (lo j)).trans (hf e j)).trans eq
 have v:=(p.hl_slice_le_add U e.2.1 e.2.2).trans
  (add_le_add_left (p.hl_slice_le_add U c.1 c.2.1) _)
 have w:=b.trans (AlmostLE.of_le (Scale.R.val_le.mpr v))
 simp only[Scale.R.val_add] at w
 unfold AlmostLE at w ⊢
 rw[add_sub_add_right_eq_sub,add_sub_add_left_eq_sub] at w
 exact w
end On
end RadialView
end Square
end
section
namespace MW
open NSA Growth Tally
variable {G:Scale} {I J:Obj.{0}}
abbrev avg [HFinite I] [Nonempty I]:(I→G.R)→G.R:=
 rexpect (HDist.unif I)
scoped instance [n:Nonempty J]:Nonempty (((Arr I J)).El):=by
 exact ⟨iconst I (Classical.choice n)⟩
section
variable [HFinite I] [Nonempty I]
lemma sum_avg [G.Small I](f:I→G.R)(hf:Legal f:=by solve_by_elim [legal_auto]):
  Scale.sum f=G.res (hcard I)*avg f:=by
 have:Testable I:=Scale.Small.testable G _
 rw[avg,rexpect_unif hf,mul_comm,div_mul_cancel₀ _ (G.small_card_pos I).ne']
lemma avg_approx [Testable I]{f:I→G.R}{g:I→(fixed ℝ)}(hg:Legal g)
  (h: ∀ i,(AlmostEq G.v (g i) (↑(f i)))):
  (AlmostEq G.v (hexpect (HDist.unif I) g) (↑(avg f))):=
 reval_approx (HDist.measure (HDist.unif I)) (f:=f) hg h
lemma avg_perm [Testable I](σ:I→I)(bij:Function.Bijective σ)(f:I→G.R)
  (ls:Legal σ:=by solve_by_elim [legal_auto])(hf:Legal f:=by solve_by_elim [legal_auto]):
  avg (fun i=>f (σ i))=avg f:=by
 exact ravg_reindex σ ls bij hf
end
open scoped Classical in
def replace (α:(Arr I J))(i:I)(j:J):(Arr I J):=
 by
  let q:=Transfer.Prog.push Unit (fun _=>Type) (fixed Type) Transfer.Prog.empty I
  let r:=Transfer.Prog.push _ (fun _=>Type) (fixed Type) q J
  let s:=Transfer.Prog.push _ (fun u=>u.1.2→u.2) (Arr I J) r α
  let t:=Transfer.Prog.push _ (fun u=>u.1.1.2) I s i
  let w:=Transfer.Prog.push _ (fun u=>u.1.1.2) J t j
  refine Transfer.Prog.read _ (fun u=>u.1.1.1.1.2→u.1.1.1.2)
   (fun u=>Function.update u.1.1.2 u.1.2 u.2) w (Arr I J) ?_
  obtain ⟨k,a,b,ha,hb⟩:=pair_rep_hy I J
  obtain ⟨r₁,c,hc⟩:=(rep_arr ha hb).exists_rep α
  obtain ⟨r₂,d,hd⟩:=(ha.reidx r₁).exists_rep i
  obtain ⟨r₃,e,he⟩:=((hb.reidx r₁).reidx r₂).exists_rep j
  have hI:=((ha.reidx r₁).reidx r₂).reidx r₃
  have hJ:=((hb.reidx r₁).reidx r₂).reidx r₃
  exact Transfer.Prog.fits _ _ _ _ _ _
   (Transfer.Prog.models_push _ _ _ _ _ _ _
    (Transfer.Prog.models_push _ _ _ _ _ _ _
     (Transfer.Prog.models_push _ _ _ _ _ _ _
      (Transfer.Prog.models_push _ _ _ _ _ _ _
       (Transfer.Prog.models_push _ _ _ _ _ _ _ Transfer.Prog.models_empty hI) hJ)
      ((hc.reidx r₂).reidx r₃)) (hd.reidx r₃)) he) (rep_arr hI hJ)
open Filter ShelfModel Transfer Transfer.Prog Classical
set_option maxHeartbeats 500000 in
private lemma replace_rep {k:Stage} {A B:Sample→Type}{a:Arr I J}{i:I}{j:J}
  {f: ∀ n,A n→B n}{b: ∀ n,A n}{c: ∀ n,B n}
  (hi:Rep k I A)(hj:Rep k J B)(hf:Rep k a f)(hb:Rep k i b)(hc:Rep k j c):
  Rep k (replace a i j) (fun n=>Function.update (f n) (b n) (c n)):=by
 unfold replace
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hi) hj) hf) hb) hc)
set_option maxHeartbeats 500000 in
private lemma replace_apply (a:Arr I J) (i k:I)(j:J):
  replace a i j k=if k=i then j else a k:=by
 obtain ⟨u,A,B,hi,hj⟩:=pair_rep_hy I J
 obtain ⟨r,f,hf⟩:=(rep_arr hi hj).exists_rep a
 obtain ⟨s,b,hb⟩:=(hi.reidx r).exists_rep i
 obtain ⟨t,c,hc⟩:=((hj.reidx r).reidx s).exists_rep j
 have hI:=((hi.reidx r).reidx s).reidx t
 have hJ:=((hj.reidx r).reidx s).reidx t
 have hF:=(hf.reidx s).reidx t
 have h:=replace_rep hI hJ hF (hb.reidx t) hc
 split
 ·subst k
  exact ((rep_ieval hI hJ h (hb.reidx t)).eq_iff hc).mpr (Eventually.of_forall fun _=>by simp)
 ·rename_i hn
  obtain ⟨v,d,hd⟩:=hI.exists_rep k
  apply ((rep_ieval (hI.reidx v) (hJ.reidx v) (h.reidx v) hd).eq_iff
   (rep_ieval (hI.reidx v) (hJ.reidx v) (hF.reidx v) hd)).mpr
  filter_upwards [(tr_not _ _ (hd.eq_iff ((hb.reidx t).reidx v))).mp hn] with n e
  exact Function.update_of_ne e _ _
@[simp] lemma replace_here (α:(Arr I J))(i:I)(j:J):
  replace α i j i=j:=by simp[replace_apply]
@[simp] lemma replace_other (α:(Arr I J)) {i k:I}(j:J)(ne:k≠i):
  replace α i j k=α k:=by simp[replace_apply,ne]
section
open scoped Classical
private lemma std_resample {A B:Type}
  (i:A)(f:(A→B)→ℝ)
  [Fintype (A→B)] [Fintype B]:
  ∑ α,∑ j,f (Function.update α i j) = ∑ α,∑ _:B,f α:=by
 let t:((A→B)×B)→((A→B)×B):=
  fun (α,j)=>(Function.update α i j,α i)
 have ht:Function.Involutive t:=by
  rintro ⟨α,j⟩
  simp[t]
 rw[←Fintype.sum_prod_type',←Fintype.sum_prod_type']
 exact Equiv.sum_comp (Equiv.ofBijective t ht.bijective) (fun x=>f x.1)
lemma resample [Testable J] [Testable ((Arr I J))] [HFinite I] [HFinite J] [Nonempty J](i:I)
  (f:((Arr I J))→G.R)(hf:Legal f:=by solve_by_elim [legal_auto]):
  avg f=avg (fun α=>avg (fun j=>f (replace α i j))):=by
 let P:=ProdObj (Arr I J) J
 have:Nonempty P:=⟨ipair (iconst I (Classical.ofNonempty:J)) (Classical.ofNonempty:J)⟩
 let t:P→P:=fun a=>ipair (replace (ifst a) i (isnd a)) (ifst a i)
 have lt:Legal t:=by
  refine legal_fun fun W z p=> ?_
  have a:=legal_ifst.map p
  have b:=legal_isnd.map p
  have l:Plot (fun x=>replace (ifst (z x)) i (isnd (z x))):=by
   unfold replace
   exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_all empty W) (legal_all I W)) (legal_all J W)) a)
     (legal_all i W)) b)
  exact (legal_ipair.map l).app ((((legal_ieval.map (legal_all I W)).app (legal_all J W)).app a).app
   (legal_all i W))
 have ht:Function.Involutive t:=by
  intro p
  unfold t
  simp only[ifst_ipair,isnd_ipair,replace_here]
  refine Eq.trans (congrArg (fun a=>ipair a (isnd p)) (arr_ext ?_)) (ipair_eta p)
  intro k
  by_cases e:k=i <;> simp[e,replace_apply]
 have a:Legal (fun p:P=>f (ifst p)):=legal_fun fun _ _ h=>hf.map (legal_ifst.map h)
 have b:Legal (fun p:P=>f (ifst (t p))):=
  legal_fun fun _ _ h=>a.map (lt.map h)
 have e:=ravg_reindex t lt ht.bijective a
 rw[ravg_prod b,ravg_prod a] at e
 simpa only[t,ifst_ipair,isnd_ipair,ravg_const] using e.symm
end
section
variable [HFinite I] [Nonempty I]
lemma avg_range [Testable I]{f:I→G.R}(hf:Legal f): ∃ i j,f i≤avg f∧avg f≤f j:=by
 obtain ⟨i,h⟩:=hf.exists_min
 obtain ⟨j,k⟩:=hf.exists_max
 exact ⟨i,j,(ravg_const (I:=I) (f i)).symm.le.trans (ravg_mono (legalK _) hf h),
  (ravg_mono hf (legalK _) k).trans_eq (ravg_const _)⟩
lemma avg_grow [Testable I] {s x}{f:I→G.R}(h: ∀ i,(Grow s (f i) x))(hf:Legal f:=by solve_by_elim [legal_auto]):
  (Grow s (avg f) x):=by
 obtain ⟨i,j,r⟩:=avg_range hf
 rcases le_total 0 (avg f) with a|a
 ·apply Grow.trans (Grow.of_abs_le _) (h j)
  rw[abs_of_nonneg a];exact r.2.trans (le_abs_self _)
 ·apply Grow.trans (Grow.of_abs_le _) (h i)
  rw[abs_of_nonpos a];exact (neg_le_neg r.1).trans (neg_le_abs _)
lemma avg_much [Testable I] {s x}{f:I→G.R}(h: ∀ i,(Much s (f i) x))(hf:Legal f:=by solve_by_elim [legal_auto]):
  (Much s (avg f) x):=by
 obtain ⟨i,j,r⟩:=avg_range hf
 rcases le_total 0 (avg f) with a|a
 ·apply Grow.trans_much (Grow.of_abs_le _) (h j)
  rw[abs_of_nonneg a];exact r.2.trans (le_abs_self _)
 ·apply Grow.trans_much (Grow.of_abs_le _) (h i)
  rw[abs_of_nonpos a];exact (neg_le_neg r.1).trans (neg_le_abs _)
end
end MW
end
section
namespace Igneous.Sync
open Arena NSA Growth
variable {g:Scale}{A:Arena g}{V:A.Obj}
variable (X Y Z U:V.Pt)(r:V.Aut)
def len:(fixed ℝ):=(X.d Y).val
def dsq:(fixed ℝ):=len X Y ^ 2
lemma len_nonneg:0≤len X Y:=by
 unfold len;exact_mod_cast X.d_nonneg Y
lemma len_symm:len X Y=len Y X:=by unfold len;rw[X.d_comm Y]
lemma len_tri:len X Z≤len X Y+len Y Z:=by
 unfold len;exact_mod_cast X.d_triangle Y Z
lemma len_gap: |len X Z-len Y U| ≤ len X Y+len Z U:=by
 unfold len;exact_mod_cast X.abs_d_sub_pair Y Z U
@[simp] lemma len_self:len X X=0:=by simp[len]
@[simp] lemma len_aut:len (r X) (r Y)=len X Y:=by unfold len;rw[r.embeds.d]
@[simp] lemma dsq_self:dsq X X=0:=by simp[dsq]
@[simp] lemma dsq_aut:dsq (r X) (r Y)=dsq X Y:=by simp[dsq]
lemma dsq_symm:dsq X Y=dsq Y X:=by unfold dsq;rw[len_symm]
lemma dsq_quad:
  dsq X U+dsq Y Z≤dsq X Z+dsq Y U+dsq X Y+dsq Z U:=by
 have:dsq X U+dsq Y Z≤dsq X Z+dsq Y U+2*len X Y*len Z U:=by
  unfold dsq len;exact_mod_cast X.d_quad Y Z U
 unfold dsq at *
 linarith[sq_nonneg (len X Y-len Z U)]
def half:=X.seg Y (1/2)
lemma half_aut:r (half X Y)=half (r X) (r Y):=r.embeds.seg ..
lemma len_half:len (half X Y) Z≤(len X Z+len Y Z)/2:=by
 unfold len half
 change (X.seg Y (1/2)).d Z≤(X.d Z+Y.d Z)/2
 linarith[X.d_seg Y Z (t:=1/2) (by norm_num) (by norm_num)]
lemma len_disp_half:
  len (half X Y) (r (half X Y))≤(len X (r X)+len Y (r Y))/2:=by
 rw[half_aut]
 change (X.seg Y (1/2)).d ((r X).seg (r Y) (1/2))≤(X.d (r X)+Y.d (r Y))/2
 linarith[X.d_seg_diag Y (r X) (r Y) (t:=1/2) (by norm_num) (by norm_num)]
lemma dsq_half:
  4*dsq (half X Y) Z+dsq X Y≤2*(dsq X Z+dsq Y Z):=by
 change 4*(X.seg Y (1/2)).d Z ^ 2+X.d Y ^ 2≤2*(X.d Z ^ 2+Y.d Z ^ 2)
 linarith[X.d_seg_sq Y Z (t:=1/2) (by norm_num) (by norm_num)]
lemma dsq_disp_half:
  4*dsq (half X Y) (r (half X Y))+2*dsq X Y ≤
   dsq X (r X)+dsq X (r Y)+dsq Y (r X)+dsq Y (r Y):=by
 rw[half_aut]
 have b:=dsq_half (r X) (r Y) (half X Y)
 rw[dsq_aut,dsq_symm,dsq_symm (r X),dsq_symm (r Y)] at b
 linarith[dsq_half X Y (r X),dsq_half X Y (r Y)]
lemma dsq_close {a:(fixed ℝ)} {X Y Z U:V.Pt}
  (h:(Much a (len X Y) 1))(k:(Much a (len Z U) 1))(m:(Grow a (len X Z) 1)):
  (AlmostEq a (dsq X Z) (dsq Y U)):=by
 apply AlmostEq.pow _ m
 exact Grow.trans_much (Grow.of_abs_le ((len_gap X Y Z U).trans (le_abs_self _))) (Much.add h k)
private lemma tails (a:g.R):
  X.tail (r X) a ^ 2+(r X).tail X (-a) ^ 2=X.d (r X)^2+a^2*V.mass:=by
 rw[Pt.tail_sum,Pt.d_shift_sq,r.embeds.tr]
 ring
lemma hinge_discrepancy (a:g.R):
  ((X.tail (r X) a).val-(Y.tail (r Y) a).val)^2 +
   4*dsq (half X Y) (r (half X Y))≤2*(dsq X (r X)+dsq Y (r Y)):=by
 change (X.tail (r X) a-Y.tail (r Y) a)^2 +
  4*((half X Y).d (r (half X Y)))^2≤2*(X.d (r X)^2+Y.d (r Y)^2)
 have one:=pow_le_pow_left₀ (Pt.tail_nonneg ..)
  (X.tail_seg (r X) Y (r Y) a (t:=1/2) (by norm_num) (by norm_num)) 2
 have two:=pow_le_pow_left₀ (Pt.tail_nonneg ..)
  ((r X).tail_seg X (r Y) Y (-a) (t:=1/2) (by norm_num) (by norm_num)) 2
 rw[←r.embeds.seg] at one two
 unfold half
 linarith[tails X r a,tails Y r a,tails (X.seg Y (1/2)) r a,
  sq_nonneg ((r X).tail X (-a)-(r Y).tail Y (-a))]
end Igneous.Sync
end
section
namespace Pas.Depth
open HX
open NSA Growth Obj
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC} {X Y:C.Obj}
open Hom in
lemma dim_image_eq_leak (f:(HX.Hom X Y))(u:X.Sub):
  (f.image u).dim=u.leak f.ker:=by
 rw[←Sub.leak_bot,leak_image,preimage_bot]
open Hom in
lemma leak_image_split (f:(HX.Hom X Y)) (u v:X.Sub):
  (f.image u).leak (f.image v)=(u⊔v).leak f.ker-v.leak f.ker:=by
 rw[Sub.leak_eq,←image_sup,dim_image_eq_leak,dim_image_eq_leak]
variable {B m s t:G.R} [C.Rolls]
lemma leak_roll_eq (hx:X.Free B m)(s₀:0≤ s)(sb:s≤B)(u:X.Sub):
  u.leak (X.rollIm s)=s*m-u.quo.depth s:=by
 rw[Sub.depth_quo,Sub.leak_eq,Sub.leak_eq,top_sup_eq,Sub.dim_top,
  hx.dim_rollIm,max_eq_left s₀,max_eq_left (sub_nonneg.mpr sb),hx.dim]
 ring
lemma leak_roll_ratio (hx:X.Free B m)(s₀:0≤ s)(st:s≤t)(tb:t≤B)
  (u:X.Sub):
  t*u.leak (X.rollIm s)≤ s*u.leak (X.rollIm t):=by
 rw[leak_roll_eq hx s₀ (st.trans tb),leak_roll_eq hx (s₀.trans st) tb]
 linarith only [u.quo.depth_ratio s₀ st]
lemma bar_leak_ratio (hx:X.Free B m)(s₀:0≤ s)(st:s≤t)(tb:t≤B)
  {Y':C.Obj}{f:(HX.Hom X Y)}{g:(HX.Hom X Y')}
  (hf:f.ker=X.rollIm s)(hg:g.ker=X.rollIm t)
  (u:X.Sub){v:X.Sub}{n:G.R}(hv:v.Free B n):
  t*(f.image u).leak (f.image v)≤ s*(g.image u).leak (g.image v):=by
 rw[leak_image_split,leak_image_split,hf,hg,hv.leak_rollIm hx,hv.leak_rollIm hx,
  max_eq_left s₀,max_eq_left (s₀.trans st),
  min_eq_left (st.trans tb),min_eq_left tb]
 linarith only [leak_roll_ratio hx s₀ st tb (u⊔v)]
omit [C.Rolls]
lemma dim_convex (f:(HX.Hom X X)) (L M R:X.Sub)(lm:M≤L)
  (m:f.image L=M)(r:f.image M=R)(W:X.Sub):
  (W⊔M).dim+(W⊔M).dim ≤
  (W⊔L).dim+(W⊔R).dim+(f.image W).leak (W⊔R):=by
 have mr:R≤M:=calc
  R=_:=r.symm
  _≤f.image L:=f.image_mono lm
  _=_:=m
 have g (A B:X.Sub) (ba:B≤A):
   A.leak (W⊔B)=(W⊔A).dim-(W⊔B).dim:=by
  rw[Sub.leak_eq,sup_left_comm,sup_eq_left.mpr ba]
 have t:=(f.image L).leak_triangle (f.image (W⊔M)) (W⊔R)
 have e:(f.image (W⊔M)).leak (W⊔R)=(f.image W).leak (W⊔R):=by
  rw[f.image_sup,r,Sub.leak_eq,Sub.leak_eq,sup_assoc,
   sup_eq_right.mpr (show R≤W⊔R from le_sup_right)]
 have i:=f.leak_image_le L (W⊔M)
 rw[g _ _ lm,m] at i
 rw[m,g _ _ mr,e] at t
 linarith only [i,t]
end Pas.Depth
end
section
namespace Pas
open fwdDiff Function
variable {K:Type*} [Field K]{v:AbsoluteValue K ℝ}
def truncateM (d:ℕ)(f:ℤ→K)(x:ℤ):=
 ∑ j:Fin d,Ring.choose x j• mcoeff f j
lemma isMahler_truncateM (d:ℕ)(f:ℤ→K):IsMahler d (truncateM d f):=
 isMahler_eval _
variable (hv:IsNonarchimedean v)
include hv
lemma truncateM_bound {d:ℕ}{f:ℤ→K}{b:ℝ}
  (h: ∀ x,v (Δ_[1] ^[d] f x)≤b)(x:ℤ):
  v (truncateM d f x-f x)≤b:=by
 have b0:=(v.nonneg _).trans (h 0)
 let S:AddSubgroup K:={
  carrier:={x | v x≤b},add_mem':=fun {x y} hx hy=>(hv x y).trans (max_le hx hy)
  zero_mem':=(map_zero v).le.trans b0
  neg_mem':=fun {x} hx=>(v.map_neg x).le.trans hx
 }
 let q:=QuotientAddGroup.mk' S
 have hq:IsMahler d (fun x=>q (f x)):=by
  funext x;rw[diff_iter_map]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (h x)
 suffices q (truncateM d f x-f x)=0 from
  (QuotientAddGroup.eq_zero_iff (N:=S) _).mp this
 rw[map_sub,sub_eq_zero]
 refine congrFun (((isMahler_truncateM d f).map q).ext hq ?_) x
 intro i;congr 1;exact (newton_nat f i).symm
omit hv
def MBound (v:AbsoluteValue K ℝ) (t a:ℝ)(f:ℤ→K):Prop:=
 ∀ (d:ℕ) (x:ℤ),v (Δ_[1] ^[d] f x)≤a*t^d
namespace MBound
variable {t a b:ℝ} {f g:ℤ→K}
lemma val (hf:MBound v t a f)(x:ℤ):v (f x)≤a:=by simpa using hf 0 x
lemma nonneg (hf:MBound v t a f):0≤a:=(v.nonneg _).trans (hf.val 0)
lemma diff (hf:MBound v t a f):MBound v t (a*t) (Δ_[1] f):=by
 intro d x;rw[mul_assoc,←pow_succ'];exact hf (d+1) x
lemma shift (hf:MBound v t a f)(z:ℤ):MBound v t a (fun x=>f (x+z)):=by
 intro d x;rw[fwdDiff_iter_comp_add];exact hf d _
lemma one (ht:0≤t):MBound v t 1 (fun _=>1):=by
 rintro (_|d) x
 ·simp
 rw[((IsMahler.const (1:K)).mono (Nat.succ_pos d):Δ_[1] ^[d+1] (fun _:ℤ=>(1:K))=0),
  Pi.zero_apply,map_zero,one_mul]
 exact pow_nonneg ht _
include hv
lemma mul (hf:MBound v t a f)(hg:MBound v t b g):
  MBound v t (a*b) (fun x=>f x*g x):=by
 intro d x
 induction d generalizing f g a b with
 | zero=>
  rw[iterate_zero_apply,map_mul,pow_zero,mul_one]
  exact mul_le_mul (hf.val x) (hg.val x) (v.nonneg _) hf.nonneg
 | succ d ih=>
  rw[iterate_succ_apply,show Δ_[1] (fun x=>f x*g x) =
   (fun x=>Δ_[1] f x*g (x+1))+(fun x=>f x*Δ_[1] g x) by
    funext;simp only[Pi.add_apply,fwdDiff,sub_mul,mul_sub,sub_add_sub_cancel],
   fwdDiff_iter_add,Pi.add_apply,pow_succ']
  refine (hv _ _).trans (max_le
   ((ih hf.diff (hg.shift _)).trans_eq ?_)
   ((ih hf hg.diff).trans_eq ?_)) <;> ac_rfl
lemma prod {I:Type*}(ht:0≤t)(f:I→ℤ→K)
  (hf: ∀ i,MBound v t 1 (f i))(s:Finset I):
  MBound v t 1 (fun x=> ∏ i∈s,f i x):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only[Finset.prod_empty];exact one ht
 | @insert i s hi ih=>
  simp only[Finset.prod_insert hi];rw[←one_mul (1:ℝ)]
  exact mul hv (hf i) ih
lemma truncate (h:MBound v t 1 f)(d:ℕ)(x:ℤ):
  v (truncateM d f x-f x)≤t^d:=
 truncateM_bound hv (fun i=>by simpa only[one_mul] using h d i) x
end MBound
end Pas
end
section
namespace Geo
open scoped Classical
inductive Knot
 | L | R | M
 deriving DecidableEq
open Knot
instance:Fintype Knot where
 elems:={L,R,M}
 complete x:=by cases x <;> simp
def coord (t:ℝ):Knot→ℝ
 | L=>0
 | R=>1
 | M=>t
lemma coord_mem {t:ℝ}(ht:t∈Set.Icc 0 1)(k:Knot):coord t k∈Set.Icc 0 1:=by
 cases k
 ·exact ⟨le_rfl,zero_le_one⟩
 ·exact ⟨zero_le_one,le_rfl⟩
 ·exact ht
abbrev Grid (J:Type):=J→Knot
variable {J:Type} {t b:ℝ}
def shave (t:ℝ)(f:Grid J→ℝ)(j:J)(c:ℝ)(k:Knot)(z:Grid J):ℝ:=
 min (f z) (f (Function.update z j k)+(coord t (z j)-coord t k)*c)
private def pt (s:Finset J)(k:Knot)(j:J):Knot:=if j∈s then k else M
private def avg (t:ℝ)(s:Finset J)(f:Grid J→ℝ):=
 (1-t)*f (pt s L)+t*f (pt s R)
private lemma choose_shave (ht:t∈Set.Ioo 0 1)(s:Finset J)(j:J)(hj:j ∉ s)
  (f:Grid J→ℝ):
  ∃ c,avg t s (shave t f j c L)≤(avg t s f+avg t (insert j s) f)/2 ∧
   avg t s (shave t f j c R)≤(avg t s f+avg t (insert j s) f)/2:=by
 have a:=ht.1
 have b:=sub_pos.mpr ht.2
 let h:=(avg t s f-avg t (insert j s) f)/2
 let c:=((1-t)*(f (pt s L)-f (pt (insert j s) L))-h)/((1-t)*t)
 have eqn:c*((1-t)*t)=_:=div_mul_cancel₀ _ (mul_pos b a).ne'
 dsimp only [h,avg] at eqn
 have l k:shave t f j c k (pt s k)≤f (pt (insert j s) k)+(t-coord t k)*c:=by
  have e:Function.update (pt s k) j k=pt (insert j s) k:=by
   funext i
   by_cases hi:i=j
   ·subst i;simp[pt]
   simp[pt,hi]
  rw[shave,e,show coord t (pt s k j)=t by simp[pt,hj,coord]]
  exact min_le_right ..
 have r k z:shave t f j c k z≤f z:=min_le_left ..
 refine ⟨c,?_,?_⟩
 ·unfold avg
  have l':=l L
  rw[coord] at l'
  linarith only [eqn,mul_le_mul_of_nonneg_left l' b.le,
   mul_le_mul_of_nonneg_left (r L (pt s R)) a.le]
 ·unfold avg
  have l':=l R
  rw[coord] at l'
  linarith only [eqn,mul_le_mul_of_nonneg_left l' a.le,
   mul_le_mul_of_nonneg_left (r R (pt s L)) b.le]
lemma bootstrap [Fintype J](ht:t∈Set.Ioo 0 1)
  (Good:(Grid J→ℝ)→Prop)
  (base: ∀ f,f (fun _=>M)<b→Good f)
  (split: ∀ f j c,Good (shave t f j c L)→Good (shave t f j c R)→Good f)
  (f:Grid J→ℝ)
  (hf:(1-t)*f (fun _=>L)+t*f (fun _=>R)<b):
  Good f:=by
 suffices aux: ∀ s f,¬Good f→b≤avg t s f by
  by_contra hd
  refine hf.not_ge ?_
  have p (k):pt Finset.univ k=(fun _:J=>k):=by ext;simp[pt]
  simpa only[avg,p] using aux Finset.univ f hd
 clear hf f
 intro s
 induction s using Finset.induction with
 | empty=>
  intro f hf
  have p (k):pt ∅ k=(fun _:J=>M):=by ext;simp[pt]
  simpa[avg,p,←add_mul] using le_of_not_gt (mt (base f) hf)
 | @insert j s hj ih=>
  intro f hf
  let A:=avg t s '' {g | ¬ Good g∧g≤f}
  have hn:A.Nonempty:=⟨_,f,⟨hf,le_rfl⟩,rfl⟩
  have low: ∀ x∈A,b≤x:=by rintro _ ⟨g,hg,rfl⟩;exact ih g hg.1
  suffices 2*sInf A-avg t (insert j s) f≤ sInf A by
   linarith[le_csInf hn low]
  apply le_csInf hn
  rintro _ ⟨g,⟨ng,hg⟩,rfl⟩
  obtain ⟨c,hL,hR⟩:=choose_shave ht s j hj g
  have bound (k) (nk: ¬Good (shave t g j c k)):sInf A≤avg t s (shave t g j c k):=
   csInf_le ⟨b,fun _=>low _⟩ ⟨_,⟨nk,fun z=>le_trans (min_le_left ..) (hg z)⟩,rfl⟩
  have mono:avg t (insert j s) g≤avg t (insert j s) f:=
   (add_le_add) (mul_le_mul_of_nonneg_left (hg _) (sub_nonneg.mpr ht.2.le))
    (mul_le_mul_of_nonneg_left (hg _) ht.1.le)
  by_cases h:Good (shave t g j c L)
  ·linarith only [hR,mono,bound R (mt (split g j c h) ng)]
  ·linarith only [hL,mono,bound L h]
end Geo
end
section
namespace Square
namespace Tin
open Real
def side (x:ℝ):ℕ:= ⌈exp x⌉₊
lemma side_pos (x:ℝ):0< side x:=by unfold side;positivity
instance (x:ℝ):NeZero (side x):=⟨(side_pos x).ne'⟩
lemma side_lo (x:ℝ):exp x≤ side x:=Nat.le_ceil _
lemma side_hi (x:ℝ):(side x:ℝ)<exp x+1:=
 Nat.ceil_lt_add_one (exp_pos _).le
lemma log_side_lo (x:ℝ):x≤log (side x):=by
 simpa using log_le_log (exp_pos _) (side_lo x)
lemma log_side_hi {x:ℝ}(hx:0≤x):log (side x)≤x+1:=by
 apply (log_le_iff_le_exp (Nat.cast_pos.mpr (side_pos _))).mpr
 rw[exp_add]
 nlinarith[side_hi x,add_one_le_exp 1,add_one_le_exp x]
abbrev X (x:ℝ):=Fin (side x)
def put {x}(i:X x):ℤ:=i.val
def In (x:ℝ)(n:ℤ):=0≤n∧(n:ℝ)<exp x
lemma in_put {x}(i:X x):In x (put i):=
 ⟨Int.natCast_nonneg _,by simpa[put] using Nat.lt_ceil.mp i.isLt⟩
lemma inj_put (x:ℝ):Function.Injective (@put x):=
 fun _ _ h=>Fin.ext (Int.ofNat_inj.mp h)
lemma In.surj {x n}(h:In x n): ∃ i:X x,put i=n:=
 ⟨⟨n.toNat,Nat.lt_ceil.mpr (by rw[←Int.cast_natCast,Int.toNat_of_nonneg h.1];exact h.2)⟩,
  Int.toNat_of_nonneg h.1⟩
lemma In.abs {x n}(h:In x n): |(n:ℝ)| < exp x:=
 (abs_of_nonneg (show (0:ℝ)≤n by exact_mod_cast h.1)).symm ▸ h.2
lemma In.diam {x m n}(h:In x m)(k:In x n):
  |(m:ℝ)-n| < exp x:=by
 obtain ⟨a,b⟩:=h
 obtain ⟨c,d⟩:=k
 have:(0:ℝ)≤n:=by positivity
 have:(0:ℝ)≤ m:=by positivity
 rw[abs_lt];constructor <;> linarith
lemma mod_inj {m n:ℤ}{d:ℕ}(h: |(m:ℝ)-n| < d)
  (k:(m:ZMod d)=n):m=n:=by
 have r: |m-n| < (d:ℤ):=by exact_mod_cast h
 have dvd:(d:ℤ) ∣ m-n:=
  Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp k.symm)
 by_contra g
 exact r.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr g)) (by simpa using dvd))
variable {α I:Type} [Finite I] [Finite α] [Nonempty α]
lemma log_card {x:ℝ}{f:α→I→ℤ}(hf:Function.Injective f)
  (h: ∀ a b i,|(f a i:ℝ)-f b i| < exp x):
  log (Nat.card α)≤Nat.card I*log (side x):=by
 have c:=Nat.card_le_card_of_injective (fun a i=>(f a i:ZMod (side x)))
  (fun _ _ e=>hf (funext fun i=>
   mod_inj ((h _ _ i).trans_le (side_lo _)) (congrFun e i)))
 rw[Nat.card_fun,Nat.card_zmod] at c
 simpa[log_pow] using log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr c)
lemma log_card_le {x:ℝ}(hx:0≤x){f:α→I→ℤ}(hf:Function.Injective f)
  (h: ∀ a i,|(f a i:ℝ)| ≤ exp x):
  log (Nat.card α)≤Nat.card I*(x+2):=by
 refine le_trans (log_card (x:=x+1) hf (fun a b i=> ?_))
  (mul_le_mul_of_nonneg_left
   ((log_side_hi (by positivity)).trans_eq (by ring)) (by positivity))
 rw[exp_add]
 apply lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (h _ i) (h _ i)))
 nlinarith[add_one_lt_exp (one_ne_zero:(1:ℝ)≠0),exp_pos x]
end Tin
end Square
end
section
namespace Arena.Envelope
open NSA Growth HX
variable {G h g:Scale}{κ:HX.Sig G}{C:HX G κ}{V:C.View g}{e:g≤h∧h≤G}
 (E:Envelope (V.refine e)) {X Y:(V.refine e).Pt}
set_option maxHeartbeats 450000 in
private lemma fits (x:X.Fits g):g.Mod (E.D X).val:=by
 have u:=((V.drop e).norm x).mod.pow 2
 refine D37.md (g:=g) (G:=h) (x:=E.D X) (y:=X.norm^2) ?_ (E.D.nonneg X) ?_
 ·rwa[Scale.R.val_pow]
 linarith only [E.D_bound X,E.D.nonneg X,sq_nonneg (E.P X).norm]
private def chip (x:V.Pt):=g.res (E.D (V.drop_onto e x).choose).val
private lemma tracks_chip' (x:V.Pt)(p:X.Fits g)
  (dx:V.drop e X=x):Tracks (E.D X) (E.chip x):=by
 unfold chip
 obtain ⟨q,dy⟩:=(V.drop_onto e x).choose_spec
 generalize (V.drop_onto e x).choose=Y at *
 have d:=((V.drop e).eq_iff p q).mp (dx.trans dy.symm)
 apply AlmostEq.trans _ (Scale.res_approx (E.fits q))
 have f (Z:(V.refine e).Pt) (a:Z.Fits g):g.Mod (E.radius Z).val:=
  D37.md ((V.drop e).norm a).mod (E.radius_props Z).1 (E.radius_le Z)
 apply (d.mul_mod ((f X p).add (f Y q))).entry24
 rw[←Scale.R.val_sub,←Scale.R.val_abs,←Scale.R.val_add,←Scale.R.val_mul,Scale.R.val_le,mul_comm]
 exact (E.abs_D_sub X Y).trans (mul_le_mul_of_nonneg_right
  (half_le_self (add_nonneg (E.radius_props X).1 (E.radius_props Y).1)) (X.d_nonneg Y))
private lemma tracks_chip (p:X.Fits g):
  Tracks (E.D X) (E.chip (V.drop e X)):=
 E.tracks_chip' _ p rfl
private lemma legal_chip:Legal E.chip:=by
 apply legal_fun;intro I x hx
 obtain ⟨F,l,r⟩:=Obj.projects_choose hx.asLegal
 let X (i):=(V.refine e).project (F i) ((r i).fits.up e.1)
 have t (i):Tracks (E.D (X i)) (E.chip (x i)):=
  E.tracks_chip' _ (V.fits_refine e ((V.refine e).projects_project ..) (r i).fits)
   ((V.drop_project e (r i).fits).trans (r i).eq)
 have u:Plot X:=((Obj.legal_project.map (legal_all (V.refine e)).plot).app
  (l.map (plot_id _))).app (plot_proof _)
 obtain ⟨a,p⟩:=(E.D.legal_to.map u).asLegal.approxRes
 apply plot_iff_legal.mpr
 exact legal_of_approx a (isInternal_arr a).legal fun i=>
  AlmostEq.trans (Scale.Tiny.mono (p i) e.1) (t i)
private lemma penalty_chip (I:NSA.Obj.{3})(x:I→V.Pt)(hx:Richly x):
  Penalty (fun i=>E.chip (x i)):=by
 by_cases w:C.Wealth
 ·obtain ⟨F,r,m,rfl⟩:=Obj.rich_projects hx
  let y (i):=(V.refine e).project (F i) ((m i).up e.1)
  have v:Petit (fun _:I=>V.refine e):=
   ⟨legal_fun fun _ _ _=>(legal_all _).plot,OnKernel.all fun _ _=>HEq.rfl⟩
  refine (E.D.penalty I y (Obj.rich_project v r)).coarsen e.1 (fun i=> ?_)
  have t:Tracks (E.D (y i)) (E.chip (V.project (F i) (m i))):=
   E.tracks_chip' _ (V.fits_refine e ((V.refine e).projects_project ..) (m i))
    (V.drop_project e (m i))
  exact t
 ·have px:=Obj.petit_of_not hx w
  have l:=E.legal_chip
  generalize E.chip=f at *
  exact Petit.global (f:=fun i=>f (x i)) ⟨legal_fun fun _ _ h=>l.map (px.legal.map h),
   px.small.mp fun _ _ e=>heq_of_eq (congrArg f (eq_of_heq e))⟩ |>.penalty
private lemma carry (e:g≤h)(c:g.R):Tracks (h.res c.val) c:=
 Scale.Tiny.mono (AlmostEq.symm (Scale.res_approx (c.mod.mono e))) e
set_option maxHeartbeats 850000 in
def shell:Loss V where
 toFun:=E.chip
 legal_to:=E.legal_chip
 penalty:=E.penalty_chip
 convex x y c p q:=by
  obtain ⟨X,a,rfl⟩:=V.drop_onto e x
  obtain ⟨Y,b,rfl⟩:=V.drop_onto e y
  let C:=h.res c.val
  have t:=carry e.1 c
  have m:=c.mod.mono e.1
  have p':0≤C:=B35.nonneg m (D37.lo p)
  have q':C≤1:=by
   rw[←h.res_one]
   have v:=Scale.R.val_le.mpr q
   rw[Scale.R.val_one] at v
   exact B35.res m h.mod_one v
  rw[←(V.drop e).seg a b t]
  have l:=E.tracks_chip a
  have r:=E.tracks_chip b
  have s:=E.tracks_chip (a.seg b C)
  have u:=g.mod_one.sub t.mod
  have v:=Scale.R.val_le.mpr (E.D.convex X Y p' q')
  simp only[Scale.R.val_add,Scale.R.val_mul,Scale.R.val_sub,Scale.R.val_one] at v
  have k:=B35.res s.mod ((u.mul l.mod).add (t.mod.mul r.mod)) v
  rwa[s.eq,Scale.res_add (u.mul l.mod) (t.mod.mul r.mod),Scale.res_mul u l.mod,
   Scale.res_mul t.mod r.mod,Scale.res_sub g.mod_one t.mod,Scale.res_one,t.eq,l.eq,r.eq] at k
 shift x c:=by
  obtain ⟨X,a,rfl⟩:=V.drop_onto e x
  have t:=carry e.1 c
  rw[←(V.drop e).shift a t]
  have m:=E.tracks_chip (a.shift t.mod)
  rw[E.D.shift] at m
  exact m.eq.symm.trans (E.tracks_chip a).eq
 sort x y:=by
  obtain ⟨X,a,rfl⟩:=V.drop_onto e x
  obtain ⟨Y,b,rfl⟩:=V.drop_onto e y
  rw[←(V.drop e).inf a b,←(V.drop e).sup a b]
  have l:=E.tracks_chip a
  have r:=E.tracks_chip b
  have i:=E.tracks_chip (a.inf b)
  have s:=E.tracks_chip (a.sup b)
  have v:=Scale.R.val_le.mpr (E.D.sort X Y)
  simp only[Scale.R.val_add] at v
  have k:=B35.res (i.mod.add s.mod) (l.mod.add r.mod) v
  rwa[Scale.res_add i.mod s.mod,Scale.res_add l.mod r.mod,i.eq,s.eq,l.eq,r.eq] at k
 nonneg x:=by
  obtain ⟨X,a,rfl⟩:=V.drop_onto e x
  rw[←(E.tracks_chip a).eq]
  exact B35.nonneg (E.fits a) (D37.lo (E.D.nonneg X))
 zero:=by
  have t:=E.tracks_chip Pt.fits_zero
  rw[E.D.zero,(V.drop e).zero] at t
  exact t.eq.symm.trans g.res_zero
lemma tracks_shell (p:X.Fits g):
  Tracks (E.D X) (E.shell (V.drop e X)):=E.tracks_chip p
lemma invariant_shell (u:V.carrier.Aut)
  (h: ∀ X,E.D ((V.refine e).act u X)=E.D X) (x):
  E.shell (V.act u x)=E.shell x:=by
 obtain ⟨X,a,rfl⟩:=V.drop_onto e x
 rw[←V.drop_act e a]
 have b:((V.refine e).act u X).Fits g:=
  let ⟨_,m,q⟩:=a;⟨_,m,(((V.refine e).act u).box ..).mpr q⟩
 have t:=E.tracks_shell b
 rw[h] at t
 exact t.eq.symm.trans (E.tracks_shell a).eq
end Arena.Envelope
end
section
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
namespace SQ.Fixture
variable {z:Station}(k:Fixture z)
variable {s:Slot}
abbrev bank (s:Slot):=z.slot s 0 k.base
lemma d_upper (hs:s.Mod z.u) (U):
  pinLE (z.u.v) ((k.bank s).d U) (k.tax s):=by
 simpa using k.base_upper hs z.u.mod_zero U
lemma vol_upper (hs:s.Mod z.u):pinLE (z.u.v) ((k.bank s).vol) (k.tax s):=by
 simpa only[Bundle.d_top] using k.d_upper hs ⊤
lemma bank_covers (s:Slot):z.tax s≤k.tax s:=by
 rw[k.tax_add]
 exact le_add_of_nonneg_right (mul_nonneg k.extra_bounds.1 s.self_pos.le)
lemma vol_lower (hs:s.Mod z.u):pinLE (z.u.v) (-k.tax s) ((k.bank s).vol):=by
 have l:=k.base_vol_lower (z.live hs) z.u.mod_zero
 rw[zero_mul,add_zero] at l
 exact B35.seq (B35.le (neg_le_neg ((le_add_of_nonneg_left
  (mul_nonneg (zero_le_one.trans z.bound_K0.1) s.self_pos.le)).trans
  ((z.tax_covers s).trans (k.bank_covers s))))) l
private lemma taxM (hs:s.Mod z.u):z.G.Mod (k.tax s):=
 (B35.unif k.K_bounds.2 z.G).mul ((Slot.self35 hs).mono z.ug35)
lemma bank_window (hs:s.Mod z.u){F:(z.X s).Flag}(hf:F.box 1)
  (lower: ∀ x,pinLE (z.u.v) (-(3*k.tax s)) ((k.bank s).d (F.cut x))):
  pinLE (z.u.v) (-(7*k.tax s)) ((k.bank s).dg F):=by
 have a:=B35.twoMod z.G
 have m:z.G.Mod (-(3*k.tax s)):=by
  rw[show (3:Hy ℝ)=2+1 by norm_num]
  exact ((a.add z.G.mod_one).mul (k.taxM hs)).neg
 have e:=Scale.res_approx m
 have u:=(k.bank s).dg_window_lower z.ug35 z.u.mod_one.neg z.u.mod_one hf
  (by norm_num)
  (k:=z.roof.fast) (c:=z.G.res (-(3*k.tax s))) (by
   intro x _ _
   exact (C38.pass z.ug35).mpr (B35.seq (B35.right z.ug35 e) (lower x)))
 rw[Scale.res_neg,Scale.res_one] at u
 have t:=(C38.pass z.ug35).mp u
 simp only[Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_neg,Scale.R.val_one] at t
 have w:=B35.left z.ug35 e
 exact B35.combine (B35.plus w w) (B35.plus t (k.vol_upper hs)) (by linarith only)
lemma bank_upper (hs:s.Mod z.u){F:(z.X s).Flag}(hf:F.box 2):
  pinLE (z.u.v) ((k.bank s).dg F) (6*k.tax s):=by
 have a:=B35.twoMod z.u
 have e:=Scale.res_approx (k.taxM hs)
 have u:=(k.bank s).dg_window_upper z.ug35 a.neg a hf
  (by norm_num)
  (k:=z.roof.fast) (c:=z.G.res (k.tax s)) (by
   intro x _ _
   exact (C38.pass z.ug35).mpr (B35.seq (k.d_upper hs (F.cut x)) (B35.left z.ug35 e)))
 rw[Scale.res_neg,Scale.res_ofNat] at u
 have t:=(C38.pass z.ug35).mp u
 simp only[Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_neg,Scale.R.val_ofNat] at t
 have w:=B35.right z.ug35 e
 have r:=B35.plus w w
 have h:=k.vol_lower hs
 exact B35.combine (B35.plus r r) (B35.plus t (B35.plus h h)) (by linarith only)
lemma range_lower (hs:s.Mod z.u)(f:(HX.Hom (z.X s) (z.X s)))
  (h:(k.bank s).Budget z.u (k.bank s) f 0):
  pinLE (z.u.v) (-(3*k.tax s)) ((k.bank s).d f.range):=by
 have g:=h.grade ⊤ ⊥
 simp[Hom.pass,Hom.stop,Bundle.d_top,Bundle.d_bot] at g
 exact B35.combine (B35.plus (k.vol_lower hs) (k.d_upper hs f.ker)) g (by
  linarith only [show 0≤k.tax s from mul_nonneg (zero_le_one.trans k.K_bounds.1) s.self_pos.le])
end SQ.Fixture
end
section
open NSA Growth Tally HX HX.Obj
namespace SQ
open Square Square.Curve
namespace Correction.Label
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{W:Curve C H t}{q:Correction t}
variable {X:C.Obj}{X':HPrime→H.Obj}(a:q.Label W X X')
variable [W.Sound] [C.Compact]
open Bundle
lemma mod_gap_of_vol {g:Scale}
  (v:g.Mod (a.raw.vol-a.out.vol:G.R)) (U):
  g.Mod (a.raw.d U-a.out.d U:G.R):=by
 have bot:=a.volume
 have m (V):g.Mod (a.raw.mark V-a.out.mark V:G.R):=by
  rw[mark_out,mark]
  rw[sub_sub_cancel]
  have b:=Growth.Much.abs_lt bot
  have c:=Growth.Much.abs_lt (a.cost_cont (V:=V) (U:=⊤) (by
   rw[Sub.leak_top,Scale.R.val_zero];exact t.r.tiny_zero))
  rw[abs_one] at b
  rw[abs_one] at c
  rw[Scale.R.val_sub] at v
  exact B35.down (v.add (B35.twoMod g)) (D37.lo (a.cost_nonneg V)) (by
   linarith only [(abs_lt.mp b).1,(abs_lt.mp b).2,(abs_lt.mp c).2,
    le_max_left ((a.cost V).val-(a.cost ⊤).val) 0])
 have k (U):g.Mod (a.raw.clip U t.fast-a.out.clip U q.roof.fast:G.R):=by
  obtain ⟨V,hv⟩:=a.raw.best U t.fast
  obtain ⟨Y,hy⟩:=a.out.best U q.roof.fast
  have vy:=hy.clip
  have vv:=a.out.le_clip U V q.roof.fast
  rw[show q.roof.fast.rate=t.fast.rate from rfl] at vy vv
  refine D37.mid (m Y) (m V) ?_ ?_
  ·linarith only [vy,a.raw.le_clip U Y t.fast]
  ·linarith only [hv.clip,vv]
 unfold d
 rw[sub_sub_sub_comm,Scale.R.val_sub]
 exact (k U).sub (k ⊥)
end Correction.Label
namespace Setup
variable {z:Station}(k:Setup z){s:Slot}{x:(fixed ℝ)}
variable (hs:s.Good k.f)(hx:k.f.Mod x)
include hs hx
lemma gap_volume_coat:k.W.Mod (z.slot s x k.coat).vol:=by
 let w:=z.fare k.p₀ (- (k.offset:(fixed ℤ)))
 have e:=z.fare_neg_exp k.p₀ k.offset
 have mw:k.W.Mod w:=by unfold w;rw[e];exact k.fare38.neg
 have m:=(hx.mono k.fu37).sub (mw.mono k.wu38)
 have j:=Slot.later35 hs.1 k.fu37
 have h:=z.twist_vol j k.has₀ m k.worn_base
  (e:=-(k.offset:(fixed ℤ))) (by
   have v:=mw.mono k.wu38
   unfold w at v
   rw[z.fare_eq] at v
   exact B35.fareUndo k.p₀.log_bounds.1 v)
 change AlmostEq _ _ ((z.slot s (x-w+w) k.coat).vol:(fixed ℝ)) at h
 rw[sub_add_cancel] at h
 have n:=(Slot.nu35 hs.1).mono k.fw38.le
 have r:=((hx.mono k.fw38.le).sub mw).mul n
 apply B35.subeq (B36.anti (B35.left k.wu38 h) (B35.right k.wu38 h))
 exact B35.bounded ((((Slot.mu35 hs.1).mono k.fw38.le).mul n).neg.add r)
  (((k.modTax35 hs.1).mono k.fw38.le).add r) (B35.weaken k.wu38 (k.base_vol_lower (z.live j) m))
  (B35.weaken k.wu38 (k.base_vol_upper j m))
lemma gap_coat (U):
  k.W.Mod ((z.slot s x k.base).d U-(z.slot s x k.coat).d U:z.G.R):=by
 let a:=z.slot s x k.base
 let b:=z.slot s x k.coat
 have p:(AlmostEq z.r.v (a.pole b (Hom.id _):(fixed ℝ)) 0):=by
  exact (z.slot_shrink (k.live38 hs) x k.worn_base k.ready_coat.worn
   (k.base_under_pad s _)).pole_zero
 have l:=a.grade b (Hom.id _) ⊤ U
 have u:=a.grade b (Hom.id _) U ⊥
 rw[Hom.id_stop,Hom.id_pass] at u
 simp at l u
 have w:=k.wu38.trans z.ur35
 have d:=B35.left w p
 have r:=w.trans z.on_h.2.le
 rw[Scale.R.val_sub]
 refine B35.bounded (((k.mod_base_vol hs hx).mono k.fw38.le).sub (k.gap_volume_coat hs hx)) k.W.mod_zero ?_ ?_
 ·exact B35.combine (B35.weaken r l) d (by apply le_of_eq;unfold a b;abel)
 ·exact B35.combine (B35.weaken r u) d (by apply le_of_eq;unfold a b;abel)
variable [Passage]
lemma gap_degree (U):
  k.W.Mod ((k.body s x).d U-(z.slot s x k.base).d U:z.G.R):=by
 have v:k.W.Mod ((z.slot s x k.coat).vol-(k.body s x).vol:z.G.R):=by
  rw[Scale.R.val_sub]
  exact (k.gap_volume_coat hs hx).sub ((B35.approx (k.body_vol hs hx) (k.mod_base_vol hs hx)).mono k.fw38.le)
 have g:k.W.Mod ((z.slot s x k.coat).d U-(k.body s x).d U:z.G.R):=
  (k.label s x k.coat).mod_gap_of_vol v U
 have u:=k.gap_coat hs hx U
 rw[Scale.R.val_sub] at g u ⊢
 simpa only[sub_add_sub_cancel,neg_sub] using (u.add g).neg
end Setup
end SQ
end
end RankCircuits
section
namespace EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Usher NumberField
variable {K L J:Type} [Field K]
def Blurred (A:Matrix L L K)(m:ℕ):=
 ∃ B,Integral B∧A=(m:K)• B
lemma blurred_zero (m:ℕ):Blurred (0:Matrix L L K) m:=
 ⟨0,integral_zero,by rw[smul_zero]⟩
lemma blurred_multiple {A:Matrix L L K}(h:Integral A)
  {m n:ℕ}(dv:m ∣ n):Blurred ((n:K)• A) m:=by
 obtain ⟨l,rfl⟩:=dv
 rw[Nat.cast_mul,mul_smul]
 exact ⟨_,h.smul (isIntegral_natCast _),rfl⟩
variable [Fintype L]
lemma Blurred.act {A:Matrix L L K}{m:ℕ}(h:Blurred A m)
  (x:L→𝓞 K): ∃ y,Track.act A x=m• y:=by
 obtain ⟨B,h,rfl⟩:=h
 refine ⟨Track.act B x,?_⟩
 have e:=Track.coe_act (h.smul (isIntegral_natCast m)) x
 rw[Matrix.smul_mulVec,←Track.coe_act h x] at e
 funext i
 rw[Pi.smul_apply,nsmul_eq_mul]
 ext
 push_cast
 exact congrFun e i
variable [NumberField K] [Fintype J]
lemma blurred_coord {a:Cols K L J}{m:ℕ}(h: ∀ j σ,Blurred (a j σ) m)
  (k:Kit K) (σ) (x) (i):
  (k.coord L (columns a 1 σ x) i:ZMod m)=0:=by
 obtain ⟨y,hy⟩: ∃ y,columns a 1 σ x=m• y:=by
  choose y hy using fun j=>(h j σ).act (x j)
  exact ⟨∑ j,y j,by simp[columns,hy,Finset.smul_sum]⟩
 rw[hy,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
 simp
end Rect
end EllipticRank.Casting
end
namespace RankCircuits
section
namespace Filing
open Igneous OAI.NumberTheory.EllipticRank.Casting
abbrev stage (z:Filing)(h:10^12≤z.K0):Soundstage where
 k:=z.k
 kit:=z.staff.kit
 K0:=z.K0
 n:=Camp.main.n
 bar:=Camp.main.r.v
 L:=z.lanes
 primes:=Camp.main.primes
 q:=z.params.q
 size:={
  complex:=z.ambient.complex
  bound_K0:=⟨h,z.bound_K0.2⟩
  bar:=rfl
  n:=rfl
  lanes:=z.lanes_card
  q_mem:=z.params.q_mem
  small:=z.params.small
  num:=fun p hp=>(Camp.main.mem_primes p).mp hp
  log_dg:=z.params.fits.log_dg
  rd:=z.params.fits.rd
  kit:=z.params.fits.kit
  ram:=z.params.fits.ram }
lemma finish_stage (z:Filing) (h):(z.stage h).finish=z.params:=rfl
end Filing
end
section
namespace Square.Station
open NSA Growth HX HX.Obj Pas
variable (z:Station)(s:Slot)(p:HPrime)(i:(fixed ℕ))
def vault:z.H.Obj:=
 (z.powY s p .canon i).range.quo
def vl:(HX.Hom (z.Y s p .canon) (z.vault s p i)):=
 (z.powY s p .canon i).range.proj
lemma legal_vault:Legal z.vault:=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun J u _ d=> ?_
 have s:=(a.reindex r).reindex u
 have p:=b.reindex u
 have y:=((z.legal_Y.map s).app p).app (legal_all Mode.canon).plot
 have f:=(((z.legal_powY.map s).app p).app (legal_all Mode.canon).plot).app d
 exact (Sub.legal_quo.map y).app (((Hom.legal_range.map y).app y).app f)
lemma legal_vl:Legal z.vl:=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun J u _ d=> ?_
 have s:=(a.reindex r).reindex u
 have p:=b.reindex u
 have y:=((z.legal_Y.map s).app p).app (legal_all Mode.canon).plot
 have f:=(((z.legal_powY.map s).app p).app (legal_all Mode.canon).plot).app d
 exact (Sub.legal_proj.map y).app (((Hom.legal_range.map y).app y).app f)
lemma vl_surjective:(z.vl s p i).Surjective:=
 (z.powY s p .canon i).range.proj_surjective
lemma vl_ker:(z.vl s p i).ker=(z.powY s p .canon i).range:=
 (z.powY s p .canon i).range.proj_ker
def etch (U:(z.X s).Sub):(z.vault s p i).Sub:=
 (z.vl s p i).image (z.paint s p .canon U)
lemma legal_etch:Legal z.etch:=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ d=>
  plot_fun fun J v _ t=> ?_
 have s:=((a.reindex r).reindex u).reindex v
 have p:=(b.reindex u).reindex v
 have y:=((z.legal_Y.map s).app p).app (legal_all Mode.canon).plot
 have l:=((z.legal_vl.map s).app p).app (d.reindex v)
 have w:=((z.legal_vault.map s).app p).app (d.reindex v)
 exact (((Hom.legal_image.map y).app w).app l).app
  ((((z.legal_paint.map s).app p).app (legal_all Mode.canon).plot).app t)
lemma dim_etch_eq (U:(z.X s).Sub):
  (z.etch s p i U).dim=(z.paint s p .canon U).leak (z.powY s p .canon i).range:=by
 rw[etch,Depth.dim_image_eq_leak,vl_ker]
variable {p}
lemma etch_mono (hp:z.Has p):Monotone (z.etch s p i):=
 fun _ _ e=>(z.vl s p i).image_mono ((z.home s .canon).red_mono hp e)
lemma etch_bot (hp:z.Has p):z.etch s p i ⊥ = ⊥ := by
 rw[etch,paint,(z.home s .canon).red_bot hp,Hom.image_bot]
lemma etch_top (hp:z.Has p):z.etch s p i ⊤ = ⊤ := by
 rw[etch,paint,(z.home s .canon).red_top hp]
 exact (z.vl_surjective s p i).range
lemma leak_etch_le (hp:z.Has p) (U V:(z.X s).Sub):
  (z.etch s p i U).leak (z.etch s p i V) ≤
   (z.etch s p i (U⊔V)).dim-(z.etch s p i V).dim:=by
 rw[Sub.leak_eq]
 exact sub_le_sub_right (Sub.dim_mono (sup_le (z.etch_mono s i hp le_sup_left)
  (z.etch_mono s i hp le_sup_right))) _
end Square.Station
end
section
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
namespace SQ.Fixture
variable {z:Station}(k:Fixture z)
variable {s:Slot}
lemma bank_join {F B:(z.X s).Flag}(hf:F.box 1)(hb:B.box 1)
  {x ma}(p:0<x)(a:x≤1){c:(fixed ℝ)}(l:0≤c)
  (f:pinLE (z.u.v) (-c) ((k.bank s).dg F))
  (b:pinLE (z.u.v) (-c) ((k.bank s).dg B)):
  pinLE (z.u.v) (-(2*c)) ((k.bank s).dg (F.scale x ma+B)):=by
 have m:=B35.down z.u.mod_one p.le a
 have u:=z.ur35.trans z.on_h.2.le
 have g:=(k.bank s).dg_add ((hf.scale x ma).fits (((m.max z.u.mod_zero).mul z.u.mod_one).mono u))
  (hb.fits (z.u.mod_one.mono u))
 rw[dg_scale] at g
 have q:=B35.nonneg ma p.le
 rw[max_eq_left q] at g
 have t:=B35.weaken u ((C38.pass z.on_G.2.1.le).mp g)
 rw[Scale.R.val_add,Scale.R.val_mul] at t
 have r:=B35.res ma z.G.mod_one a
 rw[Scale.res_one] at r
 have ra:=Scale.R.val_le.mpr r
 rw[Scale.R.val_one] at ra
 have s0:=Scale.R.val_le.mpr q
 rw[Scale.R.val_zero] at s0
 refine B35.seq ?_ t
 refine B35.combine (B35.width f (B35.resMod z.ug35 m)) b ?_
 linarith only [mul_le_mul_of_nonneg_left ra l,
  mul_le_mul_of_nonneg_right (le_max_right 0 (-c-((k.bank s).dg F).val)) s0]
lemma bank_move {F:(z.X s).Flag}(hf:F.box 2)
  (g:(z.X s).Aut){c:(fixed ℝ)}(bud:(k.bank s).Budget z.u (k.bank s) g.hom c):
  pinLE (z.u.v) ((k.bank s).dg F) ((k.bank s).dg (g.move F)+4*c):=by
 have m:=B35.twoMod z.roof.h
 have a:=(k.bank s).dg_auto g hf (by norm_num) z.roof.fast m.neg m
 rw[Scale.res_neg,Scale.res_ofNat] at a
 have t:=B35.weaken (z.ur35.trans z.on_h.2.le) ((C38.pass z.on_G.2.1.le).mp a)
 simp only[Scale.R.val_add,Scale.R.val_mul,Scale.R.val_neg,Scale.R.val_sub,Scale.R.val_ofNat] at t
 have b:=B35.plus bud.pole bud.pole
 exact B35.combine t (B35.plus b b) (by linarith only)
end SQ.Fixture
end
end RankCircuits
end OAI.NumberTheory
end
