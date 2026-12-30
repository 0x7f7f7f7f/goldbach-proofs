import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P095
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P096
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
lemma OAI.NumberTheory.RFS.closure_induction {α:Type*} [TopologicalSpace α] {A:Set α}
    {P:α->Prop} (x:α) (hx:x∈closure A) (hc:IsClosed {x | P x})
    (h:∀ x∈A,P x):P x :=
  closure_minimal (λ _=>h _) hc hx
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D:Script} [TapeTheory] [FlagTheory.{1}] [BasicPriceTheory]
 (S:FinSum D) {p:Nat.Primes} (hp:Unram D.K p)
variable {Q R:VPlace D.K p->S.State}
include hp
section
variable (h:∀ v,Simple (Q v))
include h
lemma bid_le {X:S.states} (hX:S.Nice X) :
  S.bid Q X<=pair (S.price Q) (indic X):=by
 obtain ⟨g,hg⟩:=exists_common_levels h
 rw [S.bid_eq hg (S.adm X), <- S.pair_rawFlag,S.rawFlag_indic,S.raw_price hp hg,
  pair_shift_left,len_ind]
 exact add_le_add (S.tape.deg_le_pair _ hX.small) le_rfl
lemma bid_cut_price (t) :
  S.bid Q (cut (S.price Q) t:S.states).val =
   pair (S.price Q) (ind (cut (S.price Q) t)):=by
 obtain ⟨g,hg⟩:=exists_common_levels h
 let X:S.states:=cut (S.price Q) t
 change S.bid Q X=pair (S.price Q) (indic X)
 have k:S.tape.Opt (S.charges g Q) (g.hi - t) X:=by
  rw [show X.val=_ from S.cut_price' hp hg t]
  exact (S.tape.delay_good _).opt_leader _
 rw [S.bid_eq hg (S.adm X), <- S.pair_rawFlag,S.rawFlag_indic,S.raw_price hp hg,
  pair_shift_left,len_ind,S.tape.deg_eq_pair k]
lemma nice_cut_price_simple (t):S.Nice (cut (S.price Q) t:S.states).val :=
 let ⟨_,hg⟩:=exists_common_levels h
 S.nice_cut_price hp hg t
end
lemma support_price (Q:VPlace D.K p->S.State) {X:S.states} (hX:S.Nice X) :
   ∑ v,v.weight*pair (Q v) (indic X) ≤
    pair (S.price Q) (indic X)+S.tape.ht X:=by
 refine closure_induction (P:=λQ => ∑ v,v.weight*pair (Q v) (indic X) ≤
   pair (S.price Q) (indic X)+S.tape.ht X) Q (dense_simple.rank_forall_mem _ Q)
   (isClosed_le (continuous_finsetSum _ λv _=>continuous_const.mul
    ((continuous_apply v).pair continuous_const))
    (((S.continuous_price hp).pair continuous_const).add continuous_const)) (λQ h => ?_)
 · have b:=S.bid_le hp h hX
   rw [bid,S.tape.deg_nil] at b
   linarith [S.le_gain h [] X]
lemma support_cheap (Q:VPlace D.K p->S.State) {X} (hX:S.Cheap X) :
  ∑ v,v.weight*pair (Q v) (indic X)<=pair (S.price Q) (indic X):=by
 simpa only [hX.raw.ht,add_zero] using S.support_price hp Q hX.nice
omit hp [BasicPriceTheory] in
private lemma weighted_layers (Q:VPlace D.K p->S.State) :
  Layered (λx => ∑ v,v.weight*pair (Q v) x) :=
 Layered.sum λv _=>(Layered.pair_right (Q v)).const_mul _
lemma support_lives (Q:VPlace D.K p->S.State)
  {x} (hx:Lives S.cheapLattice x) :
  ∑ v,v.weight*pair (Q v) x<=pair (S.price Q) x:=by
 refine (S.weighted_layers Q).le (Layered.pair_right _) ?_ x
  (λt=>S.support_cheap hp Q (hx t))
 simp [ind_top,pair_anchor,S.len_price hp]
lemma price_const {x} (hx:Lives S.cheapLattice x) :
  S.price (p:=p) (λ _=>x)=x:=by
 have k:=S.support_lives hp (λ _=>x) hx
 rw [← Finset.sum_mul,VPlace.sum_weight,one_mul,pair_self] at k
 apply dist_eq_zero.mp
 nlinarith [dist_sq_eq (S.price (p:=p) λ _=>x) x,
  pow_le_pow_left₀ (size_nonneg _) (S.size_price_const_le hp x) 2]
private lemma increment_simple
   (hQ:∀ v,SimpleOn S.cheapLattice (Q v))
   (hR:∀ v,SimpleOn S.cheapLattice (R v)) :
   size (S.price Q)^2 + ∑ v,v.weight*pair (R v) (S.price Q) ≤
    pair (S.price (λv=>cadd (Q v) (R v))) (S.price Q):=by
 rw [← pair_self]
 refine ((Layered.pair_right _).add (S.weighted_layers R)).le
   (Layered.pair_right _) ?_ (S.price Q) ?_
 · simp [ind_top,pair_anchor,S.len_price hp,len_cadd,mul_add,Finset.sum_add_distrib]
 · intro t
   have h:=λv=>(hQ v).simple
   rw [← S.bid_cut_price hp h]
   exact (S.le_bid_cadd hQ hR _).trans (S.bid_le hp
    (λv=>(h v).cadd (hR v).simple)
    (S.nice_cut_price_simple hp h t))
private lemma incClosedFR
    (A B:(VPlace D.K p->S.State)->(VPlace D.K p->S.State))
    (ha:Continuous A) (hb:Continuous B) :
    IsClosed {Q | size (S.price (A Q))^2 + ∑ v,v.weight*pair (B Q v) (S.price (A Q)) ≤
      pair (S.price (λv=>cadd (A Q v) (B Q v))) (S.price (A Q))}:=by
  have c:=S.continuous_price hp
  have a:Continuous (λQ=>S.price (A Q)):=c.comp ha
  have ab:Continuous (λQ v=>cadd (A Q v) (B Q v)):=by
    apply continuous_pi
    intro v
    exact ((continuous_apply v).comp ha).cadd ((continuous_apply v).comp hb)
  have w:Continuous (λQ => ∑ v,v.weight*pair (B Q v) (S.price (A Q))):=by
    apply continuous_finsetSum
    intro v _
    exact continuous_const.mul (((continuous_apply v).comp hb).pair a)
  exact isClosed_le ((a.size.pow 2).add w) ((c.comp ab).pair a)
lemma increment (hQ:∀ v,Lives S.cheapLattice (Q v))
    (hR:∀ v,Lives S.cheapLattice (R v)) :
    size (S.price Q)^2 + ∑ v,v.weight*pair (R v) (S.price Q) ≤
      pair (S.price (λv=>cadd (Q v) (R v))) (S.price Q):=by
  have c:=S.continuous_price hp
  let d:={x:S.State | SimpleOn S.cheapLattice x}
  have cl {Q:VPlace D.K p->S.State} (h:∀ v,Lives S.cheapLattice (Q v)) :
      Q∈closure {Q | ∀ v,Q v∈d}:=by
    rw [Ops.closure_forall_mem (λ _=>d)]
    exact λv=>S.basis_cheap.mem_closure_simpleOn_iff.mpr
      (λt=>S.basis_cheap.subset_complete (h v t))
  refine closure_induction Q (cl hQ)
    (S.incClosedFR hp id (λ _=>R) continuous_id continuous_const) (λQ hQ => ?_)
  exact closure_induction R (cl hR)
    (S.incClosedFR hp (λ _=>Q) id continuous_const continuous_id)
    (λ _ hR=>S.increment_simple hp hQ hR)
end OAI.NumberTheory.RFS.FinSum
end
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable [TapeTheory] [FlagTheory.{1}]
namespace FinSum
variable {D:Script} (S:FinSum D) {p:Nat.Primes} (hp:Unram D.K p)
lemma charges_act (g:Levels) (Q:VPlace D.K p->S.State) (k:Gate) :
  S.charges g (λv=>gateAct S.motion k (Q v)) =
   (S.charges g Q).instCut (S.tape.motion k):=by
 rw [charges_eq,charges_eq,Levels.instCut_rounds]
 congr 1
 funext v i
 rw [cut_gateAct]
 rfl
include hp
lemma gridPrice_act (g:Levels) (Q:VPlace D.K p->S.State) (k:Gate) :
  S.gridPrice g (λv=>gateAct S.motion k (Q v)) =
   gateAct S.motion k (S.gridPrice g Q):=by
 apply S.isometry_rawFlag.injective
 rw [S.rawFlag_act,S.raw_gridPrice _ _ hp,S.raw_gridPrice _ _ hp,
  S.charges_act,S.tape.price_motion,gateAct_shift]
private lemma extension_act (Q:VPlace D.K p->S.State) (k:Gate) :
  S.price (λv=>gateAct S.motion k (Q v)) =
   gateAct S.motion k (S.price Q):=by
 have cp:Continuous (S.price (p:=p)) :=
  (S.simple_cashLaw hp).continuous_cashExtend _
 have ca:=(isometry_gateAct (X:=S.State) S.motion k).continuous
 have hc:IsClosed {Q:VPlace D.K p->S.State |
   S.price (λv=>gateAct S.motion k (Q v))=gateAct S.motion k (S.price Q)} :=
  isClosed_eq (cp.comp' (continuous_pi λi=>ca.comp' (continuous_apply i))) (ca.comp' cp)
 refine closure_minimal ?_ hc (dense_simple.rank_forall_mem _ Q)
 intro Q h
 obtain ⟨g,hg⟩:=exists_common_levels h
 have hk:∀ v,g.Supports (gateAct S.motion k (Q v)) :=
  λv=>(hg v).push (S.motion k).toPush
 change S.price (λv=>gateAct S.motion k (Q v))=gateAct S.motion k (S.price Q)
 rw [S.extension_grid hp hk,S.extension_grid hp hg,S.gridPrice_act hp]
private lemma pricing_proof:S.Pricing p where
 grid h:=S.extension_grid hp h
 gain h B X:=by
  refine le_of_le_of_eq ?_ (S.gain_eq h B (S.adm X))
  exact add_le_add le_rfl (S.le_gain (λv=>(h v).simple) _ X)
 law:=S.cashLaw hp
 act:=S.extension_act hp
 zero:=S.extension_zero hp
end FinSum
lemma basicPriceTheory:BasicPriceTheory where
 has S _ hp:=S.pricing_proof hp
end OAI.NumberTheory.RFS
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
 {c:Book V}
variable {L:Type*} [RankLat L] {ρ:GateAction L} {S:CompleteSublattice L}
 (P:Panels c ρ S)
def zl2 (A B:V.Sub):G.R:=A.dim - (A⊓B).dim
namespace Panels
lemma cost (p q) :
  P.Quote (λl=>zl2 (zoD c p l) (zoD c q l))
   (gap (P.panel p) (P.panel q)):=by
 rw [gap_eq];exact (P.one p).sub (P.both p q)
lemma mono {p q} (h:∀ l,zoD c p l<=zoD c q l) :
  P.panel p<=P.panel q :=
 gap_eq_zero.mp ((P.cost p q).eq P.zero λl=>by simp [zl2,inf_eq_left.mpr (h _)])
lemma antitone (g:Gate) (a:Vec):Antitone (λx=>P.panel (g,a,x)) :=
 λ _ _ h=>P.mono λ _=>HX.Obj.Flag.antitone _ (std_strictMono.monotone h)
lemma zde (g) (x:ℝ):P.panel (g,0,x)=if x<=0 then ⊤ else ⊥ := by
 have e:std x<=0↔x<=0:=std_strictMono.le_iff_le
 split
 · next h=>exact len_eq_total.mp ((P.one _).eq P.mass λl=>by
    simp [zoD,zLU,c.zero,HX.Obj.Flag.cut_zero,e,h])
 · next h=>exact len_eq_zero.mp ((P.one _).eq P.zero λl=>by
    simp [zoD,zLU,c.zero,HX.Obj.Flag.cut_zero,e,h])
end Panels
end OAI.NumberTheory.RFS.Pod
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Set
abbrev Test:=ℝ×ℝ->ℝ
def rect (a b:ℝ):Set (ℝ×ℝ):=Ici a ×ˢ Iio b
def qk5 (z a:ℝ):ℝ:=max (z+a) 0^2
def ex (f:Test) (x y:(fixed ℝ)):(fixed ℝ):=(by refine (imB1 (adB1 (adB1 start x) y) _).pick ?_;exact (λρ=>f (ρ.1.2,ρ.2)))
open HX.Obj Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
 {c:Book V}
variable {L:Type*} [RankLat L] {ρ:GateAction L} {S:CompleteSublattice L}
 (P:Panels c ρ S)
variable {X Y:V.Flag}
def Stat (X Y:V.Flag) (f:Test) (r:G.R):Prop :=
 ∀ (F:V.Frame) (x:F.Code X) (y:F.Code Y),
  ∃ g:F.index->G.R,
   Legal g/\(∀ i,(AlmostEq G.v (ex f (x.val i) (y.val i)) ((g i).val))) ∧
   r=Scale.sum λi=>g i*F.mass i
namespace Stat
variable {f g:Test} {r s:G.R}
lemma mono (hf:Stat X Y f r) (hg:Stat X Y g s) (h:f<=g):r <= s:=by
 obtain ⟨F,x,y,_⟩:=X.frame Y
 obtain ⟨a,la,ea,rfl⟩:=hf F x y
 obtain ⟨b,lb,eb,rfl⟩:=hg F x y
 refine Scale.sum_mono (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (la J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›)) (by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (lb J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›)) λi =>
   mul_le_mul_of_nonneg_right ?_ (F.mass_nonneg _)
 have:ex f (x.val i) (y.val i)<=ex g (x.val i) (y.val i):=by
   (refine (askSt (adB1 (adB1 start (x.val i)) (y.val i)) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);exact h _
 exact Scale.R.le_iff.mpr
   ((ea i).symm.le.trans ((AlmostLE.of_le this).trans (eb i).le))
lemma add (hf:Stat X Y f r) (hg:Stat X Y g s) :
   Stat X Y (f+g) (r+s):=by
 intro F x y
 obtain ⟨a,la,ea,rfl⟩:=hf F x y
 obtain ⟨b,lb,eb,rfl⟩:=hg F x y
 refine ⟨λi=>a i+b i,by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Scale.legal_add J) (Plot.app (la J) ‹Plot x›)) (Plot.app (lb J) ‹Plot x›),λi => ?_, ?_⟩
 · have e (u v):ex (f+g) u v=ex f u v+ex g u v:=by (refine (askSt (adB1 (adB1 start u) v) _).use ?_;rintro ⟨⟨_,u⟩,v⟩);rfl
   rw [e];exact (ea i).add (eb i)
 · simp_rw [add_mul];rw [Scale.sum_add (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (la J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›)) (by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (lb J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›))]
lemma smul (t:ℝ) (hf:Stat X Y f r):Stat X Y (t•f) (G.ofReal t*r):=by
 intro F x y
 obtain ⟨a,la,ea,rfl⟩:=hf F x y
 refine ⟨λi=>G.ofReal t*a i,by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Scale.ofReal G t) J)) (Plot.app (la J) ‹Plot x›),λi => ?_, ?_⟩
 · have e (u v):ex (t•f) u v=std t*ex f u v:=by (refine (askSt (adB1 (adB1 start u) v) _).use ?_;rintro ⟨⟨_,u⟩,v⟩);rfl
   rw [e]
   have e':(G.ofReal t).val=std t:=rfl
   rw [Scale.R.val_mul,e'];exact (ea i).mul_left (by (exact Grow.weaken (trop_std t).left))
 · simp_rw [mul_assoc];rw [Scale.sum_mul _ (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (la J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›))]
open Classical in
lemma gap (a b):Stat X Y ((rect a b).indicator 1) (zl2 (X.cut (std a)) (Y.cut (std b))):=by
  intro F x y
  refine ⟨λi=>if std a<=x.val i/\y.val i<std b then 1 else 0,
    (legal_fun λJ _ hi=>plot_ite (((legal_and J).app (legal_truth.map (Lift.plot_map₂ (λu v:ℝ=>u<=v) (legal_auto (std a) J) (x.legal_val.map hi)))).app (legal_truth.map (Lift.plot_map₂ (λu v:ℝ=>u<v) (y.legal_val.map hi) (legal_auto (std b) J)))) (legal_auto (1:G.R) J) (legal_auto (0:G.R) J)),λi => ?_, ?_⟩
  · have e (u v):ex ((rect a b).indicator 1) u v =
        if std a<=u/\v<std b then 1 else 0:=by
      split
      · rename_i h
        revert h
        refine (askSt (adB1 (adB1 start u) v) _).use ?_
        rintro ⟨⟨_,u⟩,v⟩ h
        change (rect a b).indicator (1:Test) (u,v)=1
        exact Set.indicator_of_mem (show (u,v)∈rect a b from h) _
      · rename_i h
        revert h
        refine (askSt (adB1 (adB1 start u) v) _).use ?_
        rintro ⟨⟨_,u⟩,v⟩ h
        change (rect a b).indicator (1:Test) (u,v)=0
        exact Set.indicator_of_notMem (show (u,v)∉rect a b from h) _
    rw [e];dsimp only;split <;> (first | exact AlmostEq.fromEq (Eq.refl 1) | exact AlmostEq.fromEq (Eq.refl 0))
  · rw [zl2,(x.marks _).dim,((x.marks _).inf (y.marks _)).dim]
    have hl:Legal (λi=>if std a<=x.val i then F.mass i else (0:G.R)) :=
      legal_fun λJ _ hi=>plot_ite ((x.marks (std a)).legal.map hi) (F.legal_mass.map hi) (legal_auto 0 J)
    have hu:Legal (λi=>if std a<=x.val i/\std b<=y.val i then F.mass i else (0:G.R)) :=
      legal_fun λJ _ hi=>plot_ite (((x.marks (std a)).inf (y.marks (std b))).legal.map hi)
        (F.legal_mass.map hi) (legal_auto 0 J)
    rw [← Scale.sum_sub hl hu]
    apply congrArg Scale.sum
    funext i
    by_cases h:std a<=x.val i <;> simp [h]
    rcases lt_or_ge (y.val i) (std b) with k|k <;> simp [k]
lemma dist:Stat X Y (λz=>(z.1-z.2)^2) (X.d Y^2):=by
 intro F x y
 refine ⟨_,?_,?_,Frame.Code.d_sq x y⟩
 · exact λI=>plot_fun λJ r x_1 a=>Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Frame.Code.legal_res x J) ‹Plot x_1›)) (Plot.app (Frame.Code.legal_res y J) ‹Plot x_1›))
 intro i
 have e (u v):ex (λz=>(z.1-z.2)^2) u v=(u-v)^2:=by (refine (askSt (adB1 (adB1 start u) v) _).use ?_;rintro ⟨⟨_,u⟩,v⟩);rfl
 rw [e,Scale.R.val_pow];unfold Frame.Code.res;exact AlmostEq.pow
  ((Scale.res_approx (x.mod i)).sub (Scale.res_approx (y.mod i)))
  ((x.mod i).sub (y.mod i)) _
lemma tail (a) :
  Stat X Y (λz=>qk5 (z.1-z.2) a) (X.tail Y (G.ofReal a)^2):=by
 intro F x y
 rw [X.tail_eq_val]
 refine ⟨_,?_,?_,Frame.Code.d_sq ((x.shift _ _).sup y) y⟩
 · exact λI=>plot_fun λJ r x_1 a_1=>Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Frame.Code.legal_res (Frame.Code.sup (Frame.Code.shift x (↑(Scale.ofReal G a)) (Scale.R.mod (Scale.ofReal G a))) y) J) ‹Plot x_1›)) (Plot.app (Frame.Code.legal_res y J) ‹Plot x_1›))
 intro i
 have e (u v):ex (λz=>qk5 (z.1-z.2) a) u v =
    max (u-v+std a) 0^2:=by (refine (askSt (adB1 (adB1 start u) v) _).use ?_;rintro ⟨⟨_,u⟩,v⟩);rfl
 rw [e,Frame.Code.res_sup,Frame.Code.res_shift,Scale.res_val,Scale.R.val_pow]
 have:(G.ofReal a).val=std a:=rfl
 unfold Frame.Code.res
 have b:max (x.val i - y.val i+std a) 0 =
    max (x.val i+std a) (y.val i) - y.val i:=by
  rcases le_total (x.val i+std a) (y.val i) with d|d
  · rw [max_eq_right d,sub_self,max_eq_right (by linarith only [d])]
  · rw [max_eq_left d,max_eq_left (by linarith only [d])]
    ring
 rw [b]
 have h:=(Scale.res_approx (x.mod i)).add
  (show AlmostEq G.v (std a) (G.ofReal a).val from AlmostEq.refl _)
 have k:=Scale.res_approx (y.mod i)
 exact AlmostEq.pow ((h.max k).sub k)
  ((((x.mod i).add (Scale.mod_std _ _)).max (y.mod i)).sub (y.mod i)) _
end Stat
namespace Panels
abbrev Dial:=Gate×Vec
def raw (c:Book V) (p:Dial) (l:Path):V.Flag :=
 c.flag (vector p.2) (relay (compress p.1) l)
def Moment (p q:Dial) (f:Test) (r:ℝ):Prop :=
 ∃ a:Path->G.R,P.Quote a r /\ ∀ l,Stat (raw c p l) (raw c q l) f (a l)
variable {P} {p q:Dial} {f g:Test} {r s:ℝ}
lemma Moment.add (hf:P.Moment p q f r) (hg:P.Moment p q g s) :
  P.Moment p q (f+g) (r+s):=by
 obtain ⟨a,x,h⟩:=hf;obtain ⟨b,y,k⟩:=hg
 exact ⟨_,x.add y,λl=>(h l).add (k l)⟩
lemma Moment.smul (t) (hf:P.Moment p q f r) :
  P.Moment p q (t•f) (t*r):=by
 obtain ⟨a,x,h⟩:=hf
 exact ⟨_,x.smul t,λl=>(h l).smul t⟩
lemma Moment.sub (hf:P.Moment p q f r) (hg:P.Moment p q g s) :
  P.Moment p q (f-g) (r-s):=by
 simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))
lemma Moment.mono (hf:P.Moment p q f r) (hg:P.Moment p q g s) (h:f<=g) :
  r <= s:=by
 obtain ⟨a,x,u⟩:=hf;obtain ⟨b,y,v⟩:=hg
 exact x.le y (λl=>(u l).mono (v l) h)
variable (P)
lemma qXs (p q) (x y) :
  P.Moment p q ((rect x y).indicator 1)
   (gap (P.panel (p.1,p.2,x)) (P.panel (q.1,q.2,y))) :=
 ⟨_,P.cost _ _,λ _=>Stat.gap x y⟩
lemma qXt (p q):P.Moment p q 0 0:=by
 simpa using (P.qXs p q 0 0).smul 0
end Panels
end OAI.NumberTheory.RFS.Pod
end
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
 {c:Book V}
variable {L:Type*} [RankLat L] {ρ:GateAction L} {S:CompleteSublattice L}
 (P:Panels c ρ S)
def bell (L:Type*) [RankLat L] (v:Vec):Measure ℝ :=
 ENNReal.ofReal (total L)•gaussianReal 0 (varianceBits v).toNNReal
instance (v):IsFiniteMeasure (bell L v):=by unfold bell;infer_instance
lemma qhT (v):(bell L v).real univ=total L:=by
 simp [bell,Measure.real,total_nonneg]
lemma zLP {v} (h:v≠0):0<varianceBits v:=by
 unfold varianceBits
 refine mul_pos (Real.log_pos (by norm_num)) ?_
 exact Finset.sum_pos (λi hi=>sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (by simpa)
lemma qhV (v):(bell L v).map (λx => -x)=bell L (-v):=by
 unfold bell
 rw [Measure.map_smul,gaussianReal_map_neg]
 · simp [varianceBits]
 · fun_prop
instance bell_atomless (v) [NeZero v]:NullSingletonClass (bell L v):=by
 have hv:=zLP (NeZero.ne v)
 unfold bell
 have:=nullSingletonClass_gaussianReal (μ:=0) (v:=(varianceBits v).toNNReal) (by positivity)
 exact ⟨by simp⟩
lemma qhU (v):MemLp id 2 (bell L v):=by
 apply MemLp.smul_measure
 · simpa using memLp_id_gaussianReal (μ:=0) (v:=(varianceBits v).toNNReal) 2
 · exact ENNReal.ofReal_ne_top
lemma qk7 (v) (a):Integrable (λz=>qk5 z a) (bell L v) :=
 (((qhU v).add (memLp_const a)).sup (memLp_const 0)).integrable_sq
lemma qk6 (v) (a) :
  ∫ z,qk5 z a ∂bell L v =
  total L*Normal.tail (Real.sqrt (varianceBits v)) a^2:=by
 have e:=gaussianReal_map_const_mul (μ:=0) (v:=1) (Real.sqrt (varianceBits v))
 rw [mul_zero,mul_one,show NNReal.mk (Real.sqrt (varianceBits v)^2) (sq_nonneg _) =
   (varianceBits v).toNNReal by
    ext;simp [Real.sq_sqrt (varianceBits_nonneg v),varianceBits_nonneg v]] at e
 rw [bell,integral_smul_measure,ENNReal.toReal_ofReal (total_nonneg _), <- e,
  integral_map (by fun_prop) (by unfold qk5;fun_prop),Normal.tail_sq];rfl
namespace Panels
lemma zF0 (v w) (a) :
  P.Moment (1,v) (1,w) (λz=>qk5 (z.1-z.2) a)
   (∫ z,qk5 z a ∂bell L (v-w)):=by
 refine ⟨_,?_,λl=>Stat.tail _⟩
 simp only [raw,zoZ]
 refine ⟨by exact λI=>plot_fun λJ r x a_1=>Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_tail J) (legal_auto V J)) (Plot.app (Plot.app (c.legal J) (legal_auto (vector v) J)) ‹Plot x›)) (Plot.app (Plot.app (c.legal J) (legal_auto (vector w) J)) ‹Plot x›)) (legal_auto (Scale.ofReal G a) J)),_, ?_,qk6 _ _⟩
 have h:=c.law (zLR v) (zLR w) (show precision.Mod (std a) by (exact Scale.mod_std _ _))
 rw [zLS] at h
 apply HasSt.val.mp;apply (HasSt.of_std _).of_approx
 have eq (z:ℝ):Normal.htail (std z) (std a)^2=std (Normal.tail z a^2):=by
  (refine (askAt start _).use ?_;rintro _);rfl
 rw [eq,show G.res (std a)=G.ofReal a from Scale.res_val (G.ofReal a)] at h
 exact Much.toWeaker h
def zvm (s t z:ℝ) :=
 (qk5 z (-s) - qk5 z (-((s+t)/2))) -
  (qk5 z (-((s+t)/2)) - qk5 z (-t))
def qHk (s t:ℝ):=(t-s)^2/2
open Classical in
private lemma zvn {s t} (h:s<t) (z:ℝ) :
    qHk s t*(Ici t).indicator 1 z <= zvm s t z ∧
    zvm s t z<=qHk s t*(Ici s).indicator 1 z:=by
  rcases lt_or_ge z s with zs|zs
  · simp [zvm,qk5,max_eq_right (by linarith:z + -s<=0),
        max_eq_right (by linarith:z + -((s+t)/2)<=0),
        max_eq_right (by linarith:z + -t<=0),zs.not_ge,(zs.trans h).not_ge]
  unfold zvm qHk qk5
  rw [max_eq_left (by linarith:0<=z + -s),
    Set.indicator_of_mem (mem_Ici.mpr zs)]
  rcases le_or_gt t z with tz|tz
  · rw [max_eq_left (by linarith:0<=z + -t),
      max_eq_left (by linarith:0<=z + -((s+t)/2)),
      Set.indicator_of_mem (mem_Ici.mpr tz)]
    simp only [Pi.one_apply];constructor <;> linarith
  rw [max_eq_right (by linarith:z + -t<=0),
      Set.indicator_of_notMem (mt mem_Ici.mp tz.not_ge),Pi.one_apply]
  rcases le_total z ((s+t)/2) with h' | h'
  · rw [max_eq_right (by linarith:z + -((s+t)/2)<=0)]
    have:(z-s)^2<=((t-s)/2)^2:=by gcongr;linarith
    constructor <;> nlinarith [sq_nonneg (z-s)]
  · rw [max_eq_left (by linarith:0<=z + -((s+t)/2))]
    have:(t-z)^2<=((t-s)/2)^2:=by gcongr;linarith
    constructor <;> nlinarith [sq_nonneg (t-z)]
end Panels
lemma qM0 {μ:Measure ℝ} [IsFiniteMeasure μ] {t r:ℝ}
  (h:∀ s<t,r<=μ.real (Ici s)):r<=μ.real (Ici t):=by
 apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
 let I:={q:ℚ // (q:ℝ)<t}
 have ne:Nonempty I:=let ⟨q,h⟩:=exists_rat_lt t;⟨⟨q,h⟩⟩
 have anti:Antitone (λq:I=>Ici ((q.1:ℚ):ℝ)) :=
  λp q h=>Ici_subset_Ici.mpr (by exact_mod_cast show p.1<=q.1 from h)
 have e:Ici t = ⋂ q:I,Ici ((q.1:ℚ):ℝ):=by
  ext x;simp only [mem_iInter,mem_Ici]
  refine ⟨λh q=>q.2.le.trans h,λh=>le_of_not_gt λk => ?_⟩
  obtain ⟨q,hx,hq⟩:=exists_rat_btwn k
  exact hx.not_ge (h ⟨q,hq⟩)
 rw [e,anti.measure_iInter (λ _=>measurableSet_Ici.nullMeasurableSet)
  ⟨Classical.arbitrary _,measure_ne_top _ _⟩]
 exact le_iInf λq=>(ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (h _ q.2)
namespace Panels
lemma qXq (v w) (s t) :
  P.Moment (1,v) (1,w) (λz=>zvm s t (z.1-z.2))
   (∫ z,zvm s t z ∂bell L (v-w)):=by
 unfold zvm
 have d a b:Integrable (λz=>qk5 z a - qk5 z b) (bell L (v-w)) :=
  (qk7 _ _).sub (qk7 _ _)
 rw [integral_sub (d _ _) (d _ _),
  integral_sub (qk7 _ _) (qk7 _ _),integral_sub (qk7 _ _) (qk7 _ _)]
 exact ((P.zF0 _ _ _).sub (P.zF0 _ _ _)).sub
  ((P.zF0 _ _ _).sub (P.zF0 _ _ _))
set_option maxHeartbeats 400000 in
lemma upper {v w} {s:Set (ℝ×ℝ)} {r:ℝ}
   (m:P.Moment (1,v) (1,w) (s.indicator 1) r) (t:ℝ)
   (h:∀ z∈s,t<=z.1-z.2) :
   r<=(bell L (v-w)).real (Ici t):=by
 refine qM0 λu hu => ?_
 have pos:0<qHk u t:=by unfold qHk;positivity
 apply le_of_mul_le_mul_left _ pos
 refine le_trans ((m.smul _).mono (P.qXq v w u t) (λz => ?_)) ?_
 · simp only [Pi.smul_apply,smul_eq_mul]
   refine le_trans (mul_le_mul_of_nonneg_left ?_ pos.le) (zvn hu _).1
   by_cases hz:z∈s
   · simp [hz,h z hz]
   · simp [hz];exact indicator_nonneg (λ _ _=>zero_le_one) _
 rw [← integral_indicator_one measurableSet_Ici, <- integral_const_mul]
 exact integral_mono
   (((qk7 _ _).sub (qk7 _ _)).sub ((qk7 _ _).sub (qk7 _ _)))
   (((integrable_const _).indicator measurableSet_Ici).const_mul _)
   (λz=>(zvn hu _).2)
lemma qEB (v w) (x y) :
  gap (P.panel (1,v,x)) (P.panel (1,w,y)) ≤
  (bell L (v-w)).real (Ici (x-y)) :=
 P.upper (P.qXs (1,v) (1,w) x y) _ (λ _ h =>
  sub_le_sub (mem_Ici.mp h.1) (mem_Iio.mp h.2).le)
lemma zc3 (v) (x):len (P.panel (1,v,x))=(bell L v).real (Ici x):=by
 rcases eq_or_ne v 0 with rfl|hv
 · by_cases hx:x<=0 <;> simp [bell,Measure.real,P.zde,hx,total_nonneg]
 let:NeZero v:=⟨hv⟩
 apply le_antisymm
 · refine qM0 λs hs => ?_
   simpa [P.zde,(sub_pos.mpr hs).not_ge,gap_eq] using P.qEB v 0 x (x-s)
 · have h:=P.qEB 0 v 0 x
   rw [gap_eq,P.zde,ite_eq_left le_rfl,len_top,top_inf_eq,zero_sub,zero_sub,
    <- qhV,Measure.real,Measure.map_apply (by fun_prop) measurableSet_Ici] at h
   have e:(λz:ℝ => -z) ⁻¹' Ici (-x)=(Ioi x)ᶜ:=by ext;simp
   rw [e, <- Measure.real,measureReal_compl measurableSet_Ioi,qhT,
    Measure.real,measure_congr Ioi_ae_eq_Ici] at h
   exact (sub_le_sub_iff_left _).mp h
end Panels
end OAI.NumberTheory.RFS.Pod
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
 {c:Book V}
variable {L:Type*} [RankLat L] {ρ:GateAction L} {S:CompleteSublattice L}
 (P:Panels c ρ S)
namespace Panels
open Window (totalVec keys)
variable {g:Gate} {neg:Bool} {A B:Window}
lemma legal_raw (c:Book V) (p):Legal (raw c p):=by unfold raw;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (c.legal J) (legal_auto (vector p.2) J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay (compress p.1))) J) ‹Plot x›))
set_option maxHeartbeats 351000 in
private lemma zhv (x y t:G.R) (lo:0<=t) (hi:t<=2*(x+y))
  (hxy:precision.Tiny x.val) (hyz:precision.Tiny y.val):HasSt t 0:=by
 apply HasSt.val.mp
 apply HasSt.zero.of_approx
 apply AlmostEq.ofTiny (x:=t.val)
 have low:(0:Hy ℝ)<=t.val:=by simpa only [Scale.R.val_zero] using (show (0:G.R).val<=t.val from Scale.R.val_le.mpr lo)
 have high:t.val<=(2*(x+y)).val:=Scale.R.val_le.mpr hi
 refine Grow.trans_much (x:=t.val) (y:=(2*(x+y)).val) (z:=1) (Grow.of_nonneg_le low high) ?_
 rw [Scale.R.val_mul,Scale.R.val_add,Scale.R.val_ofNat]
 exact Much.toWeaker (g:=precision.v) (x:=2*(x.val+y.val)) (y:=1)
  (Much.tiny_by (g:=precision.v) (x:=x.val+y.val) (y:=2) (hxy.add hyz) (B35.twoMod precision))
private lemma zht {x y:Path->V.Flag} (lx:Legal x) (ly:Legal y) :
  Legal (λl=>(x l).d (y l)^2) :=
 legal_fun λJ _ h=>(Scale.legal_pow 2 J).app
  ((((HX.Obj.Flag.legal_d J).app (legal_auto V J)).app (lx.map h)).app (ly.map h))
private lemma zhs (pos:0<V.dim) {x y z:Path->V.Flag}
  (lx:Legal x) (ly:Legal y) (lz:Legal z) :
  (ravg λl=>(x l).d (z l)^2)/V.dim ≤
   2*(((ravg λl=>(x l).d (y l)^2)/V.dim)+((ravg λl=>(y l).d (z l)^2)/V.dim)):=by
 have lab:=zht lx ly
 have lbc:=zht ly lz
 have h:Legal (λl=>(x l).d (y l)^2+(y l).d (z l)^2) :=
  legal_fun λJ _ h=>((Scale.legal_add J).app (lab.map h)).app (lbc.map h)
 have hh:Legal (λl=>2*((x l).d (y l)^2+(y l).d (z l)^2)) :=
  legal_fun λJ _ hl=>((Scale.legal_mul J).app (legal_auto (2:G.R) J)).app (h.map hl)
 rw [← add_div, <- mul_div_assoc, <- ravg_add lab lbc, <- ravg_mul _ h]
 refine div_le_div_of_nonneg_right (ravg_mono (zht lx lz) hh (λl => ?_)) pos.le
 unfold HX.Obj.Flag.d
 generalize (x l).finePt=X;generalize (y l).finePt=Y;generalize (z l).finePt=Z
 nlinarith [X.d_triangle Y Z,X.d_nonneg Z,sq_nonneg (X.d Y - Y.d Z)]
set_option maxHeartbeats 698000 in
private lemma chain (pos:0<V.dim) {x y z:Path->V.Flag}
  (lx:Legal x) (ly:Legal y) (lz:Legal z)
  (hxy:precision.Tiny ((ravg λl=>(x l).d (y l)^2)/V.dim).val)
  (hyz:precision.Tiny ((ravg λl=>(y l).d (z l)^2)/V.dim).val) :
  HasSt ((ravg λl=>(x l).d (z l)^2)/V.dim) 0:=by
 have lo:0<=(ravg λl=>(x l).d (z l)^2)/V.dim :=
  div_nonneg ((ravg_const 0).symm.le.trans (ravg_mono (legalK (0:G.R)) (zht lx lz)
   (λ _=>sq_nonneg _))) pos.le
 exact zhv _ _ _ lo (zhs pos lx ly lz) hxy hyz
lemma qXr (h:∀ x y,Agree (keys neg A) x y↔Agree (keys neg B) (g x) (g y)) :
   P.Moment (g,totalVec neg B) (1,totalVec neg A) (λz=>(z.1-z.2)^2) 0:=by
 obtain ⟨b,q,e,sp,pr⟩:=zCD h
 refine ⟨_, ?_,λ _=>Stat.dist⟩
 refine ⟨by exact λI=>plot_fun λJ r x a=>Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (legal_raw c (g,totalVec neg B) J) ‹Plot x›)) (Plot.app (legal_raw c (1,totalVec neg A) J) ‹Plot x›)),0,?_,by simp⟩
 simp only [raw,e,zoZ]
 apply chain P.dim_pos (y:=λl=>c.flag (vector (totalVec neg B)) (relay (sew b) l))
   (by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (c.legal J) (legal_auto (vector (totalVec neg B)) J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay (q*sew b))) J) ‹Plot x›))) (by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (c.legal J) (legal_auto (vector (totalVec neg B)) J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay (sew b))) J) ‹Plot x›))) (by exact λI=>Plot.app (c.legal I) (legal_auto (vector (totalVec neg A)) I))
 · have eq (l:Path):relay (q*sew b) l=relay q (relay (sew b) l):=by (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start (SlackN 690000000)) payload) b) q) l) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,b⟩,q⟩,l⟩);rfl
   simp_rw [eq]
   rw [zlV (f:=λl =>
     (c.flag (vector (totalVec neg B)) (relay q l)).d (c.flag (vector (totalVec neg B)) l)^2)
     (by exact λI=>plot_fun λJ r x a=>Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (Plot.app (c.legal J) (legal_auto (vector (totalVec neg B)) J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay q)) J) ‹Plot x›)))) (Plot.app (Plot.app (c.legal J) (legal_auto (vector (totalVec neg B)) J)) ‹Plot x›))),zLT]
   cases neg
   · exact c.keep_pos _ _ (qDT _) pr
   · rw [zEZ] at pr
     exact c.keep_neg _ _ (qDT _) pr
 · rw [← sp]
   exact c.cov (zLR _) _
lemma zc1 (h:∀ x y,Agree (keys neg A) x y↔Agree (keys neg B) (g x) (g y))
  {x y:ℝ} (xy:x<y) :
  P.panel (1,totalVec neg B,y)<=ρ g (P.panel (1,totalVec neg A,x)):=by
 rw [← P.rotate g]
 apply (ρ g).toOrderIso.monotone
 have w:=((P.qXs _ _ y x).smul ((y-x)^2)).mono (P.qXr h) (λz=>by
  simp only [Pi.smul_apply,Set.indicator,smul_eq_mul]
  split
  · next hz =>
    simp only [Pi.one_apply,mul_one]
    have hy:y<=z.1:=hz.1
    have hx:z.2<x:=hz.2
    gcongr
  · simp only [mul_zero];positivity)
 exact gap_eq_zero.mp ((nonpos_of_mul_nonpos_right w (by positivity)).antisymm (gap_nonneg _ _))
end Panels
end OAI.NumberTheory.RFS.Pod
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace Panels
universe u
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj} {c:Book V}
variable {X:Type u} [Flags X] {ρ:GateAction (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X)}
 {S:CompleteSublattice (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X)} (P:Panels c ρ S)
def dial (v:Vec):X:=assemble X (λt=>P.panel (1,v,t))
lemma qt2 (v t):cut (P.dial v) t=P.panel (1,v,t):=by
 rw [dial,cut_assemble];refine ⟨P.antitone _ _,λs => ?_, ?_⟩
 · apply tendsto_iff_dist_tendsto_zero.mpr
   have h:=Layers.tail_left (bell (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X) v) s
   refine ((tendsto_sub_nhds_zero_iff.mpr h).congr' ?_)
   filter_upwards [self_mem_nhdsWithin] with x (hx:x <= s)
   rw [dist_comm,dist_rank_of_le (P.antitone _ _ hx),P.zc3,P.zc3]
 · have m:=qhU (L:=Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X) v
   simpa [tailLen,P.zc3,Layers.tail,qhT] using
    Layers.tail_both (m.integrable (by norm_num)) m.integrable_sq
lemma dial_zero:P.dial 0=0 :=
 cut_ext λt=>by rw [P.qt2,P.zde,cut_zero]
open Window (totalVec keys)
variable {g:Gate} {neg:Bool} {A B:Window}
lemma qt5 (h:∀ x y,Agree (keys neg A) x y↔Agree (keys neg B) (g x) (g y)) :
  P.dial (totalVec neg B)<=gateAct ρ g (P.dial (totalVec neg A)):=by
 refine le_iff_cut.mpr λt => ?_
 apply ge_of_tendsto ((isFil_cut _).left t |>.mono Iio_subset_Iic_self)
 filter_upwards [self_mem_nhdsWithin] with x hx
 rw [cut_gateAct,P.qt2,P.qt2]
 exact P.zc1 h hx
lemma qt4 (h:∀ x y,Agree (keys neg A) x y↔Agree (keys neg B) (g x) (g y)) :
  gateAct ρ g (P.dial (totalVec neg A))=P.dial (totalVec neg B):=by
 refine le_antisymm (le_iff_cut.mpr λt => ?_) (P.qt5 h)
 have k:P.dial (totalVec neg A)<=gateAct ρ g⁻¹ (P.dial (totalVec neg B)) :=
  P.qt5 (λx y=>by rw [h,Gate.apply_inv_apply,Gate.apply_inv_apply])
 rw [cut_gateAct]
 refine ((ρ g).toOrderIso.monotone (le_iff_cut.mp k t)).trans ?_
 rw [←cut_gateAct, <-gateAct_mul,mul_inv_cancel,gateAct_one]
lemma joint [FlagTheory.{u}] (x y:X) :
   ∃ μ:Measure (ℝ×ℝ),IsFiniteMeasure μ ∧
    (∀ a b,μ.real (rect a b)=gap (cut x a) (cut y b)) ∧
    μ.map (λz=>z.1-z.2)=displ y x:=by
 obtain ⟨M,h,hx,hy⟩:=exists_maxFlat_pair x y
 obtain ⟨μ,law⟩:=h.scores
 have:=law.finite
 refine ⟨μ.map (λω=>(ω x,ω y)),inferInstance,λa b => ?_, ?_⟩
 · have ha:=h.cut_mem hx a
   have hb:=h.cut_mem hy b
   have rank {u} (hu:ind u∈M):len u=μ.real (seen u):=by rw [law.measure_seen hu,one_mul]
   have ea:=law.seen_cut hx a
   have eb:=law.seen_cut hy b
   rw [gap_eq,rank ha,rank (h.patch.inf_mem ha hb),measureReal_congr (law.seen_inf ha hb),
    measureReal_congr (ea.inter eb),measureReal_congr ea, <- measureReal_sdiff
     inter_subset_left (by measurability),sdiff_self_inter,
    rect,Measure.real,Measure.real,Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Iio)]
   congr 2;ext;simp
 · rw [Measure.map_map (by fun_prop) (by fun_prop)]
   simpa only [Function.comp_def,ENNReal.ofReal_one,one_smul] using! law.map_diff hy hx
private lemma qXp {μ:Measure (ℝ×ℝ)} [IsFiniteMeasure μ]
    {p q} (h:∀ a b,P.Moment p q ((rect a b).indicator 1) (μ.real (rect a b)))
    {ι:Type} (K:Finset ι) (a b:ι->ℝ) :
    P.Moment p q ((⋃ i∈K,rect (a i) (b i)).indicator 1)
      (μ.real (⋃ i∈K,rect (a i) (b i))):=by
  classical
  induction K using Finset.induction_on generalizing a b with
  | empty=>simpa using! P.qXt p q
  | @insert k K _ ih =>
    let A := ⋃ i∈K,rect (a i) (b i)
    let B:=rect (a k) (b k)
    have e:A ∩ B = ⋃ i∈K,rect (max (a i) (a k)) (min (b i) (b k)):=by
      unfold A B;simp [iUnion_inter,rect,prod_inter_prod]
    have inter:P.Moment p q ((A ∩ B).indicator 1) (μ.real (A ∩ B)):=by
      rw [e];apply ih
    rw [Finset.set_biUnion_insert,union_comm]
    have mb:MeasurableSet B:=measurableSet_Ici.prod measurableSet_Iio
    rw [eq_sub_iff_add_eq.mpr (Set.indicator_union_add_inter (1:Test) A B),
      eq_sub_iff_add_eq.mpr (measureReal_union_add_inter mb (measure_ne_top μ A) (measure_ne_top μ B))]
    exact ((ih a b).add (h _ _)).sub inter
variable [FlagTheory.{u}]
lemma qt8 (v w t) :
   (displ (P.dial w) (P.dial v)).real (Ici t)<=((bell (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X)) (v-w)).real (Ici t):=by
 obtain ⟨μ,_,h,e⟩:=joint (P.dial v) (P.dial w)
 rw [← e,Measure.real,Measure.map_apply (by fun_prop) measurableSet_Ici]
 refine qM0 λs hs => ?_
 rw [Measure.real,ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
 let cover (K:Finset ℚ) := ⋃ i∈K,rect i (i - s)
 have mono:Monotone cover:=λ _ _ h=>biUnion_subset_biUnion_left h
 apply le_trans (b:=μ (⋃ K,cover K))
 · apply measure_mono
   intro z (hz:t<=z.1-z.2)
   obtain ⟨i,l,r⟩:=exists_rat_btwn (by linarith:z.2+s<z.1)
   exact mem_iUnion.mpr ⟨{i},mem_iUnion₂.mpr ⟨i,by simp,r.le,
     mem_Iio.mpr (lt_sub_iff_add_lt.mpr l)⟩⟩
 rw [mono.measure_iUnion]
 refine iSup_le λK => ?_
 rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
 refine P.upper (P.qXp (μ:=μ) (λa b => ?_) K (λi=>i) (λi=>i-s)) s ?_
 · rw [h,P.qt2,P.qt2]
   exact P.qXs (1,v) (1,w) a b
 · intro z hz
   obtain ⟨i,_,x,y⟩:=mem_iUnion₂.mp hz
   linarith [mem_Ici.mp x,mem_Iio.mp y]
lemma qt3 (v w):displ (P.dial w) (P.dial v)=(bell (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X)) (v-w):=by
 refine Measure.ext_of_Ici _ _ (λt =>
   (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_)
 refine (P.qt8 _ _ _).antisymm (qM0 λs hs => ?_)
 apply le_trans (b:=((bell (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X)) (v-w)).real (Ioi s))
 · exact measureReal_mono (λx hx=>hs.trans_le hx)
 apply le_trans (b:=(displ (P.dial w) (P.dial v)).real (Ioi s))
 · have h:=P.qt8 w v (-s)
   have e:(λz:ℝ => -z) ⁻¹' Ici (-s)=(Ioi s)ᶜ:=by ext;simp
   rw [← displ_rev, <- neg_sub, <- qhV,Measure.real,Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Ici,
    Measure.map_apply (by fun_prop) measurableSet_Ici,e, <- Measure.real, <- Measure.real,
    measureReal_compl measurableSet_Ioi,measureReal_compl measurableSet_Ioi,displ_mass,
    qhT,total_obj] at h
   exact (sub_le_sub_iff_left _).mp h
 · exact measureReal_mono Ioi_subset_Ici_self
lemma qt7 (v w):dist (P.dial v) (P.dial w)^2=rate X*varianceBits (v-w):=by
 rw [dist_comm, <- displ_second (bt_tight _) (bt_tight _),P.qt3,
  bell,integral_smul_measure,smul_eq_mul,total_obj,ENNReal.toReal_ofReal rate_nonneg]
 have h:=variance_id_gaussianReal (μ:=0) (v:=(varianceBits (v-w)).toNNReal)
 rw [variance_eq_integral (by fun_prop)] at h
 exact congrArg _ (by simpa [varianceBits_nonneg] using h)
include P in
lemma realize:∃ m:Meter X,m.action=ρ /\ ∀ z t,cut (m.eval z) t∈S:=by
 refine ⟨{ action:=ρ
           dial:=P.dial
           dial_zero:=P.dial_zero
           dial_dist_sq:=P.qt7
           dial_law:=λv=>by
            rw [← P.dial_zero,P.qt3,bell,total_obj,sub_zero]
           pos:=λ _ _ _ h=>P.qt4 (neg:=false) h
           neg:=λ _ _ _ h=>P.qt4 (neg:=true) h },rfl,λz t => ?_⟩
 change cut (gateAct ρ z.gate (P.dial z.vec)) t∈_
 rw [cut_gateAct,P.qt2, <- P.rotate z.gate⁻¹]
 change (ρ z.gate*ρ z.gate⁻¹) _∈_
 rw [map_inv,mul_inv_cancel]
 exact P.mem _
end Panels
universe u
lemma qW5 [FlagTheory.{u}]:model.Works.{u}:=by
 intro G κ C V c X _ s
 obtain ⟨P⟩:=panels c s
 exact P.realize
end OAI.NumberTheory.RFS.Pod
end
namespace OAI.NumberTheory.RFS
instance:PodTheory:=⟨Pod.model,Pod.qW5⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open scoped Classical
open FW Housing
variable {p:Stage}
open scoped Step
abbrev Batch.j (b:Batch p):Layer p:=b.1.1
abbrev Flash.step (y:Flash p):Step p:=y.2.1
abbrev Flash.pitch (y:Flash p):Pitch y.step:=y.2.2
abbrev Flash.tile (y:Flash p):=y.pitch.2.1
abbrev Flash.qF7 (y:Flash p):=y.pitch.2.2
set_option maxRecDepth 4096 in
lemma Step.ztE {f g:Step p} (e:f.id=g.id):f.i=g.i :=
 congrArg Block.hue (Step.same_a e)
def qcx (b:Batch p) (s:Board p) (x:Slot p) :=
 b.Owns x/\x.node.s=s
namespace Flash
def Valid (y:Flash p) (f:Step p):=y.step.id=f.id
variable {f:Step p} {y:Flash p}
set_option maxRecDepth 4096 in
lemma good (y:Flash p):GoodBrick p.e (flashBrick y):=p.fits.bricks (.inr y)
set_option maxRecDepth 4096 in
lemma Valid.active (h:y.Valid f):(flashBrick y).active=f.i.tag :=
 congrArg Hue.tag (Step.ztE h)
set_option maxRecDepth 4096 in
lemma Valid.shift (h:y.Valid f):(flashBrick y).shift=f.i.stripe :=
 congrArg Hue.stripe (Step.ztE h)
set_option maxRecDepth 4096 in
lemma Valid.box (h:y.Valid f) (i) :
  |(flashBrick y).box.c i - f.hop y.1.j| + (flashBrick y).box.w i/2 ≤
   (1-p.cut)*f.bite y.1.j/2:=by
 have hop:y.step.hop y.1.j=f.hop y.1.j:=by
  rw [Step.hop_bit,Step.hop_bit,show y.step.id=_ from h]
 have bite:y.step.bite y.1.j=f.bite y.1.j:=by
  rw [Step.bite_bit,Step.bite_bit,show y.step.id=_ from h]
 rw [←hop, <-bite]
 exact y.step.aim_bound _ y.tile y.qF7 i
set_option maxRecDepth 4096 in
lemma Valid.tags (h:y.Valid f) {x z:Slot p} (hx:qcx y.1 f.s x) (hz:qcx y.1 f.t z)
  (i):(p.stock.place z).tag i - (p.stock.place x).tag i=(flashBrick y).shift i:=by
 rw [h.shift,hz.1.tag,hx.1.tag,hz.2,hx.2,f.paint,Pi.add_apply,add_sub_cancel_left]
set_option maxRecDepth 4096 in
lemma Valid.qIN (h:y.Valid f) {x z:Slot p} (hx:qcx y.1 f.s x)
  (hz:qcx y.1 f.t z) (a:ℝ) (i) :
  ((p.stock.place z).withH a).tag i - ((p.stock.place x).withH a).tag i =
   (flashBrick y).shift i:=by
 simp only [Cell.withH_tag]
 split
 · subst i;simp [h.shift]
 exact h.tags hx hz i
end Flash
abbrev ball (p:Stage) (i:Fin p.e.d):Option (Axis p.e.d):=some (.inl i)
variable {q r:Momentum p.e.d} {t:ℝ}
namespace Stage
lemma ztX (p:Stage):(2:ℝ)^40<=p.e.M :=
 p.zBig.trans ((le_self_pow₀ p.z1 (by decide:100000≠0)).trans p.M_rule)
lemma zt0 (p:Stage):1<=p.e.M:=by linarith only [p.ztX]
lemma scalePos (p:Stage):0<p.e.M:=zero_lt_one.trans_le p.zt0
lemma qxT (p:Stage):p.e.eps<1:=by
 rw [p.eps_exp]
 exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (pow_pos p.L_pos _))
lemma qxS (p:Stage):p.e.eps<=p.e.eps/p.e.s :=
 (le_div_iff₀ p.s_rule.1).mpr (mul_le_of_le_one_right p.eps_rule.1.le p.s1)
lemma ztZ (p:Stage):2*(1/p.e.M^3)<=1/p.e.M^2:=by
 rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos p.scalePos _) (pow_pos p.scalePos _),one_mul]
 exact (mul_le_mul_of_nonneg_right (show 2<=p.e.M by linarith only [p.ztX]) (pow_pos p.scalePos 2).le).trans_eq (pow_succ' _ 2).symm
lemma zt1 (p:Stage) {x a:ℝ} (ha : |a-1| <= p.e.eps/p.e.s) (hx : |x| <= p.e.M^2) :
  |(a-1)*x| <= 1/p.e.M^3:=by
 have u:1/p.e.s<=p.e.M:=by
  simpa only [pow_one] using (p.sz (by decide:1<=100000)).trans (p.zM (by decide:1<=100000) |> λh=>by simpa only [pow_one] using h)
 rw [abs_mul]
 apply (mul_le_mul ha hx (abs_nonneg _) (div_nonneg p.eps_rule.1.le p.s_rule.1.le)).trans
 rw [← mul_one_div]
 have h:p.e.eps<=1/p.e.M^6:=p.eps_rule.2.trans
  (one_div_le_one_div_of_le (pow_pos p.scalePos 6) (pow_le_pow_right₀ p.zt0 (by decide)))
 apply (mul_le_mul_of_nonneg_right (mul_le_mul h u (one_div_pos.mpr p.s_rule.1).le
  (one_div_pos.mpr (pow_pos p.scalePos 6)).le) (pow_pos p.scalePos 2).le).trans
 have:=p.scalePos
 field_simp
 exact le_rfl
end Stage
set_option maxRecDepth 4096 in
private lemma strip {c w a x:ℝ} (hc : |c| <= p.e.M^2)
  (hw:1/p.e.M<=w) (hw':w<=p.e.dust)
  (hx : |x-a*c| <= a*(w/2)) (ha : |a-1| <= p.e.eps/p.e.s) :
  |x-c| <= w/2+1/p.e.M^2:=by
 have h₁ : |(a-1)*c| <= 1/p.e.M^3:=p.zt1 ha hc
 have h₂ : |(a-1)*w| <= 1/p.e.M^3:=p.zt1 ha (by
  rw [abs_of_nonneg ((one_div_pos.mpr p.scalePos).le.trans hw)]
  apply hw'.trans
  rw [p.dust_rule]
  exact (p.sPow _).trans (one_le_pow₀ p.zt0))
 have h₃:2*(1/p.e.M^3)<=1/p.e.M^2:=p.ztZ
 rw [abs_le] at h₁ h₂ hx ⊢
 constructor <;> linarith only [h₁,h₂,h₃,hx]
set_option maxRecDepth 4096 in
lemma zEE {B:Brick p.e.d} (hb:GoodBrick p.e B) (hq:BrickCone p.e B q)
  (ha:Pinned p.e B q) (i) :
  |q (ball p i) - B.box.c i| <= B.box.w i/2+1/p.e.M^2 :=
 strip ((hb.far i).trans (le_self_pow₀ p.zt0 (by decide))) (hb.lo i) (hb.hi i) (hq.ball i) (ha.tight hb)
set_option maxRecDepth 4096 in
lemma zEF {x:Cell p.e.d} (hx:GoodCell p.e x)
  (hq:CellCone p.e x q t) (ha : |q none - 1| <= p.e.eps) (i) :
  |q (ball p i) - x.box.c i| <= x.box.w i/2+1/p.e.M^2 :=
 strip (by
  have hm:2*p.e.M<=p.e.M^2:=by
   rw [sq]
   exact mul_le_mul_of_nonneg_right (by linarith only [p.ztX]) p.scalePos.le
  have h:p.e.dust<=1:=by rw [p.dust_rule];exact p.sPow _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hx.near i),h,hx.z_lo,hx.z_hi,p.z1,p.zt0,hm]) (hx.lo i) (hx.hi i) (hq.ball i)
  (ha.trans p.qxS)
variable {f:Step p} {y:Flash p} {a:ℝ} {z:Slot p}
set_option maxRecDepth 4096 in
lemma Flash.Valid.back (h:y.Valid f) (hz:qcx y.1 f.t z)
   (hr:BrickCone p.e (flashBrick y) r) (hp:Pinned p.e (flashBrick y) r)
   (hq:CellCone p.e ((p.stock.place z).withH a) (q+r) t)
   (one:(q+r) none=1) :
   0<q none /\ ∃ g:Grid f.s, ∀ i,let b:=(f.s.booth y.1.j g).box
     |q (ball p i) - q none*b.c i| <= q none*(b.w i/2):=by
 have height:=(hr.ride p.valid y.good).end_height p.valid hp.1 one
 have qpos:0<q none:=by
   linarith only [abs_le.mp height,p.qxT]
 refine ⟨qpos, ?_⟩
 let j:=y.1.j
 suffices zone:∀ i, |q (ball p i)/q none - f.s.level j| <= f.s.total j/2 by
   obtain ⟨g,hg⟩:=f.s.booth_cover j zone
   refine ⟨g,λi => ?_⟩
   have law (x:ℝ):q none * |x| = |q none*x| := by rw [abs_mul,abs_of_pos qpos]
   simpa only [law,mul_sub,
     mul_div_cancel₀ _ qpos.ne'] using mul_le_mul_of_nonneg_left (hg i) qpos.le
 intro i
 have endp : |q (ball p i)+r (ball p i) - f.t.level j| <= f.t.total j/2:=by
   rw [←hz.2]
   rw [hz.1.booth] at hq
   have term:=hq.ball i
   rw [one,one_mul,one_mul] at term
   change |q (ball p i)+_ - z.node.s.center j z.node.grid i| <= z.node.s.width j/2 at term
   exact (abs_sub_le _ (z.node.s.center j z.node.grid i) _).trans
     (by linarith only [term,z.node.s.center_bound j z.node.grid i])
 have fuel : |r (ball p i) - f.hop j| <= (1-p.cut)*f.bite j/2+1/p.e.M^2:=by
   unfold j
   exact (abs_sub_le _ ((flashBrick y).box.c i) _).trans
     (by linarith only [zEE y.good hr hp i,h.box i])
 have ht : |(q none - 1)*f.s.level j| <= 1/p.e.M^2:=by
   have u:=p.zt1 (height.trans p.qxS) (x:=f.s.level j) (by
     rw [abs_of_nonneg (p.zPos.le.trans (f.s.level_ge j))]
     exact (f.s.levelHi j).trans ((p.zM (by decide)).trans (le_self_pow₀ p.zt0 (by decide))))
   linarith only [u,p.ztZ,abs_nonneg ((q none - 1)*f.s.level j)]
 have wt : |(q none - 1)*f.s.total j| <= 1/p.e.M^2:=by
   have u:=p.zt1 (height.trans p.qxS) (x:=f.s.total j) (by
     rw [abs_of_nonneg (f.s.totalPos j).le]
     exact (f.s.totalHi j).trans (((div_le_one (pow_pos p.zPos _)).mpr (one_le_pow₀ p.z1)).trans (one_le_pow₀ p.zt0)))
   linarith only [u,p.ztZ,abs_nonneg ((q none - 1)*f.s.total j)]
 have margin:10*(1/p.e.M^2)<=p.cut*f.bite j:=by
   have hu:1/p.e.zmin^1<=f.r.u:=by
     rw [pow_one]
     apply le_trans _ f.r.u_rule.1
     exact one_div_le_one_div_of_le (mul_pos (by norm_num) p.d_posR)
       (by linarith only [p.A_d,p.AK,Rise.Kz (p:=p),p.d_posR])
   have hc:1/p.e.zmin^1<=p.cut:=by
     rw [pow_one,p.cut_eq]
     exact one_div_le_one_div_of_le (pow_pos p.A_pos' _)
       ((pow_le_pow_right₀ p.A1 (by decide:200<=500)).trans (p.cast_K.symm.le.trans (Rise.Kz (p:=p))))
   rw [f.bite_eq]
   apply le_trans _ (p.invMul hc (p.invMul hu (f.s.totalLo j)))
   rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos p.scalePos _) (pow_pos p.zPos _),one_mul]
   exact (p.zPay (b:=103) (by norm_num) (by decide)).trans
     ((p.zM (by decide)).trans (le_self_pow₀ p.zt0 (by decide)))
 rw [abs_le] at endp fuel ht wt ⊢
 constructor
 · rw [le_sub_iff_add_le,le_div_iff₀ qpos]
   linarith only [endp,fuel,ht,wt,margin,f.total_bite j,f.level_hop j]
 · rw [sub_le_iff_le_add,div_le_iff₀ qpos]
   linarith only [endp,fuel,ht,wt,margin,f.total_bite j,f.level_hop j]
end Geo
namespace Geo
open scoped Classical
open FW Housing
variable {p:Stage}
abbrev Recipe (p:Stage):=Flash p->ℕ->ℕ->Option ℤ
abbrev Slot.tape (x:Slot p):=x.node.tape
abbrev Slot.ph (x:Slot p):=x.node.phase
namespace Recipe
structure Path (f:Step p) (x:Slot p) (y:Flash p) (z:Slot p):Prop where
 valid:y.Valid f
 src:qcx y.1 f.s x
 dst:qcx y.1 f.t z
 wipe:f.a.wipe x.tape=f.a.wipe z.tape
def jump (r:Recipe p) (f:Step p) (x:Slot p) (y:Flash p) (z:Slot p) :=
 r y (f.a.read x.tape) (f.a.read z.tape)
def table (r:Recipe p) (f:Step p):p.stock.Table :=
 λz x=>Sum.elim (λ _=>0) λy =>
  if Path f x y z then turn (r.jump f x y z) x.ph z.ph else 0
variable {r:Recipe p} {f:Step p} {x z:Slot p} {y:Flash p}
@[simp] theorem inl (y:Cable p):r.table f z x (.inl y)=0:=rfl
set_option maxRecDepth 4096 in
lemma inr:r.table f z x (.inr y) =
 if Path f x y z then turn (r.jump f x y z) x.ph z.ph else 0:=rfl
set_option maxRecDepth 4096 in
lemma Path.table (h:Path f x y z) (r:Recipe p) :
 r.table f z x (.inr y)=turn (r.jump f x y z) x.ph z.ph:=ite_eq_left h
set_option maxRecDepth 4096 in
lemma path (h:r.table f z x (.inr y)≠0):Path f x y z:=by
 by_contra e
 exact h (ite_eq_right e)
set_option maxRecDepth 4096 in
lemma table_ne:r.table f z x (.inr y)≠0 ↔
 Path f x y z/\turn (r.jump f x y z) x.ph z.ph≠0:=by simp [inr]
set_option maxRecDepth 4096 in
lemma edge {v:Label p} (h:r.table f z x v≠0) :
  ∃ y:Flash p,v = .inr y/\Path f x y z ∧
   ∃ a,r.jump f x y z=some a/\z.ph=spin a x.ph:=by
 cases v
 · simp at h
 rw [table_ne,turn_ne] at h
 exact ⟨_,rfl,h⟩
set_option maxRecDepth 4096 in
lemma gate (r:Recipe p) (f:Step p):Gate p.stock (r.table f) where
  trit z x
    | .inl _=>by simp
    | .inr y=>by rw [inr];split;exact turn_trit;simp
  tags h:=by
    obtain ⟨y,rfl,k,-⟩:=edge h
    exact k.valid.tags k.src k.dst
set_option maxRecDepth 4096 in
lemma Path.pass (h:Path f x y z):f.pass x.tape=f.pass z.tape :=
 (f.pass_eq (h.src.2 ▸ x.node.on) (h.dst.2 ▸ z.node.on)).mpr h.wipe
end Recipe
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX
section Relabel
variable {G:Scale} {K:Sig G} {P P':NSA.Obj.{0}}
 {m:HFinset P} {m':HFinset P'}
 [G.Light m] [G.Light m'] {d d':G.R}
abbrev qE0
  (g:QGauge G P m d K)
  (f:P'→P)
  (h:P'=P) (hf:∀ x,f x=itransport P' P h x)
  (marks:∀ x,x∈m'↔f x∈m)
  (e:d'=d) :
  QGauge G P' m' d' K where
 C:=g.C
 H:=g.H
 red p:=g.red (f p)
 legal_red:=by
  subst P'
  have d:f=λx=>x:=funext λx=>(hf x).trans (itransport_eq P P rfl x)
  subst f
  exact g.legal_red
 depth_nonneg:=e.symm ▸ g.depth_nonneg
 free_red mp _ _:=by rw [e];exact g.free_red ((marks _).mp mp) _
 red_off mp _ U:=g.red_off (mt (marks _).mpr mp) U
 red_carries p:=g.red_carries (f p)
 δ:=g.δ
 δ_nonneg:=g.δ_nonneg
 lip:=g.lip
 lip_nonneg:=g.lip_nonneg
 ht:=g.ht
 ht_isWeight:=g.ht_isWeight
 ht_change:=g.ht_change
 ht_grade:=by
  subst P' d'
  have:f=λx=>x:=by
   rw [funext hf]
   funext x
   exact itransport_eq P P rfl x
  subst f
  have:m'=m:=by
   (revert marks;refine (askSt (adB1 (adB1 (adB1 start P) m') m) _).use ?_;rintro ⟨⟨⟨_,P⟩,m'⟩,m⟩ marks)
   exact Finset.ext marks
  subst m'
  exact @g.ht_grade
end Relabel
namespace Playhouse
variable (z:Playhouse) (v:View)
open FQ
def label (p:HPrime):(z.input v).P:=(by refine (imB1 (adB1 (adB1 start z.p) p) _).pick ?_;exact (λρ=>ρ.2))
lemma qL1 (x:HPrime) (e:hPrimes=(z.input v).P) :
  z.label v x=itransport _ _ e x:=by
 apply ibox_inj
 rw [ibox_itransport]
 refine (askSt (adB1 (adB1 start z.p) x) _).use ?_
 rintro ⟨⟨_,P⟩,x⟩
 rfl
private lemma qmn {A B:NSA.Obj.{0}} (e:A=B):Legal (itransport A B e):=by
 subst B
 have h:itransport A A rfl=λx=>x:=funext λx=>itransport_eq A A rfl x
 rw [h]
 exact legal_fun λ _ _ a=>a
lemma qL2:Legal (z.label v):=by
 have e:hPrimes=(z.input v).P:=(Performance.label (z.I0 v)).symm
 rw [show z.label v=itransport _ _ e from funext λx=>z.qL1 v x e]
 exact qmn e
lemma Yf (p:HPrime) :
  p∈(z.raw v).primes↔z.label v p∈(z.input v).marks:=by
 (refine (askSt (adB1 (adB1 start z.p) p) _).use ?_;rintro ⟨⟨_,P⟩,p⟩);rfl
lemma D_eq:(z.input v).D=2*(z.raw v).bar:=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);rfl
lemma qtt :
  (z.raw v).G.res (z.input v).D=2*(z.raw v).B:=by
 rw [z.D_eq]
 unfold Params.B
 rw [Scale.res_mul,Scale.res_ofNat]
 · exact Grow.twoBound _
 · exact (z.raw v).gaps.2.2.2.1.mono (z.raw v).rG.le
instance fin:HFinite z.sound.L:=z.sound.fin
instance ne:Nonempty z.sound.L:=z.sound.nonempty
instance test:Testable z.sound.L:=z.sound.test_L
instance light_r:StageSize.R.Light z.sound.primes:=(z.raw .mid).r_small
instance light_u:StageSize.U.Light z.sound.primes:=(z.raw .mid).small
instance primes_light:(z.raw v).G.Light (z.raw v).primes:=(z.raw v).g_small
instance marks_light:(z.input v).G.Light (z.input v).marks:=(z.input v).marks_light
instance:(z.I0 .high).Airy:=z.airy _
instance:(z.input .high).G.Light (z.input .high).marks:=z.marks_light _
instance:(z.raw .high).G.Light (z.raw .high).primes:=z.primes_light _
instance:(z.I0 .mid).Airy:=z.airy _
instance:(z.input .mid).G.Light (z.input .mid).marks:=z.marks_light _
instance:(z.raw .mid).G.Light (z.raw .mid).primes:=z.primes_light _
instance:StageSize.floorG.Light z.sound.primes:=z.finish.g_small
abbrev gauge :
   QGauge (z.raw v).G hPrimes (z.raw v).primes (2*(z.raw v).B) (z.input v).sig :=
 qE0 (z.fuel v).toQGauge (z.label v) (by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);rfl) (λx=>z.qL1 v x (Performance.label (z.I0 v)).symm)
   (z.Yf v) (z.qtt v).symm
abbrev pairing :
  Low.Pairing (z.gauge v).C (z.gauge v).H (@(z.gauge v).red) (@(z.gauge v).ht) where
 cold:=(z.fuel v).compiler.cold
 hot:=(z.fuel v).compiler.hot
 price:=(z.fuel v).compiler.price
 reduce:=by
  intro I P d a g p U ig la lp fast
  exact (z.fuel v).compiler.reduce g (z.label v ∘ p) ig la (legal_fun λ _ _ a=>(z.qL2 v).map (lp.map a)) fast
lemma δ:(z.gauge v).δ=v.level.res ((ScaleSeq.Ej 15)⁻¹):=by
 change (z.fuel v).δ=(z.input v).G.res _
 rw [(z.fuel v).δ_eq,(z.input v).d_eq,(z.coin v).1]
lemma lip:(z.gauge v).lip=v.level.res (ScaleSeq.Ej 16):=by
 change (z.fuel v).lip=(z.input v).G.res _
 rw [(z.fuel v).lip_eq,(z.coin v).2]
end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq
variable [Spectrum.WAPI]
def zcL (p:Hy Production):Hy Program:=(by refine (imB1 (adB1 start p) _).pick ?_;exact (λρ=>ρ.2.toProgram))
structure Provisions (p:Hy Production):Prop where
 ziI:Premises (pH p)
 bits:(by refine (imB1 (adB1 start p) _).pick ?_;exact (λρ=>ρ.2.bits))+1=Ejbits 30
 ink:(pred (adB1 start p) (λ(ρ:(_:Unit)×Production)=>Production.qbn ρ.2))
namespace Provisions
variable {p:Hy Production} (h:Provisions p)
abbrev sound:Soundstage:=⟨_,h.ziI.size⟩
include h
lemma privileges:(pred (adB1 start p) (λ(ρ:(_:Unit)×Production)=>Scenery.Privileges ρ.2.toScenery)):=by
 have a:=h.ziI.privileges
 (revert a;refine (askSt (adB1 start p) _).use ?_;rintro ⟨_,p⟩ a);exact a
lemma pitch:Pitch.On (by refine (imB1 (adB1 start p) _).pick ?_;exact (λρ=>ρ.2.dial)):=by
  convert h.ziI.pitch using 1
  (refine (askSt (adB1 start p) _).use ?_;rintro ⟨_,p⟩);rfl
set_option maxHeartbeats 330000 in
lemma runnable (ready:Oracle.Ready) (v:View) :
   Runnable (qCW p) v.level logHorizonCore:=by
 generalize e:qCW p=f
 have a:Drum.On (by refine (imB1 (adB1 start f) _).pick ?_;exact (λρ=>ρ.2.s)):=by
   convert h.pitch.drum using 1
   subst f
   (refine (askSt (adB1 start p) _).use ?_;rintro ⟨_,p⟩);rfl
 constructor
 · exact ready
 · have hx:((by refine (imB1 (adB1 start f) _).pick ?_;exact (λρ=>Nat.cast ρ.2.s.J)):Hy ℝ)=Drum.J:=by rw [←a.1];(refine (askSt (adB1 start f) _).use ?_;rintro ⟨_,f⟩);rfl
   erw [hx]
   exact Drum.age
 · have hx:((by refine (imB1 (adB1 start f) _).pick ?_;exact (λρ=>Nat.cast ρ.2.s.M)):Hy ℝ)=Drum.M:=by rw [←a.2.2.2.1];(refine (askSt (adB1 start f) _).use ?_;rintro ⟨_,f⟩);rfl
   erw [hx]
   exact Drum.width
 · have hx:(by refine (imB1 (adB1 start f) _).pick ?_;exact (λρ=>ρ.2.s.L))=Drum.L:=Eq.trans (by (refine (askSt (adB1 start f) _).use ?_;rintro ⟨_,f⟩);rfl) a.2.2.2.2.2
   erw [hx]
   exact (EjS_cmp 16).2.change (Scale.le_def.mp
     ((castEj_lt (show 16<17 by decide)).le.trans v.range.1))
 · have hx:((by refine (imB1 (adB1 start f) _).pick ?_;exact (λρ=>Nat.cast ρ.2.s.G)):Hy ℝ)=Drum.G:=by rw [←a.2.2.1];(refine (askSt (adB1 start f) _).use ?_;rintro ⟨_,f⟩);rfl
   erw [hx]
   exact (Ej_gap (show 50<55 by decide)).shrink
     ((Scale.le_def.mp v.range.2).change (EjS_cmp _).1)
 · constructor
   have:=h.sound.light_raw v
   convert v.level.light_mod h.sound.primes using 1
   subst f
   (refine (askSt (adB1 start p) _).use ?_;rintro ⟨_,p⟩);rfl
 · have:HFinite (obj (adB1 start f) (λ(ρ:(_:Unit)×FQ.Frame)=>ρ.2.K.V)):=by (refine (askSt (adB1 start f) _).use ?_;rintro ⟨_,f⟩);infer_instance
   rw [testable_iff_card]
   have m:(hcard (obj (adB1 start f) (λ(ρ:(_:Unit)×FQ.Frame)=>ρ.2.K.V)):(fixed ℝ))=HFinset.card h.sound.primes*h.sound.k.dg:=by
     subst f;(refine (askSt (adB1 start p) _).use ?_;rintro ⟨_,p⟩)
     change ((Nat.card p.retain):ℝ)=_
     rw [Nat.card_eq_fintype_card,Fintype.card_coe]
     exact_mod_cast p.retain_card
   exact (Grow.of_nonneg_le (trop_hnatCast _) (m.le.trans h.sound.zfQ)).trans
     (Grow.of_not_flip (Cloud_below (by decide:0<630000000)))
set_option maxHeartbeats 335000 in
abbrev zgv (ready:Oracle.Ready) (mill:FQ.Delivery):Playhouse where
 p:=p
 size:=h.ziI.size
 runs:=h.runnable ready
 width:=by
  apply le_trans _ Pitch.offset.2
  rw [← h.pitch.width]
  refine (askSt (adB1 start p) _).use ?_
  rintro ⟨_,p⟩
  exact le_rfl
 pad:=Eq.trans (by (refine (askSt (adB1 start p) _).use ?_;rintro ⟨_,p⟩);rfl) h.ziI.pad
 bits:=h.bits
 l:=Eq.trans (by (refine (askSt (adB1 start p) _).use ?_;rintro ⟨_,p⟩);rfl) h.pitch.drum.2.1
 L:=Eq.trans (by (refine (askSt (adB1 start p) _).use ?_;rintro ⟨_,p⟩);rfl) h.pitch.drum.2.2.2.2.2
 mill:=mill
end Provisions
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq
abbrev Ceiling:=View.high.level
namespace Playhouse
variable (z:Playhouse)
class OffBook:Prop where
 pitch:Pitch.On (by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>ρ.2.dial))
 score:(pred (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>Score ρ.2.theater.P ρ.2.K0))
 retail:(pred (adB1 start z.1) (λ(ρ:(_:Unit)×Production)=>Program.qcy ρ.2.toProgram))
 ink:(pred (adB1 start z.1) (λ(ρ:(_:Unit)×Production)=>Production.qbn ρ.2))
lemma qZZ [Spectrum.WAPI] (h:Provisions z.p) (retail:(pred (adB1 start z.1) (λ(ρ:(_:Unit)×Production)=>Program.qcy ρ.2.toProgram))) :
  z.OffBook:=by
 refine ⟨h.pitch, ?_,retail,h.ink⟩
 have a:=h.privileges
 (revert a;refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩ a);exact a.score
section
variable [z.OffBook]
lemma pitch:Pitch.On (by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>ρ.2.dial)):=OffBook.pitch
lemma score:(pred (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>Score ρ.2.theater.P ρ.2.K0)):=OffBook.score
lemma retail:(pred (adB1 start z.1) (λ(ρ:(_:Unit)×Production)=>Program.qcy ρ.2.toProgram)):=OffBook.retail
lemma ink:(pred (adB1 start z.1) (λ(ρ:(_:Unit)×Production)=>Production.qbn ρ.2)):=OffBook.ink
end
abbrev high:=z.raw .high
abbrev k:=z.high.k
abbrev kit:=z.high.kit
abbrev n:=z.high.n
abbrev bar:=z.high.bar
abbrev K0:=z.high.K0
abbrev primes:=z.high.primes
abbrev Col:=z.high.branch
abbrev Pod:=(z.I0 .high).Pad
instance:HFinite z.Pod:=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);infer_instance
lemma zhw:(hcard z.Pod:(fixed ℝ))=Ej 14 :=
  calc
    _=((by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Nat.cast ρ.2.pad))):=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);change (Nat.card (Fin P.pad):ℝ)=_;rw [Nat.card_fin]
    _=_:=by rw [← EjN_cast 14, <- z.pad];(refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);rfl
instance pod_small (v:View):v.level.Small z.Pod :=
 ⟨inferInstance,by rw [z.zhw];exact padMod v⟩
instance pod_small_high:Ceiling.Small z.Pod:=z.pod_small .high
instance pod_small_mid:View.mid.level.Small z.Pod:=z.pod_small .mid
lemma facts :
  z.bar=StageSize.R.v/\(z.n:(fixed ℝ))=Q 1000000000 ∧
  (hcard z.sound.L:(fixed ℝ))<=Cloud 640000000 ∧
  10^12<=z.K0/\(Grow 2 z.K0 1) :=
 ⟨z.sound.facts.1,z.sound.facts.2.1,z.sound.facts.2.2.1,z.size.bound_K0⟩
def master:=z.bar^2
end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
namespace Deck
lemma flash {D:Lab C} {d:Deck E} {r:(fixed ℤ)} (box:d.Box r)
  (n:0<=r) (m:polish.Mod r) (g:Glass E D (peak G)) :
  ∃ e:Deck D,d.Wed g.cable e/\e.Box r/\d.Expense e 1:=by
 let R:Reel (peak G):=⟨r,n,peakMod G m⟩
 obtain ⟨e,eq,w⟩:=send (Y:=λt=>g.emit R (d.tok t))
  (legal_fun λ _ _ ht=>(g.legal_emit R).map (d.legal.map ht)) (λt=>g.wire R (box t))
 refine ⟨e,w,λt => ?_,w.expense ?_⟩
 · rw [eq];exact g.zbox R _
 intro t u
 rw [Ray.d2_formula,Ray.d2_formula,one_mul]
 exact (((g.energy (w t)).add (g.energy (w u))).sub
  ((g.pair (w t) (w u)).mul_left (Grow.twoBound _))).le
variable {d:Deck E} {R R':E.Ray} {i j:(fixed ℤ)} (s:Slice d.bay R R' i j)
def slice:Deck s.tray.lab where
 bay:=s.cable.bay _
 tok t:=s.tray.see (d.tok t)
 legal:=legal_fun λ _ _ ht=>s.tray.legal_see.map (d.legal.map ht)
 wave _ _:=(s.twin (d.wave ..)).out
lemma zzO:d.Wed s.cable (slice s):=λt=>s.linked (d.duo t)
lemma zzL:d.Expense (slice s) s.tray.share⁻¹.val:=by
 apply (zzO s).expense
 intro t u;dsimp [slice]
 (exact Slice.d2 s (duo d t) (duo d u))
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
open Dither
lemma qrI {d:Deck (room Ω pos)} (p:d.Plays) (box:d.Box pathRad)
  {R R':(room Ω pos).Ray} (s:Slice d.bay R R' i j)
  {t:Dither.Tilt G} [Testable (t.Hand Ω)]
  (P:Projector (peak G) s.tray t) :
  ∃ e:Deck P.lab,(slice s).Expense e 1/\e.Box pathRad/\e.Plays ∧
   ∀ g,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (R.pull g) R)->d.Mirror e g (every t.Col g):=by
 have b:(slice s).Box pathRad:=λ _=>s.tray.zbox (box _)
 obtain ⟨e,w,eb,ex⟩:=flash b (zradNN _)
  (zradMod (QS_strictMono.monotone (by decide:507300000<=509000000))) P.glass
 refine ⟨e,ex,eb,w.plays ((zzO s).plays p),λg h a b k => ?_⟩
 exact P.follow (w a) (w b)
  (s.follows h (d.duo a).fst (d.duo b).fst k)
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
def ones:Weights:=(by refine (im (ad start (QN 506000000)) _).pick ?_;exact (λρ x=>1))
@[simp] theorem ones_apply (i):ones i=1:=by (refine (ask (ad (ad start (QN 506000000)) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);rfl
namespace Deck
variable (d:Deck E)
def Y (r:Reads) (s:Bit):=cool.on (d.base r s)
lemma legal_Y:Legal d.Y:=by unfold Y;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (legal_on J_1) (legal_auto cool J_1)) (Plot.app (Plot.app (legal_base d J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
lemma uF (r s) :
  d.bay.Beam (d.Y r s) (d.Y r (rev s)) :=
 cool.beam (d.qhD ..).beam
def X (u:Pairing) (s:Bit):=cool.on (d.x u s)
lemma legal_X:Legal d.X:=by unfold X;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (legal_on J_1) (legal_auto cool J_1)) (Plot.app (Plot.app (legal_x d J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
lemma eI (u s) :
  d.bay.Beam (d.X u s) (d.X u (rev s)) :=
 cool.beam (d.zOD ..).beam
def Wind (u:Pairing) (s:Bit):=dry.on (d.a u variance s)
lemma KU:Legal d.Wind:=by unfold Wind;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (legal_on J_1) (legal_auto dry J_1)) (Plot.app (Plot.app (Plot.app (qNW d J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto variance J_1)) ‹Plot x_1›)
lemma jM (u s) :
  d.bay.Beam (d.Wind u s) (d.Wind u (rev s)) :=
 dry.beam (d.qdC ..).beam
def run (b:Bit) (v:Weights) (s:Bit) (j:(fixed ℕ)):=cool.on (d.path b (linear v) s j)
lemma qPq:Legal linear:=by
 have:=pageBank
 refine legal_fun λQ _ hv =>
  plot_ipack (legal_auto Bank Q) (legal_auto Cell Q) (plot_fun λR u _ hi => ?_)
 exact pageEntr.map ((((legal_ieval.app (legal_auto Bank)).app (legal_auto (fixed ℤ))).map (hv.reindex u)).app hi)
lemma legal_run:Legal d.run:=by
 refine legal_fun λ _ _ hb=>plot_fun λ _ u _ hv=>plot_fun λ _ v _ hs =>
  plot_fun λQ w _ hj => ?_
 exact (Gain.legal_on.map (legal_auto cool Q)).app
  ((((d.legal_path.map (((hb.reindex u).reindex v).reindex w)).app
   (qPq.map ((hv.reindex v).reindex w))).app (hs.reindex w)).app hj)
lemma zsD (b v s j) :
  d.bay.Beam (d.run b v s j) (d.run b v (rev s) j) :=
 cool.beam (d.zeb ..).beam
def M (b s:Bit):=(pool*cool).on (d.path b (linear ones) s N)
lemma qbM (b s) :
  d.bay.Beam (d.M b s) (d.M b (rev s)) :=
 (pool*cool).beam (d.zeb ..).beam
def I1 (b s:Bit):=(pool*dry).on (d.path b spread s N)
lemma Ns (b s) :
  d.bay.Beam (d.I1 b s) (d.I1 b (rev s)) :=
 (pool*dry).beam (d.zeb ..).beam
lemma bankOne:1<=G.res N:=by
 rw [← G.res_one];exact (Scale.res_le_iff G.mod_one
  (qDeep G (by decide:506000000<=510000000))).mpr (.of_le (qOne _))
lemma DP:pool.qEa G=(G.res N)⁻¹:=by
 exact Scale.res_inv (qDeep G (by decide:506000000<=510000000))
   (λh=>h (Grow.of_nonneg_le zero_le_one (qOne _)))
lemma OZ (f:Bank->G.R) (l:Legal f) :
  ravg f=pool.qEa G*Scale.sum f:=by
 have:=pageBank
 rw [ravg,rexpect_unif l,div_eq_inv_mul,DP,hcard_hFin]
variable {d} {Z:E.Ray}
lemma Plays.avg (p:d.Plays) (b q s) (g:Gain) (z:d.bay.Cal Z) :
  (AlmostEq (peak G) (((pool*g).on (d.path b q s N)).pair Z) (ravg (λi=>(g.on (d.atom b q s i)).pair Z))):=by
 have score:=(g.fold (p.fold b q s)).score zAc
  (λi=>g.span (d.qga b q s i).beam.span)
 rw [Gain.qYb,Gain.pair,OZ _ (pairLeg (g.fold (p.fold b q s)).leg Z)]
 have low:(Grow (peak G) (pool.qEa G) 1):=peakRes G pool.small
 exact (score.eq z).mul_left low
lemma Plays.YH (p:d.Plays) (b s) (z:d.bay.Cal Z) :
  (AlmostEq (peak G) ((d.I1 b s).pair Z) (ravg (λi=>(d.Wind (ipair b i) s).pair Z))):=by
 simpa [I1,atom,Wind] using p.avg b spread s dry z
variable (d)
lemma qdD (u s):d.a u (entr 0) s=0:=by
 unfold a
 set R:=d.x _ _
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.rescore (R.val w) (dial G (entr 0) s).run (dial G (entr 0) s).mono (dial G (entr 0) s).mod (dial G (entr 0) s).legal=0 from (by rename_i qi1;have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(Ray.bend R (dial G (entr 0) s)).val w=Ray.val 0 w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(dial G (entr 0) s).run x=0 from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (dial G (entr 0) s)) (@Curve.mod G (dial G (entr 0) s)) (@Curve.legal G (dial G (entr 0) s));have q3 := @Obj.Stage.Eval.zero G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w));exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q3)) q0))
 intros;simp [dial,effect,val_entr (x:=0) (by rw [abs_zero];exact capNonneg)]
lemma Os (u s):d.a u (entr 1) s=d.x u s:=by
 have v:=val_entr (x:=1) (by
  rw [abs_one];simpa using (hnatCast_le (α:=ℤ)).mpr (hnat_lt.mp (QN_pos 503600000)))
 unfold a
 rw [show side (entr 1) s=s by simp [side,v]]
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.rescore ((x d u s).val w) (dial G (entr 1) s).run (dial G (entr 1) s).mono (dial G (entr 1) s).mod (dial G (entr 1) s).legal=(x d u s).val w from (by rename_i qi1;have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(Ray.bend (x d u s) (dial G (entr 1) s)).val w=(x d u s).val w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(dial G (entr 1) s).run x=x from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) ((x d u s).val w) ((x d u s).val w) (Obj.stageOf ((x d u s).val w) ((x d u s).val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (dial G (entr 1) s)) (@Curve.mod G (dial G (entr 1) s)) (@Curve.legal G (dial G (entr 1) s));exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q1)) q0))
 intros;simp [dial,effect,v]
variable {d}
lemma Plays.Fs (p:d.Plays) (b s) (z:d.bay.Cal Z) :
  (AlmostEq (peak G) ((d.M b s).pair Z) (ravg (λi=>(d.X (ipair b i) s).pair Z))):=by
 simpa [M,atom,Os,X] using p.avg b (linear ones) s cool z
def square (x:(fixed ℝ)):=min |x| clip^2
def Z2 (G:Scale) [Deep G] (s:Bit):Curve G where
 run x:=dry.val*effect variance s (K*x)
 mono:=λ _ _ h=>mul_le_mul_of_nonneg_left
  (effect_mono _ _ (mul_le_mul_of_nonneg_left h (by (linarith only [(Q_large 507000000).1])))) dry.nn
 mod:=by
  intro x m
  have u:=qDeep G (by decide:507000000<=510000000)
  exact (dry.mod G).mul (effect_mod variance s u (u.mul m))
 legal:=legal_fun λQ _ hx =>
  Lift.plot_map₂ (λx y:ℝ=>x*y) (legal_auto dry.val Q)
   (((legal_effect.map (legal_auto variance Q)).app (legal_auto s Q)).app
    (Lift.plot_map₂ (λx y:ℝ=>x*y) (legal_auto K Q) hx))
lemma tY (s x) :
  Z2 G s x=sign s*square x+2*clip*x:=by
 have k:0<K:=by (exact (Q_large 507000000).left)
 simp only [Z2,effect,ite_true,weigh,qv9,square,abs_mul,abs_of_pos k]
 rw [mul_comm clip,← mul_min_of_nonneg _ _ k.le]
 field_simp
lemma wind (d:Deck E) (u s) :
  d.Wind u s=(d.X u s).bend (Z2 G s):=by
 unfold Wind X a
 rw [side_variance]
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.rescore (Obj.Flag.rescore ((x d u s).val w) (dial G variance s).run (dial G variance s).mono (dial G variance s).mod (dial G variance s).legal) (curve dry G).run (curve dry G).mono (curve dry G).mod (curve dry G).legal=Obj.Flag.rescore (Obj.Flag.rescore ((x d u s).val w) (curve cool G).run (curve cool G).mono (curve cool G).mod (curve cool G).legal) (Z2 G s).run (Z2 G s).mono (Z2 G s).mod (Z2 G s).legal from (by rename_i qi1;have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(on dry (Ray.bend (x d u s) (dial G variance s))).val w=(Ray.bend (on cool (x d u s)) (Z2 G s)).val w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(curve dry G).run ((dial G variance s).run x)=(Z2 G s).run ((curve cool G).run x) from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) ((x d u s).val w) ((x d u s).val w) (Obj.stageOf ((x d u s).val w) ((x d u s).val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (dial G variance s)) (@Curve.mod G (dial G variance s)) (@Curve.legal G (dial G variance s));have q3:=Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve dry G)) (@Curve.mod G (curve dry G)) (@Curve.legal G (curve dry G));have q4:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve cool G)) (@Curve.mod G (curve cool G)) (@Curve.legal G (curve cool G));have q5:=Obj.Stage.Eval.rescore q4 _ (@Curve.mono G (Z2 G s)) (@Curve.mod G (Z2 G s)) (@Curve.legal G (Z2 G s));exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q3 q5)) q0))
 intros;simp [Z2,dial,curve,mul_inv_cancel_left₀ (show K≠0 by (linarith only [(Q_large 507000000).left]))]
lemma JF:G.Mod clip:=qDeep G (by decide:504000000<=510000000)
abbrev A8 (G:Scale) [Deep G]:=G.res' (2*clip) (Scale.Mod.mul (Grow.twoBound _) JF)
lemma zOa (d:Deck E) (u s) :
  (d.Wind u s).energy ≤
   G.res' (2*clip^4) (Scale.Mod.mul (Grow.twoBound _) (JF.pow _))+2*(A8 G)^2*(d.X u s).energy:=by
 rw [d.wind]
 unfold A8
 refine Stat.le (@Ray.stat_energy G κ C E ((d.X u s).bend (Z2 G s)))
  (@Stat.add G κ C E _ _ _ _ (@stat_const G κ C E _)
   (@Stat.mul G κ C E _ _ (@Ray.stat_energy G κ C E (d.X u s)) _)) ?_
 intro w
 have x0 := @Obj.Stage.Eval.x G κ C (E.V w) (d.X u s w) (d.X u s w) (Obj.stageOf (d.X u s w) (d.X u s w))
 have x1:=Obj.Stage.Eval.rescore x0 _ (Z2 G s).mono (Z2 G s).mod (Z2 G s).legal
 have md := @Obj.Stage.dim G κ C (E.V w) (d.X u s w) (d.X u s w) (Obj.stageOf (d.X u s w) (d.X u s w))
 have qa:=Obj.Stage.scalar_rep _ (Scale.Mod.mul (Grow.twoBound _) ((JF (G:=G)).pow 4))
 have qb:=Obj.Stage.scalar_rep _ (Scale.Mod.mul (Grow.twoBound _) (JF (G:=G)))
 have qc:=Obj.Stage.Scalar.mul (@Obj.Stage.scalar_default G 2) (Obj.Stage.Scalar.pow qb 2)
 have rhs:=Obj.Stage.Val.add (Obj.Stage.Val.mul_l md qa) (Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair x0 x0) qc)
 refine Obj.Stage.finish _ (Obj.Stage.le (Obj.Stage.Eval.pair x1 x1) rhs) ?_
 intro x;intros;rw [tY]
 have:(sign s*square x)^2<=clip^4:=by
  have h:=pow_le_pow_left₀ (le_min (abs_nonneg x) (Q_pos 504000000).le)
   (min_le_right |x| clip) 4
  rcases signs s with rfl|rfl <;> simp only [sign_plus,sign_minus,square] <;>
   convert h using 1 <;> ring
 rw [Scale.R.val_ofNat]
 linarith [sq_nonneg (sign s*square x - 2*clip*x)]
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
open Gain Tally
scoped instance playTestBank:Testable Bank:=(Fits.of (A:=Bank) (by rw [card_fin_cast];exact poundN)).test
omit [Deep G] in
lemma slide (g:HPerm Ω) (X Y:(room Ω pos).Ray) :
  (X.pull g).pair Y=X.pair (Y.pull g⁻¹):=by
 rw [← Ray.pull_pair g X,← Ray.pull_mul,inv_mul_cancel,Ray.pull_self]
omit [Deep G] in
lemma DE {p:G.R} {X:(room Ω pos).Ray} (h:X.Mild p) (g:HPerm Ω) :
 (X.pull g).Mild p:=by rwa [Ray.Mild,Ray.pull_energy]
variable {g:HPerm Ω}
lemma qg7 (p:HPerm Bank) (f:Bank->G.R) (l:Legal f:=by exact byPlot _) :
    Scale.sum (λi=>f (p i))=Scale.sum f:=by
  have lp:Legal (λi=>p i):=legal_fun λQ _ hi =>
    (Current.permAt.map (legal_auto p Q)).app hi
  exact Scale.sum_bij (λi=>p i) lp (HEquiv.equiv p).bijective l (λ _=>rfl)
lemma zCb {F:Bay (room Ω pos) (peak G)}
  {X Y} {a b:Bank->(room Ω pos).Ray}
  (x:F.Score a X) (y:F.Score b Y) (p:HPerm Bank)
  (h:∀ i,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((a (p i)).pull g) (b i))) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (X.pull g) Y):=by
 have la:Legal a:=x.legal
 have lb:Legal b:=y.legal
 have c:=x.card
 have eq (Z:(room Ω pos).Ray) (z:Z.Mild (peak G)) :
   (AlmostEq (peak G) (Scale.sum (λi=>(a i).pair (Z.pull g⁻¹))) (Scale.sum (λi=>(b i).pair Z))):=by
  rw [← qg7 p (λi=>(a i).pair (Z.pull g⁻¹)) (pairLeg la _)]
  have lp:Legal (λi=>a (p i)) :=
   legal_fun λQ _ hi=>la.map ((Current.permAt.map (legal_auto p Q)).app hi)
  refine labEqSum c (pairLeg lp _) (pairLeg lb Z) ?_;intro i;rw [← slide];exact (h i).pair_l z
 have m:=DE x.cal.mild g
 have ex:=eq _ m
 simp only [←Ray.pull_mul,mul_inv_cancel,Ray.pull_self] at ex
 have formula:=(X.pull g).d2_formula Y
 rw [Ray.pull_energy] at formula;unfold Ray.energy at formula
 have a₁:=((x.eq x.cal).trans ex).le.trans (y.le m)
 have a₂:=((y.eq y.cal).trans (eq Y y.cal.mild).symm).le.trans (x.le (DE y.cal.mild g⁻¹))
 rw [Y.pair_comm (X.pull g)] at a₁
 rw [← slide] at a₂
 have e:AlmostLE (peak G) ((X.pull g).d2 Y) 0 :=
  (a₁.add a₂).balance (by rw [formula];exact le_of_eq (by ring))
 unfold AlmostLE at e
 rw [sub_zero,max_eq_left ((X.pull g).d2_nonneg Y)] at e
 exact e
namespace Deck
variable {d:Deck (room Ω pos)} {u v:Pairing}
def Spot (d:Deck (room Ω pos)) (g:HPerm Ω) (u v:Pairing) :=
 ∀ s,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.x u s).pull g) (d.x v s))
lemma Spot.a (e:d.Spot g u v) (c s) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.a u c s).pull g) (d.a v c s)):=by
 unfold Deck.a;rw [Ray.bend_pull];exact (e _).bendZ (dial_tame _ _) ((d.zOD ..).fst.pull _) (d.zOD ..).fst
lemma Spot.X (e:d.Spot g u v) (s) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.X u s).pull g) (d.X v s)):=by
 unfold Deck.X;rw [Gain.pull];exact cool.near (e s)
lemma Spot.Wind (e:d.Spot g u v) (s) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.Wind u s).pull g) (d.Wind v s)):=by
 unfold Deck.Wind;rw [Gain.pull];exact dry.near (e.a variance s)
lemma Plays.spin (a:d.Plays) (b b':Bit) (q q':Page) (s) (p:HPerm Bank)
  (x:∀ i,d.Spot g (ipair b (p i)) (ipair b' i)) (matchup:∀ i,q (p i)=q' i) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.path b q s N).pull g) (d.path b' q' s N)):=by
 refine zCb (a.score ..) (a.score ..) p ?_
 intro i;unfold atom;rw [matchup];exact (x i).a _ _
lemma Plays.hold (a:d.Plays) (b q s) {j} (lt:j<=N)
  (x:∀ i,hval i<j->d.Spot g (ipair b i) (ipair b i)) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.path b q s j).pull g) (d.path b q s j)):=by
 refine zCb (a.score_at _ _ _ lt) (a.score_at _ _ _ lt) 1 ?_
 intro i;rw [HPerm.one_apply];unfold Fold.mask;split
 · exact (x i (by assumption)).a _ _
 · rw [Ray.zero_pull];exact Ray.Near.refl _
def Even (d:Deck (room Ω pos)) :=
 ∀ p:HPerm Pairing, ∃ g, ∀ u,d.Spot g (p u) u
def Free (d:Deck (room Ω pos)) :=
 ∀ p:HPerm Bank, ∃ g, ∀ i,d.Spot g (ipair live (p i)) (ipair live i)
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
def o3 (g:Gain) (x:(fixed ℤ)):Gain where
 val:=g.val * |(val (entr x):(fixed ℝ))|
 nn:=mul_nonneg g.nn (abs_nonneg _)
 small:=by
  have v:=(hintCast_le (α:=ℝ)).mpr (val_le (entr x))
  rw [hintCast_add,hintCast_one,hintCast_hnatCast,zabs] at v
  have a:Grow polish.v (cap:fixed ℝ) 1:=qPay (by decide:503600000<=509000000)
  exact g.small.mul ((Grow.boundedAbs (a.add (Grow.refl _)) v).absLeft)
lemma qOB:Legal entr:=by
 refine legal_fun λQ _ hx => ?_
 let A:=(_:Unit)×ℕ
 let B:=(_:A)×(ℤ)
 exact Transfer.Prog.plot_read B (λρ=>Fin (ρ.1.2+ρ.1.2+1+1))
  (λρ=>⟨min (Int.toNat (ρ.2+Nat.cast ρ.1.2)) (ρ.1.2+ρ.1.2),Nat.lt_succ_of_le (Nat.le_succ_of_le (min_le_right ..))⟩)
  (Transfer.Prog.plot_push A (λ _=>ℤ)
   (legal_auto _ Q) hx)
lemma qQK:Legal val:=by
 refine legal_fun λQ _ hc => ?_
 let A:=(_:Unit)×ℕ
 let B:=(ρ:A)×(Fin (ρ.2+ρ.2+1+1))
 exact Transfer.Prog.plot_read B (λρ=>ℤ)
  (λρ=>Nat.cast ρ.2.val - Nat.cast ρ.1.2)
  (Transfer.Prog.plot_push A (λρ=>Fin (ρ.2+ρ.2+1+1))
   (legal_auto _ Q) hc)
lemma qQu:Legal o3 :=
 legal_fun λ _ _ hg=>plot_fun λQ u _ hx =>
  Lift.plot_map₂ (λa b:ℝ=>a*b) (Gain.legal_val.map (hg.reindex u))
   ((NSA.legal_abs (α:=ℝ)).map
    (Lift.plot_map (λi:ℤ=>(i:ℝ)) (qQK.map (qOB.map hx))))
def turn (s:Bit) (x:(fixed ℤ)):=side (entr x) s
lemma legal_turn:Legal turn :=
 legal_fun λ _ _ hs=>plot_fun λ _ u _ hx =>
  (legal_side.map (qOB.map hx)).app (hs.reindex u)
lemma Fp {x:(fixed ℤ)} (g:Gain) (h : |x| <= cap) :
  (o3 g x).val=g.val * |(x:(fixed ℝ))| := by
 simp [o3,val_entr h]
namespace Deck
variable (d:Deck E)
def line (g:Gain) (v:Weights) (s:Bit) (j:(fixed ℕ)) :=
 (g*cool).on (d.path live (linear v) s j)
def cell (g:Gain) (v:Weights) (s:Bit) (i:Bank) :=
 (o3 g (v i)).on (d.X (ipair live i) (turn s (v i)))
lemma legal_line:Legal d.line:=by
 refine legal_fun λ _ _ hg=>plot_fun λ _ u _ hv=>plot_fun λ _ v _ hs =>
  plot_fun λQ w _ hj => ?_
 have m:=(Gain.legal_mul.map (((hg.reindex u).reindex v).reindex w)).app (legal_auto cool Q)
 exact (Gain.legal_on.map m).app ((((d.legal_path.map (legal_auto live Q)).app
  (qPq.map ((hv.reindex v).reindex w))).app (hs.reindex w)).app hj)
lemma qR4 (g v s j):d.line g v s j=g.on (d.run live v s j):=by
 rw [line,qYb,run]
lemma zG (g v s j) :
  d.bay.Beam (d.line g v s j) (d.line g v (rev s) j) :=
 (g*cool).beam (d.zeb ..).beam
lemma Hw (g v s i):d.bay.Span (d.cell g v s i) :=
 Gain.span _ (d.eI ..).span
lemma cell_eq (g v s) :
  d.cell g v s=λi=>(g*cool).on (d.atom live (linear v) s i):=by
 funext i
 unfold cell atom turn a X
 rw [linear_apply]
 set R:=d.x _ _
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.rescore (Obj.Flag.rescore (R.val w) (curve cool G).run (curve cool G).mono (curve cool G).mod (curve cool G).legal) (curve (o3 g (ieval v i)) G).run (curve (o3 g (ieval v i)) G).mono (curve (o3 g (ieval v i)) G).mod (curve (o3 g (ieval v i)) G).legal=Obj.Flag.rescore (Obj.Flag.rescore (R.val w) (dial G (entr (ieval v i)) s).run (dial G (entr (ieval v i)) s).mono (dial G (entr (ieval v i)) s).mod (dial G (entr (ieval v i)) s).legal) (curve (g*cool) G).run (curve (g*cool) G).mono (curve (g*cool) G).mod (curve (g*cool) G).legal from (by rename_i qi1;have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(on (o3 g (ieval v i)) (on cool R)).val w=(on (g*cool) (Ray.bend R (dial G (entr (ieval v i)) s))).val w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(curve (o3 g (ieval v i)) G).run ((curve cool G).run x)=(curve (g*cool) G).run ((dial G (entr (ieval v i)) s).run x) from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve cool G)) (@Curve.mod G (curve cool G)) (@Curve.legal G (curve cool G));have q3 := @Curve.legal G (curve (o3 g (ieval v i)) G);have q4:=Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve (o3 g (ieval v i)) G)) (@Curve.mod G (curve (o3 g (ieval v i)) G)) q3;have q5:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (dial G (entr (ieval v i)) s)) (@Curve.mod G (dial G (entr (ieval v i)) s)) (@Curve.legal G (dial G (entr (ieval v i)) s));have q6:=Obj.Stage.Eval.rescore q5 _ (@Curve.mono G (curve (g*cool) G)) (@Curve.mod G (curve (g*cool) G)) (@Curve.legal G (curve (g*cool) G));exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q4 q6)) q0))
 intros;simp [curve,dial,effect,o3];ring
variable {d}
lemma Plays.line (p:d.Plays) (g v s) :
  Fold (peak G) (d.cell g v s) (d.line g v s):=by
 rw [d.cell_eq]
 exact Gain.fold _ (p.fold ..)
lemma Plays.sheet (p:d.Plays) (g v s) :
  d.bay.Score (d.cell g v s) (d.line g v s N) :=
 (p.line ..).score zAc (λ _=>d.Hw ..)
lemma cell_zero (d:Deck E) (g) {v} (s i) (z:v i=0) :
  d.cell g v s i=0:=by
 rw [cell,z]
 set R:=d.X _ _
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.rescore (R.val w) (curve (o3 g 0) G).run (curve (o3 g 0) G).mono (curve (o3 g 0) G).mod (curve (o3 g 0) G).legal=0 from (by rename_i qi1;have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(on (o3 g 0) R).val w=Ray.val 0 w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(curve (o3 g 0) G).run x=0 from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve (o3 g 0) G)) (@Curve.mod G (curve (o3 g 0) G)) (@Curve.legal G (curve (o3 g 0) G));have q3 := @Obj.Stage.Eval.zero G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w));exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q3)) q0))
 intros;simp [curve,o3,val_entr (x:=0) (by rw [abs_zero];exact capNonneg)]
lemma Plays.finish (p:d.Plays) (g v s) {n} (le:n<=N)
  (short:∀ i,n<=hval i->v i=0) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (d.line g v s N) (d.line g v s n)):=by
 have y:=(p.line g v s).score_at zAc (λ _=>d.Hw ..) n le
 have eq:Fold.mask (d.cell g v s) n=d.cell g v s:=by
  funext i;unfold Fold.mask;split
  · rfl
  · symm;exact cell_zero d _ _ _ (short i (le_of_not_gt (by assumption)))
 rw [eq] at y
 exact Bay.match_values (p.sheet g v s) y (λ _ _=>by (exact AlmostEq.refl _))
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
lemma Fk (G:Scale) [Deep G]:Grow (peak G) (price G) 1 :=
 peakRes G (show locPrice<=polish from QS_strictMono.monotone (by decide:100<=509000000))
lemma fD (G:Scale) [Deep G] {i:ℕ} (h:i<=509000000) :
 Grow (peak G) (G.res (Q i)) 1:=peakRes G (qPay h)
lemma LA {p a b:G.R} (e:AlmostEq p a b) (m:Much p a 1):Much p b 1:=by
 have h:Much p (b-a) 1:=e.symm
 simpa using h.add m
lemma N4 (G:Scale) [Deep G] {i j:ℕ} (h:i<=j) (b:j<=510000000:=by decide) :
    Grow (G.res (Q j)) (G.res (Q i)) 1:=by
  apply liftGrow
  exact (Grow.of_nonneg_le (Q_pos _).le (Q_strictMono.monotone h)).trans
     (((Scale.res_approx (qDeep G b)).shrink (G.res (Q j)).mod).bounded (Grow.selfBound _))
def peel (b x:(fixed ℝ)):=max 0 (x-|b|/2)+min 0 (x+|b|/2)
lemma zeT (b:fixed ℝ):peel b 0=0:=by
 have k:0 <= |b| / 2:=div_nonneg (abs_nonneg b) (by norm_num)
 unfold peel
 rw [zero_sub,zero_add,max_eq_left (neg_nonpos.mpr k),min_eq_left k,add_zero]
lemma zeO (b:fixed ℝ) {x y:fixed ℝ} (h:x<=y) :
  peel b y - peel b x<=y - x:=by
 unfold peel
 have k:=abs_nonneg b
 simp only [max_def,min_def]
 split_ifs <;> linarith
lemma zeN (b x:fixed ℝ) : |peel b x| <= |x| := by
 unfold peel
 have k:=abs_nonneg b
 rw [abs_le]
 have a:=le_abs_self x
 have e:=neg_le_abs x
 simp only [max_def,min_def]
 split_ifs <;> constructor <;> linarith
end Player
end XTR
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
def E1 (G:Scale) (b:(fixed ℝ)):Curve G where
 run:=peel b
 mono:=by intro x y h;unfold peel;gcongr
 mod:=by
  intro x m
  exact (Grow.of_abs_le (zeN b x)).trans m
 legal:=legal_fun λQ _ hx =>
  Lift.plot_map₂ (λx y:ℝ=>x+y)
   (Lift.plot_map₂ (λx y:ℝ=>max x y) (legal_auto 0 Q)
    (Lift.plot_map₂ (λx y:ℝ=>x-y) hx (legal_auto (|b|/2) Q)))
   (Lift.plot_map₂ (λx y:ℝ=>min x y) (legal_auto 0 Q)
    (Lift.plot_map₂ (λx y:ℝ=>x+y) hx (legal_auto (|b|/2) Q)))
omit [Deep G] in
lemma Mj {p:G.R} (b):(E1 G b).Gentle p 1:=by
 unfold E1 peel;constructor
 · intro x y h;simpa only [one_mul] using! zeO b h
 · (exact Grow.rfl)
 · change Grow p.val (peel b 0) 1;rw [zeT];exact Grow.zero _
lemma Nj {b x:(fixed ℝ)} (n:0<=b) (h:b <= |x|) :
  x^2<=4*peel b x^2:=by
 have k : |x| <= 2 * |peel b x| := by
  unfold peel
  rw [abs_of_nonneg n]
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e] at h ⊢
    have a:=le_abs_self (max 0 (x-b/2)+min 0 (x+b/2))
    rw [min_eq_left (by linarith:0<=x+b/2)] at a ⊢
    linarith [le_max_right (0:fixed ℝ) (x-b/2)]
  · rw [abs_of_nonpos e] at h ⊢
    have a:=neg_le_abs (max 0 (x-b/2)+min 0 (x+b/2))
    rw [max_eq_left (by linarith:x-b/2<=0)] at a ⊢
    linarith [min_le_right (0:fixed ℝ) (x+b/2)]
 have t:=pow_le_pow_left₀ (abs_nonneg x) k 2
 rw [mul_pow,sq_abs,sq_abs] at t
 norm_num at t
 exact t
def y3 (X:E.Ray) (b:(fixed ℝ)):=(X.bend (E1 G b)).energy
omit [Deep G] in
lemma tI (X:E.Ray) (b):0<=y3 X b :=
 Ray.energy_nonneg _
omit [Deep G] in
lemma qkF {p:G.R} {F:Bay E p} {X Y} (e:F.Beam X Y) (b) :
  (AlmostEq p (y3 X b) (y3 Y b)):=by
 have h:=(e.bend (Mj b)).opp.energy
 have:(E1 G b).flip=E1 G b:=by
  unfold E1 Curve.flip
  congr 1
  funext x;dsimp [peel]
  simp only [max_def,min_def]
  split_ifs <;> linarith
 rwa [this] at h
abbrev warm:=Q 501000000
abbrev MH (G:Scale):=G.res (Q 500000000)
open Classical in
def SO (r:Reads) (u:Pairing):Reads:=(by refine (im (ad (ad (ad start (QN 506000000)) u) r) _).pick ?_;exact (λρ=>insert ρ.1.2 ρ.2))
namespace Deck
structure First (d:Deck E):Prop where
 add (r u) (h:u∉r) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (nGoal G) (d.Y (SO r u) plus) (d.Y r plus+d.X u plus))
 zero:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (nGoal G) (d.Y ∅ plus) 0)
 low (u):¬ (Much (price G) ((d.X u plus).energy) 1)
 high (u):(d.X u plus).Mild (price G)
 short (r):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (jGoal G) (pool.on (d.Y r plus)) 0)
 tail (u):(Much (dGoal G) (y3 (d.X u plus) clip) 1)
 warm_tail (u):(Much (MH G) (y3 (d.X u plus) warm) 1)
variable {d:Deck E}
lemma First.copy (h:d.First) {e:Deck E} (k:e.base=d.base):e.First:=by
 have x:e.X=d.X:=by unfold X Deck.x;rw [k]
 have y:e.Y=d.Y:=by unfold Y;rw [k]
 constructor
 · rw [x,y];exact h.add
 · rw [y];exact h.zero
 · rw [x];exact h.low
 · rw [x];exact h.high
 · rw [y];exact h.short
 · rw [x];exact h.tail
 · rw [x];exact h.warm_tail
lemma First.mild (h:d.First) (u s):(d.X u s).Mild (price G):=by
 have e:=(d.eI u plus).opp.energy
 rw [rev_plus] at e
 rcases signs s with rfl|rfl
 · exact h.high u
 · exact (e.shrink (Fk G)).grow (h.high u)
lemma First.qkG (h:d.First) (u s):(Much (dGoal G) (y3 (d.X u s) clip) 1):=by
 have e:=qkF (d.eI u plus) clip
 rw [rev_plus] at e
 rcases signs s with rfl|rfl
 · exact h.tail u
 · exact LA (e.shrink (fD G (by decide:503500000<=509000000))) (h.tail u)
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
def Binary (v:Weights):=∀ i,v i=0\/v i=1
lemma qiQ:Binary ones:=by intro;simp
def marks (b:Bit) (v:Weights) (n:(fixed ℕ)):Reads :=
 (by refine (im (ad (ad (ad (ad start (QN 506000000)) b) v) n) _).pick ?_;exact (λρ=>Finset.univ.filter (λp:Bool×Fin ρ.1.1.1.2=>(p.1)=ρ.1.1.2/\ρ.1.2 (p.2)=1/\(p.2).val<ρ.2)))
lemma qNx (b v):Legal (marks b v):=by
 refine legal_fun λQ _ hn => ?_
 let A:=((ρ:(_:(_:Unit)×ℕ)×Bool)×(Fin ρ.1.2->ℤ))
 let B:=(_:A)×(ℕ)
 exact Transfer.Prog.plot_read B (λρ=>Finset (Bool×Fin ρ.1.1.1.2))
  (λρ=>Finset.univ.filter (λp:Bool×Fin ρ.1.1.1.2=>(p.1)=ρ.1.1.2/\ρ.1.2 (p.2)=1/\(p.2).val<ρ.2))
  (Transfer.Prog.plot_push A (λ _=>ℕ)
   (legal_auto _ Q) hn)
lemma qUI (b v):marks b v 0 = ∅ := by (refine (ask (ad (ad (ad start (QN 506000000)) b) v) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,b⟩,v⟩);simp
lemma qUG (b v n) (u):u∈marks b v n ↔
 ifst u=b/\v (isnd u)=1/\hval (isnd u)<n:=by (refine (ask (ad (ad (ad (ad (ad start (QN 506000000)) b) v) n) u) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,b⟩,v⟩,n⟩,u⟩);simp
private def TO {n:ℕ} (b:Bool) (v:Fin n->ℤ) (k:ℕ) :=
 Finset.univ.filter (λp:Bool×Fin n=>p.1=b/\v p.2=1/\p.2.val<k)
private lemma qUF {n:ℕ} (b:Bool) (v:Fin n->ℤ) (i:Fin n) :
   TO b v (i.val+1) =
    if v i=1 then insert (b,i) (TO b v i.val) else TO b v i.val:=by
 ext ⟨u,j⟩
 by_cases h:j=i
 · subst j;split <;> simp_all [TO]
 · have k:j <= i↔j < i:=le_iff_lt_or_eq.trans (or_iff_left h)
   split <;> simp [TO,h,k]
open Classical in
lemma qUH (b v i):marks b v (hval i+1) =
  if v i=1 then SO (marks b v (hval i)) (ipair b i)
  else marks b v (hval i):=by
 split_ifs with h <;> (revert h;refine (ask (ad (ad (ad (ad start (QN 506000000)) b) v) i) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,b⟩,v⟩,i⟩ h)
 · exact (qUF b v i).trans (if_pos h)
 · exact (qUF b v i).trans (if_neg h)
namespace Deck
variable {d:Deck E}
def SH (d:Deck E) :=
 ∀ b v,Binary v →
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (nGoal G) (d.run b v plus N) (d.Y (marks b v N) plus))
lemma First.melt (h:d.First) (p:d.Plays):d.SH:=by
 intro b v binary
 have fold:=cool.fold (p.fold b (linear v) plus)
 refine Ray.near_end (f:=d.run b v plus) (g:=λj=>d.Y (marks b v j) plus)
   (by rw [hcard_hFin];exact Grow.selfBound _)
   (((d.legal_run.app (legal_auto b)).app (legal_auto v)).app (legal_auto plus))
   (legal_fun λQ _ hi=>(d.legal_Y.map ((qNx b v).map hi)).app (legal_auto plus Q)) ?_ ?_
 · rw [qUI]
   refine Ray.Near.trans ?_ h.zero.symm
   unfold run;exact fold.zero.mono (fD G (by decide:506000000<=509000000))
 · intro i
   refine ⟨_,(fold.step i).mono (fD G (by decide:506000000<=509000000)),?_⟩
   rw [qUH]
   rcases binary i with k|k
   · simp [atom,k,qdD];exact Ray.Near.refl _
   · simp only [atom,linear_apply,k,Os,ite_true]
     exact h.add _ _ (by simp [qUG])
omit [Deep G] in
lemma zaW {F:Bay E (peak G)} {X Y X' Y'}
  (x:F.Beam X X') (y:F.Beam Y Y') :
  (AlmostEq (peak G) (X'.d2 Y') (X.d2 Y)):=by
 rw [Ray.d2_formula,Ray.d2_formula]
 have a:AlmostEq (peak G) (X.pair Y+X'.pair Y) 0:=(x.splits y.fst).eq
 have b:AlmostEq (peak G) (X'.pair Y+X'.pair Y') 0:=y.splits x.snd
 have e:AlmostEq (peak G) (X'.pair Y') (X.pair Y) :=
  (b.sub a).balance (by ring)
 exact (x.opp.energy.symm.add y.opp.energy.symm).sub (e.mul_left (Grow.twoBound _))
lemma SH.eq (m:d.SH) (b v s) (k:Binary v) :
   (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (nGoal G) (d.run b v s N) (d.Y (marks b v N) s)):=by
 rcases signs s with rfl|rfl
 · exact m b v k
 · have e:=zaW (d.zsD b v plus N)
    (d.uF (marks b v N) plus)
   rw [rev_plus] at e
   exact LA (e.symm.shrink (fD G (by decide:506000000<=509000000))) (m b v k)
lemma First.mean (h:d.First) (p:d.Plays) (b s) :
   (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (jGoal G) (d.M b s) 0):=by
 have plusM:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (jGoal G) (d.M b plus) 0):=by
   refine Ray.Near.trans ?_ (h.short (marks b ones N))
   rw [M,qYb];change (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near _ (pool.on (d.run b ones plus N)) _)
   rw [Ray.Near,Gain.d2]
   rw [mul_comm]
   have m:=(h.melt p b ones qiQ).mono (N4 G (by decide:505000000<=506000000))
   have k:Grow (jGoal G) (pool.qEa G) 1:=by
    rw [DP];exact (Grow.notSmall bankOne).invBound
   exact Much.mul_bounded m (k.powOne _)
 have e:=(d.qbM b plus).opp.energy
 rw [rev_plus] at e
 rcases signs s with rfl|rfl
 · exact plusM
 · rw [Ray.near_zero] at plusM ⊢
   exact LA (e.shrink (fD G (by decide:505000000<=509000000))) plusM
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
end Player
end XTR
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
def mC (Z:E.Ray):=∀ w,(Z w).Within 0 1
omit [Deep G] in
lemma mC.value {Z:E.Ray} (h:mC Z) :
   Z.energy<=Z.tr/\Z.tr<=1:=by
 constructor
 · (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.pair (Z.val w) (Z.val w)<=Obj.Flag.tr (Z.val w) from (by exact Stat.le (@Ray.stat_energy G κ C E Z) (@Ray.stat_tr G κ C E Z) (id q0)));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->0<=x/\x<=1->x*x<=x from (by have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (Z.val w) (Z.val w) (Obj.stageOf (Z.val w) (Z.val w));have q2:=Obj.Stage.le (Obj.Stage.Eval.pair q1 q1) (Obj.Stage.Eval.tr q1);have q3:=Obj.Stage.usingHyp _ q2 (@Obj.Stage.Two.hyp G κ C _ _ _ _ _ _ (@Obj.Stage.Eval.within_iff G κ C _ _ _ _ _ _ q1 _ _)) (h w);exact Obj.Stage.finish _ q3 q0))
   rintro x y _ _ ⟨l,u⟩;exact mul_le_of_le_one_right l u
 · (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.tr (Z.val w)<=Obj.dim (E.V w) from (by exact Stat.le (@Ray.stat_tr G κ C E Z) (@stat_one G κ C E) (id q0)));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->0<=x/\x<=1->x<=1 from (by let q1:=Z.val w;have q2 := @Obj.Stage.Eval.x G κ C (E.V w) q1 q1 (Obj.stageOf q1 q1);have q3 := @Obj.Stage.dim G κ C (E.V w) q1 q1 (Obj.stageOf q1 q1);have q4:=Obj.Stage.usingHyp _ (Obj.Stage.le (Obj.Stage.Eval.tr q2) q3) (@Obj.Stage.Two.hyp G κ C _ q1 q1 _ _ _ (@Obj.Stage.Eval.within_iff G κ C _ q1 q1 _ q1 _ q2 _ _)) (h w);exact Obj.Stage.finish _ q4 q0))
   rintro x y _ _ ⟨l,u⟩;exact u
lemma NH:G.Mod (warm^2) :=
 (qDeep G (by decide:501000000<=510000000)).pow _
lemma e6 (G:Scale) [Deep G]:Grow (peak G) (jGoal G) 1 :=
 fD G (by decide:505000000<=509000000)
lemma MJ (G:Scale) [Deep G]:Grow (jGoal G).val (Q 505000000) 1 :=
 ((Scale.res_approx (qDeep G (by decide:505000000<=510000000))).shrink (jGoal G).mod).bounded (.selfBound _)
lemma xO {x:fixed ℝ} (G:Scale) [Deep G] (h:Grow (Q 505000000) x 1) :
 Grow (jGoal G) (G.res x) 1:=liftGrow (h.expand (MJ G))
lemma If (G:Scale) [Deep G]:Grow (jGoal G).val clip 1 :=
 (Grow.of_nonneg_le (Q_pos _).le
  (Q_strictMono.monotone (by decide:504000000<=505000000))).trans (MJ G)
lemma yO (G:Scale) [Deep G]:Grow (jGoal G) (Deck.A8 G) 1 :=
 liftGrow ((Grow.twoBound _).mulOne (If G))
namespace Deck
variable (d:Deck E)
def tap (u:Pairing) (s:Bit) (Z:E.Ray) :=
 (d.Wind u s).pair Z - A8 G*(d.X u s).pair Z
lemma qQy:Legal d.tap:=by unfold tap;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (Ray.legal_pair J_2) (Plot.app (Plot.app (KU d J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)) (Plot.app (Plot.app (Scale.legal_mul J_2) (legal_auto (A8 G) J_2)) (Plot.app (Plot.app (Ray.legal_pair J_2) (Plot.app (Plot.app (legal_X d J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›))
lemma zF6 (u s) {Z} (z:d.bay.Cal Z) :
  (AlmostEq (peak G) (d.tap u s Z+d.tap u (rev s) Z) 0):=by
 unfold tap
 have h:=(d.eI u s).splits z
 have k:=(d.jM u s).splits z
 simp only [Ray.Splits] at h k
 rw [Ray.pair_comm Z,Ray.pair_comm Z] at h k
 have m:Grow (peak G) (A8 G) 1:=(yO G).expand (e6 G)
 exact (k.sub (h.mul_left m)).balance (by ring)
lemma zF9 (u) :
   (d.X u plus).energy ≤
    d.tap u plus (E.const 1 G.mod_one)+4*y3 (d.X u plus) clip:=by
 unfold tap y3;rw [d.wind];unfold A8
 refine Stat.le (@Ray.stat_energy G κ C E (d.X u plus))
   (Stat.add (Stat.sub (Ray.stat_pair ((d.X u plus).bend (Z2 G plus)) (E.const 1 G.mod_one))
    (Stat.mul (Ray.stat_pair (d.X u plus) (E.const 1 G.mod_one)) (A8 G)))
    (Stat.mul (Ray.stat_energy ((d.X u plus).bend (E1 G clip))) 4)) ?_
 intro w
 have xx := @Obj.Stage.Eval.x G κ C (E.V w) (d.X u plus w) (d.X u plus w) (Obj.stageOf (d.X u plus w) (d.X u plus w))
 have yy := @Obj.Stage.Eval.const G κ C (E.V w) (d.X u plus w) (d.X u plus w) (Obj.stageOf (d.X u plus w) (d.X u plus w)) 1 G.mod_one
 have wx:=Obj.Stage.Eval.rescore xx _ (Z2 G plus).mono (Z2 G plus).mod (Z2 G plus).legal
 have px:=Obj.Stage.Eval.rescore xx _ (E1 G clip).mono (E1 G clip).mod (E1 G clip).legal
 have q:=Obj.Stage.scalar_rep _ (Scale.Mod.mul (Grow.twoBound _) (JF (G:=G)))
 have lhs:=Obj.Stage.Val.sub (Obj.Stage.Eval.pair wx yy) (Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair xx yy) q)
 have ex:=Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair px px) (@Obj.Stage.scalar_default G 4)
 refine Obj.Stage.finish _ (Obj.Stage.le (Obj.Stage.Eval.pair xx xx) (Obj.Stage.Val.add lhs ex)) ?_
 intro x;intros;rw [tY,sign_plus];dsimp [E1]
 by_cases h:clip <= |x|
 · linarith [Nj (by (linarith only [(Q_large 504000000).1])) h,show 0 <= square x from sq_nonneg _]
 · unfold square;rw [min_eq_left (by (linarith only [h])),sq_abs]
   linarith [sq_nonneg (peel clip x)]
lemma zF8 (u) {Z:E.Ray} (z:mC Z) :
   d.tap u plus Z ≤
    G.res' (warm^2) NH*Z.tr+4*y3 (d.X u plus) warm:=by
 unfold tap y3;rw [d.wind];unfold A8
 refine Stat.le (Stat.sub (Ray.stat_pair ((d.X u plus).bend (Z2 G plus)) Z)
   (Stat.mul (Ray.stat_pair (d.X u plus) Z) (A8 G)))
   (Stat.add (Stat.mul (Ray.stat_tr Z) (G.res' (warm^2) NH))
    (Stat.mul (Ray.stat_energy ((d.X u plus).bend (E1 G warm))) 4)) ?_
 intro w
 have xx := @Obj.Stage.Eval.x G κ C (E.V w) (d.X u plus w) (Z w) (Obj.stageOf (d.X u plus w) (Z w))
 have yy := @Obj.Stage.Eval.y G κ C (E.V w) (d.X u plus w) (Z w) (Obj.stageOf (d.X u plus w) (Z w))
 have wx:=Obj.Stage.Eval.rescore xx _ (Z2 G plus).mono (Z2 G plus).mod (Z2 G plus).legal
 have px:=Obj.Stage.Eval.rescore xx _ (E1 G warm).mono (E1 G warm).mod (E1 G warm).legal
 have q:=Obj.Stage.scalar_rep _ (Scale.Mod.mul (Grow.twoBound _) (JF (G:=G)))
 have lhs:=Obj.Stage.Val.sub (Obj.Stage.Eval.pair wx yy) (Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair xx yy) q)
 have ex:=Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair px px) (@Obj.Stage.scalar_default G 4)
 have t:=Obj.Stage.Val.mul_l (Obj.Stage.Eval.tr yy) (Obj.Stage.scalar_rep _ (NH (G:=G)))
 have e:=Obj.Stage.le lhs (Obj.Stage.Val.add t ex)
 have k:=Obj.Stage.usingHyp _ e (@Obj.Stage.Two.hyp G κ C _ _ _ _ _ _
   (@Obj.Stage.Eval.within_iff G κ C _ _ _ _ _ _ yy _ _)) (z w)
 refine Obj.Stage.finish _ k ?_
 rintro x y _ _ ⟨lo,hi⟩;rw [tY,sign_plus];dsimp [E1]
 by_cases h:warm <= |x|
 · have:square x<=x^2:=by
    simpa only [square,sq_abs] using pow_le_pow_left₀
     (le_min (abs_nonneg x) (Q_pos 504000000).le) (min_le_left |x| clip) 2
   have sk:0 <= square x:=sq_nonneg _
   nlinarith [Nj (Q_pos 501000000).le h,mul_le_of_le_one_right sk hi,mul_nonneg (sq_nonneg warm) lo]
 · have:square x<=warm^2:=pow_le_pow_left₀
    (le_min (abs_nonneg x) (Q_pos 504000000).le) ((min_le_left _ _).trans (le_of_not_ge h)) 2
   nlinarith [sq_nonneg (peel warm x),mul_le_mul_of_nonneg_right this lo]
variable {d}
lemma Plays.zF5 (p:d.Plays) (b)
  (mean:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (jGoal G) (d.M b plus) 0))
  {Z:E.Ray} (cal:d.bay.Cal Z) (z:mC Z) :
  (AlmostEq (jGoal G) (ravg (λi=>d.tap (ipair b i) plus Z)) ((d.I1 b plus).pair Z)):=by
 unfold tap
 have w:Legal (λi=>(d.Wind (ipair b i) plus).pair Z) :=
  pairLeg (legal_fun λQ _ hi=>(d.KU.map ((legal_ipair.map (legal_auto b Q)).app hi)).app (legal_auto plus Q)) _
 have x:Legal (λi=>(d.X (ipair b i) plus).pair Z) :=
  pairLeg (legal_fun λQ _ hi=>(d.legal_X.map ((legal_ipair.map (legal_auto b Q)).app hi)).app (legal_auto plus Q)) _
 rw [ravg_sub w (legal_fun λQ _ hi=>(Scale.legal_mul.map (legal_auto (A8 G) Q)).app (x.map hi)),ravg_mul _ x]
 have m:Z.Mild (jGoal G):=Grow.of_nonneg_le Z.energy_nonneg (z.value.1.trans z.value.2)
 have v:=mean.pair_l m
 rw [Ray.zero_pair] at v
 have eq:=((p.Fs b plus cal).symm.shrink (e6 G)).trans v
 exact (((p.YH b plus cal).symm.shrink (e6 G)).sub (eq.mul_left (yO G))).balance (by ring)
lemma qk2 (d:Deck E):d.bay.Cal (E.const 1 G.mod_one):=by
 let f:Curve G:=⟨λ _=>1,λ _ _ _=>le_rfl,by intros;(exact Grow.rfl),legalK _⟩
 have:E.const 1 G.mod_one=(0:E.Ray).bend f:=by
  apply Ray.injective;funext w
  have k := @Obj.Stage.Eval.const G κ C (E.V w) ((E.const 1 G.mod_one) w) ((E.const 1 G.mod_one) w)
   (Obj.stageOf ((E.const 1 G.mod_one) w) ((E.const 1 G.mod_one) w)) 1 G.mod_one
  have e:=Obj.Stage.Eval.eq_iff k (@Obj.Stage.Eval.rescore G κ C _ _ _ _ _ _
   (@Obj.Stage.Eval.zero G κ C _ _ _ _) _ f.mono f.mod f.legal)
  refine Obj.Stage.finish _ (Obj.Stage.Two.goal e) ?_
  intros;rfl
 rw [this]
 apply Bay.Cal.bendZ _ .zero .zero
 unfold f;intro;dsimp;intros;(exact Grow.rfl)
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Tally Gain
lemma dD (G:Scale) [Deep G] {i:ℕ} (h:i<=510000000) :
  Grow (Q i) (G.res (Q i)).val 1 :=
 ((Scale.res_approx (qDeep G h)).shrink (qDeep G h)).grow (.selfBound _)
lemma l9 (G:Scale) [Deep G] {i j:ℕ} (h:i<j) (m:j<=510000000:=by decide) :
    Much (G.res (Q i)) 1 (G.res (Q j)):=by
  intro e
  have t:=(RTrop.grow (G.res (Q i)) (G.res (Q j)) 1).mp e
  rw [Scale.R.val_one] at t
  have k:=t.expand (dD G (h.le.trans m))
  have c:=(Scale.res_approx (qDeep G m)).shrink (qDeep G (h.le.trans m))
  exact Q_gap h (c.bounded k)
lemma VV (G:Scale) [Deep G]:Much (jGoal G) (pool.qEa G) 1:=by
 rw [Deck.DP]
 exact (l9 G (by decide:505000000<506000000)).invTiny
lemma priceJ (G:Scale) [Deep G]:Grow (jGoal G) (price G) 1:=by
 have t:Grow (Q 505000000) (Q 100) 1 :=
  (Grow.of_nonneg_le (Q_pos 100).le (Q_strictMono.monotone (by decide:100<=505000000))).trans (Grow.selfBound _)
 have m:Grow (Q 505000000) locPrice.v 1:=(QS_cmp 100).1.expand t
 exact xO G m
lemma zzm {f g:Bank->G.R} (lf:Legal f) (lg:Legal g) (i)
  (m:(Grow (jGoal G) (f i) 1)) (n:(Grow (jGoal G) (g i) 1))
  (h:∀ j,j≠i->(AlmostEq (jGoal G) (f j) (g j))) :
  (AlmostEq (jGoal G) (ravg f) (ravg g)):=by
 classical
 have lk:Legal (λj=>if i=j then f i - g i else 0) :=
  legal_fun λQ _ hj=>plot_ite (((legal_internal_eq Q).app (legal_auto Bank Q)).app (legal_auto i Q) |>.app hj)
   (legal_auto (f i - g i) Q) (legal_auto 0 Q)
 have k:(AlmostEq (jGoal G) (ravg f - ravg g) (ravg (λj=>if i=j then f i - g i else 0))):=by
  refine Sums.pointwise _ _ false (Sums.sub _ (Sums.self _ _ lf) (Sums.self _ _ lg)) (Sums.self _ _ lk) (Grow.refl (1:G.R)) ?_
  intro j;split_ifs with b
  · subst j;(exact AlmostEq.refl _)
  · (apply AlmostEq.balance (h j (Ne.symm b));linarith only [])
 conv_rhs at k=>rw [Deck.OZ _ lk,Scale.sum_spike]
 have t:=(VV G).mul_bounded (m.subOne n)
 exact (k.trans (AlmostEq.ofTiny t)).balance (by ring)
def switch {I:NSA.Obj.{0}} (u v:I):HPerm I:=by
 classical
 exact (by refine (im (ad (ad (ad start I) u) v) _).pick ?_;exact (λρ=>Equiv.swap ρ.1.2 ρ.2))
variable {I:NSA.Obj.{0}}
@[simp] theorem zFI (u v:I):switch u v u=v:=by
 (refine (ask (ad (ad (ad start I) u) v) _).use ?_;rintro ⟨⟨⟨_,I⟩,u⟩,v⟩)
 classical
 exact Equiv.swap_apply_left ..
lemma zFJ {w u v:I} (a:w≠u) (b:w≠v):switch u v w=w:=by
 (revert a b;refine (ask (ad (ad (ad (ad start I) w) u) v) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,w⟩,u⟩,v⟩ a b)
 classical
 exact Equiv.swap_apply_of_ne_of_ne a b
namespace Deck
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable {d:Deck (room Ω pos)}
lemma Even.wind (e:d.Even) (u v w:Pairing) (s)
  (a:w≠u) (b:w≠v) :
  (AlmostEq (peak G) ((d.Wind u s).pair (d.Wind w s)) ((d.Wind v s).pair (d.Wind w s))):=by
 obtain ⟨g,move⟩:=e (switch v u)
 have mu:=(move v).Wind s
 rw [zFI] at mu
 have mw:=(move w).Wind s
 rw [zFJ b a] at mw
 rw [←Ray.pull_pair g]
 exact mu.pair mw (DE (d.jM ..).fst.mild _) (DE (d.jM ..).fst.mild _)
lemma First.zOg (h:d.First) (u v s) :
  (Grow (jGoal G) ((d.Wind u s).pair (d.Wind v s)) 1):=by
 have W (w):(d.Wind w s).Mild (jGoal G):=by
  have a:Grow (jGoal G) (G.res (2*clip^4)) 1 :=
   liftGrow ((Grow.twoBound _).mulOne ((If G).powOne _))
  have b:=((Grow.twoBound (jGoal G)).mulOne ((yO G).powOne 2)).mulOne
   (Grow.expand (h.mild w s) (priceJ G))
  exact (a.add b).boundedBy (Ray.energy_nonneg _) (d.zOa w s)
 exact (W u).pair (W v)
lemma AY (d:Deck E) (b s) (Z:E.Ray) :
  Legal (λi=>(d.Wind (ipair b i) s).pair Z) :=
 pairLeg (legal_fun λQ _ hi =>
  (d.KU.map ((legal_ipair.map (legal_auto b Q)).app hi)).app (legal_auto s Q)) Z
lemma First.Sq (h:d.First) (p:d.Plays) (e:d.Even) (b c s) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (jGoal G) (d.I1 b s) (d.I1 c s)):=by
 have test (w) :
   (AlmostEq (jGoal G) ((d.I1 b s).pair (d.Wind w s)) ((d.I1 c s).pair (d.Wind w s))):=by
  have z:=(d.jM w s).fst
  have avg:(AlmostEq (jGoal G) (ravg (λi=>(d.Wind (ipair b i) s).pair (d.Wind w s))) (ravg (λi=>(d.Wind (ipair c i) s).pair (d.Wind w s)))):=by
   refine zzm (d.AY b s _) (d.AY c s _) (isnd w) (h.zOg ..) (h.zOg ..) ?_
   intro i ne
   have x (u:Bit):w≠ipair u i:=by
    intro eq;apply ne;rw [eq];simp
   exact (e.wind _ _ _ s (x b) (x c)).shrink (e6 G)
  exact (((p.YH b s z).shrink (e6 G)).trans avg).trans ((p.YH c s z).symm.shrink (e6 G))
 have dual (a:Bit) :
   (AlmostEq (jGoal G) ((d.I1 a s).pair (d.I1 b s)) ((d.I1 a s).pair (d.I1 c s))):=by
  have avg:(AlmostEq (jGoal G) (ravg (λi=>(d.Wind (ipair a i) s).pair (d.I1 b s))) (ravg (λi=>(d.Wind (ipair a i) s).pair (d.I1 c s)))):=by
   refine Sums.pointwise _ _ false (Sums.self _ _ (d.AY a s _)) (Sums.self _ _ (d.AY a s _)) (Grow.refl (1:G.R)) ?_;intro i
   rw [Ray.pair_comm,Ray.pair_comm _ (d.I1 c s)]
   exact test _
  exact (((p.YH a s (d.Ns b s).fst).shrink (e6 G)).trans avg).trans
   ((p.YH a s (d.Ns c s).fst).symm.shrink (e6 G))
 rw [Ray.Near,Ray.d2_formula]
 unfold Ray.energy
 have k:=dual c
 rw [(d.I1 c s).pair_comm (d.I1 b s)] at k
 have h₀:AlmostEq (jGoal G) ((d.I1 b s).pair (d.I1 b s)+(d.I1 c s).pair (d.I1 c s) - 2*(d.I1 b s).pair (d.I1 c s)) 0 :=
  ((dual b).add k.symm).balance (by ring)
 unfold AlmostEq at h₀;rwa [sub_zero] at h₀
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain Tally
lemma vector (g:Gain) (s) {x} (h : |x| <= (cap:(fixed ℤ))) :
   (o3 g x).val*sign (turn s x)=sign s*(g.val*x):=by
 rw [Fp _ h]
 simp [turn,side,val_entr h]
 split
 · rw [sign_rev,abs_of_neg (by
    have k:x<0:=by assumption
    simpa using (hintCast_lt (α:=ℝ)).mpr k)];ring
 · rw [abs_of_nonneg (by
    have k:0<=x:=le_of_not_gt (by assumption)
    simpa using (hintCast_le (α:=ℝ)).mpr k)];ring
namespace Deck
variable {d:Deck E}
variable {g h:Gain} {u v w:Weights} {s t:Bit} {Z:E.Ray}
lemma EM (g:Gain) (s i) (ok:Valid v) (z:d.bay.Cal Z) :
   (AlmostEq (peak G) ((d.cell g v s i).pair Z) (G.res (sign s*(g.val*v i))*(d.X (ipair live i) plus).pair Z)):=by
 unfold cell;rw [Gain.pair,←vector _ _ (ok i)]
 have e:=(d.eI (ipair live i) plus).splits z
 rw [rev_plus,Ray.Splits,Ray.pair_comm Z,Ray.pair_comm Z] at e
 rcases signs (turn s (v i)) with k|k
 · rw [k,sign_plus,mul_one];(exact AlmostEq.refl _)
 · rw [k,sign_minus,mul_neg_one,Scale.res_neg]
   exact (e.mul_left (peakRes G (o3 g (v i)).small)).balance (by unfold Gain.qEa Scale.res';ring)
lemma Plays.qR1 (p:d.Plays) (ov:Valid v) (ow:Valid w)
  (e:∀ i,sign s*(g.val*v i)=sign t*(h.val*w i)) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (d.line g v s N) (d.line h w t N)):=by
 refine Bay.Cal.ext (d.zG ..).fst (d.zG ..).fst ?_
 intro Z z
 have card:=zAc (G:=G)
 have k:(AlmostEq (peak G) (Scale.sum (λi=>(d.cell g v s i).pair Z)) (Scale.sum (λi=>(d.cell h w t i).pair Z))):=by
  refine labEqSum card (pairLeg (p.sheet g v s).legal Z) (pairLeg (p.sheet h w t).legal Z) ?_;intro i
  have m:=EM g s i ov z
  rw [e i] at m
  (apply AlmostEq.absorb m (AlmostEq.symm (EM h t i ow z));linarith only [])
 exact (((p.sheet g v s).eq z).trans k).trans ((p.sheet h w t).eq z).symm
lemma Plays.qR5 (p:d.Plays) (g s) (e:∀ i,v i=0) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (d.line g v s N) 0):=by
 refine Bay.Cal.ext (d.zG ..).fst .zero ?_
 intro Z z
 have k:Scale.sum (λi=>(d.cell g v s i).pair Z)=0:=by
  have eq:(λi=>(d.cell g v s i).pair Z)=(λ _:Bank=>(0:G.R)):=by
   funext i
   rw [d.cell_zero _ _ _ (e i),Ray.zero_pair]
  rw [eq,Scale.sum_const,mul_zero]
 (apply AlmostEq.balance ((sheet p g v s).eq z);linarith only [Ray.zero_pair Z,k])
lemma Plays.qRZ (p:d.Plays) (g:Gain)
  (ou:Valid u) (ov:Valid v) (ow:Valid w) (e:∀ i,u i=v i+w i) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (d.line g u plus N) (d.line g v plus N+d.line g w plus N)):=by
 have vc:=(d.zG g v plus N).fst
 have wc:=(d.zG g w plus N).span
 refine Bay.Cal.ext (d.zG ..).fst (vc.add wc.cal) ?_
 intro Z z
 have card:=zAc (G:=G)
 have k:(AlmostEq (peak G) (Scale.sum (λi=>(d.cell g u plus i).pair Z)) (Scale.sum (λi=>(d.cell g v plus i).pair Z) +
   Scale.sum (λi=>(d.cell g w plus i).pair Z))):=by
  have lv:=pairLeg (p.sheet g v plus).legal Z
  have lw:=pairLeg (p.sheet g w plus).legal Z
  rw [← Scale.sum_add lv lw]
  refine labEqSum card (pairLeg (p.sheet g u plus).legal Z)
   (legal_fun λ _ _ hi=>(Scale.legal_add.map (lv.map hi)).app (lw.map hi)) ?_;intro i
  have a:=EM g plus i ou z
  have c:G.res (sign plus*(g.val*u i)) =
    G.res (sign plus*(g.val*v i))+G.res (sign plus*(g.val*w i)):=by
   rw [e i,hintCast_add,mul_add,mul_add,sign_plus]
   rw [one_mul,one_mul]
   have cm:G.Mod ((cap:fixed ℤ):fixed ℝ):=zradMod
    ((QS_strictMono.monotone (by decide:503600000<=510000000)).trans Deep.high)
   exact Scale.res_add ((g.mod G).mul (absToMod (ov i) cm)) ((g.mod G).mul (absToMod (ow i) cm))
  rw [c,add_mul] at a
  exact a.trans ((EM g plus i ov z).add (EM g plus i ow z)).symm
 exact ((((p.sheet g u plus).eq z).trans k).trans
  (((p.sheet g v plus).eq z).add ((p.sheet g w plus).eq z)).symm).trans
   (wc.add_pair vc z).symm
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain Tally
lemma qvx {n:fixed ℕ} (G:Scale) [Deep G] (le:n<=N):G.Mod (n:fixed ℝ) :=
 Grow.boundedBy (qDeep G (by decide:506000000<=510000000)) (trop_hnatCast _) (hnatCast_le.mpr le)
lemma M6 (G:Scale) [Deep G] {i:ℕ} (m:i<=510000000):1<=G.res (Q i):=by
 rw [← G.res_one];exact (Scale.res_le_iff G.mod_one (qDeep G m)).mpr (.of_le (qOne _))
lemma je {n:(fixed ℕ)} (pos:0<n) (le:n<=N)
  (f:(fixed ℕ)->G.R) (l:Legal f:=by exact byPlot _) :
  ∃ i:Bank,hval i<n ∧
   f n - f 0<=G.res n*(f (hval i+1) - f (hval i)):=by
 have:G.Small (HFin n):=Scale.small_hFin (qvx G le)
 have:Testable (HFin n):=Scale.Small.testable G _
 have:=G.small_hFinite (HFin n)
 have:Nonempty (HFin n):=by (revert pos;refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩ pos);exact Fin.pos_iff_nonempty.mp pos
 obtain ⟨i,k⟩:=Legal.exists_max (f:=λi:HFin n=>f (hval i+1) - f (hval i)) (labStep (n:=n) l)
 obtain ⟨b,e⟩:∃ b:Bank,hval b=hval i:=by
  (revert le;refine (ask (ad (ad (ad start n) (QN 506000000)) i) _).use ?_;rintro ⟨⟨⟨_,n⟩,cap1⟩,i⟩ le)
  exact ⟨⟨i.val,i.isLt.trans_le le⟩,rfl⟩
 refine ⟨b,by rw [e];(refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);exact i.isLt,?_⟩
 rw [e, <- Legal.sum_step l]
 refine le_trans (b:=Scale.sum (λ _:HFin n=>f (hval i+1) - f (hval i))) ?_ ?_
 · exact Scale.sum_mono (labStep (n:=n) l) (legalK _) k
 · rw [Scale.sum_const,hcard_hFin]
private lemma zBM {p x y a b c:G.R} (h:Grow p a b)
  (l:x<=y) (k:y - x<=a*c) (m:Much p (b*c) 1):AlmostEq p y x :=
 (Grow.of_nonneg_le (sub_nonneg.mpr l) k).trans_much ((h.mul (.refl _)).trans_much m)
lemma zIF {n:(fixed ℕ)} (le:n<=N) (m:(Grow accuracy.v ((n:(fixed ℝ))) J))
   (f:(fixed ℕ)->G.R) (l:Legal f)
   (step:∀ i:Bank,hval i<n →
    (Much (aim G) (G.res J*(f (hval i+1) - f (hval i))) 1)) :
   (AlmostEq (aim G) (f n) (f 0)):=by
 rcases (show 0<=n by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);omega).eq_or_lt with e|pos
 · rw [←e];(exact AlmostEq.refl _)
 obtain ⟨i,a,u⟩:=je pos le f
 obtain ⟨k,b,v⟩:=je pos le (-f) (legal_fun λ _ _ hi=>Scale.legal_neg.map (l.map hi))
 simp only [Pi.neg_apply,neg_sub_neg] at v
 have h₀:Grow accuracy.v ((n:fixed ℝ)/(J:fixed ℝ)) 1:=by
   have r:=m.mul (Grow.refl ((J:fixed ℝ)⁻¹))
   rw [mul_inv_cancel₀ (show (J:fixed ℝ)≠0 from (Q_pos 505000000).ne')] at r
   rwa [div_eq_mul_inv]
 have h₁:=aimRes G h₀
 rw [Scale.res_div (qvx G le) (show G.Mod (J:fixed ℝ) from qDeep G (by decide:505000000<=510000000))
   (λe=>e (Grow.notSmall (qOne _)))] at h₁
 have nm:Grow (aim G) (G.res n) (G.res J):=by
   have p:(G.res J)≠0:=(zero_lt_one.trans_le (M6 G (by decide:505000000<=510000000))).ne'
   simpa only [div_mul_cancel₀ _ p,one_mul] using h₁.mul (Grow.refl (G.res J))
 rcases le_total (f 0) (f n) with w|w
 · exact zBM nm w u (step i a)
 · have t:=(step k b).negLeft
   rw [← mul_neg,neg_sub] at t
   exact (zBM nm w v t).symm
private def zf4 (k n:fixed ℕ):HFinset (HFin k) :=
 (by refine (im (ad (ad start k) n) _).pick ?_
     exact λρ=>Finset.univ.filter (λi:Fin ρ.1.2=>i.val<ρ.2))
private lemma zf6 {k n:fixed ℕ} (i:HFin k):i∈zf4 k n↔hval i<n:=by
 refine (ask (ad (ad (ad start k) n) i) _).use ?_
 rintro ⟨⟨⟨_,k⟩,n⟩,i⟩;simp
private lemma zf5 {k n:fixed ℕ} (h:n<=k):HFinset.card (zf4 k n)=n:=by
 revert h;refine (ask (ad (ad start k) n) _).use ?_
 rintro ⟨⟨_,k⟩,n⟩ h;simp [Fin.card_filter_val_lt,min_eq_right h]
private lemma Rj (n:fixed ℕ):Legal (λi:Bank=>hval i<n) :=
 legal_fun λQ _ hi=>legal_truth.map (Lift.plot_map₂ (λa b:ℕ=>a<b) (legal_hval.map hi)
  (legal_auto n Q))
lemma qUN {n:(fixed ℕ)} (le:n<=N) :
  ravg (λi:Bank=>if hval i<n then (1:G.R) else 0) =
   pool.qEa G*G.res n:=by
 have l:Legal (λi:Bank=>if hval i<n then (1:G.R) else 0) :=
  legal_fun λQ _ hi=>plot_ite ((Rj n).map hi) (legal_auto 1 Q) (legal_auto 0 Q)
 rw [Deck.OZ _ l,Scale.sum_mask (Rj n) zf6 (legalK (1:G.R)),
  Scale.sumOn_const,zf5 le,mul_one]
lemma ziF {f:Bank->G.R} (lf:Legal f)
   (m:∀ i,(Grow (jGoal G) (f i) 1))
   (i:Bank) (p:(Grow (Q 505000000) ((hval i:(fixed ℝ))) 1))
   (eq:∀ k,hval i<=hval k->(AlmostEq (jGoal G) (f i) (f k))) :
   (AlmostEq (jGoal G) (f i) (ravg f)):=by
 obtain ⟨u,max⟩:=Legal.exists_max (f:=λj => |f j - f i|) (legal_fun λQ _ hj =>
   Scale.legal_abs.map ((Scale.legal_sub.map (lf.map hj)).app (legal_auto (f i) Q)))
 let w (j:Bank):G.R:=if hval j<hval i then 1 else 0
 have lw:Legal w:=(legal_fun λQ _ hi =>
     plot_ite ((Rj (hval i)).map hi) (legal_auto (1:G.R) Q) (legal_auto (0:G.R) Q))
 have a:(AlmostLE (jGoal G) (ravg f - f i) (|f u - f i| * ravg w)):=by
   unfold w;refine Sums.pointwise _ _ false (Sums.sub _ (Sums.self _ _ lf) (Display.probability _ _ _ rfl)) (Sums.mul_left _ _ (Sums.self _ _ lw)) (Grow.refl (1:G.R)) ?_
   intro k
   rcases lt_or_ge (hval k) (hval i) with h|h
   · rw [ite_eq_left h,mul_one];exact .of_le ((le_abs_self _).trans (max k))
   · rw [ite_eq_right h.not_gt];(apply AlmostLE.balance (AlmostEq.le (AlmostEq.symm (eq k h)));linarith only [])
 have b:(AlmostLE (jGoal G) (f i - ravg f) (|f u - f i| * ravg w)):=by
   unfold w;refine Sums.pointwise _ _ false (Sums.sub _ (Display.probability _ _ _ rfl) (Sums.self _ _ lf)) (Sums.mul_left _ _ (Sums.self _ _ lw)) (Grow.refl (1:G.R)) ?_
   intro k
   rcases lt_or_ge (hval k) (hval i) with h|h
   · rw [ite_eq_left h,mul_one]
     exact .of_le ((le_abs_self _).trans ((abs_sub_comm _ _).le.trans (max k)))
   · rw [ite_eq_right h.not_gt];(apply AlmostLE.balance (AlmostEq.le (eq k h));linarith only [])
 have c:(Much (jGoal G) (ravg w) 1):=by
   unfold w;rw [qUN (by (refine (ask (ad (ad start (QN 506000000)) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);exact i.isLt.le)]
   exact (VV G).mul_bounded (xO G p)
 have z:=AlmostEq.ofTiny (c.tiny_by (((m u).subOne (m i)).absLeft))
 exact ((b.trans z.le).balance (by ring_nf;exact le_rfl)).antisymm
   ((a.trans z.le).balance (by ring_nf;exact le_rfl))
end OAI.NumberTheory.RankCircuits.XTR.Player
end
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Dither
def tilt (G:Scale) [Deep G]:Tilt G :=
 ⟨QN 509800000,qDeep G (by decide:509800000<=510000000),
   by simpa only [zero_add] using hnat_lt.mp (QN_pos 509800000)⟩
lemma zH4 :
 (tilt G).B=G.res (Q 509800000):=rfl
lemma col:pound.Mod (hcard (tilt G).Col):=by
 rw [hcard_hFin];dsimp [tilt,Tilt.m]
 rw [hnatCast_mul,hnatCast_ofNat,hnatCast_add,hnatCast_mul]
 have m:=poundQ (by decide:509800000<=509999999)
 exact Scale.Mod.mul (Grow.twoBound _) (m.add (m.mul m))
scoped instance:ledgerD.Small (tilt G).Col :=
 Scale.small_hFin (by
  dsimp [tilt,Tilt.m]
  rw [hnatCast_mul,hnatCast_ofNat,hnatCast_add,hnatCast_mul]
  have m:=progQ (by decide:509800000<=510000000)
  exact Scale.Mod.mul (Grow.twoBound _) (m.add (m.mul m)))
class Cloudy (I:NSA.Obj.{0}):Prop where
 fits:Fits I
scoped instance {I:NSA.Obj.{0}} [Cloudy I]:Cloudy ((tilt G).Hand I) :=
 ⟨Cloudy.fits.arr col⟩
scoped instance {I:NSA.Obj.{0}} [Cloudy I] [HFinite I] :
 Testable ((tilt G).Hand I):=Cloudy.fits.test
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable {s:Tray (room Ω pos)}
lemma screen [Cloudy Ω]
  (pack:s.Packed (peak G)) (big:(Much (peak G) ((tilt G).B⁻¹) s.share)) :
  Nonempty (Projector (peak G) s (tilt G)):=by
 have:Cloudy (Half Ω):=⟨fits_bit.prod Cloudy.fits⟩
 have:Cloudy (Draw Ω):=⟨Cloudy.fits.prod Cloudy.fits⟩
 have row:pound.Mod (hcard (tilt G).Row):=by
  rw [hcard_hFin];dsimp [tilt,Tilt.m]
  rw [hnatCast_add,hnatCast_mul]
  have m:=poundQ (by decide:509800000<=509999999)
  exact m.add (m.mul m)
 have:Testable (tilt G).Mat:=((fits_bit.arr row).arr col).test
 exact pack.project _ big
structure Solid (O V:C.Obj):Prop where
 stack:Stack O V
 mass:¬ledgerD.Tiny V.dim.val
lemma Solid.project {O} (h:Solid O V) (P:Projector (peak G) s (tilt G))
  (big:(Much (peak G) ((tilt G).B⁻¹) s.share)) :
  Solid O P.screen.obj:=by
 refine ⟨(h.stack.power _).sector _,?_⟩
 unfold Tray.share at big
 rw [room_mass] at big
 have b:=(tilt G).B_pos
 have t:=big.lt_bound (div_pos s.lab.mass_pos pos)
 have u:=(lt_div_iff₀ pos).mp t
 have v:=(inv_mul_lt_iff₀ b).mp u
 have a:(tilt G).B<=P.codec.n:=by
  refine le_trans ?_ P.codec.many
  rw [(tilt G).MB]
  exact le_add_of_nonneg_right (mul_nonneg b.le b.le)
 have z:V.dim<=P.codec.n*s.lab.mass :=
  v.le.trans (mul_le_mul_of_nonneg_right a s.lab.mass_pos.le)
 have e:Grow (peak G).val V.dim.val P.screen.obj.dim.val :=
  (Grow.of_nonneg_le pos.le z).trans P.few_mass
 intro k
 exact h.mass (k.smaller (e.expand (Scale.Mod.mono (peakBridge G).2
  (QS_strictMono.monotone (by decide:509000000<=510000000)))))
end OAI.NumberTheory.RankCircuits.XTR.Player
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {H:Scale} [Deep H] {μ:HX.Sig H} {B:HX H μ} {D:Lab B}
namespace Deck
variable {L:(fixed ℝ)} {c:Cable E (peak G) D (peak H) L}
variable {d:Deck E} {e:Deck D}
private def ident (G:Scale):Curve G:=⟨λt=>t,λ _ _ e=>e,λ _ e=>e,legal_fun λ _ _ ht=>ht⟩
omit [Deep G] in
private lemma Mu (X:E.Ray):X.bend (ident G)=X:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.rescore (X.val w) (ident G).run (ident G).mono (ident G).mod (ident G).legal=X.val w from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(Ray.bend X (ident G)).val w=X.val w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(ident G).run x=x from (by have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (ident G)) (@Curve.mod G (ident G)) (@Curve.legal G (ident G));exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q1)) q0));intros;rfl
lemma Wed.qzk (w:d.Wed c e)
  (h:∀ t u, ∃ U,c.Wire (d.tok t+d.tok u) U) :
  d.Expense e L:=by
 apply w.expense
 intro t u
 obtain ⟨U,x⟩:=h t (twin u)
 obtain ⟨U',x'⟩:=h (twin t) u
 have z:c.Twin d.bay _ _ U U':=⟨(d.duo t).add (d.duo u).symm,x,x'⟩
 have cost:=z.energy (f:=ident G) (g:=ident H) rfl (λ _ h=>h)
 rw [Mu,Mu] at cost
 have val:=((w.duo t).add (w.duo u).symm z (.refl _)).symm.energy x.dst.mild
 have a:AlmostEq (peak H).val ((e.tok t).d2 (e.tok u)).val U.energy.val :=
  ((e.duo u).beam.d2 (e.duo t).beam.fst).trans val.symm
 have b:AlmostEq (peak G).val ((d.tok t).d2 (d.tok u)).val
   (d.tok t+d.tok (twin u)).energy.val:=(d.duo u).beam.d2 (d.duo t).beam.fst
 exact (((a.shrink c.aligned.1).le.trans cost).trans (b.symm.mul_left c.budget.2).le)
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable {O:C.Obj} {P:Recipient B} {I:NSA.Obj.{0}}
private lemma vertical [Testable I] [Nonempty I]
  (v:Carries O P) (st:Stack O V) (big:¬ledgerD.Tiny V.dim.val)
  (fi:Fits I) (f:Fits Ω)
  (X:I->(room Ω pos).Ray) (l:Legal X) (box:∀ i,(X i).ZBox maxRad) :
  ∃ (W:B.Obj) (ok:W.Sub->Prop) (wt:0<W.dim)
    (m:Ladder V (peak G) W (peak H) (Q 0)) (Y:I->(room Ω wt).Ray),
    P W ok/\Legal Y/\(∀ i,(Y i).ZBox maxRad) ∧
    (∀ i w t,ok ((Y i w).cut t)) ∧
    ∀ i,(m.cable Ω pos wt).Wire (X i) (Y i):=by
 obtain ⟨W,ok,Z,p,wt,lz,b,safe,trans⟩:=v _ st big _ (fi.prod f).cloud
  maxRad (zradNN _) (zradMod (QS_strictMono.monotone (by decide:507400000<=510000000)))
  (λt=>X (ifst t) (isnd t)) (legal_fun λ _ _ ht =>
    (Ray.legal_val.map (l.map (legal_ifst.map ht))).app (legal_isnd.map ht)) (λt=>box ..)
 have:Nonempty ((ProdObj I Ω)):=⟨ipair (Classical.ofNonempty) (Classical.ofNonempty)⟩
 obtain ⟨m,step⟩:=Ladder.of_transfer (p:=peak G) (q:=peak H)
  (T:=polish) ⟨(peakBridge G).2,(peakBridge G).1⟩ ⟨(peakBridge H).2,(peakBridge H).1⟩
  ⟨(Q_pos _).le,qPay (by decide:0<=509000000)⟩
  (trans polish (QS_strictMono.monotone (by decide:100<=509000000))
    (QS_strictMono.monotone (by decide:509000000<=509999900)))
 let Y (i:I):(room Ω wt).Ray:=⟨λw=>Z (ipair i w),legal_fun λQ _ hw=>lz.map ((legal_ipair.map (legal_auto i Q)).app hw)⟩
 have c (i):(Y i).ZBox maxRad:=λ _=>b _
 refine ⟨W,ok,wt,m,Y,p,legal_fun λ _ _ hi =>
  plot_fun λ _ u _ hw=>lz.map ((legal_ipair.map (hi.reindex u)).app hw),c,λ _ _ _=>safe ..,λi =>
  ⟨(box i).whole (zradNN _) (peakMod G (zradMod
    (QS_strictMono.monotone (by decide:507400000<=509000000)))),
    (c i).whole (zradNN _) (peakMod H (zradMod
     (QS_strictMono.monotone (by decide:507400000<=509000000)))),?_⟩⟩
 intro t w
 have:=step (ipair i w) t
 rw [show ifst (ipair i w)=i by simp,show isnd (ipair i w)=w by simp] at this
 exact this
lemma carry (v:Carries O P) (st:Stack O V) (big:¬ledgerD.Tiny V.dim.val)
   (f:Fits Ω) {d:Deck (room Ω pos)} (box:d.Box pathRad) (p:d.Plays) :
   ∃ (W:B.Obj) (ok:W.Sub->Prop) (wt:0<W.dim) (e:Deck (room Ω wt)),
     P W ok/\e.Box maxRad/\e.Plays/\e.Safe (λ _=>ok) ∧
     d.Expense e (Q 0) /\ ∀ g,d.Mirror e g g:=by
 classical
 let X (i:(ProdObj Bit ((ProdObj Tok Tok)))):(room Ω pos).Ray :=
   if ifst i=plus then d.tok (ifst (isnd i))
   else d.tok (ifst (isnd i))+d.tok (isnd (isnd i))
 have xb (i):(X i).ZBox maxRad:=by
   unfold X;split
   · exact (box _).mono (zradLe (by decide:507300000<=507400000))
   · refine ((box _).add (box _)).mono ?_
     apply (hintCast_le (α:=ℝ)).mp
     rw [hintCast_add,hintCast_hnatCast,hintCast_hnatCast,QN_cast,QN_cast]
     exact (Q_gap (by decide:507300000<507400000)).leftDrop
       ((Grow.selfBound _).add (Grow.selfBound _)) (Q_pos _)
 have:Nonempty ((ProdObj Bit ((ProdObj Tok Tok)))):=by
   let t:=ipair (readName ∅) plus
   exact ⟨ipair plus (ipair t t)⟩
 obtain ⟨W,ok,wt,m,Y,recip,l,b,safe,step⟩:=vertical v st big
   (fits_bit.prod (fits_tok.prod fits_tok)) f X (legal_fun λQ _ hi =>
     have a:=d.legal.map (legal_ifst.map (legal_isnd.map hi))
     have b:=d.legal.map (legal_isnd.map (legal_isnd.map hi))
     plot_ite ((((legal_internal_eq Q).app (legal_auto Bit Q)).app (legal_ifst.map hi)).app (legal_auto plus Q))
       a ((Ray.legal_add.map a).app b)) xb
 have wire t:(m.cable Ω pos wt).Wire (d.tok t) (Y (ipair plus (ipair t t))):=by
   simpa [X] using step (ipair plus (ipair t t))
 obtain ⟨e,eq,w⟩:=send (Y:=λt=>Y (ipair plus (ipair t t))) (legal_fun λQ _ ht =>
   l.map ((legal_ipair.map (legal_auto plus Q)).app ((legal_ipair.map ht).app ht))) wire
 refine ⟨W,ok,wt,e,recip,?_,w.plays p,?_,w.qzk ?_,?_⟩
 · intro t;rw [eq];exact b _
 · intro t z i;rw [eq];exact safe ..
 · intro t u
   exact ⟨Y (ipair minus (ipair t u)),by simpa [X] using step (ipair minus (ipair t u))⟩
 · intro g t u h
   exact ((w.duo u).eq (m.pull (w t) g) h.symm).symm
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
end
