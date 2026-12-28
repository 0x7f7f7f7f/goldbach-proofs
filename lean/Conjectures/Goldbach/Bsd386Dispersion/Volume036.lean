import Conjectures.Goldbach.Bsd386Dispersion.Volume014
import Conjectures.Goldbach.Bsd386Dispersion.Volume030
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Finsupp.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
section
noncomputable section
open Filter
namespace CurveBSD.BSD.Flat.Envelope
open Filter Filter Topology
open H
variable {K P Q:Type} [Field K]
section Absolute
variable (a:AbsoluteValue K ℝ) (ha:IsNonarchimedean a)
open Classical in
def absLog (ha:IsNonarchimedean a):LogVal K where
 toFun x:=if x=0 then ⊥ else ↑(Real.log (a x))
 map_zero:=by simp
 map_one:=by simp
 map_mul x y:=by
  by_cases hx:x=0
  · simp [hx]
  by_cases hy:y=0
  · simp [hy]
  simp [hx,hy,Real.log_mul (a.pos hx).ne' (a.pos hy).ne']
 map_add_le_max x y:=by
  by_cases hx:x=0
  · simp [hx]
  by_cases hy:y=0
  · simp [hy]
  simp only [ite_eq_right hx,ite_eq_right hy]
  split
  · exact bot_le
  · rename_i h
    exact le_max_iff.mpr ((le_max_iff.mp (ha x y)).imp
     (fun e => WithBot.coe_le_coe.mpr (Real.log_le_log (a.pos h) e))
     (fun e => WithBot.coe_le_coe.mpr (Real.log_le_log (a.pos h) e)))
def absScaled (ha:IsNonarchimedean a) (r:ℝ) (hr:0<r):=
 (absLog a ha).scale r hr
variable {r:ℝ} (hr:0<r)
lemma absScaled_of_ne {x:K} (hx:x≠0):
  absScaled a ha r hr x = ↑(r*Real.log (a x)):=by
 simp [absScaled,absLog,hx]
lemma absScaled_le (x:K) (b:ℝ):
  absScaled a ha r hr x ≤ ↑(r*b) ↔ a x≤Real.exp b:=by
 by_cases hx:x=0
 · simp [hx,(Real.exp_pos _).le]
 · rw [absScaled_of_ne _ _ _ hx,WithBot.coe_le_coe,mul_le_mul_iff_right₀ hr,
    Real.log_le_iff_le_exp (a.pos hx)]
lemma scale_absScaled {s:ℝ} (hs:0<s):
  (absScaled a ha r hr).scale s hs=absScaled a ha (s*r) (mul_pos hs hr):=by
 apply LogVal.ext; intro x; simp [absScaled,wbScale_mul]
end Absolute
variable [NumberField K] [Places K]
abbrev placeVal (v:FPlace K) (r:ℝ) (hr:0<r):LogVal K:=
 absScaled v.abs v.isNonarchimedean_abs r hr
lemma placeVal_nonpos (v:FPlace K) {r:ℝ} (hr:0<r) (x:K):
  placeVal v r hr x≤0 ↔ v.abs x≤1:=by
 simpa [placeVal] using absScaled_le v.abs v.isNonarchimedean_abs hr x 0
structure Test (t:Ten P K):Prop where
 nz:t.NZ
 basic (v:FPlace K):t.BasicAt v
namespace Test
variable {t u:Ten P K} {I:Type} [Finite I]
lemma mul (ht:Test t) (hu:Test u):Test (t*u):=
 ⟨ht.nz.mul hu.nz,fun v => (ht.basic v).mul (hu.basic v)⟩
lemma pi {t:I → Ten P K} (ht : ∀ i,Test (t i)):Test (Ten.pi t):=
 ⟨(Ten.pi_nz _).mpr (fun i => (ht i).nz),fun v => .pi (fun i => (ht i).basic v)⟩
lemma pow (ht:Test t) (n:ℕ):Test (t^n):=pi (fun _:Fin n => ht)
lemma push (ht:Test t) (f:P → Q):Test (t.push f):=
 ⟨ht.nz,ht.basic⟩
lemma one:Test (1:Ten P K):=
 ⟨by simp,fun v _ => by change v.abs 1≤1; simp⟩
lemma wire [Nonempty I] (x y:P):Test (Ten.wire K x y I):=by
 classical
 refine ⟨Ten.wire_nz _ _ _,fun v i => ?_⟩
 rw [Ten.wire_val]; split <;> simp
end Test
def loss (F G:TF P K) (t:Ten P K):ℝ:=
 F.real t-G.real t
omit [NumberField K] [Places K] in
lemma continuous_loss (t:Ten P K):
  Continuous fun z:TF P K×TF P K => loss z.1 z.2 t:=by
 exact ((TF.continuous_real t).comp continuous_fst).sub ((TF.continuous_real t).comp continuous_snd)
structure Local (F:TF P K) (v:FPlace K) {r:ℝ} (hr:0<r)
  (G:TF P K):Prop where
 logVal:G.logVal=placeVal v r hr
 le (t:Ten P K):t.BasicAt v → G.real t≤F.real t
variable {F G:TF P K} {t:Ten P K} {r s:ℝ} {hr:0<r}
variable {v:FPlace K}
omit [NumberField K] [Places K] in
lemma real_le_iff:G.real t≤F.real t ↔ G t≤F t:=by
 by_cases ht:t.NZ
 · rw [← WithBot.coe_le_coe,F.coe_real ht,G.coe_real ht]
 · simp [G.real_eq_zero ht,F.real_eq_zero ht,(G.eq_bot_iff _).mpr ht]
namespace Local
variable (h:Local F v hr G)
include h
lemma apply_le (ht:t.BasicAt v):G t≤F t:=real_le_iff.mp (h.le t ht)
lemma loss_nonneg (ht:Test t):0≤loss F G t:=
 sub_nonneg.mpr (h.le _ (ht.basic v))
lemma dist (x y:P):G.dist x y≤F.dist x y:=
 div_le_div_of_nonneg_right (h.le _ ((Test.wire ..).basic v))
  (Real.log_pos (by norm_num:(1:ℝ)<2)).le
lemma pull (f:Q → P):Local (F.pull f) v hr (G.pull f):=
 ⟨h.logVal,fun t ht => h.le (t.push f) ht⟩
lemma scale (hs:0<s) {q:ℝ} (hq:0<q) (e:s*r=q):
  Local (F.scale s hs) v hq (G.scale s hs):=by
 subst q
 refine ⟨by rw [TF.scale_logVal,h.logVal]; exact scale_absScaled ..,fun t ht => ?_⟩
 simpa using mul_le_mul_of_nonneg_left (h.le t ht) hs.le
end Local
structure Demand (P K:Type) [Field K] [NumberField K] [Places K] where
 t:Ten P K
 test:Test t
 s:Finset (FPlace K)
 r:ℝ
 pos:0<r
structure Response (strong:Prop) (F:TF P K) (d:Demand P K)
  (p:FPlace K → TF P K):Prop where
 loc (v:FPlace K):v∈d.s → Local F v d.pos (p v)
 precise:strong → ∀ v∈d.s,(p v).dist=F.dist
 budget : ∑ v∈d.s,wf v*loss F (p v) d.t≤d.r*d.t.logHeight
structure HasBalance (strong:Prop) (F:TF P K):Prop where
 triv:F.Triv
 answer (d:Demand P K) : ∃ p,Response strong F d p
variable {b:Prop}
namespace HasBalance
variable (h:HasBalance b F)
include h
lemma pull (f:Q → P):HasBalance b (F.pull f):=by
 refine ⟨h.triv,fun d => ?_⟩
 obtain ⟨p,hp⟩:=h.answer ⟨d.t.push f,d.test.push f,d.s,d.r,d.pos⟩
 refine ⟨fun v => (p v).pull f,fun v hv => (hp.loc v hv).pull f,fun hb v hv => ?_,hp.budget⟩
 ext; simp [hp.precise hb v hv]
lemma scale (s:ℝ) (hs:0<s):HasBalance b (F.scale s hs):=by
 refine ⟨h.triv.scale ..,fun d => ?_⟩
 let d':Demand P K:={ d with r:=d.r/s,pos:=div_pos d.pos hs }
 have e:s*d'.r=d.r:=mul_div_cancel₀ _ hs.ne'
 obtain ⟨p,hp⟩:=h.answer d'
 refine ⟨fun v => (p v).scale s hs,fun v hv => (hp.loc v hv).scale hs d.pos e,
  fun hb v hv => ?_,?_⟩
 · ext; simp [hp.precise hb v hv]
 · have g:=mul_le_mul_of_nonneg_left hp.budget hs.le
   rw [← mul_assoc,e,Finset.mul_sum] at g
   refine le_trans (Finset.sum_le_sum fun v _ => ?_) g
   simp [loss,d',← mul_sub,mul_left_comm (wf v) s]
lemma one_local (v:FPlace K) (hr:0<r):
  ∃ G,Local F v hr G∧(b → G.dist=F.dist):=by
 let d:Demand P K:=⟨1,.one,{v},r,hr⟩
 have hv:v∈d.s:=by simp [d]
 obtain ⟨p,hp⟩:=h.answer d
 exact ⟨p v,hp.loc v hv,fun hb => hp.precise hb v hv⟩
lemma all_local (d:Demand P K):
  ∃ p,Response b F d p ∧ ∀ v,Local F v d.pos (p v)∧(b → (p v).dist=F.dist):=by
 classical
 obtain ⟨p,hp⟩:=h.answer d
 choose q hq using fun v => h.one_local v d.pos
 let p' (v):=if v∈d.s then p v else q v
 have h' (v):Local F v d.pos (p' v)∧(b → (p' v).dist=F.dist):=by
  unfold p'; split
  · rename_i hv; exact ⟨hp.loc v hv,fun hb => hp.precise hb v hv⟩
  · exact hq v
 refine ⟨p',⟨fun v _ => (h' v).1,fun hb v _ => (h' v).2 hb,?_⟩,h'⟩
 exact le_trans (Finset.sum_le_sum fun v hv => by simp [p',hv]) hp.budget
end HasBalance
section Limit
variable {ι:Type*} (u:Ultrafilter ι) {g:ι → TF P K}
lemma local_limit {v:FPlace K} (hr:0<r) (p:ι → TF P K)
  (hg:Tendsto g ↑u (𝓝 F))
  (hv : ∀ᶠ i in (u:Filter ι),(p i).logVal=placeVal v r hr)
  (hb : ∃ c:ℝ, ∀ t:Ten P K,t.BasicAt v →
   ∀ᶠ i in (u:Filter ι),(p i).real t≤(g i).real t+c):
  ∃ G,Tendsto p ↑u (𝓝 G)∧Local F v hr G:=by
 obtain ⟨c,hc⟩:=hb
 have hd (x y) : ∃ z, ∀ᶠ i in (u:Filter ι),(p i).dist x y≤z:=by
  let t:=Ten.wire K x y Bool
  obtain ⟨z,hz⟩:=exists_gt (F.real t)
  refine ⟨(z+c)/Real.log 2,?_⟩
  filter_upwards [hc t ((Test.wire ..).basic _),
   (((TF.continuous_real _).tendsto F).comp hg).eventually (ge_mem_nhds hz)] with i hi hj
  exact div_le_div_of_nonneg_right (hi.trans (add_le_add hj le_rfl))
   (Real.log_pos (by norm_num:(1:ℝ)<2)).le
 obtain ⟨G,hG⟩:=TF.ultralimit u p
  (fun x => ⟨placeVal v r hr x,hv.mono fun i hi => by rw [hi]⟩) hd
 refine ⟨G,hG,tendsto_nhds_unique ((TF.continuous_logVal.tendsto _).comp hG)
  (tendsto_const_nhds.congr' (hv.mono fun _ => Eq.symm)),fun t ht => ?_⟩
 by_contra! he
 obtain ⟨n,hn⟩:=exists_nat_gt (c/(G.real t-F.real t))
 have h:=le_of_tendsto_of_tendsto
  (((TF.continuous_real _).tendsto _).comp hG)
  ((((TF.continuous_real _).tendsto _).comp hg).add_const c)
  (hc (t^n) (ht.pow n))
 rw [G.real_pow,F.real_pow] at h
 linarith [(div_lt_iff₀ (sub_pos.mpr he)).mp hn]
set_option maxHeartbeats 540000 in
lemma answer_limit (d:Demand P K) (p:ι → FPlace K → TF P K)
  (hg:Tendsto g ↑u (𝓝 F))
  (hv : ∀ v∈d.s, ∀ᶠ i in (u:Filter ι),(p i v).logVal=placeVal v d.r d.pos)
  (hb : ∀ v∈d.s, ∃ c:ℝ, ∀ t:Ten P K,t.BasicAt v →
   ∀ᶠ i in (u:Filter ι),(p i v).real t≤(g i).real t+c)
  (bud : ∀ ε>0, ∀ᶠ i in (u:Filter ι),
   ∑ v∈d.s,wf v*loss (g i) (p i v) d.t≤d.r*d.t.logHeight+ε)
  (hd:b → ∀ v∈d.s, ∀ x y, ∀ ε>0, ∀ᶠ i in (u:Filter ι),
   (g i).dist x y^2≤(p i v).dist x y^2+ε):
  ∃ q,Response b F d q:=by
 have this (v) : ∃ G,v∈d.s →
   Tendsto (fun i => p i v) ↑u (𝓝 G)∧Local F v d.pos G:=by
  by_cases h:v∈d.s
  · obtain ⟨G,hG⟩:=local_limit u d.pos _ hg (hv v h) (hb v h)
    exact ⟨G,fun _ => hG⟩
  · exact ⟨F,fun hv => False.elim (h hv)⟩
 choose q hq using this
 refine ⟨q,fun v h => (hq v h).2,fun h v hv => ?_,?_⟩
 · ext x y
   obtain ⟨ht,hl⟩:=hq v hv
   apply le_antisymm (hl.dist x y)
   apply le_of_sq_le_sq _ ((q v).dist_nonneg ..)
   apply le_of_forall_pos_le_add
   intro ε hε
   exact le_of_tendsto_of_tendsto
    ((((TF.continuous_dist x y).tendsto _).comp hg).pow 2)
    (((((TF.continuous_dist x y).tendsto _).comp ht).pow 2).add_const ε)
    (hd h v hv x y ε hε)
 · apply le_of_forall_pos_le_add
   intro ε hε
   refine le_of_tendsto ?_ (bud ε hε)
   have hloss (v:FPlace K) (hv:v∈d.s):
     Tendsto (fun i => loss (g i) (p i v) d.t) (u:Filter ι) (𝓝 (loss F (q v) d.t)):=
    ((continuous_loss d.t).tendsto (F,q v)).comp (hg.prodMk_nhds (hq v hv).1)
   exact tendsto_finsetSum d.s fun v hv => (hloss v hv).const_mul (wf v)
lemma HasBalance.limit (hg:Tendsto g ↑u (𝓝 F)) (h : ∀ i,HasBalance b (g i)):
  HasBalance b F:=by
 refine ⟨TF.isClosed_triv.mem_of_tendsto hg
  (Eventually.of_forall fun i => (h i).triv),fun d => ?_⟩
 choose p hp using fun i => (h i).answer d
 apply answer_limit u d p hg
 · exact fun v hv => Eventually.of_forall fun i => ((hp i).loc v hv).logVal
 · exact fun v hv => ⟨0,fun t ht => Eventually.of_forall fun i =>
    by simpa using ((hp i).loc v hv).le t ht⟩
 · exact fun _ he => Eventually.of_forall fun i =>
    le_add_of_le_of_nonneg (hp i).budget he.le
 · exact fun hb v hv _ _ _ he => Eventually.of_forall fun i => by
    rw [(hp i).precise hb v hv]; exact le_add_of_nonneg_right he.le
end Limit
end CurveBSD.BSD.Flat.Envelope
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD
namespace BSD.Flat
open Filter Filter Topology
open H
variable {K P Q:Type} [Field K] [NumberField K] [Places K]
variable {F:TF P K}
lemma TF.HasSplit.mono {v:FPlace K} {t:Ten P K} {d d' a:ℝ}
  (h:F.HasSplit v t d a) (e:d≤d'):F.HasSplit v t d' a:=by
 obtain ⟨b,x,ht,hb,hx⟩:=h
 exact ⟨b,x,ht,hb.trans (WithBot.coe_le_coe.mpr e),hx⟩
lemma TF.HeightCondition.pull (h:F.HeightCondition) (f:Q → P):
  (F.pull f).HeightCondition:=by
 intro t ht hi s a ha δ hδ hw
 apply h (t.push f) ht hi s a ha δ hδ
 intro N
 obtain ⟨n,hn,he⟩:=hw N
 exact ⟨n,hn,fun v hv => by rw [← Ten.push_pow]; exact he v hv⟩
namespace Envelope
namespace Height
def base (h:F.Triv) (l:LogVal K):Base P l where
 leaf t d := ∃ a:ℝ,F t ≤ ↑(d-a) ∧ ∀ i,l (t.val i)≤(a:WithBot ℝ)
 scalar x d:=by
  constructor
  · rintro ⟨a,ha,hx⟩
    by_cases hx0:x=0
    · simp [hx0]
    rw [F.scalar,h,LogVal.trivial_of_ne hx0,← WithBot.coe_zero,WithBot.coe_le_coe] at ha
    exact (hx ()).trans (WithBot.coe_le_coe.mpr (sub_nonneg.mp ha))
  · intro hx
    exact ⟨d,by rw [F.scalar,h]; simpa using LogVal.trivial_le x,fun _ => hx⟩
 restrict:=by
  rintro t u d ⟨a,ha,hx⟩ ⟨k,hk,he⟩
  exact ⟨a,(h.monotone (show t≤u from ⟨k,he⟩)).trans ha,by rw [← he]; exact hk.act_le hx⟩
 mul:=by
  rintro t u d e ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
  refine ⟨a+b,?_,fun i => ?_⟩
  · rw [F.mul,show d+e-(a+b)=d-a+(e-b) by ring]; exact add_le_add ha hb
  · change l (_*_)≤_
    rw [l.map_mul]; exact add_le_add (hx _) (hy _)
variable (h:F.Triv) {c r:ℝ} (hc:Allowance F c)
include hc
lemma split (v:FPlace K) (hr:0<r) {b:Box P} {x:b.I → K} {d:ℝ}
  (w:(base h (placeVal v r hr)).Tree c b x d) (a:ℝ):
  F.HasSplit v (b.tensor x) (d-r*a) a:=by
 induction w with
 | @leaf x d hw =>
   obtain ⟨q,hq,hx⟩:=hw
   rcases le_total (r*a) q with e|e
   · exact ⟨x,0,(add_zero x).symm,hq.trans (WithBot.coe_le_coe.mpr (by linarith)),
      fun i => by simp [(Real.exp_pos _).le]⟩
   · refine ⟨0,x,(zero_add x).symm,?_,fun i => ?_⟩
     · have hz : ¬ (b.tensor (0:b.I → K)).NZ:=not_not.mpr rfl
       exact ((F.eq_bot_iff _).mpr hz).trans_le bot_le
     · exact (absScaled_le _ _ hr _ _).mp
        ((hx i).trans (WithBot.coe_le_coe.mpr e))
 | mono _ e ih => exact ih.mono (by linarith)
 | @add x y d _ _ ix iy =>
   obtain ⟨p,m,hx,hp,hm⟩:=ix
   obtain ⟨q,n,hy,hq,hn⟩:=iy
   rw [add_sub_right_comm]
   exact ⟨p+q,m+n,(congrArg₂ (·+·) hx hy).trans (add_add_add_comm ..),hc.add hp hq,
    fun i => (v.isNonarchimedean_abs ..).trans (max_le (hm i) (hn i))⟩
include h
lemma split_minorant (v:FPlace K) (d:Demand P K):
  ∃ G,Local F v d.pos G ∧ ∀ ε>0, ∀ᶠ n:ℕ in atTop,
   F.HasSplit v (d.t^n) (n*(F.real d.t-ε))
    (-(n*((loss F G d.t-2*ε)/d.r))):=by
 let R:=(base h (placeVal v d.r d.pos)).rate c hc.nonneg
 obtain ⟨G,hG,hb,hw⟩:=R.minorant d.t
 refine ⟨G,⟨hG,fun t ht => ?_⟩,fun ε hε => ?_⟩
 · apply real_le_iff.mpr
   apply (hb t).trans
   exact Rate.le_wb fun _ e => R.price_le
    (.leaf ⟨0,by simpa using e.le,fun i =>
     (placeVal_nonpos _ d.pos _).mpr (ht i)⟩)
 · have he:G d.t < ↑(G.real d.t+ε):=by
    rw [← G.coe_real d.test.nz,WithBot.coe_lt_coe]; linarith
   filter_upwards [hw _ he] with n hn
   refine (split h hc v d.pos hn _).mono (le_of_eq ?_)
   unfold loss
   field_simp [d.pos.ne']
   ring
lemma balance_of_allowance (hh:F.HeightCondition):HasBalance False F:=by
 refine ⟨h,fun d => ?_⟩
 choose p hp hw using fun v => split_minorant h hc v d
 refine ⟨p,fun v _ => hp v,False.elim,?_⟩
 rw [← div_le_iff₀' d.pos,Finset.sum_div]
 let a (ε:ℝ) (v):=(loss F (p v) d.t-2*ε)/d.r
 have ht:Tendsto (fun ε => ∑ v∈d.s,wf v*a ε v) (𝓝[>] 0)
   (𝓝 (∑ v∈d.s,wf v*a 0 v)):=
  (show Continuous (fun ε => ∑ v∈d.s,wf v*a ε v) from by
   unfold a; fun_prop).continuousWithinAt
 suffices ∑ v∈d.s,wf v*a 0 v≤d.t.logHeight by simpa [a,mul_div_assoc]
 apply le_of_tendsto ht
 filter_upwards [self_mem_nhdsWithin] with ε (he:0<ε)
 let s:=d.s.filter fun v => 0<a ε v
 have e : ∑ v∈s,wf v*a ε v≤d.t.logHeight:=by
  apply hh _ d.test.nz d.test.basic s _ (fun _ hv => (Finset.mem_filter.mp hv).2) ε he
  intro N
  obtain ⟨n,hn,hall⟩:=((eventually_ge_atTop N).and
   (eventually_all.mpr fun v:s => hw v ε he)).exists
  exact ⟨n,hn,fun v hv => hall ⟨v,hv⟩⟩
 unfold s at e
 rw [Finset.sum_filter] at e
 refine le_trans (Finset.sum_le_sum fun v _ => ?_) e
 split
 · exact le_rfl
 · rename_i hv
   exact mul_nonpos_of_nonneg_of_nonpos (wf_pos _).le (not_lt.mp hv)
end Height
lemma balance_of_height (h:F.Triv) (hh:F.HeightCondition):
  HasBalance False F:=by
 apply of_finite_limit F
 · intro Q _ f g
   obtain ⟨_,hc⟩:=exists_allowance (F.pull f)
   exact (Height.balance_of_allowance (F:=F.pull f) h hc (hh.pull f)).pull g
 · exact fun u _ hg ht => HasBalance.limit u ht hg
end Envelope
end BSD.Flat
namespace BSD.Flat.Envelope
open Filter Filter H
open scoped NumberField
variable {P K:Type} [Field K] [NumberField K] [Places K]
variable {t:Ten P K}
lemma clear_test (ht:t.NZ):
  ∃ x:K,x≠0∧Test (Ten.scalar x*t):=by
 obtain ⟨d,h⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (𝓞 K)) t.val
 let x:K:=algebraMap (𝓞 K) K d
 have hx:x≠0:=(IsLocalization.map_units K d).ne_zero
 refine ⟨x,hx,((Ten.scalar_nz _).mpr hx).mul ht,fun v i => ?_⟩
 obtain ⟨z,hz⟩:=h i.2
 rw [Algebra.smul_def] at hz
 change v.abs (algebraMap (𝓞 K) K d*t.val i.2)≤_
 rw [← hz]
 exact (v.norm_le_one_iff z).mpr (v.toPrime.valuation_le_one z)
lemma scalar_height (s:Finset (FPlace K)) (x:K):
  ∃ u:Finset (FPlace K),s⊆u ∧
   ∑ v∈u,wf v*Real.log (v.abs x) =
    -(Ten.scalar x:Ten P K).logHeight:=by
 classical
 cases nonempty_fintype (IPlace K)
 let c (w:Place K):=w.localDegree*Real.log (w.abs x)
 have hc:Function.HasFiniteSupport c:=
  (Place.hasFiniteSupport_log_norm x).subset (Function.support_mul_subset_right _ _)
 have hs:=(Place.hasFiniteSupport_iff _).mp hc
 let u:=s∪hs.toFinset
 have pf : ∑ᶠ w,c w=0:=Place.product_formula_log x
 rw [Place.finsum_split _ hc,finsum_eq_sum_of_support_subset _ (s:=u)
  (fun _ h => Finset.mem_union_right _ (hs.mem_toFinset.mpr h)),
  finsum_eq_sum_of_fintype] at pf
 refine ⟨u,Finset.subset_union_left,?_⟩
 change _ = -logHeight (fun _:Unit => x)
 unfold logHeight
 simp only [archNorm_single,arch_eq,wf,wi,div_mul_eq_mul_div,← Finset.sum_div]
 rw [← neg_div]
 exact congrArg (· / _) (eq_neg_of_add_eq_zero_left pf)
variable {F G:TF P K} {v:FPlace K} {r:ℝ} {hr:0<r}
omit [NumberField K] [Places K] in
lemma loss_mul (F G:TF P K) {u:Ten P K} (ht:t.NZ) (hu:u.NZ):
  loss F G (t*u)=loss F G t+loss F G u:=by
 simp only [loss,TF.real_mul _ ht hu]; ring
lemma Local.scalar_loss (h:Local F v hr G) (hF:F.Triv) {x:K} (hx:x≠0):
  loss F G (Ten.scalar x) = -(r*Real.log (v.abs x)):=by
 have nz:(Ten.scalar x:Ten P K).NZ:=(Ten.scalar_nz _).mpr hx
 have e:F.real (Ten.scalar x)=0:=by
  apply WithBot.coe_eq_coe.mp
  rw [F.coe_real nz,F.scalar,hF,LogVal.trivial_of_ne hx]; rfl
 have e':G.real (Ten.scalar x)=r*Real.log (v.abs x):=by
  apply WithBot.coe_eq_coe.mp
  rw [G.coe_real nz,G.scalar,h.logVal]
  exact absScaled_of_ne _ _ _ hx
 rw [loss,e,e',zero_sub]
lemma HasBalance.answer_outside {b:Prop} (h:HasBalance b F)
  (hr:0<r) (ht:t.NZ) (s:Finset (FPlace K)) (hs:t.GoodOutside s):
  ∃ p:FPlace K → TF P K,(∀ v,Local F v hr (p v)∧(b → (p v).dist=F.dist)) ∧
   ∑ v∈s,wf v*loss F (p v) t≤r*t.logHeight:=by
 obtain ⟨x,hx,test⟩:=clear_test ht
 let z:Ten P K:=Ten.scalar x
 have hz:z.NZ:=(Ten.scalar_nz _).mpr hx
 obtain ⟨u,hu,e⟩:=scalar_height (P:=P) s x
 let d:Demand P K:=⟨z*t,test,u,r,hr⟩
 obtain ⟨p,hp,hl⟩:=h.all_local d
 change ∀ v,Local F v hr (p v)∧_ at hl
 refine ⟨p,hl,le_trans (Finset.sum_le_sum_of_subset_of_nonneg hu (fun v _ hv =>
  mul_nonneg (wf_pos _).le (sub_nonneg.mpr ((hl v).1.le _ (hs v hv))))) ?_⟩
 have scalar : ∑ v∈u,wf v*loss F (p v) z=r*z.logHeight:=by
  calc
   _ = -r * ∑ v∈u,wf v*Real.log (v.abs x):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by
     rw [(hl v).1.scalar_loss h.triv hx]; ring
   _=_:=by rw [e,neg_mul_neg]
 have main:=hp.budget
 change ∑ v∈u,wf v*loss F (p v) (z*t)≤r*(z*t).logHeight at main
 simpa only [loss_mul _ _ hz ht,Ten.logHeight_mul hz ht,
  mul_add,Finset.sum_add_distrib,scalar,add_le_add_iff_left] using main
end BSD.Flat.Envelope
end CurveBSD
end
namespace CurveBSD.BSD.P2
open Common MeasureTheory
def primeBand (F:Level) (l:Nat.Primes) (j:ℕ) (p q:Profile):ℝ:=
 Real.log l*(frobLaw F l j).expect fun h ↦
  ∫ x:F.Time,x.R*p.down F x*q.down F (x*⟨j*Real.log l,h⟩)
def primeSum (F:Level) (l:Nat.Primes) (J:Set ℕ+) (p q:Profile):ℝ:=
 ∑' j:J,(primeBand F l j.val p q+primeBand F l j.val q p)
def primePair (F:Level) (primes:Set Nat.Primes) (J:Set ℕ+) (p q:Profile):ℝ:=
 p.mu*q.nu+q.mu*p.nu - ∑' l:primes,primeSum F l J p q
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD
open Function
open Cardinal hiding mk
namespace BSD.Common.Intersection
open Cells
variable {K F:Type} [Field K] [Field F] [Algebra K F]
private lemma independent {α β M:Type} [AddCommGroup M] [Module K M]
  [LinearOrder β] {o:α → β} (ho:Injective o)
  {v:α → M} (h : ∀ i,v i∉Submodule.span K (v '' {j | o j<o i})):
  LinearIndependent K v:=by
 classical
 rw [linearIndependent_iff]
 intro f hf
 by_contra hne
 obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image _ o (Finsupp.support_nonempty_iff.mpr hne)
 apply h i
 rw [Finsupp.linearCombination_apply,Finsupp.sum,
  ← Finset.add_sum_erase _ _ hi,add_eq_zero_iff_eq_neg] at hf
 rw [← inv_smul_smul₀ (Finsupp.mem_support_iff.mp hi) (v i),hf]
 apply Submodule.smul_mem
 apply neg_mem
 apply Submodule.sum_mem
 intro j hj
 obtain ⟨ne,hj⟩:=Finset.mem_erase.mp hj
 exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,
  (hmax j hj).lt_of_ne (fun hji => ne (ho hji)),rfl⟩)
open MvPolynomial in
lemma algIndep_iff_lin {σ A:Type} [Fintype σ] [CommRing A] [Algebra K A]
  (y:σ → A):
  AlgebraicIndependent K y ↔ LinearIndependent K (fun e:σ → ℕ => ∏ j,y j^e j):=by
 let f:=(aeval y (R:=K)).toLinearMap
 let b:=basisMonomials σ K
 rw [← linearIndependent_equiv Finsupp.equivFunOnFinite]
 have h:f∘b=(fun e => ∏ j,y j^e j)∘Finsupp.equivFunOnFinite:=by
  funext e
  simp [b,coe_basisMonomials,f,aeval_monomial,Finsupp.prod_fintype]
 rw [← h]
 change Injective f ↔ _
 refine ⟨fun hf => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf),fun H => ?_⟩
 have h':b.constr K (f∘b)=f:=b.constr_eq K (fun _ => rfl)
 rw [← h']
 exact b.injective_constr_of_linearIndependent H
private lemma exists_standard {σ A:Type} [Fintype σ] [CommRing A] [Algebra K A]
  (m:(σ → ℕ) → A) (h : ∀ a b,m (a+b)=m a*m b):
  ∃ S:Set (σ → ℕ),IsLowerSet S∧LinearIndepOn K m S ∧
   ∀ a,m a∈Submodule.span K (m '' S):=by
 let:=LinearOrder.lift' _ (Fintype.equivFin σ).injective
 let O:MonomialOrder σ:=MonomialOrder.lex
 let o:=Finsupp.addEquivFunOnFinite.symm.trans O.toSyn
 let T a:=Submodule.span K (m '' {b | o b<o a})
 let S:={a | m a∉T a}
 refine ⟨S, ?_, ?_, ?_⟩
 · intro x y le hx hy
   obtain ⟨c,rfl⟩:=exists_add_of_le le
   apply hx
   rw [h]
   have le:T y≤(T (y+c)).comap (LinearMap.mulRight K (m c)):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    change m b*m c∈T (y+c)
    rw [← h]
    have:o (b+c)<o (y+c):=by rwa [map_add,map_add,add_lt_add_iff_right]
    exact Submodule.subset_span ⟨_,this,rfl⟩
   exact le hy
 · refine independent (o.injective.comp Subtype.val_injective) ?_
   rintro ⟨a,ha⟩ hm
   exact ha (Submodule.span_mono (by rintro _ ⟨b,hb,rfl⟩; exact ⟨_,hb,rfl⟩) hm)
 · intro a
   induction a using (InvImage.wf o wellFounded_lt).induction with
   | h a ih =>
     by_cases ha:m a∈T a
     · refine Submodule.span_le.mpr ?_ ha
       rintro _ ⟨b,hb,rfl⟩
       exact ih b hb
     exact Submodule.subset_span ⟨a,ha,rfl⟩
private lemma card_bound {σ A γ:Type} [CommRing A] [Algebra K A] [Fintype γ]
  {m:(σ → ℕ) → A} (h : ∀ a b,m (a+b)=m a*m b) (h0:m 0=1)
  {S:Set (σ → ℕ)} (hi:LinearIndepOn K m S)
  (v:γ → σ) (hv:Injective v) (hs : ∀ a,(∀ i∉Set.range v,a i=0) → a∈S):
  (Fintype.card γ:Cardinal)≤Algebra.trdeg K A:=by
 classical
 let w i:σ → ℕ:=Pi.single (v i) 1
 let x (a:γ → ℕ) := ∑ i,a i•w i
 have hx (a) (j):x a (v j)=a j:=by
  simp [x,w,Finset.sum_apply,Pi.single_apply,hv.eq_iff]
 have mx (a):x a∈S:=by
  refine hs _ fun i hi => ?_
  have ne j:i≠v j:=by rintro rfl; exact hi ⟨j,rfl⟩
  simp [x,w,Finset.sum_apply,ne]
 have xa (a):(∏ i,m (w i)^a i)=m (x a):=by
  have mw i (n:ℕ):m (n•w i)=m (w i)^n:=by
   induction n with
   | zero => simpa
   | succ n ih => rw [succ_nsmul,h,ih,pow_succ]
  unfold x
  induction (Finset.univ:Finset γ) using Finset.cons_induction with
  | empty => simp [h0]
  | cons i s _ ih => rw [Finset.prod_cons,Finset.sum_cons,h,mw,ih]
 have ha:AlgebraicIndependent K (fun i => m (w i)):=by
  rw [algIndep_iff_lin,funext xa]
  refine LinearIndependent.comp hi (fun a => ⟨_,mx a⟩) ?_
  intro a b e
  have:x a=x b:=congrArg Subtype.val e
  funext j; rw [← hx a j, ← hx b j,this]
 simpa using ha.cardinalMk_le_trdeg
private lemma exp_induction {σ:Type} [Fintype σ] [DecidableEq σ]
  (P:(σ → ℕ) → Prop) (h0:P 0) (h1 : ∀ i,P (Pi.single i 1))
  (ha : ∀ a b,P a → P b → P (a+b)) (a:σ → ℕ):P a:=by
 have e:a = ∑ i,a i•(Pi.single i 1:σ → ℕ):=by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]
 rw [e]
 induction (Finset.univ:Finset σ) using Finset.cons_induction with
 | empty => simpa
 | cons i s _ ih =>
   rw [Finset.sum_cons]
   refine ha _ _ ?_ ih
   induction a i with
   | zero => simpa
   | succ n hn => rw [succ_nsmul]; exact ha _ _ hn (h1 i)
namespace Standard
variable {ι:Type} {κ:ι → Type} [Fintype ι] [∀ i,Fintype (κ i)]
omit [Fintype ι] in
lemma deg_single [DecidableEq ι] [∀ i,DecidableEq (κ i)] (v:Sigma κ):
  deg (Pi.single v 1)=Pi.single v.1 1:=by
 obtain ⟨i,j⟩:=v
 funext i'
 by_cases e:i'=i
 · subst i'
   simp [deg_apply,Pi.single_apply]
 · simp [deg_apply,e]
variable (y:Sigma κ → F)
def m (a:Exps κ) := ∏ v,y v^a v
lemma m_zero:m y 0=1:=by simp [m]
lemma m_add (a b:Exps κ):m y (a+b)=m y a*m y b:=by
 simp [m,pow_add,Finset.prod_mul_distrib]
lemma m_single [DecidableEq (Sigma κ)] (v:Sigma κ):m y (Pi.single v 1)=y v:=by
 simp [m,Pi.single_apply]
lemma span_piece (V:ι → LinSys K F)
  (hv : ∀ i,(V i).space=Submodule.span K (Set.range fun j => y ⟨i,j⟩))
  (n:ι → ℕ):
  (∏ i,V i^n i).space=Submodule.span K (m y '' {a | deg a=n}):=by
 classical
 let W (n:ι → ℕ):=(∏ i,V i^n i).space
 have W0:W 0=1:=by simp [W]
 have W1 (i):W (Pi.single i 1)=(V i).space:=by simp [W,Pi.single_apply]
 have Wa (a b):W (a+b)=W a*W b:=by simp [W,pow_add,Finset.prod_mul_distrib]
 change W n=_
 apply le_antisymm
 · refine exp_induction (fun n => W n≤Submodule.span K (m y '' {a | deg a=n})) ?_ ?_ ?_ n
   · rw [W0,Submodule.one_le]
     exact Submodule.subset_span ⟨0,map_zero _,m_zero _⟩
   · intro i
     rw [W1,hv]
     refine Submodule.span_mono ?_
     rintro _ ⟨j,rfl⟩
     exact ⟨Pi.single ⟨i,j⟩ 1,deg_single _,m_single _ _⟩
   · intro a b ha hb
     rw [Wa]
     refine (mul_le_mul' ha hb).trans ?_
     rw [Submodule.span_mul_span]
     apply Submodule.span_mono
     rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
     exact ⟨i+j,show deg (i+j)=_ by rw [map_add,show deg i=_ from hi,show deg j=_ from hj],m_add _ _ _⟩
 · refine Submodule.span_le.mpr ?_
   rintro _ ⟨a,(ha:deg a=n),rfl⟩
   subst n
   refine exp_induction (fun a => m y a∈W (deg a)) ?_ ?_ ?_ a
   · rw [m_zero,map_zero,W0]
     exact Submodule.one_le.mp le_rfl
   · rintro ⟨i,j⟩
     rw [m_single,deg_single,W1,hv]
     exact Submodule.subset_span ⟨j,rfl⟩
   · intro a b ha hb
     rw [m_add,map_add,Wa]
     exact Submodule.mul_mem_mul ha hb
open MvPolynomial
def hom (a:Exps κ):MvPolynomial ι F:=
 monomial (Finsupp.addEquivFunOnFinite.symm (deg a)) (m y a)
lemma hom_zero:hom y 0=1:=by simp [hom,m_zero]
lemma hom_add (a b:Exps κ):hom y (a+b)=hom y a*hom y b:=by
 simp [hom,m_add]
lemma dim_eq (V:ι → LinSys K F)
  (hv : ∀ i,(V i).space=Submodule.span K (Set.range fun j => y ⟨i,j⟩))
  {S:Set (Exps κ)}
  (hi:LinearIndepOn K (hom y) S) (hm : ∀ a,hom y a∈Submodule.span K (hom y '' S))
  (n:ι → ℕ):
  (∏ i,V i^n i).dim=Nat.card {a:Exps κ // deg a=n∧a∈S}:=by
 classical
 let D:={a:Exps κ // deg a=n∧a∈S}
 have hD:Set.Finite {a:Exps κ | deg a=n∧a∈S}:=
  (finite_deg n).subset (fun _ h => h.1)
 have:Fintype D:=hD.fintype
 let z:D → F:=fun a => m y a
 let E:=Finsupp.addEquivFunOnFinite.symm n
 have hi':LinearIndependent K z:=by
  apply LinearIndependent.of_comp ((monomial E).restrictScalars K)
  let i:D → S:=fun a => ⟨_,a.prop.2⟩
  have ii:Injective i:=fun _ _ h => Subtype.ext (congrArg (Subtype.val (p:=(· ∈ S))) h)
  convert LinearIndependent.comp hi i ii using 1
  funext a
  symm
  change hom y a.1=_
  rw [hom,a.prop.1]
  rfl
 let P:=(lcoeff F E).restrictScalars K
 have hp (a):P (hom y a)=if deg a=n then m y a else 0:=by
  change AddMonoidAlgebra.coeff (hom y a) E=_
  unfold E hom
  rw [coeff_monomial]
  simp only [EmbeddingLike.apply_eq_iff_eq]
 have le:Submodule.span K (hom y '' S)≤(Submodule.span K (Set.range z)).comap P:=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,ha,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,hp]
  split
  · exact Submodule.subset_span ⟨⟨a,‹deg a=n›,ha⟩,rfl⟩
  exact zero_mem _
 have eq:(∏ i,V i^n i).space=Submodule.span K (Set.range z):=by
  rw [span_piece y V hv]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,ha,rfl⟩
    change deg a=n at ha
    have:=le (hm a)
    rwa [Submodule.mem_comap,hp,ite_eq_left ha] at this
  · refine Submodule.span_mono ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨_,a.prop.1,rfl⟩
 rw [LinSys.dim,eq,finrank_span_eq_card hi',Nat.card_eq_fintype_card]
lemma bound {S:Set (Exps κ)} (hs:IsLowerSet S)
  (hi:LinearIndepOn K (hom y) S)
  {N:ℕ} (h:Clips S N)
  {d:ℕ} (hd:Algebra.trdeg K F=d)
  (c:Cell S N) (hc:c.Active):
  ∑ i,c.power i≤d:=by
 let v:(Σ i,c.free i) → Sigma κ:=fun j => ⟨j.1,j.2⟩
 have hv:Injective v:=by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  obtain ⟨rfl,hj⟩:=Sigma.mk.inj he
  congr
  exact Subtype.ext (eq_of_heq hj)
 have sub (a:Exps κ) (ha : ∀ i∉Set.range v,a i=0):a∈S:=by
  refine c.mem_of_supported hs h a fun i hi => ha _ ?_
  rintro ⟨⟨i,j⟩,rfl⟩
  exact hi ((Finset.mem_filter.mp j.prop).2)
 have le:=card_bound (hom_add y) (hom_zero y) hi v hv sub
 rw [← trdeg_add_eq K F,trdeg_of_isDomain,hd,Fintype.card_sigma] at le
 simp only [Fintype.card_coe, ← hc.power_self,Finset.sum_add_distrib,
  Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
  mk_fintype,lift_id] at le
 norm_cast at le
 omega
open Filter Topology
lemma buffered (V:ι → LinSys K F)
  (hv : ∀ i,(V i).space=Submodule.span K (Set.range fun j => y ⟨i,j⟩))
  (d:ℕ) (hd:Algebra.trdeg K F=d):
  ∃ (C:Type) (_:Fintype C) (k:C → ι → ℕ),
   (∀ c, ∑ i,k c i=d)∧(∀ c i,k c i<Fintype.card (κ i)) ∧
   ∀ a:ι → ℕ, ∀ᶠ z:ℕ in atTop,
    Tendsto (fun n:ℕ =>
      ((∏ i,V i^(z+n*a i)).dim:ℚ)/(n:ℚ)^d)
     atTop (𝓝 (∑ c, ∏ i,(a i:ℚ)^(k c i)/(k c i).factorial)):=by
 classical
 obtain ⟨S,hs,hi,hm⟩:=exists_standard (K:=K) (hom y) (hom_add y)
 obtain ⟨N,h⟩:=exists_clips hs
 refine ⟨{c:Cell S N // c.Active ∧ ∑ i,c.power i=d},inferInstance,
  fun c => c.val.power,fun c => c.prop.2,fun c => c.prop.1.power_lt,fun a => ?_⟩
 simp_rw [dim_eq y V hv hi hm]
 exact tendsto_total hs h d (bound y hs hi h hd) a
end Standard
end BSD.Common.Intersection
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.Common.Intersection
def trdim (K F:Type) [Field K] [Field F] [Algebra K F]:ℕ:=
 (Algebra.trdeg K F).toNat
variable {K F:Type} [Field K] [Field F] [Algebra K F]
open Cardinal IntermediateField
variable (K F) in
lemma trdeg_eq_trdim [Algebra.EssFiniteType K F]:
  Algebra.trdeg K F=trdim K F:=by
 obtain ⟨s,hs⟩:=IntermediateField.fg_top K F
 have:Algebra.IsAlgebraic (Algebra.adjoin K (s:Set F)) F:=by
  rw [← isAlgebraic_adjoin_iff_top,hs,Algebra.isAlgebraic_iff_isIntegral]
  exact Algebra.isIntegral_of_surjective topEquiv.surjective
 rw [trdim,cast_toNat_of_lt_aleph0]
 exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (s:Set F)).trans_lt (by simp)
namespace LinSys
instance:Nonempty (LinSys K F):=⟨1⟩
lemma dim_le_mul (V W:LinSys K F):V.dim≤(V*W).dim:=by
 obtain ⟨a,ha,ne⟩:=W.exists_ne
 let x:=Units.mk0 a ne
 rw [← dim_line_mul V x]
 apply dim_mono
 rw [line_mul_le]
 intro y hy
 rw [mul_comm _ y]
 exact Submodule.mul_mem_mul hy ha
def HasVol (V:LinSys K F) (x:ℚ):Prop:=
 ∀ᶠ T:LinSys K F in atTop,
  Tendsto (fun n:ℕ => ((T*V^n).dim:ℚ)/(n:ℚ)^trdim K F) atTop (𝓝 x)
lemma HasVol.unique {V:LinSys K F} {x y:ℚ} (hx:V.HasVol x) (hy:V.HasVol y):
  x=y:=by
 obtain ⟨_,h₁,h₂⟩:=(hx.and hy).exists
 exact tendsto_nhds_unique h₁ h₂
lemma hasVol_of_buffer (V U:LinSys K F) (hU:U.Full) {x:ℚ}
  (h : ∀ᶠ z:ℕ in atTop,Tendsto
   (fun n:ℕ => ((U^z*V^n).dim:ℚ)/(n:ℚ)^trdim K F) atTop (𝓝 x)):
  V.HasVol x:=by
 obtain ⟨z,hz⟩:=eventually_atTop.mp h
 filter_upwards [eventually_ge_atTop (U^z)] with T hT
 obtain ⟨m,a,ha⟩:=hU.cofinal T
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hz z le_rfl)
  (hz (m+z) (Nat.le_add_left ..)) ?_ ?_
 · intro n
   exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (dim_mono (mul_le_mul' hT le_rfl))) (by positivity)
 · intro n
   refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
   rw [← dim_line_mul (T*V^n) a, ← mul_assoc,pow_add,mul_right_comm (U^m)]
   exact (dim_mono (mul_le_mul' ha le_rfl)).trans (dim_le_mul _ _)
variable [Algebra.EssFiniteType K F]
private lemma hasVol_formula_full {ι:Type} [Fintype ι] (V:ι → LinSys K F)
  (h:(∏ i,V i).Full):
  ∃ (C:Type) (_:Fintype C) (k:C → ι → ℕ),
   (∀ c, ∑ i,k c i=trdim K F)∧(∀ c i,k c i<(V i).dim) ∧
   ∀ a:ι → ℕ,
    (∏ i,V i^a i).HasVol (∑ c, ∏ i,(a i:ℚ)^(k c i)/(k c i).factorial):=by
 let b (i):=Module.finBasis K (V i).space
 let y:(Σ i,Fin (V i).dim) → F:=fun j => b j.1 j.2
 have hy (i):(V i).space=Submodule.span K (Set.range fun j => y ⟨i,j⟩):=by
  change _=Submodule.span _ (Set.range ((V i).space.subtype∘b i))
  rw [Set.range_comp, ← Submodule.map_span,(b i).span_eq,
   Submodule.map_top,Submodule.range_subtype]
 obtain ⟨C,_,k,tot,bound,hk⟩:=Standard.buffered y V hy (trdim K F) (trdeg_eq_trdim ..)
 refine ⟨C,inferInstance,k,tot,by simpa using bound,fun a => ?_⟩
 apply hasVol_of_buffer _ _ h
 simpa [pow_add,pow_mul',Finset.prod_mul_distrib, ← Finset.prod_pow] using hk a
private lemma hasVol_formula {ι:Type} [Fintype ι] (V:ι → LinSys K F):
  ∃ (C:Type) (_:Fintype C) (k:C → ι → ℕ),
   (∀ c, ∑ i,k c i=trdim K F)∧(∀ c i,k c i<(V i).dim) ∧
   ∀ a:ι → ℕ,
    (∏ i,V i^a i).HasVol (∑ c, ∏ i,(a i:ℚ)^(k c i)/(k c i).factorial):=by
 classical
 obtain ⟨U,hU⟩:=exists_full K F
 let W:Option ι → LinSys K F:=fun i => i.elim U V
 obtain ⟨C,_,k,tot,bound,hk⟩:=
  hasVol_formula_full W (by rw [Fintype.prod_option]; exact hU.mul_right _)
 let P c:=k c none=0
 refine ⟨Subtype P,inferInstance,fun c i => k c (some i), ?_,fun c i => bound c (some i),
  fun a => ?_⟩
 · rintro ⟨c,hc⟩
   have:=tot c
   rwa [Fintype.sum_option,show _=0 from hc,zero_add] at this
 specialize hk (fun i => i.elim 0 a)
 simp only [Fintype.prod_option,W,Option.elim,pow_zero,one_mul,Nat.cast_zero] at hk
 rw [← Fintype.sum_subtype_add_sum_subtype P] at hk
 convert hk using 1
 symm
 refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
 · apply Finset.sum_congr rfl
   rintro ⟨c,(hc:k c none=0)⟩ _
   simp [hc]
 · apply Finset.sum_eq_zero
   rintro ⟨c,(hc:k c none≠0)⟩ _
   simp [zero_pow hc]
lemma exists_hasVol (V:LinSys K F) : ∃ x,V.HasVol x:=by
 obtain ⟨_,_,_,_,_,h⟩:=hasVol_formula (fun _:Unit => V)
 specialize h (fun _ => 1)
 simp only [pow_one,Finset.univ_unique,Finset.prod_singleton] at h
 exact ⟨_,h⟩
def vol (V:LinSys K F):ℚ:=(exists_hasVol V).choose
lemma hasVol (V:LinSys K F):V.HasVol V.vol:=
 (exists_hasVol V).choose_spec
lemma vol_formula {ι:Type} [Fintype ι] (V:ι → LinSys K F):
  ∃ (C:Type) (_:Fintype C) (k:C → ι → ℕ),
   (∀ c, ∑ i,k c i=trdim K F)∧(∀ c i,k c i<(V i).dim) ∧
   ∀ a:ι → ℕ,
    (∏ i,V i^a i).vol = ∑ c, ∏ i,(a i:ℚ)^(k c i)/(k c i).factorial:=by
 obtain ⟨C,_,k,h,i,j⟩:=hasVol_formula V
 exact ⟨C,inferInstance,k,h,i,fun a => (hasVol _).unique (j a)⟩
lemma vol_pow (V:LinSys K F) (n:ℕ):
  (V^n).vol=n^(trdim K F)*V.vol:=by
 obtain ⟨C,_,k,h,_,p⟩:=vol_formula (fun _:Unit => V)
 simp only [Finset.univ_unique,Finset.sum_singleton] at h
 simp only [Finset.univ_unique,Finset.prod_singleton,h] at p
 have q:=p (fun _ => 1)
 rw [pow_one] at q
 rw [q,p (fun _ => n),Finset.mul_sum]
 simp [div_eq_mul_inv]
lemma vol_mono:Monotone (vol:LinSys K F → ℚ):=by
 intro V W h
 obtain ⟨T,hV,hW⟩:=(V.hasVol.and W.hasVol).exists
 apply le_of_tendsto_of_tendsto' hV hW
 exact fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr
  (dim_mono (mul_le_mul' le_rfl (pow_le_pow_left' h n)))) (by positivity)
@[simp]
lemma vol_line_mul (a:Fˣ) (V:LinSys K F):
  (line K a*V).vol=V.vol:=by
 obtain ⟨T,h,g⟩:=((line K a*V).hasVol.and V.hasVol).exists
 apply tendsto_nhds_unique h
 refine g.congr fun n => ?_
 rw [mul_pow,mul_left_comm T, ← map_pow,dim_line_mul]
lemma le_vol (V:LinSys K F) {x:ℚ}
  (h : ∀ᶠ n:ℕ in atTop,x*n^trdim K F≤(V^n).dim):x≤V.vol:=by
 obtain ⟨T,g⟩:=V.hasVol.exists
 apply ge_of_tendsto g
 filter_upwards [eventually_gt_atTop 0,h] with n hn hl
 rw [le_div_iff₀ (by positivity),mul_comm T]
 exact hl.trans (Nat.cast_le.mpr (dim_le_mul _ _))
lemma vol_le_of_bound (V W T:LinSys K F)
  (h : ∀ᶠ n:ℕ in atTop, ∃ a:Fˣ,line K a*V^n≤T*W^n):V.vol≤W.vol:=by
 obtain ⟨S,g⟩:=V.hasVol.exists
 obtain ⟨U,f,hu⟩:=(W.hasVol.and (eventually_ge_atTop (S*T))).exists
 apply le_of_tendsto_of_tendsto g f
 filter_upwards [h] with n hn
 obtain ⟨a,ha⟩:=hn
 refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
 rw [← dim_line_mul (S*V^n) a]
 apply dim_mono
 calc
  _=S*(line K a*V^n):=mul_left_comm ..
  _≤S*(T*W^n):=mul_le_mul' le_rfl ha
  _≤U*W^n:=by rw [← mul_assoc]; exact mul_le_mul' hu le_rfl
end LinSys
end BSD.Common.Intersection
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.Common.Intersection.LinSys
open Filter Topology
variable {K F:Type} [Field K] [Field F] [Algebra K F]
section
private def term (i j k a b c:ℕ):ℚ:=
 ((a:ℚ)^i/i.factorial)*((b:ℚ)^j/j.factorial)*((c:ℚ)^k/k.factorial)
private lemma term_tendsto (i j k d b c:ℕ) (h:i+j+k=d):
  Tendsto (fun a:ℕ =>
   (term i j k a b c-term i j k a 0 0) *
    (d-1).factorial/(a:ℚ)^(d-1)) atTop
   (𝓝 ((if j=1∧k=0 then (b:ℚ) else 0) +
    (if j=0∧k=1 then (c:ℚ) else 0))):=by
 by_cases low:j+k≤1
 · rcases (show j=0∧k=0∨j=1∧k=0∨j=0∧k=1 by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · simp [term]
   all_goals
    rw [show d-1=i by omega]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    have : 0 < i.factorial := Nat.factorial_pos _
    simp [term]
    field_simp
 rw [ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
 let C:=(term i j k 1 b c-term i j k 1 0 0)*(d-1).factorial
 have:Tendsto (fun a:ℕ => C/(a:ℚ)^(j+k-1)) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
 refine this.congr' ?_
 filter_upwards [eventually_gt_atTop 0] with a ha
 unfold C term
 rw [show d-1=i+(j+k-1) by omega,pow_add (a:ℚ)]
 push_cast
 field_simp
 ring
variable [Algebra.EssFiniteType K F]
def HasDeg (U V:LinSys K F) (x:ℕ):Prop:=
 Tendsto (fun a:ℕ => ((U^a*V).vol-(U^a).vol) *
  (trdim K F-1).factorial/(a:ℚ)^(trdim K F-1))
  atTop (𝓝 (x:ℚ))
lemma HasDeg.unique {U V:LinSys K F} {x y:ℕ} (hx:U.HasDeg V x) (hy:U.HasDeg V y):
  x=y:=
 Nat.cast_injective (tendsto_nhds_unique hx hy)
private lemma hasDeg_pair (U V W:LinSys K F):
  ∃ x y:ℕ,U.HasDeg V x∧U.HasDeg W y∧U.HasDeg (V*W) (x+y) ∧
   (x=0 → V.dim≤2 → ∀ a b:ℕ,(U^a*V^b).vol=(U^a).vol):=by
 obtain ⟨C,_,k,tot,bound,p⟩:=vol_formula ![U,V,W]
 have t (a b c:ℕ):
   (U^a*(V^b*W^c)).vol = ∑ i,term (k i 0) (k i 1) (k i 2) a b c:=by
  simpa [Fin.prod_univ_three,term, ← mul_assoc, -Finset.prod_div_distrib] using p ![a,b,c]
 have t₀ (a:ℕ):(U^a).vol = ∑ i,term (k i 0) (k i 1) (k i 2) a 0 0:=by
  simpa using t a 0 0
 let x:=Finset.univ.filter fun i => k i 1=1∧k i 2=0
 let y:=Finset.univ.filter fun i => k i 1=0∧k i 2=1
 have h (b c:ℕ):U.HasDeg (V^b*W^c) (x.card*b+y.card*c):=by
  simp only [HasDeg,t,t₀, ← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_div]
  simp only [Fin.sum_univ_three] at tot
  have:=tendsto_finsetSum Finset.univ (fun i _ =>
   term_tendsto _ _ _ _ b c (tot i))
  simpa [Finset.sum_add_distrib, ← Finset.sum_filter,x,y] using this
 refine ⟨x.card,y.card,by simpa using h 1 0,by simpa using h 0 1,by simpa using h 1 1,?_⟩
 intro hx hd a b
 rw [t₀,show V^b=V^b*W^(0:ℕ) by simp,t]
 apply Finset.sum_congr rfl
 intro i _
 by_cases he:k i 2=0
 · have hn:k i 1≠1:=by
    intro h1
    have:i∈x:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,he⟩
    simp [Finset.card_eq_zero.mp hx] at this
   have:k i 1<V.dim:=bound i 1
   simp [term,show k i 1=0 by omega]
 simp [term,zero_pow he]
def degree (U V:LinSys K F):ℕ:=
 (hasDeg_pair U V V).choose
lemma hasDeg (U V:LinSys K F):U.HasDeg V (U.degree V):=
 let ⟨_,h⟩:=(hasDeg_pair U V V).choose_spec; h.1
@[simp] lemma degree_mul (U V W:LinSys K F):
  U.degree (V*W)=U.degree V+U.degree W:=by
 obtain ⟨_,_,h,g,j,_⟩:=hasDeg_pair U V W
 rw [(hasDeg ..).unique j,h.unique (hasDeg ..),g.unique (hasDeg ..)]
@[simp] lemma degree_line (U:LinSys K F) (x:Fˣ):
  U.degree (line K x)=0:=by
 apply (hasDeg ..).unique
 simp [HasDeg,mul_comm _ (line K x)]
@[simp] lemma degree_one (U:LinSys K F):U.degree 1=0:=by
 simpa using U.degree_line 1
@[simp] lemma degree_pow (U V:LinSys K F) (n:ℕ):U.degree (V^n)=n*U.degree V:=by
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ,degree_mul,ih,Nat.succ_mul]
lemma degree_mono (U:LinSys K F):Monotone (U.degree):=by
 intro V W h
 refine Nat.cast_le (α:=ℚ) |>.mp (le_of_tendsto_of_tendsto'
  (U.hasDeg V) (U.hasDeg W) fun n => ?_)
 gcongr
 exact vol_mono (mul_le_mul' le_rfl h)
lemma vol_eq_of_degree_zero (U V:LinSys K F) (h:U.degree V=0) (hd:V.dim≤2) (a b:ℕ):
  (U^a*V^b).vol=(U^a).vol:=by
 obtain ⟨_,_,x,_,_,p⟩:=hasDeg_pair U V V
 exact p ((x.unique (U.hasDeg V)).trans h) hd _ _
end
section Boxes
variable (K)
def pencil (x:F):LinSys K F where
 space:=Submodule.span K {1,x}
 fg:=Submodule.fg_span (by simp)
 ne:=by
  intro h
  have h1:1∈Submodule.span K {1,x}:=Submodule.subset_span (by simp)
  simp [h] at h1
lemma dim_pencil (x:F):(pencil K x).dim≤2:=by
 classical
 refine (finrank_span_le_card ({1,x}:Set F)).trans ?_
 rw [Set.toFinset_insert]
 exact (Finset.card_insert_le ..).trans (by simp)
lemma pencil_pow (x:F) {k n:ℕ} (h:k≤n):x^k∈(pencil K x^n).space:=by
 obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le h
 have hx:x∈(pencil K x).space:=Submodule.subset_span (by simp)
 have h1:1∈(pencil K x).space:=Submodule.subset_span (by simp)
 rw [space_pow,pow_add]
 simpa using Submodule.mul_mem_mul
  (Submodule.pow_mem_pow _ hx k) (Submodule.pow_mem_pow _ h1 m)
variable {K}
lemma prod_mem_space {ι:Type*} (s:Finset ι) (V:ι → LinSys K F) (y:ι → F)
  (hy : ∀ i,y i∈(V i).space):
  ∏ i∈s,y i∈(∏ i∈s,V i).space:=by
 induction s using Finset.cons_induction with
 | empty =>
   rw [Finset.prod_empty,Finset.prod_empty,space_one]
   exact Submodule.one_le.mp le_rfl
 | cons i s _ ih =>
   rw [Finset.prod_cons,Finset.prod_cons]
   exact Submodule.mul_mem_mul (hy i) ih
variable {ι:Type} [Fintype ι]
lemma dim_box {y:ι → F} (hy:AlgebraicIndependent K y) (n:ι → ℕ):
  ∏ i,n i≤(∏ i,pencil K (y i)^n i).dim:=by
 classical
 let e (a : ∀ i,Fin (n i)) (i):=(a i).val
 let f a := ∏ i,y i^e a i
 have hi:LinearIndependent K f:=
  ((algIndep_iff_lin _).mp hy).comp e (fun _ _ h =>
   funext fun i => Fin.ext (congrFun h i))
 have he:Submodule.span K (Set.range f)≤(∏ i,pencil K (y i)^n i).space:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact prod_mem_space _ _ _ (fun i => pencil_pow K _ (a i).isLt.le)
 simpa [finrank_span_eq_card hi,Fintype.card_pi,dim] using Submodule.finrank_mono he
variable [Algebra.EssFiniteType K F]
open Cardinal
lemma vol_box {y:ι → F} (hy:IsTranscendenceBasis K y) (n:ι → ℕ):
  ∏ i,(n i:ℚ)≤(∏ i,pencil K (y i)^n i).vol:=by
 have hd:trdim K F=Fintype.card ι:=by
  rw [trdim, ← hy.cardinalMk_eq_trdeg]
  simp
 apply le_vol
 refine Eventually.of_forall fun m => ?_
 rw [hd]
 norm_cast
 simpa [pow_mul, ← Finset.prod_pow,Finset.prod_mul_distrib] using
  dim_box hy.1 (fun i => n i*m)
lemma finite_basis {s:Set F} (h:IsTranscendenceBasis K ((↑):s → F)):
  Finite s:=by
 rw [← mk_lt_aleph0_iff,h.cardinalMk_eq_trdeg,trdeg_eq_trdim]
 simp
lemma Full.vol_pos {U:LinSys K F} (hu:U.Full):0<U.vol:=by
 obtain ⟨s,h⟩:=exists_isTranscendenceBasis K F
 have:=finite_basis h
 let:=Fintype.ofFinite s
 let P := ∏ i:s,pencil K (i:F)
 have le:1≤P.vol:=by simpa using vol_box h (fun _ => 1)
 obtain ⟨a,x,hx⟩:=hu.cofinal P
 have l:=vol_mono hx
 rw [vol_line_mul,vol_pow] at l
 exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (le.trans l)) (by positivity)
private lemma pencil_pos_of_basis {U:LinSys K F} (hu:U.Full)
  {y:ι → F} (hy:IsTranscendenceBasis K y) (i:ι):
  0<U.degree (pencil K (y i)):=by
 classical
 by_contra! hnon
 let P j:=pencil K (y j)
 obtain ⟨a,x,hx⟩:=hu.cofinal (∏ j,P j)
 obtain ⟨b,hb⟩:=exists_nat_gt (U^a).vol
 have le:=vol_mono (mul_le_mul' hx (le_refl (P i^b)))
 rw [mul_assoc,vol_line_mul,U.vol_eq_of_degree_zero _ (Nat.eq_zero_of_le_zero hnon)
  (dim_pencil ..)] at le
 have h:=vol_box hy (fun j => if j=i then 1+b else 1)
 have e (j:ι):
   pencil K (y j)^(if j=i then 1+b else 1) =
    P j*(if j=i then P j^b else 1):=by
  by_cases hj:j=i <;> simp [P,hj,pow_add]
 simp only [e,Finset.prod_mul_distrib,Nat.cast_ite,Nat.cast_one,Nat.cast_add,
  Finset.prod_ite_eq',Finset.mem_univ, ↓reduceIte] at h
 exact (lt_irrefl _ ((lt_add_of_pos_left _ zero_lt_one).trans ((h.trans le).trans_lt hb)))
lemma Full.pencil_pos {U:LinSys K F} (hu:U.Full) (x:F) (hx:Transcendental K x):
  0<U.degree (pencil K x):=by
 have:AlgebraicIndepOn K id ({x}:Set F):=
  (algebraicIndependent_singleton_iff (⟨x,rfl⟩:({x}:Set F))).mpr hx
 obtain ⟨s,hx,hs⟩:=exists_isTranscendenceBasis_superset this
 have:=finite_basis hs
 let:=Fintype.ofFinite s
 exact pencil_pos_of_basis hu hs ⟨x,hx rfl⟩
lemma Full.degree_pos {U V:LinSys K F} (hu:U.Full)
  {x:F} (hx:x∈V.ratios) (ht:Transcendental K x):
  0<U.degree V:=by
 obtain ⟨a,ha,hne,hax⟩:=hx
 have le:line K (Units.mk0 a hne)*pencil K x≤V:=by
  rw [line_mul_le]
  change Submodule.span K {1,x}≤V.space.comap (LinearMap.mulLeft K a)
  apply Submodule.span_le.mpr
  rintro _ (rfl|hx)
  · simpa
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact hax
 have:=degree_mono U le
 rw [degree_mul,degree_line,zero_add] at this
 exact (hu.pencil_pos x ht).trans_le this
end Boxes
end CurveBSD.BSD.Common.Intersection.LinSys
end
section
open Filter
namespace CurveBSD
namespace BSD.Common.Intersection
variable (K F:Type) [Field K] [Field F] [Algebra K F]
abbrev Place:=
 {v:ValuationSubring F // ∀ z:K,algebraMap K F z∈v}
abbrev Values:=
 ∀ v:Place K F,v.val.ValueGroupˣ
def principal:Fˣ →* Values K F where
 toFun a v:=Units.map (v.val.valuation.toMonoidWithZeroHom.toMonoidHom) a
 map_mul' _ _:=funext fun _ => map_mul _ _ _
 map_one':=funext fun _ => map_one _
abbrev Cl:=Values K F ⧸ (principal K F).range
def toCl:Values K F →* Cl K F:=QuotientGroup.mk' _
variable {K F}
lemma toCl_eq (x y:Values K F):
  toCl K F x=toCl K F y ↔ ∃ a:Fˣ,x=principal K F a*y:=by
 rw [toCl,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq_iff_div_mem]
 exact exists_congr fun _ => eq_comm.trans div_eq_iff_eq_mul
@[simp]
lemma toCl_principal (a:Fˣ):toCl K F (principal K F a)=1:=by
 rw [← map_one (toCl K F),toCl_eq]
 exact ⟨a,(mul_one _).symm⟩
namespace Place
variable (v:Place K F)
abbrev Γ:=v.val.ValueGroup
abbrev ord:Valuation F v.Γ:=v.val.valuation
abbrev base:K →+* v.val:=(algebraMap K F).codRestrict _ v.property
@[simp]
lemma principal_apply (a:Fˣ):
  (principal K F a v:v.Γ)=v.ord a:=rfl
lemma span_le {s:Set F} {γ:v.Γ} (h : ∀ x∈s,v.ord x≤γ):
  ∀ x∈Submodule.span K s,v.ord x≤γ:=by
 intro x hx
 induction hx using Submodule.span_induction with
 | mem x hx => exact h x hx
 | zero => simp
 | add _ _ _ _ hx hy => exact (v.ord.map_add ..).trans (max_le hx hy)
 | smul a x _ hx =>
   rw [Algebra.smul_def,map_mul]
   refine le_trans (mul_le_mul_left (c:=1) ?_ _) ?_
   · exact v.val.valuation_le_one (v.base a)
   · rwa [one_mul]
end Place
namespace LinSys
variable (V W:LinSys K F)
lemma exists_value (v:Place K F):
  ∃ γ:v.Γˣ,(∃ x∈V.space,v.ord x=γ) ∧ ∀ x∈V.space,v.ord x≤γ:=by
 obtain ⟨s,hs⟩:=V.fg
 have:s.Nonempty:=Finset.nonempty_iff_ne_empty.mpr <| by
  rintro rfl
  simp at hs
  exact V.ne hs.symm
 obtain ⟨x,hx,h⟩:=s.exists_max_image v.ord this
 have g : ∀ y∈V.space,v.ord y≤v.ord x:=by
  rw [← hs]; exact v.span_le h
 obtain ⟨y,hy,ny⟩:=V.exists_ne
 refine ⟨Units.mk0 (v.ord x) (ne_of_gt (lt_of_lt_of_le ?_ (g y hy))),⟨x,?_,rfl⟩,g⟩
 · exact pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ny)
 · rw [← hs]
   exact Submodule.subset_span hx
def values:Values K F:=
 fun v => (exists_value V v).choose
lemma values_mem (v:Place K F) : ∃ x∈V.space,v.ord x=V.values v:=
 (exists_value V v).choose_spec.1
lemma le_value (v:Place K F) {x:F} (hx:x∈V.space):
  v.ord x≤V.values v:=
 (exists_value V v).choose_spec.2 x hx
lemma value_eq (v:Place K F) {γ:v.Γ} (low : ∃ x∈V.space,γ≤v.ord x)
  (hi : ∀ x∈V.space,v.ord x≤γ):(V.values v:v.Γ)=γ:=by
 obtain ⟨x,hx,l⟩:=low
 obtain ⟨y,hy,e⟩:=V.values_mem v
 exact le_antisymm (e ▸ hi y hy) (l.trans (V.le_value v hx))
lemma value_eq_of_span {ι:Type*} {f:ι → F}
  (h:V.space=Submodule.span K (Set.range f))
  (v:Place K F) {γ:v.Γ}
  (low : ∃ i,γ≤v.ord (f i))
  (hi : ∀ i,v.ord (f i)≤γ):(V.values v:v.Γ)=γ:=by
 apply value_eq <;> rw [h]
 · obtain ⟨i,hi⟩:=low
   exact ⟨f i,Submodule.subset_span (Set.mem_range_self _),hi⟩
 · exact v.span_le (Set.forall_mem_range.mpr hi)
@[simp] lemma values_line (a:Fˣ):(line K a).values=principal K F a:=by
 funext v
 apply Units.ext
 change _=v.ord a
 exact value_eq _ v ⟨a,Submodule.subset_span rfl,le_rfl⟩
  (v.span_le (by simp))
@[simp] lemma values_one:(1:LinSys K F).values=1:=by
 simpa using values_line (K:=K) (1:Fˣ)
@[simp] lemma values_mul:(V*W).values=V.values*W.values:=by
 funext v
 apply Units.ext
 change _=(V.values v:v.Γ)*W.values v
 apply value_eq
 · obtain ⟨x,hx,ex⟩:=V.values_mem v
   obtain ⟨y,hy,ey⟩:=W.values_mem v
   exact ⟨x*y,Submodule.mul_mem_mul hx hy,by rw [map_mul,ex,ey]⟩
 · intro x hx
   rw [space_mul] at hx
   refine Submodule.mul_induction_on (C:=fun x => v.ord x ≤
    (V.values v:v.Γ)*W.values v) hx ?_ ?_
   · intro x hx y hy
     rw [map_mul]
     exact mul_le_mul' (V.le_value v hx) (W.le_value v hy)
   · intro _ _ h g; exact (v.ord.map_add ..).trans (max_le h g)
@[simp] lemma values_pow (n:ℕ):(V^n).values=V.values^n:=by
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ,values_mul,ih,pow_succ]
def cl:LinSys K F →* Cl K F where
 toFun V:=toCl K F V.values
 map_one':=by simp
 map_mul':=by simp
@[simp] lemma cl_line (a:Fˣ):cl (line K a)=1:=by
 simp [cl]
variable [Algebra.EssFiniteType K F]
open Polynomial
lemma poly_ext_succ {P Q:ℚ[X]}
  (h : ∀ n:ℕ,P.eval ((n:ℚ)+1)=Q.eval ((n:ℚ)+1)):P=Q:=by
 let f (n:ℕ):=(n:ℚ)+1
 have hf:Function.Injective f:=fun _ _ e => Nat.cast_injective (add_right_cancel e)
 apply eq_of_infinite_eval_eq
 exact (Set.infinite_range_of_injective hf).mono (Set.range_subset_iff.mpr h)
lemma poly_vol (U V:LinSys K F):
  ∃ P:ℚ[X],V.vol=P.eval 0 ∧ ∀ n:ℕ,(V*U^(n+1)).vol=P.eval ((n:ℚ)+1):=by
 obtain ⟨I,_,k,_,_,p⟩:=vol_formula ![V,U]
 let P := ∑ i:I,C (((k i 0).factorial:ℚ)⁻¹) *
  (X^k i 1*C (((k i 1).factorial:ℚ)⁻¹))
 have h (n:ℕ):(V*U^n).vol=P.eval (n:ℚ):=by
  simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  simpa [Fin.prod_univ_two,div_eq_mul_inv] using p ![1,n]
 exact ⟨P,by simpa using h 0,fun n => by simpa using h (n+1)⟩
variable {V W}
private lemma Full.vol_ge (hw:W.Full) (h:V.values=W.values):
  V.vol≤W.vol:=by
 obtain ⟨a,m,hb⟩:=hw.exists_bound
 apply vol_le_of_bound _ _ (W^m)
 refine Filter.Eventually.of_forall fun n => ⟨a,?_⟩
 rw [line_mul_le, ← pow_add]
 intro x hx
 apply hb
 intro v hv
 let w:Place K F:=⟨v,hv⟩
 have hle:=le_value _ w hx
 rw [values_pow,h, ← values_pow] at hle
 obtain ⟨y,hy,e⟩:=(W^n).values_mem w
 exact ⟨y,hy,e.symm ▸ hle⟩
lemma vol_eq_of_values (h:V.values=W.values):V.vol=W.vol:=by
 obtain ⟨U,hu⟩:=exists_full K F
 obtain ⟨P,p₀,p⟩:=poly_vol U V
 obtain ⟨Q,q₀,q⟩:=poly_vol U W
 have e:P=Q:=by
  apply poly_ext_succ
  intro n
  rw [← p, ← q]
  have hn:=hu.pow (n+1) (Nat.succ_ne_zero _)
  exact le_antisymm ((hn.mul_left _).vol_ge (by simp [h]))
   ((hn.mul_left _).vol_ge (by simp [h]))
 rw [p₀,q₀,e]
lemma vol_eq_of_cl (h:cl V=cl W):V.vol=W.vol:=by
 obtain ⟨a,ha⟩:=(toCl_eq ..).mp h
 rw [← vol_line_mul a W]
 exact vol_eq_of_values (by simp [ha])
lemma degree_eq_of_cl (U:LinSys K F) (h:cl V=cl W):U.degree V=U.degree W:=by
 apply (U.hasDeg V).unique
 have e (n:ℕ):(U^n*V).vol=(U^n*W).vol:=
  vol_eq_of_cl (by simp [h])
 simpa only [HasDeg,e] using U.hasDeg W
lemma vol_formula_cl {ι:Type} [Fintype ι] (V:ι → LinSys K F):
  ∃ (I:Type) (_:Fintype I) (k:I → ι → ℕ),
   (∀ c, ∑ i,k c i=trdim K F) ∧
   ∀ (z:ι → ℤ) (W:LinSys K F),cl W = ∏ i,cl (V i)^z i →
    W.vol = ∑ c, ∏ i,(z i:ℚ)^(k c i)/(k c i).factorial:=by
 obtain ⟨I,_,k,tot,_,p⟩:=vol_formula V
 refine ⟨I,inferInstance,k,tot,fun z W h => ?_⟩
 let a i:=(-z i).toNat
 let U := ∏ i,V i^a i
 obtain ⟨P,p₀,hp⟩:=poly_vol U W
 let Q:ℚ[X] := ∑ c, ∏ i,(C (z i:ℚ)+X*C (a i:ℚ))^(k c i) *
  C (((k c i).factorial:ℚ)⁻¹)
 have e:P=Q:=by
  apply poly_ext_succ
  intro n
  let b i:=(z i).toNat+n*a i
  have eb (i):(b i:ℤ)=z i+((n+1)*a i:ℕ):=by
   simp only [b,Nat.succ_mul,Nat.cast_add]
   unfold a; omega
  have cl_eq:cl (W*U^(n+1))=cl (∏ i,V i^b i):=by
   rw [map_mul,h]
   simp only [U, ← Finset.prod_pow, ← pow_mul',map_prod,map_pow,
    ← Finset.prod_mul_distrib]
   apply Finset.prod_congr rfl
   intro i _
   rw [← zpow_natCast _ (b i),eb,zpow_add,zpow_natCast]
  rw [← hp,vol_eq_of_cl cl_eq,p b]
  have eb' (i):(b i:ℚ)=z i+((n:ℚ)+1)*a i:=by
   have:=congrArg (Int.cast (R:=ℚ)) (eb i)
   push_cast at this
   exact this
  simp only [Q,eval_finsetSum,eval_prod,eval_mul,eval_pow,eval_add,eval_C,
   eval_X,eb',div_eq_mul_inv]
 rw [p₀,e]
 simp only [Q,eval_finsetSum,eval_prod,eval_mul,eval_pow,eval_add,eval_C,
  eval_X,div_eq_mul_inv,zero_mul,add_zero]
end LinSys
end BSD.Common.Intersection
namespace BSD.Common.Intersection.LinSys
variable {K F L:Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
variable (σ:F →ₐ[K] L)
def map:LinSys K F →* LinSys K L where
 toFun V:=⟨V.space.map σ.toLinearMap,V.fg.map _,fun h => by
  obtain ⟨x,hx,nx⟩:=V.exists_ne
  have:σ x∈V.space.map σ.toLinearMap:=⟨x,hx,rfl⟩
  simp [h,nx] at this⟩
 map_one':=space_injective (Submodule.map_one σ)
 map_mul' V W:=space_injective (Submodule.map_mul _ _ σ)
@[simp]
lemma space_map (V:LinSys K F):(map σ V).space=V.space.map σ.toLinearMap:=rfl
section
variable [Algebra F L] [IsScalarTower K F L]
open Module IsScalarTower
variable {ι:Type} [Fintype ι]
lemma dim_mul_map (B:LinSys K L) (b:Basis ι F L)
  (h:B.space=Submodule.span K (Set.range b)) (V:LinSys K F):
  (map (toAlgHom K F L) V*B).dim=Fintype.card ι*V.dim:=by
 classical
 let f:(ι → V.space) →ₗ[K] L:=
  (b.equivFun.symm.restrictScalars K).toLinearMap.comp
   (LinearMap.pi fun i => V.space.subtype.comp (LinearMap.proj i))
 have inj:Function.Injective f:=
  fun x y h => funext fun i => Subtype.ext <| congrFun (b.equivFun.symm.injective h) i
 have app (x):f x = ∑ i,(x i:F)•b i:=
  b.equivFun_symm_apply (fun i => x i)
 have e:(map (toAlgHom K F L) V*B).space=LinearMap.range f:=by
  rw [space_mul,space_map,h]
  apply le_antisymm
  · refine Submodule.mul_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    change Submodule.span K (Set.range b) ≤
     (LinearMap.range f).comap (LinearMap.mulLeft K (algebraMap F L x))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change algebraMap F L x*b i∈LinearMap.range f
    refine ⟨fun j => if j=i then ⟨x,hx⟩ else 0, ?_⟩
    simp [app,apply_ite,Algebra.smul_def]
  · rintro _ ⟨x,rfl⟩
    rw [app]
    apply Submodule.sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact Submodule.mul_mem_mul ⟨_,(x i).property,rfl⟩
     (Submodule.subset_span (Set.mem_range_self _))
 rw [dim,e,LinearMap.finrank_range_of_inj inj,finrank_pi_fintype]
 simp [dim]
open Filter Topology
lemma tendsto_mul_map (B:LinSys K L) (b:Basis ι F L)
  (h:B.space=Submodule.span K (Set.range b)):
  Tendsto (fun T:LinSys K F => map (toAlgHom K F L) T*B) atTop atTop:=by
 apply tendsto_atTop.2
 intro S
 obtain ⟨s,hs⟩:=S.fg
 let g (p:s×ι):=b.equivFun p.1 p.2
 let T₀:LinSys K F:=⟨(1:LinSys K F).space⊔Submodule.span K (Set.range g),
  (1:LinSys K F).fg.sup (Submodule.fg_span (Set.finite_range _)),
  ne_bot_of_le_ne_bot (1:LinSys K F).ne le_sup_left⟩
 filter_upwards [eventually_ge_atTop T₀] with T hT
 have hi:Submodule.span K (Set.range g)≤T.space:=
  le_trans le_sup_right ((le_def ..).mp hT)
 rw [le_def, ← hs,space_mul,space_map,h]
 apply Submodule.span_le.mpr
 intro x hx
 rw [← b.equivFun.symm_apply_apply x,b.equivFun_symm_apply]
 apply Submodule.sum_mem
 intro i _
 rw [Algebra.smul_def]
 exact Submodule.mul_mem_mul
  ⟨_,hi (Submodule.subset_span ⟨(⟨x,hx⟩,i),rfl⟩),rfl⟩
  (Submodule.subset_span (Set.mem_range_self _))
variable [Module.Finite F L] [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K L]
variable (L) in
lemma vol_map (V:LinSys K F):
  (map (toAlgHom K F L) V).vol=finrank F L*V.vol:=by
 let b:=Module.finBasis F L
 let B:LinSys K L:=⟨Submodule.span K (Set.range b),Submodule.fg_span (Set.finite_range _),
  fun h => by
   let i:Fin (finrank F L):=⟨0,Module.finrank_pos⟩
   have:b i∈Submodule.span K (Set.range b):=Submodule.subset_span (Set.mem_range_self _)
   simp [h,b.ne_zero i] at this⟩
 have d:trdim K L=trdim K F:=by
  rw [trdim, ← trdeg_add_eq K F,(trdeg_eq_zero (R:=F) (A:=L)),add_zero,trdim]
 obtain ⟨T,hV,hW⟩:=(V.hasVol.and ((tendsto_mul_map B b rfl).eventually
  (map (toAlgHom K F L) V).hasVol)).exists
 refine tendsto_nhds_unique hW ((hV.const_mul _).congr fun n => ?_)
 rw [mul_right_comm _ B, ← map_pow, ← map_mul,
  dim_mul_map B b rfl,Fintype.card_fin,Nat.cast_mul,d,mul_div_assoc]
end
end BSD.Common.Intersection.LinSys
end CurveBSD
end
section
open scoped ContDiff
private noncomputable abbrev decayDerivative {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:ℝ → E):=deriv f
namespace CurveBSD.BSD.P1
variable {J J' E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {a b:ℝ} {k l:ℕ} {f g:J → ℝ → E}
lemma decayNorm_nonneg (a:ℝ) (k:ℕ) (f:J → ℝ → E):0≤decayNorm a k f:=by
 apply Real.sSup_nonneg
 rintro r (rfl | ⟨_,_,_,_,rfl⟩)
 · exact le_rfl
 positivity
lemma decayNorm_le {M:ℝ} (hM:0≤M)
  (h : ∀ l≤k, ∀ j x,Real.exp (a * |x|) * ‖iteratedDeriv l (f j) x‖ ≤ M):
  decayNorm a k f≤M:=by
 unfold decayNorm
 refine csSup_le ?_ ?_
 · exact ⟨0,Or.inl rfl⟩
 rintro r (rfl | ⟨_,hl,_,_,rfl⟩)
 · exact hM
 exact h _ hl _ _
lemma hasDecay_and_norm_le (M:ℕ → ℝ) (hM : ∀ k,0≤M k)
  (smooth : ∀ j,ContDiff ℝ ∞ (f j))
  (h : ∀ k l,l≤k → ∀ j x,Real.exp (a * |x|) * ‖iteratedDeriv l (f j) x‖ ≤ M k):
  HasDecay a f ∧ ∀ k,decayNorm a k f≤M k:=
 ⟨⟨smooth,fun k => ⟨_,h k k le_rfl⟩⟩,fun k => decayNorm_le (hM k) (h k)⟩
namespace HasDecay
variable (hf:HasDecay a f)
include hf
lemma le_norm (hl:l≤k) (j:J) (x:ℝ):
  Real.exp (a * |x|) * ‖iteratedDeriv l (f j) x‖ ≤ decayNorm a k f:=by
 unfold decayNorm
 refine le_csSup ?_ (.inr ⟨l,hl,j,x,rfl⟩)
 choose M hM using hf.bound
 have h:(Finset.Iic k).Nonempty:=⟨k,Finset.mem_Iic.mpr le_rfl⟩
 use max 0 ((Finset.Iic k).sup' h M)
 rintro _ (rfl | ⟨l,hl,j,x,rfl⟩)
 · exact le_max_left ..
 exact (hM l j x).trans ((Finset.le_sup' M (Finset.mem_Iic.mpr hl)).trans (le_max_right ..))
lemma le_norm_zero (j:J) (x:ℝ):
  Real.exp (a * |x|) * ‖f j x‖ ≤ decayNorm a 0 f:=by
 simpa only [iteratedDeriv_zero] using hf.le_norm (l:=0) le_rfl j x
lemma iteratedDeriv_le (hl:l≤k) (j:J) (x:ℝ):
  ‖iteratedDeriv l (f j) x‖ ≤ decayNorm a k f*Real.exp (-a * |x|):=by
 rw [neg_mul,Real.exp_neg, ← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)]
 exact hf.le_norm hl j x
lemma apply_le (j:J) (x:ℝ):
  ‖f j x‖ ≤ decayNorm a 0 f*Real.exp (-a * |x|):=by
 simpa only [iteratedDeriv_zero] using hf.iteratedDeriv_le (l:=0) le_rfl j x
lemma monotone_norm:Monotone (fun k => decayNorm a k f):=
 fun _ _ hk => decayNorm_le (decayNorm_nonneg ..) fun _ hl => hf.le_norm (hl.trans hk)
lemma contDiffAt (j:J) (x:ℝ) (k:ℕ):ContDiffAt ℝ k (f j) x:=
 ((hf.smooth j).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
private lemma mono_and_norm (hba:b≤a):
  HasDecay b f ∧
  ∀ k,decayNorm b k f≤decayNorm a k f:=by
 refine hasDecay_and_norm_le _ (fun k => decayNorm_nonneg ..) hf.smooth ?_
 intro k l hl j x
 exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
  (mul_le_mul_of_nonneg_right hba (abs_nonneg _))) (norm_nonneg _)).trans (hf.le_norm hl j x)
lemma mono (hba:b≤a):HasDecay b f:=
 (mono_and_norm hf hba).1
lemma norm_mono (hba:b≤a) (k:ℕ):
  decayNorm b k f≤decayNorm a k f:=
 (mono_and_norm hf hba).2 k
private lemma reindex_and_norm (φ:J' → J):
  HasDecay a (fun j => f (φ j)) ∧
  ∀ k,decayNorm a k (fun j => f (φ j))≤decayNorm a k f:=by
 refine hasDecay_and_norm_le _ (fun k => decayNorm_nonneg ..) (fun j => hf.smooth _) ?_
 intro k l hl j x
 exact hf.le_norm hl _ _
lemma reindex (φ:J' → J):HasDecay a (fun j => f (φ j)):=
 (reindex_and_norm hf φ).1
lemma norm_reindex (φ:J' → J) (k:ℕ):
  decayNorm a k (fun j => f (φ j))≤decayNorm a k f:=
 (reindex_and_norm hf φ).2 k
private lemma add_and_norm (hg:HasDecay a g):
  HasDecay a (f+g) ∧
  ∀ k,decayNorm a k (f+g)≤decayNorm a k f+decayNorm a k g:=by
 refine hasDecay_and_norm_le _ (fun k => add_nonneg (decayNorm_nonneg ..) (decayNorm_nonneg ..))
  (fun j => (hf.smooth j).add (hg.smooth j)) ?_
 intro k l hl j x
 rw [Pi.add_apply,iteratedDeriv_add (hf.contDiffAt j x l) (hg.contDiffAt j x l)]
 refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.exp_nonneg _)).trans ?_
 rw [mul_add]
 exact add_le_add (hf.le_norm hl j x) (hg.le_norm hl j x)
lemma add (hg:HasDecay a g):HasDecay a (f+g):=
 (add_and_norm hf hg).1
lemma norm_add (hg:HasDecay a g) (k:ℕ):
  decayNorm a k (f+g)≤decayNorm a k f+decayNorm a k g:=
 (add_and_norm hf hg).2 k
section SMul
variable {𝕜:Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
private lemma const_smul_and_norm (c:𝕜):
  HasDecay a (c•f) ∧
  ∀ k,decayNorm a k (c•f) ≤ ‖c‖ * decayNorm a k f:=by
 refine hasDecay_and_norm_le _ (fun k => mul_nonneg (norm_nonneg _) (decayNorm_nonneg ..))
  (fun j => (hf.smooth j).const_smul _) ?_
 intro k l hl j x
 rw [Pi.smul_apply,iteratedDeriv_const_smul (hf.contDiffAt j x l),norm_smul,mul_left_comm]
 exact mul_le_mul_of_nonneg_left (hf.le_norm hl j x) (norm_nonneg _)
lemma const_smul (c:𝕜):HasDecay a (c•f):=
 (const_smul_and_norm hf c).1
lemma norm_const_smul (c:𝕜) (k:ℕ):
  decayNorm a k (c•f) ≤ ‖c‖ * decayNorm a k f:=
 (const_smul_and_norm hf c).2 k
end SMul
lemma neg:HasDecay a (-f):=by
 simpa using hf.const_smul (-1:ℝ)
lemma norm_neg (k:ℕ):decayNorm a k (-f)≤decayNorm a k f:=by
 simpa using hf.norm_const_smul (-1:ℝ) k
lemma sub (hg:HasDecay a g):HasDecay a (f-g):=by
 rw [sub_eq_add_neg]
 exact hf.add hg.neg
lemma norm_sub (hg:HasDecay a g) (k:ℕ):
  decayNorm a k (f-g)≤decayNorm a k f+decayNorm a k g:=by
 rw [sub_eq_add_neg]
 exact (hf.norm_add hg.neg k).trans (add_le_add le_rfl (hg.norm_neg k))
private lemma reflect_and_norm:
  HasDecay a (fun j x => f j (-x)) ∧
  ∀ k,decayNorm a k (fun j x => f j (-x))≤decayNorm a k f:=by
 refine hasDecay_and_norm_le _ (fun k => decayNorm_nonneg ..)
  (fun j => (hf.smooth j).comp contDiff_id.neg) ?_
 intro k l hl j x
 rw [iteratedDeriv_comp_neg,norm_smul]
 simpa using hf.le_norm hl j (-x)
lemma reflect:HasDecay a (fun j x => f j (-x)):=
 (reflect_and_norm hf).1
lemma norm_reflect (k:ℕ):
  decayNorm a k (fun j x => f j (-x))≤decayNorm a k f:=
 (reflect_and_norm hf).2 k
private lemma shift_and_norm (t:ℝ):
  HasDecay a (fun j x => f j (x-t)) ∧
  ∀ k,decayNorm a k (fun j x => f j (x-t))≤Real.exp (|a| * |t|)*decayNorm a k f:=by
 refine hasDecay_and_norm_le _ (fun k => mul_nonneg (Real.exp_nonneg _) (decayNorm_nonneg ..))
  (fun j => (hf.smooth j).comp (contDiff_id.sub contDiff_const)) ?_
 intro k l hl j x
 rw [iteratedDeriv_comp_sub_const]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.le_norm hl j (x-t)) (Real.exp_nonneg _))
 rw [← mul_assoc, ← Real.exp_add]
 refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
 rw [← sub_le_iff_le_add, ← mul_sub]
 refine (le_abs_self _).trans ?_
 rw [abs_mul]
 apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
 simpa using abs_abs_sub_abs_le_abs_sub x (x-t)
lemma shift (t:ℝ):HasDecay a (fun j x => f j (x-t)):=
 (shift_and_norm hf t).1
lemma norm_shift (t:ℝ) (k:ℕ):
  decayNorm a k (fun j x => f j (x-t))≤Real.exp (|a| * |t|)*decayNorm a k f:=
 (shift_and_norm hf t).2 k
private lemma deriv_and_norm:
  HasDecay a (fun j => decayDerivative (f j)) ∧
  ∀ k,decayNorm a k (fun j => decayDerivative (f j))≤decayNorm a (k+1) f:=by
 refine hasDecay_and_norm_le _ (fun k => decayNorm_nonneg ..)
  (fun j => (contDiff_infty_iff_deriv.mp (hf.smooth j)).2) ?_
 intro k l hl j x
 rw [← iteratedDeriv_succ']
 exact hf.le_norm (Nat.succ_le_succ hl) j x
lemma deriv:HasDecay a (fun j => decayDerivative (f j)):=
 (deriv_and_norm hf).1
lemma norm_deriv (k:ℕ):
  decayNorm a k (fun j => decayDerivative (f j))≤decayNorm a (k+1) f:=
 (deriv_and_norm hf).2 k
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
private lemma clm_and_norm (T:E →L[ℝ] F):
  HasDecay a (fun j x => T (f j x)) ∧
  ∀ k,decayNorm a k (fun j x => T (f j x)) ≤ ‖T‖ * decayNorm a k f:=by
 refine hasDecay_and_norm_le _ (fun k => mul_nonneg (norm_nonneg _) (decayNorm_nonneg ..))
  (fun j => T.contDiff.comp (hf.smooth j)) ?_
 intro k l hl j x
 have h:iteratedDeriv l (T∘f j) x=T (iteratedDeriv l (f j) x):=by
  rw [iteratedDeriv_eq_iteratedFDeriv,
   T.iteratedFDeriv_comp_left (hf.contDiffAt _ _ _) le_rfl,
   iteratedDeriv_eq_iteratedFDeriv]
  rfl
 change _ * ‖iteratedDeriv l (T∘f j) x‖ ≤ _
 rw [h]
 refine (mul_le_mul_of_nonneg_left (T.le_opNorm _) (Real.exp_nonneg _)).trans ?_
 rw [mul_left_comm]
 exact mul_le_mul_of_nonneg_left (hf.le_norm hl j x) (norm_nonneg _)
lemma clm (T:E →L[ℝ] F):HasDecay a (fun j x => T (f j x)):=
 (clm_and_norm hf T).1
lemma norm_clm (T:E →L[ℝ] F) (k:ℕ):
  decayNorm a k (fun j x => T (f j x)) ≤ ‖T‖ * decayNorm a k f:=
 (clm_and_norm hf T).2 k
end HasDecay
section Smul
variable {𝕜:Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
lemma iteratedDeriv_smul_le [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
  {u:ℝ → 𝕜} {v:ℝ → E} {x A B:ℝ}
  (hu:ContDiff ℝ ∞ u) (hv:ContDiff ℝ ∞ v)
  (hA : ∀ i≤k, ‖iteratedDeriv i u x‖ ≤ A)
  (hB : ∀ i≤k, ‖iteratedDeriv i v x‖ ≤ B) (hl:l≤k):
  ‖iteratedDeriv l (fun x => u x•v x) x‖ ≤ 2^k*A*B:=by
 have h:=norm_iteratedFDeriv_smul_le hu hv x (n:=l) (WithTop.coe_le_coe.mpr le_top)
 simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
 have hA':=(norm_nonneg _).trans (hA k le_rfl)
 have hB':=(norm_nonneg _).trans (hB k le_rfl)
 refine h.trans ?_
 calc
  _ ≤ ∑ i∈Finset.range (l+1),(l.choose i:ℝ)*A*B:=by
   apply Finset.sum_le_sum
   intro i hi
   rw [Finset.mem_range] at hi
   gcongr
   · apply hA; omega
   · apply hB; omega
  _=2^l*A*B:=by
   rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,Nat.sum_range_choose]
   simp
  _≤_:=by gcongr; norm_num
namespace HasDecay
section
variable [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {u:J → ℝ → 𝕜}
private lemma smul_and_norm (hu:HasDecay a u) (hf:HasDecay b f):
  HasDecay (a+b) (fun j x => u j x•f j x) ∧
  ∀ k,decayNorm (a+b) k (fun j x => u j x•f j x) ≤
   2^k*decayNorm a k u*decayNorm b k f:=by
 refine hasDecay_and_norm_le _ (fun k => mul_nonneg
  (mul_nonneg (by positivity) (decayNorm_nonneg ..)) (decayNorm_nonneg ..))
  (fun j => (hu.smooth j).smul (hf.smooth j)) ?_
 intro k l hl j x
 refine (mul_le_mul_of_nonneg_left (iteratedDeriv_smul_le (hu.smooth j) (hf.smooth j)
  (fun i hi => hu.iteratedDeriv_le hi j x) (fun i hi => hf.iteratedDeriv_le hi j x) hl)
  (Real.exp_nonneg _)).trans (le_of_eq ?_)
 rw [add_mul,Real.exp_add,neg_mul,neg_mul,Real.exp_neg,Real.exp_neg]
 field_simp
lemma smul (hu:HasDecay a u) (hf:HasDecay b f):HasDecay (a+b) (fun j x => u j x•f j x):=
 (smul_and_norm hu hf).1
lemma norm_smul (hu:HasDecay a u) (hf:HasDecay b f) (k:ℕ):
  decayNorm (a+b) k (fun j x => u j x•f j x)≤2^k*decayNorm a k u*decayNorm b k f:=
 (smul_and_norm hu hf).2 k
end
variable {u v:J → ℝ → 𝕜}
lemma mul (hu:HasDecay a u) (hv:HasDecay b v):HasDecay (a+b) (u*v):=
 hu.smul hv
lemma norm_mul (hu:HasDecay a u) (hv:HasDecay b v) (k:ℕ):
  decayNorm (a+b) k (u*v)≤2^k*decayNorm a k u*decayNorm b k v:=
 hu.norm_smul hv k
end HasDecay
end Smul
lemma HasDecay.zero:HasDecay a (0:J → ℝ → E):=
 ⟨fun _ => contDiff_const,fun _ => ⟨0,by simp⟩⟩
@[simp] lemma decayNorm_zero (a:ℝ) (k:ℕ):decayNorm a k (0:J → ℝ → E)=0:=
 le_antisymm (decayNorm_le le_rfl (by simp)) (decayNorm_nonneg ..)
namespace HasDecay
variable {ι:Type*} {s:Finset ι} {u:ι → J → ℝ → E}
lemma sum (hu : ∀ i∈s,HasDecay a (u i)):HasDecay a (∑ i∈s,u i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using zero
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi]
   exact (hu i (by simp)).add (ih fun j hj => hu j (by simp [hj]))
end HasDecay
namespace HasDecay
lemma of_finite_range (hfin:(Set.range f).Finite)
  (h : ∀ j,HasDecay a (fun _:Unit => f j)):HasDecay a f:=by
 refine ⟨fun j => (h j).smooth (),fun k => ?_⟩
 obtain ⟨C,hC⟩:=(hfin.image (fun g => decayNorm a k (fun _:Unit => g))).exists_le
 exact ⟨C,fun j x => ((h j).le_norm le_rfl () x).trans (hC _ ⟨_,⟨j,rfl⟩,rfl⟩)⟩
lemma of_compact (hfin:(Set.range f).Finite) (hs : ∀ j,ContDiff ℝ ∞ (f j))
  (hc : ∀ j,HasCompactSupport (f j)):HasDecay a f:=by
 refine of_finite_range hfin (fun j => ⟨fun _ => hs j,fun k => ?_⟩)
 have h:HasCompactSupport (iteratedDeriv k (f j)):=by
  induction k with
  | zero => simpa using hc j
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
 have h':HasCompactSupport
   ((fun x => Real.exp (a * |x|))*(fun x => ‖iteratedDeriv k (f j) x‖)):=
  h.norm.mul_left
 obtain ⟨C,hC⟩:=h'.exists_bound_of_continuous
  (Continuous.mul (by fun_prop) (((hs j).continuous_iteratedDeriv k
   (WithTop.coe_le_coe.mpr le_top)).norm))
 exact ⟨C,fun _ x => (le_abs_self _).trans (hC x)⟩
private lemma weight_and_norm (hf:HasDecay a f) {M:ℝ} (hM:0≤M)
  (h : ∀ j x,f j x≠0 → Real.exp ((b-a) * |x|)≤M):
  HasDecay b f ∧
  ∀ k,decayNorm b k f≤M*decayNorm a k f:=by
 refine hasDecay_and_norm_le _ (fun k => mul_nonneg hM (decayNorm_nonneg ..))
  hf.smooth ?_
 intro k l hl j x
 by_cases hx:Real.exp ((b-a) * |x|)≤M
 · refine le_trans ?_ (mul_le_mul hx (hf.le_norm hl j x) (by positivity) hM)
   rw [← mul_assoc, ← Real.exp_add,sub_mul,sub_add_cancel]
 · have he:Filter.EventuallyEq (nhds x) (f j) 0:=by
    have hc:Continuous (fun y => Real.exp ((b-a) * |y|)):=by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))] with y hy
    exact not_ne_iff.mp fun hy' => not_le_of_gt hy (h _ _ hy')
   rw [he.iteratedDeriv_eq l,iteratedDeriv_const_zero,norm_zero,mul_zero]
   exact mul_nonneg hM (decayNorm_nonneg ..)
lemma norm_weight (hf:HasDecay a f) {M:ℝ} (hM:0≤M)
  (h : ∀ j x,f j x≠0 → Real.exp ((b-a) * |x|)≤M) (k:ℕ):
  decayNorm b k f≤M*decayNorm a k f:=
 (weight_and_norm hf hM h).2 k
end HasDecay
end CurveBSD.BSD.P1
end
section
open scoped ContDiff
namespace CurveBSD.BSD.P1
open MeasureTheory Set
variable {J E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a:ℝ}
namespace HasDecay
private lemma exp_and_norm (a:ℝ):
  HasDecay (-|a|) (fun _:J => fun x => Real.exp (a*x)) ∧
  ∀ k,decayNorm (-|a|) k (fun _:J => fun x => Real.exp (a*x)) ≤
   (1 + |a|)^k:=by
 refine hasDecay_and_norm_le _ (fun k => by positivity)
  (fun _ => by fun_prop) ?_
 intro k l hl j x
 rw [iteratedDeriv_exp_const_mul,Real.norm_eq_abs,abs_mul,abs_pow,
  abs_of_pos (Real.exp_pos _),mul_left_comm, ← Real.exp_add]
 refine (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.exp_le_one_iff.mpr ?_)).trans ?_
 · rw [neg_mul,add_comm, ← sub_eq_add_neg,sub_nonpos, ← abs_mul]
   exact le_abs_self _
 · exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hl)
lemma exp (a:ℝ):
  HasDecay (-|a|) (fun _:J => fun x => Real.exp (a*x)):=
 (exp_and_norm a).1
lemma norm_exp (a:ℝ) (k:ℕ):
  decayNorm (-|a|) k (fun _:J => fun x => Real.exp (a*x)) ≤
   (1 + |a|)^k:=
 (exp_and_norm a).2 k
end HasDecay
def sech (a x:ℝ):ℝ:=(Real.cosh (a*x))⁻¹
lemma sech_pos (a x:ℝ):0<sech a x:=inv_pos.mpr (Real.cosh_pos _)
lemma exp_mul_sech_le (a x:ℝ):Real.exp (a * |x|)*sech a x≤2:=by
 rw [sech, ← div_eq_mul_inv,div_le_iff₀ (Real.cosh_pos _), ← Real.cosh_abs,Real.cosh_eq]
 have h:a * |x| ≤ |a*x| := by rw [abs_mul]; gcongr; exact le_abs_self _
 linarith [Real.exp_le_exp.mpr h,Real.exp_pos (-|a*x|)]
lemma exp_le_sech (ha : 0 ≤ a) (x : ℝ) : Real.exp (-a * |x|) ≤ sech a x := by
 rw [sech,neg_mul,Real.exp_neg,inv_le_inv₀ (Real.exp_pos _) (Real.cosh_pos _),
  ← Real.cosh_abs,abs_mul,abs_of_nonneg ha,Real.cosh_eq]
 have h:=Real.exp_le_exp.mpr (neg_le_self (mul_nonneg ha (abs_nonneg x)))
 linarith
private lemma tanh_deriv (a x:ℝ):
  HasDerivAt (fun y => Real.tanh (a*y)) (a*(1-Real.tanh (a*x)^2)) x:=by
 have h:=(hasDerivAt_id' x).const_mul a
 have hx:=(Real.cosh_pos (a*x)).ne'
 simp_rw [Real.tanh_eq_sinh_div_cosh]
 convert! h.sinh.div h.cosh hx using 1
 field_simp
private lemma sech_deriv (a x:ℝ):
  HasDerivAt (sech a) (sech a x*(-a*Real.tanh (a*x))) x:=by
 have h:=(hasDerivAt_id' x).const_mul a
 have hx:=(Real.cosh_pos (a*x)).ne'
 unfold sech
 rw [Real.tanh_eq_sinh_div_cosh]
 convert! h.cosh.inv hx using 1
 field_simp
private lemma sech_iterated (a:ℝ) (k:ℕ):
  ∃ p:ℝ → ℝ,ContDiff ℝ ∞ p ∧
   iteratedDeriv k (sech a)=fun x => sech a x*p (Real.tanh (a*x)):=by
 induction k with
 | zero => exact ⟨fun _ => 1,contDiff_const,by simp⟩
 | succ k ih =>
   obtain ⟨p,hp,he⟩:=ih
   obtain ⟨hd,hd'⟩:=contDiff_infty_iff_deriv.mp hp
   refine ⟨fun y => -a*y*p y+deriv p y*(a*(1-y^2)),by fun_prop, ?_⟩
   rw [iteratedDeriv_succ,he]
   ext x
   have h:=(sech_deriv a x).mul ((hd _).hasDerivAt.comp x (tanh_deriv a x))
   refine h.deriv.trans ?_
   dsimp
   ring
lemma hasDecay_sech (a:ℝ):HasDecay a (fun _:J => sech a):=by
 constructor
 · intro j
   exact (contDiff_const.mul contDiff_id).cosh.inv fun x => (Real.cosh_pos _).ne'
 intro k
 obtain ⟨p,hp,he⟩:=sech_iterated a k
 obtain ⟨C,hC⟩:=(isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
  hp.continuous.continuousOn
 refine ⟨2*C,fun j x => ?_⟩
 rw [he,norm_mul,Real.norm_of_nonneg (sech_pos _ _).le, ← mul_assoc]
 exact mul_le_mul (exp_mul_sech_le a x)
  (hC _ (abs_le.mp (Real.abs_tanh_lt_one _).le)) (norm_nonneg _) (by norm_num)
private lemma exp_abs_left (a:ℝ):
  EqOn (fun x => Real.exp (-a * |x|)) (fun x => Real.exp (a*x)) (Iic 0):=
 fun _ hx => by simp [abs_of_nonpos (mem_Iic.mp hx)]
private lemma exp_abs_right (a:ℝ):
  EqOn (fun x => Real.exp (-a * |x|)) (fun x => Real.exp (-a*x)) (Ioi 0):=
 fun _ hx => by simp [abs_of_pos (mem_Ioi.mp hx)]
lemma integrable_exp_neg_abs (ha:0<a):Integrable (fun x => Real.exp (-a * |x|)):=by
 have hl:=(integrableOn_exp_mul_Iic ha 0).congr_fun (exp_abs_left a).symm measurableSet_Iic
 have hr:=(integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun
  (exp_abs_right a).symm measurableSet_Ioi
 simpa using hl.union hr
lemma integral_exp_neg_abs (ha:0<a) : ∫ x,Real.exp (-a * |x|)=2/a:=by
 rw [← integral_add_compl (s:=Iic 0) measurableSet_Iic (integrable_exp_neg_abs ha),
  compl_Iic,setIntegral_congr_fun measurableSet_Iic (exp_abs_left a),
  setIntegral_congr_fun measurableSet_Ioi (exp_abs_right a),
  integral_exp_mul_Iic ha,integral_exp_mul_Ioi (neg_neg_of_pos ha)]
 simp
 ring
namespace HasDecay
variable {f:J → ℝ → E}
lemma integrable (hf:HasDecay a f) (ha:0<a) (j:J):Integrable (f j):=
 ((integrable_exp_neg_abs ha).const_mul (decayNorm a 0 f)).mono'
  (hf.smooth j).continuous.aestronglyMeasurable (.of_forall (hf.apply_le j))
lemma integral_norm_le (hf:HasDecay a f) (ha:0<a) (j:J):
  (∫ x, ‖f j x‖)≤decayNorm a 0 f*(2/a):=by
 rw [← integral_exp_neg_abs ha, ← integral_const_mul]
 exact integral_mono (hf.integrable ha j).norm ((integrable_exp_neg_abs ha).const_mul _)
  (hf.apply_le j)
lemma ofReal {f:J → ℝ → ℝ} (hf:HasDecay a f):
  HasDecay a (fun j x => (f j x:ℂ)):=
 hf.clm Complex.ofRealCLM
lemma norm_ofReal {f:J → ℝ → ℝ} (hf:HasDecay a f) (k:ℕ):
  decayNorm a k (fun j x => (f j x:ℂ))≤decayNorm a k f:=by
 simpa using hf.norm_clm Complex.ofRealCLM k
lemma re {f:J → ℝ → ℂ} (hf:HasDecay a f):
  HasDecay a (fun j x => (f j x).re):=
 hf.clm Complex.reCLM
lemma norm_re {f:J → ℝ → ℂ} (hf:HasDecay a f) (k:ℕ):
  decayNorm a k (fun j x => (f j x).re)≤decayNorm a k f:=by
 simpa using hf.norm_clm Complex.reCLM k
end HasDecay
end CurveBSD.BSD.P1
end
section
open Filter
private noncomputable abbrev laplaceDerivative {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:ℝ → E):=deriv f
private alias laplaceNormNeg:=norm_neg
private alias laplaceNormMul:=norm_mul
namespace CurveBSD.BSD.P1
open Filter Topology MeasureTheory
variable {J:Type*} {a:ℝ}
namespace HasDecay
variable {f g:J → ℝ → ℂ} {z:ℂ}
variable (hf:HasDecay a f)
include hf
lemma laplace_kernel_le {b:ℝ} (hz : |z.re| ≤ b) (j:J) (x:ℝ):
  ‖Complex.exp (z*x)*f j x‖ ≤ decayNorm a 0 f*Real.exp (-(a-b) * |x|):=by
 rw [laplace_kernel_norm]
 refine (mul_le_mul_of_nonneg_left (hf.apply_le j x) (Real.exp_pos _).le).trans ?_
 rw [mul_left_comm, ← Real.exp_add]
 refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (decayNorm_nonneg ..)
 have:=calc
  z.re*x ≤ |z.re| * |x| := by rw [← abs_mul]; exact le_abs_self _
  _≤b * |x| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
 linarith
lemma laplaceAt (hz : |z.re| < a) (j:J):LaplaceAt (f j) z:=by
 filter_upwards [Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hz)]
  with w hw
 exact ((integrable_exp_neg_abs (sub_pos.mpr hw)).const_mul _).mono'
  ((by fun_prop:Continuous _).mul (hf.smooth j).continuous).aestronglyMeasurable
  (.of_forall (hf.laplace_kernel_le le_rfl j))
lemma norm_laplace {b:ℝ} (hb:b<a) (hz : |z.re| ≤ b) (j:J):
  ‖laplace (f j) z‖ ≤ (2/(a-b))*decayNorm a 0 f:=by
 refine (norm_integral_le_of_norm_le
  ((integrable_exp_neg_abs (sub_pos.mpr hb)).const_mul _)
  (.of_forall (hf.laplace_kernel_le hz j))).trans_eq ?_
 rw [integral_const_mul,integral_exp_neg_abs (sub_pos.mpr hb),mul_comm]
lemma laplace_deriv (hz : |z.re| < a) (j:J):
  laplace (laplaceDerivative (f j)) z = -(z*laplace (f j) z):=by
 let u (x:ℝ):=Complex.exp (z*x)
 have hu (x:ℝ):HasDerivAt u (z*u x) x:=by
  simpa [u,mul_comm z (Complex.exp _)] using
   ((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul z).cexp
 have hi:=(hf.laplaceAt hz j).integrable
 unfold laplace
 rw [integral_mul_deriv_eq_deriv_mul_of_integrable (u':=fun x => z*u x)
  (fun x _ => hu x) (fun x _ => ((hf.smooth j).differentiable
   (by simp) x).hasDerivAt)
  (hf.deriv.laplaceAt hz j).integrable _ hi]
 · simp [mul_assoc,integral_const_mul,u]
 · change Integrable (fun x => z*u x*f j x)
   simpa [mul_assoc] using hi.const_mul z
lemma laplace_rapid {b:ℝ} (hb:b<a) (hz : |z.re| ≤ b) (k:ℕ) (j:J):
  (2 + ‖z‖)^k * ‖laplace (f j) z‖ ≤ (2/(a-b))*3^k*decayNorm a k f:=by
 induction k generalizing f with
 | zero => simpa using hf.norm_laplace hb hz j
 | succ k ih =>
   have hd:=ih hf.deriv
   rw [hf.laplace_deriv (hz.trans_lt hb),laplaceNormNeg,laplaceNormMul] at hd
   have hpos:0≤2/(a-b)*3^k:=by have:=sub_pos.mpr hb; positivity
   have h₁:=hd.trans (mul_le_mul_of_nonneg_left (hf.norm_deriv k) hpos)
   have h₂:=(ih hf).trans (mul_le_mul_of_nonneg_left
    (hf.monotone_norm (Nat.le_succ k)) hpos)
   rw [pow_succ,pow_succ]
   linarith
lemma norm_laplace_jet (ha:0<a) (hz:z.re=0) (k:ℕ) (j:J):
  ‖iteratedDeriv k (laplace (f j)) z‖ ≤
   decayNorm a 0 f * ∫ x:ℝ, |x| ^ k*Real.exp (-a * |x|):=by
 have hi:Integrable (fun x:ℝ => |x| ^ k*Real.exp (-a * |x|)):=by
  have hk:=((hasDecay_sech a).ofReal.laplaceAt (z:=0) (by simpa) ()).integrable_moment k
  refine hk.norm.mono' (by fun_prop) (.of_forall fun x => ?_)
  simpa [laplaceNormMul,abs_of_pos (sech_pos a x),Real.exp_pos] using
   mul_le_mul_of_nonneg_left (exp_le_sech ha.le x) (pow_nonneg (abs_nonneg _) k)
 rw [(hf.laplaceAt (by simpa [hz]) j).iterated_eq, ← integral_const_mul]
 refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun x => ?_)
 rw [mul_assoc,laplaceNormMul,norm_pow,laplace_kernel_norm,hz,zero_mul,
  Real.exp_zero,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm (decayNorm ..)]
 exact mul_le_mul_of_nonneg_left (hf.apply_le j x) (by positivity)
lemma laplace_jet_add (hg:HasDecay a g) (hz : |z.re| < a) (k:ℕ) (j:J):
  iteratedDeriv k (laplace ((f+g) j)) z =
   iteratedDeriv k (laplace (f j)) z+iteratedDeriv k (laplace (g j)) z:=
 (hf.laplaceAt hz j).iterated_add (hg.laplaceAt hz j) k
lemma laplace_jet_sub (hg:HasDecay a g) (hz : |z.re| < a) (k:ℕ) (j:J):
  iteratedDeriv k (laplace ((f-g) j)) z =
   iteratedDeriv k (laplace (f j)) z-iteratedDeriv k (laplace (g j)) z:=by
 rw [eq_sub_iff_add_eq, ← (hf.sub hg).laplace_jet_add hg hz,sub_add_cancel]
end HasDecay
variable {ι E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
structure DecayLimit (a:ℝ) (u:ι → J → ℝ → E) (l:Filter ι) (f:J → ℝ → E):
  Prop where
 term (i:ι):HasDecay a (u i)
 decay:HasDecay a f
 tends (k:ℕ):Tendsto (fun i => decayNorm a k (f-u i)) l (𝓝 0)
namespace DecayLimit
variable {u v:ι → J → ℝ → E} {l:Filter ι} {f g:J → ℝ → E}
lemma comp {ι':Type*} {l':Filter ι'} {φ:ι' → ι}
  (h:DecayLimit a u l f) (hφ:Tendsto φ l' l):
  DecayLimit a (fun i => u (φ i)) l' f:=
 ⟨fun _ => h.term _,h.decay,fun k => (h.tends k).comp hφ⟩
lemma const (h:HasDecay a f):DecayLimit a (fun _ => f) l f:=
 ⟨fun _ => h,h,by simp; exact tendsto_const_nhds⟩
lemma mono (h:DecayLimit a u l f) {b:ℝ} (hb:b≤a):
  DecayLimit b u l f:=
 ⟨fun i => (h.term i).mono hb,h.decay.mono hb,fun k =>
  squeeze_zero (fun _ => decayNorm_nonneg ..)
   (fun i => (h.decay.sub (h.term i)).norm_mono hb k) (h.tends k)⟩
lemma add (h:DecayLimit a u l f) (hv:DecayLimit a v l g):
  DecayLimit a (fun i => u i+v i) l (f+g):=by
 refine ⟨fun i => (h.term i).add (hv.term i),h.decay.add hv.decay,fun k => ?_⟩
 have ht:=(h.tends k).add (hv.tends k)
 rw [add_zero] at ht
 refine squeeze_zero (fun _ => decayNorm_nonneg ..) (fun i => ?_) ht
 rw [add_sub_add_comm]
 exact (h.decay.sub (h.term i)).norm_add (hv.decay.sub (hv.term i)) k
lemma zero (h : ∀ i,HasDecay a (u i))
  (ht : ∀ k,Tendsto (fun i => decayNorm a k (u i)) l (𝓝 0)):
  DecayLimit a u l 0:=by
 refine ⟨h,.zero,fun k => squeeze_zero (fun _ => decayNorm_nonneg ..) (fun i => ?_) (ht k)⟩
 rw [zero_sub]
 exact (h i).norm_neg k
lemma clm {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (h:DecayLimit a u l f) (T:E →L[ℝ] F):
  DecayLimit a (fun i j x => T (u i j x)) l (fun j x => T (f j x)):=by
 refine ⟨fun i => (h.term i).clm T,h.decay.clm T,fun k => ?_⟩
 have ht:=(h.tends k).const_mul ‖T‖
 rw [mul_zero] at ht
 refine squeeze_zero (fun _ => decayNorm_nonneg ..) (fun i => ?_) ht
 change decayNorm a k (fun j x => T (f j x)-T (u i j x))≤_
 simpa using (h.decay.sub (h.term i)).norm_clm T k
lemma ofReal {u:ι → J → ℝ → ℝ} {f:J → ℝ → ℝ} (h:DecayLimit a u l f):
  DecayLimit a (fun i j x => (u i j x:ℂ)) l (fun j x => (f j x:ℂ)):=
 h.clm Complex.ofRealCLM
lemma laplace_jet {u:ι → J → ℝ → ℂ} {f:J → ℝ → ℂ} (h:DecayLimit a u l f)
  (ha:0<a) {z:ℂ} (hz:z.re=0) (k:ℕ) (j:J):
  Tendsto (fun i => iteratedDeriv k (laplace (u i j)) z) l
   (𝓝 (iteratedDeriv k (laplace (f j)) z)):=by
 rw [tendsto_iff_dist_tendsto_zero]
 have ht:=(h.tends 0).mul_const (∫ x:ℝ, |x| ^ k*Real.exp (-a * |x|))
 rw [zero_mul] at ht
 refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
 rw [dist_comm,dist_eq_norm, ← h.decay.laplace_jet_sub (h.term i) (by simpa [hz])]
 exact (h.decay.sub (h.term i)).norm_laplace_jet ha hz k j
end DecayLimit
structure DecaySeries (a:ℝ) (u:ι → J → ℝ → E):Prop where
 nonneg:0≤a
 term (i:ι):HasDecay a (u i)
 summable_norm (k:ℕ):Summable (fun i => decayNorm a k (u i))
namespace DecaySeries
variable {u:ι → J → ℝ → E} (h:DecaySeries a u)
include h
lemma subtype (p:ι → Prop):DecaySeries a (fun i:Subtype p => u i):=
 ⟨h.nonneg,fun i => h.term i,fun k => (h.summable_norm k).subtype p⟩
private lemma bound (j:J) (k:ℕ) (i:ι) (x:ℝ):
  ‖iteratedFDeriv ℝ k (u i j) x‖ ≤ decayNorm a k (u i):=by
 rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
 exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
  (mul_nonneg h.nonneg (abs_nonneg x)))).trans ((h.term i).le_norm le_rfl j x)
variable [CompleteSpace E]
lemma summable:Summable u:=
 Pi.summable.mpr (fun j => Pi.summable.mpr
  (fun x => (h.summable_norm 0).of_norm_bounded (fun i => by
   simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_zero]
    using h.bound j 0 i x)))
lemma eval (j:J) (x:ℝ):(∑' i,u i) j x = ∑' i,u i j x:=by
 rw [Pi.tsum_apply h.summable,Pi.tsum_apply (Pi.summable.mp h.summable j)]
private lemma tsum_aux:
  HasDecay a (∑' i,u i) ∧
  ∀ k,decayNorm a k (∑' i,u i) ≤ ∑' i,decayNorm a k (u i):=by
 refine hasDecay_and_norm_le _
  (fun k => tsum_nonneg (fun i => decayNorm_nonneg ..)) ?_ ?_
 · intro j
   rw [funext (h.eval j)]
   exact contDiff_tsum (fun i => (h.term i).smooth j) (fun k _ => h.summable_norm k)
    (fun k i x _ => h.bound j k i x)
 · intro k l hl j x
   rw [funext (h.eval j), ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedFDeriv_tsum_apply (fun i => (h.term i).smooth j) (fun k _ => h.summable_norm k)
     (fun k i x _ => h.bound j k i x) le_top,
    ← le_div_iff₀' (Real.exp_pos _)]
   refine tsum_of_norm_bounded ((h.summable_norm k).hasSum.div_const _) (fun i => ?_)
   rw [le_div_iff₀' (Real.exp_pos _),norm_iteratedFDeriv_eq_norm_iteratedDeriv]
   exact (h.term i).le_norm hl j x
lemma decay:HasDecay a (∑' i,u i):=h.tsum_aux.1
lemma norm (k:ℕ):decayNorm a k (∑' i,u i) ≤ ∑' i,decayNorm a k (u i):=
 h.tsum_aux.2 k
lemma limit:
  DecayLimit a (fun s:Finset ι => ∑ i∈s,u i) atTop (∑' i,u i) where
 term s:=HasDecay.sum (fun i _ => h.term i)
 decay:=h.decay
 tends k:=squeeze_zero (fun _ => decayNorm_nonneg ..)
  (fun s => by
   rw [← h.summable.sum_add_tsum_compl (s:=s),add_sub_cancel_left]
   exact (h.subtype _).norm k)
  (tendsto_tsum_compl_atTop_zero (fun i => decayNorm a k (u i)))
end DecaySeries
lemma HasDecay.laplace_jet_sum {u:ι → J → ℝ → ℂ}
  (hu : ∀ i,HasDecay a (u i)) (s:Finset ι) {z:ℂ} (hz : |z.re| < a) (k:ℕ) (j:J):
  iteratedDeriv k (laplace ((∑ i∈s,u i) j)) z =
   ∑ i∈s,iteratedDeriv k (laplace (u i j)) z:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi,
    (hu i).laplace_jet_add (HasDecay.sum (fun i _ => hu i)) hz,ih]
lemma DecaySeries.laplace_jet {u:ι → J → ℝ → ℂ} (h:DecaySeries a u)
  (ha:0<a) {z:ℂ} (hz:z.re=0) (k:ℕ) (j:J):
  HasSum (fun i => iteratedDeriv k (laplace (u i j)) z)
   (iteratedDeriv k (laplace ((∑' i,u i) j)) z):=
 (h.limit.laplace_jet ha hz k j).congr
  (fun s => HasDecay.laplace_jet_sum h.term s (by simpa [hz]) k j)
lemma DecaySeries.seq {u:ℕ → J → ℝ → E} [CompleteSpace E] (h:DecaySeries a u):
  DecayLimit a (fun n => ∑ i∈Finset.range n,u i) atTop (∑' i,u i):=
 h.limit.comp tendsto_finset_range
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
open scoped PowerSeries
def SeriesAtLevel (s:Qbar⟦X⟧) (F:Level):Prop:=
 ∀ n,PowerSeries.coeff n s∈F.toIntermediateField
def SeriesGrowth (s:Qbar⟦X⟧):Prop:=
 ∃ p:Pole,p.IsPin∧0≤p ∧
  ∀ (v:AbsPlace) (n:ℕ),v.abs (PowerSeries.coeff n s)≤Real.exp ((n+1)*p (.inl v))
namespace Pencil
def AtLevel (P:Pencil) (F:Level):Prop:=
 ∀ g h m,P.table g h m∈F.toIntermediateField
structure GoodPoint (P:Pencil) (x:P.Point) (F:Level):Prop where
 tX:SeriesAtLevel (P.tX x) F
 tY:SeriesAtLevel (P.tY x) F
 tGen : ∀ g,SeriesAtLevel (P.tGen x g) F
class IsArith (P:Pencil):Prop where
 goodPoint (x:P.Point) : ∃ F,P.GoodPoint x F
 growth_tX (x:P.Point):SeriesGrowth (P.tX x)
 growth_tY (x:P.Point):SeriesGrowth (P.tY x)
 growth_tGen (x:P.Point) (g:P.Gen):SeriesGrowth (P.tGen x g)
end Pencil
inductive Marker {ι:Type} (P:ι → Pencil) where
 | pin (d:Pole)
 | jet (i:ι) (x:(P i).Point)
namespace Marker
variable {ι κ:Type} {P:ι → Pencil} {Q:κ → Pencil}
def Valid:Marker P → Prop
 | pin d => d.IsPin∧0<d
 | jet .. => True
def AtLevel (m:Marker P) (F:Level):Prop:=
 match m with
 | pin d => d.IsPin∧0<d → d.AtLevel F
 | jet i x => (P i).GoodPoint x F
def map (f:ι → κ) (h : ∀ i,P i=Q (f i)):Marker P → Marker Q
 | pin d => pin d
 | jet i x => jet (f i) (h i ▸ x)
end Marker
variable {P:Pencil} {x:P.Point} {F L:Level}
lemma SeriesAtLevel.mono {s:Qbar⟦X⟧} (hs:SeriesAtLevel s F) (h:F≤L):
  SeriesAtLevel s L:=
 fun n => h (hs n)
lemma eventually_finsupp_level {α:Type*} (s:α →₀ Qbar):
  ∀ᶠ F:Level in atTop, ∀ a,s a∈F.toIntermediateField:=by
 have : ∀ᶠ F:Level in atTop, ∀ a:s.support,s a∈F.toIntermediateField:=by
  apply eventually_all.mpr
  intro a
  obtain ⟨F,hF⟩:=Level.exists_mem (s a)
  exact (eventually_ge_atTop F).mono (fun _ h => h hF)
 filter_upwards [this] with F h a
 by_cases ha:s a=0
 · rw [ha]; exact zero_mem _
 · exact h ⟨a,Finsupp.mem_support_iff.mpr ha⟩
namespace Pencil
lemma eventually_atLevel (P:Pencil) : ∀ᶠ F in atTop,P.AtLevel F:=
 eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_finsupp_level _
lemma GoodPoint.mono (hx:P.GoodPoint x F) (h:F≤L):P.GoodPoint x L:=
 ⟨hx.tX.mono h,hx.tY.mono h,fun g => (hx.tGen g).mono h⟩
lemma eventually_goodPoint (P:Pencil) [P.IsArith] (x:P.Point):
  ∀ᶠ F in atTop,P.GoodPoint x F:=by
 obtain ⟨F,h⟩:=IsArith.goodPoint x
 exact eventually_atTop.mpr ⟨F,fun _ => h.mono⟩
end Pencil
namespace SeriesAtLevel
variable {s t:Qbar⟦X⟧}
lemma C {a:Qbar} (h:a∈F.toIntermediateField):
  SeriesAtLevel (PowerSeries.C a) F:=by
 intro n
 rw [PowerSeries.coeff_C]
 split <;> simp [h]
lemma one:SeriesAtLevel 1 F:=by
 simpa using C (one_mem F.toIntermediateField)
lemma mul (hs:SeriesAtLevel s F) (ht:SeriesAtLevel t F):
  SeriesAtLevel (s*t) F:=by
 intro n
 rw [PowerSeries.coeff_mul]
 exact sum_mem fun _ _ => mul_mem (hs _) (ht _)
lemma pow (hs:SeriesAtLevel s F) (n:ℕ):SeriesAtLevel (s^n) F:=by
 induction n with
 | zero => rw [pow_zero]; exact one
 | succ n ih => rw [pow_succ]; exact ih.mul hs
end SeriesAtLevel
lemma Pencil.GoodPoint.term (hx:P.GoodPoint x F) (m:P.Mon):
  SeriesAtLevel (P.term x m) F:=
 ((hx.tGen _).mul (hx.tX.pow _)).mul (hx.tY.pow _)
end CurveBSD.BSD.P2
end
namespace CurveBSD
open scoped BigOperators
open Finset
namespace BSD.H.Restrict.Geo
open P2 SharedCat
structure Race (D:Type) where
 N:ℕ
 k:ℕ
 T:ℝ
 lam:ℝ
 K:D → ℝ
 spots:ℕ
 center:Fin k → Fin spots → ℝ
variable {k:ℕ} {D:Type}
structure Game (k:ℕ) where
 seats:Fin k → ℕ
 price:(Σₗ b:Fin k,Fin (seats b)) → ℝ
namespace Game
variable (g:Game k)
abbrev Seat:=Σₗ b:Fin k,Fin (g.seats b)
def count (s:g.Seat):ℕ := ⌊((k:ℝ)-1)*g.price s⌋₊
abbrev Bid (s:g.Seat):=Fin (g.count s)
abbrev Candidate:=Σₗ s:g.Seat,g.Bid s
abbrev info (s:g.Seat):=g.price s
structure Slip where
 won:g.Candidate
 play:(s:g.Seat) → Option (g.Bid s)
variable {g}
def Slip.active (x:g.Slip) (s:g.Seat):Prop:=
 (x.play s).map (fun b ↦ (⟨s,b⟩:g.Candidate))=some x.won
end Game
structure Page (g:D → Game k) where
 bin:Fin k
 slip:(i:D) → (g i).Slip
namespace Page
variable {g:D → Game k}
def wins (x:Page g):(i:D) → (g i).Candidate:=
 fun i => (x.slip i).won
def blocks (x:Page g):D → Fin k:=fun i => (x.wins i).1.1
end Page
abbrev Signal (X:Type):=X →₀ ℝ
section
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
def cov (u v:Signal X):ℝ:=
 u.sum (fun x a => a*v.sum (fun y b => b*(size (x⊓y)/size (⊤:X))))
def against [CompleteSpace X] (u:Signal X) (f:Score X):ℝ:=
 u.sum (fun x a => a*((f.restrict x).trace/size (⊤:X)))
end
structure Script (r:Race D) (g:D → Game r.k) (X:Type) where
 cuts:Finset X
 read:Fin r.spots → Signal X
 pilot:Signal X
 probe:(i:D) → (g i).Seat → Signal X
variable {r:Race D} {X:Type}
namespace Script
variable {g:D → Game r.k} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable [CompleteSpace X]
def Q (s:Script r g X) (slope:ℝ) (c:Fin r.spots) (f:Score X):=
 against (s.read c) f/slope
open scoped Classical in
structure OK (s:Script r g X) (x:Page g)
  (f:Fin r.spots → Score X) (slope gain intercept:ℝ):Prop where
 chain:IsChain (· ≤ ·) (s.cuts:Set X)
 read_support (c):(s.read c).support⊆s.cuts
 pilot_support:s.pilot.support⊆s.cuts
 probe_support (i p):(s.probe i p).support⊆s.cuts
 read_pair (b c):
  cov (s.read b) (s.read c)=1 - |r.center x.bin b-r.center x.bin c|
 witness_le (c):1≤against (s.read c) (f c)
 q_mono (c) {u v:Score X} (hu:u.Bounded) (hv:v.Bounded) (h:u≤v):
  s.Q slope c u ≤ s.Q slope c v
 q_shift (c) {u:Score X} (hu:u.Bounded) (a:ℝ):
  s.Q slope c (u.shift a)=s.Q slope c u+a
 q_scale (c) {u:Score X} {a:ℝ} (ha:0≤a):
  s.Q slope c (u.scale a)=a*s.Q slope c u
 pilot_var:cov s.pilot s.pilot≤1
 pilot_read (c):r.T*cov s.pilot (s.read c)=intercept+gain*r.center x.bin c
 probe_var (i p) (hp:p≤(x.wins i).1):
  cov (s.probe i p) (s.probe i p)=2*(g i).info p
 probe_pair {i j:D} {p q}
   (hne:(⟨i,p⟩:Σ i,(g i).Seat)≠⟨j,q⟩):
  cov (s.probe i p) (s.probe j q)=0
 probe_pilot (i p):cov (s.probe i p) s.pilot=0
 probe_read (i p c):
  r.T*cov (s.probe i p) (s.read c) =
   if (x.slip i).active p then 2*(g i).info p else 0
end Script
structure Issue (r:Race D) (X:Type) [CompleteLattice X] where
 g:D → Game r.k
 slope:ℝ
 gain:ℝ
 intercept:ℝ
 Seed:Type
 [seeds:Fintype Seed]
 [nonempty:Nonempty Seed]
 sample:Seed → ((i:D) → (g i).Candidate) → Fin r.k → Fin r.spots → Score X
 script:Seed → Page g → Script r g X
noncomputable instance projection2631L196p1:BsdAux.TypeOf (@Issue.seeds) := @Issue.seeds
noncomputable instance projection2631L196p2:BsdAux.TypeOf (@Issue.nonempty) := @Issue.nonempty
variable [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
structure Approximate (f:Score X) (Accept:Score X → Prop) (δ:ℝ):Prop where
 bounded:f.Bounded
 norm:f.inner f=size (⊤:X)
 approximate : ∃ g,Accept g∧f.d₂ g≤δ
structure Ready (r:Race D) (i:D) (g:Game r.k) (η:ℝ):Prop where
 seats_pos (b):0<g.seats b
 count_pos (b):0<g.count b
 price_lower (b):r.T≤g.price b
 price_upper (b):g.price b≤r.T^2
 total_seats:Fintype.card g.Seat≤r.N^8
 block_rate (b) : |(∑ t,(g.count ⟨b,t⟩:ℝ))-r.K i| ≤ η*r.K i
variable [LinearOrder D] [OrderBot D]
structure Issue.OK (u:Issue r X) (Accept:Score X → Prop) (δ η:ℝ):Prop where
 ready (i):Ready r i (u.g i) η
 slope_pos:0<u.slope
 slope_rate : |r.T*u.slope-r.lam| ≤ η*r.lam
 gain:(r.N:ℝ)^2≤u.gain
 sample (e wins b c):Approximate (u.sample e wins b c) Accept δ
 script (e x):
  (u.script e x).OK x (u.sample e x.wins x.bin) u.slope u.gain u.intercept
 pilot (e x y) (h:x.slip ⊥=y.slip ⊥):
  (u.script e x).pilot=(u.script e y).pilot
 probe (e) (x y:Page u.g) (i p)
   (hx:p≤(x.wins i).1) (hy:p≤(y.wins i).1)
   (hub : i ≠ ⊥ → x.bin = y.bin) (prev : ∀ j < i, x.slip j = y.slip j)
   (play : ∀ q≤p,(x.slip i).play q=(y.slip i).play q):
  (u.script e x).probe i p=(u.script e y).probe i p
structure Issue.Credit (u:Issue r X) (f:Score X)
  (b:Fin r.k → (D → Fin r.k) → ℝ):Prop where
 nonneg (j bl):0≤b j bl
 le_one (j bl):b j bl≤1
 le (x c):𝔼 e,(u.script e x).Q u.slope c f≤b x.bin x.blocks
variable [Fintype D] {Cfg:Type} [Fintype Cfg]
def Certificate (race:Cfg → Race D) (Accept:Cfg → Score X → Prop) (η:ℝ):=
 ∀ δ:ℝ,0<δ → ∀ f:Score X,0≤f → f≤Score.const 1 →
  ∃ (u:(z:Cfg) → Issue (race z) X)
   (b:(z:Cfg) → Fin (race z).k → (D → Fin (race z).k) → ℝ),
   (∀ z,(u z).OK (Accept z) δ η)∧(∀ z,(u z).Credit f (b z)) ∧
   𝔼 z,max ((𝔼 j,𝔼 bl,b z j bl)-f.trace/size (⊤:X)) 0≤η
end BSD.H.Restrict.Geo
end CurveBSD
section
namespace CurveBSD.BSD.P2.Pencil.Special
open Module PowerSeries
open scoped Classical
variable {C:Type*}
def wt (D:C →₀ ℕ):ℕ:=D.sum (fun _ j ↦ j)
@[simp] lemma wt_zero:wt (0:C →₀ ℕ)=0:=Finsupp.sum_zero_index
@[simp] lemma wt_add (D E:C →₀ ℕ):wt (D+E)=wt D+wt E:=
 Finsupp.sum_add_index (by simp) (by simp)
@[simp] lemma wt_single (x:C) (j:ℕ):wt (Finsupp.single x j)=j:=
 Finsupp.sum_single_index rfl
lemma wt_mono:Monotone (@wt C):=by
 intro D E h
 obtain ⟨E',rfl⟩:=exists_add_of_le h
 simp
lemma peel {D:C →₀ ℕ} (h:D≠0):
  ∃ (E:C →₀ ℕ) (x:C),D=E+Finsupp.single x 1:=by
 obtain ⟨x,hx⟩:=Finsupp.support_nonempty_iff.mpr h
 have:1≤D x:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
 obtain ⟨E,hE⟩:=exists_add_of_le (Finsupp.single_le_iff.mpr this)
 exact ⟨E,x,hE.trans (add_comm ..)⟩
lemma peel_induction {p:(C →₀ ℕ) → Prop} (zero:p 0)
  (add : ∀ D x,p D → p (D+Finsupp.single x 1)) (D:C →₀ ℕ):p D:=by
 induction h:wt D using Nat.strong_induction_on generalizing D with
 | _ n ih =>
   by_cases hD:D=0
   · exact hD.symm ▸ zero
   obtain ⟨E,x,rfl⟩:=peel hD
   simp only [wt_add,wt_single] at h
   exact add E x (ih _ (by omega:wt E<n) E rfl)
structure Spire (k:Type*) [Field k] (I:ℕ → Type*) [∀ n,Fintype (I n)] (C:Type*) where
 d:ℕ
 g:ℕ
 pos:0<d
 base:ℕ
 lower (n):n*d+1≤Fintype.card (I n)+g
 hilbert {n}:base≤n → Fintype.card (I n)+g=n*d+1
 exp {n} (c:C):(I n → k) →ₗ[k] k⟦X⟧
 mul {n m}:(I n → k) → (I m → k) → I (n+m) → k
 exp_mul {n m} (c) (s:I n → k) (t:I m → k):
  exp c (mul s t)=exp c s*exp c t
 zeros {n} {s:I n → k}:s≠0 →
  ∃ D:C →₀ ℕ,wt D=n*d ∧ ∀ c,(exp c s).order=D c
 pad (c) (n) : ∃ s:I n → k,(exp c s).order=0
 very:ℕ
 tangent (c) : ∃ s:I very → k,(exp c s).order=1
 separate {c c'}:c≠c' → ∃ s:I very → k,(exp c s).order=0∧1≤(exp c' s).order
namespace Spire
variable {k:Type*} [Field k] {I:ℕ → Type*} [∀ n,Fintype (I n)]
 (S:Spire k I C)
variable {n m:ℕ} {s:I n → k} {t:I m → k} {D E:C →₀ ℕ}
def z (s:I n → k):C →₀ ℕ:=
 if h:s=0 then 0 else (S.zeros h).choose
lemma wt_z (hs:s≠0):wt (S.z s)=n*S.d:=by
 rw [z,dite_eq_right hs]
 exact (S.zeros hs).choose_spec.1
lemma order (hs:s≠0) (c:C):(S.exp c s).order=S.z s c:=by
 rw [z,dite_eq_right hs]
 exact (S.zeros hs).choose_spec.2 c
lemma exp_ne (hs:s≠0) (c:C):S.exp c s≠0:=by
 simp [← order_eq_top,S.order hs]
lemma exp_inj (c:C):Function.Injective (S.exp (n:=n) c):=by
 rw [injective_iff_map_eq_zero]
 exact fun _ e ↦ by_contra fun h ↦ S.exp_ne h c e
lemma mul_ne [Nonempty C] (hs:s≠0) (ht:t≠0):S.mul s t≠0:=by
 intro h
 obtain ⟨c⟩ := ‹Nonempty C›
 have:=mul_ne_zero (S.exp_ne hs c) (S.exp_ne ht c)
 rw [← S.exp_mul,h,map_zero] at this
 exact this rfl
section
variable [Nonempty C]
def mulMap (s:I n → k) (m:ℕ):(I m → k) →ₗ[k] (I (n+m) → k) where
 toFun:=S.mul s
 map_add' x y:=S.exp_inj (Classical.arbitrary C) (by simp [S.exp_mul,mul_add])
 map_smul' a t:=S.exp_inj (Classical.arbitrary C) (by simp [S.exp_mul])
lemma mul_inj (hs:s≠0) (m:ℕ):Function.Injective (S.mulMap s m):=by
 rw [injective_iff_map_eq_zero]
 exact fun t ht ↦ by_contra fun h ↦ S.mul_ne hs h ht
end
def thru (n:ℕ) (D:C →₀ ℕ):Submodule k (I n → k):=
 (LinearMap.pi fun c ↦ (FiberJets.jet k (D c)).comp (S.exp c)).ker
lemma mem:s∈S.thru n D ↔ ∀ c,D c≤(S.exp c s).order:=by
 rw [thru,LinearMap.mem_ker,funext_iff]
 exact forall_congr' (fun _ ↦ FiberJets.jet_eq_zero)
lemma mem_iff (hs:s≠0):s∈S.thru n D ↔ D≤S.z s:=by
 simp only [S.mem,S.order hs,Nat.cast_le]; rfl
lemma thru_zero (n:ℕ):S.thru n 0=⊤:=by ext; simp [S.mem]
lemma thru_anti (n:ℕ):Antitone (S.thru n):=
 fun _ _ h _ hs ↦ S.mem.mpr fun c ↦ (Nat.cast_le.mpr (h c)).trans (S.mem.mp hs c)
lemma thru_mul (hs:s∈S.thru n D) (ht:t∈S.thru m E):
  S.mul s t∈S.thru (n+m) (D+E):=by
 refine S.mem.mpr fun c ↦ ?_
 rw [Finsupp.add_apply,Nat.cast_add,S.exp_mul,order_mul]
 exact add_le_add (S.mem.mp hs c) (S.mem.mp ht c)
def dim (n:ℕ) (D:C →₀ ℕ):=finrank k (S.thru n D)
lemma dim_zero (n:ℕ):S.dim n 0=Fintype.card (I n):=by
 rw [dim,S.thru_zero,finrank_top,finrank_pi]
lemma dim_neg (h:n*S.d<wt D):S.dim n D=0:=by
 have:S.thru n D=⊥:=by
  rw [eq_bot_iff]
  intro s hs
  exact Submodule.mem_bot _ |>.mpr (by_contra fun ne ↦
   h.not_ge ((wt_mono ((S.mem_iff ne).mp hs)).trans (S.wt_z ne).le))
 rw [dim,this,finrank_bot]
lemma fail (hs:s∈S.thru n D) (c:C):
  s∉S.thru n (D+Finsupp.single c 1) ↔ (S.exp c s).order=D c:=by
 constructor
 · intro hne
   refine le_antisymm ?_ (S.mem.mp hs c)
   rw [← ENat.lt_natCast_add_one_iff]
   refine lt_of_not_ge fun he ↦ hne (S.mem.mpr fun x ↦ ?_)
   by_cases h:c=x
   · subst x; simpa using he
   · simpa [h] using S.mem.mp hs x
 · intro e ht
   have:=S.mem.mp ht c
   rw [e,Nat.cast_le,Finsupp.add_apply,Finsupp.single_eq_same] at this; omega
lemma dim_step (n:ℕ) (D:C →₀ ℕ) (c:C):
  S.dim n D≤S.dim n (D+Finsupp.single c 1)+1:=by
 let f:=((coeff (D c)).comp (S.exp c)).domRestrict (S.thru n D)
 have h:f.ker.map (S.thru n D).subtype≤S.thru n (D+Finsupp.single c 1):=by
  rintro _ ⟨s,hs,rfl⟩
  exact by_contra fun he ↦
   (order_eq_nat.mp ((S.fail s.prop c).mp he)).1 (LinearMap.mem_ker.mp hs)
 rw [dim, ← f.finrank_range_add_finrank_ker,add_comm]
 apply add_le_add
 · simpa only [dim,Submodule.finrank_map_subtype_eq] using Submodule.finrank_mono h
 · simpa using Submodule.finrank_le f.range
lemma dim_plus (n:ℕ) (D E:C →₀ ℕ):S.dim n D≤S.dim n (D+E)+wt E:=by
 induction E using peel_induction with
 | zero => simp
 | add E c ih =>
   rw [wt_add,wt_single, ← add_assoc D]
   have:=S.dim_step n (D+E) c
   omega
lemma weak (n:ℕ) (D:C →₀ ℕ):
  n*S.d+1≤S.dim n D+S.g+wt D:=by
 have:=S.dim_plus n 0 D
 rw [S.dim_zero,zero_add] at this
 have:=S.lower n
 omega
lemma upper [Nonempty C] (n:ℕ) (D:C →₀ ℕ):
  S.dim n D≤n*S.d+1-wt D:=by
 let E:=Finsupp.single (Classical.arbitrary C) (n*S.d+1-wt D)
 have hw:wt E=_:=wt_single _ _
 have:=S.dim_plus n D E
 rwa [S.dim_neg (D:=D+E) (by rw [wt_add,hw]; omega),zero_add,hw] at this
def Hits (n:ℕ) (D:C →₀ ℕ) (c:C):Prop:=
 ∃ s∈S.thru n D,(S.exp c s).order=D c
lemma hits_iff (n:ℕ) (D:C →₀ ℕ) (c:C):
  S.Hits n D c ↔ S.dim n (D+Finsupp.single c 1)<S.dim n D:=by
 have ha:=S.thru_anti n (le_self_add (a:=D) (b:=Finsupp.single c 1))
 constructor
 · rintro ⟨s,hs,he⟩
   exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge ha (fun h ↦ (S.fail hs c).mpr he (h hs)))
 · intro h
   obtain ⟨s,hs,he⟩:=SetLike.exists_of_lt
    (lt_of_le_not_ge ha (fun h' ↦ h.not_ge (Submodule.finrank_mono h')))
   exact ⟨s,hs,(S.fail hs c).mp he⟩
lemma hit_mul {c:C} (h:S.Hits n D c) (h':S.Hits m E c):
  S.Hits (n+m) (D+E) c:=by
 obtain ⟨s,hs,he⟩:=h
 obtain ⟨t,ht,he'⟩:=h'
 refine ⟨_,S.thru_mul hs ht, ?_⟩
 rw [S.exp_mul,order_mul,he,he',Finsupp.add_apply,Nat.cast_add]
lemma hit_small (c:C) (h:wt D*S.very≤n):S.Hits n D c:=by
 induction D using peel_induction generalizing n with
 | zero =>
   obtain ⟨s,he⟩:=S.pad c n
   exact ⟨s,by simp [S.thru_zero],by simpa⟩
 | add D x ih =>
   rw [wt_add,wt_single,add_mul,one_mul] at h
   obtain ⟨m,rfl⟩ : ∃ m,n=m+S.very:=⟨n-S.very,by omega⟩
   refine S.hit_mul (ih (by omega)) ?_
   have make (s:I S.very → k) (hs:1≤(S.exp x s).order):
     s∈S.thru S.very (Finsupp.single x 1):=by
    refine S.mem.mpr fun y ↦ ?_
    by_cases he:x=y
    · subst y; simpa
    · simp [he]
   by_cases hx:x=c
   · subst x
     obtain ⟨s,he⟩:=S.tangent c
     exact ⟨s,make s he.ge,by simp [he]⟩
   · obtain ⟨s,he,hs⟩:=S.separate (Ne.symm hx)
     exact ⟨s,make s hs,by simp [he,hx]⟩
private lemma split (a b:ℕ)
  (miss : ∀ D' c,D'+Finsupp.single c 1=D → ¬ S.Hits (a+b) D' c):
  S.dim a 0+S.dim b 0≤wt D+S.dim a D+S.dim b D:=by
 suffices ∀ E F,E+F=D →
   S.dim a 0+S.dim b F≤wt E+S.dim a E+S.dim b D by
  exact this D 0 (add_zero _)
 intro E
 induction E using peel_induction with
 | zero =>
   intro F h; rw [zero_add] at h; simp [h]
 | add E c ih =>
   intro F h
   rw [add_right_comm] at h
   have lo:=ih (F+Finsupp.single c 1) (by rwa [← add_assoc])
   rw [wt_add,wt_single]
   by_contra! he
   have:=S.dim_step a E c
   have:=S.dim_step b F c
   apply miss _ _ h
   apply S.hit_mul <;> rw [S.hits_iff] <;> omega
private def bound:=S.base+4*S.g+2*S.g*S.very
variable [Nonempty C]
private lemma rr_high (hn:S.bound≤n) (hs:wt D+2*S.g≤n*S.d+1):
  S.dim n D+S.g+wt D=n*S.d+1:=by
 unfold bound at hn
 induction hw:wt D using Nat.strong_induction_on generalizing D with
 | _ w ih =>
   by_cases hD:D=0
   · subst D
     rw [S.dim_zero,S.hilbert (by omega), ← hw,wt_zero,add_zero]
   refine le_antisymm ?_ (hw ▸ S.weak n D)
   by_contra! bad
   have miss (E c) (he:E+Finsupp.single c 1=D) : ¬ S.Hits n E c:=by
    have e:wt E+1=wt D:=by rw [← he,wt_add,wt_single]
    have:=ih (wt E) (by omega) (by omega) rfl
    rw [S.hits_iff,he]
    omega
   obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (show 2*S.g≤n by omega)
   have lo:=S.split _ _ miss
   rw [S.dim_zero,S.dim_zero] at lo
   have:=S.lower (2*S.g); have:=S.upper (2*S.g) D
   have:=S.lower b; have:=S.upper b D
   have:=Nat.le_mul_of_pos_right (2*S.g) S.pos
   have:=Nat.le_mul_of_pos_right b S.pos
   rw [add_mul] at hs
   have small:wt D≤2*S.g:=by omega
   obtain ⟨E,c,he⟩:=peel hD
   rw [he,wt_add] at small
   exact miss E c he.symm (S.hit_small c
    ((Nat.mul_le_mul_right _ (by omega:wt E≤2*S.g)).trans (by omega)))
lemma through_product {f:I m → k} (hf:f≠0) (n:ℕ) (D:C →₀ ℕ):
  (S.thru n D).map (S.mulMap f n)≤S.thru (m+n) (S.z f+D):=by
 rintro _ ⟨s,hs,rfl⟩
 exact S.thru_mul ((S.mem_iff hf).mpr le_rfl) hs
lemma rr (h:wt D+2*S.g≤n*S.d+1):
  S.dim n D+S.g+wt D=n*S.d+1:=by
 refine le_antisymm ?_ (S.weak n D)
 obtain ⟨c⟩ := ‹Nonempty C›
 obtain ⟨f,he⟩:=S.pad c S.bound
 have hf:f≠0:=by rintro rfl; simp at he
 have lo:S.dim n D≤S.dim (S.bound+n) (S.z f+D):=
  (Submodule.equivMapOfInjective _ (S.mul_inj hf n) (S.thru n D)).finrank_eq.trans_le
   (Submodule.finrank_mono (S.through_product hf n D))
 have hi:=S.rr_high (D:=S.z f+D) (Nat.le_add_right _ n)
  (by rw [add_mul,wt_add,S.wt_z hf]; omega)
 rw [add_mul,wt_add,S.wt_z hf] at hi
 omega
lemma hits (h:wt D+2*S.g≤n*S.d) (c:C):S.Hits n D c:=by
 rw [S.hits_iff]
 have hi:=S.rr (n:=n) (D:=D+Finsupp.single c 1)
  (by rw [wt_add,wt_single]; omega)
 rw [wt_add,wt_single] at hi
 have:=S.weak n D
 omega
end CurveBSD.BSD.P2.Pencil.Special.Spire
end
section
open Filter
namespace CurveBSD.BSD.Growth
open Filter Set Real
open scoped Topology
variable {M:Type*} [CommMonoid M]
structure Scale (q:M → ℝ):Prop where
 nonneg (x):0≤q x
 one:q 1=1
 mul (x y):q (x*y)≤q x*q y
def root (q:M → ℝ) (x:M):=
 sInf ((fun n:ℕ => q (x^n)^(n:ℝ)⁻¹) '' Ioi 0)
def sat (q:M → ℝ) (u x:M):=
 ⨅ n:ℕ,q (x*u^n)/q u^n
namespace Scale
variable {q:M → ℝ} (h:Scale q) {x y z u:M} {a b:ℝ}
include h
lemma pow (x) (n:ℕ):q (x^n)≤q x^n:=by
 induction n with
 | zero => simp [h.one]
 | succ n ih =>
   rw [pow_succ,pow_succ]
   exact (h.mul ..).trans (mul_le_mul_of_nonneg_right ih (h.nonneg x))
private lemma root_nn:(fun n:ℕ => q (x^n)^(n:ℝ)⁻¹) '' Ioi 0⊆Ici 0:=by
 rintro _ ⟨n,_,rfl⟩
 exact rpow_nonneg (h.nonneg _) _
lemma root_inf {n:ℕ} (hn:0<n):root q x≤q (x^n)^(n:ℝ)⁻¹:=
 csInf_le ⟨0,h.root_nn⟩ ⟨n,hn,rfl⟩
lemma root_nonneg:0≤root q x:=
 le_csInf (nonempty_Ioi.image _) h.root_nn
lemma root_le:root q≤q:=fun _ => by simpa using h.root_inf (n:=1) zero_lt_one
lemma root_growth (ha:root q x<a):
  ∃ C:ℝ,0<C ∧ ∀ n:ℕ,q (x^n)≤C*a^n:=by
 have ah:=h.root_nonneg.trans_lt ha
 unfold Growth.root at ha
 obtain ⟨_,⟨n,hn,rfl⟩,k⟩:=exists_lt_of_csInf_lt (nonempty_Ioi.image _) ha
 change 0<n at hn
 have hx:=pow_le_pow_left₀ (rpow_nonneg (h.nonneg _) _) k.le n
 rw [rpow_inv_natCast_pow (h.nonneg _) hn.ne'] at hx
 obtain ⟨C,hC⟩:=(finite_range (fun i:Fin n => q (x^i.val)/a^i.val)).bddAbove
 have hs (i:ℕ) (hi:i<n):q (x^i)≤C*a^i:=
  (div_le_iff₀ (pow_pos ah i)).mp (hC ⟨⟨i,hi⟩,rfl⟩)
 have hc:0<C:=zero_lt_one.trans_le (by simpa [h.one] using hs 0 hn)
 refine ⟨C,hc,fun m => ?_⟩
 rw [← Nat.mod_add_div m n,pow_add,pow_add,pow_mul,pow_mul, ← mul_assoc]
 exact (h.mul ..).trans (mul_le_mul (hs _ (Nat.mod_lt m hn))
  ((h.pow ..).trans (pow_le_pow_left₀ (h.nonneg _) hx _))
  (h.nonneg _) (by positivity))
private lemma upper {C:ℝ} (hC:0<C) (ha:0≤a)
  (bound : ∀ n:ℕ,q (x^n)≤C*a^n) (hb:a<b):
  ∀ᶠ n:ℕ in atTop,q (x^n)^(n:ℝ)⁻¹<b:=by
 have hc:Tendsto (fun n:ℕ => C^(n:ℝ)⁻¹*a) atTop (𝓝 a):=by
  simpa using ((tendsto_const_nhds (x:=C)).rpow tendsto_natCast_atTop_atTop.inv_tendsto_atTop
   (.inl hC.ne')).mul_const a
 filter_upwards [hc.eventually (gt_mem_nhds hb),eventually_gt_atTop 0] with n hn hpos
 have k:=rpow_le_rpow (h.nonneg _) (bound n) (by positivity:0≤(n:ℝ)⁻¹)
 rw [mul_rpow hC.le (by positivity),pow_rpow_inv_natCast ha hpos.ne'] at k
 exact k.trans_lt hn
lemma tendstoRoot (x):
  Tendsto (fun n:ℕ => q (x^n)^(n:ℝ)⁻¹) atTop (𝓝 (root q x)):=by
 refine tendsto_order.mpr
  ⟨fun _ ha => (eventually_gt_atTop 0).mono fun _ hn => ha.trans_le (h.root_inf hn), ?_⟩
 intro b hb
 obtain ⟨a,ha,hab⟩:=exists_between hb
 obtain ⟨C,hC,hx⟩:=h.root_growth ha
 exact h.upper hC (h.root_nonneg.trans ha.le) hx hab
lemma le_root (ha:0≤a) (bound : ∀ n:ℕ,a^n≤q (x^n)):
  a≤root q x:=
 ge_of_tendsto (h.tendstoRoot x) ((eventually_gt_atTop 0).mono fun n hn =>
  (pow_rpow_inv_natCast ha hn.ne').symm.trans_le (rpow_le_rpow
   (pow_nonneg ha n) (bound n) (by positivity)))
lemma root_constant (eq : ∀ n:ℕ,q (x^n)=a^n):root q x=a:=
 have e:q x=a:=by simpa using eq 1
 (h.root_le x |>.trans_eq e).antisymm (h.le_root ((h.nonneg _).trans_eq e) fun n => (eq n).ge)
lemma root_scale:Scale (root q) where
 nonneg _:=h.root_nonneg
 one:=h.root_constant (by simp [h.one])
 mul x y:=le_of_tendsto_of_tendsto' (h.tendstoRoot _) ((h.tendstoRoot x).mul (h.tendstoRoot y))
  (fun _ => by
   rw [← mul_rpow (h.nonneg _) (h.nonneg _),mul_pow]
   exact rpow_le_rpow (h.nonneg _) (h.mul ..) (by positivity))
lemma root_pow (x) (k:ℕ):root q (x^k)=root q x^k:=
 (h.root_scale.pow ..).antisymm (h.le_root (pow_nonneg h.root_nonneg _)
  fun n => by
   rw [← pow_mul, ← pow_mul]
   rcases Nat.eq_zero_or_pos (k*n) with e|e
   · rw [e,pow_zero,pow_zero,h.one]
   · exact (pow_le_pow_left₀ h.root_nonneg (h.root_inf e) _).trans_eq
      (rpow_inv_natCast_pow (h.nonneg _) e.ne'))
lemma root_mono (bound : ∀ n:ℕ,q (x^n)≤q (y^n)):
  root q x≤root q y:=by
 exact le_of_tendsto_of_tendsto' (h.tendstoRoot x) (h.tendstoRoot y) (fun _ =>
  rpow_le_rpow (h.nonneg _) (bound _) (by positivity))
lemma root_triangle (f:ℝ → ℝ → ℝ) (hc:Continuous (Function.uncurry f))
  (step : ∀ {a b a' b'},0≤a → 0≤b → a≤a' → b≤b' → f a b≤f a' b')
  (hom : ∀ {c},0≤c → ∀ a b,f (c*a) (c*b)=c*f a b)
  (cost : ∀ i j n:ℕ,let w:=x^i*y^j*z^n; q (z*w)≤f (q (x*w)) (q (y*w))):
  root q z≤f (root q x) (root q y):=by
 have sub (a b:ℝ) (ha:root q x<a) (hb:root q y<b):root q z≤f a b:=by
  obtain ⟨A,hA,hx⟩:=h.root_growth ha
  obtain ⟨B,hB,hy⟩:=h.root_growth hb
  have hn:=h.root_nonneg.trans_lt ha
  have hm:=h.root_nonneg.trans_lt hb
  have hf:0≤f a b:=by
   simpa using (hom (c:=0) le_rfl a b).symm.trans_le (step (by positivity)
    (by positivity) (show 0*a≤a by simp [hn.le]) (show 0*b≤b by simp [hm.le]))
  have all (n i j:ℕ):q (x^i*y^j*z^n)≤A*B*(a^i*b^j)*(f a b)^n:=by
   induction n generalizing i j with
   | zero =>
     simp only [pow_zero,mul_one,mul_mul_mul_comm A B]
     exact (h.mul ..).trans (mul_le_mul (hx i) (hy j) (h.nonneg _) (by positivity))
   | succ n ih =>
     rw [pow_succ' z,mul_left_comm _ z,pow_succ, ← mul_assoc _ _ (f a b), ← hom (by positivity)]
     refine (cost i j n).trans (step (h.nonneg _) (h.nonneg _) ?_ ?_)
     · rw [← mul_assoc, ← mul_assoc x, ← pow_succ']
       exact (ih _ _).trans_eq (by ring)
     · rw [← mul_assoc,mul_left_comm y, ← pow_succ']
       exact (ih _ _).trans_eq (by ring)
  by_contra! k
  obtain ⟨n,hpos,l⟩:=((eventually_gt_atTop 0).and
   (h.upper (mul_pos hA hB) hf (fun n => by simpa using all n 0 0) k)).exists
  exact l.not_ge (h.root_inf hpos)
 have hs:Ioi (root q x) ×ˢ Ioi (root q y)⊆{p | root q z≤f p.1 p.2}:=
  fun p hp => sub p.1 p.2 hp.1 hp.2
 exact closure_minimal hs (isClosed_le continuous_const hc)
  (show (root q x,root q y)∈_ by rw [closure_prod_eq]; simp)
lemma root_add (cost : ∀ w,q (z*w)≤q (x*w)+q (y*w)):
  root q z≤root q x+root q y:=
 h.root_triangle (· + ·) (continuous_fst.add continuous_snd)
  (fun _ _ => add_le_add) (fun _ _ _ => (mul_add ..).symm) (fun _ _ _ => cost _)
variable (hu:0<q u)
include hu
private lemma sat_lb (x):
  0∈lowerBounds (range (fun n:ℕ => q (x*u^n)/q u^n)):=by
 rintro _ ⟨_,rfl⟩; exact div_nonneg (h.nonneg _) (by positivity)
lemma sat_inf (x) (n:ℕ):sat q u x≤q (x*u^n)/q u^n:=
 ciInf_le ⟨0,h.sat_lb hu x⟩ n
lemma sat_le:sat q u≤q:=fun x => by simpa using h.sat_inf hu x 0
lemma sat_step (x):sat q u x*q u≤q (x*u):=by
 rw [← le_div_iff₀ hu]
 simpa using h.sat_inf hu x 1
lemma tendstoSat (x):
  Tendsto (fun n:ℕ => q (x*u^n)/q u^n) atTop (𝓝 (sat q u x)):=by
 refine tendsto_atTop_ciInf (antitone_nat_of_succ_le ?_) ⟨0,h.sat_lb hu x⟩
 intro n
 rw [pow_succ,pow_succ, ← mul_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
 linear_combination q u^n*h.mul (x*u^n) u
lemma sat_lower (bound : ∀ n:ℕ,a*q u^n≤q (x*u^n)):
  a ≤ sat q u x :=
 ge_of_tendsto' (h.tendstoSat hu x) fun n =>
  (le_div_iff₀ (pow_pos hu n)).mpr (bound n)
lemma sat_constant (eq : ∀ n:ℕ,q (x*u^n)=a*q u^n):
  sat q u x=a:=
 le_antisymm ((h.sat_le hu x).trans_eq (by simpa using eq 0))
  (h.sat_lower hu fun n => (eq n).ge)
lemma sat_scale (hom : ∀ n:ℕ,q (u^n)=q u^n):
  Scale (sat q u) where
 nonneg x:=h.sat_lower hu fun n => by simpa using h.nonneg (x*u^n)
 one:=h.sat_constant hu (by simp [hom])
 mul x y:=by
  refine ge_of_tendsto' ((h.tendstoSat hu x).mul (h.tendstoSat hu y)) fun n => ?_
  apply (h.sat_inf hu _ (n+n)).trans
  rw [pow_add,pow_add,mul_mul_mul_comm x,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (h.mul ..) (by positivity)
lemma sat_mono (bound : ∀ n:ℕ,q (x*u^n)≤q (y*u^n)):
  sat q u x ≤ sat q u y :=
 le_of_tendsto_of_tendsto' (h.tendstoSat hu x) (h.tendstoSat hu y)
  (fun _ => div_le_div_of_nonneg_right (bound _) (by positivity))
lemma sat_add (cost : ∀ w,q (z*w)≤q (x*w)+q (y*w)):
  sat q u z ≤ sat q u x + sat q u y :=
 le_of_tendsto_of_tendsto' (h.tendstoSat hu z) ((h.tendstoSat hu x).add (h.tendstoSat hu y))
  (fun _ => by rw [← add_div]; exact div_le_div_of_nonneg_right (cost _) (by positivity))
end Scale
end CurveBSD.BSD.Growth
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Pinboard
open Filter Set Growth
open scoped Topology
variable {M:Type*} [CommMonoid M] [Preorder M]
structure Stock (M:Type*) [CommMonoid M] [Preorder M] where
 deg:M → ℕ
 deg_le {x y}:x≤y → deg x=deg y
 deg_mul x y:deg (x*y)=deg x+deg y
 Price:M → ℝ → Prop
 nn {x a}:Price x a → 0≤a
 old {x a}:Price x a → deg x=0
 one:Price 1 1
 mul {x y a b}:Price x a → Price y b → Price (x*y) (a*b)
 diag:M → M → M → Prop
 same {x y z}:diag x y z → deg x=deg z∧deg y=deg z
 distrib {x y z}:diag x y z → ∀ w,diag (x*w) (y*w) (z*w)
 pack {x y z a b r s w}:diag x y z → Price r a → Price s b →
  x≤w*r → y≤w*s → ∃ t,Price t (a+b)∧z≤w*t
namespace Stock
variable (S:Stock M) {x y z:M} {a b:ℝ}
def bids (g x:M):Set ℝ:={a | ∃ r,S.Price r a∧x≤g^S.deg x*r}
def Reach (g x:M):=(S.bids g x).Nonempty
variable {g p:M} {c:ℝ}
lemma bid_price (hx:S.Price x a):a∈S.bids g x:=
 ⟨x,hx,by rw [S.old hx,pow_zero,one_mul]⟩
lemma bid_gen (hg:S.deg g=1):1∈S.bids g g:=
 ⟨1,S.one,by rw [hg,pow_one,mul_one]⟩
variable {S}
lemma bid_mono (h:x≤y):S.bids g y⊆S.bids g x:=by
 rintro _ ⟨r,hr,h'⟩
 exact ⟨r,hr,by rw [S.deg_le h]; exact h.trans h'⟩
lemma bid_diag (hx:a∈S.bids g x) (hy:b∈S.bids g y)
  (hz:S.diag x y z):a+b∈S.bids g z:=by
 obtain ⟨r,hr,h⟩:=hx
 obtain ⟨s,hs,k⟩:=hy
 rw [(S.same hz).1] at h; rw [(S.same hz).2] at k
 exact S.pack hz hr hs h k
lemma Reach.mono (hy:S.Reach g y) (h:x≤y):S.Reach g x:=
 Nonempty.mono (bid_mono h) hy
lemma Reach.diag (hx:S.Reach g x) (hy:S.Reach g y)
  (hz:S.diag x y z):S.Reach g z:=
 let ⟨_,ha⟩:=hx; let ⟨_,hb⟩:=hy; ⟨_,bid_diag ha hb hz⟩
lemma reach_price (S:Stock M) (hx:S.Price x a):S.Reach g x:=
 ⟨_,S.bid_price hx⟩
lemma reach_gen (S:Stock M) (hg:S.deg g=1):S.Reach g g:=
 ⟨_,S.bid_gen hg⟩
section
variable [IsOrderedMonoid M]
lemma bid_mul (hx:a∈S.bids g x) (hy:b∈S.bids g y):a*b∈S.bids g (x*y):=by
 obtain ⟨r,hr,h⟩:=hx
 obtain ⟨s,hs,k⟩:=hy
 exact ⟨_,S.mul hr hs,by rw [S.deg_mul,pow_add,mul_mul_mul_comm]; exact mul_le_mul' h k⟩
lemma Reach.mul (hx:S.Reach g x) (hy:S.Reach g y):S.Reach g (x*y):=
 let ⟨_,ha⟩:=hx; let ⟨_,hb⟩:=hy; ⟨_,bid_mul ha hb⟩
end
variable (S)
structure Generates (g p:M) (c:ℝ):Prop where
 target:S.deg p=1
 gen:S.deg g=1
 reach (x:M):S.Reach g x
 nonneg:0≤c
 test {x y:M} {a b:ℝ}:S.Price x a → S.Price y b →
  ∀ n:ℕ,p^n*x≤g^n*y → c^n*a≤b
structure Gauge (p:M) (c:ℝ) (q:M → ℝ):Prop extends Scale q where
 mono:Monotone q
 add {x y z:M}:S.diag x y z → q z≤q x+q y
 price {x:M} {a:ℝ}:S.Price x a → q x=a
 protect {x:M} {a:ℝ}:S.Price x a → ∀ n:ℕ,c^n*a≤q (p^n*x)
def cost (g x:M):=sInf (S.bids g x)
private lemma lower (g x:M):0∈lowerBounds (S.bids g x):=by
 rintro _ ⟨_,h,_⟩; exact S.nn h
lemma cost_le (ha:a∈S.bids g x):S.cost g x≤a:=csInf_le ⟨_,S.lower ..⟩ ha
namespace Generates
variable {S} (H:S.Generates g p c)
include H
private lemma price_power (hx:S.Price x a) (n:ℕ):
  c^n*a≤S.cost g (p^n*x):=by
 refine le_csInf (H.reach _) ?_
 rintro _ ⟨y,hy,h⟩
 have hd:S.deg (p^n)=n:=by
  clear h
  induction n with
  | zero => rw [pow_zero,S.old S.one]
  | succ n ih => rw [pow_succ,S.deg_mul,ih,H.target]
 rw [S.deg_mul,S.old hx,hd,add_zero] at h
 exact H.test hx hy n h
private lemma price_old (hx:S.Price x a):S.cost g x=a:=
 le_antisymm (S.cost_le (S.bid_price hx)) (by simpa using H.price_power hx 0)
private lemma pass (f:ℝ → ℝ → ℝ) (hf:Continuous (Function.uncurry f))
  (h : ∀ a∈S.bids g x, ∀ b∈S.bids g y,f a b∈S.bids g z):
  S.cost g z≤f (S.cost g x) (S.cost g y):=by
 have cl (x):S.cost g x∈closure (S.bids g x):=
  csInf_mem_closure (H.reach x) ⟨_,S.lower ..⟩
 have sub:S.bids g x ×ˢ S.bids g y⊆{t | S.cost g z≤f t.1 t.2}:=
  fun _ ht => S.cost_le (h _ ht.1 _ ht.2)
 exact closure_minimal sub (isClosed_le continuous_const hf)
  (show (S.cost g x,S.cost g y)∈_ by rw [closure_prod_eq]; exact ⟨cl x,cl y⟩)
lemma cost_gauge [IsOrderedMonoid M]:S.Gauge p c (S.cost g) where
 nonneg x:=le_csInf (H.reach x) (S.lower ..)
 one:=H.price_old S.one
 mul _ _:=H.pass (· * ·) (continuous_fst.mul continuous_snd)
  (fun _ ha _ hb => bid_mul ha hb)
 mono:=fun _ y h => le_csInf (H.reach y) (fun _ ha => S.cost_le (bid_mono h ha))
 add h:=H.pass (· + ·) (continuous_fst.add continuous_snd)
  (fun _ ha _ hb => bid_diag ha hb h)
 price:=H.price_old
 protect:=H.price_power
end Generates
variable {S} {q:M → ℝ}
namespace Gauge
private lemma limit {ι:Type*} {l:Filter ι} [l.NeBot] {f:ι → M → ℝ}
  (h : ∀ i,S.Gauge p c (f i)) (t : ∀ x,Tendsto (fun i => f i x) l (𝓝 (q x))):
  S.Gauge p c q where
 nonneg x:=ge_of_tendsto' (t x) (fun i => (h i).nonneg x)
 one:=tendsto_nhds_unique (t 1) (by simp [fun i => (h i).one])
 mul _ _:=le_of_tendsto_of_tendsto' (t _) ((t _).mul (t _)) (fun i => (h i).mul ..)
 mono:=fun _ _ k => le_of_tendsto_of_tendsto' (t _) (t _) (fun i => (h i).mono k)
 add k:=le_of_tendsto_of_tendsto' (t _) ((t _).add (t _)) (fun i => (h i).add k)
 price k:=tendsto_nhds_unique (t _) (by simp [fun i => (h i).price k])
 protect k n:=ge_of_tendsto' (t _) (fun i => (h i).protect k n)
lemma minimal (h:S.Gauge p c q) : ∃ r≤q,Minimal (S.Gauge p c) r:=by
 refine zorn_le_nonempty₀ (α:=(M → ℝ)ᵒᵈ) {q | S.Gauge p c q} ?_ q h
 intro K sub chain y hy
 have:Nonempty K:=⟨⟨y,hy⟩⟩
 have:IsDirectedOrder K:=chain.directedOn.isDirectedOrder
 let f (g:K):M → ℝ:=g.val
 have h (g):S.Gauge p c (f g):=sub g.2
 have bdd (x):BddBelow (range (f · x)):=
  ⟨0,by rintro _ ⟨g,rfl⟩; exact (h g).nonneg x⟩
 exact ⟨_,limit h (fun x => tendsto_atTop_ciInf
   (fun i j e => (show f j≤f i from e) x) (bdd x)),
  fun g hg x => ciInf_le (bdd x) ⟨g,hg⟩⟩
end Gauge
lemma pow_price (S:Stock M) (h:S.Price x a) (n:ℕ):
  S.Price (x^n) (a^n):=by
 induction n with
 | zero => simpa using S.one
 | succ n ih => simpa [pow_succ] using S.mul ih h
variable [IsOrderedMonoid M]
private lemma saturate (m:Minimal (S.Gauge p c) q)
  (u:M) (hom : ∀ n:ℕ,q (u^n)=q u^n)
  (test : ∀ {x a},S.Price x a → ∀ i j:ℕ,
   c^i*a*q u^j≤q (p^i*x*u^j)) (x:M):
  q (x*u)=q x*q u:=by
 have h:=m.1
 have k:=h.toScale
 apply le_antisymm (h.mul ..)
 rcases (h.nonneg u).eq_or_lt with e|hu
 · simpa [← e] using h.nonneg (x*u)
 have lower {x a} (hx:S.Price x a) (n:ℕ):
   c ^ n * a ≤ sat q u (p^n*x) := k.sat_lower hu (test hx n)
 have good:S.Gauge p c (sat q u):=
  { toScale:=k.sat_scale hu hom
    mono:=fun _ _ e => k.sat_mono hu (fun _ => h.mono (by gcongr))
    add:=fun e => k.sat_add hu (fun w => h.add (S.distrib e w))
    price:=fun hx => ((k.sat_le hu _).trans_eq (h.price hx)).antisymm (by simpa using lower hx 0)
    protect:=lower }
 exact (mul_le_mul_of_nonneg_right (m.2 good (k.sat_le hu) x) hu.le).trans (k.sat_step hu x)
lemma multiplicative (hc:0≤c) (m:Minimal (S.Gauge p c) q) (x y:M):
  q (x*y)=q x*q y:=by
 have h:=m.1
 have old {u b} (hu:S.Price u b) (z:M):q (z*u)=q z*b:=by
  rw [← h.price hu]
  refine saturate m u (fun n => ?_) (fun hw i j => ?_) z
  · rw [h.price (S.pow_price hu n),h.price hu]
  · rw [h.price hu,mul_assoc,mul_assoc]
    exact h.protect (S.mul hw (S.pow_price hu j)) i
 have k:=h.toScale
 have good:S.Gauge p c (root q):=
  { toScale:=k.root_scale
    mono:=fun _ _ e => k.root_mono (fun _ => h.mono (by gcongr))
    add:=fun e => k.root_add (fun w => h.add (S.distrib e w))
    price:=fun hu => k.root_constant (fun n => h.price (S.pow_price hu n))
    protect:=fun hu i => k.le_root (mul_nonneg (pow_nonneg hc i) (S.nn hu)) (fun j => by
     rw [mul_pow,mul_pow,← pow_mul,← pow_mul]; exact h.protect (S.pow_price hu j) _) }
 have hom (x) (n:ℕ):q (x^n)=q x^n:=by
  rw [show q=root q from le_antisymm (m.2 good k.root_le) k.root_le,k.root_pow]
 have step (z):q (z*p)=q z*q p:=by
  refine saturate m p (hom p) (fun hu i j => ?_) z
  rw [mul_right_comm (p^i),old hu, ← pow_add,hom,pow_add,mul_right_comm (q p^i),
   ← hom p i, ← old hu]
  exact mul_le_mul_of_nonneg_right (h.protect hu i) (pow_nonneg (h.nonneg p) _)
 have target (i:ℕ) (z):q (p^i*z)=q p^i*q z:=by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,mul_right_comm _ p,step,ih,mul_right_comm _ (q z),pow_succ]
 refine saturate m y (hom y) (fun hu i j => ?_) x
 rw [mul_right_comm (p^i),old hu,target,hom,mul_right_comm (q p^i), ← hom p i,
  ← old hu]
 exact mul_le_mul_of_nonneg_right (h.protect hu i) (pow_nonneg (h.nonneg y) _)
lemma Generates.build (H:S.Generates g p c):
  ∃ q,S.Gauge p c q∧(∀ x y,q (x*y)=q x*q y)∧q g≤1∧c≤q p:=by
 obtain ⟨q,le,m⟩:=H.cost_gauge.minimal
 exact ⟨q,m.1,multiplicative H.nonneg m,(le g).trans (S.cost_le (S.bid_gen H.gen)),
  by simpa using m.1.protect S.one 1⟩
end Stock
end CurveBSD.BSD.H.Row.Pinboard
end
namespace CurveBSD.BSD.Linear
open Module
variable {K ι:Type*} [NormedField K]
structure Pivot (U:Submodule K (ι → K)) where
 key:Fin (finrank K U) → ι
 basis:Basis (Fin (finrank K U)) K U
 repr_apply (x:U) (i):basis.repr x i=x.1 (key i)
 norm_le (i j) : ‖(basis i).1 j‖ ≤ 1
variable [Finite ι]
private lemma maxBasis {E J:Type*} [AddCommGroup E] [Module K E] [Fintype J]
  (p:ι → E) (sp:⊤≤Submodule.span K (Set.range p)) (e:Basis J K E):
  ∃ (b:Basis J K E) (f:J → ι),(∀ j,b j=p (f j)) ∧
   ∀ i j, ‖b.repr (p i) j‖ ≤ 1:=by
 classical
 let b₀:=Basis.ofSpan sp
 let c:=b₀.reindex (b₀.indexEquiv e)
 have : ∀ j,c j∈Set.range p:=fun j => by
  rw [show c j=_ from b₀.reindex_apply _ j]
  exact Basis.ofSpan_subset sp (Set.mem_range_self _)
 choose g hg using this
 have:Nonempty (J → ι):=⟨g⟩
 obtain ⟨f,hf⟩:=Finite.exists_max (fun f:J → ι => ‖e.det (p∘f)‖)
 have hp:0 < ‖e.det (p∘f)‖ := by
  refine lt_of_lt_of_le ?_ (hf g)
  rw [show p∘g = ⇑c from funext hg]
  exact norm_pos_iff.mpr (e.isUnit_det c).ne_zero
 have hdet:IsUnit (e.det (p∘f)):=isUnit_iff_ne_zero.mpr <| norm_pos_iff.mp hp
 obtain ⟨li,span⟩:=e.is_basis_iff_det.mpr hdet
 let b:=Basis.mk li span.ge
 refine ⟨b,f,fun j => ?_,fun i j => ?_⟩
 · simp [b]
 · apply le_of_mul_le_mul_left _ hp
   rw [mul_one, ← norm_mul]
   have h:=LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update li span.ge j) (p i)
   change _*b.repr (p i) j=e.det (Function.update _ _ _) at h
   rw [h,show Function.update (p∘f) j (p i)=p∘Function.update f j i by
    ext k; by_cases hk:k=j <;> simp [hk]]
   exact hf _
lemma pivot_exists (U:Submodule K (ι → K)):Nonempty (Pivot U):=by
 let p:ι → Dual K U:=fun i => (LinearMap.proj i).comp U.subtype
 have sp:⊤≤Submodule.span K (Set.range p):=by
  intro x _
  by_contra hx
  obtain ⟨a,ha,hz⟩:=Submodule.exists_le_ker_of_notMem hx
  obtain ⟨v,rfl⟩:=(Module.evalEquiv K U).surjective a
  have hv:v=0:=by
   ext i
   exact hz (Submodule.subset_span (Set.mem_range_self (f:=p) i))
  simp [hv] at ha
 obtain ⟨b,f,hb,hbn⟩:=maxBasis p sp (finBasis K U).dualBasis
 let e:=Module.evalEquiv K U
 let c:=b.dualBasis.map e.symm
 refine ⟨⟨f,c,fun x i => ?_,fun i j => ?_⟩⟩
 · simp only [c,Basis.map_repr,LinearEquiv.symm_symm,
    LinearEquiv.trans_apply,Basis.dualBasis_repr,hb]; rfl
 · change ‖e (c i) (p j)‖ ≤ 1
   simp only [c,Basis.map_apply,LinearEquiv.apply_symm_apply,Basis.dualBasis_apply]
   exact hbn _ _
def pivot (U:Submodule K (ι → K)):Pivot U:=(pivot_exists U).some
namespace Pivot
variable {U:Submodule K (ι → K)} (p:Pivot U)
omit [Finite ι]
def cols:Matrix ι (Fin (finrank K U)) K := .of fun j i => (p.basis i).1 j
def pick:Matrix (Fin (finrank K U)) ι K:=by
 classical
 exact .of fun i j => if p.key i=j then 1 else 0
@[simp] lemma pick_mulVec [Fintype ι] (x:ι → K):p.pick.mulVec x=x∘p.key:=by
 classical
 ext; simp [pick,Matrix.mulVec,dotProduct]
lemma cols_mulVec_pick (x:ι → K) (hx:x∈U):
  p.cols.mulVec (x∘p.key)=x:=by
 have h:=p.basis.sum_repr ⟨x,hx⟩
 simp only [repr_apply] at h
 ext j
 simpa [cols,Matrix.mulVec,dotProduct,mul_comm] using congrArg (fun v:U => v.1 j) h
lemma cols_mulVec_mem (x):p.cols.mulVec x∈U:=by
 suffices p.cols.mulVec x=(∑ i,x i•p.basis i).1 from this ▸ Subtype.prop _
 ext; simp [cols,Matrix.mulVec,dotProduct,mul_comm]
lemma norm_pick (i j) : ‖p.pick i j‖ ≤ 1:=by
 classical
 by_cases h:p.key i=j <;> simp [pick,h]
end Pivot
end CurveBSD.BSD.Linear
end
