import Conjectures.Goldbach.Bsd386Dispersion.Volume034
import Conjectures.Goldbach.Bsd386Dispersion.Volume035
import Conjectures.Goldbach.Bsd386Dispersion.Volume036
import Conjectures.Goldbach.Bsd386Dispersion.Volume040
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Rat.Encodable
import Mathlib.Analysis.SpecificLimits.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.Flat.Envelope
open BSD.H
open Equiv
open Real Filter Filter Topology
variable {P K:Type} [Field K]
namespace Rate
variable {l:LogVal K} {C:Finset P → ℝ} (R:Rate l C)
variable {t:Ten P K}
def real (t:Ten P K):ℝ:=(R.price t).unbotD 0
lemma coe_real (ht:t.NZ):(R.real t:WithBot ℝ)=R.price t:=by
 obtain ⟨r,hr⟩:=R.exists_price ht
 rw [real,hr]; rfl
lemma real_of_not_nz (ht : ¬ t.NZ):R.real t=0:=by
 rw [real,R.price_eq_bot_iff.mpr ht]; rfl
lemma cheap_real (ht:t.NZ) {ε:ℝ} (hε:0<ε):
  R.cheap t (R.real t+ε):=
 (R.price_le_iff.mp (R.coe_real ht).ge) ε hε
lemma real_le (ht:t.NZ) {r} (h:R.cheap t r):
  R.real t≤r:=
 WithBot.coe_le_coe.mp ((R.coe_real ht).le.trans (R.price_le h))
lemma Exposed.le_real {R} {G:TF P K} (h:(R:Rate l C).Exposed G) (t):
  G.real t≤R.real t:=by
 by_cases ht:t.NZ
 · rw [← WithBot.coe_le_coe,G.coe_real ht,R.coe_real ht]
   exact h.le t
 · rw [R.real_of_not_nz ht,G.real_eq_zero ht]
lemma attain_real (hR:R.Root) (t):
  ∃ G,R.Exposed G∧G.real t=R.real t:=by
 obtain ⟨G,hG,ht⟩:=R.attaining hR t
 exact ⟨G,hG,by rw [real,← ht]; rfl⟩
variable [NumberField K] [Places K]
def Rich:Prop:=
 ∀ d:Demand P K, ∃ p:FPlace K → TF P K,
  (∀ v,(p v).logVal=placeVal v d.r d.pos) ∧
  (∀ v t,Ten.BasicAt t v → (p v).real t≤R.real t) ∧
  (∑ v∈d.s,wf v*(R.real d.t-(p v).real d.t)≤d.r*d.t.logHeight)
end Rate
variable {R:Type} {page:P → R}
variable [NumberField K] [Places K]
namespace Plan
variable {s:Scene P} (A:Plan page s) (L:A.J → ℕ)
variable {t:Ten P K}
lemma twist_basic {v:FPlace K} (h:t.BasicAt v):
  (A.twist L t).BasicAt v:=by
 let z j:=t^L j
 have hb:(A.plain z).BasicAt v:=
  Ten.BasicAt.pi fun j => Ten.BasicAt.pi fun _ => h.pow _
 rintro ⟨w,x⟩
 erw [A.film_rotate z w x]
 exact hb _
lemma twist_test (h:Test t):Test (A.twist L t):=
 ⟨A.twist_nz _ h.nz,fun v => A.twist_basic _ (h.basic v)⟩
lemma twist_height (ht:t.NZ):
  (A.twist L t).logHeight =
   log (Fintype.card A.W)/2+A.mass L*t.logHeight:=by
 let z j:=t^L j
 have hn (j:A.J):((z j).push (A.f j)).NZ:=ht.pow _
 have hz (j:A.J):=(Ten.pi_nz (fun _:A.B j => (z j).push (A.f j))).mpr fun _ => hn j
 have hp:(A.plain z).NZ:=(Ten.pi_nz _).mpr hz
 have h₁:H.logHeight (fun _:A.W => (1:K))=log (Fintype.card A.W)/2:=by
  simp [H.logHeight,H.archNorm_eq,log_sqrt (Nat.cast_nonneg _)]
 have h₂:(A.plain z).logHeight=A.mass L*t.logHeight:=by
  unfold plain
  rw [Ten.logHeight_pi hz]
  simp only [mass,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Ten.logHeight_pi (fun _ => hn j)]
  exact Finset.sum_congr rfl fun _ _ => Ten.logHeight_pow ht _
 rw [← h₂, ← h₁]
 refine Eq.trans ?_ (H.logHeight_prod
  (a:=fun _:A.W => (1:K)) (by simp [funext_iff]) hp)
 let e:(A.film z).I ≃ A.W×(A.plain z).I:=
  { toFun:=fun x => (x.1,A.rotate z x.1 x.2)
    invFun:=fun x => (x.1,(A.rotate z x.1).symm x.2)
    left_inv:=fun x => Prod.ext rfl (symm_apply_apply ..)
    right_inv:=fun x => Prod.ext rfl (apply_symm_apply ..) }
 refine H.logHeight_equiv e (A.film z).val _ fun ⟨w,x⟩ => ?_
 rw [one_mul]; exact A.film_rotate z w x
end Plan
namespace Market
variable {D:Type 1} {scene:D → Scene P}
variable (M:Market page scene (.trivial K))
def Balanced:Prop := ∀ d F,M.test d F → HasBalance False F
variable (hM:M.Balanced)
def place (hM:M.Balanced) {r:ℝ} (hr:0<r) (v:FPlace K):
  Market page scene (placeVal v r hr) where
 test d G := ∃ F,M.test d F∧Local F v hr G
 rad:=M.rad
 witness:=by
  obtain ⟨d,F,hF⟩:=M.witness
  obtain ⟨G,hG,-⟩:=(hM d F hF).one_local v hr
  exact ⟨d,G,F,hF,hG⟩
 val:=by
  rintro _ _ ⟨_,_,hG⟩; exact hG.logVal
 bound:=by
  rintro _ _ ⟨F,hF,hG⟩ i p
  exact (hG.dist ..).trans (M.bound hF i p)
variable [Finite R] [Nonempty P]
lemma place_le {v:FPlace K} {r:ℝ} (hr:0<r) {t} (ht:Ten.BasicAt t v):
  (M.place hM hr v).rate.real t≤M.rate.real t:=by
 by_cases hn:t.NZ
 · refine le_of_forall_pos_le_add fun ε he => Rate.real_le _ hn ?_
   obtain ⟨c,hc,h⟩:=M.rate.cheap_real hn he
   refine ⟨c,hc, ?_⟩
   rintro d G ⟨F,hF,hG⟩ A L
   exact (hG.apply_le (A.twist_basic L ht)).trans (h d F hF A L)
 · rw [Rate.real_of_not_nz _ hn,Rate.real_of_not_nz _ hn]
lemma place_sum (d:Demand P K):
  ∑ v∈d.s,wf v*(M.rate.real d.t-(M.place hM d.pos v).rate.real d.t) ≤
   d.r*d.t.logHeight:=by
 let g:=M.rate.real d.t
 let b v:=(M.place hM d.pos v).rate.real d.t
 let H:=d.r*d.t.logHeight
 let S := ∑ v∈d.s,wf v*(g-b v)
 let W:=1 + ∑ v∈d.s,wf v
 have hW:0<W:=add_pos_of_pos_of_nonneg zero_lt_one
  (Finset.sum_nonneg fun _ _ => (wf_pos _).le)
 suffices hh:g≤g+(H-S)/W by
  have:0≤(H-S)/W:=by linarith
  change S≤H
  linarith [(le_div_iff₀ hW).mp this]
 refine le_of_forall_pos_le_add fun ε he => M.rate.real_le d.test.nz ?_
 obtain ⟨a,ha,h⟩:=M.rate.cheap_real d.test.nz he
 choose c hc hc' using (fun v => show (M.place hM d.pos v).Cheap d.t (b v+ε) from
  Rate.cheap_real (M.place hM d.pos v).rate d.test.nz he)
 let C:=a+d.r + ∑ v∈d.s,wf v*c v
 refine ⟨C/W,div_nonneg (add_nonneg (add_nonneg ha d.pos.le)
  (Finset.sum_nonneg fun v _ => mul_nonneg (wf_pos v).le (hc v))) hW.le, ?_⟩
 intro i F hF A L
 let z:=A.twist L d.t
 have hz:Test z:=A.twist_test L d.test
 let m:=A.mass L
 let p:=A.penalty L
 let E:=F.real z-m*(g+ε)
 have hE:E≤a*p:=
  (sub_le_iff_le_add').mpr (WithBot.coe_le_coe.mp
   ((F.coe_real hz.nz).le.trans (h i F hF A L)))
 obtain ⟨G,hG⟩:=(hM i F hF).answer ⟨z,hz,d.s,d.r,d.pos⟩
 have hb : ∑ v ∈ d.s, wf v * (E + m*(g-b v) - c v*p) ≤ m*H + d.r*p := by
  refine le_trans ?_ (hG.budget.trans ?_)
  · refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (wf_pos _).le
    have : (G v).real z ≤ m*(b v+ε) + c v*p :=
     WithBot.coe_le_coe.mp (((G v).coe_real hz.nz).le.trans
      (hc' v i (G v) ⟨F,hF,hG.loc v hv⟩ A L))
    unfold E loss; dsimp only; linarith only [this]
  · change d.r*z.logHeight≤_
    unfold z H m
    rw [Plan.twist_height _ _ d.test.nz]
    have:log (Fintype.card A.W)/2≤p:=by
     unfold p; linarith only [A.wins,A.penalty_ge_log L]
    linarith only [mul_le_mul_of_nonneg_left this d.pos.le]
 have hmain : W*E ≤ m*(H-S) + C*p := by
  have eq:(∑ v∈d.s,wf v)*E+m*S-(∑ v∈d.s,wf v*c v)*p =
    ∑ v∈d.s,wf v*(E+m*(g-b v)-c v*p):=by
   unfold S
   rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
   exact Finset.sum_congr rfl fun _ _ => by ring
  unfold C W
  linarith only [eq,hb,hE]
 refine (F.coe_real hz.nz).ge.trans (WithBot.coe_le_coe.mpr ?_)
 change F.real z ≤ m*(g + (H-S)/W + ε) + C/W*p
 have:=(le_div_iff₀' hW).mpr hmain
 unfold E at this
 exact (sub_le_iff_le_add.mp this).trans (le_of_eq (by ring))
lemma rich (hM:M.Balanced):M.rate.Rich:=by
 intro d
 let m:=M.place hM d.pos
 choose p hp hp' using fun v => (m v).rate.attain_real (m v).rate_root d.t
 refine ⟨p,fun v => (hp v).logVal,
  fun v t ht => ((hp v).le_real t).trans (M.place_le hM d.pos ht), ?_⟩
 simp only [hp']
 exact M.place_sum hM d
end Market
end CurveBSD.BSD.Flat.Envelope
end
section
open Filter
namespace CurveBSD.BSD.Flat.Envelope
open BSD.H
open Equiv
open Real Filter Filter Topology
variable {P K:Type} [Field K]
namespace Zoom
variable (shrink:ℕ → P → P)
def focus (F:TF P K) (n:ℕ):TF P K:=
 (F.pull (shrink n)).scale (n+1) (by positivity)
lemma focus_real (F:TF P K) (n t):
  (focus shrink F n).real t=(n+1)*F.real (t.push (shrink n)):=by
 simp [focus]
lemma focus_triv {F:TF P K} (hF:F.Triv) (n:ℕ):
  (focus shrink F n).Triv:=
 ((F.pull_triv _).mpr hF).scale ..
abbrev packet (n:ℕ) (t:Ten P K):=t.push (shrink n)^(n+1)
lemma packet_real (n:ℕ) (t:Ten P K) (F:TF P K):
  F.real (packet shrink n t)=(focus shrink F n).real t:=by
 simp [packet,F.real_pow,focus_real]
lemma packet_nz (n:ℕ) {t:Ten P K} (ht:t.NZ):
  (packet shrink n t).NZ:=
 (Ten.NZ.pow (t:=t.push _) ht _)
def Decreasing (F:TF P K):Prop:=
 ∀ t,Antitone fun n => (focus shrink F n).real t
lemma limit_exists {I:Type*} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (f:I → TF P K) (hf : ∀ i,(f i).Triv)
  (h : ∀ t,Antitone fun i => (f i).real t):
  ∃ F,Tendsto f atTop (𝓝 F):=by
 let i:I:=Classical.ofNonempty
 obtain ⟨F,hF⟩:=TF.ultralimit (Ultrafilter.of atTop) f
  (fun x => ⟨LogVal.trivial K x,Eventually.of_forall fun j => by rw [hf j]⟩)
  (fun p q => ⟨(f i).dist p q,Ultrafilter.of_le _
   ((eventually_ge_atTop i).mono fun _ hj =>
    div_le_div_of_nonneg_right (h _ hj) log_two_pos.le)⟩)
 refine ⟨F,TF.tendsto_real_iff.mpr fun t => ?_⟩
 have ht:=TF.tendsto_real_iff.mp hF t
 rw [tendsto_order]
 constructor
 · intro _ he
   refine Eventually.of_forall fun j => he.trans_le (le_of_tendsto ht ?_)
   exact Ultrafilter.of_le _ ((eventually_ge_atTop j).mono fun _ e => h t e)
 · intro _ he
   obtain ⟨j,hj⟩:=(ht.eventually (gt_mem_nhds he)).exists
   exact (eventually_ge_atTop j).mono fun _ h' => (h t h').trans_lt hj
variable [NumberField K] [Places K]
lemma packet_basic (n:ℕ) {t:Ten P K} {v} (ht:t.BasicAt v):
  (packet shrink n t).BasicAt v:=
 Ten.BasicAt.pow (t:=t.push _) ht _
lemma packet_height (n:ℕ) {t:Ten P K} (ht:t.NZ):
  (packet shrink n t).logHeight=(n+1)*t.logHeight:=by
 simpa only [packet,Nat.cast_add,Nat.cast_one] using!
  Ten.logHeight_pow (t:=t.push (shrink n)) ht (n+1)
variable {shrink} {C:Finset P → ℝ} {R:Rate (LogVal.trivial K) C}
variable {F G:TF P K} (hr:R.Root) (hf:R.Exposed F)
variable (hdec : ∀ F,R.Exposed F → Decreasing shrink F)
variable (hl:Tendsto (focus shrink F) atTop (𝓝 G))
omit [NumberField K] [Places K] in
lemma scalar_shift (g:TF P K) (hg:g.Triv) {x:K} (hx:x≠0)
  {t:Ten P K} (ht:t.NZ):
  g.real (Ten.scalar x*t)=g.real t:=by
 rw [← WithBot.coe_eq_coe,g.coe_real (((Ten.scalar_nz x).mpr hx).mul ht),
  g.coe_real ht,g.mul,g.scalar,hg,LogVal.trivial_of_ne hx,zero_add]
include hf hdec hl
omit [NumberField K] [Places K] in
lemma packet_low (n:ℕ) {a t:Ten P K} (ha:a.NZ) (ht:t.NZ):
  F.real a+G.real t≤R.real (a*packet shrink n t):=by
 refine le_trans ?_ (hf.le_real _)
 rw [F.real_mul ha (packet_nz shrink n ht),packet_real]
 exact add_le_add le_rfl (le_of_tendsto (TF.tendsto_real_iff.mp hl t)
  ((eventually_ge_atTop n).mono fun _ e => hdec F hf t e))
include hr
lemma packet_high (s:Finset (Ten P K)) {ε:ℝ} (he:0<ε):
  ∃ a:Ten P K,Test a ∧ ∀ᶠ n:ℕ in atTop, ∀ t∈s,t.NZ →
   R.real (a*packet shrink n t)≤F.real a+G.real t+ε:=by
 classical
 have h : ∀ᶠ n:ℕ in atTop, ∀ t∈s,
   (focus shrink F n).real t≤G.real t+ε/2:=
  s.eventually_all.mpr fun t _ => (TF.tendsto_real_iff.mp hl t).eventually
   (ge_mem_nhds (by linarith))
 obtain ⟨m,hm⟩:=h.exists
 obtain ⟨b,hb,hc⟩:=hf.catalyst (s.image (packet shrink m)) (half_pos he)
 obtain ⟨x,hx,ha⟩:=clear_test hb
 let a:=Ten.scalar x*b
 refine ⟨a,ha,(eventually_ge_atTop m).mono fun n hn t ht ht' => ?_⟩
 obtain ⟨g,hg,heq⟩:=R.attain_real hr (a*packet shrink n t)
 rw [← heq,g.real_mul ha.nz (packet_nz _ _ ht'),packet_real,
  scalar_shift g hg.logVal hx hb,scalar_shift F hf.logVal hx hb]
 have hw:=packet_nz shrink m ht'
 have:=(hg.le _).trans (hc _ (Finset.mem_image_of_mem (packet shrink m) ht))
 rw [g.mul,← g.coe_real hb, ← g.coe_real hw, ← F.coe_real hb, ← F.coe_real hw] at this
 simp only [← WithBot.coe_add,WithBot.coe_le_coe,packet_real] at this
 linarith only [this,hdec g hg t hn,hm t ht]
lemma approximate (hR:R.Rich) (d:Demand P K) (s:Finset (Ten P K))
  {ε:ℝ} (he:0<ε) (he':ε≤1):
  ∃ p:FPlace K → TF P K,
   (∀ v,(p v).logVal=placeVal v d.r d.pos) ∧
   (∀ v∈d.s, ∀ t∈s,t.NZ → t.BasicAt v →
    (p v).real t≤G.real t+(2*((d.r*d.t.logHeight+1)/wf v)+2)) ∧
   ∑ v∈d.s,wf v*loss G (p v) d.t ≤
    d.r*d.t.logHeight+ε*(1 + ∑ v∈d.s,wf v):=by
 classical
 let X:=d.t^(2:ℕ)
 obtain ⟨a,ha,h⟩:=packet_high hr hf hdec hl (insert 1 (insert X s)) he
 have hd:Tendsto (fun n:ℕ => d.r/(n+1)*a.logHeight) atTop (𝓝 0):=by
  have hq:Tendsto (fun n:ℕ => (n:ℝ)+1) atTop atTop:=
   tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
  simpa using ((tendsto_const_nhds (x:=d.r)).div_atTop hq).mul_const a.logHeight
 obtain ⟨n,hn,hn'⟩:=(h.and (hd.eventually (ge_mem_nhds he))).exists
 let r:=d.r/(n+1)
 have hr':0<r:=div_pos d.pos (by positivity)
 have hdil:((n:ℝ)+1)*r=d.r:=mul_div_cancel₀ _ (by positivity)
 let z:=a*packet shrink n d.t
 have hz:Test z:=ha.mul ((d.test.push _).pow _)
 obtain ⟨g,hg₀,hg,hg'⟩:=hR ⟨z,hz,d.s,r,hr'⟩
 let p v:=focus shrink (g v) n
 have hp (v):(p v).logVal=placeVal v d.r d.pos:=by
  have e:(g v).logVal=placeVal v r hr':=hg₀ v
  dsimp only [p,focus]
  rw [TF.scale_logVal,TF.pull_logVal,e]
  rw [placeVal,scale_absScaled]
  simp only [placeVal,hdil]
 let D v:=R.real z-(g v).real z
 let B v:=F.real a-(g v).real a
 have hD0 (v):0≤D v:=sub_nonneg.mpr (hg v _ (hz.basic v))
 have ht:=d.test.nz
 have hD : ∑ v∈d.s,wf v*D v≤d.r*d.t.logHeight+ε:=by
  refine hg'.trans ?_
  change r*z.logHeight≤_
  unfold z
  rw [Ten.logHeight_mul ha.nz (packet_nz _ _ ht),packet_height _ _ ht,
   mul_add, ← mul_assoc,mul_comm r ((n:ℝ)+1),hdil]
  exact (add_comm _ _).le.trans (add_le_add le_rfl hn')
 have lo v:loss G (p v) d.t≤D v-B v:=by
  have:=packet_low hf hdec hl n ha.nz ht
  unfold loss p B D z
  rw [(g v).real_mul ha.nz (packet_nz _ _ ht),packet_real]
  linarith only [this]
 have hi v (t:Ten P K) (h:t∈insert 1 (insert X s)) (ht:t.NZ)
   (hb:t.BasicAt v):(p v).real t≤G.real t+B v+ε:=by
  have:=(hg v _ ((ha.basic v).mul (packet_basic shrink n hb))).trans (hn t h ht)
  rw [(g v).real_mul ha.nz (packet_nz _ _ ht),packet_real] at this
  unfold p B; linarith only [this]
 refine ⟨p,hp,fun v hv t ht' ht'' hb => ?_, ?_⟩
 · refine (hi v t (by simp [ht']) ht'' hb).trans ?_
   have hu:=hi v X (by simp) (ht.pow 2) ((d.test.basic v).pow 2)
   unfold X at hu
   rw [TF.real_pow,TF.real_pow,Nat.cast_ofNat] at hu
   have hdiv:D v≤(d.r*d.t.logHeight+1)/wf v:=by
    rw [le_div_iff₀' (wf_pos v)]
    exact le_trans (Finset.single_le_sum (f:=fun v => wf v*D v)
     (fun _ _ => mul_nonneg (wf_pos _).le (hD0 _)) hv)
     (hD.trans (add_le_add le_rfl he'))
   have:=lo v; unfold loss at this
   linarith only [hu,hdiv,this,he']
 · trans ∑ v∈d.s,(wf v*D v+wf v*ε)
   · refine Finset.sum_le_sum fun v _ => ?_
     rw [← mul_add]
     refine mul_le_mul_of_nonneg_left ((lo v).trans ?_) (wf_pos _).le
     have:=hi v 1 (by simp) Test.one.nz (Test.one.basic v)
     rw [TF.real_one,TF.real_one] at this
     linarith only [this]
   rw [Finset.sum_add_distrib, ← Finset.sum_mul]
   linarith only [hD]
lemma balance (hR:R.Rich):HasBalance False G:=by
 classical
 refine ⟨TF.isClosed_triv.mem_of_tendsto hl
  (Eventually.of_forall (focus_triv shrink hf.logVal)),fun d => ?_⟩
 choose p hp hb hu using (fun i:ℕ×Finset (Ten P K) =>
  approximate hr hf hdec hl hR d i.2 (ε:=1/(i.1+1)) (by positivity)
   (one_div_le_one_div_of_le zero_lt_one (by simp) |>.trans (by simp)))
 let c (v:FPlace K):=2*((d.r*d.t.logHeight+1)/wf v)+2
 refine answer_limit (Ultrafilter.of atTop) d p tendsto_const_nhds
  (fun v _ => Eventually.of_forall fun i => hp i v)
  (fun v hv => ⟨max (c v) 0,fun t ht => Ultrafilter.of_le _ ?_⟩)
  (fun ε he => Ultrafilter.of_le _ ?_)
  False.elim
 · refine (eventually_ge_atTop (0,{t})).mono fun i h => ?_
   by_cases hn:t.NZ
   · exact (hb i v hv t (h.2 (Finset.mem_singleton_self _)) hn ht).trans
      (add_le_add le_rfl (le_max_left ..))
   · rw [TF.real_eq_zero _ hn,TF.real_eq_zero _ hn,zero_add]
     exact le_max_right _ _
 · obtain ⟨n,hn⟩:=eventually_atTop.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
     (1 + ∑ v∈d.s,wf v)).eventually (ge_mem_nhds (by simpa using he)))
   exact (eventually_ge_atTop (n,∅)).mono fun i hi =>
    (hu i).trans (add_le_add le_rfl (hn i.1 hi.1))
end Zoom
end CurveBSD.BSD.Flat.Envelope
end
section
open Filter
namespace CurveBSD
namespace BSD.Flat.Envelope
open H Real WithLp
open scoped NNReal
structure Fan (X:Type) where
 page:Fin 3
 base:X
 ht:ℝ≥0
abbrev Star (X:Type):=WithLp 2 (X×Tripod)
variable {K X:Type} [Field K]
namespace Fan
def point (p:Fan X):Star X:=
 toLp 2 (p.base,Tripod.ray p.page p.ht)
def lift (p:Star X):Fan X:=
 ⟨p.snd.leg,p.fst,p.snd.rad,p.snd.nonneg⟩
@[simp] lemma point_lift (p:Star X):(lift p).point=p:=by
 change toLp 2 (p.fst,Tripod.ray p.snd.leg p.snd.rad)=p
 rw [Tripod.ray_leg_rad]; rfl
variable [MetricSpace X] [Zero X]
instance:Zero (Fan X):=⟨⟨0,0,0⟩⟩
instance:Dist (Fan X):=⟨fun p q => dist p.point q.point⟩
def anchor (i:Fin 3):Fan X:=⟨i,0,1⟩
def Straight (F:TF (Fan X) K):Prop:=
 (∀ i x y (a b:ℝ≥0),F.dist ⟨i,x,a⟩ ⟨i,y,b⟩ = √(dist x y^2+((a:ℝ)-b)^2)) ∧
 ∀ i j x,F.dist ⟨i,x,0⟩ ⟨j,x,0⟩=0
def Full (F:TF (Fan X) K):Prop:=
 ∀ i j:Fin 3,i≠j → F.dist (anchor i) (anchor j)=2
end Fan
lemma dist_prod {A B:Type} [Dist A] [Dist B] (x y:WithLp 2 (A×B)):
  dist x y = √(dist x.fst y.fst^2+dist x.snd y.snd^2):=by
 rw [prod_dist_eq_add (by norm_num),sqrt_eq_rpow]
 norm_num
lemma dist_sq_prod {A B:Type} [Dist A] [Dist B] (x y:WithLp 2 (A×B)):
  dist x y^2=dist x.fst y.fst^2+dist x.snd y.snd^2:=by
 rw [dist_prod,sq_sqrt (by positivity)]
lemma dist_sq_pi {I:Type} {A:I → Type} [Fintype I] [∀ i,Dist (A i)]
  (x y:PiLp 2 A):
  dist x y^2 = ∑ i,dist (x i) (y i)^2:=by
 have:dist x y = √(∑ i,dist (x i) (y i)^2):=by
  rw [PiLp.dist_eq_sum (by norm_num),sqrt_eq_rpow]
  norm_num
 rw [this]; exact sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
namespace Fan
variable [MetricSpace X]
lemma dist_eq (p q:Fan X):
  dist p q = √(dist p.base q.base^2 +
   (if p.page=q.page then (p.ht:ℝ)-q.ht else (p.ht:ℝ)+q.ht)^2):=by
 change dist p.point q.point=_
 rw [dist_prod]
 simp only [point,WithLp.fst,WithLp.snd,ofLp_toLp]
 rw [Tripod.dist_ray _ _ p.ht.coe_nonneg q.ht.coe_nonneg]
 split <;> simp
namespace Straight
variable {F:TF (Fan X) K} (h:Straight F)
include h
lemma vertical (i x a b):
  F.dist ⟨i,x,a⟩ ⟨i,x,b⟩ = |(a:ℝ)-b| := by
 simp [h.1,sqrt_sq_eq_abs]
lemma up (i j x a b):
  F.dist ⟨i,x,a⟩ ⟨j,x,b⟩≤(a:ℝ)+b:=by
 refine (F.dist_triangle _ ⟨i,x,0⟩ _).trans
  ((add_le_add le_rfl (F.dist_triangle _ ⟨j,x,0⟩ _)).trans ?_)
 simp [h.2,h.vertical]
variable [Zero X] (g:Full F)
lemma anchor_le (i j):F.dist (anchor i) (anchor j)≤2:=
 (h.up ..).trans (by norm_num)
include g
lemma diam {i j} (hij:i≠j) (t:ℝ≥0) (ht:1≤(t:ℝ)):
  (t:ℝ)+t≤F.dist ⟨i,0,t⟩ ⟨j,0,t⟩:=by
 have ht':0<(t:ℝ):=by linarith
 have hb k:F.Between (t:ℝ)⁻¹ ⟨k,0,0⟩ ⟨k,0,t⟩ (anchor k):=by
  simp only [TF.Between,anchor,h.vertical]
  rw [NNReal.coe_zero,NNReal.coe_one,abs_of_nonpos (by linarith),
   abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),
   zero_sub,neg_neg,zero_sub,neg_neg,sub_mul,inv_mul_cancel₀ ht'.ne']
  constructor <;> linarith
 have hd:=F.dist_convex ⟨by positivity,inv_le_one_of_one_le₀ ht⟩ (hb i) (hb j)
 rw [h.2,g _ _ hij,mul_zero,zero_add, ← div_eq_inv_mul,le_div_iff₀ ht'] at hd
 linarith
lemma opposite {i j} (hij:i≠j) (x:X) (a b:ℝ≥0):
  F.dist ⟨i,x,a⟩ ⟨j,x,b⟩=(a:ℝ)+b:=by
 apply le_antisymm (h.up ..)
 refine le_of_forall_pos_le_add fun ε he => ?_
 let c:=dist 0 x^2/ε
 have hc0:0≤c:=by unfold c; positivity
 have hc:dist 0 x^2=c*ε:=(div_mul_cancel₀ _ he.ne').symm
 obtain ⟨t,ht⟩ : ∃ t:ℝ≥0,1+c+((a:ℝ)+b)≤t:=
  ⟨⟨_,by positivity⟩,le_rfl⟩
 have ha:=a.coe_nonneg
 have hb:=b.coe_nonneg
 have bound (k) (s:ℝ≥0) (hs:c+(s:ℝ)≤t):
   F.dist ⟨k,0,t⟩ ⟨k,x,s⟩≤t-(s:ℝ)+ε/2:=by
  rw [h.1,sqrt_le_iff]
  constructor
  · linarith
  · nlinarith only [hc,mul_le_mul_of_nonneg_right hs he.le,sq_nonneg ε]
 linarith only [h.diam g hij t (by linarith),bound i a (by linarith),
  bound j b (by linarith),F.dist_triangle ⟨i,0,t⟩ ⟨i,x,a⟩ ⟨j,0,t⟩,
  F.dist_triangle ⟨i,x,a⟩ ⟨j,x,b⟩ ⟨j,0,t⟩,F.dist_comm ⟨j,0,t⟩ ⟨j,x,b⟩]
lemma cross {i j} (hij:i≠j) (x y:X) (a b:ℝ≥0):
  F.dist ⟨i,x,a⟩ ⟨j,y,b⟩ = √(dist x y^2+((a:ℝ)+b)^2):=by
 let d:=a+b
 have hd:(d:ℝ)=(a:ℝ)+b:=by simp [d]
 rw [← hd]
 have r:0≤(d:ℝ):=by positivity
 have hm:(1/2:ℝ)∈Set.Icc (0:ℝ) 1:=by constructor <;> norm_num
 apply le_antisymm
 · refine (F.dist_convex hm (x:=⟨j,x,b⟩) (x':=⟨j,y,b+d⟩)
    (y:=⟨i,x,a+d⟩) (y':=⟨i,y,a⟩) ?_ ?_).trans ?_
   · rw [TF.Between,h.opposite g hij.symm,h.opposite g hij.symm,h.vertical,
      NNReal.coe_add,abs_of_nonpos (by linarith)]
     constructor <;> linarith
   · rw [TF.Between,h.vertical,h.opposite g hij.symm,h.opposite g hij.symm,
      NNReal.coe_add,abs_of_nonneg (by linarith)]
     constructor <;> linarith
   · rw [h.1,h.1,NNReal.coe_add b d,NNReal.coe_add a d,sub_add_cancel_left, add_sub_cancel_left,neg_sq]

     linarith
 · have h1:F.Between (1/2) ⟨i,x,a⟩ ⟨i,x,a+d+d⟩ ⟨i,x,a+d⟩:=by
    simp only [TF.Between,h.vertical,NNReal.coe_add]
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    constructor <;> linarith
   have h2:F.Between (1/2) ⟨j,y,b⟩ ⟨i,y,a+d⟩ ⟨i,y,a⟩:=by
    rw [TF.Between,h.opposite g hij.symm,h.opposite g hij.symm,h.vertical,
     NNReal.coe_add,abs_of_nonpos (by linarith)]
    constructor <;> linarith
   have:=F.dist_convex hm h1 h2
   rw [h.1,h.1 i x y] at this
   simp only [NNReal.coe_add,add_sub_cancel_left] at this
   linarith only [this]
lemma realizes:F.Realizes:=by
 rintro ⟨i,x,a⟩ ⟨j,y,b⟩
 rw [dist_eq]
 dsimp
 by_cases hij:i=j
 · subst j
   rw [h.1,ite_eq_left rfl]
 · rw [h.cross g hij,ite_eq_right hij]
end Straight
end Fan
end BSD.Flat.Envelope
namespace BSD.Flat.Envelope
open H Real WithLp Filter Filter Topology
variable {K X:Type} [Field K]
def Provides (K X:Type) [Field K] [NumberField K] [Places K]
  [Dist X] (strong:Prop:=False):Prop:=
 ∃ F:TF X K,F.Realizes∧HasBalance strong F
structure Radial [Zero X] [Dist X] (dil:ℝ → X → X):Prop where
 zero (x):dist (dil 0 x) 0=0
 ray (x : X) {r s} : 0 ≤ r → 0 ≤ s →
  dist (dil r x) (dil s x) = |r-s| * dist x 0
 dist_eq {r}:0≤r → ∀ x y,dist (dil r x) (dil r y)=r*dist x y
structure Tracks [Zero X] [Dist X] (dil:ℝ → X → X) (F:TF X K):Prop where
 zero (x):F.dist (dil 0 x) 0=0
 ray (x : X) {r s} : 0 ≤ r → 0 ≤ s →
  F.dist (dil r x) (dil s x) = |r-s| * dist x 0
abbrev Size:=Set.Ioi (0:ℝ)
variable {dil:ℝ → X → X} {F:TF X K}
def lens (dil:ℝ → X → X) (F:TF X K) (r:Size):=
 (F.pull (dil (r:ℝ)⁻¹)).scale r r.property
lemma lens_real (dil:ℝ → X → X) (F:TF X K) (r t):
  (lens dil F r).real t=(r:ℝ)*F.real (t.push (dil (r:ℝ)⁻¹)):=by simp [lens]
def shrink (dil:ℝ → X → X) (n:ℕ):=dil ((n:ℝ)+1)⁻¹
namespace Tracks
variable [Zero X] [Dist X] (h:Tracks dil F) (ht:F.Triv)
include h ht
lemma zero_le (t:Ten X K):F.real (t.push (dil 0))≤0:=by
 let G:=F.pull (dil 0)
 have hG:G.Triv:=(F.pull_triv _).mpr ht
 have hd (x y):G.dist x y=0:=by
  apply le_antisymm _ (G.dist_nonneg ..)
  rw [TF.pull_dist]
  refine (F.dist_triangle _ 0 _).trans ?_
  rw [h.zero,F.dist_comm,h.zero,zero_add]
 have hw s:G.width s=0:=
  le_antisymm ((G.width_le_sum s 0).trans (by simp [hd])) (G.width_nonneg s)
 exact (hG.real_bound t t.on_support).trans (by rw [hw,zero_mul])
lemma antitone (t:Ten X K):Antitone fun r => (lens dil F r).real t:=by
 rintro ⟨r,hr⟩ ⟨s,hs⟩ (hrs : r ≤ s)
 change 0<r at hr; change 0<s at hs
 have hc:r/s∈Set.Icc (0:ℝ) 1:=⟨by positivity,(div_le_one hs).mpr hrs⟩
 have hb x:F.Between (r/s) (dil 0 x) (dil r⁻¹ x) (dil s⁻¹ x):=by
  have hi:=one_div_le_one_div_of_le hr hrs
  rw [one_div,one_div] at hi
  rw [TF.Between,h.ray _ le_rfl (by positivity),h.ray _ le_rfl (by positivity),
   h.ray _ (by positivity) (by positivity)]
  rw [abs_of_nonpos (sub_nonpos.mpr (by positivity)),
   abs_of_nonpos (sub_nonpos.mpr (by positivity)),abs_of_nonpos (sub_nonpos.mpr hi)]
  constructor <;> apply le_of_eq <;> field_simp <;> ring
 have hu:=F.convex_of_between t hc hb
 simp only [lens_real]
 refine (mul_le_mul_of_nonneg_left ((hu.trans (add_le_add
  (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.2) (h.zero_le ht t)) le_rfl)))
  hs.le).trans ?_
 rw [zero_add,← mul_assoc,mul_div_cancel₀ _ hs.ne']
end Tracks
lemma lens_triv (h:F.Triv) (r:Size):(lens dil F r).Triv:=
 ((F.pull_triv _).mpr h).scale ..
lemma limit_realizes [Dist X] {I:Type*} {l:Filter I} [l.NeBot] {f:I → TF X K}
  (hl:Tendsto f l (𝓝 F)) (h : ∀ i,(f i).Realizes):F.Realizes:=
 fun x y => tendsto_nhds_unique_of_eventuallyEq
  (((TF.continuous_dist x y).tendsto _).comp hl) tendsto_const_nhds
  (Eventually.of_forall fun i => h i x y)
lemma limit_homog (hd : ∀ {a b},0≤a → 0≤b → ∀ x,dil a (dil b x)=dil (a*b) x)
  {G:TF X K} (hl:Tendsto (lens dil F) atTop (𝓝 G)):
  G.Homogeneous dil:=by
 intro a ha t
 let f (r:Size):Size:=⟨r/a,div_pos r.property ha⟩
 have hf:Tendsto f atTop atTop:=by
  rw [tendsto_atTop]
  intro b
  exact (eventually_ge_atTop (⟨b*a,mul_pos b.property ha⟩:Size)).mono
   fun r h => (le_div_iff₀ ha).mpr h
 refine tendsto_nhds_unique_of_eventuallyEq (TF.tendsto_real_iff.mp hl (t.push _))
  ((TF.tendsto_real_iff.mp (hl.comp hf) t).const_mul a) (Eventually.of_forall fun r => ?_)
 simp only [lens_real,Ten.push_push,Function.comp_apply,f]
 rw [← mul_assoc,mul_div_cancel₀ _ ha.ne',inv_div,div_eq_inv_mul]
 simp only [hd (inv_nonneg.mpr (le_of_lt (show 0<(r:ℝ) from r.property))) ha.le]
def natSize (n:ℕ):Size:=⟨n+1,show 0<(n:ℝ)+1 by positivity⟩
lemma Tracks.decreasing [Zero X] [Dist X] (h:Tracks dil F) (ht:F.Triv):
  Zoom.Decreasing (shrink dil) F:=by
 intro t m n e
 have hs:natSize m≤natSize n:=
  show (m:ℝ)+1≤n+1 from add_le_add (Nat.cast_le.mpr e) le_rfl
 exact h.antitone ht t hs
namespace Radial
variable [Zero X] [Dist X] (h:Radial dil)
include h
lemma tracks (hf:F.Realizes):Tracks dil F where
 zero x:=(hf ..).trans (h.zero x)
 ray x _ _ hr hs:=(hf ..).trans (h.ray x hr hs)
lemma lens_realizes (hf:F.Realizes) (r):(lens dil F r).Realizes:=by
 intro x y
 have hr:0<(r:ℝ):=r.property
 rw [lens,TF.scale_dist,TF.pull_dist,hf,h.dist_eq (by positivity),
  ← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
variable [NumberField K] [Places K]
lemma homog (hd : ∀ {a b},0≤a → 0≤b → ∀ x,dil a (dil b x)=dil (a*b) x)
  {b:Prop} (hp:Provides K X b):
  ∃ G:TF X K,G.Realizes∧HasBalance b G∧G.Homogeneous dil:=by
 obtain ⟨G,hf,hb⟩:=hp
 obtain ⟨H,hl⟩:=Zoom.limit_exists (lens dil G) (lens_triv hb.triv)
  ((h.tracks hf).antitone hb.triv)
 refine ⟨H,limit_realizes hl (h.lens_realizes hf), ?_,limit_homog hd hl⟩
 exact HasBalance.limit (Ultrafilter.of atTop) (hl.mono_left (Ultrafilter.of_le _))
  fun _ => (hb.pull _).scale ..
lemma provides {C:Finset X → ℝ} {R:Rate (.trivial K) C}
  (hr:R.Root) (hb:R.Rich) (ht : ∀ F,R.Exposed F → Tracks dil F)
  (he:R.Exposed F) (hf:F.Realizes):Provides K X:=by
 have hdec G (e:R.Exposed G):=(ht G e).decreasing e.logVal
 obtain ⟨G,hl⟩:=Zoom.limit_exists (Zoom.focus (shrink dil) F)
  (Zoom.focus_triv _ he.logVal) (hdec F he)
 exact ⟨G,limit_realizes hl (fun n => h.lens_realizes hf (natSize n)),
  Zoom.balance hr he hdec hl hb⟩
end Radial
lemma Provides.pull [NumberField K] [Places K] {Y:Type} [Dist X] [Dist Y]
  {b:Prop} (h:Provides K X b) (f:Y → X) (hf : ∀ y z,dist (f y) (f z)=dist y z):
  Provides K Y b:=by
 obtain ⟨G,hg,hb⟩:=h
 exact ⟨G.pull f,fun y z => by rw [TF.pull_dist,hg,hf],hb.pull f⟩
namespace Fan
def scale (dil:ℝ → X → X) (r:ℝ) (p:Fan X):Fan X:=
 ⟨p.page,dil r p.base,r.toNNReal*p.ht⟩
variable [MetricSpace X] [Zero X]
lemma dist_zero (p:Fan X):
  dist p 0 = √(dist p.base 0^2+(p.ht:ℝ)^2):=by
 change dist p ⟨0,0,0⟩=_
 simp [dist_eq]
lemma radial (h:Radial dil):Radial (scale dil) where
 zero x:=by simp [dist_zero,scale,h.zero]
 ray x r s hr hs:=by
  rw [dist_zero,dist_eq]
  simp only [scale,NNReal.coe_mul,coe_toNNReal _ hr,coe_toNNReal _ hs,
   ite_true,h.ray x.base hr hs]
  rw [← sub_mul,mul_pow,mul_pow,sq_abs,← mul_add,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
 dist_eq {r} hr x y:=by
  rw [dist_eq,dist_eq]
  simp only [scale,NNReal.coe_mul,coe_toNNReal _ hr,h.dist_eq hr]
  rw [← mul_sub, ← mul_add, ← apply_ite (r * ·),mul_pow,mul_pow,
   ← mul_add,sqrt_mul (sq_nonneg _),sqrt_sq hr]
lemma Straight.tracks {G:TF (Fan X) K} (hg:Straight G) (h:Radial dil):
  Tracks (scale dil) G where
 zero x:=by
  simp only [scale,toNNReal_zero,zero_mul,dist_eq_zero.mp (h.zero x.base)]
  exact hg.2 ..
 ray x r s hr hs:=by
  rw [← (radial h).ray x hr hs,dist_eq]
  simp only [scale,hg.1,ite_true]
end Fan
variable {B D:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [Fintype D]
lemma space_radial:Radial (X:=Space B D) Space.dilate where
 zero x:=by
  obtain ⟨P,⟨a,rfl⟩,_⟩:=Pages.two x x
  simp [P.dilate_place le_rfl]
 ray x r s hr hs:=by
  obtain ⟨P,⟨a,rfl⟩,_⟩:=Pages.two x x
  rw [P.dilate_place hr,P.dilate_place hs, ← P.place_zero,P.dist_place,P.dist_place,
   dist_eq_norm, ← sub_smul,norm_smul,dist_zero_right,Real.norm_eq_abs]
 dist_eq {r} hr x y:=by
  obtain ⟨P,⟨a,rfl⟩,⟨b,rfl⟩⟩:=Pages.two x y
  rw [P.dilate_place hr,P.dilate_place hr,P.dist_place,P.dist_place,
   dist_eq_norm, ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,dist_eq_norm]
omit [Fintype D] in
lemma space_mul {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : Space B D) :
  Space.dilate r (Space.dilate s x)=Space.dilate (r*s) x:=by
 obtain ⟨P,⟨a,rfl⟩,_⟩:=Pages.two x x
 rw [P.dilate_place hs,P.dilate_place hr,P.dilate_place (mul_nonneg hr hs),mul_smul]
end BSD.Flat.Envelope
end CurveBSD
end
section
open Filter
namespace CurveBSD
namespace BSD.Flat.Envelope.Extend
open Filter Filter
variable {P K L:Type} [Field K] [Field L] [Algebra K L]
variable {F:TF P K} {l:LogVal L}
section
def Compatible (F:TF P K) (l:LogVal L):Prop:=
 ∀ x,l (algebraMap K L x)=F.logVal x
variable (L) in
abbrev send (t:Ten P K):Ten P L:=
 t.mapCoeff (algebraMap K L)
lemma send_pow (t:Ten P K) (n:ℕ):
  send L (t^n)=(send L t)^n:=
 congrArg (t^n).tensor (show
  (fun i => algebraMap K L ((t^n).val i))=((send L t)^n).val from by
   funext i; rw [Ten.pow_val,Ten.pow_val,map_prod])
def Leaf (F:TF P K) (l:LogVal L) (u:Ten P L) (r:ℝ):Prop:=
 ∃ (t:Ten P K) (z:L) (k:Ker t.toBox u.toBox L),
  l.Allows k∧F t+l z≤(r:WithBot ℝ) ∧
   u.val=z•k.act (send L t).val
variable (h:Compatible F l)
def base (h:Compatible F l):Base P l where
 leaf:=Leaf F l
 scalar x r:=by
  constructor
  · rintro ⟨t,z,k,hk,he,hx⟩
    have eq:x=z*k.act (send L t).val ():=congrFun hx ()
    rw [eq,l.map_mul,add_comm]
    exact (add_le_add (hk.act_le (x:=(send L t).val)
     (fun i => (h _).trans_le (F.entry_le t i)) _) le_rfl).trans he
  · intro hx
    refine ⟨1,x,_,l.allows_id _,by simpa,?_⟩
    rw [Ker.act_id]
    funext i
    change x=x*algebraMap K L 1
    simp
 restrict:=by
  rintro _ _ _ ⟨_,_,_,hk,he,hx⟩ ⟨_,hg,hy⟩
  exact ⟨_,_,_,hk.trans hg,he,by rw [← hy,hx,Ker.act_smul,Ker.act_trans]⟩
 mul:=by
  rintro _ _ _ _ ⟨t,z,k,hk,he,hx⟩ ⟨t',z',k',hk',he',hx'⟩
  refine ⟨t*t',z*z',_,hk.prod hk',?_,?_⟩
  · rw [F.mul,l.map_mul,add_add_add_comm]; exact add_le_add he he'
  · funext i
    rw [Ten.mul_val,hx,hx']
    have e:(send L (t*t')).val=(send L t*send L t').val:=
     funext fun _ => map_mul ..
    rw [e,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Ker.prod_act_val (send L t) (send L t') k k' i]
    exact mul_mul_mul_comm ..
variable {c:ℝ}
def Safe (h:Compatible F l) (c:ℝ):Prop:=
 ∀ (t:Ten P K) (r:ℝ),(base h).Wrap c (send L t) r → F t≤(r:WithBot ℝ)
lemma Safe.extend {h:Compatible F l} (hs:Safe h c) (hc:0≤c):
  ∃ G:TF P L,G.logVal=l∧G.pullCoeff (algebraMap K L)=F:=by
 let R:=(base h).rate c hc
 have agree (t:Ten P K) (r):R.cheap (send L t) r ↔ F t≤(r:WithBot ℝ):=by
  refine ⟨hs _ _,fun ht => .leaf ?_⟩
  exact ⟨t,1,_,l.allows_id _,by simpa,by rw [Ker.act_id,one_smul]⟩
 obtain ⟨G,hG,_,he⟩:=R.preserve F (send L)
  (fun _ _ => Ten.mapCoeff_mul ..) (fun _ _ => send_pow ..) agree
 exact ⟨G,hG,TF.ext he⟩
end
variable (h:Compatible F l) {c:ℝ}
private lemma safe_of_gap (hc:0≤c) (C:ℝ)
  (hb : ∀ (t:Ten P K) (r:ℝ),
   (base h).Wrap c (send L t) r → F t ≤ ↑(r+C)):Safe h c:=by
 intro t r w
 by_cases ht:t.NZ
 · rw [← F.coe_real ht,WithBot.coe_le_coe]
   by_contra! he
   obtain ⟨n,hn⟩:=exists_nat_gt (C/(F.real t-r))
   have wn:=((base h).rate c hc).pow w n
   rw [← send_pow] at wn
   have g:=hb _ _ wn
   rw [← F.coe_real (t:=t^n) (by simp [ht]),F.real_pow,WithBot.coe_le_coe] at g
   linarith [(div_lt_iff₀ (sub_pos.mpr he)).mp hn]
 · rw [(F.eq_bot_iff _).mpr ht]; exact bot_le
private lemma Compatible.sub (h:Compatible F l) (E:IntermediateField K L):
  Compatible F (l.pull E.val.toRingHom):=fun x => h x
private def kerDescend {a b:Box P} (E:IntermediateField K L) (k:Ker a b L)
  (hk : ∀ i j,k.val i j∈E):Ker a b E where
 val i j:=⟨_,hk i j⟩
 sep:=fun s x y => Subtype.ext (k.sep s x y)
private abbrev gen (K:Type) [Field K] {L:Type} [Field L] [Algebra K L] (s:Finset L):=
 IntermediateField.adjoin K (s:Set L)
variable (K) in
private lemma eventually_gen (x:L) : ∀ᶠ s in atTop,x∈gen K s:=by
 filter_upwards [eventually_ge_atTop ({x}:Finset L)] with s hs
 exact IntermediateField.subset_adjoin _ _ (hs (by simp))
private lemma descend {a:Box P} {x:a.I → L} {r:ℝ}
  (w:(base h).Tree c a x r) : ∀ᶠ s in atTop, ∃ y:a.I → gen K s,
   (∀ i,(y i:L)=x i)∧(base (h.sub (gen K s))).Tree c a y r:=by
 induction w with
 | leaf w =>
   obtain ⟨t,z,k,hk,he,hx⟩:=w
   filter_upwards [eventually_gen K z,eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_gen K (k.val i j)] with s hz hall
   let E:=gen K s
   let k':=kerDescend E k hall
   let z':E:=⟨z,hz⟩
   refine ⟨z'•k'.act (send E t).val, ?_, .leaf ?_⟩
   · intro i
     change z*E.val.toRingHom (k'.act (send E t).val i)=_
     rw [← Ker.map_act]
     exact (congrFun hx i).symm
   · exact ⟨t,z',k',hk,he,rfl⟩
 | mono _ e ih =>
   filter_upwards [ih] with s hs
   obtain ⟨y,hy,h⟩:=hs; exact ⟨y,hy,.mono h e⟩
 | add _ _ ix iy =>
   filter_upwards [ix,iy] with s hs hs'
   obtain ⟨y,hy,h⟩:=hs; obtain ⟨y',hy',h'⟩:=hs'
   exact ⟨y+y',fun i => congrArg₂ (·+·) (hy i) (hy' i),.add h h'⟩
private lemma safe_of_finite [Algebra.IsAlgebraic K L]
  (hs : ∀ E:IntermediateField K L,FiniteDimensional K E → Safe (h.sub E) c):
  Safe h c:=by
 intro t r w
 obtain ⟨s,y,hy,w'⟩:=(descend h w).exists
 have e:y=(send (gen K s) t).val:=funext fun i => Subtype.ext (hy i)
 subst y
 exact hs (gen K s) (IntermediateField.finiteDimensional_adjoin
  (fun _ _ => Algebra.IsIntegral.isIntegral _)) t r w'
private lemma safe_empty [IsEmpty P] (hc:0≤c):Safe h c:=by
 intro t r w
 have e (i):F.logVal (t.val i)≤(r:WithBot ℝ):=
  (h _).symm.trans_le ((base h).entry_le hc w i)
 simpa using F.entry_bound t (s := ∅) (fun p => isEmptyElim p) e
private lemma log_prod {I:Type} (l:LogVal L) (s:Finset I) (f:I → L):
  l (∏ i∈s,f i) = ∑ i∈s,l (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih => rw [Finset.prod_insert hi,l.map_mul,ih,Finset.sum_insert hi]
section
variable [Fintype P] [DecidableEq P]
 {J:Type} [Fintype J] (b:Module.Basis J K L) (π:L →ₗ[K] K)
private lemma expansion (z:L) (f:P → L):
  π (z * ∏ p,f p) =
   ∑ u:P → J,π (z * ∏ p,b (u p)) * ∏ p,b.coord (u p) (f p):=by
 have e : ∏ p,f p = ∑ u:P → J, ∏ p,b.coord (u p) (f p)•b (u p):=by
  rw [← Fintype.prod_sum (fun p j => b.coord j (f p)•b j)]
  exact Finset.prod_congr rfl fun _ _ => (b.sum_repr _).symm
 rw [e,Finset.mul_sum,map_sum]
 refine Finset.sum_congr rfl fun u _ => ?_
 simp only [Algebra.smul_def,Finset.prod_mul_distrib,← map_prod]
 rw [mul_left_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
variable [Nonempty P]
private lemma projected_kernel {a d:Box P} {D:ℝ}
  (hc : ∀ j x,F.logVal (b.coord j x)≤l x+D)
  (hp : ∀ (u:P → J) z,F.logVal (π (z * ∏ p,b (u p)))≤l z+D)
  {k:Ker a d L} (hk:l.Allows k) (z:L):
  ∃ m:(P → J) → Ker a d K,
   (∀ i j,π (z*k.val i j) = ∑ u,(m u).val i j) ∧
   ∀ u i j,F.logVal ((m u).val i j)≤l z + ↑(D + ∑ _p:P,D):=by
 obtain ⟨f,hf,rfl⟩:=(show k.In l.gate from hk).factor
 refine ⟨fun u => π (z * ∏ p,b (u p))•Ker.ofFactors
  (fun p x y => b.coord (u p) (f p x y)),fun i j => ?_,fun u i j => ?_⟩
 · simp only [Ker.ofFactors_val,Ker.smul_val]; exact expansion ..
 · rw [Ker.smul_val,Ker.ofFactors_val,F.logVal.map_mul,log_prod,WithBot.coe_add,
    WithBot.coe_sum,← add_assoc]
   refine add_le_add (hp u z) (Finset.sum_le_sum fun p _ => ?_)
   exact (hc _ _).trans (add_le_of_nonpos_left (hf p _ _))
private lemma safe_basis {D:ℝ} (hc:Allowance F c) (hπ:π 1=1)
  (hcoord : ∀ j x,F.logVal (b.coord j x)≤l x+D)
  (hp : ∀ (u:P → J) z,F.logVal (π (z * ∏ p,b (u p)))≤l z+D):
  Safe h c:=by
 let A:=D + ∑ _p:P,D
 let C:=A+F.width (full P)*Real.log (Finset.univ:Finset (P → J)).card
 have project (d:Box P) (x:d.I → L) (r)
   (w:(base h).Tree c d x r):
   F (d.tensor (π∘x)) ≤ ↑(r+C):=by
  induction w with
  | @leaf x r w =>
    obtain ⟨t,z,k,hk,he,hx⟩:=w
    obtain ⟨m,hm,hb⟩:=projected_kernel b π hcoord hp hk z
    have eq:π∘x = ∑ u,(m u).act t.val:=by
     let:=Fintype.ofFinite t.I
     funext j
     change π ((d.tensor x).val j)=_
     rw [hx,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
     simp only [Ker.act_apply,finsum_eq_sum_of_fintype]
     rw [Finset.mul_sum,map_sum,Finset.sum_comm (f:=fun u i => t.val i*(m u).val i j)]
     exact Finset.sum_congr rfl fun i _ => by
      change π (z*(algebraMap K L (t.val i)*_))=_
      rw [mul_left_comm,← Algebra.smul_def,map_smul,hm,smul_eq_mul,Finset.mul_sum]
    unfold C
    rw [eq,← add_assoc,WithBot.coe_add]
    apply F.sum_le d.on_full
    intro u _
    refine (F.act_bound _ _ (hb u)).trans ?_
    rw [← add_assoc]; exact add_le_add he le_rfl
  | mono _ e ih => exact ih.trans (WithBot.coe_le_coe.mpr (add_le_add e le_rfl))
  | @add x y _ _ _ ix iy =>
    rw [show π∘(x+y)=π∘x+π∘y from funext fun _ => map_add ..,add_right_comm]
    exact hc.add ix iy
 apply safe_of_gap h hc.nonneg C
 intro t r w
 have e:π∘(send L t).val=t.val:=by
  funext i; change π (algebraMap K L _)=_
  rw [Algebra.algebraMap_eq_smul_one,map_smul,hπ,smul_eq_mul,mul_one]
 have:=project t.toBox (send L t).val r w
 rw [e] at this
 exact this
end
private lemma safe_linear [Finite P] [FiniteDimensional K L] (hc:Allowance F c)
  (hb : ∀ φ:L →ₗ[K] K, ∃ D:ℝ, ∀ x,F.logVal (φ x)≤l x+D):
  Safe h c:=by
 classical
 cases isEmpty_or_nonempty P
 · exact safe_empty h hc.nonneg
 let:=Fintype.ofFinite P
 obtain ⟨π,hπ⟩:=(Algebra.linearMap K L).exists_leftInverse_of_injective
  (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
 let J:=Fin (Module.finrank K L)
 let b:=Module.finBasis K L
 let f:J⊕(P → J) → (L →ₗ[K] K)
  | .inl j => b.coord j
  | .inr u => π.comp (LinearMap.mulRight K (∏ p,b (u p)))
 choose d hd using fun i => hb (f i)
 obtain ⟨D,hD⟩:=(Set.finite_range d).bddAbove
 have e (i) (x):F.logVal (f i x)≤l x+(D:WithBot ℝ):=
  (hd i x).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr (hD ⟨i,rfl⟩)))
 exact safe_basis h b π hc (by simpa using LinearMap.congr_fun hπ 1)
  (fun j => e (.inl j)) (fun u => e (.inr u))
end BSD.Flat.Envelope.Extend
namespace BSD.Flat.Envelope
open H
variable {P K L:Type}
section Norm
variable [NormedField L] [IsUltrametricDist L]
variable (L) in
private def normVal (t:ℝ) (ht:0<t):LogVal L:=
 absScaled (NormedField.toAbsoluteValue L) IsUltrametricDist.isNonarchimedean_norm
  t⁻¹ (inv_pos.mpr ht)
private lemma normVal_of_ne {t:ℝ} (ht:0<t) {x:L} (hx:x≠0):
  normVal L t ht x = ↑(Real.log ‖x‖ / t):=by
 erw [normVal,absScaled_of_ne _ _ _ hx,div_eq_inv_mul]; rfl
variable [NontriviallyNormedField K] [CompleteSpace K]
variable [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
variable (L) in
private lemma algebraic_extend (F:TF P K) {t:ℝ} (ht:0<t) (h:F.AtTemp t):
  ∃ G:TF P L,G.logVal=normVal L t ht∧G.pullCoeff (algebraMap K L)=F:=by
 apply extend_coeff_finite
 intro Q _ f
 have he:Extend.Compatible (F.pull f) (normVal L t ht):=by
  intro x
  by_cases hx:x=0
  · simp [hx]
  · rw [normVal_of_ne ht ((map_ne_zero _).mpr hx),norm_algebraMap',TF.pull_logVal,h x hx]
 obtain ⟨c,hc⟩:=exists_allowance (F.pull f)
 refine Extend.Safe.extend (Extend.safe_of_finite he ?_) hc.nonneg
 intro E hd
 apply Extend.safe_linear _ hc
 intro φ
 obtain ⟨D,hD,hb⟩:=(show E →L[K] K from ⟨φ,φ.continuous_of_finiteDimensional⟩).bound
 refine ⟨Real.log D/t,fun x => ?_⟩
 by_cases hφ:φ x=0
 · simp [hφ]
 have hx:x≠0:=by rintro rfl; exact hφ (map_zero _)
 rw [TF.pull_logVal,h _ hφ,LogVal.pull_apply,normVal_of_ne ht ((map_ne_zero _).mpr hx),
  ← WithBot.coe_add,WithBot.coe_le_coe,← add_div,add_comm _ (Real.log D)]
 apply div_le_div_of_nonneg_right _ ht.le
 simpa only [Real.log_mul hD.ne' (norm_ne_zero_iff.mpr hx)] using!
  Real.log_le_log (norm_pos_iff.mpr hφ) (hb x)
end Norm
private lemma local_extend [Field K] [NumberField K] [Places K]
  (F:TF P K) (v:FPlace K) (t:ℝ) (ht:0<t)
  (hF:F.logVal=placeVal v t⁻¹ (inv_pos.mpr ht)):
  ∃ G:TF P (CAlg v.p),G.pullCoeff (CAlg.embed v)=F∧G.AtTemp t:=by
 have h (x) (hx:x≠0):
   F.logVal x = ↑(Real.log ‖algebraMap K v.Completion x‖ / t):=by
  rw [hF,placeVal,absScaled_of_ne _ _ _ hx,div_eq_inv_mul]; rfl
 obtain ⟨G,hG,hT⟩:=F.extend_dense (algebraMap K v.Completion)
  (Places.dense (.inl v)) t ht h
 let:Algebra v.Completion (CPlus v.p):=(CPlus.base v).toRingHom.toAlgebra
 let:NormedAlgebra v.Completion (CPlus v.p):=
  ⟨fun x y => by
   rw [Algebra.smul_def,norm_mul]
   exact mul_le_mul_of_nonneg_right (CPlus.norm_base v x).le (norm_nonneg y)⟩
 let E:=algebraicClosure v.Completion (CPlus v.p)
 have alg:Algebra.IsAlgebraic v.Completion E:=algebraicClosure.isAlgebraic ..
 obtain ⟨H,hL,hH⟩ := @algebraic_extend P v.Completion E _ _ _ _ _ alg G t ht hT
 let f:CAlg v.p →+* E:=CAlg.incl.codRestrict E fun x =>
  mem_algebraicClosure_iff.mpr ((CAlg.range_incl.mp ⟨x,rfl⟩).tower_top v.Completion)
 refine ⟨H.pullCoeff f,?_,fun x hx => ?_⟩
 · rw [← hG,← hH]
   apply TF.ext; intro s; rfl
 · rw [TF.pullCoeff_logVal,LogVal.pull_apply,hL,normVal_of_ne ht ((map_ne_zero _).mpr hx)]
   rfl
variable [Field K] [NumberField K] [Places K] [Dist P]
lemma HasBalance.proto {F:TF P K} {dil:ℝ → P → P}
  (h:HasBalance True F) (hF:F.Realizes) (hd:F.Homogeneous dil):
  Proto dil F:=by
 refine ⟨hF,h.triv,hd,?_⟩
 intro t a ha s hs ε he
 have ht:0<(t:ℝ):=by exact_mod_cast t.2
 obtain ⟨p,hp,hb⟩:=h.answer_outside (inv_pos.mpr ht) ha s hs
 choose q hq hT using fun v => local_extend (p v) v (t:ℝ) ht (hp v).1.logVal
 refine ⟨q,fun v => ⟨fun x y => ?_,hT v,fun b hloc => ?_⟩,?_⟩
 · rw [← (q v).pullCoeff_dist (CAlg.embed v),hq,(hp v).2 trivial,hF]
 · rw [← TF.pullCoeff_apply,hq]; exact (hp v).1.apply_le hloc
 · simp only [← TF.pullCoeff_real,hq,div_eq_inv_mul]
   exact le_add_of_le_of_nonneg hb he.le
end BSD.Flat.Envelope
end CurveBSD
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
open scoped ENNReal
variable {C:Type u} [Category.{v} C] [Abelian C] [LengthInf C]
variable {X Y Z:C}
def edefect (S T:Subobject X):ℝ≥0∞ := (LengthInf.std C).defect S T
lemma esize_push_eq_edefect (f:X ⟶ Y) (S:Subobject X):
  esize (S.push f)=edefect S (kernelSubobject f):=
 (LengthInf.std C).size_push_eq_defect f S
lemma edefect_of_le {S T:Subobject X} (h:S≤T):edefect S T=0:=
 (LengthInf.std C).defect_of_le h
@[simp] theorem edefect_self (S:Subobject X):edefect S S=0:=
 (LengthInf.std C).defect_self S
@[simp] theorem edefect_bot (S:Subobject X):edefect S ⊥=esize S:=
 (LengthInf.std C).defect_bot S
@[simp] theorem edefect_top_left (S:Subobject X):edefect ⊤ S=elen S.quot:=
 (LengthInf.std C).defect_top_left S
lemma edefect_inf_of_le (T:Subobject X) {S U:Subobject X} (h:S≤U):
  edefect S (U⊓T)=edefect S T:=
 (LengthInf.std C).defect_inf_of_le T h
@[simp] theorem erk_neg (f:X ⟶ Y):erk (-f)=erk f:=
 (LengthInf.std C).rk_neg f
lemma erk_sub_comm (f g:X ⟶ Y):erk (f-g)=erk (g-f):=
 (LengthInf.std C).rk_sub_comm f g
@[simp] theorem edefect_eq_zero (S T:Subobject X):edefect S T=0 ↔ S≤T:=
 (LengthInf.std C).defect_eq_zero LengthInf.faithful S T
lemma edefect_triangle (S T U:Subobject X):
  edefect S U≤edefect S T+edefect T U:=
 (LengthInf.std C).defect_triangle S T U
lemma edefect_sup_le (S T U V:Subobject X):
  edefect (S⊔T) (U⊔V)≤edefect S U+edefect T V:=
 (LengthInf.std C).defect_sup_le S T U V
lemma edefect_inf_le (S T U V:Subobject X):
  edefect (S⊓T) (U⊓V)≤edefect S U+edefect T V:=
 (LengthInf.std C).defect_inf_le S T U V
lemma edefect_push_le (f:X ⟶ Y) (S T:Subobject X):
  edefect (S.push f) (T.push f)≤edefect S T:=
 (LengthInf.std C).defect_push_le f S T
lemma edefect_pull_le (f:X ⟶ Y) (S T:Subobject Y):
  edefect (S.pull f) (T.pull f)≤edefect S T:=
 (LengthInf.std C).defect_pull_le f S T
lemma erk_comp_le_left (f:X ⟶ Y) (g:Y ⟶ Z):
  erk (f ≫ g)≤erk f:=
 (LengthInf.std C).rk_comp_le_left f g
lemma erk_comp_le_right (f:X ⟶ Y) (g:Y ⟶ Z):
  erk (f ≫ g)≤erk g:=
 (LengthInf.std C).rk_comp_le_right f g
lemma erk_sub_le (f g:X ⟶ Y):erk (f-g)≤erk f+erk g:=
 (LengthInf.std C).rk_sub_le f g
lemma erk_sub_triangle (f g h:X ⟶ Y):
  erk (f-h)≤erk (f-g)+erk (g-h):=
 (LengthInf.std C).rk_sub_triangle f g h
lemma edefect_push_mixed_le (f g:X ⟶ Y) (S T:Subobject X):
  edefect (S.push f) (T.push g)≤erk (f-g)+edefect S T:=
 (LengthInf.std C).defect_push_mixed_le f g S T
lemma edefect_pull_mixed_le (f g:X ⟶ Y) (S T:Subobject Y):
  edefect (S.pull f) (T.pull g)≤erk (f-g)+edefect S T:=
 (LengthInf.std C).defect_pull_mixed_le f g S T
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
local instance:MorphismProperty.RespectsIso (@IsAffineHom:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:IsZariskiLocalAtTarget (@IsAffineHom:MorphismProperty Scheme.{0}):=
 @HasAffineProperty.instIsZariskiLocalAtTarget _ _
  instHasAffinePropertyIsAffineHomIsAffine
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
open scoped TensorProduct
open CommRing
structure UnitCocycle (R S:Type) [CommRing R] [CommRing S] [Algebra R S] where
 c {T:Type} [CommRing T] [Algebra R T] (i j:S →ₐ[R] T):T
 self {T:Type} [CommRing T] [Algebra R T] (i:S →ₐ[R] T):c i i=1
 trans {T:Type} [CommRing T] [Algebra R T] (i j k:S →ₐ[R] T):c i j*c j k=c i k
 map {T U:Type} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
  (i j:S →ₐ[R] T) (f:T →ₐ[R] U):
  f (c i j)=c (f.comp i) (f.comp j)
namespace UnitCocycle
variable [Algebra R S] [Algebra R T] [Algebra R U]
variable (g:UnitCocycle R S)
def opp:UnitCocycle R S where
 c i j:=g.c j i
 self:=g.self
 trans _ _ _:=(mul_comm ..).trans (g.trans ..)
 map _ _ _:=g.map ..
open Algebra.TensorProduct (includeLeft includeRight)
def δ:S →ₗ[S] S ⊗[R] S:=
 LinearMap.toSpanSingleton S _ (g.c includeLeft includeRight)
lemma δ_formula (x:S):
  g.δ x=(includeLeft:S →ₐ[R] S ⊗[R] S) x*g.c includeLeft includeRight:=
 Algebra.smul_def _ _
def fill (i j:S →ₐ[R] T):S ⊗[R] S →ₐ[R] T:=
 Algebra.TensorProduct.lift i j (fun _ _ => Commute.all _ _)
@[simp] lemma fill_left (i j:S →ₐ[R] T):(fill i j).comp includeLeft=i:=
 Algebra.TensorProduct.lift_comp_includeLeft ..
@[simp] lemma fill_right (i j:S →ₐ[R] T):(fill i j).comp includeRight=j:=by
 ext; simp [fill]
lemma fill_δ (x:S) (i j:S →ₐ[R] T):fill i j (g.δ x)=i x*g.c i j:=by
 rw [δ_formula,map_mul,g.map,fill_left,fill_right]
 exact congrArg (· * g.c i j) (DFunLike.congr_fun (fill_left i j) x)
lemma injective:Function.Injective g.δ:=
 Function.LeftInverse.injective (g:=fill (.id R S) (.id R S)) (fun x => by
  rw [fill_δ,g.self,mul_one]; rfl)
lemma coassoc (x:S):
  (g.δ.restrictScalars R).baseChange S (g.δ x) =
   (TensorProduct.mk R S S 1).baseChange S (g.δ x):=by
 let i:S →ₐ[R] S ⊗[R] (S ⊗[R] S):=includeLeft
 let r:S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S):=includeRight
 let j:=r.comp includeLeft
 let k:=r.comp includeRight
 have hmul (a:S) (t:S ⊗[R] S):a ⊗ₜ[R] t=i a*r t:=by
  change _=(a ⊗ₜ[R] 1)*(1 ⊗ₜ[R] t)
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
 have lhs y:(g.δ.restrictScalars R).baseChange S y=fill i j y*g.c j k:=by
  induction y with
  | add y z hy hz => rw [map_add,hy,hz,map_add,add_mul]
  | tmul a b =>
    rw [LinearMap.baseChange_tmul]
    change a ⊗ₜ[R] g.δ b=(i a*j b)*_
    rw [hmul,δ_formula,map_mul,g.map,mul_assoc]; rfl
 have rhs y:(TensorProduct.mk R S S 1).baseChange S y=fill i k y:=by
  induction y with
  | add y z hy hz => rw [map_add,hy,hz,map_add]
  | tmul a b => rw [LinearMap.baseChange_tmul,hmul]; rfl
 rw [lhs,rhs,fill_δ,fill_δ,mul_assoc,g.trans]
def fixed:Submodule R S:=
 (g.δ.restrictScalars R).eqLocus (TensorProduct.mk R S S 1)
lemma fixed_eq {x:S} (hx:x∈g.fixed) (i j:S →ₐ[R] T):
  i x*g.c i j=j x:=by
 have he:g.δ x=(includeRight:S →ₐ[R] S ⊗[R] S) x:=hx
 rw [← fill_δ,he]
 exact DFunLike.congr_fun (fill_right i j) x
variable [Module.FaithfullyFlat R S]
lemma isBaseChange:IsBaseChange S g.fixed.subtype:=
 isBaseChange_comodule _ g.injective g.coassoc
lemma top_mul:⊤*g.fixed=⊤:=by
 have surj:Function.Surjective (g.fixed.subtype.liftBaseChange S):=g.isBaseChange.2
 refine top_unique (fun x hx => ?_)
 clear hx
 obtain ⟨y,rfl⟩:=surj x
 induction y with
 | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
 | tmul a b =>
   rw [LinearMap.liftBaseChange_tmul]
   exact Submodule.mul_mem_mul Submodule.mem_top b.2
lemma submodule_one (M:Submodule R S) (hl:M≤1) (ht:⊤*M=⊤):M=1:=by
 let I:Ideal R:=M.comap (Algebra.linearMap R S)
 let J:=I.map (algebraMap R S)
 have le:⊤≤J.restrictScalars R:=by
  rw [← ht,Submodule.mul_le]
  intro x _ y hy
  rw [Submodule.one_eq_range] at hl
  obtain ⟨r,rfl⟩:=hl hy
  exact J.mul_mem_left x (Ideal.mem_map_of_mem _ (show r∈I from hy))
 have h:(1:R)∈I:=by
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B:=S) I]
  exact le Submodule.mem_top
 change algebraMap R S 1∈M at h
 rw [map_one] at h
 exact le_antisymm hl (Submodule.one_le.mpr h)
lemma mul_opp:g.fixed*g.opp.fixed=1:=by
 apply submodule_one
 · rw [Submodule.mul_le,Submodule.one_eq_range]
   intro a ha b hb
   apply (Algebra.IsEffective.of_faithfullyFlat R S (a*b)).mp
   rw [Algebra.TensorProduct.includeLeftSubRight_apply]
   apply sub_eq_zero.mpr
   let i:S →ₐ[R] S ⊗[R] S:=includeLeft
   let j:S →ₐ[R] S ⊗[R] S:=includeRight
   change i (a*b)=j (a*b)
   have h:j b*g.c i j=i b:=g.opp.fixed_eq hb j i
   rw [map_mul,map_mul, ← h, ← g.fixed_eq ha i j,mul_assoc,mul_comm (j b)]
 · rw [← mul_assoc,top_mul,top_mul]
def fixedUnit:(Submodule R S)ˣ:=
 ⟨_,_,g.mul_opp,(mul_comm ..).trans g.mul_opp⟩
end UnitCocycle
namespace GS
structure Cech (G:GS R) (S:Type) [CommRing S] [Algebra R S] where
 c {T:Type} [CommRing T] [Algebra R T] (i j:S →ₐ[R] T):G.pts T
 trans {T:Type} [CommRing T] [Algebra R T] (i j k:S →ₐ[R] T):
  c i j+c j k=c i k
 map {T U:Type} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
  (i j:S →ₐ[R] T) (f:T →ₐ[R] U):
  G.mapPts f (c i j)=c (f.comp i) (f.comp j)
namespace Cech
variable {G H:GS R} [Algebra R S] [Algebra R T]
def push (g:Cech G S) (f:G ⟶ H):Cech H S where
 c i j:=f.onPts _ (g.c i j)
 trans i j k:=by rw [← map_add,g.trans]
 map i j k:=by rw [← f.onPts_mapPts,g.map]
def Coboundary (g:Cech G S):Prop:=
 ∃ x, ∀ {T} [CommRing T] [Algebra R T] (i j:S →ₐ[R] T),
  G.mapPts i x+g.c i j=G.mapPts j x
private abbrev gmVal (x:(Gm R).pts T):T:=(Additive.toMul x:Tˣ).val
variable [Module.FaithfullyFlat R S] [Subsingleton (Pic R)]
end Cech
variable {D G H:GS R} {i:D ⟶ G} {p:G ⟶ H}
namespace FpqcExact
variable (h:FpqcExact i p)
include h
end FpqcExact
section
variable {K:Type} [Field K]
end
end GS
end BSD.Common
end CurveBSD
end
namespace CurveBSD.BSD.P2
structure Rx where
 seam:Profile
 x:Pole
 y:Pole
lemma Rx.ext {a₁ a₂:Rx}
  (h1:a₁.seam=a₂.seam) (h2:a₁.x=a₂.x) (h3:a₁.y=a₂.y):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Rx.mk.injEq]
 exact ⟨h1,h2,h3⟩
namespace Rx
variable (P Q:Rx)
def pins:Pole×Pole:=(P.x,P.y)
def toProd:Profile×(Pole×Pole):=(P.seam,P.pins)
def ofProd (t:Profile×(Pole×Pole)):Rx:=⟨t.1,t.2.1,t.2.2⟩
lemma toProd_injective:Function.Injective toProd:=
 Function.LeftInverse.injective (g:=ofProd) (fun _ => rfl)
instance:Zero Rx:=⟨⟨0,0,0⟩⟩
instance:Add Rx:=⟨fun P Q => ofProd (P.toProd+Q.toProd)⟩
instance:Neg Rx:=⟨fun P => ofProd (-P.toProd)⟩
instance:Sub Rx:=⟨fun P Q => ofProd (P.toProd-Q.toProd)⟩
instance:SMul ℝ Rx:=⟨fun c P => ofProd (c•P.toProd)⟩
instance:SMul ℕ Rx:=⟨fun n P => ofProd (n•P.toProd)⟩
instance:SMul ℤ Rx:=⟨fun n P => ofProd (n•P.toProd)⟩
instance:AddCommGroup Rx:=
 toProd_injective.addCommGroup toProd rfl (fun _ _ => rfl) (fun _ => rfl)
  (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance:Module ℝ Rx:=
 Function.Injective.module ℝ ⟨⟨toProd,rfl⟩,fun _ _ => rfl⟩ toProd_injective
  (fun _ _ => rfl)
instance:Min Rx:=⟨fun P Q => ofProd (P.toProd⊓Q.toProd)⟩
instance:Max Rx:=⟨fun P Q => ofProd (P.toProd⊔Q.toProd)⟩
instance:PartialOrder Rx:=PartialOrder.lift toProd toProd_injective
instance:DistribLattice Rx:=
 toProd_injective.distribLattice toProd Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
instance:IsOrderedAddMonoid Rx :=
 { add_le_add_left P Q h R:=add_le_add_left (show P.toProd≤Q.toProd from h) R.toProd }
instance:IsOrderedModule ℝ Rx where
 smul_le_smul_of_nonneg_left _ ha P Q h:=
  show _•P.toProd≤_•Q.toProd from
   smul_le_smul_of_nonneg_left (show P.toProd≤Q.toProd from h) ha
 smul_le_smul_of_nonneg_right P hp _ _ h:=
  show _•P.toProd≤_•P.toProd from
   smul_le_smul_of_nonneg_right h (show 0≤P.toProd from hp)
lemma le_iff:P≤Q ↔ P.seam≤Q.seam∧P.x≤Q.x∧P.y≤Q.y:=Iff.rfl
lemma nonneg_iff:0≤P ↔ 0≤P.seam∧0≤P.x∧0≤P.y:=Iff.rfl
def mu:ℝ:=P.seam.mu+P.x.width
def nu:ℝ:=P.seam.nu+P.y.width
def transpose:Rx:=⟨P.seam.transpose,P.y,P.x⟩
structure Pinned:Prop where
 x:P.x.IsPin
 y:P.y.IsPin
structure AtLevel (F:Level):Prop where
 seam:P.seam.AtLevel F
 x:P.x.AtLevel F
 y:P.y.AtLevel F
def seamLinear:Rx →ₗ[ℝ] (Profile):=⟨⟨seam,fun _ _ => rfl⟩,fun _ _ => rfl⟩
@[simp] lemma seamLinear_apply:seamLinear P=P.seam:=rfl
@[simp] lemma seam_zero:(0:Rx).seam=0:=rfl
@[simp] lemma seam_add:(P+Q).seam=P.seam+Q.seam:=rfl
@[simp] lemma seam_neg:(-P).seam = -P.seam:=rfl
@[simp] lemma seam_sub:(P-Q).seam=P.seam-Q.seam:=rfl
@[simp] lemma seam_smul (r:ℝ):(r•P).seam=r•P.seam:=rfl
@[simp] lemma seam_nsmul (n:ℕ):(n•P).seam=n•P.seam:=rfl
@[simp] lemma seam_zsmul (n:ℤ):(n•P).seam=n•P.seam:=rfl
@[simp] lemma seam_inf:(P⊓Q).seam=P.seam⊓Q.seam:=rfl
@[simp] lemma seam_sup:(P⊔Q).seam=P.seam⊔Q.seam:=rfl
@[simp] lemma seam_abs:(|P|).seam = |P.seam| := rfl
@[simp] lemma seam_posPart:(P⁺).seam=P.seam⁺ := rfl
@[simp] lemma seam_negPart:(P⁻).seam=P.seam⁻:=rfl
@[simp] lemma seam_sum {ι:Type*} (s:Finset ι) (f:ι → Rx):
  (∑ i∈s,f i).seam = ∑ i∈s,(f i).seam:=map_sum seamLinear _ _
def xLinear:Rx →ₗ[ℝ] (Pole):=⟨⟨x,fun _ _ => rfl⟩,fun _ _ => rfl⟩
@[simp] lemma xLinear_apply:xLinear P=P.x:=rfl
@[simp] lemma x_zero:(0:Rx).x=0:=rfl
@[simp] lemma x_add:(P+Q).x=P.x+Q.x:=rfl
@[simp] lemma x_neg:(-P).x = -P.x:=rfl
@[simp] lemma x_sub:(P-Q).x=P.x-Q.x:=rfl
@[simp] lemma x_smul (r:ℝ):(r•P).x=r•P.x:=rfl
@[simp] lemma x_nsmul (n:ℕ):(n•P).x=n•P.x:=rfl
@[simp] lemma x_zsmul (n:ℤ):(n•P).x=n•P.x:=rfl
@[simp] lemma x_inf:(P⊓Q).x=P.x⊓Q.x:=rfl
@[simp] lemma x_sup:(P⊔Q).x=P.x⊔Q.x:=rfl
@[simp] lemma x_abs:(|P|).x = |P.x| := rfl
@[simp] lemma x_posPart:(P⁺).x=P.x⁺ := rfl
@[simp] lemma x_negPart:(P⁻).x=P.x⁻:=rfl
@[simp] lemma x_sum {ι:Type*} (s:Finset ι) (f:ι → Rx):
  (∑ i∈s,f i).x = ∑ i∈s,(f i).x:=map_sum xLinear _ _
def yLinear:Rx →ₗ[ℝ] (Pole):=⟨⟨y,fun _ _ => rfl⟩,fun _ _ => rfl⟩
@[simp] lemma yLinear_apply:yLinear P=P.y:=rfl
@[simp] lemma y_zero:(0:Rx).y=0:=rfl
@[simp] lemma y_add:(P+Q).y=P.y+Q.y:=rfl
@[simp] lemma y_neg:(-P).y = -P.y:=rfl
@[simp] lemma y_sub:(P-Q).y=P.y-Q.y:=rfl
@[simp] lemma y_smul (r:ℝ):(r•P).y=r•P.y:=rfl
@[simp] lemma y_nsmul (n:ℕ):(n•P).y=n•P.y:=rfl
@[simp] lemma y_zsmul (n:ℤ):(n•P).y=n•P.y:=rfl
@[simp] lemma y_inf:(P⊓Q).y=P.y⊓Q.y:=rfl
@[simp] lemma y_sup:(P⊔Q).y=P.y⊔Q.y:=rfl
@[simp] lemma y_abs:(|P|).y = |P.y| := rfl
@[simp] lemma y_posPart:(P⁺).y=P.y⁺ := rfl
@[simp] lemma y_negPart:(P⁻).y=P.y⁻:=rfl
@[simp] lemma y_sum {ι:Type*} (s:Finset ι) (f:ι → Rx):
  (∑ i∈s,f i).y = ∑ i∈s,(f i).y:=map_sum yLinear _ _
def pinsLinear:Rx →ₗ[ℝ] (Pole×Pole):=⟨⟨pins,fun _ _ => rfl⟩,fun _ _ => rfl⟩
@[simp] lemma pinsLinear_apply:pinsLinear P=P.pins:=rfl
@[simp] lemma pins_zero:(0:Rx).pins=0:=rfl
@[simp] lemma pins_add:(P+Q).pins=P.pins+Q.pins:=rfl
@[simp] lemma pins_neg:(-P).pins = -P.pins:=rfl
@[simp] lemma pins_sub:(P-Q).pins=P.pins-Q.pins:=rfl
@[simp] lemma pins_smul (r:ℝ):(r•P).pins=r•P.pins:=rfl
@[simp] lemma pins_nsmul (n:ℕ):(n•P).pins=n•P.pins:=rfl
@[simp] lemma pins_zsmul (n:ℤ):(n•P).pins=n•P.pins:=rfl
@[simp] lemma pins_inf:(P⊓Q).pins=P.pins⊓Q.pins:=rfl
@[simp] lemma pins_sup:(P⊔Q).pins=P.pins⊔Q.pins:=rfl
@[simp] lemma pins_abs:(|P|).pins = |P.pins| := rfl
@[simp] lemma pins_posPart:(P⁺).pins=P.pins⁺ := rfl
@[simp] lemma pins_negPart:(P⁻).pins=P.pins⁻:=rfl
@[simp] lemma pins_sum {ι:Type*} (s:Finset ι) (f:ι → Rx):
  (∑ i∈s,f i).pins = ∑ i∈s,(f i).pins:=map_sum pinsLinear _ _
@[simp] lemma pins_mk (p x y):(mk p x y).pins=(x,y):=rfl
@[simp] lemma fst_pins:P.pins.1=P.x:=rfl
@[simp] lemma snd_pins:P.pins.2=P.y:=rfl
@[simp] lemma seam_transpose:P.transpose.seam=P.seam.transpose:=rfl
@[simp] lemma x_transpose:P.transpose.x=P.y:=rfl
@[simp] lemma y_transpose:P.transpose.y=P.x:=rfl
@[simp] lemma pins_transpose:P.transpose.pins=P.pins.swap:=rfl
@[simp] lemma transpose_transpose:P.transpose.transpose=P:=by
 rw [transpose,transpose,Profile.transpose_transpose]
def ofSeam (p:Profile):Rx:=⟨p,0,0⟩
def ofX (x:Pole):Rx:=⟨0,x,0⟩
def ofY (y:Pole):Rx:=⟨0,0,y⟩
def ofPins (xy:Pole×Pole):Rx:=⟨0,xy.1,xy.2⟩
@[simp] lemma pinned_mk (p x y):(mk p x y).Pinned ↔ x.IsPin∧y.IsPin:=
 ⟨fun h => ⟨h.x,h.y⟩,fun ⟨hx,hy⟩ => ⟨hx,hy⟩⟩
@[simp] lemma atLevel_mk (p x y F):
  (mk p x y).AtLevel F ↔ p.AtLevel F∧x.AtLevel F∧y.AtLevel F:=
 ⟨fun h => ⟨h.seam,h.x,h.y⟩,fun ⟨hp,hx,hy⟩ => ⟨hp,hx,hy⟩⟩
@[simp] lemma seam_ofSeam (z):(ofSeam z).seam=z:=rfl
@[simp] lemma x_ofSeam (z):(ofSeam z).x=0:=rfl
@[simp] lemma y_ofSeam (z):(ofSeam z).y=0:=rfl
@[simp] lemma pins_ofSeam (z):(ofSeam z).pins=0:=rfl
@[simp] lemma ofSeam_zero:ofSeam 0=0:=rfl
@[simp] lemma ofSeam_le_ofSeam (z w):ofSeam z≤ofSeam w ↔ z≤w:=by
 simp [le_iff]
@[simp] lemma ofSeam_nonneg (z):0≤ofSeam z ↔ 0≤z:=
 ofSeam_le_ofSeam ..
@[simp] lemma seam_ofX (z):(ofX z).seam=0:=rfl
@[simp] lemma x_ofX (z):(ofX z).x=z:=rfl
@[simp] lemma y_ofX (z):(ofX z).y=0:=rfl
@[simp] lemma pins_ofX (z):(ofX z).pins=(z,0):=rfl
@[simp] lemma ofX_zero:ofX 0=0:=rfl
@[simp] lemma ofX_le_ofX (z w):ofX z≤ofX w ↔ z≤w:=by
 simp [le_iff]
@[simp] lemma ofX_nonneg (z):0≤ofX z ↔ 0≤z:=
 ofX_le_ofX ..
@[simp] lemma seam_ofY (z):(ofY z).seam=0:=rfl
@[simp] lemma x_ofY (z):(ofY z).x=0:=rfl
@[simp] lemma y_ofY (z):(ofY z).y=z:=rfl
@[simp] lemma pins_ofY (z):(ofY z).pins=(0,z):=rfl
@[simp] lemma ofY_zero:ofY 0=0:=rfl
@[simp] lemma ofY_le_ofY (z w):ofY z≤ofY w ↔ z≤w:=by
 simp [le_iff]
@[simp] lemma ofY_nonneg (z):0≤ofY z ↔ 0≤z:=
 ofY_le_ofY ..
@[simp] lemma seam_ofPins (z):(ofPins z).seam=0:=rfl
@[simp] lemma x_ofPins (z):(ofPins z).x=z.1:=rfl
@[simp] lemma y_ofPins (z):(ofPins z).y=z.2:=rfl
@[simp] lemma pins_ofPins (z):(ofPins z).pins=z:=rfl
@[simp] lemma ofPins_zero:ofPins 0=0:=rfl
@[simp] lemma ofPins_le_ofPins (z w):ofPins z≤ofPins w ↔ z≤w:=by
 simp [le_iff,Prod.le_def]
@[simp] lemma ofPins_nonneg (z):0≤ofPins z ↔ 0≤z:=
 ofPins_le_ofPins 0 z
end Rx
end BSD.P2
section
open MeasureTheory Set
open scoped ENNReal
namespace BSD.P2
namespace Guard
variable {F:Level}
def depth (v:Place F) (P:Rx):Point F → ℝ
 | none => P.x.down F v
 | some x => P.seam.down F x
section Finite
variable (w:FPlace F)
def weight (v:Place F) (P:Rx):Point F → ℝ≥0∞
 | none => index w*ENNReal.ofReal (P.x.down F v)/ENNReal.ofReal (period w)
 | some x => ENNReal.ofReal (P.seam.down F x)
def finiteSum (v:Place F) (O:Set F.Time) (P:Rx) (x y:Point F):ℝ≥0∞ :=
 ∑' z:points O,weight w v P z*min (M w x y) (M w x z)
def finiteCost (P Q:Rx):ℝ≥0∞ :=
 ⨆ b:F.Time,
  let v:=b.g•Place.finite w
  ⨆ x∈points (orbit w b), ⨆ y∈points (orbit w b),
   ⨆ (_:0<depth v P x) (_:0<depth v Q y),
    finiteSum w v (orbit w b) (P+Q) x y
end Finite
section Arch
variable (w:IPlace F)
def ray (g:F.G) (P:Rx) (z t:ℝ):ℝ≥0∞ :=
 ENNReal.ofReal (P.seam.down F ⟨t,g⟩)/ENNReal.ofReal |Real.exp (-t)-z|
def archEval (g:F.G) (P:Rx) (z:ℝ):ℝ≥0∞ :=
 ENNReal.ofReal (P.x.down F (g•Place.infinite w))/ENNReal.ofReal |z| +
 ((∫⁻ t:ℝ,ray g P z t)+(∫⁻ t:ℝ,ray (g*w.conjOver ℚ) P (-z) t))/2
def archCost (P Q:Rx):ℝ≥0∞ :=
 ⨆ g:F.G,
  let v:=g•Place.infinite w
  ⨆ x∈points (chart w g), ⨆ y∈points (chart w g),
   ⨆ (_:0<depth v P x) (_:0<depth v Q y),
    ⨅ z∈uIoo (coord g x) (coord g y),archEval w g (P+Q) z
end Arch
end Guard
def cost (F:Level) (w:Place F) (P Q:Rx):ℝ≥0∞ :=
 match w with
 | .finite v => Guard.finiteCost v P Q
 | .infinite v => Guard.archCost v P Q
structure GuardsAt (F:Level) (P Q:Rx) (G:Pole):Prop where
 nonneg:0≤G
 pin:G.IsPin
 left:P.AtLevel F
 right:Q.AtLevel F
 level:G.AtLevel F
 bound (w:Place F):cost F w P Q≤ENNReal.ofReal (G.down F w)
def Guards (P Q:Rx) (G:Pole):Prop := ∃ F,GuardsAt F P Q G
structure FiniteCosts (F:Level) (P Q:Rx):Prop where
 lt_top (w:Place F):cost F w P Q<⊤
 finite:Set.Finite {w:Place F | cost F w P Q≠0}
end BSD.P2
end
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Set Film
namespace Tape.K10.Far
namespace Price
open Real MeasureTheory
variable {p:Profile}
def minimum (p:Profile) (V:Set TimeAxis) (θ:TimeAxis):=
 sInf ((fun x => p (x*θ)) '' V)
section
variable {V:Set TimeAxis}
variable (hp:p.Lsc)
include hp
lemma minimum_hit (c:IsCompact V) (h:V.Nonempty) (θ):
  ∃ x∈V,minimum p V θ=p (x*θ):=by
 obtain ⟨x,hx,m⟩:=
  ((hp.lsc.comp (continuous_id'.mul (continuous_const (y:=θ)))).lowerSemicontinuousOn _
   ).exists_isMinOn h c
 refine ⟨x,hx,IsLeast.csInf_eq ⟨⟨x,hx,rfl⟩,?_⟩⟩
 rintro _ ⟨y,hy,rfl⟩
 exact m hy
lemma minimum_le {x} (hx:x∈V) (θ):minimum p V θ≤p (x*θ):=by
 exact csInf_le ⟨0,by rintro _ ⟨y,-,rfl⟩; exact hp.nonneg _⟩ ⟨x,hx,rfl⟩
lemma minimum_lsc (c:IsCompact V) (h:V.Nonempty):
  LowerSemicontinuous (minimum p V):=by
 intro θ b hb
 have h0:V ×ˢ {θ}⊆{z | b<p (z.1*z.2)}:=by
  rintro ⟨x,u⟩ ⟨hx,rfl:u=θ⟩
  exact hb.trans_le (minimum_le hp hx _)
 obtain ⟨_,_,_,o,s,t,good⟩:=generalized_tube_lemma c isCompact_singleton
  ((hp.lsc.comp (continuous_fst.mul continuous_snd)).isOpen_preimage b) h0
 filter_upwards [o.mem_nhds (t (mem_singleton θ))] with u hu
 obtain ⟨x,hx,e⟩:=minimum_hit hp c h u
 exact (show b<p (x*u) from good (show (x,u)∈_ from ⟨s hx,hu⟩)).trans_eq e.symm
end
def central (r:ℝ):TimeAxis:=⟨r,1⟩
def ball (δ:ℝ):=central '' Icc (-δ) δ
def soft (p:Profile) (δ:ℝ) (z:TimeAxis):=
 exp (-δ)*z.R*max (minimum p (ball δ) z-δ) 0
lemma central_cont:Continuous central:=by unfold central; exact (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => (1:GQ)) continuous_id continuous_const)
lemma ball_compact (δ):IsCompact (ball δ):=isCompact_Icc.image central_cont
variable {δ h:ℝ}
lemma ball_one (hδ:0≤δ):(1:TimeAxis)∈ball δ:=
 ⟨0,⟨neg_nonpos.mpr hδ,hδ⟩,rfl⟩
section
variable (hp:p.Lsc)
include hp
lemma minimum_self (hδ:0≤δ) (z):minimum p (ball δ) z≤p z:=by
 simpa using minimum_le hp (ball_one hδ) z
lemma norm_soft (hδ:0≤δ) (z) : ‖soft p δ z‖ ≤ z.R*p z:=by
 have h:=minimum_self hp hδ z
 have t:=TimeType.R_pos z
 rw [soft,Real.norm_of_nonneg (by positivity)]
 exact mul_le_mul
  (mul_le_of_le_one_left t.le (exp_le_one_iff.mpr (neg_nonpos.mpr hδ)))
  (max_le ((sub_le_self _ hδ).trans h) (hp.nonneg _)) (le_max_right ..) t.le
lemma measurable_soft (hδ:0≤δ):Measurable (soft p δ):=by
 have m:=(minimum_lsc hp (ball_compact δ) ⟨_,ball_one hδ⟩).measurable
 exact (measurable_const.mul TimeType.continuous_R.measurable).mul
  ((m.sub measurable_const).sup measurable_const)
lemma integrable_soft (hδ:0≤δ):Integrable (soft p δ):=
 p.integrable_R.mono' (measurable_soft hp hδ).aestronglyMeasurable (.of_forall (norm_soft hp hδ))
lemma limit_soft (z:TimeAxis):
  Tendsto (fun δ => soft p δ z) (𝓝[>] 0) (𝓝 (z.R*p z)):=by
 have t:Tendsto (fun δ => minimum p (ball δ) z) (𝓝[>] 0) (𝓝 (p z)):=by
  apply tendsto_order.2
  refine ⟨?_,fun b hb => ?_⟩
  · intro a ha
    have g:=(hp.lsc.comp (central_cont.mul (continuous_const (y:=z))))
     0 a (by simpa [show central 0=1 from rfl])
    obtain ⟨ε,he,sg⟩:=Metric.eventually_nhds_iff.mp g
    filter_upwards [Ioo_mem_nhdsGT he] with δ ⟨hδ,lt⟩
    obtain ⟨_,⟨r,hr,rfl⟩,e⟩:=minimum_hit hp (ball_compact _) ⟨_,ball_one hδ.le⟩ z
    rw [e]
    exact sg (by simpa using (abs_le.mpr hr).trans_lt lt)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ:0<δ)
    exact (minimum_self hp hδ.le z).trans_lt hb
 have i:Tendsto (fun δ:ℝ => δ) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 simpa [soft,sup_of_le_left (show 0≤p z from hp.nonneg z)] using
  (i.neg.rexp.mul_const z.R).mul ((t.sub i).sup_nhds (tendsto_const_nhds (x:=0)))
lemma integral_soft:
  Tendsto (fun δ => ∫ z,soft p δ z) (𝓝[>] 0) (𝓝 p.nu):=by
 refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ p.integrable_R
  (.of_forall (limit_soft hp))
 · filter_upwards [self_mem_nhdsWithin] with δ (hδ:0<δ)
   exact (measurable_soft hp hδ.le).aestronglyMeasurable
 · filter_upwards [self_mem_nhdsWithin] with δ (hδ:0<δ)
   exact .of_forall (norm_soft hp hδ.le)
end
structure Clockwork (p:Profile) (δ t h:ℝ) (V:Set TimeAxis) (x:TimeAxis) where
 d:TimeAxis → ℝ
 d_int:Integrable d
 d_cpt:HasCompactSupport d
 d_bound : ∃ K, ∀ z,d z≤K
 short_total:(∫ z,soft p δ z)≤(∫ z,d z)
 loss:TimeAxis → ℝ
 loss_int:Integrable loss
 loss_cpt:HasCompactSupport loss
 loss_nn : ∀ θ,0≤loss θ
 loss_total:(∫ z,loss z)≤p.nu*exp δ*(t+h)
 data (θ:TimeAxis) (pos:0<d θ):
  ∃ α b:ℝ,δ<α∧d θ≤b ∧
   loss θ=α*b ∧
   (∀ y∈V,α≤p (y*θ)∧(t+α)*(y*θ).R≤b ∧
    d θ≤(α-δ)*(y*θ).R) ∧
   b≤exp δ*((t+α)*(x*θ).R)
variable {F:Level} {I:Stripe F} {V:Set TimeAxis} {x:TimeAxis}
private lemma minimum_soft_le (hp:p.Lsc) (pf:p.AtLevel F)
  (c:IsCompact V) (hx:x∈V) (sub:V⊆closure I.set)
  (len:I.len≤δ) (θ:TimeAxis):
  minimum p (ball δ) (x * θ) ≤ minimum p V θ := by
 obtain ⟨y,hy,e⟩:=minimum_hit hp c ⟨_,hx⟩ θ
 rw [e]
 have hb:central (y.t-x.t)∈ball δ:=
  ⟨_,abs_le.mp ((I.abs_sub_le (sub hy) (sub hx)).trans len),rfl⟩
 refine (minimum_le hp hb (x*θ)).trans_eq (pf ?_)
 apply TimeType.ext
 · simp [central]; ring
 · simp [central,((I.mem_closure _).mp (sub hx)).2,
    ((I.mem_closure _).mp (sub hy)).2]
private lemma Rsub (sub:V⊆closure I.set) (len:I.len≤δ)
  (hx:x∈V) {y} (hy:y∈V) (θ):
  exp (-δ)*(x*θ).R≤(y*θ).R ∧
  (y*θ).R≤exp δ*(x*θ).R:=by
 obtain ⟨l,r⟩:=abs_le.mp ((I.abs_sub_le (sub hy) (sub hx)).trans len)
 simp only [TimeType.R,TimeType.mul_t,← exp_add,exp_le_exp]
 constructor <;> linarith only [l,r]
private lemma control (hp:p.Lsc) {f:TimeAxis → ℝ} (m:Measurable f)
  (nn : ∀ z,0≤f z) {C:ℝ} (hC:0≤C)
  (le : ∀ θ,f θ≤((x*θ).R*p (x*θ))*C):
  Integrable f∧HasCompactSupport f∧(∃ K, ∀ z,f z≤K) ∧
   (∫ z,f z)≤p.nu*C:=by
 have i:=(p.integrable_R.comp_mul_left x).mul_const C
 have fi:=i.mono' m.aestronglyMeasurable (.of_forall fun z => by
  rw [Real.norm_of_nonneg (nn z)]
  exact le z)
 refine ⟨fi,?_,?_,(integral_mono fi i le).trans_eq ?_⟩
 · apply (hp.compact.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x)).mono
   intro z hz
   change p (x*z)≠0
   intro e
   apply hz
   apply le_antisymm _ (nn z)
   simpa [e] using le z
 · obtain ⟨M,hM⟩:=p.bounded_R
   exact ⟨M*C,fun z => (le z).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM _)) hC)⟩
 · rw [integral_mul_const,integral_mul_left_eq_self (fun z => z.R*p z)]
   rfl
lemma clockwork (hp:p.Lsc) (pf:p.AtLevel F) (bound : ∀ z,p z≤h) {t} (ht:0≤t)
  (c:IsCompact V) (hx:x∈V) (sub:V⊆closure I.set) (len:I.len≤δ):
  Nonempty (Clockwork p δ t h V x):=by
 have hδ:=I.len_pos.le.trans len
 have v:V.Nonempty:=⟨_,hx⟩
 obtain ⟨lo,loV,min⟩:=c.exists_isMinOn v TimeType.continuous_R.continuousOn
 obtain ⟨hi,hiV,maxi⟩:=c.exists_isMaxOn v TimeType.continuous_R.continuousOn
 have limits (θ) y (hy:y∈V):
   (lo*θ).R≤(y*θ).R∧(y*θ).R≤(hi*θ).R:=by
  simp only [TimeType.mul_R,mul_le_mul_iff_left₀ (TimeType.R_pos θ)]
  exact ⟨min hy,maxi hy⟩
 let a:=minimum p V
 let b θ:=(t+a θ)*(hi*θ).R
 let d θ:=(lo*θ).R*max (a θ-δ) 0
 have am:Measurable a:=(minimum_lsc hp c v).measurable
 have dm:Measurable d:=
  (TimeType.continuous_R.comp (continuous_const.mul continuous_id')).measurable.mul
   ((am.sub measurable_const).sup measurable_const)
 have bm:Measurable b:=(measurable_const.add am).mul
  (TimeType.continuous_R.comp (continuous_const.mul continuous_id')).measurable
 have ann θ:0≤a θ:=by
  obtain ⟨y,_,e⟩:=minimum_hit hp c v θ
  exact (hp.nonneg _).trans_eq e.symm
 have ax θ:a θ≤p (x*θ):=minimum_le hp hx θ
 have d0 θ:0≤d θ:=mul_nonneg (TimeType.R_pos _).le (le_max_right ..)
 obtain ⟨di,dc,db,-⟩:=control hp dm d0 zero_le_one (x:=x) (fun θ => by
  rw [mul_one]
  exact mul_le_mul (limits θ _ hx).1
   (max_le ((sub_le_self _ hδ).trans (ax θ)) (hp.nonneg _)) (le_max_right ..) (TimeType.R_pos _).le)
 have hh:0≤h:=(hp.nonneg _).trans (bound x)
 have b0 θ:0≤b θ:=mul_nonneg (add_nonneg ht (ann θ)) (TimeType.R_pos _).le
 have bu θ:b θ≤exp δ*((t+a θ)*(x*θ).R):=by
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Rsub sub len hx hiV θ).2 (add_nonneg ht (ann θ))
 have loss0 θ:=mul_nonneg (ann θ) (b0 θ)
 obtain ⟨li,lc,-,ltot⟩:=control hp (am.mul bm) loss0
  (mul_nonneg (exp_pos δ).le (add_nonneg ht hh)) (x:=x) (fun θ => by
   have gb:b θ≤exp δ*((t+h)*(x*θ).R):=(bu θ).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
     (by gcongr; exact (ax θ).trans (bound _)) (TimeType.R_pos _).le) (exp_pos _).le)
   exact (mul_le_mul (ax θ) gb (b0 θ) (hp.nonneg _)).trans_eq (by ring))
 rw [← mul_assoc] at ltot
 refine ⟨d,di,dc,db,?_,_,li,lc,loss0,ltot,?_⟩
 · rw [← integral_mul_left_eq_self (soft p δ) x]
   exact integral_mono ((integrable_soft hp hδ).comp_mul_left x) di (fun θ =>
    mul_le_mul (Rsub sub len hx loV θ).1
     (max_le_max (sub_le_sub (minimum_soft_le hp pf c hx sub len θ) le_rfl) le_rfl)
     (le_max_right ..) (TimeType.R_pos _).le)
 · intro θ hd
   have hpos:δ<a θ:=by
    by_contra! hn
    unfold d at hd
    rw [max_eq_right (sub_nonpos.mpr hn),mul_zero] at hd
    exact lt_irrefl _ hd
   have val:d θ=(a θ-δ)*(lo*θ).R:=by
    rw [mul_comm, ← max_eq_left (sub_nonneg.mpr hpos.le)]
   have nn:=add_nonneg ht (ann θ)
   refine ⟨a θ,b θ,hpos,?_,rfl,fun y hy => ⟨minimum_le hp hy θ,
    mul_le_mul_of_nonneg_left (limits θ y hy).2 nn,
    val.trans_le (mul_le_mul_of_nonneg_left (limits θ y hy).1 (sub_nonneg.mpr hpos.le))⟩,bu θ⟩
   exact val.trans_le (mul_le_mul ((sub_le_self _ hδ).trans (le_add_of_nonneg_left ht))
    (limits θ lo loV).2 (TimeType.R_pos _).le nn)
end Price
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.H.Gates
variable {W:Type} [CommRing W] [Shop W]
class Digits (W:Type) [CommRing W] [Shop W]:Prop where
 digit : ∀ {x:W} {B},Small x B → base W<B →
  ∃ (n:ℕ) (y z:W),n≤B∧x=(n:W)*y+z∧Small y (base W)∧Small z (B/2)
def Offers (N Z:ℝ) (P:Test W → W → Prop):=
 tickets.Buys (1/N) (fun u => ∃ z,Small z Z ∧ ∀ t∈u,P t z)
lemma Offers.mono {N Z U} {P:Test W → W → Prop}
  (h:Offers N Z P) (e:Z≤U):Offers N U P:=
 Ticket.Buys.map h (by rintro _ ⟨z,f,c⟩; exact ⟨z,f.mono e,c⟩)
namespace Boost
open Filter Topology
structure Rates (c:ℕ) where
 r:ℝ
 m:ℝ
 hr:1≤r
 hm : 1 ≤ m
 cap:r^c≤3/2
 price:1/r+1/m≤1
lemma rates (c:ℕ):Nonempty (Rates c):=by
 have cont:ContinuousWithinAt (fun r:ℝ => r^c) (Set.Ioi 1) 1:=by fun_prop
 have ev : ∀ᶠ r in 𝓝[>] (1:ℝ),r^c<3/2:=
  cont.eventually (gt_mem_nhds (by norm_num))
 obtain ⟨r,cap,hr⟩:=(ev.and (eventually_mem_nhdsWithin)).exists
 change 1<r at hr
 have pos:0<1/r:=one_div_pos.mpr (zero_lt_one.trans hr)
 have p:0<1-1/r:=sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt zero_lt_one hr)
 exact ⟨⟨r,1/(1-1/r),hr.le,(le_div_iff₀ p).mpr (by linarith),
  cap.le,by rw [one_div_one_div]; linarith⟩⟩
variable {c:ℕ}
def Rates.A (q:Rates c):=4*q.m^c
lemma Rates.ge (q:Rates c):1≤q.A:=by
 unfold A; linarith [one_le_pow₀ (n:=c) q.hm]
lemma Rates.fee (q:Rates c) {N} (h:0≤N):
  1/(q.r*N)≤1/N-1/(q.m*N):=by
 rw [le_sub_iff_add_le, ← div_div, ← div_div]
 rw [← add_div]
 gcongr
 exact q.price
lemma Rates.width (q:Rates c) {F a B N} (hf:0≤F) (ha:a≤B) (hb:0≤B)
  (hn:0≤N):
  a*(F*(q.m*N)^c)+q.A*(B/2*F)*(q.r*N)^c≤q.A*(B*F)*N^c:=by
 have hA:=q.ge
 have hm:=q.hm
 calc
  _≤B*(F*(q.m*N)^c)+q.A*(B/2*F)*((3/2)*N^c):=by
   conv_lhs => rhs; rw [mul_pow]
   gcongr
   exact q.cap
  _=_:=by rw [mul_pow]; unfold A; ring
def Closed (P:W → Test W → W → Prop):=
 ∀ (n:ℕ) {t x y z w},P x t z → P y t w →
  P ((n:W)*x+y) t ((n:W)*z+w)
lemma scale_aux [Digits W] (q:Rates c) {N₀ F} (hN₀:base W≤N₀) (hf:0≤F)
  (P:W → Test W → W → Prop) (cl:Closed P)
  (head : ∀ M,N₀≤M → ∀ y,Small y (base W) → Offers M (F*M^c) (P y))
  {N} (hN:N₀≤N) {B} (hB:1≤B) {x} (hx:Small x B):
  Offers N (q.A*(B*F)*N^c) (P x):=by
 obtain ⟨i,hi⟩:=exists_nat_ge B
 induction i generalizing N B x with
 | zero => norm_num at hi; linarith
 | succ i ih =>
   have big:=Shop.base_ge (W:=W)
   have hn:0≤N:=by linarith
   have hb:0≤B:=zero_le_one.trans hB
   rcases le_or_gt B (base W) with l | g
   · refine (head N hN x (hx.mono l)).mono ?_
     rw [← mul_assoc]
     gcongr
     exact le_mul_of_one_le_left hf (one_le_mul_of_one_le_of_one_le q.ge hB)
   obtain ⟨n,y,z,ha,rfl,h1,h2⟩:=Digits.digit hx g
   have top:=head _ (hN.trans (le_mul_of_one_le_left hn q.hm)) y h1
   have bot:=ih (hN.trans (le_mul_of_one_le_left hn q.hr))
    (show 1≤B/2 by linarith) h2 (by push_cast at hi; linarith)
   refine Ticket.Buys.bind top ?_
   rintro u ⟨w,f,d⟩
   refine (Ticket.Buys.le bot (q.fee hn)).map ?_
   rintro v ⟨w',f',d'⟩
   exact ⟨_,((f.natCast_mul n).add f').mono (q.width hf ha hb hn),
    fun t ht => cl n (d t ht.1) (d' t ht.2)⟩
def pick (c):Rates c:=Classical.choice (rates c)
def extra (c):=(pow_unbounded_of_one_lt (pick c).A one_lt_two).choose
def bump (c):=c+extra c
lemma scale [Digits W] (c:ℕ) {N F} (hN:base W≤N) (hf:0≤F)
  (P:W → Test W → W → Prop) (cl:Closed P)
  (head : ∀ M,N≤M → ∀ y,Small y (base W) → Offers M (F*M^c) (P y))
  {B} (hB:1≤B) {x} (hx:Small x B):
  Offers N ((B*F)*N^(bump c)) (P x):=by
 refine (scale_aux (pick c) hN hf P cl head le_rfl hB hx).mono ?_
 have two:2≤N:=
  le_trans (by norm_num) (Shop.base_ge.trans hN)
 rw [bump,add_comm c,pow_add,← mul_assoc (B*F),mul_comm (pick c).A]
 gcongr
 exact (pow_unbounded_of_one_lt (pick c).A one_lt_two).choose_spec.le.trans
  (pow_le_pow_left₀ (by norm_num) two _)
end Boost
end CurveBSD.BSD.H.Gates
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter
open scoped Classical
structure Leaf (P K Λ:Type) where
 col:Type
 [ne:Nonempty col]
 L:Layout P col
 a:Matrix Λ col K
noncomputable instance projection2311L28p1:BsdAux.TypeOf (@Leaf.ne) := @Leaf.ne
namespace Leaf
variable {P Q K Λ Γ:Type} [Field K]
def fac (x:Leaf P K Λ):Factor P K Λ:=Factor.of x.L x.a
lemma exists_leaf {A:Factor P K Λ} {s} (h:A.On s):
  ∃ x:Leaf P K Λ,x.L.fmt.On s∧x.fac=A:=by
 obtain ⟨C,L,a,hL,rfl⟩:=h.exists_of
 cases isEmpty_or_nonempty C
 · refine ⟨⟨Unit,.tiny P Unit 0,0⟩,fun p _ _ _ => ?_,?_⟩
   · trivial
   · refine Factor.of_eq.mpr ⟨fun _ _ => False,?_,?_,?_,?_,?_⟩
     · exact fun h => (h rfl).elim
     · exact fun {_ i} => isEmptyElim i
     all_goals exact fun h => h.elim
 · exact ⟨⟨C,L,Matrix.of a⟩,hL,rfl⟩
abbrev map (x:Leaf P K Λ) (f:P → Q):Leaf Q K Λ:=
 ⟨_,x.L.map f,x.a⟩
abbrev shift (x:Leaf P K Λ) (r:ℝ):Leaf P K Λ:=
 ⟨_,x.L.shift r,x.a⟩
abbrev scale (x:Leaf P K Λ) (r:ℝ):Leaf P K Λ:=
 ⟨_,x.L.scale r,x.a⟩
abbrev act [Fintype Λ] (x:Leaf P K Λ) (m:Matrix Γ Λ K):Leaf P K Γ:=
 ⟨_,x.L,m*x.a⟩
abbrev pull (x:Leaf P K Λ) (f:Γ → Λ):Leaf P K Γ:=
 ⟨_,x.L,Matrix.of (fun g => x.a (f g))⟩
abbrev prod (x y:Leaf P K Λ):Leaf P K Λ:=
 ⟨_,x.L.prod y.L,Matrix.of (fun l i => x.a l i.1*y.a l i.2)⟩
abbrev tensor (x:Leaf P K Λ) (y:Leaf P K Γ):Leaf P K (Λ×Γ):=
 (x.pull Prod.fst).prod (y.pull Prod.snd)
@[simp] theorem fac_map (x:Leaf P K Λ) (f:P → Q):
  (x.map f).fac=Factor.map f x.fac:=rfl
@[simp] theorem fac_shift (x:Leaf P K Λ) (r:ℝ):
  (x.shift r).fac=x.fac*Factor.cash r:=by erw [fac,fac,Factor.of_mul_cash]
@[simp] theorem fac_scale (x:Leaf P K Λ) (r:ℝ):
  (x.scale r).fac=Factor.scale r x.fac:=rfl
@[simp] theorem fac_act [Fintype Λ] (x:Leaf P K Λ) (m:Matrix Γ Λ K):
  (x.act m).fac=Factor.matmul m x.fac:=rfl
@[simp] theorem fac_pull (x:Leaf P K Λ) (f:Γ → Λ):
  (x.pull f).fac=Factor.pull f x.fac:=rfl
@[simp] theorem fac_prod (x y:Leaf P K Λ):
  (x.prod y).fac=x.fac*y.fac:=rfl
@[simp] theorem fac_tensor (x:Leaf P K Λ) (y:Leaf P K Γ):
  (x.tensor y).fac=Factor.pull Prod.fst x.fac*Factor.pull Prod.snd y.fac:=rfl
structure Same (x y:Leaf P K Λ) {I:Type} (f:I → x.col) (g:I → y.col):Prop where
 agrees (p i j):x.L.fmt.agrees p (f i) (f j) ↔ y.L.fmt.agrees p (g i) (g j)
 score (i):x.L.score (f i)=y.L.score (g i)
 coeff (l i):x.a l (f i)=y.a l (g i)
variable {x y:Leaf P K Λ} {I J:Type} {f:I → x.col} {g:I → y.col}
omit [Field K] in
lemma Same.refl (x:Leaf P K Λ) (f:I → x.col):Same x x f f:=
 ⟨fun _ _ _ => Iff.rfl,fun _ => rfl,fun _ _ => rfl⟩
omit [Field K] in
lemma Same.comp (h:Same x y f g) (u:J → I):
  Same x y (f∘u) (g∘u):=
 ⟨fun _ _ _ => h.agrees .., fun _ => h.score _,fun _ _ => h.coeff ..⟩
omit [Field K] in
lemma Same.map (h:Same x y f g) (u:P → Q):
  Same (x.map u) (y.map u) f g:=
 ⟨fun _ _ _ => forall₂_congr fun _ _ => h.agrees ..,h.score,h.coeff⟩
omit [Field K] in
lemma Same.shift (h:Same x y f g) (r:ℝ):
  Same (x.shift r) (y.shift r) f g:=
 ⟨h.agrees,fun i => congrArg (· + r) (h.score i),h.coeff⟩
lemma Same.act [Fintype Λ] (h:Same x y f g) (m:Matrix Γ Λ K):
  Same (x.act m) (y.act m) f g:=
 ⟨h.agrees,h.score,fun _ _ => Finset.sum_congr rfl fun _ _ =>
  congrArg (_ * ·) (h.coeff ..)⟩
omit [Field K] in
lemma Same.pull (h:Same x y f g) (u:Γ → Λ):
  Same (x.pull u) (y.pull u) f g:=
 ⟨h.agrees,h.score,fun _ _ => h.coeff ..⟩
lemma Same.prod (h:Same x y f g) {x' y':Leaf P K Λ} {f':I → x'.col} {g'}
  (k:Same x' y' f' g'):
  Same (x.prod x') (y.prod y') (fun i => (f i,f' i)) (fun i => (g i,g' i)):=
 ⟨fun _ _ _ => and_congr (h.agrees ..) (k.agrees ..),
  fun i => congrArg₂ (· + ·) (h.score i) (k.score i),
  fun _ _ => congrArg₂ _ (h.coeff ..) (k.coeff ..)⟩
variable {T:Type}
structure Captures (l:Filter T) (x:Leaf P K Λ) (X:T → Leaf P K Λ):Prop where
 finite (t):Finite (X t).col
 fits (t) : ∃ g,Same (X t) x id g
 catches {I:Type} [Finite I] (f:I → x.col) : ∀ᶠ t in l, ∃ g,Same x (X t) f g
namespace Captures
variable {l:Filter T} {X Y:T → Leaf P K Λ}
omit [Field K] in
lemma refl (x:Leaf P K Λ) [Finite x.col]:Captures l x (fun _ => x):=
 ⟨fun _ => inferInstance,fun _ => ⟨_,.refl _ _⟩,
  fun _ => .of_forall fun _ => ⟨_,.refl _ _⟩⟩
omit [Field K] in
lemma on (h:Captures l x X) {s} (i:x.L.fmt.On s) (t):(X t).L.fmt.On s:=by
 obtain ⟨_,e⟩:=h.fits t
 exact fun p hp a b => (e.agrees p a b).mpr (i _ hp ..)
omit [Field K] in
lemma map (h:Captures l x X) (u:P → Q):
  Captures l (x.map u) (fun t => (X t).map u):=
 ⟨h.finite,fun t => (h.fits t).imp fun _ e => e.map u,
  fun f => (h.catches f).mono fun _ p => p.imp fun _ e => e.map u⟩
omit [Field K] in
lemma shift (h:Captures l x X) (u:ℝ):
  Captures l (x.shift u) (fun t => (X t).shift u):=
 ⟨h.finite,fun t => (h.fits t).imp fun _ e => e.shift u,
  fun f => (h.catches f).mono fun _ p => p.imp fun _ e => e.shift u⟩
lemma act [Fintype Λ] (h:Captures l x X) (u:Matrix Γ Λ K):
  Captures l (x.act u) (fun t => (X t).act u):=
 ⟨h.finite,fun t => (h.fits t).imp fun _ e => e.act u,
  fun f => (h.catches f).mono fun _ p => p.imp fun _ e => e.act u⟩
omit [Field K] in
lemma pull (h:Captures l x X) (u:Γ → Λ):
  Captures l (x.pull u) (fun t => (X t).pull u):=
 ⟨h.finite,fun t => (h.fits t).imp fun _ e => e.pull u,
  fun f => (h.catches f).mono fun _ p => p.imp fun _ e => e.pull u⟩
lemma prod (h:Captures l x X) (k:Captures l y Y):
  Captures l (x.prod y) (fun t => (X t).prod (Y t)) where
 finite t:=by
  have hx:=h.finite t
  have:=k.finite t
  exact inferInstanceAs (Finite ((X t).col×(Y t).col))
 fits t:=by
  obtain ⟨_,a⟩:=h.fits t
  obtain ⟨_,b⟩:=k.fits t
  exact ⟨_,(a.comp Prod.fst).prod (b.comp Prod.snd)⟩
 catches f:=by
  filter_upwards [h.catches (Prod.fst∘f),k.catches (Prod.snd∘f)]
  rintro t ⟨_,a⟩ ⟨_,b⟩
  exact ⟨_,a.prod b⟩
lemma tensor (h:Captures l x X) {z:Leaf P K Γ} {Z} (k:Captures l z Z):
  Captures l (x.tensor z) (fun t => (X t).tensor (Z t)):=
 (h.pull _).prod (k.pull _)
open Topology
lemma price [Finite Λ] (h:Captures l x X) (p:TF P K):
  Tendsto (fun t => (X t).fac.price p) l (𝓝 (x.fac.price p)):=by
 have fp (y:Leaf P K Λ):
   y.fac.price p=p.price y.L (fun i => ∑ᶠ l,y.a l i):=Factor.price_of p y.L y.a
 simp only [fp]
 apply tendsto_order.2
 constructor
 · intro z hz
   simp only [TF.price,lt_iSup_iff] at hz
   obtain ⟨s,F,hs,hz⟩:=hz
   rw [← TF.price_eq_eval] at hz
   filter_upwards [h.catches (fun i:s => (i:x.col))]
   rintro t ⟨g,e⟩
   exact hz.trans_le (p.price_select g (fun p a b hp => (e.agrees p a b).mp hp)
    (fun a => congrArg (∑ᶠ l, · l) (funext fun l => e.coeff l a))
    (fun a _ => (e.score a).le))
 · intro z hz
   refine .of_forall fun t => ?_
   obtain ⟨g,e⟩:=h.fits t
   exact lt_of_le_of_lt (p.price_select g (fun p a b hp => (e.agrees p a b).mp hp)
    (fun a => congrArg (∑ᶠ l, · l) (funext fun l => e.coeff l a))
    (fun a _ => (e.score a).le)) hz
end Captures
abbrev Trace (P K:Type) (n:ℕ):=
 (P → Fin n → Fin n → Prop)×(Fin n → ℝ)×(Fin n → ℕ → K)
abbrev Sample (P K:Type):=Finset (Σ n,Trace P K n)
def net (P K:Type):Ultrafilter (Sample P K):=Ultrafilter.of atTop
private def trace (x:Leaf P K Λ) (e:Λ ↪ ℕ) {n} (f:Fin n → x.col):
  Trace P K n:=
 (fun p i j => x.L.fmt.agrees p (f i) (f j),x.L.score∘f,
  fun i => Function.extend e (fun l => x.a l (f i)) 0)
private lemma request (x:Leaf P K Λ) (e:Λ ↪ ℕ) (t:Sample P K):
  ∃ y:Leaf P K Λ,Finite y.col∧(∃ g,Same y x id g) ∧
   ∀ {n} (f:Fin n → x.col),(⟨n,trace x e f⟩:Σ n,Trace P K n)∈t →
    ∃ g,Same x y f g:=by
 let R:={q:t // ∃ f,trace x e f=q.val.2}
 choose w hw using fun r:R => r.2
 let i:=Classical.choice x.ne
 let S:=insert i (⋃ r,Set.range (w r))
 have hS:S.Finite:=(Set.finite_iUnion fun _ => Set.finite_range _).insert i
 let H:=x.L.fmt.hull S
 have:Nonempty H:=⟨⟨i,x.L.fmt.subset_hull S (.inl rfl)⟩⟩
 let y:Leaf P K Λ:=⟨H,x.L.sub (x.L.fmt.rect_hull S),Matrix.of (fun l a => x.a l a)⟩
 refine ⟨y,(x.L.fmt.finite_hull hS).to_subtype,⟨Subtype.val,
  fun _ _ _ => Iff.rfl,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
 intro n f hf
 let r:R:=⟨⟨_,hf⟩,f,rfl⟩
 have he:trace x e f=trace x e (w r):=(hw r).symm
 refine ⟨fun a => ⟨w r a,x.L.fmt.subset_hull S <|
  .inr (Set.mem_iUnion.mpr ⟨r,a,rfl⟩)⟩, ?_,?_,?_⟩
 · exact fun p i j => Iff.of_eq (congrArg (·.1 p i j) he)
 · exact fun i => congrArg (·.2.1 i) he
 · intro l i
   simpa [trace,e.injective.extend_apply] using! congrArg (·.2.2 i (e l)) he
lemma exists_capture [Finite Λ] (x:Leaf P K Λ):
  ∃ X,Captures (net P K).toFilter x X:=by
 obtain ⟨e,he⟩:=Countable.exists_injective_nat Λ
 let e:Λ ↪ ℕ:=⟨e,he⟩
 choose X hX hf h using request x e
 refine ⟨X,hX,hf,?_⟩
 intro I _ f
 obtain ⟨n,⟨r⟩⟩:=Finite.exists_equiv_fin I
 apply Ultrafilter.of_le
 filter_upwards [eventually_ge_atTop
  ({⟨n,trace x e (f∘r.symm)⟩}:Sample P K)] with t ht
 obtain ⟨_,k⟩:=h t (f∘r.symm) (ht <| Finset.mem_singleton_self _)
 simpa [Function.comp_assoc] using Exists.intro _ (k.comp r)
structure Fund (v:LogVal K) (x:Leaf P K Λ) (r:x.col → K):Prop where
 sep:x.L.fmt.Sep r
 score (i):v (r i) = ↑(x.L.score i)
lemma exists_fund (x:Leaf P K Λ) [Finite x.col] (v:LogVal K)
  (issue:ℝ → K) (hi : ∀ c,v (issue c) = ↑c) : ∃ r,Fund v x r:=by
 let b:=Classical.choice x.ne
 let s:=x.L.fmt.finite_support.toFinset
 let w (p) (i) := -x.L.score b+x.L.score (x.L.fmt.mix {p} i b)
 refine ⟨fun i => issue (x.L.score b) * ∏ p∈s,issue (w p i),
  (.mul (.const _) (.prod (fun p _ => Format.Local.sep (p:=p) ?_))),?_⟩
 · intro i j e
   unfold w
   exact congrArg (fun k => issue (-_+x.L.score k)) (x.L.fmt.local_shot _ _ e)
 · intro i
   conv_rhs =>
    rw [x.L.sep.factor b s i (fun p hp => x.L.fmt.on_support _ (by simpa [s] using hp) ..)]
   rw [v.map_mul,hi,WithBot.coe_add]
   congr 1
   change _=(↑(∑ p∈s,w p i):WithBot ℝ)
   generalize s=t
   induction t using Finset.induction_on with
   | empty => simp
   | insert p t hp ih => rw [Finset.prod_insert hp,v.map_mul,hi,ih,Finset.sum_insert hp,← WithBot.coe_add]
variable {v:LogVal K} {r:x.col → K}
lemma Fund.map (h:Fund v x r) (f:P → Q):Fund v (x.map f) r:=
 ⟨h.sep.map f,h.score⟩
lemma Fund.shift (h:Fund v x r) {c:ℝ} {k} (hk:v k = ↑c):
  Fund v (x.shift c) (fun i => r i*k):=
 ⟨h.sep.mul (.const k),fun i => by rw [v.map_mul,h.score,hk,← WithBot.coe_add]; rfl⟩
lemma Fund.act [Fintype Λ] (h:Fund v x r) (m:Matrix Γ Λ K):Fund v (x.act m) r:=
 ⟨h.sep,h.score⟩
lemma Fund.pull (h:Fund v x r) (f:Γ → Λ):Fund v (x.pull f) r:=
 ⟨h.sep,h.score⟩
lemma Fund.prod (h:Fund v x r) {s} (g:Fund v y s):
  Fund v (x.prod y) (fun i => r i.1*s i.2):=
 ⟨h.sep.fst.mul g.sep.snd,fun i => by rw [v.map_mul,h.score,g.score,← WithBot.coe_add]; rfl⟩
lemma Fund.tensor (h:Fund v x r) {z:Leaf P K Γ} {s} (g:Fund v z s):
  Fund v (x.tensor z) (fun i => r i.1*s i.2):=
 (h.pull Prod.fst).prod (g.pull Prod.snd)
lemma Fund.nz (h:Fund v x r) (i):r i≠0:=by
 rw [ne_eq, ← v.eq_bot_iff,h.score]
 simp
private lemma reprice [Finite I] (p:TF P K) (L M:Layout P I)
  (e:M.fmt=L.fmt) (u:I → K) (hu:L.fmt.Sep u)
  (h : ∀ i,p.logVal (u i) = ↑(L.score i-M.score i))
  (a b:I → K) (hb : ∀ i,b i=a i*u i):
  p.eval M b≤p.eval L a:=by
 rw [← add_zero (p.eval L a)]
 apply p.eval_kernel (δ:=0) (fun i j => u i*if i=j then 1 else 0)
 · rw [e]
   exact hu.fst.mul (.delta _ _ Format.morph_fst Format.morph_snd)
 · intro i j
   split
   · subst j
     rw [mul_one,h,zero_add]
   · simp
 · intro j
   let:=Fintype.ofFinite I
   simp [finsum_eq_sum_of_fintype,hb]
lemma Fund.price [Finite x.col] [Fintype Λ] {p:TF P K}
  (h:Fund p.logVal x r):
  x.fac.price p=wbIncl (p.on x.L.fmt fun i => (∑ l,x.a l i)*r i):=by
 erw [fac,Factor.price_of,p.price_eq_eval]
 simp only [finsum_eq_sum_of_fintype]
 congr 1
 rw [← add_zero (p.on ..), ← WithBot.coe_zero,← TF.eval_const]
 refine le_antisymm (reprice p (x.L.fmt.layout 0) x.L rfl (fun i => (r i)⁻¹) ?_ ?_ _ _ ?_)
  (reprice p x.L (x.L.fmt.layout 0) rfl r h.sep (by simpa using h.score) _ _ (fun _ => rfl))
 · intro s i j
   rw [← mul_inv,← mul_inv]
   exact congrArg Inv.inv (h.sep s i j)
 · intro i
   change _=(↑(0-x.L.score i):WithBot ℝ)
   apply WithBot.add_left_cancel (x:=p.logVal (r i)) (by simpa using h.nz i)
   rw [← p.logVal.map_mul,mul_inv_cancel₀ (h.nz _),h.score,← WithBot.coe_add]
   simp
 · intro i; rw [mul_inv_cancel_right₀ (h.nz _)]
end Leaf
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
namespace CurveBSD.BSD.SharedCat.AdditiveClosure
open CategoryTheory Limits MonoidalCategory
variable {C E:Type*} [Category* E] [Category* C] (J:E ⥤ C) {X Y Z:C}
def Generates [Preadditive C]:Prop:=
 ∀ P:C → Prop,
  (∀ {A X},(J.obj A ≅ X) → P X) →
  (∀ {X Y Z},SumFrame X Y Z → P X → P Y → P Z) → ∀ X,P X
structure Probe (X:C) where
 A:E
 i:J.obj A ⟶ X
 o:X ⟶ J.obj A
variable {J} {I K:Type*}
def Sq (p:Probe J X) (q:Probe J Y) (a:p.A ⟶ q.A) (f:X ⟶ Y):Prop:=
 p.i ≫ f=J.map a ≫ q.i
lemma Probe.id (p:Probe J X):Sq p p (𝟙 _) (𝟙 X):=by simp [Sq]
lemma Sq.pipe {p:Probe J X} {q:Probe J Y} {r:Probe J Z} {a:p.A ⟶ q.A}
  {b:q.A ⟶ r.A} {f:X ⟶ Y} {g:Y ⟶ Z}
  (h:Sq p q a f) (k:Sq q r b g):Sq p r (a ≫ b) (f ≫ g):=by
 unfold Sq
 rw [← Category.assoc,h,Category.assoc,k,J.map_comp,Category.assoc]
lemma Sq.inv {p:Probe J X} {q:Probe J Y} {a:p.A ≅ q.A} {f:X ≅ Y}
  (h:Sq p q a.hom f.hom):Sq q p a.inv f.inv:=by
 unfold Sq
 rw [← cancel_mono f.hom]
 simp [show _=_ from h]
lemma Sq.matching {p:Probe J X} {q:Probe J Y} {a b:p.A ⟶ q.A} {f g:X ⟶ Y}
  (h:Sq p q a f) (k:Sq p q b g) (w:a=b):
  p.i ≫ f=p.i ≫ g:=by rw [h,k,w]
namespace Probe
abbrev iso {A:E} (e:J.obj A ≅ X):Probe J X:=⟨_,e.hom,e.inv⟩
variable (J) in
abbrev self (A:E):Probe J (J.obj A):=iso (Iso.refl _)
lemma self_sq (J:E ⥤ C) {A B:E} (a:A ⟶ B):
  Sq (self J A) (self J B) a (J.map a):=by simp [Sq,iso]
abbrev act (p:Probe J X) (f:X ⟶ Y) (g:Y ⟶ X):Probe J Y:=
 ⟨p.A,p.i ≫ f,g ≫ p.o⟩
variable [J.Full]
def dot (p q:Probe J X):p.A ⟶ q.A:=J.preimage (p.i ≫ q.o)
def entry (p:Probe J X) (q:Probe J Y) (f:X ⟶ Y):p.A ⟶ q.A:=
 J.preimage (p.i ≫ f ≫ q.o)
@[simp] lemma map_dot (p q:Probe J X):
  J.map (p.dot q)=p.i ≫ q.o:=J.map_preimage _
@[simp] lemma map_dot_assoc (p q:Probe J X)
  {BXZ} (BXw:_ ⟶ BXZ):
  J.map (p.dot q) ≫ BXw=p.i ≫ q.o ≫ BXw:=by
 symm
 apply BX.Follow.one
 symm
 apply map_dot <;> assumption
@[simp] lemma map_entry (p:Probe J X) (q:Probe J Y) (f:X ⟶ Y):
  J.map (p.entry q f)=p.i ≫ f ≫ q.o:=J.map_preimage _
@[simp] lemma map_entry_assoc (p:Probe J X) (q:Probe J Y) (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  J.map (p.entry q f) ≫ BXw=p.i ≫ f ≫ q.o ≫ BXw:=by
 have bxDiagram:J.map (p.entry q f)=p.i ≫ f ≫ q.o:=by
  apply map_entry <;> assumption
 simpa only [Category.assoc,Category.id_comp,Category.comp_id] using eq_whisker bxDiagram BXw
end Probe
variable [Preadditive C]
namespace Probe
abbrev next (p:Probe J X) (f:X ⟶ Y):=p.act f 0
lemma fwd (p:Probe J X) (f:X ⟶ Y):Sq p (p.next f) (𝟙 p.A) f:=by
 change _=J.map (𝟙 p.A) ≫ p.i ≫ f
 rw [J.map_id,Category.id_comp]
end Probe
def Total (p:I → Probe J X):Prop:=
 ∀ P:(X ⟶ X) → Prop,
  (∀ i,P ((p i).o ≫ (p i).i)) →
  (∀ a b,P a → P b → P (a+b)) → P (𝟙 X)
namespace Total
variable {p:I → Probe J X} {q:K → Probe J Y}
lemma ext (hp:Total p) {f g:X ⟶ Y} (h : ∀ i,(p i).i ≫ f=(p i).i ≫ g):
  f=g:=by
 simpa using hp (fun a => a ≫ f=a ≫ g) (by intro; simp [h])
  (by intros; simp only [Preadditive.add_comp, *])
lemma ext' (hp:Total p) {f g:Y ⟶ X} (h : ∀ i,f ≫ (p i).o=g ≫ (p i).o):
  f=g:=by
 simpa using hp (fun a => f ≫ a=g ≫ a) (by intro; rw [← Category.assoc,h,Category.assoc])
  (by intros; simp only [Preadditive.comp_add, *])
lemma entry_ext [J.Full] (hp:Total p) (hq:Total q) {f g:X ⟶ Y}
  (h : ∀ i j,(p i).entry (q j) f=(p i).entry (q j) g):f=g:=
 hp.ext fun i => hq.ext' fun j => by simpa using congrArg J.map (h i j)
lemma interpolate (hp:Total p) (hq:Total q)
  (a : ∀ i,J.obj (p i).A ⟶ Y) (b : ∀ j,X ⟶ J.obj (q j).A)
  (h : ∀ i j,a i ≫ (q j).o=(p i).i ≫ b j):
  ∃ f:X ⟶ Y,(∀ i,(p i).i ≫ f=a i) ∧ ∀ j,f ≫ (q j).o=b j:=by
 obtain ⟨f,hf⟩:=hp (fun e => ∃ f:X ⟶ Y, ∀ j,f ≫ (q j).o=e ≫ b j)
  (fun i => ⟨(p i).o ≫ a i,fun j => by rw [Category.assoc,Category.assoc,h]⟩)
  (by
   rintro _ _ ⟨f,hf⟩ ⟨g,hg⟩
   exact ⟨f+g,fun j => by rw [Preadditive.add_comp,Preadditive.add_comp,hf,hg]⟩)
 simp only [Category.id_comp] at hf
 exact ⟨f,fun i => hq.ext' fun j => by rw [Category.assoc,hf,h],hf⟩
lemma reindex (hp:Total p) (s:K → I) (hs:Function.Surjective s):
  Total (fun k => p (s k)):=
 fun P h => hp P (by intro i; obtain ⟨k,rfl⟩:=hs i; exact h k)
lemma equiv (hp:Total p) (s:K ≃ I):
  Total (fun k => p (s k)):=hp.reindex s s.surjective
lemma relabel [J.Full] {q:I → Probe J Y} (hp:Total p) (hq:Total q)
  (e : ∀ i,(p i).A ⟶ (q i).A)
  (h : ∀ i j,(p i).dot (p j) ≫ e j=e i ≫ (q i).dot (q j)):
  ∃ f:X ⟶ Y, ∀ i,Sq (p i) (q i) (e i) f:=by
 obtain ⟨f,hf,-⟩:=hp.interpolate hq (fun i => J.map (e i) ≫ (q i).i)
  (fun i => (p i).o ≫ J.map (e i)) (fun i j => by simpa using congrArg J.map (h i j).symm)
 exact ⟨f,hf⟩
lemma relabel_iso [J.Full] {q:K → Probe J Y} (hp:Total p) (hq:Total q)
  (s:I ≃ K) (e : ∀ i,(p i).A ≅ (q (s i)).A)
  (h : ∀ i j,(p i).dot (p j) ≫ (e j).hom =
   (e i).hom ≫ (q (s i)).dot (q (s j))):
  ∃ f:X ≅ Y, ∀ i,Sq (p i) (q (s i)) (e i).hom f.hom:=by
 obtain ⟨f,hf⟩:=hp.relabel (hq.equiv s) (fun i => (e i).hom) h
 obtain ⟨g,hg⟩:=(hq.equiv s).relabel hp (fun i => (e i).inv) (fun i j => by
  rw [Iso.comp_inv_eq,Category.assoc,h,Iso.inv_hom_id_assoc])
 exact ⟨⟨f,g,hp.ext fun i => ((hf i).pipe (hg i)).matching (p i).id (by simp),
  (hq.equiv s).ext fun i => ((hg i).pipe (hf i)).matching (q (s i)).id (by simp)⟩,hf⟩
variable (J) in
lemma self (A:E):Total (fun _:Unit => Probe.self J A):=
 fun _ h _ => by simpa [Probe.self,Probe.iso] using h ()
lemma affine (hp:Total p)
  (a:Y ⟶ X) (b:X ⟶ Y) (P:(Y ⟶ Y) → Prop)
  (h : ∀ i,P (a ≫ (p i).o ≫ (p i).i ≫ b))
  (add : ∀ f g,P f → P g → P (f+g)):
  P (a ≫ b):=by
 simpa using hp (fun f => P (a ≫ f ≫ b)) (by simpa using h)
  (by intros; rw [Preadditive.add_comp,Preadditive.comp_add]; apply add <;> assumption)
end Total
lemma Generates.total (h:Generates J) (X:C):Total (fun p:Probe J X => p):=
 h (fun X => Total (fun p:Probe J X => p))
  (fun e _ hp _ => by simpa [Probe.iso] using hp (.iso e))
  (by
   intro X Y Z s hx hy P hp add
   rw [← s.total]
   exact add _ _
    (hx.affine _ _ P (fun p => by simpa [Probe.act] using hp (p.act s.inl s.fst)) add)
    (hy.affine _ _ P (fun p => by simpa [Probe.act] using hp (p.act s.inr s.snd)) add)) X
variable [J.Full] [J.Faithful]
section
omit [Preadditive C]
lemma Sq.entry {p:Probe J X} {q:Probe J Y} {a:p.A ⟶ q.A} {f:X ⟶ Y}
  (h:Sq p q a f) (r:Probe J Y):
  p.entry r f=a ≫ q.dot r:=by
 apply J.map_injective
 rw [Probe.map_entry, ← Category.assoc,h,J.map_comp,Category.assoc,Probe.map_dot]
namespace Probe
lemma dot_act₁ (p:Probe J X) (q:Probe J Y) (f:X ⟶ Y) (g:Y ⟶ X):
  (p.act f g).dot q=p.entry q f:=by
 apply J.map_injective
 rw [map_dot,map_entry]
 exact Category.assoc ..
omit [J.Faithful] in
lemma dot_act₂ (p:Probe J X) (q:Probe J Y) (f:X ⟶ Y) (g:Y ⟶ X):
  p.dot (q.act g f)=p.entry q f:=rfl
@[simp] lemma entry_id (p q:Probe J X):p.entry q (𝟙 X)=p.dot q:=by
 apply J.map_injective
 simp
lemma entry_proj (p q r:Probe J X):
  p.entry q (r.o ≫ r.i)=p.dot r ≫ r.dot q:=by
 apply J.map_injective
 simp
@[simp] lemma dot_iso {A:E} (e:J.obj A ≅ X):
  (iso e).dot (iso e)=𝟙 A:=by
 apply J.map_injective
 erw [map_dot,J.map_id]
 exact e.hom_inv_id
@[simp] lemma dot_self (J:E ⥤ C) [J.Full] [J.Faithful] (A:E):
  (self J A).dot (self J A)=𝟙 A:=dot_iso _
end Probe
end
namespace Probe
variable [Preadditive E] [J.Additive]
lemma entry_add (p:Probe J X) (q:Probe J Y) (f g:X ⟶ Y):
  p.entry q (f+g)=p.entry q f+p.entry q g:=by
 apply J.map_injective
 simp [Preadditive.add_comp,Preadditive.comp_add]
@[simp] lemma entry_zero (p:Probe J X) (q:Probe J Y):
  p.entry q 0=0:=by
 apply J.map_injective
 simp
end Probe
variable (J) [MonoidalCategory E]
structure ProductData (X Y:C) where
 obj:C
 i (p:Probe J X) (q:Probe J Y):J.obj (p.A ⊗ q.A) ⟶ obj
 o (p:Probe J X) (q:Probe J Y):obj ⟶ J.obj (p.A ⊗ q.A)
variable {J}
abbrev ProductData.pair (T:ProductData J X Y) (p:Probe J X) (q:Probe J Y):
  Probe J T.obj:=
 ⟨p.A ⊗ q.A,T.i p q,T.o p q⟩
variable (J) in
structure Product (X Y:C) extends ProductData J X Y where
 dot (p r:Probe J X) (q s:Probe J Y):
  (toProductData.pair p q).dot (toProductData.pair r s) =
   p.dot r ⊗ₘ q.dot s
 total:Total (fun a:_×_ => toProductData.pair a.1 a.2)
namespace Product
variable (T:Product J X Y) {X' Y':C} (U:Product J X' Y')
lemma exists_map (f:X ⟶ X') (g:Y ⟶ Y'):
  ∃ t:T.obj ⟶ U.obj, ∀ (p:Probe J X) (q:Probe J Y)
   (r:Probe J X') (s:Probe J Y'),
   (T.pair p q).entry (U.pair r s) t=p.entry r f ⊗ₘ q.entry s g:=by
 have col (p:Probe J X) (q:Probe J Y) (r:Probe J X') (s:Probe J Y'):
   (U.pair (p.act f 0) (q.act g 0)).dot (U.pair r s) =
    p.entry r f ⊗ₘ q.entry s g:=by
  erw [U.dot,Probe.dot_act₁,Probe.dot_act₁]
 obtain ⟨t,ht,-⟩:=T.total.interpolate U.total
  (fun a => (U.pair (a.1.act f 0) (a.2.act g 0)).i)
  (fun b => (T.pair (b.1.act 0 f) (b.2.act 0 g)).o)
  (by
   rintro ⟨p,q⟩ ⟨r,s⟩
   erw [← Probe.map_dot, ← Probe.map_dot,col,T.dot,Probe.dot_act₂,Probe.dot_act₂])
 refine ⟨t,fun p q r s => ?_⟩
 apply J.map_injective
 erw [Probe.map_entry, ← Category.assoc,ht (p,q), ← col,Probe.map_dot]
def map (f:X ⟶ X') (g:Y ⟶ Y'):T.obj ⟶ U.obj:=(T.exists_map U f g).choose
lemma entry (p:Probe J X) (q:Probe J Y) (r:Probe J X') (s:Probe J Y')
  (f:X ⟶ X') (g:Y ⟶ Y'):
  (T.pair p q).entry (U.pair r s) (T.map U f g)=p.entry r f ⊗ₘ q.entry s g:=
 (T.exists_map U f g).choose_spec ..
lemma sq {p:Probe J X} {q:Probe J Y} {r:Probe J X'} {s:Probe J Y'}
  {f:X ⟶ X'} {g:Y ⟶ Y'} {a:p.A ⟶ r.A} {b:q.A ⟶ s.A}
  (h:Sq p r a f) (k:Sq q s b g):
  Sq (T.pair p q) (U.pair r s) (a ⊗ₘ b) (T.map U f g):=by
 apply U.total.ext'
 rintro ⟨u,v⟩
 erw [Category.assoc, ← Probe.map_entry,Category.assoc, ← Probe.map_dot, ← J.map_comp,
  T.entry,U.dot,h.entry,k.entry,tensorHom_comp_tensorHom]
lemma id:T.map T (𝟙 _) (𝟙 _)=𝟙 _:=
 T.total.ext fun ⟨p,q⟩ =>
  (T.sq T p.id q.id).matching (T.pair p q).id (id_tensorHom_id ..)
lemma comp {X'' Y'':C} (V:Product J X'' Y'')
  (f:X ⟶ X') (g:Y ⟶ Y') (f':X' ⟶ X'') (g':Y' ⟶ Y''):
  T.map U f g ≫ U.map V f' g'=T.map V (f ≫ f') (g ≫ g'):=
 T.total.ext fun ⟨p,q⟩ =>
  ((T.sq U (p.fwd f) (q.fwd g)).pipe
   (U.sq V ((p.next f).fwd f') ((q.next g).fwd g'))).matching
   (T.sq V ((p.fwd f).pipe ((p.next f).fwd f')) ((q.fwd g).pipe ((q.next g).fwd g')))
   (tensorHom_comp_tensorHom ..)
lemma map_proj (p:Probe J X) (q:Probe J Y):
  T.map T (p.o ≫ p.i) (q.o ≫ q.i)=(T.pair p q).o ≫ (T.pair p q).i:=
 T.total.entry_ext T.total fun ⟨_,_⟩ ⟨_,_⟩ => by
  erw [T.entry,Probe.entry_proj,Probe.entry_proj,Probe.entry_proj,T.dot,T.dot,
   tensorHom_comp_tensorHom]
variable [Preadditive E] [J.Additive] [MonoidalPreadditive E]
open MonoidalPreadditive
lemma add₁ (f f':X ⟶ X') (g:Y ⟶ Y'):
  T.map U (f+f') g=T.map U f g+T.map U f' g:=
 T.total.entry_ext U.total fun _ _ => by
  erw [Probe.entry_add,T.entry,T.entry,T.entry,Probe.entry_add,add_tensor]
lemma add₂ (f:X ⟶ X') (g g':Y ⟶ Y'):
  T.map U f (g+g')=T.map U f g+T.map U f g':=
 T.total.entry_ext U.total fun _ _ => by
  erw [Probe.entry_add,T.entry,T.entry,T.entry,Probe.entry_add,tensor_add]
lemma total_pair {p:I → Probe J X} {q:K → Probe J Y} (hp:Total p) (hq:Total q):
  Total (fun a:I×K => T.pair (p a.1) (q a.2)):=by
 intro P h add
 rw [← T.id]
 refine hp (fun f => P (T.map T f (𝟙 _))) (fun i => ?_)
  (fun _ _ h k => by rw [add₁]; exact add _ _ h k)
 exact hq (fun g => P (T.map T _ g)) (fun j => by rw [map_proj]; exact h (i,j))
  (fun _ _ h k => by rw [add₂]; exact add _ _ h k)
end Product
end CurveBSD.BSD.SharedCat.AdditiveClosure
end
section
open CategoryTheory
namespace CurveBSD.BSD.SharedCat.AdditiveClosure
open CategoryTheory Limits MonoidalCategory
variable {C E:Type*} [Category* E] [Category* C] (J:E ⥤ C) {X Y Z:C}
variable {J} [Preadditive C] [J.Full] [J.Faithful]
variable [MonoidalCategory E]
namespace Product
open Probe
def base {A B:E} (e:J.obj A ≅ X) (d:J.obj B ≅ Y):Product J X Y where
 obj:=J.obj (A ⊗ B)
 i p q:=J.map (p.dot (iso e) ⊗ₘ q.dot (iso d))
 o p q:=J.map ((iso e).dot p ⊗ₘ (iso d).dot q)
 dot p r q s:=by
  apply J.map_injective
  rw [map_dot]
  change J.map (_ ⊗ₘ _) ≫ J.map (_ ⊗ₘ _)=_
  have x:p.dot (iso e) ≫ (iso e).dot r=p.dot r:=by
   apply J.map_injective
   simp [iso]
  have y:q.dot (iso d) ≫ (iso d).dot s=q.dot s:=by
   apply J.map_injective
   simp [iso]
  erw [← J.map_comp,tensorHom_comp_tensorHom,x,y]
 total:=by
  intro P h _
  specialize h (iso e,iso d)
  change P (J.map (_ ⊗ₘ _) ≫ J.map (_ ⊗ₘ _)) at h
  erw [dot_iso,dot_iso,id_tensorHom_id,J.map_id,Category.id_comp] at h
  exact h
def flip [BraidedCategory E] (T:Product J Y X):Product J X Y where
 obj:=T.obj
 i p q:=J.map (β_ _ _).hom ≫ (T.pair q p).i
 o p q:=(T.pair q p).o ≫ J.map (β_ _ _).inv
 dot p r q s:=by
  apply J.map_injective
  rw [map_dot]
  change (J.map _ ≫ (T.pair q p).i) ≫ (T.pair s r).o ≫ J.map _=_
  erw [Category.assoc, ← Category.assoc (T.pair q p).i, ← map_dot,T.dot,
   ← J.map_comp, ← J.map_comp, ← Category.assoc, ← BraidedCategory.braiding_naturality,
   Category.assoc,Iso.hom_inv_id,Category.comp_id]
 total:=by
  intro P h add
  refine T.total P ?_ add
  rintro ⟨q,p⟩
  specialize h (p,q)
  change P ((_ ≫ J.map _) ≫ J.map _ ≫ _) at h
  erw [Category.assoc,Iso.map_inv_hom_id_assoc] at h
  exact h
variable [Preadditive E] [J.Additive] [MonoidalPreadditive E]
open MonoidalPreadditive
lemma zero (T:Product J X Y) (p:Probe J X) (q:Probe J Y) (hi:p.i=0) (ho:p.o=0):
  (T.pair p q).i=0∧(T.pair p q).o=0:=by
 constructor
 · apply T.total.ext'
   rintro ⟨r,s⟩
   have h:p.dot r=0:=J.map_injective (by simp [hi])
   erw [← map_dot,T.dot,h,zero_tensor,J.map_zero,zero_comp]
 · apply T.total.ext
   rintro ⟨r,s⟩
   have h:r.dot p=0:=J.map_injective (by simp [ho])
   erw [← map_dot,T.dot,h,zero_tensor,J.map_zero,comp_zero]
variable {X₁ X₂:C} [HasBinaryBiproducts C] (s:SumFrame X₁ X₂ X)
 (T:Product J X₁ Y) (U:Product J X₂ Y)
abbrev sumData:ProductData J X Y where
 obj:=T.obj ⊞ U.obj
 i p q:=biprod.lift (T.pair (p.act s.fst s.inl) q).i (U.pair (p.act s.snd s.inr) q).i
 o p q:=biprod.desc (T.pair (p.act s.fst s.inl) q).o (U.pair (p.act s.snd s.inr) q).o
lemma sumTotal:Total (fun a:_×_ => (sumData s T U).pair a.1 a.2):=by
 intro P h add
 erw [← biprod.total]
 apply add
 · refine T.total.affine _ _ _ ?_ add
   rintro ⟨p,q⟩
   let r:=p.act s.inl s.fst
   let a:=r.act s.fst s.inl
   let b:=r.act s.snd s.inr
   obtain ⟨hi,ho⟩:=U.zero b q (by simp [b,r,act]) (by simp [b,r,act])
   have ha:a=p:=by simp [a,r,act]
   specialize h (r,q)
   change P (biprod.desc _ _ ≫ biprod.lift _ _) at h
   erw [biprod.desc_eq,biprod.lift_eq,hi,ho,comp_zero,zero_comp,add_zero, add_zero,Category.assoc] at h

   rw [← ha]
   exact h
 · refine U.total.affine _ _ _ ?_ add
   rintro ⟨p,q⟩
   let r:=p.act s.inr s.snd
   let a:=r.act s.snd s.inr
   let b:=r.act s.fst s.inl
   obtain ⟨hi,ho⟩:=T.zero b q (by simp [b,r,act]) (by simp [b,r,act])
   have ha:a=p:=by simp [a,r,act]
   specialize h (r,q)
   change P (biprod.desc _ _ ≫ biprod.lift _ _) at h
   erw [biprod.desc_eq,biprod.lift_eq,hi,ho,comp_zero,zero_comp,zero_add,
    zero_add,Category.assoc] at h
   rw [← ha]
   exact h
def sum:Product J X Y where
 toProductData:=sumData s T U
 total:=sumTotal s T U
 dot p r q v:=by
  have h:(p.act s.fst s.inl).dot (r.act s.fst s.inl) +
    (p.act s.snd s.inr).dot (r.act s.snd s.inr)=p.dot r:=by
   apply J.map_injective
   erw [J.map_add,map_dot,map_dot,map_dot]
   simpa only [act,Category.assoc,Category.id_comp,Category.comp_id,Preadditive.add_comp,Preadditive.comp_add] using
    congrArg (fun f => p.i ≫ f ≫ r.o) s.total
  apply J.map_injective
  rw [map_dot]
  change biprod.lift _ _ ≫ biprod.desc _ _=_
  erw [biprod.lift_desc, ← map_dot, ← map_dot,T.dot,U.dot,
   ← J.map_add, ← add_tensor,h]
lemma nonempty [BraidedCategory E] (g:Generates J) (X Y:C):Nonempty (Product J X Y):=
 g (fun X => Nonempty (Product J X Y))
  (fun {A X} e => (g (fun Y => Nonempty (Product J Y X))
   (fun d => ⟨base d e⟩)
   (by rintro _ _ _ t ⟨x⟩ ⟨y⟩; exact ⟨sum t x y⟩) Y).map flip)
  (by rintro _ _ _ t ⟨x⟩ ⟨y⟩; exact ⟨sum t x y⟩) X
end Product
variable (J) [Preadditive E] [J.Additive] [MonoidalPreadditive E]
structure TensorData where
 gen:Generates J
 T (X Y:C):Product J X Y
variable {J}
namespace TensorData
variable (d:TensorData J)
open Probe
abbrev prod (X Y:C):C:=(d.T X Y).obj
abbrev mul (p:Probe J X) (q:Probe J Y):Probe J (d.prod X Y):=
 (d.T X Y).pair p q
lemma exists_left (X:C) : ∃ e:d.prod (J.obj (𝟙_ E)) X ≅ X,
  ∀ p,Sq (d.mul (self J _) p) p (λ_ p.A).hom e.hom:=by
 obtain ⟨e,h⟩:=((d.T _ _).total_pair (Total.self J (𝟙_ E)) (d.gen.total X)).relabel_iso
  (d.gen.total X) (Equiv.punitProd _) (fun i => λ_ i.2.A)
  (fun _ _ => by erw [Product.dot,dot_self,id_tensorHom,leftUnitor_naturality]; rfl)
 exact ⟨e,fun p => h ((),p)⟩
lemma exists_right (X:C) : ∃ e:d.prod X (J.obj (𝟙_ E)) ≅ X,
  ∀ p,Sq (d.mul p (self J _)) p (ρ_ p.A).hom e.hom:=by
 obtain ⟨e,h⟩:=((d.T _ _).total_pair (d.gen.total X) (Total.self J (𝟙_ E))).relabel_iso
  (d.gen.total X) (Equiv.prodPUnit _) (fun i => ρ_ i.1.A)
  (fun _ _ => by erw [Product.dot,dot_self,tensorHom_id,rightUnitor_naturality]; rfl)
 exact ⟨e,fun p => h (p,())⟩
lemma exists_assoc (X Y Z:C) : ∃ e:d.prod (d.prod X Y) Z ≅ d.prod X (d.prod Y Z),
  ∀ p q r,Sq (d.mul (d.mul p q) r) (d.mul p (d.mul q r)) (α_ p.A q.A r.A).hom e.hom:=by
 obtain ⟨e,h⟩:=((d.T _ _).total_pair (d.T X Y).total (d.gen.total Z)).relabel_iso
  ((d.T _ _).total_pair (d.gen.total X) (d.T Y Z).total)
  (Equiv.prodAssoc ..) (fun i => α_ i.1.1.A i.1.2.A i.2.A)
  (fun _ _ => by
   erw [Product.dot,Product.dot,Product.dot,Product.dot]
   exact associator_naturality ..)
 exact ⟨e,fun p q r => h ((p,q),r)⟩
omit [J.Faithful] [Preadditive E] [J.Additive] [MonoidalPreadditive E] in
lemma exists_braid [BraidedCategory E] (X Y:C):
  ∃ e:d.prod X Y ≅ d.prod Y X,
   ∀ p q,Sq (d.mul p q) (d.mul q p) (β_ p.A q.A).hom e.hom:=by
 obtain ⟨e,h⟩:=(d.T X Y).total.relabel_iso (d.T Y X).total
  (Equiv.prodComm ..) (fun i => β_ i.1.A i.2.A)
  (fun _ _ => by erw [Product.dot,Product.dot]; exact BraidedCategory.braiding_naturality ..)
 exact ⟨e,fun p q => h (p,q)⟩
abbrev raw:MonoidalCategoryStruct C where
 tensorObj:=d.prod
 tensorHom:=(d.T _ _).map (d.T _ _)
 whiskerLeft X _ _ f:=(d.T _ _).map (d.T _ _) (𝟙 X) f
 whiskerRight f X:=(d.T _ _).map (d.T _ _) f (𝟙 X)
 tensorUnit:=J.obj (𝟙_ E)
 associator X Y Z:=(d.exists_assoc X Y Z).choose
 leftUnitor X:=(d.exists_left X).choose
 rightUnitor X:=(d.exists_right X).choose
variable (J) in
abbrev unit:=self J (𝟙_ E)
variable (p:Probe J X) (q:Probe J Y) (r:Probe J Z)
lemma ass:letI:=d.raw
  Sq (d.mul (d.mul p q) r) (d.mul p (d.mul q r)) (α_ p.A q.A r.A).hom (α_ X Y Z).hom:=
 (d.exists_assoc X Y Z).choose_spec ..
lemma lu:letI:=d.raw
  Sq (d.mul (unit J) p) p (λ_ p.A).hom (λ_ X).hom:=
 (d.exists_left X).choose_spec ..
lemma ru:letI:=d.raw
  Sq (d.mul p (unit J)) p (ρ_ p.A).hom (ρ_ X).hom:=
 (d.exists_right X).choose_spec ..
section
variable {p q} {X' Y':C} {p':Probe J X'} {q':Probe J Y'}
 {f:X ⟶ X'} {g:Y ⟶ Y'} {a:p.A ⟶ p'.A} {b:q.A ⟶ q'.A}
lemma tensor (h:Sq p p' a f) (k:Sq q q' b g):letI:=d.raw
  Sq (d.mul p q) (d.mul p' q') (a ⊗ₘ b) (f ⊗ₘ g):=
 (d.T _ _).sq _ h k
lemma wl (p:Probe J X) (k:Sq q q' b g):letI:=d.raw
  Sq (d.mul p q) (d.mul p q') (p.A ◁ b) (X ◁ g):=by
 erw [← id_tensorHom]
 exact d.tensor p.id k
lemma wr (h:Sq p p' a f) (q:Probe J Y):letI:=d.raw
  Sq (d.mul p q) (d.mul p' q) (a ▷ q.A) (f ▷ Y):=by
 erw [← tensorHom_id]
 exact d.tensor h q.id
lemma total {I K:Type*} {p:I → Probe J X} {q:K → Probe J Y}
  (hp:Total p) (hq:Total q):Total (fun a:I×K => d.mul (p a.1) (q a.2)):=
 (d.T _ _).total_pair hp hq
end
abbrev mon:MonoidalCategory C where
 toMonoidalCategoryStruct:=d.raw
 tensorHom_def {X X' Y Y'} f g:=by
  simpa using! ((d.T _ _).comp (d.T _ _) (d.T _ _) f (𝟙 Y) (𝟙 X') g).symm
 id_tensorHom_id X Y:=(d.T X Y).id
 tensorHom_comp_tensorHom:=(d.T _ _).comp (d.T _ _) (d.T _ _)
 whiskerLeft_id X Y:=(d.T X Y).id
 id_whiskerRight X Y:=(d.T X Y).id
 associator_naturality {X Y Z} _ _ _ f g h:=
  (d.total (d.T X Y).total (d.gen.total Z)).ext fun ⟨⟨p,q⟩,r⟩ =>
   ((d.tensor (d.tensor (p.fwd f) (q.fwd g)) (r.fwd h)).pipe (d.ass _ _ _)).matching
    ((d.ass p q r).pipe (d.tensor (p.fwd f) (d.tensor (q.fwd g) (r.fwd h))))
    (associator_naturality ..)
 leftUnitor_naturality {X} _ f:=
  (d.total (Total.self J (𝟙_ E)) (d.gen.total X)).ext fun ⟨_,p⟩ =>
   ((d.wl (unit J) (p.fwd f)).pipe (d.lu _)).matching
    ((d.lu p).pipe (p.fwd f)) (leftUnitor_naturality ..)
 rightUnitor_naturality {X} _ f:=
  (d.total (d.gen.total X) (Total.self J (𝟙_ E))).ext fun ⟨p,_⟩ =>
   ((d.wr (p.fwd f) (unit J)).pipe (d.ru _)).matching
    ((d.ru p).pipe (p.fwd f)) (rightUnitor_naturality ..)
 pentagon X Y Z W:=
  (d.total (d.total (d.T X Y).total (d.gen.total Z)) (d.gen.total W)).ext fun ⟨⟨⟨p,q⟩,r⟩,s⟩ =>
   ((d.wr (d.ass p q r) s).pipe ((d.ass ..).pipe (d.wl p (d.ass q r s)))).matching
    ((d.ass _ r s).pipe (d.ass p q _)) (pentagon ..)
 triangle X Y:=
  (d.total (d.total (d.gen.total X) (Total.self J (𝟙_ E))) (d.gen.total Y)).ext
   fun ⟨⟨p,_⟩,q⟩ =>
    ((d.ass p (unit J) q).pipe (d.wl p (d.lu q))).matching (d.wr (d.ru p) q) (triangle ..)
lemma preadd:letI:=d.mon; MonoidalPreadditive C:=
 letI:=d.mon
 { whiskerLeft_add:=(d.T _ _).add₂ (d.T _ _) _
   , add_whiskerRight f g:=(d.T _ _).add₁ (d.T _ _) f g _
   , whiskerLeft_zero {X Y Z}:=by
      simpa using! (d.T X Y).add₂ (d.T X Z) (𝟙 X) 0 0
   , zero_whiskerRight {X Y Z}:=by
      simpa using! (d.T Y X).add₁ (d.T Z X) 0 0 (𝟙 X) }
section
variable [BraidedCategory E]
omit [J.Faithful] [Preadditive E] [J.Additive] [MonoidalPreadditive E] in
lemma br:Sq (d.mul p q) (d.mul q p) (β_ p.A q.A).hom (d.exists_braid X Y).choose.hom:=
 (d.exists_braid X Y).choose_spec ..
open BraidedCategory
abbrev braid:letI:=d.mon; BraidedCategory C:=
 letI:=d.mon
 { braiding X Y:=(d.exists_braid X Y).choose
   braiding_naturality_right X {Y} _ f:=
    (d.T X Y).total.ext fun ⟨p,q⟩ =>
     ((d.wl p (q.fwd f)).pipe (d.br ..)).matching
      ((d.br p q).pipe (d.wr (q.fwd f) p)) (braiding_naturality_right ..)
   braiding_naturality_left {X} _ f Y:=
    (d.T X Y).total.ext fun ⟨p,q⟩ =>
     ((d.wr (p.fwd f) q).pipe (d.br ..)).matching
      ((d.br p q).pipe (d.wl q (p.fwd f))) (braiding_naturality_left ..)
   hexagon_forward X Y Z:=
    (d.total (d.T X Y).total (d.gen.total Z)).ext fun ⟨⟨p,q⟩,r⟩ =>
     ((d.ass p q r).pipe ((d.br ..).pipe (d.ass ..))).matching
      ((d.wr (d.br p q) r).pipe ((d.ass ..).pipe (d.wl q (d.br p r)))) (hexagon_forward ..)
   hexagon_reverse X Y Z:=
    (d.total (d.gen.total X) (d.T Y Z).total).ext fun ⟨p,q,r⟩ =>
     ((d.ass p q r).inv.pipe ((d.br ..).pipe (d.ass ..).inv)).matching
      ((d.wl p (d.br q r)).pipe ((d.ass ..).inv.pipe (d.wr (d.br p r) q))) (hexagon_reverse ..) }
end
lemma symmetry [BraidedCategory E] (h : ∀ X Y:E,(β_ X Y).hom ≫ (β_ Y X).hom=𝟙 _)
  (X Y:C):
  letI:=d.mon; letI:=d.braid
  (β_ X Y).hom ≫ (β_ Y X).hom=𝟙 _:=
 (d.T X Y).total.ext fun ⟨p,q⟩ =>
  ((d.br p q).pipe (d.br q p)).matching (d.mul p q).id (h ..)
lemma single (A B:E):
  Total (fun _:Unit => d.mul (self J A) (self J B)):=
 (d.total (Total.self J A) (Total.self J B)).equiv (Equiv.punitProd Unit).symm
lemma exists_mu (A B:E):
  ∃ e:d.prod (J.obj A) (J.obj B) ≅ J.obj (A ⊗ B),
   Sq (d.mul (self J A) (self J B)) (self J (A ⊗ B)) (𝟙 (A ⊗ B)) e.hom:=by
 obtain ⟨e,h⟩:=(d.single A B).relabel_iso (Total.self J (A ⊗ B)) (Equiv.refl _)
  (fun _ => Iso.refl (A ⊗ B)) (fun _ _ => by
   erw [Product.dot,dot_self,dot_self,id_tensorHom_id,dot_self]; rfl)
 exact ⟨e,h ()⟩
lemma mu (A B:E):
  Sq (d.mul (self J A) (self J B)) (self J (A ⊗ B))
   (𝟙 (A ⊗ B)) (d.exists_mu A B).choose.hom:=
 (d.exists_mu A B).choose_spec
def core:letI:=d.mon; J.CoreMonoidal:=
 letI:=d.mon
 { εIso:=Iso.refl _
   μIso A B:=(d.exists_mu A B).choose
   μIso_hom_natural_left {A} _ f B:=
    (d.single A B).ext fun _ =>
     ((d.wr (self_sq J f) (self J B)).pipe (d.mu ..)).matching
      ((d.mu A B).pipe (self_sq J (f ▷ B))) (by erw [Category.comp_id,Category.id_comp])
   μIso_hom_natural_right {B} _ A f:=
    (d.single A B).ext fun _ =>
     ((d.wl (self J A) (self_sq J f)).pipe (d.mu ..)).matching
      ((d.mu A B).pipe (self_sq J (A ◁ f))) (by erw [Category.comp_id,Category.id_comp])
   associativity A B S:=
    (d.total (d.single A B) (Total.self J S)).ext fun _ =>
     ((d.wr (d.mu A B) (self J S)).pipe
      ((d.mu ..).pipe (self_sq J (α_ A B S).hom))).matching
      ((d.ass ..).pipe ((d.wl (self J A) (d.mu B S)).pipe (d.mu ..))) (by
       erw [id_whiskerRight,whiskerLeft_id,Category.id_comp,
        Category.id_comp,Category.id_comp,Category.comp_id])
   left_unitality A:=by
    erw [Iso.refl_hom,id_whiskerRight,Category.id_comp]
    exact (d.single _ A).ext fun _ =>
     (d.lu (self J A)).matching ((d.mu ..).pipe (self_sq J _)) (Category.id_comp _).symm
   right_unitality A:=by
    erw [Iso.refl_hom,whiskerLeft_id,Category.id_comp]
    exact (d.single A _).ext fun _ =>
     (d.ru (self J A)).matching ((d.mu ..).pipe (self_sq J _)) (Category.id_comp _).symm }
abbrev braided [BraidedCategory E]:
  letI:=d.mon; letI:=d.braid
  J.Braided:=
 letI:=d.mon
 letI:=d.braid
 { toMonoidal:=d.core.toMonoidal
   braided A B:=
    (d.single A B).ext fun _ =>
     ((d.mu A B).pipe (self_sq J (β_ A B).hom)).matching
      ((d.br ..).pipe (d.mu B A)) (by erw [Category.id_comp,Category.comp_id]) }
end TensorData
variable (J) [BraidedCategory E]
structure Extension where
 [mon:MonoidalCategory C]
 [preadd:MonoidalPreadditive C]
 [braid:BraidedCategory C]
 [braided:J.Braided]
 symmetry (h : ∀ X Y:E,(β_ X Y).hom ≫ (β_ Y X).hom=𝟙 _) (X Y:C):
  (β_ X Y).hom ≫ (β_ Y X).hom=𝟙 _
variable {J}
lemma Generates.extend [HasBinaryBiproducts C] (g:Generates J):
    Nonempty (Extension J):=
  let d:TensorData J:=⟨g,fun X Y => (Product.nonempty g X Y).some⟩
  ⟨{ mon:=d.mon
     preadd:=d.preadd
     braid:=d.braid
     braided:=d.braided
     symmetry:=d.symmetry }⟩
end CurveBSD.BSD.SharedCat.AdditiveClosure
end
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.H.Mat
open P2
universe u
structure Rate where
 dim:ℕ → ℕ
 pos : ∀ n,0<dim n
 poly : ∃ C k:ℕ, ∀ n,dim n≤C*(n+1)^k
instance:One Rate:=⟨⟨fun _ => 1,by simp,1,0,by simp⟩⟩
abbrev Box (r:Rate):=
 ∀ n,Matrix (Fin (r.dim n)) (Fin (r.dim n)) Qbar
structure Speed where
 u:Ultrafilter ℕ
 cofinal:u.toFilter≤atTop
lemma Speed.top (σ:Speed):Tendsto (fun n:ℕ => n+1) σ.u atTop:=
 (tendsto_add_atTop_nat _).mono_left σ.cofinal
abbrev Family (F:Level) (r:Rate):=
 ∀ n,Matrix (Fin (r.dim n)) (Fin (r.dim n)) F
variable {F:Level} {r:Rate}
def times (r:Rate):(ℕ → F) →+* Family F r where
 toFun a n:=Matrix.scalar _ (a n)
 map_zero':=funext fun _ => map_zero _
 map_one':=funext fun _ => map_one _
 map_add' _ _:=funext fun _ => map_add _ _ _
 map_mul' _ _:=funext fun _ => map_mul _ _ _
def tr (M:Family F r):Family F r:=fun n => (M n).transpose
def radial (n:ℕ) (h:ℝ):ℝ:=Real.exp (↑(n+1:ℕ)*h)
def Eligible (σ:Speed) (M:Family F r):Prop:=
 ∃ h:ℝ, ∀ᶠ n in σ.u.toFilter, ∀ i j,IsIntegral ℤ (M n i j) ∧
  ∀ v:NumberField.InfinitePlace F,v (M n i j)≤radial n h
abbrev Tag (σ:Speed) (a:ℕ → F):=Eligible σ (times 1 a)
def Lead (σ:Speed) (a:ℕ → F) (M:Family F r) (h:ℝ):Prop:=
 ∀ᶠ n in σ.u.toFilter,(∃ k:ℕ,a n=2^k) ∧ ∀ v:NumberField.InfinitePlace F,
  1≤v (a n)∧v (a n)≤radial n h ∧ ∀ i j,v (M n i j)≤v (a n)
def Deep (σ:Speed) (a:ℕ → F) (v:FPlace F) (h:ℝ):Prop:=
 ∀ᶠ n in σ.u.toFilter, ‖algebraMap F v.Completion (a n)‖ ≤ radial n (-h)
@[simp] lemma radial_zero (n):radial n 0=1:=by simp [radial]
lemma radial_pos (n) (h):0<radial n h:=Real.exp_pos _
lemma radial_mono (n):Monotone (radial n):=by
 intro a b ha
 unfold radial
 gcongr
lemma radial_add (n) (a b):radial n (a+b)=radial n a*radial n b:=by
 simp [radial,mul_add,Real.exp_add]
variable {σ:Speed} {M N:Family F r}
lemma Eligible.zero:Eligible σ (0:Family F r):=
 ⟨0,Eventually.of_forall (by simp [isIntegral_zero])⟩
lemma Eligible.one:Eligible σ (1:Family F r):=by
 use 0
 filter_upwards with n i j
 by_cases h:i=j
 · subst j; simp [isIntegral_one]
 · simp [Matrix.one_apply_ne h,isIntegral_zero]
lemma Eligible.congr (h:Eligible σ M) (k : ∀ᶠ n in σ.u.toFilter,M n=N n):
  Eligible σ N:=by
 obtain ⟨t,h⟩:=h
 use t
 filter_upwards [h,k] with n hn he
 rwa [← he]
lemma Eligible.neg (h:Eligible σ M):Eligible σ (-M):=by
 obtain ⟨t,h⟩:=h
 use t
 filter_upwards [h] with n hn i j
 refine ⟨(hn i j).1.neg,fun v => ?_⟩
 exact le_trans (v.val.map_neg _).le ((hn i j).2 v)
lemma Eligible.add (h:Eligible σ M) (k:Eligible σ N):
  Eligible σ (M+N):=by
 obtain ⟨s,h⟩:=h
 obtain ⟨t,k⟩:=k
 use 1+max s t
 filter_upwards [h,k] with n hn kn i j
 refine ⟨(hn i j).1.add (kn i j).1,fun v => ?_⟩
 calc
  _≤v (M n i j)+v (N n i j):=v.val.add_le ..
  _≤radial n (max s t)+radial n (max s t):=add_le_add
   (((hn i j).2 v).trans (radial_mono _ (le_max_left ..)))
   (((kn i j).2 v).trans (radial_mono _ (le_max_right ..)))
  _≤_:=by
   rw [← two_mul,radial_add]
   refine mul_le_mul_of_nonneg_right ?_ (radial_pos ..).le
   unfold radial
   push_cast
   rw [mul_one]
   linarith [Real.add_one_le_exp (↑n+1:ℝ),Nat.cast_nonneg (α:=ℝ) n]
lemma Rate.exists_radial (r:Rate) : ∃ t, ∀ n,r.dim n≤radial n t:=by
 obtain ⟨C,k,h⟩:=r.poly
 refine ⟨C+k,fun n => (Nat.cast_le (α:=ℝ) |>.mpr (h n)).trans ?_⟩
 rw [Nat.cast_mul,Nat.cast_pow,radial_add]
 unfold radial
 rw [mul_comm _ (k:ℝ),Real.exp_nat_mul _ k]
 gcongr
 · push_cast
   refine le_trans ?_ (Real.add_one_le_exp _)
   nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) C]
 · exact le_trans (by linarith) (Real.add_one_le_exp _)
lemma Eligible.mul (h:Eligible σ M) (k:Eligible σ N):
  Eligible σ (M*N):=by
 obtain ⟨s,h⟩:=h
 obtain ⟨t,k⟩:=k
 obtain ⟨C,hC⟩:=r.exists_radial
 use C+(s+t)
 filter_upwards [h,k] with n hn kn i j
 rw [Pi.mul_apply,Matrix.mul_apply]
 refine ⟨IsIntegral.sum _ (fun l _ => (hn i l).1.mul (kn l j).1),fun v => ?_⟩
 calc
  _ ≤ ∑ l,v (M n i l*N n l j):=by
   simp_rw [← v.norm_embedding_eq]
   rw [map_sum]
   exact norm_sum_le ..
  _ ≤ ∑ _:Fin (r.dim n),radial n (s+t):=by
   refine Finset.sum_le_sum fun l _ => ?_
   rw [map_mul,radial_add]
   exact mul_le_mul ((hn i l).2 v) ((kn l j).2 v) (v.val.nonneg _) (radial_pos ..).le
  _≤_:=by
   rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,radial_add n C]
   exact mul_le_mul_of_nonneg_right (hC n) (radial_pos ..).le
lemma Eligible.tr (h:Eligible σ M):Eligible σ (tr M):=by
 obtain ⟨t,h⟩:=h
 use t
 filter_upwards [h] with n hn i j using hn j i
@[simp] lemma times_apply (a:ℕ → F) (n i j):
  times r a n i j=if i=j then a n else 0:=by
 change Matrix.scalar _ (a n) i j=_
 rw [Matrix.scalar_apply,Matrix.diagonal_apply]
lemma times_label_iff (a:ℕ → F):Eligible σ (times r a) ↔
  ∃ h:ℝ, ∀ᶠ n in σ.u.toFilter,IsIntegral ℤ (a n) ∧
   ∀ v:NumberField.InfinitePlace F,v (a n)≤radial n h:=by
 refine exists_congr fun h => eventually_congr <| Eventually.of_forall fun n => ?_
 simp only [times_apply]
 constructor
 · intro H
   simpa using H ⟨0,r.pos n⟩ ⟨0,r.pos n⟩
 · intro H i j
   split
   · exact H
   · simp [isIntegral_zero,(radial_pos _ _).le]
variable {a:ℕ → F}
lemma Tag.times (h:Tag σ a) (r:Rate):Eligible σ (times r a):=
 (times_label_iff _).mpr ((times_label_iff _).mp h)
lemma Eligible.exists_lead (h:Eligible σ M):
  ∃ a t,Tag σ a∧0<t∧Lead σ a M t:=by
 obtain ⟨t,h⟩:=h
 let g:=max t 0
 have lower (n):1≤radial n g:=by
  simpa using radial_mono n (show 0≤g from le_max_right ..)
 choose k k₁ k₂ using fun n => exists_nat_pow_near (lower n) (show (1:ℝ)<2 by norm_num)
 let a (n:ℕ):F:=2^(k n+1)
 have ha (n:ℕ) (v:NumberField.InfinitePlace F):
   radial n g≤v (a n)∧v (a n)≤radial n (1+g):=by
  rw [← v.norm_embedding_eq]
  simp only [a,map_pow,map_ofNat,norm_pow,Complex.norm_ofNat]
  constructor
  · exact (k₂ n).le
  · rw [radial_add,pow_succ',mul_comm 2]
    have b:2≤radial n 1:=by
     unfold radial
     push_cast
     rw [mul_one]
     linarith [Real.add_one_le_exp (↑n+1:ℝ),Nat.cast_nonneg (α:=ℝ) n]
    nlinarith [k₁ n,lower n]
 refine ⟨a,1+g,(times_label_iff _).mpr ⟨1+g,Eventually.of_forall fun n =>
  ⟨(show IsIntegral ℤ (2:F) by rw [show (2:F)=1+1 by norm_num]; exact isIntegral_one.add isIntegral_one).pow _,fun v => (ha n v).2⟩⟩,by unfold g; positivity,?_⟩
 filter_upwards [h] with n hn
 refine ⟨⟨_,rfl⟩,fun v => ?_⟩
 refine ⟨?_,(ha n v).2,fun i j => (((hn i j).2 v).trans (radial_mono _ (le_max_left ..))).trans (ha n v).1⟩
 rw [← radial_zero n]
 exact (radial_mono _ (le_max_right ..)).trans (ha n v).1
lemma Lead.tr {h} (k:Lead σ a M h):Lead σ a (tr M) h:=by
 filter_upwards [k] with n hn using ⟨hn.1,fun v => ⟨(hn.2 v).1,(hn.2 v).2.1,fun i j => (hn.2 v).2.2 j i⟩⟩
variable {ι:Type*} {u:Ultrafilter ι} {s:ι → Speed}
def Speed.limit (u:Ultrafilter ι) (s:ι → Speed):Speed where
 u:=u.bind fun i => (s i).u
 cofinal:=by
  intro t h
  change ∀ᶠ i in u.toFilter,t∈(s i).u.toFilter
  exact Eventually.of_forall fun i => (s i).cofinal h
lemma Eligible.eventually_of_limit (h:Eligible (Speed.limit u s) M):
  ∀ᶠ i in u.toFilter,Eligible (s i) M:=by
 obtain ⟨t,h⟩:=h
 exact mem_of_superset (f:=u.toFilter) h (fun i hi => ⟨t,hi⟩)
lemma Lead.limit_iff {h}:
  Lead (Speed.limit u s) a M h ↔ ∀ᶠ i in u.toFilter,Lead (s i) a M h := .rfl
lemma Deep.limit_iff {h v}:
  Deep (Speed.limit u s) a v h ↔ ∀ᶠ i in u.toFilter,Deep (s i) a v h := .rfl
end BSD.H.Mat
end CurveBSD
end
end
section
open Filter
namespace CurveBSD
open Set Filter Topology
section Countable
variable {X:Type*} [CompleteLattice X] {ι:Type*} {score:X → ℝ}
end Countable
namespace BSD.SharedCat.LengthLattice
variable {X ι:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable [CompleteSpace X]
lemma dist_iSup_le (f g:ι → X) (h:Summable fun i ↦ dist (f i) (g i)):
  dist (⨆ i,f i) (⨆ i,g i) ≤ ∑' i,dist (f i) (g i):=
 le_of_tendsto_of_tendsto' ((tendsto_finset_sup f).dist (tendsto_finset_sup g))
  h.hasSum (fun t ↦ dist_finset_sup_le t f g)
lemma iInf_iSup_eq (f:ℕ → X) (x:X) (h:Summable fun i ↦ dist x (f i)):
  (⨅ n, ⨆ k,f (k+n))=x:=by
 have ha:Antitone (fun n ↦ ⨆ k,f (k+n)):=by
  intro a b hab
  apply iSup_le
  intro k
  rw [show k+b=k+(b-a)+a by omega]
  exact le_iSup (fun k ↦ f (k+a)) _
 apply Eq.symm
 apply dist_le_zero.mp
 apply le_of_tendsto_of_tendsto'
  (tendsto_const_nhds.dist (tendsto_atTop_iInf ha))
  (tendsto_sum_nat_add (fun i ↦ dist x (f i)))
 intro n
 simpa using dist_iSup_le (fun _ ↦ x) (fun i ↦ f (i+n)) ((summable_nat_add_iff n).mpr h)
lemma isClosed (s:Set X)
  (hs : ∀ f:ℕ → X,(∀ n,f n∈s) → (⨆ n,f n)∈s)
  (hi : ∀ f:ℕ → X,(∀ n,f n∈s) → (⨅ n,f n)∈s):IsClosed s:=by
 rw [← closure_subset_iff_isClosed]
 intro x hx
 choose f hf hd using fun n:ℕ ↦ Metric.mem_closure_iff.mp hx ((1/2)^n) (by positivity)
 rw [← iInf_iSup_eq f x (summable_geometric_two.of_nonneg_of_le
  (fun _ ↦ dist_nonneg) fun n ↦ (hd n).le)]
 exact hi _ fun n ↦ hs _ fun k ↦ hf _
end BSD.SharedCat.LengthLattice
end CurveBSD
end
noncomputable section
namespace CurveBSD
namespace BSD.H.Restrict
open H2 CAT SharedCat
structure Body (X:Type) [CompleteLattice X] [MetricSpace X]
  [LengthLattice X] {V:Type} (wt:V → ℝ) where
 C:Type
 [lat:Lattice C]
 [sh:Shifted C]
 [met:MetricSpace C]
 [loose:Loose C]
 [zero:Zero C]
 [based:Based C]
 [cat0:CAT0 C]
 [complete:CompleteSpace C]
 [cone:IsCone C]
 [tight:Tight C]
 L:V → Type
 [latL : ∀ v,Lattice (L v)]
 [shL : ∀ v,Shifted (L v)]
 [metL : ∀ v,MetricSpace (L v)]
 [looseL : ∀ v,Loose (L v)]
 [zeroL : ∀ v,Zero (L v)]
 [basedL : ∀ v,Based (L v)]
 [cat0L : ∀ v,CAT0 (L v)]
 [completeL : ∀ v,CompleteSpace (L v)]
 R : ∀ v,Solar C (L v)
 h:C → WithTop ℝ
 ar:IsAR wt R h
 χ:X → C
 χ_ind (x):IsInd (χ x)
 χ_le {x y}:χ x≤χ y ↔ x≤y
 χ_onto {c}:IsInd c → ∃ x,χ x=c
 χ_vol (x):vol (χ x)=size x
namespace Body
noncomputable instance projection2136L61p1:BsdAux.TypeOf (@lat) := @lat
noncomputable instance projection2136L61p2:BsdAux.TypeOf (@sh) := @sh
noncomputable instance projection2136L61p3:BsdAux.TypeOf (@met) := @met
noncomputable instance projection2136L61p4:BsdAux.TypeOf (@loose) := @loose
noncomputable instance projection2136L61p5:BsdAux.TypeOf (@zero) := @zero
noncomputable instance projection2136L61p6:BsdAux.TypeOf (@based) := @based
noncomputable instance projection2136L61p7:BsdAux.TypeOf (@cat0) := @cat0
noncomputable instance projection2136L61p8:BsdAux.TypeOf (@complete) := @complete
noncomputable instance projection2136L61p9:BsdAux.TypeOf (@cone) := @cone
noncomputable instance projection2136L61p10:BsdAux.TypeOf (@tight) := @tight
noncomputable instance projection2136L61p11:BsdAux.TypeOf (@latL) := @latL
noncomputable instance projection2136L61p12:BsdAux.TypeOf (@shL) := @shL
noncomputable instance projection2136L61p13:BsdAux.TypeOf (@metL) := @metL
noncomputable instance projection2136L61p14:BsdAux.TypeOf (@looseL) := @looseL
noncomputable instance projection2136L61p15:BsdAux.TypeOf (@zeroL) := @zeroL
noncomputable instance projection2136L61p16:BsdAux.TypeOf (@basedL) := @basedL
noncomputable instance projection2136L61p17:BsdAux.TypeOf (@cat0L) := @cat0L
noncomputable instance projection2136L61p18:BsdAux.TypeOf (@completeL) := @completeL
@[simp] theorem rewrite2136L63p1:BsdAux.TypeOf (@χ_le) := @χ_le
@[simp] theorem rewrite2136L63p2:BsdAux.TypeOf (@χ_vol) := @χ_vol
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
def cost (x:X):WithTop ℝ:=A.h (A.χ x)
def red (v:V) (d:ℝ) (x:X):A.L v:=
 A.R v (scale d (A.χ x))
def mini (s:Finset V) (c z:A.C):A.C:=
 prox (expense wt A.R A.h s (fun v => A.R v z) c)
end Body
end BSD.H.Restrict
namespace BSD.H2
open CAT
variable {C:Type*} [Lattice C] [Shifted C] [MetricSpace C] [Zero C]
  [CAT0 C] [IsCone C]
variable {V V':Type*} {Y:V → Type*}
  [∀ v,Lattice (Y v)] [∀ v,Shifted (Y v)] [∀ v,MetricSpace (Y v)]
  [∀ v,Zero (Y v)] [∀ v,CAT0 (Y v)] [∀ v,CompleteSpace (Y v)]
variable {wt:V → ℝ} {wt':V' → ℝ}
 {R : ∀ v,Solar C (Y v)} {h:C → WithTop ℝ}
variable (e:V' ↪ V) (we : ∀ v,wt' v=wt (e v))
include we
end BSD.H2
namespace BSD.H.Restrict.Body
open H2 SharedCat
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
variable {V':Type} {wt':V' → ℝ} (e:V' ↪ V) (we : ∀ v,wt' v=wt (e v))
end BSD.H.Restrict.Body
end CurveBSD
end
