import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P060
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P064
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P066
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
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally
open scoped Topology
def train (m:ℕ) (s:Stroke) (p:ℝ→ℝ) (i:ℝ) :=
  if i=0 then (m:ℝ) else p i*s.wt i
def strike (s:Stroke) (p:ℝ→ℝ) (u:ℝ):ℂ :=
  ∑ i∈s.times,p i*s.wt i*tone (-u) i
lemma strike_offset (s:Stroke) (p:ℝ→ℝ) (b u:ℝ) :
    strike s (fun i=>p i+b) u=strike s p u+b*s.probe (-u):=by
  unfold strike Stroke.probe
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_add,add_mul,add_mul,mul_assoc (b:ℂ)]
lemma strike_bound (s:Stroke) {p:ℝ→ℝ} {B:ℝ} (bound:∀ i, |p i| ≤ B) (u) :
    ‖strike s p u‖ ≤ B:=by
  apply (norm_sum_le ..).trans
  nth_rw 1 [← mul_one B, ← s.total]
  refine Sums.along _ _ false (Sums.self _ _ True.intro) (Sums.mul_left _ _ (Sums.self _ _ True.intro)) True.intro ?_
  intro i hi
  rw [norm_mul,norm_mul,norm_tone,mul_one,Complex.norm_real,Complex.norm_real]
  (rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (s.nn i hi)];exact mul_le_mul_of_nonneg_right (bound i) (s.nn i hi))
def residual (A:Band) (m:ℕ) (z:ℝ→ℂ) (u:ℝ) :=
  m*flash A (center u)+z u*flash refBand (center u)
variable {A:Band} {m:ℕ} {p:ℝ→ℝ} {s:Stroke} {D L B:ℝ}
lemma shelf_center (sh:Shelf D A) (u:ℝ) : ‖flash A (center u)‖ ≤ 2*D :=
  sh.norm_flash (by change (0:ℝ)<1/2;positivity) (by change (1:ℝ)/2<1;norm_num)
lemma residual_bound (sh:Shelf D A) {z:ℝ→ℂ} {u:ℝ} (hz : ‖z u‖ ≤ B) (m:ℕ) :
    ‖residual A m z u‖ ≤ m*(2*D)+B*(2*D):=by
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  have:=(norm_nonneg _).trans hz
  gcongr
  · exact shelf_center sh u
  · exact shelf_center (shelf_ref sh.large) u
lemma train_chord (A:Band) (m:ℕ) (p:ℝ→ℝ) (g:Gaps L s.times) (u:ℝ) :
    chord A s.times (train m s p) u=residual A m (strike s p) u:=by
  rw [chord,Finset.sum_insert g.no,train,ite_eq_left rfl,sound_zero,residual,
    Complex.ofReal_natCast,strike,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have ne:=(g.pos i hi).ne'
  rw [train,ite_eq_right ne,Complex.ofReal_mul,sound,exactBand,ite_eq_right ne]
  ac_rfl
lemma train_amount (ready:s.Ready L B) (hp:∀ i,p i∈Set.Icc 1 B) (low:0 < m) :
    Amount (m+B) s.times m (train m s p):=by
  have hi (i) (h:i∈s.times) :
      s.wt i≤train m s p i∧train m s p i≤B*s.wt i:=by
    rw [train,ite_eq_right (ready.1.pos i h).ne']
    constructor <;> (first | (nlinarith [s.nn i h,(hp i).1,(hp i).2];done) | ((gcongr <;> linarith [s.nn i h,(hp i).1,(hp i).2]);done))
  refine ⟨low,ite_eq_left rfl,fun i h =>
    ⟨(ready.2 i h).1.trans (hi i h).1,(hi i h).2.trans (ready.2 i h).2⟩, ?_⟩
  rw [Finset.sum_insert ready.1.no,train,ite_eq_left rfl]
  apply add_le_add le_rfl
  nth_rw 1 [← mul_one B,← s.total]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i h=>(hi i h).2
lemma train_fee (m:ℕ) (g:Gaps L s.times) (bound:∀ i, |p i| ≤ B) :
    energyFee s.times (train m s p)≤B^2*energyFee s.times s.wt:=by
  unfold energyFee
  refine Sums.along _ _ false (Sums.self _ _ True.intro) (Sums.mul_left _ _ (Sums.self _ _ True.intro)) True.intro ?_
  intro i hi
  rw [train,ite_eq_right (g.pos i hi).ne',mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by (simp only [abs_le,abs_lt] at *; nlinarith [bound i])) (by nlinarith [g.pos i hi])
variable {K:Type} [Field K] [NumberField K] {z:ℝ→ℂ}
lemma Wash.power_limit [IsGalois ℚ K] (w:Wash L B) (rh:RH K)
    (sh:Shelf D A) (m:ℕ) {R:ℝ} (bound:∀ i, |p i| ≤ R)
    (lim:∀ v:Spectrum K,
      Tendsto (fun n=>strike (w.stroke n) p v.z.im) atTop (𝓝 (z v.z.im))) :
    Tendsto (fun n=>power K A (w.stroke n).times (train m (w.stroke n) p)) atTop
      (𝓝 (energy K (residual A m z))):=by
  have t:Tendsto (fun n=>energy K (residual A m (strike (w.stroke n) p))) atTop
      (𝓝 (energy K (residual A m z))) :=
    energy_limit K (Eventually.of_forall fun n u =>
      residual_bound sh (strike_bound _ bound u) m)
      (fun v=>((lim v).mul_const _).const_add _)
  apply t.congr'
  filter_upwards [w.ready] with n h
  rw [power_eq rh,funext (train_chord A m p h.1)]
def tint (p q:ℝ→ℝ) (i:ℝ):=if i=0 then 1 else p i/q i
lemma tint_train (s:Stroke) (m:ℕ) (p:ℝ→ℝ) {q} (hq:∀ i,0<q i) :
    tint p q*train m s q=train m s p:=by
  funext i
  rw [Pi.mul_apply,tint,train,train]
  split
  · rw [one_mul]
  · rw [← mul_assoc,div_mul_cancel₀ _ (hq i).ne']
lemma background (K:Type) [Field K] [NumberField K] {R:ℝ}
    (bound:∀ i, |p i| ≤ R) :
    ∃ B b:ℝ,0<B∧(∀ i,p i+b∈Set.Icc 1 B) ∧
      ∀ i,Hue K (tint p (fun j=>p j+b) i):=by
  have r:0≤R:=by (simp only [abs_le,abs_lt] at *; nlinarith [bound 0])
  have d1:=one_d K
  let b:=1+(d K+1)*R
  have amp (i):p i+b∈Set.Icc 1 (b+R) :=
    ⟨by (simp only [abs_le,abs_lt] at *; nlinarith [bound i]),by grind⟩
  refine ⟨_,b,?_,amp,?_⟩
  · positivity
  intro i
  unfold tint
  split
  · exact hue_one K
  have pos:0<p i+b:=by linarith [(amp i).1]
  constructor
  · rw [le_div_iff₀ pos,neg_mul,neg_le,le_inv_mul_iff₀ (by positivity)]
    (simp only [abs_le,abs_lt] at *; nlinarith [bound i])
  · rw [div_le_one pos]
    nlinarith
local instance rinst697b2d46:rankInstanceType (@ratGal) := @ratGal
lemma Shadow.response [IsGalois ℚ K] {H R:ℝ} (shadow:Shadow K D A m H)
    (bound:∀ i, |p i| ≤ R)
    (lim:∀ {L B} (w:Wash L B) u,Tendsto (fun n=>strike (w.stroke n) p u) atTop (𝓝 (z u))) :
    0≤2*H+energy K (residual A m z):=by
  obtain ⟨B,b,hB,amp,hue⟩:=background K bound
  let q (i):=p i+b
  have pos (i):0<q i:=zero_lt_one.trans_le (amp i).1
  have qb (i) : |q i| ≤ B:=(abs_of_pos (pos i)).trans_le (amp i).2
  obtain ⟨rat,rh⟩:=shadow.line
  apply le_of_forall_pos_le_add
  intro η he
  obtain ⟨C,L,hc,hl,test⟩:=shadow.law (m+B) (η/2) (by positivity) (by positivity)
  obtain ⟨w⟩:=wash hl B
  have qlim (v:Spectrum ℚ) :
      Tendsto (fun n=>strike (w.stroke n) q v.z.im) atTop (𝓝 (z v.z.im)):=by
    unfold q
    simp_rw [strike_offset]
    have pr:=w.probe (-v.z.im)
    rw [ite_eq_right (neg_ne_zero.mpr (rat_frequency_ne v))] at pr
    simpa only [mul_zero,add_zero] using (lim w _).add (pr.const_mul (b:ℂ))
  have diff:=(w.power_limit (z:=z) rat shadow.shelf m qb qlim).sub
    (w.power_limit (z:=z) rat shadow.shelf m bound (fun _=>lim w _))
  have total:=(w.power_limit (z:=z) rh shadow.shelf m bound (fun _=>lim w _)).add
    (diff.add (w.fee.const_mul (2*C*B^2)))
  rw [sub_self,mul_zero,add_zero,add_zero] at total
  apply ge_of_tendsto ((total.const_add (2*H)).add_const η)
  filter_upwards [w.ready] with n ready
  have amount:=train_amount (p:=q) ready amp shadow.low
  specialize test ready.1 (.inr ⟨rat,rh⟩) amount (tint p q) (fun i _=>hue i)
  have pw:=power_bound rat rh A (w.stroke n).times _ (tint p q)
    (fun i _=>hue i) (ite_eq_left rfl) amount.low
  rw [tint_train _ _ _ pos] at pw
  nlinarith [pw,test,hc,train_fee m ready.1 qb]
open scoped ComplexConjugate
lemma emitter (s:Finset ℝ) (symm:∀ u∈s, -u∈s)
    (c:ℝ→ℂ) (neg:∀ u,c (-u)=conj (c u)) :
    ∃ (R:ℝ) (p:ℝ→ℝ),(∀ i, |p i| ≤ R) ∧
      ∀ {L B} (w:Wash L B) u,Tendsto (fun n=>strike (w.stroke n) p u) atTop
        (𝓝 (if u∈s then c u else 0)):=by
  let f (i:ℝ) := ∑ u∈s,c u*tone u i
  let p (i:ℝ):=(f i).re
  have eq (i):(p i:ℂ)=f i:=by
    apply Complex.conj_eq_iff_re.mp
    unfold f
    rw [map_sum]
    exact Finset.sum_nbij' (fun u => -u) (fun u => -u) symm symm
      (fun _ _=>neg_neg _) (fun _ _=>neg_neg _) (fun u _=>by rw [map_mul,neg,tone_neg])
  refine ⟨∑ u∈s, ‖c u‖, p, ?_, ?_⟩
  · intro i
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_sum_le ..).trans
    simp [norm_tone]
  intro L B w u
  have dec (a:Stroke) :
      strike a p u = ∑ v∈s,c v*a.probe (v-u):=by
    simp_rw [strike,eq,f,Finset.sum_mul,Stroke.probe,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _=>Finset.sum_congr rfl (fun i _ => ?_))
    rw [sub_eq_add_neg,tone_add];ac_rfl
  simp_rw [dec]
  have t:=tendsto_finsetSum s (fun v _=>(w.probe (v-u)).const_mul (c v))
  simpa [sub_eq_zero,mul_ite] using t
lemma Shadow.resolve [IsGalois ℚ K] {H:ℝ} (shadow:Shadow K D A m H):0≤H:=by
  let c (u) := -(m*flash A (center u))/flash refBand (center u)
  have neg (u):c (-u)=conj (c u):=by
    simp [c,center_neg,flash_conj]
  let sweep (s:Finset ℝ):=s ∪ s.image (fun u => -u)
  have symm (s) (u) (h:u∈sweep s) : -u∈sweep s:=by
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp h with h|h
    · exact .inr (Finset.mem_image_of_mem _ h)
    · obtain ⟨v,vh,rfl⟩:=Finset.mem_image.mp h
      exact .inl (by rwa [neg_neg])
  let z (s:Finset ℝ) u:=if u∈sweep s then c u else 0
  have kill (s) (u) (h:u∈sweep s):residual A m (z s) u=0:=by
    simp only [residual,z,ite_eq_left h,c,div_mul_cancel₀ _ (flash_center_ne _ _),add_neg_cancel]
  have lim (w:Spectrum K) :
      Tendsto (fun s=>residual A m (z s) w.z.im) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_mem_atTop w.z.im] with s hs
    exact (kill s _ (Finset.mem_union_left _ hs)).symm
  have cost (s u) : ‖residual A m (z s) u‖ ≤ m*(2*D)+0*(2*D):=by
    by_cases h:u∈sweep s
    · rw [kill s u h,norm_zero]
      nlinarith [shadow.shelf.large]
    · exact residual_bound shadow.shelf (by simp [z,h]) m
  have e:=energy_limit K (Eventually.of_forall cost) (z:=fun _=>0) lim
  rw [energy_zero] at e
  have nn:0≤2*H+0:=by
    apply ge_of_tendsto' (e.const_add _)
    intro s
    obtain ⟨R,p,bound,emit⟩:=emitter (sweep s) (symm s) c neg
    exact shadow.response bound emit
  linarith
variable [Spectrum.WAPI]
    {F:Type} [Field F] [NumberField F] {S:Scene}
lemma destruction (P:Setup F S) [Laws P] [Harvest P] [Rebates P] :
    Destruction P where
  caps:=caps P
  eliminate ι coarse:=by
    have h:=fade coarse
    obtain ⟨_,_,_,_,shadow⟩:=h.shadow coarse
    exact ⟨h.close (fun _ _ _ _=>Shadow.resolve),effective shadow.line.1⟩
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
lemma Anchor.sound {W:WC wt} (R:W.Anchor) [R.Law]:W.Sound where
  rank_red:=R.rank_red
  red_top:=R.red_top
  red_bot:=R.red_bot
  deg_bot:=R.deg_bot
  good_top:=R.good_top
  deg_bdd:=R.deg_bdd
  usc:=R.usc
  deg_sub:=R.deg_sub
  deg_quot:=R.deg_quot
  deg_prod:=R.deg_prod
  red_prod:=R.red_prod
  rebate:=R.rebate
  specialize:=R.specialize
  carries:=R.carries
  compFee h k:=R.compFee h k
  addFee h k:=R.addFee h k
  negFee:=R.negFee
  compSync h k:=R.compSync h k
  addSync h k:=R.addSync h k
  negSync:=R.negSync
  integral_id A:=(R.id A).integral
  spec_id A:=(R.id A).spec
  integral_zero A B:=(R.zero A B).integral
  spec_zero A B:=(R.zero A B).spec
  integral_fst A B:=(R.fst A B).integral
  spec_fst A B:=(R.fst A B).spec
  integral_snd A B:=(R.snd A B).integral
  spec_snd A B:=(R.snd A B).spec
  integral_inl A B:=(R.inl A B).integral
  spec_inl A B:=(R.inl A B).spec
  integral_inr A B:=(R.inr A B).integral
  spec_inr A B:=(R.inr A B).spec
  integral_incl A X h:=(R.incl A X h).integral
  spec_incl A X h:=(R.incl A X h).spec
  integral_proj A X h:=(R.proj A X h).integral
  spec_proj A X h:=(R.proj A X h).spec
  integral_eval A i:=(R.eval A i).integral
  spec_eval A i:=(R.eval A i).spec
  integral_single A i:=(R.single A i).integral
  spec_single A i:=(R.single A i).spec
  transport_ex A _ e:=by
    obtain ⟨c,h,k⟩:=R.transport A e
    exact ⟨c,h.integral,k.integral,h.spec⟩
end WC
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS.Cross.Sweep
open Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage Stage.Obj Function
variable {V:Type} {wt:V→ℝ} {W:WC wt} {n:ℕ}
    {S:W.Face} {D:W.Bundle} {B:Fin (n+1)→W.Bundle}
    (A:Sweep S D B)
variable [W.Sound]
private lemma price_insert (i:Fin n) (X) :
    (B i.castSucc).price ((A.insert i).map X)=(B i.succ).price X:=by
  have h:=(A.integral_insert i).map_eq_of_mass (A.inj i)
    ((A.neutral i.castSucc).le _ |>.trans_eq (A.neutral i.succ).top.symm) X
  rw [Bundle.price,Bundle.price,h]
noncomputable section
variable (m:Fin (n+1)→S.obj.Cut)
private def shortfall (v:V) {d:ℝ} (hd:0≤d) (i:Fin n) :=
  gap (D.trace v d (A.output m i)) ((A.bar v hd).output (S.trace v d ∘ m) i)
private def miss (v:V) {d:ℝ} (hd:0≤d) :=
  (A.bar v hd).defect (S.trace v d ∘ m)
private def costPre (j k:Fin (n+1)) :=
  (B j).price ((A.ev j).comap (m k))
namespace Schedule
variable {A m} {M} (h:A.Schedule M m)
include h
variable (s:Finset V) {d:ℝ} (hd:0≤d)
private lemma shortfall_step (i:Fin n) :
    A.costPre m i.castSucc i.succ + ∑ v∈s,wt v*A.shortfall m v hd i ≤
      A.costPre m i.succ i.succ+D.price (A.output m i):=by
  have p:=(A.integral_digit i).rebate_shortfall
    (h.good_pre i.castSucc i.succ) D.good_bot s d
    (P:=fun v=>(A.bar v hd).output (S.trace v d ∘ m) i)
    (fun v=>by
      rw [D.trace_bot,sup_bot_eq]
      exact ((A.bar v hd).digit i).map_mono ((A.integral_ev _).trace_pre_le ..))
  rw [D.price_bot,add_zero,sup_bot_eq,Hom.comap_bot,A.ker_inf,
    h.stable _ i,A.price_insert] at p
  exact p
private lemma miss_step (i:Fin n) :
    A.costPre m i.castSucc i.castSucc+(A.slot i.castSucc).price (m i.succ) +
        ∑ v∈s,wt v*A.miss m v hd i ≤
      A.costPre m i.castSucc i.succ+(A.slot i.castSucc).price (m i.castSucc):=by
  let P (v) :=
    let e:=(A.bar v hd).ev i.castSucc
    e.map (e.comap (S.trace v d (m i.castSucc)))⊔S.trace v d (m i.succ)
  have p:=(A.integral_ev i.castSucc).rebate_shortfall
    (h.good_pre i.castSucc i.castSucc) (h.good i.castSucc i.succ) s d
    (P:=P) (fun v=>sup_le_sup
      (((A.bar v hd).ev i.castSucc).map_mono ((A.integral_ev _).trace_pre_le ..)) le_rfl)
  have le:(A.ev i.castSucc).comap (m i.succ)≤(A.ev i.castSucc).comap (m i.castSucc) :=
    (A.ev i.castSucc).comap_mono (h.anti Fin.castSucc_lt_succ.le)
  rw [h.hit,inf_eq_right.mpr le] at p
  exact p
private lemma step (i:Fin n) :
    -D.price (A.output m i) + ∑ v∈s,wt v*(A.shortfall m v hd i+A.miss m v hd i) ≤
      ((A.slot i.castSucc).price (m i.castSucc) - (A.slot i.castSucc).price (m i.succ)) -
        (A.costPre m i.castSucc i.castSucc - A.costPre m i.succ i.succ):=by
  simp_rw [mul_add,Finset.sum_add_distrib]
  linarith only [h.shortfall_step s hd i,h.miss_step s hd i]
private lemma charge_half (v:V)
    (hs:∀ j,(A.bar v hd).Stable (S.trace v d (m j))) :
    A.charge M m v hd/2 ≤ ∑ i,(A.shortfall m v hd i+A.miss m v hd i):=by
  let z:=S.trace v d ∘ m
  have hanti:Antitone z:=((A.slot 0).trace_mono v d).comp_antitone h.anti
  have h0:z 0 = ⊤ := by unfold z;rw [comp_apply,h.zero];exact (A.slot 0).trace_top v d
  have hl:z (Fin.last _)=S.trace v d M:=by unfold z;rw [comp_apply,h.last]
  rw [charge, ← hl,Finset.sum_add_distrib]
  exact (A.bar v hd).penalty_le hanti hs h0 _ (by rw [hl];exact h.sum_len_trace v hd)
lemma budget (hs:∀ v∈s, ∀ j,(A.bar v hd).Stable (S.trace v d (m j))) :
    (∑ i, -D.price (A.output m i)) + ∑ v∈s,wt v*(A.charge M m v hd/2)≤A.balance m:=by
  have hz:A.costPre m 0 0=0:=by
    rw [costPre,h.zero,Hom.comap_top]
    exact (A.neutral 0).mass
  have hl:A.costPre m (.last _) (.last _)≤0:=by
    rw [costPre, ← WithBot.coe_le_coe,WithBot.coe_zero, ← (h.good_pre _ _).price]
    exact (A.neutral _).le _
  refine (add_le_add le_rfl (Finset.sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (h.charge_half hd v (hs v hv)) (W.pos v).le)).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i _=>h.step s hd i).trans ?_
  rw [Finset.sum_sub_distrib,sum_steps (fun j=>A.costPre m j j),hz]
  exact sub_le_self _ (sub_nonneg.mpr hl)
end Schedule
end
end OAI.NumberTheory.RFS.Cross.Sweep
end
end
end
section
section
section
namespace OAI.NumberTheory.RFS.Cross.Sweep
open Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage Stage.Obj Function
variable {V:Type} {wt:V→ℝ} {W:WC wt} {n:ℕ}
    {S:W.Face} {D:W.Bundle} {B:Fin (n+1)→W.Bundle}
    (A:Sweep S D B)
structure Symmetry (s:(OAI.NumberTheory.RFS.Stage.Obj.Hom S.obj S.obj)) (p:(OAI.NumberTheory.RFS.Stage.Obj.Hom D.obj D.obj))
    (b:∀ j,(OAI.NumberTheory.RFS.Stage.Obj.Hom ((B j).obj) ((B j).obj))):Prop where
  inj_s:Injective s
  inj_p:Injective p
  inj_b:∀ j,Injective (b j)
  slot (j):(A.slot j).Integral (A.slot j) s
  digit:D.Integral D p
  sections (j):(B j).Integral (B j) (b j)
  ev_comm (j):(A.ev j).comp (b j)=s.comp (A.ev j)
  digit_comm (i:Fin n):(A.digit i).comp (b i.castSucc)=p.comp (A.digit i)
namespace Symmetry
variable {A} [W.Sound] {s p b} (h:A.Symmetry s p b)
    (v:V) {d:ℝ} (hd:0≤d)
include h hd
lemma out (M) (i:Fin n) :
    (A.bar v hd).out i (S.trace v d (s.map M)) =
    (h.digit.barArrow v d).map ((A.bar v hd).out i (S.trace v d M)):=by
  let j:=i.castSucc
  let σ:(OAI.NumberTheory.RFS.Stage.Obj.Hom (S.bar v d) (S.bar v d)):=(h.slot j).barArrow v d
  let β:=(h.sections j).barArrow v d
  have e:σ.map (S.trace v d M)=S.trace v d (s.map M) :=
    ((h.slot j).barArrow_endo h.inj_s v hd).2 M
  have is:Injective σ:=((h.slot j).barArrow_endo h.inj_s v hd).1.1
  have sb:Surjective β:=((h.sections j).barArrow_endo (h.inj_b j) v hd).1.2
  have ev:((A.bar v hd).ev i.castSucc).comp β=σ.comp ((A.bar v hd).ev i.castSucc) :=
    (h.sections j).barArrow_square (A.integral_ev j) (A.integral_ev j) (h.slot j)
      (h.ev_comm j) v d
  have ep:((A.bar v hd).digit i).comp β =
      (h.digit.barArrow v d).comp ((A.bar v hd).digit i) :=
    (h.sections j).barArrow_square (A.integral_digit i) (A.integral_digit i) h.digit
      (h.digit_comm i) v d
  rw [← e,Scan.out, ← Hom.map_comap_eq sb is ev, ← Hom.comp_map,ep,Hom.comp_map]
  rfl
lemma comparison {M N m k}
    (hm:A.Schedule M m) (hk:A.Schedule N k)
    (hM:(A.bar v hd).Stable (S.trace v d (s.map M)))
    (hN:(A.bar v hd).Stable (S.trace v d N)) :
    ∑ i,dist (D.trace v d (p.map (A.output m i))) (D.trace v d (A.output k i)) ≤
      dist (S.trace v d (s.map M)) (S.trace v d N) +
        A.charge M m v hd+A.charge N k v hd:=by
  have hs:len (S.trace v d (s.map M))=len (S.trace v d M):=by
    have el X:len (S.trace v d X)=len X*d:=(A.slot 0).len_trace v hd X
    rw [el,el,Hom.len_map_of_injective h.inj_s]
  obtain ⟨⟨hi,_⟩,ep⟩:=h.digit.barArrow_endo h.inj_p v hd
  let f i:=D.trace v d (p.map (A.output m i))
  have hf:(∑ i,len (f i))=(A.bar v hd).ideal (S.trace v d (s.map M)):=by
    simp only [f, ← ep,Hom.len_map_of_injective hi,hm.sum_len_trace v hd]
    rw [Scan.ideal,Scan.ideal,hs]
  have pen:(A.bar v hd).penalty (S.trace v d (s.map M)) f=A.charge M m v hd:=by
    simp only [Scan.penalty,f,charge, ← ep,h.out v hd M,Hom.gap_map_eq hi]
  rw [← pen]
  exact (A.bar v hd).compare hM hN hf (hk.sum_len_trace v hd)
end Symmetry
end OAI.NumberTheory.RFS.Cross.Sweep
end
end
end
section
section
section
namespace OAI.NumberTheory.RFS.Cross.Sweep
open Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage Stage.Obj Function
variable {V:Type} {wt:V→ℝ} {W:WC wt} {n:ℕ}
    {S:W.Face} {D:W.Bundle} {B:Fin (n+1)→W.Bundle}
    (A:Sweep S D B)
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom S.obj S.obj)}
    (he:∀ i:Fin n,(A.ev i.castSucc).comp (A.insert i)=f.comp (A.ev i.succ))
include he
lemma stable_of {M} (h:f.Stable M) (hi:Injective f):A.Stable M:=by
  intro i
  rw [← Hom.comp_comap,he,Hom.comp_comap,h.comap_eq hi]
lemma stable_trace [W.Sound] {M} (h:f.Stable M) (v)
    (hs:∀ i:Fin n, ∃ k t u,(A.slot i.succ).Spec (A.slot i.castSucc) f v t ∧
      (A.slot i.castSucc).Spec (A.slot i.succ) k v u∧LeftInverse k f)
    {d} (hd:0≤d) :
    (A.bar v hd).Stable (S.trace v d M):=by
  intro i
  obtain ⟨k,t,u,hf,hk,hl⟩:=hs i
  let g:(OAI.NumberTheory.RFS.Stage.Obj.Hom (S.bar v d) (S.bar v d)):=hf.bar d
  have hs:g.Stable (S.trace v d M):=hf.bar_map_le d h
  have hi:Injective g:=(hf.bar_leftInverse hk hl d).injective
  have he':((A.bar v hd).ev i.castSucc).comp ((A.bar v hd).insert i) =
      g.comp ((A.bar v hd).ev i.succ) :=
    ((A.integral_insert i).specialize v).bar_square
      ((A.integral_ev i.castSucc).specialize v) ((A.integral_ev i.succ).specialize v)
      hf (he i) d
  rw [← Hom.comp_comap,he',Hom.comp_comap,hs.comap_eq hi]
end OAI.NumberTheory.RFS.Cross.Sweep
end
end
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
variable {V I:Type} {wt:V→ℝ} {s:ScoreScale I} {W:I→WC wt}
namespace PortalFrame.Pass
variable {R:WC wt} {P:PortalFrame s W R.C R.motion}
variable {A B:BundleFam W} {a b:R.Bundle}
variable {c:P.cold.Link A.obj a.obj} {h:∀ v,(P.swing v).TLink (A.loc v) (a.loc v)}
variable {d:P.cold.Link B.obj b.obj} {k:∀ v,(P.swing v).TLink (B.loc v) (b.loc v)}
variable (p:P.Pass A a c h)
variable [R.Sound] [∀ i,(W i).Sound]
lemma bias_nonneg:0≤p.bias:=by
  have e:=p.relax.lower (BundleFam.cap_bot c)
  rw [a.deg_bot, ← WithBot.coe_zero,WithBot.coe_le_coe] at e
  linarith
omit [R.Sound] [∀ i,(W i).Sound] in
lemma bound {g:I→ℝ} {v:ℝ} (hg:s.Reads g v)
    (h:∀ᶠ i in s.filter, ∀ X,(A i).deg X ≤ ↑(g i)) (u) :
    a.deg u ≤ ↑(v - p.bias):=by
  apply p.relax.bound
  rintro _ ⟨X,rfl,hx⟩
  exact hx.le hg (h.mono fun _ hi=>hi _)
omit [∀ i,(W i).Sound] in
lemma mass_le {g:I→ℝ} {v:ℝ} (hg:s.Reads g v)
    (h:∀ᶠ i in s.filter, ∀ X,(A i).deg X ≤ ↑(g i)) :
    a.mass+p.bias≤v:=by
  rw [← le_sub_iff_add_le, ← WithBot.coe_le_coe, ← a.deg_top]
  exact p.bound hg h ⊤
section
variable (ha:∀ i,(A i).Semistable)
include ha
omit [R.Sound] [∀ i,(W i).Sound] in
private lemma uniform :
    ∀ u,a.deg u ≤ ↑(0 - p.bias) :=
  p.bound s.reads_zero (.of_forall fun i=>(ha i).le)
lemma bias_zero:p.bias=0:=by
  have e:=uniform p ha ⊥
  rw [a.deg_bot, ← WithBot.coe_zero,WithBot.coe_le_coe] at e
  linarith [p.bias_nonneg]
include p
lemma neutral {X} (hx:∀ᶠ i in s.filter,(A i).Neutral (X i)) :
    a.Neutral (c.cut X) :=
  uniform p ha _ |>.trans_eq (by rw [p.bias_zero ha];simp) |>.antisymm (by
    have e:=p.relax.lower ⟨X,rfl,BundleFam.scores_of_deg s.reads_zero hx⟩
    simpa [p.bias_zero ha] using e)
lemma semistable:a.Semistable where
  top:=by
    rw [← c.cut_top]
    exact p.neutral ha (.of_forall fun i=>(ha i).top)
  le u:=by simpa [p.bias_zero ha] using uniform p ha u
end
end PortalFrame.Pass
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
open StagePortal Tower
variable {V I:Type} {wt:V→ℝ} {s:ScoreScale I} {W:I→WC wt}
variable {C:Stage} {H:V→Stage} {M:∀ v,(H v).Motion}
namespace PortalFrame
variable {P:PortalFrame s W C M}
structure Ticket (P:PortalFrame s W C M) (F:Contour C M) where
  A:BundleFam W
  c:P.cold.Link A.obj F.obj
  h:∀ v,(P.swing v).TLink (A.loc v) (F.loc v)
  ready:P.Ready A F c h
namespace Ticket
variable {F G:Contour C M} (l:P.Ticket F) (m:P.Ticket G)
def Arrow (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)) (g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))):Prop :=
  ∃ a:l.A.obj.Arrow m.A.obj, ∃ b:∀ v,(l.A.loc v).Arrow (m.A.loc v),
    l.c.map m.c a=f ∧
    (∀ v,(l.h v).Maps (m.h v) (b v) (g v)) ∧
    (∀ i,(l.A i).Integral (m.A i) (a i)) ∧
    (∀ i v,(l.A i).Spec (m.A i) (a i) v (b v i))
def d:=Relax.deg (l.A.Cap l.c)
section
variable [∀ i,(W i).Sound] [C.Full] [∀ v,(H v).Full]
abbrev prod:Ink P.Ticket ((OAI.NumberTheory.RFS.Stage.Obj.prod F.obj G.obj)) (fun v=>(OAI.NumberTheory.RFS.Tower.prod (F.loc v) (G.loc v)))
    (fun v=>(F.base v).prod (G.base v)) :=
  let e:=contour (l.ready.fits.prod m.ready.fits)
    (l.c.prod m.c) (fun v=>(l.h v).prod (m.h v))
    (fun v=>(l.ready.join v).prod (m.ready.join v))
  ⟨e.choose,e.choose_spec.choose,
    l.A.prod m.A,l.c.prod m.c,(fun v=>(l.h v).prod (m.h v)),
    e.choose_spec.choose_spec⟩
end
private def bar (v) (t):(P.hot v).Link (fun i=>(l.A i).bar v t) (F.bar v t) :=
  (l.h v).window (l.ready.join v) ((l.ready.join v).down t)
private lemma trace (v t X) :
    (l.bar v t).cut (fun i=>(l.A i).trace v t (X i))=F.trace v t (l.c.cut X):=by
  unfold Contour.trace
  rw [← l.ready.track]
  exact (l.h v).window_cut_sub ..
private lemma defect {v a b g}
    (maps:(l.h v).Maps (m.h v) b g) (hg:g.Sends (F.base v) (G.base v))
    (spec:∀ i,(l.A i).Spec (m.A i) (a i) v (b i)) (X Y t) :
    s.Reads (fun i=>(spec i).defect (X i) (Y i) t)
      (F.defect G (l.c.map m.c a) hg (l.c.cut X) (m.c.cut Y) t):=by
  have bar:(l.bar v t).map (m.bar v t) (fun i=>(spec i).bar t) =
      F.barMap G hg t :=
    maps.win (l.ready.join v) ((l.ready.join v).down t)
      (m.ready.join v) ((m.ready.join v).down t)
      (fun i=>(spec i).sends) (fun i=>(spec i).sends.down t)
  unfold Bundle.Spec.defect Contour.defect
  apply ScoreScale.Reads.sub
  · rw [← l.c.cut_map m.c, ← m.c.cut_sup, ← m.trace]
    exact (m.bar v t).reads_len _
  · rw [← bar, ← l.trace, ← m.trace, ← (l.bar v t).cut_map (m.bar v t),
      ← (m.bar v t).cut_sup]
    exact (m.bar v t).reads_len _
variable {l m} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)} {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))}
private lemma sends (h:l.Arrow m f g) (v):(g v).Sends (F.base v) (G.base v):=by
  obtain ⟨a,b,_,maps,_,spec⟩:=h
  exact (maps v).sends (l.ready.join v) (m.ready.join v)
    (.of_forall fun i=>(spec i v).sends)
variable [∀ i,(W i).Sound]
private lemma carries [∀ v,(H v).Full]
    (h:l.Arrow m f g) (v) {X Y} (hle:f.map X≤Y) :
    (g v).Carries (F.red v X) (G.red v Y):=by
  obtain ⟨a,b,rfl,maps,_,spec⟩:=h
  obtain ⟨X,rfl⟩:=l.c.cut_surj X
  have he:(g v).Carries (F.red v (l.c.cut X))
      (G.red v ((l.c.map m.c a).map (l.c.cut X))):=by
    rw [← l.c.cut_map m.c, ← l.ready.track, ← m.ready.track]
    exact (maps v).carries (.of_forall fun i=>(spec i v).sync.carries le_rfl)
  exact fun _ hx=>G.red_mono v hle (he hx)
variable [C.Full]
omit [∀ i,(W i).Sound] in
lemma relax (l:P.Ticket F) (hs:s.Free) :
    Relax (l.A.Cap l.c) l.d (Relax.bias (l.A.Cap l.c)) :=
  Relax.relax_deg (BundleFam.closed_cap l.c hs) (BundleFam.cap_bdd l.c l.ready.fits)
private lemma rebate (hs:s.Free)
    (h:l.Arrow m f g) (X Y) (t:Finset V) (w:V→ℝ) :
    l.d X+m.d Y + ↑(∑ v∈t,wt v*F.defect G f (sends h v) X Y (w v)) ≤
      l.d (X⊓f.comap Y)+m.d (f.map X⊔Y):=by
  obtain ⟨a,b,rfl,maps,int,spec⟩:=h
  refine le_trans (BundleFam.relax_grade l.c m.c l.ready.fits m.ready.fits
    (l.relax hs) (m.relax hs) a _ rfl (b:=0) X Y ?_) (by simp)
  rintro X Y rfl rfl
  refine ⟨fun i => ∑ v∈t,wt v*(spec i v).defect (X i) (Y i) (w v),_, ?_,s.reads_zero, ?_⟩
  · exact ScoreScale.Reads.sum fun v _ =>
      (defect l m (maps v) _ (fun i=>spec i v) X Y _).const_mul _
  · refine .of_forall fun i => ?_
    exact Bundle.Fee.rebate (int i) _ _ _ _ fun v _=>⟨_,_,spec i v,le_rfl⟩
end Ticket
variable [∀ i,(W i).Sound] [C.Full] [C.Bounded]
variable [∀ v,(H v).Full] [∀ v,(H v).Bounded]
variable (P)
abbrev kit (pos:∀ v,0<wt v):Kit wt where
  pos:=pos
  C:=C
  H:=H
  motion:=M
  unit:=P.unit
  cFull:=inferInstance
  cBounded:=inferInstance
  hFull:=inferInstance
  hBounded:=inferInstance
  Label:=P.Ticket
  d:=Ticket.d
  prod l m:=Ticket.prod l m
  Arrow:=Ticket.Arrow
lemma kit_law (pos) (hs:s.Free) (has:∃ A:BundleFam W,ScoreScale.FitsBundle s A) :
    (P.kit pos).Law where
  has :=
    let ⟨A,ha⟩:=has
    let ⟨_,_,_,e⟩:=P.has ha
    ⟨_,⟨Ticket.mk A _ _ e⟩⟩
  rank_red l:=l.ready.rank_red
  red_bot l:=l.ready.red_bot
  red_top l:=l.ready.red_top
  d_bot l:=Relax.deg_bot (BundleFam.cap_bot l.c)
  good_top l :=
    let ⟨_,h⟩:=BundleFam.cap_top l.c l.ready.fits
    ((WithBot.bot_lt_coe _).trans_le ((l.relax hs).lower h)).ne'
  bdd l :=
    let ⟨_,h⟩:=BundleFam.cap_bdd l.c l.ready.fits
    ⟨_,fun X=>(l.relax hs).bound (h X)⟩
  usc l:=(l.relax hs).usc (BundleFam.closed_cap l.c hs)
    (BundleFam.cap_bdd l.c l.ready.fits)
  sends:=Ticket.sends
  carries:=Ticket.carries
  rebate:=Ticket.rebate hs
  id l:=⟨_,_,l.c.map_id,fun v=>(l.h v).maps_id,
    fun _=>Bundle.integral_id _,fun _=>Bundle.spec_id _⟩
  zero l m:=⟨_,_,l.c.map_zero m.c,fun v=>(l.h v).maps_zero (m.h v),
    fun _=>Bundle.integral_zero .., fun _=>Bundle.spec_zero _ _⟩
  fst l m:=⟨_,_,l.c.map_fst m.c,fun v=>(l.h v).maps_fst (m.h v),
    fun _=>Bundle.integral_fst .., fun _=>Bundle.spec_fst _ _⟩
  snd l m:=⟨_,_,l.c.map_snd m.c,fun v=>(l.h v).maps_snd (m.h v),
    fun _=>Bundle.integral_snd .., fun _=>Bundle.spec_snd _ _⟩
  inl l m:=⟨_,_,l.c.map_inl m.c,fun v=>(l.h v).maps_inl (m.h v),
    fun _=>Bundle.integral_inl .., fun _=>Bundle.spec_inl _ _⟩
  inr l m:=⟨_,_,l.c.map_inr m.c,fun v=>(l.h v).maps_inr (m.h v),
    fun _=>Bundle.integral_inr .., fun _=>Bundle.spec_inr _ _⟩
  comp {F G H l m n _ _ _ _}:=by
    rintro ⟨_,_,rfl,maps,int,spec⟩ ⟨_,_,rfl,maps',int',spec'⟩
    exact ⟨_,_,l.c.map_comp m.c n.c _ _,fun v=>(maps v).comp (maps' v),
      fun i=>(int i).comp (int' i),fun i v=>(spec i v).comp (spec' i v)⟩
  add {F G l m _ _ _ _}:=by
    rintro ⟨_,_,rfl,maps,int,spec⟩ ⟨_,_,rfl,maps',int',spec'⟩
    exact ⟨_,_,l.c.map_add m.c _ _,fun v=>(maps v).add (maps' v),
      fun i=>(int i).add (int' i),fun i v=>(spec i v).add (spec' i v)⟩
  neg {F G l m _ _}:=by
    rintro ⟨_,_,rfl,maps,int,spec⟩
    exact ⟨_,_,l.c.map_neg m.c _,fun v=>(maps v).neg,
      fun i=>(int i).neg,fun i v=>(spec i v).neg⟩
end PortalFrame
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
variable {V I:Type} {wt:V→ℝ} {s:ScoreScale I} {W:I→WC wt}
namespace PortalFrame.Pass
variable {R:WC wt} {P:PortalFrame s W R.C R.motion}
variable {A B:BundleFam W} {a b:R.Bundle}
variable {c:P.cold.Link A.obj a.obj} {h:∀ v,(P.swing v).TLink (A.loc v) (a.loc v)}
variable {d:P.cold.Link B.obj b.obj} {k:∀ v,(P.swing v).TLink (B.loc v) (b.loc v)}
variable [R.Sound] [∀ i,(W i).Sound]
variable {p:P.Pass A a c h} {q:P.Pass B b d k}
variable {f:A.obj.Arrow B.obj}
omit [R.Sound] in
private lemma pass_grade (p:P.Pass A a c h) (q:P.Pass B b d k)
    {g:I→ℝ} {v:ℝ} (hg:s.Reads g v)
    (hf:∀ᶠ i in s.filter,(A i).Fee (B i) (f i) (g i)) (u w) :
    a.deg u+b.deg w ≤
      a.deg (u⊓(c.map d f).comap w)+b.deg ((c.map d f).map u⊔w) + ↑v:=by
  refine le_trans ?_ (BundleFam.relax_grade c d p.fits q.fits p.relax q.relax
    f _ rfl (a:=0) u w ?_)
  · simp
  · exact fun _ _ _ _=>⟨_,_,s.reads_zero,hg,hf.mono fun i hi=>by
      rw [WithBot.coe_zero,add_zero]
      exact hi.grade _ _⟩
lemma Pair.fee (r:p.Pair q)
    {g:I→ℝ} {v:ℝ} (hg:s.Reads g v)
    (hf:∀ᶠ i in s.filter,(A i).Fee (B i) (f i) (g i)) :
    a.Fee b (c.map d f) v:=by
  have e:=pass_grade p (show P.Pass (A.prod B) (a.prod b) _ _ from r)
    (f:=fun i=>(A i).obj.id.prod (f i)) hg (hf.mono fun i hi=>by
      have hh:=Bundle.Fee.prod ((A i).integral_id) hi
      rw [zero_add] at hh
      exact hh) ⊤ ⊥
  rw [c.map_prod,c.map_id] at e
  simp at e
  have inj:Function.Injective (a.obj.id.prod (c.map d f)) :=
    fun _ _ h=>congrArg Prod.fst h
  rw [Obj.Hom.ker_eq_bot.mpr inj] at e
  have eq:(a.obj.id.prod (c.map d f)).range=(c.map d f).graph:=by
    apply eq_of_len_eq
    · rintro _ hx
      obtain ⟨x,rfl⟩:=Obj.Hom.mem_range.mp hx;rfl
    · rw [← Obj.Hom.map_top,Obj.Hom.len_map_of_injective inj,Obj.Hom.len_graph]
      rfl
  rw [eq] at e
  simpa [Bundle.Fee,a.deg_bot,(a.prod b).deg_bot] using e
lemma Pair.integral (r:p.Pair q)
    (hf:∀ᶠ i in s.filter,(A i).Integral (B i) (f i)) :
    a.Integral b (c.map d f) :=
  r.fee s.reads_zero hf
omit [∀ i,(W i).Sound] in
lemma Pair.sync (r:p.Pair q) {v:V}
    {g:(A.loc v).Arrow (B.loc v)} {g'}
    (hg:(h v).Maps (k v) g g')
    (hf:∀ᶠ i in s.filter,(A i).Sync (B i) (f i) v (g i)) :
    a.Sync b (c.map d f) v g':=by
  apply Bundle.sync_of_ge
  rw [← c.cut_graph d, ← r.track]
  have he:=((h v).maps_id.prod hg).carries
    (U:=fun _=>⊤)
    (V:=fun i=>((A i).prod (B i)).red v (f i).graph)
    (hf.mono fun _ hi x _=>(hi x _).mpr rfl)
  rw [StagePortal.Swing.TLink.sub_top] at he
  rintro ⟨x,y⟩ hxy
  have:g' x=y:=(Tower.Hom.mem_graph _).mp hxy
  subst y
  exact he (x:=x) trivial
end PortalFrame.Pass
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
open Tower
variable {V I:Type} {wt:V→ℝ} {s:ScoreScale I} {W:I→WC wt}
abbrev BundleFam.modify (A:BundleFam W) (L:∀ i,(A i).Bases)
    (hf:∀ i, ∀ᶠ v in cofinite,L i v=(A i).base v):BundleFam W :=
  fun i=>(A i).modify (L i) (hf i)
namespace PortalFrame.Pass
variable {R:WC wt} {P:PortalFrame s W R.C R.motion}
variable {A B:BundleFam W} {a b:R.Bundle}
variable {c:P.cold.Link A.obj a.obj} {h:∀ v,(P.swing v).TLink (A.loc v) (a.loc v)}
variable {d:P.cold.Link B.obj b.obj} {k:∀ v,(P.swing v).TLink (B.loc v) (b.loc v)}
variable {p:P.Pass A a c h} {q:P.Pass B b d k}
structure Alter (p:P.Pass A a c h) where
  upper:∀ i,(A i).Bases
  lower:a.Bases
  join (v):(h v).Join (fun i=>upper i v) (lower v)
  fin:∀ᶠ v in cofinite, ∀ i,upper i v=(A i).base v
namespace Alter
variable (z:p.Alter)
lemma upper_fin (i):∀ᶠ v in cofinite,z.upper i v=(A i).base v :=
  z.fin.mono fun _ hv=>hv i
lemma lower_fin:∀ᶠ v in cofinite,z.lower v=a.base v :=
  z.fin.mono fun v hv=>(z.join v).eq (p.join v) (.of_forall hv)
abbrev Upper:=A.modify z.upper z.upper_fin
abbrev Lower:=a.modify z.lower z.lower_fin
def prod (y:q.Alter) (r:p.Pair q):r.Alter where
  upper i v:=(z.upper i v).prod (y.upper i v)
  lower v:=(z.lower v).prod (y.lower v)
  join v:=(z.join v).prod (y.join v)
  fin:=(z.fin.and y.fin).mono fun _ hv i=>congrArg₂ Lat.prod (hv.1 i) (hv.2 i)
private def support:Finset V:=(mem_cofinite.mp z.fin).toFinset
private lemma off {v} (hv:v∉z.support):∀ i,z.upper i v=(A i).base v :=
  not_not.mp fun hn=>hv ((mem_cofinite.mp z.fin).mem_toFinset.mpr hn)
private def delta (i) (X:(A i).obj.Cut) :=
  ∑ v∈z.support,wt v*((A i).red v X).idx (z.upper i v) ((A i).base v)
private def loss (i) :=
  ∑ v∈z.support,wt v*gap (z.upper i v) ((A i).base v)
private lemma delta_le (i X):z.delta i X≤z.loss i :=
  Finset.sum_le_sum fun v _=>mul_le_mul_of_nonneg_left (Sub.idx_le_gap ..) (R.pos v).le
private lemma loss_bound:s.Bound z.loss:=by
  apply ScoreScale.Bound.sum
  intro v _
  exact (((z.join v).reads_gap (p.join v)).bound.congr fun i =>
    by rw [(W i).unit,one_mul]).const_mul (wt v)
private def change (X:a.obj.Cut) :=
  ∑ v∈z.support,wt v*(a.red v X).idx (z.lower v) (a.base v)
private lemma reads (X:A.obj.Cuts) :
    s.Reads (fun i=>z.delta i (X i)) (z.change (c.cut X)):=by
  apply ScoreScale.Reads.sum
  intro v _
  have hr:=(z.join v).reads_sub_idx (p.join v) (fun i=>(A i).red v (X i))
  rw [p.track,R.unit,one_mul] at hr
  exact (hr.congr fun i=>by rw [(W i).unit,one_mul]).const_mul (wt v)
private lemma lower_deg (X) :
    z.Lower.deg X=a.deg X + ↑(z.change X) :=
  a.deg_modify_sum z.lower z.lower_fin z.support
    (fun v hv=>(z.join v).eq (p.join v) (.of_forall (z.off hv))) X
private lemma upper_deg (i X) :
    (z.Upper i).deg X=(A i).deg X + ↑(z.delta i X) :=
  (A i).deg_modify_sum (z.upper i) (z.upper_fin i) z.support (fun _ hv=>z.off hv i) X
variable [∀ i,(W i).Sound]
lemma fits:ScoreScale.FitsBundle s z.Upper where
  vol:=p.fits.vol
  mass:=(p.fits.mass.add (z.reads (fun i=>⊤)).bound).congr fun i=>by
    have e:=(z.upper_deg i ⊤).symm
    rw [(A i).deg_top,(z.Upper i).deg_top, ← WithBot.coe_add] at e
    exact WithBot.coe_eq_coe.mp e
  upper:=by
    obtain ⟨g,hg,hu⟩:=p.fits.upper
    refine ⟨_,hg.add z.loss_bound,hu.mono fun i hi X => ?_⟩
    rw [z.upper_deg,WithBot.coe_add]
    exact add_le_add (hi X) (WithBot.coe_le_coe.mpr (z.delta_le i X))
omit [∀ i,(W i).Sound] in
lemma recover :
    Relax (z.Upper.Cap c) z.Lower.deg p.bias:=by
  constructor
  · rintro _ t ⟨X,rfl,h⟩
    have cap:A.Cap c (c.cut X) (t - z.change (c.cut X)):=by
      refine ⟨X,rfl,BundleFam.scores_of_deg (h.2.sub (z.reads X)) ?_⟩
      filter_upwards [h.1] with i hi
      rw [sub_eq_add_neg,WithBot.coe_add, ← hi.price,z.upper_deg,add_assoc,
        ← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]
    rw [z.lower_deg]
    refine le_trans ?_ (add_le_add_left (p.relax.lower cap) _)
    rw [← WithBot.coe_add];exact WithBot.coe_le_coe.mpr (by linarith)
  · intro y t e
    rw [z.lower_deg] at e
    have e':a.deg y = ↑(t - z.change y):=by
      rw [sub_eq_add_neg,WithBot.coe_add, ← e,add_assoc, ← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]
    obtain ⟨X,rfl,h⟩:=p.relax.attain e'
    refine ⟨X,rfl,?_⟩
    rw [show t+p.bias=t-z.change (c.cut X)+p.bias+z.change (c.cut X) by ring]
    refine BundleFam.scores_of_deg (h.2.add (z.reads X)) ?_
    filter_upwards [h.1] with i hi
    rw [z.upper_deg,WithBot.coe_add,hi.price]
end Alter
variable [∀ i,(W i).Sound]
def modify (p:P.Pass A a c h) (z:p.Alter):P.Pass z.Upper z.Lower c h where
  fits:=z.fits
  join:=z.join
  track:=p.track
  bias:=p.bias
  relax:=z.recover
def Pair.modify (r:p.Pair q) (x:p.Alter) (y:q.Alter) :
    (p.modify x).Pair (q.modify y) :=
  Pass.modify r (x.prod y r)
end PortalFrame.Pass
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.Analytic
open DeskTheory
lemma analyticStep [Spectrum.WAPI] :
    ∀ (F:Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (S:Scene) (P:Setup F S),
      Laws P→Harvest P→Rebates P→Gaussian P∧Destruction P:=by
  intro F _ _ _ S P laws harvest rebates
  obtain ⟨p,_,v,ρ,h⟩:=pad_exists_split F 0
  exact ⟨GScan.gaussian_of_place P ⟨p,v⟩ ρ h,DES.destruction P⟩
end OAI.NumberTheory.RankCircuits.Analytic
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} (X:Cabin P)
variable {ι:Type} [Fintype ι]
def Letter (r:(((ι→P.F) →ₗ[P.T] (ι→P.F)))) (M:((Gal(K/ℚ)→Matrix ι ι K))) :=
  ∃ A,penNib A=r ∧ ∀ i j,P.Represents X.j X.m (A i j) (fun σ=>M σ i j)
def poem (M:((Gal(K/ℚ)→Matrix ι ι K))):(((ι→P.F) →ₗ[P.T] (ι→P.F))) :=
  penNib (Matrix.of (fun i j=>P.portray X.j X.m (fun σ=>M σ i j)))
lemma letter_poem (M:((Gal(K/ℚ)→Matrix ι ι K))):X.Letter (X.poem M) M :=
  ⟨_,rfl,fun _ _=>P.represents_portray _ _ _⟩
lemma letter_zero:X.Letter (ι:=ι) 0 0:=by
  refine ⟨0, ?_,fun _ _ _=>by simp⟩
  ext;change (0:Matrix _ _ _).mulVec _ _=0;simp
lemma letter_float (A:Matrix ι ι K) :
    X.Letter (penNib (P.float A)) (fun _=>A) :=
  ⟨_,rfl,fun _ _ _=>rfl⟩
variable {X} {r s:(ι→P.F) →ₗ[P.T] (ι→P.F)} {M N:Gal(K/ℚ)→Matrix ι ι K}
namespace Letter
lemma add (h:X.Letter r M) (k:X.Letter s N) :
    X.Letter (r+s) (M+N):=by
  obtain ⟨A,rfl,a⟩:=h;obtain ⟨B,rfl,b⟩:=k
  refine ⟨_,penNib_add ..,fun i j σ => ?_⟩
  simp [a i j σ,b i j σ]
lemma sub (h:X.Letter r M) (k:X.Letter s N) :
    X.Letter (r-s) (M-N):=by
  obtain ⟨A,rfl,a⟩:=h;obtain ⟨B,rfl,b⟩:=k
  refine ⟨_,penNib_sub ..,fun i j σ => ?_⟩
  simp [a i j σ,b i j σ]
lemma mul (h:X.Letter r M) (k:X.Letter s N) :
    X.Letter (r.comp s) (M*N):=by
  obtain ⟨A,rfl,a⟩:=h;obtain ⟨B,rfl,b⟩:=k
  refine ⟨_,penNib_mul ..,fun i j σ => ?_⟩
  simp [Matrix.mul_apply,fun l=>a i l σ,fun l=>b l j σ]
lemma mono {Y:Cabin P} (h:Y.Letter r M) (l:X.Part Y):X.Letter r M :=
  let ⟨_,e,a⟩:=h
  ⟨_,e,fun i j σ=>P.atX_mono (l.beta σ) (a i j σ)⟩
lemma agree (h:X.Letter r M) (k:X.Letter s M) (x) :
    (r-s) x∈lanes ι X.ghost:=by
  obtain ⟨A,rfl,a⟩:=h;obtain ⟨B,rfl,b⟩:=k
  rw [←penNib_sub,mem_lanes];intro i
  refine sum_mem (fun j _ => ?_)
  change (A-B) i j*x j∈_
  rw [mul_comm,Matrix.sub_apply]
  exact P.I_mul _ (P.mem_I.mpr (by rw [code,map_sub,P.combine_B _ _
    (fun σ=>(a i j σ).trans (b i j σ).symm),sub_self]))
lemma stable [PrismAPI] (h:X.Letter r M) (a:Gauge)
    (int:∀ (σ:Gal(K/ℚ)) i j, ‖v (σ (M σ i j))‖ ≤ 1)
    (co:1≤a.shape ∨ ∀ g σ,IsInertia v g→M (g*σ)=M σ) :
    lanes ι (X.berth a)≤(lanes ι (X.berth a)).comap r:=by
  obtain ⟨A,rfl,e⟩:=h
  refine (penNib_le ..).mpr (fun i j => ?_)
  rcases co with hs|hc
  · rw [berth,scale_shift,shift_le_shift]
    exact X.scale_sep ((e i j).mem_sep (fun _=>int ..)) hs
  · refine (X.on_berth a).scale_lat ((e i j).mem_lat (fun _=>int ..) (fun σ τ h => ?_))
    have d:IsInertia v (τ*σ⁻¹):=by
      intro x hx
      have l : ‖v (σ (σ.symm x))‖ ≤ 1:=by simpa
      change ‖v (τ (σ.symm x)) - v x‖ < 1
      simpa using P.c_residue h 0 (by simp) _ l
    rw [← hc _ σ d,inv_mul_cancel_right]
end Letter
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable (K:Kit wt) [K.Law] {F G:K.Face}
abbrev build:WC wt where
  pos:=K.pos
  C:=K.C
  H:=K.H
  motion:=K.motion
  unit:=K.unit
  cFull:=K.cFull
  cBounded:=K.cBounded
  hFull:=K.hFull
  hBounded:=K.hBounded
  Label:=K.Chart
  d:=Chart.d
  prodLabel a b:=Chart.prod a b
  piLabel a:=Chart.pi a
  subLabel:=Chart.sub
  quotLabel:=Chart.quot
def anchor:K.build.Anchor:=⟨Chart.Arrow⟩
instance anchorLaw:K.anchor.Law where
  core:={
    has:=K.has_chart
    rank_red a v x:=Chart.rank_red a v x
    red_top A:=Chart.red_top (K:=K) A
    red_bot A:=Chart.red_bot (K:=K) A
    d_bot:=Chart.d_bot
    good_top:=Chart.good_top
    bdd a:=Chart.bdd a
    usc a:=Chart.usc a
    id a:=Chart.Arrow.id a
    zero a b:=Chart.Arrow.zero a b
    comp h k:=Chart.Arrow.comp h k
    add h k:=Chart.Arrow.add h k
    neg h:=Chart.Arrow.neg h
    fst a b:=Chart.fst a b
    snd a b:=Chart.snd a b
    inl a b:=Chart.inl a b
    inr a b:=Chart.inr a b
    sends h:=Chart.Arrow.sends (K:=K) h
    carries h:=Chart.Arrow.carries (K:=K) h
    rebate h:=Chart.Arrow.rebate h
  }
  d_sub:=Chart.d_sub
  d_quot:=Chart.d_quot
  incl a x h:=Chart.arrow_incl a x h
  proj a x h:=Chart.arrow_proj a x h
  eval a:=Chart.eval a
  single a i:=Chart.single a i
  transport a:=Chart.transport a
instance sound:K.build.Sound:=K.anchor.sound
abbrev coat (a:K.Label F):K.build.Coat F :=
  ⟨F.base,Eventually.of_forall fun _=>rfl,K.initial a⟩
abbrev bundle (a:K.Label F):=(K.coat a).bundle
lemma deg_bundle (a:K.Label F) (X):(K.bundle a).deg X=K.d a X:=by
  change (K.initial a).d X + ↑(∑ᶠ v,wt v*(F.red v X).idx (F.base v) (F.base v))=_
  simp [d_initial,Tower.Sub.idx_self]
variable {K} {a:K.Label F} {b:K.Label G}
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)} {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))}
lemma Arrow.wire (h:K.Arrow a b f g):K.anchor.Wire (K.bundle a) (K.bundle b) f g :=
  ⟨h.initial,h.sends⟩
lemma Arrow.integral (h:K.Arrow a b f g):(K.bundle a).Integral (K.bundle b) f :=
  h.wire.integral
lemma Arrow.spec (h:K.Arrow a b f g) (v):(K.bundle a).Spec (K.bundle b) f v (g v) :=
  h.wire.spec v
variable (K a b)
private lemma pre_prod_initial (X) :
    ((K.initial a).prod (K.initial b)).label.pre X=X:=by
  let A:=((K.initial a).prod (K.initial b)).label
  change A.pre X=X
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro x
  obtain ⟨y,rfl⟩:=A.surj x
  exact A.mem_pre X y
lemma deg_prod_bundle (X) :
    ((K.bundle a).prod (K.bundle b)).deg X=K.d (K.prod a b).label X:=by
  let z:=(K.initial a).prod (K.initial b)
  change z.label.d X + ↑(∑ᶠ v,wt v*(z.red v X).idx
      ((F.base v).prod (G.base v)) ((F.base v).prod (G.base v)))=_
  simp only [Tower.Sub.idx_self,mul_zero,finsum_zero,WithBot.coe_zero,add_zero]
  have h:=z.label.d_add X
  rw [pre_prod_initial,pre_prod_initial,Law.d_bot,add_zero] at h
  exact h
lemma red_prod_bundle (v X) :
    ((K.bundle a).prod (K.bundle b)).red v X=(K.prod a b).red v X:=by
  let A:=((K.initial a).prod (K.initial b)).label
  apply Tower.Sub.ext
  intro x
  obtain ⟨y,rfl⟩:=(A.onto v).surjective x
  have h:=A.match_red v X y
  rw [pre_prod_initial] at h
  exact h
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} {X Y Z:Cabin P}
variable [IsGalois ℚ K]
lemma frob_power (v:FinEmb K p) (k:ℕ) :
    ∀ x, ‖v x‖ ≤ 1 → ‖v ((frobeniusAt v^k) x) - v x^p.val^k‖ < 1:=by
  rw [← padAV_smul_pow _ _ _ (pow_ne_zero _ p.property.ne_zero)]
  intro x;rw [← Ideal.Quotient.eq,map_pow];exact pad_frob_iter _ _ _
lemma collide_val {α:Type} {a b:Gal(K/ℚ)→α} {k:ℕ} {i j:Node K J}
    (h:j.1.val=i.1.val+k)
    (cb:∀ g σ,IsInertia v g→b (g*σ)=b σ)
    (e:∀ σ,a σ=b (frobeniusAt v^k*σ))
    (c:0<P.c i j):a i.2=b j.2:=by
  have m:IsInertia v (frobeniusAt v^k*i.2*j.2⁻¹):=by
    intro x hx
    let y:=j.2.symm x
    have t:j.2 y=x:=by simp [y]
    have l : ‖v (i.2 y)‖ ≤ 1:=by rwa [← P.c_norm c,t]
    have r:=P.c_residue c k h y l
    rw [t,norm_sub_rev] at r
    change ‖v ((frobeniusAt v^k) (i.2 y)) - v x‖ < 1
    rw [← sub_add_sub_cancel _ (v (i.2 y)^p.val^k)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (frob_power v k _ l) r)
  rw [e, ← cb _ j.2 m,inv_mul_cancel_right]
variable [PrismAPI]
variable {ι:Type} [Fintype ι]
lemma common {a b:Gal(K/ℚ)→Matrix ι ι K} {k:ℕ}
    (h:X.m=0∧Y.m=0∨X.j≠Y.j∧Y.j.val=X.j.val+k)
    (ia:∀ (σ:Gal(K/ℚ)) i j, ‖v (σ (a σ i j))‖ ≤ 1)
    (ib:∀ (σ:Gal(K/ℚ)) i j, ‖v (σ (b σ i j))‖ ≤ 1)
    (ca:∀ g σ,IsInertia v g→a (g*σ)=a σ)
    (cb:∀ g σ,IsInertia v g→b (g*σ)=b σ)
    (e:∀ σ,a σ=b (frobeniusAt v^k*σ)) :
    ∃ r,X.Letter r a∧Y.Letter r b∧lanes ι P.O≤(lanes ι P.O).comap r:=by
  have point (i j:ι) :
      ∃ t:P.T,P.Represents X.j X.m (P.ι t) (fun σ=>a σ i j) ∧
        P.Represents Y.j Y.m (P.ι t) (fun σ=>b σ i j):=by
    rcases h with ⟨x,y⟩|⟨ne,w⟩
    · rw [x,y]
      refine ⟨0,fun σ => ?_,fun σ => ?_⟩ <;> rw [B,pow_zero,atX_one,atX_one]
    let g:Gal(K/ℚ) ⊕ Gal(K/ℚ)→Node K J :=
      Sum.elim (fun σ=>(X.j,σ)) (fun σ=>(Y.j,σ))
    have inj:Function.Injective g:=by
      rintro (σ|σ) (τ|τ) <;> simp [g,ne,Ne.symm ne]
    have co (u v) (c:0<P.c (g u) (g v)):Sum.elim a b u=Sum.elim a b v:=by
      rcases u with σ|σ <;> rcases v with τ|τ
      · exact collide_val (k:=0) (a:=a) (by simp [g]) ca (by simp) c
      · exact collide_val (k:=k) (by simpa [g]) cb e c
      · rw [P.c_symm] at c;exact (collide_val (k:=k) (by simpa [g]) cb e c).symm
      · exact collide_val (k:=0) (a:=b) (by simp [g]) cb (by simp) c
    obtain ⟨t,q⟩:=P.interpolate (s:=Finset.univ) (y:=fun u=>Sum.elim a b u i j)
      inj.injOn (by rintro (σ|σ) _;exact ia ..; exact ib ..)
      (fun u _ v _ c=>by rw [co u v c])
      (Sum.elim (fun _=>X.m) (fun _=>Y.m))
    exact ⟨t,fun σ=>q (.inl σ) (by simp),fun σ=>q (.inr σ) (by simp)⟩
  choose t x y using point
  let A:=Matrix.of (fun i j=>P.ι (t i j))
  exact ⟨penNib A,⟨A,rfl,x⟩,⟨A,rfl,y⟩,(penNib_le ..).mpr (fun _ _=>scale_ι _ _)⟩
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
open Spectrum DeskTheory WPrism.Ray
variable {S:Scene} {α:Type}
namespace Cabin
variable {P} (X:Cabin P)
def Posted (R:Ray P S) (w:World S p α) (σ:Gal(K/ℚ)) (f:α→𝓞 K) :=
  P.overMap w.M.A (X.beta σ) ∣ wave w R.E R.c f
variable [IsGalois ℚ K]
variable {R:Ray P S} {w:World S p α}
lemma combine_over {y:Over K (W p w.M.A)}
    (div:∀ σ,P.overMap w.M.A (X.beta σ) ∣ y) :
    P.overMap w.M.A X.code ∣ y:=by
  let f:Gal(K/ℚ) ↪ Node K J:=⟨fun σ=>(X.j,σ),fun _ _ e=>congrArg Prod.snd e⟩
  have:=(P.prod_overMap_beta_dvd (Finset.univ.map f) (fun _=>X.m) y).mpr
    (fun _ h=>by obtain ⟨σ,_,rfl⟩:=Finset.mem_map.mp h;rw [← map_pow];exact div σ)
  rw [code,←P.prod_B,map_prod]
  simp only [Finset.prod_map,←map_pow] at this
  exact this
variable [Fintype α]
lemma overcast_branch {d:ℕ} (hd:d≠0) {t:P.T} {x:α→P.T}
    {σ f} (tag:X.Posted R w σ f)
    (relation:∀ a,P.atX (X.beta σ) (d*P.ι (x a)) =
      P.atX (X.beta σ) (P.ι t*P.κ (f a))) :
    P.overMap w.M.A (X.beta σ) ∣ R.overcast w x:=by
  rw [beta,B,map_pow]
  refine P.beta_cancel _ d (by simpa) _ _ ?_
  rw [←map_pow,show P.β (X.j,σ)^X.m=X.beta σ by rfl]
  apply (dvd_sub_left (dvd_mul_of_dvd_right tag (P.overMap w.M.A t))).mp
  rw [← R.of_wave]
  simp only [overcast,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun a _ => ?_)
  rw [Function.comp_apply,mul_smul_comm,mul_smul_comm,← smul_sub,
    ←map_mul,←map_mul,←map_sub]
  erw [Algebra.smul_def (R.flare w a) (P.overMap w.M.A _)]
  refine dvd_mul_of_dvd_right (map_dvd _ ((P.atX_ι (P.clean_B ..) _).mp ?_)) _
  rw [map_mul P.ι,map_natCast,map_mul P.ι,←P.κ_of]
  exact relation a
lemma dispatch {h c} (fit:R.Fits h) (hc:c∈R.palette h w)
    {x:α→P.F} (lat:∀ a,x a∈X.lat)
    {d:ℕ} (hd:d≠0) {t:P.T} {f:Gal(K/ℚ)→α→𝓞 K}
    (tag:∀ σ,X.Posted R w σ (f σ))
    (relation:∀ σ a,P.atX (X.beta σ) (d*x a) =
      P.atX (X.beta σ) (P.ι t*P.κ (f σ a))) :
    ∑ a,P.ι (Over.ofL K (c a))*x a∈X.ghost⊔P.crate R.D.k R.D.d:=by
  choose y e using fun a=>P.mem_lat.mp (lat a)
  have div:P.overMap w.M.A X.code ∣ R.overcast w y:=by
    refine X.combine_over (fun σ=>X.overcast_branch hd (t:=t) (tag σ) (fun a => ?_))
    rw [←relation,map_mul,map_mul _ _ (x a)]
    exact congrArg _ (P.atX_mono (P.B_dvd ..) (e a).symm)
  have on:P.On X.code (X.ghost⊔P.crate R.D.k R.D.d):=le_sup_left
  refine on.of_eq ?_ (R.hue_cast fit hc div)
  rw [undercast,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  erw [Algebra.smul_def (c a) (y a)]
  rw [map_mul P.ι,map_mul,e,map_mul]
  rfl
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
variable {V I:Type} {wt:V→ℝ} {s:ScoreScale I} {W:I→WC wt}
private lemma of_frame (hs:s.Free)
    [∀ i,(W i).Sound]
    {C:Stage} {H:V→Stage} {M:∀ v,(H v).Motion}
    [C.Full] [C.Bounded] [∀ v,(H v).Full] [∀ v,(H v).Bounded]
    (P:PortalFrame s W C M)
    (pos:∀ v,0<wt v)
    (has:∃ A:BundleFam W,ScoreScale.FitsBundle s A) :
    ∃ R:WC wt,R.Sound∧Nonempty (WCPortal s W R):=by
  let K:=P.kit pos
  have:K.Law:=P.kit_law pos hs has
  let pass {F} (l:P.Ticket F):P.Pass l.A (K.bundle l) l.c l.h :=
    { l.ready with
      bias:=Relax.bias (l.A.Cap l.c)
      relax:=by rw [funext (K.deg_bundle l)];exact l.relax hs }
  have pair {F G} (l:P.Ticket F) (m:P.Ticket G):(pass l).Pair (pass m) :=
    let n:=(l.prod m).label
    { fits:=n.ready.fits
      join:=n.ready.join
      track v X:=(n.ready.track v X).trans (K.red_prod_bundle l m _ _).symm
      bias:=Relax.bias (n.A.Cap n.c)
      relax:=by rw [funext (K.deg_prod_bundle l m)];exact n.relax hs }
  exact ⟨K.build,K.sound,⟨{
    frame:=P
    coat e:=K.coat ⟨_,_,_,e⟩
    pass e:=pass ⟨_,_,_,e⟩
    pair e f:=pair _ _
  }⟩⟩
lemma WCPortal.create [StagePortalTheory]
    (s:ScoreScale I) (hs:s.Free) (W:I→WC wt)
    [∀ i,(W i).Sound]
    (pos:∀ v,0<wt v)
    (has:∃ A:BundleFam W,ScoreScale.FitsBundle s A) :
    ∃ R:WC wt,R.Sound∧Nonempty (WCPortal s W R):=by
  obtain ⟨C,hbc,_,hfc,⟨cold⟩⟩:=StagePortalTheory.create s (fun i=>(W i).C)
  have:=hfc hs
  choose H hot M hb _ hf unit swing using
    fun v=>StagePortalTheory.motion s (fun i=>(W i).motion v) 1 one_pos
  have hfull (v):=hf v hs
  let P:PortalFrame s W C M:=⟨cold,hot,fun v=>(swing v).some,unit⟩
  exact of_frame hs P pos has
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Bin
open MeasureTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L} (b:Bin D)
def leftPrice (p:Param) (s z r:ℝ):=exp ((z - s*r)/ρ p)
def rightPrice (p:Param) (s z x:ℝ):=exp ((s*x - z)/θ p)
def classical (s z:ℝ) :=
  b.E fun w=>min (leftPrice p s z (D.R w)) (rightPrice p s z (D.X w))
lemma classical_int (s):Integrable (b.classical s) :=
  b.E.integrable fun _=>integrable_tent ..
lemma classical_integral (s):(∫ z,b.classical s z)=b.free s:=by
  change (∫ z,b.E (fun w=>tent p (s*D.R w) (s*D.X w) z))=_
  rw [b.E.integral (f:=fun z w=>tent p (s*D.R w) (s*D.X w) z)
    (fun w=>integrable_tent ..)]
  exact b.E.congr fun w=>by rw [integral_tent,mul_sub]
variable (n:ℕ)
def test (s:ℝ):=(b.X.kick s (D.reg (b.j n))).game
variable {s c:ℝ}
lemma post_total (hs:0<s) (l) {k f} (h:D.Reads k (D.probe l) f) (z:ℝ) :
    exp (-α p l*z)*b.postM n l s (D.probe l) b.I.snd =
      b.m l b.I.snd*D.law k (fun w=>exp (α p l*(s*f w - z))):=by
  have g:=b.post_gate n l s (D.probe_cap l) (D.probe_lives l) D.base.top_mem
  rw [gate_top,h.mass (D.reads_top k) (α_ne p l) hs.le (D.probe_cap _)] at g
  rw [g,mul_left_comm, ← Read.mul]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [one_mul, ← exp_add]
  ring_nf
lemma root_total (hs:0<s) (i:ι) (z) :
    D.law (some i) (fun w=>leftPrice p s z (D.R w)) =
      (b.test n s).cost b.I z b.I.snd:=by
  have g:=b.post_total n hs none (D.reads_R (some i)) z
  rw [m_root,one_mul,α,neg_neg,one_div_mul_eq_div] at g
  rw [Game.cost_snd]
  refine (D.law _).congr ?_ |>.trans g.symm
  intro w
  unfold leftPrice
  ring_nf
set_option maxRecDepth 16384 in
lemma end_total (hs:0<s) (z) :
    b.E (fun w=>rightPrice p s z (D.X w)) =
      (b.test n s).cost b.I z b.I.fst:=by
  rw [E_run,Game.cost_fst,test,Lab.d_b,Finset.mul_expect]
  refine avg_congr fun i => ?_
  have g:=b.post_total n hs (some i) (D.reads_X (some i)) z
  simp only [α,neg_mul,one_div_mul_eq_div] at g
  rw [neg_div]
  exact g.symm
set_option maxRecDepth 16384 in
lemma classical_snd (hs:0<s) (z) :
    b.classical s z≤(b.test n s).cost b.I z b.I.snd:=by
  have g:b.classical s z≤b.E (fun w=>leftPrice p s z (D.R w)) :=
    b.E.mono fun _=>min_le_left ..
  refine g.trans ?_
  simp_rw [E_run,b.root_total n hs, ← Finset.expect_mul]
  exact mul_le_of_le_one_left ((b.test n s).cost_nn _ _ b.I.snd_mem)
    (by simpa [Lab.d_b] using! b.btotal_le)
set_option maxRecDepth 16384 in
lemma classical_fst (hs:0<s) (z) :
    b.classical s z≤(b.test n s).cost b.I z b.I.fst:=by
  rw [← b.end_total n hs]
  exact b.E.mono fun _=>min_le_right ..
set_option maxRecDepth 16384 in
def play (c z:ℝ):=b.shock n c (shift (D.probe none) (-z))
  (fun i=>shift (D.probe (some i)) (-z))
set_option maxRecDepth 16384 in
lemma play_eq (hc:0<c) (z x) :
    b.play n c z x =
      ((b.test n (b.t*c)).cost b.I (b.t*c*z) x -
       (b.test n (b.t*c)).cost b.I (b.t*c*z) b.I.fst)/(K p*(b.t*c)):=by
  have u :=
    (show (𝔼 i,b.postM n (some i) (b.t*c) (D.probe (some i)) x) =
      (b.test n (b.t*c)).b x - (b.test n (b.t*c)).b b.I.fst from Finset.expect_sub_distrib ..)
  simp only [play,shock,b.post_shift n _ (mul_pos b.pos hc) (D.probe_cap _),α,neg_mul,
    one_div_mul_eq_div,mul_neg,neg_neg, ← Finset.mul_expect,u]
  rw [Game.cost,Game.cost,neg_div,
    show b.postM n none (b.t*c) (D.probe none) x =
      (b.test n (b.t*c)).a x - (b.test n (b.t*c)).a b.I.fst from rfl]
  ring
set_option maxRecDepth 16384 in
def cash (s z:ℝ) :=
  b.E fun w=>max ((rightPrice p s (s*z) (D.X w) - leftPrice p s (s*z) (D.R w)) /
    (K p*s)) 0
set_option maxRecDepth 16384 in
def excess (s z:ℝ) :=
  ((b.test n s).risk b.I (s*z) - b.classical s (s*z))/(K p*s)
set_option maxRecDepth 16384 in
lemma cash_eq (hs:0<s) (z) :
    b.cash s z =
      ((b.test n s).cost b.I (s*z) b.I.fst - b.classical s (s*z))/(K p*s):=by
  rw [← b.end_total n hs,classical, ← Read.sub, ← Read.div]
  refine b.E.congr fun w => ?_
  rw [← zero_div (K p*s),max_div_div_right (mul_pos (K_pos p) hs).le]
  rw [sub_inf,sub_self]
set_option maxRecDepth 16384 in
lemma excess_eq (hc:0<c) {z x}
    (h:(b.test n (b.t*c)).Opt b.I (b.t*c*z) x) :
    b.excess n (b.t*c) z=b.play n c z x+b.cash (b.t*c) z:=by
  rw [excess,h.risk,b.play_eq n hc,b.cash_eq n (mul_pos b.pos hc), ← add_div,
    sub_add_sub_cancel]
set_option maxRecDepth 16384 in
lemma band_probe (hs:0<s) :
    (b.test n s).Band b.I (-(b.t^4)-s*M p) (s*M p):=by
  simpa using! b.band.perturb (b.X.near_kick hs.le (D.reg_bound (b.j n)))
set_option maxRecDepth 16384 in
lemma excess_tail (hs:0<s) (ht:b.t^4 ≤ s*M p) {z}
    (hz:z∉Set.Icc (-(2*M p)) (2*M p)) :
    0≤b.excess n s z:=by
  refine div_nonneg (sub_nonneg.mpr ?_) (mul_pos (K_pos p) hs).le
  rcases (show z < -(2*M p)∨2*M p<z from
    (not_and_or.mp hz).imp not_le.mp not_le.mp) with h|h
  · have l:s*z ≤ -(b.t^4)-s*M p:=by
      linear_combination s*h.le+ht
    exact (b.classical_snd n hs _).trans_eq ((b.band_probe n hs).low.lower l).risk.symm
  · have l:s*M p ≤ s*z:=mul_le_mul_of_nonneg_left (by linarith [M_pos p]) hs.le
    exact (b.classical_fst n hs _).trans_eq ((b.band_probe n hs).high.higher l).risk.symm
set_option maxRecDepth 16384 in
lemma excess_int (hs:0<s):Integrable (b.excess n s) :=
  ((((b.test n s).risk_int b.I).sub (b.classical_int s)).comp_mul_left' hs.ne').div_const _
set_option maxRecDepth 16384 in
lemma excess_integral (hs:0<s) :
    K p*(∫ z,b.excess n s z) =
      ((b.test n s).value b.I - b.free s)/s^2:=by
  unfold excess
  rw [integral_div,Measure.integral_comp_mul_left
        (fun z=>(b.test n s).risk b.I z - b.classical s z) s,
    integral_sub ((b.test n s).risk_int _) (b.classical_int s),
    abs_of_pos (inv_pos.mpr hs),classical_integral,smul_eq_mul,Game.value]
  have:=K_pos p
  field_simp
set_option maxRecDepth 16384 in
def gain (s:ℝ) :=
  (b.free s - 1)/s^2+K p * ∫ z in Set.Icc (-(2*M p)) (2*M p),b.excess n s z
set_option maxRecDepth 16384 in
lemma gain_le (hs:0<s) (ht:b.t^4 ≤ s*M p) :
    b.gain n s≤((b.test n s).value b.I - b.X.game.value b.I)/s^2:=by
  have h:(∫ z in Set.Icc (-(2*M p)) (2*M p),b.excess n s z) ≤ ∫ z,b.excess n s z :=
    LE.le.trans_eq (le_add_of_nonneg_right
      (setIntegral_nonneg measurableSet_Icc.compl fun _ hz=>b.excess_tail n hs ht hz))
      (integral_add_compl measurableSet_Icc (b.excess_int n hs))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (K_pos p).le)).trans ?_
  rw [b.excess_integral n hs, ← add_div,add_comm,sub_add_sub_cancel]
  exact div_le_div_of_nonneg_right (sub_le_sub_left b.value_le _) (sq_nonneg _)
end OAI.NumberTheory.RFS.Thermal.Bin
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
omit [FlagTheory.{u}] in
set_option maxRecDepth 16384 in
private lemma limit_spread (p:Param) {B:Type*} {u:Filter B} {s z:B→ℝ} {t}
    (hs:Tendsto s u (𝓝 0)) (hp:∀ b,0<s b) (hz:Tendsto z u (𝓝 t)) (x y:ℝ) :
    Tendsto (fun b =>
      (Bin.rightPrice p (s b) (s b*z b) x - Bin.leftPrice p (s b) (s b*z b) y) /
        (K p*s b)) u (𝓝 (ρ p*x+θ p*y - t)):=by
  rw [show ρ p*x+θ p*y - t=(ρ p*(x-t)) - (θ p*(t-y)) by
    linear_combination t*ρ_add_θ p]
  refine ((pulse_limit (K p) hs ((hz.const_sub x).const_mul (ρ p))).sub
    (pulse_limit (K p) hs ((hz.sub_const y).const_mul (θ p)))).congr fun b => ?_
  rw [pulse_div (K_pos p).ne' (hp b).ne',pulse_div (K_pos p).ne' (hp b).ne',
    ← sub_div,sub_sub_sub_cancel_right,mul_left_comm (s b) (ρ p),mul_left_comm (s b) (θ p),
    ← mul_assoc,K_ρ, ← mul_assoc (K p),K_θ]
  rw [one_div_mul_eq_div,one_div_mul_eq_div,mul_sub,mul_sub,Bin.leftPrice,Bin.rightPrice]
namespace Bin
variable (b:Bin D) (n:ℕ)
set_option maxRecDepth 16384 in
lemma exists_best (s z:ℝ) :
    ∃ x∈D.box (b.j (n+1)),(b.test n s).Opt b.I (s*z) x :=
  Lab.optimal _ ((b.supp (n+1)).kick (D.reg_supported (b.inc (Nat.lt_succ_self n))) s)
    (b.left _) (b.right _) _
set_option maxRecDepth 16384 in
def best (s z:ℝ):=(b.exists_best n s z).choose
lemma best_mem (s z) {k} (h:n<k):b.best n s z∈D.box (b.j k) :=
  D.box_mono (b.inc.monotone h) (b.exists_best n s z).choose_spec.1
set_option maxRecDepth 16384 in
lemma best_opt (s z):(b.test n s).Opt b.I (s*z) (b.best n s z) :=
  (b.exists_best n s z).choose_spec.2
set_option maxRecDepth 16384 in
lemma best_anti {s} (hs:0<s):Antitone (b.best n s):=by
  intro z z' h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (b.best_opt n s z).antitone (b.best_opt n s z') (Lab.strict _ _)
    (mul_lt_mul_of_pos_left h hs)
set_option maxRecDepth 16384 in
lemma best_play {c} (hc:0<c) (z) {x} (hx:x∈b.I) :
    b.play n c z (b.best n (b.t*c) z)≤b.play n c z x:=by
  rw [b.play_eq n hc,b.play_eq n hc, ← (b.best_opt ..).risk]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (Game.risk_le_cost _ _ _ hx) _)
    (mul_pos (K_pos p) (mul_pos b.pos hc)).le
set_option maxRecDepth 16384 in
lemma best_nonpos {c} (hc:0<c) (z):b.play n c z (b.best n (b.t*c) z)≤0 :=
  (b.best_play n hc z b.I.fst_mem).trans_eq (by rw [b.play_eq n hc,sub_self,zero_div])
set_option maxRecDepth 16384 in
def feePart (n:ℕ) (c z:ℝ) (x:L) (l:Option ι) :=
  b.reply n l (b.t*c) (shift (D.probe l) (-z)) x
set_option maxRecDepth 16384 in
lemma play_split {c} (hc:0<c) (z x) :
    b.play n c z x=b.charge x/c - θ p*b.feePart n c z x none -
      ρ p*(𝔼 i,b.feePart n c z x (some i)) :=
  b.shock_eq n hc ..
end Bin
namespace Frame
variable (r:Frame D) (n:ℕ) {c:ℝ}
  {z:Bin D→ℝ} {t:ℝ}
set_option maxRecDepth 16384 in
lemma lim_cash (hc:0<c) (hz:Tendsto z r.u (𝓝 t)) :
    Tendsto (fun b=>b.cash (b.t*c) (z b)) r.u (𝓝 (r.call 1 t)):=by
  refine r.lim_E fun w => ?_
  rw [Input.switch,one_mul]
  exact (limit_spread p (r.lim_scale c) (fun b=>mul_pos b.pos hc) hz ..).max tendsto_const_nhds
set_option maxRecDepth 16384 in
lemma best_finite (hc:0<c) (hz:Tendsto z r.u (𝓝 t)) :
    ∃ v,Tendsto (fun b=>b.charge (b.best n (b.t*c) (z b))) r.u (𝓝 v):=by
  let x (b:Bin D):=b.best n (b.t*c) (z b)
  have hx (b):x b∈b.I:=(b.best_opt ..).mem
  have tf (l):∃ v,Tendsto (fun b=>b.feePart n c (z b) (x b) l) r.u (𝓝 v) :=
    ⟨_,r.lim_shift n l hc (D.probe_cap _) hz.neg hx⟩
  choose v hv using tf
  refine converges_between (tendsto_const_nhds (x:=0))
    ((((hv none).const_mul (θ p)).add
      ((tendsto_avg fun i=>hv (some i)).const_mul (ρ p))).mul_const c)
    fun b=>⟨b.charge_nn (hx b),(div_le_iff₀ hc).mp ?_⟩
  have g:=b.best_nonpos n hc (z b)
  rwa [b.play_split n hc,sub_sub,sub_nonpos] at g
set_option maxRecDepth 16384 in
lemma lim_test (hc:0<c) (hz:Tendsto z r.u (𝓝 t)) (x:r.Tan) :
    Tendsto (fun b=>b.play n c (z b) (x.val b)+b.cash (b.t*c) (z b))
      r.u (𝓝 (r.Q n c 1 t x)):=by
  have h (l):Tendsto (fun b=>b.feePart n c (z b) (x.val b) l) r.u
      (𝓝 (r.P n l c x+(-t)*r.ν l x)) :=
    r.lim_shift n l hc (D.probe_cap _) hz.neg x.mem
  simp_rw [Bin.play_split _ _ hc]
  rw [Q,H_one]
  refine Tendsto.add ?_ (r.lim_cash hc hz)
  have g:=(((r.lim_h x).div_const c).sub ((h none).const_mul (θ p))).sub
    ((tendsto_avg fun i=>h (some i)).const_mul (ρ p))
  rw [Finset.expect_add_distrib, ← Finset.mul_expect,ν_avg] at g
  convert g using 2
  linear_combination -(t*r.ν none x)*ρ_add_θ p
set_option maxRecDepth 16384 in
def picked (hc:0<c) (hz:Tendsto z r.u (𝓝 t)):r.Tan where
  val b:=b.best n (b.t*c) (z b)
  mem b:=(b.best_opt ..).mem
  depth:=(eventually_gt_atTop n).mono fun _ h b=>b.best_mem n _ _ h
  finite:=r.best_finite n hc hz
set_option maxRecDepth 16384 in
lemma picked_opt (hc:0<c) (hz:Tendsto z r.u (𝓝 t)) (x:r.Tan) :
    r.Q n c 1 t (r.picked n hc hz)≤r.Q n c 1 t x :=
  le_of_tendsto_of_tendsto' (r.lim_test n hc hz _) (r.lim_test n hc hz x)
    fun b=>add_le_add_left (b.best_play n hc _ (x.mem b)) _
set_option maxRecDepth 16384 in
def route (hc:0<c) (z:ℝ) :=
  r.picked n hc (tendsto_const_nhds (x:=z))
set_option maxRecDepth 16384 in
lemma route_anti (hc:0<c):Antitone (r.route n hc) :=
  fun _ _ h b=>b.best_anti n (mul_pos b.pos hc) h
set_option maxRecDepth 16384 in
def q (c z:ℝ) := ⨅ x,r.Q n c 1 z x
lemma q_picked (hc:0<c) (hz:Tendsto z r.u (𝓝 t)) :
    r.q n c t=r.Q n c 1 t (r.picked n hc hz) :=
  IsLeast.csInf_eq ⟨Set.mem_range_self _,by rintro _ ⟨x,rfl⟩;exact r.picked_opt n hc hz x⟩
set_option maxRecDepth 16384 in
lemma q_route (hc:0<c) (t) :
    r.q n c t=r.Q n c 1 t (r.route n hc t) :=
  r.q_picked n hc tendsto_const_nhds
set_option maxRecDepth 16384 in
lemma q_le (hc:0<c) (t x):r.q n c t≤r.Q n c 1 t x:=by
  rw [r.q_route n hc]
  exact r.picked_opt n hc _ _
set_option maxRecDepth 16384 in
lemma q_nn (hc:0<c) (t):0≤r.q n c t:=by
  rw [r.q_route n hc]
  exact r.Q_nn n hc one_pos ..
set_option maxRecDepth 16384 in
lemma q_lip (hc:0<c) (s t) :
    r.q n c s≤r.q n c t+2 * |s - t| := by
  rw [r.q_route n hc t]
  exact (r.q_le n hc s _).trans (r.Q_lip ..)
set_option maxRecDepth 16384 in
lemma q_cont (hc:0<c):Continuous (r.q n c):=by
  refine LipschitzWith.continuous (K:=2) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  have h:=r.q_lip n hc t s
  rw [abs_sub_comm] at h
  simp only [Real.dist_eq,abs_le,NNReal.coe_ofNat]
  constructor <;> linarith [r.q_lip n hc s t]
set_option maxRecDepth 16384 in
lemma lim_excess (hc:0<c) (hz:Tendsto z r.u (𝓝 t)) :
    Tendsto (fun b=>b.excess n (b.t*c) (z b)) r.u (𝓝 (r.q n c t)):=by
  rw [r.q_picked n hc hz]
  refine (r.lim_test n hc hz (r.picked n hc hz)).congr fun b => ?_
  exact (b.excess_eq n hc (b.best_opt n _ _)).symm
end Frame
end OAI.NumberTheory.RFS.Thermal
end
section
section
section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Sharp Spectrum
set_option maxRecDepth 16384 in
lemma fees [PrismAPI] [WAPI] (host:Hospitality) :
    (∃ K0,10^12≤K0∧Uniform K0)∧PNT.Effective:=by
  have hr:RebateStep:=by
    intro _ _ _ _ _ _ laws _
    exact WPrism.rebates
  have ha:AnalyticStep:=Analytic.analyticStep
  have hg:GateStep:=gates Tint.encoderLocal Encoder.digitSupply Encoder.layouts
  obtain ⟨C,c,g⟩:=hg
  obtain ⟨D,_,f⟩:=Protocols.propagate C c
  let K0:=max (D*100000000) (10^12)
  have supply (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (i:∃ x:K,x^2 = -1) {d} (h:ConcertHost K d) :
      Score h.desk.setup K0∧PNT.Effective:=by
    have l:Laws h.desk.setup :=
      @Laws.mk _ _ _ _ _ h.estate.probing h.estate.grading h.estate.angular h.estate.sensors
    have r:=DeskTheory.Proof.harvest Zeta.basic h.desk.setup
    obtain ⟨a,b⟩:=ha K _ _ l r (hr K _ _ l r)
    obtain ⟨pack,e⟩:=f K i _ _ l r a b (g K _ h.tripods _ l)
    exact ⟨⟨l,r,toll pack ((le_div_iff₀ (by norm_num)).2 (le_max_left ..))⟩,e⟩
  obtain ⟨K,_,_,_,i,_⟩:=Protocols.common_field
  obtain ⟨h⟩:=host K i 1
  exact ⟨⟨K0,le_max_right .., fun F _ _ _ j _ x=>(supply F j x).1⟩,(supply K i h).2⟩
end OAI.NumberTheory.EllipticRank.Casting
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Frame
open MeasureTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L} (r:Frame D) (n:ℕ)
set_option maxRecDepth 16384 in
def bill (c:ℝ) := ∫ z in Set.Icc (-(2*M p)) (2*M p),r.q n c z
lemma bill_nn {c} (hc:0<c):0≤r.bill n c :=
  integral_nonneg (r.q_nn n hc)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1050000 in
lemma lim_gain {c} (hc:0<c) :
    Tendsto (fun b=>b.gain n (b.t*c)) r.u (𝓝 (r.baseline+K p*r.bill n c)):=by
  refine (r.lim_free hc).add (Tendsto.const_mul _ ?_)
  let s:=Set.Icc (-(2*M p)) (2*M p)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d:=ε/(volume.real s+1)
  have dp:0<d:=by unfold d;positivity
  have h:∀ᶠ b in r.u, ∀ z∈s,dist (b.excess n (b.t*c) z) (r.q n c z)<d:=by
    refine ultra_uniform isCompact_Icc fun _ _ z _ hz => ?_
    have e:=(r.lim_excess n hc hz).dist (((r.q_cont n hc).tendsto _).comp hz)
    rw [dist_self] at e
    exact e.eventually (gt_mem_nhds dp)
  filter_upwards [h] with b hb
  rw [bill,dist_eq_norm, ← integral_sub
    (b.excess_int n (mul_pos b.pos hc)).integrableOn
    ((r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc)]
  refine (norm_setIntegral_le_of_norm_le_const (C:=d)
    (s:=s) isCompact_Icc.measure_lt_top (fun z hz => ?_)).trans_lt ?_
  · rw [← dist_eq_norm]
    exact (hb z hz).le
  · refine (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) dp).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1050000 in
lemma bill_budget :
    ∀ᶠ b in r.u,
      K p*(𝔼 k:Scales p,r.bill n (scale k))+b.aux b.I≤5*δ p:=by
  have step (c) (hc:0<c) :
      ∀ᶠ b in r.u,(1/2 - 2*δ p)+K p*r.bill n c ≤
        ((b.test n (b.t*c)).value b.I - b.X.game.value b.I)/(b.t*c)^2:=by
    have h:Tendsto (fun b=>b.t^3) r.u (𝓝 0):=by simpa using r.lim.pow 3
    filter_upwards [
      (r.lim_gain n hc).eventually (le_mem_nhds (add_lt_add_left
        (show 1/2 - 2*δ p<r.baseline by linarith [r.baseline_ge,δ_pos p]) _)),
      h.eventually (ge_mem_nhds (mul_pos hc (M_pos p)))]
      with b hb ht
    refine hb.trans (b.gain_le n (mul_pos b.pos hc) ?_)
    rw [mul_assoc,show b.t^4=b.t*b.t^3 by ring]
    exact mul_le_mul_of_nonneg_left ht b.pos.le
  filter_upwards [eventually_all.mpr (fun k:Scales p=>step _ (scale_pos k))]
    with b hb
  have e:=(add_le_add_left (avg_le hb) (b.aux b.I)).trans_lt (b.pays n)
  have:=δ_pos p
  rw [heatStep_same] at e
  replace e:=e.trans_le (mul_le_of_le_one_right (by positivity) b.value_le)
  rw [Finset.expect_add_distrib,Fintype.expect_const, ← Finset.mul_expect] at e
  linarith
set_option maxRecDepth 16384 in
lemma aux_small:∀ᶠ b in r.u,b.aux b.I≤5*δ p :=
  (r.bill_budget 0).mono fun _ hb=>le_of_add_le_of_nonneg_right hb
    (mul_nonneg (K_pos p).le (avg_nn fun k=>r.bill_nn _ (scale_pos k)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1050000 in
lemma bill_small (k:Scales p):r.bill n (scale k)≤1/p.P^850:=by
  obtain ⟨b,hb⟩:=(r.bill_budget n).exists
  have h:=(le_div_iff₀' (K_pos p)).mpr
    (le_of_add_le_of_nonneg_left hb (b.budget.nn _))
  refine (single_le_avg (fun i:Scales p=>r.bill_nn n (scale_pos i)) k).trans
    ((mul_le_mul_of_nonneg_left h (N_pos _).le).trans ?_)
  simp only [N,Scales,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  (have hp:=p.P_pos
   have kt:1≤K p:=by
     have ht:1≤1/θ p:=by rw [θ,one_div_one_div];exact one_le_pow₀ p.P0
     exact ht.trans (le_add_of_nonneg_left (one_div_pos.mpr (ρ_pos p)).le)
   have a:(steps p:ℝ)+1≤p.P^111:=by
     have e:=Nat.ceil_lt_add_one (pow_pos hp 110).le
     unfold steps
     linarith only [e,p.coefP (a:=110) (b:=111) (c:=3) (by decide) (by norm_num),one_le_pow₀ p.P0 (n:=110)]
   refine (mul_le_mul a (div_le_self (mul_nonneg (by norm_num) (δ_pos p).le) kt) (div_nonneg (mul_nonneg (by norm_num) (δ_pos p).le) (K_pos p).le) (by positivity)).trans ?_
   rw [δ,scaleAt]
   field_simp
   simpa only [pow_zero,mul_one] using p.coefP (a:=0) (b:=39) (c:=5) (by decide) (by norm_num))
end OAI.NumberTheory.RFS.Thermal.Frame
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
  (r:Frame D) (n:ℕ)
set_option maxRecDepth 16384 in
lemma Q_out {X} (bx:Boxed p X) {c} (hc:0<c) {z} (hz:z∉strip p) :
    r.Q n c 1 z (X z)=0:=by
  rcases outside hz with h|h
  · rw [bx.lo h,r.Q_low n hc (by linarith [M_pos p])]
  · rw [bx.hi h,r.Q_high n _ (by linarith [M_pos p])]
set_option maxRecDepth 16384 in
def model (k:ℕ):=train p (r.route_anti n (scale_pos k))
lemma model_box (k):Boxed p (r.model n k):=train_box ..
set_option maxRecDepth 16384 in
lemma model_in (k) {z} (hz:z∈strip p) :
    r.Q n (scale k) 1 z (r.model n k z)≤r.q n (scale k) z+4*δ p:=by
  rw [model,train_in _ _ hz]
  apply (r.Q_lip n _ _ _ (snap p z*δ p) _).trans
  rw [← q_route]
  have h:=r.q_lip n (scale_pos k) (snap p z*δ p) z
  rw [abs_sub_comm] at h
  linarith [snap_err p z]
set_option maxRecDepth 16384 in
lemma model_loss {k} (hk:k ≤ steps p) :
    r.loss n (r.model n k) (scale k) 1≤1/p.P^800:=by
  have hc:=scale_pos k
  have iq:IntegrableOn (r.q n (scale k)) (strip p) :=
    (r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc
  have ic:IntegrableOn (fun _=>4*δ p) (strip p) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [loss, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _=>r.Q_out n (r.model_box n k) hc)]
  apply (setIntegral_mono_on
    ((r.Q_sorts n hc one_pos).integrable _).integrableOn
    (iq.add ic) measurableSet_Icc (fun _ hz=>r.model_in n k hz)).trans
  rw [integral_add' iq ic,strip_const]
  change r.bill n _+_≤_
  refine (add_le_add_left (r.bill_small n ⟨k,Nat.lt_succ_of_le hk⟩) _).trans ?_
  (have hp:=p.P_pos;have h1:=p.divP (a:=850) (b:=800) (c:=2) (by decide) (by norm_num);have h2:=p.divP (a:=998) (b:=800) (c:=32) (by decide) (by norm_num);rw [show 4*M p*(4*δ p)=16/p.P^998 by rw [M,δ,scaleAt];field_simp;norm_num];simp only [div_eq_mul_inv] at h1 h2 ⊢;linarith only [h1,h2])
set_option maxRecDepth 16384 in
def sheared (k):=r.shear n (r.model n k)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1050000 in
lemma link {k} (hk:k+1 ≤ steps p) :
    error (r.ν none) (r.sheared n k) (r.sheared n (k+1))≤1/p.P^390:=by
  have ht:0<1/p.P^400:=by (have:=p.P_pos;positivity)
  refine (r.adjacent n _ _ (scale_pos (k+1)) ht).trans ?_
  rw [scale_succ]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (r.model_loss n (Nat.le_of_succ_le hk)) zero_le_two)
    (r.model_loss n hk)) (by positivity)) _).trans
  (have hp:=p.P_pos;have a:2/(1/p.P^400)*(2*(1/p.P^800)+1/p.P^800)=6/p.P^400:=(by field_simp;ring);rw [a,mul_one_div,←add_div];exact p.divP (by decide) (by norm_num))
set_option maxRecDepth 16384 in
lemma walk_links {k} (hk:k ≤ steps p) :
    error (r.ν none) (r.sheared n 0) (r.sheared n k)≤k*(1/p.P^390):=by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [Nat.cast_succ,add_one_mul]
    exact (error_triangle ..).trans (add_le_add (ih (Nat.le_of_succ_le hk)) (r.link n hk))
set_option maxRecDepth 16384 in
abbrev predictor:=r.model n (steps p)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1050000 in
lemma cohere :
    error (r.ν none) (r.model n 0) (r.predictor n)≤1/p.P^76:=by
  have tri:=(error_triangle ..).trans (add_le_add (r.shear_error n (r.model n 0))
    ((error_triangle ..).trans (add_le_add (r.walk_links n le_rfl)
      ((error_symm ..).trans_le (r.shear_error n (r.predictor n))))))
  exact tri.trans (by (have hp:=p.P_pos;have a:(steps p:ℝ)≤p.P^111:=(by have t:=Nat.ceil_lt_add_one (pow_pos hp 110).le;unfold steps;linarith only [t,p.coefP (a:=110) (b:=111) (c:=2) (by decide) (by norm_num),one_le_pow₀ p.P0 (n:=110)]);refine (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right a (by positivity)) le_rfl)).trans ?_;rw [M,θ];field_simp;ring_nf;linarith only [p.coefP (a:=201) (b:=203) (c:=5) (by decide) (by norm_num),one_le_pow₀ p.P0 (n:=201)]))
end OAI.NumberTheory.RFS.Thermal.Frame
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
  (r:Frame D) (n:ℕ) {c z:ℝ}
set_option maxRecDepth 16384 in
lemma premium_le (z) :
    (𝔼 i,r.premium (some i) z)≤r.call 1 z+2*θ p*M p:=by
  unfold premium
  rw [← E_run,call, ← r.E_const (2*θ p*M p), ← Read.add]
  refine r.E.mono fun w=>max_le ?_ (add_nonneg (le_max_right ..)
    (mul_pos (mul_pos two_pos (θ_pos p)) (M_pos p)).le)
  refine le_trans ?_ (add_le_add_left (le_max_left (D.switch 1 w - z) 0) _)
  rw [Input.switch]
  have:=θ_pos p
  linear_combination θ p*(D.X_bound w).2+θ p*(D.R_bound w).1 -
    D.X w*ρ_add_θ p
set_option maxRecDepth 16384 in
lemma voices_lip (hc:0<c) (x y) :
    |r.voices n c x - r.voices n c y| ≤ M p*(r.ν none).d1 x y:=by
  rw [voices,voices, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine (avg_le fun i=>r.P_lip n (some i) hc x y).trans_eq ?_
  simp only [← Finset.mul_expect,Val.d1_eq_sub,Finset.expect_sub_distrib,ν_avg]
set_option maxRecDepth 16384 in
lemma voices_cap (hc:0<c) (x) : |r.voices n c x| ≤ M p:=by
  have h:=r.voices_lip n hc x ⊥
  rw [voices_bot,sub_zero,Val.d1_of_ge _ bot_le,ν_bot,sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))
set_option maxRecDepth 16384 in
lemma root_cap (hc:0<c) (x) : |r.P n none c x| ≤ M p :=
  (r.P_bound n none hc x).trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))
set_option maxRecDepth 16384 in
lemma charge_le (hc:0<c) (hz:z∈strip p) (x) :
    r.h x≤c*(r.Q n c 1 z x+3*M p):=by
  rw [← div_le_iff₀' hc,Q,H,one_mul,one_mul]
  have h:=(mul_le_mul_of_nonneg_right hz.1 (r.ν_nn none x)).trans'
    (mul_le_mul_of_nonpos_left (r.ν_root_le x) (neg_nonpos.mpr (mul_pos two_pos (M_pos p)).le))
  have:=ρ_pos p
  have:=θ_pos p
  linear_combination ρ p*(abs_le.mp (r.voices_cap n hc x)).2 +
    θ p*(abs_le.mp (r.root_cap n hc x)).2+h+r.call_nn 1 z+M p*ρ_add_θ p
variable [Nonempty ι]
set_option maxRecDepth 16384 in
lemma transfer (hc:0<c) (hz:z∈strip p) (x y) :
    r.penalty n z y ≤
      r.Q n 1 1 z x+4*θ p*M p+3*M p*(r.ν none).d1 x y +
      (N ι/ρ p*c)*(r.Q n c 1 z y+3*M p):=by
  have err:z*(r.ν none y - r.ν none x)≤2*M p*(r.ν none).d1 x y:=by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul (abs_le.mpr hz) ((r.ν none).abs_sub_le_d1 x y) (abs_nonneg _)
      (mul_pos two_pos (M_pos p)).le
  rw [penalty_eq,Q,H,div_one,one_mul,one_mul]
  have:=N_pos ι
  have:=ρ_pos p
  have:=θ_pos p
  linear_combination err+r.h_nn x +
    (N ι/ρ p)*r.charge_le n hc hz y+r.premium_le z +
    (abs_le.mp (r.voices_lip n one_pos x y)).2 +
    θ p*(abs_le.mp (r.voices_cap n one_pos x)).1 +
    θ p*(abs_le.mp (r.root_cap n one_pos x)).2 +
    r.voices n 1 x*ρ_add_θ p
set_option maxRecDepth 16384 in
private def pad (p:Param) (c:ℝ):=(strip p).indicator (fun _=>c)
omit [FlagTheory] in
set_option maxRecDepth 16384 in
private lemma int_pad (p:Param) (c):Integrable (pad p c) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
omit [FlagTheory] in
set_option maxRecDepth 16384 in
private lemma pad_eq (p:Param) (c):(∫ z,pad p c z)=4*M p*c:=by
  rw [pad,integral_indicator measurableSet_Icc,strip_const]
set_option maxRecDepth 16384 in
lemma transfer_track (hc:0<c) (X) {Y} (b:Boxed p Y) :
    (∫ z,r.penalty n z (Y z)) ≤
      r.loss n X 1 1+4*M p*(4*θ p*M p)+3*M p*error (r.ν none) X Y +
      (N ι/ρ p*c)*(r.loss n Y c 1+4*M p*(3*M p)):=by
  have x:=(r.Q_sorts n one_pos one_pos).integrable X
  have y:=(r.Q_sorts n hc one_pos).integrable Y
  have d:=(int_error (r.ν none) X Y).const_mul (3*M p)
  unfold loss error
  rw [← pad_eq, ← pad_eq, ← integral_add x (int_pad ..), ← integral_add y (int_pad ..),
    ← integral_const_mul, ← integral_add (x.fun_add (int_pad ..)) d, ← integral_const_mul,
    ← integral_add ((x.fun_add (int_pad ..)).fun_add d) ((y.fun_add (int_pad ..)).const_mul _)]
  refine integral_mono (r.int_penalty n Y) (((x.fun_add (int_pad ..)).fun_add d).fun_add
    ((y.fun_add (int_pad ..)).const_mul _)) ?_
  intro z
  by_cases hz:z∈strip p
  · simpa [pad,hz] using r.transfer n hc hz (X z) (Y z)
  · simp only [penalty_out _ _ b hz,Q_out _ _ b hc hz,pad,Set.indicator_of_notMem hz,add_zero,mul_zero]
    exact add_nonneg (r.Q_nn n one_pos one_pos ..)
      (mul_nonneg (by have:=M_pos p;positivity) ((r.ν none).d1_nonneg ..))
include r in
set_option maxRecDepth 16384 in
lemma tiny_scale:N ι*scale (steps p)≤1/p.P^100:=by
  have:=p.P_pos
  rw [← log_le_log_iff (mul_pos (N_pos ι) (scale_pos _)) (by positivity),
    log_mul (N_pos ι).ne' (scale_pos _).ne',one_div,log_inv,log_pow,
    scale,log_pow,one_div,log_inv,mul_neg, ← sub_eq_add_neg,sub_le_comm,sub_neg_eq_add]
  refine (add_le_add_left r.logN _).trans ?_
  (have hp:=p.P_pos;have e:p.P^110 ≤ steps p:=Nat.le_ceil _;have a:=mul_le_mul e Real.log_two_gt_d9.le (by norm_num) (Nat.cast_nonneg _);rw [p.logP_eq];push_cast;have z:=pow_le_pow_right₀ p.P0 (show 1≤105 by decide);rw [pow_one] at z;linarith only [a,z,p.LP,hp,p.coefP (a:=105) (b:=110) (c:=1000) (by decide) (by norm_num)])
set_option maxRecDepth 16384 in
lemma penalty_small :
    (∫ z,r.penalty n z (r.predictor n z))≤1/p.P^70:=by
  have h:=r.model_loss n (Nat.zero_le _)
  rw [scale_zero] at h
  have:=ρ_pos p
  have:=N_pos ι
  have:=M_pos p
  have:=scale_pos (steps p)
  have:=p.P_pos
  apply (r.transfer_track n (scale_pos (steps p)) (r.model n 0) (r.model_box n _)).trans
  rw [div_mul_eq_mul_div]
  apply (add_le_add (add_le_add (add_le_add_left h _)
    (mul_le_mul_of_nonneg_left (r.cohere n) (by positivity)))
    ((mul_le_mul_of_nonneg_left (add_le_add_left (r.model_loss n le_rfl) _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right r.tiny_scale (ρ_pos p).le) (by positivity)))).trans
  (have hp:=p.P_pos
   have h:1/2≤ρ p:=by
     have a:=p.divP (a:=80) (b:=0) (c:=2) (by decide) (by norm_num)
     rw [pow_zero,div_one] at a
     rw [ρ,θ]
     simp only [div_eq_mul_inv] at a ⊢
     linarith only [a]
   refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by norm_num) h) (by unfold M;positivity))).trans ?_
   rw [M,θ]
   field_simp
   ring_nf
   linarith only [one_le_pow₀ p.P0 (n:=100),pow_le_pow_right₀ p.P0 (show 100≤804 by decide),pow_le_pow_right₀ p.P0 (show 804≤824 by decide),pow_le_pow_right₀ p.P0 (show 824≤826 by decide),p.coefP (a:=826) (b:=830) (c:=60) (by decide) (by norm_num)])
set_option maxRecDepth 16384 in
lemma prediction :
    (𝔼 i,error (r.ν (some i)) (r.predictor n) (r.signal n i))≤1/p.P^30:=by
  have ht:0<1/p.P^34:=by (have:=p.P_pos;positivity)
  refine (r.error_mean n _ ht).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left (r.penalty_small n) (by positivity)) _).trans ?_)
  (have hp:=p.P_pos;field_simp;ring_nf;linarith only [one_le_pow₀ p.P0 (n:=2),p.coefP (a:=2) (b:=6) (c:=4) (by decide) (by norm_num)])
end OAI.NumberTheory.RFS.Thermal.Frame
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Filter
open scoped Topology
set_option maxRecDepth 16384 in
lemma Draw.isolate_fresh {L:Type*} [Lattice L] [BoundedOrder L] {ι:Type*} [Fintype ι]
    (d:Draw L ι) (total:d.mass ⊤ = 1)
    (cost:ℕ→Seg L→ℝ) (b:∀ n,Budget (cost n)) (cheap:∀ n,cost n ⊤ ≤ 1)
    {fresh:ℕ→Seg L→Prop} (f:∀ I, ∀ᶠ n in atTop,fresh n I)
    {e:ℝ} (pos:0<e) (small:e≤1) :
    ∃ I n,0<d.mass I∧fresh n I∧cost n I≤4*d.mass I ∧
      ∀ J≤I, ∀ i,d.post I i*d.mass J≤d.color i J+e*d.mass I:=by
  have lim I:∃ c,Tendsto (fun n=>cost n I) (Ultrafilter.of (atTop:Filter ℕ)) (𝓝 c) :=
    converges_bounded (.of_forall fun n =>
      ⟨(b n).nn _,((b n).mono le_top).trans (cheap n)⟩)
  choose c tend using lim
  have bc:Budget c:=by
    constructor
    · exact fun I=>ge_of_tendsto' (tend I) (fun n=>(b n).nn _)
    · intro I x h
      exact le_of_tendsto_of_tendsto' ((tend _).add (tend _)) (tend I) fun n=>(b n).split I h
  obtain ⟨I,m,h,t⟩:=d.isolate bc (le_of_tendsto' (tend _) cheap) total pos small
  have h':c I<4*d.mass I:=by linarith
  obtain ⟨n,hc,hf⟩:=(((tend I).eventually (ge_mem_nhds h')).and
    ((f I).filter_mono (Ultrafilter.of_le atTop))).exists
  exact ⟨I,n,m,hf,hc,t⟩
namespace Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
  (r:Frame D) (n:ℕ)
set_option maxRecDepth 16384 in
def mistakes (I) :=
  𝔼 i,localErr (r.ν (some i)) (r.predictor n) (r.signal n i) I
set_option maxRecDepth 16384 in
lemma mistakes_budget:Budget (r.mistakes n) where
  nn _:=avg_nn fun _=>localErr_nn ..
  split I _ h:=by
    rw [mistakes,mistakes,mistakes, ← Finset.expect_add_distrib]
    exact avg_le fun _=>(localErr_budget ..).split I h
variable [Nonempty ι]
set_option maxRecDepth 16384 in
lemma mistakes_top:r.mistakes n ⊤ ≤ 1/p.P^30:=by
  simp only [mistakes,localErr_top]
  exact r.prediction n
set_option maxRecDepth 16384 in
def cost (g:Seg r.Tan→ℝ) (I):=10*g I+p.P^20*r.mistakes n I
omit [Nonempty ι] in
set_option maxRecDepth 16384 in
lemma cost_budget {g} (h:Budget g):Budget (r.cost n g):=by
  have:=p.P_pos
  constructor
  · exact fun I=>add_nonneg (mul_nonneg (by norm_num) (h.nn _))
      (mul_nonneg (by positivity) ((r.mistakes_budget n).nn _))
  · intro I x hx
    unfold cost
    linear_combination 10*h.split I hx+p.P^20*(r.mistakes_budget n).split I hx
set_option maxRecDepth 16384 in
lemma cost_top {g} (cheap:g ⊤ ≤ 5*δ p):r.cost n g ⊤ ≤ 1:=by
  refine (add_le_add (mul_le_mul_of_nonneg_left cheap (by norm_num))
    (mul_le_mul_of_nonneg_left (r.mistakes_top n) (pow_pos p.P_pos _).le)).trans ?_
  (have hp:=p.P_pos;have h:=p.divP (a:=1000) (b:=0) (c:=100) (by decide) (by norm_num);have k:=p.divP (a:=10) (b:=0) (c:=2) (by decide) (by norm_num);have e:p.P^20*(1/p.P^30)=1/p.P^10:=(by field_simp);rw [e,δ,scaleAt];simp only [div_eq_mul_inv,pow_zero,inv_one] at h k ⊢; linarith only [h,k])
set_option maxRecDepth 16384 in
def draw:Draw r.Tan ι where
  color i I:=I.d (r.ν (some i))/N ι
  nn i I:=div_nonneg (I.d_nonneg (r.ν _).mono) (N_pos ι).le
  split i I _ h:=by rw [← add_div,I.d_split]
set_option maxRecDepth 16384 in
lemma mass (I):r.draw.mass I=I.d (r.ν none):=by
  change (∑ i,I.d (r.ν (some i))/N ι)=_
  rw [← Finset.sum_div, ← N_mul_avg,d_avg,mul_div_cancel_left₀ _ (N_pos ι).ne']
set_option maxRecDepth 16384 in
lemma draw_total:r.draw.mass ⊤ = 1:=by
  simp [mass,Seg.d,Seg.top_fst,Seg.top_snd]
set_option maxRecDepth 16384 in
def err (I) (i) :=
  localErr (r.ν none) (r.predictor n) (r.signal n i) I
set_option maxRecDepth 16384 in
lemma transfer_error {I} {t}
    (h:∀ J≤I, ∀ i,r.draw.post I i*r.draw.mass J≤r.draw.color i J+t) :
    (∑ i,r.draw.post I i*r.err n I i)≤r.mistakes n I+N ι*(4*M p*t):=by
  simp only [r.mass] at h
  refine (Finset.sum_le_sum fun i _=>localErr_change (r.ν none) I
    (r.model_box n (steps p)) (r.signal_box n i) (r.ν (some i)) (fun J s=>h J s i)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← N_mul_avg,
    mul_div_cancel_left₀ _ (N_pos ι).ne', ← N_mul_avg,Fintype.expect_const]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1050000 in
lemma window:∃ I n,0<r.draw.mass I∧r.Early n I ∧
    (∀ i,r.draw.post I i≤1/2) ∧
    (∑ i,r.draw.post I i*r.err n I i)≤1/p.P^19*r.draw.mass I:=by
  have hp:=p.P_pos
  have hn:1≤N ι:=by unfold N;exact_mod_cast Fintype.card_pos
  have:=N_pos ι
  have eplus:0<δ p/N ι:=div_pos (δ_pos p) this
  obtain ⟨g,b,q,guess⟩:=r.guess r.aux_small
  obtain ⟨I,n,m,f,c,t⟩:=r.draw.isolate_fresh r.draw_total _
    (fun n=>r.cost_budget n b) (fun n=>r.cost_top n q)
    r.eventually_early eplus (by (rw [δ,div_le_iff₀ this,one_mul];exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ p.P0)).trans (by simpa using hn)))
  unfold cost at c
  refine ⟨I,n,m,f,?_,?_⟩
  · intro i
    rw [Draw.post,div_le_iff₀ m]
    refine (guess I i).trans ?_
    linarith [mul_nonneg (pow_pos hp 20).le ((r.mistakes_budget n).nn I)]
  · apply (r.transfer_error n t).trans
    have e:r.mistakes n I≤4/p.P^20*r.draw.mass I:=by
      rw [div_mul_eq_mul_div,le_div_iff₀' (pow_pos hp _)]
      linarith [b.nn I]
    apply (add_le_add_left e _).trans
    rw [← mul_assoc (4*M p), ← mul_assoc (N ι), ← add_mul,mul_left_comm (N ι),
      mul_div_cancel₀ _ (N_pos ι).ne']
    exact mul_le_mul_of_nonneg_right (by (have hp:=p.P_pos;have h:=p.divP (a:=20) (b:=19) (c:=8) (by decide) (by norm_num);have k:=p.divP (a:=998) (b:=19) (c:=8) (by decide) (by norm_num);have e:4*M p*δ p=4/p.P^998:=(by unfold M δ scaleAt;field_simp);rw [e];simp only [div_eq_mul_inv] at h k ⊢; linarith only [h,k])) m.le
end Frame
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
set_option maxRecDepth 16384 in
private lemma two {ι:Type*} [Fintype ι] [Nonempty ι]
    (b x:ι→ℝ) (nn:∀ i,0≤b i) (total : ∑ i,b i=1) (small:∀ i,b i≤1/2)
    (pos:∀ i,0≤x i) {e} (he:0<e) (h : ∑ i,b i*x i≤e) :
    ∃ i j,i≠j∧x i≤3*e∧x j≤3*e:=by
  classical
  have get j:∃ i,i≠j∧x i≤3*e:=by
    by_contra! ht
    have g:∀ i,b i*(3*e) - (if i=j then b j*(3*e) else 0)≤b i*x i:=by
      intro i
      split
      · subst i;rw [sub_self];exact mul_nonneg (nn _) (pos _)
      · rename_i ne
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (ht i ne).le (nn i)
    have k:=(Finset.sum_le_sum fun i _=>g i).trans h
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,total,Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at k
    linarith [mul_le_mul_of_nonneg_right (small j) he.le]
  obtain ⟨j,_,hj⟩:=get (Classical.ofNonempty)
  obtain ⟨i,ne,hi⟩:=get j
  exact ⟨i,j,ne,hi,hj⟩
namespace Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators
universe u
variable {p:Param} {ι:Type} [Fintype ι] [FlagTheory.{u}] {L:Type u} [RankLat L]
  {D:Input p ι L}
  (r:Frame D) (n:ℕ)
set_option maxRecDepth 16384 in
lemma signal_fresh {I} (f:r.Early n I) (i j) :
    localErr (r.ν none) (r.signal n i) (r.signal n j) I =
      I.d (r.ν none)*d1 (D.probe (some i)) (D.probe (some j)):=by
  rw [← integral_dist_cut, ← integral_const_mul,localErr]
  simp_rw [dist_eq_d1]
  exact integral_congr_ae (Eventually.of_forall fun z=>f.d1 none
    (D.probe_lives (some i) z) (D.probe_lives (some j) z))
include r in
set_option maxRecDepth 16384 in
lemma collision [Nonempty ι] :
    ∃ i j,i≠j∧dist (D.probe (some i)) (D.probe (some j))≤1/p.P^6:=by
  obtain ⟨I,k,m,f,small,h⟩:=r.window
  have:=p.P_pos
  obtain ⟨i,j,ne,hi,hj⟩:=two _ (r.err k I) (r.draw.post_nn I) (r.draw.post_sum I m)
    small (fun i=>localErr_nn ..) (by positivity) h
  have e:d1 (D.probe (some i)) (D.probe (some j))≤6*(1/p.P^19):=by
    apply le_of_mul_le_mul_left _ m
    rw [mass, ← r.signal_fresh k f, ← r.mass I]
    apply (localErr_triangle _ _ (r.predictor k) _ _).trans
    rw [localErr_comm _ (r.signal k i)]
    exact (add_le_add hi hj).trans_eq (by ring)
  refine ⟨i,j,ne,(sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  apply (dist_sq_cap (D.probe_bound _) (D.probe_bound _)).trans
  rw [sub_neg_eq_add]
  apply (mul_le_mul_of_nonneg_left e (add_nonneg (M_pos p).le (M_pos p).le)).trans
  (unfold M;have h:=p.divP (a:=17) (b:=12) (c:=12) (by decide) (by norm_num);have h1:(p.P^2+p.P^2)*(6*(1/p.P^19))=12/p.P^17:=(by have:=p.P_pos;field_simp;norm_num);rw [h1,div_pow,one_pow,← pow_mul];exact h)
end Frame
end OAI.NumberTheory.RFS.Thermal
end
section
section
section
namespace OAI.NumberTheory.RFS.Thermal
universe u
set_option maxRecDepth 16384 in
lemma packing:Packing.{u} where
  collision D h:=(D.frame h).some.collision
end OAI.NumberTheory.RFS.Thermal
end
end
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux
open OAI.NumberTheory.RankCircuits NSA HX XTR
def Solver:Prop :=
  ∀ {G H:Scale} {κ:Sig G} {κ':Sig H} {C:HX G κ} {E:HX H κ'}
    {O:C.Obj} {P:Recipient E},NoPort O→Equipped O P→Output P
end Flux
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux
open OAI.NumberTheory.RankCircuits NSA HX Growth
open XTR
variable {G:Scale} {k:Sig G}
structure Template (C:HX G k) where
  N:NSA.Obj.{0}
  [testable:Testable N]
  emit {V:C.Obj}:(N→V.Sub)→N→V.Sub
  penalty {V:C.Obj}:(N→V.Sub)→G.R
  legal_emit:Legal (@emit)
  legal_penalty:Legal (@penalty)
  stack {I:NSA.Obj.{0}} [G.Small I] {X:I→C.Obj} (h:Legal X)
    {u:∀ i,N→(X i).Sub} (hu:Legal u)
    {Y:C.Obj} (α:(HX.Obj.Iso (((HX.Obj.pi (fun i=>X i)))) Y)) :
    let w:N→Y.Sub:=fun t=>α.hom.image (.pi (fun i=>u i t))
    (∀ t,emit w t=α.hom.image (.pi (fun i=>emit (u i) t))) ∧
      penalty w≤Scale.sum (fun i=>penalty (u i))
  lift (P:Recipient C):Output P →
    ∃ (V:C.Obj) (ok:V.Sub→Prop) (u:N→V.Sub),
      P V ok∧Legal u∧(∀ t,ok (emit u t))∧penalty u≤0
instance rinstd0fca094:rankInstanceType (@Template.testable) := @Template.testable
end OAI.NumberTheory.EllipticRank.Flux
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
structure Cut (E:Lab C) where
  val:∀ w,(E.V w).Sub
  legal:Legal val
namespace Cut
instance:CoeFun E.Cut (fun _=>∀ w,(E.V w).Sub):=⟨val⟩
instance:Law E.Cut ((internalSpace Dyn.{0}).hom C.zoneSpace):=Law.pull val
instance:AllLegal E.Cut:=⟨fun x=>x.legal⟩
lemma legal_mk:Legal (mk (E:=E)):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun I bR1 l _hl => ?_;have hx:=(bH0.reindex bR1);exact hx
lemma legal_val:Legal (val (E:=E)):=by
  refine legal_fun fun I x hx => ?_;exact hx
lemma eval_mk (x l) (w):mk (E:=E) x l w=x w:=rfl
lemma injective:Function.Injective (val (E:=E)):=by
  rintro ⟨⟩ ⟨⟩ rfl;rfl
instance:Min E.Cut:=⟨fun x y=>⟨fun w=>x w⊓y w,by exact fun I=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)) (Plot.app (Plot.app (legal_val J) (legal_auto y J)) a)⟩⟩
instance:Max E.Cut:=⟨fun x y=>⟨fun w=>x w⊔y w,by exact fun I=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)) (Plot.app (Plot.app (legal_val J) (legal_auto y J)) a)⟩⟩
instance:LE E.Cut:=⟨fun x y=>x.val≤y.val⟩
instance:LT E.Cut:=⟨fun x y=>x.val<y.val⟩
instance:Lattice E.Cut:=injective.lattice _ Iff.rfl Iff.rfl (fun _ _=>rfl) (fun _ _=>rfl)
lemma le_def (x y:E.Cut):x≤y ↔ ∀ w,x w≤y w := .rfl
@[simp] theorem sup_val (x y:E.Cut) (w):(x⊔y) w=x w⊔y w:=rfl
@[simp] theorem inf_val (x y:E.Cut) (w):(x⊓y) w=x w⊓y w:=rfl
lemma legal_sup:Legal (· ⊔ · : E.Cut→_→_):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r y hy => ?_
  change Plot (fun i=>(x (r i)⊔y i).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) ((hx.reindex r).reindex u)) a)) (Plot.app (Plot.app (legal_val J) (hy.reindex u)) a)
lemma legal_inf:Legal (· ⊓ · : E.Cut→_→_):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r y hy => ?_
  change Plot (fun i=>(x (r i)⊓y i).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) ((hx.reindex r).reindex u)) a)) (Plot.app (Plot.app (legal_val J) (hy.reindex u)) a)
end Cut
structure Ray (E:Lab C) where
  val:∀ w,(E.V w).Flag
  legal:Legal val
namespace Ray
instance:CoeFun E.Ray (fun _=>∀ w,(E.V w).Flag):=⟨val⟩
instance:Law E.Ray ((internalSpace Dyn.{0}).hom (Flag.space C)):=Law.pull val
instance:AllLegal E.Ray:=⟨fun x=>x.legal⟩
lemma legal_mk:Legal (mk (E:=E)):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun I bR1 l _hl => ?_;have hx:=(bH0.reindex bR1);exact hx
lemma legal_val:Legal (val (E:=E)):=by
  refine legal_fun fun I x hx => ?_;exact hx
lemma eval_mk (x l) (w):mk (E:=E) x l w=x w:=rfl
lemma injective:Function.Injective (val (E:=E)):=by
  rintro ⟨⟩ ⟨⟩ rfl;rfl
instance:Min E.Ray:=⟨fun x y=>⟨fun w=>x w⊓y w,by exact fun I=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Flag.legal_inf J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)) (Plot.app (Plot.app (legal_val J) (legal_auto y J)) a)⟩⟩
instance:Max E.Ray:=⟨fun x y=>⟨fun w=>x w⊔y w,by exact fun I=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Flag.legal_sup J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)) (Plot.app (Plot.app (legal_val J) (legal_auto y J)) a)⟩⟩
instance:LE E.Ray:=⟨fun x y=>x.val≤y.val⟩
instance:LT E.Ray:=⟨fun x y=>x.val<y.val⟩
instance:Lattice E.Ray:=injective.lattice _ Iff.rfl Iff.rfl (fun _ _=>rfl) (fun _ _=>rfl)
lemma le_def (x y:E.Ray):x≤y ↔ ∀ w,x w≤y w := .rfl
@[simp] theorem sup_val (x y:E.Ray) (w):(x⊔y) w=x w⊔y w:=rfl
@[simp] theorem inf_val (x y:E.Ray) (w):(x⊓y) w=x w⊓y w:=rfl
lemma legal_sup:Legal (· ⊔ · : E.Ray→_→_):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r y hy => ?_
  change Plot (fun i=>(x (r i)⊔y i).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Flag.legal_sup J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) ((hx.reindex r).reindex u)) a)) (Plot.app (Plot.app (legal_val J) (hy.reindex u)) a)
lemma legal_inf:Legal (· ⊓ · : E.Ray→_→_):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r y hy => ?_
  change Plot (fun i=>(x (r i)⊓y i).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Flag.legal_inf J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) ((hx.reindex r).reindex u)) a)) (Plot.app (Plot.app (legal_val J) (hy.reindex u)) a)
end Ray
namespace Cut
instance:BoundedOrder E.Cut where
  bot:=⟨fun _=>⊥, by exact fun I=>plot_fun fun J r x a=>Plot.app (Sub.legal_bot J) (Plot.app (E.legal_V J) a)⟩
  top:=⟨fun _=>⊤, by exact fun I=>plot_fun fun J r x a=>Plot.app (Sub.legal_top J) (Plot.app (E.legal_V J) a)⟩
  bot_le _ _:=bot_le
  le_top _ _:=le_top
@[simp] theorem bot_val (w):(⊥ : E.Cut) w = ⊥ := rfl
@[simp] theorem top_val (w):(⊤ : E.Cut) w = ⊤ := rfl
instance:IsModularLattice E.Cut where
  sup_inf_le_assoc_of_le:=by intros x y z h w;exact sup_inf_le_assoc_of_le _ (h w)
def bit (x:E.Cut):E.Ray:=⟨fun w=>(x w).flag,by exact fun I=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Sub.legal_flag J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)⟩
end Cut
structure Curve (G:Scale) where
  run:(fixed ℝ)→(fixed ℝ)
  mono:Monotone run
  mod:∀ ⦃x⦄, G.Mod x→G.Mod (run x)
  legal:Legal run
namespace Curve
instance:CoeFun (Curve G) (fun _=>(fixed ℝ)→(fixed ℝ)):=⟨run⟩
instance:Law (Curve G) ((internalSpace Dyn.{0}).hom (internalSpace Dyn.{0})):=Law.pull run
instance:AllLegal (Curve G):=⟨fun f=>f.legal⟩
lemma legal_run:Legal (@run G):=by refine legal_fun fun I x hx => ?_;exact hx
lemma legal_mk:Legal (@mk G):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun _ bR2 bX2 bH2=>plot_fun fun I bR3 l _l => ?_;have hx:=(((bH0.reindex bR1).reindex bR2).reindex bR3);exact hx
end Curve
def const (E:Lab C) (a:(fixed ℝ)) (m:G.Mod a:=by assumption):E.Ray:=⟨fun w=>(E.V w).const a m,by exact fun I=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (legal_const J) (Plot.app (E.legal_V J) a_1)) (legal_auto a J)) (plot_proof fun i=>m)⟩
lemma legal_const:Legal (@const G κ C E):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r m hm => ?_
  change Plot (fun i=>(E.const (x (r i)) (m i)).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Obj.legal_const J) (Plot.app (E.legal_V J) a)) ((hx.reindex r).reindex u)) (plot_proof fun i=>m (u i))
namespace Ray
instance:Zero E.Ray:=⟨⟨fun _=>0,by exact fun I=>plot_fun fun J r x a=>Plot.app (Flag.legal_zero J) (Plot.app (E.legal_V J) a)⟩⟩
instance:Add E.Ray:=⟨fun X Y=>⟨fun w=>X w+Y w,by exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Flag.legal_add J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Plot.app (legal_val J) (legal_auto Y J)) a)⟩⟩
lemma legal_add:Legal (· + · : E.Ray→_→_):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r y hy => ?_
  change Plot (fun i=>(x (r i)+y i).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Flag.legal_add J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) ((hx.reindex r).reindex u)) a)) (Plot.app (Plot.app (legal_val J) (hy.reindex u)) a)
lemma zero_val (w):(0:E.Ray) w=0:=rfl
lemma add_val (X Y:E.Ray) (w):(X+Y) w=X w+Y w:=rfl
def cut (X:E.Ray) (t:(fixed ℝ)):E.Cut:=⟨fun w=>(X w).cut t,by exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (legal_auto t J)⟩
lemma legal_cut:Legal (@cut G κ C E):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r y hy => ?_
  change Plot (fun i=>(cut (x (r i)) (y i)).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) ((hx.reindex r).reindex u)) a)) (hy.reindex u)
def bend (X:E.Ray) (f:Curve G):E.Ray:=⟨fun w=>(X w).rescore f f.mono f.mod f.legal,by exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_rescore J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Curve.legal_run J) (legal_auto f J))) (plot_proof fun i=>f.mono)) (plot_proof fun i=>f.mod)) (plot_proof fun i=>f.legal)⟩
lemma legal_bend:Legal (@bend G κ C E):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r y hy => ?_
  change Plot (fun i=>(bend (x (r i)) (y i)).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_rescore J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) ((hx.reindex r).reindex u)) a)) (Plot.app (Curve.legal_run J) (hy.reindex u))) (plot_proof fun i=>(y (u i)).mono)) (plot_proof fun i=>(y (u i)).mod)) (plot_proof fun i=>(y (u i)).legal)
lemma bend_val (X:E.Ray) (f:Curve G) (w):bend X f w=(X w).rescore f f.mono f.mod f.legal:=rfl
def scale (X:E.Ray) (a:(fixed ℝ)) (m:G.Mod a:=by assumption):E.Ray:=⟨fun w=>(X w).scale a m,by exact fun I=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_scale J) (Plot.app (E.legal_V J) a_1)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a_1)) (legal_auto a J)) (plot_proof fun i=>m)⟩
lemma legal_scale:Legal (@scale G κ C E):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r y hy=>plot_fun fun K v m hm => ?_
  change Plot (fun i=>(scale (x (r (v i))) (y (v i)) (m i)).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_scale J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (((hx.reindex r).reindex v).reindex u)) a)) ((hy.reindex v).reindex u)) (plot_proof fun i=>m (u i))
def shift (X:E.Ray) (a:(fixed ℝ)) (m:G.Mod a:=by assumption):E.Ray:=⟨fun w=>(X w).shift a m,by exact fun I=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_shift J) (Plot.app (E.legal_V J) a_1)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a_1)) (legal_auto a J)) (plot_proof fun i=>m)⟩
lemma legal_shift:Legal (@shift G κ C E):=by
  refine legal_fun fun P x hx=>plot_fun fun Q r y hy=>plot_fun fun K v m hm => ?_
  change Plot (fun i=>(shift (x (r (v i))) (y (v i)) (m i)).val)
  exact plot_fun fun J u w a=>Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_shift J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (((hx.reindex r).reindex v).reindex u)) a)) ((hy.reindex v).reindex u)) (plot_proof fun i=>m (u i))
def d2 (X Y:E.Ray):=E.mean (fun w=>(X w).d (Y w)^2)
lemma legal_d2:Legal (@d2 G κ C E):=by unfold d2;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_mean E J_1) (plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (Plot.app (E.legal_V J_2) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.reindex a_1 r_1)) a_2)))
lemma stat_d2 (X Y:E.Ray) :
    E.Stat (d2 X Y) (fun w=>(X w).d (Y w)^2) :=
  E.stat_mean (l:=by exact fun I=>plot_fun fun J r x a=>Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Plot.app (legal_val J) (legal_auto Y J)) a))) _
def pair (X Y:E.Ray):=E.mean (fun w=>(X w).pair (Y w))
lemma legal_pair:Legal (@pair G κ C E):=by unfold pair;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_mean E J_1) (plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Flag.legal_pair J_2) (Plot.app (E.legal_V J_2) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.reindex a_1 r_1)) a_2))
lemma stat_pair (X Y:E.Ray) :
    E.Stat (pair X Y) (fun w=>(X w).pair (Y w)) :=
  E.stat_mean (l:=by exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Flag.legal_pair J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Plot.app (legal_val J) (legal_auto Y J)) a)) _
def overR (X Y:E.Ray):=E.mean (fun w=>(X w).over (Y w))
lemma legal_over:Legal (@overR G κ C E):=by unfold overR;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_mean E J_1) (plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Flag.legal_over J_2) (Plot.app (E.legal_V J_2) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.reindex a_1 r_1)) a_2))
lemma stat_over (X Y:E.Ray) :
    E.Stat (overR X Y) (fun w=>(X w).over (Y w)) :=
  E.stat_mean (l:=by exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Plot.app (Flag.legal_over J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Plot.app (legal_val J) (legal_auto Y J)) a)) _
def tr (X:E.Ray):=E.mean (fun w=>(X w).tr)
lemma legal_tr:Legal (@tr G κ C E):=by unfold tr;exact fun I=>plot_fun fun J r x a=>Plot.app (legal_mean E J) (plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Flag.legal_tr J_1) (Plot.app (E.legal_V J_1) a_1)) (Plot.app (Plot.app (legal_val J_1) (Plot.reindex a r)) a_1))
lemma stat_tr (X:E.Ray) :
    E.Stat (tr X) (fun w=>(X w).tr) :=
  E.stat_mean (l:=by exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (Flag.legal_tr J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) _
def tail2 (X Y:E.Ray) (a:G.R):=E.mean (fun w=>(X w).tail (Y w) a^2)
lemma stat_tail2 (X Y:E.Ray) (a:G.R) :
    E.Stat (tail2 X Y a) (fun w=>(X w).tail (Y w) a^2) :=
  E.stat_mean (l:=by exact fun I=>plot_fun fun J r x a_1=>Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_tail J) (Plot.app (E.legal_V J) a_1)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a_1)) (Plot.app (Plot.app (legal_val J) (legal_auto Y J)) a_1)) (legal_auto a J))) _
def energy (X:E.Ray):=X.pair X
lemma legal_energy:Legal (@energy G κ C E):=by unfold energy;exact fun I=>plot_fun fun J r x a=>Plot.app (Plot.app (legal_pair J) a) a
lemma stat_energy (X:E.Ray) :
    E.Stat X.energy (fun w=>(X w).pair (X w)):=stat_pair X X
end Ray
namespace Cut
def dim (x:E.Cut):=E.mean (fun w=>(x w).dim)
lemma legal_dim:Legal (@dim G κ C E):=by unfold dim;exact fun I=>plot_fun fun J r x a=>Plot.app (legal_mean E J) (plot_fun fun J_1 r x_1 a_1=>Plot.app (Plot.app (Sub.legal_dim J_1) (Plot.app (E.legal_V J_1) a_1)) (Plot.app (Plot.app (legal_val J_1) (Plot.reindex a r)) a_1))
lemma stat_dim (x:E.Cut) :
    E.Stat (dim x) (fun w=>(x w).dim) :=
  E.stat_mean (l:=by exact fun I=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Sub.legal_dim J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)) _
def leak (x y:E.Cut):=E.mean (fun w=>(x w).leak (y w))
lemma legal_leak:Legal (@leak G κ C E):=by unfold leak;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a_1=>Plot.app (legal_mean E J_1) (plot_fun fun J_2 r_1 x_2 a_2=>Plot.app (Plot.app (Plot.app (Sub.legal_leak J_2) (Plot.app (E.legal_V J_2) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.reindex (Plot.reindex a r) r_1)) a_2)) (Plot.app (Plot.app (legal_val J_2) (Plot.reindex a_1 r_1)) a_2))
lemma stat_leak (x y:E.Cut) :
    E.Stat (leak x y) (fun w=>(x w).leak (y w)) :=
  E.stat_mean (l:=by exact fun I=>plot_fun fun J r x_1 a=>Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (Plot.app (E.legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto x J)) a)) (Plot.app (Plot.app (legal_val J) (legal_auto y J)) a)) _
end Cut
lemma Cut.pilot_eq (x y:E.Cut) :
    E.Goal (x=y) (fun w=>x w=y w):=fun h=>Cut.injective (funext h)
lemma Ray.pilot_eq (x y:E.Ray) :
    E.Goal (x=y) (fun w=>x w=y w):=fun h=>Ray.injective (funext h)
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
section
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
def pairCount (u:Param):ℕ :=
  8*block u 29960
def sparseCount (u:Param):ℕ :=
  512*block u 29920
variable {E:Geo} {S:Finset Nat.Primes} {u:Param} {p q:Nat.Primes}
  {M:ℕ} {T:Twist E} {c:ℝ} {U:Pt}
  {K:Amb} [NumberField K]
set_option maxRecDepth 10000 in
private lemma gap (h:Game E S u p M T c q U) (ha:U∈Algebraic E) (g:AutC) :
    height E (U - T.twist g U)≤4:=by
  have:NeZero M:=⟨(p.property.pos.trans_le h.ple).ne'⟩
  have ht:height E (T.twist g U)=height E U:=by
    rw [Twist.twist,height_add_grid ((auto_mem_algebraic g).mpr ha)
      (mem_grid.mpr (h.killed g)),height_auto g ha]
  apply (height_sub_le ha ((T.twist_mem_algebraic g).mpr ha)).trans
  have hu:=h.tiny.trans (exp_le_one_iff.mpr (neg_nonpos.mpr u.P_pos.le))
  rw [ht]
  linarith only [hu]
set_option maxRecDepth 10000 in
lemma pairCount_le (u:Param):pairCount u ≤ stageDeg u:=by (have hx:=u.X_pos;have a:(firstDeg u:ℝ)=u.X^30000:=block_eq _ _;have b:(stageDeg u:ℝ)=8*u.X^30000:=(by rw [stageDeg,Nat.cast_mul,a,Nat.cast_ofNat]);have c1:(pairCount u:ℝ)=8*u.X^29960:=(by rw [pairCount,Nat.cast_mul,block_eq,Nat.cast_ofNat]);apply Nat.cast_le (α:=ℝ) |>.mp;rw [b,c1];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.X0 (by decide)) (by norm_num))
set_option maxRecDepth 10000 in
lemma pairCount_ratio (u:Param) :
    (pairCount u:ℝ)/stageDeg u=(u.X^40)⁻¹:=by (have hx:=u.X_pos;have a:(firstDeg u:ℝ)=u.X^30000:=block_eq _ _;have b:(stageDeg u:ℝ)=8*u.X^30000:=(by rw [stageDeg,Nat.cast_mul,a,Nat.cast_ofNat]);have c1:(pairCount u:ℝ)=8*u.X^29960:=(by rw [pairCount,Nat.cast_mul,block_eq,Nat.cast_ofNat]);rw [b,c1];field_simp)
variable {ι:Type} [Fintype ι] {t:ι→Pt}
private lemma logPowF (u:Param) (i:ℕ):Real.log (u.X^i)≤u.X^i - 1 :=
  Real.log_le_sub_one_of_pos (pow_pos u.X_pos i)
private lemma blockPosF (u:Param) (i:ℕ):0<block u i:=by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_zero,block_eq]
  exact pow_pos u.X_pos _
private lemma blockSparseR (u:Param) :
    pairCount u*(2*pairCount u)<sparseCount u*firstDeg u:=by
  have e:block u 29960*block u 29960=block u 29920*block u 30000:=by
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,block_eq,block_eq,block_eq,←pow_add,←pow_add]
  unfold pairCount sparseCount firstDeg
  calc
    _=128*(block u 29960*block u 29960):=by ring
    _<512*(block u 29960*block u 29960) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (blockPosF ..) (blockPosF ..))
    _=_:=by rw [e,mul_assoc]
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
private lemma pair_start (h:Game E S u p M T c q U) (r:Ready S u p T U K)
    (hi:Function.Injective t) (ht:∀ i,t i∈grid u.D) (hc:Fintype.card ι≤2) :
    ∃ f,Tight E K (pins (p:=p) T U 1 t) (pairCount u) (firstDeg u)
      (1e5*firstDeg u*u.X^20) f∧f≠0:=by
  have marks:=marks_pins r.defined 1 (good_not_dvd_D h.pgood u) r.grid hi ht
  refine sparse h.pgood marks ((pairCount_le u).trans h.stageDeg_le)
    h.cheap (blockPosF u 30000) (sparseCount u) ?_ ?_
  · grw [hc]
    exact blockSparseR u
  · grw [h.high,r.cost,r.deg,h.csmall]
    have d:(firstDeg u:ℝ)=u.X^30000:=block_eq _ _
    have m:(sparseCount u:ℝ)=512*u.X^29920:=by
      rw [sparseCount,Nat.cast_mul,Nat.cast_ofNat,block_eq]
    rw [d,m]
    have ub {i:ℕ} (e:i≤30020):u.X^i≤u.X^30020 :=
      pow_le_pow_right₀ u.X0 e
    have hp:u.P^230≤u.X^30020:=by
      rw [Param.P,←pow_mul]
      exact ub (by decide)
    have hq:u.P^104≤u.X^30020:=by
      rw [Param.P,←pow_mul]
      exact ub (by decide)
    have ha:u.L*u.X^30000≤u.X^30020:=by
      refine (mul_le_mul_of_nonneg_right u.LX (pow_pos u.X_pos _).le).trans ?_
      rw [←pow_succ']
      exact ub (by decide)
    have he:512*u.X^29920*(2*u.P)=1024*u.X^30020:=by
      rw [Param.P];ring
    rw [he]
    linarith only [hp,hq,ha,ub (i:=30000) (by decide),
      (show 1≤u.X^30020 from one_le_pow₀ u.X0),
      logPowF u 30000,
      Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
set_option maxRecDepth 10000 in
lemma pair_span (h:Game E S u p M T c q U) (r:Ready S u p T U K)
    (r':∀ g,Ready S u p T U (joinConj K g))
    (hi:Function.Injective t) (ht:∀ i,t i∈grid u.D) (hc:Fintype.card ι≤2) :
    ∃ g,TightSpan E (joinConj K g) (pins (p:=p) T U 1 t) (pairCount u) (stageDeg u)
      (1e6*stageDeg u*u.X^20):=by
  obtain ⟨f,hf,hne⟩:=pair_start h r hi ht hc
  let W:ℝ:=1e3*firstDeg u
  have hd:2≤firstDeg u:=by (have hx:=u.X_pos;have a:(firstDeg u:ℝ)=u.X^30000:=block_eq _ _;have b:(stageDeg u:ℝ)=8*u.X^30000:=(by rw [stageDeg,Nat.cast_mul,a,Nat.cast_ofNat]);have c1:(pairCount u:ℝ)=8*u.X^29960:=(by rw [pairCount,Nat.cast_mul,block_eq,Nat.cast_ofNat]);apply Nat.cast_le (α:=ℝ) |>.mp;rw [a,Nat.cast_ofNat];simpa only [pow_zero,mul_one] using u.coefX (a:=0) (b:=30000) (c:=2) (by decide) (by norm_num))
  have step:=span_moved h.cheap r.defined hf hne h.hard (gridField E u.D)
    (fun i=>grid_defined E u.D (ht i))
    (by grw [finrank_gridField_le];(have hx:=u.X_pos;have a:(firstDeg u:ℝ)=u.X^30000:=block_eq _ _;have b:(stageDeg u:ℝ)=8*u.X^30000:=(by rw [stageDeg,Nat.cast_mul,a,Nat.cast_ofNat]);have c1:(pairCount u:ℝ)=8*u.X^29960:=(by rw [pairCount,Nat.cast_mul,block_eq,Nat.cast_ofNat]);rw [a,Nat.cast_pow,u.D_real,Param.P,←pow_mul,←pow_mul,←pow_add,←pow_add];gcongr <;> first | exact u.X1 | norm_num [Param.B]))
    S h.good (W:=W) (by dsimp [W];positivity)
    (fun g=>by
      grw [(r' g).cost,gap h r.defined.algebraic g,h.logs]
      (have hx:=u.X_pos;have a:(firstDeg u:ℝ)=u.X^30000:=block_eq _ _;have b:(stageDeg u:ℝ)=8*u.X^30000:=(by rw [stageDeg,Nat.cast_mul,a,Nat.cast_ofNat]);have c1:(pairCount u:ℝ)=8*u.X^29960:=(by rw [pairCount,Nat.cast_mul,block_eq,Nat.cast_ofNat]);unfold W;push_cast;rw [a,Param.P,←pow_mul,show 100*230=23000 by decide];have h1:=pow_le_pow_right₀ u.X0 (show 1≤23000 by decide);rw [pow_one] at h1;linarith only [u.LX,h1,pow_le_pow_right₀ u.X0 (show 23000≤30000 by decide),one_le_pow₀ u.X0 (n:=30000)]))
    hd (6*firstDeg u) (by omega)
  rw [show 2*firstDeg u+6*firstDeg u=stageDeg u by unfold stageDeg;omega] at step
  obtain ⟨g,hg⟩:=step
  refine ⟨g,hg.mono ?_⟩
  grw [h.csmall]
  (have hx:=u.X_pos;have a:(firstDeg u:ℝ)=u.X^30000:=block_eq _ _;have b:(stageDeg u:ℝ)=8*u.X^30000:=(by rw [stageDeg,Nat.cast_mul,a,Nat.cast_ofNat]);have c1:(pairCount u:ℝ)=8*u.X^29960:=(by rw [pairCount,Nat.cast_mul,block_eq,Nat.cast_ofNat]);unfold W;push_cast;rw [a,b];have h1:=pow_le_pow_right₀ u.X0 (show 1≤20 by decide);rw [pow_one] at h1;linarith only [mul_le_mul_of_nonneg_right (u.LX.trans h1) (zero_le_one.trans (one_le_pow₀ u.X0 (n:=30000))),mul_le_mul_of_nonneg_right (one_le_pow₀ u.X0 (n:=20)) (zero_le_one.trans (one_le_pow₀ u.X0 (n:=30000))),one_le_pow₀ u.X0 (n:=30000)])
set_option maxRecDepth 10000 in
lemma Game.pair [Pads] (h:Game E S u p M T c q U) (r:Ready S u p T U K)
    (r':∀ g,Ready S u p T U (joinConj K g))
    (τ:Pt) (hτ:τ∈grid u.D) :
    ∃ (L:Amb) (_:NumberField L) (P:Pt),
      Fine E S u p T L P ∧
      height E P≤u.X^20 * √u.X ∧
      Often L (u.X^40)⁻¹ (fun e:Pad p=>E.rho (.fin e) (P - T.ctr e)<1) ∧
      Often L (u.X^40)⁻¹ (fun e:Pad p=>E.rho (.fin e) (P - T.ctr e - τ)<1):=by
  classical
  let A:Finset Pt:={0,τ}
  have ht (i:A):i.val∈grid u.D:=by
    rcases i with ⟨x,hx⟩
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (grid u.D).zero_mem
    · exact hτ
  have hc:Fintype.card A≤2:=by
    rw [Fintype.card_coe]
    exact (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨g,hg⟩:=pair_span h r r' Subtype.val_injective ht hc
  obtain ⟨L,_,P,hf,hh,ho⟩:=h.stage (r' g) (n:=1) u.D_pos
    (fun s _=>s.property.not_dvd_one)
    Subtype.val_injective ht (pairCount_le u)
    (by grw [hc];(have hx:=u.X_pos;have a:(firstDeg u:ℝ)=u.X^30000:=block_eq _ _;have b:(stageDeg u:ℝ)=8*u.X^30000:=(by rw [stageDeg,Nat.cast_mul,a,Nat.cast_ofNat]);have c1:(pairCount u:ℝ)=8*u.X^29960:=(by rw [pairCount,Nat.cast_mul,block_eq,Nat.cast_ofNat]);apply Nat.cast_le (α:=ℝ) |>.mp;push_cast;rw [b,c1];linarith only [u.coefX (a:=29960) (b:=30000) (c:=4) (by decide) (by norm_num),one_le_pow₀ u.X0 (n:=29960)]))
    (by exact one_le_pow₀ u.X0) (by exact pow_le_pow_right₀ u.X0 (by norm_num)) hg
  simp only [pairCount_ratio,one_smul] at ho
  refine ⟨L,inferInstance,P,hf,hh.trans ?_,?_,ho ⟨τ,by simp [A]⟩⟩
  · (have h1:Real.exp (-u.P)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.P_pos.le);have a:1e12 ≤ √u.X:=Real.le_sqrt_of_sq_le (by norm_num;linarith only [u.ubX]);push_cast;rw [one_pow,div_one];linarith only [h1,mul_le_mul_of_nonneg_left a (pow_pos u.X_pos 20).le,one_le_pow₀ u.X0 (n:=20)])
  · simpa only [sub_zero] using ho ⟨0,by simp [A]⟩
end Seed
end OAI.NumberTheory.RFS
end
end
end
section
section
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
variable {E:Geo} {S:Finset Nat.Primes} {u:Param} {p q:Nat.Primes}
  {M:ℕ} {T:Twist E} {c:ℝ} {U:Pt}
  {K:Amb} [NumberField K]
set_option maxRecDepth 10000 in
private lemma single_ratio (u:Param) :
    1 - (u.P^200)⁻¹≤((stageDeg u - 2:ℕ):ℝ)/stageDeg u:=by
  have:=stageDeg_min u
  rw [Nat.cast_sub (by omega),sub_div,div_self (Nat.cast_ne_zero.mpr (by omega))]
  gcongr
  (rw [← one_div,stageDeg,Nat.cast_mul,firstDeg,block_eq];have hx:=u.X_pos;apply (div_le_div_iff₀ (by positivity) (pow_pos u.P_pos _)).mpr;rw [Param.P,← pow_mul];push_cast;linarith only [pow_le_pow_right₀ u.X0 (show 20000≤30000 by decide),one_le_pow₀ u.X0 (n:=30000)])
set_option maxRecDepth 10000 in
private lemma Game.single [Pads] (h:Game E S u p M T c q U) (r:Ready S u p T U K) :
    ∃ (L:Amb) (_:NumberField L) (P:Pt),
      Fine E S u p T L P ∧
      height E P≤u.P^2/(u.D:ℝ)^2 ∧
      Often L (1 - (u.P^200)⁻¹) (fun e:Pad p =>
        ∃ τ∈grid u.D,E.rho (.fin e) (P - T.ctr e - τ)<1):=by
  let t (_:Unit):Pt:=0
  have hk:=Nat.sub_le (stageDeg u) 2
  obtain ⟨L,_,P,hf,hh,ho⟩:=h.stage r le_rfl
    (fun s hs=>good_not_dvd_D (h.good s hs) u)
    (t:=t) (fun _ _ _=>Subsingleton.elim ..) (fun _=>(grid u.D).zero_mem) hk
    (by simp only [Fintype.card_unit,one_mul];have:=stageDeg_min u;omega)
    (by exact u.P0) le_rfl
    ((h.cheap.trivial ..).mono (by
      grw [h.high,h.csmall]
      (have hp:=u.P_pos;have hd:(0:ℝ) ≤ stageDeg u:=(by positivity);have hk2:((stageDeg u-2:ℕ):ℝ) ≤ stageDeg u:=(by exact_mod_cast hk);linarith only [mul_le_mul_of_nonneg_right hk2 hp.le,mul_le_mul_of_nonneg_right u.LP hd,mul_nonneg hd hp.le])))
  refine ⟨L,inferInstance,P,hf,hh.trans ?_,(ho ()).imp (single_ratio u) ?_⟩
  · (have hp:=u.P_pos;have hd:=pow_pos (show (0:ℝ)<u.D by exact_mod_cast u.D_pos) 2
     have lg:Real.log ((u.D:ℝ)^2)≤u.P:=by
       have e:Real.log ((u.D:ℝ)^2)=u.g:=by rw [Param.g,Param.card_Γ,Nat.cast_pow]
       have hh:4e10*u.L≤u.P:=by
         have z:=u.coefLN (a:=1) (b:=2) (c:=4e10) (by decide) (by norm_num)
         rw [pow_one] at z
         exact z.trans (u.LpowP (by norm_num))
       rw [e,u.g_real]
       exact (mul_le_mul_of_nonneg_left u.hL (by norm_num)).trans hh
     have he:Real.exp (-u.P)≤1/(u.D:ℝ)^2:=by
       rw [Real.exp_neg,←one_div]
       exact one_div_le_one_div_of_le hd ((Real.log_le_iff_le_exp hd).mp lg)
     refine (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) zero_le_two).trans ?_
     rw [←add_div,←mul_div_assoc]
     apply div_le_div_of_nonneg_right _ hd.le
     have h2:=u.coefP (a:=1) (b:=2) (c:=3e9) (by decide) (by norm_num)
     rw [pow_one] at h2
     linarith only [h2,u.ubP])
  · intro e he
    exact near_grid h.pgood (by simpa only [t,sub_zero] using he)
set_option maxRecDepth 10000 in
lemma approx [Pads]:Approx:=by
  intro E S good
  filter_upwards [prepare E S good] with u hu p M T hin
  obtain ⟨_,_,_,_,_,h,r,r'⟩:=hu p M T hin
  exact ⟨h.single r,h.pair r r'⟩
end Seed
end OAI.NumberTheory.RFS
end
end
end
end
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
variable {p:Stage}
open Finset
open scoped Classical
abbrev Mask (p:Stage):=Node p→Prop
set_option maxRecDepth 4096 in
def shareCount (X:Mask p):ℝ:=Fintype.card {v:Share p // X v.1}
set_option maxRecDepth 4096 in
lemma shareCount_nonneg (X:Mask p):0 ≤ shareCount X:=Nat.cast_nonneg _
set_option maxRecDepth 4096 in
lemma shareCount_sum (X:Mask p) :
    shareCount X = ∑ x,yn (X x)*x.s.shares:=by
  rw [shareCount, ←sum_yn_card,Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  change (∑ _:Fin x.s.shares,yn (X x))=_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
@[simp] theorem shareCount_eq (x:Node p) :
    shareCount (· = x)=x.s.shares:=by
  rw [shareCount_sum,sum_eq_single x]
  · simp
  · intro y _ ne;simp [ne]
  · simp
set_option maxRecDepth 4096 in
lemma shareCount_large {X:Mask p} {x} (h:X x) :
    (x.s.shares:ℝ) ≤ shareCount X:=by
  rw [shareCount_sum]
  apply le_trans _ (single_le_sum (fun _ _=>mul_nonneg (yn_nonneg _) (Nat.cast_nonneg _))
    (mem_univ x))
  simp [h]
set_option maxRecDepth 4096 in
def Slot.house:Slot p→Bool:=Sum.elim (fun _=>true) (fun _=>false)
namespace Layer
variable (j:Layer p)
set_option maxRecDepth 4096 in
def roof (X:Mask p):Set (Slot p) :=
  {x | x.layer=j∧x.house=true∧X x.node}
set_option maxRecDepth 4096 in
def ground (u:Node p):Set (Slot p) :=
  {x | x.layer=j∧x.house=false∧x.node=u}
set_option maxRecDepth 4096 in
private lemma count {α:Type} [Fintype α] (s:Set α) :
    (Nat.card s:ℝ) = ∑ x,yn (x∈s):=by
  rw [sum_yn_card,Nat.card_eq_fintype_card]
set_option maxRecDepth 4096 in
lemma roof_card (X:Mask p) :
    (Nat.card (j.roof X):ℝ)=j.echo*shareCount X:=by
  rw [count,Fintype.sum_sum_type]
  simp only [roof,Set.mem_ofPred,Slot.layer,Slot.fork,Slot.node,Slot.house,Sum.elim_inl,Sum.elim_inr,
    Bool.false_eq_true,false_and,and_false,true_and,yn_false,sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type,Fintype.sum_sigma,sum_eq_single j]
  · simp [shareCount,sum_yn_card]
  · intro k _ ne;simp [ne]
  · simp
set_option maxRecDepth 4096 in
lemma ground_card (x) :
    (Nat.card (j.ground x):ℝ)=j.echo*p.copies:=by
  rw [count,Fintype.sum_sum_type]
  simp only [ground,Set.mem_ofPred,Slot.layer,Slot.fork,Slot.node,Slot.house,Sum.elim_inl,Sum.elim_inr,
    Bool.true_eq_false,false_and,and_false,true_and,yn_false,sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_sigma,sum_eq_single j]
  · have : ∑ y,yn (y=x)=1:=by
      rw [sum_eq_single x] <;> simp_all
    simp [this]
  · intro k _ ne;simp [ne]
  · simp
set_option maxRecDepth 4096 in
lemma width_ratio:j.width=p.dust*p.mesh/p.e.zmin*j.Q:=by
  rw [width,Q,W]
  field_simp [p.zPos.ne']
set_option maxRecDepth 4096 in
lemma manyPow (p:Stage) (n:ℕ):0≤p.e.s^n:=(pow_pos p.s_rule.1 n).le
set_option maxRecDepth 4096 in
lemma echo_ge:(1:ℝ)≤j.echo:=by exact_mod_cast NeZero.pos j.echo
set_option maxRecDepth 4096 in
lemma sharesMany (s:Shape p):1≤p.e.s^21000*(s.shares:ℝ):=by
  have a:=p.sReserve (by decide:21000<100000) (p.zmin_rule.trans p.copies_rule.1)
    (pow_pos s.P_pos 8) (by linarith only [pow_le_pow_left₀ s.P_pos.le s.P_rule.2 8])
  rw [div_mul_eq_mul_div,mul_div_assoc] at a
  exact a.trans (mul_le_mul_of_nonneg_left s.shares_rule.1 (manyPow p 21000))
set_option maxRecDepth 4096 in
lemma copiesMany:1≤p.e.s^21000*(j.echo*(p.copies:ℝ)):=by
  have a:=mul_le_mul_of_nonneg_left
    (p.zmin_rule.trans (p.copies_rule.1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) j.echo_ge)))
    (manyPow p 21000)
  apply le_trans _ a
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (pow_pos p.s_rule.1 _),one_mul]
  exact pow_le_pow_of_le_one p.s_rule.1.le p.s1 (by decide)
set_option maxRecDepth 4096 in
def attic (X:Mask p):Bobbin p where
  xs:=j.roof X
  cell:=j.booth
  same:=by
    rintro (y|y) ⟨e,h,_⟩
    · exact congrArg Layer.booth e
    · contradiction
  good:=j.booth_good
  zero:=j.paint_zero
  bound:=by change j.Q≤_;exact j.Qhi.trans (pow_le_pow_right₀ p.z1 (by decide))
  width _:=by
    change Close _ j.width (_*j.Q)
    rw [← j.width_ratio]
    exact (Close.refl j.widthPos.le).widen (pow_pos p.s_rule.1 _).le
  many:=by
    rintro ⟨x,_,_,h⟩
    rw [roof_card]
    exact (sharesMany x.node.s.toShape).trans (mul_le_mul_of_nonneg_left
      ((shareCount_large h).trans (le_mul_of_one_le_left (shareCount_nonneg _) j.echo_ge)) (pow_pos p.s_rule.1 _).le)
set_option maxRecDepth 4096 in
def hall (x:Node p):Bobbin p where
  xs:=j.ground x
  cell:=x.s.booth j x.grid
  same:=by
    intro y hy
    rcases y with _ | y
    · cases hy.2.1
    · rw [← hy.1,← hy.2.2]
      rfl
  good:=x.s.booth_good ..
  zero:=x.s.paint_zero
  bound:=by change x.s.level j≤_;exact (x.s.levelHi j).trans (pow_le_pow_right₀ p.z1 (by decide))
  width _:=by
    change Close _ (x.s.width j) (_*x.s.level j)
    rw [Shape.level,←mul_assoc,← j.width_ratio]
    exact x.s.width_close j
  many:=by
    intro
    rw [ground_card]
    exact j.copiesMany
end Layer
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {G:Scale} {x y:(fixed ℝ)} {a b:G.R}
def Shine (x:(fixed ℝ)) (a:G.R):=(AlmostEq G.v x a.val)
namespace Shine
lemma mod (hx:Shine x a):G.Mod x:=AlmostEq.grow (AlmostEq.symm hx) a.mod
lemma res_eq (hx:Shine x a):G.res x=a:=Scale.res_eq hx
lemma of_mod (hx:G.Mod x):Shine x (G.res x):=Scale.res_approx hx
lemma val (a:G.R):Shine a.val a:=AlmostEq.refl _
lemma two:Shine 2 (2:G.R):=AlmostEq.refl _
lemma add (hx:Shine x a) (hy:Shine y b):Shine (x+y) (a+b):=AlmostEq.add hx hy
lemma sub (hx:Shine x a) (hy:Shine y b):Shine (x-y) (a-b):=AlmostEq.sub hx hy
lemma mul (hx:Shine x a) (hy:Shine y b):Shine (x*y) (a*b):=by
  unfold Shine at *
  exact hx.mul hy (by (exact AlmostEq.grow (AlmostEq.symm hx) (Scale.R.mod a))) (by (exact AlmostEq.grow (AlmostEq.symm hy) (Scale.R.mod b)))
lemma div (hx:Shine x a) (hy:Shine y b) (hb:b≠0):Shine (x/y) (a/b):=by
  have h:¬G.Tiny y:=by
    intro p
    apply hb
    rw [← hy.res_eq]
    exact Scale.res_eq (z:=(0:G.R)) (AlmostEq.ofTiny p)
  rw [←hx.res_eq,←hy.res_eq,←Scale.res_div hx.mod hy.mod h]
  exact of_mod (by rw [div_eq_mul_inv];exact hx.mod.mul (Scale.mod_inv_of_nontiny h))
end Shine
end NSA
end RankCircuits
end NumberTheory
end OAI
end
