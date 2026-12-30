import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ShaFlags
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Sharp_Protocols_IField
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P037
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P040
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P041
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P042
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P043
import Mathlib.Algebra.Group.End
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Order
import Mathlib.Topology.Order.AtTopBotIxx
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
section
section
section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable {L:Type*} [RankLat L]
structure IsBasisLattice (D:Set L):Prop extends IsSublattice D where
  bot_mem:⊥ ∈ D
  top_mem:⊤ ∈ D
lemma isBasisLattice_univ:IsBasisLattice (univ:Set L) :=
  ⟨isSublattice_univ,trivial,trivial⟩
end OAI.NumberTheory.RFS
section
open OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable {L:Type*} [RankLat L]
lemma CompleteSublattice.rankIsBasisLattice (S:CompleteSublattice L) :
    IsBasisLattice (S:Set L) :=
  ⟨S.toSublattice.isSublattice,S.bot_mem,S.top_mem⟩
end
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable {L:Type*} [RankLat L]
namespace IsBasisLattice
variable {D E:Set L} (h:IsBasisLattice D)
include h
lemma inter (k:IsBasisLattice E):IsBasisLattice (D ∩ E) :=
  ⟨h.1.inter k.1,⟨h.bot_mem,k.bot_mem⟩,⟨h.top_mem,k.top_mem⟩⟩
lemma sup_mem ⦃a b:L⦄ (ha:a∈D) (hb:b∈D):a⊔b∈D :=
  h.supClosed ha hb
lemma inf_mem ⦃a b:L⦄ (ha:a∈D) (hb:b∈D):a⊓b∈D :=
  h.infClosed ha hb
lemma ofClosure:IsBasisLattice (closure D) where
  supClosed _ ha _ hb:=map_mem_closure₂ continuous_sup ha hb (fun _ a _ b=>h.sup_mem a b)
  infClosed _ ha _ hb:=map_mem_closure₂ continuous_inf ha hb (fun _ a _ b=>h.inf_mem a b)
  bot_mem:=subset_closure h.bot_mem
  top_mem:=subset_closure h.top_mem
def complete (h:IsBasisLattice D):CompleteSublattice L :=
  .rankOfClosed (closure D) h.ofClosure.bot_mem h.ofClosure.top_mem
    h.ofClosure.sup_mem h.ofClosure.inf_mem isClosed_closure
lemma subset_complete:D ⊆ h.complete:=subset_closure
lemma restrict (S:CompleteSublattice L):IsBasisLattice {x:S | (x:L)∈D} where
  supClosed _ ha _ hb:=h.sup_mem ha hb
  infClosed _ ha _ hb:=h.inf_mem ha hb
  bot_mem:=h.bot_mem
  top_mem:=h.top_mem
lemma dense:Dense {x:h.complete | (x:L)∈D} :=
  Subtype.dense_iff.mpr <| closure_mono (fun x hx=>⟨⟨x,h.subset_complete hx⟩,hx,rfl⟩)
end IsBasisLattice
end OAI.NumberTheory.RFS
end
end
end
end
noncomputable section
open MeasureTheory Filter Set Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat
open scoped ENNReal
namespace OAI.NumberTheory.RFS.FrameFlags
universe u
variable {L:Type u} [RankLat L]
lemma measurable_tail {f:ℝ→L} (h:Antitone f):Measurable (tailLen f) :=
  (len_mono.comp_antitone h).measurable.sub
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
lemma measurable_gap {f g:ℝ→L} (h:Antitone f) (k:Antitone g) :
    Measurable (fun t=>gap (f t) (g t)) :=
  (len_mono.comp_antitone h).measurable.sub
    (len_mono.comp_antitone (h.inf k)).measurable
lemma measurable_dist {f g:ℝ→L} (h:Antitone f) (k:Antitone g) :
    Measurable (fun t=>dist (f t) (g t)):=by
  simp_rw [dist_eq_d1,d1];exact (measurable_gap h k).add (measurable_gap k h)
structure First (L:Type u) [RankLat L] where
  atLevel:ℝ→L
  anti:Antitone atLevel
  left (t:ℝ):ContinuousWithinAt atLevel (Iic t) t
  int:Integrable (tailLen atLevel) volume
namespace First
lemma atLevel_ext {x y:First L} (h:x.atLevel=y.atLevel):x=y:=by
  cases x;cases y;cases h;rfl
instance:CoeFun (First L) (fun _=>ℝ→L):=⟨atLevel⟩
instance:Zero (First L):=⟨{
  atLevel t:=if t≤0 then ⊤ else ⊥
  anti:=by intro s t h;dsimp;split_ifs <;> first | exact le_top | exact bot_le | grind
  left t:=by
    refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt t 0 with h|h
    · filter_upwards [self_mem_nhdsWithin] with s (hs:s≤t)
      simp [h,hs.trans h]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s (hs:0<s)
      simp [h.not_ge,hs.not_ge]
  int:=by
    refine (integrable_zero _ _ _).congr (Eventually.of_forall fun t => ?_)
    simp only [tailLen];split <;> simp
}⟩
lemma zero_apply (t:ℝ):(0:First L) t=if t≤0 then ⊤ else ⊥ := rfl
lemma tail_abs (f:ℝ→L) (t:ℝ) :
    |tailLen f t| = dist (f t) ((0:First L) t):=by
  rw [tailLen,zero_apply]
  split
  · rw [dist_top,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
  · rw [dist_bot,sub_zero,abs_of_nonneg (len_nonneg _)]
instance:Lattice (First L) where
  __:=PartialOrder.lift atLevel (fun _ _=>First.atLevel_ext)
  inf x y :=
    { atLevel:=fun t=>x t⊓y t
      anti:=x.anti.inf y.anti
      left t:=(x.left t).inf (y.left t)
      int :=
        (x.int.abs.add y.int.abs).mono'
          (measurable_tail (x.anti.inf y.anti)).aestronglyMeasurable
          (Eventually.of_forall fun t=>by
            simp only [Real.norm_eq_abs,tail_abs,Pi.add_apply]
            simpa using dist_inf_le (x t) (y t) ((0:First L) t) ((0:First L) t)) }
  sup x y :=
    { atLevel:=fun t=>x t⊔y t
      anti:=x.anti.sup y.anti
      left t:=(x.left t).sup (y.left t)
      int :=
        (x.int.abs.add y.int.abs).mono'
          (measurable_tail (x.anti.sup y.anti)).aestronglyMeasurable
          (Eventually.of_forall fun t=>by
            simp only [Real.norm_eq_abs,tail_abs,Pi.add_apply]
            simpa using dist_sup_le (x t) (y t) ((0:First L) t) ((0:First L) t)) }
  inf_le_left _ _ _:=inf_le_left
  inf_le_right _ _ _:=inf_le_right
  le_inf _ _ _ h k t:=le_inf (h t) (k t)
  le_sup_left _ _ _:=le_sup_left
  le_sup_right _ _ _:=le_sup_right
  sup_le _ _ _ h k t:=sup_le (h t) (k t)
def trace (x:First L):ℝ := ∫ t,tailLen x t
@[simp] theorem trace_zero:trace (0:First L)=0:=by
  have:tailLen (0:First L)=fun _=>0:=by
    funext t;rw [tailLen,zero_apply];split <;> simp
  simp [trace,this]
lemma shift_trace (x:First L) (s:ℝ) :
    Integrable (tailLen (fun t=>x (t - s))) ∧
      (∫ t,tailLen (fun t=>x (t - s)) t)=trace x+total L*s:=by
  have e:tailLen (fun t=>x (t - s)) =
      fun t=>tailLen x (t - s)+Layers.ker (fun _=>total L) s t:=by
    funext t
    simp only [tailLen,Layers.ker,sub_nonpos]
    ring
  obtain ⟨h,k⟩:=Layers.ker_integral (continuous_const (y:=total L)) s
  rw [e]
  refine ⟨(x.int.comp_sub_right s).add h, ?_⟩
  rw [integral_add (x.int.comp_sub_right s) h,integral_sub_right_eq_self,k]
  simp [trace,mul_comm]
def slide (x:First L) (s:ℝ):First L where
  atLevel t:=x (t - s)
  anti:=fun _ _ h=>x.anti (by gcongr)
  left t :=
    (x.left (t-s)).comp (f:=fun t=>t - s) (s:=Iic t) (continuousWithinAt_id.sub continuousWithinAt_const)
      (fun u h=>show u - s≤t - s from sub_le_sub h le_rfl)
  int:=(shift_trace x s).1
def penalty (x y:First L):ℝ≥0∞ :=
  ∫⁻ t,ENNReal.ofReal (gap (x t) (y t))
lemma trace_mono:Monotone (trace (L:=L)) :=
  fun {x y} h=>integral_mono x.int y.int fun t =>
    sub_le_sub (len_mono (h t)) le_rfl
lemma penalty_of_le {x y:First L} (h:x≤y) :
    penalty y x=ENNReal.ofReal (trace y - trace x):=by
  rw [trace,trace, ← integral_sub y.int x.int]
  have e (t):tailLen y t - tailLen x t=gap (y t) (x t):=by
    rw [gap_of_ge (h t),tailLen,tailLen];ring
  have hi:Integrable (fun t=>tailLen y t - tailLen x t):=y.int.sub x.int
  rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun t=>by dsimp;rw [e];exact gap_nonneg ..)]
  simp_rw [penalty,e]
lemma penalty_zero {x y:First L}:penalty x y=0↔x≤y:=by
  rw [penalty,lintegral_eq_zero_iff (measurable_gap x.anti y.anti).ennreal_ofReal]
  simp only [EventuallyEq,Pi.zero_apply,ENNReal.ofReal_eq_zero,
    show ∀ a b:L,gap a b≤0↔gap a b=0 from
      fun _ _=>⟨fun h=>le_antisymm h (gap_nonneg ..),Eq.le⟩,gap_eq_zero]
  constructor
  · intro h t
    apply le_of_tendsto_of_tendsto_of_frequently (x.left t) (y.left t)
    intro hb
    obtain ⟨u,hu,hu'⟩:=mem_nhdsLE_iff_exists_Ioc_subset.mp hb
    obtain ⟨v,hv,huv,hvt⟩:=(Measure.dense_of_ae h).exists_between hu
    exact hu' ⟨huv,hvt.le⟩ hv
  · exact fun h=>Eventually.of_forall h
instance:ELat (First L) where
  eGap:=penalty
  move:=slide
  mass:=total L
  mass_nonneg:=total_nonneg L
  eGap_zero:=penalty_zero
  eGap_chain h k:=by
    rw [penalty_of_le h,penalty_of_le k,penalty_of_le (h.trans k),
      ← ENNReal.ofReal_add (sub_nonneg.mpr (trace_mono k)) (sub_nonneg.mpr (trace_mono h))]
    congr 1;ring
  eGap_inf x y:=lintegral_congr fun _=>congrArg _ (gap_inf ..)
  eGap_sup x y:=lintegral_congr fun _=>congrArg _ (gap_sup ..)
  move_zero x:=by apply First.atLevel_ext;funext u;simp [slide]
  move_move x s t:=by apply First.atLevel_ext;funext u;simp [slide,sub_sub,add_comm t s]
  monotone_move x _ _ h t:=x.anti (sub_le_sub le_rfl h)
  eGap_move x y s :=
    lintegral_sub_right_eq_self (fun t=>ENNReal.ofReal (gap (x t) (y t))) s
  eGap_move_self x {s} h:=by
    have he:trace (slide x s)=trace x+total L*s:=(shift_trace x s).2
    rw [penalty_of_le (show x ≤ slide x s from fun t=>x.anti (sub_le_self t h)),he]
    congr 1;ring
lemma move_apply (x:First L) (s t):move x s t=x (t-s):=rfl
lemma eGap_eq (x y:First L) :
    eGap x y = ∫⁻ t,ENNReal.ofReal (gap (x t) (y t)):=rfl
lemma eGap_toReal {x y:First L} (h:x≤y) :
    (eGap y x).toReal=y.trace - x.trace:=by
  change (penalty y x).toReal=_
  rw [penalty_of_le h,ENNReal.toReal_ofReal (sub_nonneg.mpr (trace_mono h))]
lemma of_isFil_int {f:ℝ→L} (h:IsFil f):Integrable (tailLen f) :=
  h.tail.mono (measurable_tail h.anti).aestronglyMeasurable
    (Eventually.of_forall fun t=>by
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<1 + |t| by positivity)]
      exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))
end First
end OAI.NumberTheory.RFS.FrameFlags
end
noncomputable section
open MeasureTheory Filter Set Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat
open scoped ENNReal
namespace OAI.NumberTheory.RFS.FrameFlags
universe u
variable {L:Type u} [RankLat L]
private lemma regularize (f:ℝ→L) {D:Set ℝ}
    (hd:∀ᵐ t ∂volume,t∈D) (hf:AntitoneOn f D) :
    ∃ g,Antitone g∧(∀ t,ContinuousWithinAt g (Iic t) t)∧f =ᵐ[volume] g:=by
  let g (t:ℝ) := ⨅ s∈D, ⨅ (_:s<t),f s
  have hs {s t} (hd:s∈D) (hst:s<t):g t≤f s :=
    iInf_le_of_le s (iInf_le_of_le hd (iInf_le _ hst))
  have hg:Antitone g :=
    fun _ _ h=>le_iInf fun _=>le_iInf fun hd=>le_iInf fun hst=>hs hd (hst.trans_le h)
  refine ⟨g,hg,?_,?_⟩
  · intro t
    rw [← continuousWithinAt_Iio_iff_Iic,ContinuousWithinAt, ← map_coe_Iio_atTop,
      tendsto_map'_iff]
    refine tendsto_atTop_isGLB (fun _ _ h=>hg h) ⟨?_, ?_⟩
    · rintro _ ⟨⟨s,hst⟩,rfl⟩;exact hg (le_of_lt hst)
    · intro b hb
      refine le_iInf fun s=>le_iInf fun hd=>le_iInf fun hst => ?_
      obtain ⟨u,hu,hut⟩:=exists_between hst
      exact (hb ⟨⟨u,hut⟩,rfl⟩).trans (hs hd hu)
  · have hae:∀ᵐ t ∂volume,ContinuousAt (fun s=>len (g s)) t :=
      (len_mono.comp_antitone hg).countable_not_continuousAt.measure_zero volume
    filter_upwards [hd,hae] with t ht hc
    have le:f t≤g t:=le_iInf fun _=>le_iInf fun hd=>le_iInf fun hst=>hf hd ht hst.le
    refine eq_of_len_eq le (le_antisymm (len_mono le) ?_)
    exact le_of_tendsto (hc.continuousWithinAt (s:=Ioi t))
      (eventually_nhdsWithin_of_forall fun _ h=>len_mono (hs ht h))
private def delta (f g:ℝ→L):ℝ≥0∞ := ∫⁻ t,edist (f t) (g t)
namespace First
private lemma measurable_ed {f g:ℝ→L} (hf:Antitone f) (hg:Antitone g) :
    Measurable (fun t=>edist (f t) (g t)):=by
  simp_rw [edist_dist]
  exact (measurable_dist hf hg).ennreal_ofReal
private lemma delta_eq (x y:First L):eD1 x y=delta x y:=by
  rw [eD1,eGap_eq,eGap_eq,
      ← lintegral_add_left (measurable_gap x.anti y.anti).ennreal_ofReal]
  exact lintegral_congr fun _=>by
    rw [edist_dist,dist_eq_d1,d1,ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..)]
private lemma of_delta_lt (x:First L) {g:ℝ→L}
    (hg:Antitone g) (h:delta x g < ⊤):Integrable (tailLen g):=by
  have hi:Integrable (fun t=>dist (x t) (g t)):=by
    refine ⟨(measurable_dist x.anti hg).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>dist_nonneg)).mpr ?_⟩
    simpa [delta,edist_dist] using h
  refine (hi.add x.int.abs).mono' (measurable_tail hg).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs,tail_abs,Pi.add_apply]
  rw [dist_comm (x t) (g t)]
  exact dist_triangle ..
lemma full1:Full1 (First L):=by
  intro x hx
  obtain ⟨r,hr,hr'⟩:=ENNReal.exists_pos_sum_of_countable (ε:=⊤) (by simp) ℕ
  simp_rw [delta_eq] at hx
  have he (n):∀ᶠ k:ℕ in atTop, ∀ l≥k,delta (x k) (x l)≤r n:=by
    obtain ⟨a,h⟩:=eventually_atTop_prod_self.mp
      ((ENNReal.tendsto_nhds_zero.mp hx) _ (ENNReal.coe_pos.mpr (hr n)))
    exact (eventually_ge_atTop a).mono fun k hk l hl=>h k l hk (hk.trans hl)
  obtain ⟨p,hp,hp'⟩:=extraction_forall_of_eventually he
  let f t:=limUnder atTop fun n=>x (p n) t
  have hae:∀ᵐ t ∂volume,Tendsto (fun n=>x (p n) t) atTop (𝓝 (f t)):=by
    let d (n:ℕ) (t:ℝ):=edist (x (p n) t) (x (p (n+1)) t)
    have hm (n):Measurable (d n):=measurable_ed (x _).anti (x _).anti
    have hi:∀ᵐ t ∂volume,(∑' n,d n t) < ⊤ := by
      apply ae_lt_top (Measurable.tsum hm)
      rw [lintegral_tsum (fun n=>(hm n).aemeasurable)]
      exact (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n =>
        hp' n _ (hp.monotone n.le_succ)) hr').ne
    filter_upwards [hi] with t ht
    have hc:CauchySeq (fun n=>x (p n) t) :=
      cauchySeq_of_edist_le_of_tsum_ne_top (fun n=>d n t) (fun _=>le_rfl) ht.ne
    obtain ⟨a,ha⟩:=cauchySeq_tendsto_of_complete hc
    unfold f
    rwa [ha.limUnder_eq]
  obtain ⟨g,hg,hleft,heq⟩:=regularize f (D:={t | Tendsto _ atTop (𝓝 (f t))}) hae
    (fun _ hs _ ht h=>le_of_tendsto_of_tendsto ht hs
      (Eventually.of_forall fun n=>(x (p n)).anti h))
  have ht:Tendsto (fun n=>delta (x n) g) atTop (𝓝 0):=by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨a,h⟩:=eventually_atTop_prod_self.mp (ENNReal.tendsto_nhds_zero.mp hx ε hε)
    filter_upwards [eventually_ge_atTop a] with n hn
    calc delta (x n) g = ∫⁻ t,liminf (fun k=>edist (x n t) (x (p k) t)) atTop:=by
          apply lintegral_congr_ae
          filter_upwards [hae,heq] with t ht heq
          rw [heq] at ht
          exact (tendsto_const_nhds.edist ht).liminf_eq.symm
      _≤liminf (fun k=>delta (x n) (x (p k))) atTop :=
        lintegral_liminf_le (fun k=>measurable_ed (x n).anti (x (p k)).anti)
      _≤ε:=liminf_le_of_frequently_le
        ((eventually_ge_atTop a).mono fun k hk=>h _ _ hn (hk.trans (hp.id_le _))).frequently
  obtain ⟨n,hn⟩:=(ht.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ⊤ by simp))).exists
  refine ⟨⟨g,hg,hleft,of_delta_lt (x n) hg hn⟩, ?_⟩
  simp_rw [delta_eq];exact ht
instance [ExtendedAPI.{u}]:Full (First L):=full_of_full1 full1
end First
end OAI.NumberTheory.RFS.FrameFlags
end
noncomputable section
open MeasureTheory Filter Set Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat
open scoped ENNReal
namespace OAI.NumberTheory.RFS.FrameFlags
universe u
variable {L:Type u} [RankLat L]
namespace First
private lemma calls_zero (x:First L) {s:ℝ} (hs:0<s) :
    eCall x 0 s+eCall 0 x s =
     ∫⁻ t,if s < |t| then ENNReal.ofReal |tailLen x t| else 0:=by
  have h:eCall x 0 s=eGap (move 0 (-s)) x:=by rw [eGap_move_left,neg_neg,eCall]
  rw [h,eCall,eGap_eq,eGap_eq,
    ← lintegral_add_left (measurable_gap (move (0:First L) (-s)).anti x.anti).ennreal_ofReal]
  apply lintegral_congr_ae
  have hae:∀ᵐ t ∂volume,t ≠ -s:=by
    simp [ae_iff]
  filter_upwards [hae] with t ht
  rw [tail_abs,move_apply,move_apply,zero_apply,zero_apply,zero_apply]
  simp only [sub_nonpos]
  rcases lt_or_ge t (-s) with h|h
  · have h':t ≤ s:=by linarith
    have h'':t≤0:=by linarith
    have hs:s < |t| := by rw [abs_of_nonpos h''];linarith
    rw [ite_eq_left h.le,ite_eq_left h',ite_eq_left h'',ite_eq_left hs,gap_of_le le_top,
      gap_of_ge le_top,dist_top]
    simp
  · rw [ite_eq_right (lt_of_le_of_ne h ht.symm).not_ge,gap_of_le bot_le]
    rcases le_or_gt t s with k|k
    · rw [ite_eq_left k,gap_of_le le_top,ite_eq_right (abs_le.mpr ⟨h,k⟩).not_gt]
      simp
    · rw [ite_eq_right k.not_ge,gap_of_ge bot_le,ite_eq_left (k.trans_le (le_abs_self _)),
        ite_eq_right (hs.trans k).not_ge,dist_bot]
      simp
lemma sq_zero (x:First L) :
    eD x 0^2=2 * ∫⁻ t,ENNReal.ofReal ‖|t| * tailLen x t‖ := by
  rw [sq_eD,eDsq]
  congr 1
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun _ h=>calls_zero x h),
    lintegral_lintegral_swap]
  · refine lintegral_congr fun t => ?_
    rw [show (fun s=>if s < |t| then ENNReal.ofReal |tailLen x t| else 0) =
        (Iio |t|).indicator (fun _=>ENNReal.ofReal |tailLen x t|) from by
          ext;simp [indicator],
      lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      inter_comm,Ioi_inter_Iio,setLIntegral_const,Real.volume_Ioo]
    rw [Real.norm_eq_abs,abs_mul,abs_abs,ENNReal.ofReal_mul (abs_nonneg _),sub_zero,
      mul_comm]
  · exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd.norm)
      (((measurable_tail x.anti).comp measurable_snd).norm.ennreal_ofReal)
      measurable_const).aemeasurable
lemma near_iff (x:First L):eD x 0 < ⊤ ↔ IsFil x:=by
  have hm:=(measurable_id.norm.mul (measurable_tail x.anti))
  have hpow:eD x 0 < ⊤ ↔ eD x 0^2 < ⊤ := by simp [ENNReal.pow_lt_top_iff]
  rw [hpow,sq_zero,ENNReal.mul_lt_top_iff, ← hasFiniteIntegral_iff_norm]
  constructor
  · intro h
    have hi:Integrable (fun t => |t| * tailLen x t):=by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rcases h with h | h | h
      · exact h.2
      · simp at h
      · rw [hasFiniteIntegral_iff_norm,h];simp
    exact ⟨x.anti,x.left,by simpa only [add_mul,one_mul] using! x.int.add hi⟩
  · intro h
    have hi:Integrable (fun t => |t| * tailLen x t):=by
      exact (h.tail.sub x.int).congr (Eventually.of_forall fun t=>by simp [add_mul])
    exact Or.inl ⟨by simp,hi.2⟩
end First
end OAI.NumberTheory.RFS.FrameFlags
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u
structure HasFlags (L:Type u) [RankLat L] where
  X:Type u
  [cone:BTCone X]
  cut:X→ℝ→L
  ind:L→X
  reads:ReadsCuts cut ind
class FlagTheory:Prop extends CutAPI.{u},DisplAPI.{u},ScoreAPI.{u} where
  has (L:Type u) [RankLat L]:Nonempty (HasFlags L)
class FTh (X:Type u):Prop where
  theory:FlagTheory.{u}
instance (X:Type u) [FlagTheory.{u}]:FTh X:=⟨inferInstance⟩
variable (L:Type u) [RankLat L] [FTh L]
lemma hasFlags_nonempty:Nonempty (HasFlags L) :=
  (FTh.theory L).has L
def F:Type u:=(hasFlags_nonempty L).some.X
local instance rinst4243fcca:rankInstanceType (@HasFlags.cone) := @HasFlags.cone
instance:Flags (F L):=(hasFlags_nonempty L).some.reads.toFlags
lemma rate_F:rate (F L)=total L:=by
  let:=FTh.theory L
  exact (total_obj (X:=F L)).symm
variable {L}
abbrev indic (U:L):F L:=ind U
end OAI.NumberTheory.RFS
end
noncomputable section
open MeasureTheory Filter Set Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat
open scoped ENNReal
namespace OAI.NumberTheory.RFS.FrameFlags
universe u
variable {L:Type u} [RankLat L]
namespace First
variable {s:ℝ}
lemma rescaleInt (hs:0<s) (x:First L) :
    Integrable (tailLen (fun t=>x (t/s))) ∧
      (∫ t,tailLen (fun t=>x (t/s)) t)=s*x.trace:=by
  have e:tailLen (fun t=>x (t/s))=fun t=>tailLen x (t/s):=by
    funext t
    simp [tailLen,div_le_iff₀ hs]
  rw [e]
  exact ⟨x.int.comp_div hs.ne',by
    rw [Measure.integral_comp_div,abs_of_pos hs,smul_eq_mul];rfl⟩
def scale (hs:0<s) (x:First L):First L where
  atLevel t:=x (t/s)
  anti:=fun _ _ h=>x.anti (by gcongr)
  left t:=(x.left _).comp (f:=fun u=>u/s) (s:=Iic t)
    (continuousWithinAt_id.div_const _)
    (fun u h=>show u/s≤t/s from div_le_div_of_nonneg_right h hs.le)
  int:=(rescaleInt hs x).1
lemma trace_scale (hs:0<s) (x:First L):(scale hs x).trace=s*x.trace :=
  (rescaleInt hs x).2
lemma scale_zero (hs:0<s):scale hs (0:First L)=0:=by
  apply First.atLevel_ext;funext t
  simp [scale,zero_apply,div_le_iff₀ hs]
private lemma eGap_trace (x y:First L) :
    eGap x y=ENNReal.ofReal (x.trace - (x⊓y).trace):=by
  rw [← eGap_inf]
  exact penalty_of_le inf_le_left
lemma eGap_scale (hs:0<s) (x y:First L) :
    eGap (scale hs x) (scale hs y)=ENNReal.ofReal s*eGap x y:=by
  rw [eGap_trace,show scale hs x⊓scale hs y=scale hs (x⊓y) from rfl,
    trace_scale,trace_scale, ← mul_sub,ENNReal.ofReal_mul hs.le,eGap_trace]
lemma eCall_scale (hs:0<s) (x y:First L) (a:ℝ) :
    eCall (scale hs x) (scale hs y) (s*a)=ENNReal.ofReal s*eCall x y a:=by
  have h:move (scale hs x) (s*a)=scale hs (move x a):=by
    apply First.atLevel_ext;funext t
    change x ((t-s*a)/s)=x (t/s - a)
    rw [sub_div,mul_div_cancel_left₀ _ hs.ne']
  rw [eCall,h,eGap_scale,eCall]
variable [ExtendedAPI.{u}]
private lemma eD_scale_le (hs:0<s) (x y:First L) :
    eD (scale hs x) (scale hs y)≤ENNReal.ofReal s*eD x y :=
  eD_le_of_calls hs (fun _ _=>(eCall_scale ..).le) (fun _ _=>(eCall_scale ..).le)
lemma eD_scale (hs:0<s) (x y:First L) :
    eD (scale hs x) (scale hs y)=ENNReal.ofReal s*eD x y:=by
  apply le_antisymm (eD_scale_le ..)
  have h:=eD_scale_le (inv_pos.mpr hs) (scale hs x) (scale hs y)
  have e (x:First L):scale (inv_pos.mpr hs) (scale hs x)=x:=by
    apply First.atLevel_ext;funext t
    change x (t/s⁻¹/s)=x t
    rw [div_inv_eq_mul,mul_div_cancel_right₀ _ hs.ne']
  rw [e,e] at h
  refine (mul_le_mul_right h (ENNReal.ofReal s)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le,mul_inv_cancel₀ hs.ne',
      ENNReal.ofReal_one,one_mul]
end First
abbrev Space (L:Type u) [RankLat L]:=Part (0:First L)
variable [ExtendedAPI.{u}]
namespace Space
private lemma trace_sub {x y:Space L} (h:x≤y) :
    len y - len x=y.val.trace - x.val.trace:=by
  rw [← First.eGap_toReal (Part.le_iff_val.mp h),Part.eGap_val,
    ENNReal.toReal_ofReal (gap_nonneg ..),gap_of_ge h]
lemma len_trace (x:Space L):len x=x.val.trace:=by
  have h:=trace_sub (inf_le_left (a:=x) (b:=0))
  have k:=trace_sub (inf_le_right (a:=x) (b:=0))
  conv_lhs at k=>lhs;rw [len_zero]
  conv_rhs at k=>lhs;rw [Part.val_zero,First.trace_zero]
  linarith
variable {s t:ℝ}
def posScale (hs:0<s) (x:Space L):Space L :=
  ⟨First.scale hs x.val,by
    have h:=First.eD_scale hs x.val 0
    rw [First.scale_zero] at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top x.near⟩
lemma posScale_zero (hs:0<s):posScale hs (0:Space L)=0:=by
  apply ELat.Raw.val_inj
  simp [posScale,First.scale_zero]
lemma posScale_one (x:Space L):posScale one_pos x=x:=by
  apply ELat.Raw.val_inj;apply First.atLevel_ext;funext u
  simp [posScale,First.scale]
lemma posScale_mul (hs:0<s) (ht:0<t) (x:Space L) :
    posScale (mul_pos hs ht) x=posScale hs (posScale ht x):=by
  apply ELat.Raw.val_inj;apply First.atLevel_ext;funext u
  simp [posScale,First.scale,div_div]
lemma dist_posScale (hs:0<s) (x y:Space L) :
    dist (posScale hs x) (posScale hs y)=s*dist x y:=by
  rw [dist_edist, ← Part.eD_val]
  change (eD (First.scale hs x.val) (First.scale hs y.val)).toReal=_
  rw [First.eD_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le,Part.eD_val, ← dist_edist]
lemma size_posScale (hs:0<s) (x:Space L) :
    size (posScale hs x)=s*size x:=by
  simpa only [size,posScale_zero] using dist_posScale hs x 0
open scoped unitInterval
private lemma chord_cut_le (x y:Space L) (a b:ℝ) (r:I) :
    x.val a⊓y.val b≤(Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y r).val ((1-r.val)*a+r.val*b):=by
  have h:=chord_mono (inf_le_left (a:=shift x (-a)) (b:=shift y (-b)))
    (inf_le_right (a:=shift x (-a)) (b:=shift y (-b))) r
  rw [chord_same,chord_shift,Part.le_iff_val,Part.val_inf,Part.val_shift,
    Part.val_shift,Part.val_shift] at h
  have h0:=h 0
  change x.val (0 - -a)⊓y.val (0 - -b) ≤
    (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y r).val (0 - ((1-r.val) * -a+r.val * -b)) at h0
  simpa only [mul_neg, ← neg_add,sub_neg_eq_add,zero_add] using h0
lemma posScale_chord (r:I) (hr:0<(r:ℝ)) (x:Space L) :
    posScale hr x=Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord 0 x r:=by
  apply eq_of_len_eq
  · rw [Part.le_iff_val]
    intro t
    have h:=chord_cut_le 0 x 0 (t/r) r
    rw [Part.val_zero,First.zero_apply,ite_eq_left le_rfl,top_inf_eq,
      mul_zero,zero_add,mul_div_cancel₀ _ hr.ne'] at h
    exact h
  · rw [len_chord,len_zero,mul_zero,zero_add,len_trace,len_trace]
    exact First.trace_scale hr _
def expand (s:ℝ) (x:Space L):Space L :=
  if hs:0<s then posScale hs x else 0
@[simp] theorem expand_zero (s:ℝ):expand s (0:Space L)=0:=by
  simp [expand,posScale_zero]
lemma expand_mul (hs:0 ≤ s) (ht:0≤t) (x:Space L) :
    expand (s*t) x=expand s (expand t x):=by
  rcases hs.eq_or_lt with rfl|hs
  · simp [expand]
  rcases ht.eq_or_lt with rfl|ht
  · simp [expand,hs,posScale_zero]
  simp [expand,hs,ht,mul_pos hs ht,posScale_mul]
lemma dist_expand_of_le (hs:0 ≤ s) (hst:s≤t) (x:Space L) :
    dist (expand s x) (expand t x) = |s - t| * size x:=by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
  rcases hst.eq_or_lt with rfl|hst
  · simp
  have ht:=hs.trans_lt hst
  rcases hs.eq_or_lt with rfl|hs
  · rw [dist_comm]
    simpa [expand,ht,size] using size_posScale ht x
  let r:I:=⟨s/t,(div_pos hs ht).le,(div_le_one ht).mpr hst.le⟩
  have hr:0<(r:ℝ):=div_pos hs ht
  have e:(r:ℝ)*t=s:=div_mul_cancel₀ s ht.ne'
  rw [← e,expand_mul hr.le ht.le]
  simp only [expand,hr,ht,dite_true]
  rw [posScale_chord,dist_chord_right,dist_comm 0]
  change _*size (posScale ht x)=_
  rw [size_posScale]
  ring
instance:BTCone (Space L) where
  toBT:=inferInstance
  dil:=expand
  dil_nonpos h _:=dite_eq_right h.not_gt
  dil_one x:=by simp [expand,posScale_one]
  dil_mul:=expand_mul
  dist_dil {t} ht x y:=by
    rcases ht.eq_or_lt with rfl|ht
    · simp [expand]
    · simp [expand,ht,dist_posScale]
  dist_dil_self {t s} ht hs x:=by
    rcases le_total t s with h|h
    · exact dist_expand_of_le ht h x
    rw [dist_comm,abs_sub_comm]
    exact dist_expand_of_le hs h x
  dil_mono t:=by
    intro x y h
    by_cases ht:0<t
    · rw [expand,expand,dite_eq_left ht,dite_eq_left ht,Part.le_iff_val]
      exact fun u=>Part.le_iff_val.mp h (u/t)
    · simp [expand,ht]
lemma dil_apply (hs:0<s) (x:Space L) (u:ℝ) :
    (dil s x).val u=x.val (u/s):=by
  change (expand s x).val u=_
  rw [expand,dite_eq_left hs]
  rfl
end Space
end OAI.NumberTheory.RFS.FrameFlags
end
noncomputable section
namespace OAI.NumberTheory.RFS.Arch
open MeasureTheory ProbabilityTheory Real Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped NNReal
variable {v:ℝ≥0}
lemma gaussian_set_le (hv:1≤v) (s:Set ℝ):gaussianReal 0 v s≤volume s:=by
  have hv':(1:ℝ)≤v:=by exact_mod_cast hv
  rw [gaussianReal_apply _ (zero_lt_one.trans_le hv).ne']
  refine le_trans (b := ∫⁻ _ in s,1) (lintegral_mono fun x => ?_) (by simp)
  rw [gaussianPDF,ENNReal.ofReal_le_one,gaussianPDFReal]
  refine OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ?_ (by positivity) (exp_le_one_iff.mpr ?_)
  · refine inv_le_one_of_one_le₀ (one_le_sqrt.mpr ?_)
    exact one_le_mul_of_one_le_of_one_le (by linarith [two_le_pi]) hv'
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
lemma gaussian_tail_diff (hv:1≤v) {a b:ℝ} (h:a≤b) :
    (gaussianReal 0 v).real (Set.Ici a) - (gaussianReal 0 v).real (Set.Ici b)≤b - a:=by
  rw [← measureReal_sdiff (Set.Ici_subset_Ici.mpr h) measurableSet_Ici,Set.Ici_sdiff_Ici]
  refine le_trans (b:=volume.real (Set.Ico a b))
    (ENNReal.toReal_mono (by simp) (gaussian_set_le hv _)) ?_
  rw [volume_real_Ico]
  exact max_le le_rfl (sub_nonneg.mpr h)
variable {X:Type*} [Flags X] [CutTheory X] {x y:X}
lemma gaussian_cut_lip (hv:1≤v) (hx:displ 0 x=gaussianReal 0 v) {a b:ℝ} (h:a≤b) :
    dist (cut x a) (cut x b)≤b - a:=by
  rw [dist_comm,dist_rank_of_le (antitone_cut x h), ← tail_displ, ← tail_displ,hx]
  exact gaussian_tail_diff hv h
lemma gaussian_cut_sq (hv:1≤v) (hx:displ 0 x=gaussianReal 0 v)
    (hy:displ 0 y=gaussianReal 0 v) (t:ℝ) :
    dist (cut x t) (cut y t)^2≤8*d1 x y:=by
  let d:=dist (cut x t) (cut y t)
  have hd:0≤d:=dist_nonneg
  have hh:d/4*(d/2)≤d1 x y:=by
    rw [← integral_dist_cut]
    refine le_trans (b := ∫ _ in Set.Icc t (t+d/4),d/2) ?_ ?_
    · simp [volume_real_Icc,show 0≤d/4 by positivity]
    refine le_trans ?_ (setIntegral_le_integral (s:=Set.Icc t (t+d/4))
      (integrable_dist_cut x y) (.of_forall fun _=>dist_nonneg))
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_dist_cut x y).integrableOn measurableSet_Icc
    intro u hu
    have h:=dist_triangle4 (cut x t) (cut x u) (cut y u) (cut y t)
    rw [dist_comm (cut y u)] at h
    linarith [gaussian_cut_lip hv hx hu.1,gaussian_cut_lip hv hy hu.1,hu.2]
  show d^2≤8*d1 x y
  linarith
lemma gaussian_cut_le (hv:1≤v) (hx:displ 0 x=gaussianReal 0 v)
    (hy:displ 0 y=gaussianReal 0 v) (hr:rate X=1)
    {ε:ℝ} (hε:0≤ε) (h:8*dist x y≤ε^2) (t:ℝ) :
    dist (cut x t) (cut y t)≤ε:=by
  apply le_of_sq_le_sq _ hε
  refine (gaussian_cut_sq hv hx hy t).trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans h)
  simpa [hr] using d1_le x y
end OAI.NumberTheory.RFS.Arch
end
noncomputable section
open MeasureTheory Filter
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {X:Type*} [Flags X] [CutTheory X] [ScoreTheory X]
lemma inf_le_cut_cadd (x y:X) (a b:ℝ) :
    cut x a⊓cut y b≤cut (cadd x y) (a+b):=by
  obtain ⟨S,hs,hx,hy⟩:=exists_maxFlat_pair x y
  obtain ⟨μ,h⟩:=hs.scores
  have hz:=hs.flat.cadd_mem hx hy
  have hu:=hs.cut_mem hx a
  have hv:=hs.cut_mem hy b
  apply (h.seen_le_iff hs (hs.patch.inf_mem hu hv) (hs.cut_mem hz _)).mp
  refine (h.seen_inf hu hv).subset.trans ?_
  refine ((h.seen_cut hx a).inter (h.seen_cut hy b)).subset.trans ?_
  refine EventuallySubset.trans ?_ (h.seen_cut hz _).superset
  filter_upwards [h.ae_cadd hx hy] with ω e
  exact fun hw=>(add_le_add hw.1 hw.2).trans_eq e.symm
lemma cut_cadd_le (x y:X) {s t:ℝ} (hst:s<t) :
    cut (cadd x y) t ≤ ⨆ a,cut x a⊓cut y (s - a):=by
  obtain ⟨S,hs,hx,hy⟩:=exists_maxFlat_pair x y
  obtain ⟨μ,h⟩:=hs.scores
  have hz:=hs.flat.cadd_mem hx hy
  let U a:=cut x a⊓cut y (s - a)
  let V := ⨆ a,U a
  have hu a:ind (U a)∈S:=hs.patch.inf_mem (hs.cut_mem hx a) (hs.cut_mem hy _)
  have hv:ind V∈S:=hs.lattice.iSup_mem (f:=U) hu
  have hr:∀ᵐ ω ∂μ, ∀ a:ℚ,(a:ℝ)≤ω x→s - a≤ω y→ω∈seen V:=by
    rw [ae_all_iff]
    intro a
    have repr:=(h.seen_inf (hs.cut_mem hx (a:ℝ)) (hs.cut_mem hy (s - a))).trans
      ((h.seen_cut hx _).inter (h.seen_cut hy _))
    filter_upwards [repr.superset.trans (h.seen_mono (hu _) hv (le_iSup U _))] with ω hω
    exact fun ha hb=>hω ⟨ha,hb⟩
  apply (h.seen_le_iff hs (hs.cut_mem hz t) hv).mp
  refine (h.seen_cut hz t).subset.trans ?_
  filter_upwards [hr,h.ae_cadd hx hy] with ω hr e
  intro (ht:t≤ω (cadd x y))
  obtain ⟨a,ha,hb⟩:=exists_rat_btwn (show s - ω y<ω x by linarith)
  exact hr a hb.le (by linarith)
omit [CutTheory X] [ScoreTheory X] in
lemma le_cut_of_forall_lt {x:X} {U:Obj X} {t:ℝ} (h:∀ s,s<t→U≤cut x s) :
    U≤cut x t :=
  ge_of_tendsto ((isFil_cut x).left t |>.mono Set.Iio_subset_Iic_self)
    (mem_of_superset self_mem_nhdsWithin h)
lemma cut_cadd (x y:X) (t:ℝ) :
    cut (cadd x y) t = ⨅ s<t, ⨆ a,cut x a⊓cut y (s - a):=by
  refine le_antisymm (le_iInf₂ fun s hs=>cut_cadd_le x y hs) ?_
  refine le_cut_of_forall_lt fun s hs=>iInf₂_le_of_le s hs <| iSup_le fun a => ?_
  simpa using inf_le_cut_cadd x y a (s - a)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped NNReal
universe u
variable {X:Type u} [Flags X] [FlagTheory.{u}]
lemma dist_sq_clip (x:X) (a b:ℝ):dist x (clip x a b)^2 =
    ∫ t,(max (min t b) a - t)^2 ∂displ 0 x:=by
  obtain ⟨S,h,hx,hy⟩:=exists_maxFlat_pair x (clip x a b)
  obtain ⟨μ,k⟩:=h.scores
  have ex:μ.map (fun ω↦ω x)=displ 0 x:=by simpa using k.map_eval hx
  have ey:μ.map (fun ω↦ω (clip x a b) - ω x)=displ x (clip x a b):=by
    simpa using k.map_diff hx hy
  rw [← displ_second (bt_tight _) (bt_tight _), ← ey, ← ex,
    integral_map (by fun_prop) (by fun_prop),
    integral_map (measurable_pi_apply x).aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  have hb:=h.anchor_mem b
  filter_upwards [k.ae_inf hx hb,k.ae_sup (h.inf_mem hx hb) (h.anchor_mem a),
    k.ae_anchor a,k.ae_anchor b] with ω h₁ h₂ h₃ h₄
  rw [clip,h₂,h₁,h₃,h₄]
omit [FlagTheory.{u}] in
private lemma clip_point {a:ℝ} (ha:0<a) (t:ℝ) :
    (max (min t a) (-a) - t)^2≤t^8/a^6:=by
  rcases le_total t (-a) with ht|ht
  · rw [max_eq_right (le_trans (min_le_left ..) ht)]
    rw [le_div_iff₀ (by positivity)]
    calc
      _≤(-t)^2*(-t)^6:=by gcongr <;> linarith
      _=_:=by ring
  rw [max_eq_left (le_min ht (by linarith))]
  rcases le_total t a with h|h
  · rw [min_eq_left h,sub_self]
    norm_num
    positivity
  · rw [min_eq_right h,show (a-t)^2=(t-a)^2 by ring,le_div_iff₀ (by positivity)]
    calc
      _≤t^2*t^6:=by gcongr;linarith
      _=_:=by ring
omit [FlagTheory.{u}] in
private lemma tail_point (x:ℝ) :
    x^8≤40320*(Real.exp x+Real.exp (-x)):=by
  have h (x:ℝ) (hx:0≤x):x^8≤40320*Real.exp x:=by
    have h:=Real.pow_div_factorial_le_exp x hx 8
    norm_num [Nat.factorial] at h
    linarith
  rcases le_total 0 x with hx|hx
  · linarith [h x hx,Real.exp_pos (-x)]
  · linarith [h (-x) (by linarith),Real.exp_pos x]
omit [FlagTheory.{u}] in
private lemma clip_bound (v:ℝ≥0) {a:ℝ} (ha:0<a) :
    ∫ t,(max (min t a) (-a) - t)^2 ∂gaussianReal 0 v ≤
      1e6*(v:ℝ)^4/a^6:=by
  rcases eq_or_ne v 0 with rfl|hv
  · simp [min_eq_left ha.le,max_eq_left (neg_nonpos.mpr ha.le)]
  have hv':0<(v:ℝ):=by exact_mod_cast pos_iff_ne_zero.mpr hv
  let r:=(Real.sqrt v)⁻¹
  have hr:(v:ℝ)*r^2=1:=by rw [inv_pow,Real.sq_sqrt hv'.le,mul_inv_cancel₀ hv'.ne']
  have hm (x:ℝ):(∫ t,Real.exp (x*t) ∂gaussianReal 0 v) =
      Real.exp (0*x+v*x^2/2):=congrFun mgf_fun_id_gaussianReal x
  refine le_trans (b := ∫ t,(v:ℝ)^4 *
      (40320*(Real.exp (r*t)+Real.exp (-r*t)))/a^6 ∂gaussianReal 0 v) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun _↦sq_nonneg _) ?_ ?_
    · exact ((((integrable_exp_mul_gaussianReal r).add
        (integrable_exp_mul_gaussianReal (-r))).const_mul _).const_mul _).div_const _
    · exact .of_forall fun t↦(clip_point ha t).trans
        (div_le_div_of_nonneg_right (by
          rw [neg_mul]
          refine le_trans (b:=(v:ℝ)^4*(r*t)^8) ?_
            (mul_le_mul_of_nonneg_left (tail_point _) (by positivity))
          rw [mul_pow, ← mul_assoc,show 8=2*4 from rfl,pow_mul r, ← mul_pow,
            hr,one_pow,one_mul]) (by positivity))
  · rw [integral_div,integral_const_mul,integral_const_mul,
      integral_add (integrable_exp_mul_gaussianReal r) (integrable_exp_mul_gaussianReal (-r)),
      hm,hm,neg_sq,hr,zero_mul,zero_mul,zero_add]
    have h:Real.exp (1/2)≤2:=by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      simpa [show (1:ℝ)-2⁻¹=1/2 by norm_num] using
        Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)
    rw [mul_comm (1e6:ℝ)]
    gcongr
    linarith
lemma gaussian_clip {x:X} {a:ℝ} {v:ℝ≥0}
    (h:displ 0 x=gaussianReal 0 v) (ha:0<a) :
    dist x (clip x (-a) a)^2≤1e6*(v:ℝ)^4/a^6:=by
  rw [dist_sq_clip,h]
  exact clip_bound _ ha
lemma gaussian_clip_weighted {x:X} {a c:ℝ} {v:ℝ≥0}
    (h:displ 0 x=ENNReal.ofReal c•gaussianReal 0 v)
    (hc:0≤c) (ha:0<a) :
    dist x (clip x (-a) a)^2≤c*(1e6*(v:ℝ)^4/a^6):=by
  rw [dist_sq_clip,h,integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (clip_bound _ ha) hc
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L M:Type*} [RankLat L] [RankLat M]
structure Push (c:ℝ) (f:L→M):Prop where
  nonneg:0≤c
  bot:f ⊥ = ⊥
  top:f ⊤ = ⊤
  gap_le (U V:L):gap (f U) (f V)≤c*gap U V
structure Grade (c:ℝ) (f:L→M):Prop where
  nonneg:0≤c
  top:f ⊤ = ⊤
  mono:Monotone f
  len_eq (U:L):len (f U)=c*len U
structure Embed (c:ℝ) (f:L→M):Prop extends Grade c f where
  inf (U V:L):f (U⊓V)=f U⊓f V
def push {X Y:Type*} [Flags X] [Flags Y] (f:Obj X→Obj Y) (x:X):Y :=
  assemble Y (fun t=>f (cut x t))
universe u v
abbrev pushF [FTh L] [FTh M] (f:L→M):F L→F M:=push f
structure RIso (L M:Type*) [RankLat L] [RankLat M] where
  toOrderIso:L ≃o M
  len_eq:∀ U,len (toOrderIso U)=len U
namespace RIso
instance:CoeFun (RIso L M) (fun _=>L→M):=⟨fun e=>e.toOrderIso⟩
lemma ext {f g:RIso L M} (h:∀ U,f U=g U):f=g:=by
  cases f
  cases g
  congr
  exact DFunLike.ext _ _ h
def refl (L:Type*) [RankLat L]:RIso L L :=
  ⟨OrderIso.refl L,fun _=>rfl⟩
def symm (e:RIso L M):RIso M L :=
  ⟨e.toOrderIso.symm,fun V=>(e.len_eq _).symm.trans
    (congrArg len (e.toOrderIso.apply_symm_apply V))⟩
def trans {N:Type*} [RankLat N] (e:RIso L M) (f:RIso M N):RIso L N :=
  ⟨e.toOrderIso.trans f.toOrderIso,fun U=>(f.len_eq _).trans (e.len_eq U)⟩
instance:Group (RIso L L) where
  one:=refl L
  mul e f:=f.trans e
  inv:=symm
  one_mul _:=ext fun _=>rfl
  mul_one _:=ext fun _=>rfl
  mul_assoc _ _ _:=ext fun _=>rfl
  inv_mul_cancel e:=ext e.toOrderIso.symm_apply_apply
end RIso
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval
variable {X:Type*} [Flags X] {x y:X}
def Simple (x:X):Prop:=(range (cut x)).Finite
def spread (f:Obj X→ℝ) (x:X):ℝ := ∫ t,layer f x t
lemma Simple.finite (h:Simple x):(range (cut x)).Finite:=h
@[simp] theorem simple_zero:Simple (0:X) :=
  (finite_singleton (⊤ : Obj X)).insert (⊥ : Obj X) |>.subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_zero];split <;> simp)
@[simp] theorem simple_ind (U:Obj X):Simple (ind U) :=
  ((finite_singleton U).insert ⊤ |>.insert ⊥).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_ind];split_ifs <;> simp)
lemma Simple.shift (h:Simple x) (a:ℝ):Simple (shift x a) :=
  h.finite.subset (by rintro _ ⟨t,rfl⟩;rw [cut_shift];exact mem_range_self _)
@[simp] theorem simple_anchor (a:ℝ):Simple (anchor a:X):=simple_zero.shift a
lemma Simple.dil (h:Simple x) (a:ℝ):Simple (dil a x):=by
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha];exact simple_zero
  · exact h.finite.subset (by rintro _ ⟨t,rfl⟩;rw [cut_dil ha];exact mem_range_self _)
variable [CutTheory X]
lemma Simple.inf (hx:Simple x) (hy:Simple y):Simple (x⊓y) :=
  (hx.finite.image2 (· ⊓ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_inf]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))
lemma Simple.sup (hx:Simple x) (hy:Simple y):Simple (x⊔y) :=
  (hx.finite.image2 (· ⊔ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_sup]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))
lemma Simple.top_mem (hx:Simple x):⊤ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_bot x) (.of_forall mem_range_self)
lemma Simple.bot_mem (hx:Simple x):⊥ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_top x) (.of_forall mem_range_self)
lemma Simple.capped (h:Simple x):Capped x:=by
  obtain ⟨a,ha⟩:=h.top_mem
  obtain ⟨b,hb⟩:=h.bot_mem
  exact ⟨a,b,anchor_le_iff.mpr ha,le_anchor_iff.mpr fun _ ht =>
    le_bot_iff.mp ((antitone_cut x ht.le).trans hb.le)⟩
def Simple.cutFunc (hx:Simple x):SimpleFunc ℝ (Obj X) :=
  ⟨cut x,fun _=>(measurable_cut x).measurableSet_eq_fun stronglyMeasurable_const,hx⟩
@[simp] theorem Simple.cutFunc_apply (hx:Simple x) (t:ℝ) :
    hx.cutFunc t=cut x t:=rfl
lemma Simple.integrableOn (hx:Simple x) (f:Obj X→ℝ) {a b:ℝ} :
    IntegrableOn (fun t=>f (cut x t)) (Ioc a b) volume :=
  (hx.cutFunc.map f).integrable_of_isFiniteMeasure
lemma Simple.integrable₂ (hx:Simple x) (hy:Simple y)
    {f:Obj X→Obj X→ℝ} (hb:f ⊥ ⊥ = 0) (ht:f ⊤ ⊤ = 0) :
    Integrable (fun t=>f (cut x t) (cut y t)):=by
  obtain ⟨a,b,l,h⟩:=hx.capped
  obtain ⟨c,d,m,k⟩:=hy.capped
  have i:IntegrableOn (fun t=>f (cut x t) (cut y t)) (Ioc (min a c) (max b d)) volume :=
    ((hx.cutFunc.pair hy.cutFunc).map (Function.uncurry f)).integrable_of_isFiniteMeasure
  apply i.integrable_of_forall_notMem_eq_zero
  intro t ht'
  rcases not_and_or.mp ht' with lt|gt
  · obtain ⟨lt₁,lt₂⟩:=le_min_iff.mp (not_lt.mp lt)
    rw [anchor_le_iff.mp ((anchor_mono lt₁).trans l),
      anchor_le_iff.mp ((anchor_mono lt₂).trans m),ht]
  · obtain ⟨gt₁,gt₂⟩:=max_lt_iff.mp (not_le.mp gt)
    rw [le_anchor_iff.mp h _ gt₁,le_anchor_iff.mp k _ gt₂,hb]
lemma Simple.integrable (hx:Simple x)
    {f:Obj X→ℝ} (hb:f ⊥ = 0) (ht:f ⊤ = 0) :
    Integrable (fun t=>f (cut x t)) :=
  hx.integrable₂ hx (f:=fun a _=>f a) hb ht
omit [CutTheory X] in
lemma layer_eq {f:Obj X→ℝ} (hb:f ⊥ = 0) (x:X) (t:ℝ) :
    layer f x t=f (cut x t) - f (cut 0 t):=by
  simp [layer,cut_zero,apply_ite f,hb]
lemma Simple.integrable_layer (hx:Simple x)
    {f:Obj X→ℝ} (hb:f ⊥ = 0):Integrable (layer f x):=by
  rw [funext (layer_eq hb x)]
  exact hx.integrable₂ simple_zero (f:=fun a b=>f a - f b) (sub_self _) (sub_self _)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {X:Type*} [Flags X]
def Lives (D:CompleteSublattice (Obj X)) (x:X):Prop :=
  ∀ t,cut x t∈D
variable {D E:CompleteSublattice (Obj X)} {x y:X}
lemma Lives.mono (h:D≤E) (hx:Lives D x):Lives E x :=
  fun t=>h (hx t)
lemma lives_ind {U:Obj X}:Lives D (ind U)↔U∈D:=by
  constructor
  · intro hx;simpa [cut_ind,not_le_of_gt (show (0:ℝ)<1 from zero_lt_one)] using hx 1
  · intro hx t;rw [cut_ind]
    split_ifs
    · exact D.top_mem
    · exact hx
    · exact D.bot_mem
lemma lives_zero (D:CompleteSublattice (Obj X)):Lives D (0:X):=by
  intro t
  rw [cut_zero];split
  · exact D.top_mem
  · exact D.bot_mem
lemma Lives.shift (hx:Lives D x) (s:ℝ):Lives D (shift x s):=by
  intro t
  rw [cut_shift]
  exact hx _
lemma lives_anchor (D:CompleteSublattice (Obj X)) (s:ℝ):Lives D (anchor s:X) :=
  (lives_zero D).shift s
lemma Lives.dil (hx:Lives D x) (s:ℝ):Lives D (dil s x):=by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h];exact lives_zero _
  intro t;rw [cut_dil h];exact hx _
variable [CutTheory X]
lemma Lives.inf (hx:Lives D x) (hy:Lives D y):Lives D (x⊓y):=by
  intro t;rw [cut_inf]
  exact D.inf_mem (hx t) (hy t)
lemma Lives.sup (hx:Lives D x) (hy:Lives D y):Lives D (x⊔y):=by
  intro t;rw [cut_sup]
  exact D.sup_mem (hx t) (hy t)
lemma lives_closed (D:CompleteSublattice (Obj X)):IsClosed {x:X | Lives D x} :=
  closed_supported D.rankIsClosed
variable [ScoreTheory X]
lemma Lives.cadd (hx:Lives D x) (hy:Lives D y):Lives D (cadd x y):=by
  intro t
  rw [cut_cadd]
  exact D.iInf_mem fun _=>D.iInf_mem fun _=>D.iSup_mem fun _=>D.inf_mem (hx _) (hy _)
lemma Lives.chord (hx:Lives D x) (hy:Lives D y) (t):Lives D (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t):=by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _)
universe u
variable [FlagTheory.{u}] {L:Type u} [RankLat L]
lemma lives_indic {D:CompleteSublattice L} {U:L}:Lives D (indic U)↔U∈D :=
  lives_ind
lemma lives_closed_F (D:CompleteSublattice L):IsClosed {x:F L | Lives D x} :=
  lives_closed (X:=F L) D
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Arch
open MeasureTheory ProbabilityTheory Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {a b ε s:ℝ}
private lemma int_le {f:ℝ→ℝ} (hi:Integrable f) (hab:a≤b)
    (hl:∀ t,t≤a→f t=0) (hr:∀ t,b<t→f t=0)
    (h:∀ t∈Set.Ioc a b,f t≤ε) :
    (∫ t,f t)≤(b-a)*ε:=by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Ioc a b)]
  · simpa [Real.volume_real_Ioc,hab] using
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) measurableSet_Ioc h
  · intro t ht
    rcases le_or_gt t a with hl'|hl'
    · exact hl t hl'
    · exact hr t (lt_of_not_ge (fun k=>ht ⟨hl',k⟩))
universe u
variable {X:Type u} [Flags X] [FlagTheory.{u}] {x y:X}
lemma dist_of_cuts (hab:a≤b) (hx:InCap a b x) (hy:InCap a b y)
    (h:∀ t∈Set.Ioc a b,dist (cut x t) (cut y t)≤ε) :
    dist x y ≤ √((b-a)*((b-a)*ε)):=by
  apply Real.le_sqrt_of_sq_le
  refine (dist_sq_cap hx hy).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab))
  rw [← integral_dist_cut]
  refine int_le (integrable_dist_cut x y) hab ?_ ?_ h
  · intro t ht;rw [hx.cut_top ht,hy.cut_top ht,dist_self]
  · intro t ht;rw [hx.cut_bot ht,hy.cut_bot ht,dist_self]
lemma dist_sq_of_leakage (hab:a≤b) (hx:InCap a b x) (hy:InCap a b y)
    (he:len x=len y) (hs:0 ≤ s)
    (h:∀ t,gap (cut x t) (cut y (t-s))≤ε) :
    dist x y^2≤(b-a)*(2*((b-a)*ε+rate X*s)):=by
  refine (dist_sq_cap hx hy).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab))
  rw [d1_eq,show gap y x=gap x y by rw [← sub_eq_zero,gap_sub_rev,he,sub_self], ← two_mul]
  refine mul_le_mul_of_nonneg_left ((gap_triangle x (shift y s) y).trans ?_) zero_le_two
  rw [gap_of_ge (le_shift _ hs),len_shift,add_sub_cancel_left]
  suffices gap x (shift y s)≤(b-a)*ε by gcongr
  rw [← integral_gap_cut]
  refine int_le (integrable_gap_cut ..) hab (fun t ht=>gap_of_le ?_)
    (fun t ht=>gap_of_le ?_) (fun t _=>by rw [cut_shift];exact h t)
  · rw [cut_shift,hy.cut_top ((sub_le_self t hs).trans ht)]
    exact le_top
  · rw [hx.cut_bot ht];exact bot_le
lemma dist_of_leakage (hab:a≤b) (hx:InCap a b x) (hy:InCap a b y)
    (hr:rate X=1) (he:len x=len y) (hs:0 ≤ s)
    (h:∀ t,gap (cut x t) (cut y (t-s))≤ε) :
    dist x y ≤ √((b-a)*(2*((b-a)*ε+s))):=by
  apply Real.le_sqrt_of_sq_le
  simpa [hr] using dist_sq_of_leakage hab hx hy he hs h
lemma tail (ha:0<a) (hx:displ 0 x=gaussianReal 0 2) :
    dist x (clip x (-a) a) ≤ √(16000000/a^6):=by
  apply Real.le_sqrt_of_sq_le
  have h:=gaussian_clip hx ha
  norm_num at h
  exact h
lemma dist_gaussian (ha:0<a) (hx:displ 0 x=gaussianReal 0 2)
    (hy:displ 0 y=gaussianReal 0 2) (h:∀ t,gap (cut x t) (cut y t)≤ε) :
    dist x y ≤ √(16000000/a^6) + √((a - -a)*((a - -a)*(2*ε))) + √(16000000/a^6):=by
  have hl : -a≤a:=by linarith
  refine (dist_triangle4 ..).trans (add_le_add (add_le_add (tail ha hx)
    (dist_of_cuts hl (inCap_clip x hl) (inCap_clip y hl) ?_)) ?_)
  · intro t ht
    simp only [cut_clip,ite_eq_right ht.1.not_ge,ite_eq_left ht.2,dist_eq_d1,d1_eq]
    have g:=gap_sub_rev (cut x t) (cut y t)
    rw [← tail_displ, ← tail_displ,hx,hy] at g
    linarith only [g,h t]
  · rw [dist_comm];exact tail ha hy
end OAI.NumberTheory.RFS.Arch
end
noncomputable section
namespace OAI.NumberTheory.RFS.Stage.Obj.Hom
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Function
variable {C:Stage} {X Y:C.Obj} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)}
lemma map_le_map_iff (hf:Injective f) {U V:X.Cut} :
    f.map U≤f.map V↔U≤V:=by rw [gc,comap_map_of_injective hf]
lemma map_injective (hf:Injective f):Injective f.map :=
  (show LeftInverse f.comap f.map from comap_map_of_injective hf).injective
lemma map_inf_of_injective (hf:Injective f) (U V:X.Cut) :
    f.map (U⊓V)=f.map U⊓f.map V:=by
  rw [← map_inf_comap,comap_map_of_injective hf]
lemma gap_map_eq (hf:Injective f) (U V:X.Cut) :
    gap (f.map U) (f.map V)=gap U V:=by rw [gap_map,comap_map_of_injective hf]
lemma map_comap_eq {X' Y':C.Obj} {a:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X')} {b:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Y')} {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X' Y')}
    (ha:Surjective a) (hb:Injective b) (h:g.comp a=b.comp f) (V:Y.Cut) :
    a.map (f.comap V)=g.comap (b.map V):=by
  conv=>rhs;rw [← map_comap_of_surjective ha (g.comap _)]
  rw [← comp_comap,h,comp_comap,comap_map_of_injective hb]
lemma bijective_of_comp {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y X)}
    (h₁:g.comp f=X.id) (h₂:f.comp g=Y.id) :
    Bijective f :=
  ⟨(show LeftInverse g f from fun x=>DFunLike.congr_fun h₁ x).injective,
   (show RightInverse g f from fun x=>DFunLike.congr_fun h₂ x).surjective⟩
variable [C.Full]
lemma surjective_of_injective (hf:Injective f) (h:X.vol=Y.vol) :
    Surjective f:=by
  refine range_eq_top.mp (eq_of_len_eq le_top ?_)
  rw [← map_top,len_map_of_injective hf]
  exact h
lemma Stable.map_eq {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} {U:X.Cut} (h:g.Stable U) (hg:Injective g) :
    g.map U=U:=eq_of_len_eq h (len_map_of_injective hg _)
lemma Stable.comap_eq {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} {U:X.Cut} (h:g.Stable U) (hg:Injective g) :
    g.comap U=U:=by simpa only [h.map_eq hg] using comap_map_of_injective hg U
def rIso (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (hf:Bijective f):RIso X.Cut Y.Cut where
  toOrderIso:={
    toFun:=f.map
    invFun:=f.comap
    left_inv:=comap_map_of_injective hf.1
    right_inv:=map_comap_of_surjective hf.2
    map_rel_iff':=map_le_map_iff hf.1
  }
  len_eq:=len_map_of_injective hf.1
@[simp] theorem rIso_apply (hf:Bijective f) (U):f.rIso hf U=f.map U:=rfl
section Action
variable {G:Type*} [Group G] (f:G→((OAI.NumberTheory.RFS.Stage.Obj.Hom X X))) (h₁:f 1=1)
  (h₂:∀ g k,f (g*k)=f g*f k)
omit [C.Full] in
include h₁ h₂ in
lemma bijective_action (g:G):Bijective (f g):=by
  refine bijective_of_comp (g:=f g⁻¹) ?_ ?_
  · change f _*f _=1
    rw [← h₂,inv_mul_cancel,h₁]
  · change f _*f _=1
    rw [← h₂,mul_inv_cancel,h₁]
def actCuts:G →* RIso X.Cut X.Cut where
  toFun g:=(f g).rIso (bijective_action f h₁ h₂ g)
  map_one':=RIso.ext fun U=>by
    change (f 1).map U=U
    rw [h₁,one_map]
  map_mul' g k:=RIso.ext fun U=>by
    change (f (g*k)).map U=(f g).map ((f k).map U)
    rw [h₂,mul_map]
end Action
end OAI.NumberTheory.RFS.Stage.Obj.Hom
end
noncomputable section
namespace OAI.NumberTheory.RFS.Blocks
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
universe u
variable {L:Type u} [RankLat L] {ι:Type*} [Fintype ι] (b:Blocks L ι)
section
variable [FTh L]
def Fits (x:F L):Prop:=∀ t,b.Split (cut x t)
def mix (x:ι→F L):F L :=
  assemble (F L) (fun t=>b.glue fun i=>cut (x i) t)
def flag (s:ι→ℝ):F L:=b.mix fun i=>anchor (s i)
def add (x:F L) (s:ι→ℝ):F L:=b.mix fun i=>shift x (s i)
def grF [LinearOrder ι] (x:F L):F L:=pushF b.grade x
end
lemma gap_glue (A C:ι→L) :
    gap (b.glue A) (b.glue C) ≤ ∑ i,gap (A i) (C i):=by
  rw [(b.split_glue A).gap_eq (b.split_glue C)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [block_inf_glue,block_inf_glue]
  exact gap_inf_left_le _ _ _
lemma dist_glue (A C:ι→L) :
    dist (b.glue A) (b.glue C) ≤ ∑ i,dist (A i) (C i):=by
  simp_rw [dist_eq_d1,d1_eq,Finset.sum_add_distrib]
  exact add_le_add (b.gap_glue ..) (b.gap_glue ..)
lemma continuous_glue:Continuous b.glue:=by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _=>dist_nonneg) (fun y=>b.dist_glue y x) ?_
  have hc:Continuous fun y:ι→L => ∑ i,dist (y i) (x i):=by fun_prop
  simpa using hc.tendsto x
private lemma abs_tail (f:ℝ→L) (t:ℝ) :
    |tailLen f t| = dist (f t) (if t≤0 then ⊤ else ⊥):=by
  unfold tailLen;split
  · rw [dist_top,abs_of_nonpos (sub_nonpos.mpr (len_le_total _))]
    ring
  · rw [sub_zero,dist_bot,abs_of_nonneg (len_nonneg _)]
variable [FTh L]
lemma cut_mix (x:ι→F L) (t:ℝ) :
    cut (b.mix x) t=b.glue fun i=>cut (x i) t:=by
  refine congrFun (cut_assemble ⟨fun _ _ h=>b.mono_glue fun i=>antitone_cut _ h,
    fun t=>b.continuous_glue.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr fun i=>cut_left (x i) t), ?_⟩) t
  refine (integrable_finsetSum Finset.univ fun i _=>(isFil_cut (x i)).tail.abs).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable (continuous_const.add continuous_id.abs) |>.mul ?_
    have anti:Antitone fun t=>len (b.glue fun i=>cut (x i) t) :=
      fun _ _ h=>len_mono (b.mono_glue fun i=>antitone_cut _ h)
    exact anti.measurable.aestronglyMeasurable.sub
      ((measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro v
    have h:b.glue (fun _=>if v≤0 then ⊤ else ⊥)=if v≤0 then ⊤ else ⊥ := by
      by_cases v≤0
      · simpa [*] using show b.glue _=_ from b.split_top
      · simpa [*] using show b.glue _=_ from b.split_bot
    simp_rw [Real.norm_eq_abs,abs_mul,abs_tail, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    conv_lhs=>rw [← h]
    apply dist_glue
lemma fits_mix (x:ι→F L):b.Fits (b.mix x):=by
  intro t;rw [cut_mix];apply split_glue
lemma fits_flag (s:ι→ℝ):b.Fits (b.flag s):=b.fits_mix _
lemma fits_add (x:F L) (s:ι→ℝ):b.Fits (b.add x s):=b.fits_mix _
lemma cut_flag (s:ι→ℝ) (t:ℝ):cut (b.flag s) t=b.mask {i | t ≤ s i}:=by
  classical
  simp [flag,cut_mix,cut_anchor,mask_eq_glue]
lemma cut_add (x:F L) (s:ι→ℝ) (t:ℝ) :
    cut (b.add x s) t=b.glue fun i=>cut x (t - s i):=by
  simp [add,cut_mix,cut_shift]
@[simp] lemma fits_anchor (t:ℝ):b.Fits (anchor t):=by
  intro _;rw [cut_anchor];split <;> simp
@[simp] lemma fits_zero:b.Fits 0:=by
  intro _;rw [cut_zero];split <;> simp
lemma Fits.mix_const {b:Blocks L ι} {x} (hx:b.Fits x):b.mix (fun _=>x)=x :=
  cut_ext fun t=>(cut_mix ..).trans (hx t)
lemma Fits.ext {b:Blocks L ι} {x y} (hx:b.Fits x) (hy:b.Fits y)
    (h:∀ i t,b.block i⊓cut x t=b.block i⊓cut y t):x=y :=
  cut_ext fun t=>(hx t).ext (hy t) fun i=>h i t
lemma Fits.shift {b:Blocks L ι} {x} (hx:b.Fits x) (s:ℝ):b.Fits (shift x s):=by
  intro t;rw [cut_shift];apply hx
lemma mono_mix:Monotone b.mix:=by
  intro x y h;apply le_iff_cut.mpr
  intro t;rw [cut_mix,cut_mix]
  exact b.mono_glue fun i=>cut_mono (h i) _
lemma mix_mix (x:ι→ι→F L) :
    b.mix (fun i=>b.mix (x i))=b.mix fun i=>x i i:=by
  apply (b.fits_mix _).ext (b.fits_mix _)
  intro _ _;simp [cut_mix]
lemma shift_mix (x:ι→F L) (s:ℝ) :
    shift (b.mix x) s=b.mix (fun i=>shift (x i) s):=by
  apply cut_ext;intro _;simp [cut_shift,cut_mix]
lemma add_add (x:F L) (s t:ι→ℝ):b.add (b.add x s) t=b.add x (s+t):=by
  unfold add;simp [shift_mix,mix_mix,shift_shift]
lemma Fits.add_zero {b:Blocks L ι} {x} (hx:b.Fits x):b.add x 0=x:=by
  simp [add,hx.mix_const]
lemma mix_cap {x:ι→F L} {s t:ℝ} (h:∀ i,InCap s t (x i)):InCap s t (b.mix x) :=
  ⟨(b.fits_anchor _).mix_const.ge.trans (b.mono_mix fun i=>(h i).1),
   (b.mono_mix (fun i=>(h i).2)).trans (b.fits_anchor _).mix_const.le⟩
end OAI.NumberTheory.RFS.Blocks
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory
open scoped ENNReal
abbrev Vec:=ℕ →₀ ℝ
def varianceBits (a:Vec):ℝ:=Real.log 2 * ∑ i∈a.support,(a i)^2
def ones (S:Finset ℕ):Vec := ∑ i∈S,Finsupp.single i (1:ℝ)
structure Chamber where
  gate:Gate
  vec:Vec
structure Chamber.On (z:Chamber) (I:Set ℕ):Prop where
  gate:z.gate.On I
  support : ↑z.vec.support ⊆ I
abbrev GateAction (L:Type*) [RankLat L]:=Gate →* RIso L L
def gateAct {X:Type*} [Flags X] (ρ:GateAction (Obj X)) (g:Gate):X→X :=
  push (ρ g)
structure Meter (X:Type*) [Flags X] where
  action:GateAction (Obj X)
  dial:Vec→X
  dial_zero:dial 0=0
  dial_dist_sq (a b):dist (dial a) (dial b)^2=rate X*varianceBits (a - b)
  dial_law (a):displ 0 (dial a) =
    ENNReal.ofReal (rate X)•gaussianReal 0 (varianceBits a).toNNReal
  pos (S T:Finset ℕ) (g:Gate) :
    (∀ x y,Agree S x y↔Agree T (g x) (g y)) →
      gateAct action g (dial (ones S))=dial (ones T)
  neg (S T:Finset ℕ) (g:Gate) :
    (∀ x y,Agree (S:Set ℕ)ᶜ x y↔Agree (T:Set ℕ)ᶜ (g x) (g y)) →
      gateAct action g (dial (-ones S))=dial (-ones T)
variable {α:Type*}
def Presents (r:TapeBits→α) (g:Gate) (S:Finset ℕ):Prop :=
  ∀ x y,Agree S x y↔r (g x)=r (g y)
def reading (r:TapeBits→α):Chamber:=by
  classical
  exact if h:∃ g S,Presents r g S ∧
      ∀ I,DependsOn r I→Chamber.On ⟨g,ones S⟩ I then
    ⟨h.choose,ones h.choose_spec.choose⟩
  else ⟨1,0⟩
namespace Meter
variable {X:Type*} [Flags X] (m:Meter X)
abbrev act:Gate→X→X:=gateAct m.action
def eval (z:Chamber):X:=m.act z.gate (m.dial z.vec)
def read (r:TapeBits→α):X:=m.eval (reading r)
def Tensor:Prop :=
  ∀ ⦃I J:Set ℕ⦄, Disjoint I J →
  ∀ ⦃x x' y y':Chamber⦄, x.On I→x'.On I→y.On J→y'.On J →
    dist (cadd (m.eval x) (m.eval y)) (cadd (m.eval x') (m.eval y'))^2 =
      dist (m.eval x) (m.eval x')^2+dist (m.eval y) (m.eval y')^2
end Meter
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval
variable {X:Type*} [Flags X] {x y:X}
lemma Simple.finite_score (hx:Simple x)
    {D:Set X} {μ:Measure (X→ℝ)} {c:ℝ}
    (h:ScoreLaw D μ c) (xm:x∈D) :
    ∃ S:Finset ℝ, ∀ᵐ ω ∂μ,ω x∈S:=by
  let read (A:Set (Obj X)) :=
    sSup ((fun q:ℚ=>(q:ℝ)) '' {q | cut x q∈A})
  have ae:∀ᵐ ω ∂μ, ∀ q:ℚ,ω∈seen (cut x q)↔q≤ω x :=
    ae_all_iff.mpr fun q=>h.seen_cut xm q
  refine ⟨(hx.finite.powerset.image read).toFinset, ?_⟩
  filter_upwards [ae] with ω hω
  rw [Finite.mem_toFinset]
  refine ⟨range (cut x) ∩ {U | ω∈seen U},inter_subset_left, ?_⟩
  have hq (q:ℚ) :
      cut x q∈range (cut x) ∩ {U | ω∈seen U}↔q≤ω x :=
    (and_iff_right (mem_range_self _)).trans (hω q)
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨q,h',rfl⟩
      exact (hq q).mp h'
    · intro b hb
      by_contra! he
      obtain ⟨q,h₁,h₂⟩:=exists_rat_btwn he
      exact h₁.not_ge (hb ⟨q,(hq q).mpr h₂.le,rfl⟩)
  · obtain ⟨q,h'⟩:=exists_rat_lt (ω x)
    exact ⟨_,q,(hq q).mpr h'.le,rfl⟩
lemma Simple.finite_displ [ScoreTheory X] (hx:Simple x) :
    ∃ S:Finset ℝ, ∀ᵐ a ∂displ 0 x,a∈S:=by
  obtain ⟨D,hD,xm,-⟩:=exists_maxFlat_pair x x
  obtain ⟨μ,h⟩:=hD.scores
  obtain ⟨S,hS⟩:=hx.finite_score h xm
  have e:μ.map (fun ω=>ω x)=displ 0 x:=by simpa using h.map_eval xm
  refine ⟨S, ?_⟩
  rw [← e]
  exact (ae_map_iff (measurable_pi_apply x).aemeasurable S.measurableSet).mpr hS
namespace Coalesce
open Fold
def effect:List ℝ→ℝ→ℝ
  | [],d=>d
  | r :: l,d => |effect l d - 2*r|
lemma effect_append_singleton (l:List ℝ) (d r:ℝ) :
    effect (l ++ [r]) d=effect l |d - 2*r| := by
  induction l with
  | nil=>rfl
  | cons _ _ ih=>rw [List.cons_append,effect,ih];rfl
lemma exists_schedule (S:Finset ℝ) :
    ∃ l, ∀ d∈S,effect l d=0:=by
  classical
  induction n:S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h:∃ a∈S, ∃ b∈S,a≠b
    · obtain ⟨a,ha,b,hb,ne⟩:=h
      let r:=(a+b)/4
      let f:=fun d => |d - 2*r|
      have eq:f a=f b:=by
        dsimp [f,r]
        rw [abs_eq_abs]
        right;ring
      have lt:(S.image f).card<S.card :=
        Finset.card_image_le.lt_of_ne (fun e=>ne (Finset.card_image_iff.mp e ha hb eq))
      obtain ⟨l,hl⟩:=ih _ (by omega:(S.image f).card<_) _ rfl
      exact ⟨l ++ [r],fun d hd =>
        (effect_append_singleton ..).trans (hl _ (Finset.mem_image_of_mem f hd))⟩
    · push Not at h
      rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
      · exact ⟨[],by simp [e]⟩
      · refine ⟨[a/2],fun b hb => ?_⟩
        rw [h b hb a ha,effect,effect,abs_eq_zero];ring
lemma run_effect {D:Set X} {μ:Measure (X→ℝ)} (hD:MaxFlat D)
    (h:ScoreLaw D μ) (xm:x∈D) (ym:y∈D) (l:List ℝ) :
    (run l (x,y)).1∈D∧(run l (x,y)).2∈D ∧
    (∀ᵐ ω ∂μ,ω (run l (x,y)).2 - ω (run l (x,y)).1=effect l (ω y - ω x)):=by
  induction l with
  | nil=>exact ⟨xm,ym,.of_forall fun _=>rfl⟩
  | cons r l ih =>
    obtain ⟨a,b,e⟩:=ih
    have u:=hD.shift_mem a r
    have v:=hD.shift_mem b (-r)
    refine ⟨hD.inf_mem u v,hD.sup_mem u v, ?_⟩
    simp only [run,step,effect]
    filter_upwards [h.ae_sup u v,h.ae_inf u v,
      h.ae_shift a r,h.ae_shift b (-r),e] with ω h1 h2 h3 h4 h5
    rw [h1,h2,h3,h4,max_sub_min_eq_abs, ← h5]
    congr 1;ring
lemma eq_of_score_ae {D:Set X} {μ:Measure (X→ℝ)}
    (h:ScoreLaw D μ) (xm:x∈D) (ym:y∈D)
    (e:∀ᵐ ω ∂μ,ω x=ω y):x=y:=by
  have same (z:X) (zm:z∈D):pair x z=pair y z:=by
    have i:(∫ ω,ω x*ω z ∂μ) = ∫ ω,ω y*ω z ∂μ :=
      integral_congr_ae (e.mono fun _ e=>congrArg (· * _) e)
    rwa [h.integral_mul xm zm,h.integral_mul ym zm,one_mul,one_mul] at i
  apply dist_eq_zero.mp
  rw [← sq_eq_zero_iff,dist_sq_eq, ← pair_self, ← pair_self,
    same _ xm,Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm y x, ← same _ ym]
  ring
lemma exists_spectrum [ScoreTheory X] (hx:Simple x) (hy:Simple y) :
    ∃ S:Finset ℝ, ∀ l,(∀ d∈S,effect l d=0) →
      run l (x,y)=(halfChord x y,halfChord x y):=by
  obtain ⟨D,hD,xm,ym⟩:=exists_maxFlat_pair x y
  obtain ⟨μ,h⟩:=hD.scores
  obtain ⟨S,hS⟩:=hx.finite_score h xm
  obtain ⟨T,hT⟩:=hy.finite_score h ym
  refine ⟨Finset.image₂ (· - ·) T S,fun l hl => ?_⟩
  obtain ⟨a,b,e⟩:=run_effect hD h xm ym l
  have pab:=eq_of_score_ae h b a (by
    filter_upwards [e,hS,hT] with ω e' xs ys
    rw [← sub_eq_zero,e']
    exact hl _ (Finset.mem_image₂_of_mem ys xs))
  have m:=Fold.mid l (x,y)
  rw [pab] at m
  have m':_=halfChord x y:=m
  have m'':(run l (x,y)).1=halfChord x y:=by simpa [halfChord] using m'
  exact Prod.ext m'' (pab.trans m'')
lemma exists_run [ScoreTheory X] {ι:Type*} [Finite ι] {a b:ι→X}
    (ha:∀ i,Simple (a i)) (hb:∀ i,Simple (b i)) :
    ∃ l, ∀ i,run l (a i,b i)=(halfChord (a i) (b i),halfChord (a i) (b i)):=by
  classical
  let:=Fintype.ofFinite ι
  choose S hS using fun i=>exists_spectrum (ha i) (hb i)
  obtain ⟨l,hl⟩:=exists_schedule (Finset.univ.biUnion S)
  exact ⟨l,fun i=>hS i _ fun d hd =>
    hl d (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hd⟩)⟩
lemma exists_run_one [ScoreTheory X] (hx:Simple x) (hy:Simple y) :
    ∃ l,run l (x,y)=(halfChord x y,halfChord x y) :=
  (exists_run (fun _:Unit=>hx) (fun _=>hy)).imp fun _ h=>h ()
end Coalesce
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter Topology
lemma sum_steps {A:Type*} [AddCommGroup A] {n:ℕ} (f:Fin (n+1)→A) :
    ∑ i:Fin n,(f i.castSucc - f i.succ)=f 0 - f (.last _):=by
  rw [Finset.sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  exact (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
lemma sum_rises {A:Type*} [AddCommGroup A] {n:ℕ} (f:Fin (n+1)→A) :
    ∑ i:Fin n,(f i.succ - f i.castSucc)=f (.last _) - f 0:=by
  simpa only [← Finset.sum_neg_distrib,neg_sub] using congrArg Neg.neg (sum_steps f)
structure Levels where
  n:ℕ
  val:Fin (n+1)→ℝ
  strictMono:StrictMono val
namespace Levels
instance:CoeFun Levels (fun g=>Fin (g.n+1)→ℝ):=⟨val⟩
variable (g:Levels)
def lo:=g 0
def hi:=g (.last _)
@[simp] lemma val_zero:g 0=g.lo:=rfl
@[simp] lemma val_last:g (.last _)=g.hi:=rfl
lemma lo_le (i):g.lo≤g i:=g.strictMono.monotone (Fin.zero_le _)
lemma le_hi (i):g i≤g.hi:=g.strictMono.monotone (Fin.le_last _)
lemma lo_le_hi:g.lo≤g.hi:=g.lo_le _
def jump (i:Fin g.n):ℝ:=g i.succ - g i.castSucc
lemma lt_succ (i:Fin g.n):g i.castSucc<g i.succ :=
  g.strictMono Fin.castSucc_lt_succ
lemma jump_pos (i):0<g.jump i:=sub_pos.mpr (g.lt_succ i)
lemma sum_jump : ∑ i,g.jump i=g.hi - g.lo:=sum_rises g.val
lemma exists_Ioc {t} (hl:g.lo<t) (hr:t≤g.hi) :
    ∃ i:Fin g.n,g i.castSucc<t∧t≤g i.succ:=by
  by_contra! h
  exact hr.not_gt (Fin.induction (motive:=fun j=>g j<t) hl h (.last _))
lemma cases {P:ℝ→Prop} (t:ℝ)
    (lo:∀ {t},t≤g.lo→P t)
    (hi:∀ {t},g.hi<t→P t)
    (gap:∀ {t} (i:Fin g.n),g i.castSucc<t→t≤g i.succ→P t):P t:=by
  rcases le_or_gt t g.lo with h|h
  · exact lo h
  rcases lt_or_ge g.hi t with k|k
  · exact hi k
  obtain ⟨i,u,v⟩:=g.exists_Ioc h k
  exact gap i u v
lemma succ_le {i:Fin g.n} {j} (h:g i.castSucc<g j):g i.succ≤g j :=
  g.strictMono.monotone ((g.strictMono.lt_iff_lt).mp h)
variable {X:Type*} [Flags X]
def Supports (x:X):Prop :=
  ∀ ⦃s t:ℝ⦄, (∀ i,s≤g i↔t≤g i)→cut x s=cut x t
def extend {L:Type*} [CompleteLattice L] (f:Fin g.n→L) (t:ℝ):L :=
  ⨆ i, ⨆ (_:t≤g i),Fin.cons (α:=fun _=>L) ⊤ f i
def flag (f:Fin g.n→Obj X):X:=assemble X (g.extend f)
abbrev flagF {L:Type*} [RankLat L] [FTh L] (f:Fin g.n→L):F L :=
  g.flag f
def sample (x:X) (i:Fin g.n):Obj X:=cut x (g i.succ)
def round (x:X):X:=g.flag (g.sample x)
lemma sample_anti (x:X):Antitone (g.sample x) :=
  fun _ _ h=>antitone_cut x (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr h))
section
variable {L:Type*} [CompleteLattice L] (f:Fin g.n→L)
lemma extend_anti:Antitone (g.extend f) :=
  fun _ _ h=>iSup_mono fun _=>iSup_le fun k=>le_iSup_of_le (h.trans k) le_rfl
lemma extend_eq {s t:ℝ} (h:∀ i,s≤g i↔t≤g i) :
    g.extend f s=g.extend f t:=by simp_rw [extend,h]
lemma extend_lo {t} (ht:t≤g.lo):g.extend f t = ⊤ :=
  top_unique <| le_iSup_of_le 0 <| le_iSup_of_le ht <| by simp
lemma extend_hi {t} (ht:g.hi<t):g.extend f t = ⊥ :=
  bot_unique <| iSup_le fun i=>iSup_le fun k=>(ht.not_ge (k.trans (g.le_hi i))).elim
variable {f}
lemma extend_gap (h:Antitone f) (i:Fin g.n) {t} (l:g i.castSucc<t) (r:t≤g i.succ) :
    g.extend f t=f i:=by
  refine le_antisymm ?_ (le_iSup_of_le i.succ <| le_iSup_of_le r <| by simp)
  apply iSup_le
  intro j
  apply iSup_le
  intro k
  have ij:i.succ≤j:=g.strictMono.lt_iff_lt.mp (l.trans_le k)
  cases j using Fin.cases with
  | zero=>exact False.elim ((Fin.succ_pos i).not_ge ij)
  | succ j=>simpa using h (Fin.succ_le_succ_iff.mp ij)
end
lemma eventually_left (t:ℝ) :
    ∀ᶠ s in 𝓝[≤] t,(∀ i,s≤g i↔t≤g i):=by
  refine eventually_all.mpr fun i => ?_
  rcases le_or_gt t (g i) with h|h
  · exact (eventually_mem_nhdsWithin).mono fun _ k=>iff_of_true (le_trans k h) h
  · filter_upwards [Ioc_mem_nhdsLE h] with s hs using iff_of_false hs.1.not_ge h.not_ge
namespace Supports
variable {g} {x:X}
lemma mono {g':Levels} (h:g.Supports x) (h':range g ⊆ range g') :
    g'.Supports x:=by
  intro s t hst
  apply h
  intro i
  obtain ⟨j,he⟩:=h' (mem_range_self i)
  rw [← he]
  exact hst j
lemma gap (h:g.Supports x) (i:Fin g.n)
    {t} (l:g i.castSucc<t) (r:t≤g i.succ) :
    cut x t=cut x (g i.succ) :=
  h fun _=>⟨fun k=>g.succ_le (l.trans_le k),r.trans⟩
variable [CutTheory X]
lemma lo (h:g.Supports x) {t} (ht:t≤g.lo):cut x t = ⊤ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_le_atBot g.lo).mono fun _ hs =>
        h fun i=>iff_of_true (ht.trans (g.lo_le i)) (hs.trans (g.lo_le i))))
    (tendsto_cut_bot x)
lemma hi (h:g.Supports x) {t} (ht:g.hi<t):cut x t = ⊥ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_gt_atTop g.hi).mono fun _ hs =>
        h fun i=>iff_of_false (not_le.mpr ((g.le_hi i).trans_lt ht))
          (not_le.mpr ((g.le_hi i).trans_lt hs))))
    (tendsto_cut_top x)
lemma cap (h:g.Supports x):InCap g.lo g.hi x :=
  ⟨anchor_le_iff.mpr (h.lo le_rfl),le_anchor_iff.mpr (fun _=>h.hi)⟩
lemma cases_cut {P:Obj X→Prop} (h:g.Supports x)
    (top:P ⊤) (bot:P ⊥) (sample:∀ i:Fin g.n,P (cut x (g i.succ))) (t:ℝ) :
    P (cut x t):=by
  cases t using g.cases with
  | lo k=>rwa [h.lo k]
  | hi k=>rwa [h.hi k]
  | gap i l r=>rw [h.gap i l r];exact sample i
lemma simple (h:g.Supports x):Simple x :=
  (((finite_range (g.sample x)).insert ⊥).insert ⊤).subset
    (range_subset_iff.mpr <| h.cases_cut (.inl rfl) (.inr (.inl rfl))
      (fun i => .inr (.inr ⟨i,rfl⟩)))
lemma le {y:X} (hx:g.Supports x) (hy:g.Supports y)
    (h:∀ i:Fin g.n,cut x (g i.succ)≤cut y (g i.succ)):x≤y:=by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k=>rw [hx.lo k,hy.lo k]
  | hi k=>rw [hx.hi k,hy.hi k]
  | gap i l r=>rw [hx.gap i l r,hy.gap i l r];exact h i
lemma ext {y:X} (hx:g.Supports x) (hy:g.Supports y)
    (h:∀ i:Fin g.n,cut x (g i.succ)=cut y (g i.succ)):x=y :=
  le_antisymm (hx.le hy (fun i=>(h i).le)) (hy.le hx (fun i=>(h i).ge))
end Supports
variable [CutTheory X] {f:Fin g.n→Obj X}
lemma cut_flag_eq (f:Fin g.n→Obj X):cut (g.flag f)=g.extend f :=
  cut_assemble <| isFil_bounded _ (g.extend_anti f)
    (fun t=>tendsto_const_nhds.congr'
      ((g.eventually_left t).mono fun _ h=>(g.extend_eq f h).symm))
    _ _ (fun _=>g.extend_lo f) (fun _=>g.extend_hi f)
lemma supports_flag (f:Fin g.n→Obj X):g.Supports (g.flag f):=by
  intro s t h
  rw [cut_flag_eq,g.extend_eq f h]
lemma cut_flag (h:Antitone f) (i:Fin g.n):cut (g.flag f) (g i.succ)=f i:=by
  rw [cut_flag_eq]
  exact g.extend_gap h i (g.lt_succ i) le_rfl
lemma supports_round (x:X):g.Supports (g.round x):=g.supports_flag _
lemma cut_round (x:X) (i:Fin g.n):cut (g.round x) (g i.succ)=cut x (g i.succ) :=
  g.cut_flag (g.sample_anti x) i
lemma Supports.round {g:Levels} {x:X} (h:g.Supports x):g.round x=x :=
  (g.supports_round x).ext h (g.cut_round x)
end Levels
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval
variable {X:Type*} [Flags X] {x y:X}
variable {f g:Obj X→ℝ} {a b:ℝ}
lemma spread_pair [ScoreTheory X] (x y:X) :
    spread (fun U=>pair (ind U) y) x=pair x y :=
  integral_layer_pair ..
lemma spread_len (x:X):spread len x=len x :=
  (len_eq_cut x).symm
lemma spread_zero (hf:f ⊥ = 0):spread f 0=0:=by
  simp [spread,layer_eq hf]
lemma spread_eq_integral (ht:f ⊤ = 0) (x:X) :
    spread f x = ∫ t,f (cut x t):=by
  simp [spread,layer,ht]
lemma spread_mul (c:ℝ) (f:Obj X→ℝ) (x:X) :
    spread (fun a=>c*f a) x=c*spread f x:=by
  rw [spread,spread, ← integral_const_mul]
  congr 1
  funext t
  simp only [layer];split_ifs <;> ring
lemma spread_anchor (hf:f ⊥ = 0) (a:ℝ) :
    spread f (anchor a)=a*f ⊤ := by
  unfold spread
  rcases le_total 0 a with ha|ha
  · have e:layer f (anchor a)=(Ioc 0 a).indicator (fun _=>f ⊤):=by
      funext t
      simp only [layer,cut_anchor,indicator_apply,mem_Ioc]
      split_ifs <;> grind
    rw [e,integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc]
    simp [ha]
  · have e:layer f (anchor a)=(Ioc a 0).indicator (fun _ => -f ⊤):=by
      funext t
      simp only [layer,cut_anchor,indicator_apply,mem_Ioc]
      split_ifs <;> grind
    rw [e,integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc]
    simp [ha]
lemma spread_dil (hf:f ⊥ = 0) (ha:0≤a) (x:X) :
    spread f (dil a x)=a*spread f x:=by
  rcases ha.eq_or_lt with e|h
  · rw [← e,dil_nonpos le_rfl,spread_zero hf,zero_mul]
  have e:layer f (dil a x)=fun t=>layer f x (t/a):=by
    funext t
    simp [layer,cut_dil h,div_le_iff₀ h]
  rw [spread,e,Measure.integral_comp_div,abs_of_pos h,smul_eq_mul,spread]
variable [CutTheory X]
lemma Simple.spread_sub_spread (hx:Simple x) (hy:Simple y) (hf:f ⊥ = 0) :
    spread f x - spread f y = ∫ t,f (cut x t) - f (cut y t):=by
  rw [spread,spread, ← integral_sub (hx.integrable_layer hf) (hy.integrable_layer hf)]
  simp [layer]
lemma Simple.spread_shift (hx:Simple x) (hf:f ⊥ = 0) (a:ℝ) :
    spread f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift x a)=spread f x+a*f ⊤ := by
  rw [← sub_eq_iff_eq_add, ← spread_anchor hf,anchor,
    (hx.shift a).spread_sub_spread (simple_zero.shift a) hf]
  simp_rw [cut_shift, ← layer_eq hf]
  exact integral_sub_right_eq_self _ _
lemma Simple.spread_eq (hx:Simple x) (hf:f ⊥ = 0) (h:InCap a b x) :
    spread f x=a*f ⊤ + ∫ t in Ioc a b,f (cut x t):=by
  rw [← sub_eq_iff_eq_add', ← spread_anchor hf,
    hx.spread_sub_spread (simple_anchor _) hf,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  funext t
  simp only [cut_anchor,indicator_apply,mem_Ioc]
  by_cases ht:t≤a
  · simp [ht,h.cut_top ht,ht.not_gt]
  by_cases ht':t≤b
  · simp [ht,not_le.mp ht,ht',hf]
  simp [ht,ht',hf,h.cut_bot (not_le.mp ht')]
lemma Simple.spread_add (hx:Simple x) (hf:f ⊥ = 0) (hg:g ⊥ = 0) :
    spread (fun a=>f a+g a) x=spread f x+spread g x:=by
  unfold spread
  rw [← integral_add (hx.integrable_layer hf) (hx.integrable_layer hg)]
  congr 1
  funext t
  simp only [layer];split_ifs <;> ring
lemma Simple.spread_mono (hx:Simple x) (hf:f ⊥ = 0) (hg:g ⊥ = 0)
    (ht:f ⊤ = g ⊤) (hle:∀ t,f (cut x t)≤g (cut x t)) :
    spread f x ≤ spread g x :=
  integral_mono (hx.integrable_layer hf) (hx.integrable_layer hg)
    (fun _=>by simp [layer,ht,hle])
lemma Simple.spread_inf_sup (hx:Simple x) (hy:Simple y) (hf:f ⊥ = 0)
    (h:∀ t,f (cut x t⊓cut y t)+f (cut x t⊔cut y t)
      ≤ f (cut x t)+f (cut y t)) :
    spread f (x⊓y)+spread f (x⊔y) ≤ spread f x+spread f y:=by
  have i:=(hx.inf hy).integrable_layer hf
  have j:=(hx.sup hy).integrable_layer hf
  have u:=hx.integrable_layer hf
  have v:=hy.integrable_layer hf
  unfold spread
  rw [← integral_add i j, ← integral_add u v]
  refine integral_mono (i.add j) (u.add v) ?_
  intro t
  simp only [layer,cut_inf,cut_sup]
  linarith [h t]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u
structure BlockSystem (L:Type u) [RankLat L] where
  total_eq:total L=1
  lattice:Set ℕ → CompleteSublattice L
  mono:Monotone lattice
  indep {A B:Set ℕ} (h:Disjoint A B) {x y:L} (hx:x∈lattice A) (hy:y∈lattice B) :
    len (x⊓y)=len x*len y
namespace BlockSystem
variable [FlagTheory.{u}] {L:Type u} [RankLat L] (S:BlockSystem L)
abbrev On (A:Set ℕ) (x:F L):Prop:=Lives (S.lattice A) x
lemma On.mono {S:BlockSystem L} {A B:Set ℕ} (h:A ⊆ B) {x:F L} (hx:S.On A x) :
    S.On B x:=fun t=>S.mono h (hx t)
lemma on_indic {A:Set ℕ} {x:L}:S.On A (indic x)↔x∈S.lattice A:=lives_indic
lemma on_closed (A:Set ℕ):IsClosed {x | S.On A x}:=lives_closed_F _
lemma on_zero (A:Set ℕ):S.On A 0:=lives_zero _
namespace On
variable {S} {A:Set ℕ} {x y:F L}
lemma shift (hx:S.On A x) (s:ℝ):S.On A (shift x s):=Lives.shift hx s
lemma dil (hx:S.On A x) (s:ℝ):S.On A (dil s x):=Lives.dil hx s
lemma inf (hx:S.On A x) (hy:S.On A y):S.On A (x⊓y):=Lives.inf hx hy
lemma sup (hx:S.On A x) (hy:S.On A y):S.On A (x⊔y):=Lives.sup hx hy
lemma cadd (hx:S.On A x) (hy:S.On A y):S.On A (cadd x y):=Lives.cadd hx hy
lemma chord (hx:S.On A x) (hy:S.On A y) (t):S.On A (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t):=Lives.chord hx hy t
end On
end BlockSystem
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
def Meter.Ch {X:Type*} [Flags X] (m:Meter X) (I:Set ℕ) (x:X):Prop :=
  ∃ c:Chamber,c.On I∧m.eval c=x
end OAI.NumberTheory.RFS
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Set Function
namespace Gate
variable (e:ℕ ↪ ℕ)
def renameFn (g:Gate) (w:TapeBits):TapeBits :=
  extend e (g (w ∘ e)) w
@[simp] lemma renameFn_eval (g:Gate) (w:TapeBits) (i:ℕ) :
    renameFn e g w (e i)=g (w ∘ e) i :=
  e.injective.extend_apply ..
lemma renameFn_out (g:Gate) (w:TapeBits) {i} (h:i∉range e) :
    renameFn e g w i=w i :=
  extend_apply' _ _ _ h
lemma renameFn_one (w:TapeBits):renameFn e 1 w=w:=by
  funext i
  by_cases h:i∈range e
  · obtain ⟨j,rfl⟩:=h;simp
  · exact renameFn_out _ _ _ h
lemma renameFn_mul (g h:Gate) (w:TapeBits) :
    renameFn e (g*h) w=renameFn e g (renameFn e h w):=by
  funext i
  by_cases hi:i∈range e
  · obtain ⟨j,rfl⟩:=hi
    rw [renameFn_eval,renameFn_eval,mul_apply,show renameFn e h w ∘ e=h (w ∘ e) from
      funext (renameFn_eval e h w)]
  · rw [renameFn_out _ _ _ hi,renameFn_out _ _ _ hi,renameFn_out _ _ _ hi]
lemma based_renameFn {g:Gate} {I} (h:g.On I):Based (renameFn e g) (e '' I) where
  out w i hi:=by
    by_cases him:i∈range e
    · obtain ⟨j,rfl⟩:=him
      rw [renameFn_eval]
      exact h.out _ fun hj=>hi ⟨j,hj,rfl⟩
    · exact renameFn_out _ _ _ him
  agree x y a:=by
    rintro _ ⟨i,hi,rfl⟩
    rw [renameFn_eval,renameFn_eval]
    exact h.agree (fun j hj=>a _ ⟨j,hj,rfl⟩) _ hi
def rename:Gate →* Gate where
  toFun g:={
    perm:={
      toFun:=renameFn e g
      invFun:=renameFn e g⁻¹
      left_inv w:=by rw [← renameFn_mul,inv_mul_cancel,renameFn_one]
      right_inv w:=by rw [← renameFn_mul,mul_inv_cancel,renameFn_one] }
    finite:=by
      obtain ⟨I,h⟩:=g.finite
      refine ⟨I.map e, ?_⟩
      rw [Finset.coe_map]
      exact based_renameFn e h }
  map_one':=ext (renameFn_one e)
  map_mul' g h:=ext (renameFn_mul e g h)
@[simp] lemma rename_eval (g:Gate) (w:TapeBits) (i:ℕ) :
    rename e g w (e i)=g (w ∘ e) i:=renameFn_eval ..
lemma rename_out (g:Gate) (w:TapeBits) {i} (h:i∉range e) :
    rename e g w i=w i:=renameFn_out _ _ _ h
lemma On.rename {g:Gate} {I} (h:g.On I) :
    (rename e g).On (e '' I):=based_renameFn e h
end Gate
namespace Chamber
variable (e:ℕ ↪ ℕ)
def rename (z:Chamber):Chamber :=
  ⟨Gate.rename e z.gate,z.vec.embDomain e⟩
@[simp] lemma gate_rename (z:Chamber):(z.rename e).gate=Gate.rename e z.gate:=rfl
@[simp] lemma vec_rename (z:Chamber):(z.rename e).vec=z.vec.embDomain e:=rfl
lemma On.mono {z:Chamber} {I J} (h:z.On I) (le:I ⊆ J):z.On J :=
  ⟨h.gate.mono le,h.support.trans le⟩
lemma On.rename {z:Chamber} {I} (h:z.On I) :
    (z.rename e).On (e '' I) where
  gate:=h.gate.rename e
  support:=by simpa using image_mono (f:=e) h.support
lemma on_univ (z:Chamber):z.On univ:=by
  obtain ⟨I,h⟩:=z.gate.finite
  exact ⟨h.mono (subset_univ _),subset_univ _⟩
lemma rename_range (z:Chamber):(z.rename e).On (range e):=by
  simpa using z.on_univ.rename e
end Chamber
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Levels
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter Topology
variable (g:Levels)
def mesh:ℝ:=sSup (insert 0 (range g.jump))
lemma mesh_nonneg:0≤g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (mem_insert _ _)
lemma jump_le (i):g.jump i≤g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (Or.inr (mem_range_self i))
lemma mesh_le {r} (hr:0≤r) (h:∀ i,g.jump i≤r):g.mesh≤r:=by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl|⟨i,rfl⟩)
  · exact hr
  · exact h i
def uniform (n:ℕ) (a d:ℝ) (hd:0<d):Levels where
  n:=n
  val i:=a+i.val*d
  strictMono:=fun _ _ h=>add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd) a
section
variable (n:ℕ) (a d:ℝ) (hd:0<d)
lemma uniform_val (i):uniform n a d hd i=a+i.val*d:=rfl
@[simp] lemma uniform_lo:(uniform n a d hd).lo=a:=by rw [lo,uniform_val];simp
@[simp] lemma uniform_hi:(uniform n a d hd).hi=a+n*d:=rfl
@[simp] lemma uniform_jump (i):(uniform n a d hd).jump i=d:=by
  simp only [jump,uniform_val,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring
end
lemma exists_uniform {a b ε:ℝ} (h:a≤b) (he:0<ε) :
    ∃ g:Levels,g.lo=a∧g.hi=b∧g.mesh≤ε ∧ ∀ i,g.jump i=g.mesh:=by
  rcases h.eq_or_lt with rfl|hab
  · let g:=uniform 0 a ε he
    exact ⟨g,uniform_lo .., by simp [g],g.mesh_le he.le (fun _=>(uniform_jump ..).le),
      fun i=>Fin.elim0 i⟩
  obtain ⟨n,hn⟩:=exists_nat_gt ((b-a)/ε)
  have ha:0<b-a:=sub_pos.mpr hab
  have hn':(0:ℝ)<n:=(div_pos ha he).trans hn
  let d:=(b-a)/n
  have hd:0<d:=div_pos ha hn'
  let g:=uniform n a d hd
  have hm:g.mesh≤d:=g.mesh_le hd.le fun _=>(uniform_jump ..).le
  have hme:d<ε:=(div_lt_iff₀ hn').mpr (by rw [mul_comm];exact (div_lt_iff₀ he).mp hn)
  refine ⟨g,uniform_lo .., ?_,hm.trans hme.le,fun i =>
    le_antisymm (g.jump_le i) (hm.trans (uniform_jump ..).ge)⟩
  change a+(n:ℝ)*((b-a)/n)=b
  field_simp
  ring
lemma exists_fine {a b ε:ℝ} (h:a≤b) (he:0<ε) :
    ∃ g:Levels,g.lo=a∧g.hi=b∧g.mesh≤ε:=by
  obtain ⟨g,ga,gb,hg,_⟩:=exists_uniform h he
  exact ⟨g,ga,gb,hg⟩
lemma exists_approx (n:ℕ) :
    ∃ g:Levels,g.lo = -n∧g.hi=n∧g.mesh≤1/(n+1:ℝ) :=
  exists_fine ((neg_nonpos.mpr (by positivity)).trans (by positivity)) (by positivity)
def approx (n:ℕ):Levels:=(exists_approx n).choose
@[simp] lemma approx_lo (n:ℕ):(approx n).lo = -n:=(exists_approx n).choose_spec.1
@[simp] lemma approx_hi (n:ℕ):(approx n).hi=n:=(exists_approx n).choose_spec.2.1
lemma approx_mesh (n:ℕ):(approx n).mesh≤1/(n+1:ℝ) :=
  (exists_approx n).choose_spec.2.2
lemma tendsto_approx_mesh:Tendsto (fun n=>(approx n).mesh) atTop (𝓝 0) :=
  squeeze_zero (fun _=>mesh_nonneg _) approx_mesh tendsto_one_div_add_atTop_nhds_zero_nat
variable {X:Type*} [Flags X] [CutTheory X]
lemma round_clip (x:X):g.round (clip x g.lo g.hi)=g.round x:=by
  apply (g.supports_round _).ext (g.supports_round _)
  intro i
  rw [cut_round,cut_round,cut_clip,
    ite_eq_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i))),ite_eq_left (g.le_hi _)]
lemma round_le {x:X} (h:anchor g.lo≤x):g.round x≤x:=by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k =>
    rw [anchor_le_iff.mp ((anchor_mono k).trans h)]
    exact le_top
  | hi k=>rw [(g.supports_round x).hi k];exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r,cut_round]
    exact antitone_cut x r
lemma le_shift_round {x:X} (h:x≤anchor g.hi):x ≤ shift (g.round x) g.mesh:=by
  apply le_iff_cut.mpr
  intro t
  rw [cut_shift]
  obtain ⟨t,rfl⟩:=(Equiv.addRight g.mesh).surjective t
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  cases t using g.cases with
  | lo k=>rw [(g.supports_round x).lo k];exact le_top
  | hi k =>
    rw [le_anchor_iff.mp h _ (k.trans_le (le_add_of_nonneg_right g.mesh_nonneg))]
    exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r,cut_round]
    apply antitone_cut
    have h:=g.jump_le i
    unfold jump at h
    linarith
lemma dist_round {x:X} (h:InCap g.lo g.hi x) :
    dist (g.round x) x ≤ √(rate X)*g.mesh:=by
  apply (dist_mono_left (g.round_le h.1) (g.le_shift_round h.2)).trans_eq
  rw [dist_comm,dist_to_shift,abs_of_nonneg g.mesh_nonneg]
lemma dist_round_clip (x:X) :
    dist (g.round x) (clip x g.lo g.hi) ≤ √(rate X)*g.mesh:=by
  simpa only [round_clip] using g.dist_round (inCap_clip x g.lo_le_hi)
lemma tendsto_round_of_clip {ι:Type*} {l:Filter ι} {s:ι→Levels}
    (hm:Tendsto (fun i=>(s i).mesh) l (𝓝 0)) {x:ι→X} {a:X}
    (h:Tendsto (fun i=>clip (x i) (s i).lo (s i).hi) l (𝓝 a)) :
    Tendsto (fun i=>(s i).round (x i)) l (𝓝 a):=by
  apply h.congr_dist
  refine squeeze_zero (fun _=>dist_nonneg)
    (fun _=>(dist_comm ..).trans_le (dist_round_clip ..)) ?_
  simpa only [mul_zero] using hm.const_mul (√(rate X))
lemma tendsto_round_approx (x:X):Tendsto (fun n=>(approx n).round x) atTop (𝓝 x):=by
  apply tendsto_round_of_clip tendsto_approx_mesh
  simp only [approx_lo,approx_hi]
  exact (bt_tight x).tendsto_clip.comp tendsto_natCast_atTop_atTop
end OAI.NumberTheory.RFS.Levels
end
noncomputable section
namespace OAI.NumberTheory.RFS.Levels
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {K:Type} [Field K] (g:Levels) {p:Nat.Primes} {L M:Type*}
variable (f:VPlace K p→Fin g.n→L)
def step (v:VPlace K p) (i:Fin g.n):Move K L where
  v:=⟨p,v⟩
  d:=g.jump i
  nonneg:=(g.jump_pos i).le
  X:=f v i
@[simp] lemma step_v (v i):(g.step f v i).v=⟨p,v⟩:=rfl
@[simp] lemma step_d (v i):(g.step f v i).d=g.jump i:=rfl
@[simp] lemma step_X (v i):(g.step f v i).X=f v i:=rfl
variable [NumberField K]
def burst (i:Fin g.n):History K L :=
  Finset.univ.toList.map fun v=>g.step f v i
lemma mem_burst {m i}:m∈g.burst f i ↔ ∃ v,m=g.step f v i:=by
  simp [burst,eq_comm]
def rush (j:Fin (g.n+1)):History K L :=
  (((List.ofFn (g.burst f)).take j.val).reverse).flatten
@[simp] lemma rush_zero:g.rush f 0 = []:=by simp [rush]
lemma rush_succ (i:Fin g.n) :
    g.rush f i.succ=g.burst f i ++ g.rush f i.castSucc:=by
  simp [rush,List.take_succ_eq_append_getElem
    (show i.val<(List.ofFn (g.burst f)).length from by simp)]
def rounds:History K L:=g.rush f (.last _)
lemma rounds_eq:g.rounds f=(List.ofFn (g.burst f)).reverse.flatten:=by
  rw [rounds,rush,List.take_of_length_le (by simp)]
lemma mem_rounds {m}:m∈g.rounds f ↔ ∃ v i,m=g.step f v i:=by
  rw [rounds_eq]
  rw [exists_comm]
  simp [mem_burst]
@[simp] lemma on_rounds (P:L→Prop) :
    (g.rounds f).On P ↔ ∀ v i,P (f v i):=by
  constructor
  · intro h v i
    exact h _ ((g.mem_rounds f).mpr ⟨v,i,rfl⟩)
  · intro h m hm
    obtain ⟨v,i,rfl⟩:=(g.mem_rounds f).mp hm
    exact h v i
lemma rounds_at:(g.rounds f).At (fun w=>w.1=p):=by
  intro m hm
  obtain ⟨v,i,rfl⟩:=(g.mem_rounds f).mp hm
  rfl
lemma instCut_rounds (a:L→M) :
    (g.rounds f).instCut a=g.rounds (fun v i=>a (f v i)):=by
  rw [rounds_eq,rounds_eq]
  simp only [History.instCut,List.map_flatten,List.map_reverse,List.map_ofFn,burst,
    Function.comp_def,List.map_map]
  rfl
lemma sum_rounds {A:Type*} [AddCommMonoid A] (a:Move K L→A) :
    ((g.rounds f).map a).sum = ∑ v, ∑ i,a (g.step f v i):=by
  rw [rounds_eq,Finset.sum_comm]
  simp only [List.map_flatten,List.sum_flatten,List.map_reverse,List.map_ofFn,List.sum_reverse,
    List.sum_ofFn,burst,Function.comp_apply,List.map_map,Finset.sum_map_toList]
lemma cost_rounds:(g.rounds f).cost=g.hi - g.lo:=by
  simp only [History.cost,sum_rounds,Move.cost,step_d,step_v, ← Finset.mul_sum,sum_jump,
    ← Finset.sum_mul,VPlace.sum_weight,one_mul]
lemma burst_split (i) (v:VPlace K p) :
    ∃ A B:History K L,
      g.burst f i=A ++ g.step f v i :: B ∧
      A.At (· ≠ ⟨p,v⟩)∧B.At (· ≠ ⟨p,v⟩):=by
  let h:=fun w=>g.step f w i
  have skips (l:List (VPlace K p)) (hl:v∉l) :
      History.At (· ≠ ⟨p,v⟩) (l.map h):=by
    intro m hm
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hm
    simpa [h] using show w≠v from fun e=>hl (e ▸ hw)
  obtain ⟨l,r,e⟩:=List.append_of_mem (show v∈Finset.univ.toList by simp)
  have nd:=Finset.nodup_toList (Finset.univ:Finset (VPlace K p))
  rw [e,List.nodup_append,List.nodup_cons] at nd
  refine ⟨l.map h,r.map h, ?_,
    skips _ (fun hl=>nd.2.2 v hl v List.mem_cons_self rfl),skips _ nd.2.1.1⟩
  rw [burst,e,List.map_append,List.map_cons]
variable {X:Type*} [Flags X] (Q:VPlace K p→X)
def moves:History K (Obj X):=g.rounds (fun v=>g.sample (Q v))
@[simp] lemma on_moves (P:Obj X→Prop) :
    (g.moves Q).On P ↔ ∀ v (i:Fin g.n),P (cut (Q v) (g i.succ)):=g.on_rounds _ P
lemma moves_at:(g.moves Q).At (fun w=>w.1=p):=g.rounds_at _
lemma instCut_moves (a:Obj X→M) :
    (g.moves Q).instCut a=g.rounds (fun v i=>a (cut (Q v) (g i.succ))) :=
  g.instCut_rounds _ a
lemma cost_moves:(g.moves Q).cost=g.hi - g.lo:=g.cost_rounds _
end OAI.NumberTheory.RFS.Levels
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval
variable {X:Type*} [Flags X] {x y:X}
variable {D:Set (Obj X)} {f:Obj X→ℝ}
structure SimpleOn (D:Set (Obj X)) (x:X):Prop where
  simple:Simple x
  mem (t:ℝ):cut x t∈D
lemma Simple.on_univ (hx:Simple x):SimpleOn univ x :=
  ⟨hx,fun _=>trivial⟩
lemma SimpleOn.shift (hx:SimpleOn D x) (a:ℝ):SimpleOn D (shift x a) :=
  ⟨hx.simple.shift a,fun t=>by rw [cut_shift];exact hx.mem _⟩
variable [CutTheory X]
lemma SimpleOn.top_mem (hx:SimpleOn D x):⊤ ∈ D:=by
  obtain ⟨t,ht⟩:=hx.simple.top_mem
  exact ht ▸ hx.mem t
lemma SimpleOn.bot_mem (hx:SimpleOn D x):⊥ ∈ D:=by
  obtain ⟨t,ht⟩:=hx.simple.bot_mem
  exact ht ▸ hx.mem t
lemma SimpleOn.dil (hx:SimpleOn D x) (a:ℝ):SimpleOn D (dil a x):=by
  refine ⟨hx.simple.dil a,fun t => ?_⟩
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha,cut_zero]
    split
    · exact hx.top_mem
    · exact hx.bot_mem
  · rw [cut_dil ha];exact hx.mem _
lemma SimpleOn.inf (hx:SimpleOn D x) (hy:SimpleOn D y) (hD:IsSublattice D) :
    SimpleOn D (x⊓y) :=
  ⟨hx.simple.inf hy.simple,fun t=>by
    rw [cut_inf];exact hD.infClosed (hx.mem _) (hy.mem _)⟩
lemma SimpleOn.sup (hx:SimpleOn D x) (hy:SimpleOn D y) (hD:IsSublattice D) :
    SimpleOn D (x⊔y) :=
  ⟨hx.simple.sup hy.simple,fun t=>by
    rw [cut_sup];exact hD.supClosed (hx.mem _) (hy.mem _)⟩
lemma SimpleOn.run (hx:SimpleOn D x) (hy:SimpleOn D y)
    (hD:IsSublattice D) (l:List ℝ) :
    SimpleOn D (Fold.run l (x,y)).1∧SimpleOn D (Fold.run l (x,y)).2:=by
  induction l with
  | nil=>exact ⟨hx,hy⟩
  | cons r l ih =>
    exact ⟨(ih.1.shift r).inf (ih.2.shift (-r)) hD,(ih.1.shift r).sup (ih.2.shift (-r)) hD⟩
lemma SimpleOn.spread_run (hx:SimpleOn D x) (hy:SimpleOn D y)
    (hD:IsSublattice D) (hf:f ⊥ = 0)
    (hs:∀ a∈D, ∀ b∈D,f (a⊓b)+f (a⊔b)≤f a+f b) (l:List ℝ) :
    spread f (Fold.run l (x,y)).1+spread f (Fold.run l (x,y)).2 ≤ spread f x+spread f y:=by
  induction l with
  | nil=>exact le_rfl
  | cons r l ih =>
    obtain ⟨a,b⟩:=hx.run hy hD l
    have h₁:=a.shift r
    have h₂:=b.shift (-r)
    apply (h₁.simple.spread_inf_sup h₂.simple hf
      (fun t=>hs _ (h₁.mem t) _ (h₂.mem t))).trans
    rw [a.simple.spread_shift hf,b.simple.spread_shift hf]
    exact (le_of_eq (by ring)).trans ih
variable [ScoreTheory X]
lemma SimpleOn.cadd (hx:SimpleOn D x) (hy:SimpleOn D y)
    (hD:IsSublattice D):SimpleOn D (cadd x y):=by
  obtain ⟨l,e⟩:=Coalesce.exists_run_one hx.simple hy.simple
  have h:=(hx.run hy hD l).1
  rw [e] at h
  exact h.dil 2
lemma Simple.cadd (hx:Simple x) (hy:Simple y):Simple (cadd x y) :=
  (hx.on_univ.cadd hy.on_univ isSublattice_univ).simple
lemma SimpleOn.chord (hx:SimpleOn D x) (hy:SimpleOn D y)
    (hD:IsSublattice D) (t:I):SimpleOn D (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t):=by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _) hD
lemma Simple.chord (hx:Simple x) (hy:Simple y) (t:I):Simple (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t) :=
  (hx.on_univ.chord hy.on_univ isSublattice_univ t).simple
lemma SimpleOn.spread_cadd_le (hx:SimpleOn D x) (hy:SimpleOn D y)
    (hD:IsSublattice D) (hf:f ⊥ = 0)
    (hs:∀ a∈D, ∀ b∈D,f (a⊓b)+f (a⊔b)≤f a+f b) :
    spread f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) ≤ spread f x+spread f y:=by
  obtain ⟨l,e⟩:=Coalesce.exists_run_one hx.simple hy.simple
  have h:=hx.spread_run hy hD hf hs l
  rw [e] at h
  rw [cadd_eq,spread_dil hf (by norm_num),two_mul]
  exact h
lemma SimpleOn.spread_chord_le (hx:SimpleOn D x) (hy:SimpleOn D y)
    (hD:IsSublattice D) (hf:f ⊥ = 0)
    (hs:∀ a∈D, ∀ b∈D,f (a⊓b)+f (a⊔b)≤f a+f b) (t:I) :
    spread f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t)≤(1 - (t:ℝ))*spread f x+t*spread f y:=by
  rw [chord_eq_cadd, ← spread_dil hf (sub_nonneg.mpr t.prop.2), ← spread_dil hf t.prop.1]
  exact (hx.dil _).spread_cadd_le (hy.dil _) hD hf hs
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory
variable {X:Type*} [Flags X]
namespace Levels
variable (g:Levels)
lemma iUnion_Ioc :
    (⋃ i:Fin g.n,Ioc (g i.castSucc) (g i.succ))=Ioc g.lo g.hi :=
  subset_antisymm (iUnion_subset fun _=>Ioc_subset_Ioc (g.lo_le _) (g.le_hi _))
    fun _ h=>mem_iUnion.mpr (g.exists_Ioc h.1 h.2)
lemma integral_eq {f:ℝ→ℝ} {a:Fin g.n→ℝ}
    (h:∀ (i:Fin g.n), ∀ t∈Ioc (g i.castSucc) (g i.succ),f t=a i) :
    (∫ t in Ioc g.lo g.hi,f t) = ∑ i,g.jump i*a i:=by
  rw [← g.iUnion_Ioc,integral_iUnion_fintype (fun _=>measurableSet_Ioc)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_congr_fun measurableSet_Ioc (show EqOn f (fun _=>a i) _
          from fun t ht=>h i t ht),
      setIntegral_const,Real.volume_real_Ioc, ← jump,max_eq_left (g.jump_pos i).le]
    rfl
  · rw [pairwise_disjoint_on]
    exact fun _ _ h=>Ioc_disjoint_Ioc_of_le (g.strictMono.monotone h)
  · intro i
    exact (integrable_const (a i)).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht=>(h i t ht).symm)
namespace Supports
variable [CutTheory X] {g} {x:X}
lemma spread_eq (h:g.Supports x) {f:Obj X→ℝ} (hf:f ⊥ = 0) :
    spread f x=g.lo*f ⊤ + ∑ i,g.jump i*f (cut x (g i.succ)):=by
  rw [h.simple.spread_eq hf h.cap]
  congr 1
  apply g.integral_eq
  intro i t ht
  rw [h.gap i ht.1 ht.2]
lemma len_eq (h:g.Supports x) :
    len x=g.lo*rate X + ∑ i,g.jump i*len (cut x (g i.succ)):=by
  rw [← spread_len,h.spread_eq len_bot, ← total_obj]
  rfl
lemma pair_eq [ScoreTheory X] (h:g.Supports x) (y:X) :
    pair x y=g.lo*len y + ∑ i,g.jump i*pair (ind (cut x (g i.succ))) y:=by
  rw [← spread_pair,h.spread_eq (by simp)]
  simp
lemma pair_ind_eq [ScoreTheory X] (h:g.Supports x) (a:Obj X) :
    pair x (ind a)=g.lo*len a + ∑ i,g.jump i*len (cut x (g i.succ)⊓a):=by
  simp only [h.pair_eq,len_ind,pair_ind]
end Supports
def index (t:ℝ):Fin (g.n+1) :=
  ({i | g i ≤ max g.lo t}:Finset _).max' ⟨0,by simp⟩
lemma le_index {i} {t}:i≤g.index t↔g i ≤ max g.lo t :=
  ⟨fun h=>(g.strictMono.monotone h).trans (Finset.mem_filter.mp
    (show g.index t∈({i | g i ≤ max g.lo t}:Finset _) from Finset.max'_mem ..)).2,
    fun h=>Finset.le_max' _ i (by simpa using h)⟩
def snap (t:ℝ):ℝ:=g (g.index t)
lemma snap_mem (t):g.snap t∈range g:=mem_range_self _
lemma lo_le_snap (t):g.lo≤g.snap t:=g.lo_le _
lemma snap_le_hi (t):g.snap t≤g.hi:=g.le_hi _
lemma le_snap_iff (i:Fin g.n) {s t} (l:g i.castSucc<s) (r:s≤g i.succ) :
    s≤g.snap t↔g i.succ≤t:=by
  calc
    s≤g.snap t↔g i.succ≤g.snap t :=
      ⟨fun h=>g.succ_le (l.trans_le h),fun h=>r.trans h⟩
    _↔_:=by
      rw [snap,g.strictMono.le_iff_le,le_index,le_max_iff,
        or_iff_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i)))]
lemma monotone_snap:Monotone g.snap :=
  fun _ _ h=>g.strictMono.monotone (g.le_index.mpr
    ((g.le_index.mp le_rfl).trans (by gcongr)))
variable [CutTheory X] {D:Set X} {x:X}
lemma round_score {μ:Measure (X→ℝ)} {c:ℝ} (h:ScoreLaw D μ c)
    (hx:x∈D) (hy:g.round x∈D) :
    ∀ᵐ ω ∂μ,ω (g.round x)=g.snap (ω x):=by
  have e (t:ℝ):∀ᵐ ω ∂μ,t≤ω (g.round x)↔t≤g.snap (ω x):=by
    have k:=h.seen_cut hy t
    cases t using g.cases with
    | lo l =>
      rw [(g.supports_round x).lo l] at k
      filter_upwards [h.seen_top.symm.trans k] with ω hw using
        iff_of_true (hw.mp (mem_univ ω)) (l.trans (g.lo_le_snap _))
    | hi l =>
      rw [(g.supports_round x).hi l] at k
      filter_upwards [k.symm.trans h.seen_bot] with ω hw using
        iff_of_false (fun hm=>hw.mp hm) (not_le.mpr ((g.snap_le_hi _).trans_lt l))
    | gap i l r =>
      rw [(g.supports_round x).gap i l r,cut_round] at k
      filter_upwards [k.symm.trans (h.seen_cut hx _)] with ω hw using
        hw.trans (g.le_snap_iff i l r).symm
  filter_upwards [ae_all_iff.mpr fun q:ℚ=>e q] with ω hw
  apply le_antisymm <;> by_contra! lt <;> obtain ⟨q,l,r⟩:=exists_rat_btwn lt
  · exact l.not_ge ((hw q).mp r.le)
  · exact l.not_ge ((hw q).mpr r.le)
variable {g}
lemma Supports.score_mem (p:g.Supports x) {μ:Measure (X→ℝ)} {c:ℝ}
    (h:ScoreLaw D μ c) (hx:x∈D):∀ᵐ ω ∂μ,ω x∈range g:=by
  have e:=g.round_score h hx (p.round.symm ▸ hx)
  rw [p.round] at e
  exact e.mono fun ω h=>h.symm ▸ g.snap_mem _
lemma supports_of_ae (h:∀ᵐ t ∂displ 0 x,t∈range g) :
    g.Supports x:=by
  intro s t hst
  have e:len (cut x s)=len (cut x t):=by
    simp only [← tail_displ]
    apply measureReal_congr
    filter_upwards [h] with r hr
    obtain ⟨i,rfl⟩:=hr
    exact hst i
  rcases le_total s t with k|k
  · exact (eq_of_len_eq (antitone_cut x k) e.symm).symm
  · exact eq_of_len_eq (antitone_cut x k) e
lemma exists_range {S:Set ℝ} (hs:S.Finite) (hn:S.Nonempty):∃ g:Levels,range g=S:=by
  let:=hs.fintype
  have:=hn.coe_sort
  obtain ⟨n,hk⟩:=Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=S)).ne'
  let e:=Fintype.orderIsoFinOfCardEq S hk
  refine ⟨⟨n,fun i=>e i,e.strictMono⟩,subset_antisymm (range_subset_iff.mpr
    (fun i=>(e i).property)) (fun x hx=>⟨e.symm ⟨x,hx⟩, ?_⟩)⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
end Levels
variable [CutTheory X] [ScoreTheory X]
lemma Simple.levels {x:X} (h:Simple x):∃ g:Levels,g.Supports x:=by
  obtain ⟨S,hs⟩:=h.finite_displ
  obtain ⟨g,hg⟩:=Levels.exists_range (S.finite_toSet.insert 0) (insert_nonempty ..)
  exact ⟨g,Levels.supports_of_ae (by rw [hg];exact hs.mono fun _=>Or.inr)⟩
lemma exists_common_levels {ι:Type*} [Finite ι] {x:ι→X} (h:∀ i,Simple (x i)) :
    ∃ g:Levels, ∀ i,g.Supports (x i):=by
  choose f hf using fun i=>(h i).levels
  obtain ⟨g,hg⟩:=Levels.exists_range
    ((finite_iUnion fun i=>finite_range (f i)).insert 0) (insert_nonempty ..)
  exact ⟨g,fun i=>(hf i).mono (by
    rw [hg]
    exact (subset_iUnion (fun j=>range (f j)) i).trans (subset_insert ..))⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Set
variable {I J:Set ℕ} {e f:ℕ ↪ ℕ}
namespace Based
lemma agree_iff {g:Equiv.Perm TapeBits} (h:Based g I) (x y:TapeBits) :
    Agree I x y↔Agree I (g x) (g y) :=
  ⟨fun e=>h.agree e,fun k=>by simpa using h.symm.agree k⟩
end Based
namespace Gate
lemma rename_trans (e f:ℕ ↪ ℕ) (g:Gate) :
    rename (e.trans f) g=rename f (rename e g):=by
  refine ext fun x=>funext fun k => ?_
  by_cases hf:k∈range f
  · obtain ⟨j,rfl⟩:=hf
    rw [rename_eval]
    by_cases he:j∈range e
    · obtain ⟨i,rfl⟩:=he
      rw [rename_eval e]
      exact rename_eval (e.trans f) _ _ _
    · rw [rename_out e _ _ he]
      exact rename_out _ _ _ fun ⟨i,hi⟩=>he ⟨i,f.injective hi⟩
  · rw [rename_out f _ _ hf]
    exact rename_out _ _ _ fun ⟨i,hi⟩=>hf ⟨_,hi⟩
@[simp] lemma rename_refl (g:Gate):rename (.refl ℕ) g=g :=
  ext fun x=>funext fun i=>rename_eval (.refl ℕ) g x i
lemma On.rename_congr {g:Gate} (h:g.On I) (ef:EqOn e f I) :
    Gate.rename e g=Gate.rename f g:=by
  refine ext fun x=>funext fun j => ?_
  by_cases hj:j∈e '' I
  · obtain ⟨i,hi,rfl⟩:=hj
    rw [rename_eval,ef hi,rename_eval]
    exact h.agree (fun _ hk=>congrArg x (ef hk)) _ hi
  · rw [(h.rename e).out _ hj,(h.rename f).out]
    rwa [← ef.image_eq]
def Addr (g:Gate) (p:Equiv.Perm ℕ):Prop :=
  ∀ x i,g x (p i)=x i
lemma Addr.mul_eq {g:Gate} {p:Equiv.Perm ℕ} (a:g.Addr p) (h:Gate) :
    g*h=rename p.toEmbedding h*g:=by
  refine ext fun x=>funext fun j => ?_
  obtain ⟨i,rfl⟩:=(show Function.Surjective p.toEmbedding from p.surjective) j
  rw [mul_apply,mul_apply,rename_eval,
    show g x ∘ p.toEmbedding=x from funext (a x)]
  exact a _ _
lemma exists_addr (p:Equiv.Perm ℕ) (h:∀ i∉I,p i=i) (fin:I.Finite) :
    ∃ g:Gate,g.On I∧g.Addr p:=by
  let t:=Equiv.arrowCongr p (Equiv.refl Bool)
  have ht:Based t I:={
    out:=fun x i hi=>congrArg x (p.symm_apply_eq.mpr (h i hi).symm)
    agree:=fun {_ _} e i hi=>e (p.symm i) (by
      by_contra hn
      have eq:=h _ hn
      rw [p.apply_symm_apply] at eq
      exact hn (eq ▸ hi))
  }
  exact ⟨⟨t,fin.toFinset,by rwa [fin.coe_toFinset]⟩,ht,
    fun x i=>congrArg x (p.symm_apply_apply i)⟩
lemma exists_addr_between (e f:ℕ ↪ ℕ) (fin:I.Finite) :
    ∃ g:Gate,g.On (e '' I ∪ f '' I) ∧
      ∃ p:Equiv.Perm ℕ,g.Addr p ∧ ∀ i∈I,p (e i)=f i:=by
  classical
  let S:=e '' I ∪ f '' I
  let E:I→S:=fun i=>⟨e i,.inl ⟨i,i.property,rfl⟩⟩
  let F:I→S:=fun i=>⟨f i,.inr ⟨i,i.property,rfl⟩⟩
  have:=fin.fintype
  obtain ⟨p,h⟩:=Equiv.Perm.exists_extending_pair E F
    (fun _ _ k=>Subtype.ext (e.injective (congrArg Subtype.val k)))
    (fun _ _ k=>Subtype.ext (f.injective (congrArg Subtype.val k)))
  obtain ⟨g,on,addr⟩:=exists_addr (I:=S) (Equiv.Perm.ofSubtype p)
    (fun _ hi=>Equiv.Perm.ofSubtype_apply_of_not_mem p hi)
    ((fin.image e).union (fin.image f))
  refine ⟨g,on,_,addr,fun i hi => ?_⟩
  change Equiv.Perm.ofSubtype p (E ⟨i,hi⟩)=_
  simp [h,F]
end Gate
namespace Chamber
lemma ext {a b:Chamber} (h:a.gate=b.gate) (k:a.vec=b.vec):a=b:=by
  cases a;cases b;cases h;cases k;rfl
lemma rename_trans (z:Chamber) (e f:ℕ ↪ ℕ) :
    z.rename (e.trans f)=(z.rename e).rename f :=
  Chamber.ext (Gate.rename_trans ..) (Finsupp.embDomain_trans_apply ..)
@[simp] lemma rename_refl (z:Chamber):z.rename (.refl ℕ)=z :=
  Chamber.ext (Gate.rename_refl _) (by simp [Finsupp.embDomain_refl])
lemma On.rename_congr {z:Chamber} (h:z.On I) (ef:EqOn e f I) :
    z.rename e=z.rename f:=by
  refine Chamber.ext (h.gate.rename_congr ef) ?_
  simp only [vec_rename,Finsupp.embDomain_eq_mapDomain]
  exact Finsupp.mapDomain_congr (fun _ hi=>ef (h.support hi))
lemma On.rename_eq {z:Chamber} (h:z.On I) (he:EqOn e id I) :
    z.rename e=z :=
  (h.rename_congr (f := .refl _) he).trans (rename_refl _)
def bits (z:Chamber):Finset ℕ:=z.gate.bits ∪ z.vec.support
lemma on_iff (z:Chamber):z.On I ↔ ↑z.bits ⊆ I:=by
  rw [bits,Finset.coe_union,union_subset_iff, ← Gate.on_iff]
  exact ⟨fun h=>⟨h.gate,h.support⟩,fun h=>⟨h.1,h.2⟩⟩
lemma on_bits (z:Chamber):z.On z.bits :=
  z.on_iff.mpr (Subset.refl _)
end Chamber
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
def pads:=p.pad.card*log 2
def unprotected := ∑ i∈p.d.unpad,(p.band i).ell
lemma effective :
    p.t.fuel K p.v≤p.cap - p.u*(p.unprotected+p.pads)+p.eps:=by
  have g:((Module.finrank ℚ K:ℕ):ℝ)*(p.v - rdLog K/2 - p.t.L*p.eps) - p.t.m*p.t.b.ell ≤
      p.size - (p.unprotected+p.pads):=p.good.entropy
  rw [cap,u,Wing.fuel]
  have d:0<((Module.finrank ℚ K:ℕ):ℝ):=by exact zero_lt_one.trans_le (deg_one K)
  have l:0<(p.t.L:ℝ):=by exact (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t)))
  field_simp
  linarith
def inner:=p.v+p.t.L*p.eps
def outer:=p.v+p.t.L*if p.soft then p.C*p.g else p.eps
namespace Trial
variable {p} {ι:K →+* F} [Fintype N]
variable (s:p.Trial P ι N)
def delta (z:s.β) (i):=(s.read i - s.goal i) z
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Nonempty N] (c:p.Comfortable P ι)
include c
lemma pin {z:Desk P s.β}
    (h:Holds s.y z id) (pad:∀ i∈p.pad,Mark ι (p.band i) 1 z (s.goal i)) :
    p.t.eu K N*z.H s.delta ≤ ∑ i,p.limit i+p.u*p.unprotected:=by
  classical
  let e (i):=if i∈p.d.unpad then (p.band i).ell else 0
  have b (i):z.H (s.read i - s.goal i)≤(Fintype.card N:ℝ)*(p.shelf i+e i):=by
    unfold e
    split
    · exact c.plain (s.aim i)
    · rename_i f
      have hi:i∈p.pad:=by simpa [Encoder.Design.unpad,Plan.d] using f
      rw [add_zero]
      exact c.marked (s.aim i) (((s.marked i).holds h).sub (pad i hi))
  apply (mul_le_mul_of_nonneg_left
    ((joint_cap z (fun i=>s.read i - s.goal i)).trans
      (Finset.sum_le_sum fun i _=>b i)) (by exact (p.t.eu_pos (K:=K) N).le)).trans
  have sum : ∑ i,e i=p.unprotected:=by simp [e,unprotected]
  simp_rw [limit]
  rw [←Finset.mul_sum,p.emul,Finset.sum_add_distrib,sum,mul_add,Finset.mul_sum]
lemma slim :
    ∃ H,s.rig.Slim p.inner H∧p.t.fuel K p.v - 12*p.eps≤p.t.eu K N*H:=by
  obtain ⟨b,z,band,d,h,f,m⟩ :=
    land ι s.y p.pad s.goal p.band p.good.ratio p.eps_pos.1
  let r:=z.reveal s.delta
  have special (x:Desk P s.β) (hx:r.k.Carries id x id) :
      x.Vanish (s.Y - s.Z)∧(x.Vanish s.Z→x.e=0):=by
    have hz:=r.kernel.carry.trans hx
    refine s.run.specialize x (h.trans hz) (fun i => ?_) (fun i hi l=>⟨_,(band i).2,?_⟩)
    · exact (r.kernel.vanish.carry (hx.comp s.delta)).comp (fun a=>a i)
    · exact (m i hi l).carry (hz.comp (fun a=>s.goal i a l))
  have richSignal:r.k.H s.Z=r.k.e:=full_signal (fun x hx=>(special x hx).2)
  refine ⟨_,⟨r.k,r.kernel.dom.trans d,s.Z,(special _ (.refl _ _)).1,s.run.slim,richSignal.ge⟩,?_⟩
  have loss:=s.pin c (.of_dom h d) (fun i hi=>(m i hi).narrow (band i).1)
  have e:=mul_le_mul_of_nonneg_left f (p.t.eu_pos (K:=K) N).le
  rw [mul_add,p.emul] at e
  change _≤_+p.u*(p.pads+p.eps) at e
  have tiny:p.u*p.eps≤p.eps:=by unfold u;exact mul_le_of_le_one_left p.eps_pos.1.le (one_div_le_one_div_of_le (by norm_num) (one_le_mul_of_one_le_of_one_le (deg_one K) ((mL p.t).1.trans (Lm p.t))) |>.trans (by norm_num))
  rw [r.kernel.e]
  linarith [s.entropy,p.effective,loss,e,tiny]
end Trial
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
structure Ready (P:Setup F S) (ι:K →+* F) (extra:ℝ):Prop where
  available:p.Available P ι
  works:p.Works P ι
  comfortable:p.Comfortable P ι
  margin:Nonempty (p.Margin P ι extra)
def feeFor (Δ:ℝ) :=
  100*p.C*p.eps+2*p.eps+(p.quote - p.t.q)*Δ+p.toll*(10*p.eps) +
    p.spread*(Δ+10*p.eps)
lemma shift {a b:ℝ} (gap:a≤b - p.g) :
    exp b+exp a≤exp (b+p.t.L*p.eps):=by
  have u:exp a≤exp b*p.eps:=by unfold eps;(rw [← Real.exp_add];exact Real.exp_le_exp.mpr gap)
  rw [exp_add]
  have e:p.eps+1≤exp (p.t.L*p.eps):=by linarith [mul_le_mul_of_nonneg_right ((mL p.t).1.trans (Lm p.t)) p.eps_pos.1.le,Real.add_one_le_exp (p.t.L*p.eps)]
  nlinarith [e,u,exp_pos b]
lemma fit_clip :
    exp p.inner+exp (p.v-p.g)≤exp (p.v+2*p.t.L*p.eps):=by
  rw [show p.v+2*p.t.L*p.eps=p.inner+p.t.L*p.eps by unfold inner;ring]
  exact p.shift (by unfold inner;linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.t.L) p.eps_pos.1.le])
variable {p} {ι:K →+* F} [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] {extra:ℝ} {w w':ℝ}
private lemma Trial.clipped [Fintype N] [Nonempty N] (s:p.Trial P ι N)
    {x:Batch.On P K N} (fx:p.t.Fly ι w x.batch)
    {H} (slim:s.rig.Slim p.inner H) (b:p.t.fuel K p.v - 12*p.eps≤p.t.eu K N*H)
    (big:4*HR.rad K/exp (p.v - p.g)≤p.eps) :
    ∃ y:Batch P K,p.t.Fly ι (p.v-p.g) y∧p.t.h y≤p.t.h x.batch ∧
      p.t.deficit (p.v-p.g) y≤p.t.gain x s.rig+16*p.eps:=by
  obtain ⟨y,f,c,d⟩:=Wing.clip fx slim p.fit_clip (by exact (div_le_one (Real.exp_pos _)).mp (big.trans p.eps_pos.2))
  refine ⟨y,f,c,d.trans ?_⟩
  let v:=p.v+2*p.t.L*p.eps
  have fuel:p.t.fuel K v - p.t.fuel K p.v=2*p.eps:=by
    rw [Wing.fuel_sub]
    unfold v
    have l:0<(p.t.L:ℝ):=by exact (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t)))
    field_simp;ring
  have big':4*HR.rad K/exp v≤p.eps:=by (apply le_trans _ big;apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (HR.rad_pos K).le) (Real.exp_pos _) (Real.exp_le_exp.mpr _);unfold v;linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.t.L) p.eps_pos.1.le,p.large,p.abs])
  have err:(4*HR.rad K/exp v+4*HR.rad K/exp (p.v-p.g))/p.t.L≤2*p.eps:=by
    (rw [div_le_iff₀ (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t)))];linarith [mul_le_mul_of_nonneg_right ((mL p.t).1.trans (Lm p.t)) p.eps_pos.1.le])
  linarith
lemma advance (r:p.Ready P ι extra)
    (fit:exp w+exp p.outer≤exp w')
    (h:LP.Pair) (hh:h∈p.t.lot P ι w) :
    ∃ Δ:ℝ,0≤Δ ∧
    ∃ h'∈p.t.lot P ι w',
      h'.x≤h.x+p.feeFor Δ+extra ∧
      h'.d=h.d - Δ+(w'-w)/p.t.L ∧
      h'.d≤12*p.eps+(w'-p.v)/p.t.L ∧
      (4*HR.rad K/exp (p.v - p.g)≤p.eps →
        ∃ k∈p.t.lot P ι (p.v - p.g),
          k.d≤Δ+16*p.eps ∧
          k.x≤h.x+p.t.q*((w - (p.v-p.g))/p.t.L+k.d - h.d)):=by
  obtain ⟨x,fx,rfl⟩:=hh
  let N:=x.I×Fin p.period
  let z:=x.spread (Equiv.refl N)
  have cp:x.Copy z.batch:=x.copy_spread _
  obtain ⟨s⟩:=trial (N:=N) r.available r.works (by simp [N])
  obtain ⟨m⟩:=r.margin
  obtain ⟨H,slim,b⟩:=s.slim r.comfortable
  obtain ⟨j⟩:=Swap.make z.desk z.inj s.rig
  obtain ⟨u,fu,e,c⟩:=Wing.step (fx.copy cp) j (s.bid r.comfortable m)
    s.run.tag s.run.size fit p.eps_pos.1
  refine ⟨_,p.t.gain_nonneg z s.rig,_,⟨u,fu,rfl⟩,?_,?_,?_,?_⟩ <;>
    dsimp only [Wing.pair]
  · apply le_trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      s.settled r.comfortable m i _ (j.shot i) (j.standby i))).trans c)
    unfold feeFor charge
    linarith [(p.t.copy cp).2.2]
  · rw [Wing.deficit,Wing.deficit,e,(p.t.copy cp).1,
      ←p.t.fuel_sub (K:=K)]
    ring
  · rw [Wing.deficit,e,←p.t.fuel_sub (K:=K)]
    linarith [b,(mul_le_mul_of_nonneg_left (Rig.income slim) (p.t.eu_pos (K:=K) N).le).trans (p.t.gain_lower z s.rig)]
  · intro big
    obtain ⟨y,f,q,d⟩:=s.clipped (fx.copy cp) slim b big
    refine ⟨_,⟨y,f,rfl⟩,d,?_⟩
    dsimp only [Wing.pair,Wing.deficit,Wing.cost]
    rw [←p.t.fuel_sub (K:=K)]
    linarith [q,(p.t.copy cp).2.1]
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
structure Tune (p:Plan K) (u A:ℝ):Prop where
  constant:10000*p.C≤A
  large:A≤u
  double:p.g=2*u
namespace Tune
variable {p:Plan K} {u A:ℝ} (t:p.Tune u A)
include t
lemma bounds:1≤u∧10000*p.C≤A∧A≤u∧p.g=2*u :=
  ⟨by linarith [t.constant,t.large,p.abs],t.constant,t.large,t.double⟩
lemma tiny:20*p.eps≤exp (-u):=by
  unfold eps
  (rw [t.double];apply (mul_le_mul_of_nonneg_right (show 20≤exp u by linarith [t.constant,t.large,p.abs,Real.add_one_le_exp u]) (Real.exp_pos _).le).trans;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith))
lemma soft_fee (soft:p.soft=true) {Δ} (nn:0≤Δ) :
    p.feeFor Δ≤exp (-u)*(1+Δ):=by
  have s:p.spread≤3*p.eps:=by
    have f:p.fee≤p.eps:=by simpa only [ite_eq_left soft,eps] using p.good.fee_le
    unfold spread θ;linarith
  have m:1000*p.C*p.eps≤exp (-u):=by
    unfold eps
    (rw [t.double];apply (mul_le_mul_of_nonneg_right (show 1000*p.C≤exp u by linarith [t.constant,t.large,p.abs,Real.add_one_le_exp u]) (Real.exp_pos _).le).trans;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith))
  have n:p.spread*(10*p.eps)≤30*p.eps:=by linarith [mul_le_mul_of_nonneg_right s p.eps_pos.1.le,mul_le_mul_of_nonneg_left p.eps_pos.2 p.eps_pos.1.le]
  rw [feeFor,quote,ite_eq_left soft,add_sub_cancel_left,toll]
  linarith [mul_le_mul_of_nonneg_right s nn,mul_le_mul_of_nonneg_right t.tiny nn,mul_le_mul_of_nonneg_right p.abs p.eps_pos.1.le,p.eps_pos.1,mul_nonneg p.eps_pos.1.le nn]
lemma crude_fee (hard:p.soft=false) {Δ} (nn:0≤Δ) :
    p.feeFor Δ≤500*(p.C*u^2)*(Δ+p.eps):=by
  have c:p.C≤p.C*u^2:=by exact le_mul_of_one_le_right (zero_le_one.trans p.abs) (one_le_pow₀ t.bounds.1)
  have f:p.fee≤4*(p.C*u^2):=by
    apply p.good.fee_le.trans
    rw [ite_eq_right (by simp [hard]),t.double]
    exact le_of_eq (by ring)
  generalize p.C*u^2=v at c f ⊢
  have s:p.spread≤10*v:=by unfold spread θ;linarith [p.eps_pos.2,p.abs]
  rw [feeFor,quote,ite_eq_right (by simp [hard]),toll]
  linarith [mul_le_mul_of_nonneg_right c p.eps_pos.1.le,mul_le_mul_of_nonneg_right c nn,mul_le_mul_of_nonneg_right s p.eps_pos.1.le,mul_le_mul_of_nonneg_right s nn,mul_le_mul_of_nonneg_right (p.abs.trans c) p.eps_pos.1.le,mul_le_mul_of_nonneg_right (p.abs.trans c) nn,mul_nonneg (Protocols.rate p.t).1.le nn,p.eps_pos.1]
lemma hard_fee (hard:p.soft=false) {Δ d} (nn:0≤Δ)
    (b:Δ≤d+3*p.eps+3*u/p.t.L) :
    p.feeFor Δ≤(A*u^4)*(max 0 d+exp (-u)+(p.t.L:ℝ)⁻¹):=by
  apply (t.crude_fee hard nn).trans
  have i:d≤3*u*max 0 d:=by (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith [t.bounds])
  have j:4*p.eps≤3*u*exp (-u):=by linarith [t.tiny,mul_le_mul_of_nonneg_right t.bounds.1 (Real.exp_pos (-u)).le,p.eps_pos.1]
  have x:Δ+p.eps≤3*u*(max 0 d+exp (-u)+(p.t.L:ℝ)⁻¹):=by grind
  apply (mul_le_mul_of_nonneg_left x (by (have k:=p.abs;positivity))).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by (have h:=t.bounds.1;have b:=p.abs;linarith [mul_le_mul_of_nonneg_right t.constant (show 0≤u^4 by positivity),mul_le_mul_of_nonneg_left h (show 0≤p.C*u^3 by positivity),show 0≤p.C*u^3 by positivity])) (by positivity)
end Tune
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
def Safe (P:Setup F S) (ι:K →+* F) (m:ℕ) (ε w:ℝ) :=
  ∀ w'≥w, ∀ t:Wing,t.m=m → ∀ h∈t.lot P ι w', -ε≤h.d
open Filter Analytic
lemma safe (P:Setup F S) [IsGalois ℚ K] [Destruction P]
    (ι:K →+* F) (m:ℕ) (ε:ℝ) (p:0<ε) :
    ∀ᶠ w in atTop,Safe P ι m ε w:=by
  obtain ⟨w,h⟩:=eventually_atTop.mp (Wing.floor P ι m p)
  filter_upwards [eventually_ge_atTop w] with z b v c t e l s
  obtain ⟨x,f,rfl⟩:=s
  exact h _ (b.trans c) t e x f
namespace Plan
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] {ι:K →+* F}
variable {p:Plan K} {u A extra w:ℝ} (t:p.Tune u A)
variable (floor:Safe P ι p.t.m p.eps w)
include t floor
lemma hard (r:p.Ready P ι extra) (hmode:p.soft=false)
    (v:p.v∈Set.Icc (w+p.g) (w+p.g+1))
    (h) (hh:h∈p.t.lot P ι w) :
    ∃ w',w≤w' ∧ ∃ h'∈p.t.lot P ι w',h'.d≤exp (-u) ∧
      h'.x≤h.x+(A*u^4)*(max 0 h.d+exp (-u)+(p.t.L:ℝ)⁻¹)+extra:=by
  let w':=p.outer+p.t.L*p.eps
  have o:p.outer=p.v+p.t.L*p.eps:=by rw [outer,ite_eq_right (by simp [hmode])]
  have fit:exp w+exp p.outer≤exp w':=by
    rw [add_comm]
    exact p.shift (by linarith [v.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.t.L) p.eps_pos.1.le])
  have le:w≤w':=by (unfold w';linarith [v.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.t.L) p.eps_pos.1.le,p.large,p.abs])
  have d:(w'-p.v)/p.t.L=2*p.eps:=by
    have:w' - p.v=p.t.L*(2*p.eps):=by linarith
    rw [this,mul_div_cancel_left₀ _ (by exact (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t))).ne')]
  obtain ⟨Δ,nn,k,m,x,e,b,_⟩:=advance r fit h hh
  have i:(p.v-w)/p.t.L≤3*u/p.t.L :=
    div_le_div_of_nonneg_right (by linarith [v.2,t.bounds]) (by positivity)
  have cap:Δ≤h.d+3*p.eps+3*u/p.t.L:=by
    (rw [sub_div] at e i d;linarith [floor _ le _ rfl k m])
  exact ⟨w',le,k,m,by linarith [t.tiny,p.eps_pos.1],
    by linarith [x,t.hard_fee hmode nn cap]⟩
lemma soft_step (r:p.Ready P ι 0) (hmode:p.soft=true)
    (v:p.v∈Set.Icc (w - p.t.L*(8*p.C*u)) (w - p.t.L*(8*p.C*u)+1))
    {W price:ℝ} (q:p.t.q≤2*price)
    (width:W≤p.v - p.g)
    (big:4*HR.rad K/exp (p.v - p.g)≤p.eps)
    (h) (hh:h∈p.t.lot P ι w) :
    ∃ w',W≤w' ∧ ∃ h'∈p.t.lot P ι w',
    ∃ w'',W≤w'' ∧ ∃ h''∈p.t.lot P ι w'',
    ∃ Δ:ℝ,0≤Δ ∧
      Δ≤h.d+exp (-u) ∧
      h'.d≤h.d - Δ+exp (-u) ∧
      h'.d≤A*u ∧
      h'.x≤h.x+exp (-u)*(1+Δ) ∧
      h''.d≤Δ+exp (-u) ∧
      h''.x≤h.x+A*price*u:=by
  let w':=w+p.t.L*p.eps
  have c:u≤p.C*u:=by exact le_mul_of_one_le_left (zero_le_one.trans t.bounds.1) p.abs
  have le:w≤w':=by exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.t.L) p.eps_pos.1.le)
  have o:p.outer=p.v+p.t.L*(2*p.C*u):=by
    rw [outer,ite_eq_left hmode,t.double];ring
  have gap:p.outer≤w - p.g:=by linarith [t.bounds,v.2,mul_le_mul_of_nonneg_right ((mL p.t).1.trans (Lm p.t)) (show 0≤p.C*u by linarith [t.bounds])]
  have lo:W≤w:=by nlinarith [gap,width,o,t.bounds,c]
  have fit:exp w+exp p.outer≤exp w':=p.shift gap
  obtain ⟨Δ,n,k,m,x,e,b,hclip⟩:=advance r fit h hh
  have d:(w'-w)/p.t.L=p.eps:=by
    unfold w';rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (by exact (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t))).ne')]
  have i:(w-p.v)/p.t.L≤8*p.C*u :=
    (div_le_iff₀' (by exact (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t))))).mpr (by linarith [v.1])
  have j:p.g/p.t.L≤2*u:=by (rw [div_le_iff₀ (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t)))];linarith [t.bounds,mul_le_mul_of_nonneg_left ((mL p.t).1.trans (Lm p.t)) (zero_le_one.trans t.bounds.1)])
  rw [d] at e
  have cap:Δ≤h.d+2*p.eps:=by linarith [e,floor _ le _ rfl k m]
  obtain ⟨z,a,f,cost⟩:=hclip big
  refine ⟨_,lo.trans le,k,m,_,width,z,a,Δ,n,by linarith [p.eps_pos.1,t.tiny],
    by linarith [p.eps_pos.1,t.tiny],?_,by linarith [x,t.soft_fee hmode n],
    by linarith [p.eps_pos.1,t.tiny],cost.trans (add_le_add le_rfl ?_)⟩
  · (rw [sub_div] at b i d;linarith [t.bounds,p.eps_pos.2,mul_le_mul_of_nonneg_right t.constant (zero_le_one.trans t.bounds.1)])
  · have rent:(w - (p.v-p.g))/p.t.L+z.d - h.d≤30*p.C*u:=by
      (rw [sub_div,sub_div];rw [sub_div] at i;linarith [t.bounds,p.eps_pos.2])
    apply (mul_le_mul_of_nonneg_left rent (by exact (Protocols.rate p.t).1.le)).trans
    (have h:=zero_le_one.trans t.bounds.1;have s:=(Protocols.rate p.t).1;have a:=mul_nonneg (show 0≤price by linarith) h;linarith [mul_le_mul_of_nonneg_right q (show 0≤p.C*u by linarith),mul_le_mul_of_nonneg_right t.constant a,mul_nonneg (zero_le_one.trans p.abs) a])
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Analytic Filter Encoder
namespace Kite
variable [IsGalois ℚ K] [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable (k:Kite) {ι:K →+* F} {C D A:ℝ} (gate:Gates P ι C D)
variable (c:1≤C) (d:1≤D)
include gate c d
lemma plans (soft:Bool) (g:ℝ) (hg:C≤g) (extra:ℝ)
    (license:Calibrated P ι∧extra=0 ∨
      soft=false∧Plan.premium K C D*(g+log k.base.L)≤extra) :
    ∀ᶠ v in atTop, ∀ u:ℝ, ∃ p:Plan K,p.t=k.wing u∧p.C=C ∧
      p.g=g∧p.soft=soft∧p.v∈Set.Icc v (v+1)∧p.Ready P ι extra:=by
  obtain ⟨B,b,works⟩:=gate.perturb soft _ _ _ k.base.scale g hg
  obtain ⟨V,av⟩:=Plan.available P ι
  obtain ⟨W,com⟩:=Plan.eventually_comfortable P ι B
  have sharp:∃ X:ℝ,Calibrated P ι → ∀ p:Plan K,
      p.C=C→p.g=g→p.B=B→p.t.a=k.base.a →
      (∀ i,X≤p.w i)→Nonempty (p.Margin P ι 0):=by
    by_cases h:Calibrated P ι
    · obtain ⟨X,x⟩:=Plan.sharp h C g B k.base.a c b k.base.scale.freq
      exact ⟨X,fun _=>x⟩
    · exact ⟨0,fun e=>(h e).elim⟩
  obtain ⟨X,x⟩:=sharp
  filter_upwards [works (max (max B (V+B)) (max W X))] with v h u
  obtain ⟨q,good,run,lo,hi,w⟩:=h _ (k.wing u).fit
  let p:Plan K :=
    ⟨q,k.wing u,C,D,B,g,soft,c,d,b,hg,good,fun i=>by grind⟩
  refine ⟨p,rfl,rfl,rfl,rfl,⟨lo,hi⟩,av p (fun i => ?_),run,com p rfl (fun i => ?_),?_⟩
  · change V+B≤q.w i;grind
  · change W≤q.w i;grind
  rcases license with ⟨cal,rfl⟩ | ⟨hard,fee⟩
  · exact x cal p rfl rfl rfl rfl (fun i=>by change X≤q.w i;grind)
  · exact Plan.coarse hard fee
variable [Spectrum.WAPI] (high:10000*C≤A)
include high
lemma hard (extra:ℝ→ℝ)
    (license:∀ g,A≤g→Calibrated P ι∧extra g=0 ∨
      Plan.premium K C D*(2*g+log k.base.L)≤extra g) :
    LP.Hard (k.region P ι) k.base.L A extra:=by
  intro g hg
  have b:=k.plans gate c d false (2*g) (by linarith) (extra g)
    ((license g hg).imp_right (fun h=>⟨rfl,h⟩))
  have v:Tendsto (fun w=>w+2*g) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [v.eventually b,safe P ι k.base.m _ (exp_pos (-(2*g)))] with w plans floor u _
  obtain ⟨p,t,pc,pg,s,width,r⟩:=plans u
  have tune:p.Tune g A:=⟨by rwa [pc],hg,pg⟩
  have f:Safe P ι p.t.m p.eps w:=by rw [t,Plan.eps,pg];exact floor
  rw [←pg] at width
  simpa only [t] using! Plan.hard tune f r s width
lemma soft (cal:Calibrated P ι) :
    LP.Soft (k.region P ι) k.base.p A:=by
  intro g hg W
  have b:=k.plans gate c d true (2*g) (by linarith) 0 (.inl ⟨cal,rfl⟩)
  have v:Tendsto (fun w=>w - k.base.L*(8*C*g)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  obtain ⟨X,x⟩:=eventually_atTop.mp
    ((eventually_ge_atTop W).and (debit K (exp_pos (-(2*g)))))
  filter_upwards [v.eventually b,safe P ι k.base.m _ (exp_pos (-(2*g))),
    v.eventually (eventually_ge_atTop (X+2*g))] with w plans floor big u hu
  obtain ⟨p,t,pc,pg,s,width,r⟩:=plans u
  have tune:p.Tune g A:=⟨by rwa [pc],hg,pg⟩
  have f:Safe P ι p.t.m p.eps w:=by rw [t,Plan.eps,pg];exact floor
  have q:p.t.q≤2*k.base.p:=by
    rw [t];linarith [(k.bounds (u:=u) ⟨hu.1,hu.2.trans (by norm_num)⟩).2,(spread k).2.1,(Protocols.rate (k.wing u)).2,(Protocols.price k.base).1]
  obtain ⟨ww,l⟩:=x (p.v-p.g) (le_sub_iff_add_le.mpr (by rw [pg];exact big.trans width.1))
  simpa only [t] using! Plan.soft_step tune f r s (by rw [t,pc];exact width) q ww
    (by rw [←pg] at l;exact l)
end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Filter Analytic
structure Studio (P:Setup F S) (ι:K →+* F) (C:ℝ):Prop where
  abs:1≤C
  gates:∃ D:ℝ,1≤D∧Encoder.Gates P ι C D
namespace Studio
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable {ι:K →+* F} {C:ℝ} (s:Studio P ι C)
include s
lemma reach_coarse :
    ∃ E:ℝ, ∀ᶠ t:ℝ in atTop, ∀ k:Kite,Shape k t →
      exp (t/10)≤k.base.L→log k.base.L≤t →
      LP.Reach (k.region P ι) (E*t) (exp (-10*t)):=by
  obtain ⟨D,d,g⟩:=s.gates
  obtain ⟨A,a,b,fee⟩:∃ A:ℝ,10000*C≤A∧100*(D+rdLog K+20)≤A ∧
      2*Plan.premium K C D≤A :=
    ⟨max _ (max _ _),le_max_left ..,le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_right ..)⟩
  obtain ⟨E,_,c⟩:=LP.solution.coarse A (by linarith [s.abs,a])
  refine ⟨E,?_⟩
  filter_upwards [c] with t h k shape large small
  refine h _ large _ _ _ k.starting_nonneg
    (k.starting_bound.trans (by (have l:=rdLog_nonneg K;exact le_trans (show rdLog K+30≤A by linarith) (le_mul_of_one_le_right (by linarith) (by linarith [shape.large])))))
    (k.lag_pos d) (shape.lag_bound d b small) (k.seed g.seed d)
    (k.hard g s.abs d a _ (fun u hu => .inr ?_))
  (have L:=shape.large;have p:0≤Plan.premium K C D:=(by have g:=s.abs;have r:=rdLog_nonneg K;unfold Plan.premium;positivity);linarith [mul_le_mul_of_nonneg_left small p,mul_le_mul_of_nonneg_right fee (show 0≤t+u by linarith [s.abs]),mul_nonneg p (show 0≤t by linarith)])
lemma coarse:Coarse P ι:=by
  obtain ⟨E,r⟩:=s.reach_coarse
  refine ⟨E,?_⟩
  filter_upwards [r,eventually_ge_atTop 10,eventually_ge_atTop (log (((Module.finrank ℚ K:ℕ):ℝ)))]
    with t h ht deg m dy lo hi
  obtain ⟨k,f,eq,l⟩:=shape ht (by grind) dy
  subst m
  rw [←l] at lo hi
  have small:log k.base.L≤t:=by (have l:=(mL k.base).1.trans (Lm k.base);apply (Real.log_le_iff_le_exp (by positivity)).mpr;apply hi.trans;have x:=mul_le_mul_of_nonneg_right (show 2≤exp (t/2) by linarith [Real.add_one_le_exp (t/2)]) (Real.exp_pos (t/2)).le;rw [← Real.exp_add,add_halves] at x;exact x)
  have reach:=h k f (by exact (Real.exp_le_exp.mpr (by linarith:t/10≤0.4*t)).trans lo) small
  filter_upwards [debit K (exp_pos (-10*t))] with w big
  obtain ⟨u,hu,x,fly,c,e⟩:=Kite.sink reach big (by exact Real.exp_le_one_iff.mpr (by linarith))
  refine ⟨(k.wing u).high,x,(f.ends hu).1,(f.ends hu).2,fly.cube,fly.tagged,?_,?_⟩
  · have b:(k.wing u).deficit w x≤3*exp (-10*t):=by linarith
    apply le_trans _ ((k.wing u).recover_e b)
    rw [k.m,k.L]
    exact sub_le_sub le_rfl (by (have d:=(Real.log_le_iff_le_exp (zero_lt_one.trans_le (deg_one K))).mp deg;have l:=(Real.log_le_iff_le_exp (zero_lt_one.trans_le ((mL k.base).1.trans (Lm k.base)))).mp small;have x:=mul_le_mul d l (Nat.cast_nonneg _) (Real.exp_pos _).le;have y:=mul_le_mul_of_nonneg_right (show 3≤exp t by linarith [Real.add_one_le_exp t]) (Real.exp_pos (-10*t)).le;apply (mul_le_mul x y (by positivity) (by positivity)).trans;rw [← Real.exp_add,← Real.exp_add,← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith)))
  · simpa only [l] using f.excess x c
lemma calibrate [NumberField.IsTotallyComplex K] :
    Calibrated P ι∧PNT.Effective :=
  Destruction.eliminate ι s.coarse
end Studio
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def I (x:P.T):P.Lattice :=
  (Ideal.span ({P.ι x}:Set P.F)).restrictScalars P.T
def On (x:P.T) (L:P.Lattice):=P.I x≤L
variable {x y:P.T} {a b:P.F} {L M:P.Lattice}
lemma mem_I:a∈P.I x↔P.atX x a=0:=by
  rw [atX_zero];exact Ideal.mem_span_singleton
lemma I_mono (d:x ∣ y):P.I y≤P.I x :=
  fun _ h=>P.mem_I.mpr (P.atX_mono_zero d (P.mem_I.mp h))
lemma I_mul (a:P.F) (h:b∈P.I x):a*b∈P.I x:=by
  rw [mem_I,map_mul,P.mem_I.mp h,mul_zero]
lemma I_shift (u:P.Fˣ) (x:P.T):(OAI.NumberTheory.RankCircuits.WPrism.move u (P.I x))=P.I x:=by
  have le (t:P.Fˣ):(OAI.NumberTheory.RankCircuits.WPrism.move t (P.I x))≤P.I x:=shift_le.mpr (fun _ h=>P.I_mul _ h)
  exact le_antisymm (le _) <|
    (shift_le_shift u⁻¹).mp (by rw [shift_inv];exact le _)
lemma mem_pad:a∈L⊔P.I x ↔ ∃ b∈L,P.atX x a=P.atX x b:=by
  constructor
  · rintro h
    obtain ⟨b,hb,c,hc,rfl⟩:=Submodule.mem_sup.mp h
    exact ⟨b,hb,by rw [map_add,P.mem_I.mp hc,add_zero]⟩
  · rintro ⟨b,hb,e⟩
    have h:a-b∈P.I x:=by rw [mem_I,map_sub,e,sub_self]
    exact Submodule.mem_sup.mpr ⟨b,hb,a-b,h,add_sub_cancel ..⟩
namespace On
variable {P}
lemma mono (h:P.On x L) (l:L≤M):P.On x M:=le_trans h l
lemma enlarge (h:P.On x L) (d:x ∣ y):P.On y L :=
  (P.I_mono d).trans h
lemma inf (h:P.On x L) (k:P.On x M):P.On x (L⊓M):=le_inf h k
lemma shift (h:P.On x L) (u:P.Fˣ):P.On x ((OAI.NumberTheory.RankCircuits.WPrism.move u L)):=by
  unfold On
  rw [← P.I_shift u]
  exact shift_mono _ h
lemma of_zero (h:P.On x L) (e:P.atX x a=0):a∈L :=
  h (P.mem_I.mpr e)
lemma of_eq (h:P.On x L) (e:P.atX x a=P.atX x b) (k:b∈L):a∈L:=by
  have v:a∈L⊔P.I x:=P.mem_pad.mpr ⟨_,k,e⟩
  rwa [sup_eq_left.mpr h] at v
lemma scale_le (h:P.On x M) (e:P.atX x a=P.atX x b) (k:(OAI.NumberTheory.RankCircuits.WPrism.scale b L)≤M):(OAI.NumberTheory.RankCircuits.WPrism.scale a L)≤M :=
  WPrism.scale_le.mpr fun t ht =>
    h.of_eq (by rw [map_mul,map_mul,e]) (k (in_scale b ht))
end On
lemma On.scale_box {P:WPrism v J} {x:P.T} {L:P.Lattice}
    (h:P.On x L) {u:P.Fˣ} {a b:P.T} (e:a∈box x b) (bu:(u:P.F)=P.ι b) :
    (OAI.NumberTheory.RankCircuits.WPrism.scale (P.ι a) L)≤(OAI.NumberTheory.RankCircuits.WPrism.move u L):=by
  obtain ⟨i,j,rfl⟩:=mem_box.mp e
  apply (h.shift u).scale_le (b:=(u:P.F)*P.ι j)
  · simp [bu,P.atX_self]
  · rw [scale_mul,unit_scale]
    exact shift_mono _ (scale_ι _ _)
end OAI.NumberTheory.RankCircuits.WPrism
end
