import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ARSum
import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ShaFlags
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P037
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.CompleteSublattice
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.Monotone
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Filter Set Conjectures.Bsd.SeedC03.HeckeWeil.AR Topology
namespace OAI.NumberTheory.RFS
lemma tendsto_finset_sup {ι L:Type*} [CompleteLattice L] [TopologicalSpace L]
    [SupConvergenceClass L] (f:ι→L) :
    Tendsto (fun s:Finset ι=>s.sup f) atTop (𝓝 (⨆ i,f i)):=by
  have:(⨆ s:Finset ι,s.sup f) = ⨆ i,f i :=
    le_antisymm (iSup_le fun _=>Finset.sup_le fun i _=>le_iSup _ i)
      (iSup_le fun i=>le_iSup_of_le {i} (by simp))
  rw [← this]
  exact tendsto_atTop_iSup (fun _ _ h=>Finset.sup_mono h)
lemma tendsto_finset_inf {ι L:Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] (f:ι→L) :
    Tendsto (fun s:Finset ι=>s.inf f) atTop (𝓝 (⨅ i,f i)) :=
  tendsto_finset_sup (L:=Lᵒᵈ) f
variable {L:Type*} [RankLat L]
lemma gap_le_dist (x y:L):gap x y≤dist x y:=by
  rw [dist_eq_d1]
  exact le_add_of_nonneg_right (gap_nonneg ..)
lemma gap_iSup_le {ι:Type*} (f:ι→L) (x:L) {b:ι→ℝ} {r:ℝ}
    (hb:HasSum b r) (h:∀ i,gap (f i) x≤b i) :
    gap (⨆ i,f i) x≤r :=
  le_of_tendsto_of_tendsto' ((tendsto_finset_sup f).gap tendsto_const_nhds) hb
    (fun s=>(gap_sup_sum s f x).trans (Finset.sum_le_sum fun i _=>h i))
end OAI.NumberTheory.RFS
namespace CompleteSublattice
open OAI.NumberTheory.RFS
variable {L:Type*} [RankLat L]
def rankOfClosed (s:Set L) (bot:⊥ ∈ s) (top:⊤ ∈ s)
    (sup:∀ ⦃x y⦄, x∈s→y∈s→x⊔y∈s)
    (inf:∀ ⦃x y⦄, x∈s→y∈s→x⊓y∈s) (cl:IsClosed s) :
    CompleteSublattice L where
  carrier:=s
  supClosed' _ hx _ hy:=sup hx hy
  infClosed' _ hx _ hy:=inf hx hy
  sSupClosed' t h:=by
    rw [sSup_eq_iSup']
    exact cl.mem_of_tendsto (tendsto_finset_sup _) (.of_forall fun _ =>
      Finset.sup_mem s bot (fun _ hx _ hy=>sup hx hy) _ _ fun i _=>h i.property)
  sInfClosed' t h:=by
    rw [sInf_eq_iInf']
    exact cl.mem_of_tendsto (tendsto_finset_inf _) (.of_forall fun _ =>
      Finset.inf_mem s top (fun _ hx _ hy=>inf hx hy) _ _ fun i _=>h i.property)
lemma rankIsClosed (S:CompleteSublattice L):IsClosed (S:Set L):=by
  apply isClosed_of_closure_subset
  intro x hx
  let y:=sInf ((S:Set L) ∩ Ici x)
  have ym:y∈S:=sInfClosed inter_subset_left
  have xy:x≤y:=le_sInf fun _ h=>h.2
  suffices yx:y≤x from le_antisymm yx xy ▸ ym
  by_contra ne
  have pos:0<gap y x:=by
    rw [gap_of_ge xy]
    exact sub_pos_of_lt (strictMono_len (lt_of_le_not_ge xy ne))
  obtain ⟨ε,εpos,εlt⟩:=exists_between pos
  let b:=fun n:ℕ=>ε/2/2^n
  have sum:HasSum b ε:=hasSum_geometric_two' _
  choose f fm fd using fun n=>Metric.mem_closure_iff.mp hx (b n) (by unfold b;positivity)
  have d n:dist (f n) x≤b n:=by rw [dist_comm];exact (fd n).le
  have lim:Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _=>dist_nonneg) d sum.summable.tendsto_atTop_zero)
  have yi:y ≤ ⨆ i,f i:=sInf_le
    ⟨S.iSup_mem fm,le_of_tendsto' lim (le_iSup _)⟩
  exact εlt.not_ge ((gap_mono_left yi x).trans
    (gap_iSup_le f x sum fun n=>(gap_le_dist ..).trans (d n)))
variable (S:CompleteSublattice L)
instance rankSubValLat:ValLat S where
  len x:=len (x:L)
  len_mono _ _ h:=len_mono h
  len_val x y:=len_val (x:L) y
instance rankSubRankLat:RankLat S where
  len_bot:=len_bot (L:=L)
  dist_eq_d1 x y:=dist_eq_d1 (x:L) y
  strict:=⟨fun _ _ h=>strictMono_len (L:=L) h⟩
  complete:=S.rankIsClosed.completeSpace_coe
lemma rankSub_len_eq (x:S):len x=len (x:L):=rfl
lemma rankSub_gap_eq (x y:S):gap x y=gap (x:L) y:=rfl
lemma rankSub_total_eq:total S=total L:=rfl
end CompleteSublattice
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {L R:Type*} [RankLat L] [RankLat R]
lemma upper_gap {f:L→R} (hm:Monotone f)
    (h:∀ Z:ℕ→L,Antitone Z→f (⨅ i,Z i) = ⨅ i,f (Z i))
    (X:L) {ε:ℝ} (hε:0<ε):∃ δ>0, ∀ Y,gap Y X<δ → gap (f Y) (f X)<ε:=by
  by_contra! k
  choose Y hy hk using fun i:ℕ=>k ((1:ℝ)/2/2^i) (by positivity)
  let Z i := ⨆ j,Y (i+j)
  have hz:Antitone Z:=by
    intro i j hij
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hij
    exact iSup_le fun r=>le_iSup_of_le (k+r) (by rw [add_assoc])
  have le (i):gap (Z i) X≤1/2^i:=by
    refine gap_iSup_le _ _ (hasSum_geometric_two' _) (fun j=>(hy (i+j)).le.trans_eq ?_)
    rw [pow_add]
    ring
  have hx:(⨅ i,Z i)≤X :=
    le_of_gap (le_of_tendsto_of_tendsto' ((tendsto_atTop_iInf hz).gap tendsto_const_nhds)
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) le)
  have he:ε≤gap (⨅ i,f (Z i)) (f X) :=
    ge_of_tendsto' ((tendsto_atTop_iInf (hm.comp_antitone hz)).gap tendsto_const_nhds)
      (fun i=>(hk i).trans (gap_mono_left (hm (le_iSup (fun j=>Y (i+j)) 0)) _))
  rw [← h Z hz,gap_eq_zero.mpr (hm hx)] at he
  exact hε.not_ge he
lemma tendsto_gap_upper {f:L→R} (hm:Monotone f)
    (h:∀ Z:ℕ→L,Antitone Z→f (⨅ i,Z i) = ⨅ i,f (Z i))
    {ι:Type*} {l:Filter ι} {Y:ι→L} {X:L} (hY:Tendsto Y l (𝓝 X)) :
    Tendsto (fun i=>gap (f (Y i)) (f X)) l (𝓝 0):=by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,k⟩:=upper_gap hm h X hε
  filter_upwards [Metric.tendsto_nhds.mp hY δ hδ] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (gap_nonneg ..)]
  exact k _ ((gap_le_dist ..).trans_lt hi)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L:Type*} [RankLat L] {a b:L}
instance:ValLat (Iic a) where
  len x:=len (x:L)
  len_mono _ _ h:=len_mono h
  len_val x y:=len_val (x:L) y
instance:RankLat (Iic a) where
  len_bot:=len_bot (L:=L)
  dist_eq_d1 x y:=dist_eq_d1 (x:L) y
  strict:=⟨fun _ _ h=>strictMono_len (L:=L) h⟩
  complete:=isClosed_Iic.completeSpace_coe
lemma len_Iic (x:Iic a):len x=len (x:L):=rfl
lemma total_Iic:total (Iic a)=len a:=rfl
lemma interval_len_val (a x y:L) :
    len (x⊓y) - len a+(len (x⊔y) - len a)=len x - len a+(len y - len a):=by
  rw [sub_add_sub_comm,len_val, ← sub_add_sub_comm]
instance:ValLat (Ici a) where
  len x:=len (x:L) - len a
  len_mono _ _ h:=sub_le_sub (len_mono h) le_rfl
  len_val x y:=interval_len_val a x y
instance:ValLat (Icc a b) where
  len x:=len (x:L) - len a
  len_mono _ _ h:=sub_le_sub (len_mono h) le_rfl
  len_val x y:=interval_len_val a x y
lemma gap_Ici (x y:Ici a):gap x y=gap (x:L) y :=
  sub_sub_sub_cancel_right ..
lemma gap_Icc (x y:Icc a b):gap x y=gap (x:L) y :=
  sub_sub_sub_cancel_right ..
instance:RankLat (Ici a) :=
  letI:CompleteSpace (Ici a):=isClosed_Ici.completeSpace_coe
  RankLat.of (Ici a) (sub_self _) fun x y=>by
    rw [Subtype.dist_eq,dist_eq_d1,d1,d1,gap_Ici,gap_Ici]
instance [Fact (a≤b)]:RankLat (Icc a b) where
  len_bot:=sub_self _
  dist_eq_d1 x y:=by rw [Subtype.dist_eq,dist_eq_d1,d1,d1,gap_Icc,gap_Icc]
  strict:=⟨fun _ _ h=>(sub_lt_sub_iff_right _).mpr (strictMono_len (L:=L) h)⟩
  complete:=isClosed_Icc.completeSpace_coe
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {ι:Type*}
def WProd (L:ι→Type*) (_w:ι → {r:ℝ // 0<r}):Type _:=∀ i,L i
namespace WProd
variable {L:ι→Type*} {w:ι → {r:ℝ // 0<r}}
def mk (f:∀ i,L i):WProd L w:=f
@[simp] lemma mk_apply (f:∀ i,L i) (i:ι):(mk f:WProd L w) i=f i:=rfl
lemma ext {x y:WProd L w} (h:∀ i,x i=y i):x=y :=
  congrArg mk (funext h)
variable [∀ i,RankLat (L i)]
instance:CompleteLattice (WProd L w) :=
  inferInstanceAs (CompleteLattice (∀ i,L i))
lemma le_iff (x y:WProd L w):x≤y ↔ ∀ i,x i≤y i:=Iff.rfl
@[simp] lemma bot_apply (i:ι):(⊥ : WProd L w) i = ⊥ := rfl
@[simp] lemma top_apply (i:ι):(⊤ : WProd L w) i = ⊤ := rfl
@[simp] lemma inf_apply (x y:WProd L w) (i:ι):(x⊓y) i=x i⊓y i:=rfl
@[simp] lemma sup_apply (x y:WProd L w) (i:ι):(x⊔y) i=x i⊔y i:=rfl
variable [Fintype ι]
instance:ValLat (WProd L w) where
  len x := ∑ i,(w i).1*len (x i)
  len_mono _ _ h:=Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (len_mono (h i)) (w i).2.le
  len_val x y:=by
    simp only [inf_apply,sup_apply, ← Finset.sum_add_distrib, ← mul_add,len_val]
lemma len_eq (x:WProd L w):len x = ∑ i,(w i).1*len (x i):=rfl
lemma gap_eq (x y:WProd L w) :
    gap x y = ∑ i,(w i).1*gap (x i) (y i):=by
  simp [gap,len_eq,mul_sub,Finset.sum_sub_distrib]
instance:Strict (WProd L w) where
  strictMono_len:=by
    intro x y h
    rw [len_eq,len_eq]
    have:∃ i, ¬ y i≤x i:=not_forall.mp h.not_ge
    obtain ⟨i,hi⟩:=this
    exact Finset.sum_lt_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (len_mono (h.le j)) (w j).2.le)
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left
        (strictMono_len (lt_of_le_not_ge (h.le i) hi)) (w i).2⟩
instance:MetricSpace (WProd L w):=rankMetric _
lemma dist_eq (x y:WProd L w) :
    dist x y = ∑ i,(w i).1*dist (x i) (y i):=by
  change d1 x y=_
  simp only [dist_eq_d1,d1,gap_eq,mul_add,Finset.sum_add_distrib]
lemma uniformContinuous_apply (i:ι) :
    UniformContinuous (fun x:WProd L w=>x i):=by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨_,mul_pos (w i).2 hε, ?_⟩
  intro x y h
  rw [dist_eq] at h
  exact (mul_lt_mul_iff_right₀ (w i).2).mp ((Finset.single_le_sum (fun j _ =>
    mul_nonneg (w j).2.le (dist_nonneg (x:=x j) (y:=y j))) (Finset.mem_univ i)).trans_lt h)
lemma tendsto_iff {α:Type*} {f:α→WProd L w} {p:Filter α} {x:WProd L w} :
    Tendsto f p (𝓝 x) ↔ ∀ i,Tendsto (fun a=>f a i) p (𝓝 (x i)):=by
  refine ⟨fun h i=>((uniformContinuous_apply i).continuous.tendsto _).comp h,fun h => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq]
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    (tendsto_iff_dist_tendsto_zero.mp (h i)).const_mul (w i).1)
instance:RankLat (WProd L w) where
  len_bot:=by simp [len_eq]
  dist_eq_d1 _ _:=rfl
  strict:=inferInstance
  complete:=by
    constructor
    intro p hp
    have:=hp.1
    choose x h using fun i=>cauchy_iff_exists_le_nhds.mp
      (hp.map (uniformContinuous_apply i))
    exact ⟨mk x,tendsto_id'.mp (tendsto_iff.mpr h)⟩
lemma total_eq:total (WProd L w) = ∑ i,(w i).1*total (L i):=rfl
end WProd
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter Topology Set Conjectures.Bsd.SeedC03.HeckeWeil.AR
structure Delay (L:Type*) [RankLat L] where
  Small:L→Prop
  deg:L→ℝ
  value:ℝ→ℝ
namespace Delay
variable {L:Type*} [RankLat L]
def Opt (D:Delay L) (s:ℝ) (X:L):Prop :=
  D.Small X∧D.deg X+s*len X=D.value s
def leader (D:Delay L) (s:ℝ):L :=
  sSup {X | D.Opt s X}
structure Good (D:Delay L):Prop where
  sup {X Y}:D.Small X→D.Small Y→D.Small (X⊔Y)
  inf {X Y}:D.Small X→D.Small Y→D.Small (X⊓Y)
  super {X Y}:D.Small X→D.Small Y →
    D.deg X+D.deg Y≤D.deg (X⊓Y)+D.deg (X⊔Y)
  closed:IsClosed {z:L×ℝ | D.Small z.1∧z.2≤D.deg z.1}
  bound {X}:D.Small X → ∀ s,D.deg X+s*len X≤D.value s
  attain (s):∃ X,D.Opt s X
namespace Good
variable {D:Delay L} (h:D.Good) {X Y:L} {s t:ℝ}
lemma le_leader (hX:D.Opt s X):X≤D.leader s :=
  le_sSup (s:={Z | D.Opt s Z}) hX
include h
lemma gap_le (hX:D.Small X) (hY:D.Small Y) (s t:ℝ) :
    (t - s)*gap X Y ≤
      D.value s - (D.deg X+s*len X)+(D.value t - (D.deg Y+t*len Y)):=by
  rw [gap]
  linear_combination h.super hX hY+h.bound (h.inf hX hY) s+h.bound (h.sup hX hY) t
    - t*len_val X Y
lemma opt_mono (hX:D.Opt s X) (hY:D.Opt t Y) (hlt:s<t):X≤Y:=by
  have q:=h.gap_le hX.1 hY.1 s t
  rw [hX.2,hY.2,sub_self,sub_self,add_zero] at q
  exact le_of_gap (nonpos_of_mul_nonpos_right q (sub_pos.mpr hlt))
lemma right_limit {f:ℝ→L} (hf:∀ t,s<t→D.Opt t (f t)) :
    D.Opt s (D.leader s)∧Tendsto f (𝓝[>] s) (𝓝 (D.leader s)):=by
  let X := ⨅ t:Ioi s,f t
  have hm:Monotone fun t:Ioi s=>f t:=by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hl
    · exact le_refl _
    exact h.opt_mono (hf a a.property) (hf b b.property) hl
  have hlim:Tendsto f (𝓝[>] s) (𝓝 X):=by
    rw [← map_coe_Ioi_atBot,tendsto_map'_iff]
    exact tendsto_atBot_iInf hm
  have hX:D.Opt s X:=by
    obtain ⟨Y,hY⟩:=h.attain s
    have hr:Tendsto (fun t=>t) (𝓝[>] s) (𝓝 s) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hbound:=h.closed.mem_of_tendsto
      (hlim.prodMk_nhds
        (((tendsto_const_nhds (x:=D.deg Y)).add (hr.mul_const (len Y))).sub
          (hr.mul hlim.len))) (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact ⟨(hf _ ht).1,
              sub_le_iff_le_add.mpr ((h.bound hY.1 t).trans_eq (hf _ ht).2.symm)⟩)
    exact ⟨hbound.1,le_antisymm (h.bound hbound.1 s)
      (hY.2 ▸ sub_le_iff_le_add.mp hbound.2)⟩
  have he:D.leader s=X :=
    le_antisymm
      (sSup_le fun _ hY=>le_iInf fun t=>h.opt_mono hY (hf _ t.property) t.property)
      (le_leader hX)
  rw [he]
  exact ⟨hX,hlim⟩
lemma opt_leader (s:ℝ):D.Opt s (D.leader s):=by
  choose f hf using h.attain
  exact (h.right_limit (s:=s) fun t _=>hf t).1
lemma mono:Monotone D.leader:=by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hl
  · exact le_refl _
  exact h.opt_mono (h.opt_leader _) (h.opt_leader _) hl
lemma right (s:ℝ):Tendsto D.leader (𝓝[>] s) (𝓝 (D.leader s)) :=
  (h.right_limit fun t _=>h.opt_leader t).2
lemma countable:Set.Countable {s | ¬ ContinuousAt D.leader s}:=by
  have h':Monotone (len ∘ D.leader):=len_mono.comp h.mono
  refine h'.countable_not_continuousAt.mono fun s hs => ?_
  intro hcont
  apply hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp hcont.tendsto).congr'
    (.of_forall fun t => ?_)
  change dist _ _=dist _ _
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (h' hst)),dist_comm,
      dist_rank_of_le (h.mono hst)]
    rfl
  · rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (h' hts)),
      dist_rank_of_le (h.mono hts)]
    rfl
lemma stable (hs:ContinuousAt D.leader s) {ε:ℝ} (hε:0<ε) :
    ∃ δ>0, ∀ X,D.Small X→D.value s - (D.deg X+s*len X)<δ →
      dist X (D.leader s)<ε:=by
  have hε':0<ε/4:=by positivity
  obtain ⟨a,ha,ha'⟩:∃ a<s,dist (D.leader a) (D.leader s)<ε/4 :=
    ((eventually_mem_nhdsWithin (s:=Iio s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  obtain ⟨b,hb,hb'⟩:∃ b>s,dist (D.leader b) (D.leader s)<ε/4 :=
    ((eventually_mem_nhdsWithin (s:=Ioi s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  refine ⟨min ((s-a)*(ε/4)) ((b-s)*(ε/4)),lt_min
    (mul_pos (sub_pos.mpr ha) hε') (mul_pos (sub_pos.mpr hb) hε'), ?_⟩
  intro X hX hdef
  have hl:=h.gap_le (h.opt_leader a).1 hX a s
  have hr:=h.gap_le hX (h.opt_leader b).1 s b
  rw [(h.opt_leader a).2,sub_self,zero_add] at hl
  rw [(h.opt_leader b).2,sub_self,add_zero] at hr
  have hl':=(mul_lt_mul_iff_right₀ (sub_pos.mpr ha)).mp (hl.trans_lt (lt_min_iff.mp hdef).1)
  have hr':=(mul_lt_mul_iff_right₀ (sub_pos.mpr hb)).mp (hr.trans_lt (lt_min_iff.mp hdef).2)
  rw [dist_comm,dist_eq_d1] at ha'
  rw [dist_eq_d1] at hb'
  rw [dist_eq_d1,d1]
  linear_combination gap_triangle X (D.leader b) (D.leader s) +
    gap_triangle (D.leader s) (D.leader a) X+hl'+hr' +
    ((gap_le_d1 ..).trans_lt ha')+((gap_le_d1 ..).trans_lt hb')
end Good
end Delay
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX HX.Obj Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {G':Scale} {κ':HX.Sig G'} {C':HX G' κ'} {V':C'.Obj}
variable {I:Type}
def lit (X:I→V.Flag) (a:I×(fixed ℝ)):=(X a.1).cut a.2
def litLen (X:I→V.Flag) (a:I×(fixed ℝ)):=(lit X a).dim/V.dim
def litBad (X:I→V.Flag) (a a' b b' c:I×(fixed ℝ)) :=
  bad (lit X a) (lit X a') (lit X b) (lit X b') (lit X c)/V.dim
structure FlagTransfer (T:Scale) (L:(fixed ℝ)) (X:I→V.Flag) (Y:I→V'.Flag):Prop where
  len (a):(AlmostLE T.v ((litLen Y a).val) (L*(litLen X a).val))
  good (a a' b b' c) :
    T.Tiny (litBad X a a' b b' c).val→T.Tiny (litBad Y a a' b b' c).val
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
structure Stage where
  Mark:(α:Type 1) → [AddCommGroup α]→Type 2
  adm {α:Type 1} [AddCommGroup α] (X:Mark α):AddSubgroup α→Prop
  wt {α:Type 1} [AddCommGroup α] (X:Mark α):AddSubgroup α→ℝ
  wire {α β:Type 1} [AddCommGroup α] [AddCommGroup β] (X:Mark α) (Y:Mark β) :
    AddSubgroup (α →+ β)
  mp {α β:Type 1} [AddCommGroup α] [AddCommGroup β] (X:Mark α) (Y:Mark β):Mark (α×β)
  mPi {ι:Type} [Finite ι] {α:ι→Type 1} [∀ i,AddCommGroup (α i)]
    (X:∀ i,Mark (α i)):Mark (∀ i,α i)
  ms {α:Type 1} [AddCommGroup α] (X:Mark α) (U:AddSubgroup α) :
    adm X U→Mark U
  mq {α:Type 1} [AddCommGroup α] (X:Mark α) (U:AddSubgroup α) :
    adm X U→Mark (α ⧸ U)
  mt {α β:Type 1} [AddCommGroup α] [AddCommGroup β] (X:Mark α):(α ≃+ β)→Mark β
  adm_bot {α:Type 1} [AddCommGroup α] (X:Mark α):adm X ⊥
  adm_top {α:Type 1} [AddCommGroup α] (X:Mark α):adm X ⊤
  adm_inf {α:Type 1} [AddCommGroup α] (X:Mark α) {U V} :
    adm X U→adm X V→adm X (U⊓V)
  adm_sup {α:Type 1} [AddCommGroup α] (X:Mark α) {U V} :
    adm X U→adm X V→adm X (U⊔V)
  wt_bot {α:Type 1} [AddCommGroup α] (X:Mark α):wt X ⊥ = 0
  wt_mono {α:Type 1} [AddCommGroup α] (X:Mark α) {U V} :
    adm X U→adm X V→U≤V→wt X U≤wt X V
  wt_val {α:Type 1} [AddCommGroup α] (X:Mark α) {U V} :
    adm X U→adm X V→wt X (U⊓V)+wt X (U⊔V)=wt X U+wt X V
  adm_map {α β:Type 1} [AddCommGroup α] [AddCommGroup β] {X:Mark α} {Y:Mark β}
    {f:α →+ β} {U}:f∈wire X Y→adm X U→adm Y (U.map f)
  adm_comap {α β:Type 1} [AddCommGroup α] [AddCommGroup β] {X:Mark α} {Y:Mark β}
    {f:α →+ β} {V}:f∈wire X Y→adm Y V→adm X (V.comap f)
  wt_map {α β:Type 1} [AddCommGroup α] [AddCommGroup β] {X:Mark α} {Y:Mark β}
    {f:α →+ β} {U}:f∈wire X Y→adm X U →
      wt Y (U.map f)+wt X (U⊓f.ker)=wt X U
  wid {α:Type 1} [AddCommGroup α] (X:Mark α):AddMonoidHom.id α∈wire X X
  wcomp {α β γ:Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
    {X:Mark α} {Y:Mark β} {Z:Mark γ} {f:β →+ γ} {g:α →+ β} :
    f∈wire Y Z → g∈wire X Y→f.comp g∈wire X Z
  wpair {α β γ:Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
    {X:Mark α} {Y:Mark β} {Z:Mark γ} {f:α →+ β} {g:α →+ γ} :
    f∈wire X Y → g∈wire X Z→f.prod g∈wire X (mp Y Z)
  wfst {α β:Type 1} [AddCommGroup α] [AddCommGroup β] (X:Mark α) (Y:Mark β) :
    AddMonoidHom.fst α β∈wire (mp X Y) X
  wsnd {α β:Type 1} [AddCommGroup α] [AddCommGroup β] (X:Mark α) (Y:Mark β) :
    AddMonoidHom.snd α β∈wire (mp X Y) Y
  weval {ι:Type} [Finite ι] {α:ι→Type 1} [∀ i,AddCommGroup (α i)]
    (X:∀ i,Mark (α i)) (i:ι) :
    Pi.evalAddMonoidHom α i∈wire (mPi X) (X i)
  wincl {α:Type 1} [AddCommGroup α] (X:Mark α)
    (U:AddSubgroup α) (h:adm X U):U.subtype∈wire (ms X U h) X
  wproj {α:Type 1} [AddCommGroup α] (X:Mark α)
    (U:AddSubgroup α) (h:adm X U) :
    QuotientAddGroup.mk' U∈wire X (mq X U h)
  wtrans {α β:Type 1} [AddCommGroup α] [AddCommGroup β] (X:Mark α) (e:α ≃+ β) :
    e.toAddMonoidHom∈wire X (mt X e)
namespace Stage
structure Obj (C:Stage) where
  α:Type 1
  [group:AddCommGroup α]
  mark:C.Mark α
instance rinstbf623287:rankInstanceType (@Obj.group) := @Obj.group
variable {C:Stage}
instance:CoeSort C.Obj (Type 1):=⟨Obj.α⟩
abbrev pi (C:Stage) {ι:Type} [Finite ι] (X:ι→C.Obj):C.Obj :=
  ⟨∀ i,X i,C.mPi fun i=>(X i).mark⟩
namespace Obj
abbrev prod (X Y:C.Obj):C.Obj:=⟨X×Y,C.mp X.mark Y.mark⟩
abbrev transport (X:C.Obj) {β:Type 1} [AddCommGroup β] (e:X ≃+ β):C.Obj :=
  ⟨β,C.mt X.mark e⟩
structure Cut (X:C.Obj) where
  sg:AddSubgroup X
  adm:C.adm X.mark sg
variable {X Y Z:C.Obj}
namespace Cut
lemma sg_injective:Function.Injective (sg:X.Cut→_):=by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl;rfl
instance:Membership X X.Cut:=⟨fun U x=>x∈U.sg⟩
lemma ext {U V:X.Cut} (h:∀ x,x∈U↔x∈V):U=V :=
  sg_injective (SetLike.ext h)
@[simp] theorem mem_sg {U:X.Cut} {x:X}:x∈U.sg↔x∈U:=Iff.rfl
@[simp] theorem zero_mem (U:X.Cut):(0:X)∈U:=U.sg.zero_mem
lemma add_mem (U:X.Cut) {x y:X} (hx:x∈U) (hy:y∈U):x+y∈U :=
  U.sg.add_mem hx hy
lemma neg_mem (U:X.Cut) {x:X} (hx:x∈U) : -x∈U:=U.sg.neg_mem hx
lemma sub_mem (U:X.Cut) {x y:X} (hx:x∈U) (hy:y∈U):x - y∈U :=
  U.sg.sub_mem hx hy
instance:PartialOrder X.Cut where
  __:=PartialOrder.lift sg sg_injective
  le U V:=∀ ⦃x:X⦄, x∈U→x∈V
instance:ValLat X.Cut where
  inf U V:=⟨_,C.adm_inf _ U.adm V.adm⟩
  sup U V:=⟨_,C.adm_sup _ U.adm V.adm⟩
  inf_le_left U V:=inf_le_left (a:=U.sg) (b:=V.sg)
  inf_le_right U V:=inf_le_right (a:=U.sg) (b:=V.sg)
  le_inf _ _ _ h k:=show _≤(_:AddSubgroup X)⊓_ from le_inf h k
  le_sup_left U V:=le_sup_left (a:=U.sg) (b:=V.sg)
  le_sup_right U V:=le_sup_right (a:=U.sg) (b:=V.sg)
  sup_le _ _ _ h k:=show (_:AddSubgroup X)⊔_≤_ from sup_le h k
  len U:=C.wt X.mark U.sg
  len_mono:=fun {U V}=>C.wt_mono _ U.adm V.adm
  len_val U V:=C.wt_val _ U.adm V.adm
instance:BoundedOrder X.Cut where
  bot:=⟨_,C.adm_bot _⟩
  top:=⟨_,C.adm_top _⟩
  bot_le U:=bot_le (a:=U.sg)
  le_top U:=le_top (a:=U.sg)
lemma le_def {U V:X.Cut}:U≤V ↔ ∀ ⦃x:X⦄, x∈U→x∈V:=Iff.rfl
@[simp] theorem sg_le_sg {U V:X.Cut}:U.sg≤V.sg↔U≤V:=Iff.rfl
@[simp] theorem mem_inf {U V:X.Cut} {x:X} :
    x∈U⊓V↔x∈U∧x∈V:=Iff.rfl
lemma mem_sup {U V:X.Cut} {x:X} :
    x∈U⊔V ↔ ∃ y∈U, ∃ z∈V,y+z=x:=AddSubgroup.mem_sup
@[simp] theorem mem_bot {x:X}:x∈(⊥ : X.Cut)↔x=0:=Iff.rfl
@[simp] theorem mem_top {x:X}:x∈(⊤ : X.Cut):=trivial
@[simp] theorem len_bot:len (⊥ : X.Cut)=0:=C.wt_bot _
lemma len_nonneg (U:X.Cut):0≤len U:=(len_bot (X:=X)) ▸ len_mono bot_le
abbrev sub (U:X.Cut):C.Obj:=⟨U.sg,C.ms _ _ U.adm⟩
abbrev quot (U:X.Cut):C.Obj:=⟨X ⧸ U.sg,C.mq _ _ U.adm⟩
end Cut
def vol (X:C.Obj):ℝ:=len (⊤ : X.Cut)
@[simp] theorem len_top (X:C.Obj):len (⊤ : X.Cut)=X.vol:=rfl
lemma vol_nonneg (X:C.Obj):0≤X.vol:=Cut.len_nonneg _
lemma Cut.len_le_vol (U:X.Cut):len U≤X.vol:=len_mono le_top
end Obj
class Strict (C:Stage):Prop where
  cuts (X:C.Obj):Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict X.Cut
instance rinstdc778c70:rankInstanceType (@Strict.cuts) := @Strict.cuts
instance [C.Strict] (X:C.Obj):MetricSpace X.Cut:=rankMetric _
class Full (C:Stage):Prop extends C.Strict where
  complete (X:C.Obj):CompleteSpace X.Cut
instance [C.Full] (X:C.Obj):RankLat X.Cut :=
  letI:=Full.complete X
  RankLat.of X.Cut Obj.Cut.len_bot fun _ _=>rfl
@[simp] theorem total_cut [C.Full] (X:C.Obj):total X.Cut=X.vol:=rfl
end OAI.NumberTheory.RFS.Stage
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.Stage.Obj
variable {C:Stage} {X Y Z:C.Obj}
def IsCut (X:C.Obj) (P:X→Prop):Prop:=∃ U:X.Cut, ∀ x,x∈U↔P x
lemma Cut.isCut (U:X.Cut):X.IsCut (· ∈ U):=⟨U,fun _ => .rfl⟩
namespace IsCut
variable {P Q:X→Prop}
lemma congr (h:X.IsCut P) (hp:∀ x,P x↔Q x):X.IsCut Q :=
  let ⟨U,h⟩:=h;⟨U,fun x=>(h x).trans (hp x)⟩
def cut (h:X.IsCut P):X.Cut :=
  let s:=h.choose.sg
  have he:{x | P x}=(s:Set X):=Set.ext fun x=>(h.choose_spec x).symm
  ⟨s.copy _ he,(s.copy_eq _ he).symm ▸ h.choose.adm⟩
@[simp] theorem mem_cut (h:X.IsCut P) {x:X}:x∈h.cut↔P x:=Iff.rfl
lemma and (h:X.IsCut P) (k:X.IsCut Q):X.IsCut (fun x=>P x∧Q x) :=
  ⟨h.cut⊓k.cut,fun _ => .rfl⟩
lemma trivial:X.IsCut (fun _=>True):=⟨⊤, fun _ => .rfl⟩
lemma zero:X.IsCut (fun x=>x=0):=⟨⊥, fun _ => .rfl⟩
lemma all {ι:Type*} [Finite ι] {P:ι→X→Prop} (h:∀ i,X.IsCut (P i)) :
    X.IsCut (fun x=>∀ i,P i x):=by
  classical
  let:=Fintype.ofFinite ι
  suffices ∀ s:Finset ι,X.IsCut (fun x=>∀ i∈s,P i x) by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty=>simpa using trivial (X:=X)
  | insert i _ hi ih=>simpa using (h i).and ih
lemma adm {U:AddSubgroup X} (h:X.IsCut (· ∈ U)):C.adm X.mark U:=by
  have e:U=h.cut.sg:=SetLike.ext fun _=>Iff.rfl
  exact e.symm ▸ h.cut.adm
lemma ex {P:X→Y→Prop} (h:((OAI.NumberTheory.RFS.Stage.Obj.prod X Y)).IsCut fun x=>P x.1 x.2) :
    X.IsCut (fun x=>∃ y,P x y):=by
  refine ⟨⟨_,C.adm_map (C.wfst _ _) h.cut.adm⟩,fun x => ?_⟩
  refine AddSubgroup.mem_map.trans ?_
  constructor
  · rintro ⟨⟨x',y⟩,hxy,rfl⟩
    exact ⟨y,hxy⟩
  · rintro ⟨y,hxy⟩
    exact ⟨(x,y),hxy,rfl⟩
lemma wire {f:Y →+ X} (h:X.IsCut P) (hf:f∈C.wire Y.mark X.mark) :
    Y.IsCut (fun y=>P (f y)):=⟨⟨_,C.adm_comap hf h.cut.adm⟩,fun _ => .rfl⟩
end IsCut
def IsHom (X Y:C.Obj) (f:X→Y):Prop:=((OAI.NumberTheory.RFS.Stage.Obj.prod X Y)).IsCut fun p=>f p.1=p.2
structure Hom (X Y:C.Obj) where
  toFun:X→Y
  ok:IsHom X Y toFun
namespace IsHom
variable {f f':X→Y}
lemma graph (hf:IsHom X Y f):((OAI.NumberTheory.RFS.Stage.Obj.prod X Y)).IsCut (fun p=>f p.1=p.2):=hf
lemma wire {f:X →+ Y} (hf:f∈C.wire X.mark Y.mark):IsHom X Y f :=
  (IsCut.zero.wire ((C.wire _ _).sub_mem (C.wcomp hf (C.wfst _ Y.mark)) (C.wsnd _ _))).congr
    fun _=>sub_eq_zero
lemma prod {g:X→Z} (hf:IsHom X Y f) (hg:IsHom X Z g) :
    IsHom X ((OAI.NumberTheory.RFS.Stage.Obj.prod Y Z)) (fun x=>(f x,g x)) :=
  ((hf.graph.wire (C.wpair (C.wfst _ _) (C.wcomp (C.wfst _ _) (C.wsnd _ _)))).and
    (hg.graph.wire (C.wpair (C.wfst _ _) (C.wcomp (C.wsnd _ _) (C.wsnd _ _))))).congr
      fun _=>by symm;exact Prod.ext_iff
lemma comp {g:Y→Z} (hg:IsHom Y Z g) (hf:IsHom X Y f) :
    IsHom X Z (fun x=>g (f x)):=by
  have p:((OAI.NumberTheory.RFS.Stage.Obj.prod X Z)).IsCut (fun p=>∃ y,f p.1=y∧g y=p.2) :=
    IsCut.ex
      (without_expected_type (hf.graph.wire (Y:=(OAI.NumberTheory.RFS.Stage.Obj.prod (((OAI.NumberTheory.RFS.Stage.Obj.prod X Z))) Y)) (C.wpair (C.wcomp (C.wfst _ _) (C.wfst _ _)) (C.wsnd _ _))).and
       (hg.graph.wire (C.wpair (C.wsnd _ _) (C.wcomp (C.wsnd _ _) (C.wfst _ _)))))
  exact p.congr fun _=>by simp
lemma id (X:C.Obj):IsHom X X (fun x=>x):=wire (C.wid _)
lemma fst (X Y:C.Obj):IsHom ((OAI.NumberTheory.RFS.Stage.Obj.prod X Y)) X Prod.fst:=without_expected_type wire (X:=(OAI.NumberTheory.RFS.Stage.Obj.prod X Y)) (Y:=X) (C.wfst _ _)
lemma snd (X Y:C.Obj):IsHom ((OAI.NumberTheory.RFS.Stage.Obj.prod X Y)) Y Prod.snd:=without_expected_type wire (X:=(OAI.NumberTheory.RFS.Stage.Obj.prod X Y)) (Y:=Y) (C.wsnd _ _)
lemma zero:IsHom X Y (fun _=>0):=wire (C.wire _ _).zero_mem
lemma add (hf:IsHom X Y f) (hf':IsHom X Y f') :
    IsHom X Y (fun x=>f x+f' x) :=
  (wire ((C.wire _ _).add_mem (C.wfst _ _) (C.wsnd _ _))).comp (hf.prod hf')
lemma neg (hf:IsHom X Y f):IsHom X Y (fun x => -f x) :=
  (wire ((C.wire _ _).neg_mem (C.wid _))).comp hf
lemma sub (hf:IsHom X Y f) (hf':IsHom X Y f') :
    IsHom X Y (fun x=>f x - f' x):=by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg
end IsHom
lemma IsCut.comp {P:Y→Prop} {f:X→Y} (h:Y.IsCut P) (hf:IsHom X Y f) :
    X.IsCut (fun x=>P (f x)):=by
  have p:X.IsCut (fun x=>∃ y,f x=y∧P y) :=
    IsCut.ex (hf.graph.and (without_expected_type h.wire (Y:=(OAI.NumberTheory.RFS.Stage.Obj.prod X Y)) (f:=AddMonoidHom.snd X Y) (C.wsnd _ _)))
  exact p.congr fun _=>by simp
lemma IsHom.eq {f g:X→Y} (hf:IsHom X Y f) (hg:IsHom X Y g) :
    X.IsCut (fun x=>f x=g x) :=
  hf.graph.comp ((IsHom.id _).prod hg)
lemma IsCut.image {P:X→Prop} {f:X→Y} (h:X.IsCut P) (hf:IsHom X Y f) :
    Y.IsCut (fun y=>∃ x,P x∧f x=y) :=
  IsCut.ex ((h.comp (IsHom.snd Y X)).and ((hf.comp (IsHom.snd _ _)).eq (IsHom.fst _ _)))
namespace Hom
instance:FunLike ((OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) X Y:=⟨toFun,by rintro ⟨_,_⟩ ⟨_,_⟩ rfl;rfl⟩
lemma ext {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} (h:∀ x,f x=g x):f=g :=
  DFunLike.ext _ _ h
lemma isHom (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):IsHom X Y f:=f.ok
def graph (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):((OAI.NumberTheory.RFS.Stage.Obj.prod X Y)).Cut:=f.isHom.graph.cut
@[simp] theorem mem_graph {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {p:((OAI.NumberTheory.RFS.Stage.Obj.prod X Y))} :
    p∈f.graph↔f p.1=p.2 := .rfl
lemma graph_mem (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (x:X):(x,f x)∈f.graph:=rfl
instance:AddMonoidHomClass ((OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) X Y where
  map_zero f:=mem_graph.mp f.graph.zero_mem
  map_add f x y:=mem_graph.mp (f.graph.add_mem (f.graph_mem x) (f.graph_mem y))
def toAdd (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):X →+ Y:=f
@[simp] theorem toAdd_apply (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (x:X):f.toAdd x=f x:=rfl
instance:Zero ((OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):=⟨⟨_,IsHom.zero⟩⟩
instance:Add ((OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):=⟨fun f g=>⟨_,f.ok.add g.ok⟩⟩
instance:Neg ((OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):=⟨fun f=>⟨_,f.ok.neg⟩⟩
instance:Sub ((OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):=⟨fun f g=>⟨_,f.ok.sub g.ok⟩⟩
@[simp] theorem zero_apply (x:X):(0:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) x=0:=rfl
@[simp] theorem add_apply (f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (x:X):(f+g) x=f x+g x:=rfl
@[simp] theorem neg_apply (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (x:X):(-f) x = -(f x):=rfl
@[simp] theorem sub_apply (f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (x:X):(f - g) x=f x - g x:=rfl
instance:AddCommGroup ((OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):={
  zero_add f:=ext fun x=>zero_add (f x)
  , add_assoc f g h:=ext fun x=>add_assoc (f x) (g x) (h x)
  , add_zero f:=ext fun x=>add_zero (f x)
  , add_comm f g:=ext fun x=>add_comm (f x) (g x)
  neg_add_cancel f:=ext fun x=>neg_add_cancel (f x)
  sub_eq_add_neg f g:=ext fun x=>sub_eq_add_neg (f x) (g x)
  nsmul:=nsmulRec
  zsmul:=zsmulRec
}
@[simp] theorem sum_apply {ι:Type*} (s:Finset ι) (f:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (x:X) :
    (∑ i∈s,f i) x = ∑ i∈s,f i x :=
  map_sum (⟨⟨fun g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)=>g x,rfl⟩,fun _ _=>rfl⟩:((OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) →+ Y) f s
def comp (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):(OAI.NumberTheory.RFS.Stage.Obj.Hom X Z):=⟨_,g.ok.comp f.ok⟩
@[simp] theorem comp_apply (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (x:X) :
    g.comp f x=g (f x):=rfl
def map (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut):Y.Cut :=
  ⟨U.sg.map f.toAdd,(U.isCut.image f.isHom).adm⟩
lemma mem_map {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {U:X.Cut} {y:Y} :
    y∈f.map U ↔ ∃ x∈U,f x=y:=AddSubgroup.mem_map
lemma map_mem (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) {U:X.Cut} {x:X} (h:x∈U) :
    f x∈f.map U:=mem_map.mpr ⟨x,h,rfl⟩
def comap (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V:Y.Cut):X.Cut :=
  ⟨V.sg.comap f.toAdd,(V.isCut.comp f.isHom).adm⟩
@[simp] theorem mem_comap {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {V:Y.Cut} {x:X} :
    x∈f.comap V↔f x∈V := .rfl
def ker (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):X.Cut:=f.comap ⊥
def range (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):Y.Cut:=f.map ⊤
@[simp] theorem mem_ker {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {x:X}:x∈f.ker↔f x=0 := .rfl
lemma mem_range {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {y:Y} :
    y∈f.range ↔ ∃ x,f x=y:=by simp [range,mem_map]
@[simp] theorem range_mem (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (x:X):f x∈f.range:=mem_range.mpr ⟨_,rfl⟩
@[simp] theorem map_top (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):f.map ⊤ = f.range:=rfl
@[simp] theorem comap_bot (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):f.comap ⊥ = f.ker:=rfl
lemma map_le {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {U:X.Cut} {V:Y.Cut} :
    f.map U≤V ↔ ∀ ⦃x:X⦄, x∈U→f x∈V:=by
  constructor
  · exact fun h _ hx=>h (f.map_mem hx)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    exact h hx
lemma gc (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):GaloisConnection f.map f.comap:=fun _ _=>map_le
lemma map_mono (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):Monotone f.map:=f.gc.monotone_l
lemma comap_mono (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):Monotone f.comap:=f.gc.monotone_u
end Hom
def id (X:C.Obj):(OAI.NumberTheory.RFS.Stage.Obj.Hom X X):=⟨_,IsHom.id X⟩
@[simp] theorem id_apply (x:X):X.id x=x:=rfl
def fst (X Y:C.Obj):(OAI.NumberTheory.RFS.Stage.Obj.Hom (((OAI.NumberTheory.RFS.Stage.Obj.prod X Y))) X):=⟨_,IsHom.fst X Y⟩
def snd (X Y:C.Obj):(OAI.NumberTheory.RFS.Stage.Obj.Hom (((OAI.NumberTheory.RFS.Stage.Obj.prod X Y))) Y):=⟨_,IsHom.snd X Y⟩
def Hom.prod (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Z)):(OAI.NumberTheory.RFS.Stage.Obj.Hom X ((OAI.NumberTheory.RFS.Stage.Obj.prod Y Z))):=⟨_,f.ok.prod g.ok⟩
def inl (X Y:C.Obj):(OAI.NumberTheory.RFS.Stage.Obj.Hom X ((OAI.NumberTheory.RFS.Stage.Obj.prod X Y))):=X.id.prod 0
def inr (X Y:C.Obj):(OAI.NumberTheory.RFS.Stage.Obj.Hom Y ((OAI.NumberTheory.RFS.Stage.Obj.prod X Y))):=Hom.prod 0 Y.id
@[simp] theorem fst_apply (p:(OAI.NumberTheory.RFS.Stage.Obj.prod X Y)):fst X Y p=p.1:=rfl
@[simp] theorem snd_apply (p:(OAI.NumberTheory.RFS.Stage.Obj.prod X Y)):snd X Y p=p.2:=rfl
@[simp] theorem Hom.prod_apply (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Z)) (x:X) :
    f.prod g x=(f x,g x):=rfl
@[simp] theorem inl_apply (x:X):inl X Y x=(x,0):=rfl
@[simp] theorem inr_apply (y:Y):inr X Y y=(0,y):=rfl
def Hom.prodMap {Z':C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Z Z')) :
    (OAI.NumberTheory.RFS.Stage.Obj.Hom ((OAI.NumberTheory.RFS.Stage.Obj.prod X Z)) ((OAI.NumberTheory.RFS.Stage.Obj.prod Y Z'))) :=
  (f.comp (fst ..)).prod (g.comp (snd ..))
@[simp] theorem Hom.prodMap_apply {Z':C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Z Z')) (p:(OAI.NumberTheory.RFS.Stage.Obj.prod X Z)) :
    f.prodMap g p=(f p.1,g p.2):=rfl
def Cut.prod (U:X.Cut) (V:Y.Cut):((OAI.NumberTheory.RFS.Stage.Obj.prod X Y)).Cut :=
  (X.fst Y).comap U⊓(X.snd Y).comap V
@[simp] theorem Cut.mem_prod {U:X.Cut} {V:Y.Cut} {p:(OAI.NumberTheory.RFS.Stage.Obj.prod X Y)} :
    p∈U.prod V↔p.1∈U∧p.2∈V := .rfl
namespace Hom
def graphOn (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut):((OAI.NumberTheory.RFS.Stage.Obj.prod X Y)).Cut :=
  (X.fst Y).comap U⊓f.graph
@[simp] theorem mem_graphOn {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {U:X.Cut} {p:(OAI.NumberTheory.RFS.Stage.Obj.prod X Y)} :
    p∈f.graphOn U↔p.1∈U∧f p.1=p.2 := .rfl
@[simp] theorem fst_map_graphOn (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) :
    (X.fst Y).map (f.graphOn U)=U:=by
  apply le_antisymm
  · exact map_le.mpr fun _ h=>(mem_graphOn.mp h).1
  · intro x hx
    exact mem_map.mpr ⟨(x,f x),mem_graphOn.mpr ⟨hx,rfl⟩,rfl⟩
@[simp] theorem snd_map_graphOn (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) :
    (X.snd Y).map (f.graphOn U)=f.map U:=by
  apply le_antisymm
  · rw [map_le]
    intro p hp
    exact mem_map.mpr ⟨_,(mem_graphOn.mp hp).1,(mem_graphOn.mp hp).2⟩
  · exact map_le.mpr fun x hx =>
      mem_map.mpr ⟨(x,f x),mem_graphOn.mpr ⟨hx,rfl⟩,rfl⟩
private lemma rank_wire (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (h:f.toAdd∈C.wire X.mark Y.mark) (U:X.Cut) :
    len (f.map U)+len (U⊓f.ker)=len U:=C.wt_map h U.adm
@[simp] theorem len_graphOn (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) :
    len (f.graphOn U)=len U:=by
  have e:f.graphOn U⊓(X.fst Y).ker = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨x,y⟩ h
    simp only [Cut.mem_inf,mem_graphOn,mem_ker,fst_apply] at h
    change (x∈U∧f x=y)∧x=0 at h
    rcases h with ⟨⟨_,rfl⟩,rfl⟩
    rw [map_zero]
    exact Cut.zero_mem _
  rw [← rank_wire (X.fst Y) (C.wfst ..),e,Cut.len_bot,add_zero,fst_map_graphOn]
lemma rank (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) :
    len (f.map U)+len (U⊓f.ker)=len U:=by
  have e:f.graphOn U⊓(X.snd Y).ker=f.graphOn (U⊓f.ker):=by
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro p
    simp only [Cut.mem_inf,mem_graphOn,mem_ker,snd_apply]
    exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨⟨a,b.trans c⟩,b⟩,
      fun ⟨⟨a,c⟩,b⟩=>⟨⟨a,b⟩,b.symm.trans c⟩⟩
  simpa only [e,len_graphOn,snd_map_graphOn] using
    rank_wire (X.snd Y) (C.wsnd ..) (f.graphOn U)
lemma len_map (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) :
    len (f.map U)=gap U f.ker:=(eq_sub_iff_add_eq.mpr (f.rank U))
end Hom
end OAI.NumberTheory.RFS.Stage.Obj
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.Stage.Obj
variable {C:Stage} {X Y Z:C.Obj}
namespace Hom
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {U:X.Cut} {V:Y.Cut}
@[simp] theorem comp_id (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):f.comp X.id=f:=rfl
@[simp] theorem id_comp (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):Y.id.comp f=f:=rfl
lemma assoc {W:C.Obj} (h:(OAI.NumberTheory.RFS.Stage.Obj.Hom Z W)) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) :
    (h.comp g).comp f=h.comp (g.comp f):=rfl
@[simp] theorem id_map (U:X.Cut):X.id.map U=U:=by apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro qx;simp [mem_map]
@[simp] theorem id_comap (U:X.Cut):X.id.comap U=U:=rfl
lemma comp_comap (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V:Z.Cut) :
    (g.comp f).comap V=f.comap (g.comap V):=rfl
lemma comp_map (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) :
    (g.comp f).map U=g.map (f.map U):=by
  apply eq_of_forall_ge_iff;intro V;rw [gc,comp_comap,gc,gc]
@[simp] theorem map_bot (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):f.map ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem comap_top (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):f.comap ⊤ = ⊤ := f.gc.u_top
lemma map_sup (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U W:X.Cut):f.map (U⊔W)=f.map U⊔f.map W :=
  f.gc.l_sup
lemma comap_inf (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V W:Y.Cut) :
    f.comap (V⊓W)=f.comap V⊓f.comap W:=rfl
lemma map_inf_comap (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) (V:Y.Cut) :
    f.map (U⊓f.comap V)=f.map U⊓V:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro qx
  simp only [mem_map,Cut.mem_inf,mem_comap]
  exact ⟨by rintro ⟨x,⟨a,b⟩,rfl⟩;exact ⟨⟨_,a,rfl⟩,b⟩,
    by rintro ⟨⟨x,a,rfl⟩,b⟩;exact ⟨x,⟨a,b⟩,rfl⟩⟩
lemma map_comap (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V:Y.Cut) :
    f.map (f.comap V)=f.range⊓V:=by simpa using f.map_inf_comap ⊤ V
lemma comap_sup_map (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V:Y.Cut) (U:X.Cut) :
    f.comap (V⊔f.map U)=f.comap V⊔U:=by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,e⟩:=Cut.mem_sup.mp (mem_comap.mp hx)
    refine Cut.mem_sup.mpr ⟨x-z,?_,z,hz,sub_add_cancel _ _⟩
    rwa [mem_comap,map_sub, ← e,toAdd_apply,add_sub_cancel_right]
  · exact sup_le (f.comap_mono le_sup_left) ((f.gc _ _).mp le_sup_right)
lemma comap_map (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) :
    f.comap (f.map U)=f.ker⊔U:=by simpa using f.comap_sup_map ⊥ U
lemma gap_map (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) (V:Y.Cut) :
    gap (f.map U) V=gap U (f.comap V):=by
  have h:f.ker≤f.comap V:=f.comap_mono bot_le
  rw [gap, ← map_inf_comap,len_map,len_map,gap,gap,inf_assoc,inf_eq_right.mpr h,
      sub_sub_sub_cancel_right]
  rfl
lemma ker_eq_bot:f.ker = ⊥ ↔ Function.Injective f:=by
  constructor
  · intro e x y hxy
    rw [← sub_eq_zero, ← Cut.mem_bot, ← e,mem_ker,map_sub,hxy,sub_self]
  · intro hf
    apply le_bot_iff.mp
    intro x hx
    exact Cut.mem_bot.mpr (hf ((mem_ker.mp hx).trans (map_zero f).symm))
lemma range_eq_top:f.range = ⊤ ↔ Function.Surjective f:=by
  rw [← top_le_iff,Cut.le_def]
  simp [mem_range,Function.Surjective]
lemma len_map_of_injective (h:Function.Injective f) (U:X.Cut) :
    len (f.map U)=len U:=by simp [len_map,ker_eq_bot.mpr h,gap]
lemma comap_map_of_injective (h:Function.Injective f) (U:X.Cut) :
    f.comap (f.map U)=U:=by rw [comap_map,ker_eq_bot.mpr h,bot_sup_eq]
lemma map_comap_of_surjective (h:Function.Surjective f) (V:Y.Cut) :
    f.map (f.comap V)=V:=by rw [map_comap,range_eq_top.mpr h,top_inf_eq]
lemma vol_eq (h:Function.Bijective f):X.vol=Y.vol:=by
  simpa [range_eq_top.mpr h.2] using (len_map_of_injective h.1 ⊤).symm
end Hom
lemma IsHom.of_comp_injective {f:X→Y} (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z))
    (h:Function.Injective g) (hf:IsHom X Z (fun x=>g (f x))):IsHom X Y f :=
  ((hf.comp (fst ..)).eq (g.isHom.comp (snd ..))).congr fun _=>h.eq_iff
lemma IsHom.of_comp_surjective {g:Y→Z} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y))
    (h:Function.Surjective f) (hg:IsHom X Z (fun x=>g (f x))):IsHom Y Z g:=by
  have p:((OAI.NumberTheory.RFS.Stage.Obj.prod Y Z)).IsCut (fun y=>∃ x,f x=y.1∧g (f x)=y.2) :=
    IsCut.ex
      (((f.isHom.comp (snd ..)).eq ((fst ..).comp (fst ..))).and
        ((hg.comp (snd ..)).eq ((snd ..).comp (fst ..))))
  exact p.congr fun ⟨y,z⟩=>by
    obtain ⟨x,rfl⟩:=h y
    exact ⟨fun ⟨_,e₁,e₂⟩=>(congrArg g e₁).symm.trans e₂,fun h=>⟨x,rfl,h⟩⟩
structure Iso (X Y:C.Obj) extends hom:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y) where
  bijective:Function.Bijective hom
namespace Iso
instance:FunLike ((OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)) X Y:=⟨fun e=>e.hom,by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases DFunLike.coe_injective (F:=(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) h
  rfl⟩
instance:AddMonoidHomClass ((OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)) X Y where
  map_zero e:=map_zero e.hom
  map_add e:=map_add e.hom
lemma ext {e f:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)} (h:∀ x,e x=f x):e=f:=DFunLike.ext _ _ h
lemma hom_apply (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)) (x:X):e.hom x=e x:=rfl
def toEquiv (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)):X ≃+ Y :=
  AddEquiv.ofBijective e.hom.toAdd e.bijective
def refl (X:C.Obj):(OAI.NumberTheory.RFS.Stage.Obj.Iso X X):=⟨X.id,Function.bijective_id⟩
def trans (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)) (f:(OAI.NumberTheory.RFS.Stage.Obj.Iso Y Z)):(OAI.NumberTheory.RFS.Stage.Obj.Iso X Z) :=
  ⟨f.hom.comp e.hom,f.bijective.comp e.bijective⟩
lemma injective (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)):Function.Injective e:=e.bijective.1
lemma surjective (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)):Function.Surjective e:=e.bijective.2
def symm (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)):(OAI.NumberTheory.RFS.Stage.Obj.Iso Y X) :=
  ⟨⟨e.toEquiv.symm,IsHom.of_comp_injective e.hom e.injective (by
    show IsHom Y Y (fun y=>e.toEquiv (e.toEquiv.symm y))
    simpa using IsHom.id Y)⟩,
   e.toEquiv.symm.bijective⟩
@[simp] theorem refl_apply (x:X):refl X x=x:=rfl
@[simp] theorem trans_apply (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)) (f:(OAI.NumberTheory.RFS.Stage.Obj.Iso Y Z)) (x:X) :
    e.trans f x=f (e x):=rfl
@[simp] theorem symm_apply_apply (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)) (x:X) :
    e.symm (e x)=x:=e.toEquiv.symm_apply_apply _
@[simp] theorem apply_symm_apply (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)) (y:Y) :
    e (e.symm y)=y:=e.toEquiv.apply_symm_apply _
lemma vol_eq (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)):X.vol=Y.vol:=Hom.vol_eq e.bijective
end Iso
def transportIso (X:C.Obj) {β:Type 1} [AddCommGroup β] (e:X ≃+ β) :
    (OAI.NumberTheory.RFS.Stage.Obj.Iso X (X.transport e)) :=
  ⟨⟨_,IsHom.wire (C.wtrans _ e)⟩,e.bijective⟩
section prod
lemma inl_injective:Function.Injective (inl X Y) :=
  fun _ _ h=>congrArg Prod.fst h
lemma inr_injective:Function.Injective (inr X Y) :=
  fun _ _ h=>congrArg Prod.snd h
variable (U:X.Cut) (V:Y.Cut)
@[simp] theorem fst_map_prod:(fst X Y).map (U.prod V)=U:=by
  apply le_antisymm (Hom.map_le.mpr fun _ h=>(Cut.mem_prod.mp h).1)
  intro x hx
  exact Hom.mem_map.mpr ⟨(x,0),⟨hx,V.zero_mem⟩,rfl⟩
@[simp] theorem snd_map_prod:(snd X Y).map (U.prod V)=V:=by
  apply le_antisymm (Hom.map_le.mpr fun _ h=>(Cut.mem_prod.mp h).2)
  intro x hx
  exact Hom.mem_map.mpr ⟨(0,x),⟨U.zero_mem,hx⟩,rfl⟩
@[simp] theorem Cut.len_prod:len (U.prod V)=len U+len V:=by
  have e:U.prod V⊓(fst X Y).ker=(inr X Y).map V:=by
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;rintro ⟨x,y⟩
    rw [mem_inf,mem_prod,Hom.mem_ker,Hom.mem_map]
    change (x∈U∧y∈V)∧x=0 ↔ ∃ z∈V,(0,z)=(x,y)
    constructor
    · rintro ⟨⟨_,h⟩,rfl⟩;exact ⟨_,h,rfl⟩
    · rintro ⟨_,h,e⟩;cases e;exact ⟨⟨U.zero_mem,h⟩,rfl⟩
  rw [← (fst X Y).rank,fst_map_prod,e,Hom.len_map_of_injective inr_injective]
@[simp] theorem Cut.prod_top_top:(⊤ : X.Cut).prod (⊤ : Y.Cut) = ⊤ := by apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro qx;exact ⟨fun _=>Cut.mem_top,fun _=>Cut.mem_prod.mpr ⟨Cut.mem_top,Cut.mem_top⟩⟩
@[simp] theorem vol_prod (X Y:C.Obj):((OAI.NumberTheory.RFS.Stage.Obj.prod X Y)).vol=X.vol+Y.vol:=by
  simpa using Cut.len_prod (⊤ : X.Cut) (⊤ : Y.Cut)
end prod
end OAI.NumberTheory.RFS.Stage.Obj
namespace OAI.NumberTheory.RFS.Stage
class Bounded (C:Stage):Prop where
  skeleton:∃ (ι:Type 1) (Y:ι→C.Obj), ∀ X, ∃ i,Nonempty ((OAI.NumberTheory.RFS.Stage.Obj.Iso X (Y i)))
end OAI.NumberTheory.RFS.Stage
end
noncomputable section
namespace OAI.NumberTheory.RFS.Stage.Obj.Hom
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C:Stage} {X Y Z W:C.Obj} {U:X.Cut} {V:Y.Cut}
@[simp] theorem comp_zero (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)):g.comp (0:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y))=0:=by apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro qx;simp
@[simp] theorem zero_comp (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):(0:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)).comp f=0:=rfl
lemma comp_add (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (f f':(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) :
    g.comp (f+f')=g.comp f+g.comp f':=by apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro qx;simp
lemma add_comp (g g':(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) :
    (g+g').comp f=g.comp f+g'.comp f:=rfl
lemma comp_sum {ι:Type*} (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (f:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (s:Finset ι) :
    g.comp (∑ i∈s,f i) = ∑ i∈s,g.comp (f i):=by apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro qx;simp
lemma sum_comp {ι:Type*} (g:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (s:Finset ι) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) :
    (∑ i∈s,g i).comp f = ∑ i∈s,(g i).comp f:=by apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro qx;simp
instance:Ring ((OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) where
  one:=X.id
  mul:=comp
  mul_assoc:=assoc
  one_mul:=id_comp
  mul_one:=comp_id
  left_distrib:=comp_add
  right_distrib:=add_comp
  zero_mul:=zero_comp
  mul_zero:=comp_zero
@[simp] theorem one_apply (x:X):(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) x=x:=rfl
@[simp] theorem mul_apply (f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (x:X):(f*g) x=f (g x):=rfl
@[simp] theorem one_map (U:X.Cut):(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)).map U=U:=id_map _
@[simp] theorem one_comap (U:X.Cut):(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)).comap U=U:=id_comap _
lemma mul_map (f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (U):(f*g).map U=f.map (g.map U):=comp_map ..
lemma mul_comap (f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (U):(f*g).comap U=g.comap (f.comap U):=comp_comap ..
@[simp] theorem zero_map (U:X.Cut):(0:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)).map U = ⊥ :=
  le_bot_iff.mp (map_le.mpr fun _ _=>Cut.mem_bot.mpr rfl)
@[simp] theorem zero_comap (V:Y.Cut):(0:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)).comap V = ⊤ :=
  top_le_iff.mp fun _ _=>V.zero_mem
lemma add_map_le {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} (hf:f.map U≤V) (hg:g.map U≤V) :
    (f+g).map U≤V :=
  map_le.mpr fun _ hx=>V.add_mem (map_le.mp hf hx) (map_le.mp hg hx)
@[simp] theorem neg_map (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U):(-f).map U=f.map U:=by
  have h (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):(-f).map U≤f.map U :=
    map_le.mpr fun _ hx=>(f.map U).neg_mem (f.map_mem hx)
  exact le_antisymm (h f) (by simpa using h (-f))
lemma sum_map_le {ι:Type*} {f:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {s:Finset ι}
    (h:∀ i∈s,(f i).map U≤V):(∑ i∈s,f i).map U≤V:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs]
    exact add_map_le (h _ (Finset.mem_insert_self ..))
      (ih fun j hj=>h _ (Finset.mem_insert_of_mem hj))
lemma map_le_range (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U):f.map U≤f.range:=f.map_mono le_top
lemma ker_le_comap (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V):f.ker≤f.comap V:=f.comap_mono bot_le
lemma map_iSup [C.Full] {ι:Sort*} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:ι→X.Cut) :
    f.map (⨆ i,U i) = ⨆ i,f.map (U i):=f.gc.l_iSup
lemma len_map_le (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U):len (f.map U)≤len U:=by
  rw [len_map,gap_eq]
  exact sub_le_self _ (Cut.len_nonneg _)
lemma len_grade (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U V) :
    len (U⊓f.comap V)+len (f.map U⊔V)=len U+len V:=by
  rw [← sub_eq_iff_eq_add,add_sub_assoc, ← gap_eq_sup,gap_map,gap_eq]
  exact add_sub_cancel _ _
lemma gap_map_le_map (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U U'):gap (f.map U) (f.map U')≤gap U U':=by
  rw [gap_map];exact gap_anti_right _ ((f.gc _ _).mp le_rfl)
lemma gap_comap_le_comap (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V V'):gap (f.comap V) (f.comap V')≤gap V V':=by
  rw [← gap_map];exact gap_mono_left ((f.gc _ _).mpr le_rfl) _
lemma len_map_eq_of_le {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {U U':X.Cut} (h:len (f.map U)=len U)
    (hle:U'≤U):len (f.map U')=len U':=by
  have hh:=f.gap_map_le_map U U'
  rw [gap_of_ge (f.map_mono hle),gap_of_ge hle,h] at hh
  exact le_antisymm (f.len_map_le _) ((sub_le_sub_iff_left _).mp hh)
section
variable [C.Full]
lemma dist_map_le (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U U'):dist (f.map U) (f.map U')≤dist U U':=by
  rw [dist_eq_d1,dist_eq_d1]
  exact add_le_add (f.gap_map_le_map ..) (f.gap_map_le_map ..)
lemma dist_comap_le (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V V'):dist (f.comap V) (f.comap V')≤dist V V':=by
  rw [dist_eq_d1,dist_eq_d1]
  exact add_le_add (f.gap_comap_le_comap ..) (f.gap_comap_le_comap ..)
lemma lipschitz_map (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):LipschitzWith 1 f.map :=
  LipschitzWith.of_dist_le_mul fun x y=>by simpa using f.dist_map_le x y
lemma lipschitz_comap (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):LipschitzWith 1 f.comap :=
  LipschitzWith.of_dist_le_mul fun x y=>by simpa using f.dist_comap_le x y
lemma continuous_map (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):Continuous f.map :=
  f.lipschitz_map.continuous
lemma continuous_comap (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):Continuous f.comap :=
  f.lipschitz_comap.continuous
end
def Stable (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)) (U:X.Cut):Prop:=f.map U≤U
namespace Stable
variable {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} {U':X.Cut}
lemma mem (h:f.Stable U) {x} (hx:x∈U):f x∈U:=map_le.mp h hx
@[simp] theorem bot:f.Stable ⊥ := by simp [Stable]
@[simp] theorem top:f.Stable ⊤ := by simp [Stable]
lemma inf (h:f.Stable U) (h':f.Stable U'):f.Stable (U⊓U') :=
  le_inf ((f.map_mono inf_le_left).trans h) ((f.map_mono inf_le_right).trans h')
lemma sup (h:f.Stable U) (h':f.Stable U'):f.Stable (U⊔U'):=by
  rw [Stable,map_sup];exact sup_le_sup h h'
lemma iInf [C.Full] {ι:Sort*} {u:ι→X.Cut} (h:∀ i,f.Stable (u i)) :
    f.Stable (⨅ i,u i) :=
  le_iInf fun i=>(f.map_mono (iInf_le _ i)).trans (h i)
lemma iSup [C.Full] {ι:Sort*} {u:ι→X.Cut} (h:∀ i,f.Stable (u i)) :
    f.Stable (⨆ i,u i):=by
  rw [Stable,map_iSup];exact iSup_mono h
@[simp] theorem zero:(0:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)).Stable U:=by simp [Stable]
@[simp] theorem one:(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)).Stable U:=by simp [Stable]
lemma neg (h:f.Stable U):(-f).Stable U:=by rwa [Stable,neg_map]
lemma add (h:f.Stable U) (h':g.Stable U):(f+g).Stable U:=add_map_le h h'
lemma sub (h:f.Stable U) (h':g.Stable U):(f-g).Stable U:=by
  rw [sub_eq_add_neg];exact h.add h'.neg
lemma mul (h:f.Stable U) (h':g.Stable U):(f*g).Stable U:=by
  rw [Stable,mul_map];exact (f.map_mono h').trans h
lemma sum {ι:Type*} {p:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} {s:Finset ι}
    (h:∀ i∈s,(p i).Stable U):(∑ i∈s,p i).Stable U :=
  sum_map_le h
lemma map {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Y)} {e:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} (h:f.Stable U)
    (he:g.comp e=e.comp f):g.Stable (e.map U):=by
  rw [Stable, ← comp_map,he,comp_map]
  exact e.map_mono h
lemma comap {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Y)} {e:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} (h:g.Stable V)
    (he:g.comp e=e.comp f):f.Stable (e.comap V):=by
  rw [Stable, ← e.gc, ← comp_map, ← he,comp_map]
  exact (g.map_mono (e.gc.l_u_le _)).trans h
end Stable
lemma isClosed_stable [C.Full] (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)):IsClosed {U | f.Stable U} :=
  isClosed_le f.continuous_map continuous_id
variable {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)}
lemma len_add_map (hf:f*f=f) (hfg:f*g=0) (hgf:g*f=0)
    (h:f.Stable U) :
    len ((f+g).map U)=len (f.map U)+len (g.map U):=by
  rw [← f.rank, ← mul_map,mul_add,hf,hfg,add_zero]
  suffices (f+g).map U⊓f.ker=g.map U by rw [this]
  have hfg':f.map (g.map U) = ⊥ := by rw [← mul_map,hfg,zero_map]
  apply le_antisymm
  · intro x hx
    obtain ⟨hx₁,hx₂⟩:=Cut.mem_inf.mp hx
    obtain ⟨y,hy,rfl⟩:=mem_map.mp hx₁
    rw [mem_ker, ← mul_apply,mul_add,hf,hfg,add_zero] at hx₂
    rw [add_apply,hx₂,zero_add]
    exact g.map_mem hy
  · refine le_inf ?_ ((f.gc _ _).mp hfg'.le)
    have e:(f+g)*(1-f)=g:=by rw [mul_sub,mul_one,add_mul,hf,hgf,add_zero,add_sub_cancel_left]
    calc
      g.map U=(f+g).map ((1-f).map U):=by rw [← mul_map,e]
      _≤_:=(f+g).map_mono (Stable.one.sub h)
lemma map_eq_inf (hf:f*f=f) (h:f.Stable U):f.map U=U⊓f.range:=by
  refine le_antisymm (le_inf h (f.map_le_range _)) ?_
  intro x hx
  obtain ⟨y,rfl⟩:=mem_range.mp hx.2
  exact mem_map.mpr ⟨_,hx.1,by rw [← mul_apply,hf]⟩
lemma map_inf (hf:f*f=f) {U':X.Cut} (h:f.Stable U) (h':f.Stable U') :
    f.map (U⊓U')=f.map U⊓f.map U':=by
  rw [map_eq_inf hf h,map_eq_inf hf h',map_eq_inf hf (h.inf h')]
  rw [inf_assoc,inf_assoc,inf_left_comm f.range,inf_idem]
end OAI.NumberTheory.RFS.Stage.Obj.Hom
namespace OAI.NumberTheory.RFS
open Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C:Stage} {X:C.Obj} {ι:Type*}
structure Ortho (p:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)):Prop where
  sq (i):p i*p i=p i
  mul {i j}:i≠j→p i*p j=0
namespace Ortho
variable {p:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} (hp:Ortho p)
include hp
lemma commute (i j):Commute (p i) (p j):=by
  by_cases h:i=j
  · rw [h]
  · exact (hp.mul h).trans (hp.mul (Ne.symm h)).symm
lemma len_sum_map {s:Finset ι} {U} (h:∀ i∈s,(p i).Stable U) :
    len ((∑ i∈s,p i).map U) = ∑ i∈s,len ((p i).map U):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs,Finset.sum_insert hs,Hom.len_add_map (hp.sq i)]
    · rw [ih fun j hj=>h _ (Finset.mem_insert_of_mem hj)]
    · change (p i).comp _=_
      rw [Hom.comp_sum]
      exact Finset.sum_eq_zero fun j hj=>hp.mul (by rintro rfl;contradiction)
    · change (∑ j∈s,p j).comp _=_
      rw [Hom.sum_comp]
      exact Finset.sum_eq_zero fun j hj=>hp.mul (by rintro rfl;contradiction)
    · exact h _ (Finset.mem_insert_self ..)
lemma stable_map (U) (i j):(p i).Stable ((p j).map U):=by
  rw [Hom.Stable, ← Hom.mul_map]
  by_cases he:i=j
  · rw [he,hp.sq]
  · rw [hp.mul he,Hom.zero_map]
    exact bot_le
lemma map_iSup_map [C.Full] (U:ι→X.Cut) (i) :
    (p i).map (⨆ j,(p j).map (U j))=(p i).map (U i):=by
  rw [Hom.map_iSup]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rw [← Hom.mul_map]
    by_cases he:i=j
    · rw [he,hp.sq]
    · rw [hp.mul he,Hom.zero_map]
      exact bot_le
  · apply le_iSup_of_le i
    rw [← Hom.mul_map,hp.sq]
variable [Fintype ι] (hp1 : ∑ i,p i=1)
include hp1
lemma len_eq_sum {U} (h:∀ i,(p i).Stable U) :
    len U = ∑ i,len ((p i).map U):=by
  rw [← hp.len_sum_map (fun i _=>h i),hp1,Hom.one_map]
lemma gap_eq_sum {U V} (hU:∀ i,(p i).Stable U) (hV:∀ i,(p i).Stable V) :
    gap U V = ∑ i,gap ((p i).map U) ((p i).map V):=by
  simp only [gap_eq_sup,Finset.sum_sub_distrib, ← Hom.map_sup]
  rw [← hp.len_eq_sum hp1 hV, ← hp.len_eq_sum hp1 (fun i=>(hU i).sup (hV i))]
omit hp
lemma le_of_map_le {U V} (h:∀ i,(p i).map U≤V):U≤V:=by
  simpa [hp1] using Hom.sum_map_le (s:=Finset.univ) (fun i _=>h i)
lemma iSup_map [C.Full] {U} (h:∀ i,(p i).Stable U):(⨆ i,(p i).map U)=U :=
  le_antisymm (iSup_le h) (le_of_map_le hp1 fun i=>le_iSup (fun i=>(p i).map U) i)
end Ortho
end OAI.NumberTheory.RFS
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.Stage.Obj
variable {C:Stage} {X Y Z:C.Obj}
namespace Cut
variable (U:X.Cut)
def incl:(OAI.NumberTheory.RFS.Stage.Obj.Hom U.sub X):=⟨_,IsHom.wire (C.wincl _ _ U.adm)⟩
@[simp] theorem incl_mk (x:X) (hx:x∈U):U.incl ⟨x,hx⟩=x:=rfl
@[simp] theorem incl_mem (x:U.sub):U.incl x∈U:=x.2
lemma incl_injective:Function.Injective U.incl:=Subtype.val_injective
@[simp] theorem range_incl:U.incl.range=U:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro x
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨y,rfl⟩;exact y.2,fun h=>⟨⟨x,h⟩,rfl⟩⟩
@[simp] theorem ker_incl:U.incl.ker = ⊥ := Hom.ker_eq_bot.mpr U.incl_injective
@[simp] theorem len_incl_map (V:U.sub.Cut):len (U.incl.map V)=len V :=
  Hom.len_map_of_injective U.incl_injective V
@[simp] theorem vol_sub:U.sub.vol=len U:=by simpa using (U.len_incl_map ⊤).symm
def proj:(OAI.NumberTheory.RFS.Stage.Obj.Hom X U.quot):=⟨_,IsHom.wire (C.wproj _ _ U.adm)⟩
lemma proj_surjective:Function.Surjective U.proj :=
  QuotientAddGroup.mk'_surjective _
@[simp] theorem proj_eq_zero (x:X):U.proj x=0↔x∈U :=
  QuotientAddGroup.eq_zero_iff _
lemma proj_eq_proj (x y:X):U.proj x=U.proj y↔x-y∈U:=by
  rw [← sub_eq_zero, ← map_sub,proj_eq_zero]
@[simp] theorem ker_proj:U.proj.ker=U:=ext fun _=>U.proj_eq_zero _
@[simp] theorem range_proj:U.proj.range = ⊤ :=
  Hom.range_eq_top.mpr U.proj_surjective
@[simp] theorem len_proj_map (V:X.Cut):len (U.proj.map V)=gap V U:=by
  rw [Hom.len_map,ker_proj]
@[simp] theorem vol_quot:U.quot.vol=X.vol - len U:=by
  simpa [gap] using U.len_proj_map ⊤
end Cut
namespace Hom
def restrict (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V:Y.Cut) (h:f.range≤V):(OAI.NumberTheory.RFS.Stage.Obj.Hom X V.sub) :=
  ⟨fun x=>⟨f x,h (f.range_mem x)⟩,IsHom.of_comp_injective V.incl V.incl_injective f.ok⟩
@[simp] theorem incl_restrict (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (V:Y.Cut) (h:f.range≤V) (x:X) :
    V.incl (f.restrict V h x)=f x:=rfl
def descend (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) (h:U≤f.ker):(OAI.NumberTheory.RFS.Stage.Obj.Hom U.quot Y) :=
  ⟨QuotientAddGroup.lift U.sg f.toAdd h,
    IsHom.of_comp_surjective U.proj U.proj_surjective f.ok⟩
@[simp] theorem descend_proj (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) (h:U≤f.ker) (x:X) :
    f.descend U h (U.proj x)=f x:=rfl
variable (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (U:X.Cut) (V:Y.Cut)
def subMap (h:f.map U≤V):(OAI.NumberTheory.RFS.Stage.Obj.Hom U.sub V.sub) :=
  (f.comp U.incl).restrict V (by rwa [range,comp_map,map_top,Cut.range_incl])
@[simp] theorem incl_subMap (h:f.map U≤V) (x:U.sub) :
    V.incl (f.subMap U V h x)=f (U.incl x):=rfl
def quotMap (h:f.map U≤V):(OAI.NumberTheory.RFS.Stage.Obj.Hom U.quot V.quot) :=
  (V.proj.comp f).descend U (fun _ hx=>mem_ker.mpr ((V.proj_eq_zero _).mpr (h (f.map_mem hx))))
@[simp] theorem quotMap_proj (h:f.map U≤V) (x:X) :
    f.quotMap U V h (U.proj x)=V.proj (f x):=rfl
end Hom
namespace Cut
variable (D N:X.Cut)
abbrev interval:C.Obj:=(D.proj.map N).sub
@[simp] theorem vol_interval:(D.interval N).vol=gap N D:=by
  rw [interval,vol_sub,len_proj_map]
def cls:(OAI.NumberTheory.RFS.Stage.Obj.Hom N.sub (D.interval N)):=D.proj.subMap N _ le_rfl
@[simp] theorem incl_cls (x:N.sub) :
    (D.proj.map N).incl (D.cls N x)=D.proj (N.incl x):=rfl
lemma cls_surjective:Function.Surjective (D.cls N):=by
  intro y
  obtain ⟨x,hx,e⟩:=Hom.mem_map.mp ((D.proj.map N).incl_mem y)
  exact ⟨⟨x,hx⟩,(D.proj.map N).incl_injective e⟩
@[simp] theorem cls_eq_zero (x:N.sub):D.cls N x=0↔N.incl x∈D:=by
  rw [← (D.proj.map N).incl_injective.eq_iff,map_zero,incl_cls,proj_eq_zero]
end Cut
namespace Hom
variable (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (D N:X.Cut) (E M:Y.Cut)
def intervalMap (hd:f.map D≤E) (hn:f.map N≤M) :
    (OAI.NumberTheory.RFS.Stage.Obj.Hom (D.interval N) (E.interval M)) :=
  (f.quotMap D E hd).subMap _ _ (by
    rw [map_le]
    intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    rw [quotMap_proj]
    exact E.proj.map_mem (hn (f.map_mem hx)))
@[simp] theorem intervalMap_cls (hd:f.map D≤E) (hn:f.map N≤M) (x:N.sub) :
    f.intervalMap D N E M hd hn (D.cls N x)=E.cls M (f.subMap N M hn x):=rfl
end Hom
end OAI.NumberTheory.RFS.Stage.Obj
end
noncomputable section
namespace OAI.NumberTheory.RFS.Stage.Obj
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C:Stage} {X Y Z:C.Obj}
namespace Cut
variable (D N:X.Cut)
def pre (U:(D.interval N).Cut):X.Cut :=
  N.incl.map ((D.cls N).comap U)
def part (U:X.Cut):(D.interval N).Cut :=
  (D.cls N).map (N.incl.comap U)
lemma mem_pre (U) {x} :
    x∈D.pre N U ↔ ∃ h:x∈N,D.cls N ⟨x,h⟩∈U:=by
  rw [pre,Hom.mem_map]
  exact ⟨by rintro ⟨⟨_,h⟩,hx,rfl⟩;exact ⟨h,hx⟩,
    fun ⟨h,hx⟩=>⟨_,hx,rfl⟩⟩
lemma pre_le (U):D.pre N U≤N :=
  (N.incl.map_le_range _).trans N.range_incl.le
@[simp] theorem incl_mem_pre (U) (x:N.sub) :
    N.incl x∈D.pre N U↔D.cls N x∈U:=by
  rw [mem_pre]
  exact ⟨fun ⟨_,h⟩=>h,fun h=>⟨x.2,h⟩⟩
@[simp] theorem pre_top:D.pre N ⊤ = N:=by simp [pre]
@[simp] theorem pre_bot:D.pre N ⊥ = N⊓D:=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro x
  rw [mem_pre,mem_inf]
  exact ⟨fun ⟨h,hx⟩=>⟨h,(D.cls_eq_zero N ⟨x,h⟩).mp (mem_bot.mp hx)⟩,
    fun ⟨h,hx⟩=>⟨h,mem_bot.mpr ((D.cls_eq_zero N _).mpr hx)⟩⟩
lemma pre_mono:Monotone (D.pre N) :=
  N.incl.map_mono.comp (D.cls N).comap_mono
lemma part_mono:Monotone (D.part N) :=
  (D.cls N).map_mono.comp N.incl.comap_mono
lemma inf_le_pre (U):N⊓D≤D.pre N U:=by rw [← pre_bot];exact D.pre_mono N bot_le
lemma le_pre (h:D≤N) (U):D≤D.pre N U:=by
  simpa [inf_eq_right.mpr h] using D.inf_le_pre N U
@[simp] theorem part_pre (U):D.part N (D.pre N U)=U:=by
  rw [part,pre,Hom.comap_map_of_injective N.incl_injective,
    Hom.map_comap_of_surjective (D.cls_surjective N)]
@[simp] theorem pre_le_pre (U V):D.pre N U≤D.pre N V↔U≤V :=
  ⟨fun h=>by simpa using D.part_mono N h,fun h=>D.pre_mono N h⟩
lemma pre_injective:Function.Injective (D.pre N) :=
  Function.LeftInverse.injective (D.part_pre N)
lemma pre_part (U):D.pre N (D.part N U)=N⊓D⊔(N⊓U):=by
  rw [pre,part,Hom.comap_map,Hom.map_sup,Hom.map_comap,range_incl]
  rw [← D.pre_bot N]
  rfl
lemma pre_part_of_le {U} (hd:D≤U) (hn:U≤N) :
    D.pre N (D.part N U)=U:=by
  rw [pre_part,inf_eq_right.mpr hn,sup_eq_right.mpr (inf_le_right.trans hd)]
lemma part_le (U V):D.part N U≤V↔N⊓U≤D.pre N V:=by
  rw [← D.pre_le_pre N,pre_part,sup_le_iff,and_iff_right (D.inf_le_pre ..)]
lemma pre_inf (U V):D.pre N (U⊓V)=D.pre N U⊓D.pre N V:=by
  apply le_antisymm (le_inf (D.pre_mono N inf_le_left) (D.pre_mono N inf_le_right))
  intro x hx
  obtain ⟨hx,hy⟩:=mem_inf.mp hx
  obtain ⟨h,hx⟩:=(D.mem_pre N _).mp hx
  obtain ⟨_,hy⟩:=(D.mem_pre N _).mp hy
  exact (D.mem_pre N _).mpr ⟨h,hx,hy⟩
lemma pre_sup (U V):D.pre N (U⊔V)=D.pre N U⊔D.pre N V:=by
  have h:(D.cls N).comap (U⊔V)=(D.cls N).comap U⊔(D.cls N).comap V:=by
    rw [← Hom.comap_sup_map,Hom.map_comap_of_surjective (D.cls_surjective N)]
  rw [pre,pre,pre,h,Hom.map_sup]
lemma len_pre (U):len (D.pre N U)=len U+len (N⊓D):=by
  rw [← D.pre_bot N,pre,pre,len_incl_map,len_incl_map,
    ← (D.cls N).rank,Hom.map_comap_of_surjective (D.cls_surjective N),
    inf_eq_right.mpr ((D.cls N).ker_le_comap _)]
  rfl
lemma gap_pre (U V):gap (D.pre N U) (D.pre N V)=gap U V:=by
  rw [gap_eq, ← pre_inf,len_pre,len_pre,add_sub_add_right_eq_sub,gap_eq]
lemma len_part (U):len (D.part N U)=gap (N⊓U) D:=by
  have h:=D.gap_pre N (D.part N U) ⊥
  rw [gap_eq (D.part ..),inf_bot_eq,len_bot,sub_zero,pre_part,pre_bot,gap_sup'] at h
  rw [← h,gap_eq,gap_eq,inf_assoc,inf_left_comm U, ← inf_assoc,inf_idem, ← inf_assoc]
end Cut
namespace Hom
variable (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (D N:X.Cut) (E M:Y.Cut)
variable (hd:f.map D≤E) (hn:f.map N≤M)
lemma pre_comap (V) :
    D.pre N ((f.intervalMap D N E M hd hn).comap V) =
      N⊓f.comap (E.pre M V):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro x
  rw [Cut.mem_pre,Cut.mem_inf,mem_comap]
  by_cases hx:x∈N
  · rw [exists_prop_of_true hx,and_iff_right hx,mem_comap,intervalMap_cls]
    exact (E.incl_mem_pre M V (f.subMap N M hn ⟨x,hx⟩)).symm
  · exact iff_of_false (fun ⟨h,_⟩=>hx h) (fun h=>hx h.1)
lemma interval_map_le (U V) :
    (f.intervalMap D N E M hd hn).map U≤V↔f.map (D.pre N U)≤E.pre M V:=by
  rw [gc (f.intervalMap ..), ← D.pre_le_pre N,pre_comap,
    le_inf_iff,and_iff_right (D.pre_le ..), ← f.gc]
lemma interval_map (U) :
    (f.intervalMap D N E M hd hn).map U=E.part M (f.map (D.pre N U)):=by
  apply eq_of_forall_ge_iff
  intro V
  rw [interval_map_le,Cut.part_le,inf_eq_right.mpr ((f.map_mono (D.pre_le ..)).trans hn)]
lemma pre_map (U) :
    E.pre M ((f.intervalMap D N E M hd hn).map U) =
      M⊓E⊔f.map (D.pre N U):=by
  rw [interval_map,Cut.pre_part,inf_eq_right.mpr ((f.map_mono (D.pre_le ..)).trans hn)]
lemma pre_range :
    E.pre M (f.intervalMap D N E M hd hn).range=M⊓E⊔f.map N:=by
  rw [range,pre_map,Cut.pre_top]
lemma len_interval_map (U) :
    len ((f.intervalMap D N E M hd hn).map U)=gap (f.map (D.pre N U)) E:=by
  rw [interval_map,Cut.len_part,inf_eq_right.mpr ((f.map_mono (D.pre_le ..)).trans hn)]
lemma len_interval_range :
    len (f.intervalMap D N E M hd hn).range=gap (f.map N) E:=by
  rw [range,len_interval_map,Cut.pre_top]
lemma pre_grade (U V) :
    let f':=f.intervalMap D N E M hd hn
    D.pre N (U⊓f'.comap V)=D.pre N U⊓f.comap (E.pre M V) ∧
      E.pre M (f'.map U⊔V)=f.map (D.pre N U)⊔E.pre M V:=by
  constructor
  · rw [Cut.pre_inf,pre_comap, ← inf_assoc,inf_eq_left.mpr (D.pre_le ..)]
  · rw [Cut.pre_sup,pre_map,sup_comm (_⊓_),sup_assoc,
      sup_eq_right.mpr (E.inf_le_pre ..)]
lemma ext_interval {g h:(OAI.NumberTheory.RFS.Stage.Obj.Hom (D.interval N) Y)}
    (he:∀ x,g (D.cls N x)=h (D.cls N x)):g=h :=
  ext fun x=>by obtain ⟨x,rfl⟩:=D.cls_surjective N x;exact he x
variable {f D N E M}
lemma intervalMap_comp {F L:Z.Cut} {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)}
    (he:g.map E≤F) (hm:g.map M≤L) :
    (g.intervalMap E M F L he hm).comp (f.intervalMap D N E M hd hn) =
      (g.comp f).intervalMap D N F L
        (by rw [comp_map];exact (g.map_mono hd).trans he)
        (by rw [comp_map];exact (g.map_mono hn).trans hm):=by
  apply ext_interval;intro;rfl
@[simp] theorem intervalMap_id (D N:X.Cut) :
    X.id.intervalMap D N D N (by simp) (by simp)=(D.interval N).id:=by
  apply ext_interval;intro;rfl
@[simp] theorem intervalMap_one (D N:X.Cut) :
    (1:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)).intervalMap D N D N (by simp) (by simp)=1:=intervalMap_id D N
@[simp] theorem intervalMap_zero (D N:X.Cut) (E M:Y.Cut) :
    (0:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)).intervalMap D N E M (by simp) (by simp)=0:=by
  apply ext_interval;intro
  rw [zero_apply,intervalMap_cls,Cut.cls_eq_zero,incl_subMap,zero_apply]
  exact E.zero_mem
lemma intervalMap_add {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} (hd':g.map D≤E) (hn':g.map N≤M) :
    (f+g).intervalMap D N E M (add_map_le hd hd') (add_map_le hn hn') =
      f.intervalMap D N E M hd hn+g.intervalMap D N E M hd' hn':=by
  apply ext_interval;intro
  rw [add_apply,intervalMap_cls,intervalMap_cls,intervalMap_cls, ← map_add]
  rfl
end Hom
end OAI.NumberTheory.RFS.Stage.Obj
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.Stage.Obj
variable {C:Stage} {X Y Z:C.Obj}
variable {ι:Type} [Finite ι] {A:ι→C.Obj}
def eval (A:ι→C.Obj) (i:ι):(OAI.NumberTheory.RFS.Stage.Obj.Hom (C.pi A) (A i)) :=
  ⟨_,IsHom.wire (C.weval _ i)⟩
@[simp] theorem eval_apply (i:ι) (x:C.pi A):eval A i x=x i:=rfl
lemma IsHom.pi {f:X→C.pi A} (h:∀ i,IsHom X (A i) (fun x=>f x i)) :
    IsHom X (C.pi A) f:=by
  have q:((OAI.NumberTheory.RFS.Stage.Obj.prod X (C.pi A))).IsCut (fun p=>∀ i,f p.1 i=p.2 i) :=
    IsCut.all fun i=>((h i).comp (fst ..)).eq ((eval A i).isHom.comp (snd ..))
  exact q.congr fun _=>funext_iff.symm
def Hom.pi (f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom X (A i))):(OAI.NumberTheory.RFS.Stage.Obj.Hom X (C.pi A)) :=
  ⟨fun x i=>f i x,IsHom.pi (fun i=>(f i).isHom)⟩
@[simp] theorem Hom.pi_apply (f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom X (A i))) (x:X) (i:ι) :
    Hom.pi f x i=f i x:=rfl
def Hom.piMap {B:ι→C.Obj} (f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom (A i) (B i))) :
    (OAI.NumberTheory.RFS.Stage.Obj.Hom (C.pi A) (C.pi B)) :=
  Hom.pi fun i=>(f i).comp (eval A i)
@[simp] theorem Hom.piMap_apply {B:ι→C.Obj} (f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom (A i) (B i)))
    (x:C.pi A) (i:ι):Hom.piMap f x i=f i (x i):=rfl
section
variable [DecidableEq ι]
def single (A:ι→C.Obj) (i:ι):(OAI.NumberTheory.RFS.Stage.Obj.Hom (A i) (C.pi A)) :=
  ⟨Pi.single (M:=fun i=>A i) i,IsHom.pi (by
    intro j
    by_cases h:j=i
    · subst j;simpa using IsHom.id (A i)
    · simpa [Pi.single_eq_of_ne h] using IsHom.zero (X:=A i) (Y:=A j))⟩
@[simp] theorem single_apply_same (i:ι) (x:A i) :
    single A i x i=x:=Pi.single_eq_same (M:=fun i=>A i) i x
@[simp] theorem single_apply_of_ne {i j:ι} (h:j≠i) (x:A i) :
    single A i x j=0:=Pi.single_eq_of_ne (M:=fun i=>A i) h x
end
namespace Cut
def pi (U:∀ i,(A i).Cut):(C.pi A).Cut :=
  (IsCut.all fun i=>(U i).isCut.comp (eval A i).isHom).cut
@[simp] theorem mem_pi {U:∀ i,(A i).Cut} {x:C.pi A} :
    x∈pi U ↔ ∀ i,x i∈U i := .rfl
@[simp] theorem pi_top:pi (fun i=>(⊤ : (A i).Cut)) = ⊤ := by apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro qx;exact ⟨fun _=>mem_top,fun _=>mem_pi.mpr fun _=>mem_top⟩
@[simp] theorem pi_bot:pi (fun i=>(⊥ : (A i).Cut)) = ⊥ := by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro qx;simp;exact funext_iff.symm
@[simp] theorem eval_map_pi (U:∀ i,(A i).Cut) (i:ι) :
    (eval A i).map (pi U)=U i:=by
  classical
  apply le_antisymm (Hom.map_le.mpr fun _ h=>mem_pi.mp h i)
  intro x hx
  refine Hom.mem_map.mpr ⟨single A i x,mem_pi.mpr ?_,single_apply_same i x⟩
  intro j
  rcases eq_or_ne j i with rfl | h
  · rwa [single_apply_same]
  · simp [h]
end Cut
end OAI.NumberTheory.RFS.Stage.Obj
namespace OAI.NumberTheory.RFS.Stage.Obj
variable {C:Stage} {ι:Type} [Fintype ι] {A:ι→C.Obj}
lemma Cut.len_pi (U:∀ i,(A i).Cut) :
    len (pi U) = ∑ i,len (U i):=by
  classical
  suffices ∀ s:Finset ι,len (pi fun i=>if i∈s then U i else ⊥) = ∑ i∈s,len (U i) by
    simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih =>
    rw [← (eval A i).rank,eval_map_pi,ite_eq_left (Finset.mem_insert_self ..),
        Finset.sum_insert hi, ← ih]
    congr 2
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro x
    change ((∀ j,x j∈if j∈insert i s then U j else ⊥)∧x i=0) ↔
      (∀ j,x j∈if j∈s then U j else ⊥)
    constructor
    · rintro ⟨h,e⟩ j
      rcases eq_or_ne j i with rfl | hj
      · rw [if_neg hi,e];exact zero_mem _
      · simpa [hj] using h j
    · intro h
      have e:x i=0:=by simpa [hi] using h i
      refine ⟨fun j => ?_,e⟩
      rcases eq_or_ne j i with rfl | hj
      · rw [if_pos (Finset.mem_insert_self ..),e];exact zero_mem _
      · simpa [hj] using h j
lemma vol_pi (A:ι→C.Obj):(C.pi A).vol = ∑ i,(A i).vol:=by
  simpa using Cut.len_pi (fun i=>(⊤ : (A i).Cut))
lemma sum_single [DecidableEq ι] (x:C.pi A) :
    ∑ i,single A i (x i)=x:=by
  funext i
  change eval A i (∑ j,single A j (x j))=x i
  rw [map_sum,Finset.sum_eq_single i]
  · exact single_apply_same i _
  · intro j _ h;exact single_apply_of_ne (Ne.symm h) _
  · simp
end OAI.NumberTheory.RFS.Stage.Obj
end
noncomputable section
namespace OAI.NumberTheory.RFS.Stage
variable {A:Type 2}
structure Presentation (T:A→Type 1) [∀ i,AddCommGroup (T i)] where
  adm (i):AddSubgroup (T i)→Prop
  wt (i):AddSubgroup (T i)→ℝ
  wire (i j):AddSubgroup (T i →+ T j)
  id (i):AddMonoidHom.id _∈wire i i
  comp {i j k} {f g}:g∈wire j k→f∈wire i j → g.comp f∈wire i k
  adm_bot (i):adm i ⊥
  adm_top (i):adm i ⊤
  adm_inf {i U V}:adm i U→adm i V→adm i (U⊓V)
  adm_sup {i U V}:adm i U→adm i V→adm i (U⊔V)
  wt_bot (i):wt i ⊥ = 0
  wt_mono {i U V}:adm i U→adm i V→U≤V→wt i U≤wt i V
  wt_val {i U V}:adm i U→adm i V→wt i (U⊓V)+wt i (U⊔V)=wt i U+wt i V
  adm_map {i j f U}:f∈wire i j→adm i U→adm j (U.map f)
  adm_comap {i j f V}:f∈wire i j→adm j V→adm i (V.comap f)
  wt_map {i j f U}:f∈wire i j→adm i U →
    wt j (U.map f)+wt i (U⊓f.ker)=wt i U
  has:Nonempty A
  sub {i U}:adm i U → ∃ j, ∃ f∈wire j i,Function.Injective f∧f.range=U
  quo {i U}:adm i U → ∃ j, ∃ f∈wire i j,Function.Surjective f∧f.ker=U
  prod (i j):∃ k, ∃ p∈wire k i, ∃ q∈wire k j, ∃ l∈wire i k, ∃ r∈wire j k,
    (∀ x y,p (l x+r y)=x∧q (l x+r y)=y) ∧ ∀ z,l (p z)+r (q z)=z
variable {T:A→Type 1} [∀ i,AddCommGroup (T i)]
  {α β γ:Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
namespace Presentation
structure Mark (T:A→Type 1) [∀ i,AddCommGroup (T i)]
    (α:Type 1) [AddCommGroup α] where
  index:A
  e:T index ≃+ α
variable (P:Presentation T) (x:Mark T α) (y:Mark T β) (z:Mark T γ)
def Mark.pull (U:AddSubgroup α):AddSubgroup (T x.index) :=
  U.comap x.e
def Mark.unwrap (f:α →+ β):T x.index →+ T y.index :=
  (y.e.symm:_ →+ _).comp (f.comp x.e)
lemma Mark.unwrap_apply (f) (u) :
    x.unwrap y f u=y.e.symm (f (x.e u)):=rfl
lemma Mark.pull_bot:x.pull ⊥ = ⊥ := by
  rw [pull,AddSubgroup.comap_equiv_eq_map_symm,AddSubgroup.map_bot]
lemma Mark.pull_sup (U V):x.pull (U⊔V)=x.pull U⊔x.pull V:=by
  simp [pull,AddSubgroup.comap_equiv_eq_map_symm,AddSubgroup.map_sup]
lemma Mark.pull_map (f) (U) :
    y.pull (U.map f)=(x.pull U).map (x.unwrap y f):=by
  ext b
  rw [pull,AddSubgroup.mem_comap,AddSubgroup.mem_map,x.e.surjective.exists,
    AddSubgroup.mem_map]
  simp [pull,unwrap_apply,y.e.symm_apply_eq]
lemma Mark.pull_comap (f:α →+ β) (V) :
    x.pull (V.comap f)=(y.pull V).comap (x.unwrap y f):=by
  ext;simp [pull,unwrap_apply]
lemma Mark.pull_ker (f:α →+ β) :
    x.pull f.ker=(x.unwrap y f).ker:=by
  ext;simp [pull,unwrap_apply]
lemma mem_of {f} (hf:f∈P.wire x.index y.index) {g}
    (h:∀ a,g (x.e a)=y.e (f a)) :
    x.unwrap y g∈P.wire x.index y.index:=by
  have:x.unwrap y g=f:=by ext;simp [Mark.unwrap_apply,h]
  rwa [this]
def spool:AddSubgroup (α →+ β):={
  carrier:={f | x.unwrap y f∈P.wire x.index y.index}
  zero_mem':=P.mem_of x y ((P.wire ..).zero_mem) (by simp)
  , add_mem' {f g} hf hg:=by
    dsimp only [Set.mem_ofPred_eq] at *
    exact P.mem_of x y ((P.wire ..).add_mem hf hg) (by simp [Mark.unwrap_apply])
  neg_mem' {f} hf:=by
    dsimp only [Set.mem_ofPred_eq] at *
    exact P.mem_of x y ((P.wire ..).neg_mem hf) (by simp [Mark.unwrap_apply])
}
lemma spool_comp {f g} (hg:g∈P.spool y z) (hf:f∈P.spool x y) :
    g.comp f∈P.spool x z:=by
  change x.unwrap y f∈P.wire .. at hf
  change y.unwrap z g∈P.wire .. at hg
  exact P.mem_of x z (P.comp hg hf) (by simp [Mark.unwrap_apply])
lemma mark_sub (U) (h:P.adm x.index (x.pull U)) :
    ∃ w:Mark T U,U.subtype∈P.spool w x:=by
  obtain ⟨j,f,hf,m,k⟩:=P.sub h
  let g:T j →+ α:=(x.e:_ →+ _).comp f
  have mg:Function.Injective g:=x.e.injective.comp m
  have rg:U=g.range:=by
    ext a
    obtain ⟨a,rfl⟩:=x.e.surjective a
    change a∈x.pull U↔_
    simp [← k,g]
  subst U
  refine ⟨⟨j,AddMonoidHom.ofInjective mg⟩, ?_⟩
  apply P.mem_of _ _ hf
  intro;rfl
lemma mark_quo (U) (h:P.adm x.index (x.pull U)) :
    ∃ w:Mark T (α ⧸ U),QuotientAddGroup.mk' U∈P.spool x w:=by
  obtain ⟨j,f,hf,m,k⟩:=P.quo h
  let g:α →+ T j:=f.comp x.e.symm
  have mg:Function.Surjective g:=m.comp x.e.symm.surjective
  have kg:U=g.ker:=by
    ext a
    obtain ⟨a,rfl⟩:=x.e.surjective a
    change a∈x.pull U↔_
    simp [← k,g]
  subst U
  let e:=QuotientAddGroup.quotientKerEquivOfSurjective g mg
  refine ⟨⟨j,e.symm⟩, ?_⟩
  apply P.mem_of _ _ hf
  intro u
  apply e.injective
  change g (x.e u)=e (e.symm (f u))
  simp [g]
lemma mark_prod :
    ∃ w:Mark T (α×β),
      AddMonoidHom.fst _ _∈P.spool w x∧AddMonoidHom.snd _ _∈P.spool w y ∧
      AddMonoidHom.inl _ _∈P.spool x w∧AddMonoidHom.inr _ _∈P.spool y w:=by
  obtain ⟨k,p,hp,q,hq,l,hl,r,hr,s,t⟩:=P.prod x.index y.index
  let e:T k ≃+ T x.index×T y.index:={
    __:=p.prod q
    toFun:=fun z=>(p z,q z)
    invFun:=fun a=>l a.1+r a.2
    left_inv z:=t z
    right_inv:=fun (a,b)=>by dsimp;rw [(s a b).1,(s a b).2]
  }
  refine ⟨⟨k,e.trans (x.e.prodCongr y.e)⟩, ?_, ?_, ?_, ?_⟩
  · apply P.mem_of _ _ hp;intro;rfl
  · apply P.mem_of _ _ hq;intro;rfl
  · apply P.mem_of _ _ hl
    intro u
    change (x.e u,0)=(x.e (p (l u)),y.e (q (l u)))
    have h:=s u 0
    simp only [map_zero,add_zero] at h
    rw [h.1,h.2,map_zero]
  · apply P.mem_of _ _ hr
    intro u
    change (0,y.e u)=(x.e (p (r u)),y.e (q (r u)))
    have h:=s 0 u
    simp only [map_zero,zero_add] at h
    rw [h.1,h.2,map_zero]
variable {ι:Type}
private lemma pi_aux (a:ι→A) (d:Finset ι) :
    ∃ k, ∃ f:∀ i,T k →+ T (a i),
      (∀ i,f i∈P.wire k (a i)) ∧
      (∀ u v,(∀ i∈d,f i u=f i v)→u=v) ∧
      (∀ y:∀ i,T (a i), ∃ u, ∀ i∈d,f i u=y i):=by
  classical
  induction d using Finset.induction_on with
  | empty =>
    obtain ⟨j⟩:=P.has
    obtain ⟨k,f,_,hf,e⟩:=P.sub (P.adm_bot j)
    have h u:f u=0 :=
      AddSubgroup.mem_bot.mp (e ▸ (show f u∈f.range from ⟨_,rfl⟩))
    exact ⟨k,fun _=>0,fun _=>(P.wire ..).zero_mem,
      fun u v _=>hf (by rw [h,h]),fun _=>⟨0,by simp⟩⟩
  | insert i d hi ih =>
    obtain ⟨k,f,hf,inj,sur⟩:=ih
    obtain ⟨k',p,hp,q,hq,l,_,r,_,s,t⟩:=P.prod (a i) k
    let g:∀ j,T k' →+ T (a j) :=
      Function.update (fun j=>(f j).comp q) i p
    have gi:g i=p:=Function.update_self ..
    have gd j (h:j∈d):g j=(f j).comp q :=
      Function.update_of_ne (by rintro rfl;contradiction) ..
    refine ⟨k',g, ?_, ?_, ?_⟩
    · intro j
      by_cases e:j=i
      · rwa [e,gi]
      rw [show g j=(f j).comp q from Function.update_of_ne e ..]
      exact P.comp (hf _) hq
    · intro u v h
      have hp':=h i (by simp)
      rw [gi] at hp'
      have hq':q u=q v :=
        inj _ _ fun j hj=>by simpa [gd j hj] using h j (by simp [hj])
      rw [← t u,hp',hq',t]
    · intro y
      obtain ⟨v,hv⟩:=sur y
      refine ⟨l (y i)+r v,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [gi];exact (s ..).1
      · rw [gd j h,AddMonoidHom.comp_apply,(s ..).2,hv j h]
lemma mark_pi [Finite ι] {α:ι→Type 1} [∀ i,AddCommGroup (α i)]
    (m:∀ i,Mark T (α i)) :
    ∃ w:Mark T (∀ i,α i), ∀ i,Pi.evalAddMonoidHom α i∈P.spool w (m i):=by
  let:=Fintype.ofFinite ι
  obtain ⟨k,f,hf,inj,sur⟩:=P.pi_aux (fun i=>(m i).index) Finset.univ
  let g:T k →+ ∀ i,α i:={
    toFun:=fun u i=>(m i).e (f i u)
    map_zero':=funext fun i=>by simp
    map_add':=fun _ _=>funext fun i=>by simp
  }
  have gi:Function.Injective g :=
    fun _ _ h=>inj _ _ fun i _=>(m i).e.injective (congrFun h i)
  have gs:Function.Surjective g:=by
    intro y
    obtain ⟨v,hv⟩:=sur (fun i=>(m i).e.symm (y i))
    exact ⟨v,funext fun i =>
      ((m i).e.eq_symm_apply).mp (hv _ (Finset.mem_univ i))⟩
  refine ⟨⟨k,AddEquiv.ofBijective g ⟨gi,gs⟩⟩,fun i => ?_⟩
  apply P.mem_of _ _ (hf i)
  intro;rfl
def stage:Stage where
  Mark:=Mark T
  adm x U:=P.adm x.index (x.pull U)
  wt x U:=P.wt x.index (x.pull U)
  wire:=P.spool
  mp x y:=(P.mark_prod x y).choose
  mPi m:=(P.mark_pi m).choose
  ms x U h:=(P.mark_sub x U h).choose
  mq x U h:=(P.mark_quo x U h).choose
  mt x e:=⟨_,x.e.trans e⟩
  adm_bot x:=by rw [x.pull_bot];exact P.adm_bot _
  adm_top _:=P.adm_top _
  adm_inf _:=P.adm_inf
  adm_sup x _ _ hu hv:=by rw [x.pull_sup];exact P.adm_sup hu hv
  wt_bot x:=by rw [x.pull_bot,P.wt_bot]
  wt_mono _ _ _ hu hv h:=P.wt_mono hu hv (AddSubgroup.comap_mono h)
  wt_val x _ _ hu hv:=by rw [x.pull_sup];exact P.wt_val hu hv
  adm_map {α β _ _ x y _ _} f u:=by
    rw [y.pull_map (x:=x)]
    exact P.adm_map f u
  adm_comap {α β _ _ x y _ _} f v:=by
    rw [x.pull_comap y]
    exact P.adm_comap f v
  wt_map {α β _ _ x y f U} hf hu:=by
    rw [Mark.pull_map x y]
    change _+P.wt _ (x.pull U⊓x.pull f.ker)=_
    rw [x.pull_ker y]
    exact P.wt_map hf hu
  wid x:=by apply P.mem_of _ _ (P.id _);intro;rfl
  wcomp:=P.spool_comp _ _ _
  wpair {α β γ _ _ _ x y z f g} hf hg:=by
    have h:=(P.mark_prod y z).choose_spec.2.2
    rw [show f.prod g =
      (AddMonoidHom.inl β γ).comp f+(AddMonoidHom.inr β γ).comp g by ext <;> simp]
    exact (P.spool ..).add_mem (P.spool_comp _ _ _ h.1 hf) (P.spool_comp _ _ _ h.2 hg)
  wfst x y:=(P.mark_prod x y).choose_spec.1
  wsnd x y:=(P.mark_prod x y).choose_spec.2.1
  weval m:=(P.mark_pi m).choose_spec
  wincl x U h:=(P.mark_sub x U h).choose_spec
  wproj x U h:=(P.mark_quo x U h).choose_spec
  wtrans x e:=by apply P.mem_of x ⟨_,x.e.trans e⟩ (P.id _);intro;rfl
abbrev obj (i:A):P.stage.Obj :=
  ⟨T i,⟨i,AddEquiv.refl _⟩⟩
lemma hom {i j f} (h:f∈P.wire i j):Obj.IsHom (P.obj i) (P.obj j) f :=
  Obj.IsHom.wire h
def tag (X:P.stage.Obj):Mark T X:=X.mark
def iso (X:P.stage.Obj):(OAI.NumberTheory.RFS.Stage.Obj.Iso (P.obj (P.tag X).index) X) :=
  have hf:(P.tag X).e.toAddMonoidHom∈P.stage.wire (P.obj _).mark X.mark :=
    P.mem_of (P.tag (P.obj (P.tag X).index)) (P.tag X) (P.id _) (fun _=>rfl)
  ⟨⟨_,Obj.IsHom.wire hf⟩,(P.tag X).e.injective,(P.tag X).e.surjective⟩
lemma cover (X:P.stage.Obj):∃ i,Nonempty ((OAI.NumberTheory.RFS.Stage.Obj.Iso (P.obj i) X)) :=
  ⟨_,⟨P.iso X⟩⟩
end OAI.NumberTheory.RFS.Stage.Presentation
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.Stage
open Obj
structure Motion (H:Stage) where
  unit:ℝ
  pos:0<unit
  Semi:ℝ→(X Y:H.Obj)→(X→Y)→Prop
  zero {X Y f}:Semi 0 X Y f↔IsHom X Y f
  comp {s t X Y Z f g}:Semi s X Y f→Semi t Y Z g →
    Semi (s+t) X Z (fun x=>g (f x))
  tw (s:ℝ) (X:H.Obj):H.Mark X
  push (s) (X):Semi s X ⟨_,tw s X⟩ (fun x=>x)
  pull (s) (X):Semi (-s) ⟨_,tw s X⟩ X (fun x=>x)
  tw_adm (s) (X) (U):H.adm (tw s X) U↔H.adm X.mark U
  tw_wt (s) (X):H.wt (tw s X) ⊤ = X.vol
def trivialMotion (H:Stage) (u:ℝ) (hu:0<u):H.Motion where
  unit:=u
  pos:=hu
  Semi _ X Y:=IsHom X Y
  zero := .rfl
  comp hf hg:=hg.comp hf
  tw _ X:=X.mark
  push _ X:=IsHom.id X
  pull _ X:=IsHom.id X
  tw_adm _ _ _ := .rfl
  tw_wt _ _:=rfl
namespace Motion
variable {H:Stage} {X Y Z:H.Obj} {M:H.Motion} {s:ℝ}
abbrev twist (M:H.Motion) (s:ℝ) (X:H.Obj):H.Obj :=
  ⟨X,M.tw s X⟩
@[simp] theorem vol_twist:(M.twist s X).vol=X.vol:=M.tw_wt s X
lemma twist_cut {P:X→Prop} :
    (M.twist s X).IsCut P↔X.IsCut P :=
  ⟨fun ⟨U,h⟩=>⟨⟨_,(M.tw_adm ..).mp U.adm⟩,h⟩,
   fun ⟨U,h⟩=>⟨⟨_,(M.tw_adm ..).mpr U.adm⟩,h⟩⟩
lemma Semi.pre {g} (hg:M.Semi s Y Z g) {f} (hf:IsHom X Y f) :
    M.Semi s X Z (fun x=>g (f x)) :=
  zero_add s ▸ M.comp (M.zero.mpr hf) hg
lemma Semi.post {f} (hf:M.Semi s X Y f) {g} (hg:IsHom Y Z g) :
    M.Semi s X Z (fun x=>g (f x)):=add_zero s ▸ M.comp hf (M.zero.mpr hg)
lemma as_src {f}:M.Semi s X Y f↔IsHom (M.twist s X) Y f :=
  ⟨fun h=>M.zero.mp (neg_add_cancel s ▸ without_expected_type M.comp (M.pull s X) h),
   fun h=>(M.push s X).post h⟩
lemma as_tgt {f}:M.Semi s X Y f↔IsHom X (M.twist (-s) Y) f :=
  ⟨fun h=>M.zero.mp (add_neg_cancel s ▸ without_expected_type M.comp h (M.push (-s) Y)),
   fun h=>by simpa only [neg_neg] using (M.pull (-s) Y).pre h⟩
lemma of_inj {f:X→Y} (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)) (hg:Function.Injective g)
    (h:M.Semi s X Z (fun x=>g (f x))):M.Semi s X Y f :=
  as_src.mpr (IsHom.of_comp_injective g hg (as_src.mp h))
lemma of_surj {g:Y→Z} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) (hf:Function.Surjective f)
    (h:M.Semi s X Z (fun x=>g (f x))):M.Semi s Y Z g :=
  as_tgt.mpr (IsHom.of_comp_surjective f hf (as_tgt.mp h))
lemma Semi.prod {f g} (hf:M.Semi s X Y f) (hg:M.Semi s X Z g) :
    M.Semi s X ((OAI.NumberTheory.RFS.Stage.Obj.prod Y Z)) (fun x=>(f x,g x)) :=
  as_src.mpr ((as_src.mp hf).prod (as_src.mp hg))
lemma Semi.pi {ι:Type} [Finite ι] {A:ι→H.Obj} {f:X→H.pi A}
    (h:∀ i,M.Semi s X (A i) (fun x=>f x i)) :
    M.Semi s X (H.pi A) f :=
  as_src.mpr (IsHom.pi fun i=>as_src.mp (h i))
lemma Semi.image {f} (hf:M.Semi s X Y f) {P} (h:X.IsCut P) :
    Y.IsCut (fun y=>∃ x,P x∧f x=y) :=
  twist_cut.mp (h.image (as_tgt.mp hf))
lemma Semi.vol_eq {f} (hf:M.Semi s X Y f) (h:Function.Bijective f) :
    X.vol=Y.vol:=by
  simpa using Hom.vol_eq (f:=⟨_,as_src.mp hf⟩) h
end Motion
end OAI.NumberTheory.RFS.Stage
end
noncomputable section
namespace OAI.NumberTheory.RFS.Stage
open Obj
variable {C:Stage} {α β:Type 1} [AddCommGroup α] [AddCommGroup β]
namespace Drift
def Common (X:ℝ→C.Mark α) (U:AddSubgroup α):Prop :=
  ∀ t,C.adm (X t) U
def Stable (X:ℝ→C.Mark α) (U:AddSubgroup α):Prop :=
  ∀ t s,C.wt (X t) U=C.wt (X s) U
def Conserves (X:ℝ→C.Mark α):Prop :=
  ∀ U,Common X U→Stable X U
variable {X:ℝ→C.Mark α} {Y:ℝ→C.Mark β} {U:AddSubgroup α}
lemma stable_bot (X:ℝ→C.Mark α):Stable X ⊥ := by
  intro t s
  rw [C.wt_bot,C.wt_bot]
lemma stable_step (hY:Conserves Y) (f:α →+ β) (hf:∀ t,f∈C.wire (X t) (Y t))
    (hu:Common X U)
    (step:∀ W≤U,W≤f.ker → Common X W→Stable X W):Stable X U:=by
  have wk:Common X f.ker:=fun t=>C.adm_comap (hf t) (C.adm_bot _)
  have sk:=step (U⊓f.ker) inf_le_left inf_le_right (fun t=>C.adm_inf _ (hu t) (wk t))
  have sm:=hY (U.map f) (fun t=>C.adm_map (hf t) (hu t))
  intro t s
  rw [← C.wt_map (hf t) (hu t), ← C.wt_map (hf s) (hu s),sk t s,sm t s]
lemma stable_finish (h:∀ x∈U,x=0):Stable X U:=by
  rw [show U = ⊥ from le_bot_iff.mp (fun _=>h _)]
  exact stable_bot _
lemma conserves_inj (hY:Conserves Y) (f:α →+ β) (hf:∀ t,f∈C.wire (X t) (Y t))
    (inj:Function.Injective f):Conserves X:=by
  intro U h
  apply stable_step hY f hf h
  intro W _ hw _
  exact stable_finish (fun x hx=>inj ((AddMonoidHom.mem_ker.mp (hw hx)).trans (map_zero _).symm))
lemma conserves_surj (hX:Conserves X) (f:α →+ β) (hf:∀ t,f∈C.wire (X t) (Y t))
    (surj:Function.Surjective f):Conserves Y:=by
  intro V hV t s
  have hU:Common X (V.comap f):=fun t=>C.adm_comap (hf t) (hV t)
  have hk:Common X f.ker:=fun t=>C.adm_comap (hf t) (C.adm_bot _)
  have hW:Common X (V.comap f⊓f.ker):=fun t=>C.adm_inf _ (hU t) (hk t)
  have e:=C.wt_map (hf t) (hU t)
  rw [hX _ hW t s,hX _ hU t s, ← C.wt_map (hf s) (hU s)] at e
  rw [← V.map_comap_eq_self_of_surjective surj]
  exact add_right_cancel e
structure Mark (C:Stage) (α:Type 1) [AddCommGroup α] where
  look:ℝ→C.Mark α
  conserves:Conserves look
variable (x:Mark C α) (y:Mark C β)
def wire:AddSubgroup (α →+ β):={
  carrier:={f | ∀ t,f∈C.wire (x.look t) (y.look t)}
  zero_mem':=fun _=>(C.wire ..).zero_mem
  , add_mem' hf hg:=fun t=>(C.wire ..).add_mem (hf t) (hg t)
  neg_mem' hf:=fun t=>(C.wire ..).neg_mem (hf t)
}
lemma conserves_prod:Conserves (fun t=>C.mp (x.look t) (y.look t)):=by
  intro U h
  apply stable_step x.conserves (AddMonoidHom.fst α β) (fun _=>C.wfst ..) h
  intro W _ hw h
  apply stable_step y.conserves (AddMonoidHom.snd α β) (fun _=>C.wsnd ..) h
  intro K le hk _
  exact stable_finish (fun z hz=>Prod.ext (hw (le hz)) (hk hz))
lemma conserves_pi {ι:Type} [Finite ι] {A:ι→Type 1} [∀ i,AddCommGroup (A i)]
    (m:∀ i,Mark C (A i)) :
    Conserves (fun t=>C.mPi (fun i=>(m i).look t)):=by
  let X (t:ℝ):=C.mPi (fun i=>(m i).look t)
  classical
  have aux (d:Finset ι):∀ U,Common X U→(∀ z∈U,(∀ i∈d,z i=0)→z=0) →
      Stable X U:=by
    induction d using Finset.induction_on with
    | empty=>exact fun _ _ h=>stable_finish (fun z hz=>h z hz (by simp))
    | insert i d _ ih =>
      intro U hu h
      apply stable_step (m i).conserves (Pi.evalAddMonoidHom A i) (fun _=>C.weval ..) hu
      intro W le hw hW
      apply ih _ hW
      intro z hz g
      apply h z (le hz)
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hw hz
      · exact g j hj
  let:=Fintype.ofFinite ι
  exact fun U hu=>aux .univ U hu
    (fun _ _ h=>funext (fun i=>h i (Finset.mem_univ i)))
end Drift
open Drift in
def drift (C:Stage):Stage where
  Mark:=Drift.Mark C
  adm x U:=Common x.look U
  wt x:=C.wt (x.look 0)
  wire:=Drift.wire
  mp x y:=⟨_,conserves_prod x y⟩
  mPi m:=⟨_,conserves_pi m⟩
  ms x U h:=⟨fun t=>C.ms _ U (h t),
    conserves_inj x.conserves U.subtype (fun _=>C.wincl ..) Subtype.val_injective⟩
  mq x U h:=⟨fun t=>C.mq _ U (h t),
    conserves_surj x.conserves (QuotientAddGroup.mk' U) (fun _=>C.wproj ..)
      (QuotientAddGroup.mk'_surjective _)⟩
  mt x e:=⟨fun t=>C.mt (x.look t) e,
    conserves_surj x.conserves e (fun _=>C.wtrans ..) e.surjective⟩
  adm_bot _ _:=C.adm_bot _
  adm_top _ _:=C.adm_top _
  adm_inf _ _ _ h k t:=C.adm_inf _ (h t) (k t)
  adm_sup _ _ _ h k t:=C.adm_sup _ (h t) (k t)
  wt_bot _:=C.wt_bot _
  wt_mono _ _ _ h k:=C.wt_mono _ (h 0) (k 0)
  wt_val _ _ _ h k:=C.wt_val _ (h 0) (k 0)
  adm_map hf hu t:=C.adm_map (hf t) (hu t)
  adm_comap hf hv t:=C.adm_comap (hf t) (hv t)
  wt_map hf hu:=C.wt_map (hf 0) (hu 0)
  wid _:=fun _=>C.wid _
  wcomp h k:=fun t=>C.wcomp (h t) (k t)
  wpair h k:=fun t=>C.wpair (h t) (k t)
  wfst _ _:=fun _=>C.wfst ..
  wsnd _ _:=fun _=>C.wsnd ..
  weval _ _:=fun _=>C.weval ..
  wincl _ _ _:=fun _=>C.wincl ..
  wproj _ _ _:=fun _=>C.wproj ..
  wtrans _ _:=fun _=>C.wtrans ..
namespace Drift
def tag (X:C.drift.Obj):Drift.Mark C X:=X.mark
abbrev view (X:C.drift.Obj) (t:ℝ):C.Obj:=⟨X,(tag X).look t⟩
lemma isCut {X:C.drift.Obj} {P:X→Prop} :
    X.IsCut P ↔ ∀ t,IsCut (view X t) P:=by
  constructor
  · rintro ⟨U,h⟩ t
    exact ⟨⟨_,U.adm t⟩,h⟩
  · intro h
    obtain ⟨U,e⟩:=h 0
    exact ⟨⟨U.sg,fun t=>((h t).congr (fun x=>(e x).symm)).adm⟩,e⟩
lemma isHom {X Y:C.drift.Obj} {f:X→Y} :
    IsHom X Y f ↔ ∀ t,IsHom (view X t) (view Y t) f :=
  isCut
def motion (C:Stage):C.drift.Motion where
  unit:=1
  pos:=one_pos
  Semi s X Y f:=∀ t,IsHom (view X (t+s)) (view Y t) f
  zero {X Y f}:=by
    rw [isHom]
    exact forall_congr' (fun t=>by rw [add_zero])
  comp {s t X Y Z f g} hf hg u:=by
    rw [add_comm s t, ← add_assoc]
    exact (hg u).comp (hf _)
  tw s X:=⟨fun t=>(tag X).look (t+s),fun U h _ _ =>
    (tag X).conserves U (fun t=>by simpa using h (t-s)) _ _⟩
  push _ _ _:=IsHom.id _
  pull s X t:=by
    change IsHom (view X (t+-s+s)) (view X t) _
    rw [neg_add_cancel_right]
    exact IsHom.id _
  tw_adm s X U:=by
    change (∀ t,C.adm ((tag X).look (t+s)) U) ↔ ∀ t,C.adm ((tag X).look t) U
    exact ⟨fun h t=>by simpa using h (t-s),fun h _=>h _⟩
  tw_wt _ X:=(tag X).conserves ⊤ (fun _=>C.adm_top _) _ _
section
variable {ι:Type 1} {R:ι→C.Obj}
structure Code (R:ι→C.Obj) where
  idx:ℝ→ι
  step (t:ℝ):R (idx 0)→R (idx t)
def Match (c:Code R) (X:C.drift.Obj):Prop :=
  ∃ e:∀ t,(OAI.NumberTheory.RFS.Stage.Obj.Iso (view X t) (R (c.idx t))), ∀ t (x:X),c.step t (e 0 x)=e t x
lemma hasCode (h:∀ U, ∃ i,Nonempty ((OAI.NumberTheory.RFS.Stage.Obj.Iso U (R i)))) (X:C.drift.Obj) :
    ∃ c:Code R,Match c X:=by
  choose i hi using fun t=>h (view X t)
  let e (t):=Classical.choice (hi t)
  refine ⟨⟨i,fun t z=>e t ((e 0).symm z)⟩,e,fun t x => ?_⟩
  exact congrArg (fun z:X=>e t z) ((e 0).symm_apply_apply x)
lemma iso_of_match {c:Code R} {X Y:C.drift.Obj}
    (hx:Match c X) (hy:Match c Y):Nonempty ((OAI.NumberTheory.RFS.Stage.Obj.Iso X Y)):=by
  obtain ⟨e,he⟩:=hx
  obtain ⟨f,hf⟩:=hy
  let g t:=(e t).trans (f t).symm
  let a (t) (x:X):Y:=g t x
  have ha t x:f t (a t x)=e t x:=(f t).apply_symm_apply _
  refine ⟨⟨⟨a 0,isHom.mpr (fun t => ?_)⟩,(g 0).injective,(g 0).surjective⟩⟩
  have:a 0=a t:=by
    funext x
    apply (f t).injective
    rw [ha t, ← hf,ha,he]
  rw [this]
  exact (g t).hom.isHom
end
lemma bounded [C.Bounded]:C.drift.Bounded:=by
  obtain ⟨ι,R,h⟩:=Bounded.skeleton (C:=C)
  refine ⟨{c:Code R // ∃ X,Match c X},fun c=>c.property.choose,fun X => ?_⟩
  obtain ⟨c,k⟩:=hasCode h X
  have hc:∃ X,Match c X:=⟨X,k⟩
  exact ⟨⟨c,hc⟩,iso_of_match k hc.choose_spec⟩
end OAI.NumberTheory.RFS.Stage.Drift
end
noncomputable section
namespace OAI.NumberTheory.RFS.Stage
open Obj
structure MotionSeed (H:Stage) where
  Seed:ℝ→(X Y:H.Obj)→(X→Y)→Prop
  zero {X Y f}:Seed 0 X Y f→IsHom X Y f
  wire {X Y:H.Obj} {f}:f∈H.wire X.mark Y.mark→Seed 0 X Y f
  comp {s t X Y Z f g}:Seed s X Y f→Seed t Y Z g →
    Seed (s+t) X Z (fun x=>g (f x))
  tw (s:ℝ) (X:H.Obj):H.Mark X
  push (s) (X):Seed s X ⟨_,tw s X⟩ (fun x=>x)
  pull (s) (X):Seed (-s) ⟨_,tw s X⟩ X (fun x=>x)
  adm (s) (X) (U):H.adm (tw s X) U↔H.adm X.mark U
  vol (s) (X):H.wt (tw s X) ⊤ = X.vol
namespace MotionSeed
variable {H:Stage} (P:H.MotionSeed)
variable {s t:ℝ} {X Y Z:H.Obj}
abbrev twist (s:ℝ) (X:H.Obj):H.Obj:=⟨_,P.tw s X⟩
lemma hom_of {f} (h:P.Seed s X Y f):IsHom (P.twist s X) Y f :=
  P.zero (by simpa using! P.comp (P.pull s X) h)
lemma twist_wire (s) {f} (h:f∈H.wire X.mark Y.mark) :
    IsHom (P.twist s X) (P.twist s Y) f :=
  P.hom_of (by simpa using! P.comp (P.wire (X:=X) (Y:=Y) h) (P.push s Y))
lemma twist_hom (s) {f} (h:IsHom X Y f) :
    IsHom (P.twist s X) (P.twist s Y) f:=by
  have hp:IsHom (P.twist s ((OAI.NumberTheory.RFS.Stage.Obj.prod X Y))) (P.twist s X) Prod.fst :=
    without_expected_type P.twist_wire (X:=(OAI.NumberTheory.RFS.Stage.Obj.prod X Y)) (Y:=X) s (H.wfst ..)
  have hq:IsHom (P.twist s ((OAI.NumberTheory.RFS.Stage.Obj.prod X Y))) (P.twist s Y) Prod.snd :=
    without_expected_type P.twist_wire (X:=(OAI.NumberTheory.RFS.Stage.Obj.prod X Y)) (Y:=Y) s (H.wsnd ..)
  have back:IsHom ((OAI.NumberTheory.RFS.Stage.Obj.prod (P.twist s X) (P.twist s Y))) (P.twist s ((OAI.NumberTheory.RFS.Stage.Obj.prod X Y))) (fun z=>z) :=
    IsHom.of_comp_injective ⟨_,hp.prod hq⟩ (fun _ _ e=>e) (IsHom.id _)
  have hg:(P.twist s ((OAI.NumberTheory.RFS.Stage.Obj.prod X Y))).IsCut (fun p=>f p.1=p.2):=by
    obtain ⟨U,hU⟩:=h
    exact ⟨⟨_,(P.adm ..).mpr U.adm⟩,hU⟩
  exact without_expected_type hg.comp back
def motion (u:ℝ) (hu:0<u):H.Motion where
  unit:=u
  pos:=hu
  Semi s X Y:=IsHom (P.twist s X) Y
  zero {X Y f}:=by
    have go:IsHom X (P.twist 0 X) (fun x=>x):=P.zero (P.push 0 X)
    have back:IsHom (P.twist 0 X) X (fun x=>x):=P.zero (by simpa using! P.pull 0 X)
    exact ⟨fun h=>without_expected_type h.comp go,fun h=>without_expected_type h.comp back⟩
  comp {s t X Y Z f g} hf hg:=by
    have k:IsHom (P.twist (s+t) X) (P.twist t (P.twist s X)) (fun x=>x) :=
      P.hom_of (P.comp (P.push s X) (P.push t (P.twist s X)))
    exact without_expected_type hg.comp ((P.twist_hom t hf).comp k)
  tw:=P.tw
  push s X:=P.hom_of (P.push s X)
  pull s X:=P.hom_of (P.pull s X)
  tw_adm:=P.adm
  tw_wt:=P.vol
lemma semi (u hu) {f} (h:P.Seed s X Y f) :
    (P.motion u hu).Semi s X Y f:=P.hom_of h
end MotionSeed
end OAI.NumberTheory.RFS.Stage
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
variable {I:Type}
abbrev ObFam (C:I→Stage):=∀ i,(C i).Obj
abbrev ObFam.Arrow {C:I→Stage} (X Y:ObFam C):=∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom (X i) (Y i))
abbrev ObFam.Cuts {C:I→Stage} (X:ObFam C):=∀ i,(X i).Cut
end OAI.NumberTheory.RFS
namespace OAI.NumberTheory.ShaFiniteness
abbrev ScoreScale.Fits {I:Type} (s:ScoreScale I) {C:I→OAI.NumberTheory.RFS.Stage} (X:OAI.NumberTheory.RFS.ObFam C) :=
  s.Bound fun i=>(X i).vol
end OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
variable {I:Type}
structure StagePortal (s:ScoreScale I) (C:I→Stage) (D:Stage) where
  base (X:ObFam C):s.Fits X→D.Obj
  transCut {X} (h:s.Fits X):X.Cuts→(base X h).Cut
  transMap {X Y} (h:s.Fits X) (k:s.Fits Y):X.Arrow Y→((OAI.NumberTheory.RFS.Stage.Obj.Hom (base X h) (base Y k)))
  transCut_top {X} (h:s.Fits X) :
    transCut h (fun _=>⊤) = ⊤
  transCut_bot {X} (h:s.Fits X) :
    transCut h (fun _=>⊥) = ⊥
  transCut_inf {X} (h:s.Fits X) (U V:X.Cuts) :
    transCut h (fun i=>U i⊓V i)=transCut h U⊓transCut h V
  transCut_sup {X} (h:s.Fits X) (U V:X.Cuts) :
    transCut h (fun i=>U i⊔V i)=transCut h U⊔transCut h V
  transCut_len {X} (h:s.Fits X) (U:X.Cuts) :
    s.Reads (fun i=>len (U i)) (len (transCut h U))
  transMap_id {X} (h:s.Fits X) :
    transMap h h (fun i=>(X i).id)=(base X h).id
  transMap_add {X Y} (h:s.Fits X) (k:s.Fits Y) (f g:X.Arrow Y) :
    transMap h k (fun i=>f i+g i)=transMap h k f+transMap h k g
  transMap_comp {X Y Z} (h:s.Fits X) (k:s.Fits Y) (d:s.Fits Z)
    (g:Y.Arrow Z) (f:X.Arrow Y) :
    transMap h d (fun i=>(g i).comp (f i))=(transMap k d g).comp (transMap h k f)
  transCut_map {X Y} (h:s.Fits X) (k:s.Fits Y) (f:X.Arrow Y) (U:X.Cuts) :
    transCut k (fun i=>(f i).map (U i))=(transMap h k f).map (transCut h U)
  transCut_comap {X Y} (h:s.Fits X) (k:s.Fits Y) (f:X.Arrow Y) (V:Y.Cuts) :
    transCut h (fun i=>(f i).comap (V i))=(transMap h k f).comap (transCut k V)
  transCut_surj {X} (h:s.Fits X):Function.Surjective (transCut h)
  covers (x:D.Obj):∃ X h,Nonempty ((OAI.NumberTheory.RFS.Stage.Obj.Iso (base X h) x))
namespace StagePortal
variable {s:ScoreScale I} {C:I→Stage} {D:Stage} (P:StagePortal s C D)
structure Link (X:ObFam C) (x:D.Obj) where
  bound:s.Fits X
  iso:(OAI.NumberTheory.RFS.Stage.Obj.Iso (P.base X bound) x)
def root {X:ObFam C} (h:s.Fits X):P.Link X (P.base X h) :=
  ⟨h,Iso.refl _⟩
lemma has {X:ObFam C} (h:s.Fits X):∃ x,Nonempty (P.Link X x) :=
  ⟨_,⟨P.root h⟩⟩
lemma lift (x:D.Obj):∃ X,Nonempty (P.Link X x):=by
  obtain ⟨X,h,⟨e⟩⟩:=P.covers x
  exact ⟨X,⟨⟨h,e⟩⟩⟩
namespace Link
variable {P} {X Y:ObFam C} {x y:D.Obj}
variable (l:P.Link X x) (m:P.Link Y y)
def cut (U:X.Cuts):x.Cut :=
  l.iso.symm.hom.comap (P.transCut l.bound U)
def map (f:X.Arrow Y):(OAI.NumberTheory.RFS.Stage.Obj.Hom x y) :=
  (m.iso.hom.comp (P.transMap l.bound m.bound f)).comp l.iso.symm.hom
def relink (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso x y)):P.Link X y :=
  ⟨l.bound,l.iso.trans e⟩
end Link
structure Swing (M:∀ i,(C i).Motion) (N:D.Motion) where
  mapSemi {X Y x y} (l:P.Link X x) (m:P.Link Y y)
    (s:ℝ) (f:∀ i,X i→Y i) (hf:∀ i,(M i).Semi s _ _ (f i)):x →+ y
  semi {X Y x y} (l:P.Link X x) (m:P.Link Y y) (s f hf) :
    N.Semi s x y (mapSemi l m s f hf)
  mapSemi_zero {X Y x y} (l:P.Link X x) (m:P.Link Y y) (f:X.Arrow Y) :
    mapSemi l m 0 (fun i=>f i) (fun i=>(M i).zero.mpr (f i).isHom)=(l.map m f).toAdd
  mapSemi_comp {X Y Z x y z} (l:P.Link X x) (m:P.Link Y y) (n:P.Link Z z)
    (s t:ℝ) (f:∀ i,X i→Y i) (hf:∀ i,(M i).Semi s _ _ (f i))
    (g:∀ i,Y i→Z i) (hg:∀ i,(M i).Semi t _ _ (g i)) :
    mapSemi l n (s+t) (fun i a=>g i (f i a)) (fun i=>without_expected_type (M i).comp (hf i) (hg i)) =
      (mapSemi m n t g hg).comp (mapSemi l m s f hf)
end StagePortal
class StagePortalTheory:Prop where
  motion {I:Type} (s:ScoreScale I) {C:I→Stage} [∀ i,(C i).Bounded]
    (M:∀ i,(C i).Motion) (u:ℝ) (hu:0<u) :
    ∃ (D:Stage) (P:StagePortal s C D) (N:D.Motion),
      D.Bounded∧D.Strict∧(s.Free→D.Full)∧N.unit=u∧Nonempty (P.Swing M N)
lemma StagePortalTheory.create [StagePortalTheory] (s:ScoreScale I)
    (C:I→Stage) [∀ i,(C i).Bounded] :
    ∃ D:Stage,D.Bounded∧D.Strict∧(s.Free→D.Full)∧Nonempty (StagePortal s C D):=by
  obtain ⟨D,P,N,h,k,m,-⟩ :=
    StagePortalTheory.motion s (fun i=>(C i).trivialMotion 1 one_pos) 1 one_pos
  exact ⟨D,h,k,m,⟨P⟩⟩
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
namespace Wing
variable (t:Wing) (K:Type) [Field K] [NumberField K] (N:Type) [Fintype N]
def eu:=1/((Fintype.card N:ℝ)*((Module.finrank ℚ K:ℕ):ℝ)*t.L)
def hu:=t.a/((Fintype.card N:ℝ)*t.L)
def fuel (w:ℝ):=(w - rdLog K/2 - t.m*t.b.ell/((Module.finrank ℚ K:ℕ):ℝ))/t.L
variable {K}
def e (x:Batch P K):=x.e/(((Module.finrank ℚ K:ℕ):ℝ)*t.L)
def h (x:Batch P K):=t.a*x.h/t.L
def cost (x:Batch P K):=t.h x - t.q*t.e x
def deficit (w:ℝ) (x:Batch P K):=t.fuel K w - t.e x
def pair (w:ℝ) (x:Batch P K):LP.Pair :=
  ⟨t.cost x,t.deficit w x⟩
abbrev Fly (ι:K →+* F):=Sealed (P:=P) ι t.high t.m
variable (P) in
def lot (ι:K →+* F) (w:ℝ):Set LP.Pair :=
  { r | ∃ x:Batch P K,t.Fly ι w x∧t.pair w x=r }
lemma fuel_sub (v w:ℝ) :
    t.fuel K v - t.fuel K w=(v - w)/t.L:=by unfold fuel;ring
lemma fuel_bounds (w:ℝ) :
    w/t.L - rdLog K/2 - 1≤t.fuel K w∧t.fuel K w≤w/t.L:=by
  have l:t.b.ell≤1:=by unfold Band.ell;(have ha:=t.b.pos;have hb:=ha.trans t.b.lt;have u:t.b.b/t.b.a≤17/10:=(div_le_iff₀ ha).mpr (span t).2.2.2;linarith [Real.log_le_sub_one_of_pos (div_pos hb ha)])
  have e:t.fuel K w=w/t.L - rdLog K/2/t.L - (t.m*t.b.ell/((Module.finrank ℚ K:ℕ):ℝ))/t.L:=by
    unfold fuel;ring
  have i:rdLog K/2/t.L≤rdLog K/2:=by exact div_le_self (div_nonneg (rdLog_nonneg K) (by norm_num)) ((mL t).1.trans (Lm t))
  have j:(t.m*t.b.ell/((Module.finrank ℚ K:ℕ):ℝ))/t.L≤1:=by exact le_trans (show _≤t.b.ell from (div_le_iff₀ (zero_lt_one.trans_le ((mL t).1.trans (Lm t)))).mpr ((div_le_self (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t.m) t.b.ell_pos.le) (deg_one K)).trans (by linarith [mul_le_mul_of_nonneg_right (Lm t) t.b.ell_pos.le]))) l
  constructor <;> linarith [div_nonneg (div_nonneg (rdLog_nonneg K) (by norm_num:(0:ℝ)≤2)) (Nat.cast_nonneg (α:=ℝ) t.L),show 0≤(t.m:ℝ)*t.b.ell/((Module.finrank ℚ K:ℕ):ℝ)/t.L by have r:=t.b.ell_pos;positivity]
lemma cost_eq (x:Batch P K) :
    t.cost x=t.a*x.excess t.high t.m/t.L:=by
  rw [cost,e,h,←t.payment,Batch.excess]
  ring
lemma copy {x y:Batch P K} (c:x.Copy y) :
    t.e y=t.e x∧t.h y≤t.h x∧t.cost y≤t.cost x:=by
  have e:t.e y=t.e x:=by rw [Wing.e,Wing.e,c.e]
  have h:t.h y≤t.h x:=by
    rw [Wing.h,Wing.h]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c.h (by exact t.scale.freq.le)) (by positivity)
  exact ⟨e,h,sub_le_sub h (by rw [e])⟩
variable [Nonempty N]
lemma per_lane :
    (t.eu K N*(Fintype.card N:ℝ)=1/(((Module.finrank ℚ K:ℕ):ℝ)*t.L)) ∧
    (t.hu N*(Fintype.card N:ℝ)=t.a/t.L):=by unfold eu hu;constructor <;> field_simp
lemma eu_pos:0<t.eu K N:=by unfold eu;(have l:=((mL t).1.trans (Lm t));have d:= deg_one K;positivity)
lemma hu_pos:0<t.hu N:=by unfold hu;(have l:=((mL t).1.trans (Lm t));have a:=t.scale.freq;positivity)
variable {N}
lemma energy (x:Batch.On P K N) :
    t.eu K N*x.desk.e=t.e x.batch:=by
  rw [←lanes_e,←mul_assoc,(t.per_lane N).1,e];ring
lemma height (x:Batch.On P K N) :
    t.hu N*x.desk.ht=t.h x.batch:=by
  rw [←lanes_h,←mul_assoc,(t.per_lane (K:=K) N).2,h];ring
variable {t} {ι:K →+* F} {v w:ℝ}
lemma cash_out [Spectrum.WAPI] [IsGalois ℚ K]
    {x:Desk P α} {X:α→N→𝓞 K}
    (m:Mark ι t.high t.m x X) (c:Cubic w X) (r:Reveal x X)
    {ε:ℝ} (p:0<ε) :
    ∃ y:Batch P K,t.Fly ι w y∧t.e y=t.eu K N*x.H X ∧
      t.h y≤t.hu N*r.r+ε:=by
  obtain ⟨y,h,e,c⟩:=m.batch c r (div_pos p (t.hu_pos N))
  refine ⟨y,h,?_,?_⟩
  · rw [Wing.e,←e,←mul_assoc,(t.per_lane N).1];ring
  · have b:=mul_le_mul_of_nonneg_left c (t.hu_pos N).le
    rw [←mul_assoc,(t.per_lane (K:=K) N).2,mul_add,mul_div_cancel₀ _ (t.hu_pos N).ne'] at b
    rwa [Wing.h,mul_div_right_comm]
variable [Laws P] [IsGalois ℚ K] [Harvest P] {x:Batch P K}
lemma Fly.nonneg (h:t.Fly ι w x):0≤t.cost x:=by
  rw [cost_eq]
  exact div_nonneg (mul_nonneg (by exact t.scale.freq.le) h.harvest) (by positivity)
lemma Fly.descend [Spectrum.WAPI] (h:t.Fly ι w x)
    (le:v≤w) (big:4*HR.rad K≤exp v) :
    ∃ y:Batch P K,t.Fly ι v y∧t.cost y≤t.cost x ∧
      t.deficit v y≤t.deficit w x+(4*HR.rad K/exp v+3*exp (v-w))/t.L:=by
  obtain ⟨y,i,c,e⟩:=Sealed.descend h le big
  refine ⟨y,i,?_,?_⟩
  · rw [cost_eq,cost_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c (by exact t.scale.freq.le)) (by positivity)
  · generalize 4*HR.rad K/exp v+3*exp (v-w)=l at *
    have g:t.e x≤t.e y+((w-v)+l)/t.L:=by
      have q:=div_le_div_of_nonneg_right e (show 0≤((Module.finrank ℚ K:ℕ):ℝ)*t.L by positivity)
      rw [add_div,mul_div_mul_left _ _ (by exact (zero_lt_one.trans_le (deg_one K)).ne')] at q
      exact q
    unfold deficit
    (rw [add_div] at g;linarith [t.fuel_sub (K:=K) w v])
end Wing
def Kite.region (t:Kite) (P:Setup F S) {K:Type} [Field K] [NumberField K]
    (ι:K →+* F):LP.Region :=
  fun u=>(t.wing u).lot P ι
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
open Analytic Filter
lemma debit (K:Type) [Field K] [NumberField K] {ε:ℝ} (p:0<ε) :
    ∀ᶠ w in atTop,4*HR.rad K/exp w≤ε:=by
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (4*HR.rad K/ε))]
    with w h using (by exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [(div_le_iff₀ p).mp h]))
lemma broad (K:Type) [Field K] [NumberField K] :
    ∀ᶠ w in atTop,4*HR.rad K≤exp w :=
  tendsto_exp_atTop.eventually (eventually_ge_atTop _)
lemma eventually_small (T:ℝ) {ε:ℝ} (p:0<ε) :
    ∀ᶠ w in atTop,T*exp (-w)≤ε:=by
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (T/ε))]
    with w h using (by (rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)];linarith [(div_le_iff₀ p).mp h]))
namespace Wing
variable (P)
lemma floor [IsGalois ℚ K] [Destruction P]
    (ι:K →+* F) (m:ℕ) {ε:ℝ} (p:0<ε) :
    ∀ᶠ w in atTop, ∀ t:Wing,t.m=m → ∀ x:Batch P K,
      t.Fly ι w x → -ε≤t.deficit w x:=by
  obtain ⟨T,_,c⟩:=Destruction.caps (P:=P) ι m
  filter_upwards [eventually_small T p] with w h t rfl x f
  have e:=c.cube x _ t.high_ratio f.tagged w f.cube
  rw [high_ell] at e
  unfold deficit fuel Wing.e
  have d:0<((Module.finrank ℚ K:ℕ):ℝ):=by exact zero_lt_one.trans_le (deg_one K)
  field_simp
  (have l:=(mL t).1.trans (Lm t);rw [le_div_iff₀ (zero_lt_one.trans_le l)];linarith [mul_le_mul_of_nonneg_left h d.le,mul_le_mul_of_nonneg_left l (mul_nonneg p.le d.le)])
variable [Laws P]
lemma bounds [IsGalois ℚ K] [Destruction P] [Harvest P] (ι:K →+* F) (m:ℕ) :
    ∀ᶠ w in atTop, ∀ t:Wing,t.m=m → ∀ l∈t.lot P ι w,
      0≤l.x ∧ -1≤l.d:=by
  filter_upwards [Wing.floor P ι m (by norm_num:(0:ℝ)<1)] with w h t eq l hl
  obtain ⟨x,f,rfl⟩:=hl
  exact ⟨f.nonneg,h t eq x f⟩
lemma zero (ι:K →+* F) (t:Wing) (w:ℝ) :
    ∃ h∈t.lot P ι w,h.x≤0∧h.d≤w/t.L:=by
  obtain ⟨d,e,h⟩:=Grading.fresh (P:=P) Unit
  let x:Batch.On P K Unit :=
    ⟨_,d,fun _ _=>0,fun _ _ _=>Subsingleton.elim ..⟩
  have c:Cubic w x.signal:=by
    intro a i σ
    change |har σ 0| ≤ _
    simp;positivity
  refine ⟨_,⟨x.batch,⟨fun _=>PowerTag.const _ 0,c⟩,rfl⟩,?_⟩
  change t.cost _≤0∧t.deficit w _≤_
  change x.desk.e=_ at e
  change x.desk.ht=_ at h
  rw [cost,deficit,←t.energy,←t.height,e,h]
  simpa using (t.fuel_bounds (K:=K) w).2
end Wing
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
open Filter NumberField
lemma single
    (P:Setup F S) [Laws P] [Gaussian P]
    (ι:K →+* F) (g:ℝ) (hg:10≤g) :
    ∀ᶠ v in atTop,
      ∀ (b:Band),b.b≤2*b.a → ∃ x:Batch P K,Sealed ι b 1 (v+g+1) x ∧
        HR.vol K v - b.ell - 5*((Module.finrank ℚ K:ℕ):ℝ)*exp (-g)≤x.e ∧
        x.h≤b.feeG v+100/b.a*exp (-g):=by
  obtain ⟨B,_,coupon⟩:=Gaussian.coupon (P:=P) ι
  filter_upwards [eventually_ge_atTop (B+g)] with v hv b hb
  let L:=Fin (HR.spanN g)
  have:Nonempty L:=⟨⟨0,HR.spanN_pos g⟩⟩
  obtain ⟨s,alphabet,use⟩:=coupon (L:=L) (fun _:Unit=>b) (fun _=>v)
    (fun _ _=>g) (fun _=>hb) (fun _ _=>hg) (fun _ _=>rfl)
    (fun _ _=>by simp [L]) (fun _ _=>hv)
  let z:Unit→L→Unit→𝓞 K:=fun _ _ _=>0
  obtain ⟨d,r⟩:=use z
  clear coupon use
  let X (a:Coupon.Symbols s Unit) (i:L):=Coupon.reading z () i a
  have xval a i:X a i=(a.2 ()).val i:=zero_add _
  let x:Batch.On P K L:=⟨_,d,X,by
    intro a b e
    refine Prod.ext (Subsingleton.elim ..) (funext fun _=>Subtype.ext (funext fun i => ?_))
    simpa only [xval] using congrFun e i⟩
  refine ⟨x.batch,⟨fun i=>PowerTag.one_iff.mpr (r.tag () i),?_⟩,?_,?_⟩
  · intro a i σ
    change |har σ (X a i)| ≤ _
    rw [xval]
    exact ((alphabet ()).bound (a.2 ()).property σ i).trans (by (rw [Real.exp_add (v+g) 1,le_div_iff₀ (by norm_num:(0:ℝ)<2)];exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le))
  · apply le_of_mul_le_mul_left _ (lane_pos L)
    rw [lanes_e]
    change _≤d.e
    rw [r.e]
    have size:=(alphabet ()).size
    simp [Embeddings.card] at size ⊢
    linarith
  · apply le_of_mul_le_mul_left _ (lane_pos L)
    rw [lanes_h]
    have h:=r.liquid 1 (by norm_num) (fun _=>id) (fun _ _ _=>⟨fun _=>0,by simp [z,(exp_pos _).le]⟩)
    apply ((d.ht_le _).trans h).trans
    simp [Config.rangeLog,Embeddings.card,wt,inv_mul_cancel_left₀ (show ((Module.finrank ℚ K:ℕ):ℝ)≠0 by exact (zero_lt_one.trans_le (deg_one K)).ne')]
namespace Wing
lemma low_cost (t:Wing) (x:Batch P K) {v g:ℝ}
    (e:HR.vol K v - t.b.ell - 5*((Module.finrank ℚ K:ℕ):ℝ)*exp (-g)≤x.e)
    (h:x.h≤t.b.feeG v+100/t.b.a*exp (-g)) :
    t.low.cost x≤t.a*t.b.target K+210*exp (-g):=by
  rw [Band.feeG_eq _ K] at h
  generalize HR.vol K v - t.b.ell=V at *
  rw [cost,low_q,Wing.h,Wing.e]
  change t.a*x.h/(1:ℕ) - t.p*(x.e/(((Module.finrank ℚ K:ℕ):ℝ)*(1:ℕ)))≤_
  simp only [Nat.cast_one,mul_one,div_one]
  have e₂:V/((Module.finrank ℚ K:ℕ):ℝ)≤x.e/((Module.finrank ℚ K:ℕ):ℝ)+5*exp (-g):=by (have H:=zero_lt_one.trans_le (deg_one K);field_simp;linarith)
  have h₂:t.a*x.h≤t.a*t.b.target K+t.p*(V/((Module.finrank ℚ K:ℕ):ℝ))+200*exp (-g):=by
    apply (mul_le_mul_of_nonneg_left h t.scale.freq.le).trans
    have u:t.a*(100/t.b.a*exp (-g))≤200*exp (-g):=by (have H:=t.b.pos;have E:=Real.exp_pos (-g);field_simp;linarith [(span t).2.1])
    unfold wt p
    grind
  have u:t.p*(5*exp (-g))≤10*exp (-g):=by linarith [mul_le_mul_of_nonneg_right (price t).2.1 (Real.exp_pos (-g)).le]
  linarith [mul_le_mul_of_nonneg_left e₂ (price t).1.le]
lemma low_deficit (t:Wing) (x:Batch P K) {v g:ℝ}
    (e:HR.vol K v - t.b.ell - 5*((Module.finrank ℚ K:ℕ):ℝ)*exp (-g)≤x.e)
    (p:10≤g) :
    t.low.deficit (v+g+1) x≤g+2:=by
  simp only [deficit,fuel,Wing.e,low,Nat.cast_one,one_mul,mul_one,div_one]
  unfold HR.vol at e
  have c:5*exp (-g)≤1:=by (rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)];linarith [Real.add_one_le_exp g])
  (have H:=zero_lt_one.trans_le (deg_one K);field_simp;linarith [mul_le_mul_of_nonneg_left c H.le,mul_nonneg H.le gaussian.1])
lemma seed (P:Setup F S) [Laws P] [Gaussian P]
    (ι:K →+* F) (g:ℝ) (hg:10≤g) :
    ∀ᶠ w in atTop, ∀ t:Wing, ∃ x:Batch P K,
      t.low.Fly ι w x ∧
      t.low.cost x≤t.a*t.b.target K+210*exp (-g) ∧
      t.low.deficit w x≤g+2:=by
  have large:Tendsto (fun w=>w - (g+1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [large.eventually (single P ι g hg)] with w h t
  obtain ⟨x,s,e,d⟩:=h t.b t.ratio
  rw [show w=(w - (g+1))+g+1 by ring]
  refine ⟨x,?_,t.low_cost x e d,t.low_deficit x e hg⟩
  rwa [Fly,low_high]
end Wing
namespace Kite
variable (k:Kite)
def starting (K:Type) [Field K] [NumberField K] :=
  (k.base.p+16*k.r)*(rdLog K/2)+10*k.base.p*log (3/k.base.p)
lemma starting_nonneg:0≤k.starting K:=by
  unfold starting
  (have p:=(Protocols.price k.base).1;have h:=(spread k).2.2;have r:=(spread k).1;have x:=rdLog_nonneg K;have y:=Real.log_nonneg (show 1≤3/k.base.p by rw [le_div_iff₀ p];linarith);positivity)
lemma low (P:Setup F S) [Laws P] [Gaussian P] (ι:K →+* F) :
    ∀ᶠ w in atTop, ∀ v∈Set.Icc (0:ℝ) 2, ∃ l∈(k.wing v).low.lot P ι w,
      l.x≤k.starting K∧l.d≤12*log (3/k.base.p):=by
  have u:1≤log (3/k.base.p):=by (have p:=(Protocols.price k.base).1;have h:=(spread k).2.2;apply (Real.le_log_iff_exp_le (by positivity)).mpr;apply Real.exp_one_lt_three.le.trans;rw [le_div_iff₀ p];linarith)
  filter_upwards [Wing.seed P ι (10*log (3/k.base.p)) (by linarith)] with w h v hv
  obtain ⟨x,f,c,d⟩:=h (k.wing v)
  refine ⟨_,⟨x,f,rfl⟩,c.trans ?_,d.trans (by linarith)⟩
  obtain ⟨lo,hi⟩:=k.bounds hv
  have e:210*exp (-(10*log (3/k.base.p)))≤k.base.p:=by (have p:=(Protocols.price k.base).1;have h:=(spread k).2.2;have i:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤3) (show 3≤3/k.base.p by rw [le_div_iff₀ p];linarith) 9;rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),show (10:ℝ)=((10:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity),pow_succ,← mul_assoc,mul_right_comm,mul_div_cancel₀ _ p.ne'];linarith)
  apply (add_le_add ((k.wing v).target (by exact (Protocols.price k.base).1) k.price lo) e).trans
  have p:(k.wing v).p≤2*k.base.p:=by linarith [(spread k).2.1,(Protocols.price k.base).1]
  unfold starting
  linarith [mul_le_mul_of_nonneg_right hi (rdLog_nonneg K),mul_le_mul_of_nonneg_right p (zero_le_one.trans u),mul_le_mul_of_nonneg_left u (Protocols.price k.base).1.le]
end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj
structure Tower {H:Stage} (M:H.Motion) where
  α:Type 1
  [group:AddCommGroup α]
  suf:ℝ→AddSubgroup α
  run:ℝ→α →+ α
  anti:Antitone suf
  cover (x):∃ a,x∈suf a
  sep (x):(∀ a,x∈suf a)→x=0
  complete (x:ℕ→α):(∀ n:ℕ,x (n+1) - x n∈suf n) →
    ∃ y, ∀ n:ℕ,y - x n∈suf n
  run_zero (x):run 0 x=x
  run_add (s t x):run (s+t) x=run t (run s x)
  run_mem (s) {x a}:x∈suf a → run s x∈suf (a+s)
  bar:ℝ→ℝ→H.Obj
  see (a b):suf a →+ bar a b
  surj (a b):Function.Surjective (see a b)
  see_eq_zero {a b} (x:suf a):see a b x=0↔x.val∈suf b
  trim_ex {a b c d} (ha:c≤a) (hb:d≤b) :
    ∃ f:(OAI.NumberTheory.RFS.Stage.Obj.Hom (bar a b) (bar c d)), ∀ x:suf a,
      f (see a b x)=see c d ⟨x,anti ha x.property⟩
  slide_ex (s a b) :
    ∃ f,M.Semi s (bar a b) (bar (a+s) (b+s)) f ∧
      ∀ x:suf a,f (see a b x)=see _ _ ⟨_,run_mem s x.property⟩
instance rinst17608f31:rankInstanceType (@Tower.group) := @Tower.group
namespace Tower
variable {H:Stage} {M:H.Motion} (T:Tower M) {a b c d:ℝ}
instance:CoeSort (Tower M) (Type 1):=⟨Tower.α⟩
def roll (s:ℝ):T ≃+ T where
  __:=T.run s
  toFun:=T.run s
  invFun:=T.run (-s)
  left_inv x:=by rw [← run_add,add_neg_cancel,run_zero]
  right_inv x:=by rw [← run_add,neg_add_cancel,run_zero]
@[simp] theorem run_eq (s) (x:T):T.run s x=T.roll s x:=rfl
@[simp] theorem roll_zero (x:T):T.roll 0 x=x:=T.run_zero _
lemma roll_roll (s t) (x:T):T.roll t (T.roll s x)=T.roll (s+t) x :=
  (T.run_add ..).symm
lemma roll_mem (s) {x:T} (h:x∈T.suf a):T.roll s x∈T.suf (a+s) :=
  T.run_mem _ h
@[simp] theorem roll_mem_iff (s) {x:T} :
    T.roll s x∈T.suf (a+s)↔x∈T.suf a :=
  ⟨fun h=>by simpa [roll_roll] using T.roll_mem (-s) h,T.roll_mem s⟩
def rank:ℝ:=(T.bar 0 1).vol/M.unit
lemma rank_nonneg:0≤T.rank:=div_nonneg (vol_nonneg _) M.pos.le
lemma see_eq_see (x y:T.suf a) :
    T.see a b x=T.see a b y↔x.val - y.val∈T.suf b:=by
  rw [← sub_eq_zero, ← map_sub,see_eq_zero];rfl
def trim (ha:c≤a) (hb:d≤b):(OAI.NumberTheory.RFS.Stage.Obj.Hom (T.bar a b) (T.bar c d)) :=
  (T.trim_ex ha hb).choose
@[simp] theorem trim_see (ha:c≤a) (hb:d≤b) (x:T.suf a) :
    T.trim ha hb (T.see a b x)=T.see c d ⟨x,T.anti ha x.property⟩ :=
  (T.trim_ex ha hb).choose_spec x
def slide (s a b):T.bar a b→T.bar (a+s) (b+s) :=
  (T.slide_ex s a b).choose
lemma semi_slide (s a b):M.Semi s _ _ (T.slide s a b) :=
  (T.slide_ex s a b).choose_spec.1
@[simp] theorem slide_see (s) (x:T.suf a) :
    T.slide s a b (T.see a b x)=T.see _ _ ⟨_,T.roll_mem s x.property⟩ :=
  (T.slide_ex s a b).choose_spec.2 x
end OAI.NumberTheory.RFS.Tower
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
variable [Fintype N] [Nonempty N] [Laws P] [IsGalois ℚ K] [Spectrum.WAPI]
variable {ι:K →+* F} {b:Band} {m:ℕ}
lemma stain (p:Batch.On P K N) {x:Batch.On P K N}
    (h:Mark ι b m x.desk x.signal) :
    ∃ y:Batch.On P K N,
      Mark ι b m y.desk y.signal ∧
      p.desk.Carries p.signal y.desk y.signal ∧
      (∀ c, ∃ a,y.signal c=p.signal a) ∧
      y.desk.e=x.desk.e+p.desk.e - combine x.desk x.signal p.desk p.signal ∧
      y.desk.ht≤x.desk.ht+p.desk.ht:=by
  let z:=x.desk.pair p.desk
  let u:=join x.signal p.signal
  let r:=z.reveal u
  have left:=(Holds.fst x.desk p.desk).comp r.holds
  have right:=(Holds.snd x.desk p.desk).comp r.holds
  let v:x.α×p.α→N→𝓞 K:=p.signal ∘ Prod.snd
  have det:r.k.H v=r.k.e:=by
    apply H_determine _ _ r.kernel.vanish
    rintro ⟨a,b⟩ ⟨c,d⟩ h h'
    have e:b=d:=p.inj h
    subst d
    exact Prod.ext (x.inj (add_right_cancel h')) rfl
  have tag:Mark ι b m r.k v:=by
    have eq:v=u - x.signal ∘ Prod.fst:=by
      funext ⟨a,b⟩
      simp [v,u,join]
    rw [eq]
    exact (Mark.blank r.kernel.vanish).sub (h.holds left)
  obtain ⟨y,o,c,q⟩:=r.k.image_batch v
  refine ⟨y,o.tagged tag,(right.signal p.signal).trans c,?_,?_,?_⟩
  · intro a;obtain ⟨b,h⟩:=q a
    exact ⟨_,h⟩
  · rw [←lanes_e,o.e,mul_div_cancel₀ _ (lane_pos N).ne',det,r.kernel.e,
      ←Desk.e_pair]
    rfl
  · apply le_trans _ (x.desk.ht_pair p.desk)
    have bound:y.desk.ht≤r.k.ht:=by
      rw [←lanes_h]
      exact (le_div_iff₀' (lane_pos N)).mp o.h
    exact bound.trans ((le_add_of_nonneg_right r.kernel.nonneg).trans r.kernel.ht')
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
open Filter
namespace Wing
variable (t:Wing)
structure Narrow:Prop where
  left:t.b.a=t.a
  short:t.b.b≤(3/2)*t.a
lemma Narrow.high_a {t:Wing} (n:t.Narrow) :
    t.high.a=t.L*t.a:=by rw [Wing.high_a,n.left]
lemma make {m L:ℕ} (b:Band) (short:b.b≤(3/2)*b.a)
    (pos:0 < m) (dyadic:∃ k:ℕ,L=2^k)
    (lo:m≤L) (hi:L≤2*m) :
    ∃ t:Wing,t.Narrow∧t.m=m∧t.L=L∧t.high=b:=by
  let f:=b.scale (L:ℝ)⁻¹
  have q:0<(L:ℝ):=by exact_mod_cast pos.trans_le lo
  have p:=inv_pos.mpr q
  have s:f.b≤(3/2)*f.a:=by
    rw [Band.a_scale _ p,Band.b_scale _ p]
    (rify at *; nlinarith [short,p])
  refine ⟨⟨f,m,L,f.a,⟨pos,dyadic,lo,hi,f.pos⟩,
    by constructor <;> linarith [f.pos]⟩,⟨rfl,s⟩,rfl,rfl,?_⟩
  change f.scale L=b
  rw [←Band.scale_mul _ q p,mul_inv_cancel₀ q.ne',Band.scale_one]
lemma recover_e {w d:ℝ} {x:Batch P K} (h:t.deficit w x≤d) :
    ((Module.finrank ℚ K:ℕ):ℝ)*(w - rdLog K/2) - t.m*t.high.ell - ((Module.finrank ℚ K:ℕ):ℝ)*t.L*d≤x.e:=by
  have e:((Module.finrank ℚ K:ℕ):ℝ)*t.L*t.deficit w x =
      ((Module.finrank ℚ K:ℕ):ℝ)*(w-rdLog K/2) - t.m*t.high.ell - x.e:=by
    have l:0<(t.L:ℝ):=by exact (zero_lt_one.trans_le ((mL t).1.trans (Lm t)))
    have b:0<((Module.finrank ℚ K:ℕ):ℝ):=by exact zero_lt_one.trans_le (deg_one K)
    rw [deficit,fuel,Wing.e,high_ell]
    field_simp
  linarith [mul_le_mul_of_nonneg_left h (show 0≤((Module.finrank ℚ K:ℕ):ℝ)*(t.L:ℝ) by positivity)]
end Wing
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Harvest P] {ι:K →+* F}
lemma Kite.sink {k:Kite} {C d w ε:ℝ} (reach:LP.Reach (k.region P ι) C d)
    (big:4*HR.rad K/exp w≤ε) (small:ε≤1) :
    ∃ u∈Set.Icc (0:ℝ) 1, ∃ x:Batch P K,(k.wing u).Fly ι w x ∧
      (k.wing u).cost x≤C∧(k.wing u).deficit w x≤d+2*ε:=by
  have p:0<ε:=by (have r:=HR.rad_pos K;exact lt_of_lt_of_le (by positivity) big)
  have h:∀ᶠ v in atTop,3*exp (w-v)≤ε:=by
    filter_upwards [eventually_small (3*exp w) p] with v hv using (by (rw [sub_eq_add_neg,Real.exp_add,← mul_assoc];exact hv))
  unfold LP.Reach at reach
  obtain ⟨v,⟨u,hu,l,⟨x,f,rfl⟩,c,e⟩,b,g⟩ :=
    (reach.and_eventually (h.and (eventually_ge_atTop w))).exists
  obtain ⟨y,r,j,de⟩:=f.descend g (by exact (div_le_one (Real.exp_pos _)).mp (big.trans small))
  exact ⟨u,hu,y,r,j.trans c,de.trans (add_le_add e (by (have l:=(mL (k.wing u)).1.trans (Lm (k.wing u));rw [div_le_iff₀ (zero_lt_one.trans_le l)];linarith [mul_le_mul_of_nonneg_right l p.le])))⟩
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
variable {I V:Type} [Fintype N] [Nonempty N]
variable [Laws P] {ι:K →+* F}
namespace Wing
variable (t:Wing) (x:Batch.On P K N) (g:Rig P (N→𝓞 K) I V)
def gain :=
  t.eu K N*combine x.desk x.signal g.y g.Y - t.e x.batch
lemma gain_eq :
    t.eu K N*combine x.desk x.signal g.y g.Y =
    t.eu K N*x.desk.e+t.gain x g:=by rw [gain,energy];ring
lemma gain_nonneg:0≤t.gain x g:=by
  rw [gain,←energy,←x.desk.H_inj x.inj]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (combine.left ..) (by exact (t.eu_pos (K:=K) N).le))
lemma gain_lower :
    t.eu K N*g.y.H g.Y≤t.e x.batch+t.gain x g:=by
  rw [←energy,←gain_eq]
  exact mul_le_mul_of_nonneg_left (combine.right ..) (by exact (t.eu_pos (K:=K) N).le)
variable [Spectrum.WAPI] [IsGalois ℚ K]
variable {t x g} {w:ℝ} (h:t.Fly ι w x.batch)
include h
lemma step [Fintype I] {q D L E C v w'}
    (s:Swap x.desk x.signal g)
    (b:Bid g (t.eu K N) (t.hu N) q D L E C)
    (tag:Mark ι t.high t.m g.y g.Y)
    (cube:Cubic v g.Y) (fits:exp w+exp v≤exp w')
    {ε:ℝ} (p:0<ε) :
    ∃ z:Batch P K,
      t.Fly ι w' z ∧
      t.e z=t.e x.batch+t.gain x g ∧
      t.cost z + ∑ i,b.credit i (s.shot i) ≤
      t.cost x.batch+C+(q - t.q)*t.gain x g+D*E+L*(t.gain x g+E)+ε:=by
  have mx:Mark ι t.high t.m x.desk x.signal:=h.marked
  have cx:Cubic w x.signal:=h.cubic
  obtain ⟨z,o,e,c⟩:=cash_out (mx.joined tag) (cx.joined cube fits) s.sum p
  rw [←combine,t.gain_eq,energy] at e
  have a:=b.payout s (t.gain_eq x g)
  rw [height] at a
  refine ⟨z,o,e,?_⟩
  rw [cost,e,cost]
  linarith
end Wing
namespace Rig
def Slim (g:Rig P (N→𝓞 K) I V) (v H:ℝ) :=
  ∃ z:Desk P g.β,z.Dom id g.y id ∧
    ∃ S,z.Vanish (g.Y - S)∧Cubic v S∧H≤z.H S
variable {g:Rig P (N→𝓞 K) I V} {v H:ℝ} (p:g.Slim v H)
include p
omit [NumberField K] [Fintype N] [Nonempty N] in
lemma income:H≤g.y.H g.Y:=by
  obtain ⟨_,d,S,e,_,h⟩:=p
  exact h.trans ((combine.via_add e).trans ((d.comp g.Y).le_ent))
omit [Nonempty N] in
lemma gap (x:Batch.On P K N) {u:Batch.On P K N} {v' V':ℝ}
    (w:Cubic v' u.signal) (fit:exp v+exp v'≤exp V') (big:4*HR.rad K≤exp V') :
    H+combine x.desk x.signal u.desk u.signal ≤
    combine x.desk x.signal g.y g.Y +
    (Fintype.card N:ℝ)*(((Module.finrank ℚ K:ℕ):ℝ)*(V' - rdLog K/2+4*HR.rad K/exp V')):=by
  obtain ⟨z,d,S,e,a,h⟩:=p
  apply le_trans (add_le_add h le_rfl)
  apply (combine.ruzsa ..).trans
  exact add_le_add ((combine.via_right e).trans (combine.dom_right (d.comp g.Y) _ _))
    ((a.neg.joined w fit).cap _ big)
end Rig
omit [Laws P] in
lemma Wing.eu_mass (t:Wing) (v:ℝ) :
    t.eu K N*((Fintype.card N:ℝ)*(((Module.finrank ℚ K:ℕ):ℝ)*v))=v/t.L:=by
  rw [Wing.eu]
  have d:0<((Module.finrank ℚ K:ℕ):ℝ):=by exact zero_lt_one.trans_le (deg_one K)
  field_simp
lemma Wing.clip [Spectrum.WAPI] [IsGalois ℚ K]
    {x:Batch.On P K N} {g:Rig P (N→𝓞 K) I V}
    {t:Wing} {w v v' V' H:ℝ} (h:t.Fly ι w x.batch)
    (p:g.Slim v H) (fits:exp v+exp v'≤exp V')
    (big:4*HR.rad K≤exp v') :
    ∃ y:Batch P K,t.Fly ι v' y∧t.h y≤t.h x.batch ∧
      t.deficit v' y ≤
        t.gain x g+(t.fuel K V' - t.eu K N*H) +
          (4*HR.rad K/exp V'+4*HR.rad K/exp v')/t.L:=by
  obtain ⟨u,f,e,c⟩:=full_cube P N big
  have mx:Mark ι t.high t.m x.desk x.signal:=h.marked
  obtain ⟨y,tg,_,wait,e',c'⟩:=stain u mx
  have cube:Cubic v' y.signal:=by
    intro a;obtain ⟨b,i⟩:=wait a;rw [i];exact f _
  refine ⟨y.batch,⟨tg,cube⟩,?_,?_⟩
  · rw [←height,←height]
    rw [c,add_zero] at c'
    exact mul_le_mul_of_nonneg_left c' (by exact (t.hu_pos N).le)
  · have nn:0≤t.eu K N:=by exact (t.eu_pos (K:=K) N).le
    have gap:=mul_le_mul_of_nonneg_left (Rig.gap p x f fits (by linarith [Real.exp_pos v])) nn
    rw [mul_add,mul_add,gain_eq,eu_mass] at gap
    have lo:((Module.finrank ℚ K:ℕ):ℝ)*(v' - rdLog K/2 - 4*HR.rad K/exp v') ≤
        log (chest K v').card:=by linarith [abs_le.mp (chest_exp big).2]
    have ub:=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left lo (lane_pos N).le) nn
    rw [eu_mass,←e] at ub
    rw [deficit,←energy,e',mul_sub,mul_add]
    (simp only [sub_div,add_div] at gap ub ⊢;linarith [show t.fuel K v' - t.fuel K V'=v'/t.L - V'/t.L from (t.fuel_sub (K:=K) v' V').trans (sub_div ..)])
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
