import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP_Exchange
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP_Reach
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P018
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P019
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P020
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P027
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P031
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P032
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.MetricSpace.Contracting
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {K:Amb} [NumberField K] {e:Pad p}
open Real
open Module
private lemma discr_matrix (F:Type) [Field F] [NumberField F] (p:Nat.Primes)
    [DecidableEq (FinEmb F p)] :
    ∃ b:Basis (FinEmb F p) ℤ (𝓞 F),
      (discr F:Cp p)=(Matrix.of fun i j:FinEmb F p=>i (b j)).det^2:=by
  let f:Free.ChooseBasisIndex ℤ (𝓞 F) ≃ FinEmb F p :=
    Fintype.equivOfCardEq (((Embeddings.card F (Cp p)).trans
      (finrank_eq_card_basis (integralBasis F))).symm)
  refine ⟨(RingOfIntegers.basis F).reindex f, ?_⟩
  rw [← map_intCast (algebraMap ℚ (Cp p)),coe_discr, ← Algebra.discr_reindex _ _ f,
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _ (RingHom.equivRatAlgHom _ _),
    ← Matrix.det_transpose]
  congr 2
  ext i j
  change i (integralBasis F (f.symm j))=i _
  rw [integralBasis_apply,Basis.reindex_apply]
lemma discr_sum (K:Amb) [NumberField K] (p:Nat.Primes) :
    -log ‖(discr K:Cp p)‖ = ∑ v:FinEmb K p,localDiffAt v:=by
  let:=LinearOrder.lift' _ (Fintype.equivFin (FinEmb K p)).injective
  obtain ⟨b,hb⟩:=discr_matrix K p
  let M:=Matrix.of fun i j:FinEmb K p=>table p (b j) i
  have hi:(discr K:Cp p)=(algebraMap (cpInt p) (Cp p)) M.det^2:=by
    rw [hb,RingHom.map_det]
    rfl
  rw [hi,norm_pow]
  refine det_contacts M (le_antisymm (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr fun j=>table_mem _)) (Submodule.span_le.mpr ?_))
  rintro _ ⟨x,rfl⟩
  rw [← b.sum_repr x,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_zsmul]
  apply Submodule.smul_of_tower_mem
  exact Submodule.subset_span ⟨i,rfl⟩
open scoped BigOperators
lemma diffLog_avg (K:Amb) [NumberField K] (p:Nat.Primes) :
    diffLog K p=𝔼 v:FinEmb K p,localDiffAt v:=by
  rw [Fintype.expect_eq_sum_div_card,Embeddings.card,diffLog,discr_sum]
lemma unram_iff :
    Unram K p ↔ ∀ e:Pad p,localDiff K e=0:=by
  have hp:0 < ‖(discr K:Cp p)‖ := norm_pos_iff.mpr
    (Int.cast_ne_zero.mpr (discr_ne_zero _))
  have nn (v:FinEmb K p):0≤localDiffAt v:=by
    obtain ⟨e,rfl⟩:=padRes_surjective K p v;exact diff_nonneg K e
  rw [Unram, ← cp_norm_int_unit, ← exp_log hp,exp_eq_one_iff, ← neg_eq_zero,discr_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun v _=>nn v)]
  refine ⟨fun h e=>h _ (Finset.mem_univ _),fun h v _ => ?_⟩
  obtain ⟨e,rfl⟩:=padRes_surjective K p v
  exact h e
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {K L:Amb} {e:Pad p} (h:stab L e ≤ stab K e)
open scoped Classical
def restrict (_h:stab L e ≤ stab K e) (a:Orbit L e):Orbit K e :=
  mk K a.out
lemma restrict_mk (g:inertia e):restrict h (mk L g)=mk K g :=
  mk_eq.mpr (h (mk_eq.mp (mk_out (mk L g))))
lemma restrict_one:restrict h 1=1:=restrict_mk h 1
lemma restrict_smul (g:inertia e) (b:Orbit L e) :
    restrict h (g•b)=g•restrict h b:=by
  rw [← mk_out b,smul_mk,restrict_mk,restrict_mk,smul_mk]
def rel (L K:Amb) (e:Pad p):ℕ :=
  (stab L e).relIndex (stab K e)
include h in
lemma rel_mul:rel L K e*idx K e=idx L e :=
  Subgroup.relIndex_mul_index h
variable [NumberField L]
include h in
lemma rel_pos:0<rel L K e :=
  Nat.pos_of_ne_zero (left_ne_zero_of_mul ((rel_mul h).trans_ne idx_pos.ne'))
def fiber (h:stab L e ≤ stab K e) (a:Orbit K e):Finset (Orbit L e) :=
  Finset.univ.filter (fun b=>restrict h b=a)
lemma mem_fiber {a:Orbit K e} {b:Orbit L e} :
    b∈fiber h a↔restrict h b=a:=by simp [fiber]
lemma fiber_smul (g:inertia e) (b:Orbit L e) (a:Orbit K e) :
    b∈fiber h a↔g•b∈fiber h (g•a):=by
  rw [mem_fiber,mem_fiber,restrict_smul,smul_left_cancel_iff]
lemma smul_base (g:inertia e):g•(1:Orbit K e)=mk K g:=by
  rw [← mk_one,smul_mk,mul_one]
variable [NumberField K]
lemma card_fiber (a:Orbit K e):(fiber h a).card=rel L K e:=by
  have hc (b:Orbit K e):(fiber h b).card=(fiber h 1).card:=by
    rw [← mk_out b, ← smul_base]
    exact (Finset.card_bijective _ (MulAction.bijective b.out)
      (fun i=>fiber_smul h _ i 1)).symm
  have hsum : ∑ b,(fiber h b).card=idx L e:=by
    simpa [fiber,card_orbit] using Finset.sum_card_fiberwise_eq_card_filter
      Finset.univ Finset.univ (restrict h)
  rw [Finset.sum_congr rfl (fun b _=>hc b),Finset.sum_const,Finset.card_univ,
      card_orbit,smul_eq_mul,mul_comm, ← rel_mul h] at hsum
  exact (hc a).trans (mul_right_cancel₀ idx_pos.ne' hsum)
include h in
lemma rad_rel:rad L e^rel L K e=rad K e:=by
  apply (pow_left_inj₀ (pow_pos rad_pos _).le rad_pos.le (idx_pos (K:=K) (e:=e)).ne').mp
  rw [← pow_mul,rel_mul h,rad_pow,rad_pow]
open Module in
lemma rel_bound (e:Pad p) (hkl:K≤L)
    {n:ℕ} (hn:finrank ℚ L≤n*finrank ℚ K) :
    rel L K e≤n:=by
  have t:=Subgroup.relIndex_mul_index (fixer_le.mpr hkl)
  rw [index_fixer,index_fixer] at t
  change ((fixer L).comap (inertia e).subtype).relIndex _≤_
  rw [Subgroup.relIndex_comap]
  exact (Subgroup.relIndex_le_of_le_right (Subgroup.map_comap_le _ (fixer K))
    (left_ne_zero_of_mul (t.trans_ne finrank_pos.ne'))).trans
    (Nat.le_of_mul_le_mul_right (t.trans_le hn) finrank_pos)
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {K L:Amb} {e:Pad p} (h:stab L e ≤ stab K e)
open scoped Classical
open Polynomial
variable [NumberField L] {x:ℂ}
def relpoly (h:stab L e ≤ stab K e) (x:ℂ) (a:Orbit K e):ℂ[X] :=
  ∏ b∈fiber h a,(X - C (rep b x))
lemma relpoly_monic (x:ℂ) (a:Orbit K e):(relpoly h x a).Monic :=
  monic_prod_X_sub_C _ _
lemma eval_relpoly (x:ℂ) (a:Orbit K e) (y:ℂ) :
    (relpoly h x a).eval y = ∏ b∈fiber h a,(y - rep b x):=by
  simp [relpoly,eval_prod]
lemma relpoly_coeff_move (hx:x∈loc L e) (g:inertia e) (i:ℕ) :
    g.val ((relpoly h x 1).coeff i)=(relpoly h x (mk K g)).coeff i:=by
  have hm:(relpoly h x 1).map g.val.toRingHom=relpoly h x (mk K g):=by
    unfold relpoly
    rw [Polynomial.map_prod, ← smul_base]
    refine Finset.prod_bijective _ (MulAction.bijective g) (fun b=>fiber_smul h _ b 1)
      (fun b _ => ?_)
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,rep_smul _ _ hx]
    rfl
  rw [← hm,coeff_map]
  rfl
lemma relpoly_coeff_mem (hx:x∈loc L e) (i:ℕ) :
    (relpoly h x 1).coeff i∈loc K e :=
  mem_loc.mpr fun g hg=>by rw [relpoly_coeff_move h hx,mk_eq_one.mpr hg]
lemma relpoly_integral (hx:Uniform L e x) (i:ℕ) :
    ‖e ((relpoly h x 1).coeff i)‖ ≤ 1:=by
  let f:=e.symm.toRingHom.comp (algebraMap (cpInt p) (Cp p))
  have he (y:ℂ):y∈Set.range f ↔ ‖e y‖ ≤ 1:=by
    refine ⟨?_,fun hy=>⟨⟨e y,hy⟩,e.symm_apply_apply y⟩⟩
    rintro ⟨z,rfl⟩
    change ‖e (e.symm _)‖ ≤ 1
    rw [e.apply_symm_apply]
    exact z.property
  have hr:relpoly h x 1∈liftsRing f:=by
    refine prod_mem fun b _=>(liftsRing f).sub_mem (X_mem_lifts f) (C'_mem_lifts ((he _).mpr ?_))
    rw [rep_norm b hx.mem,hx.norm]
    exact rad_lt.le
  exact (he _).mp ((lifts_iff_coeff_lifts _).mp hr i)
variable [NumberField K]
lemma relpoly_natDegree (x:ℂ) (a:Orbit K e):(relpoly h x a).natDegree=rel L K e :=
  (natDegree_finsetProd_X_sub_C_eq_card ..).trans (card_fiber h a)
lemma relpoly_uniform (hx:Uniform L e x) :
    Uniform K e ((relpoly h x 1).coeff 0):=by
  refine ⟨relpoly_coeff_mem h hx.mem _, ?_⟩
  rw [coeff_zero_eq_eval_zero,eval_relpoly,map_prod,norm_prod, ← rad_rel h, ← card_fiber h 1,
    ← Finset.prod_const]
  exact Finset.prod_congr rfl (fun b _=>by rw [zero_sub,map_neg,norm_neg,rep_norm b hx.mem,
    hx.norm])
lemma eval_relpoly_norm (hx:Uniform L e x) {a:Orbit K e} (ha:a≠1) :
    ‖e ((relpoly h x a).eval x)‖ = sep (padRes K e) (emb a):=by
  have u:=relpoly_uniform h hx
  have sep:=u.sep a 1
  rw [Ram.sep_symm,emb_one,rep_one u.mem] at sep
  rw [sep]
  have hz:(relpoly h x 1).eval x=0:=by
    rw [eval_relpoly]
    exact Finset.prod_eq_zero ((mem_fiber h).mpr (restrict_one h))
      (by rw [rep_one hx.mem,sub_self])
  let R:=relpoly h x a - relpoly h x 1
  let f i:=e (R.coeff i*x^i)
  have hf i :
      ‖f i‖ =
        ‖e (rep a ((relpoly h x 1).coeff i)) - e ((relpoly h x 1).coeff i)‖ * rad L e^i:=by
    have hh:=relpoly_coeff_move h hx.mem a.out i
    rw [mk_out] at hh
    dsimp only [f,R]
    rw [coeff_sub,map_mul,map_pow, ← hh,map_sub,norm_mul,norm_pow,hx.norm]
    rfl
  have h0:=hf 0
  rw [pow_zero,mul_one] at h0
  have hp:0 < ‖f 0‖ := by
    rw [h0,norm_sub_rev]
    exact u.sep_pos ha
  have hm:(relpoly h x a).eval x=R.eval x:=by rw [eval_sub,hz,sub_zero]
  rw [hm,eval_eq_sum_range,map_sum, ← h0]
  refine cp_sum_dominant (f:=f) (Finset.mem_range.mpr (Nat.succ_pos _)) hp (fun i _ hi => ?_)
  rw [hf]
  apply lt_of_le_of_lt _ (mul_lt_of_lt_one_right hp (pow_lt_one₀ (rad_pos (K:=L) (e:=e)).le rad_lt hi))
  apply mul_le_mul_of_nonneg_right _ (pow_pos rad_pos i).le
  rw [h0]
  have hs:=u.distance_le (relpoly_coeff_mem h hx.mem i) (relpoly_integral h hx i) a 1
  rwa [rep_one u.mem,rep_one (relpoly_coeff_mem h hx.mem i)] at hs
open Real
lemma sum_cost_fiber {a:Orbit K e} (ha:a≠1) :
    ∑ b∈fiber h a,cost b=cost a:=by
  obtain ⟨x,hx⟩:=exists_uniform L e
  rw [show cost a = -log (sep (padRes K e) (emb a)) from rfl, ← eval_relpoly_norm h hx ha,
    eval_relpoly,map_prod,norm_prod,log_prod, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl (fun b _=>by rw [map_sub,hx.cost])
  · intro b hb
    rw [map_sub]
    exact (hx.sep_pos (fun he=>ha (by rw [← (mem_fiber h).mp hb,he,restrict_one]))).ne'
lemma localDiff_filter :
    localDiff K e = ∑ b with restrict h b≠1,cost b:=by
  have H:=Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.erase 1)
    (restrict h) cost
  simp only [Finset.mem_erase,Finset.mem_univ,and_true] at H
  rw [diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1),cost_one,zero_add, ← H]
  exact Finset.sum_congr rfl fun _ ha=>(sum_cost_fiber h (Finset.ne_of_mem_erase ha)).symm
lemma localDiff_tower :
    localDiff L e=localDiff K e + ∑ b∈fiber h 1,cost b:=by
  rw [localDiff_filter h,diff_eq,add_comm]
  exact (Finset.sum_filter_add_sum_filter_not ..).symm
include h in
lemma localDiff_mono:localDiff K e≤localDiff L e:=by
  rw [localDiff_tower h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>cost_nonneg _))
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {K L:Amb} {e:Pad p} (h:stab L e ≤ stab K e)
open scoped Classical
open Polynomial Real
variable [NumberField L] {x:ℂ}
lemma relative_log (hx:Uniform L e x) :
    ∑ b∈fiber h 1,cost b = -log ‖e ((derivative (relpoly h x 1)).eval x)‖ := by
  have hm:1∈fiber h 1:=(mem_fiber h).mpr (restrict_one h)
  rw [← Finset.add_sum_erase _ _ hm,cost_one,zero_add]
  unfold relpoly
  rw [← Finset.mul_prod_erase _ _ hm,rep_one hx.mem,derivative_mul]
  simp only [derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_C,eval_X,
    sub_self,zero_mul,add_zero,eval_prod]
  rw [map_prod,norm_prod,log_prod, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl (fun b _=>by rw [map_sub,hx.cost])
  · intro b hb
    rw [map_sub]
    exact (hx.sep_pos (Finset.ne_of_mem_erase hb)).ne'
variable [NumberField K]
lemma derivative_le (hx:Uniform L e x) :
    ‖(rel L K e:Cp p)‖ * (p.val:ℝ)⁻¹ ≤ ‖e ((derivative (relpoly h x 1)).eval x)‖ := by
  let i:=rel L K e - 1
  have hi:i<rel L K e:=Nat.sub_lt (rel_pos h) (by simp)
  have dn:=relpoly_natDegree h x 1
  let P:=derivative (relpoly h x 1)
  have top:P.coeff i=rel L K e:=by
    have hh:i+1=(relpoly h x 1).natDegree:=dn.symm ▸ Nat.sub_add_cancel (rel_pos h)
    rw [coeff_derivative, ← Nat.cast_succ,hh,(relpoly_monic ..).coeff_natDegree,one_mul]
    exact congrArg Nat.cast (hh.trans dn)
  have hp:(p.val:ℝ)⁻¹ ≤ ‖e x‖ ^ i:=by
    rw [← rad_pow (K:=L) (e:=e),hx.norm]
    apply pow_le_pow_of_le_one rad_pos.le rad_lt.le
    rw [← rel_mul h]
    exact hi.le.trans (Nat.le_mul_of_pos_right _ idx_pos)
  refine le_trans ?_ (term_le (loc K e) (P:=P) (rad_pos.trans_eq hx.norm.symm)
    (hx.norm.trans_lt rad_lt)
    (fun y hy hlt=>(le_rad hy hlt).trans_eq (by rw [hx.norm,rad_rel h]))
    ?_ ?_ hi)
  · rw [top,map_natCast]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  · intro j
    rw [coeff_derivative, ← Nat.cast_succ]
    exact mul_mem (relpoly_coeff_mem h hx.mem _) (IntermediateField.natCast_mem _ _)
  · exact (natDegree_derivative_lt (dn.trans_ne (rel_pos h).ne')).trans_eq dn
include h in
lemma extension_rel :
    localDiff L e≤localDiff K e+log p.val - log ‖(rel L K e:Cp p)‖ := by
  obtain ⟨x,hx⟩:=exists_uniform L e
  have pos:0 < ‖(rel L K e:Cp p)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (rel_pos h).ne')
  have H:=log_le_log (mul_pos pos (invp_pos _)) (derivative_le h hx)
  rw [log_mul pos.ne' (invp_pos _).ne',log_inv] at H
  rw [localDiff_tower h,relative_log h hx]
  linarith
open Module in
lemma extension (e:Pad p) (h:K≤L)
    {n:ℕ} (hn:finrank ℚ L≤n*finrank ℚ K) :
    localDiff L e≤localDiff K e+log p.val+log n:=by
  refine (extension_rel (e:=e) (stab_anti h)).trans ?_
  rw [sub_eq_add_neg]
  gcongr
  have pos:=rel_pos (e:=e) (stab_anti h)
  have t:=PadTrace.nat_log_sum pos.ne' {p}
  rw [Finset.sum_singleton] at t
  exact t.trans (log_le_log (Nat.cast_pos.mpr pos) (by exact_mod_cast rel_bound e h hn))
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {L:Amb} [NumberField L] {e:Pad p}
open Real
open scoped Classical
lemma cost_smul (g:inertia e) (b:Orbit L e)
    (h:mk L g≠1) (h':g•b≠1) (max:cost b≤cost (mk L g)) :
    cost b≤cost (g•b):=by
  rcases eq_or_ne b 1 with hb|hb
  · rw [hb,cost_one];exact cost_nonneg _
  obtain ⟨x,hx⟩:=exists_uniform L e
  rw [hx.cost,hx.cost,neg_le_neg_iff,log_le_log_iff (hx.sep_pos h) (hx.sep_pos hb),
    rep_mk _ hx.mem] at max
  rw [hx.cost,hx.cost,neg_le_neg_iff,log_le_log_iff (hx.sep_pos h') (hx.sep_pos hb),
    rep_smul _ _ hx.mem]
  rw [← sub_add_sub_cancel (e x) (e (g.val x)) (e _)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le max ?_)
  rw [← map_sub, ← map_sub g.val,(fixes_padQ_of_inertia g.property).pad_norm
    (sub_mem (loc_le hx.mem) (rep_mem b hx.mem)),map_sub]
lemma last_break (h:localDiff L e≠0) :
    ∃ g∈inertia e, ¬ Fixes g L ∧
      ∀ (K:Amb) [NumberField K],K≤L → ¬ Fixes g K→localDiff L e≤2*localDiff K e:=by
  obtain ⟨a,_,max⟩:=Finset.exists_max_image Finset.univ cost
    (Finset.univ_nonempty (α:=Orbit L e))
  let g:=a.out
  have ha:mk L g≠1:=by
    rw [mk_out]
    intro hz
    rw [diff_eq] at h
    exact h (Finset.sum_eq_zero fun b hb=>(cost_nonneg _).antisymm' (by
      simpa only [hz,cost_one] using max b hb))
  refine ⟨g.val,g.property,fun hf=>ha (mk_eq_one.mpr hf),fun K _ hk hn => ?_⟩
  have t:=stab_anti (e:=e) hk
  have hne:mk K g≠1:=mt mk_eq_one.mp hn
  rw [localDiff_tower t,two_mul]
  gcongr
  rw [localDiff_filter t]
  have hs {b} (hb:b∈fiber t 1):restrict t (g•b)≠1:=by
    rw [restrict_smul,(mem_fiber t).mp hb,smul_base]
    exact hne
  refine (Finset.sum_le_sum fun b hb=>cost_smul g b ha
    (fun hz=>hs hb (by rw [hz,restrict_one]))
    (by rw [mk_out];exact max b (Finset.mem_univ _))).trans ?_
  rw [← Finset.sum_image (MulAction.injective g).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun _ hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs hb⟩) (fun _ _ _=>cost_nonneg _)
lemma localDiff_sup (K L:Amb) [NumberField K] [NumberField L] (e:Pad p) :
    localDiff (K⊔L) e≤localDiff K e+localDiff L e:=by
  have l:=stab_anti (e:=e) (le_sup_left (a:=K) (b:=L))
  have r:=stab_anti (e:=e) (le_sup_right (a:=K) (b:=L))
  rw [localDiff_tower l,localDiff_filter r]
  gcongr 1
  rw [← Finset.add_sum_erase _ _ ((mem_fiber l).mpr (restrict_one l)),cost_one,zero_add]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb=>Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ?_⟩) (fun _ _ _=>cost_nonneg _)
  obtain ⟨g,rfl⟩:=mk_surjective b
  rw [restrict_mk]
  rw [Finset.mem_erase,mem_fiber,restrict_mk] at hb
  exact fun he=>hb.1 (mk_eq_one.mpr (fixes_sup.mpr ⟨mk_eq_one.mp hb.2,mk_eq_one.mp he⟩))
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {K L:Amb} [NumberField K] [NumberField L]
open scoped BigOperators
lemma localDiffAt_equiv (f:K ≃+* L) (v:FinEmb L p) :
    localDiffAt (v.comp f.toRingHom)=localDiffAt v:=by
  let σ:FinEmb L p ≃ FinEmb K p :=
    { toFun:=fun w=>w.comp f.toRingHom
      invFun:=fun w=>w.comp f.symm.toRingHom
      left_inv:=fun w=>RingHom.ext fun _=>congrArg w (f.apply_symm_apply _)
      right_inv:=fun w=>RingHom.ext fun _=>congrArg w (f.symm_apply_apply _) }
  simp only [localDiffAt,finsum_eq_sum_of_fintype]
  symm
  refine Fintype.sum_equiv σ _ _ (fun w => ?_)
  unfold padContact
  rw [← (RingOfIntegers.mapRingEquiv f).toEquiv.iSup_comp (g:=fun x:𝓞 L => ‖v x - w x‖)]
  rfl
lemma localDiff_map (K:Amb) [NumberField K] (g:AutC) (e:Pad p) :
    localDiff (K.map g.toRingHom.toRatAlgHom) e=localDiff K (g.trans e) :=
  (localDiffAt_equiv (K.equivMap _).toRingEquiv (padRes _ e)).symm
lemma rdLog_equiv {F G:Type} [Field F] [Field G] [NumberField F] [NumberField G]
    (f:F ≃+* G):rdLog F=rdLog G:=by
  let g:F ≃ₐ[ℚ] G:={ f with commutes':=by simp }
  rw [rdLog,rdLog,NumberField.discr_eq_discr_of_algEquiv F g,g.toLinearEquiv.finrank_eq]
lemma rdLog_map (K:Amb) [NumberField K] (g:AutC) :
    rdLog (K.map g.toRingHom.toRatAlgHom)=rdLog K :=
  (rdLog_equiv (K.equivMap _).toRingEquiv).symm
lemma localDiff_congr (h:K=L) (e:Pad p):localDiff K e=localDiff L e:=by subst L;rfl
omit [NumberField K] in
lemma map_of_normal [hN:Normal ℚ K] (g:AutC) :
    K.map g.toRingHom.toRatAlgHom=K :=
  (K.fieldRange_val ▸ AlgHom.map_fieldRange K.val _).trans (@AlgHom.fieldRange_of_normal _ _ _ _ _ _ hN _)
lemma localDiff_galois (K:Amb) [NumberField K] [IsGalois ℚ K] (e:Pad p) :
    localDiff K e=diffLog K p:=by
  rw [diffLog_avg, ← Fintype.expect_const (ι:=FinEmb K p) (localDiff K e)]
  refine Finset.expect_congr rfl (fun w _ => ?_)
  obtain ⟨e',rfl⟩:=padRes_surjective K p w
  let g:=e'.trans e.symm
  rw [← localDiff_congr (map_of_normal g) e,localDiff_map,show g.trans e=e' from
    RingEquiv.ext (fun _=>e.apply_symm_apply _)]
  rfl
lemma diffLog_avg_up (p:Nat.Primes) (i:K →+* L) :
    diffLog K p=𝔼 w:FinEmb L p,localDiffAt (w.comp i) :=
  (diffLog_avg ..).trans (expect_embeddings_restrict ..).symm
lemma diffLog_sup (K L:Amb) [NumberField K] [NumberField L] (p:Nat.Primes) :
    diffLog ↥(K⊔L) p≤diffLog K p+diffLog L p:=by
  rw [diffLog_avg,diffLog_avg_up (L:=K⊔L) p (inclusion le_sup_left).toRingHom,
    diffLog_avg_up (L:=K⊔L) p (inclusion le_sup_right).toRingHom,
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro w _
  obtain ⟨e,rfl⟩:=padRes_surjective _ _ w
  exact localDiff_sup K L e
lemma diffLog_le {c:ℝ} (h:∀ e:Pad p,localDiff K e≤localDiff L e+c) :
    diffLog K p≤diffLog L p+c:=by
  rw [diffLog_avg_up (L:=K⊔L) p (inclusion le_sup_left).toRingHom,
    diffLog_avg_up (L:=K⊔L) p (inclusion le_sup_right).toRingHom,
    ← Fintype.expect_const (ι:=FinEmb ↥(K⊔L) p) c, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro w _
  obtain ⟨e,rfl⟩:=padRes_surjective _ _ w
  exact h e
lemma rdLog_sup (K L:Amb) [NumberField K] [NumberField L] :
    rdLog ↥(K⊔L)≤rdLog K+rdLog L:=by
  obtain ⟨s,hs⟩:=out_finset ((cofinite_unram ↥(K⊔L)).and
    ((cofinite_unram K).and (cofinite_unram L)))
  rw [rdLog_sum s (fun p hp=>(hs p hp).1),rdLog_sum s (fun p hp=>(hs p hp).2.1),
    rdLog_sum s (fun p hp=>(hs p hp).2.2), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _=>diffLog_sup ..)
lemma rdLog_le (S:Finset Nat.Primes) (c:Nat.Primes→ℝ)
    (hin:∀ p∈S, ∀ e:Pad p,localDiff L e≤localDiff K e+c p)
    (hout:∀ p∉S, ∀ e:Pad p,localDiff L e≤localDiff K e) :
    rdLog L≤rdLog K + ∑ p∈S,c p:=by
  obtain ⟨s,hs⟩:=out_finset ((cofinite_unram L).and (cofinite_unram K))
  classical
  have h (p) (hp:p∉s ∪ S):=hs p (fun h=>hp (Finset.mem_union_left _ h))
  rw [rdLog_sum _ (fun p hp=>(h p hp).1),rdLog_sum _ (fun p hp=>(h p hp).2)]
  have hh : ∑ p∈s ∪ S,(if p∈S then c p else 0) = ∑ p∈S,c p:=by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.union_inter_cancel_right]
  rw [← hh, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p _=>diffLog_le (fun e => ?_))
  split
  · exact hin p ‹_› e
  · rw [add_zero];exact hout p ‹_› e
end OAI.NumberTheory.RFS.Ram
namespace OAI.NumberTheory.RFS
lemma pads:Pads where
  uniformizer K _ _ e:=by
    obtain ⟨x,hx⟩:=Ram.exists_uniform K e
    exact ⟨x,Ram.rad_pos.trans_eq hx.norm.symm,hx.norm.trans_lt Ram.rad_lt,
      fun y hy=>(Ram.le_rad (Ram.le_loc y.property) hy).trans_eq hx.norm.symm⟩
  residue:=Ram.residue
  localDiff_nonneg _ _ _ _:=Ram.diff_nonneg ..
  localDiff_le h:=Ram.localDiff_mono (fun g=>h _ g.property)
  localDiff_eq:=Ram.diff_zero_iff
  localDiff_sup _ _ _ _ _ _:=Ram.localDiff_sup ..
  localDiff_extension:=Ram.extension
  localDiff_map _ _ _ _ _:=Ram.localDiff_map ..
  localDiff_galois _ _ _ _ _:=Ram.localDiff_galois ..
  unram_iff:=Ram.unram_iff
  rdLog_sup:=Ram.rdLog_sup
  rdLog_le:=Ram.rdLog_le
  rdLog_map:=Ram.rdLog_map
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
variable (E:Geo)
open Classical in
def sigmaS (P:Pt):ℂ:=if P=0 then 0 else 1
lemma Sects_sigmaS:sigmaS∈Sects E 1 1:=by
  rw [mem_Sects]
  refine E.T.sec_sigma.congr fun x => ?_
  rcases eq_or_ne (pr x) 0 with h|h
  · simp [raiseS_apply,sigmaS,h]
  · simp [raiseS_apply,sigmaS,h,E.T.lead_of_ne h]
lemma covariant_sigmaS (K):Covariant (fun g=>E.auto g) K sigmaS:=by
  intro g hg P
  by_cases h:P=0 <;>
    simp [sigmaS,map_eq_zero_iff _ (E.auto g).injective,h]
@[simp] lemma feeS_sigmaS (w P) :
    feeS E 1 1 w sigmaS P=E.delta w P:=by
  rcases eq_or_ne P 0 with rfl|h
  · simp [feeS,sigmaS]
  · simp [feeS,sigmaS,h,green_of_ne E w h]
lemma Sects_sigmaS_pow (d:ℕ):sigmaS^d∈Sects E 1 d:=by
  simpa using Sects.pow (Sects_sigmaS E) d
lemma feeS_sigmaS_pow (d:ℕ) (w P) :
    feeS E 1 d w (sigmaS^d) P=E.delta w P^d:=by
  simpa using feeS_pow E 1 1 w d sigmaS P
open Classical in
def xS (P:Pt):ℂ:=if P=0 then 1 else E.T.x P
lemma Sects_xS:xS E∈Sects E 1 2:=by
  rw [mem_Sects]
  refine E.T.sec_X.congr fun x => ?_
  rcases eq_or_ne (pr x) 0 with h|h
  · rw [raiseS_apply,one_smul,E.T.lead_of_period h,E.T.X_period h,eps_sq h]
    simp [xS,h]
  · rw [raiseS_apply,one_smul,E.T.lead_of_ne h,E.T.X_of_ne h]
    simp [xS,h,mul_comm]
lemma covariant_xS (K):Covariant (fun g=>E.auto g) K (xS E):=by
  intro g hg P
  by_cases h:P=0 <;>
    simp [xS,E.auto_x,map_eq_zero_iff _ (E.auto g).injective,h]
lemma feeS_xS (w P):feeS E 1 2 w (xS E) P≤E.slack w:=by
  rcases eq_or_ne P 0 with rfl|h
  · simpa [feeS,xS] using E.one_le_slack w
  · rw [feeS,one_smul,xS,ite_eq_right h,green_of_ne E w h,mul_comm]
    exact (E.delta_xy ..).1
lemma feeS_xS_unit {w} [Mist.Ultra w.v] {P} (hp:E.rho w P<1) :
    feeS E 1 2 w (xS E) P=1:=by
  rcases eq_or_ne P 0 with rfl|h
  · simp [feeS,xS]
  · rw [feeS,one_smul,xS,ite_eq_right h,green_of_ne E w h,E.delta_small w hp]
    have t:=E.rho_x w h
    have z:=not_le.mp (fun u=>hp.ne ((E.rho_eq_one w P).mpr ⟨h,u⟩))
    rw [max_eq_right z.le,mul_comm] at t
    exact t
lemma exists_xS_even {d:ℕ} (hd:Even d) (K:Amb) :
    ∃ f∈Sects E 1 d,Covariant (fun g=>E.auto g) K f ∧
      ∀ (p:Nat.Primes),E.Good p → ∀ (e:Pad p) P,
        feeS E 1 d (.fin e) f P≤1 ∧
        (E.delta (.fin e) P<1→feeS E 1 d (.fin e) f P=1):=by
  obtain ⟨k,rfl⟩:=hd
  rw [← mul_two]
  refine ⟨_,Sects.pow (Sects_xS E) k,fun g hg P => ?_, ?_⟩
  · rw [Pi.pow_apply,Pi.pow_apply,covariant_xS E K g hg,map_pow]
  intro p hp e P
  rw [feeS_pow,E.delta_good e hp]
  have h:=feeS_xS E (.fin e) P
  rw [E.slack_good e hp] at h
  exact ⟨pow_le_one₀ (feeS_nonneg ..) h,fun h=>by rw [feeS_xS_unit E h,one_pow]⟩
variable (d:ℕ)
def pairS (A:Pt) (f g:Pt→ℂ) (P:Pt) :=
  f (P+A)*g (P-A)*chord E P A^d
@[simp] lemma pairS_eq_zero (A f g P) :
    pairS E d A f g P=0↔f (P+A)=0∨g (P-A)=0:=by
  simp [pairS]
lemma feeS_pairS (w A f g P) :
    feeS E 1 (2*d) w (pairS E d A f g) P*green E w A^(2*d) =
    feeS E 1 d w f (P+A)*feeS E 1 d w g (P-A):=by
  simp only [feeS,one_smul,pairS,map_mul,map_pow,pow_mul]
  rw [mul_mul_mul_comm (w.v (f _)) (_^d) (w.v (g _)),
    ←mul_pow (green E w (P+A)),green_chord]
  ring
variable {E d} {f g:Pt→ℂ}
lemma Sects.pairS (hf:f∈Sects E 1 d) (hg:g∈Sects E 1 d) (A) :
    OAI.NumberTheory.RFS.pairS E d A f g∈Sects E 1 (2*d):=by
  obtain ⟨a,rfl⟩:=pr_surjective A
  rw [mem_Sects] at *
  refine ((((hf.translate a).mul (hg.translate (-a))).div_const
    (E.T.lead a^(2*d))).adjust (by push_cast;ring) (by simp)).congr fun x => ?_
  simp only [raiseS_apply,one_smul,OAI.NumberTheory.RFS.pairS,chord_pr,smul_neg,
    phase.neg_left,←sub_eq_add_neg,map_add,map_sub,pow_mul]
  field_simp [phase.ne_zero,E.T.lead_ne] <;> ring_nf
  simp only [inv_pow]
  field_simp [E.T.lead_ne]
lemma covariant_pairS (d) {K:Amb} {A} (hA:A∈Defined E K)
    (hf:Covariant (fun g=>E.auto g) K f) (hg:Covariant (fun g=>E.auto g) K g) :
    Covariant (fun g=>E.auto g) K (pairS E d A f g):=by
  intro h hh P
  simp only [pairS,map_mul,map_pow,←hf h hh,←hg h hh,map_chord,map_add,map_sub,hA h hh]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real
variable {E:Geo} {m d:ℕ} {f:Pt→ℂ} {P:Pt}
lemma Covariant.mem_of_defined {K:Amb}
    (h:Covariant (fun g=>E.auto g) K f)
    (hp:P∈Defined E K):f P∈K :=
  mem_iff_fixed.mpr fun g hg=>(h g hg P).symm.trans (congrArg f (hp g hg))
lemma Sects.algebraic_zero (hf:f∈Sects E m d) (hne:f≠0)
    (ha:Covariant (fun g=>E.auto g) alg f) (hz:f P=0) :
    P∈Algebraic E :=
  algebraic_of_finite_orbit (Sects.finite_zeros hf hne) (fun g hg=>by
    change f _=0
    rw [ha g hg,hz,map_zero])
lemma exists_tors_avoiding {s:Set Pt} (hs:s.Finite) :
    ∃ P,IsOfFinAddOrder P∧P∉s:=by
  classical
  let:=hs.fintype
  let n:=Fintype.card s+1
  by_contra! h
  have hv (t:Grid n):t.val∈s :=
    h _ (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,Nat.succ_pos _,t.val_killed⟩)
  have hl:=Fintype.card_le_of_injective (fun t=>(⟨_,hv t⟩:s))
    (fun _ _ h=>Subtype.ext (congrArg (fun x:s=>x.val) h))
  rw [Grid.card] at hl
  exact (Nat.lt_succ_self _).not_ge ((Nat.le_self_pow (by decide) n).trans hl)
variable {ι:Type*} [Fintype ι] {R:ι→Pt}
lemma SplitS.algebraic (h:SplitS E m d f R)
    (ha:Covariant (fun g=>E.auto g) alg f) (i) :
    R i∈Algebraic E :=
  Sects.algebraic_zero h.mem h.ne ha (h.zero i)
lemma SplitS.balance (h:SplitS E m d f R)
    (ha:Covariant (fun g=>E.auto g) alg f) :
    ∃ C,WFinite C∧asum C = ∑ i,height E (R i) ∧
      ∀ w P,feeS E m d w f P =
        exp (C w) * ∏ i,E.delta w (P - R i):=by
  obtain ⟨Q,hQ,hn⟩:=exists_tors_avoiding (Set.finite_range R)
  have halg:=algebraic_of_tors E hQ
  have hsub (i):=(Algebraic E).sub_mem halg (h.algebraic ha i)
  let C (w:World) :=
    log (w.v (f Q))+d*log (green E w (m•Q)) -
      ∑ i,log (green E w (Q - R i))
  refine ⟨C,((WFinite.log_v (ha.mem_of_defined halg)).add
    ((WFinite.log_green ((Algebraic E).nsmul_mem halg m)).const_mul _)).sub
    (WFinite.sum fun i _=>WFinite.log_green (hsub i)), ?_,fun w P => ?_⟩
  · have hg (X):asum (fun w=>log (green E w X)) = -height E X:=by simp [height]
    unfold C
    rw [asum_sub,asum_add,asum_const_mul,asum_log_v (ha.mem_of_defined halg),
      hg,height_tors E hQ.nsmul,neg_zero,mul_zero,add_zero,zero_sub]
    rw [asum_sum _ (fun i w=>log (green E w (Q - R i))),←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg,neg_neg,sub_eq_add_neg,add_comm,
      height_add_tors ((Algebraic E).neg_mem (h.algebraic ha i)) hQ,height_neg]
  · obtain ⟨c,hc,e⟩:=h.factor w
    rw [e P]
    congr 1
    have hv:=w.v.pos ((h.eq_zero Q).not.mpr hn)
    have hprod:0 < ∏ i,green E w (Q - R i) :=
      Finset.prod_pos fun _ _=>green_pos ..
    unfold C
    rw [exp_sub,exp_add,exp_log hv,exp_nat_mul,exp_log (green_pos ..),
      ← log_prod (fun _ _=>(green_pos ..).ne'),exp_log hprod,
      eq_div_iff hprod.ne', ← feeS,e]
    congr 1
    refine Finset.prod_congr rfl fun i _=>green_of_ne E w ?_
    exact sub_ne_zero.mpr (fun h=>hn ⟨i,h.symm⟩)
lemma split_sigmaS (E:Geo) (m:ℕ) [NeZero m] :
    SplitS E m 1 (fun P=>sigmaS (m•P)) (fun t:Grid m=>t.val) where
  mem:=by simpa using Sects.pull (Sects_sigmaS E) m
  card:=by simp [Grid.card]
  inj:=Subtype.val_injective
  zero t:=by simp [sigmaS,t.val_killed]
  ne:=by
    obtain ⟨P,hP⟩:=(Set.finite_range (fun t:Grid m=>t.val)).exists_notMem
    have hp:m•P≠0:=fun h=>hP ⟨⟨P,h⟩,rfl⟩
    exact ne_of_apply_ne (· P) (by simp [sigmaS,hp])
lemma delta_distribution (E:Geo) (k:ℕ) [NeZero k] :
    ∃ D,WFinite D∧asum D=0 ∧
      ∀ w P,E.delta w (k•P)=exp (D w) * ∏ t:Grid k,E.delta w (P - t.val):=by
  have ha:Covariant (fun g=>E.auto g) alg (fun P=>sigmaS (k•P)) :=
    fun g hg P=>by dsimp only;rw [← map_nsmul];exact covariant_sigmaS E _ _ hg _
  obtain ⟨D,hf,hs,e⟩:=(split_sigmaS E k).balance ha
  refine ⟨D,hf,hs.trans (Finset.sum_eq_zero fun t _=>height_grid E t.property),
    fun w P => ?_⟩
  rw [← e, ← feeS_sigmaS,feeS,feeS,one_smul]
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
variable {E:Geo} {p:Nat.Primes} {e:Pad p} {n:ℕ}
lemma near_grid (hp:E.Good p) {P:Pt} (h:E.rho (.fin e) (n•P)<1) :
    ∃ τ∈grid n,E.rho (.fin e) (P - τ)<1:=by
  by_cases hn:n=0
  · exact ⟨P,by simp [mem_grid,hn],by simp⟩
  have:NeZero n:=⟨hn⟩
  obtain ⟨D,-,-,hex⟩:=delta_distribution E n
  specialize hex (.fin e)
  simp_rw [E.delta_good e hp] at hex
  have hc':1≤exp (D (.fin e)):=by
    obtain ⟨Q,hQ,hx⟩:=E.T.x_surj 0
    have h1:=hex (DivisibleBy.div Q n)
    rw [DivisibleBy.div_cancel Q hn,(E.rho_eq_one ..).mpr ⟨hQ,by simp [hx]⟩] at h1
    rw [h1]
    exact mul_le_of_le_one_right (exp_pos _).le
      (Finset.prod_le_one₀ (fun _ _=>E.rho_nonneg ..) (fun _ _=>E.rho_le_one ..))
  by_contra! hn
  exact h.not_ge (by
    rw [hex]
    exact one_le_mul_of_one_le_of_one_le hc' (Finset.one_le_prod₀ (fun i _=>hn _ i.property)))
lemma grid_far (hp:E.Good p) (hn:(World.fin e).v (n:ℂ)=1)
    {ι:Type*} [Fintype ι] (P:ι→Pt) (h:Fintype.card ι<n^2) :
    ∃ Q∈grid n, ∀ i,E.rho (.fin e) (Q - P i)=1:=by
  have:NeZero n:=⟨by rintro rfl;simp at hn⟩
  obtain ⟨Q,hQ⟩:=E.avoidance (.fin e) (fun i:Grid n=>(i:Pt)) le_rfl
    (fun i j ne=>by simp [E.grid_sep _ hn i j ne]) P (by rwa [Grid.card])
  simp only [E.slack_good e hp,E.delta_good e hp,one_pow,mul_one] at hQ
  exact ⟨Q,Q.property,fun i=>(E.rho_le_one ..).antisymm (hQ i)⟩
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
variable {p:Nat.Primes}
def PadIso (e d:Pad p) (g:AutC):Prop :=
  ∀ z, ‖d (g z)‖ = ‖e z‖
variable {e d:Pad p} {g:AutC} {K:Amb}
lemma PadIso.inv (h:PadIso e d g):PadIso d e g⁻¹ :=
  fun z=>by simpa using (h (g⁻¹ z)).symm
lemma PadIso.padMap (h:PadIso e d g) (x):g (padMap e x)=padMap d x:=by
  rw [← padMap_eq (e:=g.trans d) h]
  exact g.apply_symm_apply _
lemma PadIso.map_padQ (h:PadIso e d g) :
    (padQ e).map g.toRingHom.toRatAlgHom=padQ d:=by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(h.padMap x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,padMap_mem e x,h.padMap x⟩
lemma Fixes.map_eq (hg:Fixes g K) :
    K.map g.toRingHom.toRatAlgHom=K:=by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change g x∈K
    rwa [hg x hx]
  · exact fun x hx=>⟨x,hx,hg x hx⟩
lemma PadIso.map_local (h:PadIso e d g) (hg:Fixes g K) :
    (K⊔padQ e).map g.toRingHom.toRatAlgHom=K⊔padQ d:=by
  rw [IntermediateField.map_sup,h.map_padQ,Fixes.map_eq hg]
lemma PadIso.green (h:PadIso e d g) (E:Geo) (P:Pt) :
    green E (.fin d) (E.auto g P)=green E (.fin e) P :=
  green_transport (K:=⊤) (fun _ _=>h _) (mem_defined.mpr ⟨trivial,trivial⟩)
lemma PadIso.rho (h:PadIso e d g) (E:Geo) (P:Pt) :
    E.rho (.fin d) (E.auto g P)=E.rho (.fin e) P :=
  rho_fin_transport _ _ (h _)
lemma toRep (K:Amb) [NumberField K] (e:Pad p) :
    ∃ d:Pad p,IsRep K d ∧ ∃ g:AutC,Fixes g K∧PadIso e d g:=by
  obtain ⟨d,hd,h⟩:=exists_rep K e
  exact ⟨d,hd,Pad.absTransport K e d h⟩
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
private lemma impossible_y (w:World) [Mist.Ultra w.v] (a b:ℤ) (t y:ℂ)
    (ht:2≤w.v t) (hy:y^2=(t^2)^3+a*t^2+b)
    (h:w.v (t^3 + -y)=w.v (t^3+y)):False:=by
  have h₁:(t^3+y)+(t^3 + -y)=2*t^3:=by ring
  have h₂:(t^3+y)*(t^3 + -y) = -(a*t^2+b):=by linear_combination -hy
  have htwo:(2:ℝ)⁻¹≤w.v 2:=by simpa using (w.v_nat_both 2 (by decide)).2.1
  have ha:=Mist.Ultra.na (v:=w.v) (t^3+y) (t^3+ -y)
  rw [h₁,map_mul,map_pow,h,max_self] at ha
  have hp:=Mist.Ultra.na (v:=w.v) ((a:ℂ)*t^2) (b:ℂ)
  rw [map_mul,map_pow] at hp
  have hn:1≤w.v t:=by linarith
  have hu:=hp.trans (max_le (mul_le_of_le_one_left (sq_nonneg _) (Mist.Ultra.int _ _))
    ((Mist.Ultra.int _ _).trans (one_le_pow₀ hn)))
  rw [←w.v.map_neg,←h₂,map_mul,h,←sq] at hu
  have v:=le_of_pow_le_pow_left₀ (by decide:2≠0) (w.v.nonneg _) hu
  have b:=((mul_le_mul_of_nonneg_right htwo (pow_nonneg (w.v.nonneg _) 3)).trans ha).trans v
  have x:4≤w.v t^2:=(by norm_num:(4:ℝ)≤2^2).trans (pow_le_pow_left₀ (by norm_num) ht 2)
  nlinarith [mul_le_mul_of_nonneg_right x (w.v.nonneg t)]
lemma exists_depth (E:Geo) {p:Nat.Primes} (e:Pad p) (n:ℕ) (hn:0<n) :
    ∃ P∈Defined E (padQ e),E.rho (.fin e) P=((p.val:ℝ)⁻¹)^n:=by
  let t:=(p.val:ℂ)⁻¹^n
  let w:=World.fin e
  have htv:w.v t=(p.val:ℝ)^n:=by rw [map_pow,map_inv₀,World.v_p,inv_inv]
  have ht:2≤w.v t:=by
    have:(2:ℝ)≤p.val:=by exact_mod_cast p.property.two_le
    rw [htv]
    exact this.trans (le_self_pow₀ (by linarith) hn.ne')
  have htfix (g:AutC):g t=t:=by simp [t]
  obtain ⟨P,hP,hx⟩:=E.T.x_surj (t^2)
  refine ⟨P, ?_, ?_⟩
  · have pt (g:AutC):E.auto g P=P∨E.auto g P = -P :=
      (E.T.x_eq_iff (by simpa) hP).mp (by rw [E.auto_x,hx,map_pow,htfix])
    have ha:P∈Algebraic E :=
      algebraic_of_finite_orbit (Set.toFinite {P,-P}) (fun g _=>pt g)
    have htalg:t∈alg:=alg.pow_mem (alg.inv_mem (alg.natCast_mem _)) n
    intro g hg
    rcases pt g with h|h
    · exact h
    have hy:=E.on hP
    rw [hx] at hy
    exfalso
    apply impossible_y w _ _ _ _ ht hy
    have hh:w.v (g (t^3+E.T.y P))=w.v (t^3+E.T.y P):=hg.pad_norm (alg_le_padAlg e
      (alg.add_mem (alg.pow_mem htalg 3) (mem_defined.mp ha).2))
    rw [map_add g,map_pow g t 3,htfix, ← E.auto_y,h,Theta.y_neg] at hh
    exact hh
  · rw [inv_pow, ← htv]
    have hr:=E.rho_x w hP
    rw [hx] at hr
    change E.rho w P=_
    have a:1≤w.v t:=by linarith
    rw [map_pow,max_eq_right (one_le_pow₀ a),←mul_pow] at hr
    rw [←one_div,eq_div_iff (zero_lt_one.trans_le a).ne']
    nlinarith [mul_nonneg (E.rho_nonneg w P) (w.v.nonneg t)]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits
open NumberField Module
variable {K:Amb} [NumberField K]
def archLift (σ:Arch K):AutC :=
  (embC_surjective K σ.toRatAlgHom).choose
lemma archLift_apply (σ:Arch K) (x:K):archLift σ x=σ x :=
  DFunLike.congr_fun (embC_surjective K σ.toRatAlgHom).choose_spec x
variable {X:Type*} {act:AutC→X→X} {f:X→ℂ}
def traceFn (act:AutC→X→X) (f:X→ℂ) (x:K):X→ℂ :=
  ∑ σ:Arch K,σ x•conjFn act (archLift σ) f
omit [NumberField K] in
lemma Covariant.conj_eq (hm:∀ g h x,act (g*h) x=act g (act h x))
    (hf:Covariant act K f) (g h:AutC) (he:∀ x:K,g x=h x) :
    conjFn act g f=conjFn act h f:=by
  have t:h⁻¹*g∈fixer K :=
    mem_fixer_iff.mpr (fun x hx=>(he ⟨x,hx⟩).symm)
  conv=>lhs;rw [← mul_inv_cancel_left h g]
  rw [conjFn_mul act hm,hf.conj t]
lemma Covariant.trace (hm:∀ g h x,act (g*h) x=act g (act h x))
    (hf:Covariant act K f) (x:K) :
    Covariant act ⊥ (traceFn act f x):=by
  refine covariant_iff_conj.mpr (fun g _ => ?_)
  let e:Arch K ≃ Arch K :=
    { toFun:=g.toRingHom.comp
      invFun:=g.symm.toRingHom.comp
      left_inv:=fun _=>RingHom.ext fun _=>g.symm_apply_apply _
      right_inv:=fun _=>RingHom.ext fun _=>g.apply_symm_apply _ }
  rw [traceFn,conjFn_sum]
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  rw [conjFn_smul, ← conjFn_mul act hm,
    hf.conj_eq hm _ (archLift (e σ)) (fun y=>by
      change g (archLift σ y)=_
      rw [archLift_apply,archLift_apply];rfl)]
  rfl
lemma Covariant.of_trace_mem (hm:∀ g h x,act (g*h) x=act g (act h x))
    (ho:∀ x,act 1 x=x)
    (hf:Covariant act K f) {S:Set K} (hS:Submodule.span ℚ S = ⊤)
    {V:Submodule ℂ (X→ℂ)}
    (h:∀ x∈S,traceFn act f x∈V) :
    f∈V:=by
  classical
  let σ₀:Arch K:=K.val.toRingHom
  let L:(Arch K→ℂ) →ₗ[ℂ] (X→ℂ) :=
    { toFun:=fun a => ∑ σ,a σ•conjFn act (archLift σ) f
      map_add':=by intros;simp [add_smul,Finset.sum_add_distrib]
      map_smul':=by intros;simp [smul_smul,Finset.smul_sum] }
  have t:⊤ ≤ V.comap L:=by
    let W:=(V.comap L).restrictScalars ℚ
    let φ:=(canonicalEmbedding K).toRatAlgHom.toLinearMap
    have hw:⊤ ≤ W.comap φ:=by
      rw [← hS,Submodule.span_le]
      exact fun x hx=>h x hx
    rw [← (canonicalEmbedding.latticeBasis K).span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [canonicalEmbedding.latticeBasis_apply]
    exact hw Submodule.mem_top
  have hz:=hf.conj_eq hm (archLift σ₀) 1 (fun y=>by rw [archLift_apply];rfl)
  rw [conjFn_one act ho] at hz
  have:=t (Submodule.mem_top (x:=(Pi.single σ₀ 1)))
  simpa [L,Pi.single_apply,hz] using this
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Function
open scoped Pointwise
namespace Sects
lemma avoid (E:Geo) (m d:ℕ) (s:Finset Pt) (P:Pt) (hp:P∉s)
    (hc:s.card+2 ≤ m^2*d) :
    ∃ f∈Sects E m d,f P≠0 ∧ ∀ Q∈s,f Q=0:=by
  let n:=m^2*d - (s.card+2)
  obtain ⟨X,hX⟩:=exists_ne P
  let R':(s ⊕ Fin n)→Pt:=Sum.elim Subtype.val (fun _=>X)
  let Y := ∑ i,R' i
  obtain ⟨A,hA,hA'⟩:=((eventually_cofinite_ne P).and
    (eventually_cofinite_ne (-Y-P))).exists
  let R:Option (Option (s ⊕ Fin n))→Pt
    | some (some i)=>R' i
    | some none=>A
    | none => -Y-A
  obtain ⟨f,hf,_,he⟩:=SplitS.exists_of_sum E m d R
    (by simp [n];omega) (by
      rw [Fintype.sum_option,Fintype.sum_option]
      change -Y-A+(A+Y)=0
      abel)
  refine ⟨f,hf,(he P).not.mpr ?_,fun Q hQ =>
    (he Q).mpr ⟨some (some (.inl ⟨Q,hQ⟩)),rfl⟩⟩
  rintro ⟨(_|(_| (i|i))),h⟩
  · exact hA' (by rw [← h];exact (sub_sub_cancel ..).symm)
  · exact hA h
  · exact hp (h ▸ i.property)
  · exact hX h
lemma free (E:Geo) (m d:ℕ) (h:2 ≤ m^2*d) (P) :
    ∃ f∈Sects E m d,f P≠0:=by
  obtain ⟨f,hf,hf',_⟩:=avoid E m d ∅ P (by simp) (by simpa)
  exact ⟨f,hf,hf'⟩
lemma avoid_two (E:Geo) (m d:ℕ) (s:Finset Pt) (P:Pt) (hp:P∉s)
    (hd:2 ≤ m^2*d) (hc:s.card+4≤2*(m^2*d)) :
    ∃ f∈Sects E m d, ∃ g∈Sects E m d,(f*g) P=1 ∧ ∀ Q∈s,(f*g) Q=0:=by
  classical
  obtain ⟨t,ht,hc'⟩:=Finset.exists_subset_card_eq (Nat.div_le_self s.card 2)
  obtain ⟨f,hf,hf',hfz⟩:=avoid E m d t P (fun h=>hp (ht h)) (by omega)
  obtain ⟨g,hg,hg',hgz⟩:=avoid E m d (s \ t) P (fun h=>hp (Finset.mem_sdiff.mp h).1)
    (by rw [Finset.card_sdiff_of_subset ht];omega)
  refine ⟨_,Submodule.smul_mem _ (f P)⁻¹ hf,_,Submodule.smul_mem _ (g P)⁻¹ hg,
    by simp [hf',hg'],?_⟩
  intro Q hQ
  by_cases h:Q∈t
  · simp [hfz Q h]
  · simp [hgz Q (Finset.mem_sdiff.mpr ⟨hQ,h⟩)]
variable {E:Geo} {m d n:ℕ} {s t f:Pt→ℂ}
lemma pencil_pair (hs:s∈Sects E m d) (ht:t∈Sects E m d)
    (cover:∀ P,s P≠0∨t P≠0)
    (hd:0 < m^2*d) (hn:d<n) (hf:f∈Sects E m (d+n)) :
    ∃ a∈Sects E m n, ∃ b∈Sects E m n,f=s*a+t*b:=by
  have lt:((m^2*d:ℕ):ℤ)<(m^2*n:ℕ):=by
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hn (Nat.pos_of_mul_pos_right hd)
  obtain ⟨A,B,hA,hB,h⟩:=Theta.pencil_trick (mem_Sects.mp hs) (mem_Sects.mp ht)
    (fun x=>by simpa using cover (pr x)) (by exact_mod_cast hd)
    lt.le (w:=0) (fun h=>(lt.ne h.symm).elim)
    ((mem_Sects.mp hf).adjust (by rw [mul_add,Nat.cast_add]) (zero_add _).symm)
  refine ⟨_,Sects_lowerS hA,_,Sects_lowerS hB,raiseS_injective E m (d+n) ?_⟩
  rw [map_add,raiseS_mul,raiseS_mul,raiseS_lowerS hA,raiseS_lowerS hB]
  exact funext h
lemma pencil (V:Submodule ℂ (Pt→ℂ)) (hV:V≤Sects E m d)
    (cover:∀ P, ∃ f∈V,f P≠0)
    (hd:0 < m^2*d) (hn:d<n) :
    V*Sects E m n=Sects E m (d+n):=by
  apply le_antisymm
  · exact Submodule.mul_le.mpr fun _ hs _ ha=>mul (hV hs) ha
  obtain ⟨s,hs,hs'⟩:=cover 0
  have:Finite {P | s P=0} :=
    (finite_zeros (hV hs) (ne_of_apply_ne (· 0) hs')).to_subtype
  obtain ⟨t,ht,ht'⟩:=Module.Dual.exists_forall_mem_ne_zero_of_forall_exists V
    (fun P:{P | s P=0}=>LinearMap.proj P.val) (fun P=>cover P)
  intro f hf
  obtain ⟨a,ha,b,hb,rfl⟩:=pencil_pair (hV hs) (hV ht)
    (fun P=>or_iff_not_imp_left.mpr (fun h=>ht' ⟨P,not_not.mp h⟩)) hd hn hf
  exact Submodule.add_mem _ (Submodule.mul_mem_mul hs ha) (Submodule.mul_mem_mul ht hb)
lemma pencil_span (S T:Set (Pt→ℂ)) (hS:∀ f∈S,f∈Sects E m d)
    (cover:∀ P, ∃ f∈S,f P≠0)
    (hT:Submodule.span ℂ T=Sects E m n)
    (hd:0 < m^2*d) (hn:d<n) :
    Submodule.span ℂ (S*T)=Sects E m (d+n):=by
  rw [← Submodule.span_mul_span,hT]
  refine pencil _ (Submodule.span_le.mpr (fun f=>hS f)) ?_ hd hn
  intro P
  obtain ⟨f,hf,hf'⟩:=cover P
  exact ⟨f,Submodule.subset_span hf,hf'⟩
lemma free_of_span {S:Set (Pt→ℂ)}
    (hS:Submodule.span ℂ S=Sects E m d)
    (hd:2 ≤ m^2*d) (P):∃ f∈S,f P≠0:=by
  by_contra! h
  have h':Sects E m d≤LinearMap.ker (LinearMap.proj P):=by
    rw [← hS]
    exact Submodule.span_le.mpr (fun f=>h f)
  obtain ⟨f,hf,hf'⟩:=free E m d hd P
  exact hf' (h' hf)
end Sects
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open scoped Pointwise
open Function
variable {E:Geo} {m d:ℕ}
lemma eval_pairs_span {S:Set (Pt→ℂ)}
    (hS:Submodule.span ℂ S=Sects E m d)
    (hd:2 ≤ m^2*d) {ι:Type*} [Fintype ι]
    (P:ι→Pt) (hinj:Injective P)
    (hc:Fintype.card ι+3≤2*(m^2*d)) :
    Submodule.span ℂ ((fun f=>f ∘ P) '' (S*S)) = ⊤ := by
  classical
  let ev:(Pt→ℂ) →ₗ[ℂ] (ι→ℂ) :=
    { toFun:=fun f=>f ∘ P
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
  change Submodule.span ℂ (ev '' _)=_
  rw [← Submodule.map_span, ← Submodule.span_mul_span,hS]
  apply top_unique
  rw [← (Pi.basisFun ℂ ι).span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  let s:=(Finset.univ.erase i).image P
  have hp:P i∉s:=by simp [s,hinj.eq_iff]
  have hs:s.card+4≤2*(m^2*d):=by
    simp only [s,Finset.card_image_of_injective _ hinj,Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ]
    have:=Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  obtain ⟨f,hf,g,hg,he,hz⟩:=Sects.avoid_two E m d s _ hp hd hs
  refine ⟨_,Submodule.mul_mem_mul hf hg,?_⟩
  rw [Pi.basisFun_apply]
  funext j
  change (f*g) (P j)=_
  rw [Pi.single_apply]
  split
  · subst j;exact he
  · rename_i ne
    exact hz _ (Finset.mem_image_of_mem _ (by simp [ne]))
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Function Module
variable {E:Geo} (T:Twist E) (K:Amb) [NumberField K] (X:Pt)
lemma orbit_span (hX:X∈Algebraic E)
    (S:Set (Pt→ℂ))
    (hS:Submodule.span ℂ ((fun f=>fun Q:T.orbit K X=>f Q.val) '' S) = ⊤)
    (hcov:∀ f∈S, ∀ g,Fixes g K→f (T.twist g X)=g (f X))
    (U:Set K) (hU:Submodule.span ℚ U = ⊤) :
    Submodule.span ℚ {y:T.field K X | ∃ f∈S, ∃ x∈U,y.val=f X*x.val} = ⊤ := by
  let O:=T.orbit K X
  let:Fintype O:=(T.finite_orbit K hX).fintype
  obtain ⟨b,hb⟩:=exists_basis_subset (finBasis ℂ (O→ℂ)) hS
  choose f hf he using hb
  obtain ⟨a,ha⟩:=exists_basis_subset (finBasis ℚ K) hU
  let L:=T.field K X
  have:NumberField L:=T.numberField_field K hX
  have mem (i):f i X∈L:=by
    refine mem_iff_fixed.mpr fun g hg => ?_
    have h:=(T.fixes_field_iff hX).mp hg
    rw [← hcov _ (hf i) g h.1,h.2]
  let I:=Fin (finrank ℂ (O→ℂ))
  let J:=Fin (finrank ℚ K)
  let v (p:I×J):L:=⟨_,L.mul_mem (mem p.1) (T.le_field K X (a p.2).property)⟩
  have li:LinearIndependent ℚ v:=by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let d (i:I) := ∑ j:J,c (i,j)•a j
    have eq : ∑ i,(d i).val*f i X=0:=by
      have eh:=congrArg L.val hc
      rw [map_sum,map_zero,Fintype.sum_prod_type] at eh
      rw [← eh]
      refine Finset.sum_congr rfl fun i _ => ?_
      change K.val (∑ _,_)*_=_
      rw [map_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_rat_smul,map_rat_smul,smul_mul_assoc,mul_comm (K.val _)]
      rfl
    have vec : ∑ i,(d i).val•b i=0:=by
      funext P
      obtain ⟨g,hg,hP⟩:=T.mem_orbit.mp P.property
      have eg:=congrArg g eq
      rw [map_sum,map_zero] at eg
      rw [Finset.sum_apply,Pi.zero_apply, ← eg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply,smul_eq_mul, ← he,map_mul,hg _ (d i).property,
        ← hcov _ (hf i) g hg,hP]
    rintro ⟨i,j⟩
    have hz:d i=0 :=
      Subtype.ext (Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun i=>(d i).val) vec i)
    exact Fintype.linearIndependent_iff.mp a.linearIndependent (fun j=>c (i,j)) hz j
  have hv:Submodule.span ℚ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card li,Fintype.card_prod]
    dsimp only [I,J,L]
    rw [Fintype.card_fin,Fintype.card_fin,T.finrank_field K hX,
      finrank_fintype_fun_eq_card]
    change _=O.ncard*_
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  refine top_unique (hv.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨_,hf i,_,ha j,rfl⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real Module
open scoped Pointwise
variable {E:Geo} (T:Twist E) (K:Amb) [NumberField K]
lemma orbit_discr_eval (X:Pt) (hX:X∈Algebraic E)
    [NumberField (T.field K X)]
    (S:Set (Pt→ℂ))
    (hS:Submodule.span ℂ ((fun f=>fun Q:T.orbit K X=>f Q.val) '' S) = ⊤)
    (hcov:∀ f∈S, ∀ g,Fixes g K→f (T.twist g X)=g (f X))
    {B:World→ℝ} (hB:WFinite B)
    (hb:∀ f∈S, ∀ w:World,w.v (f X)≤exp (B w)) :
    rdLog (T.field K X) ≤
      2*(asum B+(adelicCost K+1)+log (finrank ℚ (T.field K X))):=by
  rw [← asum_winf (adelicCost K+1), ← asum_add]
  apply discr_bound _ _ (hB.add (.winf _))
  apply top_unique
  rw [← orbit_span T K X hX S hS hcov _ (small_span K)]
  apply Submodule.span_mono
  rintro y ⟨f,hf,x,hx,e⟩ w
  rw [e,map_mul,exp_add]
  refine mul_le_mul (hb f hf w) ?_ (w.v.nonneg _) (exp_pos _).le
  have h:=hx (place K w)
  cases w <;> exact h
lemma section_discr (X:Pt) (hX:X∈Algebraic E)
    [NumberField (T.field K X)]
    (φ:Pt→Pt) (hi:Function.Injective φ) (hφ:φ X∈Algebraic E)
    {S:Set (Pt→ℂ)} {m d:ℕ}
    (hS:Submodule.span ℂ S=Sects E m d)
    (hd:3 ≤ m^2*d) (hc:(T.orbit K X).ncard ≤ m^2*d)
    (hcov:∀ f∈S, ∀ g,Fixes g K→f (φ (T.twist g X))=g (f (φ X)))
    {H:ℝ}
    (hb:∀ f∈S, ∀ w,feeS E m d w f (φ X)≤exp (winf H w)) :
    rdLog (T.field K X) ≤
      2*(2*(H+m^2*d*height E (φ X))+(adelicCost K+1) +
        log (finrank ℚ (T.field K X))):=by
  let B w:=winf H w - d*log (green E w (m•φ X))
  have hB:WFinite B :=
    (.sub (.winf _) ((WFinite.log_green ((Algebraic E).nsmul_mem hφ m)).const_mul _))
  have hs:asum B=H+m^2*d*height E (φ X):=by
    unfold B
    rw [asum_sub,asum_winf,asum_const_mul, ← neg_neg (asum _)]
    change H - d * -height E (m•φ X)=_
    rw [height_nsmul m hφ];ring
  rw [← hs,two_mul (asum B), ← asum_add]
  refine orbit_discr_eval T K X hX ((fun f=>f ∘ φ) '' (S*S)) ?_ ?_ (hB.add hB) ?_
  · let:=(T.finite_orbit K hX).fintype
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at hc
    rw [Set.image_image]
    exact eval_pairs_span (ι:=T.orbit K X) hS (by omega) (φ ∘ Subtype.val)
      (hi.comp Subtype.val_injective) (by omega)
  · rintro _ ⟨_,⟨a,ha,b,hb',rfl⟩,rfl⟩ g hg
    simp only [Function.comp_apply,Pi.mul_apply,map_mul,hcov a ha g hg,hcov b hb' g hg]
  · rintro _ ⟨_,⟨a,ha,b,hb',rfl⟩,rfl⟩ w
    have le (f) (hf:f∈S):w.v (f (φ X))≤exp (B w):=by
      unfold B
      rw [exp_sub,exp_nat_mul,exp_log (green_pos ..), ←feeS_le_iff]
      exact hb f hf w
    simp only [Function.comp_apply,Pi.mul_apply,map_mul,exp_add]
    exact mul_le_mul (le a ha) (le b hb') (w.v.nonneg _) (exp_pos _).le
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
variable (E:Geo) {m:ℕ}
def eigCover (t:Grid m) (x:Z):=E.T.psi (m•x) t.up/E.T.lead t.up
def eigS (t:Grid m):=lowerS E m 1 (eigCover E t)
lemma eigCover_sec (t:Grid m):E.T.Sec (m^2*1:ℕ) 0 (eigCover E t):=by
  have hz:pr 0=pr (m•t.up):=by simp [t.val_killed]
  push_cast
  refine ((((E.T.sec_psi t.up).pull_nat m).relabel hz).div_const (E.T.lead t.up)).congr
    fun x => ?_
  rw [E.T.psi_swap,phase.nsmul_right,zero_sub,phase.neg_left,phase.nsmul_left,eigCover]
  field_simp [phase.ne_zero] <;> ring
lemma Sects_eigS (t:Grid m):eigS E t∈Sects E m 1 :=
  Sects_lowerS (eigCover_sec E t)
lemma eigS_pr (t:Grid m) (x) :
    eigS E t (pr x) =
      E.T.psi (m•x) t.up/E.T.lead t.up/E.T.lead (m•x):=by
  rw [eigS,lowerS_pr (eigCover_sec E t),eigCover,pow_one]
lemma eigS_zero (t:Grid m) (P) :
    eigS E t P=0↔t.val+m•P=0:=by
  obtain ⟨x,rfl⟩:=pr_surjective P
  simp [eigS_pr,div_eq_zero_iff]
lemma eigS_add (t s:Grid m) (P) :
    eigS E t (s.val+P)=eigS E t P*Grid.chi m t s:=by
  obtain ⟨x,rfl⟩:=pr_surjective P
  have hz:pr (m•s.up)=0:=by simp [s.val_killed]
  rw [← Grid.pr_up,← map_add,eigS_pr,eigS_pr,smul_add,
    E.T.psi_period_left hz,E.T.lead_period hz,Grid.chi_def,pow_mul,phase.nsmul_left]
  field_simp [phase.ne_zero] <;> ring
private lemma map_psi_lead {g} (m:ℕ) (x z:E.Match g) (hz:E.point (m•z)=0) :
    g (E.T.psi (E.first (m•x)) (E.first z)/E.T.lead (E.first z) /
      E.T.lead (E.first (m•x))) =
      E.T.psi (E.second (m•x)) (E.second z)/E.T.lead (E.second z) /
        E.T.lead (E.second (m•x)):=by
  have hp:E.polar g z (m•x) =
      g (phase (E.first z) (E.first (m•x)))/phase (E.second z) (E.second (m•x)):=by
    rw [Bichar.nsmul_right, ← Bichar.nsmul_left]
    change E.cross (m•z) x=_
    rw [E.cross_symm,E.cross_period _ hz]
    simp only [map_nsmul,phase.nsmul_left,phase.nsmul_right]
  rw [Theta.psi,Theta.psi,phase_swap (E.first _),phase_swap (E.second _),
    ← map_add,← map_add,map_div₀,map_div₀,map_mul,map_inv₀,E.sigma_ratio,
    E.lead_ratio,E.lead_ratio,E.ratio_add,hp]
  field_simp [phase.ne_zero] <;> ring
lemma map_eigS (g:AutC) {t s:Grid m} (h:E.auto g t=s.val) (P) :
    g (eigS E t P)=eigS E s (E.auto g P):=by
  let z:E.Match g:=⟨(t.up,s.up),by change E.auto g (pr _)=pr _;simpa⟩
  let x:E.Match g:=⟨(P.up,(E.auto g P).up),by change E.auto g (pr _)=pr _;simp⟩
  have hz:E.point (m•z)=0:=by
    rw [map_nsmul]
    change m•pr t.up=0
    simp [t.val_killed]
  have e:=map_psi_lead E m x z hz
  rw [map_nsmul,map_nsmul] at e
  simpa only [eigS,lowerS_apply,eigCover,pow_one] using! e
variable (m) [NeZero m]
lemma eigS_independent:LinearIndependent ℂ (eigS E (m:=m)):=by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha t
  obtain ⟨X,hX⟩:=exists_ne (-t.val)
  let P:=DivisibleBy.div X m
  have hp:eigS E t P≠0:=by
    rw [Ne,eigS_zero,DivisibleBy.div_cancel X (NeZero.ne _),add_comm]
    exact fun h=>hX (eq_neg_of_add_eq_zero_left h)
  have e : ∑ z,(a z*eigS E z P) * ∑ s,Grid.chi m z s*Grid.chi m s t=0:=by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have h:=congrFun ha (s.val+P)
    simp only [Finset.sum_apply,Pi.smul_apply,eigS_add,smul_eq_mul,← mul_assoc] at h
    rw [h];exact zero_mul _
  simpa [(Grid.perfect m).orthogonal,hp] using e
lemma span_eigS:Submodule.span ℂ (Set.range (eigS E (m:=m)))=Sects E m 1:=by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨t,rfl⟩
    exact Sects_eigS E t
  · rw [finrank_Sects E m 1 (by have:=Nat.pos_of_neZero m;positivity),finrank_span_eq_card (eigS_independent ..),
      Grid.card,mul_one]
variable {E m}
lemma Sects.add_grid {f} (hf:f∈Sects E m 1) (s:Grid m) :
    (fun P=>f (s.val+P))∈Sects E m 1:=by
  rw [← span_eigS] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t,rfl⟩:=hf
    rw [show (fun P=>eigS E t (s.val+P))=Grid.chi m t s•eigS E t from
      funext fun P=>(eigS_add ..).trans (mul_comm ..)]
    exact Submodule.smul_mem _ _ (Sects_eigS ..)
  | zero=>exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2=>exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h=>exact Submodule.smul_mem _ _ h
variable (E)
lemma feeS_eigS (w) (t:Grid m) (P) :
    feeS E m 1 w (eigS E t) P =
      E.delta w (m•P+t.val)/green E w t.val:=by
  obtain ⟨x,rfl⟩:=pr_surjective P
  have ht:IsOfFinAddOrder t.val :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,Nat.pos_of_neZero _,t.val_killed⟩
  rw [feeS,eigS_pr,map_div₀,map_div₀,E.v_psi,v_lead,v_lead,Grid.pr_up,map_nsmul,add_comm t.val,E.logN_add_tors w _ ht,E.logN_tors w ht,Real.exp_zero,mul_one,pow_one]
  have hu:=green_pos E w (m•pr x)
  have hv:=green_pos E w t.val
  field_simp
lemma green_grid_bound (w) (t:Grid m) :
    w.v m≤w.loss (m^2)*E.slack w*green E w t.val:=by
  have hm:1≤(m:ℝ):=by exact_mod_cast Nat.pos_of_neZero m
  rcases eq_or_ne t.val 0 with h|h
  · rw [h,green_zero]
    cases w <;> first
    | (rw [World.inf_nat,World.loss_inf,mul_one];exact le_trans (le_self_pow₀ hm (by decide:2≠0)) (le_mul_of_one_le_right (sq_nonneg _) (E.one_le_slack _)))
    | (rw [World.loss_fin,one_mul,mul_one];exact (Mist.Ultra.nat _ _).trans (E.one_le_slack _))
  rw [green_of_ne _ _ h]
  cases w with
  | inf g =>
    rw [World.inf_nat,World.loss_inf,sq,mul_assoc,mul_assoc]
    have u:=E.rho_grid (.inf g) (Nat.pos_of_neZero m) t.property h
    exact le_mul_of_one_le_right (zero_le_one.trans hm) (u.trans (mul_le_mul_of_nonneg_left
      (E.delta_compare _ _).2 (zero_le_one.trans hm)))
  | fin e =>
    by_contra hn
    rw [World.loss_fin,one_mul] at hn
    have lo:=(E.delta_compare (.fin e) t.val).2.trans_lt (lt_of_not_ge hn)
    have lt:=(pow_le_of_le_one (E.rho_nonneg ..) (E.rho_le_one ..) (by decide:4≠0)).trans_lt lo
    have t':=E.rho_exact (.fin e) m lt
    rw [t.val_killed,Model.rho_zero] at t'
    exact (mul_pos ((E.rho_nonneg ..).trans_lt lo) (E.rho_pos _ h)).ne t'
lemma feeS_eigS_bound (w) (t:Grid m) (P) :
    feeS E m 1 w ((m:ℂ)•eigS E t) P≤w.loss (m^2)*E.slack w^2:=by
  rw [feeS_smul,feeS_eigS]
  have hg:=green_pos E w t.val
  have hs:=zero_le_one.trans (E.one_le_slack w)
  have hn:0≤w.loss (m^2):=by cases w <;> simp <;> positivity
  apply le_trans (mul_le_mul_of_nonneg_right (green_grid_bound E w t)
    (div_nonneg (E.delta_nonneg ..) hg.le))
  rw [mul_assoc,mul_div_cancel₀ _ hg.ne',sq (E.slack w),←mul_assoc]
  exact mul_le_mul_of_nonneg_left (E.delta_le ..) (mul_nonneg hn hs)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real
variable {ι:Type*} [Fintype ι]
  {E:Geo} {m d:ℕ} {f:Pt→ℂ} {R:ι→Pt}
lemma SplitS.sum_height_le (h:SplitS E m d f R)
    (ha:Covariant (fun g=>E.auto g) alg f)
    {B:World→ℝ} (hB:WFinite B)
    (hb:∀ w P,feeS E m d w f P≤exp (B w)) :
    ∑ i,height E (R i)≤asum B:=by
  obtain ⟨C,hC,hs,hf⟩:=h.balance ha
  let L:=fun w=>2*log (E.slack w)+winf (log (Fintype.card ι+1)) w
  have hL:WFinite L:=((WFinite.log_slack E).const_mul 2).add (.winf _)
  have eL (w):exp (L w)=E.slack w^2*w.loss (Fintype.card ι+1):=by
    dsimp only [L]
    rw [exp_add,two_mul,exp_add,exp_log (by exact zero_lt_one.trans_le (E.one_le_slack _)),←sq]
    congr 1
    cases w
    · exact exp_log (by positivity)
    · exact exp_zero
  have amp (k:ℕ) [NeZero k] :
      (k:ℝ)^2*asum C≤k^2*asum B+Fintype.card ι*asum L:=by
    obtain ⟨D,hD,hsD,hd⟩:=delta_distribution E k
    have ampw (w) :
        (k:ℝ)^2*C w≤k^2*B w+Fintype.card ι*(L w+D w):=by
      obtain ⟨X,hX⟩:=E.avoid_points w (fun i=>k•R i)
      let P:=DivisibleBy.div X k
      have hδ (i) :
          exp (-(L w+D w)) ≤ ∏ t:Grid k,E.delta w (P - t.val - R i):=by
        have hp:k•P=X:=DivisibleBy.div_cancel X (NeZero.ne _)
        have lo:=hX i
        rw [← hp, ← smul_sub,hd, ← eL] at lo
        rw [show (fun t:Grid k=>E.delta w (P - t.val - R i)) =
            (fun t=>E.delta w (P - R i - t.val)) from
          funext fun t=>congrArg _ (by abel)]
        rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),exp_add]
        convert lo using 1
        ring
      have hprod :
          (∏ _t:Grid k,exp (C w)) * ∏ _i:ι,exp (-(L w+D w)) ≤
            ∏ _t:Grid k,exp (B w):=by
        refine (mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _=>(exp_pos _).le) (fun i _=>hδ i))
          (Finset.prod_nonneg (fun _ _=>(exp_pos _).le))).trans ?_
        rw [Finset.prod_comm (f:=fun i (t:Grid k)=>E.delta w (P-t.val-R i)),
          ← Finset.prod_mul_distrib]
        simp_rw [← hf]
        exact Finset.prod_le_prod₀ (fun _ _=>feeS_nonneg ..) (fun _ _=>hb ..)
      simp only [← exp_sum, ← exp_add,exp_le_exp,Finset.sum_const,Finset.card_univ,
        Grid.card,nsmul_eq_mul,Nat.cast_pow] at hprod
      linarith
    have a:=asum_mono (hC.const_mul _) ((hB.const_mul _).add ((hL.add hD).const_mul _)) ampw
    rwa [asum_add,asum_const_mul,asum_const_mul,asum_const_mul,asum_add,hsD,add_zero] at a
  rw [← hs]
  by_contra! hn
  obtain ⟨n,hn'⟩:=exists_nat_gt ((Fintype.card ι*asum L)/(asum C - asum B))
  have he:(n:ℝ)≤((n+1:ℕ):ℝ)^2:=by push_cast;nlinarith
  have:=(div_lt_iff₀ (sub_pos.mpr hn)).mp (hn'.trans_le he)
  linarith [amp (n+1)]
lemma SplitS.sum_height_le_arch (h:SplitS E m d f R)
    {K:Amb} [NumberField K] (hK:Covariant (fun g=>E.auto g) K f)
    {H:ℝ}
    (hfin:∀ (p:Nat.Primes) (e:Pad p) P,feeS E m d (.fin e) f P≤1)
    (hinf:∀ g P,feeS E m d (.inf g) f P≤exp H) :
    ∑ i,height E (R i)≤H:=by
  rw [← asum_winf H]
  refine h.sum_height_le (fun g hg=>hK g (hg.mono (le_alg K))) (.winf _) ?_
  rintro (g|e) P
  · exact hinf g P
  · exact (hfin _ e P).trans_eq exp_zero.symm
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
variable (E:Geo) (m d:ℕ)
def monS (i:Weight (m^2*d)):=lowerS E m d (E.T.mon (m^2*d) i.val)
lemma Sects_monS (i):monS E m d i∈Sects E m d :=
  Sects_lowerS (E.T.sec_mon i.property)
lemma covariant_monS (K) (i) :
    Covariant (fun g=>E.auto g) K (monS E m d i):=by
  intro g _ P
  let x:E.Match g:=⟨(P.up,(E.auto g P).up),by
    change E.auto g (pr _)=pr _
    simp⟩
  change E.T.mon (m^2*d) i.val (E.second x)/E.T.lead (m•E.second x)^d =
    g (E.T.mon (m^2*d) i.val (E.first x)/E.T.lead (m•E.first x)^d)
  rw [map_div₀,E.mon_ratio,map_pow, ← map_nsmul, ← map_nsmul,E.lead_ratio,E.ratio_nsmul]
  rw [pow_mul]
  rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (E.ratio_ne x)))]
lemma feeS_monS (w i P) :
    feeS E m d w (monS E m d i) P≤E.slack w^(2*(m^2*d)):=by
  obtain ⟨x,rfl⟩:=pr_surjective P
  rw [feeS_pr,monS,raiseS_lowerS (E.T.sec_mon i.property),
    div_le_iff₀ (E.weight_pos ..)]
  exact E.mon_bound w i.property x
variable {E m d}
lemma Sects.expansion {f} (hf:f∈Sects E m d) :
    ∃ c:Weight (m^2*d)→ℂ,f = ∑ i,c i•monS E m d i:=by
  obtain ⟨c,h⟩:=(mem_Sects.mp hf).expansion
  refine ⟨c,raiseS_injective E m d ?_⟩
  funext x
  rw [h,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,monS,raiseS_lowerS (E.T.sec_mon i.property)]
  rfl
lemma Sects.conj {f} (hf:f∈Sects E m d) (g) :
    conjFn (fun a=>E.auto a) g f∈Sects E m d:=by
  obtain ⟨c,rfl⟩:=Sects.expansion hf
  rw [conjFn_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [conjFn_smul,(covariant_monS E m d ⊥ i).conj (fixes_bot g)]
  exact Submodule.smul_mem _ _ (Sects_monS ..)
variable (E m d)
lemma span_monS :
    Submodule.span ℂ (Set.range (monS E m d))=Sects E m d:=by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Sects_monS ..
  · intro f hf
    obtain ⟨c,rfl⟩:=Sects.expansion hf
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
lemma cheap_span_Sects :
    ∃ C:ℝ,0≤C ∧ ∀ d:ℕ,
      Submodule.span ℂ {f | f∈Sects E 1 d ∧
        Covariant (fun g=>E.auto g) ⊥ f ∧
        (∀ (p:Nat.Primes) (e:Pad p) P,feeS E 1 d (.fin e) f P≤1) ∧
        (∀ g P,feeS E 1 d (.inf g) f P≤Real.exp (C*d))} =
      Sects E 1 d:=by
  obtain ⟨a,ha,hclr⟩:=clear_slack E
  let B:=(a:ℝ)*max 2 (E.Cgeo:ℝ)
  have hB:1≤B:=by exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast ha) ((by norm_num:(1:ℝ)≤2).trans (le_max_left _ _))
  refine ⟨2*Real.log B,by exact mul_nonneg (by norm_num) (Real.log_nonneg hB),fun d => ?_⟩
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h=>h.1
  conv=>lhs;rw [← span_monS]
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have hb (w P):feeS E 1 d w ((a:ℂ)^(2*d)•monS E 1 d i) P ≤
      (w.v a*E.slack w)^(2*d):=by
    rw [feeS_smul,map_pow,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (w.v.nonneg _) _)
    simpa using feeS_monS E 1 d w i P
  have ne:(a:ℂ)^(2*d)≠0:=pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne')
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ ne]
  refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Sects_monS ..), ?_, ?_, ?_⟩
  · intro g hg x
    rw [Pi.smul_apply,Pi.smul_apply,covariant_monS E 1 d ⊥ i g hg]
    simp
  · intro p e P
    exact (hb _ _).trans (pow_le_one₀ (by exact mul_nonneg ((World.fin e).v.nonneg _) (zero_le_one.trans (E.one_le_slack _))) (hclr p e))
  · intro g P
    refine (hb _ _).trans (le_of_eq ?_)
    rw [World.inf_nat,E.slack_inf]
    change B^_=_
    rw [show 2*Real.log B*d=((2*d:ℕ):ℝ)*Real.log B by push_cast;ring,
      Real.exp_nat_mul,Real.exp_log (by exact zero_lt_one.trans_le hB)]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
variable {E:Geo} {T:Twist E} {m:ℕ} {f:Pt→ℂ}
lemma Twist.Killed.nsmul_twist (h:T.Killed m) (g P) :
    m•T.twist g P=E.auto g (m•P):=by
  rw [Twist.twist,smul_add,h,add_zero,map_nsmul]
lemma Sects.conj_twist [NeZero m] (hf:f∈Sects E m 1) (h:T.Killed m) (g) :
    conjFn T.twist g f∈Sects E m 1:=by
  let t:Grid m:=⟨T.coc g⁻¹,h g⁻¹⟩
  rw [show conjFn T.twist g f=conjFn (fun σ=>E.auto σ) g (fun P=>f (t.val+P)) from
    funext fun P=>congrArg (g ∘ f) (add_comm ..)]
  exact Sects.conj (Sects.add_grid hf _) _
lemma covariant_untwist {K} (h:T.Defined K 0) :
    Covariant T.twist K f↔Covariant (fun g=>E.auto g) K f :=
  forall_congr' fun g=>forall_congr' fun hg=>forall_congr' fun P=>by
    simp [Twist.twist,T.defined_zero.mp h g hg]
lemma Covariant.untwist (hf:Covariant T.twist ⊥ f) :
    Covariant (fun g=>E.auto g) alg f :=
  (covariant_untwist T.defined_zero_alg).mp (fun g _=>hf g (fixes_bot g))
lemma feeS_conj_twist (h:T.Killed m) (w g f P) :
    feeS E m 1 w (conjFn T.twist g f) (T.twist g P) =
      feeS E m 1 (wact w g) f P:=by
  rw [feeS,conjFn,T.twist_inv_twist,h.nsmul_twist,feeS,v_wact,green_wact]
lemma Covariant.fee_twist {w w':World} (hf:Covariant T.twist ⊥ f)
    (h:T.Killed m) (g P) (he:∀ x,w'.v (g x)=w.v x) :
    feeS E m 1 w' f (T.twist g P)=feeS E m 1 w f P:=by
  rw [feeS,hf g (fixes_bot g),h.nsmul_twist,he,feeS,
    green_transport (K:=⊤) (fun x _=>he x) (mem_defined.mpr ⟨trivial,trivial⟩)]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real Module
variable {E:Geo}
structure SmallS (T:Twist E) (m:ℕ) (H:ℝ) (f:Pt→ℂ):Prop where
  mem:f∈Sects E m 1
  cov:Covariant T.twist ⊥ f
  fee (w:World) (P):feeS E m 1 w f P≤exp (winf H w)
def SmallSpan (T:Twist E) (m:ℕ) (H:ℝ):Prop :=
  Submodule.span ℂ {f | SmallS T m H f}=Sects E m 1
variable {T:Twist E} {m:ℕ} {H:ℝ} {f:Pt→ℂ}
lemma SmallS.fin {p} (h:SmallS T m H f) (e:Pad p) (P) :
    feeS E m 1 (.fin e) f P≤1 :=
  (h.fee _ _).trans_eq exp_zero
lemma SmallS.arch (h:SmallS T m H f) (g P) :
    feeS E m 1 (.inf g) f P≤exp H :=
  h.fee _ _
variable {K:Amb} [NumberField K] [NeZero m]
private lemma mem_span_smallS_of_trace (hk:T.Killed m) (hf:f∈Sects E m 1)
    (hv:Covariant T.twist K f)
    {B:ℝ} (hb:∀ w P,feeS E m 1 w f P≤exp (winf B w))
    (hH:log (finrank ℚ K)+(adelicCost K+1)+B≤H) :
    f∈Submodule.span ℂ {f | SmallS T m H f}:=by
  refine hv.of_trace_mem T.twist_mul T.twist_one (small_span K) (fun x hx =>
    Submodule.subset_span ⟨?_,hv.trace T.twist_mul x,fun w P => ?_⟩)
  · exact Submodule.sum_mem _ (fun _ _=>Submodule.smul_mem _ _ (Sects.conj_twist hf hk _))
  rw [traceFn]
  let A:=adelicCost K+1
  refine (feeS_sum E m 1 w _ _ P (mul_nonneg (exp_pos (winf A w)).le
    (exp_pos (winf B w)).le) ?_).trans ?_
  · intro σ _
    rw [feeS_smul, ← archLift_apply, ← v_wact]
    refine mul_le_mul ?_ ?_ (feeS_nonneg ..) (exp_pos _).le
    · have v:=hx (place K (wact w (archLift σ)))
      cases w <;> exact v
    · have eq:winf B w=winf B (wact w (archLift σ)):=by cases w <;> rfl
      rw [← T.twist_twist_inv (archLift σ) P,feeS_conj_twist hk,eq]
      exact hb ..
  · cases w with
    | inf =>
      rw [World.loss_inf,Finset.card_univ,NumberField.Embeddings.card]
      change _*(exp A*exp B)≤exp H
      exact (mul_le_mul_of_nonneg_right (le_exp_log _) (by positivity)).trans (by
        rw [← mul_assoc, ← exp_add, ← exp_add]
        exact exp_le_exp.mpr hH)
    | fin=>simp [winf,wbase]
lemma smallSpan_of_split_field (E:Geo) :
    ∃ C:ℝ, ∀ (T:Twist E) (m:ℕ) [NeZero m],T.Killed m →
      ∀ (K:Amb) [NumberField K],T.Defined K 0 → grid m≤Defined E K →
      ∀ {H:ℝ},log (finrank ℚ K)+adelicCost K+C+2*log m≤H →
        SmallSpan T m H:=by
  obtain ⟨a,ha,hclr⟩:=clear_slack E
  let c:=2*log a+2*log (max 2 (E.Cgeo:ℝ))
  refine ⟨1+c,fun T m _ hk K _ hK hg H hH => ?_⟩
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ hf=>hf.mem
  rw [← span_eigS,Submodule.span_le]
  rintro _ ⟨t,rfl⟩
  have ha':(a:ℂ)^2≠0:=pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne')
  have hm:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ hm, ← Submodule.smul_mem_iff _ ha']
  refine mem_span_smallS_of_trace hk
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Sects_eigS ..)))
    ((covariant_untwist hK).mpr ?_) (B:=c+2*log m) ?_ (by linarith)
  · intro g h P
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_pow,map_natCast,
      map_eigS E g (hg t.property g h)]
  · intro w P
    rw [feeS_smul,map_pow]
    have b:=feeS_eigS_bound E w t P
    cases w with
    | inf =>
      simp only [World.loss_inf,Geo.slack_inf] at b
      dsimp [winf,wbase,c]
      rename_i g
      have ha':0<(a:ℝ):=by exact_mod_cast ha
      have hm':0<(m:ℝ):=by exact_mod_cast Nat.pos_of_neZero m
      have hc:0 < max 2 (E.Cgeo:ℝ):=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      rw [World.inf_nat,exp_add,exp_add,two_mul,two_mul,two_mul,exp_add,exp_add,exp_add,
        exp_log ha',exp_log hm',exp_log hc]
      convert mul_le_mul_of_nonneg_left b (sq_nonneg (a:ℝ)) using 1
      ring
    | fin e =>
      simp only [winf,wbase,exp_zero]
      have t:=mul_le_mul_of_nonneg_left b (sq_nonneg ((World.fin e).v (a:ℂ)))
      rw [World.loss_fin,one_mul,←mul_pow] at t
      exact t.trans (pow_le_one₀ (mul_nonneg ((World.fin e).v.nonneg _) (zero_le_one.trans (E.one_le_slack _))) (hclr _ e))
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
variable {E:Geo} {p:Nat.Primes} {e:Pad p} {P Q R:Pt} {r:ℝ}
def rad (p:Nat.Primes):ℝ:=(p.val:ℝ)⁻¹
lemma rad_pos (p):0<rad p:=inv_pos.mpr (Nat.cast_pos.mpr p.property.pos)
lemma rad_lt (p):rad p<1:=inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
lemma rad_sq (p):rad p^2<rad p:=by
  rw [sq];exact mul_lt_of_lt_one_right (rad_pos _) (rad_lt _)
lemma rad_pow (p) (n:ℕ):rad p^n≤1:=pow_le_one₀ (rad_pos p).le (rad_lt p).le
def dst (E:Geo) (e:Pad p) (P Q):=E.rho (.fin e) (P - Q)
lemma dst_symm (E:Geo) (e:Pad p) (P Q):dst E e P Q=dst E e Q P :=
  E.rho_sub_swap ..
@[simp] lemma dst_self (E:Geo) (e:Pad p) (P):dst E e P P=0:=by simp [dst]
lemma dst_nonneg (E:Geo) (e:Pad p) (P Q):0≤dst E e P Q:=E.rho_nonneg ..
lemma dst_one (E:Geo) (e:Pad p) (P Q):dst E e P Q≤1:=E.rho_le_one ..
lemma dst_triangle (E:Geo) (e:Pad p) (P Q R) :
    dst E e P R ≤ max (dst E e P Q) (dst E e Q R):=by
  simpa [dst] using E.rho_ultra (.fin e) (P-Q) (Q-R)
lemma dst_le (h:dst E e P Q≤r) (h':dst E e Q R≤r):dst E e P R≤r :=
  (dst_triangle ..).trans (max_le h h')
lemma dst_flip (h:dst E e P Q≤r):dst E e Q P≤r:=by rwa [dst_symm]
lemma dst_lt_flip (h:dst E e P Q<r):dst E e Q P<r:=by rwa [dst_symm]
lemma dst_far (h:dst E e P Q<dst E e Q R) :
    dst E e P R=dst E e Q R :=
  (dst_le h.le le_rfl).antisymm
    ((le_max_iff.mp (dst_triangle E e Q P R)).resolve_left (dst_lt_flip h).not_ge)
lemma dst_far_one (h:dst E e P Q<1) (h':dst E e Q R=1) :
    dst E e P R=1:=(dst_far (h.trans_eq h'.symm)).trans h'
lemma samples (e:Pad p) {K:Amb} (hK:padQ e≤K)
    (hP:P∈Defined E K) {k:ℕ} (hk:k≤p.val) :
    ∃ x:Fin k→Pt,(∀ i,x i∈Defined E K) ∧
      (∀ i,dst E e (x i) P≤rad p) ∧
      Pairwise (fun i j=>dst E e (x i) (x j)=rad p):=by
  obtain ⟨b,hb,hr⟩:=exists_depth E e 1 (by decide)
  rw [pow_one] at hr
  change E.rho (.fin e) b=rad p at hr
  refine ⟨fun i=>P+i.val•b,fun i =>
    (Defined E K).add_mem hP ((Defined E K).nsmul_mem (Defined.mono hK hb) _), ?_, ?_⟩
  · intro i
    rw [dst,add_sub_cancel_left]
    exact (E.rho_nsmul_le ..).trans_eq hr
  have hh (i j:Fin k) (hij:j < i) :
      dst E e (P+i.val•b) (P+j.val•b)=rad p:=by
    have hu:(World.fin e).v (((i.val - j.val:ℕ):ℂ))=1 :=
      (World.v_nat_unit ..).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw [dst,add_sub_add_left_eq_sub,sub_eq_add_neg,
      ← sub_nsmul _ (Fin.le_def.mp hij.le),
      E.rho_unit _ (hr.trans_lt (rad_lt p)) hu,hr]
  intro i j h
  exact (lt_or_gt_of_ne h).elim (fun l=>(dst_symm ..).trans (hh _ _ l)) (hh i j)
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
variable {ι:Type*} {E:Geo} {p:Nat.Primes}
  {A:Pad p→ι→Pt} {K L:Amb} {e d:Pad p} {g:AutC}
lemma dst_auto (h:PadIso e d g) (E:Geo) (P Q:Pt) :
    dst E d (E.auto g P) (E.auto g Q)=dst E e P Q:=by
  rw [dst,dst,← map_sub,h.rho]
structure Marks (E:Geo) (K:Amb) (A:Pad p→ι→Pt):Prop where
  defined (e:Pad p) (i):A e i∈Defined E (K⊔padQ e)
  sep (e:Pad p):Pairwise (fun i j=>dst E e (A e i) (A e j)=1)
  auto {e d:Pad p} {g:AutC} (hg:Fixes g K) (hi:PadIso e d g) (i):E.auto g (A e i)=A d i
lemma Marks.mono (h:Marks E K A) (hKL:K≤L):Marks E L A where
  defined e i:=Defined.mono (sup_le_sup_right hKL _) (h.defined e i)
  sep:=h.sep
  auto hg hi i:=h.auto (hg.mono hKL) hi i
lemma Marks.dst_auto (h:Marks E K A) (hg:Fixes g K) (hi:PadIso e d g) (P i) :
    dst E d (E.auto g P) (A d i)=dst E e P (A e i):=by
  rw [← h.auto hg hi,Seed.dst_auto hi]
def pins (T:Twist E) (U:Pt) (m:ℕ) (t:ι→Pt) (e:Pad p) (i:ι) :=
  m•(T.ctr e - U)+t i
variable {T:Twist E} {U:Pt} {t:ι→Pt}
lemma auto_pins (hi:PadIso e d g) (m:ℕ) (i) (ht:E.auto g (t i)=t i) :
    E.auto g (pins T U m t e i) =
      pins T U m t d i+m•(U - T.twist g U):=by
  rw [pins,pins,map_add,map_nsmul,ht,← T.sub_twist,T.twist_ctr_eq hi]
  simp only [smul_sub]
  abel
lemma marks_pins (hU:T.Defined K U) (m:ℕ)
    {D:ℕ} (hp:¬ p.val ∣ D) (hg:grid D≤Defined E K)
    (hti:Function.Injective t) (ht:∀ i,t i∈grid D) :
    Marks E K (pins (p:=p) T U m t) where
  defined e i :=
    (Defined E _).add_mem ((Defined E _).nsmul_mem
      (((T.defined_ctr e).mono le_sup_right).sub (hU.mono le_sup_left)) _)
      (Defined.mono le_sup_left (hg (ht i)))
  sep e:=by
    intro i j ne
    rw [dst,pins,pins,add_sub_add_left_eq_sub]
    exact E.rho_grid_unit _ ((World.v_nat_unit ..).mpr hp)
      ((grid D).sub_mem (ht i) (ht j)) (sub_ne_zero.mpr (hti.ne ne))
  auto hf hi i:=by
    rw [auto_pins hi _ _ (hg (ht i) _ hf),hU _ hf,sub_self,smul_zero,add_zero]
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
variable {ι:Type*} {E:Geo} {p:Nat.Primes} {K L:Amb}
  {A:Pad p→ι→Pt} {k d:ℕ} {C H H':ℝ} {f:Pt→ℂ}
abbrev OnField (E:Geo) (K:Amb) (f:Pt→ℂ) :=
  Covariant (fun g=>E.auto g) K f
lemma fee_iso {e e':Pad p} (hf:OnField E K f)
    {g:AutC} (hg:Fixes g K) (hi:PadIso e e' g) (d:ℕ) (P:Pt) :
    feeS E 1 d (.fin e') f (E.auto g P)=feeS E 1 d (.fin e) f P:=by
  rw [feeS,feeS,hf _ hg,one_smul,one_smul,hi.green,World.v_fin,World.v_fin,hi]
structure Cheap (E:Geo) (K:Amb) (d:ℕ) (H:ℝ) (f:Pt→ℂ):Prop where
  mem:f∈Sects E 1 d
  cov:OnField E K f
  fin {q:Nat.Primes} (e:Pad q) (P):feeS E 1 d (.fin e) f P≤1
  arch (g:AutC) (P):feeS E 1 d (.inf g) f P≤exp H
structure Tight (E:Geo) (K:Amb) (A:Pad p→ι→Pt) (k d:ℕ) (H:ℝ) (f:Pt→ℂ):Prop
    extends Cheap E K d H f where
  disk (e:Pad p) (i P):dst E e P (A e i)≤rad p→feeS E 1 d (.fin e) f P≤rad p^k
lemma Cheap.mono (h:Cheap E K d H f) (hKL:K≤L) (hle:H≤H'):Cheap E L d H' f where
  mem:=h.mem
  cov:=Covariant.mono h.cov hKL
  fin:=h.fin
  arch g P:=(h.arch g P).trans (exp_le_exp.mpr hle)
lemma Tight.mono (h:Tight E K A k d H f) (hKL:K≤L) (hle:H≤H') :
    Tight E L A k d H' f where
  toCheap:=h.toCheap.mono hKL hle
  disk:=h.disk
lemma Tight.mul (h:Tight E K A k d H f) {n:ℕ} {g:Pt→ℂ} (h':Cheap E K n H' g) :
    Tight E K A k (d+n) (H+H') (f*g) where
  mem:=Sects.mul h.mem h'.mem
  cov:=Covariant.mul h.cov h'.cov
  fin e P:=by
    rw [feeS_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (h.fin e P) (feeS_nonneg ..) (h'.fin e P)
  arch σ P:=by
    rw [feeS_mul,exp_add]
    exact mul_le_mul (h.arch σ P) (h'.arch σ P) (feeS_nonneg ..) (exp_pos _).le
  disk e i P hp:=by
    rw [feeS_mul]
    exact (mul_le_of_le_one_right (feeS_nonneg ..) (h'.fin e P)).trans (h.disk e i P hp)
structure CheapSpan (E:Geo) (C:ℝ):Prop where
  nonneg:0≤C
  span (K:Amb) (d:ℕ) :
    Submodule.span ℂ {f | Cheap E K d (C*d) f}=Sects E 1 d
lemma exists_cheapSpan (E:Geo):∃ C,CheapSpan E C:=by
  obtain ⟨C,hC,h⟩:=cheap_span_Sects E
  refine ⟨C,hC,fun K d=>le_antisymm ?_ ?_⟩
  · exact Submodule.span_le.mpr (fun _ hf=>Cheap.mem hf)
  rw [← h d]
  apply Submodule.span_mono
  rintro f ⟨hf,hcov,hfin,harch⟩
  exact ⟨hf,Covariant.mono hcov bot_le,fun e=>hfin _ e,harch⟩
lemma CheapSpan.free (h:CheapSpan E C) (K:Amb) (hd:2≤d) (P:Pt) :
    ∃ f,Cheap E K d (C*d) f∧f P≠0 :=
  Sects.free_of_span (h.span K d) (by simpa) P
def TightSpan (E:Geo) (K:Amb) (A:Pad p→ι→Pt) (k d:ℕ) (H:ℝ):Prop :=
  Submodule.span ℂ {f | Tight E K A k d H f}=Sects E 1 d
private lemma tightSpan_mk
    (h:Sects E 1 d≤Submodule.span ℂ {f | Tight E K A k d H f}) :
    TightSpan E K A k d H :=
  le_antisymm (Submodule.span_le.mpr fun _ hf=>(Tight.toCheap hf).mem) h
lemma TightSpan.mono (h:TightSpan E K A k d H) (hle:H≤H') :
    TightSpan E K A k d H':=by
  apply tightSpan_mk
  rw [← h]
  exact Submodule.span_mono fun _ hf=>Tight.mono hf le_rfl hle
lemma CheapSpan.trivial (h:CheapSpan E C) (K:Amb) (A:Pad p→ι→Pt) (k d:ℕ) :
    TightSpan E K A k d (k*log p.val+C*d):=by
  apply tightSpan_mk
  rw [← h.span K d,Submodule.span_le]
  intro f hf
  change Cheap E K d (C*d) f at hf
  have hp:0<(p.val:ℝ):=Nat.cast_pos.mpr p.property.pos
  have hne:(p.val:ℂ)^k≠0:=pow_ne_zero _ (by exact_mod_cast hp.ne')
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ hne]
  refine Submodule.subset_span ?_
  refine ⟨⟨Submodule.smul_mem _ _ hf.mem,
    Covariant.smul hf.cov (K.pow_mem (K.natCast_mem p.val) k), ?_, ?_⟩, ?_⟩
  · intro q e P
    rw [feeS_smul,map_pow]
    have hn:(World.fin e).v (p.val:ℂ)≤1:=by exact Mist.Ultra.nat _ _
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (pow_le_one₀ ((World.fin e).v.nonneg _) hn) (feeS_nonneg ..) (hf.fin e P)
  · intro σ P
    rw [feeS_smul,map_pow,World.inf_nat,exp_add,exp_nat_mul,exp_log hp]
    exact mul_le_mul_of_nonneg_left (hf.arch σ P) (pow_nonneg hp.le _)
  · intro e i P _
    rw [feeS_smul,map_pow,World.v_p]
    exact mul_le_of_le_one_right (pow_nonneg (rad_pos p).le _) (hf.fin e P)
lemma CheapSpan.pencil (h:CheapSpan E C)
    (hfree:∀ P, ∃ f,Tight E K A k d H f∧f P≠0)
    {n:ℕ} (hd:0<d) (hn:d<n) :
    TightSpan E K A k (d+n) (H+C*n):=by
  apply tightSpan_mk
  rw [← Sects.pencil_span {f | Tight E K A k d H f} _
    (fun _ hf=>(Tight.toCheap hf).mem) hfree (h.span K n) (by simpa) hn]
  apply Submodule.span_mono
  rintro _ ⟨f,hf,g,hg,rfl⟩
  exact Tight.mul hf hg
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
open Classical
variable {ι:Type*} {E:Geo} {p:Nat.Primes} {e:Pad p}
  {K:Amb} {A:ι→Pt} {k:ℕ} {Z:Finset Pt}
structure Clusters (E:Geo) (e:Pad p) (K:Amb)
    (A:ι→Pt) (k:ℕ) (Z:Finset Pt):Prop where
  defined:∀ R∈Z,R∈Defined E K
  sep:∀ R∈Z, ∀ S∈Z,R≠S → rad p≤dst E e R S
  marks:∀ i, ∃ B ⊆ Z,B.card=k ∧ ∀ R∈B,dst E e R (A i)≤rad p
  packets:∀ R∈Z, ∃ B ⊆ Z.erase R,B.card≤k ∧
    (∀ S∈Z.erase R,S∉B→dst E e R S=1) ∧
    (B.Nonempty → ∃ i,dst E e R (A i)≤rad p)
private lemma Clusters.insert (h:Clusters E e K A k Z)
    {P:Pt} (hp:P∈Defined E K) (hf:∀ R∈Z,dst E e P R=1) :
    P∉Z∧Clusters E e K A k (insert P Z):=by
  refine ⟨fun hz=>by simpa using hf P hz, ?_, ?_, ?_, ?_⟩
  · rw [Finset.forall_mem_insert];exact ⟨hp,h.defined⟩
  · intro R hR0 S hS hne
    rcases Finset.mem_insert.mp hR0 with rfl|hR <;>
      rcases Finset.mem_insert.mp hS with rfl|hS
    · exact (hne rfl).elim
    · rw [hf S hS];exact (rad_lt p).le
    · rw [dst_symm,hf R hR];exact (rad_lt p).le
    · exact h.sep R hR S hS hne
  · intro i
    obtain ⟨B,hb,hb'⟩:=h.marks i
    exact ⟨B,hb.trans (Finset.subset_insert ..),hb'⟩
  · intro R hR0
    rcases Finset.mem_insert.mp hR0 with rfl|hR
    · refine ⟨∅,Finset.empty_subset _,by simp,?_,by simp⟩
      intro S hS _
      obtain ⟨hne,hS⟩:=Finset.mem_erase.mp hS
      exact hf S ((Finset.mem_insert.mp hS).resolve_left hne)
    obtain ⟨B,hB,hcard,hfar,hmark⟩:=h.packets R hR
    refine ⟨B,hB.trans (Finset.erase_subset_erase _ (Finset.subset_insert ..)),hcard,?_,hmark⟩
    intro S hS hb
    obtain ⟨hne,hS⟩:=Finset.mem_erase.mp hS
    rcases Finset.mem_insert.mp hS with rfl|hS
    · rw [dst_symm,hf R hR]
    exact hfar S (Finset.mem_erase.mpr ⟨hne,hS⟩) hb
private lemma initial_clusters [Fintype ι]
    (hK:padQ e≤K) (hA:∀ i,A i∈Defined E K)
    (ha:Pairwise (fun i j=>dst E e (A i) (A j)=1))
    (hk:k≤p.val) :
    ∃ Z,Clusters E e K A k Z∧Z.card=Fintype.card ι*k:=by
  choose x hd hx hsep using fun i=>samples e hK (hA i) hk
  have hfar (i a j b) (hij:i≠j):dst E e (x i a) (x j b)=1:=by
    apply dst_far_one ((hx i a).trans_lt (rad_lt p))
    rw [dst_symm]
    exact dst_far_one ((hx j b).trans_lt (rad_lt p)) (ha hij.symm)
  let y:ι×Fin k→Pt:=fun ia=>x ia.1 ia.2
  let Z:=Finset.univ.image y
  have hy:Pairwise (fun a b=>rad p≤dst E e (y a) (y b)):=by
    rintro ⟨i,a⟩ ⟨j,b⟩ hne
    by_cases hij:i=j
    · subst j
      exact (@hsep i a b (by rintro rfl;contradiction)).ge
    exact (rad_lt p).le.trans_eq (hfar i a j b hij).symm
  have yi:Function.Injective y:=by
    intro a b h
    by_contra hne
    have t:rad p≤dst E e (y a) (y b):=hy hne
    rw [h,dst_self] at t
    exact (rad_pos p).not_ge t
  let B i:=Finset.univ.image (x i)
  have hB (i):B i ⊆ Z:=by
    intro R hR
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hR
    exact Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,rfl⟩
  have hc (i):(B i).card=k:=by
    have xi:Function.Injective (x i):=fun a b h =>
      congrArg Prod.snd (yi (a₁:=(i,a)) (a₂:=(i,b)) h)
    simp [B,Finset.card_image_of_injective _ xi]
  refine ⟨Z,⟨?_,?_,?_,?_⟩,by simp [Z,Finset.card_image_of_injective _ yi]⟩
  · intro R hR
    obtain ⟨⟨i,a⟩,_,rfl⟩:=Finset.mem_image.mp hR
    exact hd i a
  · intro R hR S hS hne
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hR
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hS
    exact hy (fun he=>hne (congrArg y he))
  · intro i
    refine ⟨B i,hB i,hc i,fun R hR => ?_⟩
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hR
    exact hx i a
  · intro R hR
    obtain ⟨⟨i,a⟩,_,rfl⟩:=Finset.mem_image.mp hR
    refine ⟨_,Finset.erase_subset_erase _ (hB i),
      (Finset.card_erase_le ..).trans_eq (hc i), ?_,fun _=>⟨i,hx i a⟩⟩
    intro S hS hb
    obtain ⟨hne,hS⟩:=Finset.mem_erase.mp hS
    obtain ⟨⟨j,b⟩,_,rfl⟩:=Finset.mem_image.mp hS
    apply hfar i a j b
    rintro rfl
    exact hb (Finset.mem_erase.mpr ⟨hne,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩)
private lemma final_pair (hp:E.Good p)
    {d:ℕ} (hd:(World.fin e).v (d:ℂ)=1)
    (hg:grid d≤Defined E K) (hZ:Clusters E e K A k Z)
    (hsize:Z.card+Z.card+4<d^2) :
    ∃ Z',Clusters E e K A k Z'∧Z'.card=Z.card+2∧(∑ R∈Z',R)=0:=by
  let S := -(∑ R∈Z,R)
  let b:=DivisibleBy.div S (2:ℕ)
  have hb:(2:ℕ)•b=S:=DivisibleBy.div_cancel _ (by decide)
  let F:(Z ⊕ Z) ⊕ Grid 2→Pt
    | .inl (.inl R)=>R
    | .inl (.inr R)=>S - R
    | .inr T=>b+T
  obtain ⟨P,hP,h⟩:=grid_far hp hd F (by simpa [Grid.card])
  let Q:=S - P
  have hf (R) (hR:R∈Z):dst E e P R=1:=h (.inl (.inl ⟨R,hR⟩))
  have hQP:dst E e Q P=1:=by
    rw [dst_symm]
    apply (dst_one ..).eq_of_not_lt
    intro hn
    rw [dst,show P - Q=(2:ℕ)•(P-b) by dsimp [Q];rw [smul_sub,hb,two_smul];abel] at hn
    obtain ⟨T,hT,hnear⟩:=near_grid hp hn
    rw [sub_sub] at hnear
    exact hnear.ne (h (.inr ⟨T,hT⟩))
  have hf' (R) (hR:R∈insert P Z):dst E e Q R=1:=by
    rcases Finset.mem_insert.mp hR with hRP|hR
    · exact hRP ▸ hQP
    rw [dst_symm,dst,show R - Q=P - (S - R) by dsimp [Q];abel]
    exact h (.inl (.inr ⟨R,hR⟩))
  have hQ:Q∈Defined E K :=
    (Defined E K).sub_mem ((Defined E K).neg_mem ((Defined E K).sum_mem hZ.defined)) (hg hP)
  obtain ⟨np,hZ'⟩:=hZ.insert (hg hP) hf
  obtain ⟨nq,hZ''⟩:=hZ'.insert hQ hf'
  refine ⟨_,hZ'', ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem nq,Finset.card_insert_of_notMem np]
  · rw [Finset.sum_insert nq,Finset.sum_insert np]
    dsimp [Q,S]
    abel
lemma exists_clusters [Fintype ι] (hp:E.Good p)
    (hK:padQ e≤K) (hA:∀ i,A i∈Defined E K)
    (ha:Pairwise (fun i j=>dst E e (A i) (A j)=1))
    (hk:k≤p.val) {J d:ℕ} (hd:(World.fin e).v (d:ℂ)=1)
    (hg:grid d≤Defined E K) (hsize:2*J<d^2)
    (hJ:Fintype.card ι*k+2≤J) :
    ∃ Z,Clusters E e K A k Z∧Z.card=J∧(∑ R∈Z,R)=0:=by
  have hex (n:ℕ) (hn:Fintype.card ι*k≤n) (hn':n≤J) :
      ∃ Z,Clusters E e K A k Z∧Z.card=n:=by
    induction n,hn using Nat.le_induction with
    | base=>exact initial_clusters hK hA ha hk
    | succ n hn ih =>
      obtain ⟨Z,hZ,hc⟩:=ih (by omega)
      obtain ⟨P,hP,hf⟩:=grid_far hp hd (fun R:Z=>(R:Pt)) (by
        rw [Fintype.card_coe]
        omega)
      obtain ⟨np,hZ'⟩:=hZ.insert (hg hP) (fun R hR=>hf ⟨R,hR⟩)
      exact ⟨_,hZ',by rw [Finset.card_insert_of_notMem np,hc]⟩
  obtain ⟨Z,hZ,hc⟩:=hex (J-2) (by omega) (by omega)
  obtain ⟨Z',hZ',hc',hs⟩:=final_pair hp hd hg hZ (by omega)
  exact ⟨Z',hZ',by omega,hs⟩
lemma Clusters.test (h:Clusters E e K A k Z) {R:Pt} (hR:R∈Z) :
    ∃ Q:Pt,dst E e Q R=rad p^2 ∧
      (rad p^2 ≤ ∏ S∈Z,dst E e Q S ∨
        (∃ i,dst E e R (A i)≤rad p) ∧
        rad p^2*rad p^k ≤ ∏ S∈Z,dst E e Q S):=by
  obtain ⟨b, -, hb⟩:=exists_depth E e 2 (by decide)
  let Q:=b+R
  have hr:dst E e Q R=rad p^2:=by simpa [dst,Q,rad] using hb
  refine ⟨Q,hr, ?_⟩
  obtain ⟨B,hB,hk,hfar,hmark⟩:=h.packets R hR
  have hs (S) (hS:S∈Z.erase R):rad p≤dst E e R S :=
    h.sep _ hR _ (Finset.mem_of_mem_erase hS) (Finset.ne_of_mem_erase hS).symm
  rw [← Finset.mul_prod_erase _ _ hR,hr,
    Finset.prod_congr rfl (g:=dst E e R)
      (fun S hS=>dst_far (hr.trans_lt ((rad_sq p).trans_le (hs S hS)))),
    ← Finset.prod_subset hB hfar]
  rcases B.eq_empty_or_nonempty with rfl|hne
  · simp
  · right
    refine ⟨hmark hne,mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
    refine (pow_le_pow_of_le_one (rad_pos p).le (rad_lt p).le hk).trans ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _=>(rad_pos p).le) (fun S hS=>hs S (hB hS))
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
variable {E:Geo} {p q:Nat.Primes} {J:ℕ} {K:Amb} {H:ℝ}
  {B:Set (Pt→ℂ)} {f t:Pt→ℂ}
def Near (E:Geo) (J:ℕ) (B:Set (Pt→ℂ))
    (e:Pad p) (f t:Pt→ℂ):Prop :=
  ∀ (P) {r:ℝ},0≤r→(∀ b∈B,feeS E 1 J (.fin e) b P≤r) →
    feeS E 1 J (.fin e) (f-t) P≤rad p^3*r
lemma Near.uniform {e:Pad p} (h:Near E J B e f t)
    (hb:∀ b∈B,Cheap E K J H b) (P) :
    feeS E 1 J (.fin e) (f-t) P≤rad p^3 :=
  (h P zero_le_one (fun b hx=>(hb b hx).fin e P)).trans_eq (mul_one _)
def CanForce (E:Geo) (K:Amb) (J:ℕ) (B:Set (Pt→ℂ))
    (e:Pad p) (G:(Pt→ℂ)→Prop):Prop :=
  ∃ t∈Sects E 1 J,OnField E (K⊔padQ e) t∧(∀ P,feeS E 1 J (.fin e) t P≤1) ∧
    ∀ f∈Sects E 1 J,OnField E K f→Near E J B e f t→G f
variable [NumberField K]
lemma prescribe (hJ:0<J) (hb:∀ b∈B,Cheap E K J H b)
    (hs:Submodule.span ℂ B=Sects E 1 J)
    (S:Finset Nat.Primes) (G:∀ p,Pad p→(Pt→ℂ)→Prop)
    (h:∀ p∈S, ∀ e:Pad p,CanForce E K J B e (G p e)) :
    ∃ f,Cheap E K J
      (log J+(adelicCost K + ∑ p∈S,3*log p.val)+H) f ∧
      ∀ p∈S, ∀ e,IsRep K e→G p e f:=by
  unfold CanForce at h
  choose! t ht htK ht' htG using h
  obtain ⟨f,hf,hcov,hnear,hout,harch⟩ :=
    section_target (D:=Sects E 1 J) (act:=fun g=>E.auto g)
      K B hs (fun b hx=>(hb b hx).cov) S (fun _=>3) t
      (fun p hp e _=>⟨ht p hp e,htK p hp e⟩)
  have hn (p) (hp:p∈S) (e:Pad p) (he:IsRep K e) :
      Near E J B e f (t p e) :=
    fun P _ hr=>hnear p hp e he P (pow_nonneg (green_pos ..).le _) hr
  refine ⟨f,⟨hf,hcov,?_,?_⟩,fun p hp e he=>htG p hp e f hf hcov (hn p hp e he)⟩
  · intro p e P
    by_cases hp:p∈S
    · obtain ⟨d,hd,g,hg,hi⟩:=toRep K e
      rw [← fee_iso hcov hg hi]
      apply (feeS_ultra _ _ _ _ _ (t p d) _).1.trans
      exact max_le (ht' p hp d _) (((hn p hp d hd).uniform hb _).trans (rad_pow ..))
    · exact hout p hp e P (pow_nonneg (green_pos ..).le _) zero_le_one
        (fun b hx=>(hb b hx).fin e P)
  · intro σ P
    rw [exp_add]
    have hv:=harch σ P (pow_nonneg (green_pos ..).le _) (exp_pos _).le
      (fun b hx=>(hb b hx).arch σ P)
    rw [finrank_Sects _ _ _ (by simpa),one_pow,one_mul] at hv
    simpa only [Nat.cast_ofNat] using! hv
lemma prescribe_pair (hJ:0<J) (hb:∀ b∈B,Cheap E K J H b)
    (hs:Submodule.span ℂ B=Sects E 1 J) (hne:p≠q)
    {G:Pad p→(Pt→ℂ)→Prop} {G':Pad q→(Pt→ℂ)→Prop}
    (h:∀ e,CanForce E K J B e (G e))
    (h':∀ d,CanForce E K J B d (G' d)) :
    ∃ f,Cheap E K J
      (log J+(adelicCost K+(3*log p.val+3*log q.val))+H) f ∧
      (∀ e,IsRep K e→G e f)∧(∀ d,IsRep K d→G' d f):=by
  let g:∀ r,Pad r→(Pt→ℂ)→Prop:=fun _ _ _=>True
  let w:=Function.update (Function.update g q G') p G
  have hp:w p=G:=Function.update_self ..
  have hq:w q=G':=(Function.update_of_ne hne.symm ..).trans (Function.update_self ..)
  have hh:∀ r∈({p,q}:Finset Nat.Primes), ∀ e,CanForce E K J B e (w r e):=by
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,
      forall_eq,hp,hq]
    exact ⟨h,h'⟩
  simpa only [Finset.sum_pair hne,Finset.forall_mem_insert,Finset.mem_singleton,
      forall_eq,hp,hq]
    using prescribe hJ hb hs {p,q} w hh
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
open Classical
variable {E:Geo} {q:Nat.Primes} {K:Amb} {J:ℕ}
def Bulk (E:Geo) (K:Amb) (J:ℕ) (f:Pt→ℂ):Prop :=
  ∀ Z:Finset Pt,Z.Nonempty→(∀ P∈Z,f P=0) →
    (∀ g:AutC,Fixes g K → ∀ P∈Z,E.auto g P∈Z)→J≤Z.card
private lemma param_prod_mem (Z:Finset Pt)
    (h:∀ g:AutC,Fixes g K → ∀ P∈Z,E.auto g P∈Z) :
    (∏ P∈Z,E.param P)∈K:=by
  refine mem_iff_fixed.mpr (fun g hg => ?_)
  rw [map_prod]
  refine Finset.prod_nbij' (E.auto g) (E.auto g⁻¹) (h g hg) (h _ hg.inv)
    (fun _ _=>by rw [E.auto_inv,AddEquiv.symm_apply_apply])
    (fun _ _=>by rw [E.auto_inv,AddEquiv.apply_symm_apply]) ?_
  intro P _
  simp [Model.param]
private lemma bulk_radius (e:Pad q) {r:ℝ} (rpos:0<r) (rlt:r<1)
    (hr:∀ x:K, ‖e x‖ < 1 → ‖e x‖ ≤ r) (f:Pt→ℂ)
    (h:∀ P,f P=0→E.rho (.fin e) P^J=r) :
    Bulk E K J f:=by
  intro Z hne hz hinv
  let x:K:=⟨_,param_prod_mem Z hinv⟩
  have he : ‖e x‖ ^ J=r^Z.card:=by
    change (World.fin e).v (∏ P∈Z,E.param P)^J=_
    rw [map_prod,← Finset.prod_pow,← Finset.prod_const]
    refine Finset.prod_congr rfl (fun P hp => ?_)
    have hv:=h P (hz P hp)
    have hv':E.rho (.fin e) P<1 :=
      lt_of_not_ge (fun hn=>rlt.not_ge ((one_le_pow₀ hn).trans_eq hv))
    rwa [E.v_param _ hv']
  have hx : ‖e x‖ < 1 :=
    lt_of_not_ge (fun hn=>((one_le_pow₀ hn).trans_eq he).not_gt
      (pow_lt_one₀ rpos.le rlt (Finset.card_pos.mpr hne).ne'))
  by_contra! hn
  exact (pow_lt_pow_right_of_lt_one₀ rpos rlt hn).not_ge
    (he ▸ pow_le_pow_left₀ (norm_nonneg _) (hr x hx) J)
lemma force_bulk [Pads] [NumberField K]
    (hp:E.Good q) (hJ:Even J) {H:ℝ} {B:Set (Pt→ℂ)}
    (hb:∀ b∈B,Cheap E K J H b)
    (e:Pad q) :
    CanForce E K J B e (Bulk E K J):=by
  obtain ⟨z,hz,hz',hr⟩:=Pads.uniformizer K e
  obtain ⟨x,hx,hxK,hxfee⟩:=exists_xS_even E hJ K
  let w:=World.fin e
  let F:=feeS E 1 J w
  let a:=sigmaS^J
  let b:=(z:ℂ)•x
  have ha (P):F a P=E.delta w P^J:=feeS_sigmaS_pow ..
  have da (P):E.delta w P≤1:=by
    rw [E.delta_good e hp]
    exact E.rho_le_one ..
  have hb' (P):F b P = ‖e z‖ * F x P:=feeS_smul ..
  have hsmall (P):F b P ≤ ‖e z‖ :=
    (hb' P).trans_le (mul_le_of_le_one_right hz.le (hxfee _ hp e P).1)
  refine ⟨a - b,
    Submodule.sub_mem _ (Sects_sigmaS_pow ..) (Submodule.smul_mem _ _ hx),
    Covariant.mono (Covariant.sub (Covariant.pow (covariant_sigmaS E K) _)
      (Covariant.smul hxK z.property)) le_sup_left, ?_, ?_⟩
  · intro P
    exact (feeS_ultra E 1 J w a b P).2.2.trans (max_le
      ((ha P).trans_le (pow_le_one₀ (E.delta_nonneg ..) (da P))) ((hsmall P).trans hz'.le))
  intro f _ _ hn
  refine bulk_radius e hz hz' hr f (fun P hp0 => ?_)
  have hq:rad q ≤ ‖e z‖ := by
    have he : ‖e (((q.val:K):ℂ))‖ = rad q:=by
      change ‖e (K.val (q.val:K))‖ = _
      rw [map_natCast]
      exact World.v_p e
    exact he.symm.trans_le (hr _ (he.trans_lt (rad_lt q)))
  have hpow:rad q^3<rad q:=by
    rw [pow_succ]
    exact mul_lt_of_lt_one_left (rad_pos q) ((rad_sq q).trans (rad_lt q))
  have ht:F (a-b) P < ‖e z‖ :=
    (feeS_ultra E 1 J w f (a-b) P).2.1.trans_lt (max_lt
      (((feeS_eq_zero ..).mpr hp0).trans_lt hz)
      (((hn.uniform hb P).trans_lt hpow).trans_le hq))
  obtain ⟨hma,hmb,-⟩:=feeS_ultra E 1 J w a b P
  have hm:F a P ≤ ‖e z‖ := hma.trans (max_le (hsmall _) ht.le)
  have hd:E.delta w P<1 :=
    lt_of_not_ge (fun h=>((ha P).symm.trans_le hm).not_gt (hz'.trans_le (one_le_pow₀ h)))
  have hbe:F b P = ‖e z‖ :=
    (hb' P).trans (by rw [show F x P=1 from (hxfee _ hp e P).2 hd,mul_one])
  rw [← E.delta_good e hp, ← ha P]
  exact hm.antisymm ((le_max_iff.mp (hbe.symm.trans_le hmb)).resolve_right ht.not_ge)
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
variable {ι:Type*} {E:Geo} {p:Nat.Primes} {e:Pad p} {K:Amb}
  {A:Pad p→ι→Pt} {k J:ℕ} {f:Pt→ℂ}
abbrev AllRoots (E:Geo) (J:ℕ) (f:Pt→ℂ) (Z:Finset Pt) :=
  SplitS E 1 J f (fun P:Z=>(P:Pt))
lemma AllRoots.card {Z:Finset Pt} (h:AllRoots E J f Z):Z.card=J:=by
  simpa using SplitS.card h
lemma AllRoots.zero_iff {Z:Finset Pt} (h:AllRoots E J f Z) (P:Pt) :
    f P=0↔P∈Z:=by simpa using h.eq_zero P
private lemma exists_allRoots [Fintype ι] {R:ι→Pt} (h:SplitS E 1 J f R) :
    ∃ Z,AllRoots E J f Z:=by
  classical
  refine ⟨Finset.univ.image R,h.mem,h.ne, ?_,Subtype.val_injective, ?_⟩
  · rw [Fintype.card_coe,Finset.card_image_of_injective _ h.inj,
      Finset.card_univ,h.card]
  · rintro ⟨P,hP⟩
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hP
    exact h.zero i
structure Landed (E:Geo) (K:Amb) (A:Pad p→ι→Pt) (k J:ℕ)
    (e:Pad p) (f:Pt→ℂ):Prop where
  all_roots:∃ Z,AllRoots E J f Z
  defined:∀ P,f P=0→P∈Defined E (K⊔padQ e)
  marks:∀ i, ∃ B:Finset Pt,B.card=k ∧ ∀ P∈B,f P=0∧dst E e P (A e i)≤rad p
lemma Landed.transport (h:Landed E K A k J e f)
    (hA:Marks E K A) (hf:OnField E K f)
    {d:Pad p} {g:AutC} (hg:Fixes g K) (hi:PadIso e d g) :
    Landed E K A k J d f:=by
  classical
  refine ⟨h.all_roots,fun P hp => ?_,fun i => ?_⟩
  · obtain ⟨P,rfl⟩:=(E.auto g).surjective P
    rw [← hi.map_local hg]
    rw [hf g hg,map_eq_zero_iff _ g.injective] at hp
    exact (auto_mem_defined_map g).mpr (h.defined P hp)
  · obtain ⟨B,hc,hB⟩:=h.marks i
    refine ⟨B.image (E.auto g),(Finset.card_image_of_injective _ (E.auto g).injective).trans hc,
      fun P hp => ?_⟩
    obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hp
    rw [hf g hg,map_eq_zero_iff _ g.injective,hA.dst_auto hg hi]
    exact hB Q hQ
private lemma template {Z:Finset Pt}
    (hp:E.Good p) {D:ℕ} (hd:(World.fin e).v (D:ℂ)=1)
    (hg:grid D≤Defined E K)
    (hZ:∀ P∈Z,P∈Defined E K)
    (hc:Z.card=J) (hs:(∑ P∈Z,P)=0) (hJ:J<D^2) :
    ∃ t∈Sects E 1 J,OnField E K t ∧
      ∀ P,feeS E 1 J (.fin e) t P = ∏ R∈Z,dst E e P R:=by
  let r (i:Z):=(i:Pt)
  obtain ⟨Q,hQ,hfar⟩:=grid_far hp hd r (by simpa [hc])
  have hgreen:green E (.fin e) Q=1:=by
    by_cases h:Q=0
    · simp [h]
    rw [green_of_ne _ _ h,E.delta_good e hp,E.rho_grid_unit _ hd hQ h]
  have hne (i):r i≠Q:=by
    rintro eq
    simpa [eq] using hfar i
  have hsum : ∑ i,r i=0:=(Finset.sum_attach Z (fun P=>P)).trans hs
  obtain ⟨t,ht,htQ⟩:=SplitS.exists_normalized E 1 J r (by simpa)
    Subtype.val_injective hsum Q hne
  refine ⟨t,ht.mem,?_,?_⟩
  · apply covariant_iff_conj.mpr
    intro g hgK
    refine ht.unique (Sects.conj ht.mem g) ?_ (P:=Q) (by simp [htQ]) ?_
    · intro i
      rw [conjFn,hZ (r i) i.property _ hgK.inv,ht.zero,map_zero]
    · rw [conjFn,hg hQ _ hgK.inv,htQ,map_one]
  · obtain ⟨c,-,he⟩:=ht.factor (.fin e)
    simp_rw [E.delta_good e hp] at he
    have hc':c=1:=by simpa [feeS,htQ,hgreen,hfar] using (he Q).symm
    intro P
    rw [he,hc',one_mul]
    exact Finset.prod_attach Z (dst E e P)
private lemma land_of_probe [NumberField K] {Z:Finset Pt}
    (hf:f∈Sects E 1 J) (hcov:OnField E K f)
    (hZ:Clusters E e (K⊔padQ e) (A e) k Z) (hc:Z.card=J) (hJ:0<J)
    (probe:∀ R∈Z, ∃ Q,dst E e Q R≤rad p ∧
      feeS E 1 J (.fin e) f R<feeS E 1 J (.fin e) f Q) :
    Landed E K A k J e f:=by
  classical
  have:Nonempty Z:=Fintype.card_pos_iff.mp (by rwa [Fintype.card_coe,hc])
  obtain ⟨S,hS,hnear,huniq⟩:=Sects.split_near hf (w := .fin e)
    (fun i:Z=>(i:Pt)) (by simpa) (rad_lt p)
    (fun i j ne=>hZ.sep _ i.property _ j.property (fun eq=>ne (Subtype.ext eq)))
    (fun i=>probe _ i.property)
  refine ⟨exists_allRoots hS, ?_, ?_⟩
  ·
    intro P hP g hg
    obtain ⟨i,rfl⟩:=(hS.eq_zero P).mp hP
    apply huniq i
    · rw [hcov _ (hg.mono le_sup_left),hP,map_zero]
    have hd:=hZ.defined _ i.property
    rw [show E.auto g (S i) - i=E.auto g (S i - i) by rw [map_sub,hd g hg]]
    rw [rho_fin_transport (w := .fin e)]
    · exact hnear i
    apply (hg.mono le_sup_right).pad_norm
    have hs:S i∈Algebraic E:=hS.algebraic (hcov.mono (le_alg K)) i
    have hl:K⊔padQ e≤padAlg e :=
      sup_le ((le_alg K).trans (alg_le_padAlg e)) (padQ_le e)
    exact (mem_defined.mp ((Defined E (padAlg e)).sub_mem
      (Defined.mono (alg_le_padAlg e) hs) (Defined.mono hl hd))).1
  · intro j
    obtain ⟨B,hB,hc,hnearB⟩:=hZ.marks j
    let l:B→Z:=fun i=>⟨i,hB i.property⟩
    have li:Function.Injective l:=fun _ _ he =>
      Subtype.ext (congrArg (fun z:Z=>z.val) he)
    refine ⟨Finset.univ.image (S ∘ l), ?_,fun P hP => ?_⟩
    · rw [Finset.card_image_of_injective _ (hS.inj.comp li),
        Finset.card_univ,Fintype.card_coe,hc]
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hP
    exact ⟨hS.zero (l i),dst_le (hnear (l i)).le (hnearB _ i.property)⟩
lemma force_landing [NumberField K] [Fintype ι]
    (hp:E.Good p) (hA:Marks E K A) (hk:k≤p.val)
    {D:ℕ} (hd:¬ p.val ∣ D) (hg:grid D≤Defined E K)
    (hsize:2*J<D^2) (hJ:Fintype.card ι*k+2≤J)
    (H:ℝ) (e:Pad p) :
    CanForce E K J {b | Tight E K A k J H b} e (Landed E K A k J e):=by
  have hu:=(World.v_nat_unit e D).mpr hd
  have hg':grid D≤Defined E (K⊔padQ e) :=
    hg.trans (Defined.mono le_sup_left)
  obtain ⟨Z,hZ,hc,hs⟩:=exists_clusters hp le_sup_right (hA.defined e)
    (hA.sep e) hk hu hg' hsize hJ
  obtain ⟨t,ht,hcov,he⟩:=template hp hu hg' hZ.defined hc hs (by omega)
  refine ⟨t,ht,hcov,?_,fun f hf hfK hn=>land_of_probe hf hfK hZ hc (by omega) ?_⟩
  · intro P
    rw [he]
    exact Finset.prod_le_one₀ (fun _ _=>dst_nonneg ..) (fun _ _=>dst_one ..)
  intro R hR
  have htR:feeS E 1 J (.fin e) t R=0:=by
    rw [he]
    exact Finset.prod_eq_zero hR (dst_self ..)
  obtain ⟨Q,hQ,h⟩:=hZ.test hR
  have hQR:=hQ.trans_le (rad_sq p).le
  refine ⟨Q,hQR,?_⟩
  rw [← he Q] at h
  have hpow:rad p^3<rad p^2:=by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos (rad_pos p) _) (rad_lt p)
  have small (P) (hP:dst E e P R≤rad p) :
      feeS E 1 J (.fin e) (f-t) P<feeS E 1 J (.fin e) t Q:=by
    rcases h with h | ⟨⟨i,hi⟩,h⟩
    · exact (hn.uniform (fun b hb=>Tight.toCheap hb) P).trans_lt (hpow.trans_le h)
    · have hk':=pow_pos (rad_pos p) k
      exact ((hn P hk'.le (fun b hb=>Tight.disk hb e i P (dst_le hP hi))).trans_lt
        (mul_lt_mul_of_pos_right hpow hk')).trans_le h
  apply probe_of_approx _ (small R (by rw [dst_self];exact (rad_pos p).le)) (small Q hQR)
  rw [htR]
  exact (feeS_nonneg ..).trans_lt (small Q hQR)
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Spectrum Filter
open scoped Topology NumberField
open Flow (Test Read Ctx)
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {v:FinPlace K} {α β:Type}
namespace SpreadCap
variable {f:α→𝓞 K} {z:α→ZMod v.1.val}
open scoped Pointwise in
lemma hit_tag [Finite α] {w:World S v.1 α} {F:Frame S} {b:Band}
    (hz:∀ i, ‖v.2 (f i) - (z i).val‖ < 1)
    (tag:w.Tag F (F.slab b) v.2 1 f) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),w.Hit (bandLabel F b 1) 0 d (fun i=>(z i).val):=by
  have t:Tendsto (b.b * ·) (𝓝[>] 0) (𝓝 0):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul b.b)
  have e:Tendsto (fun d=>Real.exp (-(b.b*d))) (𝓝[>] 0) (𝓝 1):=by
    simpa using t.neg.rexp
  filter_upwards [t.eventually (gt_mem_nhds (Real.log_pos
      (show 1<(v.1.val:ℝ) by exact_mod_cast v.1.property.one_lt))),
    self_mem_nhdsWithin,
    eventually_all.mpr (fun i=>e.eventually (lt_mem_nhds (hz i)))]
    with d hd pos h
  apply World.hit_of_deep (b:=b.b*d) _
    (fun q m=>by rw [zero_add];exact mul_le_mul_of_nonneg_right m.2.le (le_of_lt pos))
  change W.Deep 1 _ (w.M.wact.e F (F.slab b) (w.x.wval (fun i=>(z i).val)))
  rw [W.deep_ghost (j:=0) (by simpa using hd.le)]
  intro i hi
  obtain rfl:i=0:=by omega
  rw [Function.iterate_zero_apply,w.M.ghost_e _ (F.slab_cell b),
    Model.Symbol.ghost_wval,zpow_zero,one_smul,one_mul]
  simp only [map_natCast]
  rw [← sub_zero (w.M.act.e _ _ _),
    ← (w.tag_one _ (F.slab_cell b) v.2 f).mp tag,
    ← map_sub, ← map_sub]
  refine (w.M.contraction _ (F.slab_cell b) _).trans (w.x.bound _ (Real.exp_pos _).le ?_)
  intro i
  rw [Pi.sub_apply,norm_sub_rev]
  exact (h i).le
lemma shrink (b:Band) (r:ℝ) (h:r<b.ell) :
    ∃ j:Band,j.Inside b∧r<j.ell:=by
  have l:Tendsto (b.a + ·) (𝓝[>] (0:ℝ)) (𝓝 b.a):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_add b.a)
  have u:Tendsto (b.b - ·) (𝓝[>] (0:ℝ)) (𝓝 b.b):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_sub b.b)
  obtain ⟨t,h,tlt,pos⟩:=((((u.div l b.pos.ne').log (div_pos b.pos' b.pos).ne').eventually
    (lt_mem_nhds h)).and ((l.eventually_lt u b.lt).and self_mem_nhdsWithin)).exists
  change 0<t at pos
  exact ⟨⟨_,_,add_pos b.pos pos,tlt⟩,⟨lt_add_of_pos_right _ pos,sub_lt_self _ pos⟩,h⟩
def Saving (x:Desk P α) (v:FinPlace K) (f:α→𝓞 K) (r:ℝ) :=
  r≤0 ∨ ∃ b:Band,b.b≤b.a*(v.1.val:ℝ)∧x.Tag b f∧r≤b.ell
lemma economize [Probing P] [Flow.Laws P.flow] {x:Desk P α}
    (hz:∀ i, ‖v.2 (f i) - (z i).val‖ < 1)
    {r r':ℝ} (save:Saving x v f r) (lt:r'<r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),Cap x.ctx (some v) 0 0 (.exact d z)
      ((Real.log v.1.val - r')*d):=by
  have s:=Probing.single x v
  have:=x.finite
  rcases save with r0 | ⟨b,bp,tag,le⟩
  · filter_upwards [self_mem_nhdsWithin] with d (pos:0<d)
    have c:=digit_full (k:=1) s pos.le fun i=>(z i).val
    rw [pow_one] at c
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_one,one_mul] at c
    exact c.enlarge (mul_le_mul_of_nonneg_right (show Real.log v.1.val≤_ - r' from by linarith) pos.le)
  obtain ⟨j,hj,ej⟩:=shrink b _ (lt.trans_le le)
  have jp:=hj.2.trans_le (bp.trans (mul_le_mul_of_nonneg_right hj.1.le (by positivity)))
  let F:Frame S:=Classical.ofNonempty
  filter_upwards [self_mem_nhdsWithin,hit_tag hz (tag v F j hj)] with d (pos:0<d) h
  have c:=digit_save (F:=F) (k:=1) s pos.le jp (f:=fun i=>(z i).val) (by simpa only [Int.cast_natCast] using h)
  rw [pow_one] at c
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_one,one_mul] at c
  exact c.enlarge (mul_le_mul_of_nonneg_right (by gcongr) pos.le)
lemma viaFiber [Finite β] [Flow.Laws P.flow] {x:Desk P α} {d r:ℝ} (hd:0<d)
    (z:α→β) (bal:∀ a b,Nat.card {i // z i=a}=Nat.card {i // z i=b})
    (cap:Cap x.ctx (some v) 0 0 (.exact d z) (r*d)) :
    x.e≤Real.log (Nat.card α) - Real.log (Nat.card β)+r:=by
  have:=x.finite
  obtain ⟨i⟩:=x.nonempty
  have:Nonempty α:=⟨i⟩
  have:Nonempty β:=⟨z i⟩
  let G:={j // z j=z i}
  have:Nonempty G:=⟨⟨i,rfl⟩⟩
  let e:α ≃ β×G:=(Equiv.sigmaFiberEquiv z).symm.trans <|
    (Equiv.sigmaCongrRight fun a=>(Finite.card_eq.mp (bal a (z i))).some).trans
      (Equiv.sigmaEquivProd β G)
  let y:=Prod.snd ∘ e
  rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul,
    Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne'),add_sub_cancel_left]
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,mul_comm d r, ← Q_injective x (some v) hd.le e.injective]
  have bill:=cap (.exact d y)
  rw [zero_add] at bill
  refine (x.ctx.Q_mono _ _ ?_).trans (bill.trans (add_le_add_left ?_ _))
  · rw [Test.exact_le]
    intro j k h
    exact Prod.ext (show z j=z k from h le_rfl (by simp)) (show y j=y k from h le_rfl (by simp))
  · refine (Flow.Laws.aligned _ _ _ hd.le _).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    refine (Flow.Laws.size _ _).trans ?_
    apply Real.log_le_log (by exact_mod_cast Nat.card_pos)
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
variable [Probing P] [Flow.Laws P.flow] {I:Type} [Fintype I] {f:I→α→𝓞 K}
lemma bound (x:Desk P α) {r:I→ℝ} (spread:Spread v f)
    (save:∀ i,Saving x v (f i) (r i)) :
    x.e≤Real.log (Nat.card α) - ∑ i,r i:=by
  obtain ⟨z,hz,bal⟩:=spread
  have tend:Tendsto (fun ε:ℝ => ∑ i,(r i - ε)) (𝓝[>] 0) (𝓝 (∑ i,r i)):=by
    apply tendsto_finsetSum
    intro i _
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
      from tendsto_id'.mpr nhdsWithin_le_nhds).const_sub (r i))
  apply ge_of_tendsto (tend.const_sub _)
  filter_upwards [self_mem_nhdsWithin] with ε (pos:0<ε)
  obtain ⟨d,hd,c⟩:=((eventually_mem_nhdsWithin).and (eventually_all.mpr fun i =>
    economize (hz i) (save i) (sub_lt_self _ pos))).exists
  refine (viaFiber (v:=v) (r := ∑ i,(Real.log v.1.val - (r i - ε))) hd z bal ?_).trans ?_
  · rw [Finset.sum_mul]
    exact Cap.of_sep _ _ c fun _ _ h=>funext h
  · have:NeZero v.1.val:=⟨v.1.property.ne_zero⟩
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=I),Nat.card_eq_fintype_card
      (α:=ZMod _),ZMod.card,Nat.cast_pow,Real.log_pow,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith
lemma ceiling (x:Desk P α) (v:FinPlace K) (b:I→Band) (f:I→α→𝓞 K)
    (hb:∀ i,(b i).b≤(b i).a*(v.1.val:ℝ)) (hs:Spread v f)
    (htag:∀ i,x.Tag (b i) (f i)) :
    x.e≤Real.log (Nat.card α) - ∑ i,(b i).ell :=
  bound x hs fun i => .inr ⟨_,hb i,htag i,le_rfl⟩
end SpreadCap
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k:Kit C}
omit [WAPI] in
lemma span_cases (b:Band) {t:ℝ} (ht : -1<t) (ht':t≤0) :
    span b t≤0 ∨ ∃ e:Band,Shutter b t e∧span b t=e.ell∧e ⊆ b:=by
  have ht1:=ht'.trans_lt zero_lt_one
  have ha:=neg_lt_iff_pos_add'.mp ht
  have hb:=sub_pos.mpr ht1
  have pa:=div_pos b.pos ha
  have pb:=div_pos b.pos' hb
  rcases le_or_gt (b.b/(1-t)) (b.a/(1+t)) with g|g
  · exact .inl (max_le le_rfl (Real.log_nonpos (div_pos pb pa).le
      ((div_le_one pa).mpr g)))
  · let e:Band:=⟨_,_,pa,g⟩
    refine .inr ⟨e,⟨ht,ht1,rfl,rfl⟩,max_eq_right e.ell_pos.le,Band.subset_iff.mpr ⟨?_,?_⟩⟩
    · exact (le_div_iff₀ ha).mpr (mul_le_of_le_one_right b.pos.le (by linarith))
    · exact (div_le_iff₀ hb).mpr (le_mul_of_one_le_right b.pos'.le (by linarith))
open Reel
variable {I:Type} [Fintype I] {b:I→Band} {f:I→α→𝓞 K}
omit [WAPI] [NumberField K] in
lemma mem_array (t:ℝ) (i:I) :
    ⟨b i,f i,t,1⟩∈(Config.shift t (array S b f)).sensors:=by
  rw [array,map_sum,sensors_sum]
  exact Multiset.mem_sum.mpr ⟨i,Finset.mem_univ i,by rw [shift_mask];simp [mask]⟩
namespace Estate
variable [IsGalois ℚ K] (E:Estate k) [Finite α] [Nonempty α]
include E
lemma span_lower (hb:∀ i,(b i).b≤(b i).a*(v.1.val:ℝ)) (hs:Spread v f)
    {t:ℝ} (ht : -1<t) (ht':t≤0) :
    (∑ i,span (b i) t)≤(fresh C α).loss (Config.shift t (array S b f)):=by
  have g:(Config.shift t (array S b f)).Good:=by simp [good_array]
  rw [loss,fresh_e, ← k.desk_e (fresh_ready.upgrade g),le_sub_comm]
  have:=E.grading
  have:=E.probing
  apply SpreadCap.bound _ hs
  intro i
  rcases span_cases (b i) ht ht' with le | ⟨e,h,eqn,sub⟩
  · exact .inl le
  · refine .inr ⟨e, ?_,E.plant fresh_ready.toStock g (mem_array t i) h,eqn.le⟩
    obtain ⟨l,r⟩:=Band.subset_iff.mp sub
    exact r.trans ((hb i).trans (mul_le_mul_of_nonneg_right l (by positivity)))
lemma rate_lower (hb:∀ i,(b i).b≤(b i).a*(v.1.val:ℝ)) (hs:Spread v f) :
    (∑ i,(b i).rate)≤(fresh C α).price .cold (array S b f):=by
  have g (t):(Config.shift t (array S b f)).Good:=by simp [good_array]
  rw [← Config.shift_zero (x:=array S b f)]
  refine Eddy.integrate b (fun t=>(fresh C α).price .cold (Config.shift t _))
    (fun t=>fresh_ready.roll.nonneg (g t)) ?_
  intro s t h st t0
  have sl:=fresh_ready.slope (C:=C) (g s) (t-s)
  rw [Config.shift_shift,add_sub_cancel] at sl
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (E.span_lower hb hs h (st.trans t0)) (sub_nonneg.mpr st)) _) sl
lemma marker (hb:∀ i,(b i).b≤(b i).a*(v.1.val:ℝ)) (hs:Spread v f) :
    ∃ x:Desk k.setup α,Marker x b f:=by
  refine ⟨k.desk (mark_ready (b:=b) (f:=f)), ?_, ?_, ?_⟩
  · intro i
    exact E.plant fresh_ready.toStock good_array
      (by simpa using mem_array (S:=S) (b:=b) (f:=f) 0 i) (shutter_zero _)
  · rw [k.desk_e,mark, ← fresh_e (C:=C),eq_sub_iff_add_eq,add_comm, ← eq_sub_iff_add_eq]
    apply le_antisymm _ (fresh_ready.array_loss (E.arena v) b f)
    simpa [span_zero] using E.span_lower hb hs (by norm_num) le_rfl
  · intro U r d hd c
    rw [k.desk_liquid]
    simpa using mark_ticket (E.rate_lower hb hs) r d hd c
end Estate
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open Wind Set Spectrum MeasureTheory Momentum
open scoped Classical ENNReal
namespace Earshot
variable {ι:Type} [Fintype ι] {S:Scene} (a:Chart S ι) (k:Sector ι) (b:Band)
def scope:Set (frame a).M:=(Frame.slab (frame a) b) ∩ mom ι ⁻¹' interior k.cone
lemma cell:IsCell (scope a k b):=by
  have finite (s:Finset (Face ι)) :
      IsCell ((Frame.slab (frame a) b) ∩ {x | ∀ f∈s,f (mom ι x)<0}):=by
    induction s using Finset.induction_on with
    | empty=>simpa using (frame a).slab_cell b
    | insert f s _ ih =>
      have less:=ih.inter_half (dual ι f) 0 (fun h=>False.elim
        (not_lt_of_ge b.pos.le (by simpa using h.1.1)))
      convert less using 1
      ext y
      simp only [mem_inter_iff,mem_ofPred,Finset.forall_mem_insert]
      change _↔_∧inner ℝ (dual ι f) (y:Space ι)<0
      rw [dual_inner f (y:Space ι)]
      tauto
  convert finite k.faces using 1
  ext y
  simp only [scope,mem_inter_iff,mem_ofPred]
  exact and_congr_right' Sector.interior_cone_faces
lemma slice (j:Set (Slope ι)) (hj:MeasurableSet j) :
    (frame a).mass ((Frame.slab (frame a) b) ∩ (slope ∘ mom ι) ⁻¹' j)=b.mu*(angular ι).real j:=by
  let f:=(Ioo b.a b.b).indicator (fun _=>(1:ℝ≥0∞))
  let γ:=(∫⁻ r,ENNReal.ofReal ((r^2)⁻¹)*f r).toReal
  have integral (s:Set (Slope ι)) (hs:MeasurableSet s) :
      (frame a).mass ((Frame.slab (frame a) b) ∩ (slope ∘ mom ι) ⁻¹' s)=γ*(angular ι).real s:=by
    let Y:Set (Space ι):=(Frame.slab (frame a) b) ∩ (slope ∘ mom ι) ⁻¹' s
    change ((Λ (Space ι)) Y).toReal=_
    have m:MeasurableSet Y:=((frame a).slab_cell b).isOpen.measurableSet.inter
      (hs.preimage (measurable_slope.comp (mom ι).continuous.measurable))
    let g:=s.indicator (fun _=>(1:ℝ≥0∞))
    have e:(Λ (Space ι)) Y = ∫⁻ p,f (mom ι p none)*g (slope (mom ι p)) ∂(Λ (Space ι)):=by
      rw [show (Λ (Space ι)) Y = ∫⁻ p,Y.indicator (fun _=>1) p ∂(Λ (Space ι)) by rw [lintegral_indicator m,
        setLIntegral_const,one_mul]]
      refine lintegral_congr fun p => ?_
      rw [show Y=(fun p:Space ι=>mom ι p none) ⁻¹' Ioo b.a b.b ∩ _ from rfl]
      simp only [f,g,indicator,mem_inter_iff,mem_preimage,Function.comp_apply]
      split_ifs <;> simp_all only [zero_mul,one_mul] <;> tauto
    rw [e,lambda_mul (f:=f) (g:=g) (Measurable.indicator measurable_const measurableSet_Ioo)
      (fun _ h=>indicator_of_notMem (s:=Ioo b.a b.b) (fun u=>(b.pos.trans u.1).not_ge h) _)
      (Measurable.indicator measurable_const hs),ENNReal.toReal_mul]
    rw [show ∫⁻ p,g p ∂angular ι=angular ι s by unfold g;rw [lintegral_indicator hs,
      setLIntegral_const,one_mul]]
    rfl
  have:b.mu=γ:=by
    simpa [Frame.mass_slab] using integral _ MeasurableSet.univ
  rw [this]
  exact integral j hj
lemma mass:(frame a).mass (scope a k b)≤k.mass*b.mu:=by
  rw [mul_comm,Sector.mass, ← slice a b k k.compact.measurableSet]
  apply measureReal_mono
  · intro x hx
    exact ⟨hx.1,(Sector.cone_iff (b.pos.trans hx.1.1)).mp (interior_subset hx.2)⟩
  · exact ((measure_mono inter_subset_left).trans_lt
      (by rw [Frame.measure_slab];exact ENNReal.ofReal_lt_top)).ne
end Earshot
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
variable [NumberField K]
open scoped Topology Classical
lemma pulse (v:Row K) :
    ∃ h:ℕ→K,(∀ n,Half (h n)) ∧ ∀ σ:Arch K,
      Tendsto (fun n=>σ (h n)) atTop (𝓝 (if row σ=v then 1 else 0)):=by
  let target (n:ℕ) (σ):=if row σ=v then (2:ℝ)^n else 0
  let y (n:ℕ):𝓞 K:=HR.approx (target n)
  refine ⟨fun n=>y n/(2:K)^n,fun n=>⟨n,y n,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))⟩, ?_⟩
  intro σ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _=>norm_nonneg _) ?_
    ((tendsto_pow_atTop_atTop_of_one_lt (show 1<(2:ℝ) by norm_num)).const_div_atTop (HR.rad K))
  intro n
  let z:𝓞 K:=if row σ=v then 1 else 0
  have bound (τ:Arch K) (ht:row τ=row σ) :
      |har τ (y n - 2^n*z)| ≤ HR.rad K:=by
    have e:(2:ℝ)^n*har τ z=target n τ:=by
      dsimp [z,target]
      rw [ht]
      split <;> simp [har_def,hart_def]
    rw [map_sub,har_pow,e]
    exact HR.approx_close _ _
  have h:=norm_le_har (bound σ rfl) (bound _ (row_star _))
  have e:σ z=if row σ=v then 1 else 0:=by
    unfold z
    split <;> simp
  rw [← e,map_div₀,map_pow,map_ofNat,div_sub' (pow_ne_zero _ (by norm_num)),norm_div,
    norm_pow,Complex.norm_ofNat]
  gcongr
  change ‖σ ((y n:K) - 2^n*z)‖ ≤ _ at h
  simpa [map_ofNat] using h
lemma partition :
    ∃ h:ℕ→Row K→K,(∀ n, ∑ v,h n v=1)∧(∀ n v,Half (h n v)) ∧
      ∀ (σ:Arch K) v,Tendsto (fun n=>σ (h n v)) atTop (𝓝 (if row σ=v then 1 else 0)):=by
  choose p hp ht using (pulse (K:=K))
  obtain ⟨r⟩:=(inferInstance:Nonempty (Row K))
  let fixup n:=1 - ∑ v,p v n
  have hfix n:Half (fixup n):=Half.one.sub (Half.sum (fun v _=>hp v n))
  refine ⟨fun n v=>p v n+if v=r then fixup n else 0,fun n => ?_,fun n v => ?_, ?_⟩
  · simp [Finset.sum_add_distrib,fixup]
  · apply (hp v n).add
    split
    · exact hfix n
    · exact Half.zero
  intro σ v
  have hlim:Tendsto (fun n=>σ (fixup n)) atTop (𝓝 0):=by
    simpa [fixup] using
      (tendsto_finsetSum Finset.univ (fun v _=>ht v σ)).const_sub 1
  by_cases hv:v=r
  · simpa [hv] using (ht v σ).add hlim
  · simpa [hv] using ht v σ
lemma mix {I:Type} [Finite I] (x:I→Row K→K)
    (hx:∀ i v,Half (x i v)) {ε:ℝ} (hε:0<ε) :
    ∃ h:Row K→K, ∑ v,h v=1 ∧
      (∀ i (σ:Arch K), ‖σ (∑ v,h v*x i v)‖ ≤ ‖σ (x i (row σ))‖ + ε) ∧
      ∀ᶠ k:ℕ in atTop, ∀ i, ∃ y:𝓞 K,2^k*(∑ v,h v*x i v)=(y:K):=by
  obtain ⟨h,sum,half,ht⟩:=partition (K:=K)
  have good:∀ᶠ n in atTop, ∀ i (σ:Arch K),
      ‖σ (∑ v,h n v*x i v)‖ ≤ ‖σ (x i (row σ))‖ + ε:=by
    refine eventually_all.mpr (fun i=>eventually_all.mpr fun σ => ?_)
    have hl:Tendsto (fun n=>σ (∑ v,h n v*x i v)) atTop (𝓝 (σ (x i (row σ)))):=by
      simpa using tendsto_finsetSum Finset.univ (fun v _=>(ht σ v).mul_const (σ (x i v)))
    exact hl.norm.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨n,hn⟩:=good.exists
  exact ⟨h n,sum n,hn,eventually_all.mpr fun i =>
    (Half.sum (fun v _=>(half n v).mul (hx i v))).eventually⟩
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open WPrism Wind Spectrum DeskTheory
open OAI.NumberTheory.RankCircuits.Flow (Ctx Test)
open NumberField
namespace Earshot
variable {ι:Type} [Fintype ι] {S:Scene} {p:Nat.Primes}
variable {F:Type} [Field F] [NumberField F] {G:Setup F S} {C:Ctx G.flow} {v:FinEmb F p}
def Baffled (C:Ctx G.flow) (v:FinEmb F p) (a:Chart S ι) (k:Sector ι)
    {A:Type} (x:C.Ω→A):Prop :=
  ∀ ⦃t w⦄, Attest C v t w →
    ∀ ⦃U:Set (Space ι)⦄, IsCell U→PosBand U →
    ∀ f∈k.faces,(∀ q∈U,0<f (mom ι q)) →
    ∀ g:A→Ainf p,w.proj (frame a) U (g ∘ x)=0
variable {a:Chart S ι} {k:Sector ι} {b:Band} {m:ℕ} {h:ℝ}
variable {A:Type} {x:C.Ω→A} {g:A→Ainf p}
def coneLabel (a:Chart S ι) (k:Sector ι) (b:Band) (m:ℕ):WLabel S where
  F:=frame a
  U:=scope a k b
  cell:=cell ..
  pos:=ANG.slab_positive (frame a) Set.inter_subset_left
  k:=m
lemma hears_band (hv:Baffled C v a k x) {t w} (att:Attest C v t w)
    (hit:w.Hit (coneLabel a k b m) 0 h (g ∘ x)) :
    w.Hit (bandLabel (frame a) b m) 0 h (g ∘ x):=by
  rw [hit_def] at hit ⊢
  intro V c s t d
  refine ANG.or_cone c k (fun q=>ANG.slab_away _ _ (s q))
    (fun U=>W.Deep m t (w.proj (frame a) U (g ∘ x))) ?_ ?_ ?_
  · intro _ _ _ _ cut l r
    rw [← ANG.proj_cut w (frame a) cut (g ∘ x)]
    exact l.add r
  · intro U u cu f mf out
    rw [hv att cu (ANG.slab_positive (frame a) (b:=b) (u.trans s)) _ mf out]
    exact W.deep_zero
  · intro U u cu cone
    exact hit U cu (fun q mq=>⟨s (u mq),cone q mq⟩) t (fun q mq=>d q (u mq))
lemma hears_cone {α:Type} {w:World S p α} {t} {f}
    (hit:w.Hit (bandLabel (frame a) b m) t h f) :
    w.Hit (coneLabel a k b m) t h f:=by
  rw [hit_def] at *
  exact fun V c s=>hit V c (fun _ q=>(s q).1)
variable [Flow.Laws G.flow] [Probing G]
lemma pay_probe (hv:Baffled C v a k x) {t w} (att:Attest C v t w) {μ} (hn:0≤μ)
    (pHit:w.Hit (bandLabel (frame a) b (m-1)) 0 h (g ∘ x))
    (uHit:w.Hit (bandLabel (frame a) b m) (-μ) h (g ∘ x)) :
    Pays C v t (.probe h (bandLabel (frame a) b m) (g ∘ x)) (k.mass*(b.mu*μ)):=by
  let charge:=(m - (m-1):ℕ)*((frame a).mass (scope a k b)*μ)
  let localTest:Sheet S p C.Ω := .probe h (coneLabel a k b m) (g ∘ x)
  have localPays:Pays C v t localTest charge:=by
    intro z
    have hp:=hears_cone (k:=k) pHit
    have hu:=hears_cone (k:=k) uHit
    simpa only [mul_zero,add_zero] using!
      att.add_probe z h (coneLabel a k b m) (g ∘ x) μ 0 (m-1) (Nat.sub_le ..)
        (fun _ _=>by simpa only [mul_zero,add_zero])
        (by rw [sub_zero];exact hp) (by simpa only [sub_zero])
  have low:charge≤k.mass*(b.mu*μ):=by
    have nn:0≤(frame a).mass (scope a k b):=MeasureTheory.measureReal_nonneg
    rw [← mul_assoc]
    refine (mul_le_of_le_one_left (mul_nonneg nn hn) ?_).trans
      (mul_le_mul_of_nonneg_right (mass a k b) hn)
    exact_mod_cast show m - (m - 1)≤1 by omega
  refine (localPays.relax low).then_free ?_
  obtain ⟨w',att'⟩:=attest C v localTest
  exact Checks.probe.free att' (hears_band hv att' (Checks.probe.forces_self att'))
end Earshot
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Pane
variable {P} (D:P.Pane) {ι:Type}
lemma socle (Y:Submodule P.R P.R)
    (hp:∀ y∈Y,(p.val:P.R)*y∈D.ideal)
    (hu:∀ y∈Y,P.u*y∈D.ideal):rix D.ideal Y≤P.q:=by
  let p':=(p.val:P.R)
  let t:=p'^(D.k-1)*P.u^(D.d-1)
  have pt:p'*t∈D.ideal :=
    box_of_dvd _ (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (show D.k≤D.k-1+1 by omega)) _ |>.trans (by
        rw [pow_succ',mul_assoc]))
  have ut:P.u*t∈D.ideal:=by
    rw [show P.u*t=p'^(D.k-1)*P.u^(D.d-1+1) by dsimp [t];ring]
    exact box_of_dvd_right _ (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  obtain ⟨ne,le⟩:=rix_annex_le pt ut
  refine (rix_le ne le_rfl ?_).trans le
  intro y hy
  by_cases k:D.k=0
  · exact Submodule.mem_sup_left (box_of_dvd _ (by simp [k]))
  by_cases d:D.d=0
  · exact Submodule.mem_sup_left (box_of_dvd_right _ (by simp [d]))
  let a:=p'^(D.k-1)
  let b:=P.u^(D.d-1)
  have I:D.ideal=box (a*p') (P.u*b):=by
    dsimp [a,b];rw [← pow_succ, ← pow_succ',Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega)]
    rfl
  have eq:P.u*b=P.u^D.d:=by dsimp [b];rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [eq] at I
  obtain ⟨l,m,e⟩:=mem_box.mp ((P.baseBi.pow D.d).symm.box_cancel (a:=a) |>.mp
    (show p'*y∈_ from by rw [box_comm,mul_comm p' a, ← I];exact hp y hy))
  have L:P.u^D.d*l∈D.ideal:=box_of_dvd_right _ (dvd_mul_right ..)
  have M:a*(P.u*m)∈D.ideal:=by
    have h:=sub_mem (hu y hy) (D.ideal.mul_mem_left P.u L)
    rwa [e,mul_add,add_sub_cancel_left,mul_left_comm] at h
  rw [I,box_comm,(P.baseBi.powers (D.k-1) D.d).symm.box_cancel,box_comm, ← eq,
    P.baseBi.box_cancel] at M
  obtain ⟨r,s,rfl⟩:=mem_box.mp M
  rw [e,mul_add, ← mul_assoc a, ← mul_assoc a]
  refine add_mem (Submodule.mem_sup_left L)
    (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
  · rw [I];exact box_of_dvd _ (dvd_mul_right ..)
  · rw [mul_comm]
    exact Submodule.mem_span_singleton.mpr ⟨s,rfl⟩
variable [Fintype ι] {X Y:Subspace P ι}
def dual (X:Subspace P ι):Subspace P ι:={
  carrier:={r | ∀ x∈X,r ⬝ᵥ x∈D.ideal}
  zero_mem' _ _:=by rw [zero_dotProduct];exact zero_mem _
  , add_mem' h k _ m:=by rw [add_dotProduct];exact add_mem (h _ m) (k _ m)
  smul_mem' s _ h _ m:=by rw [smul_dotProduct];exact D.ideal.smul_mem _ (h _ m)
}
lemma in_dual {r}:r∈D.dual X ↔ ∀ x∈X,r ⬝ᵥ x∈D.ideal:=Iff.rfl
lemma dual_anti (h:X≤Y):D.dual Y≤D.dual X :=
  fun _ k _ m=>k _ (h m)
lemma dual_flip:X≤D.dual Y↔Y≤D.dual X :=
  ⟨fun h _ y _ x=>by rw [dotProduct_comm];exact h x _ y,
   fun h _ y _ x=>by rw [dotProduct_comm];exact h x _ y⟩
lemma floor_dual (X:Subspace P ι):D.floor ι≤D.dual X :=
  fun _ h _ _=>sum_mem fun _ _=>D.ideal.mul_mem_right _ (mem_lanes.mp h _)
lemma dual_floor:D.dual (D.floor ι) = ⊤ :=
  top_unique (D.dual_flip.mpr (D.floor_dual _))
lemma dual_top:D.dual (⊤ : Subspace P ι)=D.floor ι:=by
  classical
  refine le_antisymm (fun r h=>mem_lanes.mpr fun i => ?_) (D.floor_dual _)
  simpa using h (Pi.single i 1) Submodule.mem_top
lemma dual_step {x} (h:Step X x):rix (D.dual (annex X x)) (D.dual X)≤P.q:=by
  let f:(ι→P.R) →ₗ[P.R] P.R:=dotProductBilin P.R P.R x
  have e (s:ι→P.R):f s=s ⬝ᵥ x:=dotProduct_comm ..
  have kill (c:P.R) (k:c•x∈X):∀ y∈(D.dual X).map f,c*y∈D.ideal:=by
    rintro _ ⟨s,hs,rfl⟩
    rw [e, ← smul_eq_mul, ← dotProduct_smul]
    exact hs _ k
  suffices rix (D.dual (annex X x)) (D.dual X)=rix D.ideal ((D.dual X).map f) from
    this.le.trans (D.socle _ (kill _ h.p) (kill _ h.u))
  rw [← rix_comap]
  apply rix_congr
  intro s hs
  rw [Submodule.mem_comap,e]
  constructor
  · exact fun k=>k _ (annex_le.mp le_rfl).2
  · intro k y hy
    rcases Submodule.mem_sup.mp hy with ⟨a,ha,b,hb,rfl⟩
    rcases Submodule.mem_span_singleton.mp hb with ⟨c,rfl⟩
    rw [dotProduct_add,dotProduct_smul]
    exact add_mem (hs _ ha) (D.ideal.smul_mem _ k)
lemma dual_le (h:D.floor ι≤X) (k:X≤Y) :
    rix (D.dual Y) (D.dual X)≤rix X Y:=by
  refine D.induct (fun A B=>rix (D.dual B) (D.dual A)≤rix A B)
    (fun _ _=>by simp [rix_of_le]) ?_ h k
  intro A x B h s b ih
  have a:A≤annex A x:=le_sup_left
  rw [← rix_mul a b,s.rix_annex,mul_comm,
    ← rix_mul (D.dual_anti b) (D.dual_anti a)]
  exact Nat.mul_le_mul ih (D.dual_step s)
private lemma equal_piece {a b x y n:ℕ} (h:x≤a) (k:y≤b)
    (ne:y≠0) (e:a*b=n) (f:y*x=n):x=a:=by
  by_contra z
  have:x*y<a*b:=(Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne h z)
    (Nat.pos_of_ne_zero ne)).trans_le (Nat.mul_le_mul_left _ k)
  rw [e,mul_comm,f] at this
  exact lt_irrefl _ this
lemma rix_dual_top (h:D.floor ι≤X):rix (D.dual X) ⊤ = rix (D.floor ι) X:=by
  have a:=D.dual_le le_rfl h
  have b:=D.dual_le h le_top
  rw [D.dual_floor] at a
  rw [D.dual_top] at b
  exact equal_piece a b (D.finite le_rfl _) (rix_mul h le_top)
    (rix_mul (D.floor_dual X) le_top)
lemma rix_dual (h:D.floor ι≤X) (k:X≤Y) :
    rix (D.dual Y) (D.dual X)=rix X Y:=by
  apply mul_right_cancel₀ (D.finite (D.floor_dual X) ⊤)
  rw [rix_mul (D.dual_anti k) le_top,D.rix_dual_top (h.trans k),D.rix_dual_top h,
    mul_comm,rix_mul h k]
lemma dual_dual (h:D.floor ι≤X):D.dual (D.dual X)=X:=by
  have a:X≤D.dual (D.dual X):=D.dual_flip.mpr le_rfl
  refine le_antisymm (rix_one.mp (mul_right_cancel₀ (D.finite (h.trans a) ⊤) ?_)) a
  rw [one_mul,rix_mul a le_top,D.rix_dual_top (D.floor_dual _), ← D.rix_dual h le_top,
    D.dual_top]
lemma len_dual (h:D.floor ι≤X) (k:X≤Y) :
    P.len (D.dual Y) (D.dual X)=P.len X Y:=by rw [len,len,D.rix_dual h k]
end Pane
end OAI.NumberTheory.RankCircuits.WPrism
end
