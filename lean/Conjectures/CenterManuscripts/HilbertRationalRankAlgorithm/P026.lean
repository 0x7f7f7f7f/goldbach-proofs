import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Box
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Zeta_FreeEuler
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_DeskTheory_InverseSum
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_EC_Fix
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P017
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P021
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P023
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P025
import Mathlib
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Logic.Function.DependsOn
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.AdjoinRoot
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
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
variable {E:Geo} {T:Twist E} {p:Nat.Primes} {e:Pad p} {g:AutC} {P:Pt}
  {m:ℕ} [Pads]
lemma rho_inertia (good:E.Good p) (hP:P∈Defined E (padAlg e)) (hg:g∈inertia e) :
    E.rho (.fin e) (E.auto g P - P)<1:=by
  obtain ⟨hx,hy⟩:=mem_defined.mp hP
  have eq:E.rho (.fin e) (E.auto g P)=1↔E.rho (.fin e) P=1:=by
    have e1:(World.fin e).v (g (E.T.x P))=(World.fin e).v (E.T.x P) :=
      (fixes_padQ_of_inertia hg).pad_norm hx
    rw [Model.rho_eq_one,Model.rho_eq_one,E.auto_x,e1]
    simp
  by_cases h:E.rho (.fin e) P=1
  · have b:=E.xy_lower _ (eq.mpr h) h
    rw [good.unit,Real.sqrt_one,one_mul,E.auto_x,E.auto_y] at b
    obtain ⟨ix,iy⟩:=E.xy_int _ h
    exact b.trans_lt (max_lt (Pads.residue hg hx ix) (Pads.residue hg hy iy))
  · apply (E.rho_sub_rules _ _ _).1.trans_lt
    rw [show (World.fin e).loss 2=1 from rfl,one_mul]
    exact max_lt ((E.rho_le_one ..).lt_of_ne (mt eq.mp h)) ((E.rho_le_one ..).lt_of_ne h)
lemma auto_inertia (good:E.Good p) (prime:¬ p.val ∣ m)
    (hP:P∈Algebraic E) (hg:g∈inertia e)
    (h:E.auto g P - P∈grid m) :
    E.auto g P=P:=by
  rw [← sub_eq_zero]
  by_contra ne
  exact (rho_inertia good (Defined.mono (alg_le_padAlg _) hP) hg).ne
    (E.rho_grid_unit _ ((World.v_nat_unit ..).mpr prime) h ne)
lemma unram_gridField [NeZero m] (good:E.Good p) (prime:¬ p.val ∣ m) :
    Unram (gridField E m) p :=
  Pads.unram_iff_inertia.mpr fun _ g hg=>fixes_gridField.mpr fun _ hp =>
    auto_inertia good prime (grid_algebraic _ _ hp) hg
      ((grid _).sub_mem ((E.auto_grid g).mpr hp) hp)
lemma Twist.rho_inertia (T:Twist E) (good:E.Good p) (hP:P∈Algebraic E) (hg:g∈inertia e) :
    E.rho (.fin e) (T.twist g P - P)<1:=by
  have H:=OAI.NumberTheory.RFS.rho_inertia good ((OAI.NumberTheory.RFS.Defined E _).sub_mem
    (OAI.NumberTheory.RFS.Defined.mono (alg_le_padAlg e) hP) (T.ctr_mem_padAlg e)) hg
  rw [← T.sub_twist,T.defined_ctr e g (fixes_padQ_of_inertia hg),
    sub_sub_sub_cancel_right] at H
  exact H
lemma Twist.twist_inertia (good:E.Good p) (prime:¬ p.val ∣ m)
    (hP:P∈Algebraic E) (hg:g∈inertia e)
    (h:T.twist g P - P∈grid m) :
    T.twist g P=P:=by
  rw [← sub_eq_zero]
  by_contra ne
  exact (T.rho_inertia good hP hg).ne (E.rho_grid_unit _ ((World.v_nat_unit ..).mpr prime) h ne)
lemma Twist.Killed.coc_inertia (k:T.Killed m) (good:E.Good p) (prime:¬ p.val ∣ m)
    (hg:g∈inertia e) :
    T.coc g=0:=by
  rw [← T.twist_zero]
  exact Twist.twist_inertia good prime (Algebraic E).zero_mem hg
    (by simpa only [sub_zero,Twist.twist_zero,mem_grid] using k g)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module Real
variable (E:Geo)
private lemma gridField_step (m n:ℕ) [NeZero m] [NeZero n] (hmn:m ∣ n) :
    ∃ t:ℕ,finrank ℚ (gridField E (n*m)) ∣ finrank ℚ (gridField E n)*m^t:=by
  let H:=fixer (gridField E n)
  have fix (g:H) {P} (hp:P∈grid n):E.auto g P=P :=
    fixes_gridField.mp g.property P hp
  let d (g:H) (P:Grid (n*m)):Grid m :=
    ⟨E.auto g P - P,mem_grid.mpr (by
      have h:m•(P:Pt)∈grid n:=mem_grid.mpr (by rw [← mul_smul];exact P.property)
      rw [smul_sub, ← map_nsmul,fix g h,sub_self])⟩
  obtain ⟨K,hK,D,F⟩:=Aut.kill (Multiplicative.ofAdd ∘ d) (by
    intro g h
    change d (g*h)=d g+d h
    funext P
    apply Subtype.ext
    have e:E.auto g (E.auto h P - P)=E.auto h P - P:=fix g (grid_mono hmn (d h P).property)
    rw [map_sub] at e
    change E.auto (g.val*h.val) P - P=E.auto g P - P+(E.auto h P - P)
    rw [E.auto_mul, ← e]
    abel)
  change _ ∣ _*Nat.card (Grid (n*m)→Grid m) at D
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=Grid m),Grid.card,← pow_mul] at D
  have sub:K≤fixer (gridField E (n*m)):=by
    intro g hg
    apply fixes_gridField.mpr
    intro P hp
    apply sub_eq_zero.mp
    exact congrArg (fun y=>(Multiplicative.toAdd y ⟨P,hp⟩).val) (F g hg)
  rw [← index_fixer, ← index_fixer]
  exact ⟨_,(Subgroup.index_dvd_of_le sub).trans D⟩
lemma finrank_gridField_pow_dvd (m:ℕ) [NeZero m] (k:ℕ) :
    ∃ t:ℕ,finrank ℚ (gridField E (m^k)) ∣ finrank ℚ (gridField E m)*m^t:=by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero,mul_one, ← index_fixer, ← index_fixer]
    exact Subgroup.index_dvd_of_le (fixer_le.mpr (gridField_mono (one_dvd _)))
  | succ k ih =>
    by_cases hk:k=0
    · exact ⟨0,by rw [hk,Nat.zero_add,pow_one,pow_zero,mul_one]⟩
    obtain ⟨t,h⟩:=ih
    obtain ⟨u,d⟩:=gridField_step E m (m^k) (dvd_pow_self _ hk)
    refine ⟨t+u, ?_⟩
    rw [pow_succ,pow_add, ← mul_assoc]
    exact d.trans (mul_dvd_mul_right h _)
lemma cp_norm_nat_dvd {m n:ℕ} (h:m ∣ n) (p:Nat.Primes) :
    ‖(n:Cp p)‖ ≤ ‖(m:Cp p)‖ := by
  obtain ⟨k,rfl⟩:=h
  rw [Nat.cast_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (natCast_mem (cpInt p) k)
lemma neg_log_cp_norm_nat {m:ℕ} (hm:m≠0) (p:Nat.Primes) :
    -log ‖(m:Cp p)‖ ≤ log m:=by
  simpa using PadTrace.nat_log_sum hm {p}
lemma diffLog_gridField_pow (m:ℕ) [NeZero m] (k:ℕ)
    (p:Nat.Primes) (prime:¬ p.val ∣ m) :
    diffLog (gridField E (m^k)) p ≤
      log p.val - log ‖(finrank ℚ (gridField E m):Cp p)‖ := by
  apply PadTrace.diff_bound.trans
  obtain ⟨t,h⟩:=finrank_gridField_pow_dvd E m k
  have d:=cp_norm_nat_dvd h p
  rw [Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,
    cp_norm_nat_unit.mpr prime,one_pow,mul_one] at d
  apply sub_le_sub_left (log_le_log _ d)
  exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr finrank_pos.ne')
lemma log_finrank_gridField_le (m:ℕ) [NeZero m] :
    log (finrank ℚ (gridField E m))≤4*log m:=by
  have h:=log_le_log (Nat.cast_pos.mpr finrank_pos)
    (Nat.cast_le.mpr (finrank_gridField_le E m))
  rwa [Nat.cast_pow,log_pow,Nat.cast_ofNat] at h
lemma localDiff_gridField_pow [Pads] (m:ℕ) [NeZero m] (k:ℕ)
    {p:Nat.Primes} (e:Pad p) (prime:¬ p.val ∣ m) :
    localDiff (gridField E (m^k)) e≤log p.val+4*log m:=by
  rw [Pads.localDiff_galois]
  apply (diffLog_gridField_pow E m k p prime).trans
  rw [sub_eq_add_neg]
  gcongr
  exact (neg_log_cp_norm_nat finrank_pos.ne' _).trans (log_finrank_gridField_le E m)
lemma rdLog_bound (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (S:Finset Nat.Primes) (m:ℕ) [NeZero m]
    (h:∀ p∉S, ¬ p.val ∣ m→Unram K p) :
    rdLog K≤log (finrank ℚ K)+(∑ p∈S,log p.val)+log m:=by
  classical
  obtain ⟨U,hU⟩:=out_finset (cofinite_nat_unit (NeZero.ne m))
  let T:=(U \ S).filter fun p=>p.val ∣ m
  have hd:Disjoint S T:=Finset.disjoint_left.mpr fun p hp hT =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hT).1).2 hp
  have hu:∀ p∉S ∪ T,Unram K p:=by
    intro p hp
    have hs:p∉S:=fun hs=>hp (Finset.mem_union_left _ hs)
    refine h p hs fun d=>hp (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_,hs⟩,d⟩))
    exact by_contra fun n=>cp_norm_nat_unit.mp (hU p n) d
  apply (PadTrace.rd_bound _ hu).trans
  rw [Finset.sum_union hd, ← add_assoc]
  gcongr
  apply le_trans _ (PadTrace.nat_log_sum (NeZero.ne m) T)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have b:=cp_norm_nat_dvd (Finset.mem_filter.mp hp).2 p
  rw [cp_norm_p] at b
  have l:=log_le_log (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m))) b
  rw [log_inv] at l
  exact le_neg.mpr l
lemma rdLog_gridField [Pads] (S:Finset Nat.Primes)
    (good:∀ p∉S,E.Good p) (m:ℕ) [NeZero m] :
    rdLog (gridField E m)≤(∑ p∈S,log p.val)+5*log m:=by
  apply (rdLog_bound _ S m (fun p hp=>unram_gridField (good p hp))).trans
  linarith only [log_finrank_gridField_le E m]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Twist
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module
variable {E:Geo} (T:Twist E) (m:ℕ)
def splitting:Amb:=T.field (gridField E m) 0
instance [NeZero m]:NumberField (T.splitting m) :=
  T.numberField_field _ (Algebraic E).zero_mem
lemma defined_splitting:T.Defined (T.splitting m) 0 :=
  T.defined_field _ (Algebraic E).zero_mem
lemma grid_splitting:grid m≤OAI.NumberTheory.RFS.Defined E (T.splitting m) :=
  gridField_le.mp (T.le_field _ _)
lemma fixes_splitting {g:AutC} :
    Fixes g (T.splitting m)↔Fixes g (gridField E m)∧T.coc g=0:=by
  rw [splitting,T.fixes_field_iff (Algebraic E).zero_mem,twist_zero]
namespace Killed
variable {T m} [NeZero m]
lemma galois_splitting (k:T.Killed m):IsGalois ℚ (T.splitting m):=by
  apply isGalois_of_conj
  intro g f h
  rw [fixes_splitting] at h ⊢
  constructor
  · intro x hx
    change g.symm (f (g x))=x
    rw [h.1 _ (map_mem_galois _ g hx),g.symm_apply_apply]
  · rw [mul_assoc,coc_mul,coc_mul,h.2,zero_add,
      fixes_gridField.mp h.1 _ (mem_grid.mpr (k g)),
      ← coc_mul,inv_mul_cancel,coc_one]
lemma finrank_splitting (k:T.Killed m):finrank ℚ (T.splitting m) ≤ m^6:=by
  rw [splitting,T.finrank_field _ (Algebraic E).zero_mem,
    show m^6=m^2*m^4 by ring]
  refine Nat.mul_le_mul ?_ (finrank_gridField_le E m)
  have hf:(grid m:Set Pt).Finite:=inferInstanceAs (Finite (Grid m))
  apply le_trans (Set.ncard_le_ncard _ hf)
  · rw [← Nat.card_coe_set_eq]
    exact (Nat.card_eq_fintype_card (α:=Grid m) |>.trans Grid.card).le
  rintro _ ⟨⟨g,_⟩,rfl⟩
  change T.twist g 0∈grid m
  rw [twist_zero]
  exact k g
lemma log_finrank_splitting (k:T.Killed m) :
    log (finrank ℚ (T.splitting m))≤6*log m:=by
  have h:=log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr k.finrank_splitting)
  rwa [Nat.cast_pow,log_pow,Nat.cast_ofNat] at h
lemma unram_splitting [Pads] (k:T.Killed m) {p:Nat.Primes} (good:E.Good p)
    (prime:¬ p.val ∣ m):Unram (T.splitting m) p :=
  Pads.unram_iff_inertia.mpr fun e g hg =>
    (T.fixes_splitting m).mpr
      ⟨Pads.unram_iff_inertia.mp (unram_gridField good prime) e g hg,
       k.coc_inertia good prime hg⟩
lemma rdLog_splitting [Pads] (k:T.Killed m) (S:Finset Nat.Primes)
    (good:∀ p∉S,E.Good p) :
    rdLog (T.splitting m)≤(∑ p∈S,log p.val)+7*log m:=by
  have:=k.galois_splitting
  apply (rdLog_bound _ S m (fun p hp=>k.unram_splitting (good p hp))).trans
  linarith only [k.log_finrank_splitting]
end Killed
end OAI.NumberTheory.RFS.Twist
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits EC Real Module
open NumberField in
private lemma finite_bounded_rdLog (d:ℕ) (r:ℝ) :
    {K:Amb | ∃ _:NumberField K,finrank ℚ K≤d∧rdLog K≤r}.Finite:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (exp (|r| * d))
  apply ((finite_of_discr_bdd ℂ N).image Subtype.val).subset
  rintro K ⟨_,hK,h⟩
  have hlog:log |(discr K:ℝ)| ≤ |r| * d:=by
    apply le_trans (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos) |>.mp (h.trans (le_abs_self r)))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (abs_nonneg _)
  rw [log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))] at hlog
  have : |discr K| ≤ N:=by exact_mod_cast hlog.trans hN.le
  exact ⟨⟨K,inferInstance⟩,this,rfl⟩
namespace Twist
variable (E:Geo) (m:ℕ) [NeZero m]
private lemma finite_fixed (K:Amb) [NumberField K] :
    {x | ∃ T:Twist E,T.Killed m∧T.Defined K 0∧T.toClass=x}.Finite:=by
  choose f hf using embC_surjective K
  let code (c:(K →ₐ[ℚ] ℂ)→Grid m):AutC→Pt :=
    fun g=>c (embC K g)
  apply (Set.finite_range (fun c=>mkClass E (code c))).subset
  rintro _ ⟨T,hk,hK,rfl⟩
  refine ⟨(fun i=>⟨_,mem_grid.mpr (hk (f i))⟩),congrArg (mkClass E) (funext fun g => ?_)⟩
  change T.coc (f (embC K g))=T.coc g
  rw [← twist_zero, ← twist_zero]
  exact hK.twist_congr fun x hx=>DFunLike.congr_fun (hf _) ⟨x,hx⟩
variable [Pads]
lemma finite_period :
    {x | ∃ T:Twist E,m•T.toClass=0∧T.toClass=x}.Finite:=by
  have hS:{p | ¬ E.Good p}.Finite:=cofinite_good E
  let S:=hS.toFinset
  have good:∀ p∉S,E.Good p:=fun p hp=>by
    by_contra h
    exact hp (hS.mem_toFinset.mpr h)
  let cost:=(∑ p∈S,log p.val)+7*log m
  let A (K:Amb):={x | ∃ T:Twist E,T.Killed m∧T.Defined K 0∧T.toClass=x}
  apply ((finite_bounded_rdLog (m^6) cost).biUnion (t:=A) (by
    rintro K ⟨_,_⟩
    exact finite_fixed E m K)).subset
  rintro _ ⟨V,hV,rfl⟩
  obtain ⟨T,hTv,k⟩:=V.exists_killed m hV
  exact Set.mem_iUnion₂.mpr ⟨T.splitting m,
    ⟨inferInstance,k.finrank_splitting,k.rdLog_splitting S good⟩,
    T,k,T.defined_splitting m,hTv⟩
end Twist
open Filter
lemma reduceToUnbounded [Pads]
    (h:∀ E:Geo, ∀ᶠ m in atTop, ∀ T:Twist E,T.period=m → ¬T.Killed m) :
    MainStatement:=by
  apply reduceToTwists
  intro E
  obtain ⟨N,hN⟩:=eventually_atTop.mp (h E)
  have:NeZero N.factorial:=⟨N.factorial_pos.ne'⟩
  apply (Twist.finite_period E N.factorial).subset
  rintro _ ⟨T,rfl⟩
  have:NeZero T.period:=⟨T.period_pos.ne'⟩
  have lt:T.period<N:=by
    by_contra! ge
    obtain ⟨U,hU,k⟩:=T.exists_killed T.period (addOrderOf_nsmul_eq_zero _)
    exact hN _ ge U (congrArg addOrderOf hU) k
  refine ⟨T,?_,rfl⟩
  obtain ⟨n,hn⟩:=Nat.dvd_factorial T.period_pos lt.le
  rw [hn,mul_comm,mul_smul,Twist.period,addOrderOf_nsmul_eq_zero,smul_zero]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
lemma clear_slack (E:Geo) :
    ∃ a:ℕ,0<a ∧ ∀ (p:Nat.Primes) (e:ℂ ≃+* Cp p),
      (World.fin e).v (a:ℂ)*E.slack (.fin e)≤1:=by
  have h:{p | ¬E.Good p}.Finite:=cofinite_good E
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (max 2 (E.Cgeo:ℝ)) (by norm_num:(1:ℝ)<2)
  let a := ∏ p∈h.toFinset,p.val^n
  refine ⟨a,Finset.prod_pos fun p _=>pow_pos p.property.pos _,fun p e => ?_⟩
  by_cases hp:E.Good p
  · rw [E.slack_good e hp,mul_one]
    exact Mist.Ultra.nat (World.fin e).v _
  obtain ⟨b,hb⟩:p.val^n ∣ a :=
    Finset.dvd_prod_of_mem _ (h.mem_toFinset.mpr hp)
  rw [hb,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,World.v_p]
  have hp':(2:ℝ)≤p.val:=by exact_mod_cast p.property.two_le
  have hx:=hn.trans_le (pow_le_pow_left₀ (by norm_num) hp' n)
  rw [inv_pow]
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity),mul_one]
  exact (mul_le_of_le_one_left (zero_le_one.trans (E.one_le_slack _))
    (Mist.Ultra.nat (World.fin e).v _)).trans ((E.slack_max _).trans hx.le)
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
variable {E:Geo} {p:Nat.Primes} {K:Amb} {P:Pt}
lemma green_realize (hp:E.Good p) (e:ℂ ≃+* Cp p) (hP:P∈Defined E K) :
    ∃ z∈K,(World.fin e).v z=green E (.fin e) P:=by
  rcases eq_or_ne P 0 with rfl|hne
  · exact ⟨1,K.one_mem,by simp⟩
  rw [green_of_ne _ _ hne,E.delta_good _ hp]
  rcases (E.rho_le_one (.fin e) P).lt_or_eq with h|h
  · obtain ⟨hx,hy⟩:=mem_defined.mp hP
    exact ⟨E.param P,K.div_mem hx hy,E.v_param _ h⟩
  · exact ⟨1,K.one_mem,(map_one _).trans h.symm⟩
lemma green_scale [NumberField K] (S:Finset Nat.Primes)
    (hgood:∀ p∉S,E.Good p)
    (hP:P∈Defined E K) (n:ℕ) :
    ∃ z∈K,z≠0 ∧ ∀ w:World,
      w.v z≤exp (winf (adelicCost K+n*height E P + ∑ p∈S,log p.val) w) *
        green E w P^n:=by
  let f (w:World) := -(n*log (green E w P))
  have hf:WFinite f:=((WFinite.log_green (Defined.algebraic K hP)).const_mul _).neg
  have hsum:asum f=n*height E P:=by rw [asum_neg,asum_const_mul,height,mul_neg]
  have hc:∀ w w',(place K w).abs=(place K w').abs→f w=f w':=by
    intro w w' h
    have hab (x) (hx:x∈K):w.v x=w'.v x:=by
      simpa only [place_abs] using DFunLike.congr_fun h (⟨x,hx⟩:K)
    dsimp only [f]
    rw [green_congr hab hP]
  have hr:∀ p∉S, ∀ e:ℂ ≃+* Cp p, ∃ x:K, ‖e x‖ = exp (f (.fin e)):=by
    intro p hp e
    obtain ⟨z,hz,hv⟩:=green_realize (hgood p hp) e hP
    refine ⟨⟨(z^n)⁻¹,K.inv_mem (K.pow_mem hz n)⟩, ?_⟩
    change (World.fin e).v ((z^n)⁻¹)=_
    rw [map_inv₀,map_pow,hv]
    dsimp only [f]
    rw [exp_neg,exp_nat_mul,exp_log (green_pos ..)]
  obtain ⟨x,hx,h⟩:=exists_scaling K f hf hc S hr
  refine ⟨x,x.property,by simpa,fun w => ?_⟩
  apply (h w).trans_eq
  rw [hsum]
  dsimp only [f]
  rw [sub_neg_eq_add,exp_add,exp_nat_mul,exp_log (green_pos ..)]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC Filter Topology
namespace FF
abbrev GermC:=Germ (cofinite (α:=Pt)) ℂ
def sub (E:Geo):Subring GermC:={
  carrier:={f | ∃ s∈cofinite, ∃ u:Pt→ℂ,E.T.Ell s u∧f=(u:GermC)}
  zero_mem':=⟨_,univ_mem,_,E.T.ell_const 0,rfl⟩
  one_mem':=⟨_,univ_mem,_,E.T.ell_const 1,rfl⟩
  , add_mem':=by
    rintro _ _ ⟨s,hs,_,hf,rfl⟩ ⟨t,ht,_,hg,rfl⟩
    exact ⟨_,inter_mem hs ht,_,(hf.restrict Set.inter_subset_left).add
      (hg.restrict Set.inter_subset_right),rfl⟩
  mul_mem':=by
    rintro _ _ ⟨s,hs,_,hf,rfl⟩ ⟨t,ht,_,hg,rfl⟩
    exact ⟨_,inter_mem hs ht,_,(hf.restrict Set.inter_subset_left).mul
      (hg.restrict Set.inter_subset_right),rfl⟩
  neg_mem':=by
    rintro _ ⟨s,hs,_,hf,rfl⟩
    exact ⟨_,hs,_,hf.neg,rfl⟩
}
end FF
def FF (E:Geo) := ↥(FF.sub E)
namespace FF
variable {E:Geo}
instance:CommRing (FF E):=inferInstanceAs (CommRing ↥(FF.sub E))
def germ:FF E →+* GermC:=(sub E).subtype
lemma germ_injective:Function.Injective (germ (E:=E)):=Subtype.val_injective
variable {s:Set Pt} {u v:Pt→ℂ}
def ofEll (hs:s∈cofinite) (h:E.T.Ell s u):FF E :=
  ⟨(u:GermC),_,hs,_,h,rfl⟩
lemma germ_ofEll (hs:s∈cofinite) (h:E.T.Ell s u) :
    germ (ofEll hs h)=(u:GermC):=rfl
lemma rep_exists (f:FF E) :
    ∃ s∈cofinite, ∃ u:Pt→ℂ,E.T.Ell s u∧germ f=(u:GermC):=f.property
def constant:ℂ →+* FF E where
  toFun c:=ofEll univ_mem (E.T.ell_const c)
  map_zero':=rfl
  map_one':=rfl
  map_add' _ _:=rfl
  map_mul' _ _:=rfl
instance:Algebra ℂ (FF E):=RingHom.toAlgebra constant
lemma germ_constant (c:ℂ) :
    germ (constant (E:=E) c)=((fun _:Pt=>c):GermC):=rfl
instance:Nontrivial (FF E):=by
  refine nontrivial_of_ne 0 1 ?_
  intro h
  have:=congrArg germ h
  change (((fun _:Pt=>(0:ℂ))):GermC)=((fun _:Pt=>(1:ℂ)):GermC) at this
  obtain ⟨_,he⟩:=(Germ.coe_eq.mp this).exists
  exact zero_ne_one he
lemma up_generic:Tendsto Pt.up cofinite generic :=
  tendsto_comap_iff.mpr (by simpa +unfoldPartialApp [Function.comp_def,id] using
    (tendsto_id:Tendsto id cofinite (cofinite (α:=Pt))))
lemma rep_ne (hs:s∈cofinite) (h:E.T.Ell s u) (hne:(u:GermC)≠0) :
    ∀ᶠ P in cofinite,u P≠0:=by
  obtain ⟨d,z,n,m,hn,-,he⟩:=h.sections
  have hn0:n≠0:=by
    rintro rfl
    apply hne
    apply Germ.coe_eq.mpr
    filter_upwards [hs] with P hP
    have:m P.up≠0∧0=u P*m P.up:=by simpa using he P.up (by simpa)
    exact (mul_eq_zero.mp this.2.symm).resolve_right this.1
  filter_upwards [hs,up_generic.eventually (hn.generic_ne hn0)] with P hP hnP
  rw [(he P.up (by simpa)).2,pr_up] at hnP
  exact left_ne_zero_of_mul hnP
lemma eventually_ne {f:FF E} (hne:f≠0) (h:germ f=(u:GermC)) :
    ∀ᶠ P in cofinite,u P≠0:=by
  obtain ⟨s,hs,v,hv,hvf⟩:=f.rep_exists
  have:(v:GermC)≠0:=by rw [← hvf, ← map_zero germ];exact germ_injective.ne hne
  filter_upwards [rep_ne hs hv this,Germ.coe_eq.mp (h.symm.trans hvf)] with P hp he
  rwa [he]
lemma isField:IsField (FF E) where
  exists_pair_ne:=⟨0,1,zero_ne_one⟩
  mul_comm:=mul_comm
  mul_inv_cancel:=by
    intro f hf
    obtain ⟨s,hs,u,hu,h⟩:=f.rep_exists
    refine ⟨ofEll (inter_mem hs (eventually_ne hf h)) ((E.T.ell_const 1).div
      (hu.restrict Set.inter_subset_left) (fun _ hp=>hp.2)),germ_injective ?_⟩
    rw [map_mul,h,germ_ofEll]
    refine Germ.coe_eq (f:=fun P=>u P*(1/u P)) (g:=fun _=>1) |>.mpr ?_
    filter_upwards [eventually_ne hf h] with P hp
    simp [hp]
instance:Field (FF E):=isField.toField
section Trace
variable {P:Pt} {f g:FF E}
def inc (E:Geo) (P:Pt) (t:ℂ):Pt :=
  P+pr (E.T.chart.symm t)
@[simp] lemma inc_zero (E:Geo) (P:Pt):inc E P 0=P:=by simp [inc]
lemma inc_generic (E:Geo) (P:Pt):Tendsto (inc E P) (𝓝[≠] 0) cofinite:=by
  have:Tendsto pr generic cofinite:=tendsto_comap
  rw [show inc E P=pr ∘ fun t=>P.up+E.T.chart.symm t from by funext;simp [inc]]
  exact this.comp ((E.T.tends_inc_ne _).mono_right (punctured_le_generic _))
lemma has_rep (f:FF E):∃ u:Pt→ℂ,germ f=(u:GermC):=by
  obtain ⟨_,_,_,_,h⟩:=f.rep_exists
  exact ⟨_,h⟩
def rep (f:FF E):Pt→ℂ:=f.has_rep.choose
lemma rep_spec (f:FF E):germ f=(f.rep:GermC):=f.has_rep.choose_spec
def trace (f:FF E) (P:Pt):ℂ→ℂ:=f.rep ∘ inc E P
lemma trace_congr (h:germ f=(u:GermC)) (P) :
    f.trace P =ᶠ[𝓝[≠] 0] (fun t=>u (inc E P t)) :=
  (inc_generic ..).eventually (Germ.coe_eq.mp (f.rep_spec.symm.trans h))
lemma trace_ratio (h:germ f=(u:GermC)) {n m:Z→ℂ}
    (hv:∀ᶠ x in generic,u (pr x)=n x/m x)
    (d:ℤ) (z:Z) (x:Z) :
    f.trace (pr x) =ᶠ[𝓝[≠] 0] (fun t=>E.T.trace d z n x t/E.T.trace d z m x t):=by
  apply (trace_congr h _).trans
  filter_upwards [((E.T.tends_inc_ne x).mono_right (punctured_le_generic _)).eventually hv] with t ht
  rw [inc, ← map_add,ht,Theta.trace,Theta.trace,div_div_div_cancel_right₀ (E.T.changeAt_ne _ _ _ _)]
lemma trace_ratio' (h:germ f=(u:GermC)) (hs:s∈cofinite) {n m:Z→ℂ}
    (hv:∀ x,pr x∈s→m x≠0∧n x=u (pr x)*m x)
    (d:ℤ) (z:Z) (x:Z) :
    f.trace (pr x) =ᶠ[𝓝[≠] 0] (fun t=>E.T.trace d z n x t/E.T.trace d z m x t):=by
  refine trace_ratio h ?_ d z x
  filter_upwards [show pr ⁻¹' s∈generic from preimage_mem_comap hs] with x hx
  exact (eq_div_iff (hv x hx).1).mpr (hv x hx).2.symm
lemma trace_mer (f:FF E) (P:Pt):MeromorphicAt (f.trace P) 0:=by
  obtain ⟨s,hs,u,hu,h⟩:=f.rep_exists
  obtain ⟨d,z,n,m,hn,hm,hv⟩:=hu.sections
  rw [← pr_up P]
  exact (((hn.hol _).ana.meromorphicAt).div (hm.hol _).ana.meromorphicAt).congr
    (trace_ratio' h hs hv d z _).symm
lemma trace_ne (hf:f≠0) (P:Pt):∀ᶠ t in 𝓝[≠] 0,f.trace P t≠0 :=
  (inc_generic ..).eventually (eventually_ne hf f.rep_spec)
lemma trace_constant (P:Pt) (c:ℂ) :
    (constant (E:=E) c).trace P =ᶠ[𝓝[≠] 0] (fun _=>c) :=
  trace_congr (germ_constant c) P
lemma trace_add (f g:FF E) (P:Pt) :
    (f+g).trace P =ᶠ[𝓝[≠] 0] f.trace P+g.trace P :=
  trace_congr (u:=f.rep+g.rep) (by rw [map_add,f.rep_spec,g.rep_spec];rfl) P
lemma trace_neg (f:FF E) (P:Pt) :
    (-f).trace P =ᶠ[𝓝[≠] 0] -f.trace P :=
  trace_congr (u := -f.rep) (by rw [map_neg,f.rep_spec];rfl) P
lemma trace_mul (f g:FF E) (P:Pt) :
    (f*g).trace P =ᶠ[𝓝[≠] 0] f.trace P*g.trace P :=
  trace_congr (u:=f.rep*g.rep) (by rw [map_mul,f.rep_spec,g.rep_spec];rfl) P
end Trace
end FF
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.FF
open OAI.NumberTheory.RankCircuits.EC Filter Topology
variable {E:Geo} {f g:FF E} {P:Pt} {c:ℂ} {m n:ℤ}
def ord (f:FF E) (P:Pt):WithTop ℤ :=
  meromorphicOrderAt (f.trace P) 0
open Classical in
lemma ord_constant (c:ℂ) (P) :
    (constant (E:=E) c).ord P=if c=0 then ⊤ else 0:=by
  rw [ord,meromorphicOrderAt_congr (trace_constant P c),meromorphicOrderAt_const]
@[simp] lemma ord_zero (P):(0:FF E).ord P = ⊤ := by
  simpa using ord_constant (E:=E) 0 P
@[simp] lemma ord_one (P):(1:FF E).ord P=0:=by
  simpa using ord_constant (E:=E) 1 P
@[simp] lemma ord_top:f.ord P = ⊤ ↔ f=0:=by
  refine ⟨fun h => ?_,fun h=>h ▸ ord_zero _⟩
  by_contra ne
  obtain ⟨t,ht,ht'⟩:=((meromorphicOrderAt_eq_top_iff.mp h).and (trace_ne ne P)).exists
  exact ht' ht
lemma ord_add (f g:FF E) (P) :
    min (f.ord P) (g.ord P)≤(f+g).ord P:=by
  rw [ord,ord,ord,meromorphicOrderAt_congr (trace_add f g P)]
  exact meromorphicOrderAt_add (f.trace_mer P) (g.trace_mer P)
@[simp] lemma ord_neg (f:FF E) (P) :
    (-f).ord P=f.ord P:=by
  rw [ord,ord,meromorphicOrderAt_congr (trace_neg f P), ← meromorphicOrderAt_neg]
lemma ord_mul (f g:FF E) (P) :
    (f*g).ord P=f.ord P+g.ord P:=by
  rw [ord,ord,ord,meromorphicOrderAt_congr (trace_mul f g P)]
  exact meromorphicOrderAt_mul (f.trace_mer P) (g.trace_mer P)
def Van (f:FF E) (P:Pt) (m:ℤ):Prop:=(m:WithTop ℤ)≤f.ord P
def Jump (f:FF E) (P:Pt) (m:ℤ):Prop:=f.ord P=(m:WithTop ℤ)
abbrev Reg (f:FF E) (P:Pt):Prop:=f.Van P 0
lemma jump_exists (hf:f≠0) (P):∃ n,f.Jump P n:=by
  obtain ⟨n,hn⟩:=WithTop.ne_top_iff_exists.mp (mt (ord_top (P:=P)).mp hf)
  exact ⟨n,hn.symm⟩
lemma Jump.ne (h:f.Jump P n):f≠0:=by
  rintro rfl;simp [Jump] at h
lemma Jump.van_iff (h:f.Jump P n):f.Van P m↔m≤n:=by
  rw [Van,h,WithTop.coe_le_coe]
lemma Jump.van (h:f.Jump P n):f.Van P n:=h.van_iff.mpr le_rfl
lemma Jump.unique (h:f.Jump P n) (h':f.Jump P m):n=m :=
  WithTop.coe_eq_coe.mp (h.symm.trans h')
lemma Jump.congr (h:f.Jump P n) (hn:n=m):f.Jump P m:=hn ▸ h
lemma Van.mono (h:f.Van P n) (hm:m≤n):f.Van P m :=
  (WithTop.coe_le_coe.mpr hm).trans h
lemma Van.reg (h:f.Van P n) (hn:0≤n):f.Reg P:=h.mono hn
lemma Jump.reg (h:f.Jump P 0):f.Reg P:=h.van
lemma Jump.not_succ (h:f.Jump P n):¬ f.Van P (n+1):=by simp [h.van_iff]
@[simp] lemma van_zero (P n):(0:FF E).Van P n:=by simp [Van]
lemma reg_zero (P):(0:FF E).Reg P:=van_zero ..
lemma jump_constant (hc:c≠0) (P):(constant (E:=E) c).Jump P 0:=by
  simp [Jump,ord_constant,hc]
lemma reg_constant (P c):(constant (E:=E) c).Reg P:=by
  by_cases hc:c=0
  · rw [hc,map_zero];exact reg_zero _
  exact (jump_constant hc P).reg
lemma jump_one (P):(1:FF E).Jump P 0:=by simp [Jump]
lemma reg_one (P):(1:FF E).Reg P:=(jump_one P).reg
lemma Van.jump_of_not (h:f.Van P n) (h':¬ f.Van P (n+1)):f.Jump P n:=by
  have hf:f≠0:=by rintro rfl;simp at h'
  obtain ⟨m,hm⟩:=jump_exists hf P
  rw [hm.van_iff] at h h'
  exact hm.congr (by omega)
lemma Van.succ (h:f.Van P n) (h':¬ f.Jump P n):f.Van P (n+1) :=
  not_not.mp (mt h.jump_of_not h')
lemma Van.add (hf:f.Van P n) (hg:g.Van P n):(f+g).Van P n :=
  le_trans (le_min hf hg) (ord_add ..)
lemma Van.neg (hf:f.Van P n):(-f).Van P n:=by rwa [Van,ord_neg]
lemma Van.sub (hf:f.Van P n) (hg:g.Van P n):(f-g).Van P n:=by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
lemma Jump.neg (hf:f.Jump P n):(-f).Jump P n:=by rwa [Jump,ord_neg]
lemma Jump.add (hf:f.Jump P n) (hg:g.Van P (n+1)):(f+g).Jump P n:=by
  refine (hf.van.add (hg.mono (by omega))).jump_of_not (fun k=>hf.not_succ ?_)
  simpa using k.sub hg
lemma Van.mul (hf:f.Van P m) (hg:g.Van P n):(f*g).Van P (m+n):=by
  rw [Van,ord_mul,WithTop.coe_add]
  exact add_le_add hf hg
lemma Van.mul_left (hf:f.Van P m) (hg:g.Reg P):(f*g).Van P m :=
  (hf.mul hg).mono (by omega)
lemma Van.mul_right (hf:f.Reg P) (hg:g.Van P m):(f*g).Van P m :=
  (hf.mul hg).mono (by omega)
lemma Van.times (hf:f.Reg P) (hg:g.Reg P):(f*g).Reg P :=
  hf.mul_left hg
lemma Jump.mul (hf:f.Jump P m) (hg:g.Jump P n):(f*g).Jump P (m+n):=by
  rw [Jump,ord_mul,hf,hg,WithTop.coe_add]
lemma smul_def (c:ℂ) (f:FF E):c•f=constant c*f:=Algebra.smul_def c f
lemma Van.smul (hf:f.Van P m) (c:ℂ):(c•f).Van P m:=by
  rw [smul_def];exact (reg_constant ..).mul_right hf
lemma Jump.smul (hf:f.Jump P m) (hc:c≠0):(c•f).Jump P m:=by
  rw [smul_def];exact ((jump_constant hc _).mul hf).congr (zero_add _)
lemma Jump.inv (hf:f.Jump P n):f⁻¹.Jump P (-n):=by
  obtain ⟨m,hm⟩:=jump_exists (inv_ne_zero hf.ne) P
  have:=hm.mul hf
  rw [inv_mul_cancel₀ hf.ne] at this
  exact hm.congr (eq_neg_of_add_eq_zero_left (this.unique (jump_one _)))
lemma Van.div (hf:f.Van P m) (hg:g.Jump P n):(f/g).Van P (m-n):=by
  rw [div_eq_mul_inv,sub_eq_add_neg];exact hf.mul hg.inv.van
lemma Jump.div (hf:f.Jump P m) (hg:g.Jump P n):(f/g).Jump P (m-n):=by
  rw [div_eq_mul_inv,sub_eq_add_neg];exact hf.mul hg.inv
lemma Van.over (hf:f.Reg P) (hg:g.Jump P 0):(f/g).Reg P :=
  (hf.div hg).reg (by decide)
lemma Jump.van_mul_iff (hf:f.Jump P n):(f*g).Van P m↔g.Van P (m-n):=by
  constructor
  · intro h
    simpa [hf.ne] using h.div hf
  · intro h;exact (hf.van.mul h).mono (by omega)
lemma Van.pow (hf:f.Van P m) (n:ℕ):(f^n).Van P (n*m):=by
  induction n with
  | zero=>simpa using (show (1:FF E).Van P 0 from reg_one _)
  | succ n ih=>rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul hf
lemma Van.power (hf:f.Reg P) (n:ℕ):(f^n).Reg P :=
  (hf.pow n).reg (by simp)
lemma Jump.pow (hf:f.Jump P m) (n:ℕ):(f^n).Jump P (n*m):=by
  induction n with
  | zero=>simpa using (jump_one (E:=E) P)
  | succ n ih=>rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul hf
lemma Jump.zpow (hf:f.Jump P m) (n:ℤ):(f^n).Jump P (n*m):=by
  cases n with
  | ofNat n=>simpa using hf.pow n
  | negSucc n=>rw [zpow_negSucc];exact (hf.pow _).inv.congr (by rw [← neg_mul];congr 1)
lemma van_sum {ι:Type*} {s:Finset ι} {u:ι→FF E}
    (h:∀ i∈s,(u i).Van P n):(∑ i∈s,u i).Van P n :=
  Finset.sum_induction _ (fun f=>Van f P n) (fun _ _=>Van.add) (van_zero ..) h
section Evaluation
open Classical in
def eval (f:FF E) (P:Pt):ℂ :=
  if f.Reg P then limUnder (𝓝[≠] 0) (f.trace P) else 0
lemma Van.limit (hf:f.Reg P):Tendsto (f.trace P) (𝓝[≠] 0) (𝓝 (f.eval P)):=by
  obtain ⟨c,hc⟩:=(tendsto_nhds_iff_meromorphicOrderAt_nonneg (f.trace_mer P)).mpr hf
  rw [eval,ite_eq_left hf,hc.limUnder_eq]
  exact hc
lemma of_limit (h:Tendsto (f.trace P) (𝓝[≠] 0) (𝓝 c)):f.Reg P∧f.eval P=c:=by
  have hf:f.Reg P:=(tendsto_nhds_iff_meromorphicOrderAt_nonneg (f.trace_mer P)).mp ⟨c,h⟩
  exact ⟨hf,tendsto_nhds_unique hf.limit h⟩
lemma eval_pole (hf:¬ f.Reg P):f.eval P=0:=ite_eq_right hf
lemma jump_zero_iff:f.Jump P 0↔f.eval P≠0:=by
  have h:=tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (f.trace_mer P)
  constructor
  · intro hf
    obtain ⟨c,ne,hc⟩:=h.mpr hf
    rwa [(of_limit hc).2]
  · intro ne
    exact h.mp ⟨_,ne,Van.limit (not_not.mp (mt eval_pole ne))⟩
lemma Jump.eval_ne (hf:f.Jump P 0):f.eval P≠0:=jump_zero_iff.mp hf
lemma Van.one (hf:f.Reg P) (h:f.eval P=0):f.Van P 1 :=
  hf.succ (fun h'=>h'.eval_ne h)
lemma Van.eval_eq (h:f.Van P 1):f.eval P=0:=by
  by_contra he
  exact (jump_zero_iff.mpr he).not_succ h
@[simp] lemma eval_constant (P c):(constant (E:=E) c).eval P=c :=
  (of_limit (tendsto_const_nhds.congr' (trace_constant P c).symm)).2
@[simp] lemma eval_zero (P):(0:FF E).eval P=0:=by
  simpa using eval_constant (E:=E) P 0
@[simp] lemma eval_one (P):(1:FF E).eval P=1:=by
  simpa using eval_constant (E:=E) P 1
lemma eval_add (hf:f.Reg P) (hg:g.Reg P) :
    (f+g).eval P=f.eval P+g.eval P :=
  (of_limit ((hf.limit.add hg.limit).congr' (trace_add ..).symm)).2
@[simp] lemma eval_neg (f:FF E) (P):(-f).eval P = -f.eval P:=by
  by_cases hf:f.Reg P
  · exact (of_limit (hf.limit.neg.congr' (trace_neg ..).symm)).2
  have:¬ (-f).Reg P:=fun h=>hf (by simpa using h.neg)
  rw [eval_pole hf,eval_pole this,neg_zero]
lemma eval_sub (hf:f.Reg P) (hg:g.Reg P) :
    (f - g).eval P=f.eval P - g.eval P:=by
  simp [sub_eq_add_neg,eval_add hf hg.neg]
lemma eval_mul (hf:f.Reg P) (hg:g.Reg P) :
    (f*g).eval P=f.eval P*g.eval P :=
  (of_limit ((hf.limit.mul hg.limit).congr' (trace_mul ..).symm)).2
@[simp] lemma eval_smul (f:FF E) (P) (c:ℂ):(c•f).eval P=c*f.eval P:=by
  by_cases hf:f.Reg P
  · rw [smul_def,eval_mul (reg_constant P c) hf,eval_constant]
  by_cases hc:c=0
  · simp [hc]
  have:¬ (c•f).Reg P:=fun h=>hf (by simpa [hc] using h.smul c⁻¹)
  rw [eval_pole hf,eval_pole this,mul_zero]
@[simp] lemma eval_inv (f:FF E) (P):f⁻¹.eval P=(f.eval P)⁻¹:=by
  by_cases he:f.eval P=0
  · rw [he,inv_zero]
    by_contra h
    exact (show f.Jump P 0 from by simpa using (jump_zero_iff.mpr h).inv).eval_ne he
  have hf:=jump_zero_iff.mpr he
  apply eq_inv_of_mul_eq_one_left
  rw [← eval_mul (hf.inv.van.reg (by decide)) hf.reg,inv_mul_cancel₀ hf.ne,eval_one]
lemma eval_div (hf:f.Reg P) (hg:g.Jump P 0) :
    (f/g).eval P=f.eval P/g.eval P:=by
  rw [div_eq_mul_inv,eval_mul hf (hg.inv.van.reg (by decide)),eval_inv,div_eq_mul_inv]
@[simp] lemma eval_pow (f:FF E) (P) (n:ℕ) :
    (f^n).eval P=f.eval P^n:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    by_cases hf:f.Reg P
    · rw [pow_succ,eval_mul (hf.power _) hf,ih,pow_succ]
    obtain ⟨m,hm⟩:=jump_exists (f:=f) (by rintro rfl;exact hf (reg_zero _)) P
    have h:m<0:=not_le.mp (mt hm.van_iff.mpr hf)
    rw [eval_pole (mt (hm.pow _).van_iff.mp
      (not_le.mpr (mul_neg_of_pos_of_neg (by positivity) h)):¬ (f^(n+1)).Reg P),
      eval_pole hf,zero_pow (by omega)]
lemma eval_sum {ι:Type*} {s:Finset ι} {u:ι→FF E}
    (h:∀ i∈s,(u i).Reg P):(∑ i∈s,u i).eval P = ∑ i∈s,(u i).eval P:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,Finset.sum_insert hi,eval_add h.1 (van_sum h.2),ih h.2]
lemma Van.peel (hf:f.Reg P):(f - constant (f.eval P)).Van P 1 :=
  (hf.sub (reg_constant ..)).one (by rw [eval_sub hf (reg_constant ..),eval_constant,sub_self])
lemma eval_eq_iff (hf:f.Reg P) (hg:g.Reg P) :
    f.eval P=g.eval P↔(f - g).Van P 1:=by
  rw [← sub_eq_zero, ← eval_sub hf hg]
  exact ⟨(hf.sub hg).one,Van.eval_eq⟩
lemma Van.cancel_jump (hf:f.Van P n) (hg:g.Jump P n) :
    (f - (f/g).eval P•g).Van P (n+1):=by
  rw [smul_def, ← div_mul_cancel₀ f hg.ne]
  rw [mul_div_cancel_right₀ _ hg.ne, ← sub_mul]
  exact (((hf.div hg).reg (by omega)).peel.mul hg.van).mono (by omega)
lemma eval_ratio {u:Pt→ℂ} (h:germ f=(u:GermC)) {d z} {n m:Z→ℂ}
    (hn:E.T.Sec d z n) (hm:E.T.Sec d z m)
    (hv:∀ᶠ x in generic,u (pr x)=n x/m x) {x} (hne:m x≠0) :
    f.Reg (pr x)∧f.eval (pr x)=n x/m x:=by
  refine of_limit (Tendsto.congr' (trace_ratio h hv d z x).symm ?_)
  simpa using! (((hn.hol x).ana.div (hm.hol x).ana (by simpa)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={0}ᶜ)))
lemma eval_ell {s:Set Pt} {u:Pt→ℂ}
    (hs:s∈cofinite) (hu:E.T.Ell s u) (h:germ f=(u:GermC)) (hP:P∈s) :
    f.Reg P∧f.eval P=u P:=by
  obtain ⟨d,z,n,m,hn,hm,hv⟩:=hu.sections
  have e (x) (hx:pr x∈s):u (pr x)=n x/m x :=
    (eq_div_iff (hv x hx).1).mpr (hv x hx).2.symm
  rw [← pr_up P,e P.up (by simpa)]
  refine eval_ratio h hn hm ?_ (hv P.up (by simpa)).1
  filter_upwards [show pr ⁻¹' s∈generic from preimage_mem_comap hs] using e
lemma generic_reg (f:FF E):∀ᶠ P in cofinite,f.Reg P:=by
  obtain ⟨s,hs,u,hu,h⟩:=f.rep_exists
  filter_upwards [hs] with P hP using (eval_ell hs hu h hP).1
lemma germ_eval (f:FF E):germ f=(f.eval:GermC):=by
  obtain ⟨s,hs,u,hu,h⟩:=f.rep_exists
  refine h.trans (Germ.coe_eq.mpr ?_)
  filter_upwards [hs] with P hP using (eval_ell hs hu h hP).2.symm
lemma generic_ne (hf:f≠0):∀ᶠ P in cofinite,f.eval P≠0 :=
  eventually_ne hf f.germ_eval
lemma ext (h:f.eval =ᶠ[cofinite] g.eval):f=g:=by
  apply germ_injective
  rw [germ_eval,germ_eval,Germ.coe_eq]
  exact h
lemma Van.analytic_inc (hf:f.Reg P) :
    AnalyticAt ℂ (fun t=>f.eval (inc E P t)) 0:=by
  obtain ⟨g,hg,h⟩:=(f.trace_mer P).meromorphicOrderAt_nonneg_iff.mp hf
  apply hg.congr
  filter_upwards [eventuallyEq_nhdsWithin_iff.mp (h.symm.trans (trace_congr f.germ_eval P))] with t ht
  by_cases hz:t=0
  · subst t
    rw [inc_zero]
    exact tendsto_nhds_unique_of_eventuallyEq
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hf.limit h.symm
  exact ht hz
lemma analytic {t} (hf:f.Reg (inc E P t)) :
    AnalyticAt ℂ (fun s=>f.eval (inc E P s)) t:=by
  have:=hf.analytic_inc.comp_of_eq (f:=fun s=>s - t)
    (analyticAt_id.sub analyticAt_const) (sub_self t)
  simpa [Function.comp_def,inc,add_assoc] using this
end Evaluation
def localRing (E:Geo) (P:Pt):Subalgebra ℂ (FF E):={
  carrier:={f | f.Reg P}
  mul_mem':=Van.times
  , add_mem':=Van.add
  algebraMap_mem':=reg_constant P
}
def evalHom (E:Geo) (P:Pt):(localRing E P) →ₐ[ℂ] ℂ where
  toFun f:=f.val.eval P
  map_mul' f g:=eval_mul f.property g.property
  map_add' f g:=eval_add f.property g.property
  map_one':=eval_one _
  map_zero':=eval_zero _
  commutes' c:=eval_constant P c
lemma evalHom_apply (f:localRing E P):evalHom E P f=f.val.eval P:=rfl
end OAI.NumberTheory.RFS.Jets.FF
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.FF
open OAI.NumberTheory.RankCircuits.EC Filter Topology
variable {E:Geo}
lemma exists_induced {A:Pt→Pt} (hA:Tendsto A cofinite cofinite) (s:ℂ ≃+* ℂ)
    (h:∀ f:FF E, ∃ g:FF E, ∀ᶠ P in cofinite,g.eval P=s (f.eval (A P))) :
    ∃ L:FF E →+* FF E,
      (∀ c,L (constant c)=constant (s c)) ∧
      (∀ f, ∀ᶠ P in cofinite,(L f).eval P=s (f.eval (A P))):=by
  choose g hg using h
  have hc (c):g (constant c)=constant (s c):=by
    apply ext
    filter_upwards [hg (constant c)] with P hp
    rw [hp,eval_constant,eval_constant]
  let L:FF E →+* FF E :=
    { toFun:=g
      map_zero':=by simpa using hc 0
      map_one':=by simpa using hc 1
      map_add':=by
        intro u v
        apply ext
        filter_upwards [hg (u+v),hg u,hg v,(g u).generic_reg,(g v).generic_reg,
          hA.eventually u.generic_reg,hA.eventually v.generic_reg] with P he hu hv h1 h2 h3 h4
        rw [eval_add h1 h2,he,hu,hv,eval_add h3 h4,map_add]
      map_mul':=by
        intro u v
        apply ext
        filter_upwards [hg (u*v),hg u,hg v,(g u).generic_reg,(g v).generic_reg,
          hA.eventually u.generic_reg,hA.eventually v.generic_reg] with P he hu hv h1 h2 h3 h4
        rw [eval_mul h1 h2,he,hu,hv,eval_mul h3 h4,map_mul] }
  exact ⟨L,hc,hg⟩
section Affine
variable {n:ℤ}
lemma tendsto_aff (hn:n≠0) (P:Pt) :
    Tendsto (fun Q:Pt=>n•Q+P) cofinite cofinite:=by
  rw [Tendsto,le_cofinite_iff_eventually_ne]
  intro R
  rw [eventually_map]
  let:NeZero n.natAbs:=⟨by simpa⟩
  by_cases h:∃ Q,n•Q+P=R
  · obtain ⟨Q,rfl⟩:=h
    rw [eventually_cofinite]
    refine (Set.finite_range (fun g:Grid n.natAbs=>g.val+Q)).subset ?_
    intro R hR
    have:n•(R-Q)=0:=by
      rw [smul_sub];exact sub_eq_zero.mpr (add_right_cancel (not_not.mp hR))
    refine ⟨⟨R-Q,mem_grid.mpr ?_⟩,sub_add_cancel ..⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ,Int.natCast_natAbs]
    rcases abs_choice n with e|e <;> simp [e,this]
  push Not at h
  exact Eventually.of_forall h
lemma exists_aff (E:Geo) (hn:n≠0) (P) :
    ∃ L:FF E →ₐ[ℂ] FF E, ∀ f, ∀ᶠ Q in cofinite,(L f).eval Q=f.eval (n•Q+P):=by
  obtain ⟨L,hc,h⟩:=exists_induced (E:=E) (tendsto_aff hn P) (RingEquiv.refl _) (by
    intro f
    obtain ⟨s,hs,u,hu,h⟩:=f.rep_exists
    let r:={Q | Q+P∈s}
    let t:={Q | n•Q+P∈s}
    have ht:t∈cofinite:=tendsto_aff hn P hs
    have hv:E.T.Ell t (fun Q=>u (n•Q+P)) :=
      (hu.translate P (s':=r) (fun _ h=>h)).pull n (fun _ h=>h)
    refine ⟨ofEll ht hv, ?_⟩
    filter_upwards [ht] with Q hQ
    exact (eval_ell ht hv (germ_ofEll ht hv) hQ).2.trans (eval_ell hs hu h hQ).2.symm)
  exact ⟨{ L with commutes':=hc },h⟩
def aff (hn:n≠0) (P:Pt):FF E →ₐ[ℂ] FF E:=(exists_aff E hn P).choose
lemma tendsto_zmul_punctured (hn:n≠0) :
    Tendsto (fun t:ℂ=>n*t) (𝓝[≠] 0) (𝓝[≠] 0):=by
  have:Tendsto (fun t:ℂ=>n*t) (𝓝 0) (𝓝 0):=by
    simpa [id] using! (tendsto_id (α:=ℂ) (x:=𝓝 0)).const_mul (n:ℂ)
  exact this.inf (tendsto_principal_principal.mpr fun _ h=>mul_ne_zero (by exact_mod_cast hn) h)
lemma trace_aff (hn:n≠0) (P Q) (f:FF E) :
    (aff hn P f).trace Q =ᶠ[𝓝[≠] 0] (f.trace (n•Q+P) ∘ fun t=>n*t):=by
  have h:∀ᶠ R in cofinite,(aff hn P f).eval R=f.eval (n•R+P) :=
    (exists_aff E hn P).choose_spec f
  apply (trace_congr (germ_eval _) _).trans
  apply EventuallyEq.trans _
    ((trace_congr (germ_eval _) _).symm.comp_tendsto (tendsto_zmul_punctured hn))
  filter_upwards [(inc_generic E Q).eventually h] with t ht
  rw [ht,Function.comp_apply,inc,inc, ← zsmul_eq_mul,map_zsmul,map_zsmul,
    smul_add,add_right_comm]
lemma ord_aff (hn:n≠0) (P Q) (f:FF E) :
    (aff hn P f).ord Q=f.ord (n•Q+P):=by
  rw [ord,meromorphicOrderAt_congr (trace_aff ..),
    meromorphicOrderAt_comp_of_deriv_ne_zero,mul_zero]
  · rfl
  · exact analyticAt_const.mul analyticAt_id
  · simpa using (show (n:ℂ)≠0 from by exact_mod_cast hn)
lemma eval_aff (hn:n≠0) (P Q) (f:FF E) :
    (aff hn P f).eval Q=f.eval (n•Q+P):=by
  by_cases h:f.Reg (n•Q+P)
  · exact (of_limit ((h.limit.comp (tendsto_zmul_punctured hn)).congr'
      (trace_aff ..).symm)).2
  have:¬ (aff hn P f).Reg Q:=by rwa [Reg,Van,ord_aff]
  rw [eval_pole h,eval_pole this]
end Affine
def shift (P:Pt):FF E →ₐ[ℂ] FF E:=aff (n:=1) one_ne_zero P
def reflect:FF E →ₐ[ℂ] FF E:=aff (n := -1) (by decide) 0
def pull (d:ℕ) [NeZero d]:FF E →ₐ[ℂ] FF E :=
  aff (n:=d) (by exact_mod_cast NeZero.ne d) 0
@[simp] lemma eval_shift (P) (Q) (f:FF E):(shift P f).eval Q=f.eval (Q+P):=by
  simp [shift,eval_aff]
@[simp] lemma van_shift (P) (Q m) (f:FF E):(shift P f).Van Q m↔f.Van (Q+P) m:=by
  simp [Van,shift,ord_aff]
@[simp] lemma reg_shift (P) (Q) (f:FF E):(shift P f).Reg Q↔f.Reg (Q+P) :=
  van_shift ..
@[simp] lemma jump_shift (P) (Q m) (f:FF E):(shift P f).Jump Q m↔f.Jump (Q+P) m:=by
  simp [Jump,shift,ord_aff]
@[simp] lemma eval_reflect (Q) (f:FF E):(reflect f).eval Q=f.eval (-Q):=by
  simp [reflect,eval_aff]
@[simp] lemma van_reflect (Q m) (f:FF E):(reflect f).Van Q m↔f.Van (-Q) m:=by
  simp [Van,reflect,ord_aff]
@[simp] lemma reg_reflect (Q) (f:FF E):(reflect f).Reg Q↔f.Reg (-Q) :=
  van_reflect ..
@[simp] lemma jump_reflect (Q m) (f:FF E):(reflect f).Jump Q m↔f.Jump (-Q) m:=by
  simp [Jump,reflect,ord_aff]
@[simp] lemma eval_pull (d:ℕ) [NeZero d] (Q) (f:FF E):(pull d f).eval Q=f.eval (d•Q):=by
  simp [pull,eval_aff]
@[simp] lemma van_pull (d:ℕ) [NeZero d] (Q m) (f:FF E):(pull d f).Van Q m↔f.Van (d•Q) m:=by
  simp [Van,pull,ord_aff]
@[simp] lemma reg_pull (d:ℕ) [NeZero d] (Q) (f:FF E):(pull d f).Reg Q↔f.Reg (d•Q) :=
  van_pull ..
@[simp] lemma jump_pull (d:ℕ) [NeZero d] (Q m) (f:FF E):(pull d f).Jump Q m↔f.Jump (d•Q) m:=by
  simp [Jump,pull,ord_aff]
@[simp] lemma map_constant (L:FF E →ₐ[ℂ] FF E) (c:ℂ):L (constant c)=constant c :=
  L.commutes c
lemma ext_eval {f g:FF E} (h:∀ P,f.eval P=g.eval P):f=g :=
  ext (Eventually.of_forall h)
@[simp] lemma shift_zero (f:FF E):shift 0 f=f:=by
  apply ext_eval;simp
lemma shift_shift (P Q) (f:FF E):shift P (shift Q f)=shift (P+Q) f:=by
  apply ext_eval;simp [add_assoc]
@[simp] lemma reflect_reflect (f:FF E):reflect (reflect f)=f:=by
  apply ext_eval;simp
lemma tendsto_mul (d:ℕ) [NeZero d] :
    Tendsto (fun P:Pt=>d•P) cofinite cofinite:=by
  simpa using tendsto_aff (n:=d) (by exact_mod_cast NeZero.ne d) 0
end OAI.NumberTheory.RFS.Jets.FF
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC Filter
abbrev Divisor:=Pt →₀ ℤ
namespace Divisor
variable {D D':Divisor} {P Q:Pt}
def atom (P:Pt):Divisor:=Finsupp.single P 1
lemma atom_apply [DecidableEq Pt] (P Q) :
    atom P Q=if Q=P then 1 else 0:=by simp [atom,Finsupp.single_apply,eq_comm]
@[simp] lemma atom_self (P):atom P P=1:=Finsupp.single_eq_same
@[simp] lemma atom_ne (h:Q≠P):atom P Q=0:=by
  classical
  simp [atom_apply,h]
lemma atom_nonneg (P):0≤atom P:=by
  classical
  intro Q;simp [atom_apply];split <;> decide
lemma atom_le (h:0≤D) (hp:0<D P):atom P≤D:=by
  intro Q
  by_cases he:Q=P
  · rw [he,atom_self];omega
  · rw [atom_ne he];exact h Q
@[simp] lemma pos_apply (D:Divisor) (P):D⁺ P=max (D P) 0:=rfl
@[simp] lemma neg_apply (D:Divisor) (P):D⁻ P=max (-D P) 0:=rfl
lemma generic_zero (D:Divisor):∀ᶠ P in cofinite,D P=0:=by
  rw [Filter.eventually_cofinite]
  exact (D.support.finite_toSet).subset (fun P h=>Finsupp.mem_support_iff.mpr h)
def extend {G:Type*} [AddCommGroup G] (φ:Pt→G):Divisor →+ G :=
  Finsupp.liftAddHom fun P=>zmultiplesHom G (φ P)
lemma extend_apply {G:Type*} [AddCommGroup G] (φ:Pt→G) (D) :
    extend φ D=D.sum (fun P n=>n•φ P):=rfl
@[simp] lemma extend_atom {G:Type*} [AddCommGroup G] (φ:Pt→G) (P) :
    extend φ (atom P)=φ P:=by
  rw [extend,atom,Finsupp.liftAddHom_apply_single]
  exact one_smul ℤ _
def degree:Divisor →+ ℤ:=Finsupp.liftAddHom fun _=>AddMonoidHom.id _
lemma degree_apply (D):degree D=D.sum (fun _ n=>n):=rfl
@[simp] lemma degree_atom (P):degree (atom P)=1:=by
  rw [degree,atom,Finsupp.liftAddHom_apply_single];rfl
def abelSum:Divisor →+ Pt:=extend id
@[simp] lemma abelSum_atom (P):abelSum (atom P)=P:=extend_atom id P
lemma degree_nonneg (h:0≤D):0≤degree D:=by
  rw [degree_apply];exact Finsupp.sum_nonneg (fun P _=>h P)
lemma has_pos (h:0≤D) (hne:D≠0):∃ P,0<D P:=by
  by_contra! h'
  exact hne (le_antisymm (show D≤0 from h') h)
lemma degree_mono:Monotone degree:=by
  intro D D' h
  simpa using degree_nonneg (sub_nonneg.mpr h)
lemma zero_of_degree (h:0≤D) (hd:degree D≤0):D=0:=by
  by_contra ne
  obtain ⟨P,hP⟩:=has_pos h ne
  have:=degree_mono (atom_le h hP)
  rw [degree_atom] at this
  omega
lemma eq_of_degree (h:D≤D') (hd:degree D'≤degree D):D=D' :=
  (sub_eq_zero.mp (zero_of_degree (sub_nonneg.mpr h) (by simpa))).symm
lemma induction_nonneg {motive:Divisor→Prop} (zero:motive 0)
    (step:∀ D,0≤D→motive D → ∀ P,motive (D+atom P))
    (D:Divisor) (h:0≤D):motive D:=by
  induction n:(degree D).toNat generalizing D with
  | zero=>rwa [zero_of_degree h (by omega)]
  | succ n ih =>
    have hne:D≠0:=by rintro rfl;simp at n
    obtain ⟨P,hP⟩:=has_pos h hne
    have h':=sub_nonneg.mpr (atom_le h hP)
    simpa using step _ h' (ih _ h' (by rw [map_sub,degree_atom];omega)) P
variable (E:Geo) (w:World)
def green (D:Divisor) (P:Pt):ℝ :=
  Real.exp (extend (fun Q=>Real.log (E.delta w (P - Q))) D)
lemma green_pos (D P):0<green E w D P:=Real.exp_pos _
@[simp] lemma green_zero (P):green E w 0 P=1:=by simp [green]
lemma green_add (D D' P) :
    green E w (D+D') P=green E w D P*green E w D' P:=by
  simp [green,Real.exp_add]
lemma green_sub (D D' P) :
    green E w (D - D') P=green E w D P/green E w D' P:=by
  simp [green,Real.exp_sub]
lemma green_nsmul (n:ℕ) (D P) :
    green E w (n•D) P=green E w D P^n:=by
  simp [green,Real.exp_nat_mul]
lemma green_atom (hne:P≠Q) :
    green E w (atom Q) P=E.delta w (P - Q):=by
  rw [green,extend_atom,Real.exp_log (E.delta_pos w (sub_ne_zero.mpr hne))]
end Divisor
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC Filter Topology Divisor
structure Realizes (E:Geo) (d:ℤ) (z:Z) (f:Z→ℂ) (D:Divisor):Prop where
  sec:E.T.Sec d z f
  effective:0≤D
  deg:degree D=d
  abel:abelSum D = -pr z
  order (x:Z):meromorphicOrderAt (E.T.trace d z f x) 0=(D (pr x):WithTop ℤ)
  norm (w:World):∃ c:ℝ,0<c ∧ ∀ x,f x≠0 →
    w.v (f x)/E.weight w d z x=c*Divisor.green E w D (pr x)
namespace Realizes
variable {E:Geo} {d d':ℤ} {z z':Z} {f g:Z→ℂ} {D D':Divisor}
lemma adjust (h:Realizes E d z f D) (hd:d=d') (hz:z=z') :
    Realizes E d' z' f D:=hd ▸ hz ▸ h
lemma order_zero_iff (hf:E.T.Sec d z f) (x) :
    meromorphicOrderAt (E.T.trace d z f x) 0=0↔f x≠0:=by
  have ht:Tendsto (E.T.trace d z f x) (𝓝[≠] 0) (𝓝 (f x)):=by
    simpa using (hf.hol x).ana.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={0}ᶜ))
  rw [← tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hf.hol x).ana.meromorphicAt]
  exact ⟨fun ⟨_,hne,h⟩=>(tendsto_nhds_unique h ht) ▸ hne,fun h=>⟨_,h,ht⟩⟩
lemma ne_iff (h:Realizes E d z f D) (x):f x≠0↔D (pr x)=0:=by
  rw [← order_zero_iff h.sec,h.order, ← WithTop.coe_zero,WithTop.coe_eq_coe]
lemma ne (h:Realizes E d z f D):f≠0:=by
  rintro rfl
  obtain ⟨P,hP⟩:=D.generic_zero.exists
  exact (h.ne_iff P.up).mpr (by simpa) rfl
lemma mul (h:Realizes E d z f D) (k:Realizes E d' z' g D') :
    Realizes E (d+d') (z+z') (fun x=>f x*g x) (D+D') where
  sec:=h.sec.mul k.sec
  effective:=add_nonneg h.effective k.effective
  deg:=by rw [map_add,h.deg,k.deg]
  abel:=by rw [map_add,h.abel,k.abel,map_add];abel
  order x:=by
    rw [Theta.trace_mul,Finsupp.add_apply,WithTop.coe_add, ← h.order, ← k.order]
    exact meromorphicOrderAt_mul (h.sec.hol x).ana.meromorphicAt (k.sec.hol x).ana.meromorphicAt
  norm w:=by
    obtain ⟨a,ha,ea⟩:=h.norm w
    obtain ⟨b,hb,eb⟩:=k.norm w
    refine ⟨_,mul_pos ha hb, ?_⟩
    intro x he
    rw [map_mul,E.weight_add, ← div_mul_div_comm,
      ea _ (left_ne_zero_of_mul he),eb _ (right_ne_zero_of_mul he),green_add]
    ring
lemma degree_zero (hf:E.T.Sec 0 z f) (ne:f≠0) :
    Realizes E 0 z f 0:=by
  have hz:pr z=0:=by
    by_contra h
    exact ne (funext (hf.zero_of_nonperiod h))
  have h0:f 0≠0:=by
    intro h
    apply ne;funext x;rw [hf.phase_of_zero x,h];simp
  refine ⟨hf,le_rfl,map_zero _,by simp [hz], ?_, ?_⟩
  · intro x
    rw [Finsupp.zero_apply,WithTop.coe_zero,order_zero_iff hf,hf.phase_of_zero x]
    simp [h0]
  · intro w
    refine ⟨_,w.v.pos h0, ?_⟩
    intro x _
    rw [hf.phase_of_zero x,E.weight_relabel w (show pr z=pr 0 by simp [hz])]
    simp
lemma psi (E:Geo) (z) :
    Realizes E 1 z (E.T.psi z) (atom (-pr z)) where
  sec:=E.T.sec_psi z
  effective:=atom_nonneg _
  deg:=degree_atom _
  abel:=abelSum_atom _
  order x:=by
    by_cases hz:pr x = -pr z
    · have h:=((E.T.sec_psi z).hol x).ana
      rw [h.meromorphicOrderAt_eq,h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero]
      · simp [hz]
      · simp [hz]
      · rw [(E.T.deriv_trace_psi_period (show pr (x+z)=0 by simp [hz])).deriv]
        simp
    rw [atom_ne hz,WithTop.coe_zero,order_zero_iff (E.T.sec_psi z)]
    simpa [← eq_neg_iff_add_eq_zero] using hz
  norm w:=by
    refine ⟨Real.exp (E.logN w (pr z)),Real.exp_pos _, ?_⟩
    intro x hx
    have he:pr x ≠ -pr z:=fun h=>hx (by simp [h])
    rw [E.cost_psi,green_atom E w he,sub_neg_eq_add]
lemma prod_psi (E:Geo) {ι:Type*} (s:Finset ι) (a:ι→Z) :
    Realizes E s.card (∑ i∈s,a i) (fun x => ∏ i∈s,E.T.psi (a i) x)
      (∑ i∈s,atom (-pr (a i))):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,Finset.sum_empty,Finset.prod_empty]
    exact degree_zero (E.T.sec_const 1) (fun h=>one_ne_zero (congrFun h 0))
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      Finset.sum_insert hi,Finset.prod_insert hi]
    exact ((psi E (a i)).mul ih).adjust (add_comm ..) rfl
lemma of_sec (hf:E.T.Sec d z f) (ne:f≠0) :
    ∃ D,Realizes E d z f D:=by
  obtain ⟨n,a,l,c,rfl,hl,rfl,hc,h⟩:=hf.factor ne
  rw [funext h]
  have hz:=degree_zero ((E.T.sec_phase_sq hl).const_mul c) (fun k=>hc (by simpa using congrFun k 0))
  exact ⟨_,(hz.mul (prod_psi E Finset.univ a)).adjust (by simp) rfl⟩
lemma exists_sec (E:Geo) (D:Divisor) (h:0≤D) (z:Z) (hz:abelSum D = -pr z) :
    ∃ f,Realizes E (degree D) z f D:=by
  revert z
  refine induction_nonneg (motive:=fun D=>∀ z,abelSum D = -pr z →
    ∃ f,Realizes E (degree D) z f D) ?_ ?_ D h
  · intro z hz
    rw [map_zero]
    have hz':pr z=0:=by simpa using hz.symm
    exact ⟨_,degree_zero (E.T.sec_phase_sq hz') (fun k=>by simpa using congrFun k 0)⟩
  · intro D _ ih P z hz
    rw [map_add,abelSum_atom] at hz
    obtain ⟨f,hf⟩:=ih (z+P.up) (by rw [map_add,pr_up];rw [neg_add, ← hz];abel)
    have hp:=psi E (-P.up)
    rw [map_neg,pr_up,neg_neg] at hp
    exact ⟨_,(hf.mul hp).adjust (by simp) (by simp)⟩
end Realizes
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open Filter
namespace OAI.NumberTheory.RFS
variable {p:Nat.Primes}
abbrev padV (K:Amb) (e:Pad p):AbsoluteValue K ℝ :=
  padAV (padRes K e)
def IsRep (K:Amb) (e:Pad p):Prop :=
  ∃ v:Set.range (padV K (p:=p)),e=Classical.choose v.property
lemma exists_rep (K:Amb) (e:Pad p) :
    ∃ e':Pad p,IsRep K e' ∧ ∀ z∈K, ‖e z‖ = ‖e' z‖ := by
  let v:Set.range (padV K (p:=p)):=⟨_,e,rfl⟩
  refine ⟨_,⟨v,rfl⟩,fun z hz => ?_⟩
  exact congrArg (fun a:AbsoluteValue K ℝ=>a ⟨z,hz⟩) (Classical.choose_spec v.property).symm
lemma IsRep.unique {K:Amb} {e e':Pad p} (he:IsRep K e) (he':IsRep K e')
    (h:padV K e=padV K e'):e=e':=by
  obtain ⟨v,rfl⟩:=he
  obtain ⟨w,rfl⟩:=he'
  rw [Classical.choose_spec v.property,Classical.choose_spec w.property] at h
  cases Subtype.ext h
  rfl
set_option maxHeartbeats 370000 in
private lemma finite_approximation (K:Type) [Field K] [NumberField K]
    (S:Finset Nat.Primes) (n:Nat.Primes→ℕ)
    (y:Nat.Primes→AbsoluteValue K ℝ→K) :
    ∃ x:K,
      (∀ p∈S, ∀ v:FinEmb K p,
        ‖v (x - y p (padAV v))‖ ≤ (p.val:ℝ)⁻¹^(n p)) ∧
      (∀ p∉S, ∀ v:FinEmb K p, ‖v x‖ ≤ 1) ∧
      (∀ σ:Arch K, ‖σ x‖ ≤ exp (adelicCost K + ∑ p∈S,n p*log p.val)):=by
  classical
  let b:Place K→K:=fun
    | .arch _=>0
    | .fin ⟨p,v⟩=>if p∈S then y p (padAV v) else 0
  have hb:∀ᶠ v in cofinite,b v=0:=by
    rw [cofinite_place,cofinite_finPlace]
    have hs:∀ᶠ p in cofinite,p∉S:=by
      simp [eventually_cofinite]
    filter_upwards [hs] with p hp
    exact fun _=>ite_eq_right hp
  have hb':∀ {v w:Place K},v.abs=w.abs→b v=b w:=by
    rintro (σ|⟨p,v⟩) (τ|⟨q,w⟩) h
    · rfl
    · exact (Divisor.arch_fin_ne _ _ h).elim
    · exact (Divisor.arch_fin_ne _ _ h.symm).elim
    · have h':p=q:=FinPlace.prime_eq (v:=⟨p,v⟩) (w:=⟨q,w⟩)
        (by rw [show FinPlace.av ⟨p,v⟩=FinPlace.av ⟨q,w⟩ from h];exact fun _ _=>Iff.rfl)
      subst q
      change padAV v=padAV w at h
      simp [b,h]
  let D:=Divisor.arch (adelicCost K + ∑ p∈S,n p*log p.val) - modulus K S n
  have:=placeAPI
  obtain ⟨x,-,hx⟩:=PlaceAPI.approx D (by simp [D,modulus_deg]) b hb hb'
  refine ⟨x,fun p hp v => ?_,fun p hp v => ?_,fun σ => ?_⟩
  · specialize hx (.fin ⟨p,v⟩)
    simp only [b,D,Divisor.sub_apply,Divisor.arch_fin,modulus_fin,ite_eq_left hp,zero_sub] at hx
    rw [exp_neg,exp_nat_mul,exp_log (Nat.cast_pos.mpr p.property.pos), ← inv_pow] at hx
    exact hx
  · simpa [D,b,modulus_fin,hp] using hx (.fin ⟨p,v⟩)
  · simpa [D,b,modulus_arch] using hx (.arch σ)
set_option maxHeartbeats 370000 in
lemma adelic_target (K:Amb) [NumberField K] (S:Finset Nat.Primes)
    (n:Nat.Primes→ℕ) (f:∀ p:Nat.Primes,Pad p→ℂ)
    (hf:∀ p∈S, ∀ e,IsRep K e→f p e∈K⊔padQ e) :
    ∃ x:K,
      (∀ p∈S, ∀ e:Pad p,IsRep K e →
        ‖e (x - f p e)‖ ≤ (p.val:ℝ)⁻¹^(n p)) ∧
      (∀ p∉S, ∀ v:FinEmb K p, ‖v x‖ ≤ 1) ∧
      (∀ σ:Arch K, ‖σ x‖ ≤ exp (adelicCost K + ∑ p∈S,n p*log p.val)):=by
  classical
  have exists_y (p:Nat.Primes) (v:AbsoluteValue K ℝ) :
      ∃ y:K,p∈S → ∀ e:Pad p,IsRep K e→padV K e=v →
        ‖e (y - f p e)‖ ≤ (p.val:ℝ)⁻¹^(n p):=by
    by_cases hp:p∈S
    · by_cases he:∃ e:Pad p,IsRep K e∧padV K e=v
      · obtain ⟨e,her,hev⟩:=he
        have ht:0<(p.val:ℝ):=Nat.cast_pos.mpr p.property.pos
        obtain ⟨y,hy⟩:=padApprox K e (hf p hp e her)
          (show 0<(p.val:ℝ)⁻¹^(n p) by positivity)
        refine ⟨y,fun _ d hdr hdv => ?_⟩
        rw [hdr.unique her (hdv.trans hev.symm)]
        exact hy.le
      · exact ⟨0,fun _ d hdr hdv=>(he ⟨d,hdr,hdv⟩).elim⟩
    · exact ⟨0,fun h=>(hp h).elim⟩
  choose y hy using exists_y
  obtain ⟨x,hx,hb,ha⟩:=finite_approximation K S n y
  refine ⟨x,fun p hp e he => ?_,hb,ha⟩
  rw [← sub_add_sub_cancel (x:ℂ) (y p (padV K e)) (f p e),map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (hx p hp (padRes K e)) (hy p _ hp e he rfl))
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
namespace OAI.NumberTheory.RFS
lemma subspace_basis_subset {F V:Type*} [Field F] [AddCommGroup V] [Module F V]
    (D:Submodule F V) [FiniteDimensional F D]
    {s:Set V} (h:Submodule.span F s=D) :
    ∃ b:Basis (Fin (finrank F D)) F D, ∀ i,(b i:V)∈s:=by
  apply exists_basis_subset (Module.finBasis F D) (s:=D.subtype ⁻¹' s)
  apply Submodule.map_injective_of_injective D.subtype_injective
  rw [Submodule.map_span,Set.image_preimage_eq_of_subset ?_,h,Submodule.map_subtype_top]
  intro x hx
  exact ⟨⟨x,h ▸ Submodule.subset_span hx⟩,rfl⟩
variable {X:Type*}
def Covariant (act:AutC→X→X) (K:Amb) (f:X→ℂ):Prop :=
  ∀ g,Fixes g K → ∀ x,f (act g x)=g (f x)
variable {act:AutC→X→X} {K:Amb} {ι:Type*} [Fintype ι]
variable {D:Submodule ℂ (X→ℂ)}
lemma basis_eval (b:Basis ι ℂ D) (c:ι→ℂ) (x:X) :
    (b.equivFun.symm c).val x = ∑ i,c i*(b i).val x:=by
  simp [Basis.equivFun_symm_apply,Finset.sum_apply]
lemma covariant_iff (b:Basis ι ℂ D) (hb:∀ i,Covariant act K (b i))
    (c:ι→ℂ) :
    Covariant act K (b.equivFun.symm c) ↔ ∀ i,c i∈K:=by
  constructor
  · intro h i
    refine mem_iff_fixed.mpr fun g hg => ?_
    have hvec:(fun i=>g.symm (c i))=c:=by
      apply b.equivFun.symm.injective
      ext x
      apply g.injective
      rw [← h g hg,basis_eval,basis_eval]
      simp only [map_sum,map_mul,RingEquiv.apply_symm_apply]
      exact Finset.sum_congr rfl fun j _=>by rw [hb j g hg]
    exact (congrArg g (congrFun hvec.symm i)).trans (g.apply_symm_apply _)
  · intro h g hg x
    rw [basis_eval,basis_eval,map_sum]
    exact Finset.sum_congr rfl fun i _=>by rw [hb i g hg,map_mul,hg _ (h i)]
lemma basis_bound_fin {p:Nat.Primes} (e:Pad p)
    (b:Basis ι ℂ D) (c:ι→ℂ) (x:X)
    {w B C:ℝ} (hw:0≤w) (hB:0≤B) (hC:0≤C)
    (hb:∀ i, ‖e ((b i).val x)‖ * w≤B)
    (hc:∀ i, ‖e (c i)‖ ≤ C) :
    ‖e ((b.equivFun.symm c).val x)‖ * w≤C*B:=by
  rcases hw.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact mul_nonneg hC hB
  rw [basis_eval,map_sum, ← le_div_iff₀ h]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  rw [map_mul,norm_mul,le_div_iff₀ h,mul_assoc]
  exact mul_le_mul (hc i) (hb i) (by positivity) hC
lemma basis_bound_arch (e:AutC)
    (b:Basis ι ℂ D) (c:ι→ℂ) (x:X)
    {w B C:ℝ} (hw:0≤w) (hC:0≤C)
    (hb:∀ i, ‖e ((b i).val x)‖ * w≤B)
    (hc:∀ i, ‖e (c i)‖ ≤ C) :
    ‖e ((b.equivFun.symm c).val x)‖ * w≤Fintype.card ι*(C*B):=by
  rw [basis_eval,map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) hw).trans ?_
  rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [map_mul,norm_mul,mul_assoc]
  exact mul_le_mul (hc i) (hb i) (by positivity) hC
variable (D act)
lemma section_target [FiniteDimensional ℂ D] (K:Amb) [NumberField K]
    (s:Set (X→ℂ)) (hs:Submodule.span ℂ s=D)
    (hsK:∀ f∈s,Covariant act K f)
    (S:Finset Nat.Primes) (n:Nat.Primes→ℕ)
    (t:∀ p,Pad p→X→ℂ)
    (ht:∀ p∈S, ∀ e,IsRep K e→t p e∈D∧Covariant act (K⊔padQ e) (t p e)) :
    ∃ f∈D,Covariant act K f ∧
      (∀ p∈S, ∀ e:Pad p,IsRep K e → ∀ x {w B:ℝ},0≤w→0≤B →
        (∀ b∈s, ‖e (b x)‖ * w≤B) →
        ‖e (f x - t p e x)‖ * w≤(p.val:ℝ)⁻¹^n p*B) ∧
      (∀ p∉S, ∀ e:Pad p, ∀ x {w B:ℝ},0≤w→0≤B →
        (∀ b∈s, ‖e (b x)‖ * w≤B) → ‖e (f x)‖ * w≤B) ∧
      (∀ e:AutC, ∀ x {w B:ℝ},0≤w→0≤B →
        (∀ b∈s, ‖e (b x)‖ * w≤B) →
        ‖e (f x)‖ * w ≤
          exp (log (finrank ℂ D)+(adelicCost K + ∑ p∈S,n p*log p.val))*B):=by
  classical
  obtain ⟨b,hb⟩:=subspace_basis_subset D hs
  have hbK:=fun i=>hsK _ (hb i)
  have hac (p:Nat.Primes) (e:Pad p) :
      ∃ a,p∈S→IsRep K e →
        (b.equivFun.symm a).val=t p e ∧ ∀ i,a i∈K⊔padQ e:=by
    by_cases h:p∈S∧IsRep K e
    · obtain ⟨htD,htK⟩:=ht p h.1 e h.2
      obtain ⟨a,ha⟩:=b.equivFun.symm.surjective ⟨_,htD⟩
      have hae:(b.equivFun.symm a).val=t p e:=congrArg Subtype.val ha
      refine ⟨a,fun _ _=>⟨hae,(covariant_iff b ?_ a).mp (hae.symm ▸ htK)⟩⟩
      exact fun i g hg=>hbK i g (hg.mono le_sup_left)
    · exact ⟨0,fun hp he=>(h ⟨hp,he⟩).elim⟩
  choose a ha using hac
  choose cK hc hc' hc'' using fun i=>adelic_target K S n (fun p e=>a p e i)
    (fun p hp e he=>(ha p e hp he).2 i)
  let c:=fun i=>(cK i:ℂ)
  refine ⟨(b.equivFun.symm c).val,(b.equivFun.symm c).property,
    (covariant_iff b hbK c).mpr (fun i=>(cK i).property), ?_, ?_, ?_⟩
  · intro p hp e he x w B hw hB h
    have hd:(b.equivFun.symm (c - a p e)).val x =
        (b.equivFun.symm c).val x - t p e x:=by
      rw [map_sub, ← (ha p e hp he).1]
      rfl
    rw [← hd]
    exact basis_bound_fin e b _ x hw hB (by positivity) (fun i=>h _ (hb i))
      (fun i=>hc i p hp e he)
  · intro p hp e x w B hw hB h
    rw [← one_mul B]
    exact basis_bound_fin e b c x hw hB zero_le_one (fun i=>h _ (hb i))
      (fun i=>hc' i p hp (padRes K e))
  · intro e x w B hw hB h
    rw [exp_add,mul_assoc]
    refine (basis_bound_arch e b c x hw (exp_pos _).le (fun i=>h _ (hb i))
      (fun i=>hc'' i (e.toRingHom.comp K.val.toRingHom))).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) (by positivity)
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
namespace OAI.NumberTheory.RFS
variable {X:Type*} (act:AutC→X→X)
def conjFn (g:AutC) (f:X→ℂ):X→ℂ :=
  fun x=>g (f (act g⁻¹ x))
lemma conjFn_one (h:∀ x,act 1 x=x) (f:X→ℂ) :
    conjFn act 1 f=f:=by ext;simp [conjFn,h]
lemma conjFn_mul (h:∀ u v x,act (u*v) x=act u (act v x))
    (g g':AutC) (f:X→ℂ) :
    conjFn act (g*g') f=conjFn act g (conjFn act g' f):=by
  ext
  simp [conjFn,h]
lemma conjFn_smul (g:AutC) (a:ℂ) (f:X→ℂ) :
    conjFn act g (a•f)=g a•conjFn act g f:=by
  ext
  simp [conjFn]
lemma conjFn_sum {ι:Type*} (g:AutC) (s:Finset ι) (f:ι→X→ℂ) :
    conjFn act g (∑ i∈s,f i) = ∑ i∈s,conjFn act g (f i):=by
  ext
  simp [conjFn,Finset.sum_apply]
variable {act} {K:Amb} {f:X→ℂ}
lemma covariant_iff_conj :
    Covariant act K f ↔ ∀ g,Fixes g K→conjFn act g f=f:=by
  constructor
  · intro h g hg
    ext x
    exact (congrArg g (h _ hg.inv x)).trans (g.apply_symm_apply _)
  · intro h g hg x
    have t:=congrFun (h _ hg.inv) x
    rw [conjFn,inv_inv] at t
    exact (g.apply_symm_apply _).symm.trans (congrArg g t)
lemma Covariant.conj {g} (h:Covariant act K f) (hg:Fixes g K):conjFn act g f=f :=
  covariant_iff_conj.mp h g hg
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
namespace OAI.NumberTheory.RFS
namespace Covariant
variable {X:Type*} {act:AutC→X→X}
  {K L:Amb} {f g:X→ℂ}
lemma mono (hf:Covariant act K f) (h:K≤L):Covariant act L f :=
  fun σ hσ=>hf σ (hσ.mono h)
lemma mul (hf:Covariant act K f) (hg:Covariant act K g) :
    Covariant act K (f*g):=by
  intro σ hσ x
  simp [hf σ hσ,hg σ hσ]
lemma add (hf:Covariant act K f) (hg:Covariant act K g) :
    Covariant act K (f+g):=by
  intro σ hσ x
  simp [hf σ hσ,hg σ hσ]
lemma sub (hf:Covariant act K f) (hg:Covariant act K g) :
    Covariant act K (f-g):=by
  intro σ hσ x
  simp [hf σ hσ,hg σ hσ]
lemma pow (hf:Covariant act K f) (n:ℕ) :
    Covariant act K (f^n):=by
  intro σ hσ x
  simp [hf σ hσ]
lemma smul (hf:Covariant act K f) {a:ℂ} (ha:a∈K) :
    Covariant act K (a•f):=by
  intro σ hσ x
  simp [hf σ hσ,hσ _ ha]
lemma conj_map (hf:Covariant act K f)
    (h:∀ σ τ x,act (σ*τ) x=act σ (act τ x)) (σ:AutC) :
    Covariant act (K.map σ.toRingHom.toRatAlgHom) (conjFn act σ f):=by
  rw [covariant_iff_conj]
  intro τ hτ
  have hs:Fixes (σ⁻¹*τ*σ) K:=by
    intro z hz
    change σ.symm (τ (σ z))=_
    exact σ.symm_apply_eq.mpr (hτ (σ z) ⟨z,hz,rfl⟩)
  rw [← conjFn_mul _ h,show τ*σ=σ*(σ⁻¹*τ*σ) by group,
    conjFn_mul _ h,hf.conj hs]
end Covariant
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open NumberField
namespace OAI.NumberTheory.RFS
variable {p:Nat.Primes}
lemma approx_int (K:Amb) [NumberField K] (f:Pad p→ℂ)
    (hf:∀ e,IsRep K e→f e∈K⊔padQ e)
    (hf':∀ e,IsRep K e → ‖e (f e)‖ ≤ 1)
    (r:ℝ) (hr:0<r) :
    ∃ x:𝓞 K, ∀ e,IsRep K e → ‖e ((x:K) - f e)‖ < r:=by
  have hac (v:AbsoluteValue K ℝ) :
      ∃ y:K,v y≤1 ∧ ∀ e:Pad p,IsRep K e→padV K e=v →
        ‖e (y - f e)‖ < r:=by
    by_cases hv:∃ e:Pad p,IsRep K e∧padV K e=v
    · obtain ⟨e,he,rfl⟩:=hv
      obtain ⟨y,hy⟩:=padApprox K e (hf e he) (show 0 < min r 1 from lt_min hr zero_lt_one)
      refine ⟨y, ?_,fun d hd hdv => ?_⟩
      · change ‖e (y:ℂ)‖ ≤ 1
        rw [← sub_add_cancel (y:ℂ) (f e),map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans
          (max_le ((lt_min_iff.mp hy).2.le) (hf' e he))
      · rw [hd.unique he hdv]
        exact (lt_min_iff.mp hy).1
    · exact ⟨0,by simp,fun e he hev=>(hv ⟨e,he,hev⟩).elim⟩
  choose y hy hyv using hac
  obtain ⟨x,hx⟩:=weak_int (fun v:FinEmb K p=>y (padAV v))
    (fun _ _ h=>congrArg y h) (fun v=>hy (padAV v)) (fun _=>r) (fun _=>hr)
  refine ⟨x,fun e he => ?_⟩
  rw [← sub_add_sub_cancel _ (y (padV K e):ℂ) (f e),map_add]
  apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
  refine max_lt ?_ (hyv _ e he rfl)
  rw [map_sub]
  exact hx (padRes K e)
private lemma norm_int_sub_le (K:Amb) [NumberField K] (k:ℕ) (e:Pad p)
    (x y:𝓞 K)
    (h:∀ i,
      ((RingOfIntegers.basis K).equivFun x i:ZMod (p.val^k)) =
      ((RingOfIntegers.basis K).equivFun y i:ZMod (p.val^k))) :
    ‖e ((x:K) - (y:K))‖ ≤ (p.val:ℝ)⁻¹^k:=by
  let b:=(RingOfIntegers.basis K).equivFun
  have hz:∀ i, ∃ z,b x i - b y i=((p.val^k:ℕ):ℤ)*z:=fun i =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (h i).symm
  choose z hz using hz
  have he:x - y=((p.val^k:ℕ):ℤ)•b.symm z:=by
    apply b.injective
    rw [map_sub,map_smul,b.apply_symm_apply]
    exact funext hz
  change ‖padRes K e (algebraMap (𝓞 K) K (x-y))‖ ≤ _
  rw [he,zsmul_eq_mul,Int.cast_natCast,map_mul,map_mul,map_natCast,map_natCast,
    Nat.cast_pow,norm_mul,norm_pow,cp_norm_p]
  exact mul_le_of_le_one_right (by positivity) (finEmb_norm_le_one ..)
lemma local_collision (K:Amb) [NumberField K] (k:ℕ)
    {α ι:Type*} [Fintype α] [Fintype ι] (f:α→ι→Pad p→ℂ)
    (hf:∀ a i e,IsRep K e→f a i e∈K⊔padQ e)
    (hf':∀ a i e,IsRep K e → ‖e (f a i e)‖ ≤ 1)
    (hc:p.val^(k*finrank ℚ K*Fintype.card ι)<Fintype.card α) :
    ∃ a b,a≠b ∧ ∀ i e,IsRep K e →
      ‖e (f a i e - f b i e)‖ ≤ (p.val:ℝ)⁻¹^k:=by
  classical
  have hp:0<p.val:=p.property.pos
  have:NeZero (p.val^k):=⟨by positivity⟩
  choose x hx using fun a i=>approx_int K (f a i) (hf a i) (hf' a i)
    ((p.val:ℝ)⁻¹^k) (by positivity)
  obtain ⟨a,b,hab,h⟩:=Fintype.exists_ne_map_eq_of_card_lt (fun a i j =>
    ((RingOfIntegers.basis K).equivFun (x a i) j:ZMod (p.val^k))) (by
      rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,
        ← finrank_eq_card_basis (integralBasis K), ← pow_mul, ← pow_mul, ← mul_assoc]
      exact hc)
  refine ⟨a,b,hab,fun i e he => ?_⟩
  rw [← sub_add_sub_cancel _ ((x a i:K):ℂ) (f b i e),
    ← sub_add_sub_cancel ((x a i:K):ℂ) ((x b i:K):ℂ) (f b i e),map_add,map_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_
    ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (hx b i e he).le)))
  · rw [← neg_sub,map_neg,norm_neg]
    exact (hx a i e he).le
  · exact norm_int_sub_le K k e _ _ (fun j=>congrFun (congrFun h i) j)
open Divisor
lemma coefficient_box (K:Type) [Field K] [NumberField K] (M:ℕ) (hM:0<M) :
    ∃ x:(Fin (finrank ℚ K)→Fin M)→K,
      Function.Injective x ∧ ∀ v,
        (arch (log M+(adelicCost K+1)+log (finrank ℚ K))).Cost (x v):=by
  obtain ⟨b,hb⟩:=exists_basis_subset (Module.finBasis ℚ K) (small_span K)
  change ∀ i,(arch _).Cost (b i) at hb
  refine ⟨fun v=>b.equivFun.symm fun i => ↑(v i).val, ?_,fun v => ?_⟩
  · intro v w h
    funext i
    exact Fin.ext (Nat.cast_inj (R:=ℚ) |>.mp (congrFun (b.equivFun.symm.injective h) i))
  · beta_reduce
    rw [Basis.equivFun_symm_apply,map_add,map_add]
    have hc (i:Fin (finrank ℚ K)):(arch (log M)).Cost ((v i).val:K):=by
      refine cost_arch.mpr ⟨isIntegral_natCast _,fun σ => ?_⟩
      rw [map_natCast,Complex.norm_natCast,exp_log (Nat.cast_pos.mpr hM)]
      exact Nat.cast_le.mpr (v i).isLt.le
    have hv:=cost_sum Finset.univ _ (fun i _=>(hc i).mul (hb i))
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul,nsmul_eq_mul] using hv
lemma local_samples (K:Amb) [NumberField K] (k m:ℕ)
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    (f:(κ→K)→ι→Pad p→ℂ)
    (hsub:∀ a b i e,f (a - b) i e=f a i e - f b i e)
    (hf:∀ a i e,IsRep K e→f a i e∈K⊔padQ e)
    (hf':∀ a i e,IsRep K e→(∀ j, ‖e (a j)‖ ≤ 1) → ‖e (f a i e)‖ ≤ 1)
    (hm:k*Fintype.card ι < m*Fintype.card κ) :
    ∃ a:κ→K,a≠0 ∧
      (∀ j,(arch (m*log p.val+(adelicCost K+1)+log (finrank ℚ K)+log 2)).Cost (a j)) ∧
      ∀ i e,IsRep K e → ‖e (f a i e)‖ ≤ (p.val:ℝ)⁻¹^k:=by
  classical
  obtain ⟨x,xi,hx⟩:=coefficient_box K (p.val^m) (pow_pos p.property.pos m)
  rw [Nat.cast_pow,log_pow] at hx
  obtain ⟨v,w,hvw,h⟩:=local_collision K k
    (fun v:κ→Fin (finrank ℚ K)→Fin (p.val^m)=>f (x ∘ v))
    (fun v=>hf _) (fun v i e he=>hf' _ i e he (fun j=>by
      have t:=hx (v j) (.fin ⟨_,padRes K e⟩)
      rw [arch_fin,exp_zero] at t
      exact t)) (by
        rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
          ← pow_mul, ← pow_mul, ← mul_assoc,mul_right_comm k,mul_right_comm m]
        exact pow_lt_pow_right₀ p.property.one_lt
          (Nat.mul_lt_mul_of_pos_right hm finrank_pos))
  refine ⟨x ∘ v - x ∘ w, ?_,fun j => ?_,fun i e he => ?_⟩
  · intro ht
    exact hvw (funext fun j=>xi (congrFun (sub_eq_zero.mp ht) j))
  · rw [map_add,Pi.sub_apply,sub_eq_add_neg]
    exact (hx _).add (by rw [cost_neg];exact hx _)
  · rw [hsub]
    exact h i e he
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
variable {α:Type*}
structure Reg (α:Type*) where
  bits:Finset ℕ
  code:(bits→Bool) ≃ α
def Reg.apply (r:Reg α) (w:TapeBits):α:=r.code (fun i=>w i)
instance:CoeFun (Reg α) (fun _=>TapeBits→α) :=
  ⟨Reg.apply⟩
lemma Reg.dep (r:Reg α):DependsOn r r.bits :=
  fun _ _ h=>congrArg r.code (funext fun i=>h i i.prop)
def truncBits {I:Finset ℕ} (x:I→Bool):TapeBits :=
  fun i=>if h:i∈I then x ⟨i,h⟩ else false
def frac (P:α→Prop):ℝ:=(Nat.card {a // P a}:ℝ)/Nat.card α
open Filter
def prob (P:TapeBits→Prop):ℝ :=
  limUnder ((Ultrafilter.of atTop).toFilter) fun I:Finset ℕ =>
    frac (fun x:I→Bool=>P (truncBits x))
def Local (f:TapeBits→α):Prop:=∃ I:Finset ℕ,DependsOn f I
structure Balanced (r:TapeBits→α):Prop where
  isLocal:Local r
  finite:Finite α
  prob_eq (a:α):prob (fun w=>r w=a)=(Nat.card α:ℝ)⁻¹
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Reg
variable {α β:Type*} (r:Reg α)
lemma eq_iff {x y:TapeBits}:r x=r y↔Agree r.bits x y :=
  ⟨fun e i hi=>congrFun (r.code.injective e) ⟨i,hi⟩,fun h=>r.dep h⟩
def put (w:TapeBits) (a:α):TapeBits :=
  fun i=>if h:i∈r.bits then r.code.symm a ⟨i,h⟩ else w i
@[simp] theorem put_apply (w:TapeBits) (a:α):r (r.put w a)=a:=by
  apply r.code.eq_symm_apply.mp
  funext i
  exact dite_eq_left i.property
lemma put_out (w:TapeBits) (a:α) {i:ℕ} (hi:i∉r.bits):r.put w a i=w i :=
  dite_eq_right hi
lemma eq_of_eq_and_out {x y:TapeBits} (e:r x=r y)
    (out:∀ i∉r.bits,x i=y i):x=y:=by
  funext i
  by_cases hi:i∈r.bits
  · exact r.eq_iff.mp e i hi
  · exact out i hi
@[simp] theorem put_self (w:TapeBits):r.put w (r w)=w :=
  r.eq_of_eq_and_out (r.put_apply ..) (fun _ h=>r.put_out _ _ h)
@[simp] theorem put_put (w:TapeBits) (a b:α) :
    r.put (r.put w a) b=r.put w b:=by
  apply r.eq_of_eq_and_out (by simp)
  intro i hi
  simp [put_out,hi]
lemma put_disjoint {s:Reg β} (h:Disjoint r.bits s.bits) (w:TapeBits) (b:β) :
    r (s.put w b)=r w :=
  r.dep (fun _ hi=>s.put_out _ _ (Finset.disjoint_left.mp h hi))
lemma surjective:Function.Surjective r :=
  fun a=>⟨_,r.put_apply (fun _=>false) a⟩
include r in
lemma finite:Finite α:=Finite.of_equiv _ r.code
lemma card_eq:Nat.card α=2^r.bits.card:=by
  rw [← Nat.card_congr r.code,Nat.card_fun]
  simp
lemma isLocal:Local r:=⟨_,r.dep⟩
lemma bits_subset {I:Set ℕ} (h:DependsOn r I) : ↑r.bits ⊆ I:=by
  classical
  let x:TapeBits:=fun _=>false
  let y:TapeBits:=fun i=>if i∈I then false else true
  have h':r x=r y:=h (fun _ hi=>(ite_eq_left hi).symm)
  intro i hi
  simpa [x,y] using (r.eq_iff.mp h' i hi).symm
lemma ext {r s:Reg α} (h:∀ w,r w=s w):r=s:=by
  have hb:r.bits=s.bits:=Finset.coe_injective (Set.Subset.antisymm
    (r.bits_subset (funext h ▸ s.dep))
    (s.bits_subset ((funext h).symm ▸ r.dep)))
  obtain ⟨b,c⟩:=r
  obtain ⟨d,k⟩:=s
  change b=d at hb
  subst d
  congr
  apply Equiv.ext;intro x
  have e:(fun i:b=>truncBits x i)=x:=funext fun i=>dite_eq_left i.property
  rw [← e]
  exact h _
lemma based (f:α→α):Based (fun w=>r.put w (f (r w))) r.bits where
  out w _ hi:=r.put_out w _ hi
  agree x y h:=r.eq_iff.mp (by rw [put_apply,put_apply,r.eq_iff.mpr h])
def gate:Equiv.Perm α →* Gate where
  toFun g :=
    { perm :=
        { toFun:=fun w=>r.put w (g (r w))
          invFun:=fun w=>r.put w (g.symm (r w))
          left_inv:=fun w=>by simp
          right_inv:=fun w=>by simp }
      finite:=⟨_,r.based g⟩ }
  map_one':=Gate.ext fun w=>r.put_self w
  map_mul' g h:=Gate.ext fun w=>by
    change _=r.put (r.put w (h (r w))) (g (r (r.put w (h (r w)))))
    rw [put_put,put_apply]
    rfl
lemma gate_eq (g:Equiv.Perm α) (w:TapeBits):r.gate g w=r.put w (g (r w)):=rfl
lemma gate_on (g:Equiv.Perm α):(r.gate g).On r.bits:=r.based g
@[simp] theorem gate_apply (g:Equiv.Perm α) (w:TapeBits):r (r.gate g w)=g (r w) :=
  r.put_apply ..
@[simp] theorem gate_inv_apply (g:Equiv.Perm α) (w:TapeBits) :
    r ((r.gate g)⁻¹ w)=g⁻¹ (r w):=r.put_apply ..
def raw (I:Finset ℕ):Reg (I→Bool):=⟨I,Equiv.refl _⟩
@[simp] theorem raw_bits (I:Finset ℕ):(raw I).bits=I:=rfl
@[simp] theorem raw_apply (I:Finset ℕ) (w:TapeBits) :
    raw I w=(fun i:I=>w i):=rfl
def relabel (e:α ≃ β):Reg β:=⟨r.bits,r.code.trans e⟩
@[simp] theorem relabel_bits (e:α ≃ β):(r.relabel e).bits=r.bits:=rfl
@[simp] theorem relabel_apply (e:α ≃ β) (w:TapeBits):r.relabel e w=e (r w):=rfl
def bit (i:ℕ):Reg Bool:=(raw {i}).relabel (Equiv.funUnique _ _)
@[simp] theorem bit_bits (i:ℕ):(bit i).bits = {i}:=rfl
@[simp] theorem bit_apply (i:ℕ) (w:TapeBits):bit i w=w i:=rfl
def rename (e:ℕ ↪ ℕ):Reg α :=
  let f:r.bits ≃ (r.bits.map e:Finset ℕ) :=
    (Equiv.Set.image _ _ e.injective).trans (Set.equivOfEq (Finset.coe_map ..).symm)
  ⟨_,(Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans r.code⟩
@[simp] theorem rename_bits (e:ℕ ↪ ℕ):(r.rename e).bits=r.bits.map e:=rfl
@[simp] theorem rename_apply (e:ℕ ↪ ℕ) (w:TapeBits) :
    r.rename e w=r (w ∘ e):=rfl
variable (s:Reg β)
def prod (h:Disjoint r.bits s.bits):Reg (α×β) :=
  let f:(r.bits ∪ s.bits:Finset ℕ) ≃ (r.bits ⊕ s.bits) :=
    (Set.equivOfEq (Finset.coe_union ..)).trans (Equiv.Set.union (Finset.disjoint_coe.mpr h))
  ⟨_,(Equiv.arrowCongr f (Equiv.refl Bool)).trans <|
      (Equiv.sumArrowEquivProdArrow ..).trans <|
      Equiv.prodCongr r.code s.code⟩
@[simp] theorem prod_bits (h:Disjoint r.bits s.bits) :
    (r.prod s h).bits=r.bits ∪ s.bits:=rfl
@[simp] theorem prod_apply (h:Disjoint r.bits s.bits) (w:TapeBits) :
    r.prod s h w=(r w,s w):=rfl
lemma prod_put (h:Disjoint r.bits s.bits) (w:TapeBits) (a:α×β) :
    (r.prod s h).put w a=r.put (s.put w a.2) a.1:=by
  apply (r.prod s h).eq_of_eq_and_out
  · rw [put_apply,prod_apply,put_apply,s.put_disjoint h.symm,put_apply]
  · intro i hi;rw [put_out _ _ _ hi]
    simp only [prod_bits,Finset.mem_union,not_or] at hi
    rw [put_out _ _ _ hi.1,put_out _ _ _ hi.2]
section
variable {ι:Type*} [Fintype ι] {γ:ι→Type*} (q:∀ i,Reg (γ i))
  (h:Pairwise (fun i j=>Disjoint (q i).bits (q j).bits))
include h in
def pi:Reg (∀ i,γ i) :=
  let f:((i:ι)×(q i).bits) ≃ ↥(Finset.univ.biUnion fun i=>(q i).bits) :=
    Equiv.ofBijective (fun p=>⟨p.2,Finset.mem_biUnion.mpr ⟨p.1,Finset.mem_univ _,p.2.prop⟩⟩) <| by
      constructor
      · rintro ⟨i,x⟩ ⟨j,y⟩ e
        have e':x.val=y.val:=by exact (congrArg Subtype.val e)
        have hij:i=j:=by
          by_contra ne
          exact (Finset.disjoint_left.mp (h ne) x.prop) (e'.symm ▸ y.prop)
        subst j
        cases Subtype.ext e'
        rfl
      · rintro ⟨z,hz⟩
        obtain ⟨i,-,hi⟩:=Finset.mem_biUnion.mp hz
        exact ⟨⟨i,z,hi⟩,rfl⟩
  ⟨_,(Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans <|
      (Equiv.piCurry _).trans <|
      Equiv.piCongrRight (fun i=>(q i).code)⟩
@[simp] theorem pi_bits:(pi q h).bits=Finset.univ.biUnion fun i=>(q i).bits:=rfl
@[simp] theorem pi_apply (w:TapeBits):pi q h w=(fun i=>q i w):=rfl
end
lemma exists_bits (I:Finset ℕ) (h:Nat.card α=2^I.card) :
    ∃ r:Reg α,r.bits=I:=by
  have:0<Nat.card α:=h.symm ▸ Nat.two_pow_pos _
  have:=(Nat.card_pos_iff.mp this).2
  obtain ⟨e⟩:=Finite.card_eq.mp ((raw I).card_eq.trans h.symm)
  exact ⟨⟨I,e⟩,rfl⟩
lemma exists_subset {n:ℕ} (h:Nat.card α=2^n) {I:Set ℕ} (hI:I.Infinite) :
    ∃ r:Reg α, ↑r.bits ⊆ I:=by
  obtain ⟨J,sub,rfl⟩:=hI.exists_subset_card_eq n
  obtain ⟨r,rfl⟩:=exists_bits J h
  exact ⟨r,sub⟩
lemma exists_disjoint {n:ℕ} (h:Nat.card α=2^n) (I:Finset ℕ) :
    ∃ r:Reg α,Disjoint r.bits I:=by
  obtain ⟨r,hr⟩:=exists_subset h I.finite_toSet.infinite_compl
  exact ⟨r,Finset.disjoint_left.mpr (fun _ hi=>hr hi)⟩
end Reg
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open Gems OAI.NumberTheory.RankCircuits.Flow
variable {W:Type} {α:W→Type}
structure Slab (α:W→Type) where
  c:Ctx α
  A:Type
  [group:AddCommGroup A]
  code:c.Ω→A
  peel:A→c.Ω
  left:Function.LeftInverse peel code
  s:c.I→ℝ
  additive (P:Ports):((c.reveals (P:=P) s).pull peel).Additive
instance rinst3ca20ff2:rankInstanceType (@Slab.group) := @Slab.group
namespace Slab
variable {P Q:Ports}
variable (x y:Slab α)
def dawn:Test P x.A:=(x.c.reveals x.s).pull x.peel
@[simp] theorem dawn_additive:(x.dawn (P:=P)).Additive:=x.additive _
@[simp] theorem dawn_read :
    (x.dawn (P:=P)).pull x.code=x.c.reveals x.s:=by
  rw [dawn,Test.pull_pull,x.left.comp_eq_id,Test.pull_id]
abbrev Hom:=x.A →+ y.A
def Timely (f:x.Hom y):=∀ P,(y.dawn (P:=P)).pull f≤x.dawn
def Clamp (H:ℝ):=∀ i, |x.s i| ≤ H
variable {x y}
lemma Clamp.dawn {H} (h:x.Clamp H) :
    (x.dawn (P:=P)).Bounded H:=by
  simpa [Slab.dawn,Gems.Ctx.reveals] using fun i=>(abs_le.mp (h i)).2
lemma Clamp.mono {H K} (h:x.Clamp H) (l:H≤K) :
    x.Clamp K:=fun i=>(h i).trans l
variable (x y)
def prod:Slab α where
  c:=x.c.prod y.c
  A:=x.A×y.A
  code p:=(x.code p.1,y.code p.2)
  peel p:=(x.peel p.1,y.peel p.2)
  left p:=Prod.ext (x.left _) (y.left _)
  s:=Sum.elim x.s y.s
  additive p:=by
    rw [Gems.Ctx.reveals_prod]
    simpa [dawn,Function.comp_def] using
      ((x.dawn_additive (P:=p)).pull (AddMonoidHom.fst x.A y.A)).add
        (y.dawn_additive.pull (AddMonoidHom.snd x.A y.A))
@[simp] theorem dawn_prod :
    (x.prod y).dawn (P:=P)=x.dawn.pull Prod.fst+y.dawn.pull Prod.snd:=by
  simp [dawn,prod,Gems.Ctx.reveals_prod]
  rfl
@[simp] theorem code_prod (p) :
    (x.prod y).code p=(x.code p.1,y.code p.2):=rfl
variable {I:Type} [Fintype I]
lemma reveals_pi (c:I→Ctx α) (s:(i:I)→(c i).I→ℝ) :
    (Ctx.pi c).reveals (P:=P) (fun j=>s j.1 j.2) =
      ∑ i,((c i).reveals (s i)).pull (fun t=>t i):=by
  simp [Gems.Ctx.reveals,Gems.Ctx.pi,Fintype.sum_sigma];rfl
variable (u:I→Slab α)
def pi:Slab α where
  c := .pi fun i=>(u i).c
  A:=(i:I)→(u i).A
  code p i:=(u i).code (p i)
  peel p i:=(u i).peel (p i)
  left _:=funext fun i=>(u i).left _
  s j:=(u j.1).s j.2
  additive p:=by
    rw [reveals_pi _ (fun i=>(u i).s),Test.sum_pull]
    apply Test.additive_sum
    intro i _
    simpa [dawn,Function.comp_def] using
      ((u i).dawn_additive (P:=p)).pull (Pi.evalAddMonoidHom (fun j=>(u j).A) i)
@[simp] theorem dawn_pi :
    (pi u).dawn (P:=P) = ∑ i,(u i).dawn.pull (fun t=>t i):=by
  simp [dawn,pi,reveals_pi _ (fun i=>(u i).s)]
  rfl
@[simp] theorem code_pi (p) (i) :
    (pi u).code p i=(u i).code (p i):=rfl
lemma reveals_shift (c:Ctx α) (s:c.I→ℝ) (d:ℝ) :
    c.reveals (P:=P) (fun i=>s i+d)=(c.reveals s).shift d:=by simp [Gems.Ctx.reveals]
def late (d:ℝ):Slab α :=
  { x with s:=fun i=>x.s i+d
           additive:=fun p=>by
            rw [reveals_shift,← Test.pull_shift]
            exact (x.additive p).shift _ }
@[simp] theorem dawn_late (d:ℝ) :
    (x.late d).dawn (P:=P)=x.dawn.shift d:=by simp [dawn,late,reveals_shift]
def play (t:Test P x.A):Tape x.c P:=⟨x.s,t.pull x.code⟩
@[simp] theorem scene_play (t:Test P x.A) :
    (x.play t).scene=x.c.reveals x.s+t.pull x.code:=rfl
lemma scene_late (t:Test P x.A) (d) :
    ((x.late d).play (t.shift d)).scene=(x.play t).scene.shift d:=by
  simp [late,reveals_shift]
lemma play_prod (t:Test P x.A) (u:Test P y.A) :
    (x.prod y).play (t.pull Prod.fst+u.pull Prod.snd)=(x.play t).prod (y.play u):=by
  simp only [play,Tape.prod]
  erw [Test.add_pull,Test.pull_pull,Test.pull_pull,Test.pull_pull,Test.pull_pull] <;> rfl
end Slab
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press.Slab
open Gems OAI.NumberTheory.RankCircuits.Flow
variable {W:Type} {α:W→Type} {P:Ports} {x y:Slab α}
lemma ahead {H:ℝ} (hx:x.Clamp H) :
    Test.exact (-H) id≤x.c.reveals (P:=P) x.s :=
  (Ctx.exact_rev ..).trans (Gems.Ctx.reveals_mono fun i=>(abs_le.mp (hx i)).1)
lemma wall_plain (t:Test P (x.A×y.A)) (u:Test P y.A) (d:ℝ) (hd:0≤d) :
    ((x.prod y).play (t+u.pull Prod.snd)).scene.Stitch
      (((0:Tape x.c Clock.dry).prod (.step y.c d)).scene)
      ((x.prod (y.late d)).play (t+(u.shift d).pull Prod.snd)).scene:=by
  let X:=x.c.reveals (P:=P) x.s
  let T:=t.pull (x.prod y).code
  let Y:=(y.play u).scene
  let b:=((0:Tape x.c Clock.dry).prod (.step y.c d)).scene
  have e (x y:Slab α) (t:Test P (x.A×y.A)) (u:Test P y.A) :
      ((x.prod y).play (t+u.pull Prod.snd)).scene =
        ((x.c.reveals x.s).pull Prod.fst+t.pull (x.prod y).code) +
        (y.play u).scene.pull Prod.snd:=by
    simp [prod,Gems.Ctx.reveals_prod,Function.comp_def]
    ac_rfl
  rw [e]
  erw [e x (y.late d) t (u.shift d),scene_late]
  let a:=(X.pull (fun w:(x.prod y).c.Ω=>w.1)+T) +
    Y.pull (fun w:(x.prod y).c.Ω=>w.2)
  have l:Test.exact 0 Prod.fst≤b:=by
    unfold b;rw [Tape.prod_scene]
    exact le_trans (by simpa using Test.pull_mono (Tape.zero_read (P:=Clock.dry) x.c id) (@Prod.fst _ y.c.Ω)) Test.fst_le
  have r:Test.exact d Prod.snd≤b:=by
    unfold b;rw [Tape.prod_scene]
    exact le_trans (by simpa using Test.pull_mono (Tape.step_read (P:=Clock.dry) y.c d id) (@Prod.snd x.c.Ω _)) Test.snd_le
  change a.Stitch b
    ((X.pull (fun w:(x.prod y).c.Ω=>w.1)+T) +
      (Y.shift d).pull (fun w:(x.prod y).c.Ω=>w.2))
  apply Test.Stitch.add
  · refine .left Test.fst_le (fun _ _=>Test.exact_le.mpr ?_)
    intro i j q
    exact congrArg _ (Prod.ext (q.eq l) (q.eq ((Test.exact_mono hd).trans r)))
  · have cr:=Test.Stitch.carry (A:=a) Y Prod.snd 0 d (by rw [Test.shift_zero];exact Test.snd_le) r
    erw [Test.pull_shift,zero_add] at cr
    exact cr
lemma wall {t:Test P (x.A×y.A)} (u:Test P y.A) (ht:t.Additive)
    {B H} (lt:t.Bounded B) (hy:y.Clamp H) {d} (hd:0≤d) (far:B ≤ -H+d) :
    ((x.prod y).play (t+u.pull Prod.snd)).scene.Stitch
      (((0:Tape x.c Clock.dry).prod (.step y.c d)).scene)
      (((x.play (t.pull (fun a=>(a,0)))).prod ((y.late d).play (u.shift d))).scene):=by
  apply (wall_plain t u d hd).down
  erw [← play_prod x (y.late d) _ (u.shift d),scene_play,scene_play,Test.add_pull,Test.add_pull]
  let Y:=y.late d
  let c:=(x.prod Y).code
  let r:=(x.prod Y).c.reveals (P:=P) (x.prod Y).s
  let s:=r+(t.pull c+((u.shift d).pull Prod.snd).pull c)
  have l:Y.c.reveals (P:=P) Y.s=(y.c.reveals y.s).shift d:=reveals_shift ..
  have j:Test.exact B Prod.snd≤r:=by
    have g:Test.exact B id≤Y.c.reveals (P:=P) Y.s:=by
      rw [l];refine (Test.exact_mono far).trans ?_
      exact Test.shift_mono (ahead (P:=P) hy) d
    dsimp only [r,prod]
    rw [Gems.Ctx.reveals_prod]
    exact le_trans (by exact Test.pull_mono g (@Prod.snd x.c.Ω _)) Test.snd_le
  have a:t.pull c ≤ s:=Test.fst_le.trans Test.snd_le
  have b:t.pull (fun p=>(0,Y.code p.2)) ≤ s:=by
    apply lt.pull_le
    intro v w h
    exact Prod.ext rfl (congrArg Y.code (h.eq (j.trans Test.fst_le)))
  refine Test.add_le.mpr ⟨Test.fst_le,Test.add_le.mpr ⟨?_,Test.snd_le.trans Test.snd_le⟩⟩
  erw [Test.pull_pull,Test.pull_pull]
  have:c - (fun p=>(0,Y.code p.2))=fun p=>(x.code p.1,0):=by
    funext p;exact Prod.ext (sub_zero _) (sub_self _)
  have k:=ht.sub a b;erw [this] at k;exact k
abbrev twist (x y:Slab α) (f:x.Hom y):(x.prod y).Hom y :=
  AddMonoidHom.snd _ _ - f.comp (AddMonoidHom.fst ..)
abbrev mix (x y:Slab α) (f:x.Hom y):=twist x y f ∘ (x.prod y).code
lemma push {t:Test P y.A} (ht:t.Additive) {B H K}
    (lt:t.Bounded B) (hx:x.Clamp H) (hy:y.Clamp K)
    {f:x.Hom y} (hf:x.Timely y f) {d:ℝ}
    (far:max K B + -d ≤ -H) :
    ((x.play 0).prod ((y.late (-d)).play (t.shift (-d)))).scene.Stitch
      (Tape.tap _ d (mix x y f) (P:=Clock.dry)).scene
      ((x.prod y).play (t.pull (twist x y f))).scene:=by
  let u:=y.dawn+t
  let m:=mix x y f
  let n (p:(x.prod y).c.Ω):=f (x.code p.1)
  let k (p:(x.prod y).c.Ω):=y.code p.2
  let b:=(Tape.tap _ d m (P:=Clock.dry)).scene
  let r:=(x.c.reveals (P:=P) x.s).pull (fun w:(x.prod y).c.Ω=>w.1)
  have v:(y.play t).scene=u.pull y.code:=by simp [u]
  erw [Tape.prod_scene,scene_play x,Test.zero_pull,add_zero,scene_late,v,
    Test.pull_shift,Test.pull_pull]
  let a:=r+(u.shift (-d)).pull k
  have i:a.Stitch b r :=
    .left Test.fst_le fun _ _ =>
      (Tape.zero_read (x.prod y).c _).trans (Tape.zero_le_tap ..)
  have j:Test.exact (-H) Prod.fst≤a:=by
    refine le_trans ?_ Test.fst_le
    exact Test.pull_mono (ahead (P:=P) hx) (@Prod.fst _ y.c.Ω)
  have bound:(u.shift (-d)).Bounded (-H):=by
    have:u.Bounded (max K B) :=
      Test.bounded_add.mpr ⟨hy.dawn.mono (le_max_left ..),lt.mono (le_max_right ..)⟩
    exact (this.shift _).mono far
  have l:(u.shift (-d)).pull n≤a :=
    bound.pull_le fun _ _ h=>congrArg (f ∘ x.code) (h.eq j)
  have ready:(u.pull m).shift (-d)≤a:=by
    rw [Test.pull_shift]
    exact ((y.dawn_additive.add ht).shift _).sub (f:=k) Test.snd_le l
  have o:a.Stitch b (u.pull m):=by
    have p:=Test.Stitch.carry u m (-d) d ready
      (show _≤b from Tape.tap_read ..)
    rw [neg_add_cancel,Test.shift_zero] at p
    exact p
  apply (i.add o).down
  rw [scene_play,Test.pull_pull]
  change _≤r+(y.dawn+t).pull m
  rw [Test.add_pull]
  dsimp only [prod]
  rw [Gems.Ctx.reveals_prod,← dawn_read y,Test.pull_pull]
  refine Test.add_le.mpr ⟨Test.add_le.mpr ⟨Test.fst_le, ?_⟩,
    Test.snd_le.trans Test.snd_le⟩
  have nn:(y.dawn (P:=P)).pull n≤r:=by
    simpa [r] using! Test.pull_mono
      (Test.pull_mono (hf P) x.code) (@Prod.fst _ y.c.Ω)
  change (y.dawn.pull k)≤_
  rw [show k=m+n from (sub_add_cancel k n).symm]
  exact y.dawn_additive.plus (Test.fst_le.trans Test.snd_le) (nn.trans Test.fst_le)
end Slab
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Stamp
variable (s:Stamp)
def width:ℝ:=s.t*s.ell
def nu:ℝ:=s.t*(s.a⁻¹ - s.b⁻¹)
def rate:ℝ:=s.nu/s.width
lemma width_pos:0<s.width:=mul_pos s.t_pos s.ell_pos
lemma nu_pos:0<s.nu:=mul_pos s.t_pos s.mu_pos
lemma rate_pos:0<s.rate:=div_pos s.nu_pos s.width_pos
lemma rate_mul:s.rate*s.width=s.nu:=div_mul_cancel₀ _ s.width_pos.ne'
lemma rate_eq:s.rate=s.mu/s.ell :=
  mul_div_mul_left _ _ s.t_pos.ne'
lemma inv_b_le_rate:s.b⁻¹ ≤ s.rate:=by
  rw [s.rate_eq,le_div_iff₀ s.ell_pos]
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos))
    (inv_pos.mpr s.pos').le).trans_eq
  unfold Band.mu
  field_simp [s.pos.ne',s.pos'.ne']
lemma rate_le_inv_a:s.rate ≤ s.a⁻¹:=by
  rw [s.rate_eq,div_le_iff₀ s.ell_pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos s.pos' s.pos)) (inv_pos.mpr s.pos).le)
  apply le_of_eq
  unfold Band.mu
  field_simp [s.pos.ne',s.pos'.ne']
def Thin (v:Stamp):Prop:=s.toBand=v.toBand∧s.t≤v.t
lemma Thin.refl:s.Thin s:=⟨rfl,le_rfl⟩
variable {s v r:Stamp}
lemma Thin.trans (h:s.Thin v) (k:v.Thin r):s.Thin r :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩
lemma Thin.width_le (h:s.Thin v):s.width≤v.width:=by
  rw [width,width,h.1]
  exact mul_le_mul_of_nonneg_right h.2 v.ell_pos.le
lemma Thin.rate (h:s.Thin v):s.rate=v.rate:=by
  rw [rate_eq,rate_eq,h.1]
def long (n:ℕ):Stamp :=
  { a:=1
    b:=Real.exp (1/4)
    pos:=one_pos
    lt:=Real.one_lt_exp_iff.mpr (by norm_num)
    t:=4*(n+1)
    t_pos:=by positivity
    b_le:=by
      rw [mul_one, ← Real.le_log_iff_exp_le (by norm_num)]
      exact le_trans (by norm_num:(1:ℝ)/4≤1-2⁻¹) (Real.one_sub_inv_le_log_of_pos (by norm_num)) }
lemma long_ell (n:ℕ):(long n).ell=1/4:=by
  simp [Band.ell,long]
@[simp] theorem long_width (n:ℕ):(long n).width=n+1:=by
  rw [width,long_ell]
  simp only [long]
  ring
end OAI.NumberTheory.RankCircuits.Square.Stamp
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits.Square (Stamp)
structure Menu where
  carrier:Set Stamp
  reserved (n:ℕ):Stamp.long n∈carrier
namespace Menu
instance:SetLike Menu Stamp where
  coe:=Menu.carrier
  coe_injective:=by rintro ⟨_,_⟩ ⟨_,_⟩ rfl;rfl
@[simp] theorem long_mem (M:Menu) (n:ℕ):Stamp.long n∈M:=M.reserved n
instance:PartialOrder Menu := .ofSetLike Menu
instance:OrderTop Menu where
  top:=⟨Set.univ,fun _=>trivial⟩
  le_top _ _ _:=trivial
@[simp] theorem mem_top (s:Stamp):s∈(⊤ : Menu):=trivial
def generated (S:Set Stamp):Menu :=
  ⟨S ∪ Set.range Stamp.long,fun n=>Or.inr ⟨n,rfl⟩⟩
lemma subset_generated (S:Set Stamp):S ⊆ generated S:=fun _ h=>Or.inl h
lemma countable_generated {S:Set Stamp} (h:S.Countable) :
    (generated S:Set Stamp).Countable :=
  h.union (Set.countable_range Stamp.long)
end Menu
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.Square.Stamp
def Apart (s t:Stamp):Prop:=s.b≤t.a∨t.b ≤ s.a
def Tiles (t a b:ℝ):List Stamp→Prop
  | []=>a=b
  | s :: l=>s.t=t∧s.a=a∧Tiles t s.b b l
end OAI.NumberTheory.RankCircuits.Square.Stamp
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Area
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Filter Topology Real
def delta (n:ℕ):ℝ:=(n+2:ℝ)⁻¹
lemma delta_pos (n):0<delta n:=by unfold delta;positivity
lemma exp_delta_le (n):exp (delta n)≤2:=by
  rw [← le_log_iff_exp_le (by norm_num)]
  apply le_trans _ (one_sub_inv_le_log_of_pos (by norm_num))
  unfold delta
  have:(2:ℝ)≤n+2:=by simp
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)
lemma delta_lim:Tendsto delta atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
def label (W:ℝ) (n:ℕ) (h:ℝ):Stamp where
  a:=exp (-h)
  b:=exp (delta n + -h)
  pos:=exp_pos _
  lt:=exp_lt_exp.mpr (lt_add_of_pos_left _ (delta_pos n))
  b_le:=by rw [exp_add];gcongr;exact exp_delta_le n
  t:=max W 1*delta n^2
  t_pos:=mul_pos (lt_max_of_lt_right zero_lt_one) (pow_pos (delta_pos n) _)
lemma ell_label (W n h):(label W n h).ell=delta n:=by
  simp [Band.ell,label, ← exp_sub]
lemma width_label (W n h):(label W n h).width=max W 1*delta n^3:=by
  rw [Stamp.width,ell_label]
  simp only [label];ring
structure Fleet (M:Menu) (W:ℝ) where
  n:ℕ
  tag:Fin n→M
  apart:Pairwise (fun i j=>(tag i).val.Apart (tag j).val)
  width : ∑ i,(tag i).val.width=W
variable {M:Menu} (hall:∀ s,s∈M) (W:ℝ)
def needle:Filter M :=
  atTop.bind fun n=>atTop.map fun h=>⟨label W n h,hall _⟩
lemma needle_lim {f:M→ℝ} {g:ℕ→ℝ} {x:ℝ} (h:Tendsto g atTop (𝓝 x))
    (k:∀ n,Tendsto (fun y=>f ⟨label W n y,hall _⟩) atTop (𝓝 (g n))) :
    Tendsto f (needle hall W) (𝓝 x):=by
  intro s hs
  change ∀ᶠ n in atTop, ∀ᶠ y in atTop,f ⟨label W n y,hall _⟩∈s
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr hs)] with n hn
  exact (k n).eventually hn
lemma needle_width:Tendsto (fun s:M=>s.val.width) (needle hall W) (𝓝 0):=by
  have h:=(delta_lim.pow 3).const_mul (max W 1)
  rw [zero_pow (by decide),mul_zero] at h
  exact needle_lim hall W h (fun n=>by simp_rw [width_label];exact tendsto_const_nhds)
lemma needle_t:Tendsto (fun s:M=>s.val.t) (needle hall W) (𝓝 0):=by
  have h:=(delta_lim.pow 2).const_mul (max W 1)
  rw [zero_pow (by decide),mul_zero] at h
  exact needle_lim hall W h (fun _=>tendsto_const_nhds)
lemma needle_a:Tendsto (fun s:M=>s.val.a) (needle hall W) (𝓝 0) :=
  needle_lim hall W tendsto_const_nhds (fun _=>tendsto_exp_neg_atTop_nhds_zero)
lemma needle_ratio:Tendsto (fun s:M=>s.val.a/s.val.b) (needle hall W) (𝓝 1):=by
  have h:=delta_lim.neg.rexp
  rw [neg_zero,exp_zero] at h
  refine needle_lim hall W h (fun n => ?_)
  simp only [label, ← exp_sub,show ∀ y, -y-(delta n+ -y) = -delta n by intro y;ring]
  exact tendsto_const_nhds
lemma needle_scaled :
    Tendsto (fun s:M=>s.val.a/s.val.width) (needle hall W) (𝓝 0):=by
  refine needle_lim hall W tendsto_const_nhds (fun n => ?_)
  simp_rw [width_label]
  simpa [label] using tendsto_exp_neg_atTop_nhds_zero.div_const (max W 1*delta n^3)
lemma needle_t_sq :
    Tendsto (fun s:M=>s.val.t^2/s.val.width) (needle hall W) (𝓝 0):=by
  have h:=delta_lim.const_mul (max W 1)
  rw [mul_zero] at h
  refine needle_lim hall W h (fun n => ?_)
  simp_rw [width_label]
  have hm:0 < max W 1:=lt_max_of_lt_right zero_lt_one
  have k:(max W 1*delta n^2)^2/(max W 1*delta n^3)=max W 1*delta n:=by
    have:=delta_pos n
    field_simp
  simp only [label,k]
  exact tendsto_const_nhds
lemma exists_fleet (hw:1≤W) {P:M→Prop} (h:∀ᶠ s in needle hall W,P s) :
    ∃ F:Fleet M W, ∀ i,P (F.tag i):=by
  change ∀ᶠ n in atTop, ∀ᶠ h in atTop,P ⟨label W n h,hall _⟩ at h
  obtain ⟨n,hn⟩:=h.exists
  obtain ⟨x,hx⟩:=eventually_atTop.mp hn
  let g (i:Fin ((n+2)^3)):M:=⟨label W n (x+i.val*delta n),hall _⟩
  have sep {i j} (hij:i<j):(g j).val.b≤(g i).val.a:=by
    have h:(i.val:ℝ)+1≤j.val:=by exact_mod_cast hij
    simp only [g,label,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h (delta_pos n).le]
  refine ⟨⟨_,g,?_,?_⟩,fun i=>hx _ (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (delta_pos n).le))⟩
  · intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun h=>Or.inr (sep h)) (fun h=>Or.inl (sep h))
  · simp only [g,width_label,max_eq_left hw,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,delta]
    push_cast
    field_simp
end OAI.NumberTheory.RFS.Area
end
noncomputable section
namespace OAI.NumberTheory.RFS.Area
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Filter Topology Real
open DeskTheory.Proof PNT
variable (τ:Stamp)
def catches (s:Stamp):Finset Nat.Primes :=
  primesOC (-log s.a+log τ.a) (-log s.a+(log τ.b - s.ell))
lemma caught {s q} (h:q∈catches τ s) :
    τ.a≤q.val*s.a∧q.val*s.b≤τ.b:=by
  obtain ⟨lo,hi⟩:=mem_primesOC.mp h
  unfold logp at lo hi
  rw [Band.ell,log_div s.pos'.ne' s.pos.ne'] at hi
  have qp:0<(q.val:ℝ):=by exact_mod_cast q.prop.pos
  rw [← log_le_log_iff τ.pos (mul_pos qp s.pos),
      ← log_le_log_iff (mul_pos qp s.pos') τ.pos',
      log_mul qp.ne' s.pos.ne',log_mul qp.ne' s.pos'.ne']
  constructor <;> linarith
def depth (s:Stamp) (q:Nat.Primes):ℝ :=
  (τ.t-s.t)*log q.val/(q.val*s.b)
def coupon (s:Stamp):ℝ :=
  ∑ q∈catches τ s,depth τ s q
lemma coupon_eq (s:Stamp) :
    s.a*coupon τ s=(s.a/s.b)*(τ.t-s.t) *
      Reciprocal.window (log τ.a) (log τ.b - s.ell) (-log s.a):=by
  rw [coupon,Reciprocal.window,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  unfold depth logp;rw [div_mul_eq_div_div];ring
variable {M:Menu} (hall:∀ s,s∈M) (W:ℝ)
lemma needle_escape (q:Nat.Primes) :
    ∀ᶠ s in needle hall W,q∉catches τ s.val:=by
  have h:=(needle_a hall W).const_mul (q.val:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds τ.pos)] with s hs using
    fun k=>hs.not_ge (caught τ k).1
lemma needle_coupon (pnt:PNT.Basic) :
    Tendsto (fun s:M=>s.val.a*coupon τ s.val) (needle hall W) (𝓝 τ.width):=by
  have hw:Tendsto
      (fun s:M=>Reciprocal.window (log τ.a) (log τ.b - s.val.ell) (-log s.val.a))
      (needle hall W) (𝓝 τ.ell):=by
    have h:=tendsto_const_nhds (x:=(0:ℝ)) |>.max
      ((delta_lim.const_sub (log τ.b)).sub_const (log τ.a))
    have e:log τ.b - 0 - log τ.a=τ.ell:=by
      rw [Band.ell,log_div τ.pos'.ne' τ.pos.ne',sub_zero]
    rw [e,max_eq_right τ.ell_pos.le] at h
    refine needle_lim hall W h (fun n => ?_)
    simp_rw [ell_label]
    simpa only [label,log_exp,neg_neg] using
      Reciprocal.tendsto_window pnt (log τ.a) (log τ.b - delta n)
  simp_rw [coupon_eq]
  have h:=((needle_ratio hall W).mul ((needle_t hall W).const_sub τ.t)).mul hw
  rw [sub_zero,one_mul] at h
  exact h
end OAI.NumberTheory.RFS.Area
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
variable {G:Scale}
variable {I J:Obj.{0}} {n m:(fixed ℕ)}
def Bits (I:Obj.{0}) (b:(fixed ℕ)):=hcard I=2^b
namespace Bits
lemma finite (x:Bits I n):HFinite I:=by
  unfold Bits at x
  (suffices q7:∀ {I:Type} {n:ℕ},Nat.card I=(2:ℕ)^n→Finite I by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (x) (ze (rep_hcard w2) (ppow (zs (2:ℕ)) w4)) (fun w5 w6=>(zb (zf (zy (rep_finite (w2.reidx w5))) (fun w7=>(@q7 (w1 (w5.run w7)) (w3 (w5.run w7)) (w6 w7))))))))))))));intro I n x
  by_contra f
  have:Infinite I:=not_finite_iff_infinite.mp f
  exact (pow_ne_zero n (by decide:(2:ℕ)≠0)) (x.symm.trans (Nat.card_eq_zero_of_infinite))
lemma ne (x:Bits I n):Nonempty I:=by
  have:=x.finite
  unfold Bits at x
  (suffices q7:∀ {I:Type} {n:ℕ},Nat.card I=(2:ℕ)^n→Finite I→Nonempty I by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (x) (ze (rep_hcard w2) (ppow (zs (2:ℕ)) w4)) (fun w5 w6=>(zp (this) (zy (rep_finite (w2.reidx w5))) (fun w7 w8=>(zb (zf (zj ((w2.reidx w5).reidx w7)) (fun w9=>(@q7 ((fun i=>w1 (w5.run i)) (w7.run w9)) ((fun i=>w3 (w5.run i)) (w7.run w9)) (w6 (w7.run w9)) (w8 w9))))))))))))))));intro I n x this
  by_contra! h;simp at x
  exact (pow_ne_zero n (by decide:(2:ℕ)≠0)) x.symm
lemma prod (x:Bits I n) (y:Bits J m):Bits ((ProdObj I J)) (n+m):=by
  unfold Bits at *
  (suffices q7:∀ {I:Type} {n:ℕ},Nat.card I=(2:ℕ)^n → ∀ {J:Type} {m:ℕ},Nat.card J=(2:ℕ)^m→Nat.card (I×J)=(2:ℕ)^(n+m) by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (x) (ze (rep_hcard w2) (ppow (zs (2:ℕ)) w4)) (fun w5 w6=>(zx (J) (zs (Type)) (fun w7 w8=>(zx (m) (zs (ℕ)) (fun w9 w10=>(zp (y) (ze (rep_hcard w8) (ppow (zs (2:ℕ)) w10)) (fun w11 w12=>(zb (zf (ze (rep_hcard (rep_prod ((w2.reidx w5).reidx w11) (w8.reidx w11))) (ppow (zs (2:ℕ)) (pa ((w4.reidx w5).reidx w11) (w10.reidx w11)))) (fun w13=>(@q7 ((fun i=>w1 (w5.run i)) (w11.run w13)) ((fun i=>w3 (w5.run i)) (w11.run w13)) (w6 (w11.run w13)) (w7 (w11.run w13)) (w9 (w11.run w13)) (w12 w13))))))))))))))))))));intro I n x J m y;rw [Nat.card_prod,x,y,pow_add]
lemma deck (x:Bits I n) (m:(fixed ℕ)):Bits (Deck m I) (n*m):=by
  unfold Bits at *; (suffices q7:∀ {I:Type} {n:ℕ},Nat.card I=(2:ℕ)^n → ∀ (m:ℕ),Nat.card (Fin m→I)=(2:ℕ)^(n*m) by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (x) (ze (rep_hcard w2) (ppow (zs (2:ℕ)) w4)) (fun w5 w6=>(zx (m) (zs (ℕ)) (fun w7 w8=>(zb (zf (ze (rep_hcard (rep_arr (rep_hfin w8) (w2.reidx w5))) (ppow (zs (2:ℕ)) (pm (w4.reidx w5) w8))) (fun w9=>(@q7 (w1 (w5.run w9)) (w3 (w5.run w9)) (w6 w9) (w7 w9))))))))))))))));intro I n x m;rw [Nat.card_fun,Nat.card_fin,x,pow_mul]
lemma bit:Bits Bit 1:=by unfold Bits;refine (finish (j:=Stage.first) _ (fun i=>Nat.card Bool=(2:ℕ)^1) (ze (rep_hcard (zs (Bool))) (ppow (zs (2:ℕ)) (zs (1)))) (fun _ => ?_));simp
lemma fin (n:(fixed ℕ)):Bits (HFin (2^n)) n:=hcard_hFin _
lemma onto (x:Bits I n) (y:Bits J m) (le:m≤n) :
    ∃ g:(Arr I J),Balanced g:=by
  have a:=x.finite;have b:=y.finite
  unfold Bits at *
  (suffices q7:∀ {I:Type} {n:ℕ},Nat.card I=(2:ℕ)^n → ∀ {J:Type} {m:ℕ},Nat.card J=(2:ℕ)^m→Finite I→Finite J→m≤n → ∃ (g:I→J),Std.Balanced g by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (x) (ze (rep_hcard w2) (ppow (zs (2:ℕ)) w4)) (fun w5 w6=>(zx (J) (zs (Type)) (fun w7 w8=>(zx (m) (zs (ℕ)) (fun w9 w10=>(zp (y) (ze (rep_hcard w8) (ppow (zs (2:ℕ)) w10)) (fun w11 w12=>(zp (a) (zy (rep_finite ((w2.reidx w5).reidx w11))) (fun w13 w14=>(zp (b) (zy (rep_finite ((w8.reidx w11).reidx w13))) (fun w15 w16=>(zp (le) (ple (((w10.reidx w11).reidx w13).reidx w15) ((((w4.reidx w5).reidx w11).reidx w13).reidx w15)) (fun w17 w18=>(zb (zf (zw (rep_arr (((((w2.reidx w5).reidx w11).reidx w13).reidx w15).reidx w17) ((((w8.reidx w11).reidx w13).reidx w15).reidx w17)) (fun w19 w20 w21 w22=>(zq (zm (zm (zm zk ((((((w2.reidx w5).reidx w11).reidx w13).reidx w15).reidx w17).reidx w20)) (((((w8.reidx w11).reidx w13).reidx w15).reidx w17).reidx w20)) w22)))) (fun w19=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w5.run i)) (w11.run i)) (w13.run i)) (w15.run i)) (w17.run w19)) ((fun i=>(fun i=>(fun i=>(fun i=>w3 (w5.run i)) (w11.run i)) (w13.run i)) (w15.run i)) (w17.run w19)) ((fun i=>(fun i=>(fun i=>w6 (w11.run i)) (w13.run i)) (w15.run i)) (w17.run w19)) ((fun i=>(fun i=>(fun i=>w7 (w11.run i)) (w13.run i)) (w15.run i)) (w17.run w19)) ((fun i=>(fun i=>(fun i=>w9 (w11.run i)) (w13.run i)) (w15.run i)) (w17.run w19)) ((fun i=>(fun i=>w12 (w13.run i)) (w15.run i)) (w17.run w19)) ((fun i=>w14 (w15.run i)) (w17.run w19)) (w16 (w17.run w19)) (w18 w19))))))))))))))))))))))))));intro I n x J m y a b le
  apply Std.Balanced.of_dvd
  rw [x,y];exact pow_dvd_pow _ le
end Bits
def Budget (I:Obj.{0}) (R:(fixed ℝ)):=∃ n:(fixed ℕ),Bits I n∧(Grow 2 ((n:(fixed ℝ))) R)
variable {R S:(fixed ℝ)}
namespace Budget
lemma finite (x:Budget I R):HFinite I :=
  let ⟨_,h,_⟩:=x;h.finite
lemma ne (x:Budget I R):Nonempty I :=
  let ⟨_,h,_⟩:=x;h.ne
lemma test (x:Budget I R) (c:Clock G) (h:(Grow 2 R ((c.q:(fixed ℝ))^10))):Testable I:=by
  have:=x.finite
  obtain ⟨n,b,u⟩:=x
  exact c.testable (n:=n) b.le (u.trans h)
lemma mono (x:Budget I R) (h:(Grow 2 R S)):Budget I S:=by
  obtain ⟨_,b,u⟩:=x;exact ⟨_,b,u.trans h⟩
lemma prod (x:Budget I R) (y:Budget J R):Budget ((ProdObj I J)) R:=by
  obtain ⟨_,b,u⟩:=x;obtain ⟨_,c,v⟩:=y
  exact ⟨_,b.prod c,by rw [hnatCast_add];exact u.add v⟩
lemma deck (x:Budget I R) (h:(Grow 2 (R*m) S)):Budget (Deck m I) S:=by
  obtain ⟨_,b,u⟩:=x
  exact ⟨_,b.deck _,by rw [hnatCast_mul];exact (u.mul (Grow.refl _)).trans h⟩
lemma bit (h:(Grow 2 1 R)):Budget Bit R :=
  ⟨_,Bits.bit,by rwa [hnatCast_one]⟩
end Budget
variable {c:Clock G}
abbrev Slim (c:Clock G) (I:Obj.{0}):=Budget I ((c.q:(fixed ℝ))^4)
abbrev Tiny (c:Clock G) (I:Obj.{0}):=Budget I (c.q:(fixed ℝ))
lemma slim_of (x:Budget I R) (h:(Grow 2 R ((c.q:(fixed ℝ))^4))):Slim c I:=x.mono h
lemma qPow {a b:ℕ} (c:Clock G) (h:a≤b):Grow 2 ((c.q:Hy ℝ)^a) ((c.q:Hy ℝ)^b):=by
  have p:=(c.q_trigger.2.lt_of_mod (Grow.refl _) (trop_hnatCast _)).le
  exact Grow.of_nonneg_le (pow_nonneg (trop_hnatCast _) _) (pow_le_pow_right₀ p h)
lemma Tiny.slim (x:Tiny c I):Slim c I:=x.mono (by simpa using qPow c (by decide:1≤4))
lemma Slim.testable (x:Slim c I):Testable I:=x.test c (qPow c (by decide))
lemma Tiny.testable (x:Tiny c I):Testable I:=x.slim.testable
lemma deck_test (x:Slim c I) (h:(Grow 2 ((n:(fixed ℝ))) ((c.q:(fixed ℝ))^6))) :
    Testable (Deck n I) :=
  (x.deck (S:=(c.q:(fixed ℝ))^10) (by
    have q:=(Grow.refl (g:=(2:Hy ℝ)) ((c.q:Hy ℝ)^4)).mul h
    rwa [← pow_add] at q)).test c (Grow.refl _)
lemma tiny_of_poly (x:∃ n,Bits I n) (y:(Grow ((c.q:(fixed ℝ))) ((hcard I:(fixed ℝ))) 1)) :
    Tiny c I:=by
  obtain ⟨n,e⟩:=x
  refine ⟨n,e,?_⟩
  rw [e] at y
  by_contra h
  have hn:Much 2 1 (n:Hy ℝ):=c.q_trigger.2.trans h
  have hl:=(show Much 2 (c.q:Hy ℝ) (n:Hy ℝ) from h).lt_bound
    (hn.lt_of_mod (Grow.zero _) (trop_hnatCast _))
  exact two_fast n hn (y.expand ((Grow.of_nonneg_le (trop_hnatCast _) hl.le).trans (Grow.selfBound _)))
variable (c)
lemma tiny_bit:Tiny c Bit:=Budget.bit c.q_trigger.2.grow
lemma tiny_q:Tiny c (HFin c.q):=⟨_,Bits.fin _,(c.L_trigger.2.lower (Grow.selfBound _)).toWeaker.grow⟩
lemma tiny_N:Tiny c (HFin c.N):=by
  refine ⟨_,Bits.fin _,?_⟩
  rw [hnatCast_mul,hnatCast_pow]
  have g:=(Grow.of_nonneg_le (g:=(c.L:Hy ℝ)) (trop_hnatCast _) c.g_trigger.2).trans (Grow.selfBound _)
  exact ((Grow.selfBound _).mulOne (g.powOne 3)).trans_much c.L_trigger.2 |>.toWeaker.grow
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open IPred
structure Beat (c:Clock G) (X:C.Obj) where
  w:(fixed ℤ)→(HX.Hom X X)
  legal_w:Legal w
  zero:w 0 = .id X
  add (a b):w (a+b)=(w a).comp (w b)
  period (t):w (c.N*t) = .id X
  half:w ((c.N/2:(fixed ℕ)):(fixed ℤ)) = -Hom.id X
  two_ker:(Hom.id X+Hom.id X).ker = ⊥
variable {c:Clock G} {X Z:C.Obj}
def Beat.Locks (u:Beat c X) (v:Beat c Z) (f:HX.Hom X Z):Prop :=
  ∀ a,f.comp (u.w a)=(v.w a).comp f
def Beat.Stable (u:Beat c X) (U:X.Sub):Prop :=
  ∀ a,(u.w a).image U≤U
structure Screen (I:NSA.Obj.{0}) (X:C.Obj) where
  atSet:IPred I→X.Sub
  legal_atSet:Legal atSet
  full:atSet fullP = ⊤
  empty:atSet emptyP = ⊥
  cap {u v t}:(∀ i,i∈t↔i∈u∧i∈v)→atSet t=atSet u⊓atSet v
  cup {u v t}:(∀ i,i∈t↔i∈u∨i∈v)→atSet t=atSet u⊔atSet v
variable {I D:NSA.Obj.{0}}
def Reads {α:NSA.Obj.{0}} (P:(fixed ℝ))
    (x:(Arr α ((Arr I (fixed ℝ))))) (good θ:IPred α):Prop :=
  ∃ (A:NSA.Obj.{0}) (_:HFinite A) (s:(Arr (fixed ℕ) ((Arr α A)))) (n:(fixed ℕ)),
    (hcard A:(fixed ℝ))≤P∧(n:(fixed ℝ))≤P ∧
    (∀ a,a∈good → ∀ b,b∈good→s 0 a=s 0 b) ∧
    (∀ (t:(fixed ℕ)),t<n → ∀ h:A, ∃ i:I,
      ∀ a,a∈good → ∀ b,b∈good→s t a=h→s t b=h →
        |x a i - x b i| ≤ P⁻¹→s (t+1) a=s (t+1) b) ∧
    (∀ a,a∈good → ∀ b,b∈good→s n a=s n b →
      (a∈θ→b∈θ))
structure Rig (I D:NSA.Obj.{0}) (c:Clock G) (X Z:C.Obj) where
  A:NSA.Obj.{0}
  B:NSA.Obj.{0}
  C':NSA.Obj.{0}
  x:(Arr A ((Arr I (fixed ℝ))))
  y:(Arr B ((Arr I (fixed ℝ))))
  z:(Arr C' ((Arr I (fixed ℝ))))
  sx:Screen A X
  sz:Screen C' Z
  u:Beat c X
  v:Beat c Z
  stable_x (p):u.Stable (sx.atSet p)
  stable_z (p):v.Stable (sz.atSet p)
  shift:D→((Arr B (fixed ℤ)))→IPred B→(HX.Hom X Z)
  legal_shift:Legal shift
  lock (d s p):u.Locks v (shift d s p)
  plus (d s) {p q r} :
    (∀ b,b∈r↔b∈p∨b∈q)→(∀ b,b∈p→b∈q→False) →
    shift d s r=shift d s p+shift d s q
  phase (d:D) (s t:(Arr B (fixed ℤ))) (p:IPred B) (j:(fixed ℤ)) :
    (∀ b,b∈p→t b=s b+j) →
    shift d t p=(v.w j).comp (shift d s p)
  momentum (d s p) (l:IPred A) (r:IPred C') :
    (∀ a,a∈l → ∀ b,b∈p → ∀ c',
      (∀ i, |x a i - (z c' i+y b i)| ≤ (c.M:(fixed ℝ))⁻¹)→c'∈r) →
    (shift d s p).image (sx.atSet l) ≤ sz.atSet r
namespace Rig
variable (r:Rig I D c X Z)
def bare (d:D):=r.shift d (iconst _ (0:(fixed ℤ))) fullP
def freq {A:NSA.Obj.{0}} (θ:(Arr D (IPred A))) (a:A):(fixed ℝ) :=
  (Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2→ρ.2→Prop))×ρ.1.2) (fun ρ=>ℝ) (fun ρ => ↑(Nat.card { d // ρ.1.2 d ρ.2 }) / ↑(Nat.card ρ.1.1.1.2)) (push _ (fun ρ=>ρ.1.2) _ (push _ (fun ρ=>ρ.1.2→ρ.2→Prop) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (D)) (A)) (θ)) (a)) _ (zc (fun w0=>(zx (D) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (θ) (rep_arr w2 (rep_arr w4 (zs (Prop)))) (fun w5 w6 w7=>(zd (a) (w4.reidx w5) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)) w10) (zs (ℝ)))))))))))))))
structure Laser (P p:(fixed ℝ)) (h:G.R) where
  bound_x (a i) : |r.x a i| ≤ P
  bound_y (b i) : |r.y b i| ≤ P
  bound_z (a i) : |r.z a i| ≤ P
  dim_x:X.dim≤G.res P
  nonneg:0≤p
  le_one:p≤1
  θ:(Arr D (IPred r.A))
  good:IPred r.A
  coverage (a):a∈good→p≤freq θ a
  reads (d):Reads P r.x good (θ d)
  loss (d) :
    (X.dim - (r.sx.atSet good).dim) +
      (r.sx.atSet (θ d)⊓(r.bare d).ker).dim≤h
end Rig
abbrev Play (I D:NSA.Obj.{0}):=(ProdObj D (((Arr (((Arr I (fixed ℝ)))) (fixed ℤ)))))
abbrev Choir (I D:NSA.Obj.{0}) (m:(fixed ℕ)) :=
  (Arr (HFin m) ((Arr (fixed ℕ) (Play I D))))
abbrev Stage (X:C.Obj) (k:(fixed ℕ)) [G.Small (HFin k)] :=
  HX.Obj.pi (fun _:HFin k=>X)
namespace Rig
variable (r:Rig I D c X Z)
def eval (a:Play I D):HX.Hom X Z :=
  r.shift (ifst a) (icomp (isnd a) r.y) fullP
lemma legal_eval:Legal r.eval:=by
  have:=r.legal_shift
  unfold eval
  exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (legal_shift r w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (legal_auto _ w1)))) (legal_auto _ w1)))))
variable {m:(fixed ℕ)} [G.Small (HFin m)] (k:(fixed ℕ)) [G.Small (HFin k)]
def run (M:Choir I D m):HX.Hom (Stage X k) (Stage Z m) :=
  Hom.pi fun i=>Hom.copi fun j=>r.eval (M i (hval j))
lemma legal_run:Legal (r.run (m:=m) k):=by
  unfold run;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi w1) (legal_auto _ w1)) (plot_proof _)) (legal_auto _ w1)) (plot_fun (fun w5 _ w7 _=>(legal_auto Z w5)))) (plot_fun (fun w5 w6 w7 w8=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copi w5) (legal_auto _ w5)) (plot_proof _)) (legal_auto Z w5)) (plot_fun (fun w9 _ w11 _=>(legal_auto X w9)))) (plot_fun (fun w9 w10 w11 w12=>(Plot.app (legal_eval r w9) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w9) (legal_auto _ w9)) (legal_auto _ w9)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w9) (legal_auto _ w9)) (legal_auto _ w9)) ((w4.reindex w6).reindex w10)) (w8.reindex w10))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w9) w12)))))))))))))
end Rig
structure Menu (I D:NSA.Obj.{0}) (m:(fixed ℕ)) where
  seeds:NSA.Obj.{0}
  [test:Testable seeds]
  [nonempty:Nonempty seeds]
  trial:(Arr seeds (Choir I D m))
instance {m:Hy ℕ} (M:Menu I D m):Testable M.seeds:=M.test
instance {m:Hy ℕ} (M:Menu I D m):Nonempty M.seeds:=M.nonempty
def Menu.Solves {m:(fixed ℕ)} [G.Small (HFin m)] (M:Menu I D m)
    (V:C.Obj) (c:Clock G) (P:(fixed ℝ)) (ε:G.R):Prop :=
  ∀ {k:(fixed ℕ)} [G.Small (HFin k)] {X Z:C.Obj}
    (r:Rig I D c X Z) {p:(fixed ℝ)} {h:G.R},
    r.Laser P p h→(k:(fixed ℝ))≤p*m →
    ∀ f:HX.Hom (Stage X k) V,f.ker = ⊥ →
    ∀ b:G.R,0≤b→G.res m≤b^2 →
      ∃ s,(r.run k (M.trial s)).ker.dim≤G.res m*h+b*X.dim+ε
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {A I:NSA.Obj.{0}}
open IPred
namespace Mask
def cap (s t:IPred A):IPred A:=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop))×(ρ.1.2→Prop)) (fun ρ=>ρ.1.1.2→Prop) (fun ρ a=>ρ.1.2 a∧ρ.2 a) (push _ (fun ρ=>ρ.1.2→Prop) _ (push _ (fun ρ=>ρ.2→Prop) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (s)) (t)) _ (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zd (s) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (t) (rep_arr (w2.reidx w3) (zs (Prop))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (rep_arr ((w2.reidx w3).reidx w6) (zs (Prop))))))))))))))
def cup (s t:IPred A):IPred A:=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop))×(ρ.1.2→Prop)) (fun ρ=>ρ.1.1.2→Prop) (fun ρ a=>ρ.1.2 a∨ρ.2 a) (push _ (fun ρ=>ρ.1.2→Prop) _ (push _ (fun ρ=>ρ.2→Prop) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (s)) (t)) _ (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zd (s) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (t) (rep_arr (w2.reidx w3) (zs (Prop))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (rep_arr ((w2.reidx w3).reidx w6) (zs (Prop))))))))))))))
def inv (s:IPred A):IPred A:=(Prog.read ((ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop)) (fun ρ=>ρ.1.2→Prop) (fun ρ a=>¬ρ.2 a) (push _ (fun ρ=>ρ.2→Prop) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (s)) _ (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zd (s) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (rep_arr (w2.reidx w3) (zs (Prop))))))))))))
def fiber (f:(Arr A I)) (i:I):IPred A:=(Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2→ρ.2))×ρ.1.2) (fun ρ=>ρ.1.1.1.2→Prop) (fun ρ a=>ρ.1.2 a=ρ.2) (push _ (fun ρ=>ρ.1.2) _ (push _ (fun ρ=>ρ.1.2→ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (I)) (f)) (i)) _ (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zx (I) (zs (Type)) (fun w3 w4=>(zd (f) (rep_arr w2 w4) (fun w5 w6 w7=>(zd (i) (w4.reidx w5) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)) w10) (rep_arr ((w2.reidx w5).reidx w8) (zs (Prop))))))))))))))))
variable {s t:IPred A} {a:A}
@[simp] theorem mem_cap:a∈cap s t↔a∈s∧a∈t:=by (suffices q7:∀ {A:Type} {s t:A→Prop} {a:A},(fun (a:A)=>s a∧t a) a↔s a∧t a by exact (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zd (s) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (t) (rep_arr (w2.reidx w3) (zs (Prop))) (fun w6 w7 w8=>(zd (a) ((w2.reidx w3).reidx w6) (fun w9 w10 w11=>(zb (zf (zi (rep_truth (rep_ieval (((w2.reidx w3).reidx w6).reidx w9) (zs (Prop)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))) w11)) (za (rep_truth (rep_ieval (((w2.reidx w3).reidx w6).reidx w9) (zs (Prop)) ((w5.reidx w6).reidx w9) w11)) (rep_truth (rep_ieval (((w2.reidx w3).reidx w6).reidx w9) (zs (Prop)) (w8.reidx w9) w11)))) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w12)) ((fun i=>w4 (w6.run i)) (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))));intro A s t a;rfl
@[simp] theorem mem_cup:a∈cup s t↔a∈s∨a∈t:=by (suffices q7:∀ {A:Type} {s t:A→Prop} {a:A},(fun (a:A)=>s a∨t a) a↔s a∨t a by exact (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zd (s) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (t) (rep_arr (w2.reidx w3) (zs (Prop))) (fun w6 w7 w8=>(zd (a) ((w2.reidx w3).reidx w6) (fun w9 w10 w11=>(zb (zf (zi (rep_truth (rep_ieval (((w2.reidx w3).reidx w6).reidx w9) (zs (Prop)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))) w11)) (zo (rep_truth (rep_ieval (((w2.reidx w3).reidx w6).reidx w9) (zs (Prop)) ((w5.reidx w6).reidx w9) w11)) (rep_truth (rep_ieval (((w2.reidx w3).reidx w6).reidx w9) (zs (Prop)) (w8.reidx w9) w11)))) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w12)) ((fun i=>w4 (w6.run i)) (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))));intro A s t a;rfl
@[simp] theorem mem_inv:a∈inv s↔a∉s:=by (suffices q7:∀ {A:Type} {s:A→Prop} {a:A},(fun (a:A)=>¬s a) a ↔ ¬s a by exact (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zd (s) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (a) (w2.reidx w3) (fun w6 w7 w8=>(zb (zf (zi (rep_truth (rep_ieval ((w2.reidx w3).reidx w6) (zs (Prop)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) w8)) (zn (rep_truth (rep_ieval ((w2.reidx w3).reidx w6) (zs (Prop)) (w5.reidx w6) w8)))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro A s a;rfl
@[simp] theorem mem_fiber {f:(Arr A I)} {i:I}:a∈fiber f i↔f a=i:=by (suffices q7:∀ {A I:Type} {f:A→I} {i:I} {a:A},(fun (a:A)=>f a=i) a↔f a=i by exact (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zx (I) (zs (Type)) (fun w3 w4=>(zd (f) (rep_arr w2 w4) (fun w5 w6 w7=>(zd (i) (w4.reidx w5) (fun w8 w9 w10=>(zd (a) ((w2.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zf (zi (rep_truth (rep_ieval (((w2.reidx w5).reidx w8).reidx w11) (zs (Prop)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (((w4.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11))) w13)) (ze (rep_ieval (((w2.reidx w5).reidx w8).reidx w11) (((w4.reidx w5).reidx w8).reidx w11) ((w7.reidx w8).reidx w11) w13) (w10.reidx w11))) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>w6 (w8.run i)) (w11.run w14)) (w9 (w11.run w14)) (w12 w14))))))))))))))))));intro A I f i a;rfl
def someOf (f:(Arr I (IPred A))) (s:IPred I):IPred A :=
  (Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.2→Prop))×(ρ.1.2→ρ.1.1.2→Prop)) (fun ρ=>ρ.1.1.1.2→Prop) (fun ρ a=>∃ i,ρ.1.2 i∧ρ.2 i a) (push _ (fun ρ=>ρ.1.2→ρ.1.1.2→Prop) _ (push _ (fun ρ=>ρ.2→Prop) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (I)) (s)) (f)) _ (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zx (I) (zs (Type)) (fun w3 w4=>(zd (s) (rep_arr w4 (zs (Prop))) (fun w5 w6 w7=>(zd (f) (rep_arr (w4.reidx w5) (rep_arr (w2.reidx w5) (zs (Prop)))) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)) w10) (rep_arr ((w2.reidx w5).reidx w8) (zs (Prop))))))))))))))))
@[simp] theorem mem_someOf {f:(Arr I (IPred A))} {s:IPred I} :
    a∈someOf f s ↔ ∃ i,i∈s∧a∈f i:=by (suffices q7:∀ {A I:Type} {s:I→Prop} {f:I→A→Prop} {a:A},(fun (a:A)=>∃ (i:I),s i∧f i a) a ↔ ∃ (i:I),s i∧f i a by exact (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zx (I) (zs (Type)) (fun w3 w4=>(zd (s) (rep_arr w4 (zs (Prop))) (fun w5 w6 w7=>(zd (f) (rep_arr (w4.reidx w5) (rep_arr (w2.reidx w5) (zs (Prop)))) (fun w8 w9 w10=>(zd (a) ((w2.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zf (zi (rep_truth (rep_ieval (((w2.reidx w5).reidx w8).reidx w11) (zs (Prop)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (((w4.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11))) w13)) (zw (((w4.reidx w5).reidx w8).reidx w11) (fun w14 w15 w16 w17=>(za (rep_truth (rep_ieval ((((w4.reidx w5).reidx w8).reidx w11).reidx w15) (zs (Prop)) (((w7.reidx w8).reidx w11).reidx w15) w17)) (rep_truth (rep_ieval ((((w2.reidx w5).reidx w8).reidx w11).reidx w15) (zs (Prop)) (rep_ieval ((((w4.reidx w5).reidx w8).reidx w11).reidx w15) (rep_arr ((((w2.reidx w5).reidx w8).reidx w11).reidx w15) (zs (Prop))) ((w10.reidx w11).reidx w15) w17) (w13.reidx w15))))))) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>w6 (w8.run i)) (w11.run w14)) (w9 (w11.run w14)) (w12 w14))))))))))))))))));intro A I s f a;rfl
end Mask
open Mask
namespace Screen
variable (s:Screen A V)
variable {p q:IPred A}
lemma mono (h:∀ a,a∈p→a∈q):s.atSet p ≤ s.atSet q :=
  inf_eq_left.mp (s.cap (t:=p) (fun a=>(and_iff_left_of_imp (h a)).symm)).symm
lemma all (h:∀ a,a∈p):s.atSet p = ⊤ :=
  top_unique ((le_of_eq s.full.symm).trans (s.mono fun a _=>h a))
lemma none (h:∀ a,a∉p):s.atSet p = ⊥ :=
  bot_unique ((s.mono fun a hp=>(h a hp).elim).trans (le_of_eq s.empty))
lemma cover [G.Small I] (f:(Arr I (IPred A))) (cov:∀ a,a∈p → ∃ i,a∈f i)
    {U:V.Sub} (h:∀ i,s.atSet (f i)≤U):s.atSet p≤U:=by
  have e:=ipred_telescope (fun t=>(U⊔s.atSet (someOf f t)).dim)
    (fun t i _=>by
      rw [s.cup (u:=f i) (v:=someOf f t) (t:=someOf f (plus i t)) (by simp)]
      rw [←sup_assoc,sup_eq_left.mpr (h i)])
    (fun _=>plot_fun fun P _ _ ht =>
      Plot.app (Plot.app (Sub.legal_dim P) (legal_auto V P))
        (Plot.app (Plot.app (Plot.app (Sub.legal_sup P) (legal_auto V P)) (legal_auto U P))
          (Plot.app (s.legal_atSet P) (Prog.plot_read _ _ _ (Prog.plot_push _ _ (Prog.plot_push _ _ (legal_auto _ P) ht) (legal_auto f P))))))
  rw [s.none (p:=someOf f emptyP) (by simp),sup_bot_eq] at e
  have a:=Sub.eq_of_le_of_dim_ge le_sup_left e
  apply (s.mono (q:=someOf f fullP) (fun a ha=>by simpa using cov a ha)).trans
  rw [a];exact le_sup_right
end Screen
end OAI.NumberTheory.EllipticRank.SAM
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
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
def span (b:Band) (t:ℝ) :=
  max 0 (Real.log ((b.b/(1-t))/(b.a/(1+t))))
lemma span_zero (b:Band):span b 0=b.ell:=by
  simpa [span,Band.ell] using max_eq_right b.ell_pos.le
lemma span_limit (b:Band):Tendsto (span b) (𝓝[>] 0) (𝓝 b.ell):=by
  rw [← span_zero]
  apply tendsto_nhdsWithin_of_tendsto_nhds
  change ContinuousAt (span b) 0
  have:=b.pos
  have:=b.pos'
  unfold span
  fun_prop (disch:=positivity)
namespace Reel
variable (A:Spectrum.Arena C v.2)
include A
lemma mask_tax_cost {y:Config S K Ω} (hy:y.Valid) (b:Band) (f:Ω→𝓞 K)
    (hf:y.Holds 0 f) {r:ℝ} (hr:0<r) {t:ℝ} (ht:0<t) (ht':t<1) :
    C.cost (.fin v) (y+mask b f (r*t) r) ≤
      C.cost (.fin v) (y+mask b f 0 r)+r*t*span b t:=by
  let z:Sensor K Ω:=⟨b,f,0,r⟩
  let z':={ z with center:=r*t }
  have ht1:=mul_pos hr ht
  have ht2:=(mul_lt_of_lt_one_right hr ht')
  have old:0∈Set.Ioo z.minus z.plus:=by simp [z,Sensor.minus,Sensor.plus,hr]
  have new:0∈Set.Ioo z'.minus z'.plus:=⟨sub_neg.mpr ht2,add_pos ht1 hr⟩
  have g (u:ℝ):(mask (S:=S) b f u r).Good:=good_mask.mpr hr.le
  have h:=A.add_shift_sensor (ts:=0) (z:=z)
    ⟨hy.add (g 0),by simp⟩ (by simp [mask,z]) old (by simpa using hf.add) ht1.le
  dsimp only at h
  rw [show { z with center:=z.center+r*t }=z' from by simp [z,z']] at h
  have hi:z'.hi 0=b.b/(1-t):=by
    simp [z',z,Sensor.hi,Sensor.minus,show r - r*t=(1-t)*r by ring]
    exact mul_div_mul_right _ _ hr.ne'
  have lo:z'.lo 0=b.a/(1+t):=by
    simp [z',z,Sensor.lo,Sensor.plus,show r*t+r=(1+t)*r by ring]
    exact mul_div_mul_right _ _ hr.ne'
  specialize h new
  rw [A.base ((hy.add (g 0)).add (g (r*t))),A.base (hy.add (g 0)),hi,lo] at h
  refine le_trans ?_ h
  rw [add_right_comm]
  exact C.mono _ (hy.add (g (r*t))) (g 0)
lemma Stock.mask_tax (hx:x.Stock) {T:Config S K α} (hT:T.Good)
    (b:Band) (f:α→𝓞 K) {t:ℝ} (ht:0<t) (ht':t<1) :
    x.price .cold (T+mask b f t 1)≤x.price .cold (T+mask b f 0 1)+t*span b t:=by
  have g (u):(T+mask b f u 1).Good:=hT.add (by simp)
  apply le_of_tendsto_of_tendsto (hx.cold_limit (.fin v) (g t))
    ((hx.cold_limit (.fin v) (g 0)).add_const _)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← show r*t*span b t/r=t*span b t by field_simp, ← add_div,
    div_le_div_iff_of_pos_right hr]
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ ((g _).scale hr.le))
    ((hx.roll.tendsto _ ((g _).scale hr.le)).add_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  simp only [Shot.bill,trial_q,sub_add_eq_add_sub,sub_le_sub_iff_right,trial_cfg,
    map_add,scale_mask,mul_zero,mul_one,pull_mask,← add_assoc]
  exact mask_tax_cost A (hx.roll.trial_valid (hT.scale hr.le) hs) b (f ∘ x.port)
    ((hx.ported hs).comp f).add hr ht ht'
lemma Stock.family_tax (hx:x.Stock) {I:Type} (b:I→Band) (f:I→α→𝓞 K)
    (s:Finset I) {T:Config S K α} (hT:T.Good)
    {t:ℝ} (ht:0<t) (ht':t<1) :
    x.price .cold (T + ∑ i∈s,mask (b i) (f i) t 1) ≤
      x.price .cold (T + ∑ i∈s,mask (b i) (f i) 0 1)+t * ∑ i∈s,span (b i) t:=by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty=>simp
  | @insert i s hi ih =>
    have m:=hx.mask_tax A
      (T:=T + ∑ j∈s,mask (b j) (f j) 0 1)
      (hT.add (by simp)) (b i) (f i) ht ht'
    rw [add_right_comm T _ (mask _ _ t _),add_right_comm T _ (mask _ _ 0 _)] at m
    simp only [Finset.sum_insert hi, ← add_assoc]
    rw [mul_add, ← add_assoc]
    exact (ih (hT.add (by simp))).trans (add_le_add_left m _)
lemma Ready.array_loss (hx:x.Ready) {I:Type} [Fintype I]
    (b:I→Band) (f:I→α→𝓞 K) :
    x.loss (array S b f) ≤ ∑ i,(b i).ell:=by
  apply ge_of_tendsto (tendsto_finsetSum _ fun i _=>span_limit (b i))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  apply le_of_mul_le_mul_left _ ht.1
  refine le_of_add_le_add_left ((hx.slope good_array t).trans ?_)
  simpa [array] using hx.family_tax A b f Finset.univ good_zero ht.1 ht.2
lemma Ready.mask_loss (hx:x.Ready) (b:Band) (f:α→𝓞 K) :
    x.loss (mask b f 0 1)≤b.ell:=by
  simpa [array] using hx.array_loss A (fun _:Unit=>b) (fun _=>f)
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
open Computable
lemma Adic.modulusC:Computable modulus:=by
  let f (n:ℕ):ℕ:=Nat.rec 1 (fun i c=>i.succ*c) n
  have hf:Computable f:=Computable.nat_rec Computable.id (const 1)
    (Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp (fst.comp snd))
      (snd.comp snd)).to₂
  have eq (n:ℕ):f n=n.factorial:=by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [Nat.factorial_succ,← ih]
  exact (Build.expC.comp hf Primrec.succ.to_comp).of_eq (fun n=>by rw [eq];rfl)
end
end PRank
end
end
