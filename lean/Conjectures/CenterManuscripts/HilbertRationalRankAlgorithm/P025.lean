import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_EC_Fix
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P002
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P022
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P023
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P024
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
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
open OAI.NumberTheory.RankCircuits Real Module
namespace OAI.NumberTheory.RFS
open Divisor
variable (K:Type*) [Field K] [NumberField K]
variable (S:Finset Nat.Primes) (n:Nat.Primes→ℕ)
def modulus:Divisor K :=
  ∑ p∈S,n p•(arch (log p.val) - prin (p.val:K))
lemma modulus_deg :
    (modulus K S n).deg = ∑ p∈S,n p*log p.val:=by
  simp only [modulus,deg_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← degree_apply,map_nsmul,degree_apply,deg_sub,deg_arch,deg_prin,sub_zero,nsmul_eq_mul]
lemma modulus_arch (σ:Arch K) :
    modulus K S n (.arch σ)=0:=by
  simp [modulus,prin_apply]
lemma modulus_fin {p:Nat.Primes} (e:FinEmb K p) :
    modulus K S n (.fin ⟨p,e⟩)=if p∈S then n p*log p.val else 0:=by
  simp only [modulus,Divisor.sum_apply,nsmul_apply,Divisor.sub_apply,arch_fin,
    prin_apply,Place.fin_abs,
    map_natCast,zero_sub,nsmul_eq_mul]
  have h (q:Nat.Primes) :
      ↑(n q)*(-log ‖(q.val:Cp p)‖)=if q=p then n p*log p.val else 0:=by
    split
    · subst q
      rw [cp_norm_p,log_inv,neg_neg]
    · rename_i hn
      rw [cp_norm_nat_unit.mpr,log_one,neg_zero,mul_zero]
      intro hd
      exact hn (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd).symm)
  simp_rw [h]
  simp
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open NumberField Filter
namespace OAI.NumberTheory.RFS
lemma exists_basis_subset
    {F V ι:Type*} [Field F] [AddCommGroup V] [Module F V]
    (b:Basis ι F V) {s:Set V} (h:Submodule.span F s = ⊤) :
    ∃ c:Basis ι F V, ∀ i,c i∈s:=by
  let c:=Basis.ofSpan h.ge
  refine ⟨c.reindex (c.indexEquiv b),fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset h.ge (Set.mem_range_self _)
variable {K:Type*} [Field K] [NumberField K]
private lemma det_fin_bound (p:Nat.Primes) (b:Basis (PadTrace.Index K) ℚ K)
    (D:Divisor K) (h:∀ i,D.Cost (b i)) :
    log ‖((integralBasis K).det b:Cp p)‖ ≤ ∑ v,D (.fin ⟨p,v⟩):=by
  obtain ⟨x,-,hx,hxv⟩:=AdFrame.realizes (-D) p
  have hi (i:PadTrace.Index K) (v:FinEmb K p) : ‖v (x*b i)‖ ≤ 1:=by
    rw [map_mul,norm_mul,hxv,Divisor.neg_apply]
    calc
      _≤_*exp (D (.fin ⟨p,v⟩)) :=
        mul_le_mul_of_nonneg_left (h i (.fin ⟨p,v⟩)) (exp_pos _).le
      _=1:=by rw [← exp_add,neg_add_cancel,exp_zero]
  have det_le : ‖(((integralBasis K).toMatrix (x•(b:PadTrace.Index K→K))).det:Cp p)‖ ≤ 1 :=
    PadTrace.det_le _ (fun i j=>PadTrace.coord_le (hi j) i)
  rw [Basis.toMatrix_smul,Matrix.det_mul, ← Algebra.norm_eq_matrix_det,
    ← Basis.det_apply,Rat.cast_mul,norm_mul] at det_le
  have t:=log_nonpos (by positivity) det_le
  have hn:Algebra.norm ℚ x≠0:=by simpa using hx
  rw [log_mul, ← sum_log_norm_embeddings] at t
  · simp only [hxv,Divisor.neg_apply,log_exp,Finset.sum_neg_distrib] at t
    linarith only [t]
  · simpa using hn
  · simpa using ((integralBasis K).isUnit_det b).ne_zero
private lemma det_complex {ι:Type*} [Fintype ι] [DecidableEq ι]
    (M:Matrix ι ι ℂ) (a:ι→ℝ)
    (h:∀ i j, ‖M i j‖ ≤ exp (a j)) :
    ‖M.det‖ ≤ (Fintype.card ι:ℝ)^(Fintype.card ι)*exp (∑ j,a j):=by
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ _:Equiv.Perm ι,exp (∑ j,a j):=by
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro σ _
      have unit (u:ℤˣ) (z:ℂ) : ‖u•z‖ = ‖z‖ := by
        rcases Int.units_eq_one_or u with h|h <;> simp [h]
      rw [unit,norm_prod,exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun _ _=>h ..)
    _≤_:=by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact_mod_cast Nat.factorial_le_pow _
private lemma det_arch_bound (b:Basis (PadTrace.Index K) ℚ K)
    (D:Divisor K) (h:∀ i,D.Cost (b i)) :
    2*log |((integralBasis K).det b:ℝ)| + log |(discr K:ℝ)| ≤
      2*((finrank ℚ K:ℝ)*log (finrank ℚ K) + ∑ σ,D (.arch σ)):=by
  let e:PadTrace.Index K ≃ Arch K :=
    Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis b,Embeddings.card])
  let M:=Algebra.embeddingsMatrixReindex ℚ ℂ b (e.trans (RingHom.equivRatAlgHom _ _))
  have hd:=det_complex M (fun j=>D (.arch (e j))) (fun i j=>h i (.arch (e j)))
  rw [← finrank_eq_card_basis b,e.sum_comp (fun σ=>D (.arch σ))] at hd
  have hdp:0<(finrank ℚ K:ℝ):=Nat.cast_pos.mpr finrank_pos
  have heq:M.det^2=(((integralBasis K).det b:ℂ))^2*(discr K:ℂ):=by
    have t:=Algebra.discr_of_matrix_vecMul (integralBasis K) ((integralBasis K).toMatrix b)
    rw [Basis.toMatrix_map_vecMul, ← coe_discr, ← Basis.det_apply] at t
    unfold M
    rw [← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,t]
    simp
  have exp_two_mul (x:ℝ):exp (2*x)=exp x^2:=by rw [two_mul,exp_add,sq]
  apply exp_le_exp.mp
  rw [exp_add,exp_log,exp_two_mul,exp_log,exp_two_mul,exp_add,exp_nat_mul,exp_log hdp]
  · have hn:=congrArg (fun z => ‖z‖) heq
    change ‖M.det^2‖ = ‖_*_‖ at hn
    rw [norm_pow,norm_mul,norm_pow,Complex.norm_ratCast,Complex.norm_intCast] at hn
    rw [← hn]
    exact pow_le_pow_left₀ (norm_nonneg _) hd _
  · exact abs_pos.mpr (by exact_mod_cast ((integralBasis K).isUnit_det b).ne_zero)
  · exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
lemma discr_tuple (D:Divisor K)
    (h:Submodule.span ℚ {x | D.Cost x} = ⊤) :
    rdLog K≤2*(D.deg+log (finrank ℚ K)):=by
  obtain ⟨b,hb⟩:=exists_basis_subset (integralBasis K) h
  have ht:(∑ᶠ p:Nat.Primes,log ‖((integralBasis K).det b:Cp p)‖)
      ≤ ∑ᶠ p:Nat.Primes, ∑ v,D (.fin ⟨p,v⟩):=by
    have hf:∀ᶠ p in cofinite,(∑ v,D (.fin ⟨p,v⟩))=0:=by
      have hs:=D.cofinite
      rw [cofinite_place,cofinite_finPlace] at hs
      filter_upwards [hs] with p hp
      exact Finset.sum_eq_zero fun v _=>hp v
    exact finsum_le_finsum (cofinite_rat_log _) hf (fun p=>det_fin_bound p b D hb)
  rw [rdLog,Divisor.deg_def,psum_split D.cofinite]
  have hr:0<(finrank ℚ K:ℝ):=Nat.cast_pos.mpr finrank_pos
  rw [div_le_iff₀ hr,mul_assoc,add_mul,div_mul_cancel₀ _ hr.ne']
  linarith only [ht,det_arch_bound b D hb,rat_product_formula ((integralBasis K).det b)]
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Cardinal IntermediateField
private lemma extendCore {F R L M:Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h:Algebra.trdeg F R<ℵ₀) (h':Algebra.trdeg F L=Algebra.trdeg F M)
    (i:R →ₐ[F] L) (j:R →ₐ[F] M) (hi:Function.Injective i) (hj:Function.Injective j) :
    ∃ g:L ≃+* M, ∀ x,g (i x)=j x:=by
  let:=i.toRingHom.toAlgebra
  let:=j.toRingHom.toAlgebra
  let:=(faithfulSMul_iff_algebraMap_injective R L).mpr hi
  let:=(faithfulSMul_iff_algebraMap_injective R M).mpr hj
  have:IsScalarTower F R L := .of_algebraMap_eq fun x=>(i.commutes x).symm
  have:IsScalarTower F R M := .of_algebraMap_eq fun x=>(j.commutes x).symm
  obtain ⟨s,hs⟩:=exists_isTranscendenceBasis R L
  obtain ⟨t,ht⟩:=exists_isTranscendenceBasis R M
  obtain ⟨e⟩:Nonempty (s ≃ t):=Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg,ht.cardinalMk_eq_trdeg,trdeg_add_eq,trdeg_add_eq,h']) h)
  let:=IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let:=IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a:=hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv,fun x => ?_⟩
  have c:=RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))
variable {K:Amb}
lemma extendAlg {L:Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j:L →ₐ[K] ℂ) :
    ∃ g:AutC,Fixes g K ∧ ∀ x,g (i x)=j x:=by
  obtain ⟨g,hg⟩:=extendCore (by rw [trdeg_eq_zero];exact aleph0_pos) rfl i j i.injective j.injective
  refine ⟨g,fun z hz => ?_,hg⟩
  simpa using hg (algebraMap K _ ⟨z,hz⟩)
open Polynomial in
lemma extendTrans {z z':ℂ} (hz:Transcendental K z) (hz':Transcendental K z') :
    ∃ g:AutC,Fixes g K∧g z=z':=by
  obtain ⟨g,hg⟩:=extendCore (by simp) rfl (aeval z) (aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g,fun w hw => ?_,by simpa using hg X⟩
  simpa using hg (C ⟨w,hw⟩)
lemma isAlgebraic_of_finite_orbit {z:ℂ} {s:Set ℂ} (hs:s.Finite)
    (h:∀ g:AutC,Fixes g K → g z∈s):IsAlgebraic K z:=by
  by_contra hz
  apply Set.infinite_range_of_injective (f:=fun n:ℕ=>z+n) (by intro m n;simp)
  refine hs.subset ?_
  rintro _ ⟨n,rfl⟩
  change z+n∈s
  have hn:IsAlgebraic K (n:ℂ):=mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g,hg,e⟩:=extendTrans hz (z':=z+n) fun he =>
    hz (by simpa using he.sub hn)
  exact e ▸ h _ hg
lemma mem_iff_fixed {z:ℂ} :
    z∈K ↔ ∀ g:AutC,Fixes g K → g z=z:=by
  refine ⟨fun hz _ hg=>hg _ hz,fun h => ?_⟩
  let:=adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e:K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ,Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val,fun j=>adjoin_algHom_ext _ ?_⟩
    rintro u (rfl:u=z)
    obtain ⟨g,hg,hj⟩:=extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x,rfl⟩:=(e ▸ mem_adjoin_simple_self _ _:z∈(⊥ : IntermediateField K ℂ))
  exact x.property
def invariants (s:Set AutC):Amb:={
  carrier:={x | ∀ g∈s,g x=x}
  zero_mem':=fun _ _=>map_zero _
  one_mem':=fun _ _=>map_one _
  , add_mem' hx hy g hg:=by rw [map_add,hx g hg,hy g hg]
  mul_mem' hx hy g hg:=by rw [map_mul,hx g hg,hy g hg]
  inv_mem' _ hx g hg:=by rw [map_inv₀,hx g hg]
  algebraMap_mem' x g _:=by simp
}
lemma mem_invariants {s:Set AutC} {x} :
    x∈invariants s ↔ ∀ g∈s,g x=x:=Iff.rfl
variable {L:Amb} {g h:AutC}
lemma fixes_iff_le:Fixes g K↔K ≤ invariants {g}:=by
  simp [Fixes,SetLike.le_def,mem_invariants]
lemma fixes_bot (g:AutC):Fixes g ⊥ := fixes_iff_le.mpr bot_le
lemma fixes_sup:Fixes g (K⊔L)↔Fixes g K∧Fixes g L:=by
  simp [fixes_iff_le]
lemma fixes_adjoin {s:Set ℂ} :
    Fixes g (adjoin ℚ s) ↔ ∀ x∈s,g x=x:=by
  simp [fixes_iff_le,adjoin_le_iff,Set.subset_def,mem_invariants]
lemma Fixes.mono (hg:Fixes g L) (e:K≤L):Fixes g K :=
  fun x hx=>hg x (e hx)
lemma Fixes.sup (hg:Fixes g K) (hg':Fixes g L):Fixes g (K⊔L) :=
  fixes_sup.mpr ⟨hg,hg'⟩
lemma Fixes.one (K:Amb):Fixes 1 K:=fun _ _=>rfl
lemma Fixes.mul (hg:Fixes g K) (hh:Fixes h K):Fixes (g*h) K :=
  fun x hx=>(congrArg g (hh x hx)).trans (hg x hx)
lemma Fixes.inv (hg:Fixes g K):Fixes g⁻¹ K :=
  fun x hx=>g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)
lemma map_mem_alg (g:AutC) {x}:g x∈alg↔x∈alg :=
  map_mem_algebraicClosure_iff g.toRingHom.toRatAlgHom
lemma exists_rat_of_fixed {z:ℂ} (h:∀ g:AutC,g z=z) :
    ∃ q:ℚ, ↑q=z :=
  mem_iff_fixed (K:=⊥) |>.mpr fun g _=>h g
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open NumberField Filter
namespace OAI.NumberTheory.RFS
variable {K:Type} [Field K] [NumberField K]
lemma round_integer (x:K) :
    ∃ y:K,IsIntegral ℤ y ∧ ∀ σ:Arch K, ‖σ (y - x)‖ ≤ exp (adelicCost K):=by
  let b:Place K→K:=fun
    | .arch _=>x
    | .fin _=>0
  have hb:∀ᶠ v in cofinite,b v=0 :=
    (cofinite_place _).mpr (Eventually.of_forall fun _=>rfl)
  have hb':∀ {v w:Place K},v.abs=w.abs→b v=b w:=by
    rintro (σ|v) (τ|w) h
    · rfl
    · exact (Divisor.arch_fin_ne _ _ h).elim
    · exact (Divisor.arch_fin_ne _ _ h.symm).elim
    · rfl
  have:=placeAPI
  obtain ⟨y,-,hy⟩:=PlaceAPI.approx (Divisor.arch (adelicCost K)) (by simp) b hb hb'
  refine ⟨y, ?_,fun σ=>hy (.arch σ)⟩
  exact integral_of_fin fun p v=>by simpa [b] using hy (.fin ⟨p,v⟩)
lemma small_span (K:Type) [Field K] [NumberField K] :
    Submodule.span ℚ {x:K | (Divisor.arch (adelicCost K+1)).Cost x} = ⊤ := by
  let B:=exp (adelicCost K)
  have hB:0<B:=exp_pos _
  let V:=Submodule.span ℚ {x:K | (Divisor.arch (adelicCost K+1)).Cost x}
  have mem (n:ℕ) (x:K) (hi:IsIntegral ℤ x)
      (hx:∀ σ:Arch K, ‖σ x‖ ≤ B*((5+n)/2)):x∈V:=by
    induction n generalizing x with
    | zero =>
        apply Submodule.subset_span
        refine Divisor.cost_arch.mpr ⟨hi,fun σ=>(hx σ).trans ?_⟩
        rw [exp_add]
        refine mul_le_mul_of_nonneg_left ?_ hB.le
        push_cast
        linarith [quadratic_le_exp_of_nonneg (show (0:ℝ)≤1 by norm_num)]
    | succ n ih =>
        obtain ⟨y,hy,h⟩:=round_integer (x/2)
        have step (z:K) (hz:IsIntegral ℤ z)
            (h:∀ σ:Arch K, ‖σ (z - x/2)‖ ≤ B):z∈V:=by
          refine ih z hz (fun σ => ?_)
          nth_rw 1 [← sub_add_cancel z (x/2)]
          rw [map_add]
          apply (norm_add_le ..).trans
          conv_lhs=>rhs;rw [map_div₀,map_ofNat,norm_div,Complex.norm_ofNat]
          specialize hx σ
          push_cast at hx
          linarith [h σ,mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) n)]
        rw [← sub_add_cancel x y]
        refine V.add_mem (step _ (hi.sub hy) (fun σ => ?_)) (step y hy h)
        rw [show x - y - x/2 = -(y - x/2) by ring,map_neg,norm_neg]
        exact h σ
  change V = ⊤
  apply top_unique
  rw [← (integralBasis K).span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨M,hM⟩:=Finite.exists_le (fun σ:Arch K => ‖σ (integralBasis K i)‖)
  obtain ⟨n,hn⟩:=exists_nat_gt (M*2/B)
  refine mem n _ ?_ (fun σ=>(hM σ).trans ?_)
  · rw [integralBasis_apply]
    exact (RingOfIntegers.basis K i).prop
  · linarith [(div_lt_iff₀ hB).mp hn]
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open Filter
namespace OAI.NumberTheory.RFS
open Divisor
variable {K:Type} [Field K] [NumberField K]
lemma exists_budget_divisor (f:Place K→ℝ)
    (hf:∀ᶠ v in cofinite,f v=0)
    (hc:∀ v w:Place K,v.abs=w.abs→f v=f w)
    (S:Finset Nat.Primes)
    (hr:∀ p∉S, ∀ e:FinEmb K p, ∃ x:K, ‖e x‖ = exp (f (.fin ⟨p,e⟩))) :
    ∃ D:Divisor K,(∀ v,f v≤D v)∧D.deg≤psum f + ∑ p∈S,log p.val:=by
  let R (p:Nat.Primes) (t:ℝ):ℝ :=
    if p∈S then (⌈t/log p.val⌉ : ℤ)*log p.val else t
  let g:Place K→ℝ:=fun
    | .arch σ=>f (.arch σ)
    | .fin ⟨p,e⟩=>R p (f (.fin ⟨p,e⟩))
  have hp (p:Nat.Primes):0<log p.val:=log_pos (by exact_mod_cast p.property.one_lt)
  have hg:∀ᶠ v in cofinite,g v=0:=by
    filter_upwards [hf] with v hv
    rcases v with σ|⟨p,e⟩
    · exact hv
    · simp [g,R,hv]
  have hgc:∀ {v w:Place K},v.abs=w.abs → g v=g w:=by
    rintro (σ|⟨p,e⟩) (τ|⟨q,d⟩) h
    · exact hc _ _ h
    · exact (arch_fin_ne _ _ h).elim
    · exact (arch_fin_ne _ _ h.symm).elim
    · have he:p=q:=FinPlace.prime_eq (v:=⟨p,e⟩) (w:=⟨q,d⟩) (by
        rw [show FinPlace.av ⟨p,e⟩=FinPlace.av ⟨q,d⟩ from h];exact fun _ _=>Iff.rfl)
      subst q
      exact congrArg (R p) (hc _ _ h)
  have hgr:∀ v:FinPlace K, ∃ x:K, ‖v.2 x‖ = exp (g (.fin v)):=by
    rintro ⟨p,e⟩
    by_cases h:p∈S
    · let z := ⌈f (.fin ⟨p,e⟩)/log p.val⌉
      refine ⟨(p.val:K)⁻¹^z, ?_⟩
      simp only [g,R,ite_eq_left h]
      rw [map_zpow₀,map_inv₀,map_natCast,norm_zpow,norm_inv,cp_norm_p,inv_inv,
        ← log_zpow,exp_log (zpow_pos (Nat.cast_pos.mpr p.property.pos) _)]
    · simpa only [g,R,ite_eq_right h] using hr p h e
  refine ⟨⟨g,hg,hgc,hgr⟩, ?_, ?_⟩
  · rintro (σ|⟨p,e⟩)
    · exact le_rfl
    · simp only [g,R]
      split
      · exact (div_le_iff₀ (hp p)).mp (Int.le_ceil _)
      · exact le_rfl
  · let M:=modulus K S (fun _=>1)
    have he:psum M = ∑ p∈S,log p.val:=by
      simp [← deg_def,M,modulus_deg]
    rw [← he, ← psum_add hf M.cofinite]
    apply psum_mono hg
    · filter_upwards [hf,M.cofinite] with v hv hv'
      simp [hv,hv']
    rintro (σ|⟨p,e⟩)
    · simp [g,M,modulus_arch]
    · simp [g,R,M,modulus_fin]
      split
      · have h:=mul_le_mul_of_nonneg_right
          (Int.ceil_lt_add_one (f (.fin ⟨p,e⟩)/log p.val)).le (hp p).le
        rw [add_mul,div_mul_cancel₀ _ (hp p).ne',one_mul] at h
        exact h
      · simp
lemma exists_budget_scaling (f:Place K→ℝ)
    (hf:∀ᶠ v in cofinite,f v=0)
    (hc:∀ v w:Place K,v.abs=w.abs→f v=f w)
    (S:Finset Nat.Primes)
    (hr:∀ p∉S, ∀ e:FinEmb K p, ∃ x:K, ‖e x‖ = exp (f (.fin ⟨p,e⟩))) :
    ∃ x:K,x≠0 ∧
      (∀ p (e:FinEmb K p), ‖e x‖ * exp (f (.fin ⟨p,e⟩))≤1) ∧
      ∀ σ:Arch K, ‖σ x‖ * exp (f (.arch σ)) ≤
        exp (adelicCost K+psum f + ∑ p∈S,log p.val):=by
  obtain ⟨D,hD,hdeg⟩:=exists_budget_divisor f hf hc S hr
  let B:=arch (K:=K) (adelicCost K+psum f + ∑ p∈S,log p.val)
  have hDB:adelicCost K≤(B - D).deg:=by
    rw [deg_sub,show B.deg=adelicCost K+psum f + ∑ p∈S,log p.val from deg_arch _]
    linarith
  have:=placeAPI
  obtain ⟨x,hx,h⟩:=(B - D).small hDB
  have ht (v:Place K):v.abs x*exp (f v)≤exp (B v):=by
    refine (mul_le_mul (h v) (exp_le_exp.mpr (hD v)) (exp_pos _).le (exp_pos _).le).trans ?_
    rw [← exp_add,Divisor.sub_apply,sub_add_cancel]
  exact ⟨x,hx,fun p e=>by simpa [B] using ht (.fin ⟨p,e⟩),fun σ=>ht (.arch σ)⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
variable (E:Geo)
def Defined (K:Amb):AddSubgroup Pt:={
  carrier:={P | ∀ g,Fixes g K→E.auto g P=P}
  zero_mem':=fun _ _=>map_zero _
  , add_mem' {x y} hx hy g hg:=by rw [map_add,hx g hg,hy g hg]
  neg_mem' {x} hx g hg:=by rw [map_neg,hx g hg]
}
abbrev Algebraic:=Defined E alg
def wact (w:World) (g:AutC):World :=
  match w with
  | .inf e => .inf (g.trans e)
  | .fin e => .fin (g.trans e)
def place (K:Amb) (w:World):Place K :=
  match w with
  | .inf e => .arch (e.toRingHom.comp K.val.toRingHom)
  | .fin e => .fin ⟨_,e.toRingHom.comp K.val.toRingHom⟩
def Over (K:Amb) {α} (f:World→α):Prop :=
  ∀ ⦃w w'⦄, place K w=place K w'→f w=f w'
structure WFinite (f:World→ℝ):Prop where
  field:∃ (K:Amb),NumberField K∧Over K f
  fin:∀ᶠ p:Nat.Primes in cofinite, ∀ (w:ℂ ≃+* Cp p),f (.fin w)=0
def asum:(World→ℝ) →ₗ[ℝ] ℝ:=Classical.epsilon fun l =>
  ∀ (K:Amb) [NumberField K] (f:Place K→ℝ),(∀ᶠ v in cofinite,f v=0) →
    l (fun w↦f (place K w))=psum f
open Classical in
def green (w:World) (P:Pt):ℝ :=
  if P=0 then 1 else E.delta w P
def height (P:Pt):ℝ := -asum (fun w↦Real.log (green E w P))
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Module Filter
open scoped BigOperators
variable {K L A:Type*} [Field K] [Field L]
def restrictPlace (i:K →+* L):Place L→Place K
  | .arch v => .arch (v.comp i)
  | .fin v => .fin ⟨v.1,v.2.comp i⟩
variable [NumberField K] [NumberField L] [Field A] [CharZero A] [IsAlgClosed A]
omit [CharZero A] in
lemma card_embeddings_over [Algebra K L] (g:K →+* A) :
    Nat.card {v:L →+* A // v.comp (algebraMap K L)=g}=finrank K L:=by
  let:=g.toAlgebra
  rw [← AlgHom.card _ _ A, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr {
    toFun v:={ v.1 with commutes':=RingHom.congr_fun v.2 }
    invFun v:=⟨v,RingHom.ext v.commutes⟩
    left_inv _:=rfl
    right_inv _:=rfl
  }
lemma expect_embeddings_restrict (i:K →+* L) (f:(K →+* A)→ℝ) :
    (𝔼 v:L →+* A,f (v.comp i))=𝔼 v,f v:=by
  classical
  let:=i.toAlgebra
  change (𝔼 v:L →+* A,f (v.comp (algebraMap K L)))=_
  simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,NumberField.Embeddings.card]
  rw [← Fintype.sum_fiberwise' _ f, ← finrank_mul_finrank ℚ K L]
  simp only [Finset.sum_const,Finset.card_univ, ← Nat.card_eq_fintype_card,card_embeddings_over,
    nsmul_eq_mul, ← Finset.mul_sum,Nat.cast_mul]
  have:0<finrank K L:=finrank_pos
  rw [mul_comm (finrank ℚ K:ℝ),mul_div_mul_left _ _ (by positivity)]
variable {f:Place K→ℝ}
lemma cofinite_restrict (i:K →+* L) (hf:∀ᶠ v in cofinite,f v=0) :
    ∀ᶠ v in cofinite,f (restrictPlace i v)=0:=by
  rw [cofinite_place,cofinite_finPlace] at hf ⊢
  exact hf.mono fun p hp v=>hp (v.comp i)
lemma psum_expect (s:Finset Nat.Primes)
    (hf:∀ p∉s, ∀ v,f (.fin ⟨p,v⟩)=0) :
    psum f=(𝔼 v,f (.arch v)) + ∑ p∈s,𝔼 v,f (.fin ⟨p,v⟩):=by
  rw [psum_finite s hf]
  simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,NumberField.Embeddings.card,add_div,Finset.sum_div]
lemma psum_restrict (i:K →+* L) (hf:∀ᶠ v in cofinite,f v=0) :
    psum (fun v=>f (restrictPlace i v))=psum f:=by
  rw [cofinite_place,cofinite_finPlace,eventually_cofinite] at hf
  have h:∀ p∉hf.toFinset, ∀ v,f (.fin ⟨p,v⟩)=0:=by simp
  rw [psum_expect hf.toFinset (fun p hp v=>h p hp (v.comp i)),psum_expect _ h]
  exact congrArg₂ (·+·) (expect_embeddings_restrict i fun v=>f (.arch v))
    (Finset.sum_congr rfl fun p _=>expect_embeddings_restrict i fun v=>f (.fin ⟨p,v⟩))
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open IntermediateField
variable {K L:Amb}
instance:NumberField (⊥ : Amb):=NumberField.of_module_finite ℚ _
instance [NumberField K] [NumberField L]:NumberField ↥(K⊔L) :=
  NumberField.of_module_finite ℚ _
instance [NumberField K] (f:ℂ →ₐ[ℚ] ℂ):NumberField (K.map f) :=
  NumberField.of_module_finite ℚ _
instance {ι:Type*} [Finite ι] (K:ι→Amb) [∀ i,NumberField (K i)] :
    NumberField ↥(⨆ i,K i) :=
  NumberField.of_module_finite ℚ _
lemma numberField_mono [NumberField L] (h:K≤L):NumberField K :=
  have:FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective
  NumberField.of_module_finite ℚ _
lemma numberField_adjoin {s:Set ℂ} (hs:s.Finite) (h:∀ x∈s,x∈alg) :
    NumberField (adjoin ℚ s) :=
  letI:Finite s:=hs
  have:FiniteDimensional ℚ (adjoin ℚ s) :=
    finiteDimensional_adjoin (fun x hx=>(mem_algebraicClosure_iff.mp (h x hx)).isIntegral)
  NumberField.of_module_finite ℚ _
lemma exists_numberField {x} (hx:x∈alg):∃ K:Amb,NumberField K∧x∈K :=
  ⟨_,numberField_adjoin (Set.finite_singleton x) (by simpa),mem_adjoin_simple_self _ _⟩
lemma le_alg (K:Amb) [NumberField K]:K≤alg :=
  le_algebraicClosure _ _ K
lemma mem_alg_of_finite_orbit {x} {s:Set ℂ} (hs:s.Finite)
    (h:∀ g:AutC,Fixes g alg → g x∈s):x∈alg:=by
  have:=isAlgebraic_of_finite_orbit hs h
  apply mem_algebraicClosure_iff.mpr
  by_contra h'
  exact Transcendental.algebraicClosure h' this
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
variable {K L:Amb} {α:Type*}
@[simp] lemma v_wact (w:World) (g:AutC) (x):(wact w g).v x=w.v (g x):=by
  cases w <;> rfl
@[simp] lemma wact_one (w:World):wact w 1=w:=by cases w <;> rfl
lemma place_surjective (K:Amb) [NumberField K]:Function.Surjective (place K):=by
  have:Countable K:=(Module.finBasis ℚ K).equivFun.injective.countable
  rintro (v|⟨p,v⟩)
  · obtain ⟨e,he⟩:=extend_pair K.val.toRingHom v
    exact ⟨.inf e,congrArg Place.arch (RingHom.ext he)⟩
  · obtain ⟨e,he⟩:=extend_pair_Cp K.val.toRingHom v
    exact ⟨.fin e,congrArg (fun u=>Place.fin ⟨p,u⟩) (RingHom.ext he)⟩
lemma place_abs (w:World) (x:K) :
    (place K w).abs x=w.v x:=by cases w <;> rfl
lemma restrict_place (h:K≤L) (w:World) :
    restrictPlace (IntermediateField.inclusion h).toRingHom (place L w)=place K w:=by
  cases w <;> rfl
lemma place_wact (w:World) (g:AutC) :
    place K (wact w g)=restrictPlace (K.equivMap g.toRingHom.toRatAlgHom).toRingHom
      (place (K.map g.toRingHom.toRatAlgHom) w):=by
  cases w <;> rfl
lemma place_eq_iff {w w'} :
    place K w=place K w' ↔ ∃ g,Fixes g K∧w=wact w' g:=by
  constructor
  · cases w <;> cases w' <;> simp only [place,Place.arch.injEq,Place.fin.injEq]
    · rename_i e e'
      intro h
      refine ⟨e.trans e'.symm,fun x hx => ?_,by simp [wact];ext x;simp⟩
      exact e'.symm_apply_eq.mpr (RingHom.congr_fun h ⟨x,hx⟩)
    · rintro ⟨⟩
    · rintro ⟨⟩
    · rename_i p e q e'
      simp only [Sigma.mk.injEq]
      rintro ⟨rfl,h⟩
      refine ⟨e.trans e'.symm,fun x hx => ?_,by simp [wact];ext x;simp⟩
      exact e'.symm_apply_eq.mpr (RingHom.congr_fun (eq_of_heq h) ⟨x,hx⟩)
  · rintro ⟨g,hg,rfl⟩
    cases w' with
    | inf e=>exact congrArg Place.arch (RingHom.ext fun x=>congrArg e (hg _ x.property))
    | @fin p e =>
      exact congrArg (fun v=>Place.fin ⟨p,v⟩) (RingHom.ext fun x=>congrArg e (hg _ x.property))
lemma over_iff {f:World→α} :
    Over K f ↔ ∀ w g,Fixes g K→f (wact w g)=f w:=by
  refine ⟨fun h w g hg=>h (place_eq_iff.mpr ⟨g,hg,rfl⟩),fun h w w' hww' => ?_⟩
  obtain ⟨g,hg,rfl⟩:=place_eq_iff.mp hww'
  exact h _ _ hg
lemma over_place (f:Place K→α):Over K (fun w=>f (place K w)) :=
  fun _ _ h=>congrArg f h
lemma Over.mono {f:World→α} (hf:Over K f) (h:K≤L):Over L f :=
  over_iff.mpr fun w g hg=>over_iff.mp hf w g (Fixes.mono hg h)
lemma cofinite_place_iff [NumberField K] {P:Place K→Prop} :
    (∀ᶠ v in cofinite,P v) ↔
      ∀ᶠ p:Nat.Primes in cofinite, ∀ e:ℂ ≃+* Cp p,P (place K (.fin e)):=by
  rw [cofinite_place,cofinite_finPlace]
  apply eventually_congr (Eventually.of_forall _)
  intro p
  refine ⟨fun h e=>h _,fun h v => ?_⟩
  have:Countable K:=(Module.finBasis ℚ K).equivFun.injective.countable
  obtain ⟨e,he⟩:=extend_pair_Cp K.val.toRingHom v
  have hv:e.toRingHom.comp K.val.toRingHom=v:=RingHom.ext he
  rw [← hv]
  exact h e
def liftWorld [NumberField K] (v:Place K):World :=
  (place_surjective K v).choose
@[simp] lemma place_liftWorld [NumberField K] (v:Place K) :
    place K (liftWorld v)=v:=(place_surjective K v).choose_spec
lemma Over.lift_place [NumberField K] {f:World→α} (hf:Over K f) (w) :
    f (liftWorld (place K w))=f w:=hf (place_liftWorld _)
namespace WFinite
lemma place [NumberField K] {f:Place K→ℝ} (hf:∀ᶠ v in cofinite,f v=0) :
    WFinite (fun w=>f (place K w)) :=
  ⟨⟨K,inferInstance,over_place f⟩,cofinite_place_iff.mp hf⟩
variable {f g:World→ℝ}
lemma lift_cofinite (hf:WFinite f) [NumberField K] (hK:Over K f) :
    ∀ᶠ v:Place K in cofinite,f (liftWorld v)=0:=by
  rw [cofinite_place_iff]
  simp_rw [hK.lift_place]
  exact hf.fin
lemma wact (hf:WFinite f) (e:AutC):WFinite (fun w=>f (wact w e)):=by
  obtain ⟨K,_,hK⟩:=hf.field
  refine ⟨⟨K.map e.toRingHom.toRatAlgHom,inferInstance,fun w w' h=>hK ?_⟩,
    hf.fin.mono fun _ h _=>h _⟩
  rw [place_wact,place_wact,h]
lemma congr (hf:WFinite f) (h:∀ w,f w=g w):WFinite g:=funext h ▸ hf
lemma zero:WFinite (fun _=>0) :=
  ⟨⟨⊥,inferInstance,fun _ _ _=>rfl⟩,Eventually.of_forall fun _ _=>rfl⟩
lemma field₂ (hf:WFinite f) (hg:WFinite g) :
    ∃ K:Amb,NumberField K∧Over K f∧Over K g:=by
  obtain ⟨K,_,hK⟩:=hf.field
  obtain ⟨L,_,hL⟩:=hg.field
  exact ⟨K⊔L,inferInstance,hK.mono le_sup_left,hL.mono le_sup_right⟩
lemma map₂ (hf:WFinite f) (hg:WFinite g) (op:ℝ→ℝ→ℝ) (h:op 0 0=0) :
    WFinite (fun w=>op (f w) (g w)):=by
  obtain ⟨K,_,hf',hg'⟩:=hf.field₂ hg
  refine ⟨⟨K,inferInstance,fun _ _ h=>congrArg₂ op (hf' h) (hg' h)⟩,?_⟩
  filter_upwards [hf.fin,hg.fin] with p hf hg e
  rw [hf,hg,h]
lemma add (hf:WFinite f) (hg:WFinite g):WFinite (fun w=>f w+g w) :=
  hf.map₂ hg (· + ·) (by simp)
lemma sub (hf:WFinite f) (hg:WFinite g):WFinite (fun w=>f w - g w) :=
  hf.map₂ hg (· - ·) (by simp)
lemma max (hf:WFinite f) (hg:WFinite g):WFinite (fun w=>f w⊔g w) :=
  hf.map₂ hg (· ⊔ ·) (by simp)
lemma min (hf:WFinite f) (hg:WFinite g):WFinite (fun w=>f w⊓g w) :=
  hf.map₂ hg (· ⊓ ·) (by simp)
lemma mul (hf:WFinite f) (hg:WFinite g):WFinite (fun w=>f w*g w) :=
  hf.map₂ hg (· * ·) (by simp)
lemma neg (hf:WFinite f):WFinite (fun w => -f w) :=
  hf.map₂ hf (fun x _ => -x) (by simp)
lemma const_mul (hf:WFinite f) (a:ℝ):WFinite (fun w=>a*f w) :=
  hf.map₂ hf (fun x _=>a*x) (by simp)
lemma mul_const (hf:WFinite f) (a:ℝ):WFinite (fun w=>f w*a) :=
  hf.map₂ hf (fun x _=>x*a) (by simp)
lemma sum {ι:Type*} {f:ι→World→ℝ} {s:Finset ι}
    (hf:∀ i∈s,WFinite (f i)) :
    WFinite (fun w => ∑ i∈s,f i w):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    exact hf.1.add (ih hf.2)
end WFinite
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
variable {f g:World→ℝ} {K L:Amb}
private lemma lift_psum_le_field (hf:WFinite f) [NumberField K] [NumberField L]
    (hK:Over K f) (h:K≤L) :
    psum (fun v:Place K=>f (liftWorld v)) =
      psum (fun v:Place L=>f (liftWorld v)):=by
  rw [← psum_restrict (IntermediateField.inclusion h).toRingHom (hf.lift_cofinite hK)]
  exact congrArg psum (funext fun v=>hK (by rw [place_liftWorld, ← restrict_place h,
    place_liftWorld]))
lemma asum_spec :
    ∀ (K:Amb) [NumberField K] (f:Place K→ℝ),(∀ᶠ v in cofinite,f v=0) →
      asum (fun w↦f (place K w))=psum f:=by
  let D:Submodule ℝ (World→ℝ) :=
    { carrier:={f | WFinite f}
      zero_mem':=WFinite.zero,add_mem':=WFinite.add
      smul_mem':=fun a _ h=>WFinite.const_mul h a }
  have hf (x:D):WFinite x.val:=x.property
  have hex (x:D):∃ a, ∀ (K:Amb) [NumberField K],Over K x.val →
      a=psum (fun v:Place K=>x.val (liftWorld v)):=by
    obtain ⟨K,_,hK⟩:=(hf x).field
    exact ⟨_,fun L _ hL=>(lift_psum_le_field (hf x) hK (L:=K⊔L) le_sup_left).trans
      (lift_psum_le_field (hf x) hL le_sup_right).symm⟩
  choose a ha using hex
  let l:D →ₗ[ℝ] ℝ :=
    { toFun:=a
      map_add':=fun x y=>by
        obtain ⟨K,_,hx,hy⟩:=(hf x).field₂ (hf y)
        rw [ha x K hx,ha y K hy,ha (x+y) K (fun _ _ h=>congrArg₂ (·+·) (hx h) (hy h))]
        exact psum_add ((hf x).lift_cofinite hx) ((hf y).lift_cofinite hy)
      map_smul':=fun b x=>by
        obtain ⟨K,_,hx⟩:=(hf x).field
        rw [ha x K hx,ha (b•x) K (fun _ _ h=>congrArg (b * ·) (hx h))]
        simp only [RingHom.id_apply,smul_eq_mul,psum, ← mul_div_assoc,mul_finsum]
        rfl }
  obtain ⟨l',hl⟩:=l.exists_extend
  let P (l:(World→ℝ) →ₗ[ℝ] ℝ) :=
    ∀ (K:Amb) [NumberField K] (f:Place K→ℝ),(∀ᶠ v in cofinite,f v=0) →
      l (fun w↦f (place K w))=psum f
  refine Classical.epsilon_spec (p:=P) ⟨l',fun K _ f h => ?_⟩
  let x:D:=⟨_,WFinite.place h⟩
  exact (LinearMap.congr_fun hl x).trans ((ha x K (over_place f)).trans (congrArg psum
    (funext fun v=>congrArg f (place_liftWorld v))))
lemma asum_congr (h:∀ w,f w=g w):asum f=asum g :=
  congrArg _ (funext h)
lemma asum_add (f g) :
    asum (fun w=>f w+g w)=asum f+asum g:=map_add ..
lemma asum_neg (f):asum (fun w => -f w) = -asum f:=map_neg ..
lemma asum_sub (f g) :
    asum (fun w=>f w - g w)=asum f - asum g:=map_sub ..
lemma asum_const_mul (a:ℝ) (f):asum (fun w=>a*f w)=a*asum f :=
  map_smul asum a f
lemma asum_sum {ι:Type*} (s:Finset ι) (f:ι→World→ℝ) :
    asum (fun w => ∑ i∈s,f i w) = ∑ i∈s,asum (f i):=by
  rw [← map_sum];exact asum_congr fun _=>(Finset.sum_apply ..).symm
lemma asum_lift (hf:WFinite f) [NumberField K] (hK:Over K f) :
    asum f=psum (fun v:Place K=>f (liftWorld v)):=by
  rw [← asum_spec K _ (hf.lift_cofinite hK)]
  exact asum_congr fun w=>(hK.lift_place w).symm
lemma asum_nonneg (hf:WFinite f) (h:∀ w,0≤f w):0≤asum f:=by
  obtain ⟨K,_,hK⟩:=hf.field
  rw [asum_lift hf hK]
  exact psum_nonneg fun _=>h _
lemma asum_mono (hf:WFinite f) (hg:WFinite g) (h:∀ w,f w≤g w) :
    asum f≤asum g:=by
  rw [← sub_nonneg, ← asum_sub]
  exact asum_nonneg (hg.sub hf) fun w=>sub_nonneg.mpr (h w)
lemma asum_wact (hf:WFinite f) (e:AutC) :
    asum (fun w=>f (wact w e))=asum f:=by
  obtain ⟨K,_,hK⟩:=hf.field
  let i:=(K.equivMap e.toRingHom.toRatAlgHom).toRingHom
  rw [asum_lift hf hK, ← psum_restrict i (hf.lift_cofinite hK),
    ← asum_spec _ _ (cofinite_restrict i (hf.lift_cofinite hK))]
  exact asum_congr fun w=>hK ((place_wact w e).trans (place_liftWorld _).symm)
section Algebraic
lemma cofinite_v_le_one {x} (hx:x∈alg) :
    ∀ᶠ p:Nat.Primes in cofinite, ∀ e:ℂ ≃+* Cp p,(World.fin e).v x≤1:=by
  obtain ⟨K,_,hK⟩:=exists_numberField hx
  exact cofinite_place_iff.mp (cofinite_abs_le_one (⟨x,hK⟩:K))
lemma WFinite.log_v {x} (hx:x∈alg):WFinite (fun w=>Real.log (w.v x)):=by
  obtain ⟨K,_,hK⟩:=exists_numberField hx
  exact (place (cofinite_log (⟨x,hK⟩:K))).congr fun w =>
    congrArg Real.log (place_abs w ⟨x,hK⟩)
lemma asum_log_v {x} (hx:x∈alg):asum (fun w=>Real.log (w.v x))=0:=by
  obtain ⟨K,_,hK⟩:=exists_numberField hx
  rw [← psum_log (⟨x,hK⟩:K), ← asum_spec K _ (cofinite_log _)]
  exact asum_congr fun w=>congrArg Real.log (place_abs w ⟨x,hK⟩).symm
end Algebraic
def wbase {α:Type*} (x:α) (f:Nat.Primes→α):World→α
  | .inf _=>x
  | .fin (p:=p) _=>f p
lemma over_wbase {α:Type*} (x:α) (f:Nat.Primes→α):Over K (wbase x f) :=
  over_iff.mpr fun w _ _=>by cases w <;> rfl
lemma WFinite.wbase (x:ℝ) {f:Nat.Primes→ℝ} (hf:∀ᶠ p in cofinite,f p=0) :
    WFinite (wbase x f) :=
  ⟨⟨⊥, inferInstance,over_wbase ..⟩,hf.mono fun _ h _=>h⟩
lemma asum_wbase (x:ℝ) (s:Finset Nat.Primes)
    {f:Nat.Primes→ℝ} (hf:∀ p∉s,f p=0) :
    asum (wbase x f)=x + ∑ p∈s,f p:=by
  let g:Place (⊥ : Amb)→ℝ
    | .arch _=>x
    | .fin v=>f v.1
  have hg:∀ᶠ v in cofinite,g v=0:=by
    rw [cofinite_place,cofinite_finPlace]
    filter_upwards [s.finite_toSet.eventually_cofinite_notMem] with p hp v
    exact hf p hp
  rw [asum_congr (g:=fun w=>g (place ⊥ w)) (fun w=>by cases w <;> rfl),
    asum_spec _ _ hg,psum_expect s (fun p hp _=>hf p hp)]
  simp [g]
def winf (x:ℝ):World→ℝ:=wbase x fun _=>0
lemma WFinite.winf (x:ℝ):WFinite (winf x) :=
  .wbase _ (Eventually.of_forall fun _=>rfl)
lemma asum_winf (x:ℝ):asum (winf x)=x:=by
  rw [winf,asum_wbase _ ∅ (fun _ _=>rfl),Finset.sum_empty,add_zero]
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC Divisor
namespace OAI.NumberTheory.RFS
variable (K:Amb) [NumberField K]
lemma discr_bound (f:World→ℝ) (hf:WFinite f)
    (h:Submodule.span ℚ {x:K | ∀ w:World,w.v x≤exp (f w)} = ⊤) :
    rdLog K≤2*(asum f+log (finrank ℚ K)):=by
  obtain ⟨b,hb⟩:=exists_basis_subset (finBasis ℚ K) h
  have:NeZero (finrank ℚ K):=⟨finrank_pos.ne'⟩
  let D:=Finset.univ.sup' Finset.univ_nonempty (fun i=>prin (b i))
  have hD:Submodule.span ℚ {x | D.Cost x} = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact (cost_prin _).mono (Finset.le_sup' (fun i=>prin (b i)) (Finset.mem_univ i))
  apply (discr_tuple D hD).trans
  gcongr
  rw [deg_def, ← asum_spec K _ D.cofinite]
  apply asum_mono (WFinite.place D.cofinite) hf
  intro w
  change (Divisor.eval (place K w)) D≤f w
  dsimp only [D]
  rw [Finset.apply_sup'_eq_sup'_comp _ (Divisor.eval (place K w)) (fun _ _=>rfl),Finset.sup'_le_iff]
  intro i _
  apply (log_le_iff_le_exp ((place K w).abs.pos (b.ne_zero i))).mpr
  rw [place_abs]
  exact hb i w
lemma exists_scaling (f:World→ℝ) (hf:WFinite f)
    (hc:∀ w w',(place K w).abs=(place K w').abs→f w=f w')
    (S:Finset Nat.Primes)
    (hr:∀ p∉S, ∀ e:ℂ ≃+* Cp p, ∃ x:K, ‖e x‖ = exp (f (.fin e))) :
    ∃ x:K,x≠0 ∧ ∀ w:World,w.v x ≤
      exp (winf (adelicCost K+asum f + ∑ p∈S,log p.val) w - f w):=by
  have hK:Over K f:=fun _ _ h=>hc _ _ (congrArg _ h)
  let g (v:Place K):=f (liftWorld v)
  have hgc:∀ v w:Place K,v.abs=w.abs → g v=g w :=
    fun v w h=>hc _ _ (by simpa only [place_liftWorld])
  have hgr:∀ p∉S, ∀ e:FinEmb K p, ∃ x:K, ‖e x‖ = exp (g (.fin ⟨p,e⟩)):=by
    intro p hp e
    have:Countable K:=(finBasis ℚ K).equivFun.injective.countable
    obtain ⟨d,hd⟩:=extend_pair_Cp K.val.toRingHom e
    have he:d.toRingHom.comp K.val.toRingHom=e:=RingHom.ext hd
    subst e
    change ∃ x:K, ‖d x‖ = exp (f (liftWorld (place K (.fin d))))
    rw [hK.lift_place]
    exact hr _ hp d
  obtain ⟨x,hx,hfin,hinf⟩:=exists_budget_scaling g (hf.lift_cofinite hK) hgc S hgr
  refine ⟨x,hx,fun w => ?_⟩
  rw [asum_lift hf hK, ← hK.lift_place w,exp_sub,le_div_iff₀ (exp_pos _)]
  cases w with
  | inf e=>exact hinf (e.toRingHom.comp K.val.toRingHom)
  | fin e =>
    rw [winf,wbase,exp_zero]
    exact hfin _ (e.toRingHom.comp K.val.toRingHom)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
variable {E:Geo} {K L:Amb} {P:Pt}
lemma mem_defined :
    P∈Defined E K↔E.T.x P∈K∧E.T.y P∈K:=by
  rw [mem_iff_fixed,mem_iff_fixed]
  constructor
  · intro h
    exact ⟨fun g hg=>by rw [← E.auto_x,h g hg],
      fun g hg=>by rw [← E.auto_y,h g hg]⟩
  · rintro ⟨hx,hy⟩ g hg
    exact (E.auto_congr (h:=1) (hx g hg) (hy g hg)).trans (E.auto_one P)
lemma Defined.mono (h:K≤L):Defined E K≤Defined E L :=
  fun _ hP g hg=>hP g (Fixes.mono hg h)
lemma Defined.algebraic (K:Amb) [NumberField K]:Defined E K≤Algebraic E :=
  Defined.mono (le_alg K)
lemma exists_defined (hP:P∈Algebraic E) :
    ∃ K:Amb,NumberField K∧P∈Defined E K:=by
  obtain ⟨hx,hy⟩:=mem_defined.mp hP
  obtain ⟨K,hK,hxK⟩:=exists_numberField hx
  obtain ⟨L,hL,hyL⟩:=exists_numberField hy
  exact ⟨K⊔L,inferInstance,mem_defined.mpr ⟨(le_sup_left:K≤K⊔L) hxK,
    (le_sup_right:L≤K⊔L) hyL⟩⟩
lemma auto_mem_algebraic (g:AutC) :
    E.auto g P∈Algebraic E↔P∈Algebraic E:=by
  simp [Algebraic,mem_defined,map_mem_alg]
lemma auto_mem_defined_map (g:AutC) :
    E.auto g P∈Defined E (K.map g.toRingHom.toRatAlgHom)↔P∈Defined E K:=by
  simp [mem_defined,IntermediateField.mem_map]
lemma algebraic_of_finite_orbit {s:Set Pt} (hs:s.Finite)
    (h:∀ g,Fixes g alg→E.auto g P∈s) :
    P∈Algebraic E:=by
  rw [Algebraic,mem_defined]
  exact ⟨mem_alg_of_finite_orbit (hs.image E.T.x) fun g hg=>⟨_,h g hg,E.auto_x ..⟩,
    mem_alg_of_finite_orbit (hs.image E.T.y) fun g hg=>⟨_,h g hg,E.auto_y ..⟩⟩
lemma nsmul_mem_algebraic (n:ℕ) [NeZero n] :
    n•P∈Algebraic E↔P∈Algebraic E:=by
  refine ⟨fun h => ?_,fun h=>(Algebraic E).nsmul_mem h n⟩
  apply algebraic_of_finite_orbit (Set.finite_range (fun x:Grid n=>x.val+P))
  exact fun g hg=>⟨⟨E.auto g P - P,
    mem_grid.mpr (by rw [smul_sub, ← map_nsmul,h g hg,sub_self])⟩,sub_add_cancel ..⟩
lemma grid_algebraic (E:Geo) (n:ℕ) [NeZero n]:grid n≤Algebraic E :=
  fun _ h=>(nsmul_mem_algebraic n).mp (by rw [mem_grid.mp h];exact (Algebraic E).zero_mem)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits.EC
structure Twist (E:Geo) where
  coc:AutC→Pt
  coc_mul (g h):coc (g*h)=coc g+E.auto g (coc h)
  coc_alg (g):coc g∈Algebraic E
  smooth:∃ K:Amb,NumberField K ∧ ∀ g,Fixes g K→coc g=0
  ctr {p:Nat.Primes}:Pad p→Pt
  cov {p} (e:Pad p) (g):E.auto g (ctr (g.trans e))+coc g=ctr e
  fix {p} (e:Pad p) (g) (h:Fixes g (padQ e)):E.auto g (ctr e)+coc g=ctr e
  atInfinity:∃ P:Pt, ∀ g:AutC,(∀ x:ℝ,g x=x)→E.auto g P+coc g=P
namespace Twist
variable {E:Geo} (T:Twist E)
def twist (g:AutC) (P:Pt):Pt:=E.auto g P+T.coc g
def Defined (K:Amb) (P:Pt):Prop:=∀ g,Fixes g K→T.twist g P=P
def Killed (m:ℕ):Prop:=∀ g,m•T.coc g=0
def Hard (r:ℝ):Prop :=
  ∀ (P:Pt) (S:Finset Pt),(∀ g,T.twist g P∈S) → r≤S.card
def field (K:Amb) (P:Pt):Amb :=
  ⨅ (L:Amb) (_:K≤L) (_:T.Defined L P),L
end Twist
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Twist
open OAI.NumberTheory.RankCircuits.EC
variable {E:Geo} (T:Twist E) {K L:Amb} {p:Nat.Primes} {P Q:Pt}
@[simp] lemma coc_one:T.coc 1=0:=by
  simpa using (T.coc_mul 1 1).symm
@[simp] lemma twist_one (P:Pt):T.twist 1 P=P:=by simp [twist]
@[simp] lemma twist_zero (g):T.twist g 0=T.coc g:=by simp [twist]
lemma twist_mul (g h) (P:Pt):T.twist (g*h) P=T.twist g (T.twist h P):=by
  simp only [twist,E.auto_mul,map_add,T.coc_mul]
  abel
lemma twist_injective (g):Function.Injective (T.twist g) :=
  fun _ _ h=>(E.auto g).injective (add_right_cancel h)
@[simp] lemma twist_inv_twist (g) (P:Pt):T.twist g⁻¹ (T.twist g P)=P:=by
  rw [← twist_mul,inv_mul_cancel,twist_one]
@[simp] lemma twist_twist_inv (g) (P:Pt):T.twist g (T.twist g⁻¹ P)=P:=by
  rw [← twist_mul,mul_inv_cancel,twist_one]
lemma sub_twist (g) (P Q:Pt) :
    T.twist g P - T.twist g Q=E.auto g (P-Q):=by
  rw [twist,twist,map_sub]
  abel
lemma twist_add (g) (P Q:Pt):T.twist g (P+Q)=T.twist g P+E.auto g Q:=by
  rw [twist,twist,map_add]
  abel
lemma twist_sub (g) (P Q:Pt):T.twist g (P - Q)=T.twist g P - E.auto g Q:=by
  rw [twist,twist,map_sub]
  abel
lemma twist_mem_algebraic (g):T.twist g P∈Algebraic E↔P∈Algebraic E:=by
  rw [twist,(Algebraic E).add_mem_cancel_right (T.coc_alg _),auto_mem_algebraic]
lemma twist_ctr (e:Pad p) (g):T.twist g (T.ctr (g.trans e))=T.ctr e :=
  T.cov e g
lemma defined_ctr (e:Pad p):T.Defined (padQ e) (T.ctr e):=T.fix e
lemma ctr_eq {e e':Pad p} (h:∀ x, ‖e x‖ = ‖e' x‖):T.ctr e=T.ctr e':=by
  let g:=e.trans e'.symm
  have he:g.trans e'=e:=RingEquiv.ext fun x=>e'.apply_symm_apply _
  exact (T.defined_ctr e g (Pad.fixes_of_norm_eq h)).symm.trans (by rw [← he,twist_ctr])
lemma twist_ctr_eq {e e':Pad p} {g:AutC} (h:∀ x, ‖e' (g x)‖ = ‖e x‖) :
    T.twist g (T.ctr e)=T.ctr e':=by
  rw [← T.ctr_eq (e:=g.trans e') h,twist_ctr]
lemma defined_zero:T.Defined K 0 ↔ ∀ g,Fixes g K→T.coc g=0:=by
  simp [Defined]
lemma defined_zero_alg:T.Defined alg 0:=by
  obtain ⟨K,_,h⟩:=T.smooth
  exact T.defined_zero.mpr fun g hg=>h _ (Fixes.mono hg (le_alg K))
section
variable {T}
lemma Defined.mono (h:T.Defined K P) (hKL:K≤L):T.Defined L P :=
  fun g hg=>h g (Fixes.mono hg hKL)
lemma Defined.sub (hP:T.Defined K P) (hQ:T.Defined K Q):P-Q∈OAI.NumberTheory.RFS.Defined E K :=
  fun g hg=>by rw [← sub_twist T,hP g hg,hQ g hg]
lemma Defined.add (hP:T.Defined K P) (hQ:Q∈OAI.NumberTheory.RFS.Defined E K):T.Defined K (P+Q) :=
  fun g hg=>by rw [twist_add,hP g hg,hQ g hg]
lemma Defined.sub' (hP:T.Defined K P) (hQ:Q∈OAI.NumberTheory.RFS.Defined E K):T.Defined K (P-Q) :=
  fun g hg=>by rw [twist_sub,hP g hg,hQ g hg]
lemma defined_iff (h:T.Defined K 0):T.Defined K P↔P∈OAI.NumberTheory.RFS.Defined E K :=
  ⟨fun hP=>by simpa using hP.sub h,fun hP=>by simpa using h.add hP⟩
lemma Defined.algebraic [NumberField K] (h:T.Defined K P):P∈Algebraic E :=
  (defined_iff T.defined_zero_alg).mp (h.mono (le_alg K))
lemma Defined.twist_congr (h:T.Defined K P) {g g':AutC}
    (hgg:∀ x∈K,g x=g' x):T.twist g P=T.twist g' P:=by
  apply T.twist_injective g'⁻¹
  rw [twist_inv_twist, ← twist_mul]
  exact h _ fun x hx=>(congrArg g'.symm (hgg x hx)).trans (g'.symm_apply_apply _)
lemma Defined.twist (h:T.Defined K P) (g:AutC) :
    T.Defined (K.map g.toRingHom.toRatAlgHom) (T.twist g P) :=
  fun f hf=>by
    rw [← twist_mul]
    exact h.twist_congr fun x hx=>hf _ ⟨x,hx,rfl⟩
end
lemma ctr_mem_padAlg (e:Pad p):T.ctr e∈OAI.NumberTheory.RFS.Defined E (padAlg e) :=
  (defined_iff (T.defined_zero_alg.mono (alg_le_padAlg _))).mp
    ((T.defined_ctr e).mono (padQ_le _))
lemma exists_defined (h:P∈Algebraic E) :
    ∃ K:Amb,NumberField K∧T.Defined K P:=by
  obtain ⟨K,_,hK⟩:=T.smooth
  obtain ⟨L,_,hL⟩:=OAI.NumberTheory.RFS.exists_defined h
  exact ⟨K⊔L,inferInstance,(defined_iff ((T.defined_zero.mpr hK).mono le_sup_left)).mpr
    (OAI.NumberTheory.RFS.Defined.mono le_sup_right hL)⟩
lemma algebraic_of_finite_orbit {s:Set Pt} (hs:s.Finite)
    (h:∀ g,Fixes g alg→T.twist g P∈s) :
    P∈Algebraic E :=
  OAI.NumberTheory.RFS.algebraic_of_finite_orbit hs fun g hg=>by
    simpa [twist,T.defined_zero.mp T.defined_zero_alg g hg] using h g hg
end OAI.NumberTheory.RFS.Twist
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Module
section
variable {G X:Type*} [Group G]
lemma index_of_surjective (H:Subgroup G) (f:G→X) (hf:Function.Surjective f)
    (he:∀ g h,f g=f h↔g⁻¹*h∈H) :
    H.index=Nat.card X:=by
  let F:G ⧸ H→X:=Quotient.lift f fun g h e =>
    (he g h).mpr (QuotientGroup.eq.mp (Quotient.sound e))
  have bi:Function.Bijective F:=by
    constructor
    · intro g h
      induction g,h using Quotient.inductionOn₂ with
      | _ g h=>exact fun e=>QuotientGroup.eq.mpr ((he g h).mp e)
    · intro x
      obtain ⟨g,rfl⟩:=hf x
      exact ⟨↑g,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective _ bi)
lemma index_range (H:Subgroup G) (f:G→X)
    (he:∀ g h,f g=f h↔g⁻¹*h∈H) :
    H.index=Nat.card (Set.range f) :=
  index_of_surjective H (Set.rangeFactorization f) Set.rangeFactorization_surjective
    fun g h=>Subtype.ext_iff.trans (he g h)
end
def fixer (K:Amb):Subgroup AutC where
  carrier:={g | Fixes g K}
  one_mem':=Fixes.one _
  mul_mem':=Fixes.mul
  inv_mem':=Fixes.inv
variable {K L:Amb} {g h:AutC}
lemma mem_fixer:g∈fixer K↔Fixes g K:=Iff.rfl
lemma fixer_le:fixer K≤fixer L↔L≤K :=
  ⟨fun h _ hx=>mem_iff_fixed.mpr fun g hg=>h (show g∈fixer K from hg) _ hx,
   fun h _ hg=>Fixes.mono hg h⟩
lemma fixer_sup (K L:Amb):fixer (K⊔L)=fixer K⊓fixer L :=
  Subgroup.ext fun _=>fixes_sup
lemma fixer_bot:fixer ⊥ = ⊤ :=
  top_unique fun _ _=>fixes_bot _
lemma mem_fixer_iff:g⁻¹*h∈fixer K ↔ ∀ x∈K,g x=h x:=by
  change (∀ x∈K,g.symm (h x)=x)↔_
  refine forall_congr' fun x=>forall_congr' fun _ => ?_
  rw [← g.injective.eq_iff,g.apply_symm_apply,eq_comm]
def embC (K:Amb) (g:AutC):K →ₐ[ℚ] ℂ :=
  g.toRingHom.toRatAlgHom.comp K.val
lemma embC_apply (x:K):embC K g x=g x:=rfl
lemma embC_eq:embC K g=embC K h↔g⁻¹*h∈fixer K:=by
  rw [mem_fixer_iff,DFunLike.ext_iff]
  simp only [embC_apply,Subtype.forall]
open Cardinal in
lemma countable_alg (F:Type) [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] :
    Countable F :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ F).trans
    (max_le mk_le_aleph0 le_rfl))
lemma embC_surjective (K:Amb) [Algebra.IsAlgebraic ℚ K]:Function.Surjective (embC K) :=
  fun j=>by
    have:=countable_alg K
    obtain ⟨g,hg⟩:=OAI.NumberTheory.RankCircuits.EC.extend_pair K.val.toRingHom j.toRingHom
    exact ⟨g,DFunLike.ext _ _ hg⟩
lemma index_fixer (K:Amb) [NumberField K]:(fixer K).index=finrank ℚ K:=by
  rw [index_of_surjective _ _ (embC_surjective K) (fun _ _=>embC_eq),
    Nat.card_eq_fintype_card,AlgHom.card]
instance (K:Amb) [NumberField K]:(fixer K).FiniteIndex :=
  ⟨by rw [index_fixer];exact finrank_pos.ne'⟩
open Polynomial
def rootsPoly (S:Finset ℂ):ℂ[X] :=
  ∏ x∈S,(X - C x)
lemma eval_rootsPoly (S:Finset ℂ) (z:ℂ) :
    (rootsPoly S).eval z = ∏ x∈S,(z - x):=by
  simp [rootsPoly,eval_prod]
lemma eval_rootsPoly_eq_zero (S:Finset ℂ) (z:ℂ) :
    (rootsPoly S).eval z=0↔z∈S:=by
  simp [eval_rootsPoly,Finset.prod_eq_zero_iff,sub_eq_zero]
lemma map_rootsPoly {S T:Finset ℂ} {g:AutC}
    (h:∀ z,z∈S↔g z∈T) :
    (rootsPoly S).map g.toRingHom=rootsPoly T:=by
  unfold rootsPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_nbij' g g.symm (fun z=>(h z).mp)
    (fun z hz=>(h _).mpr (by rwa [g.apply_symm_apply]))
    (fun _ _=>g.symm_apply_apply _) (fun _ _=>g.apply_symm_apply _)
    (fun z _ => ?_)
  simp
lemma rootsPoly_coeff_mem (H:Subgroup AutC) (S:Finset ℂ)
    (hs:∀ g∈H, ∀ z∈S,g z∈S) (i:ℕ) :
    (rootsPoly S).coeff i∈invariants H:=by
  intro g hg
  have e:(rootsPoly S).map g.toRingHom=rootsPoly S:=by
    apply map_rootsPoly
    intro z
    refine ⟨hs g hg z,fun hz => ?_⟩
    exact g.symm_apply_apply z ▸ hs g⁻¹ (H.inv_mem hg) _ hz
  simpa [coeff_map] using congrArg (fun P=>P.coeff i) e
lemma le_fixer_invariants (H:Subgroup AutC):H≤fixer (invariants H) :=
  fun _ hg _ hz=>hz _ hg
lemma invariants_le {H:Subgroup AutC} (h:fixer K≤H):invariants H≤K :=
  fixer_le.mp (h.trans (le_fixer_invariants H))
lemma fixer_invariants (H:Subgroup AutC) (K:Amb) [NumberField K]
    (h:fixer K≤H):fixer (invariants H)=H:=by
  classical
  refine le_antisymm (fun g hg => ?_) (le_fixer_invariants H)
  let pb:=Field.powerBasisOfFiniteOfSeparable ℚ K
  let x:ℂ:=pb.gen
  let s:={y | ∃ τ∈H,τ x=y}
  have hs:s.Finite:=by
    apply (Set.finite_range (fun f:K →ₐ[ℚ] ℂ=>f pb.gen)).subset
    rintro _ ⟨τ,_,rfl⟩
    exact ⟨embC K τ,rfl⟩
  let S:=hs.toFinset
  have hc:∀ τ∈H, ∀ z∈S,τ z∈S:=by
    intro τ hτ z hz
    obtain ⟨σ,hσ,rfl⟩:=hs.mem_toFinset.mp hz
    exact hs.mem_toFinset.mpr ⟨τ*σ,H.mul_mem hτ hσ,rfl⟩
  have e:(rootsPoly S).map g.toRingHom=rootsPoly S:=by
    ext i
    rw [coeff_map]
    exact hg _ (rootsPoly_coeff_mem H S hc i)
  have hx:g.toRingHom x∈S:=by
    rw [← eval_rootsPoly_eq_zero, ← e,eval_map_apply,map_eq_zero,
      eval_rootsPoly_eq_zero]
    exact hs.mem_toFinset.mpr ⟨1,H.one_mem,rfl⟩
  obtain ⟨τ,hτ,eq⟩:=hs.mem_toFinset.mp hx
  have efg:embC K τ=embC K g:=pb.algHom_ext eq
  exact (mul_inv_cancel_left τ g) ▸ H.mul_mem hτ (h (embC_eq.mp efg))
lemma padRes_surjective (K:Amb) [Algebra.IsAlgebraic ℚ K] (p:Nat.Primes) :
    Function.Surjective (padRes (p:=p) K) :=
  fun v=>by
    have:=countable_alg K
    obtain ⟨e,h⟩:=OAI.NumberTheory.RankCircuits.EC.extend_pair_Cp K.val.toRingHom v
    exact ⟨e,DFunLike.ext _ _ h⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Twist
open OAI.NumberTheory.RankCircuits.EC Module
variable {E:Geo} (T:Twist E) {K L:Amb} {P:Pt} {g h:AutC}
def stabilizer (P:Pt):Subgroup AutC where
  carrier:={g | T.twist g P=P}
  one_mem':=twist_one ..
  mul_mem' {g h} hg hh:=by
    change T.twist _ _=_
    rw [twist_mul,show T.twist h P=P from hh]
    exact hg
  inv_mem' {g} hg:=by
    apply T.twist_injective g
    exact (twist_twist_inv ..).trans (Eq.symm hg)
lemma mem_stabilizer:g∈T.stabilizer P↔T.twist g P=P:=Iff.rfl
lemma inv_mul_mem_stabilizer :
    g⁻¹*h∈T.stabilizer P↔T.twist g P=T.twist h P:=by
  rw [mem_stabilizer,twist_mul, ← (T.twist_injective g).eq_iff,twist_twist_inv,eq_comm]
variable {T}
lemma defined_iff_le:T.Defined K P↔fixer K≤T.stabilizer P :=
  ⟨fun h g=>h g,fun h _ hg=>h hg⟩
lemma Defined.field_le (h:T.Defined L P) (hKL:K≤L):T.field K P≤L :=
  iInf_le_of_le L (iInf_le_of_le hKL (iInf_le _ h))
variable (T)
lemma le_field (K:Amb) (P:Pt):K≤T.field K P :=
  le_iInf fun _=>le_iInf fun h=>le_iInf fun _=>h
lemma numberField_field (K:Amb) [NumberField K] (h:P∈Algebraic E) :
    NumberField (T.field K P):=by
  obtain ⟨L,_,hL⟩:=T.exists_defined h
  exact numberField_mono ((hL.mono (le_sup_right (a:=K))).field_le le_sup_left)
lemma fixer_field (K:Amb) (h:P∈Algebraic E) :
    fixer (T.field K P)=fixer K⊓T.stabilizer P:=by
  obtain ⟨L,_,hL⟩:=T.exists_defined h
  let F:=invariants (T.stabilizer P)
  have hf:fixer F=T.stabilizer P :=
    fixer_invariants _ L (defined_iff_le.mp hL)
  have hF:T.Defined F P:=defined_iff_le.mpr hf.le
  suffices T.field K P=K⊔F by rw [this,fixer_sup,hf]
  refine le_antisymm ((hF.mono le_sup_right).field_le le_sup_left) ?_
  exact le_iInf fun _=>le_iInf fun h1=>le_iInf fun h2 =>
    sup_le h1 (invariants_le (defined_iff_le.mp h2))
lemma fixes_field_iff (h:P∈Algebraic E) :
    Fixes g (T.field K P)↔Fixes g K∧T.twist g P=P:=by
  rw [← mem_fixer,T.fixer_field _ h]
  rfl
lemma defined_field (K:Amb) (h:P∈Algebraic E) :
    T.Defined (T.field K P) P :=
  fun _ hg=>((T.fixes_field_iff h).mp hg).2
lemma field_le (h:P∈Algebraic E) :
    T.field K P≤L↔K≤L∧T.Defined L P :=
  ⟨fun hL=>⟨(T.le_field K P).trans hL,(T.defined_field K h).mono hL⟩,fun r=>r.2.field_le r.1⟩
def orbit (K:Amb) (P:Pt):Set Pt :=
  Set.range (fun g:fixer K=>T.twist g P)
lemma mem_orbit {Q:Pt}:Q∈T.orbit K P ↔ ∃ g,Fixes g K∧T.twist g P=Q :=
  ⟨fun ⟨⟨g,h⟩,e⟩=>⟨g,h,e⟩,fun ⟨g,h,e⟩=>⟨⟨g,h⟩,e⟩⟩
lemma ncard_orbit (K:Amb) (P:Pt) :
    (T.orbit K P).ncard=(T.stabilizer P).relIndex (fixer K):=by
  rw [← Nat.card_coe_set_eq]
  exact (index_range ((T.stabilizer P).subgroupOf (fixer K))
    (fun g=>T.twist g P) (fun _ _=>T.inv_mul_mem_stabilizer.symm)).symm
lemma finiteIndex_stabilizer (h:P∈Algebraic E):(T.stabilizer P).FiniteIndex:=by
  obtain ⟨L,_,hL⟩:=T.exists_defined h
  exact Subgroup.finiteIndex_of_le (defined_iff_le.mp hL)
lemma finite_orbit (K:Amb) (h:P∈Algebraic E):(T.orbit K P).Finite:=by
  have:=T.finiteIndex_stabilizer h
  by_contra hinf
  apply Subgroup.FiniteIndex.index_ne_zero (H:=T.stabilizer P)
  apply Subgroup.index_eq_zero_of_relIndex_eq_zero (K:=fixer K)
  exact (T.ncard_orbit _ _).symm.trans (Set.Infinite.ncard hinf)
lemma finrank_field (K:Amb) [NumberField K] (h:P∈Algebraic E) :
    finrank ℚ (T.field K P)=(T.orbit K P).ncard*finrank ℚ K:=by
  have:=T.numberField_field K h
  rw [ncard_orbit, ← index_fixer, ← index_fixer,T.fixer_field K h,
    ← Subgroup.relIndex_mul_index (H:=fixer K⊓_) inf_le_left,
    Subgroup.inf_relIndex_left]
lemma finrank_field_le (K:Amb) [NumberField K] (S:Finset Pt)
    (h:∀ g,Fixes g K→T.twist g P∈S) :
    finrank ℚ (T.field K P)≤S.card*finrank ℚ K:=by
  have halg:=T.algebraic_of_finite_orbit S.finite_toSet
    (fun g hg=>h g (Fixes.mono hg (le_alg K)))
  rw [T.finrank_field _ halg, ← Set.ncard_coe_finset]
  refine Nat.mul_le_mul_right _ (Set.ncard_le_ncard ?_ S.finite_toSet)
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  exact h g hg
end OAI.NumberTheory.RFS.Twist
end
noncomputable section
namespace OAI.NumberTheory.RFS.Twist
open OAI.NumberTheory.RankCircuits.EC
variable (E:Geo)
def boundary:Pt →+ (AutC→Pt) where
  toFun P g:=E.auto g P - P
  map_zero':=funext fun g=>by
    change E.auto g 0 - 0=0
    rw [map_zero,sub_zero]
  map_add' P Q:=funext fun g=>by
    change E.auto g (P+Q) - (P+Q)=(E.auto g P - P)+(E.auto g Q - Q)
    rw [map_add]
    abel
lemma boundary_apply (P:Pt) (g):boundary E P g=E.auto g P - P:=rfl
abbrev Class:=(AutC→Pt) ⧸ (boundary E).range
def mkClass:(AutC→Pt) →+ Class E:=QuotientAddGroup.mk' _
lemma mkClass_eq_zero (a:AutC→Pt) :
    mkClass E a=0 ↔ ∃ P,boundary E P=a:=QuotientAddGroup.eq_zero_iff _
lemma mkClass_boundary (P):mkClass E (boundary E P)=0 :=
  (mkClass_eq_zero ..).mpr ⟨P,rfl⟩
variable {E} (T:Twist E)
def toClass:Class E:=mkClass E T.coc
abbrev period:ℕ:=addOrderOf T.toClass
lemma card_orbit_pos {P:Pt} (h:(T.orbit ⊥ P).Finite):0<(T.orbit ⊥ P).ncard :=
  (Set.ncard_pos h).mpr ⟨_,T.mem_orbit.mpr ⟨1,fixes_bot _,rfl⟩⟩
lemma period_dvd_orbit {P:Pt} (h:(T.orbit ⊥ P).Finite) :
    T.period ∣ (T.orbit ⊥ P).ncard:=by
  have mem (g) (x) (hx:x∈h.toFinset):T.twist g x∈h.toFinset:=by
    rw [h.mem_toFinset,mem_orbit] at hx ⊢
    obtain ⟨f,_,rfl⟩:=hx
    exact ⟨g*f,fixes_bot _,T.twist_mul ..⟩
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [← h.coe_toFinset,Set.ncard_coe_finset,toClass, ← map_nsmul,mkClass_eq_zero]
  refine ⟨-∑ x∈h.toFinset,x,funext fun g => ?_⟩
  have hh : ∑ x∈h.toFinset,T.twist g x = ∑ x∈h.toFinset,x :=
    Finset.sum_bij _ (mem g) (fun _ _ _ _ hxy=>T.twist_injective g hxy)
      (fun y hy=>⟨_,mem g⁻¹ y hy,T.twist_twist_inv ..⟩) (fun _ _=>rfl)
  simp only [twist,Finset.sum_add_distrib,Finset.sum_const] at hh
  rw [boundary_apply,Pi.smul_apply,map_neg,neg_sub_neg,sub_eq_iff_eq_add',map_sum,hh]
lemma period_pos:0<T.period:=by
  have h:=T.finite_orbit ⊥ (Algebraic E).zero_mem
  exact Nat.pos_of_dvd_of_pos (T.period_dvd_orbit h) (T.card_orbit_pos h)
lemma hard {r:ℝ} (h:r≤T.period):T.Hard r:=by
  intro P S horb
  have sub:T.orbit ⊥ P ⊆ (S:Set Pt):=by
    intro x hx
    obtain ⟨g,_,rfl⟩:=T.mem_orbit.mp hx
    exact horb g
  have fin:=S.finite_toSet.subset sub
  apply h.trans
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  exact (Nat.le_of_dvd (T.card_orbit_pos fin) (T.period_dvd_orbit fin)).trans
    (Set.ncard_le_ncard sub S.finite_toSet)
def shift (P:Pt) (hp:P∈Algebraic E):Twist E where
  coc:=T.coc - boundary E P
  coc_mul g h:=by
    simp only [Pi.sub_apply,coc_mul,boundary_apply,E.auto_mul,map_sub]
    abel
  coc_alg g:=(Algebraic E).sub_mem (T.coc_alg g) <|
    (Algebraic E).sub_mem ((auto_mem_algebraic g).mpr hp) hp
  smooth:=by
    obtain ⟨L,_,hl⟩:=T.exists_defined ((Algebraic E).neg_mem hp)
    refine ⟨L,inferInstance,fun g hg => ?_⟩
    have:=hl g hg
    rw [twist,map_neg,neg_add_eq_sub,sub_eq_iff_eq_add,neg_add_eq_sub] at this
    rw [Pi.sub_apply,this,boundary_apply,sub_self]
  ctr e:=T.ctr e+P
  cov e g:=by
    rw [Pi.sub_apply,boundary_apply,map_add, ← T.cov e g]
    abel
  fix e g h:=by
    rw [Pi.sub_apply,boundary_apply,map_add]
    conv_rhs=>rw [← T.fix e g h]
    abel
  atInfinity:=by
    obtain ⟨Q,hQ⟩:=T.atInfinity
    refine ⟨Q+P,fun g hg => ?_⟩
    rw [Pi.sub_apply,boundary_apply,map_add]
    conv_rhs=>rw [← hQ g hg]
    abel
lemma toClass_shift (P) (hp):(T.shift P hp).toClass=T.toClass:=by
  change mkClass E (T.coc - boundary E P)=mkClass E T.coc
  rw [map_sub,mkClass_boundary,sub_zero]
lemma exists_killed (m:ℕ) [NeZero m] (h:m•T.toClass=0) :
    ∃ U:Twist E,U.toClass=T.toClass∧U.Killed m:=by
  rw [toClass, ← map_nsmul,mkClass_eq_zero] at h
  obtain ⟨Q,hQ⟩:=h
  let P:=DivisibleBy.div Q m
  have hm:m•P=Q:=DivisibleBy.div_cancel _ (NeZero.ne m)
  have hp:P∈Algebraic E:=by
    rw [← nsmul_mem_algebraic m,hm]
    intro g hg
    rw [← sub_eq_zero, ← boundary_apply,hQ,Pi.smul_apply,
      T.defined_zero.mp T.defined_zero_alg g hg,smul_zero]
  refine ⟨T.shift P hp,T.toClass_shift P hp,fun g => ?_⟩
  change (m•(T.coc - boundary E P)) g=0
  rw [smul_sub, ← map_nsmul,hm,hQ,sub_self,Pi.zero_apply]
def scale (n:ℤ):Twist E where
  coc:=n•T.coc
  coc_mul g h:=by simp [coc_mul,smul_add]
  coc_alg g:=(Algebraic E).zsmul_mem (T.coc_alg g) n
  smooth:=by
    obtain ⟨K,hK,h⟩:=T.smooth
    exact ⟨K,hK,fun g hg=>by simp [h g hg]⟩
  ctr e:=n•T.ctr e
  cov e g:=by simp only [map_zsmul,Pi.smul_apply, ← smul_add,T.cov]
  fix e g h:=by simp only [map_zsmul,Pi.smul_apply, ← smul_add,T.fix e g h]
  atInfinity:=by
    obtain ⟨P,h⟩:=T.atInfinity
    exact ⟨n•P,fun g hg=>by rw [map_zsmul,Pi.smul_apply, ← smul_add,h g hg]⟩
lemma scale_coc (n) (g):(T.scale n).coc g=n•T.coc g:=rfl
lemma scale_ctr (n) {p} (e:Pad p):(T.scale n).ctr e=n•T.ctr e:=rfl
lemma scale_toClass (n):(T.scale n).toClass=n•T.toClass:=map_zsmul (mkClass E) _ _
lemma Killed.scale {T:Twist E} {m} (h:T.Killed m) (n:ℤ):(T.scale n).Killed m :=
  fun g=>by rw [scale_coc,smul_comm,h g,smul_zero]
lemma period_le_scale {n:ℤ} (hn:n≠0) :
    T.period≤n.natAbs*(T.scale n).period:=by
  apply Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hn) (period_pos _))
  apply addOrderOf_dvd_of_nsmul_eq_zero
  have h:(T.scale n).period•(T.scale n).toClass=0:=addOrderOf_nsmul_eq_zero _
  rw [scale_toClass] at h
  rw [mul_comm,mul_smul, ← natCast_zsmul T.toClass,Int.natCast_natAbs]
  rcases abs_choice n with hh|hh
  · rwa [hh]
  rw [hh,neg_smul,neg_nsmul,h,neg_zero]
end OAI.NumberTheory.RFS.Twist
end
noncomputable section
namespace OAI.NumberTheory.RFS.Descent
open OAI.NumberTheory.RankCircuits EC XL
abbrev PointsOf (W:WeierstrassCurve ℚ) (Ω:Type) [Field Ω] [CharZero Ω] :=
  Reef.Pt (Reef.spread W Ω)
structure Frame (W:WeierstrassCurve ℚ) (E:Model) where
  equiv:PointsOf W ℂ ≃+ Pt
  equiv_act (g:ℂ ≃+* ℂ) (P):equiv (Reef.Pt.act g.toRingHom P)=E.auto g (equiv P)
section
private lemma standardCurve (a b:ℤ) (F:Type) [Field F]
    (D:WeierstrassCurve F) (hd:D=(shortCurve a b).map (Int.castRingHom F))
    (hs:Smooth a b F) :
    ∃ C:Curve a b F (Reef.Pt D),C.x=Reef.Pt.x∧C.y=Reef.Pt.y:=by
  classical
  subst D
  refine ⟨standard.curve hs,?_,?_⟩ <;> funext P <;> cases P <;> rfl
private lemma short_frame (E:Model) :
    Nonempty (Frame ((shortCurve E.a E.b).map (Int.castRingHom ℚ)) E):=by
  let W:=(shortCurve E.a E.b).map (Int.castRingHom ℚ)
  obtain ⟨C,hx,hy⟩:=standardCurve _ _ ℂ (Reef.spread W ℂ) (by
    unfold Reef.spread W
    rw [WeierstrassCurve.map_map]
    congr 1) E.smooth
  have hsur:Function.Surjective (C.map E.curve (RingHom.id ℂ)) :=
    fun _↦(C.mem_range ..).mpr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  refine ⟨AddEquiv.ofBijective _ ⟨C.map_injective ..,hsur⟩,fun g P ↦ ?_⟩
  rw [E.auto_eq_map]
  change C.map E.curve (RingHom.id ℂ) (Reef.Pt.act g.toRingHom P) =
    E.curve.map E.curve g.toRingHom (C.map E.curve (RingHom.id ℂ) P)
  exact E.curve.ext (by simp) (by simp [hx]) (by simp [hy])
private lemma short_frame_of_change (W:WeierstrassCurve ℚ) [W.IsElliptic]
    (c:WeierstrassCurve.VariableChange ℚ) (E:Model)
    (hc:c•W=(shortCurve E.a E.b).map (Int.castRingHom ℚ)) :
    Nonempty (Frame W E):=by
  obtain ⟨F⟩:=short_frame E
  refine ⟨(Reef.Pt.spreadChange c hc).trans F.equiv,fun g P ↦ ?_⟩
  rw [AddEquiv.trans_apply,Reef.Pt.spreadChange_act,F.equiv_act,AddEquiv.trans_apply]
lemma exists_frame (W:WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ E:Geo,Nonempty (Frame W E.toModel):=by
  obtain ⟨D,⟨h₁,h₂,h₃,hD⟩,c,hc⟩:=HW.exists_short W
  have h:D=shortCurve D.a₄ D.a₆:=by ext <;> simp [shortCurve,h₁,h₂,h₃]
  rw [h,shortCurve_delta,discriminant] at hD
  rw [h] at hc
  obtain ⟨_,hf⟩:=exists_fits (right_ne_zero_of_mul hD)
  obtain ⟨E,he⟩:=hf.model.exists_geo
  exact ⟨E,he.symm ▸ short_frame_of_change W c hf.model hc⟩
end
end OAI.NumberTheory.RFS.Descent
end
noncomputable section
namespace OAI.NumberTheory.RFS.Descent
open Galois OAI.NumberTheory.RankCircuits.XL
variable {W:WeierstrassCurve ℚ} {K:Type} [Field K] [CharZero K]
  {Ω:Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
section
variable {L:Type} [Field L] [CharZero L]
open scoped Classical in
lemma act_eq_map (j:Ω →ₐ[ℚ] L) (P:PointsOf W Ω) :
    Reef.Pt.act j.toRingHom P =
      WeierstrassCurve.Affine.Point.map (W':=W.toAffine) j P:=by
  apply Reef.Pt.ext
  · rw [Reef.Pt.act_eq_zero]
    cases P
    · exact iff_of_true rfl rfl
    · exact ⟨nofun,nofun⟩
  · rw [Reef.Pt.x_act]
    cases P
    · exact map_zero j.toRingHom
    · rfl
  · rw [Reef.Pt.y_act]
    cases P
    · exact map_zero j.toRingHom
    · rfl
lemma act_eq_galois (σ:Gal(Ω/K)) (P:PointsOf W Ω) :
    Reef.Pt.act σ.toAlgHom.toRingHom P=act W σ P:=by
  change Reef.Pt.act ((σ.restrictScalars ℚ).toAlgHom.toRingHom) P=_
  rw [act_eq_map]
  cases P <;> rfl
end
open scoped Classical
def evalZ (σ:Gal(Ω/K)):cocycles W K Ω →+ PointsOf W Ω where
  toFun a:=a.val σ
  map_zero':=rfl
  map_add' _ _:=rfl
lemma evalZ_mul (a:cocycles W K Ω) (σ τ) :
    evalZ (σ*τ) a=evalZ σ a+Reef.Pt.act σ.toAlgHom.toRingHom (evalZ τ a):=by
  rw [act_eq_galois]
  exact a.property.2 σ τ
lemma evalZ_one (a:cocycles W K Ω):evalZ 1 a=0:=by
  have:=evalZ_mul a 1 1
  erw [mul_one,act_eq_galois,act_one] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)
lemma evalZ_cont (a:cocycles W K Ω):IsLocallyConstant (fun σ=>evalZ σ a) :=
  a.property.1
variable [IsAlgClosure K Ω]
lemma evalZ_coboundary (P:PointsOf W Ω) (σ:Gal(Ω/K)) :
    evalZ σ (coboundary W K Ω P)=Reef.Pt.act σ.toAlgHom.toRingHom P - P:=by
  rw [act_eq_galois]
  rfl
lemma evalZ_resZ (a:cocycles W ℚ Qbar) (j:Qbar →ₐ[ℚ] Ω) (σ:Gal(Ω/K)) :
    evalZ σ (resZ W K j a)=Reef.Pt.act j.toRingHom (evalZ (resG K j σ) a):=by
  rw [act_eq_map]
  rfl
def mkH:cocycles W K Ω →+ H1 W K Ω:=QuotientAddGroup.mk' _
lemma mkH_surjective:Function.Surjective (mkH:cocycles W K Ω →+ H1 W K Ω) :=
  QuotientAddGroup.mk'_surjective _
lemma mkH_eq_zero (a:cocycles W K Ω) :
    mkH a=0 ↔ ∃ P:PointsOf W Ω,
      ∀ σ,evalZ σ a=Reef.Pt.act σ.toAlgHom.toRingHom P - P:=by
  unfold mkH
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P,evalZ_coboundary P⟩
  · rintro ⟨P,hP⟩
    refine ⟨P,Subtype.ext (funext fun σ => ?_)⟩
    exact (evalZ_coboundary P σ).trans (hP σ).symm
lemma local_zero (a:cocycles W ℚ Qbar) (j:Qbar →ₐ[ℚ] Ω)
    (h:res W K j (mkH a)=0) :
    ∃ P:PointsOf W Ω, ∀ σ:Gal(Ω/K),
      Reef.Pt.act j.toRingHom (evalZ (resG K j σ) a)=Reef.Pt.act σ.toAlgHom.toRingHom P - P:=by
  simpa only [mkH_eq_zero,evalZ_resZ] using (show mkH (resZ W K j a)=0 from h)
lemma sha_real {x} (h:x∈Sha W) :
    res W ℝ (embedding ℝ) x=0:=congrArg Prod.fst h
local instance rinst35e2181b:rankInstanceType (@Galois.primeFact) := @Galois.primeFact
lemma sha_pad {x} (h:x∈Sha W) (p:Nat.Primes) :
    res W (Padic p.val) (embedding (Padic p.val)) x=0 :=
  congrFun (congrArg Prod.snd h) p
end OAI.NumberTheory.RFS.Descent
end
noncomputable section
namespace OAI.NumberTheory.RFS.Descent.Frame
open scoped Classical
open OAI.NumberTheory.RankCircuits EC XL OAI.NumberTheory.RFS.Galois
variable {W:WeierstrassCurve ℚ} {E:Geo}
  (F:Frame W E.toModel)
section
variable {Ω Ω':Type} [Field Ω] [CharZero Ω] [Field Ω'] [CharZero Ω']
def inclPt (j:Ω →+* ℂ):PointsOf W Ω →+ Pt :=
  F.equiv.toAddMonoidHom.comp (Reef.Pt.act j)
lemma inclPt_injective (j:Ω →+* ℂ):Function.Injective (F.inclPt j) :=
  F.equiv.injective.comp (Reef.Pt.act_injective j)
lemma inclPt_act (j:Ω →+* ℂ) (i:Ω' →+* Ω) (j':Ω' →+* ℂ)
    (h:∀ x,j (i x)=j' x) (P) :
    F.inclPt j (Reef.Pt.act i P)=F.inclPt j' P:=by
  obtain rfl:j'=j.comp i:=(RingHom.ext h).symm
  exact congrArg F.equiv (Reef.Pt.act_act ..)
lemma inclPt_cov (j:Ω →+* ℂ) (i:Ω →+* Ω) (g:AutC)
    (h:∀ x,j (i x)=g (j x)) (P) :
    F.inclPt j (Reef.Pt.act i P)=E.auto g (F.inclPt j P):=by
  rw [inclPt_act _ _ _ (g.toRingHom.comp j) h]
  exact (congrArg F.equiv (Reef.Pt.act_act ..)).symm.trans (F.equiv_act ..)
lemma exists_inclPt (j:Ω →ₐ[ℚ] ℂ) (P:Pt) (h:P∈Defined E j.fieldRange) :
    ∃ Q,F.inclPt j.toRingHom Q=P:=by
  obtain ⟨Q,rfl⟩:=F.equiv.surjective P
  have hh (g:AutC) (hg:Fixes g j.fieldRange):Reef.Pt.act g.toRingHom Q=Q :=
    F.equiv.injective ((F.equiv_act ..).trans (h g hg))
  have hx:Q.x∈j.fieldRange:=mem_iff_fixed.mpr fun g hg=>by
    change g.toRingHom Q.x=_
    rw [← Reef.Pt.x_act,hh g hg]
  have hy:Q.y∈j.fieldRange:=mem_iff_fixed.mpr fun g hg=>by
    change g.toRingHom Q.y=_
    rw [← Reef.Pt.y_act,hh g hg]
  obtain ⟨R,hR⟩:=Reef.Pt.exists_act j.toRingHom (Q:=Q) hx hy
  exact ⟨R,congrArg F.equiv hR⟩
end
variable (j:Qbar →ₐ[ℚ] ℂ)
def restrict:AutC →* Gal(Qbar/ℚ) :=
  (resG ℚ j).comp
    { toFun:=fun g=>{ g with commutes':=fun x=>by simp }
      map_one':=rfl
      map_mul':=fun _ _=>rfl }
lemma restrict_spec (g:AutC) (x):j (restrict j g x)=g (j x) :=
  resG_spec ℚ j { g with commutes':=fun x=>by simp } x
lemma restrict_surjective:Function.Surjective (restrict j):=by
  intro σ
  have:=countable_alg Qbar
  obtain ⟨g,hg⟩:=extend_pair j.toRingHom (j.comp σ.toAlgHom).toRingHom
  exact ⟨g,DFunLike.ext _ _ fun x=>j.injective ((restrict_spec j g x).trans (hg x))⟩
lemma restrict_eq_one (g:AutC) (hg:Fixes g j.fieldRange):restrict j g=1 :=
  DFunLike.ext _ _ fun x=>j.injective ((restrict_spec j g x).trans (hg _ ⟨x,rfl⟩))
def liftZ:cocycles W ℚ Qbar →+ (AutC→Pt) :=
  AddMonoidHom.pi fun g=>(F.inclPt j.toRingHom).comp (evalZ (restrict j g))
lemma liftZ_apply (a) (g):F.liftZ j a g=F.inclPt j.toRingHom (evalZ (restrict j g) a):=rfl
lemma liftZ_mul (a) (g h) :
    F.liftZ j a (g*h)=F.liftZ j a g+E.auto g (F.liftZ j a h):=by
  rw [liftZ_apply,liftZ_apply,liftZ_apply,map_mul,evalZ_mul,map_add,
    inclPt_cov _ _ _ g (restrict_spec j g)]
lemma liftZ_alg (a) (g):F.liftZ j a g∈Algebraic E:=by
  intro f hf
  have h (x):j.toRingHom (RingHom.id Qbar x)=f (j.toRingHom x) :=
    (hf _ (mem_algebraicClosure_iff.mpr (IsAlgebraic.algHom j
      (Algebra.IsAlgebraic.isAlgebraic x)))).symm
  rw [liftZ_apply, ← F.inclPt_cov _ _ _ h,Reef.Pt.act_id]
lemma liftZ_smooth (a) :
    ∃ K:Amb,NumberField K ∧ ∀ g,Fixes g K→F.liftZ j a g=0:=by
  obtain ⟨L,hfin,h⟩:=(krullTopology_mem_nhds_one_iff ..).1 ((evalZ_cont a).eventually_eq 1)
  have:=(L.equivMap j).toLinearEquiv.finiteDimensional
  refine ⟨L.map j,NumberField.of_module_finite ℚ _,fun g hg => ?_⟩
  have h':evalZ (restrict j g) a=evalZ 1 a :=
    h ((L.mem_fixingSubgroup_iff _).2 fun x hx=>j.injective
      ((restrict_spec j g x).trans (hg _ ⟨x,hx,rfl⟩)))
  rw [liftZ_apply,h',evalZ_one,map_zero]
lemma liftZ_coboundary (P:PointsOf W Qbar) :
    F.liftZ j (coboundary W ℚ Qbar P)=Twist.boundary E (F.inclPt j.toRingHom P):=by
  funext g
  rw [liftZ_apply,evalZ_coboundary,map_sub,
    inclPt_cov _ _ _ g (restrict_spec j g),Twist.boundary_apply]
def liftH:H1 W ℚ Qbar →+ Twist.Class E :=
  QuotientAddGroup.map _ _ (F.liftZ j) (by
    rintro _ ⟨P,rfl⟩
    exact ⟨_,(F.liftZ_coboundary j P).symm⟩)
lemma liftH_mkH (a):F.liftH j (mkH a)=Twist.mkClass E (F.liftZ j a):=rfl
lemma liftH_injective:Function.Injective (F.liftH j):=by
  rw [injective_iff_map_eq_zero]
  intro x h
  obtain ⟨a,rfl⟩:=mkH_surjective x
  rw [liftH_mkH,Twist.mkClass_eq_zero] at h
  obtain ⟨P,hP⟩:=h
  obtain ⟨Q,rfl⟩:=F.exists_inclPt j P (by
    intro g hg
    rw [← sub_eq_zero, ← Twist.boundary_apply,hP,liftZ_apply,
      restrict_eq_one j g hg,evalZ_one,map_zero])
  refine (mkH_eq_zero a).mpr ⟨Q,fun σ => ?_⟩
  obtain ⟨g,rfl⟩:=restrict_surjective j σ
  apply F.inclPt_injective j.toRingHom
  rw [← liftZ_apply,map_sub,inclPt_cov _ _ _ g (restrict_spec j g),
    ← Twist.boundary_apply,hP]
end OAI.NumberTheory.RFS.Descent.Frame
end
noncomputable section
namespace OAI.NumberTheory.RFS.Descent.Frame
open OAI.NumberTheory.RankCircuits EC Galois
open scoped Classical
variable {W:WeierstrassCurve ℚ} {E:Geo}
  (F:Frame W E.toModel) (j:Qbar →ₐ[ℚ] ℂ)
  (a:cocycles W ℚ Qbar)
section
variable {K:Type} [Field K] [CharZero K]
  {Ω:Type} [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]
omit [CharZero K] [CharZero Ω] in
private lemma local_restrict (i:Ω →+* ℂ) (g:AutC)
    (hg:∀ x:K,g (i (algebraMap K Ω x))=i (algebraMap K Ω x)) :
    ∃ σ:Gal(Ω/K), ∀ y,i (σ y)=g (i y):=by
  let:=i.toAlgebra
  let:=(i.comp (algebraMap K Ω)).toAlgebra
  have:IsScalarTower K Ω ℂ := .of_algebraMap_eq fun _=>rfl
  let g':Gal(ℂ/K):={ g with commutes':=hg }
  exact ⟨g'.restrictNormal Ω,g'.restrictNormal_commutes Ω⟩
lemma liftZ_local (b:Qbar →ₐ[ℚ] Ω) (i:Ω →+* ℂ)
    (hi:∀ x,i (b x)=j x) (h:res W K b (mkH a)=0) :
    ∃ P:Pt, ∀ g:AutC,
      (∀ x:K,g (i (algebraMap K Ω x))=i (algebraMap K Ω x)) →
      E.auto g P+F.liftZ j a g=P:=by
  obtain ⟨P,hP⟩:=local_zero a b h
  refine ⟨-F.inclPt i P,fun g hg => ?_⟩
  obtain ⟨σ,hσ⟩:=local_restrict i g hg
  have he:resG K b σ=restrict j g:=DFunLike.ext _ _ fun x=>j.injective (by
    change j _=j _
    rw [restrict_spec, ← hi, ← hi,resG_spec,hσ])
  rw [liftZ_apply, ← he, ← F.inclPt_act i b.toRingHom _ hi,hP,map_sub,
    inclPt_cov _ _ _ g hσ,map_neg]
  abel
end
variable (ha:mkH a∈Sha W)
include ha
lemma liftZ_pad (p:Nat.Primes) :
    ∃ (e:Pad p) (P:Pt), ∀ g,Fixes g (padQ e) →
      E.auto g P+F.liftZ j a g=P:=by
  let CpEmbed:AlgebraicClosure (Padic p.val) →ₐ[Padic p.val] Cp p:=IsAlgClosed.lift
  let b:=embedding (Padic p.val)
  have:=countable_alg Qbar
  obtain ⟨e,he⟩:=extend_pair_Cp j.toRingHom (CpEmbed.toRingHom.comp b.toRingHom)
  let i:=e.symm.toRingHom.comp CpEmbed.toRingHom
  have hi (x):i (b x)=j x :=
    (congrArg e.symm (he x).symm).trans (e.symm_apply_apply _)
  obtain ⟨P,hP⟩:=F.liftZ_local j a b i hi (sha_pad ha p)
  refine ⟨e,P,fun g hg=>hP g fun x => ?_⟩
  have hh:i (algebraMap (Padic p.val) _ x)=padMap e x :=
    congrArg e.symm (CpEmbed.commutes x)
  rw [hh,fixes_padQ.mp hg]
lemma liftZ_ctr (p:Nat.Primes) :
    ∃ ctr:Pad p→Pt,
      (∀ (e:Pad p) (g:AutC),E.auto g (ctr (g.trans e))+F.liftZ j a g=ctr e) ∧
      (∀ e g,Fixes g (padQ e)→E.auto g (ctr e)+F.liftZ j a g=ctr e):=by
  obtain ⟨e₀,P,hP⟩:=F.liftZ_pad j a ha p
  let f (e:Pad p):=e₀.trans e.symm
  let A (g:AutC) (Q:Pt):=E.auto g Q+F.liftZ j a g
  have mul (g h:AutC) (Q):A g (A h Q)=A (g*h) Q:=by
    simp only [A,E.auto_mul,liftZ_mul,map_add]
    abel
  refine ⟨fun e=>A (f e) P,fun e g => ?_,fun e g hg => ?_⟩
  · have hh:g*f (g.trans e)=f e:=RingEquiv.ext fun x=>g.apply_symm_apply _
    exact (mul ..).trans (by rw [hh])
  · have hh:A ((f e)⁻¹*(g*f e)) P=P:=hP _ (fixes_padQ.mpr fun x=>by
      have map:f e (padMap e₀ x)=padMap e x :=
        congrArg e.symm (e₀.apply_symm_apply _)
      change (f e).symm (g (f e (padMap e₀ x)))=_
      rw [map,fixes_padQ.mp hg, ← map,RingEquiv.symm_apply_apply])
    change A g (A (f e) P)=A (f e) P
    rw [mul, ← mul_inv_cancel_left (f e) (g*f e), ← mul,hh]
def base:Qbar →ₐ[ℚ] ℂ :=
  ((IsAlgClosed.lift:AlgebraicClosure ℝ →ₐ[ℝ] ℂ).restrictScalars ℚ).comp (embedding ℝ)
lemma liftZ_real :
    ∃ P:Pt, ∀ g:AutC,(∀ x:ℝ,g x=x) →
      E.auto g P+F.liftZ base a g=P:=by
  let i:AlgebraicClosure ℝ →ₐ[ℝ] ℂ:=IsAlgClosed.lift
  obtain ⟨P,hP⟩:=F.liftZ_local base a (embedding ℝ) i.toRingHom (fun _=>rfl) (sha_real ha)
  refine ⟨P,fun g hg=>hP g fun x => ?_⟩
  change g (i _)=i _
  rw [i.commutes]
  exact hg x
omit ha
lemma liftH_twist {x} (hx:x∈Sha W) :
    F.liftH base x∈Set.range Twist.toClass:=by
  obtain ⟨a,rfl⟩:=mkH_surjective x
  choose ctr cov fix using F.liftZ_ctr base a hx
  exact ⟨{
    coc:=F.liftZ base a
    coc_mul:=F.liftZ_mul base a
    coc_alg:=F.liftZ_alg base a
    smooth:=F.liftZ_smooth base a
    ctr:=ctr _
    cov:=cov _
    fix:=fix _
    atInfinity:=F.liftZ_real a hx
  },rfl⟩
end OAI.NumberTheory.RFS.Descent.Frame
namespace OAI.NumberTheory.RFS
lemma reduceToTwists
    (h:∀ E,(Set.range (Twist.toClass (E:=E))).Finite) :
    MainStatement:=by
  intro W hW
  obtain ⟨E,⟨F⟩⟩:=Descent.exists_frame W
  exact ((h E).preimage (F.liftH_injective Descent.Frame.base).injOn).subset
    (fun _ hx=>F.liftH_twist hx)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real
variable (E:Geo) (w:World)
@[simp] lemma green_zero:green E w 0=1:=ite_eq_left rfl
lemma green_of_ne {P} (h:P≠0):green E w P=E.delta w P:=ite_eq_right h
@[simp] lemma green_neg (P):green E w (-P)=green E w P:=by
  rcases eq_or_ne P 0 with rfl|h
  · rw [neg_zero]
  rw [green_of_ne E w (neg_ne_zero.mpr h),green_of_ne E w h,E.delta_neg]
lemma green_pos (P):0<green E w P:=by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  · rw [green_of_ne E w h];exact E.delta_pos w h
lemma green_le (P):green E w P≤E.slack w:=by
  rcases eq_or_ne P 0 with rfl|h
  · rw [green_zero];exact E.one_le_slack _
  · rw [green_of_ne E w h];exact E.delta_le ..
lemma v_lead (x) :
    w.v (E.T.lead x)=green E w (pr x)*exp (E.logN w (pr x)):=by
  rcases eq_or_ne (pr x) 0 with h|h
  · rw [E.T.lead_of_period h,w.v_eps h,h];simp
  · rw [E.T.lead_of_ne h,E.metric,green_of_ne E w h]
def chordLift (x y) :=
  E.T.lead (x+y)*E.T.lead (x-y)/(E.T.lead x^2*E.T.lead y^2)
def chord (P Q:Pt):ℂ:=chordLift E P.up Q.up
@[simp] lemma chord_ne (P Q):chord E P Q≠0:=by simp [chord,chordLift]
private lemma chordMatch (g:AutC) (x y:E.Match g) :
    g (chordLift E (E.first x) (E.first y))=chordLift E (E.second x) (E.second y):=by
  unfold chordLift
  simp only [← map_add, ← map_sub,map_div₀,map_mul,map_pow,E.lead_ratio]
  rw [mul_mul_mul_comm,E.ratio_parallelogram]
  field_simp [E.ratio_ne] <;> ring
lemma chord_pr (x y) :
    chord E (pr x) (pr y) =
      E.T.lead (x+y)*E.T.lead (x-y)/(E.T.lead x^2*E.T.lead y^2) :=
  chordMatch E 1 ⟨((pr x).up,x),(E.auto_one _).trans (pr_up _)⟩
    ⟨((pr y).up,y),(E.auto_one _).trans (pr_up _)⟩
lemma map_chord (g:AutC) (P Q) :
    g (chord E P Q)=chord E (E.auto g P) (E.auto g Q):=by
  refine chordMatch E g ⟨(P.up,(E.auto g P).up),?_⟩ ⟨(Q.up,(E.auto g Q).up),?_⟩ <;>
    change E.auto g (pr _)=pr _ <;> simp
lemma chord_mem {K:Amb} {P Q} (hp:P∈Defined E K) (hq:Q∈Defined E K) :
    chord E P Q∈K :=
  mem_iff_fixed.mpr fun g hg=>by rw [map_chord,hp g hg,hq g hg]
lemma green_chord (P Q) :
    green E w (P+Q)*green E w (P-Q) =
    w.v (chord E P Q)*green E w P^2*green E w Q^2:=by
  obtain ⟨x,rfl⟩:=pr_surjective P
  obtain ⟨y,rfl⟩:=pr_surjective Q
  simp only [chord_pr,map_div₀,map_mul,map_pow,v_lead,map_add,map_sub]
  have hx:=green_pos E w (pr x)
  have hy:=green_pos E w (pr y)
  have h:exp (E.logN w (pr x+pr y))*exp (E.logN w (pr x-pr y)) =
      exp (E.logN w (pr x))^2*exp (E.logN w (pr y))^2:=by
    rw [←exp_add,E.quadratic w (pr x) (pr y)]
    simp only [sq,←exp_add]
    congr 1
    ring
  field_simp
  linear_combination -green E w (pr x+pr y)*green E w (pr x-pr y)*h
lemma log_green_chord (P Q) :
    log (green E w (P+Q))+log (green E w (P-Q)) =
    log (w.v (chord E P Q))+2*(log (green E w P)+log (green E w Q)):=by
  have e:=green_chord E w P Q
  have hn:w.v (chord E P Q)≠0:=by
    intro hz
    rw [hz,zero_mul,zero_mul] at e
    exact (mul_pos (green_pos ..) (green_pos ..)).ne' e
  have a:=congrArg log e
  rw [log_mul (green_pos ..).ne' (green_pos ..).ne',
    log_mul (mul_ne_zero hn (pow_ne_zero _ (green_pos ..).ne')) (pow_ne_zero _ (green_pos ..).ne'),
    log_mul hn (pow_ne_zero _ (green_pos ..).ne'),log_pow,log_pow] at a
  push_cast at a
  linarith
lemma green_xy (P) :
    let z:=green E w P^2*max 1 (w.v (E.T.x P))
    z≤E.slack w∧1≤E.slack w*z:=by
  rcases eq_or_ne P 0 with rfl|h
  · simpa using E.one_le_slack w
  · rw [green_of_ne E w h];exact E.delta_x w h
lemma nonpos_of_quadratic {A:Type*} [AddCommGroup A] {f:A→ℝ}
    (hq:Quadratic f) {c:ℝ} (h:∀ x,f x≤c) (x:A):f x≤0:=by
  by_contra! e
  obtain ⟨n,hn⟩:=exists_nat_gt (c/f x)
  have hn2:(n:ℝ)≤n^2:=by exact_mod_cast Nat.le_self_pow (by decide:2≠0) n
  exact ((div_lt_iff₀ e).mp (hn.trans_le hn2)).not_ge
    (by rw [← hq.nsmul];exact h _)
variable {E w}
lemma green_transport {w':World} {g:AutC} {K:Amb}
    (h:∀ x∈K,w'.v (g x)=w.v x) {P} (hp:P∈Defined E K) :
    green E w' (E.auto g P)=green E w P:=by
  let f (x:Defined E K):=log (green E w' (E.auto g x)) - log (green E w x)
  have hq:Quadratic f:=by
    intro x y
    have ht:=log_green_chord E w' (E.auto g x) (E.auto g y)
    rw [← map_chord,h _ (chord_mem E x.property y.property)] at ht
    simp only [f,AddSubgroup.coe_add,AddSubgroupClass.coe_sub,map_add,map_sub]
    linarith [log_green_chord E w x y]
  let c:=log (E.slack w')+log (E.slack w)
  have bd (x:Defined E K):f x≤c ∧ - f x≤c:=by
    have ht:=green_xy E w' (E.auto g x)
    rw [E.auto_x,h _ (mem_defined.mp x.property).1] at ht
    dsimp [f,c]
    have cmp {a b c:ℝ} (ha:0<a) (hb:0<b) (hc:0<c)
        (hs:a^2*c≤b∧1≤b*(a^2*c)) :
        2*log a+log c≤log b∧0≤log b+(2*log a+log c):=by
      have h₁:=log_le_log (mul_pos (pow_pos ha _) hc) hs.1
      have h₂:=log_le_log zero_lt_one hs.2
      rw [log_mul (pow_pos ha _).ne' hc.ne',log_pow] at h₁
      rw [log_one,log_mul hb.ne' (mul_pos (pow_pos ha _) hc).ne',
        log_mul (pow_pos ha _).ne' hc.ne',log_pow] at h₂
      push_cast at h₁ h₂
      exact ⟨h₁,h₂⟩
    have hm:0 < max 1 (w.v (E.T.x x)):=zero_lt_one.trans_le (le_max_left _ _)
    have u:=cmp (green_pos ..) (zero_lt_one.trans_le (E.one_le_slack w')) hm ht
    have v:=cmp (green_pos ..) (zero_lt_one.trans_le (E.one_le_slack w)) hm (green_xy E w x)
    constructor <;> linarith [u.1,u.2,v.1,v.2]
  have hq':Quadratic (fun x => - f x):=fun x y=>by linarith [hq x y]
  have h₁:=nonpos_of_quadratic hq (fun x=>(bd x).1) ⟨P,hp⟩
  have h₂:=nonpos_of_quadratic hq' (fun x=>(bd x).2) ⟨P,hp⟩
  dsimp [f] at h₁ h₂
  apply (log_injOn_pos (green_pos ..) (green_pos ..))
  change log (green E w' (E.auto g P)) - log (green E w P)≤0 at h₁
  change -(log (green E w' (E.auto g P)) - log (green E w P))≤0 at h₂
  exact le_antisymm (sub_nonpos.mp h₁) (sub_nonneg.mp (neg_nonpos.mp h₂))
lemma green_wact (E:Geo) (w g P) :
    green E (wact w g) P=green E w (E.auto g P) :=
  (green_transport (K:=⊤) (fun _ _=>(v_wact ..).symm)
    (mem_defined.mpr ⟨trivial,trivial⟩)).symm
lemma over_green {K:Amb} {P} (hp:P∈Defined E K) :
    Over K (fun w=>green E w P) :=
  over_iff.mpr (fun w g hg=>by rw [green_wact,hp g hg])
lemma green_congr {w':World} {K:Amb} (h:∀ x∈K,w.v x=w'.v x)
    {P} (hp:P∈Defined E K) :
    green E w P=green E w' P:=by
  simpa using green_transport (g:=1) h hp
lemma rho_fin_transport {w':World} [Mist.Ultra w'.v] [Mist.Ultra w.v] (g:AutC)
    (P) (h:w'.v (g (E.T.x P))=w.v (E.T.x P)) :
    E.rho w' (E.auto g P)=E.rho w P:=by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  have hr:=E.rho_x w' (show E.auto g P≠0 by simpa)
  rw [E.auto_x,h] at hr
  have he:=mul_right_cancel₀ (show max 1 (w.v (E.T.x P))≠0 from
    (zero_lt_one.trans_le (le_max_left _ _)).ne') (hr.trans (E.rho_x w hp).symm)
  nlinarith [E.rho_nonneg w' (E.auto g P),E.rho_nonneg w P]
lemma rho_wact (E:Geo) (w g P) :
    E.rho (wact w g) P=E.rho w (E.auto g P):=by
  cases w with
  | inf e =>
    change ‖E.auto (e*g) P‖ = _
    rw [E.auto_mul,E.rho_inf]
  | fin e =>
    exact (rho_fin_transport (w := .fin (g.trans e)) g P rfl).symm
lemma over_rho {K:Amb} {P} (hp:P∈Defined E K) :
    Over K (fun w=>E.rho w P) :=
  over_iff.mpr (fun w g hg=>by rw [rho_wact,hp g hg])
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real
lemma cofinite_good (E:Geo):∀ᶠ p in cofinite,E.Good p:=by
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
    ((Set.finite_Iic (5+(4*E.a^3+27*E.b^2).natAbs)).eventually_cofinite_notMem)] with p hp
  change ¬ p.val≤_ at hp
  exact ⟨by omega,fun h=>by have:=Int.natAbs_le_of_dvd_ne_zero h E.disc;omega⟩
lemma slack_wact (E:Geo) (w g):E.slack (wact w g)=E.slack w:=by
  cases w <;> rfl
lemma WFinite.log_slack (E:Geo):WFinite (fun w=>log (E.slack w)):=by
  refine ⟨⟨⊥, inferInstance,over_iff.mpr fun w g _=>congrArg log (slack_wact ..)⟩, ?_⟩
  filter_upwards [cofinite_good E] with p hp e
  rw [E.slack_good e hp,log_one]
variable {E:Geo} {P Q:Pt}
lemma cofinite_green (h:P∈Algebraic E) :
    ∀ᶠ p:Nat.Primes in cofinite, ∀ e:ℂ ≃+* Cp p,green E (.fin e) P=1:=by
  filter_upwards [cofinite_good E,cofinite_v_le_one (mem_defined.mp h).1] with p hp h' e
  have hx:=green_xy E (.fin e) P
  dsimp only at hx
  rw [E.slack_good e hp,max_eq_left (h' e),mul_one,one_mul] at hx
  nlinarith [hx.1,hx.2,green_pos E (.fin e) P]
lemma WFinite.log_green (h:P∈Algebraic E) :
    WFinite (fun w=>log (green E w P)):=by
  obtain ⟨K,_,hK⟩:=exists_defined h
  refine ⟨⟨K,inferInstance,fun _ _ h=>congrArg log (over_green hK h)⟩, ?_⟩
  filter_upwards [cofinite_green h] with p hp e
  rw [hp e,log_one]
lemma height_parallelogram (hp:P∈Algebraic E) (hq:Q∈Algebraic E) :
    height E (P+Q)+height E (P-Q)=2*(height E P+height E Q):=by
  unfold height
  have h:=asum_congr (fun w=>log_green_chord E w P Q)
  rw [asum_add,asum_add,asum_const_mul,asum_add,asum_log_v (chord_mem E hp hq)] at h
  linarith
lemma quadratic_height (E:Geo):Quadratic (fun P:Algebraic E=>height E P) :=
  fun x y=>height_parallelogram x.property y.property
lemma height_nonneg (hp:P∈Algebraic E):0≤height E P:=by
  have hq:Quadratic (fun P:Algebraic E => -height E P) :=
    fun x y=>by linarith [quadratic_height E x y]
  apply neg_nonpos.mp
  exact nonpos_of_quadratic hq (fun x=>by
    rw [height,neg_neg]
    exact asum_mono (.log_green x.property) (.log_slack E) fun _ =>
      log_le_log (green_pos ..) (green_le ..)) ⟨P,hp⟩
@[simp] lemma height_zero (E:Geo):height E 0=0:=(quadratic_height E).zero
@[simp] lemma height_neg (E:Geo) (P):height E (-P)=height E P:=by
  simp [height]
lemma height_nsmul (n:ℕ) (hp:P∈Algebraic E) :
    height E (n•P)=n^2*height E P :=
  (quadratic_height E).nsmul n ⟨P,hp⟩
lemma height_zsmul (n:ℤ) (hp:P∈Algebraic E) :
    height E (n•P)=n^2*height E P :=
  (quadratic_height E).zsmul n ⟨P,hp⟩
lemma height_auto (g:AutC) (hp:P∈Algebraic E) :
    height E (E.auto g P)=height E P:=by
  unfold height
  simp_rw [← green_wact]
  rw [asum_wact (.log_green hp) g]
lemma algebraic_of_tors (E:Geo) (hp:IsOfFinAddOrder P):P∈Algebraic E:=by
  obtain ⟨n,hn,h⟩:=isOfFinAddOrder_iff_nsmul_eq_zero.mp hp
  have:NeZero n:=⟨hn.ne'⟩
  exact grid_algebraic E n h
lemma height_add_grid {n} [NeZero n] (hp:P∈Algebraic E) (hq:Q∈grid n) :
    height E (P+Q)=height E P:=by
  have:=Nat.pos_of_neZero n
  apply mul_left_cancel₀ (show (n:ℝ)^2≠0 by positivity)
  rw [← height_nsmul n ((Algebraic E).add_mem hp (grid_algebraic E n hq)),
    ← height_nsmul n hp,smul_add,mem_grid.mp hq,add_zero]
lemma height_add_tors (hp:P∈Algebraic E) (hq:IsOfFinAddOrder Q) :
    height E (P+Q)=height E P:=by
  obtain ⟨n,hn,h⟩:=isOfFinAddOrder_iff_nsmul_eq_zero.mp hq
  have:NeZero n:=⟨hn.ne'⟩
  exact height_add_grid hp (mem_grid.mpr h)
lemma height_grid (E:Geo) {n} [NeZero n] (hp:P∈grid n) :
    height E P=0:=by simpa using height_add_grid (Algebraic E).zero_mem hp
lemma height_tors (E:Geo) (hp:IsOfFinAddOrder P) :
    height E P=0:=by simpa using height_add_tors (Algebraic E).zero_mem hp
lemma quadratic_cauchy {A:Type*} [AddCommGroup A] {f:A→ℝ}
    (h:Quadratic f) (hn:∀ x,0≤f x) (x y) :
    h.diff x y^2≤4*f x*f y:=by
  apply sub_nonpos.mp
  apply discrim_le_zero
  intro z
  refine Rat.denseRange_cast.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro q
  have eq:=h.diff_apply (q.num•x) (q.den•y)
  rw [map_nsmul,h.symm,map_zsmul,h.symm y x,h.zsmul,h.nsmul,zsmul_eq_mul,nsmul_eq_mul] at eq
  rw [Rat.cast_def]
  have:=q.den_pos
  field_simp
  linarith [hn (q.num•x+q.den•y)]
lemma sqrt_height_add (hp:P∈Algebraic E) (hq:Q∈Algebraic E) :
    √(height E (P+Q)) ≤ √(height E P) + √(height E Q):=by
  have h:height E (P+Q) - height E P - height E Q ≤
      2 * √(height E P) * √(height E Q):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (height_nonneg hp),sq_sqrt (height_nonneg hq),show (2:ℝ)^2=4 by norm_num]
    exact quadratic_cauchy (quadratic_height E) (fun x=>height_nonneg x.property) ⟨P,hp⟩ ⟨Q,hq⟩
  rw [sqrt_le_iff]
  constructor
  · positivity
  · rw [add_sq,sq_sqrt (height_nonneg hp),sq_sqrt (height_nonneg hq)]
    linarith
lemma height_add_le (hp:P∈Algebraic E) (hq:Q∈Algebraic E) :
    height E (P+Q)≤2*(height E P+height E Q):=by
  linarith [height_parallelogram hp hq,height_nonneg ((Algebraic E).sub_mem hp hq)]
lemma height_sub_le (hp:P∈Algebraic E) (hq:Q∈Algebraic E) :
    height E (P-Q)≤2*(height E P+height E Q):=by
  simpa [sub_eq_add_neg] using height_add_le hp ((Algebraic E).neg_mem hq)
lemma sqrt_height_sum {ι:Type*} {f:ι→Pt} {s:Finset ι}
    (h:∀ i∈s,f i∈Algebraic E) :
    √(height E (∑ i∈s,f i)) ≤ ∑ i∈s, √(height E (f i)):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    obtain ⟨h1,h2⟩:=h
    exact (sqrt_height_add h1 ((Algebraic E).sum_mem h2)).trans (by gcongr;exact ih h2)
lemma height_sum_le {ι:Type*} {f:ι→Pt} {s:Finset ι}
    (h:∀ i∈s,f i∈Algebraic E) :
    height E (∑ i∈s,f i) ≤ s.card * ∑ i∈s,height E (f i):=by
  rw [← sq_sqrt (height_nonneg ((Algebraic E).sum_mem h))]
  refine (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_height_sum h) 2).trans ?_
  have eq : ∑ i∈s, √(height E (f i))^2 = ∑ i∈s,height E (f i) :=
    Finset.sum_congr rfl (fun i hi=>sq_sqrt (height_nonneg (h i hi)))
  simpa [eq] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _=>(1:ℝ))
    (fun i => √(height E (f i)))
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Real Module IntermediateField
variable {K L:Amb} {p:Nat.Primes}
end OAI.NumberTheory.RFS
namespace OAI.NumberTheory.ShaFiniteness
variable {K L:Amb}
lemma Fixes.mono {g:AutC} (h:Fixes g L) (e:K≤L):Fixes g K:=OAI.NumberTheory.RFS.Fixes.mono h e
lemma Fixes.inv {g:AutC} (h:Fixes g K):Fixes g⁻¹ K:=OAI.NumberTheory.RFS.Fixes.inv h
lemma Fixes.sup {g:AutC} (h:Fixes g K) (j:Fixes g L):Fixes g (K⊔L):=OAI.NumberTheory.RFS.Fixes.sup h j
end OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Real Module IntermediateField
variable {K L:Amb} {p:Nat.Primes}
def ur (e:Pad p):Amb :=
  padQ e⊔adjoin ℚ {x | ∃ m:ℕ, ¬ p.val ∣ m∧x^m=1}
def inertia (e:Pad p):Subgroup AutC :=
  fixer (ur e)
lemma fixes_padQ_of_inertia {e:Pad p} {g:AutC} (h:g∈inertia e) :
    Fixes g (padQ e) :=
  (show Fixes g (ur e) from h).mono le_sup_left
class Pads:Prop where
  uniformizer (K:Amb) [NumberField K] {p:Nat.Primes} (e:Pad p) :
    ∃ x:K,0 < ‖e x‖ ∧ ‖e x‖ < 1 ∧ ∀ y:K, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖
  residue {p:Nat.Primes} {e:Pad p} {g:AutC} (h:g∈inertia e)
      {x:ℂ} (hx:x∈padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1
  localDiff_nonneg (K:Amb) [NumberField K] {p:Nat.Primes} (e:Pad p):0≤localDiff K e
  localDiff_le {K L:Amb} [NumberField K] [NumberField L] {p:Nat.Primes} {e:Pad p}
      (h:∀ g∈inertia e,Fixes g K→Fixes g L) :
    localDiff L e≤localDiff K e
  localDiff_eq {K:Amb} [NumberField K] {p:Nat.Primes} {e:Pad p} :
    localDiff K e=0 ↔ ∀ g∈inertia e,Fixes g K
  localDiff_sup (K L:Amb) [NumberField K] [NumberField L] {p:Nat.Primes} (e:Pad p) :
    localDiff (K⊔L) e≤localDiff K e+localDiff L e
  localDiff_extension {K L:Amb} [NumberField K] [NumberField L]
      {p:Nat.Primes} (e:Pad p) (h:K≤L)
      {d:ℕ} (hd:finrank ℚ L≤d*finrank ℚ K) :
    localDiff L e≤localDiff K e+log p.val+log d
  localDiff_map (K:Amb) [NumberField K] (g:AutC) {p:Nat.Primes} (e:Pad p) :
    localDiff (K.map g.toRingHom.toRatAlgHom) e=localDiff K (g.trans e)
  localDiff_galois (K:Amb) [NumberField K] [IsGalois ℚ K] {p:Nat.Primes} (e:Pad p) :
    localDiff K e=diffLog K p
  unram_iff {K:Amb} [NumberField K] {p:Nat.Primes} :
    Unram K p ↔ ∀ e:Pad p,localDiff K e=0
  rdLog_sup (K L:Amb) [NumberField K] [NumberField L] :
    rdLog ↥(K⊔L)≤rdLog K+rdLog L
  rdLog_le {K L:Amb} [NumberField K] [NumberField L]
      (S:Finset Nat.Primes) (c:Nat.Primes→ℝ)
      (hin:∀ p∈S, ∀ e:Pad p,localDiff L e≤localDiff K e+c p)
      (hout:∀ p∉S, ∀ e:Pad p,localDiff L e≤localDiff K e) :
    rdLog L≤rdLog K + ∑ p∈S,c p
  rdLog_map (K:Amb) [NumberField K] (g:AutC) :
    rdLog (K.map g.toRingHom.toRatAlgHom)=rdLog K
namespace Pads
variable [Pads] [NumberField K] [NumberField L]
lemma localDiff_mono (h:L≤K) (e:Pad p):localDiff L e≤localDiff K e :=
  localDiff_le fun _ _ hg=>hg.mono h
lemma localDiff_local {e:Pad p} (h:L≤K⊔padQ e):localDiff L e≤localDiff K e :=
  localDiff_le fun _ hI hg=>(hg.sup (fixes_padQ_of_inertia hI)).mono h
lemma unram_iff_inertia:Unram K p ↔ ∀ e:Pad p, ∀ g∈inertia e,Fixes g K:=by
  simp only [unram_iff,localDiff_eq]
lemma unram_le (h:∀ e:Pad p,localDiff L e≤localDiff K e) (hu:Unram K p) :
    Unram L p :=
  unram_iff.mpr fun e=>((h e).trans_eq (unram_iff.mp hu e)).antisymm (localDiff_nonneg _ _)
lemma unram_mono (h:L≤K):Unram K p→Unram L p :=
  unram_le (localDiff_mono h)
lemma unram_sup (hK:Unram K p) (hL:Unram L p):Unram ↥(K⊔L) p :=
  unram_iff_inertia.mpr fun e g hg =>
    (unram_iff_inertia.mp hK e g hg).sup (unram_iff_inertia.mp hL e g hg)
lemma unram_map (g:AutC) (hK:Unram K p):Unram (K.map g.toRingHom.toRatAlgHom) p :=
  unram_iff.mpr fun _=>(localDiff_map ..).trans (unram_iff.mp hK _)
lemma localDiff_bot (e:Pad p):localDiff ⊥ e=0 :=
  localDiff_eq.mpr fun _ _=>fixes_bot _
lemma localDiff_bound (K:Amb) [NumberField K] (e:Pad p) :
    localDiff K e≤log p.val+log (finrank ℚ K):=by
  simpa [localDiff_bot] using localDiff_extension e (bot_le (a:=K))
    (d:=finrank ℚ K) (Nat.le_mul_of_pos_right _ finrank_pos)
end Pads
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open IntermediateField
def hull (K:Amb):Amb:=normalClosure ℚ K ℂ
lemma le_hull (K:Amb):K≤hull K:=le_normalClosure _
variable (K:Amb) [NumberField K]
instance:NumberField (hull K):=by
  unfold hull
  exact NumberField.of_module_finite ℚ _
instance:IsGalois ℚ (hull K):=by
  have hn:IsNormalClosure ℚ K (hull K) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure fun _=>IsAlgClosed.splits _
  have:Normal ℚ (hull K):=hn.normal
  exact .mk
lemma hull_le {L:Amb} :
    hull K≤L ↔ ∀ g:AutC, ∀ x∈K,g x∈L:=by
  rw [hull,normalClosure_le_iff]
  refine ⟨fun h g x hx=>h (embC K g) ⟨⟨x,hx⟩,rfl⟩,fun h j => ?_⟩
  obtain ⟨g,rfl⟩:=embC_surjective K j
  rintro _ ⟨x,rfl⟩
  exact h g _ x.property
lemma fixes_hull {g:AutC} :
    Fixes g (hull K) ↔ ∀ h:AutC, ∀ x∈K,g (h x)=h x:=by
  simp [fixes_iff_le,hull_le,mem_invariants]
lemma isGalois_of_stable (h:∀ g:AutC, ∀ x∈K,g x∈K):IsGalois ℚ K:=by
  rw [show K=hull K from (le_hull _).antisymm ((hull_le _).mpr h)]
  infer_instance
lemma isGalois_of_conj (h:∀ g f:AutC,Fixes f K→Fixes (g⁻¹*f*g) K) :
    IsGalois ℚ K:=by
  apply isGalois_of_stable
  intro g x hx
  apply mem_iff_fixed.mpr
  intro f hf
  exact (g.apply_symm_apply (f (g x))).symm.trans (congrArg g (h g f hf x hx))
omit [NumberField K] in
lemma map_mem_galois [IsGalois ℚ K] (g:AutC) {x} (hx:x∈K):g x∈K:=by
  have:Normal ℚ K:=inferInstance
  rw [← @AlgHom.fieldRange_of_normal _ _ _ _ _ K this (embC K g)]
  exact ⟨⟨x,hx⟩,rfl⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits.EC Module IntermediateField
def gridField (E:Geo) (m:ℕ):Amb :=
  adjoin ℚ (E.T.x '' grid m ∪ E.T.y '' grid m)
variable {E:Geo} {K:Amb} {m n:ℕ}
lemma gridField_le:gridField E m≤K↔grid m≤Defined E K:=by
  rw [gridField,adjoin_le_iff,Set.union_subset_iff,
    Set.image_subset_iff,Set.image_subset_iff]
  simp [Set.subset_def,SetLike.le_def,mem_defined,forall_and]
lemma grid_defined (E:Geo) (m:ℕ):grid m≤Defined E (gridField E m) :=
  gridField_le.mp le_rfl
lemma gridField_mono (h:m ∣ n):gridField E m≤gridField E n :=
  gridField_le.mpr ((grid_mono h).trans (grid_defined _ _))
lemma fixes_gridField {g}:Fixes g (gridField E m) ↔ ∀ P∈grid m,E.auto g P=P:=by
  refine ⟨fun h P hp=>grid_defined E m hp g h,fun h => ?_⟩
  rw [gridField,fixes_adjoin]
  rintro _ (⟨P,hp,rfl⟩ | ⟨P,hp,rfl⟩)
  · rw [← E.auto_x,h _ hp]
  · rw [← E.auto_y,h _ hp]
variable (E m) [NeZero m]
instance:NumberField (gridField E m):=by
  have hf:(grid m:Set Pt).Finite:=inferInstanceAs (Finite (Grid m))
  refine numberField_adjoin ((hf.image _).union (hf.image _)) ?_
  rintro _ (⟨P,hp,rfl⟩ | ⟨P,hp,rfl⟩)
  · exact (mem_defined.mp (grid_algebraic E m hp)).1
  · exact (mem_defined.mp (grid_algebraic E m hp)).2
open Matrix
lemma finrank_gridField_dvd :
    finrank ℚ (gridField E m) ∣ Nat.card (GL (Fin 2) (ZMod m)):=by
  let V:=Fin 2→ZMod m
  let e:V ≃+ Grid m :=
    (LinearEquiv.finTwoArrow (ZMod m) (ZMod m)).toAddEquiv.trans Grid.ofPair
  let a (g:AutC):Grid m ≃+ Grid m :=
    { (E.auto g).toEquiv.subtypeEquiv (fun _=>(E.auto_grid g).symm) with
      map_add':=fun x y=>Subtype.ext (map_add (E.auto g) x.val y.val) }
  let f (g:AutC):V ≃+ V:=e.trans ((a g).trans e.symm)
  let F (g:AutC):V ≃ₗ[ZMod m] V:={ f g with map_smul':=ZMod.map_smul (f g) }
  have hF (g x):(e (F g x)).val=E.auto g (e x) :=
    congrArg Subtype.val (e.apply_symm_apply (a g (e x)))
  let ρ:=MonoidHom.mk' F (by
    intro g h
    apply LinearEquiv.ext
    intro x
    refine e.injective (Subtype.ext ?_)
    change (e (F (g*h) x)).val=(e (F g (F h x))).val
    rw [hF,hF,hF,E.auto_mul])
  have ker:ρ.ker=fixer (gridField E m):=by
    ext g
    rw [MonoidHom.mem_ker,mem_fixer,fixes_gridField]
    change F g=1↔_
    constructor
    · intro h P hp
      simpa [h] using (hF g (e.symm ⟨P,hp⟩)).symm
    · intro h
      apply LinearEquiv.ext
      intro x
      exact e.injective (Subtype.ext ((hF g x).trans (h _ (e x).property)))
  let b:GL (Fin 2) (ZMod m) ≃* (V ≃ₗ[ZMod m] V) :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  rw [← index_fixer, ← ker,Subgroup.index_ker,Nat.card_congr b.toEquiv]
  exact ρ.range.card_subgroup_dvd_card
lemma finrank_gridField_le:finrank ℚ (gridField E m) ≤ m^4:=by
  apply (Nat.le_of_dvd Nat.card_pos (finrank_gridField_dvd E m)).trans
  apply (Nat.card_le_card_of_injective _ Units.val_injective).trans
  change Nat.card (Fin 2→Fin 2→ZMod m)≤_
  simp [Nat.card_eq_fintype_card, ← pow_mul,ZMod.card]
instance:IsGalois ℚ (gridField E m):=by
  apply isGalois_of_conj
  intro g f hf
  apply fixes_gridField.mpr
  intro P hp
  rw [E.auto_mul,E.auto_mul,
    fixes_gridField.mp hf _ ((E.auto_grid g).mpr hp),E.auto_inv,AddEquiv.symm_apply_apply]
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
variable {G:Scale}
variable {I J K:Obj.{0}} {n:(fixed ℕ)}
abbrev Deck (n:(fixed ℕ)) (J:Obj.{0}):=(Arr (HFin n) J)
namespace Deck
open Classical
def write (x:Deck n J) (t:(fixed ℕ)) (j:J):Deck n J :=
  (Prog.read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×ℕ)×Type)×ℕ)×ρ.1.2)×(Fin ρ.1.1.1.2→ρ.1.1.2)) (fun ρ=>Fin ρ.1.1.1.1.2→ρ.1.1.1.2) (fun ρ i=>if ↑i=ρ.1.1.2 then ρ.1.2 else ρ.2 i) (push _ (fun ρ=>Fin ρ.1.1.1.2→ρ.1.1.2) _ (push _ (fun ρ=>ρ.1.2) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (J)) (t)) (j)) (x)) _ (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (J) (zs (Type)) (fun w3 w4=>(zd (j) w4 (fun w5 w6 w7=>(zx (n) (zs (ℕ)) (fun w8 w9=>(zd (x) (rep_arr (rep_hfin w9) (w4.reidx w5)) (fun w10 w11 w12=>(zb (zg (zm (zm (zm (zm (zm zk (w9.reidx w10)) ((w4.reidx w5).reidx w10)) ((w2.reidx w5).reidx w10)) (w7.reidx w10)) w12) (rep_arr (rep_hfin (w9.reidx w10)) ((w4.reidx w5).reidx w10)))))))))))))))))
def cap (j₀:J) (x:Deck n J) (t:(fixed ℕ)):Deck n J :=
  (Prog.read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×ℕ)×Type)×ℕ)×(Fin ρ.1.1.2→ρ.1.2))×ρ.1.1.2) (fun ρ=>Fin ρ.1.1.1.1.2→ρ.1.1.1.2) (fun ρ i=>if ↑i<ρ.1.1.2 then ρ.1.2 i else ρ.2) (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>Fin ρ.1.1.2→ρ.1.2) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (J)) (t)) (x)) (j₀)) _ (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zx (J) (zs (Type)) (fun w5 w6=>(zd (x) (rep_arr (rep_hfin w4) w6) (fun w7 w8 w9=>(zd (j₀) (w6.reidx w7) (fun w10 w11 w12=>(zb (zg (zm (zm (zm (zm (zm zk ((w4.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10)) ((w2.reidx w7).reidx w10)) (w9.reidx w10)) w12) (rep_arr (rep_hfin ((w4.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10)))))))))))))))))
def get (j₀:J) (x:Deck n J) (t:(fixed ℕ)):J :=
  (Prog.read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×ℕ)×ℕ)×(Fin ρ.2→ρ.1.1.2))×ρ.1.1.1.2) (fun ρ=>ρ.1.1.1.1.2) (fun ρ=>if h:ρ.1.1.1.2<ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2,h⟩ else ρ.2) (push _ (fun ρ=>ρ.1.1.1.2) _ (push _ (fun ρ=>Fin ρ.2→ρ.1.1.2) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ Prog.empty (J)) (t)) (n)) (x)) (j₀)) _ (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zx (J) (zs (Type)) (fun w5 w6=>(zd (x) (rep_arr (rep_hfin w4) w6) (fun w7 w8 w9=>(zd (j₀) (w6.reidx w7) (fun w10 w11 w12=>(zb (zg (zm (zm (zm (zm (zm zk ((w6.reidx w7).reidx w10)) ((w2.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10)) (w9.reidx w10)) w12) ((w6.reidx w7).reidx w10))))))))))))))))
lemma rep_write {p:NSA.ShelfModel.Stage} {i:Sample→Type} {m:Sample→ℕ}
    {at':Sample→ℕ} {j:J} {t:Hy ℕ} {x:Deck n J}
    {aj:∀ r,i r} {ax:∀ r,Fin (m r)→i r}
    (hn:Rep p n m) (hJ:Rep p J i) (ht:Rep p t at') (hj:Rep p j aj) (hx:Rep p x ax) :
    Rep p (write x t j) (fun r k=>if k.val=at' r then aj r else ax r k):=by
  exact zr (zm (zm (zm (zm (zm zk hn) hJ) ht) hj) hx)
lemma rep_cap {p:NSA.ShelfModel.Stage} {i:Sample→Type} {m:Sample→ℕ}
    {at':Sample→ℕ} {j:J} {t:Hy ℕ} {x:Deck n J}
    {aj:∀ r,i r} {ax:∀ r,Fin (m r)→i r}
    (hn:Rep p n m) (hJ:Rep p J i) (ht:Rep p t at') (hx:Rep p x ax) (hj:Rep p j aj) :
    Rep p (cap j x t) (fun r k=>if k.val<at' r then ax r k else aj r):=by
  exact zr (zm (zm (zm (zm (zm zk hn) hJ) ht) hx) hj)
lemma rep_get {p:NSA.ShelfModel.Stage} {i:Sample→Type} {m:Sample→ℕ}
    {at':Sample→ℕ} {j:J} {t:Hy ℕ} {x:Deck n J}
    {aj:∀ r,i r} {ax:∀ r,Fin (m r)→i r}
    (hJ:Rep p J i) (ht:Rep p t at') (hn:Rep p n m) (hx:Rep p x ax) (hj:Rep p j aj) :
    Rep p (get j x t) (fun r=>if h:at' r < m r then ax r ⟨at' r,h⟩ else aj r):=by
  exact zr (zm (zm (zm (zm (zm zk hJ) ht) hn) hx) hj)
@[simp] theorem cap_write (j₀:J) (x:Deck n J) (t:(fixed ℕ)) (j:J) :
    cap j₀ (write x t j) t=cap j₀ x t:=by
  (suffices q7:∀ {n:ℕ} {J:Type} (t:ℕ) (j:J) (x:Fin n→J) (j₀:J),(fun (i:Fin n)=>if ↑i<t then (fun (i:Fin n)=>if ↑i=t then j else x i) i else j₀)=fun (i:Fin n)=>if ↑i<t then x i else j₀ by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (J) (zs (Type)) (fun w3 w4=>(zx (t) (zs (ℕ)) (fun w5 w6=>(zd (j) w4 (fun w7 w8 w9=>(zd (x) (rep_arr (rep_hfin (w2.reidx w7)) (w4.reidx w7)) (fun w10 w11 w12=>(zd (j₀) ((w4.reidx w7).reidx w10) (fun w13 w14 w15=>(zb (zf (ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w7).reidx w10).reidx w13)) (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w7).reidx w10).reidx w13)) (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13)) (w12.reidx w13)))) w15)) (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w7).reidx w10).reidx w13)) (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) (w12.reidx w13)) w15))) (fun w16=>(@q7 ((fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>w8 (w10.run i)) (w13.run w16)) (w11 (w13.run w16)) (w14 w16))))))))))))))))))));intro n J t j x j₀;funext i;grind
@[simp] theorem get_write (j₀:J) (x:Deck n J) {t:(fixed ℕ)} (h:t<n) (j:J) :
    get j₀ (write x t j) t=j:=by (suffices q7:∀ {t n:ℕ},t<n → ∀ {J:Type} (j:J) (x:Fin n→J) (j₀:J),(if h:t<n then (fun (i:Fin n)=>if ↑i=t then j else x i) ⟨t,h⟩ else j₀)=j by exact (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (h) (plt w2 w4) (fun w5 w6=>(zx (J) (zs (Type)) (fun w7 w8=>(zd (j) w8 (fun w9 w10 w11=>(zd (x) (rep_arr (rep_hfin ((w4.reidx w5).reidx w9)) (w8.reidx w9)) (fun w12 w13 w14=>(zd (j₀) ((w8.reidx w9).reidx w12) (fun w15 w16 w17=>(zb (zf (ze (rep_get (((w8.reidx w9).reidx w12).reidx w15) ((((w2.reidx w5).reidx w9).reidx w12).reidx w15) ((((w4.reidx w5).reidx w9).reidx w12).reidx w15) (rep_write ((((w4.reidx w5).reidx w9).reidx w12).reidx w15) (((w8.reidx w9).reidx w12).reidx w15) ((((w2.reidx w5).reidx w9).reidx w12).reidx w15) ((w11.reidx w12).reidx w15) (w14.reidx w15)) w17) ((w11.reidx w12).reidx w15)) (fun w18=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w5.run i)) (w9.run i)) (w12.run i)) (w15.run w18)) ((fun i=>(fun i=>(fun i=>w3 (w5.run i)) (w9.run i)) (w12.run i)) (w15.run w18)) ((fun i=>(fun i=>w6 (w9.run i)) (w12.run i)) (w15.run w18)) ((fun i=>(fun i=>w7 (w9.run i)) (w12.run i)) (w15.run w18)) ((fun i=>w10 (w12.run i)) (w15.run w18)) (w13 (w15.run w18)) (w16 w18))))))))))))))))))))));intro t n h J j x j₀;simp [h]
lemma write_get (j₀:J) (x:Deck n J) (t:(fixed ℕ)) :
    write x t (get j₀ x t)=x:=by (suffices q7:∀ {n:ℕ} {J:Type} (t:ℕ) (x:Fin n→J) (j₀:J),(fun (i:Fin n)=>if ↑i=t then if h:t<n then x ⟨t,h⟩ else j₀ else x i)=x by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (J) (zs (Type)) (fun w3 w4=>(zx (t) (zs (ℕ)) (fun w5 w6=>(zd (x) (rep_arr (rep_hfin w2) w4) (fun w7 w8 w9=>(zd (j₀) (w4.reidx w7) (fun w10 w11 w12=>(zb (zf (ze (by exact zr (zm (zm (zm (zm (zm zk ((w2.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10)) (by exact zr (zm (zm (zm (zm (zm zk ((w4.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10)) ((w2.reidx w7).reidx w10)) (w9.reidx w10)) w12))) (w9.reidx w10))) (w9.reidx w10)) (fun w13=>(@q7 ((fun i=>w1 (w7.run i)) (w10.run w13)) ((fun i=>w3 (w7.run i)) (w10.run w13)) ((fun i=>w5 (w7.run i)) (w10.run w13)) (w8 (w10.run w13)) (w11 w13))))))))))))))))));intro n J t x j₀;funext i;grind
lemma cap_cap (j₀:J) (x:Deck n J) {t s:(fixed ℕ)} (h:t ≤ s) :
    cap j₀ (cap j₀ x s) t=cap j₀ x t:=by
  (suffices q7:∀ {t s:ℕ},t ≤ s → ∀ {n:ℕ} {J:Type} (x:Fin n→J) (j₀:J),(fun (i:Fin n)=>if ↑i<t then (fun (i:Fin n)=>if ↑i<s then x i else j₀) i else j₀)=fun (i:Fin n)=>if ↑i<t then x i else j₀ by exact (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (s) (zs (ℕ)) (fun w3 w4=>(zp (h) (ple w2 w4) (fun w5 w6=>(zx (n) (zs (ℕ)) (fun w7 w8=>(zx (J) (zs (Type)) (fun w9 w10=>(zd (x) (rep_arr (rep_hfin w8) w10) (fun w11 w12 w13=>(zd (j₀) (w10.reidx w11) (fun w14 w15 w16=>(zb (zf (ze (by exact zr (zm (zm (zm (zm (zm zk ((w8.reidx w11).reidx w14)) ((w10.reidx w11).reidx w14)) (((w2.reidx w5).reidx w11).reidx w14)) (by exact zr (zm (zm (zm (zm (zm zk ((w8.reidx w11).reidx w14)) ((w10.reidx w11).reidx w14)) (((w4.reidx w5).reidx w11).reidx w14)) (w13.reidx w14)) w16))) w16)) (by exact zr (zm (zm (zm (zm (zm zk ((w8.reidx w11).reidx w14)) ((w10.reidx w11).reidx w14)) (((w2.reidx w5).reidx w11).reidx w14)) (w13.reidx w14)) w16))) (fun w17=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w11.run i)) (w14.run w17)) ((fun i=>(fun i=>w3 (w5.run i)) (w11.run i)) (w14.run w17)) ((fun i=>w6 (w11.run i)) (w14.run w17)) ((fun i=>w7 (w11.run i)) (w14.run w17)) ((fun i=>w9 (w11.run i)) (w14.run w17)) (w12 (w14.run w17)) (w15 w17))))))))))))))))))))));intro t s h n J x j₀;funext i;grind
lemma get_cap (j₀:J) (x:Deck n J) {t s:(fixed ℕ)} (h:t<s) :
    get j₀ (cap j₀ x s) t=get j₀ x t:=by
  (suffices q7:∀ {t s:ℕ},t<s → ∀ {J:Type} {n:ℕ} (x:Fin n→J) (j₀:J),(if h:t<n then (fun (i:Fin n)=>if ↑i<s then x i else j₀) ⟨t,h⟩ else j₀)=if h:t<n then x ⟨t,h⟩ else j₀ by exact (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (s) (zs (ℕ)) (fun w3 w4=>(zp (h) (plt w2 w4) (fun w5 w6=>(zx (J) (zs (Type)) (fun w7 w8=>(zx (n) (zs (ℕ)) (fun w9 w10=>(zd (x) (rep_arr (rep_hfin w10) w8) (fun w11 w12 w13=>(zd (j₀) (w8.reidx w11) (fun w14 w15 w16=>(zb (zf (ze (rep_get ((w8.reidx w11).reidx w14) (((w2.reidx w5).reidx w11).reidx w14) ((w10.reidx w11).reidx w14) (rep_cap ((w10.reidx w11).reidx w14) ((w8.reidx w11).reidx w14) (((w4.reidx w5).reidx w11).reidx w14) (w13.reidx w14) w16) w16) (rep_get ((w8.reidx w11).reidx w14) (((w2.reidx w5).reidx w11).reidx w14) ((w10.reidx w11).reidx w14) (w13.reidx w14) w16)) (fun w17=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w11.run i)) (w14.run w17)) ((fun i=>(fun i=>w3 (w5.run i)) (w11.run i)) (w14.run w17)) ((fun i=>w6 (w11.run i)) (w14.run w17)) ((fun i=>w7 (w11.run i)) (w14.run w17)) ((fun i=>w9 (w11.run i)) (w14.run w17)) (w12 (w14.run w17)) (w15 w17))))))))))))))))))))));intro t s h J n x j₀;split_ifs <;> simp_all
lemma get_write_ne (j₀:J) (x:Deck n J) {t s:(fixed ℕ)} (h:t≠s) (j:J) :
    get j₀ (write x s j) t=get j₀ x t:=by (suffices q7:∀ {t s:ℕ}, ¬t=s → ∀ {J:Type} {n:ℕ} (j:J) (x:Fin n→J) (j₀:J),(if h:t<n then (fun (i:Fin n)=>if ↑i=s then j else x i) ⟨t,h⟩ else j₀)=if h:t<n then x ⟨t,h⟩ else j₀ by exact (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (s) (zs (ℕ)) (fun w3 w4=>(zp (h) (zn (ze w2 w4)) (fun w5 w6=>(zx (J) (zs (Type)) (fun w7 w8=>(zx (n) (zs (ℕ)) (fun w9 w10=>(zd (j) w8 (fun w11 w12 w13=>(zd (x) (rep_arr (rep_hfin (w10.reidx w11)) (w8.reidx w11)) (fun w14 w15 w16=>(zd (j₀) ((w8.reidx w11).reidx w14) (fun w17 w18 w19=>(zb (zf (ze (rep_get (((w8.reidx w11).reidx w14).reidx w17) ((((w2.reidx w5).reidx w11).reidx w14).reidx w17) (((w10.reidx w11).reidx w14).reidx w17) (rep_write (((w10.reidx w11).reidx w14).reidx w17) (((w8.reidx w11).reidx w14).reidx w17) ((((w4.reidx w5).reidx w11).reidx w14).reidx w17) ((w13.reidx w14).reidx w17) (w16.reidx w17)) w19) (rep_get (((w8.reidx w11).reidx w14).reidx w17) ((((w2.reidx w5).reidx w11).reidx w14).reidx w17) (((w10.reidx w11).reidx w14).reidx w17) (w16.reidx w17) w19)) (fun w20=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w5.run i)) (w11.run i)) (w14.run i)) (w17.run w20)) ((fun i=>(fun i=>(fun i=>w3 (w5.run i)) (w11.run i)) (w14.run i)) (w17.run w20)) ((fun i=>(fun i=>w6 (w11.run i)) (w14.run i)) (w17.run w20)) ((fun i=>(fun i=>w7 (w11.run i)) (w14.run i)) (w17.run w20)) ((fun i=>(fun i=>w9 (w11.run i)) (w14.run i)) (w17.run w20)) ((fun i=>w12 (w14.run i)) (w17.run w20)) (w15 (w17.run w20)) (w18 w20))))))))))))))))))))))));intro t s h J n j x j₀;split_ifs <;> simp_all
lemma refresh [Testable (Deck n J)] [Testable J] [Nonempty J]
    (t:(fixed ℕ)) (f:Deck n J→G.R) (lf:Legal f:=by assumption) :
    ravg f=ravg fun x=>ravg fun j=>f (write x t j):=by
  rcases lt_or_ge t n with h|h
  · let j:J:=Classical.ofNonempty
    exact ravg_refresh (fun x=>get j x t) (fun x z=>write x t z) (by
      generalize j=k
      (suffices q7:∀ (t:ℕ) {n:ℕ},t<n → ∀ {J:Type} (k:J) (i:Fin n→J) (j:J),(fun (i_1:Fin n)=>if ↑i_1=t then if h:t<n then i ⟨t,h⟩ else k else (fun (i_2:Fin n)=>if ↑i_2=t then j else i i_2) i_1)=i by exact (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (h) (plt w2 w4) (fun w5 w6=>(zx (J) (zs (Type)) (fun w7 w8=>(zd (k) w8 (fun w9 w10 w11=>(zb (zf (zl (rep_arr (rep_hfin ((w4.reidx w5).reidx w9)) (w8.reidx w9)) (fun w12 w13 w14 w15=>(zl ((w8.reidx w9).reidx w13) (fun w16 w17 w18 w19=>(ze (by exact zr (zm (zm (zm (zm (zm zk ((((w4.reidx w5).reidx w9).reidx w13).reidx w17)) (((w8.reidx w9).reidx w13).reidx w17)) ((((w2.reidx w5).reidx w9).reidx w13).reidx w17)) (by exact zr (zm (zm (zm (zm (zm zk (((w8.reidx w9).reidx w13).reidx w17)) ((((w2.reidx w5).reidx w9).reidx w13).reidx w17)) ((((w4.reidx w5).reidx w9).reidx w13).reidx w17)) (w15.reidx w17)) ((w11.reidx w13).reidx w17)))) (by exact zr (zm (zm (zm (zm (zm zk ((((w4.reidx w5).reidx w9).reidx w13).reidx w17)) (((w8.reidx w9).reidx w13).reidx w17)) ((((w2.reidx w5).reidx w9).reidx w13).reidx w17)) w19) (w15.reidx w17))))) (w15.reidx w17)))))) (fun w12=>(@q7 ((fun i=>w1 (w5.run i)) (w9.run w12)) ((fun i=>w3 (w5.run i)) (w9.run w12)) (w6 (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))))));intro t n h J k;intro x _;funext i;grind)
      (fun x=>get_write _ x h) f
      (fun _=>plot_fun fun P _ _ hx =>
        Prog.plot_read _ _ _ (Prog.plot_push _ _ (Prog.plot_push _ _ (legal_auto _ P) hx) (legal_auto j P)))
      (fun _=>plot_fun fun _ _ _ hx=>plot_fun fun P r _ hy =>
        Prog.plot_read _ _ _ (Prog.plot_push _ _ (Prog.plot_push _ _ (legal_auto _ P) hy) (hx.reindex r))) lf
  have w (x:Deck n J) j:write x t j=x:=by (suffices q7:∀ {n:ℕ} (t:ℕ),n≤t → ∀ {J:Type} (j:J) (x:Fin n→J),(fun (i:Fin n)=>if ↑i=t then j else x i)=x by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (t) (zs (ℕ)) (fun w3 w4=>(zp (h) (ple w2 w4) (fun w5 w6=>(zx (J) (zs (Type)) (fun w7 w8=>(zd (j) w8 (fun w9 w10 w11=>(zd (x) (rep_arr (rep_hfin ((w2.reidx w5).reidx w9)) (w8.reidx w9)) (fun w12 w13 w14=>(zb (zf (ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w5).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)) (((w4.reidx w5).reidx w9).reidx w12)) (w11.reidx w12)) w14)) w14) (fun w15=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w9.run i)) (w12.run w15)) ((fun i=>(fun i=>w3 (w5.run i)) (w9.run i)) (w12.run w15)) ((fun i=>w6 (w9.run i)) (w12.run w15)) ((fun i=>w7 (w9.run i)) (w12.run w15)) (w10 (w12.run w15)) (w13 w15))))))))))))))))))));intro n t h J j x;funext i;grind
  simp [w]
end Deck
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits
namespace NSA
open IPred
variable {I:Obj} {G:Scale} [G.Small I]
lemma peel_chain (w:I→(fixed ℝ)) (Y:IPred I→G.R) (r:I→G.R)
    (h:∀ i p,i∉p→(∀ j∈p,w i≤w j) →
      r i≤Y (plus i p) - Y p)
    (hw:Legal w) (hY:Legal Y) (hr:Legal r) :
    Scale.sum r≤Y fullP - Y emptyP:=by
  have:Testable I:=Scale.Small.testable G I
  obtain ⟨w,rfl⟩:=hw.internal
  have:=G.small_hFinite I
  obtain ⟨p,ir,tr,tot,ord⟩ :
      ∃ p:(Arr I (IPred I)),(∀ i,i∉p i) ∧
        (∀ i j k,i∈p j→j∈p k→i∈p k) ∧
        (∀ i j,i∉p j→j∉p i→i=j) ∧
        (∀ i, ∀ j∈p i,w i≤w j):=by
    (suffices q7:∀ {I:Type _},Finite I → ∀ (w:I→ℝ), ∃ (p:I→I→Prop),(∀ (i:I), ¬p i i)∧(∀ (i j k:I),p j i→p k j→p k i)∧(∀ (i j:I), ¬p j i → ¬p i j→i=j) ∧ ∀ (i j:I),p i j→w i≤w j by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zp (this) (zy (rep_finite w2)) (fun w3 w4=>(zd (w) (rep_arr (w2.reidx w3) (zs (ℝ))) (fun w5 w6 w7=>(zb (zf (zw (rep_arr ((w2.reidx w3).reidx w5) (rep_arr ((w2.reidx w3).reidx w5) (zs (Prop)))) (fun w8 w9 w10 w11=>(za (zl (((w2.reidx w3).reidx w5).reidx w9) (fun w12 w13 w14 w15=>(zn (rep_truth (rep_ieval ((((w2.reidx w3).reidx w5).reidx w9).reidx w13) (zs (Prop)) (rep_ieval ((((w2.reidx w3).reidx w5).reidx w9).reidx w13) (rep_arr ((((w2.reidx w3).reidx w5).reidx w9).reidx w13) (zs (Prop))) (w11.reidx w13) w15) w15))))) (za (zl (((w2.reidx w3).reidx w5).reidx w9) (fun w12 w13 w14 w15=>(zl ((((w2.reidx w3).reidx w5).reidx w9).reidx w13) (fun w16 w17 w18 w19=>(zl (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (fun w20 w21 w22 w23=>(zh (rep_truth (rep_ieval ((((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17).reidx w21) (zs (Prop)) (rep_ieval ((((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17).reidx w21) (rep_arr ((((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17).reidx w21) (zs (Prop))) (((w11.reidx w13).reidx w17).reidx w21) (w19.reidx w21)) ((w15.reidx w17).reidx w21))) (zh (rep_truth (rep_ieval ((((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17).reidx w21) (zs (Prop)) (rep_ieval ((((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17).reidx w21) (rep_arr ((((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17).reidx w21) (zs (Prop))) (((w11.reidx w13).reidx w17).reidx w21) w23) (w19.reidx w21))) (rep_truth (rep_ieval ((((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17).reidx w21) (zs (Prop)) (rep_ieval ((((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17).reidx w21) (rep_arr ((((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17).reidx w21) (zs (Prop))) (((w11.reidx w13).reidx w17).reidx w21) w23) ((w15.reidx w17).reidx w21))))))))))) (za (zl (((w2.reidx w3).reidx w5).reidx w9) (fun w12 w13 w14 w15=>(zl ((((w2.reidx w3).reidx w5).reidx w9).reidx w13) (fun w16 w17 w18 w19=>(zh (zn (rep_truth (rep_ieval (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (zs (Prop)) (rep_ieval (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (rep_arr (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (zs (Prop))) ((w11.reidx w13).reidx w17) w19) (w15.reidx w17)))) (zh (zn (rep_truth (rep_ieval (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (zs (Prop)) (rep_ieval (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (rep_arr (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (zs (Prop))) ((w11.reidx w13).reidx w17) (w15.reidx w17)) w19))) (ze (w15.reidx w17) w19))))))) (zl (((w2.reidx w3).reidx w5).reidx w9) (fun w12 w13 w14 w15=>(zl ((((w2.reidx w3).reidx w5).reidx w9).reidx w13) (fun w16 w17 w18 w19=>(zh (rep_truth (rep_ieval (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (zs (Prop)) (rep_ieval (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (rep_arr (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (zs (Prop))) ((w11.reidx w13).reidx w17) (w15.reidx w17)) w19)) (ple (rep_ieval (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (zs (ℝ)) (((w7.reidx w9).reidx w13).reidx w17) (w15.reidx w17)) (rep_ieval (((((w2.reidx w3).reidx w5).reidx w9).reidx w13).reidx w17) (zs (ℝ)) (((w7.reidx w9).reidx w13).reidx w17) w19)))))))))))) (fun w8=>(@q7 ((fun i=>w1 (w3.run i)) (w5.run w8)) (w4 (w5.run w8)) (w6 w8))))))))))))));intro I this w
    let e:=Finite.equivFin I
    refine ⟨fun i j=>w i<w j∨(w i≤w j∧e i<e j), ?_, ?_, ?_, ?_⟩
    · simp
    · grind
    · intro i j _ _
      apply e.injective;grind
    · grind
  rw [← sum_chain (fun i=>p i) ir tr tot Y (legal_ieval_const p) hY]
  exact Scale.sum_mono hr (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (hY w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4) (Plot.app (legal_ieval_const p w1) w4))))) (Plot.app (hY w1) (Plot.app (legal_ieval_const p w1) w4))))))) (fun i=>h i _ (ir i) (ord i))
end NSA
namespace HX
open NSA Obj IPred
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X:C.Obj}
  {I:NSA.Obj.{0}} [G.Small I]
namespace Obj.Sub
lemma peel (w:I→(fixed ℝ)) (U:I→X.Sub) (r:I→G.R)
    (h:∀ i, ∃ (Y:C.Obj) (f:(HX.Hom X Y)),
      (∀ j,i≠j→w i≤w j→U j≤f.ker) ∧
      r i≤(f.image (U i)).dim)
    (hw:Legal w) (hU:Legal U) (hr:Legal r) :
    Scale.sum r≤((HX.Obj.Sub.join (fun i=>U i))).dim:=by
  let J (p:IPred I):=(HX.Obj.Sub.join (fun i=>if i∈p then U i else ⊥))
  have lJ:Legal J:=by unfold J;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_join w1) (legal_auto I w1)) (plot_proof _)) (legal_auto X w1)) (plot_fun (fun w5 w6 _ w8=>(plot_ite (Plot.app (legal_truth w5) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w5) (legal_auto I w5)) (legal_auto _ w5)) (w4.reindex w6)) w8)) (Plot.app (hU w5) w8) (legal_auto _ w5))))))))
  apply (peel_chain w (fun p=>(J p).dim) r ?_ hw (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (legal_dim w1) (legal_auto X w1)) (Plot.app (lJ w1) w4))))) hr).trans
  · have e:J fullP=(HX.Obj.Sub.join (fun i=>U i)):=by simp [J]
    rw [e];exact sub_le_self _ (dim_nonneg _)
  intro i p hi hp
  obtain ⟨Y,f,kill,rank⟩:=h i
  let q:=plus i p
  have le (j:I) (hj:j∈q):U j≤J q:=by
    simpa only [ite_eq_left hj] using le_join (fun j=>if j∈q then U j else ⊥) j
  have ker:J p≤J q⊓f.ker:=by
    unfold J
    refine join_le ?_ (fun _=>plot_fun fun w5 _ _ w8=>plot_ite (Plot.app (legal_truth w5) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w5) (legal_auto I w5)) (legal_auto _ w5)) (legal_auto p w5)) w8)) (Plot.app (hU w5) w8) (legal_auto _ w5))
    intro j;split
    · next hj =>
      exact le_inf (le _ (mem_plus.mpr (.inr hj)))
        (kill _ (by rintro rfl;contradiction) (hp _ hj))
    · exact bot_le
  have e:=f.dim_inf_ker_add_image (J q)
  have r:=dim_mono (f.image_mono (le i (mem_plus.mpr (.inl rfl))))
  change _≤(J q).dim - (J p).dim
  linarith only [r,e,rank,dim_mono ker]
end Obj.Sub
namespace Obj.Sub
lemma triangular (w:I→(fixed ℝ)) (Z:X.Sub) {A B:I→C.Obj}
    (U:∀ i,(A i).Sub)
    (a:∀ i,(HX.Hom (A i) X)) (b:∀ i,(HX.Hom X (B i)))
    (inZ:∀ i,(a i).image (U i)≤Z)
    (off:∀ i j,i≠j→w i≤w j →
      U j≤((b i).comp (a j)).ker)
    (hw:Legal w) (hA:Legal A) (hB:Legal B)
    (hU:Legal U) (ha:Legal a) (hb:Legal b) :
    (Scale.sum fun i=>(((b i).comp (a i)).image (U i)).dim)≤Z.dim:=by
  have le:((HX.Obj.Sub.join (fun i=>(a i).image (U i))))≤Z:=join_le inZ (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w1) (Plot.app (hA w1) w4)) (legal_auto X w1)) (Plot.app (ha w1) w4)) (Plot.app (hU w1) w4)))))
  refine le_trans (peel w (fun i=>(a i).image (U i)) _ ?_ hw (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w1) (Plot.app (hA w1) w4)) (legal_auto X w1)) (Plot.app (ha w1) w4)) (Plot.app (hU w1) w4))))) (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (legal_dim w1) (Plot.app (hB w1) w4)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w1) (Plot.app (hA w1) w4)) (Plot.app (hB w1) w4)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp w1) (Plot.app (hA w1) w4)) (legal_auto X w1)) (Plot.app (hB w1) w4)) (Plot.app (hb w1) w4)) (Plot.app (ha w1) w4))) (Plot.app (hU w1) w4))))))) (dim_mono le)
  intro i
  refine ⟨_,b i, ?_, ?_⟩
  · intro j ne le
    simpa only [Hom.image_le,Hom.ker,Hom.preimage_comp] using off i j ne le
  · simp [Hom.image_comp]
lemma triangular_rank (w:I→(fixed ℝ)) (Z:X.Sub) {A B:I→C.Obj}
    (a:∀ i,(HX.Hom (A i) X)) (b:∀ i,(HX.Hom X (B i)))
    (inZ:∀ i,(a i).range≤Z)
    (off:∀ i j,i≠j→w i≤w j→(b i).comp (a j)=0)
    (hw:Legal w:=by assumption) (hA:Legal A:=by assumption) (hB:Legal B:=by assumption)
    (ha:Legal a:=by assumption) (hb:Legal b:=by assumption) :
    (Scale.sum fun i=>((b i).comp (a i)).rank)≤Z.dim:=by
  refine triangular w Z (fun _=>⊤) a b inZ ?_ hw hA hB (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (legal_top w1) (Plot.app (hA w1) w4))))) ha hb
  intro i j ne le;rw [off i j ne le];apply Sub.le_iff.mpr;intro x _;rw [Hom.mem_ker];simp
end Obj.Sub
end HX
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth
private lemma ejBitsExists:∃ f:ℕ→(fixed ℕ), ∀ j:ℕ,f j=Qbits 510000000^(j+1) :=
  ⟨_,fun _=>rfl⟩
def Ejbits (j:ℕ):(fixed ℕ):=ejBitsExists.choose j
def EjN (j:ℕ):(fixed ℕ):=2^Ejbits j
def Ej (j:ℕ):(fixed ℝ):=EjN j
lemma Ejbits_def (j:ℕ):Ejbits j=Qbits 510000000^(j+1) :=
  ejBitsExists.choose_spec j
lemma Ej_zero:Ej 0=Q 510000000:=by
  simp [Ej,EjN,Ejbits_def,Q,QN]
lemma EjN_cast (j:ℕ):(EjN j:(fixed ℝ))=Ej j:=rfl
lemma Ej_exp (j:ℕ):hexp ((Ejbits j:(fixed ℝ))*hlog 2)=Ej j:=by
  unfold Ej EjN;refine zc fun _=>zx (Ejbits j) (zs ℕ) fun a ha=>zb (zf (ze (Lift.rep_map Real.exp (pm (phnat (α:=ℝ) ha) (Lift.rep_map Real.log (zs (2:ℝ))))) (phnat (α:=ℝ) (ppow (zs (2:ℕ)) ha))) ?_);intro i
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  norm_cast
lemma hlog_Ej (j:ℕ):hlog (Ej j)=(Ejbits j:(fixed ℝ))*hlog 2:=by
  rw [←Ej_exp]
  refine zc fun _=>zx (Ejbits j) (zs ℕ) fun a ha=>zb (zf (ze (Lift.rep_map Real.log (Lift.rep_map Real.exp (pm (phnat (α:=ℝ) ha) (Lift.rep_map Real.log (zs (2:ℝ)))))) (pm (phnat (α:=ℝ) ha) (Lift.rep_map Real.log (zs (2:ℝ))))) ?_);intro i
  exact Real.log_exp _
lemma Ej_two_le (j:ℕ):2≤Ej j:=by
  have hn:(2:(fixed ℕ))≤EjN j:=by
    rw [EjN,Ejbits_def]
    have q:=Qbits_pos 510000000
    refine zc fun _=>zx (Qbits 510000000) (zs ℕ) fun a ha=>zp q (plt (zs (0:ℕ)) ha) fun r h=>zb (zf (ple (zs (2:ℕ)) (ppow (zs (2:ℕ)) (pnp (j+1) (ha.reidx r)))) ?_);intro i;have q:=h i
    exact le_self_pow₀ (by decide) (by positivity)
  unfold Ej
  simpa only [hnatCast_ofNat] using (hnatCast_le (α:=ℝ)).mpr hn
private lemma ejQB (i:ℕ):2≤(Qbits i:Hy ℝ) :=
  ((logQ_large i).2.1.lt_of_mod (Grow.twoBound _) (logQ_large i).1.le).le.trans (Qbits_cmp i).1
private lemma ejQ (i:ℕ):1≤(Qbits i:Hy ℝ) :=
  one_le_two.trans (ejQB i)
lemma Ejbits_trigger (j:ℕ) :
    (Ejbits j:Hy ℝ)=(Qbits 510000000:Hy ℝ)^j*(Qbits 510000000:Hy ℝ) ∧
    (Qbits 510000000:Hy ℝ)≤Ejbits j∧Grow (Qbits 510000000:Hy ℝ) (Ejbits j) 1:=by
  rw [Ejbits_def,hnatCast_pow]
  exact ⟨pow_succ .., le_self_pow₀ (ejQ _) (by omega),(Grow.selfBound _).powOne _⟩
private lemma ejPos (j:ℕ):0<(Ejbits j:Hy ℝ) :=
  zero_lt_two.trans_le ((ejQB _).trans (Ejbits_trigger j).2.1)
lemma log_Ej_trigger (j:ℕ) :
    hlog (Ej j)≤(Ejbits j:Hy ℝ) ∧
    (Ejbits j:Hy ℝ)≤2*hlog (Ej j):=by
  rw [hlog_Ej]
  have g:=(ejPos j).le
  refine ⟨mul_le_of_le_one_right g hlog_two.2, ?_⟩
  rw [← div_le_iff₀' (by norm_num:(0:Hy ℝ)<2), ← mul_one_div]
  exact mul_le_mul_of_nonneg_left hlog_two.1 g
private lemma ejLogPos:0<hlog 2:=(by norm_num:(0:Hy ℝ)<1/2).trans_le hlog_two.1
lemma Ej_gap {i j:ℕ} (h:i<j):Much (Ej i) 1 (Ej j):=by
  have hm:(Ejbits i:Hy ℝ)*(Qbits 510000000:Hy ℝ)≤Ejbits j:=by
    rw [Ejbits_def i,Ejbits_def j,hnatCast_pow,hnatCast_pow, ←pow_succ]
    exact pow_le_pow_right₀ (ejQ _) (by omega)
  rw [←Ej_exp, ←Ej_exp]
  apply hexp_gap
  · rw [Ej_exp];exact Ej_two_le i
  · exact mul_pos (ejPos _) ejLogPos
  · have f:=(logQ_large 510000000).2.1.trans_grow (Grow.of_nonneg_le (logQ_large _).1.le (Qbits_cmp _).1)
    have e:=f.mul_cancel_right (ejPos i).ne'
    rw [one_mul,mul_comm] at e
    exact (e.trans_grow (Grow.of_nonneg_le (mul_pos (ejPos _) (zero_lt_two.trans_le (ejQB _))).le hm)).mul_cancel_right ejLogPos.ne'
lemma Ej_trigger (j:ℕ) :
    Ej j≥Ej 0∧Ej 0=Q 510000000∧Much (Ej j) 1 (Q 510000001):=by
  refine ⟨?_,Ej_zero, ?_⟩
  · rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]
    · exact ((Ej_gap h).lt_of_mod (Grow.selfBound _) (zero_le_two.trans (Ej_two_le j))).le
  rw [←Ej_exp, ←Q_exp]
  apply hexp_gap
  · rw [Ej_exp];exact Ej_two_le j
  · exact mul_pos (zero_lt_two.trans_le (ejQB _)) ejLogPos
  · have m:=logQ_gap (i:=510000000) (j:=510000001) (by decide)
    rw [←hlog_Q 510000001]
    have p:=Grow.of_nonneg_le (g:=hlog (Q 510000000)) (zero_le_two.trans (ejQB _)) (Qbits_cmp 510000000).2
    have q:=p.trans ((Grow.twoBound _).mulOne (Grow.selfBound _))
    have r:=(Ejbits_trigger j).2.2.expand q
    exact ((r.mulOne (Grow.of_nonneg_le ejLogPos.le hlog_two.2)).trans_much m).shrink (Grow.twoBound _)
lemma Ej_below (j:ℕ):BelowHorizon (Ej j) :=
  (Q_below 510000001).shrink (Grow.of_not_flip (Ej_trigger j).2.2)
def EjS (j:ℕ):Scale := .of (Ej j) (Ej_below j)
lemma EjS_cmp (j:ℕ) :
    Grow (Ej j) (EjS j).v 1∧Grow (EjS j).v (Ej j) 1:=Scale.v_of _ _
end OAI.NumberTheory.RankCircuits.ScaleSeq
end
