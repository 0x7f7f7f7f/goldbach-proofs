import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2APlace.Frames_Basis
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_DeskTheory_InverseSum
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Pas_Mahler_Core
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_DeskTheory_Sweep
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P018
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P019
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.ModularLattice
import Mathlib.RingTheory.Frobenius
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
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UnitInterval
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped unitInterval
inductive Blend (α:Type*) where
  | leaf (a:α)
  | fork (l r:Blend α) (t:I)
namespace Blend
variable {α X:Type*}
@[simp] def eval [Cat X] (f:α→X):Blend α→X
  | .leaf a=>f a
  | .fork l r t=>chord (eval f l) (eval f r) t
@[simp] def avg (f:α→ℝ):Blend α→ℝ
  | .leaf a=>f a
  | .fork l r t=>(1 - (t:ℝ))*avg f l+t*avg f r
end Blend
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
omit [NumberField K] in
section
lemma cp_p_lt (p:Nat.Primes) : ‖(p.val:Cp p)‖ < 1:=cp_norm_nat_lt.mpr dvd_rfl
abbrev FinPlace.av (v:FinPlace K):AbsoluteValue K ℝ:=(Place.fin v).abs
lemma FinPlace.nontriv (v:FinPlace K):v.av.IsNontrivial:=by
  have h:v.av v.1.val<1:=by simpa [av] using cp_p_lt v.1
  exact ⟨_,fun hz=>by
    have hz':=congrArg v.2 hz
    simp [v.1.prop.ne_zero] at hz',h.ne⟩
lemma FinPlace.prime_eq {v w:FinPlace K} (h:v.av.IsEquiv w.av):v.1=w.1:=by
  have h:w.av v.1.val<1:=h.lt_one_iff.mp (by simp [av,cp_p_lt])
  rw [av,Place.fin_abs,map_natCast,cp_norm_nat_lt] at h
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq w.1.prop v.1.prop).mp h).symm)
lemma FinPlace.av_eq {v w:FinPlace K} (h:v.av.IsEquiv w.av):v.av=w.av:=by
  have h':=prime_eq h
  obtain ⟨c,_,hc⟩:=AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have e:=congrFun hc (v.1.val:K)
  simp only [av,Place.fin_abs,map_natCast] at e
  rw [h'] at e
  have hp:0 < ‖(w.1.val:Cp w.1)‖ := norm_pos_iff.mpr (by exact_mod_cast w.1.prop.ne_zero)
  have:c=1:=by
    apply mul_right_cancel₀ (Real.log_neg hp (cp_p_lt _)).ne
    rw [← Real.log_rpow hp,e,one_mul]
  subst c
  ext x;simpa using congrFun hc x
lemma weak_basic (s:Finset (FinPlace K)) (b:s→K)
    (hb:∀ v w:s,v.val.av=w.val.av→b v=b w)
    (r:s→ℝ) (hr:∀ v,0<r v) :
    ∃ x, ∀ v,v.val.av (x - b v)<r v:=by
  let f (v:s):=v.val.av
  let g:=fun v=>Set.rangeFactorization f v
  let S:=Set.range f
  let X:=(u:S)→WithAbs u.val
  let U:Set X := ⋂ v, {x | dist (x (g v)) (WithAbs.toAbs _ (b v))<r v}
  have ho:IsOpen U:=isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
  have hg:Function.Surjective g:=Set.rangeFactorization_surjective
  have hx:U.Nonempty:=by
    choose j hj using hg
    refine ⟨fun u=>WithAbs.toAbs _ (b (j u)),Set.mem_iInter.mpr fun v => ?_⟩
    rw [Set.mem_ofPred_eq]
    beta_reduce
    rw [hb (j (g v)) v (congrArg Subtype.val (hj (g v))),dist_self]
    exact hr _
  have hd:DenseRange (algebraMap K X):=AbsoluteValue.denseRange_algebraMap_pi
    (by rintro ⟨_,v,rfl⟩;exact FinPlace.nontriv _)
    (by rintro ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ hn he;exact hn (Subtype.ext (FinPlace.av_eq he)))
  obtain ⟨x,hx⟩:=hd.exists_mem_open ho hx
  refine ⟨x,fun v => ?_⟩
  have h:=Set.mem_iInter.mp hx v
  rw [Set.mem_ofPred_eq,dist_eq_norm_sub] at h
  exact h
end
lemma cp_norm_int_le_one (p:Nat.Primes) (z:ℤ) : ‖(z:Cp p)‖ ≤ 1 :=
  cp_norm_int .. ▸ Padic.norm_int_le_one _
lemma cp_norm_int_lt (p:Nat.Primes) (z:ℤ) : ‖(z:Cp p)‖ < 1↔(p.val:ℤ) ∣ z:=by
  rw [lt_iff_le_and_ne,eq_true (cp_norm_int_le_one _ _),true_and,ne_eq,cp_norm_int_unit,not_not]
def finRad (s:Finset Nat.Primes):ℤ := ∏ q∈s,q.val
lemma finRad_ne (s:Finset Nat.Primes):finRad s≠0 :=
  Finset.prod_ne_zero_iff.mpr fun q _=>by exact_mod_cast q.prop.ne_zero
lemma p_dvd_rad (s:Finset Nat.Primes):(p.val:ℤ) ∣ finRad s↔p∈s:=by
  rw [finRad,(Nat.prime_iff_prime_int.mp p.prop).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    have:p=q:=Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (by exact_mod_cast h))
    rwa [this]
  · exact fun h=>⟨p,h,dvd_rfl⟩
omit [NumberField K] in
lemma FinPlace.int_le (v:FinPlace K) (z:ℤ):v.av z≤1:=by simp [av,cp_norm_int_le_one]
omit [NumberField K] in
lemma FinPlace.ultra (v:FinPlace K) (x y:K):v.av (x+y) ≤ max (v.av x) (v.av y):=by
  simp only [av,Place.fin_abs,map_add]
  exact IsUltrametricDist.norm_add_le_max ..
open Topology
lemma exists_rad_pow (s:Finset Nat.Primes) (r:FinPlace K→ℝ) (hr:∀ v,0<r v) (x:K) :
    ∃ n:ℕ, ∀ v:FinPlace K,v.1∈s→v.av (↑(finRad s^n:ℤ)*x)<r v:=by
  suffices h:∀ᶠ n:ℕ in atTop, ∀ v∈finPlaces K s,v.av (↑(finRad s^n:ℤ)*x)<r v by
    simpa only [mem_finPlaces] using h.exists
  rw [eventually_all_finset]
  intro v hv
  have h:v.av (finRad s)<1:=by
    rw [FinPlace.av,Place.fin_abs,map_intCast,cp_norm_int_lt,p_dvd_rad]
    exact (mem_finPlaces ..).mp hv
  have t:=(tendsto_pow_atTop_nhds_zero_of_lt_one (v.av.nonneg _) h).mul_const (v.av x)
  rw [zero_mul] at t
  simpa only [map_mul,Int.cast_pow,map_pow] using t.eventually_lt_const (hr v)
lemma out_finset {α:Type*} {P:α→Prop} (h:∀ᶠ a in cofinite,P a) :
    ∃ s:Finset α, ∀ a,a∉s→P a:=by
  rw [eventually_cofinite] at h
  exact ⟨h.toFinset,by simp⟩
lemma cofinite_av_le (x:K):∀ᶠ v:FinPlace K in cofinite,v.av x≤1 :=
  (cofinite_place _).mp (cofinite_abs_le_one x)
lemma clear_outside (s:Finset Nat.Primes) (x:K) (r:FinPlace K→ℝ) (hr:∀ v,0<r v) :
    ∃ z:ℤ,(∀ p∈s, ‖(z:Cp p)‖ = 1) ∧
      (∀ v:FinPlace K,v.1∈s→v.av (z*x - x)<r v) ∧
      (∀ v:FinPlace K,v.1∉s→v.av (z*x)≤1):=by
  classical
  obtain ⟨S,hS⟩:=out_finset ((cofinite_finPlace _).mp (cofinite_av_le x))
  let t:=S \ s
  obtain ⟨n,hn⟩:=exists_rad_pow s r hr x
  obtain ⟨m,hm⟩:=exists_rad_pow t (fun _=>1) (by simp) x
  have h:IsCoprime (finRad s) (finRad t) :=
    IsCoprime.prod_left fun p hp =>
      (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr (by simp [p_dvd_rad,t,hp])
  obtain ⟨a,b,e⟩:IsCoprime (finRad s^(n+1)) (finRad t^m):=h.pow
  refine ⟨b*finRad t^m, ?_, ?_, ?_⟩
  · intro p hp
    rw [cp_norm_int_unit]
    intro hd
    apply (Nat.prime_iff_prime_int.mp p.prop).not_dvd_one
    rw [← e,pow_succ]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _) _) hd
  · intro v hv
    have hz:b*finRad t^m=1+(-a*finRad s)*finRad s^n:=by linear_combination e
    rw [hz,Int.cast_add,Int.cast_one,add_mul,one_mul,add_sub_cancel_left,
      Int.cast_mul,mul_assoc,map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)) (hn v hv)
  · intro v hv
    by_cases h:v.1∈S
    · rw [Int.cast_mul,mul_assoc,map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hm v (Finset.mem_sdiff.mpr ⟨h,hv⟩)).le
    · rw [map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hS _ h _)
lemma clear_p (x:K) (hx:∀ v:FinEmb K p, ‖v x‖ ≤ 1) :
    ∃ z:ℤ, ‖(z:Cp p)‖ = 1∧IsIntegral ℤ (z*x):=by
  obtain ⟨z,hz,_,hh⟩:=clear_outside {p} x (fun _=>1) (by simp)
  have hu:=hz p (by simp)
  refine ⟨z,hu,integral_of_fin fun q w => ?_⟩
  by_cases h:q=p
  · subst q;simpa [norm_mul,hu] using hx w
  · exact hh ⟨q,w⟩ (by simpa)
lemma weak_finite (s:Finset Nat.Primes) (b:FinPlace K→K)
    (hb:∀ v w:FinPlace K,v.1∈s→w.1∈s→v.av=w.av→b v=b w)
    (r:FinPlace K→ℝ) (hr:∀ v,0<r v) :
    ∃ x,(∀ v:FinPlace K,v.1∈s→v.av (x - b v)<r v) ∧
      ∀ v:FinPlace K,v.1∉s→v.av x≤1:=by
  obtain ⟨x,hx⟩:=weak_basic (finPlaces K s) (fun v=>b v) (fun v w =>
    hb _ _ ((mem_finPlaces ..).mp v.prop) ((mem_finPlaces ..).mp w.prop)) (fun v=>r v)
    (fun _=>hr _)
  obtain ⟨z,_,h,hh⟩:=clear_outside s x r hr
  refine ⟨z*x,fun v hv => ?_,hh⟩
  rw [← sub_add_sub_cancel (z*x) x]
  exact lt_of_le_of_lt (v.ultra ..) (max_lt (h v hv) (hx ⟨v,(mem_finPlaces ..).mpr hv⟩))
lemma weak_fin (b:FinPlace K→K)
    (hb:∀ v w:FinPlace K,v.av=w.av→b v=b w)
    (r:FinPlace K→ℝ) (hr:∀ v,0<r v)
    (hc:∀ᶠ v in cofinite,b v=0∧r v=1) :
    ∃ x, ∀ v,v.av (x - b v)≤r v:=by
  obtain ⟨s,hs⟩:=out_finset ((cofinite_finPlace _).mp hc)
  obtain ⟨x,h,h'⟩:=weak_finite s b (fun v w _ _=>hb v w) r hr
  refine ⟨x,fun v => ?_⟩
  by_cases hv:v.1∈s
  · exact (h v hv).le
  · have hv':b v=0∧r v=1:=hs _ hv _
    simpa [hv'.1,hv'.2] using h' v hv
abbrev padAV (v:FinEmb K p):AbsoluteValue K ℝ:=FinPlace.av ⟨p,v⟩
lemma weak_int (b:FinEmb K p→K) (hb:∀ v w,padAV v=padAV w→b v=b w)
    (h:∀ v:FinEmb K p, ‖v (b v)‖ ≤ 1) (r:FinEmb K p→ℝ) (hr:∀ v:FinEmb K p,0<r v) :
    ∃ x:𝓞 K, ∀ v:FinEmb K p, ‖v x - v (b v)‖ < r v:=by
  classical
  let t (v:FinPlace K):=if hv:v.1=p then b (hv ▸ v.2) else 0
  let s (v:FinPlace K):=if hv:v.1=p then min (r (hv ▸ v.2)) 1 else 1
  obtain ⟨x,hx,hx'⟩:=weak_finite {p} t (by
    rintro ⟨q,v⟩ ⟨u,w⟩ hq hu he
    simp at hq hu
    subst q u
    simpa [t] using hb v w he) s (by intro v;unfold s;split <;> simp [hr])
  have hv (v:FinEmb K p) : ‖v x - v (b v)‖ < r v ∧ ‖v x - v (b v)‖ < 1:=by
    simpa [FinPlace.av,t,s] using hx ⟨p,v⟩ (by simp)
  refine ⟨⟨x,integral_of_fin fun q w => ?_⟩,fun v=>(hv v).1⟩
  by_cases hq:q=p
  · subst q
    rw [← sub_add_cancel (w x) (w (b w))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hv w).2.le (h w))
  · exact hx' ⟨_,w⟩ (by simpa)
lemma weak_single (v:FinEmb K p) (x:K) (hx : ‖v x‖ ≤ 1)
    (r:FinEmb K p→ℝ) (hr:∀ w,0<r w) :
    ∃ y:𝓞 K,(∀ w:FinEmb K p,padAV w=padAV v → ‖w y - w x‖ < r w) ∧
      ∀ w:FinEmb K p,padAV w≠padAV v → ‖w y‖ < r w:=by
  classical
  obtain ⟨y,hy⟩:=weak_int (fun w=>if padAV w=padAV v then x else 0)
    (by intros _ _ h;rw [h]) (by
      intro w;split
      · rename_i h
        change padAV w x≤1;rw [h];exact hx
      · simp) r hr
  exact ⟨y,(by intros w h;simpa [h] using hy w),by intros w h;simpa [h] using hy w⟩
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
open IsLocalRing
abbrev cpRes (p:Nat.Primes):=ResidueField (cpInt p)
abbrev cpRed (p:Nat.Primes):=residue (cpInt p)
lemma cpRed_zero (x:cpInt p):cpRed p x=0 ↔ ‖(x:Cp p)‖ < 1:=by
  rw [residue_eq_zero_iff, ← not_iff_not,notMem_maximalIdeal,not_lt]
  constructor
  · rintro ⟨u,rfl⟩
    let y:cpInt p := ↑(u⁻¹)
    calc
      (1:ℝ) = ‖(↑((↑u:cpInt p)*y):Cp p)‖ := by simp [y]
      _≤_:=by
        change ‖(↑(↑u:cpInt p):Cp p)*y‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) y.prop
  · intro hx
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x:Cp p)⁻¹, ?_⟩,Subtype.ext ?_⟩
    · show ‖_‖ ≤ 1;rw [norm_inv]
      exact inv_le_one_of_one_le₀ hx
    · exact mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hx))
lemma cpRed_eq (x y:cpInt p):cpRed p x=cpRed p y ↔ ‖(x:Cp p) - y‖ < 1:=by
  rw [← sub_eq_zero, ← map_sub,cpRed_zero];rfl
scoped instance cpResChar (p:Nat.Primes):CharP (cpRes p) p.val:=by
  rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (cpRed p),cpRed_zero]
  simpa using cp_p_lt p
def cpIntEmb (v:FinEmb K p):𝓞 K →+* cpInt p :=
  (v.comp (algebraMap _ _)).codRestrict _ (finEmb_norm_le_one v)
def cpResEmb (v:FinEmb K p):𝓞 K →+* cpRes p:=(cpRed p).comp (cpIntEmb v)
def padCenter (v:FinEmb K p):Ideal (𝓞 K):=RingHom.ker (cpResEmb v)
omit [NumberField K] in
section
lemma mem_padCenter (v:FinEmb K p) (x:𝓞 K):x∈padCenter v ↔ ‖v x‖ < 1 :=
  cpRed_zero (cpIntEmb v x)
lemma cpResEmb_eq (v:FinEmb K p) (x y:𝓞 K) :
    cpResEmb v x=cpResEmb v y ↔ ‖v x - v y‖ < 1 :=
  cpRed_eq _ _
end
def padBase (p:Nat.Primes):Ideal ℤ:=Ideal.span {(p.val:ℤ)}
lemma padBase_ne (p:Nat.Primes):padBase p ≠ ⊥ := by simp [padBase,p.prop.ne_zero]
scoped instance (p:Nat.Primes):(padBase p).IsMaximal:=by
  apply Ideal.IsPrime.isMaximal _ (padBase_ne p)
  have h:=Nat.prime_iff_prime_int.mp p.prop
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h
omit [NumberField K] in
scoped instance (v:FinEmb K p):(padCenter v).LiesOver (padBase p):=by
  constructor
  ·
    ext x
    simp [padBase,Ideal.mem_span_singleton,mem_padCenter,cp_norm_int_lt]
lemma padCenter_ne (v:FinEmb K p):padCenter v ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (padBase_ne p) _
scoped instance (v:FinEmb K p):(padCenter v).IsMaximal :=
  Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)
lemma padCenter_eq {v w:FinEmb K p}:padCenter v=padCenter w↔padAV v=padAV w:=by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y,hy,hy'⟩:=weak_single w 1 (by simp) (fun _=>1) (by simp)
    have hm:y∈padCenter w:=h ▸ (mem_padCenter v y).mpr (hy' v hn)
    have a:cpResEmb w y=cpResEmb w 1:=(cpResEmb_eq ..).mpr (hy w rfl)
    have b:cpResEmb w y=0:=hm
    simp [a] at b
  · intro h;ext x;rw [mem_padCenter,mem_padCenter]
    exact iff_of_eq (congrArg (fun (u:AbsoluteValue K ℝ)=>u x<1) h)
lemma padCongr_norm {v w:FinEmb K p} {n:ℕ} (hn:n≠0)
    (h:∀ x:𝓞 K, ‖w x - v x^n‖ < 1):padAV w=padAV v:=by
  rw [← padCenter_eq];ext x
  have e:cpResEmb w x=cpResEmb v x^n:=by
    rw [← map_pow,cpResEmb,cpResEmb,RingHom.comp_apply,RingHom.comp_apply,cpRed_eq]
    change ‖w x - v (↑(x^n):K)‖ < 1
    simpa using h x
  change cpResEmb w x=0↔cpResEmb v x=0
  simp [e,hn]
lemma padCongr_ext {v w:FinEmb K p} {n:ℕ} (hn:n≠0)
    (h:∀ x:𝓞 K, ‖w x - v x^n‖ < 1)
    (x:K) (hx : ‖v x‖ ≤ 1) :
    ‖w x - v x^n‖ < 1:=by
  have e:=padCongr_norm hn h
  obtain ⟨y,hy,_⟩:=weak_single v x hx (fun _=>1) (by simp)
  let a:cpInt p:=⟨v x,hx⟩
  let b:cpInt p:=⟨w x,show padAV w x≤1 by rw [e];exact hx⟩
  have h₁:=(cpRed_eq (cpIntEmb v y) a).mpr (hy v rfl)
  have h₂:=(cpRed_eq (cpIntEmb w y) b).mpr (hy w e)
  apply (cpRed_eq b (a^n)).mp
  rw [map_pow, ← h₁, ← h₂, ← map_pow,cpRed_eq]
  exact h y
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
abbrev padTwist (v:FinEmb K p) (σ:Gal(K/ℚ)):FinEmb K p:=v.comp σ
abbrev padInertia (v:FinEmb K p):Subgroup Gal(K/ℚ) :=
  Ideal.inertia _ (padCenter v)
abbrev padE (K:Type*) [Field K] [NumberField K] (p:Nat.Primes) :=
  (padBase p).ramificationIdxIn (𝓞 K)
abbrev padF (K:Type*) [Field K] [NumberField K] (p:Nat.Primes) :=
  (padBase p).inertiaDegIn (𝓞 K)
lemma padBase_card (p:Nat.Primes):Nat.card (ℤ ⧸ padBase p)=p.val :=
  (Nat.card_congr (Int.quotientSpanNatEquivZMod p.val).toEquiv).trans (by simp [Nat.card_eq_fintype_card])
lemma padAV_smul_pow (v:FinEmb K p) (σ:Gal(K/ℚ)) (n:ℕ) (hn:n≠0) :
    (∀ x:𝓞 K,σ•x - x^n∈padCenter v)↔(∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x^n‖ < 1):=by
  simp only [mem_padCenter]
  change (∀ x:𝓞 K, ‖v (σ x - (x:K)^n)‖ < 1)↔_
  simp only [map_sub,map_pow]
  constructor
  · intro h;exact padCongr_ext (w:=padTwist v σ) hn h
  · intro h x;exact h x (finEmb_norm_le_one ..)
lemma mem_padInertia (v:FinEmb K p) (σ:Gal(K/ℚ)) :
    σ∈padInertia v↔IsInertia v σ:=by
  change (∀ x:𝓞 K,σ•x - x∈padCenter v)↔_
  unfold IsInertia
  simpa only [pow_one] using padAV_smul_pow v σ 1 one_ne_zero
lemma pad_isFrob (v:FinEmb K p) (σ:Gal(K/ℚ)) :
    IsFrobenius v σ↔IsArithFrobAt ℤ σ (padCenter v):=by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [← Ideal.over_def _ (padBase p),padBase_card]
  exact (padAV_smul_pow v σ _ p.prop.ne_zero).symm
scoped instance (v:FinEmb K p):Finite (𝓞 K ⧸ padCenter v) :=
  Ring.HasFiniteQuotients.finiteQuotient (padCenter_ne v)
lemma IsFrobenius.av {v:FinEmb K p} {σ} (h:IsFrobenius v σ) :
    padAV (padTwist v σ)=padAV v :=
  padCongr_norm p.prop.ne_zero fun x=>h _ (finEmb_norm_le_one v x)
variable [IsGalois ℚ K]
lemma card_padInertia (v:FinEmb K p):Nat.card (padInertia v)=padE K p :=
  Ideal.card_inertia_eq_ramificationIdxIn _ _
lemma unram_iff_padE:Unram K p↔padE K p=1:=by
  rw [Unram,not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp p.prop),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  change (∀ P:Ideal (𝓞 K), ∀ [P.IsPrime],P.LiesOver (padBase p)→_)↔_
  constructor
  · intro h
    obtain ⟨v⟩:=(inferInstance:Nonempty (FinEmb K p))
    exact (Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ)).trans
      (h _ inferInstance)
  · intro h P _ _
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) P Gal(K/ℚ)];exact h
lemma unram_iff_inertia (v:FinEmb K p) :
    Unram K p ↔ ∀ σ,IsInertia v σ→σ=1:=by
  rw [unram_iff_padE, ← card_padInertia v,Subgroup.card_eq_one,Subgroup.eq_bot_iff_forall]
  simp only [mem_padInertia]
lemma pad_frob_spec (v:FinEmb K p):IsFrobenius v (frobeniusAt v):=by
  obtain ⟨σ,hσ⟩:=IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) (padCenter v)
  exact Classical.epsilon_spec ⟨σ,(pad_isFrob ..).mpr hσ⟩
lemma pad_frob_unique (h:Unram K p) {v:FinEmb K p} {σ} (hσ:IsFrobenius v σ) :
    σ=frobeniusAt v:=by
  rw [← mul_inv_eq_one]
  apply (unram_iff_inertia v).mp h
  apply (mem_padInertia ..).mp
  exact IsArithFrobAt.mul_inv_mem_inertia ((pad_isFrob ..).mp hσ)
    ((pad_isFrob ..).mp (pad_frob_spec v))
lemma pad_frob_iter (v:FinEmb K p) (n:ℕ) (x:𝓞 K) :
    Ideal.Quotient.mk (padCenter v) (frobeniusAt v^n•x) =
      Ideal.Quotient.mk (padCenter v) x^p.val^n:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [pow_succ' (frobeniusAt v),mul_smul,pow_succ,pow_mul, ← ih, ← map_pow,
      Ideal.Quotient.eq]
    exact (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) _
lemma padF_pos:0<padF K p:=Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))
lemma padE_pos:0<padE K p:=by
  obtain ⟨v⟩:=(inferInstance:Nonempty (FinEmb K p))
  rw [← card_padInertia v]
  exact Nat.card_pos
lemma padCenter_card (v:FinEmb K p) :
    Nat.card (𝓞 K ⧸ padCenter v)=p.val^padF K p:=by
  unfold padF
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ (padCenter v) Gal(K/ℚ), ← padBase_card p]
  exact (Ideal.cardQuot_pow_inertiaDeg (padBase p) (padCenter v)).symm
open Polynomial
lemma powFixed_bound {R:Type*} [Field R] (q:ℕ) (hq:1<q)
    (h:∀ x:R,x^q=x):Finite R∧Nat.card R≤q:=by
  classical
  let f:R[X]:=X^q-X
  have hcover (x:R):x∈f.roots.toFinset:=by
    rw [Multiset.mem_toFinset,mem_roots (Polynomial.X_pow_sub_X_ne_zero (R:=R) hq)]
    simp [IsRoot.def,h]
  let:Fintype R:=⟨_,hcover⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Multiset.toFinset_card_le _) ((card_roots' f).trans
    (Polynomial.natDegree_X_pow_sub_X (R:=R) hq).le)
lemma Unram.orderOf_frobeniusAt (h:Unram K p) (v:FinEmb K p) :
    orderOf (frobeniusAt v)=padF K p:=by
  let:=Ideal.Quotient.field (padCenter v)
  apply le_antisymm
  · apply orderOf_le_of_pow_eq_one padF_pos
    apply (unram_iff_inertia v).mp h
    apply (mem_padInertia ..).mp
    intro x
    change _∈padCenter v
    rw [← Ideal.Quotient.eq,pad_frob_iter, ← padCenter_card v]
    let:=Fintype.ofFinite (𝓞 K ⧸ padCenter v)
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  · rw [← Nat.pow_le_pow_iff_right p.prop.one_lt, ← padCenter_card v]
    refine (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt (orderOf_pos _).ne') ?_).2
    intro x
    obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective x
    rw [← pad_frob_iter,pow_orderOf_eq_one,one_smul]
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
open Real Topology IntermediateField
lemma exists_integral_primitive (K:Type*) [Field K] [NumberField K] :
    ∃ t:𝓞 K,(t:K)≠0∧ℚ⟮(t:K)⟯ = ⊤ := by
  obtain ⟨a,ha⟩:=Field.exists_primitive_element ℚ K
  by_cases h:a=0
  · exact ⟨1,by simp,top_unique (ha ▸ adjoin_simple_le_iff.mpr (h ▸ zero_mem _))⟩
  obtain ⟨n,hn,hi⟩:=integral_multiple a
  have hn':(n:K)≠0:=by exact_mod_cast hn
  refine ⟨⟨_,hi⟩,mul_ne_zero hn' h, ?_⟩
  change ℚ⟮(n:K)*a⟯ = ⊤
  apply top_unique
  rw [← ha,adjoin_simple_le_iff]
  simpa only [mul_div_cancel_left₀ a hn'] using div_mem (mem_adjoin_simple_self ℚ ((n:K)*a)) (intCast_mem _ n)
lemma center_of_large (x:𝓞 K) (h:∀ σ:Arch K,1 < ‖σ x‖) :
    ∃ (p:Nat.Primes) (v:FinEmb K p), ‖v x‖ < 1:=by
  by_contra! hn
  have hz:=psum_log (x:K)
  rw [psum_finite ∅] at hz
  · rw [Finset.sum_empty,add_zero] at hz
    exact (div_pos (Finset.sum_pos (fun σ _=>log_pos (h σ)) Finset.univ_nonempty) (Nat.cast_pos.mpr (finrank_pos (R:=ℚ) (M:=K)))).ne' hz
  · intro p _ v
    simp only [Place.fin_abs,(finEmb_norm_le_one v x).antisymm (hn p v),log_one]
lemma center_outside (t:𝓞 K) (ht:(t:K)≠0) (s:Finset Nat.Primes) :
    ∃ (p:Nat.Primes),p∉s ∧ ∃ (v:FinEmb K p) (m:ℤ),cpResEmb v ((m:𝓞 K)*t)=1:=by
  have h:∀ᶠ n:ℕ in atTop, ∀ σ:Arch K,2<n * ‖σ (finRad s*t)‖ := by
    rw [eventually_all]
    intro σ
    have hp:0 < ‖σ (finRad s*t)‖ :=
      norm_pos_iff.mpr ((map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast finRad_ne s) ht))
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually (eventually_gt_atTop _)
  obtain ⟨n,hn⟩:=h.exists
  let m:=(n:ℤ)*finRad s
  obtain ⟨p,v,hv⟩:=center_of_large ((m:𝓞 K)*t - 1) (by
    intro σ
    change 1 < ‖σ ((m:K)*t - 1)‖
    rw [map_sub,map_one]
    apply lt_of_lt_of_le _ (norm_sub_norm_le ..)
    simp only [m,Int.cast_mul,Int.cast_natCast,mul_assoc,norm_one]
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    linarith [hn σ])
  have hz:cpResEmb v ((m:𝓞 K)*t - 1)=0:=(mem_padCenter ..).mpr hv
  rw [map_sub,map_one,sub_eq_zero] at hz
  refine ⟨p,fun hp => ?_,v,m,hz⟩
  have h:(p.val:ℤ) ∣ m:=dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _
  have:(m:cpRes p)=0:=CharP.intCast_eq_zero_iff _ p.val m |>.mpr h
  simp [this] at hz
lemma cofinite_prime_gt (n:ℕ):∀ᶠ p:Nat.Primes in cofinite,n<p.val:=by
  have h:∀ᶠ m in cofinite,n < m:=by simp [eventually_cofinite];exact Set.finite_Iic _
  exact Subtype.val_injective.tendsto_cofinite.eventually h
lemma exists_frob_trivial (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n:ℕ) :
    ∃ p:Nat.Primes,n<p.val ∧ ∃ v:FinEmb K p,frobeniusAt v=1:=by
  obtain ⟨t,hne,ht⟩:=exists_integral_primitive K
  have h:∀ᶠ p in cofinite, ∀ (σ:Gal(K/ℚ)) (v:FinEmb K p),
      cpResEmb v (σ•t)=cpResEmb v t→σ=1:=by
    rw [eventually_all]
    intro σ
    by_cases e:σ t=t
    · have h:=(Field.primitive_element_iff_algHom_eq_of_eval ℚ K (Normal.splits inferInstance)
          (t:K) σ.toAlgHom).mp ht (1:K →ₐ[ℚ] K) e
      have:σ=1:=by ext x;exact DFunLike.congr_fun h x
      simp [this]
    · have h:=cofinite_abs_eq_one (sub_ne_zero.mpr e)
      rw [cofinite_place,cofinite_finPlace] at h
      filter_upwards [h] with p hp v he
      exfalso;apply (cpResEmb_eq _ _ _ |>.mp he).ne
      exact (map_sub v _ _) ▸ hp v
  obtain ⟨s,hs⟩:=out_finset ((cofinite_prime_gt n).and h)
  obtain ⟨p,hp,v,m,hm⟩:=center_outside t hne s
  refine ⟨p,(hs p hp).1,v,(hs p hp).2 _ v ?_⟩
  let x:=(m:𝓞 K)*t
  have he:cpResEmb v (frobeniusAt v•x - x^p.val)=0 :=
    (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) x
  rw [map_sub,sub_eq_zero,map_pow,hm,one_pow] at he
  have em:frobeniusAt v•(m:𝓞 K)=(m:𝓞 K):=map_intCast (MulSemiringAction.toAlgHom ℤ _ (frobeniusAt v)) m
  simp only [x,smul_mul',em,map_mul,map_intCast] at he hm
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hm ▸ one_ne_zero)) (he.trans hm.symm)
lemma exists_split_galois (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n:ℕ) :
    ∃ p:Nat.Primes,n<p.val ∧ ∃ (v:FinEmb K p) (ρ:𝓞 K →+* ZMod p.val),
      ∀ x:𝓞 K, ‖v x - (ρ x).val‖ < 1:=by
  obtain ⟨p,hp,v,hv⟩:=exists_frob_trivial K n
  let k:=𝓞 K ⧸ padCenter v
  let:Field k:=Ideal.Quotient.field _
  let:Fintype k:=Fintype.ofFinite _
  let q:𝓞 K →+* k:=Ideal.Quotient.mk _
  have:CharP k p.val:=by
    rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [mem_padCenter] using cp_p_lt p
  have hcard:Nat.card k=p.val:=by
    apply le_antisymm
    · refine (powFixed_bound _ p.prop.one_lt ?_).2
      intro y
      obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
      simpa [hv] using (pad_frob_iter v 1 x).symm
    · rw [padCenter_card v]
      exact Nat.le_self_pow padF_pos.ne' _
  let e:=ZMod.ringEquiv k (n:=p.val) (by simpa [Nat.card_eq_fintype_card] using hcard)
  let ρ:=e.symm.toRingHom.comp q
  refine ⟨p,hp,v,ρ,fun x => ?_⟩
  have he:q x=q (ρ x).val:=by
    apply e.symm.injective
    rw [map_natCast,map_natCast,ZMod.natCast_zmod_val]
    rfl
  generalize (ρ x).val=r at he ⊢
  have hr:((r:𝓞 K):K)=r:=map_natCast (algebraMap _ _) _
  have h:=(mem_padCenter ..).mp (Ideal.Quotient.eq.mp he)
  change ‖v (↑x - ((r:𝓞 K):K))‖ < 1 at h
  rwa [hr,map_sub,map_natCast] at h
lemma pad_exists_split (K:Type*) [Field K] [NumberField K] (n:ℕ) :
    ∃ p:Nat.Primes,n<p.val ∧ ∃ (v:FinEmb K p) (ρ:𝓞 K →+* ZMod p.val),
      ∀ x:𝓞 K, ‖v x - (ρ x).val‖ < 1:=by
  let L := ↥(normalClosure ℚ K ℂ)
  let a:K →ₐ[ℚ] L:=(normalClosure.algHomEquiv ..).symm (IsAlgClosed.lift ..)
  let b:𝓞 K →+* 𝓞 L:=(a.toRingHom.comp (algebraMap _ _)).codRestrict _ (fun x =>
    x.prop.map (a.restrictScalars ℤ))
  have:NumberField L:={ }
  have h:IsNormalClosure ℚ K L :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _=>IsAlgClosed.splits _)
  have:Normal ℚ L:=h.normal
  have:IsGalois ℚ L:=by constructor
  obtain ⟨p,hp,v,ρ,h⟩:=exists_split_galois L n
  exact ⟨p,hp,v.comp a.toRingHom,ρ.comp b,fun x=>h (b x)⟩
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace PadTrace
abbrev Index (K:Type*) [Field K] [NumberField K]:=Free.ChooseBasisIndex ℤ (𝓞 K)
lemma cross (y:Index K→K) :
    (Matrix.of fun i j=>Algebra.traceForm ℚ K (integralBasis K i) (y j)).det =
      discr K*((integralBasis K).toMatrix y).det:=by
  rw [coe_discr,Algebra.discr, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply,Matrix.mul_apply,Algebra.traceMatrix_apply,Basis.toMatrix_apply]
  conv=>lhs;rw [← (integralBasis K).sum_repr (y j)]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _=>mul_comm ..
lemma coord_int_le (p:Nat.Primes) (x:𝓞 K) (i:Index K) :
    ‖((integralBasis K).repr x i:Cp p)‖ ≤ 1:=by
  change ‖((integralBasis K).repr (algebraMap _ _ x) i:Cp p)‖ ≤ 1
  rw [integralBasis_repr_apply,eq_intCast,Rat.cast_intCast]
  exact cp_norm_int_le_one ..
lemma coord_le {x:K} (hx:∀ v:FinEmb K p, ‖v x‖ ≤ 1) (i:Index K) :
    ‖((integralBasis K).repr x i:Cp p)‖ ≤ 1:=by
  obtain ⟨z,hz,h⟩:=clear_p _ hx
  have h' : ‖((integralBasis K).repr (z*x) i:Cp p)‖ ≤ 1:=coord_int_le p ⟨_,h⟩ i
  rw [← zsmul_eq_mul,map_zsmul,Finsupp.smul_apply,zsmul_eq_mul,Rat.cast_mul,
    Rat.cast_intCast,norm_mul,hz,one_mul] at h'
  exact h'
lemma det_le {ι:Type*} [Fintype ι] [DecidableEq ι] (M:Matrix ι ι ℚ)
    (h:∀ i j, ‖(M i j:Cp p)‖ ≤ 1) : ‖(M.det:Cp p)‖ ≤ 1:=by
  let N:=Matrix.of fun i j=>(⟨_,h i j⟩:cpInt p)
  change ‖Rat.castHom (Cp p) M.det‖ ≤ 1
  rw [RingHom.map_det]
  change ‖((algebraMap (cpInt p) (Cp p)).mapMatrix N).det‖ ≤ 1
  rw [← RingHom.map_det]
  exact N.det.prop
def IsDual (p:Nat.Primes) (y:K):Prop :=
  ∀ x:𝓞 K, ‖(Algebra.trace ℚ K (x*y):Cp p)‖ ≤ 1
lemma dual_norm {y:K} (h:IsDual p y) :
    ‖(discr K:Cp p)‖ * ‖(Algebra.norm ℚ y:Cp p)‖ ≤ 1:=by
  let b:=integralBasis K
  let z i:=y*b i
  have hm:b.toMatrix z=Algebra.leftMulMatrix b y:=by
    ext;rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply];rfl
  rw [← norm_mul, ← Rat.cast_intCast, ← Rat.cast_mul,Algebra.norm_eq_matrix_det b,
    ← hm, ← cross]
  apply det_le
  intro i j
  rw [Matrix.of_apply,Algebra.traceForm_apply,show integralBasis K i*z j=b i*b j*y by
      dsimp [z,b];ring]
  simp only [b,integralBasis_apply]
  exact h (RingOfIntegers.basis K i*RingOfIntegers.basis K j)
lemma basis_dual (p:Nat.Primes) (i:Index K) :
    IsDual p ((integralBasis K).traceDual i):=by
  intro x
  rw [← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply,Basis.traceDual_traceDual]
  exact coord_int_le ..
lemma discr_lb (p:Nat.Primes) (a:ℚ)
    (h:∀ y:K,IsDual p y → ∀ v:FinEmb K p, ‖v (a•y)‖ ≤ 1) :
    ‖(a:Cp p)‖ ^ finrank ℚ K ≤ ‖(discr K:Cp p)‖ := by
  let b:=integralBasis K
  let y i:=a•b.traceDual i
  have e:=cross y
  have mat:(Matrix.of fun i j=>Algebra.traceForm ℚ K (integralBasis K i) (y j))=a•1:=by
    ext
    rw [Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply]
    unfold y b
    rw [map_smul,Algebra.traceForm_apply,Basis.trace_mul_traceDual]
  rw [mat,Matrix.det_smul,Matrix.det_one,mul_one, ← finrank_eq_card_basis b] at e
  rw [← norm_pow, ← Rat.cast_pow,e,Rat.cast_mul,Rat.cast_intCast,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact det_le _ fun i j=>coord_le (h _ (basis_dual p j)) i
end PadTrace
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
open Real
def padRadius (K:Type*) [Field K] [NumberField K] (p:Nat.Primes):ℝ :=
  exp (-log p.val/padE K p)
lemma padRadius_pos:0<padRadius K p:=exp_pos _
variable [IsGalois ℚ K]
lemma padRadius_lt:padRadius K p<1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.prop.one_lt)))
    (by exact_mod_cast (padE_pos (K:=K) (p:=p))))
lemma padRadius_pow:padRadius K p^padE K p = ‖(p.val:Cp p)‖ := by
  have he:(padE K p:ℝ)≠0:=by exact_mod_cast (padE_pos (K:=K) (p:=p)).ne'
  rw [padRadius, ← exp_nat_mul,mul_div_cancel₀ _ he,exp_neg,exp_log,cp_norm_p]
  exact_mod_cast p.prop.pos
lemma padCenter_factor (v:FinEmb K p) :
    ∃ I,Ideal.span {(p.val:𝓞 K)}=padCenter v^padE K p*I ∧ ¬ I≤padCenter v:=by
  have m:(padBase p).map (algebraMap ℤ (𝓞 K))=Ideal.span {(p.val:𝓞 K)}:=by
    simp [padBase,Ideal.map_span]
  have hn:(padBase p).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by rw [m];simp [p.prop.ne_zero]
  have hu:¬ IsUnit (padCenter v):=by rw [Ideal.isUnit_iff];exact Ideal.IsPrime.ne_top inferInstance
  rw [padE,Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hn, ← m]
  simp only [← Ideal.dvd_iff_le]
  exact (FiniteMultiplicity.of_not_isUnit hu hn).exists_eq_pow_mul_and_not_dvd
lemma le_padRadius_int (v:FinEmb K p) (x:𝓞 K) (hx:x∈padCenter v) :
    ‖v x‖ ≤ padRadius K p:=by
  obtain ⟨I,hi,hn⟩:=padCenter_factor v
  obtain ⟨y,hy,hy'⟩:∃ y∈I,y∉padCenter v:=Set.not_subset.mp hn
  rw [mem_padCenter,not_lt] at hy'
  have hz:x^padE K p*y∈Ideal.span {(p.val:𝓞 K)} :=
    hi.symm ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) hy
  obtain ⟨z,hz⟩:=Ideal.mem_span_singleton.mp hz
  apply le_of_pow_le_pow_left₀ (padE_pos (K:=K) (p:=p)).ne' padRadius_pos.le
  rw [padRadius_pow]
  have h:=congrArg (fun t:𝓞 K => ‖v t‖) hz
  simp [norm_mul] at h
  calc
    _≤_ * ‖v y‖ := le_mul_of_one_le_right (by positivity) hy'
    _≤_:=h.le.trans (mul_le_of_le_one_right (norm_nonneg _) (finEmb_norm_le_one ..))
lemma exists_uniform_int (v:FinEmb K p) :
    ∃ x:𝓞 K, ‖v x‖ = padRadius K p:=by
  by_contra! hn
  have h:∀ n:ℕ,n≠0 → ∀ x∈padCenter v^n, ‖v (x:𝓞 K)‖ < padRadius K p^n:=by
    intro n hp
    induction n,Nat.pos_of_ne_zero hp using Nat.le_induction with
    | base=>simpa only [pow_one] using fun x hx=>(le_padRadius_int v x hx).lt_of_ne (hn x)
    | succ n hp ih =>
      rw [pow_succ,pow_succ]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        have:=mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ih (by omega) y hy)
          (le_padRadius_int v z hz) (norm_nonneg _) padRadius_pos
        simpa [norm_mul] using this
      · intro y z h₁ h₂
        change ‖v (↑y + ↑z)‖ < _
        rw [map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt h₁ h₂)
  obtain ⟨I,hi,_⟩:=padCenter_factor v
  have m:(p.val:𝓞 K)∈padCenter v^padE K p :=
    (Ideal.mul_le_left (J:=I)) (by rw [← hi];exact Ideal.mem_span_singleton_self _)
  simpa [padRadius_pow] using h _ padE_pos.ne' _ m
lemma le_padRadius (v:FinEmb K p) {x:K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ padRadius K p:=by
  obtain ⟨y,hy,_⟩:=weak_single v x hx.le (fun _=>padRadius K p) (fun _=>padRadius_pos)
  have hy':y∈padCenter v:=by
    rw [mem_padCenter, ← sub_add_cancel (v y) (v x)]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
      (max_lt ((hy v rfl).trans padRadius_lt) hx)
  rw [← sub_add_cancel (v x) (v y)]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_sub_rev]
  exact max_le (hy v rfl).le (le_padRadius_int v y hy')
lemma Unram.le_inv_p (h:Unram K p) (v:FinEmb K p) {x:K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val:ℝ)⁻¹:=by
  rw [← cp_norm_p, ← padRadius_pow (K:=K),unram_iff_padE.mp h,pow_one]
  exact le_padRadius v hx
lemma cp_norm_eq_of_sub_lt {x y:Cp p} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · rw [← sub_add_cancel x y]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le le_rfl)
  · have h':=IsUltrametricDist.norm_add_le_max (y - x) x
    rw [sub_add_cancel,norm_sub_rev] at h'
    exact (le_max_iff.mp h').resolve_left h.not_ge
lemma exists_uniform_all (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p:Nat.Primes) :
    ∃ x:𝓞 K, ∀ v:FinEmb K p, ‖v x‖ = padRadius K p:=by
  let f (u:AbsoluteValue K ℝ):=Classical.epsilon fun x:𝓞 K=>u x=padRadius K p
  have hf (v:FinEmb K p) : ‖v (f (padAV v))‖ = padRadius K p :=
    Classical.epsilon_spec (exists_uniform_int v)
  obtain ⟨x,hx⟩:=weak_int (fun v:FinEmb K p=>f (padAV v)) (by intros _ _ h;rw [h])
    (fun _=>finEmb_norm_le_one ..) _ (fun _=>padRadius_pos (K:=K) (p:=p))
  exact ⟨x,fun v=>(cp_norm_eq_of_sub_lt ((hx v).trans_eq (hf v).symm)).trans (hf v)⟩
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits Real Polynomial
def Root {R:Type*} [CommRing R] (n:ℕ) (w x:R):Prop :=
  x^n=w*x+1
lemma Root.eq {R:Type*} [CommRing R] {n} {w x:R} (h:Root n w x) :
    x^n - 1=w*x:=sub_eq_iff_eq_add.mpr h
lemma Root.map {R S F:Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    {n} {w x:R} (h:Root n w x) (f:F) :
    Root n (f w) (f x):=by rw [Root, ← map_pow,h,map_add,map_mul,map_one]
variable {n:ℕ} {p:Nat.Primes}
lemma exists_root {w:ℂ} (hw:w∈alg) (hn:1<n) :
    ∃ x∈alg,Root n w x:=by
  let a:alg:=⟨w,hw⟩
  have:IsAlgClosed alg:=by unfold alg;exact (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root (X^n - (C a*X+1)) (by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    · omega
    · rw [natDegree_X_pow]
      exact lt_of_le_of_lt (by compute_degree!) hn)
  have h:Root n a x:=by simpa [Root,IsRoot,sub_eq_zero] using hx
  exact ⟨x,x.property,h.map alg.val⟩
lemma Root.arch {w x:ℂ} (h:Root n w x) (hn:1<n) (hw : ‖w‖ + 1≤exp 1^(n-1)) :
    ‖x‖ ≤ exp 1:=by
  by_contra! H
  have hx:=(one_lt_exp_iff.mpr zero_lt_one).trans H
  have : ‖x‖ ^ n < ‖x‖ ^ n :=
    calc
      _ ≤ ‖w‖ * ‖x‖ + 1:=by
        rw [← norm_pow,h, ← norm_mul, ← norm_one (α:=ℂ)]
        exact norm_add_le ..
      _<(‖w‖ + 1) * ‖x‖ := by simpa [add_mul] using hx
      _ ≤ ‖x‖ ^ (n-1) * ‖x‖ := by gcongr;exact hw.trans (by gcongr)
      _=_:=by rw [← pow_succ,Nat.sub_add_cancel hn.le]
  exact this.false
open IsUltrametricDist
variable {w x y:Cp p}
lemma Root.unit (h:Root n w x) (hn:1<n) (hw : ‖w‖ ≤ 1) : ‖x‖ = 1:=by
  have le : ‖w*x‖ ≤ ‖x‖ := by
    rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) hw
  rcases lt_trichotomy 1 ‖x‖ with lo|eq|hi
  · have lt : ‖x‖ < ‖x^n‖ := by simpa using pow_lt_pow_right₀ lo hn
    rw [h] at lt
    exact (lt.not_ge ((norm_add_le_max ..).trans (max_le le (by simpa using lo.le)))).elim
  · exact eq.symm
  · have one : ‖x^n‖ = ‖(1:Cp p)‖ :=
      cp_norm_eq_of_sub_lt (by rw [h.eq,norm_one];exact le.trans_lt hi)
    rw [norm_pow,norm_one] at one
    exact ((pow_lt_one₀ (norm_nonneg _) hi (by omega)).ne one).elim
private lemma geometric (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) (k:ℕ) :
    ∃ z,(x^k - y^k)*y=z*(x-y) ∧ ‖z - k*y^k‖ < 1:=by
  induction k with
  | zero=>exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,lt⟩:=ih
    refine ⟨z*x+y^k*y, ?_, ?_⟩
    · rw [pow_succ,pow_succ]
      linear_combination x*hz
    rw [show _ - ((k+1:ℕ):Cp p)*y^(k+1) =
        (z - k*y^k)*x+(k*y^k)*(x-y) by push_cast;ring]
    refine (norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
    · rwa [norm_mul,hx,mul_one]
    · rw [norm_mul,norm_mul,norm_pow,hy,one_pow,mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (natCast_mem (cpInt p) k)) h
lemma cp_pow_diff (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) (hn:¬ p.val ∣ n) :
    ‖x^n - y^n‖ = ‖x-y‖ := by
  obtain ⟨z,hz,lt⟩:=geometric hx hy h n
  have one : ‖n*y^n‖ = 1:=by simp [hy,cp_norm_nat_unit.mpr hn]
  have norm:=(cp_norm_eq_of_sub_lt (lt.trans_eq one.symm)).trans one
  simpa [hy,norm] using congrArg Norm.norm hz
lemma Root.unique (hx:Root n w x) (hy:Root n w y) (h : ‖x-y‖ < 1)
    (hw : ‖w‖ < 1) (hn:1<n) (hp:¬ p.val ∣ n) :
    x=y:=by
  by_contra ne
  have eq:=cp_pow_diff (hx.unit hn hw.le) (hy.unit hn hw.le) h hp
  rw [hx,hy,add_sub_add_right_eq_sub, ← mul_sub,norm_mul] at eq
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) hw).ne eq
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G L:Scale} {kx:Sig G} {ky:Sig L} {C:HX G kx} {D:HX L ky}
variable {X Y Z:C.Obj} {x y z:D.Obj}
variable {t:Tune G L}
instance tuneIdxSmall:rankInstanceType (@Tune.small) := @Tune.small
namespace Tune
variable (t)
abbrev film (X:C.Obj):C.Obj:=(HX.Obj.pi (fun _:t.idx=>X))
def cell (U:X.Sub):(t.film X).Sub:=HX.Obj.Sub.pi fun _=>U
def shot (F:(HX.Hom X Y)):(HX.Hom (t.film X) (t.film Y)):=Hom.block fun _=>F
end Tune
structure Portal (t:Tune G L) (X:C.Obj) (x:D.Obj) where
  view:((t.film X).El t.obs) ≃+ x.El ⊤
  mass (U:X.Sub) (u:x.Sub) :
    (∀ p,((t.cell U).contains p)↔((u).contains (view p)))→t.Span U.dim u.dim
namespace Portal
def Matches (a:Portal t X x) (U:X.Sub) (u:x.Sub):Prop :=
  ∀ p,((t.cell U).contains p)↔((u).contains (a.view p))
def Maps (a:Portal t X x) (b:Portal t Y y) (F:(HX.Hom X Y)) (f:(HX.Hom x y)):Prop :=
  ∀ p,b.view (t.shot F p)=f (a.view p)
variable {a:Portal t X x} {b:Portal t Y y} {c:Portal t Z z}
variable {F:(HX.Hom X Y)} {f:(HX.Hom x y)} {U U':X.Sub} {u u':x.Sub}
variable {V:Y.Sub} {v:y.Sub}
lemma Matches.dim (h:a.Matches U u):t.Span U.dim u.dim :=
  a.mass U u h
lemma Matches.le (h:a.Matches U u) (h':a.Matches U' u') (H:U≤U') :
    u≤u':=by
  have l:t.cell U≤t.cell U':=by
    rw [HX.Obj.Sub.le_iff]
    simp (disch:=exact legalK _) only [Tune.cell,HX.Obj.Sub.mem_pi]
    exact fun _ hp i=>H (hp i)
  rw [HX.Obj.Sub.le_iff]
  intro p;obtain ⟨p,rfl⟩:=a.view.surjective p
  rw [← h, ← h'];exact fun hp=>l hp
lemma Matches.eq (h:a.Matches U u) (h':a.Matches U' u') (H:U=U') :
    u=u':=le_antisymm (h.le h' H.le) (h'.le h H.ge)
lemma top (a:Portal t X x):a.Matches ⊤ ⊤ := by
  intro p;simp (disch:=exact legalK _) [Tune.cell]
lemma bot (a:Portal t X x):a.Matches ⊥ ⊥ := by
  intro p;simp (disch:=exact legalK _) [Tune.cell]
lemma Maps.eq {F' f'} (h:a.Maps b F f) (h':a.Maps b F' f') (e:F=F') :
    f=f':=by
  apply Hom.ext;intro p;obtain ⟨p,rfl⟩:=a.view.surjective p
  rw [← h, ← h',e]
end Portal
namespace Tune
variable (t)
@[simp] theorem eval_shot (F:(HX.Hom X Y)) {s p} {i:t.idx} :
    (t.shot F (p:(t.film X).El s)).eval i=F (p.eval i) :=
  Hom.eval_block (legalK _) (legalK _) (legalK _)
lemma shot_comp (F:(HX.Hom X Y)) (H:(HX.Hom Y Z)) :
    t.shot (H.comp F)=(t.shot H).comp (t.shot F):=by apply Hom.ext;intro a;apply HX.Obj.El.pi_ext;intro i;simp
@[simp] theorem shot_id (X:C.Obj):t.shot (Hom.id X)=Hom.id _:=by apply Hom.ext;intro a;apply HX.Obj.El.pi_ext;intro i;simp
@[simp] theorem shot_zero:t.shot (0:(HX.Hom X Y))=0:=by apply Hom.ext;intro a;apply HX.Obj.El.pi_ext;intro i;simp
lemma shot_add (F H:(HX.Hom X Y)) :
    t.shot (F+H)=t.shot F+t.shot H:=by apply Hom.ext;intro a;apply HX.Obj.El.pi_ext;intro i;simp
lemma shot_image (F:(HX.Hom X Y)) (U:X.Sub) :
    (t.shot F).image (t.cell U)=t.cell (F.image U) :=
  Hom.image_block_pi (legalK _) (legalK _) (legalK _) (legalK _)
lemma shot_preimage (F:(HX.Hom X Y)) (V:Y.Sub) :
    (t.shot F).preimage (t.cell V)=t.cell (F.preimage V) :=
  Hom.preimage_block_pi (legalK _) (legalK _) (legalK _) (legalK _)
lemma shot_ker (F:(HX.Hom X Y)) :
    (t.shot F).ker=t.cell F.ker :=
  Hom.ker_block (legalK _) (legalK _) (legalK _)
lemma shot_range (F:(HX.Hom X Y)) :
    (t.shot F).range=t.cell F.range :=
  Hom.range_block (legalK _) (legalK _) (legalK _)
end Tune
namespace Portal
variable {a:Portal t X x} {b:Portal t Y y} {c:Portal t Z z}
variable {F:(HX.Hom X Y)} {f:(HX.Hom x y)} {U U':X.Sub} {u u':x.Sub}
variable {V:Y.Sub} {v:y.Sub}
lemma Maps.comp {H g} (k:b.Maps c H g) (h:a.Maps b F f) :
    a.Maps c (H.comp F) (g.comp f):=by
  intro p;rw [Tune.shot_comp,Hom.comp_apply,k,h];simp
lemma id (a:Portal t X x):a.Maps a (Hom.id _) (Hom.id _):=by intro;simp
lemma zero (a:Portal t X x) (b:Portal t Y y):a.Maps b 0 0:=by intro;simp
lemma Maps.add {H g} (h:a.Maps b F f) (k:a.Maps b H g) :
    a.Maps b (F+H) (f+g):=by
  intro p;rw [Tune.shot_add,Hom.add_apply,map_add,h,k];simp
lemma Maps.neg (h:a.Maps b F f):a.Maps b (-F) (-f):=by
  have e:t.shot (-F) = -t.shot F:=by apply Hom.ext;intro a;apply HX.Obj.El.pi_ext;intro i;simp
  intro p;rw [e,Hom.neg_apply,map_neg,h];simp
lemma Maps.sub {H g} (h:a.Maps b F f) (k:a.Maps b H g) :
    a.Maps b (F-H) (f-g):=by
  rw [sub_eq_add_neg,sub_eq_add_neg];exact h.add k.neg
lemma Maps.preimage (h:a.Maps b F f) (k:b.Matches V v) :
    a.Matches (F.preimage V) (f.preimage v):=by
  intro p;rw [← Tune.shot_preimage,Hom.mem_preimage,Hom.mem_preimage,k,h]
lemma Maps.image (h:a.Maps b F f) (k:a.Matches U u) :
    b.Matches (F.image U) (f.image u):=by
  intro p
  rw [← Tune.shot_image,Hom.mem_image,Hom.mem_image]
  rw [a.view.surjective.exists]
  simp only [k _, ← h _,b.view.injective.eq_iff]
lemma Maps.ker (h:a.Maps b F f):a.Matches F.ker f.ker:=h.preimage b.bot
lemma Maps.range (h:a.Maps b F f):b.Matches F.range f.range:=h.image a.top
lemma Matches.inf (h:a.Matches U u) (k:a.Matches U' u') :
    a.Matches (U⊓U') (u⊓u'):=by
  have e:t.cell (U⊓U')=t.cell U⊓t.cell U':=by
    apply HX.Obj.Sub.ext;intro p;simp (disch:=exact legalK _) [Tune.cell,forall_and]
  intro p;rw [e,HX.Obj.Sub.mem_inf,HX.Obj.Sub.mem_inf,k,h]
lemma dim (a:Portal t X x):t.Span X.dim x.dim:=by simpa using a.top.dim
end Portal
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G L:Scale} {kx:Sig G} {ky:Sig L} {C:HX G kx} {D:HX L ky}
variable {X Y Z:C.Obj} {x y z:D.Obj}
variable {t:Tune G L}
lemma apply_hom {s} {f g:(HX.Hom X Y)} (h:f=g) (p:X.El s) :
    f p=g p:=by rw [h]
namespace Tune
variable (t)
def splitShot (X Y:C.Obj):(HX.Hom (t.film ((HX.Obj.prod X Y))) (((HX.Obj.prod (t.film X) (t.film Y))))) :=
  (t.shot (Hom.fst X Y)).pair (t.shot (Hom.snd X Y))
def joinShot (X Y:C.Obj):(HX.Hom ((HX.Obj.prod (t.film X) (t.film Y))) (t.film ((HX.Obj.prod X Y)))) :=
  (t.shot (Hom.inl X Y)).copair (t.shot (Hom.inr X Y))
lemma split_join (X Y:C.Obj) :
    (t.splitShot X Y).comp (t.joinShot X Y)=Hom.id _:=by
  apply Hom.ext;intro a;apply HX.Obj.El.ext <;> apply HX.Obj.El.pi_ext <;> intro i <;> simp [splitShot,joinShot]
lemma join_split (X Y:C.Obj) :
    (t.joinShot X Y).comp (t.splitShot X Y)=Hom.id _:=by
  apply Hom.ext;intro a;apply HX.Obj.El.pi_ext;intro i;apply HX.Obj.El.ext <;> simp [splitShot,joinShot]
end Tune
namespace Portal
variable (a:Portal t X x) (b:Portal t Y y)
def prodView:(t.film ((HX.Obj.prod X Y))).El t.obs ≃+ ((HX.Obj.prod x y)).El ⊤ where
  toFun p:=(a.view (t.shot (Hom.fst X Y) p)).pair (b.view (t.shot (Hom.snd X Y) p))
  invFun p:=t.joinShot X Y ((a.view.symm p.fst).pair (b.view.symm p.snd))
  left_inv p:=by
    simpa [Tune.splitShot] using apply_hom (t.join_split X Y) p
  right_inv p:=by
    have h:=apply_hom (t.split_join X Y)
      ((a.view.symm p.fst).pair (b.view.symm p.snd))
    simp [Tune.splitShot,HX.Obj.El.ext_iff] at h ⊢
    simp [h]
  map_add':=by intros;apply HX.Obj.El.ext <;> simp
lemma prodView_apply (p) :
    a.prodView b p=(a.view (t.shot (Hom.fst X Y) p)).pair (b.view (t.shot (Hom.snd X Y) p)):=rfl
lemma prodView_inr (p) :
    a.prodView b (t.shot (Hom.inr X Y) p)=Hom.inr x y (b.view p):=by
  have l:(Hom.fst X Y).comp (Hom.inr X Y)=0:=by apply Hom.ext;intro zz;simp
  have r:(Hom.snd X Y).comp (Hom.inr X Y)=Hom.id _:=by apply Hom.ext;intro zz;simp
  rw [prodView_apply, ← Hom.comp_apply, ← Tune.shot_comp, ← Hom.comp_apply,
    ← Tune.shot_comp,l,r]
  simp
lemma dim_pair (U:((HX.Obj.prod X Y)).Sub) :
    U.dim=((Hom.inr X Y).preimage U).dim+((Hom.fst X Y).image U).dim:=by
  have p:(Hom.inr X Y).preimage U=U.vert:=by apply HX.Obj.Sub.ext;intro zz;simp
  have q:(Hom.fst X Y).image U=U.dom:=by apply HX.Obj.Sub.ext;intro zz;simp [Hom.mem_range,Hom.mem_image,HX.Obj.Sub.mem_dom,HX.Obj.El.exists_pair]
  rw [p,q,U.dim_vert_add_dom]
def prod:Portal t ((HX.Obj.prod X Y)) ((HX.Obj.prod x y)) where
  view:=a.prodView b
  mass U u h:=by
    rw [dim_pair U,dim_pair u]
    apply Tune.Span.add
    · apply b.mass
      intro p
      rw [← Tune.shot_preimage,Hom.mem_preimage,h,prodView_inr,Hom.mem_preimage]
    · apply a.mass
      intro p
      rw [← Tune.shot_image,Hom.mem_image,Hom.mem_image,(a.prodView b).surjective.exists]
      simp [h,prodView_apply]
lemma prod_view_apply (p) :
    (a.prod b).view p =
     (a.view (t.shot (Hom.fst X Y) p)).pair (b.view (t.shot (Hom.snd X Y) p)):=rfl
lemma fst:(a.prod b).Maps a (Hom.fst X Y) (Hom.fst x y):=by
  intro p;simp [prod_view_apply]
lemma snd:(a.prod b).Maps b (Hom.snd X Y) (Hom.snd x y):=by
  intro p;simp [prod_view_apply]
end Portal
namespace Portal
variable {a:Portal t X x} {b:Portal t Y y} {c:Portal t Z z}
variable {F:(HX.Hom X Y)} {f:(HX.Hom x y)} {U U':X.Sub} {u u':x.Sub}
variable {V:Y.Sub} {v:y.Sub}
lemma Maps.pair {H g} (h:a.Maps b F f) (k:a.Maps c H g) :
    a.Maps (b.prod c) (F.pair H) (f.pair g):=by
  have l:(Hom.fst Y Z).comp (F.pair H)=F:=by apply Hom.ext;intro zz;simp
  have r:(Hom.snd Y Z).comp (F.pair H)=H:=by apply Hom.ext;intro zz;simp
  intro p
  rw [prod_view_apply, ← Hom.comp_apply, ← Tune.shot_comp, ← Hom.comp_apply,
    ← Tune.shot_comp,l,r,h,k]
  simp
lemma Maps.copair {H g} (h:a.Maps b F f) (k:c.Maps b H g) :
    (a.prod c).Maps b (F.copair H) (f.copair g) :=
  (h.comp (a.fst c)).add (k.comp (a.snd c))
lemma Maps.prod {W w} {d:Portal t W w} {H g} (h:a.Maps b F f) (k:c.Maps d H g) :
    (a.prod c).Maps (b.prod d) (F.prod H) (f.prod g) :=
  (h.comp (a.fst c)).pair (k.comp (a.snd c))
lemma Matches.prod (h:a.Matches U u) (k:b.Matches V v) :
    (a.prod b).Matches (U.prod V) (u.prod v):=by
  have e:U.prod V=(Hom.fst X Y).preimage U⊓(Hom.snd X Y).preimage V:=by apply HX.Obj.Sub.ext;intro zz;simp
  have d:u.prod v=(Hom.fst x y).preimage u⊓(Hom.snd x y).preimage v:=by apply HX.Obj.Sub.ext;intro zz;simp
  rw [e,d]
  exact ((a.fst b).preimage h).inf ((a.snd b).preimage k)
lemma Matches.sup (h:a.Matches U u) (k:a.Matches U' u') :
    a.Matches (U⊔U') (u⊔u'):=by
  have e:U⊔U'=(Hom.fst X X+Hom.snd X X).image (U.prod U'):=by
    apply HX.Obj.Sub.ext;intro zz;simp [Hom.mem_range,Hom.mem_image,HX.Obj.Sub.mem_dom,HX.Obj.Sub.mem_sup,HX.Obj.El.exists_pair,and_assoc, ← exists_and_left]
  have d:u⊔u'=(Hom.fst x x+Hom.snd x x).image (u.prod u'):=by
    apply HX.Obj.Sub.ext;intro zz;simp [Hom.mem_range,Hom.mem_image,HX.Obj.Sub.mem_dom,HX.Obj.Sub.mem_sup,HX.Obj.El.exists_pair,and_assoc, ← exists_and_left]
  rw [e,d]
  exact ((a.fst a).add (a.snd a)).image (h.prod k)
lemma graph_range (F:(HX.Hom X Y)) :
    F.graph=((Hom.id _).pair F).range:=by apply HX.Obj.Sub.ext;intro zz;simp [Hom.mem_range,Hom.mem_image,HX.Obj.Sub.mem_dom,HX.Obj.El.ext_iff]
lemma Maps.graph (h:a.Maps b F f) :
    (a.prod b).Matches F.graph f.graph:=by
  rw [graph_range,graph_range]
  exact (a.id.pair h).range
lemma Matches.graph_pin {v:((HX.Obj.prod x y)).Sub} (h:(a.prod b).Matches F.graph v)
    (q:((HX.Obj.prod x y)).El ⊤) :
    ((v).contains q) ↔ ∃ p,(a.view p).pair (b.view (t.shot F p))=q:=by
  obtain ⟨r,rfl⟩:=(a.prod b).view.surjective q
  rw [← h,graph_range, ← Tune.shot_range,Hom.mem_range]
  refine exists_congr fun p => ?_
  rw [← (a.prod b).view.injective.eq_iff]
  have s:(Hom.fst X Y).comp ((Hom.id X).pair F)=Hom.id _:=by apply Hom.ext;intro zz;simp
  have t':(Hom.snd X Y).comp ((Hom.id X).pair F)=F:=by apply Hom.ext;intro zz;simp
  rw [prod_view_apply, ← Hom.comp_apply, ← Tune.shot_comp,s, ← Hom.comp_apply,
    ← Tune.shot_comp,t',Tune.shot_id,Hom.id_apply]
lemma Matches.is_graph {v:((HX.Obj.prod x y)).Sub} (h:(a.prod b).Matches F.graph v) :
    v.IsGraph ⊤ where
  total:=by
    intro p;obtain ⟨p,rfl⟩:=a.view.surjective p
    exact ⟨_,(h.graph_pin _).mpr ⟨p,rfl⟩⟩
  single:=by
    intro p;obtain ⟨p,rfl⟩:=a.view.surjective p
    simp [h.graph_pin]
lemma Matches.maps (h:(a.prod b).Matches F.graph f.graph) :
    a.Maps b F f:=by
  intro p
  have m:((f.graph).contains ((a.view p).pair (b.view (t.shot F p)))) :=
    (h.graph_pin _).mpr ⟨p,rfl⟩
  symm
  simpa using m
end Portal
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G L:Scale} {kx:Sig G} {ky:Sig L} {C:HX G kx} {D:HX L ky}
variable {X Y Z:C.Obj} {x y z:D.Obj}
variable {t:Tune G L}
namespace Tune
lemma shot_mono (t:Tune G L) {F:(HX.Hom X Y)} (h:F.Injective) :
    (t.shot F).Injective:=by
  rw [← Hom.ker_eq_bot_iff,t.shot_ker,h.ker]
  simp [cell]
lemma shot_epi (t:Tune G L) {F:(HX.Hom X Y)} (h:F.Surjective) :
    (t.shot F).Surjective:=by
  rw [← Hom.range_eq_top_iff,t.shot_range,h.range]
  simp (disch:=exact legalK _) [cell]
end Tune
namespace Portal
variable {a:Portal t X x} {b:Portal t Y y} {c:Portal t Z z}
variable {F:(HX.Hom X Y)} {f:(HX.Hom x y)} {U U':X.Sub} {u u':x.Sub}
variable {V:Y.Sub} {v:y.Sub}
lemma Maps.mono (h:a.Maps b F f) (k:F.Injective):f.Injective :=
  Hom.ker_eq_bot_iff.mp (h.ker.eq a.bot k.ker)
lemma Maps.epi (h:a.Maps b F f) (k:F.Surjective):f.Surjective :=
  Hom.range_eq_top_iff.mp (h.range.eq b.top k.range)
lemma Maps.bij (h:a.Maps b F f) (k:F.Bijective):f.Bijective :=
  ⟨h.mono k.1,h.epi k.2⟩
lemma Maps.cancel_mono {H:(HX.Hom Z X)} {g:(HX.Hom z x)}
    (k:c.Maps b (F.comp H) (f.comp g)) (h:a.Maps b F f) (m:F.Injective) :
    c.Maps a H g:=by
  intro p
  apply h.mono m
  rw [← h, ← Hom.comp_apply, ← Tune.shot_comp,k]
  simp
lemma Maps.cancel_epi {H:(HX.Hom Y Z)} {g:(HX.Hom y z)}
    (k:a.Maps c (H.comp F) (g.comp f)) (h:a.Maps b F f) (m:F.Surjective) :
    b.Maps c H g:=by
  intro p
  obtain ⟨p,rfl⟩:=t.shot_epi m p
  rw [← Hom.comp_apply, ← Tune.shot_comp,k,h];simp
lemma exists_left (m:F.Injective) (n:f.Injective)
    (h:b.Matches F.range f.range) :
    ∃ a,Maps a b F f:=by
  have s:=t.shot_mono m
  have ex (p):∃ q,b.view (t.shot F p)=f q:=by
    simpa [eq_comm, ← t.shot_range,s.eq_iff,Hom.mem_range] using h (t.shot F p)
  choose g hg using ex
  have inj:Function.Injective g:=by
    intro p q e
    apply s
    apply b.view.injective;rw [hg,hg,e]
  have sur:Function.Surjective g:=by
    intro q
    have r:=(h (b.view.symm (f q))).mpr (by simp [Hom.mem_range])
    rw [← t.shot_range,Hom.mem_range] at r
    obtain ⟨p,hp⟩:=r
    refine ⟨p,n ?_⟩
    rw [← hg,hp];simp
  have add (p q):g (p+q)=g p+g q:=by
    apply n
    simp [← hg]
  let e:_ ≃+ _:=⟨Equiv.ofBijective g ⟨inj,sur⟩,add⟩
  refine ⟨⟨e,?_⟩,hg⟩
  intro U u k
  rw [← m.dim_image, ← n.dim_image]
  apply b.mass
  intro p
  rw [← t.shot_image,Hom.mem_image,Hom.mem_image,e.surjective.exists]
  have R (p):b.view (t.shot F p)=f (e p):=hg p
  simp only [k, ← R,b.view.injective.eq_iff]
lemma dim_epi (m:F.Surjective) (V:Y.Sub) :
    V.dim=(F.preimage V).dim - F.ker.dim:=by
  have k:F.ker≤F.preimage V:=by intro s p h;simp [Hom.mem_ker.mp h]
  have e:=F.dim_inf_ker_add_image (F.preimage V)
  rw [inf_eq_right.mpr k,m.image_preimage] at e
  rw [← e];abel
lemma exists_right (m:F.Surjective) (n:f.Surjective)
    (h:a.Matches F.ker f.ker) :
    ∃ b,Maps a b F f:=by
  have s:=t.shot_epi m
  choose lift sec using show ∀ q:(t.film Y).El t.obs, ∃ p,t.shot F p=q from fun q=>s q
  have eqn (p q):t.shot F p=t.shot F q↔f (a.view p)=f (a.view q):=by
    simpa [← t.shot_ker,sub_eq_zero] using h (p-q)
  let g q:=f (a.view (lift q))
  have hg (p):g (t.shot F p)=f (a.view p):=(eqn _ p).mp (sec _)
  have inj:Function.Injective g:=by
    intro p q e
    simpa [sec] using (eqn _ _).mpr e
  have sur:Function.Surjective g:=by
    intro q
    obtain ⟨q,rfl⟩:=n q
    obtain ⟨p,rfl⟩:=a.view.surjective q
    exact ⟨_,hg p⟩
  have add (p q):g (p+q)=g p+g q:=by
    obtain ⟨p,rfl⟩:=s p
    obtain ⟨q,rfl⟩:=s q
    rw [← Hom.apply_add,hg,hg,hg];simp
  let e:_ ≃+ _:=⟨Equiv.ofBijective g ⟨inj,sur⟩,add⟩
  refine ⟨⟨e,?_⟩,hg⟩
  intro V v k
  rw [dim_epi m,dim_epi n]
  refine Tune.Span.sub (a.mass _ _ ?_) h.dim
  intro p
  have hg':e (t.shot F p)=f (a.view p):=hg p
  rw [← t.shot_preimage,Hom.mem_preimage,k,hg',Hom.mem_preimage]
lemma Matches.exists_obj (h:a.Matches U u) :
    ∃ c,Maps c a U.inc u.inc :=
  exists_left U.inc_injective u.inc_injective (by simpa using h)
lemma Matches.exists_quo (h:a.Matches U u) :
    ∃ c,Maps a c U.proj u.proj :=
  exists_right U.proj_surjective u.proj_surjective (by simpa using h)
def Matches.obj (h:a.Matches U u):Portal t U.obj u.obj:=h.exists_obj.choose
def Matches.quo (h:a.Matches U u):Portal t U.quo u.quo:=h.exists_quo.choose
lemma Matches.inc (h:a.Matches U u):h.obj.Maps a U.inc u.inc:=h.exists_obj.choose_spec
lemma Matches.proj (h:a.Matches U u):a.Maps h.quo U.proj u.proj:=h.exists_quo.choose_spec
lemma Maps.subMap (h:a.Maps b F f) (s:a.Matches U u) (r:b.Matches V v) (H h') :
    s.obj.Maps r.obj (F.subMap U V H) (f.subMap u v h'):=by
  refine Maps.cancel_mono ?_ r.inc V.inc_injective
  rw [show V.inc.comp _=F.comp U.inc by apply Hom.ext;intro xx;simp,
      show v.inc.comp _=f.comp u.inc by apply Hom.ext;intro xx;simp]
  exact h.comp s.inc
lemma Maps.quoMap (h:a.Maps b F f) (s:a.Matches U u) (r:b.Matches V v) (H h') :
    s.quo.Maps r.quo (F.quoMap U V H) (f.quoMap u v h'):=by
  refine Maps.cancel_epi ?_ s.proj U.proj_surjective
  rw [show Hom.comp _ U.proj=V.proj.comp F by apply Hom.ext;intro xx;simp,
      show Hom.comp _ u.proj=v.proj.comp f by apply Hom.ext;intro xx;simp]
  exact r.proj.comp h
end Portal
end Low
end EllipticRank
end NumberTheory
end OAI
end
section
section
section
section
namespace OAI.NumberTheory.RankCircuits.Pas
structure Port (S A:Type*) where
  get:S→A
  put:S→A→S
  get_put:∀ s a,get (put s a)=a
  put_get:∀ s,put s (get s)=s
  put_put:∀ s a b,put (put s a) b=put s b
namespace Port
@[simp] lemma getput {S A:Type*} (p:Port S A) (s:S) (a:A):p.get (p.put s a)=a:=p.get_put s a
@[simp] lemma putget {S A:Type*} (p:Port S A) (s:S):p.put s (p.get s)=s:=p.put_get s
@[simp] lemma putput {S A:Type*} (p:Port S A) (s:S) (a b:A):p.put (p.put s a) b=p.put s b:=p.put_put s a b
variable {S A B C D:Type*} (x:Port S A)
def Free (f:S→B):Prop:=∀ s a,f (x.put s a)=f s
structure Orth (y:Port S B):Prop where
  free:x.Free y.get
  other:y.Free x.get
  put:∀ s a b,y.put (x.put s a) b=x.put (y.put s b) a
def Fiber (s t:S):Prop:=x.put s (x.get t)=t
lemma fiber_refl (s:S):x.Fiber s s:=x.put_get s
lemma fiber_put (s:S) (a:A):x.Fiber s (x.put s a):=by simp [Fiber]
lemma put_injective (s:S):Function.Injective (x.put s) :=
  Function.LeftInverse.injective (x.get_put s)
lemma surject [Nonempty S]:Function.Surjective x.get :=
  fun a=>⟨_,x.get_put (Classical.ofNonempty) a⟩
variable {x} {y:Port S B} {s t u:S}
lemma Orth.symm (h:x.Orth y):y.Orth x :=
  ⟨h.other,h.free,fun _ _ _=>(h.put ..).symm⟩
lemma Fiber.put (h:x.Fiber s t) (a:A):x.put s a=x.put t a:=by
  nth_rw 1 [← h]
  simp
lemma Fiber.symm (h:x.Fiber s t):x.Fiber t s :=
  (h.put _).symm.trans (x.put_get _)
lemma Fiber.trans (h:x.Fiber s t) (g:x.Fiber t u):x.Fiber s u :=
  (h.put _).trans g
lemma Fiber.eq (h:x.Fiber s t) (he:x.get s=x.get t):s=t:=by
  simpa [Fiber, ← he] using h
lemma Free.fiber {f:S→B} (hf:x.Free f) (h:x.Fiber s t):f t=f s:=by
  rw [← h];exact hf _ _
lemma free_const (b:B):x.Free (fun _=>b):=fun _ _=>rfl
lemma Free.map {f:S→B} (hf:x.Free f) (k:B→C) :
    x.Free (fun s=>k (f s)) :=
  fun _ _=>congrArg k (hf ..)
lemma Free.map₂ {f:S→B} {g:S→C} (hf:x.Free f) (hg:x.Free g)
    (k:B→C→D):x.Free (fun s=>k (f s) (g s)):=by
  intro s a;dsimp only;rw [hf,hg]
lemma ext {x x':Port S A} (h:∀ s,x.get s=x'.get s)
    (k:∀ s a,x.put s a=x'.put s a):x=x':=by
  have hg:=funext h
  have hp:=funext (fun s=>funext (k s))
  cases x;cases x';cases hg;cases hp;rfl
variable (x y)
def split (a₀:A):S ≃ A × {s:S // x.get s=a₀} where
  toFun s:=(x.get s,⟨x.put s a₀,x.get_put ..⟩)
  invFun p:=x.put p.2.val p.1
  left_inv s:=by simp
  right_inv:=by rintro ⟨a,s,rfl⟩;simp
def full (e:S ≃ A):Port S A where
  get:=e
  put _:=e.symm
  get_put _:=e.right_inv
  put_get:=e.left_inv
  put_put _ _ _:=rfl
def trivial:Port S Unit where
  get _:=()
  put s _:=s
  get_put _ _:=rfl
  put_get _:=rfl
  put_put _ _ _:=rfl
lemma orth_trivial:x.Orth trivial :=
  ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl⟩
def fst:Port (A×B) A where
  get:=Prod.fst
  put s a:=(a,s.2)
  get_put _ _:=rfl
  put_get _:=rfl
  put_put _ _ _:=rfl
def snd:Port (A×B) B where
  get:=Prod.snd
  put s b:=(s.1,b)
  get_put _ _:=rfl
  put_get _:=rfl
  put_put _ _ _:=rfl
lemma fst_orth_snd:(fst:Port (A×B) A).Orth snd :=
  ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl⟩
def sub (z:Port A C):Port S C where
  get s:=z.get (x.get s)
  put s c:=x.put s (z.put (x.get s) c)
  get_put _ _:=by simp
  put_get _:=by simp
  put_put _ _ _:=by simp
lemma sub_get (z:Port A C) (s:S):(x.sub z).get s=z.get (x.get s):=rfl
lemma sub_put (z:Port A C) (s:S) (c:C) :
    (x.sub z).put s c=x.put s (z.put (x.get s) c):=rfl
lemma sub_fiber (z:Port A C) :
    (x.sub z).Fiber s t↔x.Fiber s t∧z.Fiber (x.get s) (x.get t):=by
  simp only [Fiber,sub_get,sub_put]
  constructor
  · intro h
    have hz:=congrArg x.get h
    rw [get_put] at hz
    rw [hz] at h
    exact ⟨h,hz⟩
  · rintro ⟨h,k⟩;rw [k,h]
lemma sub_assoc (z:Port A C) (w:Port C D):(x.sub z).sub w=x.sub (z.sub w):=rfl
variable {x y}
lemma Free.sub {f:S→B} (hf:x.Free f) (z:Port A C) :
    (x.sub z).Free f :=
  fun _ _=>hf ..
lemma Orth.sub_left (h:x.Orth y) (z:Port A C):(x.sub z).Orth y where
  free:=h.free.sub z
  other:=h.other.map z.get
  put _ _ _:=by rw [sub_put,sub_put,h.other,h.put]
lemma Orth.sub_right (h:x.Orth y) (z:Port B C):x.Orth (y.sub z) :=
  (h.symm.sub_left z).symm
lemma Free.inside {z:Port A C} {f:A→D} (hf:z.Free f) (x:Port S A) :
    (x.sub z).Free (fun s=>f (x.get s)):=by
  intro s a;dsimp only;rw [sub_put,get_put];exact hf ..
lemma Orth.inside {z:Port A C} {w:Port A D} (h:z.Orth w) (x:Port S A) :
    (x.sub z).Orth (x.sub w) where
  free:=h.free.inside x
  other:=h.other.inside x
  put _ _ _:=by simp only [sub_put,get_put,put_put,h.put]
variable (x y)
def pair (h:x.Orth y):Port S (A×B) where
  get s:=(x.get s,y.get s)
  put s a:=x.put (y.put s a.2) a.1
  get_put _ _:=by rw [get_put,h.free,get_put]
  put_get _:=by simp
  put_put _ _ _:=by rw [h.put,put_put,put_put]
lemma pair_get (h:x.Orth y) (s:S) :
    (x.pair y h).get s=(x.get s,y.get s):=rfl
lemma pair_put (h:x.Orth y) (s:S) (a:A×B) :
    (x.pair y h).put s a=x.put (y.put s a.2) a.1:=rfl
lemma pair_sub_fst (h:x.Orth y):(x.pair y h).sub fst=x:=by
  refine ext (fun _=>rfl) (fun _ _ => ?_)
  simp [sub_put,pair_put,pair_get,fst]
lemma pair_sub_snd (h:x.Orth y):(x.pair y h).sub snd=y:=by
  refine ext (fun _=>rfl) (fun _ _ => ?_)
  simp [sub_put,pair_put,pair_get,snd, ← h.put]
variable {x y}
lemma Free.pair {f:S→C} (hx:x.Free f) (hy:y.Free f) (h:x.Orth y) :
    (x.pair y h).Free f:=by
  intro s a;rw [pair_put,hx,hy]
lemma Orth.pair {z:Port S C} (hx:z.Orth x) (hy:z.Orth y) (h:x.Orth y) :
    z.Orth (x.pair y h) where
  free:=hx.free.map₂ hy.free Prod.mk
  other:=hx.other.pair hy.other h
  put _ _ _:=by rw [pair_put,pair_put,hy.put,hx.put]
def coord {ι:Type*} [DecidableEq ι] (T:ι→Type*) (i:ι) :
    Port ((k:ι)→T k) (T i) where
  get s:=s i
  put s a:=Function.update s i a
  get_put _ _:=by simp
  put_get _:=by simp
  put_put _ _ _:=Function.update_idem ..
lemma coord_orth {ι:Type*} [DecidableEq ι] (T:ι→Type*) {i j:ι} (h:i≠j) :
    (coord T i).Orth (coord T j) where
  free:=by simp [coord,Free,h.symm]
  other:=by simp [coord,Free,h]
  put _ _ _:=Function.update_comm h ..
lemma card_dvd (x:Port S A):Nat.card A ∣ Nat.card S:=by
  cases isEmpty_or_nonempty S with
  | inl h=>rw [Nat.card_eq_zero.mpr (.inl h)];exact dvd_zero _
  | inr h =>
    rw [Nat.card_congr (x.split (x.get (Classical.choice h))),Nat.card_prod]
    exact dvd_mul_right ..
lemma exists_port [Finite S] [Finite A] (h:Nat.card A ∣ Nat.card S) :
    Nonempty (Port S A):=by
  obtain ⟨n,hn⟩:=h
  let:=Fintype.ofFinite S
  let:=Fintype.ofFinite A
  let e:S ≃ A×Fin n:=Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hn)
  exact ⟨(full e).sub fst⟩
end Port
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas.Port
open Matrix
variable {S A B R:Type*} (x:Port S A)
section
variable [Zero R]
open Classical in
def vary (M:S→Matrix A A R):Matrix S S R :=
  of fun s t=>if x.Fiber s t then M s (x.get s) (x.get t) else 0
def infM (M:Matrix A A R):Matrix S S R:=x.vary (fun _=>M)
variable (M:S→Matrix A A R) {s t:S}
lemma vary_of_fiber (h:x.Fiber s t) :
    x.vary M s t=M s (x.get s) (x.get t):=by
  simp [vary,h]
lemma vary_of_not (h:¬ x.Fiber s t):x.vary M s t=0:=by
  simp [vary,h]
lemma vary_put (s:S) (a:A) :
    x.vary M s (x.put s a)=M s (x.get s) a:=by
  rw [vary_of_fiber _ _ (fiber_put ..),get_put]
lemma vary_zero:x.vary (fun _=>(0:Matrix A A R))=0:=by
  ext;simp [vary]
lemma vary_map {T:Type*} [Zero T] (f:R→T) (hf:f 0=0) :
    x.vary (fun s=>(M s).map f)=(x.vary M).map f:=by
  ext;simp [vary,apply_ite f,hf]
lemma vary_subport (y:Port A B) (N:S→Matrix B B R) :
    (x.sub y).vary N=x.vary (fun s=>y.infM (N s)):=by
  classical
  ext s t
  simp [vary,infM,sub_fiber,sub_get,ite_and]
lemma infM_subport (y:Port A B) (N:Matrix B B R) :
    (x.sub y).infM N=x.infM (y.infM N) :=
  x.vary_subport y _
lemma vary_diagonal [DecidableEq A] [DecidableEq S] (D:S→A→R) :
    x.vary (fun s=>diagonal (D s))=diagonal (fun s=>D s (x.get s)):=by
  ext s t
  by_cases hf:x.Fiber s t
  · simp [vary,hf,diagonal_apply,show x.get s=x.get t↔s=t from
      ⟨hf.eq,congrArg x.get⟩]
  simp [vary,hf,diagonal_apply,show s≠t from by rintro rfl;exact hf (x.fiber_refl s)]
end
lemma vary_add [AddMonoid R] (M N:S→Matrix A A R) :
    x.vary (fun s=>M s+N s)=x.vary M+x.vary N:=by
  ext s t
  by_cases h:x.Fiber s t <;> simp [vary,h]
lemma vary_one [Zero R] [One R] [DecidableEq A] [DecidableEq S] :
    x.vary (fun _=>(1:Matrix A A R))=1 :=
  x.vary_diagonal (fun _ _=>1)
section
variable [Semiring R] [Fintype S] [Fintype A]
lemma vary_mulVec (M:S→Matrix A A R) (v:S→R) (s:S) :
    ((x.vary M) *ᵥ v) s = ∑ a,M s (x.get s) a*v (x.put s a):=by
  symm
  simp only [mulVec,dotProduct]
  refine Fintype.sum_of_injective _ (x.put_injective s) _ _ ?_ ?_
  · intro t ht
    rw [x.vary_of_not M (fun h=>ht ⟨_,h⟩),zero_mul]
  · intro a;rw [vary_put]
lemma vary_mul (M N:S→Matrix A A R) (h:x.Free N) :
    x.vary (fun s=>M s*N s)=x.vary M*x.vary N:=by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i;funext s
  rw [← mulVec_mulVec]
  simp only [vary_mulVec,h _ _,get_put,put_put,Matrix.mul_apply,Finset.sum_mul,
    mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
lemma infM_mul (M N:Matrix A A R) :
    x.infM (M*N)=x.infM M*x.infM N :=
  x.vary_mul _ _ (free_const N)
def infHom [DecidableEq S] [DecidableEq A]:Matrix A A R →+* Matrix S S R where
  toFun:=x.infM
  map_one':=x.vary_one
  map_zero':=x.vary_zero
  map_add' _ _:=x.vary_add _ _
  map_mul':=x.infM_mul
variable [Fintype B] {x} {y:Port S B}
lemma Orth.slide (h:x.Orth y)
    (M M':S→Matrix A A R) (N N':S→Matrix B B R)
    (hc:∀ s a b,M s (x.get s) a*N (x.put s a) (y.get s) b =
      N' s (y.get s) b*M' (y.put s b) (x.get s) a) :
    x.vary M*y.vary N=y.vary N'*x.vary M':=by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i;funext s
  simp only [← mulVec_mulVec,vary_mulVec,Finset.mul_sum,h.free _ _,h.other _ _,
    ← mul_assoc,hc,h.put]
  rw [Finset.sum_comm]
end
section
variable [CommSemiring R] [Fintype S] [Fintype A] [Fintype B] {x} {y:Port S B}
lemma Orth.vary_comm (h:x.Orth y) {M:S→Matrix A A R} {N:S→Matrix B B R}
    (hM:y.Free M) (hN:x.Free N) :
    x.vary M*y.vary N=y.vary N*x.vary M:=by
  apply h.slide
  intro s a b;rw [hN,hM,mul_comm]
end
end OAI.NumberTheory.RankCircuits.Pas.Port
end
section
section
section
section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix
variable {ι κ:Type*} {m:ℕ}
def binM (m:ℕ) (z:ι→ℤ):Matrix ι (Fin m) ℤ :=
  of fun i j=>Ring.choose (z i) j
def pasM (m:ℕ):Matrix (Fin m) (Fin m) ℤ :=
  binM m (fun i=>i)
def diffM (m:ℕ):Matrix (Fin m) (Fin m) ℤ :=
  of fun i j=>(-1)^(i.val-j.val)*i.val.choose j
def interpM (m:ℕ) (z:ι→ℤ):Matrix ι (Fin m) ℤ :=
  binM m z*diffM m
def shiftM (m:ℕ) (t:ℤ):Matrix (Fin m) (Fin m) ℤ :=
  interpM m (fun i=>i+t)
def cardPoly (j:Fin m) (x:ℤ):ℤ :=
  ∑ i:Fin m,Ring.choose x i*diffM m i j
def icast (R:Type*) [Ring R] (P:Matrix ι κ ℤ):Matrix ι κ R:=P.map (↑)
section icast
variable (R:Type*) [Ring R] (P Q:Matrix ι κ ℤ) {α:Type*}
lemma icast_apply (i:ι) (j:κ):icast R P i j=(P i j:R):=rfl
lemma icast_int:icast ℤ P=P:=by
  ext i j;simp [icast_apply]
end icast
section
variable {A:Type*} [AddCommGroup A]
end
section
variable {R:Type*} [Ring R] {f:ℤ→R}
end
open fwdDiff
lemma IsMahler.icast {f:ℤ→Matrix ι κ ℤ} (h:IsMahler m f) (R:Type*) [Ring R] :
    IsMahler m (fun x=>icast R (f x)) :=
  h.post _ (fun _ _=>by ext;simp [icast_apply])
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Real Matrix Square
variable {S A:Type*}
def zHeight (P:Matrix S S ℤ):=rowHt (icast ℚ P)
lemma zHeight_nonneg (P:Matrix S S ℤ):0≤zHeight P:=rowHt_nonneg _
section
variable [Finite S] (P Q:Matrix S S ℤ)
lemma zHeight_zero:zHeight (0:Matrix S S ℤ)=0:=by
  have e:icast ℚ (0:Matrix S S ℤ)=0:=by ext;simp [icast_apply]
  rw [zHeight,e,rowHt_zero]
end
section
variable [Fintype S]
lemma zHeight_le {P:Matrix S S ℤ} {r:ℝ} :
    zHeight P≤r↔0≤r ∧ ∀ i,(∑ j, |(P i j:ℝ)|)≤exp r:=by
  simp [zHeight,rowHt_le,icast_apply]
end
end OAI.NumberTheory.RankCircuits.Pas
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
variable {G:Scale} {P:NSA.Obj.{0}} {labels:HFinset P} {D:G.R} {κ:Sig G}
variable (q:QBar G P labels D κ) {w:κ.Wire} {p} (hp:p∈labels)
include hp
lemma red_join (A B:q.C.Zone w)
    (i:q.red p (A⊓B)=q.red p A⊓q.red p B) :
    q.red p (A⊔B)=q.red p A⊔q.red p B:=by
  symm
  apply Zone.eq_of_le_of_dim_ge (sup_le (q.red_mono _ le_sup_left) (q.red_mono _ le_sup_right))
  have d:=Zone.dim_inf_add_sup (q.red p A) (q.red p B)
  rw [← i,q.dim_red_pos hp,q.dim_red_pos hp,q.dim_red_pos hp,
    ← mul_add,← Zone.dim_inf_add_sup,mul_add] at d
  rw [q.dim_red_pos hp,add_left_cancel d]
lemma red_hem {L U E T:q.C.Zone w} {l u e t:q.H.Zone w}
    (cold:L=U⊓E) (hot:l=u⊓e) (den:q.red p E=e)
    (lo:q.red p (L⊓T)=l⊓t) (hi:q.red p (U⊓T)=u⊓t) :
    q.red p ((U⊓T)⊔E)=(u⊓t)⊔e:=by
  rw [red_join q hp,hi,den]
  rw [hi,den,inf_right_comm U,← cold,lo,hot,inf_right_comm]
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits.NSA
scoped instance indexLaw:Law Obj.{0} (internalSpace Dyn.{1}) :=
  ⟨fun a=>ibox (A:=fixed (Type 0)) a⟩
scoped instance indexAllLegal:AllLegal Obj.{0} :=
  ⟨fun a P=>(plot_internal (A:=fixed (Type 0)) (fun _:P=>a)).mpr (isInternal_const P a)⟩
lemma plot_push_index {P:Probe} {Γ:Type*} {e:P→Transfer.Prog.Env Γ}
    {J:P→Obj.{0}} (he:Plot e) (hJ:Plot (fun p=>(J p:(fixed (Type 0)).El))) :
    Plot (fun p=>Transfer.Prog.push Γ (fun _=>Type) (fixed (Type 0)) (e p) (J p)) :=
  Transfer.Prog.plot_push Γ (fun _=>Type) he hJ
end OAI.NumberTheory.EllipticRank.FQ
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Space
open OAI.NumberTheory.RankCircuits Cardinal
variable {n:ℕ}
lemma cp (p:Nat.Primes):Space (n+1) (Cp p):=by
  unfold Space
  rw [EC.mk_Cp, ← mk_real]
  exact real
lemma ainf (p:Nat.Primes):Space (n+2) (Ainf p) :=
  inj (fun x i=>W.ghost i x) (.arrow .countable (cp p)) fun _ _ h=>W.ext (congrFun h)
end Space
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
open scoped Pointwise in
lemma dilate (F:Frame S) (b:Band) {d:ℝ} (hd:0<d) :
    d•F.slab b=F.slab (b.scale d):=by
  have h (q:F.M):d•q∈F.slab (b.scale d)↔q∈F.slab b:=by
    change d*q.fst∈b.scale d↔_
    exact b.mul_mem_scale hd _
  ext q
  constructor
  · rintro ⟨x,m,rfl⟩
    exact (h x).mpr m
  · intro m
    exact ⟨d⁻¹•q,(h _).mp (by rwa [smul_inv_smul₀ hd.ne']),smul_inv_smul₀ hd.ne' q⟩
lemma divisor_pos (b:Band) {k:ℝ} (hk:1<k):0<factor b k:=add_pos b.pos' (div_pos (half_pos (sub_pos.mpr b.lt)) (sub_pos.mpr hk))
def Fits (a:Entry K) (B:Band) (j:ℤ) (p:Nat.Primes) :=
  Unram K p∧(B.scale ((p.val:ℝ)^j)).Inside a.band
variable {e:I→Entry K} {b:Band} {j:ℤ} {k:ℝ}
lemma Fits.unique {B} (sep:Separate e) {i i'}
    (h:Fits (e i) B j p) (h':Fits (e i') B j p)
    (eqn:(e i).color=(e i').color):i=i':=by
  by_contra ne
  obtain ⟨x,hx⟩:=Set.nonempty_Ioo.mpr (B.scale ((p.val:ℝ)^j)).lt
  exact Set.disjoint_left.mp (sep ne eqn) (h.2.subset hx) (h'.2.subset hx)
def coin (b:Band) (k:ℝ) (j:ℤ) (a:Entry K) (p:Nat.Primes) :=
  a.order*Shadow.toll p j/factor b k
lemma reward_coin [PrismAPI] [IsGalois ℚ K] {x:Desk P α} {a:Entry K}
    {v:FinPlace K} (hk:1<k)
    (h:Fits a (expand b k hk) j v.1) {σ}
    (col:frobeniusAt v.2^j*σ=a.color)
    {f:α→𝓞 K} (tag:x.Tagged a f) :
    Reward x b (hue σ ∘ f) v (coin b k j a v.1):=by
  let F:Frame S:=Classical.ofNonempty
  have nn:0≤coin b k j a v.1:=div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Shadow.toll_pos _ _).le) (divisor_pos b hk).le
  rcases nn.eq_or_lt with hz|pos
  · exact .inl hz.symm
  · refine .inr ⟨pos,k,hk,F,?_⟩
    rw [coin,mul_div_cancel₀ _ (divisor_pos b hk).ne']
    refine Shadow.norm_tag h.1 _ F (F.slab_cell _) j σ a.order f ?_
    rw [col,dilate F _ (Model.scale_pos _ _)]
    exact tag v _ _ h.2
lemma palette [PrismAPI] [IsGalois ℚ K] [Fintype I] {s:I→Finset Nat.Primes}
    (hk:1<k) (sep:Separate e)
    (fits:∀ i, ∀ p∈s i,Fits (e i) (expand b k hk) j p)
    (r:ℝ) (le:r≤wt K * ∑ i, ∑ p∈s i,coin b k j (e i) p) :
    ∃ σ,Offer P e b σ r:=by
  classical
  let ps:=Finset.univ.biUnion s
  let vs:Finset (FinPlace K):=ps.sigma (fun _=>Finset.univ)
  let ok (σ:Gal(K/ℚ)) (v:FinPlace K) (i:I) :=
    v.1∈s i∧frobeniusAt v.2^j*σ=(e i).color
  let c i p:=coin b k j (e i) p
  let m σ v := ∑ i,if ok σ v i then c i v.1 else 0
  have across (v:FinPlace K) (i:I) :
      (∑ σ,if ok σ v i then c i v.1 else 0) =
        if v.1∈s i then c i v.1 else 0:=by
    by_cases hv:v.1∈s i
    · simp [ok,hv, ← eq_inv_mul_iff_mul_eq]
    · simp [ok,hv]
  let D:ℝ:=Module.finrank ℚ K
  have up (i:I) :
      (∑ v∈vs,if v.1∈s i then c i v.1 else 0) =
        D * ∑ p∈s i,c i p:=by
    have fil:ps.filter (· ∈ s i)=s i:=by
      ext p
      exact Finset.mem_filter.trans (and_iff_right_of_imp fun h =>
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
    rw [Finset.sum_sigma]
    simp only [FinEmb,Finset.sum_const,Finset.card_univ,Embeddings.card,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_filter,fil,D]
  have total : ∑ _σ:Gal(K/ℚ),r ≤ ∑ σ,wt K * ∑ v∈vs,m σ v:=by
    have point (v) : ∑ σ,m σ v = ∑ i,if v.1∈s i then c i v.1 else 0:=by
      unfold m
      rw [Finset.sum_comm]
      simp_rw [across]
    rw [← Finset.mul_sum,Finset.sum_comm]
    simp_rw [point]
    rw [Finset.sum_comm]
    simp_rw [up]
    rw [← Finset.mul_sum,mul_left_comm,Finset.sum_const,Finset.card_univ,
      ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)
  obtain ⟨σ,-,hs⟩:=Finset.exists_le_of_sum_le Finset.univ_nonempty total
  refine ⟨σ, ?_⟩
  intro α x f tag
  refine ⟨vs,m σ,?_,hs⟩
  intro v _
  by_cases h:∃ i,ok σ v i
  · obtain ⟨i,hi⟩:=h
    have eqn (l):ok σ v l↔l=i :=
      ⟨fun hl=>Fits.unique sep (fits l _ hl.1) (fits i _ hi.1) (hl.2.symm.trans hi.2),
        by rintro rfl;exact hi⟩
    simpa [m,eqn,c] using reward_coin hk (fits _ _ hi.1) hi.2 (tag i)
  · exact .inl (by simp [m,not_exists.mp h])
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
open Filter Real
structure Divisor (K:Type*) [Field K] where
  val:Place K→ℝ
  cofinite:∀ᶠ v in cofinite,val v=0
  consistent:∀ {v w:Place K},v.abs=w.abs→val v=val w
  realized:∀ v:FinPlace K, ∃ x:K, ‖v.2 x‖ = exp (val (.fin v))
namespace Divisor
section
omit [NumberField K]
instance:CoeFun (Divisor K) fun _=>Place K→ℝ:=⟨val⟩
lemma injective:Function.Injective (α:=Divisor K) val:=by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl
lemma ext {a b:Divisor K} (h:∀ v,a v=b v):a=b :=
  injective (funext h)
instance:Zero (Divisor K):=⟨{
  val:=fun _=>0
  cofinite:=by simp
  consistent:=by simp
  realized:=fun _=>⟨1,by simp⟩
}⟩
instance:Add (Divisor K):=⟨fun a b=>{
  val:=fun v=>a v+b v
  cofinite:=by filter_upwards [a.cofinite,b.cofinite];simp +contextual
  consistent:=by intro _ _ h;rw [a.consistent h,b.consistent h]
  realized:=by
    intro v
    obtain ⟨x,hx⟩:=a.realized v
    obtain ⟨y,hy⟩:=b.realized v
    exact ⟨x*y,by rw [map_mul,norm_mul,hx,hy,exp_add]⟩
}⟩
instance:Neg (Divisor K):=⟨fun a=>{
  val:=fun v => -a v
  cofinite:=by simpa using a.cofinite
  consistent:=by intro _ _ h;rw [a.consistent h]
  realized:=by
    intro v
    obtain ⟨x,hx⟩:=a.realized v
    exact ⟨x⁻¹,by rw [map_inv₀,norm_inv,hx,exp_neg]⟩
}⟩
variable (a b:Divisor K) (v:Place K)
@[simp] lemma zero_apply:(0:Divisor K) v=0:=rfl
@[simp] lemma add_apply:(a+b) v=a v+b v:=rfl
@[simp] lemma neg_apply:(-a) v = -a v:=rfl
instance:AddCommGroup (Divisor K):={
  nsmul:=nsmulRec
  zsmul:=zsmulRec
  zero_add:=by intros;apply Divisor.ext;intro;simp
  , add_zero:=by intros;apply Divisor.ext;intro;simp
  , add_assoc:=by intros;apply Divisor.ext;intro;simp [add_assoc]
  , add_comm:=by intros;apply Divisor.ext;intro;simp [add_comm]
  neg_add_cancel:=by intros;apply Divisor.ext;intro;simp
}
def eval (v:Place K):Divisor K →+ ℝ where
  toFun a:=a v
  map_zero':=rfl
  map_add' _ _:=rfl
@[simp] lemma eval_apply:eval v a=a v:=rfl
@[simp] lemma sub_apply:(a-b) v=a v - b v:=map_sub (eval v) a b
@[simp] lemma nsmul_apply (n:ℕ):(n•a) v=n•a v:=map_nsmul (eval v) n a
@[simp] lemma zsmul_apply (n:ℤ):(n•a) v=n•a v:=map_zsmul (eval v) n a
@[simp] lemma sum_apply {ι:Type*} (s:Finset ι) (f:ι→Divisor K) :
    (∑ i∈s,f i) v = ∑ i∈s,f i v:=map_sum (eval v) f s
instance:LE (Divisor K):=⟨fun a b=>a.val≤b.val⟩
instance:LT (Divisor K):=⟨fun a b=>a.val<b.val⟩
instance:Max (Divisor K):=⟨fun a b=>{
  val:=fun v=>max (a v) (b v)
  cofinite:=by filter_upwards [a.cofinite,b.cofinite];simp +contextual
  consistent:=by intro _ _ h;rw [a.consistent h,b.consistent h]
  realized:=by
    intro v
    rcases max_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h];exact a.realized v
    · rw [h];exact b.realized v
}⟩
instance:Min (Divisor K):=⟨fun a b=>{
  val:=fun v=>min (a v) (b v)
  cofinite:=by filter_upwards [a.cofinite,b.cofinite];simp +contextual
  consistent:=by intro _ _ h;rw [a.consistent h,b.consistent h]
  realized:=by
    intro v
    rcases min_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h];exact a.realized v
    · rw [h];exact b.realized v
}⟩
instance:Lattice (Divisor K) :=
  injective.lattice _ .rfl .rfl (fun _ _=>rfl) (fun _ _=>rfl)
instance:IsOrderedAddMonoid (Divisor K) :=
  Function.Injective.isOrderedAddMonoid val (fun _ _=>rfl) .rfl
lemma le_iff:a≤b ↔ ∀ v,a v≤b v := .rfl
@[simp] lemma sup_apply:(a⊔b) v=max (a v) (b v):=rfl
@[simp] lemma inf_apply:(a⊓b) v=min (a v) (b v):=rfl
lemma arch_fin_ne (σ:Arch K) (w:FinPlace K) :
    (Place.arch σ).abs≠(Place.fin w).abs:=by
  intro h
  have:(w.1.val:ℝ)=(w.1.val:ℝ)⁻¹:=by
    simpa [cp_norm_p] using congr($h (w.1.val:K))
  have hgt:(1:ℝ)<w.1.val:=by exact_mod_cast w.1.prop.one_lt
  exact ((inv_lt_one_of_one_lt₀ hgt).trans hgt).ne' this
def Cost (a:Divisor K) (x:K):=∀ v:Place K,v.abs x≤exp (a v)
@[simp] lemma cost_zero:a.Cost 0:=fun v=>by rw [map_zero];positivity
@[simp] lemma cost_neg {x:K}:a.Cost (-x)↔a.Cost x:=by simp [Cost]
lemma Cost.mono {a b:Divisor K} {x:K} (h:a.Cost x) (hle:a≤b) :
    b.Cost x:=fun v=>(h v).trans (exp_le_exp.mpr (hle v))
lemma Cost.mul {a b:Divisor K} {x y:K} (hx:a.Cost x) (hy:b.Cost y) :
    (a+b).Cost (x*y):=by
  intro v
  rw [map_mul,add_apply,exp_add]
  exact mul_le_mul (hx v) (hy v) (v.abs.nonneg _) (exp_pos _).le
end
def degree:Divisor K →+ ℝ where
  toFun a:=psum a
  map_zero':=by simp [psum]
  map_add' a b:=psum_add a.cofinite b.cofinite
def deg (a:Divisor K):ℝ:=degree a
lemma deg_def (a:Divisor K):a.deg=psum a:=rfl
@[simp] lemma degree_apply (a:Divisor K):degree a=a.deg:=rfl
@[simp] lemma deg_zero:(0:Divisor K).deg=0:=map_zero degree
@[simp] lemma deg_add (a b:Divisor K):(a+b).deg=a.deg+b.deg:=map_add degree a b
@[simp] lemma deg_neg (a:Divisor K):(-a).deg = -a.deg:=map_neg degree a
@[simp] lemma deg_sub (a b:Divisor K):(a-b).deg=a.deg - b.deg:=map_sub degree a b
@[simp] lemma deg_sum {ι:Type*} (s:Finset ι) (f:ι→Divisor K) :
    (∑ i∈s,f i).deg = ∑ i∈s,(f i).deg:=map_sum degree f s
lemma deg_mono:Monotone (deg (K:=K)) :=
  fun a b h=>psum_mono a.cofinite b.cofinite h
def prin (x:K):Divisor K where
  val v:=log (v.abs x)
  cofinite:=cofinite_log x
  consistent:=by intro _ _ h;rw [h]
  realized v:=by
    by_cases h:x=0
    · exact ⟨1,by simp [h]⟩
    · exact ⟨x,(exp_log ((Place.fin v).abs.pos h)).symm⟩
lemma prin_apply (x:K) (v:Place K):prin x v=log (v.abs x):=rfl
@[simp] lemma prin_zero:prin (0:K)=0:=by apply Divisor.ext;intro;simp [prin_apply]
@[simp] lemma prin_one:prin (1:K)=0:=by apply Divisor.ext;intro;simp [prin_apply]
@[simp] lemma prin_neg (x:K):prin (-x)=prin x:=by apply Divisor.ext;intro;simp [prin_apply]
@[simp] lemma prin_inv (x:K):prin (x⁻¹) = -prin x:=by apply Divisor.ext;intro;simp [prin_apply]
@[simp] lemma prin_pow (x:K) (n:ℕ):prin (x^n)=n•prin x:=by
  apply Divisor.ext;intro;simp [prin_apply,log_pow]
lemma prin_mul {x y:K} (hx:x≠0) (hy:y≠0):prin (x*y)=prin x+prin y:=by
  apply Divisor.ext;intro v
  rw [prin_apply,map_mul,log_mul (v.abs.pos hx).ne' (v.abs.pos hy).ne']
  rfl
lemma cost_iff {a:Divisor K} {x:K} (hx:x≠0):a.Cost x↔prin x≤a :=
  forall_congr' fun v=>(log_le_iff_le_exp (v.abs.pos hx)).symm
lemma cost_prin (x:K):(prin x).Cost x:=by
  classical
  exact if hx:x=0 then by simp [hx] else (cost_iff hx).mpr le_rfl
@[simp] lemma deg_prin (x:K):(prin x).deg=0:=psum_log x
lemma Cost.deg_nonneg {a:Divisor K} {x:K} (h:a.Cost x) (hx:x≠0):0≤a.deg:=by
  simpa using deg_mono ((cost_iff hx).mp h)
def arch' (r:ℝ):Divisor K where
  val
    | .arch _=>r
    | .fin _=>0
  cofinite:=(cofinite_place _).mpr (Eventually.of_forall fun _=>rfl)
  consistent:=by
    rintro (σ|v) (τ|w) h
    · rfl
    · exact (arch_fin_ne _ _ h).elim
    · exact (arch_fin_ne _ _ h.symm).elim
    · rfl
  realized _:=⟨1,by simp⟩
def arch:ℝ →+ Divisor K where
  toFun:=arch'
  map_zero':=by apply Divisor.ext;intro v;cases v <;> rfl
  map_add' x y:=by apply Divisor.ext;intro v;cases v <;> simp [arch']
@[simp] lemma arch_arch (r:ℝ) (σ:Arch K):arch r (.arch σ)=r:=rfl
@[simp] lemma arch_fin (r:ℝ) (v:FinPlace K):arch r (.fin v)=0:=rfl
lemma arch_mono:Monotone (arch (K:=K)):=by
  intro x y h v
  cases v <;> simp [h]
@[simp] lemma deg_arch (r:ℝ):(arch (K:=K) r).deg=r:=by
  rw [deg_def,psum_finite ∅ (by simp)]
  simp [Arch,Embeddings.card,Module.finrank_pos.ne']
lemma cost_arch {r:ℝ} {x:K} :
    (arch r).Cost x↔IsIntegral ℤ x ∧ ∀ σ:Arch K, ‖σ x‖ ≤ exp r:=by
  constructor
  · intro h
    exact ⟨integral_of_fin fun p v=>by simpa using h (.fin ⟨p,v⟩),fun σ=>h (.arch σ)⟩
  · rintro ⟨hx,h⟩ (σ|v)
    · exact h σ
    · simpa using! finEmb_norm_le_one v.2 ⟨x,hx⟩
lemma cost_sum {a:Divisor K} {ι:Type*} (s:Finset ι) (x:ι→K)
    (hx:∀ i∈s,a.Cost (x i)) :
    (a+arch (log s.card)).Cost (∑ i∈s,x i):=by
  rcases Finset.eq_empty_or_nonempty s with rfl|hne
  · simp
  rintro (σ|v)
  · rw [add_apply,arch_arch,Place.arch_abs,map_sum,exp_add,exp_log (by exact_mod_cast hne.card_pos)]
    refine (norm_sum_le ..).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi=>hx i hi (.arch σ)
  · rw [add_apply,arch_fin,add_zero,Place.fin_abs,map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun i hi =>
      (Place.fin_abs v _).ge.trans (hx i hi (.fin v))
lemma Cost.add {a:Divisor K} {x y:K} (hx:a.Cost x) (hy:a.Cost y) :
    (a+arch (log 2)).Cost (x+y):=by
  simpa using cost_sum Finset.univ ![x,y] (by intro i _;fin_cases i <;> assumption)
def bill (x:K):Divisor K:=prin x⊔0
lemma bill_nonneg (x:K):0≤bill x:=le_sup_right
lemma cost_bill (x:K):(bill x).Cost x:=(cost_prin x).mono le_sup_left
lemma Cost.bill_le {a:Divisor K} {x:K} (h:a.Cost x) (ha:0≤a) :
    bill x≤a:=by
  refine sup_le ?_ ha
  by_cases hx:x=0
  · simpa [hx] using ha
  exact (cost_iff hx).mp h
@[simp] lemma bill_zero:bill (0:K)=0:=by simp [bill]
@[simp] lemma bill_one:bill (1:K)=0:=by simp [bill]
@[simp] lemma bill_neg (x:K):bill (-x)=bill x:=by simp [bill]
lemma bill_inv (x:K):bill x⁻¹=bill x - prin x:=by
  apply Divisor.ext;intro v
  simp [bill]
  rcases le_total (prin x v) 0 with h|h <;> simp [h]
@[simp] lemma bill_pow (x:K) (n:ℕ):bill (x^n)=n•bill x:=by
  apply Divisor.ext;intro v
  simp [bill,nsmul_eq_mul,mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
lemma bill_mul_le (x y:K):bill (x*y)≤bill x+bill y :=
  ((cost_bill x).mul (cost_bill y)).bill_le (add_nonneg (bill_nonneg x) (bill_nonneg y))
lemma bill_apply (x:K) (v:Place K):bill x v=posLog (v.abs x):=by
  simp [bill,prin_apply,posLog,max_comm]
lemma ht_eq (x:K):ht x=(bill x).deg:=by simp only [ht, ← bill_apply,deg_def]
lemma Cost.ht_le {a:Divisor K} {x:K} (h:a.Cost x) (ha:0≤a) :
    ht x≤a.deg:=by
  rw [ht_eq];exact deg_mono (h.bill_le ha)
end Divisor
open Divisor
lemma ht_nonneg (x:K):0≤ht x :=
  psum_nonneg fun _=>posLog_nonneg
@[simp] lemma ht_zero:ht (0:K)=0:=by simp [ht_eq]
@[simp] lemma ht_one:ht (1:K)=0:=by simp [ht_eq]
@[simp] lemma ht_neg (x:K):ht (-x)=ht x:=by simp [ht_eq]
@[simp] lemma ht_inv (x:K):ht x⁻¹=ht x:=by simp [ht_eq,bill_inv]
@[simp] lemma ht_pow (x:K) (n:ℕ):ht (x^n)=n*ht x:=by
  rw [ht_eq,ht_eq,bill_pow, ← nsmul_eq_mul]
  exact map_nsmul degree _ _
lemma ht_mul_le (x y:K):ht (x*y)≤ht x+ht y:=by
  simpa [ht_eq] using deg_mono (bill_mul_le x y)
lemma ht_div_le (x y:K):ht (x/y)≤ht x+ht y:=by
  simpa [div_eq_mul_inv] using ht_mul_le x y⁻¹
lemma Divisor.log_nat_nonneg (n:ℕ):0≤log n:=by
  rcases n with _|n
  · simp
  · exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
lemma ht_sum_le {ι:Type*} (s:Finset ι) (x:ι→K) :
    ht (∑ i∈s,x i) ≤ ∑ i∈s,ht (x i)+log s.card:=by
  have h i (hi:i∈s):(∑ j∈s,bill (x j)).Cost (x i) :=
    (cost_bill _).mono (Finset.single_le_sum (fun j _=>bill_nonneg (x j)) hi)
  have h':=(cost_sum s x h).ht_le (add_nonneg (Finset.sum_nonneg fun _ _=>bill_nonneg _)
    (by simpa using arch_mono (K:=K) (log_nat_nonneg s.card)))
  simpa [ht_eq] using h'
lemma ht_add_le (x y:K):ht (x+y)≤ht x+ht y+log 2:=by
  simpa using ht_sum_le Finset.univ ![x,y]
lemma ht_sub_le (x y:K):ht (x-y)≤ht x+ht y+log 2:=by
  simpa [sub_eq_add_neg] using ht_add_le x (-y)
lemma Divisor.bill_natCast (n:ℕ):bill (n:K)=arch (log n):=by
  apply Divisor.ext;intro v
  cases v with
  | arch σ=>simp [bill,prin_apply,log_nat_nonneg]
  | fin v =>
    rw [bill_apply,Place.fin_abs,arch_fin]
    apply max_eq_left
    exact log_nonpos (norm_nonneg _)
      (by exact finEmb_norm_le_one v.2 n)
lemma ht_natCast (n:ℕ):ht (n:K)=log n:=by simp [ht_eq,bill_natCast]
lemma ht_intCast (n:ℤ):ht (n:K)=log n:=by
  cases n with
  | ofNat=>simpa using ht_natCast _
  | negSucc n =>
    rw [Int.negSucc_eq,Int.cast_neg,ht_neg,Int.cast_neg,log_neg_eq_log]
    exact_mod_cast ht_natCast (K:=K) (n+1)
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter Real
def adelicCost (K:Type*) [Field K] [NumberField K]:ℝ :=
  100*(1+log (finrank ℚ K))^2+rdLog K
class PlaceAPI:Prop where
  approx {K:Type} [Field K] [NumberField K] (a:Divisor K) (ha:adelicCost K≤a.deg)
    (b:Place K→K) (hb:∀ᶠ v in cofinite,b v=0)
    (hb':∀ {v w:Place K},v.abs=w.abs→b v=b w) :
    ∃ x≠0, ∀ v:Place K,v.abs (x - b v)≤exp (a v)
  unram_iff {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p:Nat.Primes} (v:FinEmb K p) :
    Unram K p ↔ ∀ σ,IsInertia v σ→σ=1
  unram_norm {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p:Nat.Primes} (h:Unram K p) (v:FinEmb K p) {x:K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val:ℝ)⁻¹
  frobeniusAt_spec {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p:Nat.Primes} (v:FinEmb K p) :
    IsFrobenius v (frobeniusAt v)
  eq_frobeniusAt {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p:Nat.Primes} (h:Unram K p) {v:FinEmb K p} {σ} (hσ:IsFrobenius v σ) :
    σ=frobeniusAt v
  frobeniusAt_norm {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p:Nat.Primes} (v:FinEmb K p) (x:K) :
    ‖v (frobeniusAt v x)‖ = ‖v x‖
  diffLog_le (K:Type) [Field K] [NumberField K] [IsGalois ℚ K] (p:Nat.Primes) :
    diffLog K p≤log p.val - log ‖(finrank ℚ K:Cp p)‖
  rdLog_le (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s:Finset Nat.Primes) (hs:∀ p,p∉s→Unram K p) :
    rdLog K≤log (finrank ℚ K) + ∑ p∈s,log p.val
  exists_split (K:Type) [Field K] [NumberField K] (n:ℕ) :
    ∃ p:Nat.Primes,n<p.val ∧ ∃ (v:FinEmb K p) (ρ:𝓞 K →+* ZMod p.val),
      ∀ x:𝓞 K, ‖v x - (ρ x).val‖ < 1
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
lemma diffLog_nonneg (K:Type*) [Field K] [NumberField K] (p:Nat.Primes) :
    0≤diffLog K p:=by
  rw [diffLog,cp_norm_int]
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _)))
    (by positivity)
lemma Unram.diffLog_eq (h:Unram K p):diffLog K p=0:=by
  rw [diffLog,cp_norm_int_unit.mpr h];simp
lemma cofinite_unram (K:Type*) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite,Unram K p:=by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  rw [Unram, ← Int.dvd_natAbs,Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp
lemma rdLog_sum (s:Finset Nat.Primes) (hs:∀ p,p∉s→Unram K p) :
    rdLog K = ∑ p∈s,diffLog K p:=by
  have h:=rat_product_formula (discr K)
  simp only [Rat.cast_intCast] at h
  rw [finsum_eq_sum_of_support_subset _ (s:=s)] at h
  · rw [rdLog,eq_neg_of_add_eq_zero_left h]
    simp [diffLog, ← Finset.sum_div]
  · intro p hp
    by_contra hn
    exact hp (by beta_reduce;rw [cp_norm_int_unit.mpr (hs p hn),log_one])
section
variable {F:Type} [Field F] [NumberField F] [PlaceAPI]
lemma Divisor.small (a:Divisor F) (ha:adelicCost F≤a.deg) :
    ∃ x≠0,a.Cost x:=by
  simpa only [Cost,sub_zero] using PlaceAPI.approx a ha (fun _=>0) (by simp) (by simp)
end
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
open Real PNT
structure Pitch where
  η:ℝ
  pos:0<η
  small:η≤1/4
namespace Pitch
variable (d:Pitch)
def k:=1+d.η
lemma wide:1<d.k:=lt_add_of_pos_right _ d.pos
lemma kp:0<d.k:=zero_lt_one.trans d.wide
def δ:=log (1+d.η^2)
lemma depth:0<d.δ:=log_pos (lt_add_of_pos_right _ (sq_pos_of_pos d.pos))
lemma depth_le:d.δ≤d.η^2:=by
  unfold δ
  linarith [log_le_sub_one_of_pos (show 0<1+d.η^2 by positivity)]
def tube (t:ℝ):Band :=
  ⟨exp t,exp (t+d.δ),exp_pos _,exp_lt_exp.mpr (lt_add_of_pos_right _ d.depth)⟩
lemma a (t:ℝ):(d.tube t).a=exp t:=rfl
lemma b (t:ℝ):(d.tube t).b=exp t*(1+d.η^2):=by
  simp [tube,δ,exp_add,exp_log (show 0<1+d.η^2 by positivity)]
lemma ell (t:ℝ):(d.tube t).ell=d.δ:=by simp [tube,Band.ell_eq]
def bill:=1+d.η^2+d.η/2
lemma cost (t:ℝ):factor (d.tube t) d.k=exp t*d.bill:=by
  rw [factor,a,b,k,bill,add_sub_cancel_left]
  have:=d.pos
  field_simp
  ring
lemma bill_pos:0<d.bill:=by unfold bill;have:=d.pos;positivity
lemma bill_le:d.bill≤1+d.η:=by
  unfold bill
  nlinarith [d.small,d.pos]
def halo (t:ℝ):=expand (d.tube t) d.k d.wide
lemma fits (a:Entry K) (u:Unram K p) (t:ℝ) (j:ℤ)
    (l:log a.band.a+2*d.η≤(j:ℝ)*logp p+t)
    (r:(j:ℝ)*logp p+t≤log a.band.b - 2*d.η) :
    Fits a (d.halo t) j p:=by
  have p0:=Model.scale_pos p j
  have slack:log d.k≤d.η:=by
    simpa [k] using log_le_sub_one_of_pos d.kp
  refine ⟨u, ?_, ?_⟩
  · rw [← log_lt_log_iff a.band.pos (Band.pos _),Band.a_scale _ p0,
      log_mul p0.ne' (d.halo t).pos.ne',log_zpow]
    change _<(j:ℝ)*logp p+log (exp t/d.k)
    rw [log_div (exp_pos _).ne' d.kp.ne',log_exp]
    linarith [d.pos]
  · rw [← log_lt_log_iff (Band.pos' _) a.band.pos',Band.b_scale _ p0,
      log_mul p0.ne' (d.halo t).pos'.ne',log_zpow]
    change (j:ℝ)*logp p+log (exp _*d.k)<_
    rw [log_mul (exp_pos _).ne' d.kp.ne',log_exp]
    nlinarith [d.pos,d.small,d.depth_le]
lemma cofinite_all {g:Nat.Primes→Prop} (h:∀ᶠ p in cofinite,g p) (x:ℝ) :
    ∀ᶠ t in atTop, ∀ p,t+x<logp p → g p:=by
  rw [eventually_cofinite] at h
  obtain ⟨m,hm⟩:=(Set.Finite.image logp h).bddAbove
  filter_upwards [eventually_ge_atTop (m-x)] with t ht p hp
  by_contra np
  have:logp p ≤ m:=hm ⟨p,np,rfl⟩
  linarith
def lx (a:Band):=log a.a+2*d.η
def ly (a:Band):=log a.b - 2*d.η
def sky (a:Band) (t:ℝ):=primesOC (t + -d.ly a) (t + -d.lx a)
def soil (a:Band) (t:ℝ):=primesOC (t+d.lx a) (t+d.ly a)
lemma sky_fits (a:Entry K) :
    ∀ᶠ t in atTop, ∀ p∈d.sky a.band t,Fits a (d.halo t) (-1) p:=by
  filter_upwards [cofinite_all (cofinite_unram K) (-d.ly a.band)] with t ht p hp
  rw [sky,mem_primesOC,lx,ly] at hp
  apply d.fits _ (ht p hp.1) <;> push_cast <;> linarith
lemma soil_fits (a:Entry K) :
    ∀ᶠ t in atTop, ∀ p∈d.soil a.band t,Fits a (d.halo (-t)) 1 p:=by
  filter_upwards [cofinite_all (cofinite_unram K) (d.lx a.band)] with t ht p hp
  rw [soil,mem_primesOC,lx,ly] at hp
  apply d.fits _ (ht p hp.1) <;> push_cast <;> linarith
lemma sky_pay (pnt:Basic) (a:Entry K) :
    Tendsto (fun t => ∑ p∈d.sky a.band t,coin (d.tube t) d.k (-1) a p)
      atTop (𝓝 ((a.order:ℝ)*max 0 (exp (-d.lx a.band) - exp (-d.ly a.band))/d.bill)):=by
  rcases le_total (-d.ly a.band) (-d.lx a.band) with le|le
  · rw [max_eq_right (sub_nonneg.mpr (exp_le_exp.mpr le))]
    have g:=((pnt.tendsto_add_sum le).const_mul (a.order:ℝ)).div_const d.bill
    convert g using 1
    ext t
    simp only [sky,coin,Shadow.toll,cost]
    norm_num
    rw [← Finset.sum_div,← Finset.mul_sum]
    simp [logp,div_eq_mul_inv]
    ring
  · have empty (t:ℝ):d.sky a.band t = ∅ := by
      ext p
      simp [sky]
      intro h
      linarith
    rw [max_eq_left (sub_nonpos.mpr (exp_le_exp.mpr le))]
    simp [empty]
def limitPay (η:ℝ) (a:Entry K):ℝ :=
  (a.order:ℝ)*max 0
    (exp (-(log a.band.a+2*η)) - exp (-(log a.band.b - 2*η)))/(1+η^2+η/2)
lemma limitPay_zero (a:Entry K) :
    limitPay 0 a=(a.order:ℝ)*a.band.mu:=by
  simp [limitPay,exp_neg,exp_log a.band.pos,exp_log a.band.pos']
  exact .inl (max_eq_right a.band.mu_pos.le)
lemma choose_sky [Fintype I] (e:I→Entry K) {r:ℝ} (lt:r < mu e) :
    ∃ d:Pitch,r<wt K * ∑ i,limitPay d.η (e i):=by
  have h:Tendsto (fun η=>wt K * ∑ i,limitPay η (e i))
      (𝓝[>] 0) (𝓝 (wt K * ∑ i,limitPay 0 (e i))):=by
    apply ContinuousAt.continuousWithinAt
    unfold limitPay
    fun_prop (disch:=norm_num)
  simp_rw [limitPay_zero] at h
  obtain ⟨η,gt,η0,η1⟩:=((h.eventually (lt_mem_nhds lt)).and
    (Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num))).exists
  exact ⟨⟨η,η0,η1.le⟩,gt⟩
lemma sky_palette [Fintype I] [PrismAPI] [IsGalois ℚ K] (pnt:Basic)
    (P:Setup K S) {e:I→Entry K} (sep:Separate e)
    {r:ℝ} (lt:r < mu e) :
    ∃ d:Pitch, ∀ᶠ t in atTop, ∃ σ,Offer P e (d.tube t) σ r:=by
  obtain ⟨d,h⟩:=choose_sky e lt
  refine ⟨d, ?_⟩
  have lim:=(tendsto_finsetSum Finset.univ (fun i _=>d.sky_pay pnt (e i))).const_mul (wt K)
  filter_upwards [eventually_all.mpr (fun i=>d.sky_fits (e i)),
    lim.eventually (lt_mem_nhds h)] with t fits paid
  exact palette d.wide sep fits r paid.le
end Pitch
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
lemma patch_norm (M:Model S (Cp p)) (F:Frame S) (x:M.A)
    (loc:∀ r>(0:ℝ), ∃ b:Band,r∈b ∧ ‖M.act.e F (F.slab b) x‖ < 1)
    (b:Band) : ‖M.act.e F (F.slab b) x‖ < 1:=by
  let good:={b:Band // ‖M.act.e F (F.slab b) x‖ < 1}
  have cover:Set.Icc b.a b.b ⊆ ⋃ b:good,b.val.region:=by
    intro r hr
    obtain ⟨j,hj,h⟩:=loc r (b.pos.trans_le hr.1)
    exact Set.mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩
  obtain ⟨δ,pos,g⟩:=lebesgue_number_lemma_of_metric isCompact_Icc
    (fun _=>isOpen_Ioo) cover
  refine M.act.mesh F (F.slab_cell b) ⟨b.a,b.b,subset_rfl⟩ x (half_pos pos)
    (fun y => ‖y‖ < 1) (by simp) (fun _ _ i j =>
      (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt i j)) ?_
  rintro V cell sub ⟨q,qm⟩ c hc
  obtain ⟨⟨j,hj⟩,t⟩:=g q.fst ⟨(sub qm).1.le,(sub qm).2.le⟩
  have inc:V ⊆ F.slab j:=fun r m=>t
    ((dist_triangle_right r.fst q.fst c).trans_lt
      ((add_lt_add (hc _ m) (hc _ qm)).trans_le (by linarith)))
  have lim:=(M.contraction F cell _).trans_lt hj
  rwa [M.act.inter F cell (F.slab_cell j),Set.inter_eq_left.mpr inc] at lim
def Distinct (f:J→α→𝓞 K) (p:Nat.Primes) :=
  ∀ v:FinEmb K p, ∀ x y,(∀ j, ‖v (f j x) - v (f j y)‖ < 1)→x=y
lemma distinct_cofinite [Finite α] {f:J→α→𝓞 K} (h:Separates f) :
    ∀ᶠ p in cofinite,Distinct f p:=by
  have aux (x y:α) :
      ∀ᶠ p in cofinite, ∀ v:FinEmb K p,(∀ j, ‖v (f j x) - v (f j y)‖ < 1)→x=y:=by
    by_cases e:x=y
    · simp [e]
    have:∃ j,(f j x:K)≠f j y:=by
      by_contra! g
      exact e (h (funext (fun j=>Subtype.ext (g j))))
    obtain ⟨j,ne⟩:=this
    filter_upwards [(cofinite_finPlace _).mp ((cofinite_place _).mp
      (cofinite_abs_eq_one (sub_ne_zero.mpr ne)))] with p hp v lim
    have z : ‖v ((f j x:K) - f j y)‖ = 1:=hp v
    exact False.elim ((lim j).ne (by simpa using z))
  filter_upwards [eventually_all.mpr fun x=>eventually_all.mpr (aux x)] with p g
  exact fun v x y=>g x y v
lemma Distinct.hue {f:J→α→𝓞 K} (h:Distinct f p) (σ:Gal(K/ℚ)) :
    Distinct (fun j=>hue σ ∘ f j) p :=
  fun v=>h (v.comp σ.toAlgHom.toRingHom)
variable [PrismAPI] [IsGalois ℚ K]
lemma small_patch {x:Desk P α} {b:Band} {f:α→𝓞 K}
    (tag:x.Tag b f) (u:Unram K p) (v:FinEmb K p) (F:Frame S)
    (j:ℤ) (fix:frobeniusAt v^j=1)
    (r:ℝ) (h:(p.val:ℝ)^j*r∈b) :
    let w:=x.world ⟨p,v⟩
    ∃ c:Band,r∈c ∧
      ‖w.M.act.e F (F.slab c) (w.x.val (fun i=>v (f i)))‖ < 1:=by
  intro w
  obtain ⟨a,inc,m⟩:=Band.exists_inside h
  have pos:=Model.scale_pos p j
  let c:=a.scale (((p.val:ℝ)^j)⁻¹)
  have cancel:c.scale ((p.val:ℝ)^j)=a:=by
    rw [← Band.scale_mul a pos (inv_pos.mpr pos),mul_inv_cancel₀ pos.ne',Band.scale_one]
  refine ⟨c,(c.mul_mem_scale pos r).mp (by rwa [cancel]), ?_⟩
  refine (Shadow.norm_tag (v:=v) u w F (F.slab_cell c) j 1 1 f ?_).trans_lt
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by simpa using Shadow.toll_pos p j)))
  rw [dilate F _ pos,cancel,fix,mul_one]
  exact tag ⟨p,v⟩ F a inc
open Real
lemma extinct [Probing P] [WAPI] {x:Desk P α} {f:J→α→𝓞 K}
    {d:Pitch} {t:I→ℝ} (tag:∀ i j,x.Tag (d.tube (t i)) (f j))
    (u:Unram K p) (sep:Distinct f p)
    (cover:∀ z:ℝ, ∃ (i:I) (k:ℤ),
      z+k*((Nat.card Gal(K/ℚ):ℝ)*PNT.logp p)∈Set.Ioo (t i) (t i+d.δ)) :
    x.e=0:=by
  let v:FinEmb K p:=Classical.ofNonempty
  let w:=x.world ⟨p,v⟩
  let F:Frame S:=Classical.ofNonempty
  have:=x.finite
  refine Probing.quiet x ⟨p,v⟩ ?_
  refine World.Rules.quiet_mod (w:=w) (Probing.single x ⟨p,v⟩).forward
    (fun j a=>v (f j a)) (fun _ _=>finEmb_norm_le_one ..) F ?_ id (sep v)
  intro j b
  rw [World.N,Model.Symbol.eval,Model.Symbol.eval]
  apply patch_norm
  intro r pos
  obtain ⟨i,k,h⟩:=cover (log r)
  let l:=(Nat.card Gal(K/ℚ):ℤ)*k
  apply small_patch (tag i j) u v F l
  · simp [l,zpow_mul]
  · change exp (t i)<_∧_<exp (t i+d.δ)
    have pp:=Model.scale_pos p l
    rw [← lt_log_iff_exp_lt (mul_pos pp pos),← log_lt_iff_lt_exp (mul_pos pp pos),
      log_mul pp.ne' pos.ne',log_zpow]
    rw [show (l:ℝ)*log p.val+log r=log r+k*((Nat.card Gal(K/ℚ):ℝ)*PNT.logp p) by
      dsimp [l,PNT.logp];push_cast;ring]
    exact h
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
open Real
variable {x:Desk P α} {e:I→Entry K} {f:J→α→𝓞 K}
lemma width_exists [Finite α] [Finite J] (f:J→α→𝓞 K) :
    ∃ B:ℝ,0≤B ∧ ∀ j,Width (f j) B:=by
  let g (z:J×Arch K×α) := ‖z.2.1 (f z.1 z.2.2)‖
  obtain ⟨m,h⟩:=(Set.finite_range g).bddAbove
  refine ⟨max 0 m,le_max_left _ _, ?_⟩
  intro j σ a
  exact (h (Set.mem_range_self (j,σ,a))).trans
    ((le_max_right _ _).trans (add_one_le_exp _ |>.trans' (by linarith)))
variable [IsGalois ℚ K] [WAPI] [DeskTheory.Laws P] [Fintype J]
lemma tour {A:Type} [Fintype A]
    {b:A→Band} {σ:Gal(K/ℚ)} {r d B ε:ℝ}
    (q:∀ i,Offer P e (b i) σ r)
    (rate:∀ i,d≤r - (B+1)/(b i).a)
    (err:∀ i,Fintype.card J*(100*Real.exp (-1)/(b i).a)≤ε)
    (vine:Vineyard e x f) (hB:0≤B) (width:∀ j,Width (f j) B) :
    ∃ y h,Move x y d (Fintype.card A*ε) h ∧
      ∀ i j,y.Tag (b i) (hue σ ∘ f j):=by
  classical
  suffices ∀ s:Finset A, ∃ y h,Move x y d (s.card*ε) h ∧
      ∀ i∈s, ∀ j,y.Tag (b i) (hue σ ∘ f j) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty=>exact ⟨x,0,by simpa using Move.refl x d,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,h,m,ty⟩:=ih
    obtain ⟨z,n,tz⟩:=Offer.collection (q i) (m.keep vine) hB width le_rfl (rate i)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine ⟨z,_,m.trans (n.mono (err i) le_rfl),?_⟩
    intro l hl j
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact tz j
    · exact n.tag (ty l hl j)
variable [PrismAPI] [Fintype I]
lemma at_rate (pnt:PNT.Basic) (sep:Separate e)
    (vine:Vineyard e x f) (inj:Separates f)
    {d:ℝ} (lt:d < mu e) :
    d*x.e≤x.ht:=by
  obtain ⟨r,dr,hr⟩:=exists_between lt
  obtain ⟨p,late⟩:=Pitch.sky_palette pnt P sep hr
  have:=x.finite
  let src:=Sweep.prime (Nat.card Gal(K/ℚ)) (by exact_mod_cast Nat.card_pos) pnt
    (fun v=>Unram K v∧Distinct f v)
    ((cofinite_unram K).and (distinct_cofinite inj))
  obtain ⟨σ,v,A,fin,cover⟩:=src.cover p.δ p.depth (fun t σ=>Offer P e (p.tube t) σ r) late
  obtain ⟨B,hB,width⟩:=width_exists f
  let:=Fintype.ofFinite A
  have lim:Tendsto (fun ε:ℝ=>x.ht+Fintype.card A*ε) (𝓝[>] 0) (𝓝 x.ht):=by
    simpa using (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
      from tendsto_id'.mpr nhdsWithin_le_nhds).const_mul (Fintype.card A:ℝ)).const_add x.ht)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε (pos:0<ε)
  have ev:∀ᶠ t:ℝ in atTop,d≤r - (B+1)/exp t:=by
    have g:=((tendsto_const_nhds (x:=B+1)).div_atTop tendsto_exp_atTop).const_sub r
    rw [sub_zero] at g
    exact g.eventually (le_mem_nhds dr)
  have err:∀ᶠ t:ℝ in atTop,Fintype.card J*(100*exp (-1)/exp t)≤ε:=by
    have g:=((tendsto_const_nhds (x:=100*exp (-1))).div_atTop tendsto_exp_atTop).const_mul
      (Fintype.card J:ℝ)
    rw [mul_zero] at g
    exact g.eventually (ge_mem_nhds pos)
  obtain ⟨M,big⟩:=eventually_atTop.mp (ev.and err)
  obtain ⟨t,ht,c⟩:=cover M
  obtain ⟨y,h,m,tags⟩:=tour (fun i=>(ht i).2)
    (fun i=>(big _ (ht i).1).1) (fun i=>(big _ (ht i).1).2)
    vine hB width
  have hy:=extinct tags v.property.1 (v.property.2.hue σ) c
  have pay:=m.ht
  rw [hy,sub_zero] at pay
  linarith only [pay,y.ht_nonneg]
lemma high_sep (pnt:PNT.Basic) (sep:Separate e)
    (vine:Vineyard e x f) (inj:Separates f) :
    mu e*x.e≤x.ht :=
  le_of_tendsto ((show Tendsto id (𝓝[<] (mu e)) (𝓝 (mu e)) from
    tendsto_id'.mpr nhdsWithin_le_nhds).mul_const x.e)
    (eventually_mem_nhdsWithin.mono fun _ h=>at_rate pnt sep vine inj h)
omit [PrismAPI] [DeskTheory.Laws P] [Fintype I] [Fintype J] in
lemma image_vine {f:α→J→𝓞 K} (vine:Vineyard e x (Function.swap f))
    {y} (im:Image x f y) :
    Vineyard e y (fun j a=>a.val j) :=
  fun i j=>carry_tagged (im.carry.comp (fun z=>z j)) (vine i j)
lemma high (pnt:PNT.Basic) (sep:Separate e) {f:α→J→𝓞 K}
    (vine:Vineyard e x (Function.swap f)) :
    mu e*x.H f≤x.ht:=by
  obtain ⟨y,im⟩:=Grading.image x f
  rw [← im.e]
  exact (high_sep pnt sep (image_vine vine im) Subtype.val_injective).trans im.ht
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
open Real PNT
variable (d:Pitch)
lemma soil_pay (pnt:Basic) (a:Entry K) :
    Tendsto (fun t=>exp (-t)*d.bill *
        ∑ p∈d.soil a.band t,coin (d.tube (-t)) d.k 1 a p)
      atTop (𝓝 ((a.order:ℝ)*max 0 (a.band.ell - 4*d.η))):=by
  rw [show a.band.ell - 4*d.η=d.ly a.band - d.lx a.band by
    rw [Band.ell_eq,Pitch.lx,Pitch.ly];ring]
  convert (Reciprocal.tendsto_window pnt _ _).const_mul (a.order:ℝ) using 1
  ext t
  rw [Finset.mul_sum,Reciprocal.window,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [coin,d.cost,mul_div_cancel₀ _ (mul_pos (exp_pos _) d.bill_pos).ne']
  simp [Shadow.toll,logp,div_eq_mul_inv]
  left;ring
variable [Fintype I] {e:I→Entry K}
lemma ell_nonneg (e:I→Entry K):0≤ell e :=
  mul_nonneg (wt_pos K).le (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (e i).band.ell_pos.le)
lemma breadth_nonneg (e:I→Entry K):0≤breadth e:=by
  have:=wt_pos K
  unfold breadth
  positivity
lemma floor_le (e:I→Entry K)
    (be:breadth e*d.η≤1) (ee:ell e*d.η≤1) :
    d.bill*(ell e - 6)<wt K *
      ∑ i,((e i).order:ℝ)*max 0 ((e i).band.ell - 4*d.η):=by
  have b:1≤d.bill:=by unfold Pitch.bill;nlinarith [d.pos]
  calc
    _<ell e - breadth e*(4*d.η):=by
      linarith [mul_le_mul_of_nonneg_right d.bill_le (ell_nonneg e)]
    _≤_:=by
      rw [ell,breadth,mul_assoc (wt K), ← mul_sub,Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (wt_pos K).le
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
lemma soil_palette [PrismAPI] [IsGalois ℚ K] (pnt:Basic) (P:Setup K S)
    (sep:Separate e) (be:breadth e*d.η≤1) (ee:ell e*d.η≤1) :
    ∀ᶠ t in atTop, ∃ σ,Offer P e (d.tube (-t)) σ ((ell e - 6)/exp (-t)):=by
  have lim:=(tendsto_finsetSum Finset.univ
    (fun i=>fun _=>soil_pay d pnt (e i))).const_mul (wt K)
  filter_upwards [eventually_all.mpr (fun i=>d.soil_fits (e i)),
    lim.eventually (le_mem_nhds (floor_le d e be ee))] with t fits paid
  refine palette d.wide sep fits _ ((div_le_iff₀ (exp_pos _)).mpr ?_)
  rw [← Finset.mul_sum] at paid
  apply le_of_mul_le_mul_left _ d.bill_pos
  exact paid.trans (by ring_nf;exact le_rfl)
lemma wt_le_one:wt K≤1:=by
  unfold wt
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K))
lemma area (t:ℝ) :
    exp t*(d.tube t).mu=d.η^2/(1+d.η^2):=by
  rw [Band.mu,d.a,d.b]
  field_simp
  ring
lemma compare {a u w h k x y n:ℝ}
    (ap:0<a) (up:0≤u) (wp:0≤w) (wl:w≤1)
    (loss:x - y≤n*d.η^2)
    (bill:k - h+(-u/a)*(x-y)≤n*(d.η^2/a))
    (high:(d.η^2/(1+d.η^2))*(w*y)≤a*k)
    (nn:0≤n) :
    w*x≤n*((1+d.η^2)*(u+1)+d.η^2)+a*(h*((1+d.η^2)/d.η^2)):=by
  rw [div_mul_eq_mul_div,add_div' _ _ _ ap.ne', ← mul_div_assoc] at bill
  have z:(d.η^2/(1+d.η^2))*(w*y)≤a*h+n*d.η^2*(u+1):=by
    rw [div_le_div_iff_of_pos_right ap] at bill
    linarith only [bill,high,mul_le_mul_of_nonneg_left loss up]
  have change:w*(x-y)≤1*(n*d.η^2) :=
    (mul_le_mul_of_nonneg_left loss wp).trans
      (mul_le_mul_of_nonneg_right wl (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at z
  have ep:=sq_pos_of_pos d.pos
  rw [← mul_div_assoc,← mul_div_assoc,add_div' _ _ _ ep.ne',le_div_iff₀ ep]
  linarith only [z,mul_le_mul_of_nonneg_left change ep.le]
variable [Fintype J] [PrismAPI] [IsGalois ℚ K] [WAPI] [DeskTheory.Laws P]
variable {x:Desk P α} {f:J→α→𝓞 K}
lemma fresh_tag (pnt:Basic) (inj:Separates f) {b}
    (tag:∀ j,x.Tag b (f j)) :
    wt K*b.mu*x.e≤x.ht:=by
  let e:Unit→Entry K:=fun _=>⟨1,b,1⟩
  have s:Separate e:=fun _ _ ne=>(ne (Subsingleton.elim _ _)).elim
  simpa [mu,e] using high_sep pnt s (x:=x) (fun _ j=>tag j) inj
lemma harvest (pnt:Basic) (sep:Separate e)
    (vine:Vineyard e x f) (inj:Separates f)
    {B:ℝ} (hB:0≤B) (width:∀ j,Width (f j) B)
    (be:breadth e*d.η≤1) (ee:ell e*d.η≤1)
    {w u:ℝ} (hw:1≤w) (fee:100*exp (-w)≤d.η^2)
    (up:0≤u) (room:B - ell e+6+w≤u) :
    wt K*x.e≤Fintype.card J*((1+d.η^2)*(u+1)+d.η^2):=by
  set target:=Fintype.card J*((1+d.η^2)*(u+1)+d.η^2)
  have lim:=(tendsto_exp_neg_atTop_nhds_zero.mul_const
    (x.ht*((1+d.η^2)/d.η^2))).const_add target
  rw [zero_mul,add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [soil_palette d pnt P sep be ee] with t ht
  obtain ⟨σ,q⟩:=ht
  have rate : -u/exp (-t)≤(ell e - 6)/exp (-t) - (B+w)/(d.tube (-t)).a:=by
    rw [d.a,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (exp_pos _).le
  obtain ⟨y,m,tag⟩:=q.collection vine hB width hw rate
  refine compare d (y:=y.e) (k:=y.ht) (exp_pos _) up (wt_pos K).le wt_le_one
    ?_ ?_ ?_ (by positivity)
  · refine m.loss.trans ?_
    rw [Pitch.ell]
    gcongr
    exact d.depth_le
  · refine m.ht.trans ?_
    rw [d.a]
    gcongr
  · have inj':Separates (fun j=>hue σ ∘ f j) :=
      fun _ _ eqn=>inj (funext fun j=>hue_inj σ (congrFun eqn j))
    rw [← area d (-t),mul_assoc,mul_left_comm _ (wt K),← mul_assoc (wt K)]
    exact mul_le_mul_of_nonneg_left (fresh_tag pnt inj' tag) (exp_pos _).le
omit [PrismAPI] [WAPI] in
lemma log_big {D:ℝ} (hD:4≤D):1/2≤log D:=by
  have p:0<D:=by linarith
  have h:=log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at h
  linarith [inv_anti₀ (by norm_num) hD]
omit [PrismAPI] [WAPI] in
lemma fee_bound {D:ℝ} (hD:4≤D):100*exp (-(6*log D))≤(1/D)^2:=by
  have pos:0<D:=by linarith
  rw [exp_neg,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log pos]
  field_simp
  exact le_trans (by norm_num:(100:ℝ)≤4^4) (by gcongr)
omit [PrismAPI] [WAPI] in
lemma slack_bound {D L:ℝ} (hD:4≤D) (le:L≤D) :
    (1+(1/D)^2)*((L+6+6*log D)+1)+(1/D)^2≤L+100*log D:=by
  have pos:0<D:=by linarith
  have one:=log_big hD
  have l:(1/D)^2*L≤1:=by
    field_simp
    nlinarith
  have e:(1/D)^2≤1:=by field_simp;nlinarith
  linarith [mul_le_mul_of_nonneg_right e (show 0≤log D by linarith)]
lemma low_sep (pnt:Basic) (sep:Separate e)
    (vine:Vineyard e x f) (inj:Separates f)
    {B:ℝ} (hB:0≤B) (width:∀ j,Width (f j) B) :
    wt K*x.e≤Fintype.card J *
      (max 0 (B - ell e)+100*log (4+B+breadth e+ell e)):=by
  set D:=4+B+breadth e+ell e
  set L:=max 0 (B - ell e)
  have bn:=breadth_nonneg e
  have en:=ell_nonneg e
  have hD:4≤D:=by unfold D;linarith
  have pos:0<D:=by linarith
  have L0:0≤L:=le_max_left ..
  have LB:L≤B:=max_le hB (by linarith)
  let p:Pitch:=⟨1/D,by positivity,by gcongr⟩
  have tune (z:ℝ) (h:z≤D):z*p.η≤1:=by
    change z*(1/D)≤_
    field_simp
    exact h
  have w:1≤6*log D:=by linarith [log_big hD]
  exact (harvest p pnt sep vine inj hB width
    (tune _ (by unfold D;linarith)) (tune _ (by unfold D;linarith))
    w (fee_bound hD) (show 0≤L+6+6*log D by linarith)
    (by gcongr;exact le_max_right ..)).trans
      (mul_le_mul_of_nonneg_left (slack_bound hD (by unfold D;linarith)) (by positivity))
lemma low (pnt:Basic) (sep:Separate e) {f:α→J→𝓞 K}
    (vine:Vineyard e x (Function.swap f))
    {B:ℝ} (hB:0≤B) (width:∀ j,Width (fun a=>f a j) B) :
    wt K*x.H f≤Fintype.card J *
      (max 0 (B - ell e)+100*log (4+B+breadth e+ell e)):=by
  obtain ⟨y,im⟩:=Grading.image x f
  rw [← im.e]
  refine low_sep pnt sep (image_vine vine im) Subtype.val_injective hB ?_
  rintro j σ ⟨_,a,rfl⟩
  exact width j σ a
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Proof.Fieldwork
open NumberField Spectrum Real Filter
open scoped Topology
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {α I J:Type} [Fintype I] [Fintype J]
  {P:Setup K S}
  {e:I→Entry K} (d:Pitch)
  [PrismAPI] [WAPI] [Laws P]
lemma low_strict_sep {x:Desk P α} {f:J→α→𝓞 K}
    (pnt:PNT.Basic) (sep:Separate e)
    (vine:Vineyard e x f) (inj:Separates f)
    {B:ℝ} (hB:0≤B) (width:∀ j,Width (f j) B)
    (be:breadth e*d.η≤1) (ee:ell e*d.η≤1)
    {w} (hw:1≤w) (room:B+7+w≤ell e) :
    d.η^2/(1+d.η^2)*wt K*x.e ≤
      Fintype.card J*(100*exp (-w)):=by
  have lim:=(tendsto_exp_neg_atTop_nhds_zero.mul_const x.ht).const_add
    (Fintype.card J*(100*exp (-w)))
  rw [zero_mul,add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [soil_palette d pnt P sep be ee] with t ht
  obtain ⟨σ,q⟩:=ht
  have rate:wt K*(d.tube (-t)).mu ≤
      (ell e - 6)/exp (-t) - (B+w)/(d.tube (-t)).a:=by
    rw [d.a,← sub_div,le_div_iff₀' (exp_pos _),mul_left_comm,area]
    apply le_trans _ (show 1≤ell e - 6 - (B+w) by linarith)
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right wt_le_one (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨y,m,tag⟩:=q.collection vine hB width hw rate
  have pay:=fresh_tag pnt (fun _ _ eqn =>
    inj (funext fun j=>hue_inj σ (congrFun eqn j))) tag
  have z:=m.ht
  rw [d.a, ← mul_div_assoc,le_div_iff₀' (exp_pos _)] at z
  rw [← area d (-t)]
  change _≤_*(100*exp (-w))+exp (-t)*x.ht
  linarith only [z,mul_le_mul_of_nonneg_left pay (exp_pos (-t)).le]
lemma low_strict {x:Desk P α} {f:α→J→𝓞 K}
    (pnt:PNT.Basic) (sep:Separate e)
    (vine:Vineyard e x (Function.swap f))
    {B:ℝ} (hB:0≤B) (width:∀ j,Width (fun a=>f a j) B)
    (be:breadth e*d.η≤1) (ee:ell e*d.η≤1)
    {w} (hw:1≤w) (room:B+7+w≤ell e) :
    d.η^2/(1+d.η^2)*wt K*x.H f ≤
      Fintype.card J*(100*exp (-w)):=by
  obtain ⟨y,im⟩:=Grading.image x f
  rw [← im.e]
  refine low_strict_sep d pnt sep (image_vine vine im)
    Subtype.val_injective hB ?_ be ee hw room
  rintro j σ ⟨_,a,rfl⟩
  exact width j σ a
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
lemma highSub [PrismAPI] [WAPI] [IsGalois ℚ K] [DeskTheory.Laws P]
    (pnt:PNT.Basic)
    {L:Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype I] [Fintype J]
    (x:Desk P α) (ι:L →+* K) (e:I→Entry L) (sep:Separate e)
    (f:α→J→𝓞 L)
    (tag:∀ i j,x.SubTagged ι (e i) fun a=>f a j) :
    mu e*x.H f≤x.ht:=by
  classical
  let:=ι.toAlgebra
  let R:Gal(K/ℚ) →* Gal(L/ℚ):=AlgEquiv.restrictNormalHom L
  have onto:Function.Surjective R:=AlgEquiv.restrictNormalHom_surjective K
  choose s hs using fun x=>onto x
  let E (k:I×R.ker):Entry K :=
    ⟨s (e k.1).color*k.2.val,(e k.1).band,(e k.1).order⟩
  have law (k):R (E k).color=(e k.1).color:=by
    dsimp [E]
    rw [map_mul,hs,show R k.2.val=1 from k.2.property,mul_one]
  have sepE:Separate E:=by
    rintro ⟨i,a⟩ ⟨j,b⟩ ne eqn
    have ij:i≠j:=by
      rintro rfl
      exact ne (Prod.ext rfl (Subtype.ext (mul_left_cancel eqn)))
    exact sep ij ((law _).symm.trans ((congrArg R eqn).trans (law _)))
  let:=Fintype.ofFinite R.ker
  have W:wt K*Fintype.card R.ker=wt L:=by
    have card:=Subgroup.card_eq_card_quotient_mul_card_subgroup R.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective R onto).toEquiv,
      IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card] at card
    have nne:(Fintype.card R.ker:ℝ)≠0:=by positivity
    rw [wt,wt,card,Nat.cast_mul,mul_inv,mul_assoc,inv_mul_cancel₀ nne,mul_one]
  have μ:mu E=mu e:=by
    simp only [mu,Fintype.sum_prod_type,E,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← Finset.mul_sum,← mul_assoc,W]
  let g (z:J→𝓞 L):=RingOfIntegers.mapRingHom ι ∘ z
  have inj:Function.Injective g:=by
    intro a b h
    funext j
    exact Subtype.ext (ι.injective (congrArg (fun z=>(z j:K)) h))
  rw [← μ,Desk.H, ← x.ctx.ent_comp_eq inj]
  apply high pnt sepE
  have:=x.finite
  intro k j v F b hb
  let v':=v.2.comp (E k).color.toAlgHom.toRingHom
  refine World.Tag.map (f:=fun a=>f a j) ?_ ι v' rfl
  have eqn:v'.comp ι=(v.2.comp ι).comp (e k.1).color.toAlgHom.toRingHom:=by
    apply RingHom.ext
    intro z
    rw [← law k]
    exact congrArg v.2 ((E k).color.restrictNormal_commutes L z).symm
  rw [eqn]
  exact tag k.1 j v F b hb
end Fieldwork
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
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
lemma factor_pos (b:Band) {k:ℝ} (hk:1<k):0<factor b k:=add_pos b.pos' (div_pos (half_pos (sub_pos.mpr b.lt)) (sub_pos.mpr hk))
omit [NumberField K] in
lemma prize_shape (b:Band) (f:α→𝓞 K) {k r:ℝ} (hk:1<k) (hr:0<r) :
    ∃ s>0,
      let z:Sensor K α:=⟨b,f,r,s⟩
      0∈Set.Ioo z.minus z.plus ∧
      (expand b k hk).a≤z.lo 0∧z.hi 0≤(expand b k hk).b ∧
      ∀ t,z.tent 0 t≤factor b k*r:=by
  let u:=r/(k-1)
  have up:=div_pos hr (sub_pos.mpr hk)
  have kp:=zero_lt_one.trans hk
  let s:=r+u
  have sk:s=k*u:=by
    dsimp [s,u]
    field_simp [(sub_pos.mpr hk).ne']
    ring
  have sp:0<s:=add_pos hr up
  have plus:=add_pos hr sp
  have minus:r-s = -u:=by unfold s;ring
  refine ⟨s,sp,?_⟩
  dsimp [Sensor.minus,Sensor.plus,Sensor.lo,Sensor.hi,expand,Sensor.tent]
  rw [minus]
  simp only [sub_zero,zero_sub,neg_neg]
  refine ⟨⟨neg_lt_zero.mpr up,plus⟩,(div_le_div_iff₀ kp plus).mpr ?_,
    (div_le_iff₀ up).mpr ?_, ?_⟩
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ b.pos.le
    linarith [mul_lt_mul_of_pos_left hk hr]
  · rw [sk,mul_assoc]
  · intro t
    rw [show factor b k*r=b.b*r+(b.b-b.a)/2*u by unfold factor u;ring]
    rw [min_le_iff]
    rcases le_total t ((b.a+b.b)/2) with h|h
    · left
      have:=mul_le_mul_of_nonneg_left h plus.le
      dsimp [s] at *
      linarith
    · right
      have:=mul_le_mul_of_nonneg_left h up.le
      dsimp [s,u] at *
      linarith
def zone {L:Type} (w:Word S L α) (F:Frame S) (b:Band) :=
  w.cut F (F.slab b) (F.slab_cell b)
lemma zone_mono {L:Type} [NormedField L] {N:Word S L α→ℝ}
    (h:Realizable.{1} N) (w:Word S L α) (F:Frame S)
    {i j:Band} (sub:i ⊆ j) :
    N (zone w F i)≤N (zone w F j):=by
  obtain ⟨M,x,hx⟩:=h
  have sub':F.slab i ⊆ F.slab j:=fun _ m=>sub m
  rw [← hx, ← hx,zone,zone,Model.Symbol.eval,Model.Symbol.eval]
  simpa [M.act.inter F (F.slab_cell i) (F.slab_cell j),Set.inter_eq_left.mpr sub'] using
    M.contraction F (F.slab_cell i) (M.act.e F (F.slab j) (x.eval w))
namespace Reel
variable {A:Spectrum.Arena C v.2} {w:World S v.1 α} {f:α→𝓞 K}
lemma Stock.swap (hx:x.Stock) (hw:x.Watches A w)
    {b:Band} {k r:ℝ} (hk:1<k) (hr:0<r)
    (F:Frame S)
    (pay:w.N (zone (.leaf fun i=>v.2 (f i)) F (expand b k hk)) <
      Real.exp (-(factor b k*r))) :
    ∃ s>0,x.price (.fin v) (mask b f r s)≤x.price (.fin v) 0:=by
  obtain ⟨s,sp,mid,lo,hi,tent⟩:=prize_shape b (f ∘ x.port) hk hr
  let z:Sensor K Ω:=⟨b,f ∘ x.port,r,s⟩
  refine ⟨s,sp,hx.roll.compare_raw _ (good_mask.mpr sp.le) good_zero ?_⟩
  filter_upwards [hw.exposed,(hw.atWord _).eventually (gt_mem_nhds pay)]
    with t ht lim
  rw [trial_cfg,trial_cfg,pull_mask,map_zero,add_zero]
  have val:(x.shot t).cfg.Valid:=ht.valid.1
  rw [← A.base (val.add (good_mask.mpr sp.le)), ← A.base val]
  refine (A.add_sensor ht.valid z mid (ht.held.comp f) F ?_).le
  intro i l h a bound
  have sub:i ⊆ expand b k hk:=Band.subset_iff.mpr ⟨lo.trans l,h.trans hi⟩
  obtain ⟨q,hq⟩:=Set.nonempty_Ioo.mpr i.lt
  have lower:=(bound q hq).trans (tent q)
  have save:=(zone_mono (ht.realizable A) _ _ sub).trans
    (lim.le.trans (Real.exp_le_exp.mpr (neg_le_neg lower)))
  rw [Session.signal,Function.comp_apply,zone,Word.map,Word.map] at save
  exact save
variable (b:Band) (f:α→𝓞 K)
lemma Ready.mask_pay (hx:x.Ready) (v:Flavor K) {s:ℝ} (hs:0 ≤ s) (r:ℝ) :
    (x.upgrade (mask b f 0 1)).price v 0+r*x.loss (mask b f 0 1) ≤
      x.price v (mask b f r s):=by
  have g:(mask (S:=S) b f 0 1).Good:=good_mask.mpr zero_le_one
  have h:=hx.support v g good_zero hs r
  rw [add_zero,scale_mask,mul_one,mul_zero,shift_mask,zero_add] at h
  exact (le_sub_iff_add_le.mp h).trans (sub_le_self _ (mul_nonneg hs (hx.roll.nonneg g)))
lemma Ready.reward_pos (hx:x.Ready) (hw:x.Watches A w)
    {k r:ℝ} (hk:1<k) (hr:0<r) (F:Frame S)
    (pay:w.N (zone (.leaf fun i=>v.2 (f i)) F (expand b k hk)) ≤
      Real.exp (-(factor b k*r))) :
    (x.upgrade (mask b f 0 1)).price (.fin v) 0+r*x.loss (mask b f 0 1) ≤
      x.price (.fin v) 0:=by
  have lim:Tendsto (fun r=>r) (𝓝[<] r) (𝓝 r) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  apply le_of_tendsto ((lim.mul_const _).const_add _)
  filter_upwards [Ioo_mem_nhdsLT hr] with u hu
  obtain ⟨s,hs,g⟩:=hx.swap hw hk hu.1 F (pay.trans_lt (Real.exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_left hu.2 (factor_pos b hk)) )))
  exact (hx.mask_pay b f _ hs.le u).trans g
lemma Ready.arch_discount (hx:x.Ready) (σ:Arch K)
    {h d:ℝ} (hh:0≤h) (hw:Width f h) (hd:1≤d) :
    (x.upgrade (mask b f 0 1)).price (.arch σ) 0 +
      (-((h+d)/b.a)*x.loss (mask b f 0 1) - 100*Real.exp (-d)/b.a) ≤
      x.price (.arch σ) 0:=by
  let s:=(h+d)/b.a
  have s0:0 ≤ s:=div_nonneg (add_nonneg hh (zero_le_one.trans hd)) b.pos.le
  rw [← add_sub_assoc,sub_le_iff_le_add]
  refine (hx.mask_pay b f _ s0 (-s)).trans ?_
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ (good_mask.mpr s0))
    ((hx.roll.tendsto_base _).add_const _)
  filter_upwards [Clock.eventually_ge 0] with t ht
  rw [Shot.bill,trial_cfg,trial_q,pull_mask,Shot.bill,sub_add_eq_add_sub,
    sub_le_sub_iff_right]
  refine C.arch_held (hx.valid ht) (z:=⟨b,f ∘ x.port,-s,s⟩) s0
    (by simpa [Sensor.plus] using (hx.ported ht).comp f) hd ?_
  intro i
  change d+Real.log (max 1 ‖σ (f (x.port i))‖)≤(h+d)/b.a*b.a
  rw [div_mul_cancel₀ _ b.pos.ne',add_comm h,add_le_add_iff_left,
    Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp_iff.mpr hh) (hw _ _)
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth Transfer Transfer.Prog
variable {G:Scale} {f:(fixed ℕ)→G.R} {n:(fixed ℕ)}
private lemma range_test (hn:Grow horizonH ((n:Hy ℝ)) 1):Testable (HFin (n+1)):=by
  rw [testable_iff_card,hcard_hFin,hnatCast_add,hnatCast_one]
  exact hn.add (Grow.refl _)
lemma legal_hval {n:Hy ℕ}:Legal (@hval n) :=
  legal_fun fun I x hx=>plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty I) (legal_auto n I)) hx)
lemma Legal.liftNat (hf:Legal f) (hn:Grow horizonH ((n:Hy ℝ)) 1) :
    ∃ g:Arr (fixed ℕ) (fixed ℝ),(∀ i,G.Mod (g i))∧(∀ i,G.res (g i)=f (min i n)):=by
  have:=range_test hn
  obtain ⟨g,hg,e⟩:=Legal.liftRes (f:=fun i:HFin (n+1)=>f (hval i))
    (legal_fun fun _ _ h=>hf.map (legal_hval.map h))
  obtain ⟨j,N,a⟩:=exists_rep_hy n
  have bound:=pa a (po j)
  have fin:=rep_hfin bound
  obtain ⟨r,B,b⟩:=(rep_arr fin (tr_std _ ℝ)).exists_rep g
  let C:=fun i (t:ℕ)=>B i ⟨min t (N (r i)),Nat.lt_succ_of_le (min_le_right ..)⟩
  obtain ⟨v,d⟩:=(rep_arr (tr_std (j:=r.stage) _ ℕ) (tr_std _ ℝ)).exists_represented C
  have hv:∀ i, ∃ j:HFin (n+1),hval j=min i n∧v i=g j:=by
    intro i
    obtain ⟨u,X,x⟩:=(tr_std (j:=r.stage) _ ℕ).exists_rep i
    have q:=(fin.reidx r).reidx u
    obtain ⟨y,hy⟩:=q.exists_represented
      (fun k=>⟨min (X k) (N (r (u k))),Nat.lt_succ_of_le (min_le_right ..)⟩)
    exact ⟨y,(rep_hval ((bound.reidx r).reidx u) hy).unique (pmin x ((a.reidx r).reidx u)),
      (rep_ieval (tr_std _ ℕ) (tr_std _ ℝ) (d.reidx u) x).unique
        (rep_ieval q (tr_std _ ℝ) (b.reidx u) hy)⟩
  refine ⟨v,fun i => ?_,fun i => ?_⟩ <;> obtain ⟨j,ej,t⟩:=hv i
  · rw [t];exact hg _
  rw [t,← ej];exact congrFun e.symm j
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth Transfer Filter
lemma log_card_fun (I J:Obj.{0}) [i:HFinite I] [j:HFinite J] :
    hlog (hcard (Arr I J))=hcard I*hlog (hcard J):=by
  obtain ⟨s,A,B,a,b⟩:=pair_rep_hy I J
  refine ((Lift.rep_map Real.log (phnat (rep_hcard (rep_arr a b)))).eq_iff
    (pm (phnat (rep_hcard a)) (Lift.rep_map Real.log (phnat (rep_hcard b))))).mpr ?_
  filter_upwards [(rep_finite a).mp i.out,(rep_finite b).mp j.out] with t p q
  let := @Fintype.ofFinite _ p
  let := @Fintype.ofFinite _ q
  classical
  simp [Nat.card_eq_fintype_card,Real.log_pow]
lemma Scale.pocket_fun (G:Scale) [G.Pocket] (I J:Obj.{0}) [G.Small I] [HFinite J]
    (h:G.Mod (hlog (hcard J))):Testable (Arr I J):=by
  have:HFinite I:=G.small_hFinite _
  have p:=horizon_inf.1
  have l:hlog (hcard (Arr I J))≤hlog horizonH:=by
    rw [log_card_fun]
    have a:0≤hlog horizonH:=by
      have w:1<horizonH:=Much.lt_of_mod horizon_inf.2 (Grow.refl _) p.le
      obtain ⟨s,A,t⟩:=exists_rep_hy horizonH
      exact (ple (pz s) (Lift.rep_map Real.log t)).mpr
        (((plt (po s) t).mp w).mono fun _ u=>(Real.log_pos u).le)
    exact (Much.lt_of_mod (Scale.Pocket.gap' (G:=G)) (Grow.mulOne (G.small_mod I) h) a).le
  apply Scale.testable_of_bound
  by_contra! e
  obtain ⟨s,A,B,a,b⟩:=pair_rep_hy horizonH (hnatCast (hcard (Arr I J)):Hy ℝ)
  have t:=(plt (Lift.rep_map Real.log a) (Lift.rep_map Real.log b)).mpr
    ((((plt (pz s) a).mp p).and ((plt a b).mp e)).mono fun _ u=>Real.log_lt_log u.1 u.2)
  exact t.not_ge l
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
class Compact {G:Scale} {kx:Sig G} (C:HX G kx):Prop extends C.FullStock where
end OAI.NumberTheory.RankCircuits.HX
end
