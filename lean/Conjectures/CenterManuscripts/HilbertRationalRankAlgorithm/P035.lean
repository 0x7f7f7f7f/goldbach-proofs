import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Particle_Ledger
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP_Exchange
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP_Reach
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P020
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P024
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P032
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P033
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P034
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Order.Interval.Basic
import Mathlib.RingTheory.Filtration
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
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
abbrev Coord (d j:ℕ):=Grid d×Fin j
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
open Classical in
def Localizes (E:Geo) (u:Param) {d:ℕ} {ι:Type} [Fintype ι]
    (point:ι→Grid d) (t:Pt)
    (ε τ R:ℝ) (M:Matrix ι ι K):Prop :=
  ∀ e:AutC,
    ∃ src dst:Grid d→Grid u.D,
      (t=0→src=dst) ∧
      (∀ g:Grid d,dist (E.auto e g.val) (src g:Pt)≤R) ∧
      (∀ g:Grid d,dist (E.auto e (g.val+t)) (dst g:Pt)≤R) ∧
      ∃ F:Matrix ι ι ℂ,
        (F.rank:ℝ)≤ε*Fintype.card ι ∧
        ∀ x y,
          ‖(if dst (point x)=src (point y) then 0 else e (M x y)) - F x y‖ ≤ Real.exp (-τ)
structure LocParams (u:Param) (d j k:ℕ) (ε τ R:ℝ):Prop where
  eps_pos:0<ε
  eps_lt:ε<1
  tau_pos:0<τ
  radius_pos:0<R
  mesh:u.L*(τ+(j+(k:ℝ))*u.L)≤ε^3*R^2*j*(d:ℝ)^2
structure TorGood (B:Arena E u K) (d j:ℕ) [NeZero d]
    (t:u.Γ) (M:Matrix (Coord d j) (Coord d j) K):Prop where
  rank:M.rank=Fintype.card (Coord d j)
  integral:∀ x y,IsIntegral ℤ (M x y)
  bound:∀ x y (v:Arch K), ‖v (M x y)‖ ≤ Real.exp (j*u.L^2)
  loc:∀ ε τ R,LocParams u d j 1 ε τ R →
    Localizes E u Prod.fst (B.iso t) ε τ R M
structure FormalGood (_B:Arena E u K) (d j k:ℕ) [NeZero d]
    (M:Matrix (Coord d j×Fin k) (Coord d j×Fin k) K):Prop where
  rank:M.rank=Fintype.card (Coord d j×Fin k)
  integral:∀ x y,IsIntegral ℤ (M x y)
  bound:∀ x y (v:Arch K), ‖v (M x y)‖ ≤ Real.exp (((j:ℝ)+y.2.val - x.2.val)*u.L^2)
  tri:∀ x y:Coord d j×Fin k,y.2<x.2→M x y=0
  loc:∀ ε τ R,LocParams u d j k ε τ R →
    Localizes E u (fun x↦x.1.1) 0 ε τ R M
structure ArchKit (B:Arena E u K) where
  tor (d j:ℕ) (t:u.Γ):Matrix (Coord d j) (Coord d j) K
  formal (d j k:ℕ):Matrix (Coord d j×Fin k) (Coord d j×Fin k) K
  tor_good:∀ d j [NeZero d],d ∣ u.D→(∃ n:ℕ,j=2^n) →
    ∀ t,TorGood B d j t (tor d j t)
  formal_good:∀ d j [NeZero d],d ∣ u.D→(∃ n:ℕ,j=2^n) →
    ∀ k,FormalGood B d j k (formal d j k)
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
namespace Jets
def Dyad (d:ℕ):Prop:=∃ n:ℕ,d=2^n
namespace Dyad
variable {d j:ℕ}
lemma two (k:ℕ):Dyad (2^k):=⟨k,rfl⟩
lemma pos (h:Dyad d):0<d:=by obtain ⟨_,rfl⟩:=h;positivity
lemma D (u:Param):Dyad u.D:=⟨_,u.D_dyadic⟩
lemma mul (h:Dyad d) (k:Dyad j):Dyad (d*j):=by
  obtain ⟨_,rfl⟩:=h
  obtain ⟨_,rfl⟩:=k
  exact ⟨_,(pow_add ..).symm⟩
lemma of_dvd (h:Dyad d) (hd:j ∣ d):Dyad j:=by
  obtain ⟨_,rfl⟩:=h
  obtain ⟨_,_,he⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨_,he⟩
lemma fifteen (h:Dyad d) {P:Pt} (hp:addOrderOf P=15) :
    addOrderOf (d•P)=15:=by
  have hc:Nat.Coprime (addOrderOf P) d:=by
    obtain ⟨_,rfl⟩:=h
    rw [hp];exact Nat.Coprime.pow_right _ (by decide)
  rw [addOrderOf_nsmul' _ h.pos.ne',hc.gcd_eq_one,Nat.div_one,hp]
lemma unit (h:Dyad d) {E:Geo} {p:Nat.Primes} (hp:E.Good p)
    (e:ℂ ≃+* Cp p):(World.fin e).v d=1:=by
  obtain ⟨_,rfl⟩:=h
  rw [World.v_nat_unit]
  intro hd
  have:=Nat.le_of_dvd (by decide) (p.prop.dvd_of_dvd_pow hd)
  have:=hp.1
  omega
end Dyad
lemma rho_fifteen (E:Geo) {p:Nat.Primes} (e:ℂ ≃+* Cp p)
    {P:Pt} (hp:addOrderOf P=15):E.rho (.fin e) P=1:=by
  have he:¬ p.val ∣ 3 ∨ ¬ p.val ∣ 5:=by
    by_cases h:p.val ∣ 3
    · right
      intro h'
      exact p.prop.not_dvd_one (Nat.dvd_gcd h h')
    exact .inl h
  obtain ⟨i,j,hv,hij,hj⟩:∃ i j:ℕ, ¬ p.val ∣ i∧i*j=15 ∧ ¬ 15 ∣ j :=
    he.elim (fun h=>⟨3,5,h,rfl,by decide⟩) (fun h=>⟨5,3,h,rfl,by decide⟩)
  have hg:j•P∈grid i:=by
    rw [mem_grid, ← mul_smul,hij, ← hp,addOrderOf_nsmul_eq_zero]
  have hn:j•P≠0:=by rwa [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero,hp]
  exact le_antisymm (E.rho_le_one ..)
    ((E.rho_grid_unit _ ((World.v_nat_unit e i).mpr hv) hg hn).symm.le.trans
      (E.rho_nsmul_le _ _ _))
end Jets
namespace Arena
open Jets
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
    {A:Arena E u K} {p:Nat.Primes} {z:Pt} {d:ℕ}
def Need (A:Arena E u K) (p:Nat.Primes):Prop:=p=A.p∨A.Hot p
lemma need (A:Arena E u K):A.Need A.p:=Or.inl rfl
lemma Need.good (hp:A.Need p):E.Good p:=by
  rcases hp with rfl|h
  · exact A.p_good
  · exact A.exc_good p h.1
lemma avoid_iff :
    A.Avoid z ↔ ∀ (p:Nat.Primes),A.Need p → ∀ (e:ℂ ≃+* Cp p) (d:ℕ),Dyad d →
      E.rho (.fin e) (d•z)=1:=by
  constructor
  · rintro h p hp e d ⟨k,rfl⟩
    simpa only [E.delta_good e hp.good] using h p hp e k
  · intro h p hp e k
    rw [E.delta_good e (Need.good hp)]
    exact h p hp e _ (Dyad.two k)
lemma Avoid.rho (h:A.Avoid z) (hp:A.Need p) (e:ℂ ≃+* Cp p):E.rho (.fin e) z=1:=by
  simpa using avoid_iff.mp h p hp e _ (Dyad.two 0)
lemma Avoid.ne (h:A.Avoid z):z≠0:=by
  obtain ⟨e⟩:=(inferInstance:Nonempty (ℂ ≃+* Cp A.p))
  have t:=h.rho A.need e
  exact fun z0=>by simp [z0] at t
lemma Avoid.dyad (h:A.Avoid z) (hd:Dyad d):A.Avoid (d•z) :=
  avoid_iff.mpr fun p hp e _ hn=>by
    rw [← mul_smul]
    exact avoid_iff.mp h p hp e _ (hn.mul hd)
lemma Avoid.grid (h:A.Avoid z) (hd:Dyad d) {Q} (hg:Q∈grid d) :
    A.Avoid (z+Q) :=
  avoid_iff.mpr fun p hp e n hn=>by
    have he:E.rho (.fin e) (d•n•(z+Q))=1:=by
      rw [smul_comm d n,smul_add d,mem_grid.mp hg,add_zero]
      exact avoid_iff.mp (h.dyad hd) p hp e n hn
    exact le_antisymm (E.rho_le_one ..) (he.symm.le.trans (E.rho_nsmul_le ..))
lemma avoid_fifteen (A:Arena E u K):A.Avoid A.b15 :=
  avoid_iff.mpr fun _ _ e _ hd=>rho_fifteen E e (hd.fifteen A.b15_order)
end Arena
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open Polynomial Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
variable {B:Type*} [CommRing B]
def polys (R:Subring B):Subring B[X]:=liftsRing R.subtype
namespace polys
variable {R:Subring B} {f g:B[X]}
lemma mem:f∈polys R ↔ ∀ n,f.coeff n∈R:=by
  simp [polys, ← lifts_iff_liftsRing,lifts_iff_coeff_lifts]
lemma cf (h:f∈polys R):∀ n,f.coeff n∈R:=mem.mp h
lemma c {a} (ha:a∈R):C a∈polys R:=by
  rw [mem]
  intro n;rw [coeff_C];split <;> simp_all
lemma x:X∈polys R:=X_mem_lifts _
lemma lift:f∈polys R ↔ ∃ f':R[X],f'.map R.subtype=f:=mem_lifts _
lemma comp (hf:f∈polys R) (hg:g∈polys R):f.comp g∈polys R:=by
  obtain ⟨a,rfl⟩:=lift.mp hf
  obtain ⟨b,rfl⟩:=lift.mp hg
  exact lift.mpr ⟨a.comp b,by rw [map_comp]⟩
lemma eval (hf:f∈polys R) {a} (ha:a∈R):f.eval a∈R:=by
  simpa using cf (comp hf (c ha)) 0
lemma mod (hf:f∈polys R) (hg:g∈polys R) (hm:g.Monic):f %ₘ g∈polys R:=by
  obtain ⟨a,rfl⟩:=lift.mp hf
  obtain ⟨b,rfl⟩:=lift.mp hg
  exact lift.mpr ⟨a %ₘ b,map_modByMonic _ (monic_of_injective Subtype.val_injective hm)⟩
lemma tail (hf:f∈polys R) {a} (ha:a∈R) :
    ∃ g∈polys R, ∀ b,f.eval b - f.eval a=(b-a)*g.eval b:=by
  refine ⟨f /ₘ (X-C a), ?_, ?_⟩
  · obtain ⟨f,rfl⟩:=lift.mp hf
    refine lift.mpr ⟨f /ₘ (X-C ⟨a,ha⟩), ?_⟩
    rw [map_divByMonic _ (monic_X_sub_C _)]
    simp
  intro b
  have h:=congrArg (Polynomial.eval b) (modByMonic_add_div f (X-C a))
  simp [modByMonic_X_sub_C_eq_C_eval] at h
  rw [← h];abel
end polys
variable {p:Nat.Primes} {e:ℂ ≃+* Cp p} {K:Amb} {s:Finset ℂ} {f:ℂ[X]}
def ball (e:ℂ ≃+* Cp p):Subring ℂ:=(cpInt p).toSubring.comap e
def slice (K:Amb) (e:ℂ ≃+* Cp p):Subring ℂ:=K.toSubring⊓ball e
lemma eval_close (hf:f∈polys (ball e)) {a b} (ha:(World.v (World.fin e)) a≤1) (hb:(World.v (World.fin e)) b≤1) :
    (World.v (World.fin e)) (f.eval b - f.eval a)≤(World.v (World.fin e)) (b-a):=by
  obtain ⟨g,hg,h⟩:=polys.tail hf ha
  rw [h]
  rw [map_mul];exact mul_le_of_le_one_right (((World.v (World.fin e))).nonneg _) (polys.eval hg hb)
open Classical in
lemma interpolate (hs:∀ a∈s,a∈slice K e) (hf:f∈polys (ball e))
    (he:∀ a∈s,f.eval a∈K) :
    ∃ g∈polys (slice K e), ∀ a∈s,g.eval a=f.eval a:=by
  induction s using Finset.induction generalizing f with
  | empty=>exact ⟨0,zero_mem _,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hs he
    obtain ⟨t,ht,h⟩:=polys.tail hf hs.1.2
    obtain ⟨g,hg,hg'⟩:=ih hs.2 ht (by
      intro b hb
      have hn:b≠a:=by rintro rfl;exact ha hb
      rw [← mul_div_cancel_left₀ (t.eval b) (sub_ne_zero.mpr hn), ← h]
      exact K.div_mem (K.sub_mem (he.2 b hb) he.1) (K.sub_mem (hs.2 b hb).1 hs.1.1))
    refine ⟨C (f.eval a)+(X-C a)*g,add_mem (polys.c ⟨he.1,polys.eval hf hs.1.2⟩)
        (mul_mem (sub_mem polys.x (polys.c hs.1)) hg),
      ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨by simp, ?_⟩
    intro b hb
    simp [hg' b hb, ← h]
lemma perturb_derivative {R:Subring ℂ} (hs:∀ a∈s,a∈R) (hf:f∈polys R) :
    ∃ g∈polys R, ∀ a∈s,g.eval a=f.eval a∧(derivative g).eval a≠0:=by
  classical
  let t := ∏ a∈s,(X-C a)
  have ht:t∈polys R :=
    prod_mem fun a ha=>sub_mem polys.x (polys.c (hs a ha))
  have:∀ᶠ n:ℕ in cofinite, ∀ a∈s,
      (f+C (n:ℂ)*t).eval a=f.eval a∧(derivative (f+C (n:ℂ)*t)).eval a≠0:=by
    rw [eventually_all_finset]
    intro a ha
    let r := ∏ b∈s.erase a,(X-C b)
    have eq:t=(X-C a)*r:=(Finset.mul_prod_erase s _ ha).symm
    have hr:r.eval a≠0:=by
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun b hb=>by
        simpa [sub_eq_zero] using (Finset.mem_erase.mp hb).1.symm
    have hi:Function.Injective (fun n:ℕ=>(derivative f).eval a+n*r.eval a) :=
      fun _ _ h=>Nat.cast_injective (mul_right_cancel₀ hr (add_left_cancel h))
    filter_upwards [hi.tendsto_cofinite.eventually (eventually_cofinite_ne 0)] with n hn
    simpa [eq,derivative_mul]
  obtain ⟨n,h⟩:=this.exists
  exact ⟨_,add_mem hf (mul_mem (polys.c (natCast_mem ..)) ht),h⟩
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
structure Job (u:Param) where
  edge:Fin u.d→ℤ
  valid:IsEdge edge
  τ:u.Γ
variable {u:Param}
instance:Finite (Job u):=by
  let f (j:Job u):{e // IsEdge (u:=u) e}×u.Γ:=(⟨_,j.valid⟩,j.τ)
  have:{e | IsEdge (u:=u) e}.Finite :=
    (Set.Finite.pi' (fun _=>Set.finite_Icc (-1:ℤ) 1)).subset fun _ h i=>abs_le.mp (h.1 i)
  have:Finite {e // IsEdge (u:=u) e}:=this.to_subtype
  exact Finite.of_injective f (by rintro ⟨⟩ ⟨⟩;simp [f])
def bitWeight (i:Fin u.d):ℤ:=2^(i:ℕ)
def Job.weight (j:Job u):ℤ := ∑ i,j.edge i*Spec.bitWeight i
abbrev Requests (u:Param):=Fin u.d ⊕ Job u
def scale:Requests u→ℤ:=Sum.elim bitWeight Job.weight
private lemma edge_scale (e) (he:IsEdge (u:=u) e) :
    (∑ i,e i*bitWeight i)≠0 ∧ |∑ i,e i*bitWeight i| < 2^u.d:=by
  have digits (i):∃ a b:Fin 2,e i=(a:ℤ) - b:=by
    have:=abs_le.mp (he.1 i)
    exact ⟨⟨(e i).toNat,by omega⟩,⟨(-e i).toNat,by omega⟩,by simp⟩
  choose a b hab using digits
  have ne:a≠b:=fun h=>he.2 (funext fun i=>by rw [hab,h,sub_self];rfl)
  rw [show (∑ i,e i*bitWeight i) =
      (finFunctionFinEquiv a:ℤ) - (finFunctionFinEquiv b:ℤ) by
    rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply]
    simp [hab,bitWeight,sub_mul,Finset.sum_sub_distrib]]
  have:(↑(2^u.d:ℕ):ℤ)=2^u.d:=by push_cast;rfl
  have:=finFunctionFinEquiv.injective.ne ne
  rw [abs_lt]
  omega
lemma scale_bounds (i:Requests u):scale i≠0 ∧ |scale i| < 2^u.d:=by
  cases i with
  | inl i =>
    unfold scale
    rw [Sum.elim_inl,bitWeight,abs_of_pos (by positivity)]
    exact ⟨by positivity,pow_lt_pow_right₀ (by decide) i.isLt⟩
  | inr j=>exact edge_scale j.edge j.valid
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
structure Row (u:Param) where
  i:Fin u.d
  c:ℤ
  bound : |c| ≤ u.W
  t:u.Γ
variable {u:Param}
def Encodes {I:Type} [Fintype I] (r:I→Row u):Prop :=
  ∀ x:u.Box, ∀ z:u.Γ, ∃ β:I→ℤ,
    (∀ k, |β k| ≤ u.r) ∧
    (∀ q, ∑ k,β k•(r k).c•q (r k).i=horiz q x) ∧
    (∑ k,β k•(r k).t=z)
structure Encoding (u:Param) where
  row:Fin u.cap→Row u
  encodes:Encodes row
private lemma pad_encoding {I:Type} [Fintype I] (hI:Fintype.card I≤u.cap)
    (r:I→Row u) (h:Encodes r):Nonempty (Encoding u):=by
  let N:=Fin (u.cap - Fintype.card I)
  let e:Fin u.cap ≃ I ⊕ N:=Fintype.equivOfCardEq (by simp [N,Nat.add_sub_of_le hI])
  let R:I ⊕ N→Row u:=Sum.elim r (fun _=>⟨0,0,by simp,0⟩)
  refine ⟨R ∘ e, ?_⟩
  intro x z
  obtain ⟨b,hb,hq,hz⟩:=h x z
  let β:I ⊕ N→ℤ:=Sum.elim b (fun _=>0)
  refine ⟨β ∘ e,fun k => ?_,fun q => ?_, ?_⟩
  · rw [Function.comp_apply]
    cases e k
    · exact hb _
    · simp [β]
  · refine (e.sum_comp (fun i=>β i•(R i).c•q (R i).i)).trans ?_
    simpa [Fintype.sum_sum_type,R,β] using hq q
  · refine (e.sum_comp (fun i=>β i•(R i).t)).trans ?_
    simpa [Fintype.sum_sum_type,R,β] using hz
private lemma binary (u:Param) (m n:ℕ) (h:m<2^n) :
    ∃ b:Fin n→ℤ,(∀ i, |b i| ≤ u.r)∧(∑ i,b i*2^(i:ℕ))=m:=by
  obtain ⟨a,ha⟩:=finFunctionFinEquiv.surjective ⟨m,h⟩
  refine ⟨fun i=>a i,fun i => ?_, ?_⟩
  · dsimp only
    rw [abs_le]
    have:=u.r_pos
    omega
  · dsimp only
    exact_mod_cast (finFunctionFinEquiv_apply a).symm.trans (congrArg Fin.val ha)
lemma encoding (u:Param):Nonempty (Encoding u):=by
  let n:=6000100*u.t
  let m:=(100*Param.B)*u.t
  let I:=(Fin u.d×Fin n) ⊕ Fin m ⊕ Fin m
  have hI:Fintype.card I≤u.cap:=by
    simp only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,n,m]
    have t:u.t≤u.r:=by rw [u.r_eq];exact (Nat.lt_two_pow_self).le
    (apply (Nat.cast_le (α:=ℝ)).mp;rw [u.cap_real];push_cast;rw [u.d_real];have h:(u.t:ℝ)≤u.X:=(by unfold Param.X;exact_mod_cast t);norm_num [Param.B,Param.A];have hu:=u.X0;have a:=u.coefX (a:=10001) (b:=200000) (c:=5e10) (by decide) (by norm_num);have b:=le_self_pow₀ hu (by decide:10001≠(0:ℕ));linarith only [a,b,h,mul_le_mul_of_nonneg_left h (pow_nonneg u.X_pos.le 10000),u.X_pos])
  let xbox (i:Fin u.d×Fin n):Row u :=
    ⟨i.1,2^(i.2:ℕ),by
      rw [abs_of_pos (by positivity)]
      have:2^(i.2:ℕ)≤u.W:=(Nat.pow_le_pow_right (by decide) i.2.isLt.le).trans
        (le_of_eq u.W_dyadic.symm)
      exact_mod_cast this,0⟩
  let off (e:u.Γ) (j:Fin m):Row u:=⟨0,0,by simp,(2^(j:ℕ):ℤ)•e⟩
  apply pad_encoding hI (Sum.elim xbox (Sum.elim (off (1,0)) (off (0,1))))
  intro x z
  choose a ha hx using fun i=>binary u (x i) n ((x i).isLt.trans_eq u.W_dyadic)
  obtain ⟨b,hb,h₁⟩:=binary u z.1.val m (z.1.val_lt.trans_eq u.D_dyadic)
  obtain ⟨c,hc,h₂⟩:=binary u z.2.val m (z.2.val_lt.trans_eq u.D_dyadic)
  refine ⟨Sum.elim (fun i=>a i.1 i.2) (Sum.elim b c),
    fun | .inl i=>ha .. | .inr (.inl j)=>hb j | .inr (.inr j)=>hc j,
    fun q => ?_, ?_⟩
  · simp only [I,Sum.elim_inl,Sum.elim_inr,zero_smul,mul_zero,Finset.sum_const_zero,add_zero,Fintype.sum_sum_type,Fintype.sum_prod_type,xbox,off,← mul_smul,
      ← Finset.sum_smul,hx,horiz]
  · simp only [I,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,xbox,off,← mul_smul,
      smul_zero,Finset.sum_const_zero,zero_add,← Finset.sum_smul,h₁,h₂]
    ext <;> simp
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
variable {u:Param}
def Job.shift (j:Job u) (ℓ:Bool):u.Γ:=if ℓ then j.τ else 0
namespace Encoding
variable (R:Encoding u) (j:Job u)
def hor (q:Fin u.d→u.Γ) (ℓ:Bool):u.Index→u.Γ
  | none=>j.shift ℓ
  | some k=>(R.row k).c•q (R.row k).i
def ver (q:Fin u.d→u.Γ):u.Index→u.Γ
  | none => ∑ i,j.edge i•q i
  | some k=>(R.row k).c•q (R.row k).i+(R.row k).t
lemma keys {M:Type} (x:M→u.Box) (z:M→u.Γ) (b:M→Fin u.r) :
    ∃ β:u.Index→M→ℤ,
      (∀ i m, |β i m| ≤ u.r) ∧
      (∀ q ℓ m,horiz q (x m)+(if ℓ=true then (b m:ℕ)•j.τ else 0) =
        ∑ i,β i m•R.hor j q ℓ i) ∧
      (∀ q m,tag q j.edge (x m) (z m) (b m) = ∑ i,β i m•R.ver j q i):=by
  choose c hc hx hz using fun m=>R.encodes (x m) (z m)
  refine ⟨fun i m=>Option.elim i (b m) (c m), ?_, ?_, ?_⟩
  · rintro (_|k) m
    · change |(b m:ℤ)| ≤ _
      rw [abs_le]
      omega
    · exact hc m k
  · intro q ℓ m
    rw [Fintype.sum_option]
    simp only [Option.elim_none,Option.elim_some,hor,hx,Job.shift,natCast_zsmul]
    rw [apply_ite (_ • ·),smul_zero,add_comm]
  · intro q m
    rw [Fintype.sum_option]
    simp only [Option.elim_none,Option.elim_some,ver,smul_add,Finset.sum_add_distrib,hx,hz]
    simp only [tag,horiz,add_smul,mul_smul,Finset.sum_add_distrib, ← Finset.smul_sum]
    abel
end Encoding
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
variable {B:Arena E u K} {M:Type}
namespace Switch
variable {T T':Type*}
structure Realizes (S:Switch B M) (ev:Finset (FinEmb K B.p))
    (sh:FinEmb K B.p→M→u.Γ) (a:VPlace K B.p→M→T):Prop where
  mass:(Nat.card (FinEmb K B.p):ℝ)≤ev.card*(2*u.X^40)
  branches (w):w∈ev → ∃ A:Finset Gal(K/ℚ),
    (1 - 1/u.X)*(Nat.card Gal(K/ℚ):ℝ)≤A.card ∧
    ∀ σ∈A,S.CanShift w σ (a (VPlace.mk (w.comp σ))) (sh w)
lemma Realizes.mono {S:Switch B M} {ev sh a} (h:S.Realizes ev sh (T:=T) a)
    {a':VPlace K B.p→M→T'} (f:VPlace K B.p→T'→T)
    (hf:∀ v m,f v (a' v m)=a v m):S.Realizes ev sh a' where
  mass:=h.mass
  branches w hw:=by
    obtain ⟨A,hA,h'⟩:=h.branches w hw
    refine ⟨A,hA,fun σ hσ => ?_⟩
    obtain ⟨t,ht,χ,hχ⟩:=h' σ hσ
    refine ⟨t,ht,χ ∘ f (VPlace.mk (w.comp σ)),fun m => ?_⟩
    rw [Function.comp_apply,hf,hχ]
end Switch
namespace Arena
abbrev Offsets (B:Arena E u K):=VPlace K B.p→Fin u.d→u.Γ
def target (B:Arena E u K) (q:B.Offsets) (x:M→u.Box) (b:M→Fin u.r) (τ:u.Γ)
    (ℓ:Bool) (w:FinEmb K B.p) (m:M):u.Γ :=
  horiz (q (VPlace.mk w)) (x m)+(if ℓ then (b m:ℕ)•τ else 0)
def Prepared (B:Arena E u K) (q:B.Offsets):Prop :=
  ∀ e,IsEdge e →
    ∀ (τ:u.Γ) (M:Type) (x:M→u.Box) (z:M→u.Γ) (b:M→Fin u.r),
    ∃ S:Switch B M, ∀ ℓ:Bool, ∃ ev,
      S.Realizes ev (B.target q x b τ ℓ) (fun v m=>tag (q v) e (x m) (z m) (b m))
end Arena
def SeedOutput (E:Geo) (u:Param):Prop :=
  ∃ (K:Amb) (_:NumberField K) (_:IsGalois ℚ K)
    (B:Arena E u K) (q:B.Offsets),B.Prepared q
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Tensor.Grids
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval
lemma upper {f:ℚ→ℝ} {c:ℝ} (h:∀ q,f q≤c) (n:ℕ) :
    avg n f≤c:=(mono n h).trans (const n c).le
lemma lower {f:ℚ→ℝ} {c:ℝ} (h:∀ q,c≤f q) (n:ℕ) :
    c≤avg n f:=(const n c).ge.trans (mono n h)
structure Family (X:Type*) [Cat X] where
  f:ℚ→X
  bdd:∃ B, ∀ q,size (f q)≤B
namespace Family
variable {X:Type*} [Cat X]
variable (a:Family X) (u:Ultrafilter ℕ)
lemma bdd_dist (x:X):∃ B, ∀ q,dist (a.f q) x≤B:=by
  obtain ⟨B,hB⟩:=a.bdd
  exact ⟨B+dist 0 x,fun q=>(dist_triangle _ 0 x).trans (add_le_add (hB q) le_rfl)⟩
def cost (x:X) (q:ℚ):ℝ:=dist (a.f q) x^2
def energy (x:X):ℝ:=limUnder (u:Filter ℕ) (fun n=>avg n (a.cost x))
lemma avg_cost_nn (x:X) (n):0≤avg n (a.cost x):=lower (fun _=>sq_nonneg _) _
lemma tendsto (x:X) :
    Tendsto (fun n=>avg n (a.cost x)) ↑u (𝓝 (a.energy u x)):=by
  obtain ⟨B,hB⟩:=a.bdd_dist x
  have mem (n):avg n (a.cost x)∈Set.Icc 0 (B^2) :=
    ⟨a.avg_cost_nn _ _,upper (fun q=>pow_le_pow_left₀ dist_nonneg (hB q) _) _⟩
  obtain ⟨z,_,hz⟩:=isCompact_Icc.ultrafilter_le_nhds'
    (u.map (fun n=>avg n (a.cost x))) (show Set.Icc 0 (B^2)∈_ from
      Eventually.of_forall (f:=(u:Filter ℕ)) mem)
  exact tendsto_nhds_limUnder ⟨z,hz⟩
lemma energy_nn (x:X):0≤a.energy u x :=
  ge_of_tendsto' (a.tendsto u x) (a.avg_cost_nn x)
lemma quad:Quad Set.univ (a.energy u):=by
  intro x _ y _ t
  refine le_of_tendsto_of_tendsto' (a.tendsto _ _)
    ((((a.tendsto u x).const_mul _).add ((a.tendsto u y).const_mul _)).sub_const _) (fun n => ?_)
  have h:a.cost (Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.chord x y t)≤(1 - (t:ℝ))•a.cost x+(t:ℝ)•a.cost y -
    (fun _=>(1 - (t:ℝ))*t*dist x y^2):=fun q=>cn x y t _
  simpa [const] using mono n h
lemma closed (r:ℝ):IsClosed {x | a.energy u x≤r}:=by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨B,hB⟩:=a.bdd_dist z
  have inc:closure {x | a.energy u x≤r} ⊆
      {x | a.energy u z≤r+2*dist x z*B}:=by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    intro x (hx:a.energy u x≤r)
    refine le_trans ?_ (add_le_add hx le_rfl)
    refine le_of_tendsto_of_tendsto' (a.tendsto u z) ((a.tendsto u x).add_const _) (fun n => ?_)
    rw [← sub_le_iff_le_add', ← map_sub]
    refine upper (fun q => ?_) _
    change dist (a.f q) z^2 - dist (a.f q) x^2≤_
    nlinarith [hB q,dist_nonneg (x:=x) (y:=z),dist_triangle (a.f q) x z,
      dist_nonneg (x:=a.f q) (y:=z),sq_nonneg (dist (a.f q) x - dist (a.f q) z)]
  simpa using inc hz
lemma hasMin:∃ x∈Set.univ,IsMinOn (a.energy u) Set.univ x:=by
  refine (a.quad u).exists_min .univ isClosed_univ.isComplete ⟨0,trivial⟩ ?_
    (fun r=>isClosed_univ.inter (a.closed u r))
  use 0
  rintro _ ⟨x,_,rfl⟩
  exact a.energy_nn u x
def center:X:=(a.hasMin u).choose
lemma minimal (x:X):a.energy u (a.center u)≤a.energy u x :=
  (a.hasMin u).choose_spec.2 (Set.mem_univ x)
lemma unique {x:X} (h:a.energy u x≤a.energy u (a.center u)) :
    x=a.center u :=
  (a.quad u).unique .univ trivial (fun _ _=>a.minimal u _) trivial h
lemma reindex {a b:Family X} {u:Ultrafilter ℕ} (hu:(u:Filter ℕ)≤atTop)
    (p:ℚ) (e:∀ q,a.f (q+p)=b.f q) :
    a.center u=b.center u:=by
  have key (x:X):b.energy u x=a.energy u x:=by
    rw [← sub_eq_zero]
    obtain ⟨B,hB⟩:=a.bdd_dist x
    have h (q) : |a.cost x q| ≤ B^2:=by
      rw [cost,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (hB q) _
    have ht:=(tendsto_translate p h).mono_left hu
    have e':(fun q=>a.cost x (q+p))=b.cost x:=by funext q;simp only [cost,e]
    rw [e'] at ht
    exact tendsto_nhds_unique ((b.tendsto u x).sub (a.tendsto u x)) ht
  apply b.unique
  rw [key,key]
  exact a.minimal u _
end Family
end Tensor.Grids
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Tensor.Grids
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval
variable {X:Type*} [Cat X] (u:Ultrafilter ℕ)
namespace Family
variable (a:Family X)
def error (t:Blend ℚ):=dist (a.center u) (t.eval a.f)^2
lemma step (t:Blend ℚ) (s:I) :
    ∃ L:ℕ→ℝ,Tendsto L ↑u
        (𝓝 ((1 - (s:ℝ))*a.error u t+(s:ℝ)^2*a.energy u (a.center u))) ∧
      ∀ n,avg n (fun q=>a.error u (t.fork (.leaf q) s))≤L n:=by
  let x:=t.eval a.f
  let z:=a.center u
  let rhs:=(1 - (s:ℝ))*a.error u t
  let k:=(1 - (s:ℝ))*s
  have hk:0≤k:=mul_nonneg (sub_nonneg.mpr s.2.2) s.2.1
  refine ⟨fun n=>rhs+s*avg n (a.cost z) - k*avg n (a.cost x) +
    k*(a.energy u x - a.energy u z), ?_, ?_⟩
  · have e:rhs+(s:ℝ)^2*a.energy u z=rhs+s*a.energy u z -
        k*a.energy u x+k*(a.energy u x - a.energy u z):=by unfold k;ring
    rw [e]
    exact ((((a.tendsto _ _).const_mul _).const_add rhs).sub
      ((a.tendsto _ _).const_mul _)).add_const _
  · intro n
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hk (sub_nonneg.mpr (a.minimal u x)))
    have h:(fun q=>a.error u (t.fork (.leaf q) s)) ≤
        (fun _=>rhs)+(s:ℝ)•a.cost z - k•a.cost x:=by
      intro q
      have he:=cn x (a.f q) s z
      rw [dist_comm z (a.f q),dist_comm x (a.f q)] at he
      exact he
    simpa [const] using mono n h
end Family
private lemma descent {c:Blend ℚ→ℝ} (D R:ℝ)
    (step:∀ t (s:I),iInf c≤(1 - (s:ℝ))*c t+s*R+(s:ℝ)^2*D)
    {r:ℝ} (hr:R<r) :
    ∃ t,c t<r:=by
  have:=Nonempty.intro (Blend.leaf (0:ℚ))
  obtain ⟨s,hs,hs'⟩:=exists_between
    (show 0 < min 1 ((r - R)/(|D| + 1)) by
      exact lt_min zero_lt_one (div_pos (by linarith) (by positivity)))
  obtain ⟨s1,h⟩:=lt_min_iff.mp hs'
  rw [lt_div_iff₀ (by positivity)] at h
  obtain ⟨t,ht⟩:=exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf c) (sq_pos_of_pos hs))
  have h':=step t ⟨s,hs.le,s1.le⟩
  change _≤(1 - s)*_+s*_+s^2*_ at h'
  refine ⟨t,lt_of_mul_lt_mul_left ?_ hs.le⟩
  linarith only [ht,h',mul_lt_mul_of_pos_left h hs,
    mul_le_mul_of_nonneg_left (le_abs_self D) (sq_nonneg s)]
private lemma cap {g:ℚ→ℝ} (hg:∀ q,g q≤1) (t:Blend ℚ):t.avg g≤1:=by
  induction t with
  | leaf=>exact hg _
  | fork l r s hl hr =>
    rw [Blend.avg]
    nlinarith [s.2.1,s.2.2]
def loss (S:Finset (Family X)) (g:ℚ→ℝ) (k:ℝ) (t:Blend ℚ) :=
  (∑ a∈S,a.error u t)+k*(1 - t.avg g)
variable {u} {g:ℚ→ℝ}
private lemma small_loss (hg:∀ q,g q≤1)
    (high:∀ᶠ n in (u:Filter ℕ),19/21≤avg n g)
    (S:Finset (Family X)) {k:ℝ} (hk:0<k) :
    ∃ t,loss u S g k t<k/10:=by
  let c:=loss u S g k
  let D := ∑ a∈S,a.energy u (a.center u)
  have bd:BddBelow (Set.range c):=by
    use 0
    rintro _ ⟨t,rfl⟩
    exact add_nonneg (Finset.sum_nonneg (fun a _=>sq_nonneg _))
      (mul_nonneg hk.le (sub_nonneg.mpr (cap hg t)))
  refine descent (c:=c) D (k*(2/21)) (fun t s => ?_) (by linarith)
  choose L Lt Lb using (fun a:Family X=>a.step u t s)
  let B:=k*((1 - (s:ℝ))*(1 - t.avg g)+s*(2/21))
  have tend:Tendsto (fun n=>(∑ a∈S,L a n)+B) (u:Filter ℕ)
      (𝓝 ((1 - (s:ℝ))*c t+s*(k*(2/21))+(s:ℝ)^2*D)):=by
    convert (tendsto_finsetSum S (fun a _=>Lt a)).add_const B using 2
    simp only [B,c,loss,D,Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ge_of_tendsto tend ?_
  filter_upwards [high] with n hn
  refine (lower (fun q=>ciInf_le bd (t.fork (.leaf q) s)) n).trans ?_
  have e:(fun q=>c (t.fork (.leaf q) s)) =
      (∑ a∈S,fun q=>a.error u (t.fork (.leaf q) s)) +
        k•((fun _=>1 - (1 - (s:ℝ))*t.avg g) - (s:ℝ)•g):=by
    ext q
    simp only [c,loss,Blend.avg,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul]
    ring
  rw [e,map_add,map_sum,map_smul,map_sub,map_smul,const]
  refine add_le_add (Finset.sum_le_sum (fun a _=>Lb a n))
    (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hn s.2.1]
private lemma finite_approx (hg:∀ q,g q≤1)
    (high:∀ᶠ n in (u:Filter ℕ),19/21≤avg n g)
    (S:Finset (Family X)) {ε:ℝ} (hε:0<ε) :
    ∃ t:Blend ℚ,9/10≤t.avg g ∧ ∀ a∈S,dist (t.eval a.f) (a.center u)<ε:=by
  have h:=sq_pos_of_pos hε
  obtain ⟨t,ht⟩:=small_loss hg high S h
  unfold loss at ht
  have nn (a:Family X):0≤a.error u t:=sq_nonneg _
  refine ⟨t,le_of_mul_le_mul_right ?_ h,fun a ha => ?_⟩
  · linarith [Finset.sum_nonneg (s:=S) (fun a _=>nn a)]
  · rw [dist_comm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    change a.error u t<_
    linarith [Finset.single_le_sum (fun a _=>nn a) ha,
      mul_nonneg h.le (sub_nonneg.mpr (cap hg t))]
lemma blend_filter (X:Type*) [Cat X] (hg:∀ q,g q≤1)
    (high:∀ᶠ n in (u:Filter ℕ),19/21≤avg n g) :
    ∃ F:Filter (Blend ℚ),F.NeBot∧(∀ᶠ t in F,9/10≤t.avg g) ∧
      ∀ a:Family X,Tendsto (fun t=>t.eval a.f) F (𝓝 (a.center u)):=by
  classical
  have:=Nonempty.intro (Blend.leaf (0:ℚ))
  choose! b hb hb' using
    (fun i:Finset (Family X)×ℝ=>finite_approx hg high i.1 (ε:=i.2))
  let F:=(atTop:Filter (Finset (Family X))) ×ˢ (𝓝[>] (0:ℝ))
  have pos:∀ᶠ i in F,0 < i.2:=tendsto_snd.eventually self_mem_nhdsWithin
  refine ⟨F.map b,inferInstance,eventually_map.mpr (pos.mono hb),fun a => ?_⟩
  refine Metric.tendsto_nhds.mpr (fun ε hε=>eventually_map.mpr ?_)
  filter_upwards [pos,tendsto_snd.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)),
    tendsto_fst.eventually (eventually_ge_atTop {a})] with i hi hi' ha
  exact (hb' i hi a (ha (Finset.mem_singleton_self a))).trans hi'
end Tensor.Grids
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spindle
open IsLocalRing
open Polynomial hiding map_dvd
private def center (p:Nat.Primes) (f:ℕ+):Ideal (Base p f)[X] :=
  (maximalIdeal _).comap constantCoeff
private instance (p:Nat.Primes) (f:ℕ+):(center p f).IsPrime :=
  inferInstanceAs (((maximalIdeal _).comap constantCoeff).IsPrime)
def Surface (p:Nat.Primes) (f:ℕ+):=Localization.AtPrime (center p f)
namespace Surface
variable {p:Nat.Primes} {f:ℕ+}
instance:CommRing (Surface p f):=inferInstanceAs (CommRing (Localization (Ideal.primeCompl (center p f))))
instance:IsDomain (Surface p f):=inferInstanceAs (IsDomain (Localization (Ideal.primeCompl (center p f))))
instance:IsLocalRing (Surface p f):=inferInstanceAs (IsLocalRing (Localization (Ideal.primeCompl (center p f))))
instance:IsNoetherianRing (Surface p f):=inferInstanceAs (IsNoetherianRing (Localization (Ideal.primeCompl (center p f))))
private local instance:Algebra (Base p f)[X] (Surface p f):=inferInstanceAs (Algebra (Base p f)[X] (Localization (Ideal.primeCompl (center p f))))
private local instance:IsLocalization (Ideal.primeCompl (center p f)) (Surface p f):=inferInstanceAs (IsLocalization (Ideal.primeCompl (center p f)) (Localization (Ideal.primeCompl (center p f))))
def inB:(Base p f) →+* (Surface p f):=(algebraMap (Base p f)[X] (Surface p f)).comp C
def u:(Surface p f):=algebraMap (Base p f)[X] (Surface p f) X
private lemma coeff_unit (y:(Ideal.primeCompl (center p f))):IsUnit (constantCoeff y.val) :=
  notMem_maximalIdeal.mp y.prop
def con:(Surface p f) →+* (Base p f):=IsLocalization.lift coeff_unit
private lemma con_map (x:(Base p f)[X]):con (algebraMap (Base p f)[X] (Surface p f) x)=constantCoeff x :=
  IsLocalization.lift_eq ..
@[simp] lemma con_inB (x:(Base p f)):con (inB x)=x:=by simp [inB,con_map]
@[simp] lemma con_u:con (u:(Surface p f))=0:=by simp [u,con_map]
lemma u_dvd (x:(Surface p f)):u ∣ x↔con x=0:=by
  constructor
  · rintro ⟨_,rfl⟩;simp
  intro h
  obtain ⟨⟨a,b⟩,e⟩:=IsLocalization.surj (Ideal.primeCompl (center p f)) x
  apply (IsLocalization.map_units (Surface p f) b).dvd_mul_right.mp
  rw [e]
  apply map_dvd
  apply X_dvd_iff.mpr
  change constantCoeff a=_
  rw [← con_map,← e,map_mul,h,zero_mul]
lemma u_prime:Prime (u:(Surface p f)):=by
  have inj:=IsLocalization.injective (Surface p f) (center p f).primeCompl_le_nonZeroDivisors
  refine ⟨(map_ne_zero_iff _ inj).mpr X_ne_zero,fun h=>(h.map con).ne_zero con_u, ?_⟩
  intro a b;simp [u_dvd]
lemma p_prime:Prime (p.val:(Surface p f)):=by
  apply (Ideal.span_singleton_prime ?_).mp
  · have hp:Prime (p.val:(Base p f)[X]):=by simpa using prime_C_iff.mpr (Base.p_prime (p:=p) (f:=f))
    have h:=IsLocalization.isPrime_of_isPrime_disjoint (Ideal.primeCompl (center p f)) (Surface p f) _
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    rw [Ideal.map_span,Set.image_singleton,map_natCast] at h
    apply h
    rw [Set.disjoint_left]
    intro x hx hm
    apply hx
    have:(p.val:(Base p f)[X])∈center p f:=by
      apply Ideal.mem_comap.mpr
      rw [map_natCast]
      exact Base.p_not_unit
    exact (Ideal.span_singleton_le_iff_mem _).mpr this hm
  · intro h;apply (Base.p_prime (p:=p) (f:=f)).ne_zero;rw [← map_natCast con,h,map_zero]
lemma u_ndvd:¬ u ∣ (p.val:(Surface p f)):=by
  rw [u_dvd,map_natCast];exact Base.p_prime.ne_zero
lemma p_ndvd:¬ (p.val:(Surface p f)) ∣ u :=
  mt (p_prime.irreducible.dvd_symm u_prime.irreducible) u_ndvd
lemma unit (x:(Surface p f)):IsUnit x↔IsUnit (con x):=by
  refine ⟨fun h=>h.map _,fun h=>notMem_maximalIdeal.mp (fun hm => ?_)⟩
  apply notMem_maximalIdeal.mpr (h.map inB)
  obtain ⟨b,e⟩:=(u_dvd (inB (con x) - x)).mpr (by simp)
  rw [sub_eq_iff_eq_add.mp e]
  exact add_mem (Ideal.mul_mem_right _ _ u_prime.not_isUnit) hm
lemma maximal:maximalIdeal (Surface p f)=Ideal.span {(p.val:(Surface p f)),u}:=by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro x hx
    obtain ⟨a,e⟩:=(Base.p_dvd (con x)).mpr (mt (unit x).mpr hx)
    obtain ⟨b,h⟩:=(u_dvd (x - (p.val:(Surface p f))*inB a)).mpr (by simp [e])
    exact Ideal.mem_span_pair.mpr ⟨inB a,b,by rw [mul_comm b,← h];ring⟩
  · rintro _ (rfl|h)
    · exact p_prime.not_isUnit
    rw [Set.mem_singleton_iff.mp h]
    exact u_prime.not_isUnit
lemma residue_card:1<Nat.card ((Surface p f) ⧸ maximalIdeal (Surface p f)):=by
  let:Field ((Surface p f) ⧸ maximalIdeal (Surface p f)):=Ideal.Quotient.field _
  have h (x:(Surface p f) ⧸ maximalIdeal (Surface p f)):x^p.val^f.val=x:=by
    obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x
    rw [← map_pow,Ideal.Quotient.eq]
    apply mt (unit _).mp
    rw [map_sub,map_pow, ← Base.p_dvd]
    exact Base.mod_p _
  have:=(powFixed_bound _ (one_lt_pow₀ p.prop.one_lt f.pos.ne') h).1
  exact Finite.one_lt_card
lemma exists_map (t:Ainf p) (ht : ‖W.ghost 0 t‖ < 1) :
    ∃ F:(Surface p f) →+* Ainf p,F u=t ∧ ∀ a,F (inB a)=Base.inc a:=by
  let g:=eval₂RingHom (Base.inc (f:=f)) t
  have h (y:(Ideal.primeCompl (center p f))):IsUnit (g y.val):=by
    let a:=constantCoeff y.val
    have hC:g (C a)=Base.inc a:=by simp [g]
    have hX:g X=t:=by simp [g]
    have d:X ∣ (y.val - C a) :=
      X_dvd_iff.mpr (by change constantCoeff (y.val - C a)=_;simp [a])
    have d':=map_dvd g d
    rw [hX,map_sub,hC] at d'
    obtain ⟨b,e⟩:=d'
    rw [W.unit_ghost _ 0]
    have ha : ‖W.ghost 0 (Base.inc a)‖ = 1 :=
      (W.unit_ghost _ _).mp ((coeff_unit y).map _)
    rw [← ha]
    apply cp_norm_eq_of_sub_lt
    rw [ha,← map_sub,e,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (W.norm_ghost_le ..)).trans_lt ht
  refine ⟨IsLocalization.lift h, ?_, ?_⟩
  · rw [u,IsLocalization.lift_eq];simp [g]
  · intro a;rw [inB,RingHom.comp_apply,IsLocalization.lift_eq];simp [g]
end Surface
end OAI.NumberTheory.RankCircuits.Spindle
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spindle
open Surface IsLocalRing
variable {p:Nat.Primes} {f:ℕ+}
structure Strand (ζ:(Surface p f) →+* Cp p) (ξ:(Surface p f)):Prop where
  zero:ζ ξ=0
  bound (x) : ‖ζ x‖ ≤ 1
  lt : ‖ζ u‖ < 1
  pos:0 < ‖ζ u‖
  mass:∃ i, ‖Base.age i (con ξ)‖ = ‖(p.val:Cp p)‖
namespace Strand
variable {ζ:Surface p f →+* Cp p} {ξ:Surface p f} (H:Strand ζ ξ)
include H
omit H in
lemma p_lt : ‖(p.val:Cp p)‖ < 1:=by
  rw [cp_norm_p];exact inv_lt_one_of_one_lt₀ (W.q_gt p)
lemma pivot:∃ a,IsUnit a∧con ξ=(p.val:Base p f)*a:=by
  obtain ⟨i,hi⟩:=H.mass
  obtain ⟨a,e⟩:=(Base.p_dvd (con ξ)).mpr
    (mt (Base.unit _ i).mp (hi.trans_lt p_lt).ne)
  rw [e,map_mul,map_natCast,norm_mul] at hi
  exact ⟨a,(Base.unit _ i).mpr ((mul_eq_left₀ (norm_ne_zero_iff.mpr
    (W.p_unit p).ne_zero)).mp hi),e⟩
lemma regular:IsRegular ξ:=by
  rw [isRegular_iff_ne_zero]
  rintro rfl
  obtain ⟨a,u,e⟩:=H.pivot
  exact mul_ne_zero Base.p_prime.ne_zero u.ne_zero (by rw [← e,map_zero])
lemma peel (x:(Surface p f)) (hx:¬ IsUnit x):∃ a b,x=u*a+ξ*b:=by
  obtain ⟨y,hy,e⟩:=H.pivot
  obtain ⟨c,h⟩:con ξ ∣ con x:=by
    rw [e, ← hy.dvd_mul_right]
    apply mul_dvd_mul_right
    exact (Base.p_dvd _).mpr (mt (unit x).mpr hx)
  obtain ⟨a,ha⟩:=(u_dvd (x - ξ*inB c)).mpr (by simp [h])
  exact ⟨a,inB c,sub_eq_iff_eq_add.mp ha⟩
lemma form (x:(Surface p f)) (hx:¬ ξ ∣ x) :
    ∃ (n:ℕ) (a:(Surface p f)),IsUnit a∧ξ ∣ x - u^n*a:=by
  let S:=(Surface p f) ⧸ Ideal.span {ξ}
  let π:(Surface p f) →+* S:=Ideal.Quotient.mk _
  have hn:π x≠0:=by
    rwa [Ne,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have:Nontrivial S:=⟨_,_,hn⟩
  have:IsLocalRing S := .of_surjective' π Ideal.Quotient.mk_surjective
  have:=IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  have hu:Ideal.span {π u} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top,isUnit_map_iff]
    exact u_prime.not_isUnit
  have hh:¬ ∀ n:ℕ,(π u)^n ∣ π x:=by
    intro d
    apply hn
    rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hu,Ideal.mem_iInf]
    intro n
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact d n
  have hd (z:S) (hz:¬ IsUnit z):π u ∣ z:=by
    obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective z
    obtain ⟨a,b,rfl⟩:=H.peel y (mt (isUnit_map_iff π y).mpr hz)
    have h0:π ξ=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
    change π u ∣ π _
    simp [h0]
  obtain ⟨n,z,hz,e⟩:=factor _ _ hh hd
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
  exact ⟨n,a,(isUnit_map_iff π _).mp hz,Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp (show π x=π _ from by rw [map_mul,map_pow];exact e))⟩
lemma kills {x} (h:ξ ∣ x):ζ x=0:=by
  obtain ⟨_,rfl⟩:=h
  rw [map_mul,H.zero,zero_mul]
lemma dvd (x:(Surface p f)):ξ ∣ x↔ζ x=0:=by
  refine ⟨H.kills,fun h => ?_⟩
  by_contra hn
  obtain ⟨n,a,ha,e⟩:=H.form x hn
  have e':=H.kills e
  rw [map_sub,sub_eq_zero,h,map_mul,map_pow] at e'
  exact mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp H.pos)) (ha.map _).ne_zero e'.symm
lemma unit_norm (x:(Surface p f)):IsUnit x ↔ ‖ζ x‖ = 1:=by
  constructor
  · intro h
    obtain ⟨y,e⟩:=h.exists_right_inv
    refine (H.bound x).antisymm ?_
    rw [← norm_one (α:=Cp p),← map_one ζ, ← e,map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (H.bound _)
  · intro h
    by_contra hn
    obtain ⟨a,b,rfl⟩:=H.peel x hn
    rw [map_add,map_mul,map_mul,H.zero,zero_mul,add_zero,norm_mul] at h
    exact ((mul_le_of_le_one_right H.pos.le (H.bound a)).trans_lt H.lt).ne h
lemma normalized (x:(Surface p f)) (hx:ζ x≠0) :
    ∃ (n:ℕ) (a:(Surface p f)),IsUnit a∧ζ x=ζ u^n*ζ a:=by
  obtain ⟨n,a,ha,e⟩:=H.form x (mt H.kills hx)
  rw [H.dvd,map_sub,map_mul,map_pow,sub_eq_zero] at e
  exact ⟨n,a,ha,e⟩
lemma equation (e:ℕ) (he:e≠0) (hv : ‖ζ u‖^e = ‖(p.val:Cp p)‖) :
    ∃ a b:(Surface p f),IsUnit a∧IsUnit b∧ξ=(p.val:(Surface p f))*a - u^e*b:=by
  obtain ⟨n,c,hc,h⟩:=H.normalized (p.val:(Surface p f)) (by simpa using (W.p_unit p).ne_zero)
  have en:=congrArg norm h
  rw [norm_mul,norm_pow,(H.unit_norm _).mp hc,mul_one,map_natCast,← hv] at en
  obtain rfl:=(pow_right_strictAnti₀ H.pos H.lt).injective en.symm
  obtain ⟨d,hd⟩:ξ ∣ (p.val:(Surface p f)) - u^n*c :=
    (H.dvd _).mpr (by rw [map_sub,h,map_mul,map_pow,sub_self])
  have g:=congrArg con hd
  obtain ⟨y,-,hy⟩:=H.pivot
  rw [map_sub,map_natCast,map_mul,map_pow,con_u,zero_pow he,zero_mul,sub_zero,map_mul,hy,mul_assoc] at g
  have du:IsUnit d:=(unit _).mpr (isUnit_of_dvd_one ⟨y,mul_left_cancel₀
    Base.p_prime.ne_zero (by rw [mul_one,mul_comm (con d) y];exact g)⟩)
  obtain ⟨a,ea⟩:=du.exists_right_inv
  have ha:=isUnit_of_dvd_one (show a ∣ 1 from ea ▸ dvd_mul_left ..)
  exact ⟨a,c*a,ha,hc.mul ha,by rw [← mul_assoc,← sub_mul,hd,mul_assoc,ea,mul_one]⟩
lemma quotient (x y:(Surface p f)) (h : ‖ζ x‖ ≤ ‖ζ y‖):ζ x/ζ y∈ζ.range:=by
  by_cases hx:ζ x=0
  · simp [hx]
  have hy:=norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h)
  obtain ⟨m,a,ha,ea⟩:=H.normalized x hx
  obtain ⟨n,b,hb,eb⟩:=H.normalized y hy
  rw [ea,eb,norm_mul,norm_mul,norm_pow,norm_pow,
    (H.unit_norm _).mp ha,(H.unit_norm _).mp hb,mul_one,mul_one] at h
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show n ≤ m from le_of_not_gt
    (fun e=>(pow_right_strictAnti₀ H.pos H.lt e).not_ge h))
  obtain ⟨c,e⟩:=hb.exists_right_inv
  have hz:ζ b*ζ c=1:=by rw [← map_mul,e,map_one]
  refine ⟨u^k*a*c,(eq_div_iff hy).mpr ?_⟩
  rw [ea,eb,map_mul,map_mul,map_pow,pow_add]
  linear_combination (ζ u)^n*(ζ u)^k*ζ a*hz
open IntermediateField
lemma lifts {K:Type} [Field K] [NumberField K] (v:FinEmb K p)
    (t:K) (ht:ℚ⟮t⟯ = ⊤) (h:v t∈ζ.range)
    (x:K) (hx : ‖v x‖ ≤ 1):v x∈ζ.range:=by
  let L:=Subfield.closure (ζ.range:Set (Cp p))
  let I:IntermediateField ℚ K :=
    (L.comap v).toIntermediateField (by intro q;simp)
  have h':v x∈L:=by
    change x∈I
    exact (ht ▸ adjoin_simple_le_iff.mpr (show t∈I from Subfield.subset_closure h) :
      (⊤ : IntermediateField ℚ K)≤I) (mem_top)
  rw [show L=Subfield.closure ↑ζ.range from rfl,
    Subfield.mem_closure_iff,Subring.closure_eq] at h'
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,e⟩:=h'
  rw [← e] at hx ⊢
  by_cases hb:ζ b=0
  · simp [hb]
  rw [norm_div,div_le_one (norm_pos_iff.mpr hb)] at hx
  exact H.quotient _ _ hx
end Strand
end OAI.NumberTheory.RankCircuits.Spindle
end
noncomputable section
namespace OAI.NumberTheory.RFS.Op.Short
open OAI.NumberTheory.RankCircuits NSA Growth
open Matrix Module Classical
variable {K S:Type} [Field K] [Fintype S]
lemma exists_coords (V:Submodule K (S→K)) :
    ∃ I:Set S,Fintype.card I=finrank K V ∧
    ∀ x∈V,(∀ i∈I,x i=0)→x=0:=by
  let f:S→Module.Dual K V:=fun i=>(LinearMap.proj i).comp V.subtype
  obtain ⟨ι,a,ha,h,h'⟩:=exists_linearIndependent' K f
  let:=Fintype.ofInjective a ha
  let g:=LinearMap.pi (f ∘ a)
  have inj (x:V) (hx:g x=0):x=0:=by
    have test (ℓ) (hl:ℓ∈Submodule.span K (Set.range (f ∘ a))):ℓ x=0:=by
      induction hl using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨i,rfl⟩:=hm
        exact congrFun hx i
      | zero=>simp
      | add _ _ _ _ h k=>simp [h,k]
      | smul _ _ _ h=>simp [h]
    rw [h] at test
    ext i
    exact test (f i) (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨Set.range a, ?_,fun x hx he => ?_⟩
  · rw [←@Nat.card_eq_fintype_card, ←Nat.card_congr (Equiv.ofInjective a ha),Nat.card_eq_fintype_card]
    apply le_antisymm
    · simpa [Subspace.dual_finrank_eq] using h'.fintype_card_le_finrank
    · simpa using g.finrank_le_finrank_of_injective (injective_iff_map_eq_zero g |>.mpr inj)
  · exact congrArg Subtype.val (inj ⟨x,hx⟩ (funext fun i=>he _ (Set.mem_range_self i)))
lemma complete [DecidableEq S] (A:Matrix S S K) :
    ∃ (B:Matrix S S K) (p:S→Prop),
      let M:Matrix S S K:=diagonal (fun i=>if p i then 1 else 0)
      (∀ i j,B i j=0∨B i j=1)∧B*M=B∧Function.Injective (A+B).mulVec ∧
        M.rank+A.rank=Fintype.card S:=by
  obtain ⟨I,cI,testI⟩:=exists_coords A.mulVecLin.ker
  obtain ⟨J,cJ,testJ⟩:=exists_coords A.mulVecLin.range
  have card:Fintype.card I+Fintype.card J=Fintype.card S:=by
    rw [cI,cJ,add_comm,LinearMap.finrank_range_add_finrank_ker,finrank_fintype_fun_eq_card]
  let e : ↥(Jᶜ) ≃ I:=Fintype.equivOfCardEq (by rw [Fintype.card_compl_set, ←card];omega)
  let B:Matrix S S K := .of fun i j =>
    if h:i∈Jᶜ then (if j=e ⟨i,h⟩ then 1 else 0) else 0
  refine ⟨B,(· ∈ I),fun i j=>by simp only [B,of_apply];split_ifs <;> simp,
    ?_, ?_, ?_⟩
  · ext i j
    simp only [mul_diagonal,B,of_apply]
    split
    · split
      · subst j;simp
      · simp
    · simp
  · apply (injective_iff_map_eq_zero (A+B).mulVecLin).mpr
    intro x hx
    change (A+B) *ᵥ x=0 at hx
    rw [add_mulVec] at hx
    have ax:A *ᵥ x=0:=by
      refine testJ _ ⟨x,rfl⟩ (fun i hi => ?_)
      have bi:(B *ᵥ x) i=0:=by simp [B,mulVec,dotProduct,hi]
      simpa [bi] using congrFun hx i
    rw [ax,zero_add] at hx
    refine testI x ax (fun i hi => ?_)
    obtain ⟨⟨j,hj⟩,eq⟩:=e.surjective ⟨i,hi⟩
    simpa only [mulVec,dotProduct,B,of_apply,dite_eq_left hj,eq,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.zero_apply] using congrFun hx j
  · rw [rank_diagonal]
    rw [cJ] at card
    simpa using! card
lemma exists_matrix (V:Set (S→K)) (hz:0∈V) :
    ∃ B:Matrix S S K,(∀ j,B.col j∈V)∧B.rank=finrank K (Submodule.span K V):=by
  obtain ⟨b,hb,h,li⟩:=exists_linearIndependent K V
  have:=li.finite
  let:=Fintype.ofFinite b
  have c:Fintype.card b≤Fintype.card S:=by simpa using li.fintype_card_le_finrank
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le c
  let f:=Function.extend e (fun x:b=>(⟨x,hb x.property⟩:V)) (fun _=>⟨0,hz⟩)
  let B:Matrix S S K := .of fun i j=>(f j).val i
  refine ⟨B,fun j=>(f j).property, ?_⟩
  have:Submodule.span K (Set.range B.col)=Submodule.span K V:=by
    apply le_antisymm
    · apply Submodule.span_mono;rintro _ ⟨j,rfl⟩;exact (f j).property
    · rw [←h];apply Submodule.span_mono
      intro x hx
      refine ⟨e ⟨x,hx⟩, ?_⟩
      change (f _).val=_
      rw [show f _=_ from e.injective.extend_apply _ _ ⟨x,hx⟩]
  rw [rank_eq_finrank_span_cols,this]
end OAI.NumberTheory.RFS.Op.Short
end
noncomputable section
namespace OAI.NumberTheory.RFS.Op.Short
open OAI.NumberTheory.RankCircuits NSA Square Growth
open Matrix Module Real Classical
variable {K S:Type} [Field K] [NumberField K] [Fintype S]
variable (K) in
def box (c:ℝ):Finset K:=(HR.ball 0 (exp c)).map (⟨Subtype.val,Subtype.val_injective⟩:(NumberField.RingOfIntegers K) ↪ K)
lemma box_bounds {c:ℝ} {x:K} (h:x∈box K c) :
    IsIntegral ℤ x ∧ ∀ v:Arch K, ‖v x‖ ≤ exp c/2:=by
  obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp h
  rw [HR.mem_ball] at hx
  simp only [Pi.zero_apply,sub_zero] at hx
  exact ⟨x.property,fun v=>norm_le_har (hx v) (hx _)⟩
lemma mem_box {c:ℝ} {x:K}
    (h:IsIntegral ℤ x) (k:∀ v:Arch K, ‖v x‖ ≤ exp c/4) :
    x∈box K c :=
  Finset.mem_map.mpr ⟨⟨x,h⟩,HR.mem_ball.mpr fun v=>by
    rw [Pi.zero_apply,sub_zero]
    exact (abs_hart_le v x).trans (by linarith [k v]),rfl⟩
lemma zero_mem_box (c:ℝ):(0:K)∈box K c :=
  mem_box isIntegral_zero (fun _=>by simp;positivity)
lemma card_box_pos (c:ℝ):0<((box K c).card:ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,zero_mem_box c⟩)
lemma card_box {c:ℝ} (hc:4*HR.rad K≤c) :
    (finrank ℚ K:ℝ)*(c - rdLog K/2 - 1)≤log (box K c).card ∧
    log (box K c).card≤(finrank ℚ K:ℝ)*(c - rdLog K/2+1):=by
  rw [box,Finset.card_map]
  have h:4*HR.rad K≤exp c:=by linarith [add_one_le_exp c]
  have:=abs_le.mp ((HR.ball_exp 0 c h).2.trans (mul_le_mul_of_nonneg_left
    ((div_le_one (exp_pos _)).mpr h) (deg_cast_pos K).le))
  constructor <;> linarith
variable (A:Matrix S S K) (c:ℝ)
lemma image_box (ok:Square.Integral A)
    {x:S→K} (h:∀ i,x i∈box K c) (i:S) :
    (A *ᵥ x) i∈box K (rowHt A+c+1):=by
  rw [mulVec,dotProduct]
  refine mem_box (IsIntegral.sum _ fun j _=>(ok i j).mul (box_bounds (h j)).1)
    (fun v => ?_)
  rw [map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_mul,norm_mul]
  refine (Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left
    ((box_bounds (h j)).2 v) (norm_nonneg _)).trans ?_
  rw [←Finset.sum_mul,exp_add,exp_add]
  refine (mul_le_mul_of_nonneg_right (le_rowHt A v i) (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 1)
    (mul_nonneg (exp_pos (rowHt A)).le (exp_pos c).le)]
def short:Set (S→K) :=
  {x | A *ᵥ x=0 ∧ ∀ i,IsIntegral ℤ (x i) ∧ ∀ v:Arch K, ‖v (x i)‖ ≤ exp c}
def size:=finrank K (Submodule.span K (short A c))
lemma card_le (ok:Square.Integral A) :
    (box K c).card^Fintype.card S ≤
    (box K (rowHt A+c+1)).card^A.rank*(box K c).card^size A c:=by
  obtain ⟨I,ci,ti⟩:=exists_coords A.mulVecLin.range
  obtain ⟨J,cj,tj⟩:=exists_coords (Submodule.span K (short A c))
  let f (x:S→box K c):=(fun i:I=>(⟨_,image_box A c ok (fun i=>(x i).property) i⟩ :
    box K (rowHt A+c+1)),fun i:J=>x i)
  have hf:Function.Injective f:=by
    intro x y e
    let z:=(fun i=>(x i).val) - (fun i=>(y i).val)
    have hz:z∈short A c:=by
      refine ⟨ti _ ⟨z,rfl⟩ (fun i hi => ?_),fun i => ?_⟩
      · dsimp [z];rw [ mulVec_sub,Pi.sub_apply,sub_eq_zero]
        exact congrArg Subtype.val (congrFun (congrArg Prod.fst e) ⟨i,hi⟩)
      · have a:=box_bounds (x i).property
        have b:=box_bounds (y i).property
        refine ⟨a.1.sub b.1,fun v => ?_⟩
        dsimp [z]
        rw [map_sub]
        exact (norm_sub_le ..).trans (by linarith [a.2 v,b.2 v])
    have zz:z=0:=by
      apply tj z (Submodule.subset_span hz)
      intro i hi
      exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun (congrArg Prod.snd e) ⟨i,hi⟩))
    funext i;exact Subtype.ext (congrFun (sub_eq_zero.mp zz) i)
  simpa only [Fintype.card_prod,Fintype.card_fun,ci,cj,Fintype.card_coe] using!
    Fintype.card_le_of_injective _ hf
lemma size_bound (ok:Square.Integral A) (hc:4*HR.rad K≤c) :
    (Fintype.card S - A.rank - size A c:ℝ)*(c - rdLog K/2 - 1) ≤
      A.rank*(rowHt A+3):=by
  have nat:=(Nat.cast_le (α:=ℝ)).mpr (card_le A c ok)
  push_cast at nat
  have h:=log_le_log (pow_pos (card_box_pos c) _) nat
  rw [log_mul (pow_ne_zero _ (card_box_pos _).ne') (pow_ne_zero _ (card_box_pos _).ne'),
    log_pow,log_pow,log_pow] at h
  have size_le:size A c≤Fintype.card S:=by
    simpa [size] using (Submodule.finrank_le (Submodule.span K (short A c)))
  apply le_of_mul_le_mul_left _ (deg_cast_pos K)
  have hc':4*HR.rad K≤rowHt A+c+1:=by linarith [rowHt_nonneg A]
  linarith [mul_le_mul_of_nonneg_left (card_box hc).1
              (sub_nonneg.mpr (Nat.cast_le.mpr size_le)),
            mul_le_mul_of_nonneg_left (card_box hc').2 (Nat.cast_nonneg (α:=ℝ) A.rank)]
lemma exists_short (ok:Square.Integral A) (hc:4*HR.rad K≤c)
    {ε:ℝ} (hpos:0<c - rdLog K/2 - 1)
    (h:rowHt A+3≤ε*(c - rdLog K/2 - 1)) :
    ∃ B:Matrix S S K,A*B=0∧Square.Integral B ∧
      (∀ i j (v:Arch K), ‖v (B i j)‖ ≤ exp c) ∧
      (1-ε)*Fintype.card S≤(A.rank+B.rank:ℝ):=by
  have hz:0∈short A c :=
    ⟨mulVec_zero _,fun i=>⟨isIntegral_zero,fun v=>by simpa using (exp_pos c).le⟩⟩
  obtain ⟨B,col,eq⟩:=exists_matrix _ hz
  refine ⟨B, ?_,fun i j=>((col j).2 i).1,fun i j=>((col j).2 i).2, ?_⟩
  · ext i j;exact congrFun (col j).1 i
  · have k:=(size_bound A c ok hc).trans
      (mul_le_mul (Nat.cast_le.mpr A.rank_le_card_width) h
        (by linarith [rowHt_nonneg A]) (by positivity))
    change B.rank=size A c at eq
    rw [eq]
    apply le_of_mul_le_mul_right _ hpos
    linarith
end OAI.NumberTheory.RFS.Op.Short
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
abbrev Du (V:C.Obj):=(HX.Obj.prod V V)
abbrev Choir (V:C.Obj):=(HX.Obj.prod (Du (Du V)) (Du (Du (Du V))))
abbrev Bell (V:C.Obj):=(HX.Obj.prod (Du (Du V)) (Du V))
abbrev AW (V W:C.Obj):=kx.Arr V.wire W.wire
structure Chime (V:C.Obj) where
  ua:AW (Du V) V:=0
  ub:AW (Du V) V:=0
  uc:AW (Du V) V:=0
  ac:AW V V:=0
  x:AW (Du V) (Du V):=0
  a:AW V (Du V):=0
  b:AW V (Du V):=0
  c:AW V (Du V):=0
  d:AW V (Du V):=0
namespace Chime
abbrev fst:AW (Du V) V:=Knobs.fst ..
abbrev snd:AW (Du V) V:=Knobs.snd ..
abbrev inl:AW V (Du V):=Knobs.inl ..
abbrev inr:AW V (Du V):=Knobs.inr ..
abbrev matrix (L:Chime V):AW (Choir V) (Bell V) :=
  let r:AW (Choir V) (Du (Du V)):=Knobs.fst ..
  let s:AW (Choir V) (Du (Du (Du V))):=Knobs.snd ..
  let x:=(fst (V:=Du V)).comp r
  let y:=(snd (V:=Du V)).comp r
  let ab:=(fst (V:=Du (Du V))).comp s
  let cd:=(snd (V:=Du (Du V))).comp s
  let a:=(fst (V:=Du V)).comp ab
  let b:=(snd (V:=Du V)).comp ab
  let c:=(fst (V:=Du V)).comp cd
  let d:=(snd (V:=Du V)).comp cd
  let f:=fst (V:=V)
  let g:=snd (V:=V)
  let sa:=f.comp a - L.ua.comp x
  let sb:=f.comp b - L.ub.comp x
  let sc:=f.comp c - (L.uc.comp x+L.ac.comp (g.comp a))
  let sd:=f.comp d - g.comp b
  ((sa.pair sb).pair (sc.pair sd)).pair <| y+(L.x.comp x+L.a.comp (g.comp a)
    + L.b.comp (g.comp b)+L.c.comp (g.comp c)+L.d.comp (g.comp d))
abbrev lines (X Y:(Du V).Sub) (a b c d:(HX.Hom V V)):(Choir V).Sub :=
  (X.prod Y).prod ((a.graph.prod b.graph).prod (c.graph.prod d.graph))
def Echo (L:Chime V) (X Y:(Du V).Sub) (a b c d:(HX.Hom V V)):Prop :=
  ((lines X Y a b c d).zone.image L.matrix).dim≤4*V.dim+Y.dim
variable [V.Whole] {s:Obs G}
def response (L:Chime V) (x:(Du V).El s) (a b c d:V.El s) :=
  (Du V).byMap (Du V) L.x x+V.byMap (Du V) L.a a+V.byMap (Du V) L.b b
    + V.byMap (Du V) L.c c+V.byMap (Du V) L.d d
lemma hit (L:Chime V) (x y a b c d:(Du V).El s) :
    (Choir V).byMap (Bell V) L.matrix
      ((x.pair y).pair ((a.pair b).pair (c.pair d))) =
    (El.pair
      (El.pair (a.fst - (Du V).byMap V L.ua x) (b.fst - (Du V).byMap V L.ub x))
      (El.pair (c.fst - ((Du V).byMap V L.uc x+V.byMap V L.ac a.snd)) (d.fst - b.snd))).pair
      (y+L.response x a.snd b.snd c.snd d.snd):=by
  apply El.raw_inj.mp
  simp [matrix,response,fst,snd]
def answer (L:Chime V) (a b c d:(HX.Hom V V)) (x:(Du V).El s) :=
  let da:=a ((Du V).byMap V L.ua x)
  let db:=b ((Du V).byMap V L.ub x)
  L.response x da db (c ((Du V).byMap V L.uc x+V.byMap V L.ac da)) (d db)
variable {L:Chime V} {a b c d:(HX.Hom V V)} {X Y:(Du V).Sub}
lemma Echo.mem (h:L.Echo X Y a b c d) (x:(Du V).El s) (hx:((X).contains x)) :
    ((Y).contains (L.answer a b c d x)):=by
  let f:=(Choir V).byMap (Bell V) L.matrix
  let R:=f.image (lines X Y a b c d)
  have strike {s} {x y:(Du V).El s} (hx:((X).contains x)) (hy:((Y).contains y))
      (i j k l:V.El s) :
      ((R).contains (f ((x.pair y).pair (((i.pair (a i)).pair (j.pair (b j))).pair
        ((k.pair (c k)).pair (l.pair (d l))))))) :=
    f.mem_image_of_mem (by simp [lines,hx,hy])
  have dR:R.dim≤4*V.dim+Y.dim:=by
    rw [Sub.dim_zone,show R.zone=_ from zone_byMap_image ..]
    exact h
  have dom:R.dom = ⊤ := by
    rw [eq_top_iff]
    intro t z _
    have hz:=strike X.zero_mem Y.zero_mem z.fst.fst z.fst.snd
      (z.snd.fst+V.byMap V L.ac (a z.fst.fst)) (z.snd.snd+b z.fst.snd)
    rw [hit] at hz
    simp only [El.fst_pair,El.snd_pair,Hom.apply_zero,sub_zero,zero_add,add_sub_cancel_right,
      El.eta] at hz
    exact Sub.mem_dom.mpr ⟨_,hz⟩
  have vert:Y=R.vert:=by
    apply Sub.eq_of_le_of_dim_ge
    · intro t y hy
      rw [Sub.mem_vert]
      have hy:=strike X.zero_mem hy 0 0 0 0
      rw [hit] at hy
      simpa [response] using hy
    · have hd:R.dom.dim=4*V.dim:=by rw [dom];simp [Du];ring
      linarith only [dR,hd,R.dim_vert_add_dom]
  rw [vert,Sub.mem_vert]
  let i:=(Du V).byMap V L.ua x
  let j:=(Du V).byMap V L.ub x
  have he:=strike hx Y.zero_mem i j ((Du V).byMap V L.uc x+V.byMap V L.ac (a i)) (b j)
  rw [hit] at he
  simpa [answer,i,j] using he
end Chime
end OAI.NumberTheory.EllipticRank.Arrow
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
namespace Chime
abbrev mask (V:C.Obj):Chime V :=
  { ua:=fst (V:=V),ub:=snd (V:=V),a:=inl (V:=V),b:=inr (V:=V) }
abbrev add (V:C.Obj):Chime V :=
  { ua:=fst (V:=V),ub:=fst (V:=V),uc:=fst (V:=V)
    a:=inr (V:=V),b:=inr (V:=V),c := -inr (V:=V) }
abbrev slide (V:C.Obj) (s t:AW V V):Chime V :=
  { ua:=fst (V:=V),ub:=t.comp (fst (V:=V)),a:=(inr (V:=V)).comp s,b := -inr (V:=V) }
abbrev square (V:C.Obj):Chime V :=
  { ua:=fst (V:=V),ub:=fst (V:=V),ac:=Knobs.id _,c:=inr (V:=V),d := -inr (V:=V) }
variable [V.Whole] {a b c d:(HX.Hom V V)} {X Y:(Du V).Sub}
@[local simp] private theorem lift_fst :
    (Du V).byMap V (fst (V:=V))=Hom.fst .. := rfl
@[local simp] private theorem lift_snd :
    (Du V).byMap V (snd (V:=V))=Hom.snd .. := rfl
@[local simp] private theorem lift_inl :
    V.byMap (Du V) (inl (V:=V))=Hom.inl .. := rfl
@[local simp] private theorem lift_inr :
    V.byMap (Du V) (inr (V:=V))=Hom.inr .. := rfl
@[local simp] private theorem lift_neg {U:C.Obj} [U.Whole] (f:AW V U) :
    V.byMap U (-f) = -V.byMap U f:=by
  apply Hom.ext;intro;apply El.raw_inj.mp;simp
lemma keeps (h:(mask V).Echo X Y a b c d) :
    (a.prod b).image X≤Y:=by
  intro s y hy
  obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp hy
  convert h.mem x hx using 1
  apply El.ext <;> simp [answer,response]
lemma adds (h:(add V).Echo a.graph a.graph a b c d):c=a+b:=by
  apply Hom.ext
  intro x
  have he:=h.mem (x.pair (a x)) (by simp)
  symm
  rw [←sub_eq_zero];symm
  simpa [add,answer,response,← sub_eq_add_neg] using he
lemma slides {s t} (h:(slide V s t).Echo a.graph a.graph a b c d) :
    (V.byMap V s).comp a=b.comp (V.byMap V t):=by
  apply Hom.ext
  intro x
  have he:=h.mem (x.pair (a x)) (by simp)
  rw [←sub_eq_zero];symm
  simpa [slide,answer,response,byMap_comp _ V _ _ _,← sub_eq_add_neg] using he
lemma squares (h:(square V).Echo a.graph a.graph a b c d):c.comp a=d.comp b:=by
  apply Hom.ext
  intro x
  have he:=h.mem (x.pair (a x)) (by simp)
  rw [←sub_eq_zero];symm
  simpa [square,answer,response,← sub_eq_add_neg] using he
abbrev twice (V:C.Obj) (s:AW V V):AW (Du (Du V)) (Du V) :=
  (snd (V:=Du V))+(s.prod s).comp (fst (V:=Du V))
lemma keeps_plain (s:AW V V)
    (h:((X.zone.prod X.zone).image (twice V s)).dim≤X.dim) :
    ((V.byMap V s).prod (V.byMap V s)).image X≤X:=by
  let f:=(Du (Du V)).byMap (Du V) (twice V s)
  let g:=(V.byMap V s).prod (V.byMap V s)
  have on {u} (x y:(Du V).El u):f (x.pair y)=y+g x:=by
    apply El.raw_inj.mp
    rw [raw_byMap]
    simp [g,twice,fst,snd]
  have hx:X=f.image (X.prod X):=by
    apply Sub.eq_of_le_of_dim_ge
    · intro t y hy
      exact Hom.mem_image.mpr ⟨(El.pair 0 y),by simp [hy],by rw [on];simp⟩
    · rw [Sub.dim_zone,zone_byMap_image];exact h
  intro t y hy
  obtain ⟨x,hx',rfl⟩:=Hom.mem_image.mp hy
  rw [hx]
  exact Hom.mem_image.mpr ⟨x.pair 0,by simp [hx'],by rw [on,zero_add]⟩
lemma isGraph (h:X.zone.dim≤V.dim)
    (d:V.dim≤(X.zone.image (fst (V:=V))).dim):X.IsGraph ⊤ := by
  rw [Sub.isGraph_iff,leAt_top,leAt_top]
  have dom:X.dom = ⊤ := by
    apply Sub.eq_of_le_of_dim_ge le_top
    rw [Sub.dim_top,Sub.dim_zone,Sub.zone_dom]
    exact d
  refine ⟨dom.ge,(Sub.eq_of_le_of_dim_ge bot_le ?_).ge⟩
  have k:=X.dim_vert_add_dom
  rw [dom,Sub.dim_top,Sub.dim_zone X] at k
  rw [Sub.dim_bot]
  linarith only [k,h]
lemma active {e:G.R}
    (d:V.dim≤(a.graph.zone.image (snd (V:=V))).dim+e) :
    a.ker.dim≤e:=by
  have r:a.range=(Hom.snd V V).image a.graph:=by
    apply Obj.Sub.ext;intro;simp [Hom.mem_range,Hom.mem_image,El.exists_pair]
  have k:=a.dim_ker_add_range
  rw [r,Sub.dim_zone ((Hom.snd V V).image _)] at k
  rw [← lift_snd,zone_byMap_image] at k
  linarith only [k,d]
end Chime
end OAI.NumberTheory.EllipticRank.Arrow
end
noncomputable section
namespace OAI.NumberTheory.RFS.Init
open OAI.NumberTheory.RankCircuits NSA Square Growth
namespace Represent
open Classical
variable {S I G K:Type} [Field K]
def act (m:G→Equiv.Perm I) (a:MonoidAlgebra K G):Matrix I I K :=
  Matrix.of fun i j=>a.coeff.sum (fun g x=>if i=m g j then x else 0)
variable (m:G→Equiv.Perm I)
@[simp] theorem act_zero:act m (0:MonoidAlgebra K G)=0:=by
  ext;simp [act]
@[simp] theorem act_add (a b:MonoidAlgebra K G):act m (a+b)=act m a+act m b:=by
  ext;simp [act]
  apply Finsupp.sum_add_index'
  · simp
  · intros;split <;> simp
@[simp] theorem act_single (g:G) (x:K) (i j) :
    act m (MonoidAlgebra.single g x) i j=if i=m g j then x else 0:=by
  simp [act]
lemma act_sum {ι:Type} {s:Finset ι} (f:ι→MonoidAlgebra K G) :
    act m (∑ i∈s,f i) = ∑ i∈s,act m (f i) :=
  map_sum (⟨⟨act m,act_zero m⟩,act_add m⟩:_ →+ Matrix I I K) ..
lemma act_mul [Fintype I] [Group G] (a b:MonoidAlgebra K G)
    (hm:∀ g∈a.coeff.support, ∀ h∈b.coeff.support,m (g*h)=m g*m h) :
    act m (a*b)=act m a*act m b:=by
  rw [←a.sum_coeff_single, ←b.sum_coeff_single]
  simp only [Finsupp.sum,Finset.sum_mul,act_sum]
  simp only [Finset.mul_sum,act_sum]
  refine Finset.sum_congr rfl fun g hg=>Finset.sum_congr rfl fun h hh => ?_
  ext i j
  rw [MonoidAlgebra.single_mul_single,act_single,hm g hg h hh]
  simp [Matrix.mul_apply,mul_ite,ite_mul] <;> rfl
def send (A:Matrix S S (MonoidAlgebra K G)):Matrix (I×S) (I×S) K :=
  Matrix.of fun i j=>act m (A i.2 j.2) i.1 j.1
@[simp] theorem send_apply (A:Matrix S S (MonoidAlgebra K G)) (i j) :
    send m A i j=act m (A i.2 j.2) i.1 j.1:=rfl
lemma send_zero:send m (0:Matrix S S (MonoidAlgebra K G))=0:=by ext;simp
lemma send_add (A B:Matrix S S (MonoidAlgebra K G)) :
    send m (A+B)=send m A+send m B:=by ext;simp
lemma send_mul [Group G] [Fintype I] [Fintype S] (A B:Matrix S S (MonoidAlgebra K G))
    (hm:∀ i j k, ∀ g∈(A i k).coeff.support, ∀ h∈(B k j).coeff.support,
      m (g*h)=m g*m h) :
    send m (A*B)=send m A*send m B:=by
  ext i j
  rw [send_apply,Matrix.mul_apply,act_sum,Matrix.sum_apply,Matrix.mul_apply,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [act_mul _ _ _ (hm _ _ _),Matrix.mul_apply]
  rfl
lemma send_ok (A:Matrix S S (MonoidAlgebra K G))
    (h:∀ i j g,IsIntegral ℤ ((A i j).coeff g)) :
    Integral (send m A):=by
  intro i j
  rw [send_apply,act,Matrix.of_apply,Finsupp.sum]
  exact IsIntegral.sum _ (fun _ _=>by split;exact h ..; exact isIntegral_zero)
lemma send_local (A:Matrix S S (MonoidAlgebra K G)) {p:Nat.Primes} (v:FinEmb K p)
    (h:∀ i j g, ‖v ((A i j).coeff g)‖ ≤ 1) (i j) :
    ‖v (send m A i j)‖ ≤ 1:=by
  change send m A i j∈(cpInt p).toSubring.comap v
  rw [send_apply,act,Matrix.of_apply,Finsupp.sum]
  exact sum_mem (fun _ _=>by split;exact h ..; exact zero_mem _)
lemma act_ht [Fintype I] (a:MonoidAlgebra K G) (v:Arch K) (i:I) :
    ∑ j, ‖v (act m a i j)‖ ≤ ∑ g∈a.coeff.support, ‖v (a.coeff g)‖ := by
  simp only [act,Matrix.of_apply,Finsupp.sum,map_sum]
  refine (Finset.sum_le_sum fun j _=>norm_sum_le ..).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  simp [←Equiv.symm_apply_eq,apply_ite]
open Real
set_option maxHeartbeats 410000 in
lemma send_ht [NumberField K] [Finite I] [Finite S] [Nonempty S]
    (A:Matrix S S (MonoidAlgebra K G))
    {c:ℝ} (hc:0≤c)
    (h:∀ i j g (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ exp c)
    (s:Set G) (hs:s.Finite)
    (hsupp:∀ i j g,(A i j).coeff g≠0 → g∈s) :
    rowHt (send m A)≤log (Nat.card S)+(log ((s.ncard:ℝ)+1)+c):=by
  let:=Fintype.ofFinite I
  let:=Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  refine rowHt_le.mpr ⟨add_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos))
    (add_nonneg (log_nonneg (by simp)) hc),fun v i => ?_⟩
  rw [Fintype.sum_prod_type_right,exp_add,exp_add,exp_log (by positivity),exp_log (by positivity)]
  have mid (j:S) : ∑ k, ‖v (send m A i (k,j))‖ ≤ ((s.ncard:ℝ)+1)*exp c:=by
    have sz:(A i.2 j).coeff.support.card ≤ s.ncard:=by
      rw [←Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun _ h=>hsupp _ _ _ (Finsupp.mem_support_iff.mp h)) hs
    change ∑ k, ‖v (act m (A i.2 j) i.1 k)‖ ≤ _
    refine (act_ht m (A i.2 j) v i.1).trans ?_
    apply le_trans (Finset.sum_le_sum (s:=(A i.2 j).coeff.support) (fun g _=>h i.2 j g v))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr sz).trans (le_add_of_nonneg_right zero_le_one)) (exp_pos _).le
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mid j)
end Represent
end OAI.NumberTheory.RFS.Init
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open Geo Hue
namespace Board
variable (p:Stage)
def terminal:Board p where
  n i:=if i=fog then 0 else p.full i
  le i:=by split <;> simp
  hit:=⟨red,by decide,rfl⟩
  glyph _:=default
  blank _ _:=rfl
  grey:=rfl
  compat:=by
    intro i j hi hj ne;split_ifs at hi hj <;> grind
def one (i:Hue) (a:Glyph):Board p where
  n j:=if j=i∨j=fog then 0 else p.full j
  le j:=by split <;> simp
  hit:=by
    by_cases e:red=i
    · exact ⟨blue,by decide,by simp [← e]⟩
    · exact ⟨red,by decide,by simp [e]⟩
  glyph j:=if j=i∧j≠fog then a else default
  blank j h:=by
    split
    · next hj =>
      rw [ite_eq_left (Or.inl hj.1)] at h
      exact ((p.full_pos j).ne h).elim
    · rfl
  grey:=by simp
  compat:=by
    intro j k hj hk ne
    by_cases jf:j=fog
    · subst j;exact Compat.fog_left ne
    by_cases kf:k=fog
    · subst k;exact Compat.fog_right ne
    split_ifs at hj hk <;> grind
lemma one_push (i) (nf:i≠fog) (a) :
    (one p i a).push i (p.full i)=terminal p:=by
  apply ext
  · intro j;by_cases h:j=i <;> simp [h,nf,one,terminal]
  · intro j hj
    have ne:j≠i:=by rintro rfl;simp at hj
    rw [push_glyph _ _ _ _ hj]
    simp [one,terminal,ne]
lemma third (i j:Hue):∃ k,k≠i∧k≠j∧k≠fog:=by
  cases i <;> cases j <;>
    first | exact ⟨mark,by decide⟩ | exact ⟨blue,by decide⟩ | exact ⟨red,by decide⟩
def pair {i a j b} (ni:i≠fog) (nj:j≠fog) (h:Compat i a j b):Board p where
  n k:=if k=i∨k=j∨k=fog then 0 else p.full k
  le k:=by split <;> simp
  hit:=by
    obtain ⟨k,x,y,z⟩:=third i j
    exact ⟨k,z,by simp [x,y,z]⟩
  glyph k:=if k=i then a else if k=j then b else default
  blank k e:=by
    have:=p.full_pos k
    split at e
    · omega
    · split_ifs <;> grind
  grey:=by simp [Ne.symm ni,Ne.symm nj]
  compat:=by
    intro k l hk hl ne
    by_cases kf:k=fog
    · subst k;exact Compat.fog_left ne
    by_cases lf:l=fog
    · subst l;exact Compat.fog_right ne
    have alt:(k=i∧l=j)∨(k=j∧l=i):=by
      split_ifs at hk hl <;> grind
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [Ne.symm ne]
    · simpa [ne] using h.symm
lemma pair_push {i a j b} (ni:i≠fog) (nj:j≠fog) (h:Compat i a j b) :
    (pair p ni nj h).push i (p.full i)=one p j b ∧
    (pair p ni nj h).push j (p.full j)=one p i a:=by
  constructor
  · apply ext
    · intro k
      by_cases e:k=i
      · simp [e,one,h.ne,ni]
      · simp [e,one,pair]
    · intro k hk
      have e:k≠i:=by rintro rfl;simp at hk
      rw [push_glyph _ _ _ _ hk]
      by_cases f:k=j
      · subst k;simp [pair,e,one,nj]
      · simp [pair,e,f,one]
  · apply ext
    · intro k
      by_cases e:k=j
      · simp [e,one,Ne.symm h.ne,nj]
      · simp [e,one,pair]
    · intro k hk
      have e:k≠j:=by rintro rfl;simp at hk
      rw [push_glyph _ _ _ _ hk]
      by_cases f:k=i
      · subst k;simp [pair,one,ni]
      · simp [pair,e,f,one]
lemma count_terminal:(terminal p).count=48:=by
  simp [terminal,Shape.count,Stage.full,p.cast_w,p.cast_marker]
  field_simp [p.N_pos.ne']
  ring
lemma count_mark (s:Board p) (h:s.n mark=0):s.count=1:=by
  simp [Shape.count,h]
lemma count_rb (s:Board p) (r:s.n red=0) (b:s.n blue=0)
    (m:s.n mark=p.marker):s.count=0:=by
  simp [Shape.count,r,b,m,p.cast_w,p.cast_marker,p.N_pos.ne']
end Board
end OAI.NumberTheory.EllipticRank.FW
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {X Y Z T:C.Obj}
variable {f:(HX.Hom X Y)} {g:(HX.Hom Y Z)} {r:(HX.Hom Z T)}
variable {a:(HX.Hom X X)} {b:(HX.Hom Y Y)} {c:(HX.Hom Z Z)} {d:(HX.Hom T T)}
def Links (f:(HX.Hom X Y)) (a:(HX.Hom X X)) (b:(HX.Hom Y Y)):=f.comp a=b.comp f
namespace Links
lemma app (h:f.Links a b) {s} (x:X.El s):f (a x)=b (f x):=by
  simpa using Hom.congr h x
lemma comp (h:g.Links b c) (k:f.Links a b):(g.comp f).Links a c:=by
  unfold Links;apply Hom.ext;intro;simp [h.app,k.app]
lemma of_comp_mono (h:g.Links b c) (hg:g.Injective)
    (k:(g.comp f).Links a c):f.Links a b:=by
  unfold Links;apply Hom.ext;intro x
  apply hg
  simpa [h.app] using k.app x
lemma prod (h:f.Links a b) (k:r.Links c d) :
    (f.prod r).Links (a.prod c) (b.prod d):=by
  unfold Links;apply Hom.ext;intro;apply El.ext <;> simp [h.app,k.app]
lemma image (h:f.Links a b) {U:X.Sub} (k:a.image U≤U) :
    b.image (f.image U)≤f.image U:=by
  rw [← Hom.image_comp, ← h,Hom.image_comp]
  exact f.image_mono k
lemma preimage (h:f.Links a b) {U:Y.Sub} (k:b.image U≤U) :
    a.image (f.preimage U)≤f.preimage U:=by
  rw [Hom.image_le_iff]
  intro x hx
  rw [Hom.mem_preimage,h.app]
  exact k (b.mem_image_of_mem (Hom.mem_preimage.mp hx))
lemma graph (h:f.Links a b) :
    (a.prod b).image f.graph≤f.graph:=by
  rw [Hom.image_le_iff]
  simp [El.forall_pair,h.app]
lemma epi_graph (h:f.Links a b) (hf:f.Surjective) :
    (f.prod f).image a.graph=b.graph:=by
  apply Obj.Sub.ext;intro t;simp [El.exists_pair,mem_image,h.app,El.ext_iff]
  constructor
  · rintro ⟨x,e,k⟩;rwa [← e]
  · intro k;obtain ⟨x,e⟩:=hf t.fst;exact ⟨x,e,e ▸ k⟩
end Links
lemma byMap_prod [X.Whole] [Y.Whole] [Z.Whole] [T.Whole]
    (i:kx.Arr X.wire Y.wire) (j:kx.Arr Z.wire T.wire) :
    ((HX.Obj.prod X Z)).byMap ((HX.Obj.prod Y T)) (i.prod j)=(X.byMap Y i).prod (Z.byMap T j):=by
  apply Hom.ext;intro x;apply El.raw_inj.mp;simp
variable {w:∀ {A},C.Zone A→G.R}
lemma Links.weight_epi [X.Whole] [Y.Whole] {i:kx.Arr X.wire Y.wire}
    (h:(X.byMap Y i).Links a b) (hf:(X.byMap Y i).Surjective)
    (hw:IsWeight (@w)) :
    w b.graph.zone≤w a.graph.zone:=by
  rw [← h.epi_graph hf, ← byMap_prod,zone_byMap_image]
  exact hw.image_le ..
lemma weight_byMap [X.Whole] [Y.Whole] (i:kx.Arr X.wire Y.wire) (hw:IsWeight (@w)) :
    w (X.byMap Y i).graph.zone≤w X.num:=by
  let g:=X.byMap ((HX.Obj.prod X Y)) ((Knobs.id _).pair i)
  have e:g=(Hom.id _).pair (X.byMap Y i):=by
    apply Hom.ext;intro;apply El.raw_inj.mp;simp [g]
  have t:g.image ⊤ = (X.byMap Y i).graph:=by
    rw [e];apply Obj.Sub.ext;intro;rw [mem_image];simp [El.ext_iff]
  rw [← t,zone_byMap_image]
  exact hw.image_le ..
end OAI.NumberTheory.RankCircuits.HX.Hom
end
noncomputable section
namespace OAI.NumberTheory.RFS
structure Layout (u:Param) (M:Type) where
  y:Reg u.Γ
  mark:Reg M
  disj:Disjoint y.bits mark.bits
namespace Layout
variable {u:Param} {M:Type} (l:Layout u M)
def bits:Finset ℕ:=l.y.bits ∪ l.mark.bits
def shift (f:M→u.Γ):Gate :=
  (l.y.prod l.mark l.disj).gate {
    toFun:=fun p=>(p.1 - f p.2,p.2)
    invFun:=fun p=>(p.1+f p.2,p.2)
    left_inv:=fun _=>by simp
    right_inv:=fun _=>by simp
  }
def perm:Equiv.Perm u.Γ →* Gate:=l.y.gate
lemma shift_on (f:M→u.Γ):(l.shift f).On l.bits :=
  Reg.gate_on (l.y.prod l.mark l.disj) _
lemma shift_eq (f:M→u.Γ) (w:TapeBits) :
    l.shift f w=l.y.put w (l.y w - f (l.mark w)):=by
  rw [shift,Reg.gate_eq,Reg.prod_put,Reg.prod_apply]
  simp
lemma shift_out (f:M→u.Γ) (w:TapeBits) {i:ℕ} (hi:i∉l.y.bits) :
    l.shift f w i=w i:=by rw [shift_eq,Reg.put_out _ _ _ hi]
@[simp] theorem y_shift (f:M→u.Γ) (w:TapeBits) :
    l.y (l.shift f w)=l.y w - f (l.mark w):=by rw [shift_eq,Reg.put_apply]
@[simp] theorem mark_shift (f:M→u.Γ) (w:TapeBits) :
    l.mark (l.shift f w)=l.mark w:=by rw [shift_eq,Reg.put_disjoint _ l.disj.symm]
@[simp] theorem shift_zero:l.shift 0=1 :=
  Gate.ext fun _=>by simp [shift_eq]
lemma shift_add (f g:M→u.Γ):l.shift (f+g)=l.shift f*l.shift g :=
  Gate.ext fun w=>by
    rw [Gate.mul_apply,shift_eq,shift_eq,y_shift,mark_shift,shift_eq,Reg.put_put,
        sub_sub,Pi.add_apply,add_comm]
lemma shift_neg (f:M→u.Γ):l.shift (-f)=(l.shift f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shift_add,neg_add_cancel,shift_zero])
@[simp] theorem y_inv_shift (f:M→u.Γ) (w:TapeBits) :
    l.y ((l.shift f)⁻¹ w)=l.y w+f (l.mark w):=by
  rw [← shift_neg,y_shift,Pi.neg_apply,sub_neg_eq_add]
@[simp] theorem mark_inv_shift (f:M→u.Γ) (w:TapeBits) :
    l.mark ((l.shift f)⁻¹ w)=l.mark w:=by rw [← shift_neg,mark_shift]
lemma perm_on (g:Equiv.Perm u.Γ):(l.perm g).On l.y.bits:=l.y.gate_on g
@[simp] theorem y_perm (g:Equiv.Perm u.Γ) (w:TapeBits) :
    l.y (l.perm g w)=g (l.y w):=Reg.gate_apply ..
@[simp] theorem mark_perm (g:Equiv.Perm u.Γ) (w:TapeBits) :
    l.mark (l.perm g w)=l.mark w:=l.mark.put_disjoint l.disj.symm _ _
@[simp] theorem y_inv_perm (g:Equiv.Perm u.Γ) (w:TapeBits) :
    l.y ((l.perm g)⁻¹ w)=g⁻¹ (l.y w):=Reg.gate_inv_apply ..
@[simp] theorem mark_inv_perm (g:Equiv.Perm u.Γ) (w:TapeBits) :
    l.mark ((l.perm g)⁻¹ w)=l.mark w:=l.mark.put_disjoint l.disj.symm _ _
lemma perm_mul_shift (e:u.Γ ≃+ u.Γ) (f:M→u.Γ) :
    l.perm e.toEquiv*l.shift f=l.shift (e ∘ f)*l.perm e.toEquiv :=
  Gate.ext fun w=>by
    rw [Gate.mul_apply,Gate.mul_apply]
    apply l.y.eq_of_eq_and_out
    · rw [y_perm,y_shift,y_shift,y_perm,mark_perm]
      exact map_sub e _ _
    · intro i hi
      rw [(l.perm_on _).out _ hi,l.shift_out _ _ hi,l.shift_out _ _ hi,(l.perm_on _).out _ hi]
end Layout
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Twist
open OAI.NumberTheory.RankCircuits.EC Module
open scoped Pointwise
variable {E:Geo} {T:Twist E} {r:ℝ}
lemma Hard.le_finrank (h:T.Hard r) {K:Amb} [NumberField K] {P:Pt} (hp:T.Defined K P) :
    r≤finrank ℚ K:=by
  have hf:=T.finite_orbit ⊥ hp.algebraic
  apply (h P hf.toFinset (fun g=>hf.mem_toFinset.mpr
    (T.mem_orbit.mpr ⟨g,fixes_bot _,rfl⟩))).trans
  rw [Nat.cast_le, ← Set.ncard_coe_finset,hf.coe_toFinset,ncard_orbit,
    fixer_bot,Subgroup.relIndex_top_right]
  exact Nat.le_of_dvd finrank_pos (index_fixer K ▸
    Subgroup.index_dvd_of_le (defined_iff_le.mp hp))
lemma Hard.of_orbit (h:T.Hard r) (K:Amb) [NumberField K] {P:Pt}
    (hp:(T.orbit K P).Finite) :
    r≤(T.orbit K P).ncard*(finrank ℚ K:ℝ):=by
  have ha:P∈Algebraic E :=
    T.algebraic_of_finite_orbit hp fun g hg =>
      T.mem_orbit.mpr ⟨g,hg.mono (le_alg K),rfl⟩
  have:=T.numberField_field K ha
  rw [← Nat.cast_mul, ← T.finrank_field _ ha]
  exact h.le_finrank (T.defined_field K ha)
lemma Hard.disjoint (h:T.Hard r) (K:Amb) [NumberField K] (A B:Finset Pt)
    (hcard:(A.card:ℝ)*B.card*finrank ℚ K<r) :
    ∃ g:AutC,Fixes g K ∧ ∀ x∈A,T.twist g x∉B:=by
  by_contra! bad
  let b (i:Pt×Pt):fixer K:=Classical.epsilon fun g=>T.twist g i.1=i.2
  let H (i:Pt×Pt):=(T.stabilizer i.1).subgroupOf (fixer K)
  have cover : ⋃ i∈A ×ˢ B,b i•(H i:Set (fixer K))=Set.univ:=by
    rw [Set.eq_univ_iff_forall]
    intro g
    obtain ⟨x,hx,hy⟩:=bad g g.property
    let i:=(x,T.twist g x)
    apply Set.mem_iUnion₂.mpr
    refine ⟨i,Finset.mem_product.mpr ⟨hx,hy⟩,(mem_leftCoset_iff ..).mpr ?_⟩
    exact T.inv_mul_mem_stabilizer.mpr
      (show T.twist (b i) i.1=i.2 from Classical.epsilon_spec
        (show ∃ τ:fixer K,T.twist τ i.1=i.2 from ⟨g,rfl⟩))
  obtain ⟨i,_,hfin,hle⟩:=Subgroup.exists_index_le_card_of_leftCoset_cover cover
  have hf:(T.orbit K i.1).Finite:=by
    apply Set.finite_of_ncard_ne_zero
    rw [ncard_orbit]
    exact Subgroup.FiniteIndex.index_ne_zero (H:=H i)
  apply hcard.not_ge
  apply (h.of_orbit K hf).trans
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_mul,Nat.cast_le,ncard_orbit]
  rw [Finset.card_product] at hle
  exact hle
end OAI.NumberTheory.RFS.Twist
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
abbrev joinConj (K:Amb) (g:AutC):Amb :=
  K⊔K.map g.toRingHom.toRatAlgHom
variable {ι:Type*} {E:Geo} {p:Nat.Primes} {K:Amb}
  {d k:ℕ} {C H H' W:ℝ} {f b:Pt→ℂ}
private abbrev mv (E:Geo) (g:AutC):=conjFn (fun σ=>E.auto σ) g
private lemma fee_mv (E:Geo) (f:Pt→ℂ) (g:AutC) (d:ℕ) (w:World) (P) :
    feeS E 1 d w (mv E g f) P=feeS E 1 d (wact w g) f (E.auto g⁻¹ P):=by
  rw [feeS,feeS,one_smul,one_smul,v_wact,green_wact,E.auto_inv,
    AddEquiv.apply_symm_apply, ← E.auto_inv]
  rfl
private lemma move [NumberField K]
    {A:Pad p→ι→Pt}
    (hf:Tight E K A k d H f) (g:AutC)
    {V:Pt} (hV:V∈Defined E (joinConj K g))
    (hA:∀ (e:Pad p) i,E.auto g (A (g.trans e) i)=A e i+V)
    (S:Finset Nat.Primes) (hgood:∀ q∉S,E.Good q)
    (hW:adelicCost (joinConj K g)+(2*d:ℕ)*height E V + ∑ q∈S,log q.val≤W)
    (hb:Cheap E (joinConj K g) d H' b)
    (P:Pt) (hp:f (E.auto g⁻¹ (P+V))≠0) (hp':b (P-V)≠0) :
    ∃ s,Tight E (joinConj K g) A k (2*d) (W+(H+H')) s∧s P≠0:=by
  let S₀:=pairS E d V (mv E g f) b
  obtain ⟨z,hz,hne,hscale⟩:=green_scale S hgood hV (2*d)
  have he (w Q) :
      feeS E 1 (2*d) w (z•S₀) Q≤exp (winf W w) *
        (feeS E 1 d (wact w g) f (E.auto g⁻¹ (Q+V))*feeS E 1 d w b (Q-V)):=by
    rw [feeS_smul, ← fee_mv, ← feeS_pairS,mul_comm (feeS E 1 (2*d) w S₀ Q)
      (green E w V^_), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (feeS_nonneg ..)
    refine (hscale w).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ?_) (pow_nonneg (green_pos ..).le _))
    cases w
    · exact hW
    · exact le_rfl
  have hfin {q} (e:Pad q) (Q) :
      feeS E 1 (2*d) (.fin e) (z•S₀) Q ≤
        feeS E 1 d (.fin (g.trans e)) f (E.auto g⁻¹ (Q+V)):=by
    refine (he _ _).trans ?_
    rw [winf,wbase,exp_zero,one_mul]
    exact mul_le_of_le_one_right (feeS_nonneg ..) (hb.fin e _)
  refine ⟨z•S₀,⟨⟨?_, ?_,fun e Q=>(hfin e Q).trans (hf.fin _ _), ?_⟩, ?_⟩, ?_⟩
  · exact Submodule.smul_mem _ _ (Sects.pairS (Sects.conj hf.mem g) hb.mem V)
  · exact Covariant.smul (covariant_pairS d hV
      (Covariant.mono (Covariant.conj_map hf.cov E.auto_mul g) le_sup_right) hb.cov) hz
  · intro σ Q
    refine (he _ _).trans ?_
    rw [exp_add W,exp_add H]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hf.arch (g.trans σ) _) (hb.arch σ _) (feeS_nonneg ..) (exp_pos _).le)
      (exp_pos _).le
  · intro e i Q hQ
    apply (hfin e Q).trans (hf.disk _ i _ ?_)
    have hi:PadIso (g.trans e) e g:=fun _=>rfl
    rwa [← dst_auto hi,hA,E.auto_inv,AddEquiv.apply_symm_apply,dst,add_sub_add_right_eq_sub]
  · rw [Pi.smul_apply,smul_eq_mul]
    refine mul_ne_zero hne ?_
    exact (pairS_eq_zero ..).not.mpr (not_or.mpr
      ⟨(map_ne_zero_iff _ g.injective).mpr hp,hp'⟩)
variable {T:Twist E} {U:Pt} {t:ι→Pt}
lemma span_moved [NumberField K]
    (hc:CheapSpan E C) (hU:T.Defined K U)
    (hf:Tight E K (pins (p:=p) T U 1 t) k d H f) (hne:f≠0)
    {r:ℝ} (hh:T.Hard r) (F:Amb) [NumberField F]
    (ht:∀ i,t i∈Defined E F)
    (hr:(d:ℝ)*d*finrank ℚ F<r)
    (S:Finset Nat.Primes) (hgood:∀ q∉S,E.Good q)
    (hw:0≤W)
    (hW:∀ g,adelicCost (joinConj K g)+(2*d:ℕ)*height E (U - T.twist g U) +
      ∑ q∈S,log q.val≤W)
    (hd:2≤d) (n:ℕ) (hn:2*d<n) :
    ∃ g,TightSpan E (joinConj K g) (pins (p:=p) T U 1 t) k (2*d+n)
      (W+(H+C*d)+C*n):=by
  classical
  obtain ⟨R,hR,-⟩:=Sects.factor_one hf.mem hne (.inf 1)
  let Z:=Finset.univ.image (fun i=>U+R i)
  have hzcard:(Z.card:ℝ)≤d:=by
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have hz (P) (h:f P=0):U+P∈Z:=by
    obtain ⟨i,rfl⟩:=(hR P).mp h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨g,hg,hdis⟩:=hh.disjoint F Z Z (lt_of_le_of_lt (by gcongr) hr)
  let V:=U - T.twist g U
  have hV:V∈Defined E (joinConj K g) :=
    (hU.mono le_sup_left).sub ((hU.twist g).mono le_sup_right)
  refine ⟨g,hc.pencil ?_ (by omega) hn⟩
  intro P
  by_cases hp:f P=0
  · have hmove:f (E.auto g⁻¹ (P+V))≠0:=by
      intro h
      apply hdis _ (hz _ h)
      rw [T.twist_add,E.auto_inv,AddEquiv.apply_symm_apply,
        show T.twist g U+(P+V)=U+P by dsimp [V];abel]
      exact hz P hp
    obtain ⟨b,hb,hp'⟩:=hc.free (joinConj K g) hd (P-V)
    refine move hf g hV ?_ S hgood (hW g) hb P hmove hp'
    intro e i
    rw [auto_pins (show PadIso (g.trans e) e g from fun _=>rfl)
      _ _ (ht i g hg),one_smul]
  obtain ⟨b,hb,hp'⟩:=hc.free K hd P
  refine ⟨f*b, ?_,mul_ne_zero hp hp'⟩
  rw [two_mul]
  exact (hf.mul hb).mono le_sup_left (le_add_of_nonneg_left hw)
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
variable {ι:Type*} {E:Geo} {p:Nat.Primes}
  {d k:ℕ} {f:Pt→ℂ}
lemma disk_bound (hp:E.Good p) {e:Pad p}
    (hf:f∈Sects E 1 d)
    (h:∀ P,feeS E 1 d (.fin e) f P≤1)
    {P:Pt} (x:Fin k→Pt)
    (hx:∀ i,dst E e P (x i)≤rad p)
    (hs:Pairwise (fun i j=>dst E e (x i) (x j)=rad p))
    (hb:∀ i,feeS E 1 d (.fin e) f (x i)≤rad p^k) :
    feeS E 1 d (.fin e) f P≤rad p^k:=by
  by_contra! hn
  have hne:f≠0:=by
    intro h0
    rw [(feeS_eq_zero ..).mpr (show f P=0 by simp [h0])] at hn
    exact (pow_pos (rad_pos p) _).not_gt hn
  obtain ⟨R,hR,c,hc,he⟩:=Sects.factor_one hf hne (.fin e)
  simp_rw [E.delta_good e hp] at he
  change ∀ Q,_=c * ∏ i,dst E e Q (R i) at he
  have hc':c≤1:=by
    obtain ⟨Q,hQ⟩:=E.avoid_points (.fin e) R
    simp only [E.delta_good e hp,E.slack_good e hp,one_pow,World.loss_fin,mul_one] at hQ
    have hQ' (i):dst E e Q (R i)=1:=(dst_one ..).antisymm (hQ i)
    simpa [he Q,hQ'] using h Q
  have hex (i):∃ j,dst E e (R j) (x i)<rad p:=by
    obtain ⟨S,hS,hnear⟩:=Sects.root_near hf ((hx i).trans_lt (rad_lt p))
      ((hb i).trans_lt hn)
    obtain ⟨j,rfl⟩:=(hR _).mp hS
    exact ⟨j,hnear.trans_le (hx i)⟩
  choose j hj using hex
  have ji:Function.Injective j:=by
    intro a b eq
    by_contra ne
    have ht:=dst_triangle E e (x a) (R (j a)) (x b)
    exact (hs ne).not_lt (ht.trans_lt (max_lt (dst_lt_flip (hj _)) (by rw [eq];exact hj b)))
  let s:=Finset.univ.image j
  have sc:s.card=k:=by simp [s,Finset.card_image_of_injective _ ji]
  apply hn.not_ge
  rw [he]
  calc
    _ ≤ ∏ i,dst E e P (R i) :=
      mul_le_of_le_one_left (Finset.prod_nonneg fun _ _=>dst_nonneg ..) hc'
    _ ≤ ∏ i∈s,dst E e P (R i) :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
        (fun _ _=>dst_nonneg ..) (fun _ _ _=>dst_one ..)
    _ ≤ ∏ _i∈s,rad p:=Finset.prod_le_prod₀ (fun _ _=>dst_nonneg ..) (by
      intro i hi
      obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hi
      exact dst_le (hx a) (dst_flip (hj a).le))
    _=_:=by rw [Finset.prod_const,sc]
variable {K:Amb} [NumberField K] {C H:ℝ}
private lemma sparse_samples [Fintype ι] (hp:E.Good p)
    (x:ι→Pad p→Pt) (hx:∀ i e,x i e∈Defined E (K⊔padQ e))
    (hc:CheapSpan E C) (hd:0<d)
    (m:ℕ) (hm:k*Fintype.card ι < m*d)
    (hH:log d+(m*log p.val+(adelicCost K+1)+log (finrank ℚ K)+log 2)
      + C*d≤H) :
    ∃ f,Cheap E K d H f∧f≠0 ∧
      ∀ i e,IsRep K e→feeS E 1 d (.fin e) f (x i e)≤rad p^k:=by
  have hr:finrank ℂ (Sects E 1 d)=d:=by rw [finrank_Sects];all_goals simp [hd]
  have hb:=subspace_basis_subset _ (hc.span K d)
  rw [hr] at hb
  obtain ⟨b,hb⟩:=hb
  change ∀ i,Cheap E K d (C*d) (b i) at hb
  let F (a:Fin d→K):=b.equivFun.symm (fun i=>(a i:ℂ))
  have hcov (a):OnField E K (F a) :=
    (covariant_iff b (fun i=>(hb i).cov) _).mpr (fun i=>(a i).property)
  have hfin (a:Fin d→K) {q} (e:Pad q) (ha:∀ i, ‖e (a i)‖ ≤ 1) (P) :
      feeS E 1 d (.fin e) (F a) P≤1:=by
    rw [show (1:ℝ)=1*1 by norm_num]
    exact basis_bound_fin e b _ _ (pow_nonneg (green_pos ..).le _) zero_le_one zero_le_one
      (fun i=>(hb i).fin e P) ha
  choose z hz hv using fun i e=>green_realize hp e (hx i e)
  let Φ (a) (i) (e:Pad p):=(F a).val (x i e)*z i e^d
  have he (a i e) : ‖e (Φ a i e)‖ = feeS E 1 d (.fin e) (F a) (x i e):=by
    change (World.fin e).v (_*_)=_
    rw [map_mul,map_pow,hv,feeS,one_smul]
  obtain ⟨a,han,ha,h⟩:=local_samples K k m Φ
    (fun a b i e=>by
      have hf:F (a-b)=F a - F b:=map_sub _ _ _
      dsimp only [Φ]
      rw [hf]
      exact sub_mul ..)
    (fun a i e _=>(K⊔padQ e).mul_mem
      (((hcov a).mono le_sup_left).mem_of_defined (hx i e))
      ((K⊔padQ e).pow_mem (hz i e) d))
    (fun a i e _ hi=>by rw [he];exact hfin a e hi _)
    (by simpa using hm)
  simp_rw [he] at h
  refine ⟨(F a).val,⟨(F a).property,hcov a,?_,?_⟩, ?_,h⟩
  · intro q e P
    apply hfin
    intro i
    have ht:=ha i (.fin ⟨_,padRes K e⟩)
    rw [Divisor.arch_fin,exp_zero] at ht
    exact ht
  · intro σ P
    apply le_trans _ (exp_le_exp.mpr hH)
    rw [add_assoc (log d),exp_add,exp_log (Nat.cast_pos.mpr hd),exp_add]
    simpa only [Fintype.card_fin] using! basis_bound_arch σ b (fun i=>(a i:ℂ)) P
        (pow_nonneg (green_pos ..).le _) (exp_pos _).le
        (fun i=>(hb i).arch σ P) (fun i=>ha i (place K (.inf σ)))
  · intro hf
    have hz:(fun i=>(a i:ℂ))=(0:Fin d→ℂ) :=
      b.equivFun.symm.injective (by rw [map_zero];exact Subtype.ext hf)
    exact han (funext fun i=>Subtype.ext (congrFun hz i))
lemma sparse [Fintype ι] (hp:E.Good p)
    {A:Pad p→ι→Pt} (hA:Marks E K A) (hk:k≤p.val)
    (hc:CheapSpan E C) (hd:0<d)
    (m:ℕ) (hm:k*(Fintype.card ι*k) < m*d)
    (hH:log d+(m*log p.val+(adelicCost K+1)+log (finrank ℚ K)+log 2)
      + C*d≤H) :
    ∃ f,Tight E K A k d H f∧f≠0:=by
  choose x hxd hx hs using fun i e=>samples e le_sup_right (hA.defined e i) hk
  obtain ⟨f,hf,hne,h⟩:=sparse_samples (k:=k) hp (fun ij:ι×Fin k=>fun e=>x ij.1 e ij.2)
    (fun ij e=>hxd ij.1 e ij.2) hc hd m (by simpa using hm) hH
  refine ⟨f,⟨hf, ?_⟩,hne⟩
  intro e i P hP
  obtain ⟨e',he',g,hg,hi⟩:=toRep K e
  rw [← fee_iso hf.cov hg hi]
  rw [← hA.dst_auto hg hi] at hP
  exact disk_bound hp hf.mem (hf.fin _) (x i e')
    (fun j=>dst_le hP (dst_flip (hx i e' j))) (hs i e') (fun j=>h (i,j) e' he')
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module Matrix
lemma prime_not_dvd {l q:Nat.Primes} (h:q≠l):¬ q.val ∣ l.val :=
  fun d=>h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property l.property).mp d))
private lemma gl₂ (l:Nat.Primes) {v:ℕ} (hv:l.val=v+1) :
    Nat.card (GL (Fin 2) (ZMod l.val)) ∣ (v*(v+2))^2*l.val:=by
  rw [card_GL_field,Fin.prod_univ_two,ZMod.card]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one]
  rw [show l.val^2 - 1=v*(v+2) by
        rw [hv,show (v+1)^2=v*(v+2)+1 by ring];simp,
      show l.val^2 - l.val=v*l.val by
        rw [hv,show (v+1)^2=v*(v+1)+(v+1) by ring];simp]
  exact ⟨v+2,by ring⟩
private lemma cost (E:Geo) (l:Nat.Primes) (k:ℕ) {b t:ℕ} (hb:0<b)
    (hl:l.val=(b+(b*(b+2))^2*t)+1) {q:Nat.Primes} (hne:q≠l) (hq:q.val ∣ b) :
    diffLog (gridField E (l.val^k)) q≤log q.val+log (((b*(b+2))^2:ℕ):ℝ):=by
  apply (diffLog_gridField_pow E l.val k q (prime_not_dvd hne)).trans
  let a:=b*(b+2)
  let v:=b+a^2*t
  let d:=1+a*t*(v+b+2)
  have fac:v*(v+2)=a*d:=by
    calc
      _=b*(b+2)+a^2*t*(v+b+2):=by unfold v;ring
      _=a*d:=by change a+_=_;unfold d;ring
  have nd:¬ q.val ∣ d:=by
    intro h
    have x:q.val ∣ a:=dvd_mul_of_dvd_left hq _
    exact q.property.not_dvd_one ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left x _) _)).mpr h)
  have na:a^2≠0:=by unfold a;positivity
  rw [sub_eq_add_neg]
  refine add_le_add (le_refl _) (le_trans ?_ (neg_log_cp_norm_nat na q))
  refine neg_le_neg (log_le_log (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr na)) ?_)
  have x:=cp_norm_nat_dvd
    ((finrank_gridField_dvd E _).trans (gl₂ l (v:=v) hl)) q
  rwa [fac,mul_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow d,
    norm_mul,norm_mul,cp_norm_nat_unit.mpr (prime_not_dvd hne),norm_pow,
    cp_norm_nat_unit.mpr nd,one_pow,mul_one,mul_one] at x
def fee (S:Finset Nat.Primes) (q:Nat.Primes):ℝ :=
  let b := ∏ q∈S,q.val
  log q.val+log (((b*(b+2))^2:ℕ):ℝ)
lemma fresh (E:Geo) (S T:Finset Nat.Primes) (h:S ⊆ T) :
    ∃ l:Nat.Primes,l∉T∧2<l.val ∧
      ∀ k:ℕ, ∀ q∈S,diffLog (gridField E (l.val^k)) q≤fee S q:=by
  let b := ∏ q∈S,q.val
  have hb:0<b:=Finset.prod_pos (fun q _=>q.property.pos)
  have hc:Nat.Coprime (b+1) ((b*(b+2))^2):=by
    apply Nat.Coprime.pow_right
    exact Nat.Coprime.mul_right (by simp) (by rw [show b+2=b+1+1 from rfl];simp)
  obtain ⟨m,hm,hp,ha⟩:=Nat.forall_exists_prime_gt_and_modEq
    (T.sup (fun q=>q.val)+b+2) (by positivity) hc
  let l:Nat.Primes:=⟨m,hp⟩
  have hl:l∉T:=by
    intro H
    have:m≤T.sup (fun q=>q.val):=Finset.le_sup (f:=fun q:Nat.Primes=>q.val) H
    omega
  obtain ⟨t,ht⟩:=(Nat.modEq_iff_dvd' (by omega)).mp ha.symm
  refine ⟨l,hl,by change 2 < m;omega,fun k q hq=>cost E l k hb (t:=t)
    (by change m=_;omega) (ne_of_mem_of_not_mem (h hq) hl) (Finset.dvd_prod_of_mem _ hq)⟩
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
variable (E:Geo) {p:Nat.Primes} (e:Pad p)
def near:AddSubgroup Pt:={
  carrier:={P | E.rho (.fin e) P<1}
  zero_mem':=show E.rho (.fin e) 0<1 by simp
  , add_mem':=by
    intro x y hx hy
    change E.rho (.fin e) x<1 at hx
    change E.rho (.fin e) y<1 at hy
    change E.rho (.fin e) (x+y)<1
    exact (E.rho_ultra ..).trans_lt (max_lt hx hy)
  neg_mem':=fun {x} hx=>show E.rho (.fin e) (-x)<1 from (E.rho_neg (.fin e) x).trans_lt hx
}
def red:Pt →+ Pt ⧸ near E e:=QuotientAddGroup.mk' _
lemma red_eq_zero (x):red E e x=0↔E.rho (.fin e) x<1 :=
  QuotientAddGroup.eq_zero_iff _
lemma red_eq (x y):red E e x=red E e y↔E.rho (.fin e) (x-y)<1:=by
  rw [← red_eq_zero,map_sub,sub_eq_zero]
lemma red_order {x} {n:ℕ} (hn:¬ p.val ∣ n) (hx:x∈grid n) :
    addOrderOf (red E e x)=addOrderOf x:=by
  rw [addOrderOf_eq_addOrderOf_iff]
  intro k
  rw [← map_nsmul]
  refine ⟨fun h => ?_,fun h=>by rw [h,map_zero]⟩
  by_contra ne
  exact ((red_eq_zero ..).mp h).ne
    (E.rho_grid_unit _ ((World.v_nat_unit ..).mpr hn) ((grid n).nsmul_mem hx k) ne)
lemma red_bound (p:Nat.Primes) {x} (hx:x∈Algebraic E) :
    ∃ B, ∀ e:Pad p,addOrderOf (red E e x)≤B:=by
  obtain ⟨K,_,hK⟩:=exists_defined hx
  choose lift hlift using padRes_surjective K p
  obtain ⟨B,hB⟩:=Finite.exists_le (fun v=>addOrderOf (red E (lift v) x))
  refine ⟨B,fun e=>le_of_eq_of_le ?_ (hB (padRes K e))⟩
  rw [addOrderOf_eq_addOrderOf_iff]
  intro k
  rw [← map_nsmul, ← map_nsmul,red_eq_zero,red_eq_zero]
  have h:=congrArg (fun v:FinEmb K p=>(Place.fin ⟨p,v⟩)) (hlift (padRes K e)).symm
  exact iff_of_eq (congrArg (· < 1) (over_rho ((Defined E K).nsmul_mem hK k)
    (w := .fin e) (w' := .fin _) h))
lemma red_all (S:Finset Nat.Primes) (Z:Set Pt) (hf:Z.Finite)
    (hz:∀ z∈Z,z∈Algebraic E) :
    ∃ B, ∀ q∈S, ∀ (d:Pad q), ∀ z∈Z,addOrderOf (red E d z)≤B:=by
  have:=hf.to_subtype
  choose b hb using fun i:S×Z=>red_bound E i.1 (hz i.2 i.2.property)
  obtain ⟨B,hB⟩:=Finite.exists_le b
  exact ⟨B,fun q hq d z h=>(hb (⟨q,hq⟩,⟨z,h⟩) d).trans (hB _)⟩
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
private lemma obstruction {G:Type*} [AddCommGroup G] {x y z:G}
    {m n:ℕ} (hp:m*n≠0) (hy:m•y=0)
    (hc:(addOrderOf x).Coprime (m*n))
    (hz:addOrderOf z<addOrderOf x) :
    n•(x+y+z)≠0:=by
  intro h
  have u:(m*n)•y=0:=by rw [mul_comm,mul_smul,hy,smul_zero]
  have e:(m*n)•x = -((m*n)•z):=by
    have t:(m*n)•(x+y+z)=0:=by rw [mul_smul,h,smul_zero]
    rwa [smul_add,smul_add,u,add_zero,add_eq_zero_iff_eq_neg] at t
  apply hz.not_ge
  rw [← hc.addOrderOf_nsmul,e,addOrderOf_neg,addOrderOf_nsmul' z hp]
  exact Nat.div_le_self ..
variable (E:Geo) {q l l':Nat.Primes} {B:ℕ} {x y z:Pt}
lemma grid_of_order {n:ℕ} (hx:addOrderOf x=n):x∈grid n:=by
  rw [mem_grid, ← hx,addOrderOf_nsmul_eq_zero]
private lemma avoid_single (hne:l≠l') (hq:q≠l) (h:2<l.val)
    (hx:addOrderOf x=l.val^B) (hy:addOrderOf y=l'.val^B)
    (e:Pad q) (hz:addOrderOf (red E e z)≤B) (k:ℕ) :
    E.rho (.fin e) ((2^k:ℕ)•(x+y+z))=1:=by
  refine (E.rho_le_one ..).eq_or_lt.resolve_right ?_
  rw [← red_eq_zero,map_nsmul,map_add,map_add]
  have ord:=(red_order E e
    (fun hd=>prime_not_dvd hq (q.property.dvd_of_dvd_pow hd)) (grid_of_order hx)).trans hx
  refine obstruction (m:=l'.val^B) (by exact NeZero.ne _) ?_ ?_ ?_
  · rw [← map_nsmul,mem_grid.mp (grid_of_order hy),map_zero]
  · rw [ord]
    exact ((l.property.coprime_iff_not_dvd.mpr (prime_not_dvd hne)).pow B B).mul_right
      ((l.property.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) h)).pow B k)
  · rw [ord]
    exact hz.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left h.le _))
lemma avoid_pair (hne:l≠l') (h:2<l.val) (h':2<l'.val)
    (hx:addOrderOf x=l.val^B) (hy:addOrderOf y=l'.val^B)
    (e:Pad q) (hz:addOrderOf (red E e z)≤B) (k:ℕ) :
    E.rho (.fin e) ((2^k:ℕ)•(x+y+z))=1:=by
  rcases eq_or_ne q l with rfl|hq
  · rw [add_comm x y]
    exact avoid_single E hne.symm hne h' hy hx e hz k
  · exact avoid_single E hne hq h hx hy e hz k
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits Ram NumberField
variable (K:Amb) [NumberField K] [hG:IsGalois ℚ K]
lemma rad_eq {p} (e:Pad p):rad K e=padRadius K p:=by
  apply le_antisymm
  · obtain ⟨x,hx⟩:=exists_uniform K e
    rw [← hx.norm]
    exact le_padRadius (padRes K e) (hx.norm.trans_lt rad_lt)
  · obtain ⟨x,hx⟩:=exists_uniform_int (padRes K e)
    rw [← hx]
    exact le_rad (le_loc (x:K).property) (hx.trans_lt padRadius_lt)
lemma simultaneous (S:Finset Nat.Primes) :
    ∃ (w:ℂ) (C:ℝ),w∈K ∧
      (∀ p (e:Pad p), ‖e w‖ ≤ 1) ∧
      (∀ p∈S, ∀ e:Pad p, ‖e w‖ = padRadius K p) ∧
      ∀ g:AutC, ‖g w‖ ≤ C:=by
  choose x hx using exists_uniform_all K
  choose n hn using fun p:Nat.Primes =>
    exists_pow_lt_of_lt_one (padRadius_pos (K:=K) (p:=p)) <|
      inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt:(1:ℝ)<p.val)
  obtain ⟨w,hw,hy,hz⟩:=adelic_target K S n (fun p _=>x p)
    (fun p _ e _=>(le_sup_left:K≤K⊔padQ e) (x p:K).property)
  have h (p) (hp:p∈S) (e:Pad p) : ‖e w‖ = padRadius K p:=by
    obtain ⟨d,hd,H⟩:=exists_rep K e
    rw [H w w.property, ← hx p (padRes K d)]
    refine cp_norm_eq_of_sub_lt ?_
    rw [hx]
    change ‖d w - d (x p)‖ < _
    rw [← map_sub]
    exact (hw p hp d hd).trans_lt (hn p)
  refine ⟨w,_,w.property, ?_,h,fun g=>hz (embC K g).toRingHom⟩
  intro p e
  by_cases hp:p∈S
  · exact ((h p hp e).trans_lt padRadius_lt).le
  · exact hy p hp (padRes K e)
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits Ram Real IntermediateField
def Opens (K:Amb) (p:Nat.Primes) (θ:ℂ):Prop :=
  ∃ n:ℕ, ∀ (e:Pad p) (g:AutC),Uniform K e (g θ^n - 1)
structure Calm (K L:Amb) (p:Nat.Primes):Prop where
  le:K≤L
  fix:∀ (e:Pad p), ∀ g∈inertia e,Fixes g K→Fixes g L
variable {K L:Amb} {p:Nat.Primes}
local instance rinst0b6a13b9:rankInstanceType (@pads) := @pads
lemma Calm.rad_eq (h:Calm K L p) (e:Pad p):rad L e=rad K e:=by
  have H:stab L e=stab K e :=
    (stab_anti h.le).antisymm (fun g=>h.fix e g g.property)
  rw [rad,idx,H];rfl
lemma Calm.opens (h:Calm K L p) {θ} (hθ:Opens K p θ):Opens L p θ:=by
  obtain ⟨n,hn⟩:=hθ
  exact ⟨n,fun e g=>⟨loc_mono h.le (hn e g).mem,(hn e g).norm.trans (h.rad_eq e).symm⟩⟩
lemma Calm.unram (h:Calm K L p) [NumberField K] [NumberField L]:Unram K p→Unram L p :=
  Pads.unram_le (fun e=>Pads.localDiff_le (h.fix e))
lemma Calm.cost (h:Calm K L p) [NumberField K] [NumberField L] :
    diffLog L p≤diffLog K p:=by
  simpa using diffLog_le (c:=0) (fun e=>by simpa using Pads.localDiff_le (h.fix e))
private lemma exponent (S:Finset Nat.Primes) (C:ℝ) :
    ∃ n:ℕ,1<n∧(∀ p∈S, ¬ p.val ∣ n)∧C+1≤exp 1^(n-1):=by
  have he:1<exp 1:=one_lt_exp_iff.mpr zero_lt_one
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (C+1) he
  obtain ⟨n,hn,hp⟩:=Nat.exists_infinite_primes (S.sup (fun p=>p.val)+N+1)
  refine ⟨n,hp.one_lt,fun p hs h => ?_,hN.le.trans (pow_le_pow_right₀ he.le (by omega))⟩
  have hb:p.val≤S.sup (fun q=>q.val):=Finset.le_sup (f:=fun q:Nat.Primes=>q.val) hs
  have:=(Nat.prime_dvd_prime_iff_eq p.property hp).mp h
  omega
lemma fixes_conj {g z:AutC} :
    Fixes (z⁻¹*g*z) K ↔ ∀ x∈K,g (z x)=z x :=
  forall₂_congr (fun _ _=>z.symm_apply_eq)
lemma fixes_hull_iff [NumberField K] {g:AutC} :
    Fixes g (hull K) ↔ ∀ z:AutC,Fixes (z⁻¹*g*z) K:=by
  simp only [fixes_hull,fixes_conj]
lemma theta (K:Amb) [NumberField K] [IsGalois ℚ K] (S:Finset Nat.Primes) :
    ∃ (L:Amb) (_:NumberField L) (_:IsGalois ℚ L) (θ:ℂ),K≤L∧θ∈L ∧
      (∀ q (e:Pad q), ‖e θ‖ = 1)∧(∀ g:AutC, ‖g θ‖ ≤ exp 1) ∧
      ∀ p∈S,Calm K L p∧Opens L p θ:=by
  obtain ⟨w,C,hw,hi,hu,hC⟩:=simultaneous K S
  obtain ⟨n,hn,hp,harch⟩:=exponent S C
  obtain ⟨θ,ha,hr⟩:=exists_root (le_alg K hw) hn
  let L:=hull (K⊔ℚ⟮θ⟯)
  have:NumberField ℚ⟮θ⟯ := numberField_adjoin (Set.finite_singleton _) (by simpa using ha)
  have hKL:K≤L:=le_sup_left.trans (le_hull _)
  have hθ:θ∈L:=adjoin_simple_le_iff.mp (le_sup_right.trans (le_hull _))
  have norm (q) (e:Pad q) : ‖e θ‖ = 1:=(hr.map e).unit hn (hi q e)
  refine ⟨L,inferInstance,inferInstance,θ,hKL,hθ,norm,fun g =>
    (hr.map g).arch hn ((add_le_add_left (hC g) _).trans harch), ?_⟩
  intro p hs
  have calm:Calm K L p:=by
    refine ⟨hKL,fun e g hg hf=>fixes_hull_iff.mpr fun z => ?_⟩
    rw [fixes_sup,fixes_conj,fixes_adjoin]
    refine ⟨fun _ hx=>hf _ (map_mem_galois K z hx), ?_⟩
    rintro x (rfl:x=θ)
    refine z.symm_apply_eq.mpr (e.injective ?_)
    refine Root.unique ?_ ((hr.map z).map e) ?_
      ((hu p hs (z.trans e)).trans_lt padRadius_lt) hn (hp p hs)
    · have h:=(hr.map z).map g
      rw [hf _ (map_mem_galois K z hw)] at h
      exact h.map e
    · rw [← map_sub]
      exact Pads.residue hg (alg_le_padAlg e ((map_mem_alg z).mpr ha)) (norm p (z.trans e)).le
  refine ⟨calm,n,fun e g =>
    ⟨le_loc (L.sub_mem (L.pow_mem (map_mem_galois L g hθ) n) L.one_mem), ?_⟩⟩
  have h : ‖e (g θ)‖ = 1:=norm p (g.trans e)
  rw [(hr.map g).eq,map_mul,norm_mul,h,mul_one,calm.rad_eq e,rad_eq]
  exact hu p hs (g.trans e)
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
open Module
variable {L:Type}
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
def extend (X:Plane P L) (A:Type*) [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A] :
    Submodule (Over K (W p A)) (L→Over K (W p A)) :=
  Submodule.span _ ((fun x=>P.overMap A ∘ x) '' (X:Set (L→P.T)))
variable {X Y:Plane P L} {x:L→P.T}
lemma extend_mono (h:X≤Y):extend X A≤extend Y A :=
  Submodule.span_mono (Set.image_mono h)
lemma extend_of (m:x∈X):P.overMap A ∘ x∈extend X A :=
  Submodule.subset_span ⟨x,m,rfl⟩
lemma oveR (P:WPrism ν J) (a:𝓞 K) :
    P.overMap A (Over.ofR P.R a)=Over.ofR _ a:=by
  simp [P.overMap_eq]
lemma extend_induct (B:Submodule (W p A) (L→Over K (W p A)))
    (base:∀ x∈X,P.overMap A ∘ x∈B)
    {y} (hy:y∈extend X A):y∈B:=by
  suffices ∀ a:Over K (W p A),a•y∈B from (one_smul (Over K (W p A)) y) ▸ this 1
  induction hy using Submodule.span_induction with
  | zero=>simp
  | add _ _ _ _ ih jh=>exact fun a=>by rw [smul_add];exact add_mem (ih a) (jh a)
  | smul _ _ _ ih=>exact fun a=>by rw [smul_smul];exact ih _
  | mem _ m =>
    rcases m with ⟨x,hx,rfl⟩
    intro a
    have act (u:W p A) (t:𝓞 K) :
        (Over.ofL K u*Over.ofR _ t)•(P.overMap A ∘ x)∈B:=by
      have e:(Over.ofL K u*Over.ofR _ t)•(P.overMap A ∘ x) =
          u•(P.overMap A ∘ (Over.ofR P.R t•x)):=by
        funext
        simp only [Pi.smul_apply,Function.comp_apply,smul_eq_mul,map_mul,P.oveR,
          Over.ofL,mul_assoc]
        exact (Algebra.smul_def _ _).symm
      rw [e]
      exact B.smul_mem _ (base _ (X.smul_mem _ hx))
    rw [← Over.expand (RingOfIntegers.basis K) a,Finset.sum_smul]
    exact sum_mem (fun _ _=>act _ _)
variable (b:Basis ι ℤ (𝓞 K))
lemma xray_over (x:L→P.T) :
    xray b (P.overMap A ∘ x)=P.wmap A ∘ xray b x:=by
  funext i
  rw [xray_apply,Function.comp_apply,P.overMap_eq,Over.coord_map,Over.coord_map]
  rfl
variable [Fintype L]
lemma extended_dot (D:P.Pane) {y} (hy:y∈extend X A)
    {r} (hr:r∈D.dual (flat b X)) :
    (P.wmap A ∘ r) ⬝ᵥ xray b y∈D.ideal.map (P.wmap A):=by
  let f:(L→Over K (W p A)) →ₗ[W p A] W p A :=
    (dotProductBilin (W p A) (W p A) (P.wmap A ∘ r)).comp (xray b).toLinearMap
  let B:=Submodule.comap f (D.ideal.map (P.wmap A))
  refine extend_induct B (fun x hx => ?_) hy
  change (P.wmap A ∘ r) ⬝ᵥ xray b (P.overMap A ∘ x)∈D.ideal.map (P.wmap A)
  have e:P.wmap A (r ⬝ᵥ xray b x)=(P.wmap A ∘ r) ⬝ᵥ (P.wmap A ∘ xray b x):=by
    simp [dotProduct]
  rw [xray_over, ← e]
  exact Ideal.mem_map_of_mem _ (hr _ ((xray_flat b).mpr hx))
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square
def actSlot (q:ℚ):Stamp where
  a:=scale q
  b:=scale q*Real.exp 0.1
  pos:=scale_pos q
  lt:=lt_mul_of_one_lt_right (scale_pos q) (Real.one_lt_exp_iff.mpr (by norm_num))
  t:=scale q
  t_pos:=scale_pos q
  b_le:=by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (scale_pos q).le
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    exact le_trans (by norm_num:(0.1:ℝ)≤1 - 2⁻¹)
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
variable (q:ℚ)
@[simp] theorem actSlot_a:(actSlot q).a=scale q:=rfl
@[simp] theorem actSlot_t:(actSlot q).t=scale q:=rfl
@[simp] theorem actSlot_b:(actSlot q).b=scale q*Real.exp 0.1:=rfl
@[simp] theorem actSlot_ell:(actSlot q).ell=0.1:=by
  rw [Band.ell,actSlot_a,actSlot_b,mul_div_cancel_left₀ _ (scale_pos q).ne',Real.log_exp]
@[simp] theorem actSlot_width:(actSlot q).width=scale q*0.1:=by
  rw [Stamp.width,actSlot_t,actSlot_ell]
lemma actSlot_nu_bounds:0.05≤(actSlot q).nu∧(actSlot q).nu≤0.1:=by
  have h₁:=(actSlot q).inv_b_le_rate
  have h₂:=(actSlot q).rate_le_inv_a
  have hp:=scale_pos q
  have hlo:1/(2*scale q)≤(actSlot q).rate :=
    (by simpa [one_div] using one_div_le_one_div_of_le (actSlot q).pos' (actSlot q).b_le :
      1/(2*scale q)≤(actSlot q).b⁻¹).trans h₁
  rw [actSlot_a] at h₂
  rw [← (actSlot q).rate_mul,actSlot_width]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hlo (by positivity))
    apply le_of_eq
    field_simp
    ring
  · apply le_trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
    exact le_of_eq (by field_simp)
def thinSlot (f:ℚ) (hf:0<f):Stamp :=
  { actSlot q with
    t:=scale q*f
    t_pos:=mul_pos (scale_pos q) (by exact_mod_cast hf) }
lemma thinSlot_thin {f:ℚ} (hf:0<f) (h:f≤1) :
    (thinSlot q f hf).Thin (actSlot q) :=
  ⟨rfl,mul_le_of_le_one_right (scale_pos q).le (by exact_mod_cast h)⟩
def targetMenu:Menu :=
  Menu.generated (Set.range fun p:ℚ × {f:ℚ // 0<f} =>
    thinSlot p.1 p.2 p.2.prop)
lemma targetMenu_countable:(targetMenu:Set Stamp).Countable :=
  Menu.countable_generated (Set.countable_range _)
lemma thinSlot_mem (f:ℚ) (hf:0<f):thinSlot q f hf∈targetMenu:=by
  apply Menu.subset_generated
  exact ⟨(q,⟨f,hf⟩),rfl⟩
lemma actSlot_mem:actSlot q∈targetMenu:=by
  rw [show actSlot q=thinSlot q 1 one_pos by
    refine Stamp.ext rfl rfl ?_
    simp [thinSlot]]
  exact thinSlot_mem ..
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
variable {K:Type} [Field K] [NumberField K] {I α:Type}
abbrev coord :=
  (RingOfIntegers.basis K).equivFun
def high (q:ℕ) (x:𝓞 K) :=
  coord.symm fun i=>coord x i/q
def low (q:ℕ) (x:𝓞 K) :=
  coord.symm fun i=>coord x i % q
lemma high_low (q:ℕ) (x:𝓞 K):low q x+q•high q x=x:=by
  apply coord.injective
  rw [map_add,map_nsmul,high,low,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  ext i
  exact Int.emod_add_mul_ediv ..
lemma mod_iff {x y:𝓞 K} {q:ℕ} :
    Local.mod q x=Local.mod q y ↔ ∀ i,coord x i ≡ coord y i [ZMOD q] :=
  funext_iff.trans (forall_congr' fun _=>ZMod.intCast_eq_intCast_iff ..)
lemma mod_mul {x y:𝓞 K} {q r:ℕ} (cp:q.Coprime r)
    (h:Local.mod q x=Local.mod q y)
    (k:Local.mod r x=Local.mod r y) :
    Local.mod (q*r) x=Local.mod (q*r) y:=by
  rw [mod_iff] at *
  rw [Nat.cast_mul]
  exact fun i=>(Int.modEq_and_modEq_iff_modEq_mul (by simpa)).mp ⟨h i,k i⟩
lemma low_eq {x y:𝓞 K} {q:ℕ} (h:Local.mod q x=Local.mod q y) :
    low q x=low q y :=
  congrArg coord.symm (funext (mod_iff.mp h))
lemma recover {x y:𝓞 K} {q:ℕ} (h:Local.mod q x=Local.mod q y)
    (g:high q x=high q y):x=y :=
  (high_low q x).symm.trans <| by rw [low_eq h,g,high_low]
lemma low_finite (q:ℕ) (hq:0<q):(Set.range (low (K:=K) q)).Finite:=by
  have:NeZero q:=⟨hq.ne'⟩
  have h:Function.FactorsThrough (low (K:=K) q) (Local.mod q) :=
    fun _ _=>low_eq
  rw [← Function.FactorsThrough.extend_comp (fun _=>(0:𝓞 K)) h]
  exact (Set.finite_range _).subset (Set.range_comp_subset_range ..)
def Safe (K:Type) [Field K] [NumberField K] (q:ℕ) (T:ℝ):Prop :=
  0<q ∧ ∀ (σ:Arch K) x,2*(|har σ (low q x)| + q*HR.rad K)≤T
lemma safe_exists {q:ℕ} (hq:0<q):∃ T,Safe K q T:=by
  obtain ⟨T,hT⟩:=(((Set.finite_univ (α:=Arch K)).prod
    (low_finite (K:=K) q hq)).image
      (fun z=>2*(|har z.1 z.2| + q*HR.rad K))).bddAbove
  exact ⟨T,hq,fun σ x=>hT ⟨⟨σ,_⟩,⟨trivial,⟨x,rfl⟩⟩,rfl⟩⟩
variable {q:ℕ} {T:ℝ}
lemma Safe.nn (h:Safe K q T):0≤T:=by
  (have p:=HR.rad_pos K;exact le_trans (by positivity) (h.2 Classical.ofNonempty 0))
lemma scale_guard (w T:ℝ):exp w+T≤exp (w+T*exp (-w)):=by
  rw [exp_add]
  have:=add_one_le_exp (T*exp (-w))
  rw [exp_neg] at *
  (field_simp at *; linarith [exp_pos w])
def highs (q:ℕ) (f:α→I→𝓞 K) (a:α) (i:I):=high q (f a i)
def mods (q:ℕ) (f:α→I→𝓞 K) (a:α) (i:I):=Local.mod q (f a i)
lemma recover_many {f:α→I→𝓞 K} {x y}
    (h:mods q f x=mods q f y) (g:highs q f x=highs q f y) :
    f x=f y :=
  funext fun i=>recover (congrFun h i) (congrFun g i)
variable [Fintype I] [Nonempty I] [Finite α] [Nonempty α]
lemma Safe.box (h:Safe K q T) {B W:ℝ} (hw:B+T≤exp W)
    (f:α→I→𝓞 K) (hf:∀ a i σ, |har σ (f a i)| ≤ B/2) :
    Config.rangeLog (highs q f) ≤
      Fintype.card I*(finrank ℚ K*(W - rdLog K/2 - log q)):=by
  have hq:0<(q:ℝ):=by bound [h.1]
  let s:=exp (W - log q) - 2*HR.rad K
  let box:=HR.box (fun _:Arch K=>0) (fun _=>s)
  have hin:∀ a i,highs q f a i∈box:=by
    intro a i
    refine HR.mem_box.mpr fun σ => ?_
    rw [sub_zero,highs]
    have:=congrArg (har σ) (high_low q (f a i))
    rw [map_add,map_nsmul,nsmul_eq_mul] at this
    dsimp [s]
    rw [exp_sub,exp_log hq]
    (rw [abs_le];obtain ⟨u,v⟩:=abs_le.mp (hf a i σ);have l:=h.2 σ (f a i);constructor <;> field_simp <;> linarith [neg_le_abs (har σ (low q (f a i))),le_abs_self (har σ (low q (f a i)))])
  have ne:box.Nonempty:=⟨_,hin Classical.ofNonempty Classical.ofNonempty⟩
  have hlog:=HR.box_upper _ _ (fun _=>W - log q) ne (by intro;exact (sub_add_cancel ..).le)
  rw [Finset.sum_const,Finset.card_univ,Embeddings.card,nsmul_eq_mul] at hlog
  change log box.card≤_ at hlog
  have le:=Nat.card_le_card_of_injective
    (fun (x:Set.range (highs q f)) i =>
      (⟨x.val i,by obtain ⟨_,a,rfl⟩:=x;exact hin a i⟩ : ↥box))
    (fun x y e=>Subtype.ext (funext fun i=>congrArg Subtype.val (congrFun e i)))
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=I),Nat.card_eq_fintype_card (α := ↥box),
    Fintype.card_coe] at le
  have le':=log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)
  rw [Nat.cast_pow,log_pow] at le'
  (simp only [Config.rangeLog] at *; nlinarith )
lemma Safe.rms (h:Safe K q T) (w:Arch K→ℝ)
    (f:α→I→𝓞 K) (hf:∀ a σ,RMS (fun i=>har σ (f a i)) (exp (w σ))) :
    Config.rangeLog (highs q f)≤Fintype.card I *
      ((∑ σ,(w σ+T*exp (-w σ)+HR.gaussianVol - rdLog K/2)) -
        finrank ℚ K*log q):=by
  have hq:0<(q:ℝ):=by bound [h.1]
  have sr:0≤T - q*HR.rad K:=by
    (have a:=h.2 Classical.ofNonempty 0;linarith [h.nn,abs_nonneg (har (Classical.ofNonempty:Arch K) (low q 0))])
  have hs:=Set.finite_range (highs q f)
  unfold Config.rangeLog
  rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ hs]
  refine (HR.rms_upper _ (hs.toFinset_nonempty.mpr (Set.range_nonempty _))
    (fun σ=>(q:ℝ)⁻¹*(exp (w σ)+(T - q*HR.rad K)))
    (fun σ=>(w σ+T*exp (-w σ)) - log q) ?_ ?_).trans ?_
  · intro x hx σ
    obtain ⟨a,rfl⟩:=hs.mem_toFinset.mp hx
    refine RMS.of_le_mul ((hf a σ).close (y:=fun i=>q*har σ (high q (f a i))) sr ?_)
      (inv_nonneg.mpr hq.le) ?_
    swap
    · intro i
      rw [norm_mul,norm_natCast,inv_mul_cancel_left₀ hq.ne']
      exact le_rfl
    intro i
    have:=congrArg (har σ) (high_low q (f a i))
    rw [map_add,map_nsmul,nsmul_eq_mul] at this
    rw [Real.norm_eq_abs]
    (rw [abs_le];have e:=h.2 σ (f a i);constructor <;> linarith [neg_le_abs (har σ (low q (f a i))),le_abs_self (har σ (low q (f a i))),h.nn])
  · intro σ
    rw [exp_sub,exp_log hq]
    (field_simp;nlinarith [scale_guard (w σ) T])
  · simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Embeddings.card,nsmul_eq_mul]
    linarith
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open OAI.NumberTheory.RankCircuits.Flow (Ctx Test)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S:Scene} {P:Setup F S} {I α:Type} [Fintype I]
variable [Laws P]
lemma grouped (x:Desk P α) (v:FinPlace F) (k:ℕ) (s:ℝ)
    (f:α→I→𝓞 K) (cost:ℝ)
    (h:∀ i,Local.AddBound x v k s (fun a=>f a i) cost)
    (t) :
    x.ctx.Q (some v) 0 (t+Test.exact s (mods (v.1.val^k) f)) ≤
      x.ctx.Q (some v) 0 t+Fintype.card I*cost:=by
  classical
  let U (i:I):Test (ports S (some v)) α :=
    Test.exact s fun a=>mods (v.1.val^k) f a i
  have le (b:Finset I):x.ctx.Q (some v) 0 (t + ∑ i∈b,U i) ≤
      x.ctx.Q (some v) 0 t+b.card*cost:=by
    induction b using Finset.induction_on with
    | empty=>simp
    | @insert i b hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_comm (U i), ← add_assoc]
      refine (h i _).trans ?_
      (push_cast at *; linarith )
  rw [← Finset.card_univ]
  refine (x.ctx.Q_mono _ _ ?_).trans (le Finset.univ)
  apply add_le_add le_rfl
  exact Test.exact_le.mpr fun _ _ a =>
    funext fun i=>a.eq (Test.le_sum (T:=U) (Finset.mem_univ i))
lemma grouped0 (x:Desk P α) (v:FinPlace F) (k:ℕ) (s:ℝ)
    (f:α→I→𝓞 K) (cost:ℝ)
    (h:∀ i,Local.AddBound x v k s (fun a=>f a i) cost)
    : x.ctx.Q (some v) 0 (Test.exact s (mods (v.1.val^k) f)) ≤
      Fintype.card I*cost:=by
  simpa using grouped x v k s f cost h 0
lemma charge (x:Desk P α) (v:FinPlace F) (k:ℕ) {s:ℝ} (hs:0<s)
    (f:α→I→𝓞 K) (hf:Function.Injective f) (cost:ℝ)
    (h:∀ i,Local.AddBound x v k s (fun a=>f a i) (s*cost)) :
    x.e≤Config.rangeLog (highs (v.1.val^k) f)+Fintype.card I*cost:=by
  let q:=v.1.val^k
  have h₁:=grouped x v k s f _ h (Test.exact s (highs q f))
  rw [← Ctx.Q_pair,x.ctx.Q_exact_inj (some v) 0 (f:=fun a=>(highs q f a,mods q f a)) (fun _=>hs.le)
    (fun _ _ e=>hf (recover_many (Prod.mk.inj e).2 (Prod.mk.inj e).1))] at h₁
  change (∑ _:Unit,(s - 0)*x.e)≤_ at h₁
  rw [Fintype.sum_unique,sub_zero] at h₁
  have h₂:=(Flow.Laws.aligned x.ctx (some v) _ hs.le _).trans
    (mul_le_mul_of_nonneg_left (x.H_le (highs q f)) hs.le)
  nlinarith
variable [IsGalois ℚ K] [Rebates P]
lemma one_cap (ι:K →+* F) (m:ℕ) (p:Nat.Primes) (hp:¬ (p.val:ℤ) ∣ discr K)
    (x:Batch P K) (b:Band) (hb:b.b≤2*b.a) (tag:x.Tagged ι b m)
    (budget:ℝ)
    (high:Config.rangeLog (highs (p.val^m) x.signal) ≤
      x.N*(budget - finrank ℚ K*log (p.val^m:ℕ))) :
    x.e≤budget - m*b.ell:=by
  have lp:0<log p.val:=log_pos (by exact_mod_cast (show 1<p.val from p.property.two_le))
  obtain ⟨s,hs,h⟩:=exists_between (div_pos lp b.pos')
  let v:FinEmb F p:=Classical.ofNonempty
  have c:=charge x.desk ⟨p,v⟩ m hs x.signal x.inj _ (fun i =>
    (Rebates.rebate K p hp v).tag _ b hb m ι _ (tag i) s hs ((lt_div_iff₀ b.pos').mp h))
  rw [Nat.cast_pow,log_pow] at high
  change x.desk.e≤Config.rangeLog (highs (p.val^m) x.signal)+x.N*_ at c
  rw [Batch.e,div_le_iff₀ x.N_pos]
  linarith
variable (P)
lemma caps (ι:K →+* F) (m:ℕ):∃ T:ℝ,0≤T∧Caps P ι m T:=by
  obtain ⟨n,h,hn⟩:=Nat.exists_infinite_primes ((discr K).natAbs+1)
  let p:Nat.Primes:=⟨n,hn⟩
  have hp:¬ (p.val:ℤ) ∣ discr K:=by
    intro d
    have:n≤(discr K).natAbs:=Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero K)
    exact Nat.not_lt_of_ge this h
  obtain ⟨T,hT⟩:=safe_exists (K:=K) (pow_pos p.property.pos m)
  refine ⟨T,hT.nn,?_,?_⟩
  · intro x b hb tag w hw
    have:=x.desk.finite
    have:=x.desk.nonempty
    apply one_cap ι m p hp x b hb tag
    (simp only [Batch.N] at *; linarith [hT.box (scale_guard w T) x.signal hw])
  · intro x b hb tag w hw
    have:=x.desk.finite
    have:=x.desk.nonempty
    exact one_cap ι m p hp x b hb tag _ (hT.rms w x.signal hw)
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open OAI.NumberTheory.RankCircuits.Flow (Ctx Test)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S:Scene} {P:Setup F S} {I α:Type} [Fintype I]
open scoped BigOperators
open Tally
def pot (s:ℝ) (x:Desk P α):=x.ht - s*x.e
def req (P:Setup F S) (p:Nat.Primes) (s:ℝ) (hs:0 ≤ s):Flow.Request P.flow :=
  ⟨Finset.univ.map
      (⟨fun v:FinEmb F p=>⟨p,v⟩,fun _ _ e=>sigma_mk_injective e⟩),
    fun _=>s,fun _ _=>hs⟩
lemma rebate (p:Nat.Primes) (s:ℝ) (hs:0 ≤ s)
    (x:Desk P α) {A:Type} (f:α→A) :
    (req P p s hs).rebate x.ctx f =
      𝔼 v:FinEmb F p,
        (s*x.H f - x.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s f)):=by
  unfold Flow.Request.rebate req
  simp only [Finset.sum_map]
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,Embeddings.card,
    div_eq_inv_mul,Finset.mul_sum]
  rfl
variable [Laws P]
lemma req_step {p:Nat.Primes} {s:ℝ} (hs:0 ≤ s)
    {x y:Desk P α} {A:Type} {f:α→A} {r}
    (h:Kernel x f y r) :
    pot s y≤pot s x +
      𝔼 v:FinEmb F p,x.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s f):=by
  have g:=h.ht (req P p s hs)
  rw [rebate,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at g
  (simp only [pot] at *; nlinarith [h.e,h.nonneg])
lemma H_pair {A B C:Type} (x:Desk P α)
    (f:α→A) (g:α→B) (h:α→C)
    (factor:∀ a b,g a=g b→h a=h b→f a=f b) :
    x.H f≤x.H g+x.H h :=
  le_trans (x.ctx.ent_mono (fun _ _ e=>factor _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2))
    (x.ctx.ent_pair_le _ _)
def Sale (x:Desk P α) (f:α→I→𝓞 K) (s:ℝ) (k:ℕ)
    (p:Nat.Primes) (gain:FinEmb F p→ℝ):Prop :=
  ∀ y,x.Carries id y id → ∀ (v:FinEmb F p) i,
    Local.AddBound y ⟨p,v⟩ k s (fun a=>f a i)
      (s*(finrank ℚ K*k*log p.val) - gain v)
def radix (ps:Finset Nat.Primes) (k:ℕ):ℕ := ∏ p∈ps,p.val^k
lemma radix_pos (ps:Finset Nat.Primes) (k:ℕ):0<radix ps k :=
  Finset.prod_pos fun p _=>pow_pos p.property.pos _
lemma radix_coprime {ps:Finset Nat.Primes} {p} (h:p∉ps) (k:ℕ) :
    (p.val^k).Coprime (radix ps k) :=
  Nat.Coprime.prod_right fun q hq =>
    ((Nat.coprime_primes p.property q.property).mpr (fun e =>
      h ((Subtype.ext e:p=q) ▸ hq))).pow _ _
variable (x:Desk P α) (f:α→I→𝓞 K) {s:ℝ} (hs:0 ≤ s)
    (ps:Finset Nat.Primes) (k:ℕ)
    (gain:∀ p,FinEmb F p→ℝ)
    (sale:∀ p∈ps,Sale x f s k p (gain p))
include hs sale
lemma cuts_res :
    ∃ y,x.Carries id y id∧y.H (mods (radix ps k) f)≤0 ∧
      pot s y≤pot s x+Fintype.card I *
        (s*(finrank ℚ K*log (radix ps k)) - ∑ p∈ps,𝔼 v,gain p v):=by
  induction ps using Finset.induction_on with
  | empty =>
    refine ⟨x, .refl _ _, ?_,by simp [radix]⟩
    simp only [radix,Finset.prod_empty]
    exact (x.ctx.ent_mono (fun _ _ _=>Subsingleton.elim ..)).trans
      (x.ctx.ent_const ()).le
  | @insert p ps hp ih =>
    obtain ⟨y,carry,hm,hy⟩:=ih (fun q h=>sale _ (Finset.mem_insert_of_mem h))
    obtain ⟨z,r,hz,_⟩:=Grading.reveal y (mods (p.val^k) f)
    rw [show radix (insert p ps) k=p.val^k*radix ps k from Finset.prod_insert hp]
    refine ⟨z,carry.trans hz.carry, ?_, ?_⟩
    · refine (H_pair z _ (mods (p.val^k) f) (mods (radix ps k) f)
        (fun a b h g=>funext fun i =>
          mod_mul (radix_coprime hp k) (congrFun h i) (congrFun g i))).trans ?_
      rw [hz.trivial,zero_add]
      exact (hz.dom.comp (mods (radix ps k) f)).le_ent.trans hm
    · refine (req_step (p:=p) hs hz).trans ?_
      have q:(𝔼 v:FinEmb F p,y.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s (mods (p.val^k) f))) ≤
          Fintype.card I*(s*(finrank ℚ K*k*log p.val) - 𝔼 v,gain p v):=by
        refine Sums.pointwise _ _ false (Sums.self _ _ True.intro) (Sums.mul_left _ _ (Sums.sub _ (Sums.probability _ _ rfl) (Sums.self _ _ True.intro))) True.intro ?_
        exact fun v=>grouped0 y ⟨p,v⟩ _ _ f _ (sale p (by simp) y carry v)
      rw [Finset.sum_insert hp,Nat.cast_mul,log_mul
        (by exact_mod_cast (pow_pos p.property.pos k).ne') (by exact_mod_cast (radix_pos ps k).ne'),
        Nat.cast_pow,log_pow]
      linarith
lemma cuts [Nonempty I] {B W:ℝ}
    (box:∀ a i σ, |har σ (f a i)| ≤ B/2)
    (wide:∃ T,Safe K (radix ps k) T∧B+T≤exp W) :
    ∃ y,x.Carries id y id∧y.Vanish f∧y.H f=0 ∧
      pot s y≤pot s x+Fintype.card I *
        (s*(finrank ℚ K*(W - rdLog K/2)) - ∑ p∈ps,𝔼 v,gain p v):=by
  have:=x.finite
  have:=x.nonempty
  obtain ⟨T,hT,hw⟩:=wide
  obtain ⟨y,carry,hm,hy⟩:=cuts_res x f hs ps k gain sale
  obtain ⟨z,r,hz,_⟩:=Grading.reveal y f
  refine ⟨z,carry.trans hz.carry,hz.vanish,hz.trivial, ?_⟩
  have he:=(H_pair y f (mods (radix ps k) f) (highs (radix ps k) f) (fun _ _=>recover_many)).trans
    (add_le_add hm ((y.H_le _).trans (hT.box hw f box)))
  (simp only [pot] at *; nlinarith [hz.e,hz.ht',hz.nonneg])
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Tally
open scoped BigOperators
structure Cut where
  ps:Finset Nat.Primes
  js:Finset ℕ+
def Cut.unram (c:Cut) (K:Type) [Field K] [NumberField K]:Finset Nat.Primes :=
  c.ps.filter fun p=>¬ (p.val:ℤ) ∣ discr K
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S:Scene} {P:Setup F S}
  (ι:K →+* F)
  {α I:Type}
def paint (σ:Gal(K/ℚ)):K →+* F:=ι.comp σ.toAlgHom.toRingHom
def step [IsGalois ℚ K] {p:Nat.Primes} (v:FinEmb F p) (j:ℕ+) :=
  frobeniusAt (v.comp ι)^j.val
variable [IsGalois ℚ K]
open scoped Classical in
def matchFee (g σ τ:Gal(K/ℚ)):ℝ :=
  if g*σ=τ then 1 else 0
def slice (c:Cut) (A B:Band) {p:Nat.Primes} (v:FinEmb F p) (σ τ:Gal(K/ℚ)) :=
  log p.val * ∑ j∈c.js,matchFee (step ι v j) σ τ*A.overlapMu B ((p.val:ℝ)^j.val)
def saving (c:Cut) (A B:Band) (σ τ:Gal(K/ℚ)) :=
  ∑ p∈c.unram K,𝔼 v:FinEmb F p,slice ι c A B v σ τ
omit [NumberField F] in
lemma hit {p:Nat.Primes} (v:FinEmb F p) (j:ℕ+) (σ τ:Gal(K/ℚ))
    (h:step ι v j*σ=τ) (a:𝓞 K) :
    ‖v (paint ι τ a) - v (paint ι σ a)^(p.val^j.val)‖ < 1:=by
  subst τ
  have e:=pad_frob_iter (v.comp ι) j.val (σ•a)
  rw [← map_pow] at e
  have:=(mem_padCenter _ _).mp (Ideal.Quotient.eq.mp e)
  change ‖(v.comp ι) ((step ι v j*σ) a - σ a^(p.val^j.val))‖ < 1 at this
  rw [map_sub,map_pow] at this
  exact this
omit [NumberField F] in
lemma collect (c:Cut) (A B:Band) {p:Nat.Primes} (v:FinEmb F p) (σ τ:Gal(K/ℚ)) :
    ∃ J:Finset ℕ,
      (∀ j∈J,0<j) ∧
      (∀ j∈J, ∀ a:𝓞 K, ‖v (paint ι τ a) - v (paint ι σ a)^(p.val^j)‖ < 1) ∧
      slice ι c A B v σ τ=log p.val *
        ∑ j∈J,A.overlapMu B ((p.val:ℝ)^j):=by
  classical
  refine ⟨(c.js.filter (fun j=>step ι v j*σ=τ)).map
    ⟨fun j:ℕ+ => j.val,Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k,_,rfl⟩:=Finset.mem_map.mp hj
    exact k.pos
  · intro j hj
    obtain ⟨k,h,rfl⟩:=Finset.mem_map.mp hj
    exact hit ι v k σ τ (Finset.mem_filter.mp h).2
  · simp [Finset.sum_filter,slice,matchFee,ite_mul]
    left
    exact Finset.sum_congr rfl fun _ _=>rfl
structure Ordered (b:ℝ→Band) (t:Finset ℝ):Prop where
  ratio:∀ i∈t,(b i).b≤2*(b i).a
  sep:∀ i∈t, ∀ j∈t,i<j→(b i).b<(b j).a
lemma Ordered.subset {b:ℝ→Band} {t u:Finset ℝ}
    (h:Ordered b t) (g:u ⊆ t):Ordered b u :=
  ⟨fun _ i=>h.ratio _ (g i),fun _ i _ j=>h.sep _ (g i) _ (g j)⟩
def orderTotal (m:ℝ→ℕ) (t:Finset ℝ) (j:ℝ):=m j + ∑ i∈t,m i
structure Ready (K:Type) [Field K] [NumberField K] (b:ℝ→Band) (m:ℝ→ℕ)
    (t:Finset ℝ) (j:ℝ) (c:Cut) (s w:ℝ):Prop where
  sorted:Ordered b (insert j t)
  above:∀ i∈t,i<j
  pos:0<s
  depth:∀ p∈c.unram K,orderTotal m t j*log p.val<s*(b j).a
  wide:∃ T≤exp w,Safe K (radix (c.unram K) (orderTotal m t j)) T
def paid (K:Type) [Field K] [NumberField K] (w j:ℝ):ℝ :=
  finrank ℚ K*(w+j+2*exp (-j) - rdLog K/2)
def point (s:ℝ) (x:Batch P K):=x.h - s*x.e
variable [Laws P] [Spectrum.WAPI] [Rebates P]
variable {b:ℝ→Band} {m:ℝ→ℕ} {t:Finset ℝ} {j:ℝ} {c:Cut} {s w:ℝ}
  (σ:ℝ→Gal(K/ℚ))
omit [Laws P] in
lemma sale_ready (r:Ready K b m t j c s w)
    (x:Desk P α) (f g:α→I→𝓞 K)
    (hf:∀ i∈t, ∀ l,PowerTag (paint ι (σ i)) (b i) (m i) x (fun a=>f a l))
    (hg:∀ l,PowerTag (paint ι (σ j)) (b j) (m j) x (fun a=>g a l))
    (p:Nat.Primes) (hp:p∈c.unram K) :
    Sale x (f-g) s (orderTotal m t j) p (fun v =>
      ∑ i∈t,m i*(m j:ℝ)*slice ι c (b i) (b j) v (σ i) (σ j)):=by
  intro y carry v l
  have hj:=Finset.mem_insert_self j t
  have hi (i:t):i.val∈insert j t:=Finset.mem_insert_of_mem i.property
  choose J pos hit price using fun i=>collect ι c (b i) (b j) v (σ i) (σ j)
  beta_reduce
  rw [← Finset.sum_attach]
  simp_rw [price]
  have rebate:=Rebates.rebate (P:=P) K p (Finset.mem_filter.mp hp).2 v
  convert! rebate.multi y (fun i:t=>b i) (b j)
    (fun i=>r.sorted.ratio _ (hi i)) (r.sorted.ratio _ hj)
    (fun i k ne=>(lt_or_gt_of_ne (fun e=>ne (Subtype.ext e))).imp
      (r.sorted.sep _ (hi i) _ (hi k))
      (r.sorted.sep _ (hi k) _ (hi i)))
    (fun i=>r.sorted.sep _ (hi i) _ hj (r.above _ i.property))
    (fun i=>m i) (m j) (fun i=>paint ι (σ i)) (paint ι (σ j))
    (fun a=>f a l) (fun a=>g a l)
    (fun i=>(hf i i.property l).carry (carry.comp (fun a=>f a l)))
    ((hg l).carry (carry.comp (fun a=>g a l)))
    (orderTotal m t j) (by simp [orderTotal,Finset.sum_attach])
    s r.pos (r.depth p hp)
    (fun i=>J i) (fun i=>pos _) (fun i=>hit _) using 1
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _=>by ring
lemma merge_common [Fintype I] [Nonempty I] (r:Ready K b m t j c s w)
    (x y:Batch.On P K I) (cx:x.batch.Cube w) (cy:y.batch.Cube (w+j))
    (tx:∀ i∈t,x.batch.Tagged (paint ι (σ i)) (b i) (m i))
    (ty:y.batch.Tagged (paint ι (σ j)) (b j) (m j)) :
    ∃ z:Batch P K,
      z.Cube w ∧
      (∀ i∈insert j t,z.Tagged (paint ι (σ i)) (b i) (m i)) ∧
      point s z≤point s x.batch+point s y.batch+s*paid K w j -
        ∑ i∈t,m i*(m j:ℝ)*saving ι c (b i) (b j) (σ i) (σ j):=by
  let d:=x.desk.pair y.desk
  let f (a:x.α×y.α):=x.signal a.1
  let g (a:x.α×y.α):=y.signal a.2
  have tf (i) (hi:i∈t) (l) :
      PowerTag (paint ι (σ i)) (b i) (m i) d (fun a=>f a l) :=
    (tx i hi l).carry ((x.desk.carry_fst y.desk).comp fun a=>x.signal a l)
  have tg (l):PowerTag (paint ι (σ j)) (b j) (m j) d (fun a=>g a l) :=
    (ty l).carry ((x.desk.carry_snd y.desk).comp fun a=>y.signal a l)
  obtain ⟨T,ht,safe⟩:=r.wide
  have bd:∀ a l σ, |har σ ((f-g) a l)| ≤ (exp w+exp (w+j))/2:=by
    intro a l σ
    change |har σ (x.batch.signal a.1 l - y.batch.signal a.2 l)| ≤ _
    rw [map_sub]
    (rw [abs_le];constructor <;> linarith [abs_le.mp (cx a.1 l σ),abs_le.mp (cy a.2 l σ)])
  have wide:exp w+exp (w+j)+T≤exp (w+j+2*exp (-j)):=by
    rw [exp_add (w+j),exp_add,exp_neg]
    (have t:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(exp j)⁻¹)) (show 0≤exp w*exp j by positivity);have h:exp w*exp j*(2*(exp j)⁻¹)=2*exp w:=(by field_simp);linarith)
  let gain p (v:FinEmb F p) :=
    ∑ i∈t,m i*(m j:ℝ)*slice ι c (b i) (b j) v (σ i) (σ j)
  obtain ⟨k,carry,hv,h0,hpot⟩:=cuts d (f-g) r.pos.le _ _ gain
    (sale_ready ι σ r d f g tf tg) bd ⟨T,safe,wide⟩
  obtain ⟨z,hz,_⟩:=k.image_batch f
  refine ⟨z.batch,hz.cube (fun a=>cx a.1),?_,?_⟩
  · intro i hi
    apply hz.tagged
    intro l
    rcases Finset.mem_insert.mp hi with e | hi
    · subst i
      exact ((tg l).carry (carry.comp fun a=>g a l)).of_vanish_sub (hv.comp fun v=>v l)
    exact (tf i hi l).carry (carry.comp fun a=>f a l)
  have he:k.e≤k.H f:=by
    rw [← add_zero (k.H f), ← h0]
    refine H_pair k id _ _ fun a b h h'=>Prod.ext (x.inj h) (y.inj ?_)
    change f a - _=f b - _ at h'
    rwa [h,sub_right_inj] at h'
  have sum:(∑ p∈c.unram K,𝔼 v,gain p v) =
      ∑ i∈t,m i*(m j:ℝ)*saving ι c (b i) (b j) (σ i) (σ j):=by
    unfold gain saving
    refine Sums.pointwise _ _ false (Sums.exchange _ _ _ _ (fun _=>(Sums.exchange _ _ _ _ (fun _=>(Sums.self _ _ True.intro)) True.intro)) True.intro) (Sums.self _ _ True.intro) True.intro ?_
    intro
    refine Sums.pointwise _ _ false (Sums.self _ _ True.intro) (Sums.mul_left _ _ (Sums.self _ _ True.intro)) True.intro ?_;intro;refine Sums.pointwise _ _ false (Sums.self _ _ True.intro) (Sums.mul_left _ _ (Sums.self _ _ True.intro)) True.intro ?_;intro;rfl
  rw [sum] at hpot
  have hd:pot s d≤pot s x.desk+pot s y.desk:=by
    (unfold pot d;rw [x.desk.e_pair y.desk];linarith [x.desk.ht_pair y.desk])
  have n:0<(Fintype.card I:ℝ):=by positivity
  have scale (u:Batch.On P K I) :
      (Fintype.card I:ℝ)*point s u.batch=pot s u.desk:=by
    change (Fintype.card I:ℝ)*(u.desk.ht/Fintype.card I - s*(u.desk.e/Fintype.card I))=_
    (unfold pot;field_simp)
  have hz':Fintype.card I*point s z.batch≤pot s k:=by
    have:(Fintype.card I:ℝ)*z.batch.e=k.H f:=by rw [hz.e,mul_div_cancel₀ _ n.ne']
    (unfold pot point;rw [mul_sub,mul_left_comm _ s,this];linarith [(le_div_iff₀ n).mp hz.h,mul_le_mul_of_nonneg_left he r.pos.le])
  (simp only [paid] at *; nlinarith [n,hz',scale x,scale y,hd,hpot])
lemma merge (r:Ready K b m t j c s w)
    (x y:Batch P K) (cx:x.Cube w) (cy:y.Cube (w+j))
    (tx:∀ i∈t,x.Tagged (paint ι (σ i)) (b i) (m i))
    (ty:y.Tagged (paint ι (σ j)) (b j) (m j)) :
    ∃ z:Batch P K,
      z.Cube w ∧
      (∀ i∈insert j t,z.Tagged (paint ι (σ i)) (b i) (m i)) ∧
      point s z≤point s x+point s y+s*paid K w j -
        ∑ i∈t,m i*(m j:ℝ)*saving ι c (b i) (b j) (σ i) (σ j):=by
  have hx:=x.copy_spread (Equiv.refl (x.I×y.I))
  have hy:=y.copy_spread (Equiv.prodComm x.I y.I)
  obtain ⟨z,c,t,h⟩:=merge_common ι σ r
    (x.spread (Equiv.refl (x.I×y.I))) (y.spread (Equiv.prodComm x.I y.I))
    (hx.cube cx) (hy.cube cy)
    (fun i hi=>hx.tagged (tx i hi)) (hy.tagged ty)
  exact ⟨z,c,t,h.trans (by (unfold point;rw [hx.e,hy.e];linarith [hx.h,hy.h]))⟩
end OAI.NumberTheory.RankCircuits.DES
end
