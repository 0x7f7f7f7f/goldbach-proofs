import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_XL_North_Prime
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Particle_Pin
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P021
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P023
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleModule.Basic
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
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.ZMod
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
open Tally
variable {I J K:Obj.{0}} {G:Scale}
instance (priority:=low) {I:Obj} [Testable I]:HFinite I:=Testable.finite
instance (priority:=low) [Nonempty I] [Nonempty J]:Nonempty ((ProdObj I J)) :=
  ⟨ipair Classical.ofNonempty Classical.ofNonempty⟩
instance (priority:=low) [Nonempty J]:Nonempty ((Arr I J)) :=
  ⟨iconst _ Classical.ofNonempty⟩
namespace Std
def Balanced {I J:Type} (f:I→J):Prop :=
  ∃ K:Type, ∃ e:I ≃ J×K, ∀ i,(e i).1=f i
namespace Balanced
variable {I J K:Type}
lemma of_bijective {f:I→J} (h:Function.Bijective f):Balanced f :=
  ⟨Unit,(Equiv.ofBijective f h).trans (Equiv.prodPUnit J).symm,fun _=>rfl⟩
lemma equiv (e:I ≃ J):Balanced e :=
  of_bijective e.bijective
lemma id:Balanced (fun i:I=>i):=equiv (Equiv.refl I)
lemma fst:Balanced (Prod.fst:I×J→I) :=
  ⟨_,Equiv.refl _,fun _=>rfl⟩
lemma snd:Balanced (Prod.snd:I×J→J) :=
  ⟨_,Equiv.prodComm .., fun _=>rfl⟩
lemma comp {f:J→K} {g:I→J} (hf:Balanced f) (hg:Balanced g) :
    Balanced (fun i=>f (g i)):=by
  obtain ⟨A,a,ha⟩:=hf
  obtain ⟨B,b,hb⟩:=hg
  refine ⟨A×B,b.trans ((a.prodCongr (.refl B)).trans (Equiv.prodAssoc ..)), ?_⟩
  intro i
  change (a (b i).1).1=_
  rw [ha,hb]
lemma prod {L:Type} {f:I→J} {g:K→L} (hf:Balanced f) (hg:Balanced g) :
    Balanced (fun z:I×K=>(f z.1,g z.2)):=by
  obtain ⟨A,a,ha⟩:=hf
  obtain ⟨B,b,hb⟩:=hg
  refine ⟨A×B,(a.prodCongr b).trans (Equiv.prodProdProdComm ..), ?_⟩
  intro i
  exact Prod.ext (ha _) (hb _)
lemma of_dvd [Finite I] [Finite J] (h:Nat.card J ∣ Nat.card I) :
    ∃ f:I→J,Balanced f:=by
  obtain ⟨k,hk⟩:=h
  let:=Fintype.ofFinite I
  let:=Fintype.ofFinite J
  let e:I ≃ J×Fin k:=Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hk)
  exact ⟨fun i=>(e i).1,_,e,fun _=>rfl⟩
end Balanced
end Std
def Balanced (f:(Arr I J)):Prop:=(readProp ((ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2→ρ.2)) (fun ρ=>Std.Balanced ρ.2) (push _ (fun ρ=>ρ.1.2→ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (I)) (J)) (f)))
lemma ravg_equiv [Testable I] [Testable J] [Nonempty I] [Nonempty J]
    (e:HEquiv I J) (f:J→G.R) (hf:Legal f) :
    ravg (fun i=>f (e i))=ravg f :=
  ravg_reindex (fun i=>e i) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)))))) (HEquiv.equiv e).bijective hf
namespace Balanced
lemma comp {f:(Arr J K)} {g:(Arr I J)} (hf:Balanced f) (hg:Balanced g) :
    Balanced (icomp f g):=by
  (suffices q7:∀ {J K:Type} {f:J→K},Std.Balanced f → ∀ {I:Type} {g:I→J},Std.Balanced g→Std.Balanced (f ∘ g) by exact (zc (fun w0=>(zx (J) (zs (Type)) (fun w1 w2=>(zx (K) (zs (Type)) (fun w3 w4=>(zd (f) (rep_arr w2 w4) (fun w5 w6 w7=>(zp (hf) (zq (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7)) (fun w8 w9=>(zx (I) (zs (Type)) (fun w10 w11=>(zd (g) (rep_arr w11 ((w2.reidx w5).reidx w8)) (fun w12 w13 w14=>(zp (hg) (zq (zm (zm (zm zk (w11.reidx w12)) (((w2.reidx w5).reidx w8).reidx w12)) w14)) (fun w15 w16=>(zb (zf (zq (zm (zm (zm zk ((w11.reidx w12).reidx w15)) ((((w4.reidx w5).reidx w8).reidx w12).reidx w15)) (by exact zr (zm (zm (zm (zm (zm zk ((w11.reidx w12).reidx w15)) ((((w2.reidx w5).reidx w8).reidx w12).reidx w15)) ((((w4.reidx w5).reidx w8).reidx w12).reidx w15)) (((w7.reidx w8).reidx w12).reidx w15)) (w14.reidx w15))))) (fun w17=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w12.run i)) (w15.run w17)) ((fun i=>(fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w12.run i)) (w15.run w17)) ((fun i=>(fun i=>w6 (w8.run i)) (w12.run i)) (w15.run w17)) ((fun i=>w9 (w12.run i)) (w15.run w17)) ((fun i=>w10 (w12.run i)) (w15.run w17)) (w13 (w15.run w17)) (w16 w17))))))))))))))))))))));intro J K f hf I g hg
  exact hf.comp hg
lemma witness {f:(Arr I J)} (h:Balanced f) :
    ∃ K:Obj.{0}, ∃ e:HEquiv I ((ProdObj J K)), ∀ i,ifst (e i)=f i:=by
  (suffices q7:∀ {I J:Type} {f:I→J},Std.Balanced f → ∃ (K:Type) (e:I ≃ J×K), ∀ (i:I),(e i).1=f i by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (J) (zs (Type)) (fun w3 w4=>(zd (f) (rep_arr w2 w4) (fun w5 w6 w7=>(zp (h) (zq (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7)) (fun w8 w9=>(zb (zf (zw (zs (Type)) (fun w10 w11 w12 w13=>(zw (p:=fun e:HEquiv I (ProdObj J w10)=>∀ i,ifst (e i)=f i) (zt (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (rep_prod (((w4.reidx w5).reidx w8).reidx w11) w13))) (fun w14 w15 w16 w17=>(zl (p:=fun i=>ifst (w14 i)=f i) ((((w2.reidx w5).reidx w8).reidx w11).reidx w15) (fun w18 w19 w20 w21=>(ze (rep_ifst (((((w4.reidx w5).reidx w8).reidx w11).reidx w15).reidx w19) ((w13.reidx w15).reidx w19) (zr (zm (zm (zm (zm zk (((((w2.reidx w5).reidx w8).reidx w11).reidx w15).reidx w19)) (rep_prod (((((w4.reidx w5).reidx w8).reidx w11).reidx w15).reidx w19) ((w13.reidx w15).reidx w19))) (w17.reidx w19)) w21))) (rep_ieval (((((w2.reidx w5).reidx w8).reidx w11).reidx w15).reidx w19) (((((w4.reidx w5).reidx w8).reidx w11).reidx w15).reidx w19) ((((w7.reidx w8).reidx w11).reidx w15).reidx w19) w21)))))))) (fun w10=>(@q7 ((fun i=>w1 (w5.run i)) (w8.run w10)) ((fun i=>w3 (w5.run i)) (w8.run w10)) (w6 (w8.run w10)) (w9 w10))))))))))))))));intro I J f h
  exact h
lemma test_right [Testable I] [n:Nonempty J] (e:HEquiv I ((ProdObj J K))) :
    Testable K:=by
  have i:HFinite I:=inferInstance
  obtain ⟨_,le⟩:HFinite K∧(hcard K:(fixed ℝ))≤hcard I:=by
    revert e;(suffices q7:∀ {J:Type} [n:Nonempty J] {I:Type},Finite I → ∀ {K:Type} (e:I ≃ J×K),Finite K∧(Nat.card K:ℝ) ≤ ↑(Nat.card I) by exact (zc (fun w0=>(zx (J) (zs (Type)) (fun w1 w2=>(zp (n) (zj w2) (fun w3 w4=>(zx (I) (zs (Type)) (fun w5 w6=>(zp (i) (zy (rep_finite w6)) (fun w7 w8=>(zx (K) (zs (Type)) (fun w9 w10=>(zb (zf (zl (zt (zm (zm zk (w6.reidx w7)) (rep_prod ((w2.reidx w3).reidx w7) w10))) (fun w11 w12 w13 _=>(za (zy (rep_finite (w10.reidx w12))) (ple (phnat (α:=ℝ) (rep_hcard (w10.reidx w12))) (phnat (α:=ℝ) (rep_hcard ((w6.reidx w7).reidx w12))))))) (fun w11=>(@q7 ((fun i=>w1 (w3.run i)) (w7.run w11)) (w4 (w7.run w11)) (w5 (w7.run w11)) (w8 w11) (w9 w11))))))))))))))))));intro J n I i K
    intro e
    let f:K→I:=fun k=>e.symm (Classical.choice n,k)
    have h:Function.Injective f:=by intro x y;simp [f]
    exact ⟨Finite.of_injective _ h,by exact_mod_cast Nat.card_le_card_of_injective _ h⟩
  exact (testable_iff_card _).mpr ((Grow.of_nonneg_le (trop_hnatCast _) le).trans (testable_card I))
lemma reindex [Testable I] [Testable J] [Nonempty I] [Nonempty J] {p:(Arr I J)}
    (h:Balanced p) (f:J→G.R) (hf:Legal f) :
    ravg (fun i=>f (p i))=ravg f:=by
  obtain ⟨K,e,r⟩:=h.witness
  have:=test_right e
  have:Nonempty K:=⟨isnd (e (Classical.arbitrary I))⟩
  simp_rw [← r]
  rw [ravg_equiv e (fun z=>f (ifst z)) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (hf w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))),ravg_prod (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (hf w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)))))))]
  simp
end Balanced
section Product
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]
lemma ravg_pair (f:((ProdObj I J))→G.R) (hf:Legal f) :
    ravg f=ravg fun i=>ravg fun j=>f (ipair i j) :=
  ravg_prod hf
lemma ravg_pair' (f:I→J→G.R) (hf:Legal f) :
    ravg (fun i=>ravg (f i))=ravg fun z:(ProdObj I J)=>f (ifst z) (isnd z):=by
  rw [ravg_prod (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (hf w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)))))))]
  simp
lemma ravg_swap (f:I→J→G.R) (hf:Legal f:=by assumption) :
    ravg (fun i=>ravg (f i))=ravg fun j=>ravg fun i=>f i j:=by
  let sw (x:ProdObj J I):=ipair (isnd x) (ifst x)
  have ls:Legal sw:=fun _=>plot_fun fun P _ _ hx =>
    Plot.app (Plot.app (legal_ipair P) (Plot.app (legal_isnd P) hx)) (Plot.app (legal_ifst P) hx)
  have hs:Function.Bijective sw:=by
    have z:Function.LeftInverse (fun y=>ipair (isnd y) (ifst y)) sw:=fun x=>by simp [sw]
    exact ⟨z.injective,fun y=>⟨_,show sw (ipair (isnd y) (ifst y))=y by simp [sw]⟩⟩
  have l:Legal (fun y:ProdObj I J=>f (ifst y) (isnd y)) :=
    fun _=>plot_fun fun P _ _ hy=>Plot.app (Plot.app (hf P) (Plot.app (legal_ifst P) hy)) (Plot.app (legal_isnd P) hy)
  rw [ravg_pair' f hf, ← ravg_reindex sw ls hs l]
  rw [ravg_prod (fun _=>plot_fun fun P _ _ hy=>Plot.app (l P) (Plot.app (ls P) hy))]
  simp [sw]
variable [Testable K] [Nonempty K]
lemma Balanced.into {p:(Arr (((ProdObj I J))) K)} (h:Balanced p) (f:K→G.R)
    (hf:Legal f:=by assumption) :
    ravg f=ravg fun i=>ravg fun j=>f (p (ipair i j)):=by
  rw [← h.reindex f hf]
  exact ravg_prod (fun _=>plot_fun fun P _ _ hx=>Plot.app (hf P) (Plot.app (legal_ieval_const p P) hx))
lemma Balanced.onto {p:(Arr K (((ProdObj I J))))} (h:Balanced p) (f:I→J→G.R)
    (hf:Legal f:=by assumption) :
    ravg (fun i=>ravg (f i))=ravg fun k=>f (ifst (p k)) (isnd (p k)):=by
  rw [ravg_pair' f hf]
  exact (h.reindex _ (fun _=>plot_fun fun P _ _ hy=>Plot.app (Plot.app (hf P) (Plot.app (legal_ifst P) hy)) (Plot.app (legal_isnd P) hy))).symm
lemma ravg_expand (e:HEquiv ((ProdObj I J)) K)
    (f:K→G.R) (hf:Legal f:=by assumption) :
    ravg f=ravg fun i=>ravg fun j=>f (e (ipair i j)):=by
  rw [← ravg_equiv e f hf]
  exact ravg_prod (fun _=>plot_fun fun P _ _ hx=>Plot.app (hf P) (Prog.plot_read _ _ _ (Prog.plot_push _ _ (legal_auto _ P) hx)))
lemma ravg_contract (e:HEquiv K ((ProdObj I J)))
    (f:I→J→G.R) (hf:Legal f:=by assumption) :
    ravg (fun i=>ravg (f i))=ravg fun k=>f (ifst (e k)) (isnd (e k)):=by
  rw [ravg_pair' f hf]
  exact (ravg_equiv e _ (fun _=>plot_fun fun P _ _ hy=>Plot.app (Plot.app (hf P) (Plot.app (legal_ifst P) hy)) (Plot.app (legal_isnd P) hy))).symm
end Product
section Refresh
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]
lemma ravg_refresh
    (read:I→J) (write:I→J→I)
    (undo:∀ i j,write (write i j) (read i)=i)
    (get:∀ i j,read (write i j)=j)
    (f:I→G.R)
    (lr:Legal read)
    (lw:Legal write)
    (lf:Legal f) :
    ravg f=ravg fun i=>ravg fun j=>f (write i j):=by
  let e:((ProdObj I J))→((ProdObj I J)) :=
    fun p=>ipair (write (ifst p) (isnd p)) (read (ifst p))
  have he:Function.Involutive e:=fun p=>by simp [e,undo,get]
  have g:Legal (fun i j=>f (write i j)):=fun _=>plot_fun fun P _ _ hi =>
    plot_fun fun Q r _ hj=>Plot.app (lf Q) (Plot.app (Plot.app (lw Q) (hi.reindex r)) hj)
  rw [ravg_pair' _ g]
  have H:=ravg_reindex e (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Plot.app (Plot.app (lw w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)))) (Plot.app (lr w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))))) he.bijective (f:=fun p=>f (ifst p)) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (lf w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)))))))
  simp only [e,ifst_ipair] at H
  rw [H,ravg_pair _ (fun _=>plot_fun fun P _ _ hx=>Plot.app (lf P) (Plot.app (legal_ifst P) hx))]
  simp
end Refresh
open scoped Classical
def put (x:(Arr I J)) (i:I) (j:J):(Arr I J) :=
  (Prog.read ((ρ:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2→ρ.2))×ρ.1.1.2)×ρ.1.1.2) (fun ρ=>ρ.1.1.1.1.2→ρ.1.1.1.2) (fun ρ=>Function.update ρ.1.1.2 ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>ρ.1.2→ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (I)) (J)) (x)) (i)) (j)) _ (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (J) (zs (Type)) (fun w3 w4=>(zd (x) (rep_arr w2 w4) (fun w5 w6 w7=>(zd (i) (w2.reidx w5) (fun w8 w9 w10=>(zd (j) ((w4.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zg (zm (zm (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (((w4.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11)) w13) (rep_arr (((w2.reidx w5).reidx w8).reidx w11) (((w4.reidx w5).reidx w8).reidx w11)))))))))))))))))
@[simp] theorem put_here (x:(Arr I J)) (i:I) (j:J):put x i j i=j:=by
  (suffices q7:∀ {J I:Type} (x:I→J) (i:I) (j:J),Function.update x i j i=j by exact (zc (fun w0=>(zx (J) (zs (Type)) (fun w1 w2=>(zx (I) (zs (Type)) (fun w3 w4=>(zd (x) (rep_arr w4 w2) (fun w5 w6 w7=>(zd (i) (w4.reidx w5) (fun w8 w9 w10=>(zd (j) ((w2.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zf (ze (rep_ieval (((w4.reidx w5).reidx w8).reidx w11) (((w2.reidx w5).reidx w8).reidx w11) (by exact zr (zm (zm (zm (zm (zm zk (((w4.reidx w5).reidx w8).reidx w11)) (((w2.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11)) w13)) (w10.reidx w11)) w13) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>w6 (w8.run i)) (w11.run w14)) (w9 (w11.run w14)) (w12 w14))))))))))))))))));intro J I x i j;simp
@[simp] theorem put_other (x:(Arr I J)) {i k:I} (j:J) (ne:k≠i) :
    put x i j k=x k:=by (suffices q7:∀ {I:Type} {k i:I}, ¬k=i → ∀ {J:Type} (x:I→J) (j:J),Function.update x i j k=x k by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zd (k) w2 (fun w3 w4 w5=>(zd (i) (w2.reidx w3) (fun w6 w7 w8=>(zp (ne) (zn (ze (w5.reidx w6) w8)) (fun w9 w10=>(zx (J) (zs (Type)) (fun w11 w12=>(zd (x) (rep_arr (((w2.reidx w3).reidx w6).reidx w9) w12) (fun w13 w14 w15=>(zd (j) (w12.reidx w13) (fun w16 w17 w18=>(zb (zf (ze (rep_ieval (((((w2.reidx w3).reidx w6).reidx w9).reidx w13).reidx w16) ((w12.reidx w13).reidx w16) (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w9).reidx w13).reidx w16)) ((w12.reidx w13).reidx w16)) (w15.reidx w16)) (((w8.reidx w9).reidx w13).reidx w16)) w18)) ((((w5.reidx w6).reidx w9).reidx w13).reidx w16)) (rep_ieval (((((w2.reidx w3).reidx w6).reidx w9).reidx w13).reidx w16) ((w12.reidx w13).reidx w16) (w15.reidx w16) ((((w5.reidx w6).reidx w9).reidx w13).reidx w16))) (fun w19=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w13.run i)) (w16.run w19)) ((fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w13.run i)) (w16.run w19)) ((fun i=>(fun i=>w7 (w9.run i)) (w13.run i)) (w16.run w19)) ((fun i=>w10 (w13.run i)) (w16.run w19)) ((fun i=>w11 (w13.run i)) (w16.run w19)) (w14 (w16.run w19)) (w17 w19))))))))))))))))))))));intro I k i ne J x j;simp [ne]
lemma ravg_put [Testable J] [Testable ((Arr I J))] [Nonempty J]
    (i:I) (f:((Arr I J))→G.R) (lf:Legal f:=by assumption) :
    ravg f=ravg fun x=>ravg fun j=>f (put x i j) :=
  ravg_refresh (fun x:(Arr I J)=>x i) (fun x j=>put x i j)
    (by
      intro x j
      apply arr_ext
      intro k
      by_cases e:k=i
      · subst k
        exact put_here ..
      · rw [put_other _ _ e,put_other _ _ e]) (fun x j=>put_here x i j) f (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w1) (legal_auto I w1)) (legal_auto J w1)) w4) (legal_auto i w1))))) (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_fun (fun w5 w6 w7 w8=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5)))) (legal_auto i w5)) w8))))))) lf
abbrev Bit:=fixed Bool
lemma ravg_bit (f:Bit→G.R) (h:Legal f:=by assumption) :
    ravg f=(f (std false)+f (std true))/2:=by
  have ne:std false≠std true:=by
    refine (finish (j:=Stage.first) _ (fun i=>¬false=true) (zn (ze (zs false) (zs true))) (fun _ => ?_));simp
  have binary (x:Bit):x=std false∨x=std true:=by
    refine zc fun _=>zx x (zs Bool) fun a ha=>zb (zf (zo (ze ha (zs false)) (ze ha (zs true))) ?_)
    intro i;cases a i <;> simp
  let k (x:Bit):=if x=std false then std true else std false
  have lk:Legal k:=fun _=>plot_fun fun P _ _ hx=>plot_ite
    (Plot.app (Plot.app (Plot.app (legal_internal_eq P) (legal_auto _ P)) hx) (legal_auto _ P))
    (legal_auto _ P) (legal_auto _ P)
  have ik:Function.Involutive k:=by
    intro x;rcases binary x with rfl|rfl <;> simp [k,ne.symm]
  have t:(fun x=>f x+f (k x))=fun _:Bit=>f (std false)+f (std true):=by
    funext x;rcases binary x with rfl|rfl <;>simp [k,ne.symm,add_comm]
  have z:=ravg_add h (show Legal (fun x=>f (k x)) from fun _=>plot_fun fun P _ _ hx=>Plot.app (h P) (Plot.app (lk P) hx))
  rw [t,ravg_const,ravg_reindex k lk ik.bijective h] at z
  linarith
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology
variable (p:Nat.Primes)
section exponent
variable {M:Type*} [Monoid M] {x:M} {n:ℕ} [NeZero n]
omit [NeZero n] in
lemma root_nat (hx:x^n=1) (i:ℕ):x^(i:ZMod n).val=x^i:=by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod i hx]
omit [NeZero n] in
lemma root_cast (hx:x^n=1) {m:ℕ} [NeZero m] (d:n ∣ m) (b:ZMod m) :
    x^(ZMod.castHom d (ZMod n) b).val=x^b.val:=by
  convert root_nat hx b.val using 3
  simp
end exponent
lemma via_primitive (q:Nat.Primes) {n:ℕ} (hn:n≠0) :
    IsPrimitiveRoot (via q (zeta n)) n :=
  (primitive_zeta hn).map_of_injective (via q).injective
end North
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical
open scoped nonZeroDivisors
variable (K:Type) [Field K] [NumberField K]
abbrev V:=IsDedekindDomain.HeightOneSpectrum (𝓞 K)
variable {K}
namespace V
variable (v:V K)
def e:ℕ:=v.asIdeal.ramificationIdx ℤ
def f:ℕ:=v.asIdeal.inertiaDeg ℤ
lemma e_pos:0<v.e:=Ideal.ramificationIdx_pos ..
lemma f_pos:0<v.f:=Ideal.inertiaDeg_pos ..
def p:Nat.Primes :=
  ⟨(v.asIdeal.under ℤ).absNorm,
   (Int.prime_absNorm _).mpr (by
     have h:(v.asIdeal.under ℤ).IsMaximal:=inferInstance
     exact (Ideal.prime_iff_isPrime h.ne_bot_of_isIntegral_int).mpr h.isPrime)⟩
lemma under_eq:v.asIdeal.under ℤ=Ideal.span {(v.p.val:ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
lemma mem_asIdeal_natCast (n:ℕ) :
    (n:𝓞 K)∈v.asIdeal↔v.p.val ∣ n:=by
  rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, ← v.under_eq]
  simp [Ideal.under]
def q:ℕ:=v.asIdeal.absNorm
lemma q_eq:v.q=v.p.val^v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma one_lt_q:1<v.q:=v.q_eq.symm ▸ one_lt_pow₀ v.p.prop.one_lt v.f_pos.ne'
lemma q_pos:0<v.q:=lt_trans zero_lt_one v.one_lt_q
end V
abbrev D (K:Type) [Field K]:=V K →₀ ℤ
abbrev FI (K:Type) [Field K]:=(FractionalIdeal (𝓞 K)⁰ K)ˣ
namespace FI
open FractionalIdeal
def fac (I:FI K):D K:=Finsupp.ofSupportFinite (fun v↦count K v I.val) (finite_factors I.val)
lemma fac_apply (I:FI K) (v:V K):I.fac v=count K v I.val:=rfl
@[simp] lemma fac_one:fac (1:FI K)=0:=Finsupp.ext fun _↦count_one ..
lemma fac_mul (I J:FI K):(I*J:FI K).fac=I.fac+J.fac :=
  Finsupp.ext fun v↦count_mul K v I.ne_zero J.ne_zero
lemma fac_inj:Function.Injective (fac (K:=K)):=by
  intro I J h
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K I.ne_zero,
    ← finprod_heightOneSpectrum_factorization' K J.ne_zero]
  simp only [← fac_apply,h]
lemma fac_anti {I J:FI K} (h:I≤J):J.fac≤I.fac :=
  fun v↦count_mono K v I.ne_zero h
end FI
namespace V
variable (v:V K)
def atom:D K:=Finsupp.single v 1
omit [NumberField K] in
lemma atom_apply (w:V K):v.atom w=if v=w then 1 else 0:=Finsupp.single_apply
omit [NumberField K] in
lemma atom_nn:0≤v.atom:=Finsupp.single_nonneg.mpr zero_le_one
def atomFI:FI K :=
  Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
lemma atomFI_fac:v.atomFI.fac=v.atom:=by
  ext w
  rw [atom_apply]
  exact FractionalIdeal.count_maximal K w v
lemma atomFI_le:v.atomFI≤1:=FractionalIdeal.coeIdeal_le_one
end V
namespace D
section
omit [NumberField K]
lemma atom_z (v:V K) (z:ℤ):z•v.atom=Finsupp.single v z:=by
  rw [V.atom,Finsupp.smul_single,smul_eq_mul,mul_one]
lemma span_ind {motive:D K→Prop} (J:D K) (zero:motive 0)
    (add:∀ I J,motive I→motive J→motive (I+J))
    (neg:∀ I,motive I→motive (-I))
    (atom:∀ v∈J.support,motive v.atom):motive J:=by
  conv=>arg 1;rw [← Finsupp.sum_single J]
  unfold Finsupp.sum
  refine Finset.sum_induction _ motive add zero (fun v hv ↦ ?_)
  rw [← atom_z]
  induction J v using Int.induction_on with
  | zero=>simpa using zero
  | succ _ ih=>rw [add_smul,one_smul];exact add _ _ ih (atom _ hv)
  | pred _ ih =>
    rw [sub_eq_add_neg,add_smul,neg_one_smul]
    exact add _ _ ih (neg _ (atom _ hv))
lemma induction {motive:D K→Prop} (J:D K) (zero:motive 0)
    (add:∀ I J,motive I→motive J→motive (I+J))
    (neg:∀ I,motive I→motive (-I))
    (atom:∀ v:V K,motive v.atom):motive J :=
  span_ind J zero add neg (fun v _↦atom v)
lemma pos_ind {motive:D K→Prop} {J:D K} (h:0≤J)
    (zero:motive 0)
    (add:∀ I J,motive I→motive J→motive (I+J))
    (atom:∀ v∈J.support,motive v.atom):motive J:=by
  conv=>arg 1;rw [← Finsupp.sum_single J]
  unfold Finsupp.sum
  refine Finset.sum_induction _ motive add zero (fun v hv ↦ ?_)
  rw [← atom_z, ← Int.toNat_of_nonneg (h v),natCast_zsmul]
  induction (J v).toNat with
  | zero=>simpa using zero
  | succ _ ih=>rw [succ_nsmul];exact add _ _ ih (atom _ hv)
end
end D
lemma FI.fac_inv (I:FI K):fac I⁻¹ = -I.fac:=by
  rw [eq_neg_iff_add_eq_zero, ← fac_mul,inv_mul_cancel,fac_one]
lemma FI.surj:Function.Surjective (fac (K:=K)):=by
  intro J
  induction J using D.induction with
  | zero=>exact ⟨1,fac_one⟩
  | add _ _ hi hj =>
    obtain ⟨I,rfl⟩:=hi
    obtain ⟨J,rfl⟩:=hj
    exact ⟨_,fac_mul I J⟩
  | neg _ hi =>
    obtain ⟨I,rfl⟩:=hi
    exact ⟨_,fac_inv I⟩
  | atom v=>exact ⟨_,v.atomFI_fac⟩
namespace D
def fi (J:D K):FI K:=(FI.surj J).choose
@[simp] lemma fac_fi (J:D K):J.fi.fac=J:=(FI.surj J).choose_spec
@[simp] lemma fi_fac (I:FI K):I.fac.fi=I:=FI.fac_inj (fac_fi _)
@[simp] lemma fi_zero:(0:D K).fi=1:=FI.fac_inj (by simp)
lemma fi_add (I J:D K):fi (I+J)=fi I*fi J:=FI.fac_inj (by simp [FI.fac_mul])
lemma fi_neg (I:D K):fi (-I)=I.fi⁻¹:=FI.fac_inj (by simp [FI.fac_inv])
lemma fi_sub (I J:D K):fi (I-J)=fi I/fi J:=by
  rw [sub_eq_add_neg,fi_add,fi_neg,div_eq_mul_inv]
lemma fi_atom (v:V K):v.atom.fi=v.atomFI:=FI.fac_inj (by simp [v.atomFI_fac])
local instance:MulLeftMono (FI K) :=
  ⟨fun _ _ _ h↦FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul hx (h hy)⟩
local instance:MulRightMono (FI K) :=
  ⟨fun _ _ _ h↦FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul (h hx) hy⟩
lemma fi_int {I:D K} (h:0≤I):I.fi≤1 :=
  pos_ind (motive:=fun J↦J.fi≤1) h (by simp)
    (by intros;rw [fi_add];exact mul_le_one' (by assumption) (by assumption))
    (fun v _↦by rw [fi_atom];exact v.atomFI_le)
@[simp] lemma fi_le {I J:D K}:I.fi≤J.fi↔J≤I:=by
  refine ⟨fun h↦by simpa using FI.fac_anti h,fun h ↦ ?_⟩
  have:=fi_int (sub_nonneg.mpr h)
  rwa [fi_sub,div_le_one'] at this
def lat (J:D K):AddSubgroup K:=(J.fi.val:Submodule (𝓞 K) K).toAddSubgroup
@[simp] lemma lat_le {I J:D K}:I.lat≤J.lat↔J≤I:=fi_le
end D
def FI.principal:Kˣ →* FI K where
  toFun x:=Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x:K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
  map_one':=Units.ext FractionalIdeal.spanSingleton_one
  map_mul' _ _:=Units.ext (FractionalIdeal.spanSingleton_mul_spanSingleton ..).symm
def divisor (x:K):D K:=if h:x=0 then 0 else (FI.principal (Units.mk0 x h)).fac
@[simp] lemma divisor_zero:divisor (0:K)=0:=dite_eq_left rfl
lemma fi_divisor (x:Kˣ):(divisor (x:K)).fi=FI.principal x:=by
  rw [divisor,dite_eq_right x.ne_zero,D.fi_fac]
  exact congrArg _ (Units.ext rfl)
@[simp] lemma divisor_one:divisor (1:K)=0:=by
  simpa using congrArg FI.fac (fi_divisor (1:Kˣ))
lemma divisor_mul {x y:K} (hx:x≠0) (hy:y≠0) :
    divisor (x*y)=divisor x+divisor y:=by
  simp [divisor,hx,hy,Units.mk0_mul,FI.fac_mul]
lemma lat_iff {I:D K} {x:K} (hx:x≠0) :
    x∈I.lat↔I≤divisor x:=by
  rw [← D.fi_le,divisor,dite_eq_right hx,D.fi_fac]
  exact FractionalIdeal.spanSingleton_le_iff_mem.symm
lemma lat_zero {x:K}:x∈(0:D K).lat ↔ ∃ y:𝓞 K,(y:K)=x:=by
  unfold D.lat
  rw [D.fi_zero]
  exact FractionalIdeal.mem_one_iff (𝓞 K)⁰
lemma divisor_int (x:𝓞 K):0≤divisor (x:K):=by
  by_cases h:(x:K)=0
  · simp [h]
  exact (lat_iff h).mp (lat_zero.mpr ⟨x,rfl⟩)
namespace V
variable (v:V K)
def ord (x:K):ℤ:=divisor x v
lemma ord_count {x:K} (hx:x≠0) :
    v.ord x=FractionalIdeal.count K v (FractionalIdeal.spanSingleton _ x):=by
  rw [ord,divisor,dite_eq_right hx]
  rfl
omit [NumberField K] in
lemma atom_le {I:D K} (h:0≤I):v.atom≤I↔1≤I v:=by
  refine ⟨fun h↦by simpa [atom_apply] using h v,fun h' w ↦ ?_⟩
  rw [atom_apply]
  split
  · subst w;exact h'
  · exact h w
lemma mem_iff {x:𝓞 K} (hx:(x:K)≠0) :
    x∈v.asIdeal↔0<v.ord x:=by
  have:(x:K)∈v.atom.lat↔x∈v.asIdeal:=by
    unfold D.lat
    rw [D.fi_atom]
    refine (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰ (I:=v.asIdeal)).trans
      ⟨?_,fun h↦⟨x,h,rfl⟩⟩
    rintro ⟨y,hy,e⟩
    rwa [← Subtype.ext e]
  rw [← this,lat_iff hx,ord,Int.lt_iff_add_one_le,zero_add]
  exact v.atom_le (divisor_int x)
lemma ord_p_pos:0<v.ord v.p.val:=by
  have ne:(v.p.val:K)≠0:=Nat.cast_ne_zero.mpr v.p.prop.ne_zero
  simpa using (v.mem_iff (x:=v.p.val) (by simpa using ne)).mp
    ((mem_asIdeal_natCast _ _).mpr dvd_rfl)
end V
def above (K:Type) [Field K] [NumberField K] (p:Nat.Primes):Finset (V K) :=
  (divisor (p.val:K)).support.filter (fun v↦v.p=p)
@[simp] lemma mem_above {p:Nat.Primes} {v:V K}:v∈above K p↔v.p=p:=by
  simp only [above,Finset.mem_filter,Finsupp.mem_support_iff,and_iff_right_iff_imp]
  rintro rfl
  exact v.ord_p_pos.ne'
def overSet (K:Type) [Field K] [NumberField K] (S:Finset Nat.Primes):Finset (V K) :=
  S.biUnion (above K)
@[simp] lemma mem_over {S:Finset Nat.Primes} {v:V K}:v∈overSet K S↔v.p∈S:=by
  simp [overSet]
end Seed
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical
open North
open scoped Topology
def Emb (K:Type) [Field K]:=K →+* QB
namespace Emb
variable {K L M:Type} [Field K] [Field L] [Field M]
instance:FunLike (Emb K) K QB:=inferInstanceAs (FunLike (K →+* QB) K QB)
instance:RingHomClass (Emb K) K QB:=inferInstanceAs (RingHomClass (K →+* QB) K QB)
def hom (a:Emb K):K →+* QB:=a
@[simp] lemma hom_apply (a:Emb K) (x:K):a.hom x=a x:=rfl
lemma injective (a:Emb K):Function.Injective a:=a.hom.injective
lemma ext {a b:Emb K} (h:∀ x,a x=b x):a=b:=DFunLike.ext _ _ h
def comp (a:Emb L) (f:K →+* L):Emb K:=a.hom.comp f
@[simp] lemma comp_apply (a:Emb L) (f:K →+* L) (x:K):a.comp f x=a (f x):=rfl
instance:MulAction GQ (Emb K) where
  smul g a:=g.toAlgHom.toRingHom.comp a.hom
  one_smul _:=ext fun _↦rfl
  mul_smul _ _ _:=ext fun _↦rfl
@[simp] lemma smul_apply (g:GQ) (a:Emb K) (x:K):(g•a) x=g (a x):=rfl
def alg [CharZero K]:Emb K ≃ (K →ₐ[ℚ] QB):=RingHom.equivRatAlgHom K QB
@[simp] lemma alg_apply [CharZero K] (a:Emb K) (x:K):alg a x=a x:=rfl
variable [NumberField K]
instance:Fintype (Emb K):=Fintype.ofEquiv _ alg.symm
lemma card (K:Type) [Field K] [NumberField K] :
    Fintype.card (Emb K)=Module.finrank ℚ K :=
  (Fintype.card_congr alg).trans (AlgHom.card ..)
instance:Nonempty (Emb K):=Fintype.card_pos_iff.mp (by rw [card];exact Module.finrank_pos)
lemma trans (a b:Emb K):∃ g:GQ,g•a=b:=by
  let:=a.hom.toAlgebra
  exact ⟨AlgEquiv.ofBijective ((alg b).liftNormal QB) (AlgHom.normal_bijective ℚ QB QB _),
    ext ((alg b).liftNormal_commutes QB)⟩
lemma extend [NumberField L] (a:Emb K) (f:K →+* L):∃ b:Emb L,b.comp f=a:=by
  obtain ⟨b⟩:=(inferInstance:Nonempty (Emb L))
  obtain ⟨g,h⟩:=trans (b.comp f) a
  exact ⟨g•b,h⟩
end Emb
structure IsPlaceMap {K:Type} [Field K] [NumberField K] (p:Nat.Primes)
    (v:Emb K→V K):Prop where
  prime:∀ a,(v a).p=p
  norm_pow:∀ a:Emb K, ∀ x:K,x≠0 →
    ‖via p (a x)‖ ^ (v a).e=(p.val:ℝ)^(-(v a).ord x)
  fiber:∀ a b,v a=v b ↔ ∃ g:GLoc p,loc p g•a=b
  count:∀ w:V K,w.p=p→Set.ncard {a | v a=w}=w.e*w.f
  inertia_count:∀ a,Set.ncard {b | ∃ g∈inertia p,loc p g•a=b}=(v a).e
class NFBridge:Prop where
  places (K:Type) [Field K] [NumberField K] (p:Nat.Primes) :
    ∃ v:Emb K→V K,IsPlaceMap p v
  approx {K:Type} [Field K] [NumberField K] (p:Nat.Primes) (a:Emb K)
    (y:QL p):(∀ g:GLoc p,loc p g•a=a → g y=y) →
    ∀ ε:ℝ,0<ε → ∃ x:K, ‖via p (a x) - y‖ < ε
end Seed
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
def Stock.weight {d} (S:Stock d) (X:Set S.slot):ℝ :=
  ∑ᶠ x,X.indicator (fun x=>(S.place x).payload) x
structure Piece {d} (S:Stock d) where
  xs:Set S.slot
  ys:Set S.Y
  zs:Set S.slot
  edge:S.slot→S.Y→S.slot→Prop
namespace Piece
variable {d:ℕ} {S:Stock d}
lemma ext {P Q:Piece S} (hx:P.xs=Q.xs) (hy:P.ys=Q.ys)
    (hz:P.zs=Q.zs) (he:P.edge=Q.edge):P=Q:=by
  cases P;cases Q;congr
def table (P:Piece S):S.Table:=fun z x y=>if P.edge x y z then 1 else 0
@[simp] theorem table_ne {P:Piece S} {z x y} :
    P.table z x y≠0↔P.edge x y z:=by simp [table]
structure Good (P:Piece S):Prop where
  x {x y z}:P.edge x y z→x∈P.xs
  y {x y z}:P.edge x y z→y∈P.ys
  z {x y z}:P.edge x y z→z∈P.zs
  tags {x y z}:P.edge x y z →
    ∀ i,(S.place z).tag i - (S.place x).tag i=(S.brick y).shift i
lemma Good.gate {P:Piece S} (hp:P.Good):Gate S P.table :=
  ⟨fun _ _ _=>by unfold table;split <;> decide,fun h=>hp.tags (table_ne.mp h)⟩
def union {K:Type} (P:K→Piece S):Piece S where
  xs := ⋃ k,(P k).xs
  ys := ⋃ k,(P k).ys
  zs := ⋃ k,(P k).zs
  edge x y z:=∃ k,(P k).edge x y z
structure Split {K:Type} (P:K→Piece S):Prop where
  x {i j x}:x∈(P i).xs→x∈(P j).xs→i=j
  y {i j y}:y∈(P i).ys→y∈(P j).ys→i=j
  z {i j z}:z∈(P i).zs→z∈(P j).zs→i=j
end Piece
structure Panel (e:Env) (S:Stock e.d) where
  I:Type
  R:Type
  J:Type
  T:Type
  [finI:Finite I]
  [finR:Finite R]
  [finJ:Finite J]
  [finT:Finite T]
  tile:J→T
  X:I→J→Set S.slot
  Y:R→I→T→Set S.Y
  Z:R→J→Set S.slot
  z:ℝ
  t:ℝ
  tag:Tags
  shift:Tags
  active:Tag
  w:Point e.d
  c:J→Point e.d
  b:T→Point e.d
  fx:J→Point e.d→ℝ
  fy:T→Point e.d→ℝ
  fz:J→Point e.d→ℝ
instance rinst55d11510:rankInstanceType (@Panel.finI) := @Panel.finI
instance rinstf9e963af:rankInstanceType (@Panel.finR) := @Panel.finR
instance rinst23119775:rankInstanceType (@Panel.finJ) := @Panel.finJ
instance rinst55cac86f:rankInstanceType (@Panel.finT) := @Panel.finT
variable {e:Env} {S:Stock e.d}
namespace Panel
variable (A:Panel e S)
abbrev Pairs (u:A.T):={j // A.tile j=u}
def rx (j:A.J):Rect e.d:=⟨A.c j,A.w⟩
def ry (u:A.T):Rect e.d:=⟨A.b u,fun i=>A.t*A.w i⟩
def rz (j:A.J):Rect e.d :=
  ⟨A.c j+A.b (A.tile j),fun i=>(1+A.t)*A.w i⟩
def payload:ℝ:=(∏ i,A.w i)/A.z^(e.d+8)
def Touches (P:Piece S) (i:A.I) (j:A.J) (r:A.R) (i':A.I)
    (u:A.T) (r':A.R) (j':A.J):Prop :=
  ∃ x∈A.X i j, ∃ y∈A.Y r i' u, ∃ z∈A.Z r' j',P.edge x y z
structure Valid (P:Piece S):Prop where
  z_lo:e.zmin≤A.z
  z_hi:A.z≤e.M
  t_lo:e.s≤A.t
  t_hi:A.t≤10
  tag_bdd (i) : |A.tag i| ≤ e.d
  shift_bdd (i) : |A.shift i| ≤ 2*e.d
  shift_step : |A.shift A.active| = 1
  shift_zero:A.shift 0=0
  w_lo (i):1/e.M≤A.w i
  w_hi (i):A.w i≤1
  c_near (j i) : |A.c j i - A.z| ≤ 1
  b_near (u i) : |A.b u i - A.t*A.z| ≤ 1
  cols (u):Nat.card (A.Pairs u)≤e.s^21000*Nat.card A.I
  rows:(1 - e.s^2)*Nat.card A.I*(1+A.t)^8≤Nat.card A.R
  room (i j):Up e.margin (S.weight (A.X i j)) A.payload
  inside_x (i j):A.X i j ⊆ P.xs
  inside_y (r i u):A.Y r i u ⊆ P.ys
  inside_z (r j):A.Z r j ⊆ P.zs
  full (x):x∈P.xs → ∃ i j,x∈A.X i j
  interchange_x (i j) {x x' y z} :
    x∈A.X i j→x'∈A.X i j→P.edge x y z→P.edge x' y z
  interchange_y (r i u) {x y y' z} :
    y∈A.Y r i u→y'∈A.Y r i u→P.edge x y z→P.edge x y' z
  interchange_z (r j) {x y z z'} :
    z∈A.Z r j→z'∈A.Z r j→P.edge x y z→P.edge x y z'
  match_edge (i r j) {x y z}:x∈A.X i j→y∈A.Y r i (A.tile j)→z∈A.Z r j →
    P.edge x y z
  cover_x (i j p):((A.rx j).core e.margin).Mem p →
    ∃ x∈A.X i j,(S.place x).tag=A.tag∧(S.place x).box.Mem p
  cover_y (r i u p):((A.ry u).core e.margin).Mem p →
    ∃ y∈A.Y r i u,(S.brick y).active=A.active ∧
      (S.brick y).shift=A.shift∧(S.brick y).box.Mem p
  cover_z (r j p):((A.rz j).core e.margin).Mem p →
    ∃ z∈A.Z r j,(S.place z).tag=A.tag+A.shift∧(S.place z).box.Mem p
  fx_cont (j):Continuous (A.fx j)
  fy_cont (u):Continuous (A.fy u)
  fz_cont (j):Continuous (A.fz j)
  score_eq (j p q):A.fx j p+A.fy (A.tile j) q=A.fz j (p+q)
  select {i j r i' u r' j'} :
    A.Touches P i j r i' u r' j' →
    ∀ p q,((A.rx j).core e.margin).Mem p→((A.ry u).core e.margin).Mem q →
      ((A.rz j').core e.margin).Mem (p+q) →
      A.fx j p+A.fy u q≤A.fz j' (p+q) →
      i=i'∧r=r'∧j=j'∧A.tile j=u
end Panel
structure Pack (e:Env) (S:Stock e.d) where
  K:Type
  [fin:Finite K]
  P:K→Piece S
  split:Piece.Split P
  good (k):(P k).Good
  A:K→Panel e S
  valid (k):(A k).Valid (P k)
instance rinstdb50a7bb:rankInstanceType (@Pack.fin) := @Pack.fin
def Pack.out (M:Pack e S):Piece S:=Piece.union M.P
def Piece.Packed (e:Env) {S:Stock e.d} (P:Piece S):Prop :=
  ∃ M:Pack e S,P=M.out
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
namespace Pack
variable {e:Env} {S:Stock e.d} (M:Pack e S)
lemma out_good:M.out.Good where
  x:=by rintro x y z ⟨k,h⟩;exact Set.mem_iUnion.mpr ⟨k,(M.good k).x h⟩
  y:=by rintro x y z ⟨k,h⟩;exact Set.mem_iUnion.mpr ⟨k,(M.good k).y h⟩
  z:=by rintro x y z ⟨k,h⟩;exact Set.mem_iUnion.mpr ⟨k,(M.good k).z h⟩
  tags:=by rintro x y z ⟨k,h⟩;exact (M.good k).tags h
lemma out_iff_x {x y z k} (hx:x∈(M.P k).xs) :
    M.out.edge x y z↔(M.P k).edge x y z :=
  ⟨by
    rintro ⟨k',h⟩
    cases M.split.x hx ((M.good k').x h)
    exact h,fun h=>⟨_,h⟩⟩
lemma out_iff_y {x y z k} (hy:y∈(M.P k).ys) :
    M.out.edge x y z↔(M.P k).edge x y z :=
  ⟨by
    rintro ⟨k',h⟩
    cases M.split.y hy ((M.good k').y h)
    exact h,fun h=>⟨_,h⟩⟩
lemma out_iff_z {x y z k} (hz:z∈(M.P k).zs) :
    M.out.edge x y z↔(M.P k).edge x y z :=
  ⟨by
    rintro ⟨k',h⟩
    cases M.split.z hz ((M.good k').z h)
    exact h,fun h=>⟨_,h⟩⟩
end Pack
namespace Piece
variable {e:Env} {S:Stock e.d}
lemma Packed.good {P:Piece S} (h:P.Packed e):P.Good:=by
  obtain ⟨M,rfl⟩:=h
  exact M.out_good
lemma packed {P:Piece S} (hp:P.Good) (A:Panel e S) (ha:A.Valid P) :
    P.Packed e:=by
  refine ⟨{
    K:=Unit
    P:=fun _=>P
    split:=by constructor <;> intros <;> exact Subsingleton.elim _ _
    good:=fun _=>hp
    A:=fun _=>A
    valid:=fun _=>ha
  }, ?_⟩
  apply Piece.ext <;> (try ext) <;> simp [Pack.out,union]
lemma Packed.union {K:Type} [Finite K] {P:K→Piece S}
    (hp:∀ k,(P k).Packed e) (hs:Split P):(Piece.union P).Packed e:=by
  choose M h using hp
  have he:P=fun k=>(M k).out:=funext h
  rw [he] at hs ⊢
  refine ⟨{
    K:=(k:K)×(M k).K
    P:=fun i=>(M i.1).P i.2
    split:={ x := ?_,y := ?_,z := ?_ }
    good:=fun i=>(M i.1).good i.2
    A:=fun i=>(M i.1).A i.2
    valid:=fun i=>(M i.1).valid i.2
  }, ?_⟩
  · rintro ⟨k,i⟩ ⟨l,j⟩ x h₁ h₂
    have hk:k=l:=hs.x (Set.mem_iUnion.mpr ⟨i,h₁⟩) (Set.mem_iUnion.mpr ⟨j,h₂⟩)
    subst l
    exact congrArg _ ((M k).split.x h₁ h₂)
  · rintro ⟨k,i⟩ ⟨l,j⟩ y h₁ h₂
    have hk:k=l:=hs.y (Set.mem_iUnion.mpr ⟨i,h₁⟩) (Set.mem_iUnion.mpr ⟨j,h₂⟩)
    subst l
    exact congrArg _ ((M k).split.y h₁ h₂)
  · rintro ⟨k,i⟩ ⟨l,j⟩ z h₁ h₂
    have hk:k=l:=hs.z (Set.mem_iUnion.mpr ⟨i,h₁⟩) (Set.mem_iUnion.mpr ⟨j,h₂⟩)
    subst l
    exact congrArg _ ((M k).split.z h₁ h₂)
  · apply Piece.ext <;> (try ext) <;> simp [Piece.union,Pack.out]
end Piece
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA
structure Chassis.Solvent (z:Chassis):Prop where
  stock:z.C.FullStock
  warm:z.H.Wealth
  height {I:NSA.Obj.{3}} {A:I→z.sigX.Wire} {U:∀ i,z.C.Zone (A i)} :
    Petit A→Richly U→Penalty (fun i=>z.height (U i))
  red₂ {I:NSA.Obj.{3}} {A:I→z.sigX.Wire} {U:∀ i,z.C.Zone (A i)} {p:I→HPrime} :
    Petit A→Richly U→Petit p→Richly (fun i=>z.red₂ (p i) (U i))
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace PadTrace
def stable (v:FinEmb K p):Subgroup Gal(K/ℚ) where
  carrier:={σ | ∀ x, ‖v (σ x)‖ = ‖v x‖}
  one_mem':=fun _=>rfl
  mul_mem' {σ τ} h g:=fun x=>(h (τ x)).trans (g x)
  inv_mem' {σ} h x:=by simpa using (h (σ⁻¹ x)).symm
lemma mem_stable (v:FinEmb K p) (σ:Gal(K/ℚ)) :
    σ∈stable v↔padAV (v.comp σ)=padAV v :=
  by rw [DFunLike.ext_iff];rfl
variable [IsGalois ℚ K]
lemma stable_target {y:K} (hy:IsDual p y) (hne:y≠0) (v:FinEmb K p) (z:ℚ)
    (hz : ‖(z:Cp p)‖ ≤ ‖v y‖) :
    ‖(finrank ℚ K:Cp p)*z‖ ≤ 1:=by
  classical
  have hp (w:FinEmb K p):0 < ‖w y‖ := norm_pos_iff.mpr ((map_ne_zero w).mpr hne)
  let x:=(z:K)/y
  have hx : ‖v x‖ ≤ 1:=by
    rwa [show v x=z/v y by simp [x],norm_div,div_le_one (hp v)]
  obtain ⟨t,h,h'⟩:=weak_single v x hx (fun w=>1 / ‖w y‖) (fun w=>one_div_pos.mpr (hp w))
  let f (σ:Gal(K/ℚ)):Cp p:=if σ∈stable v then z else 0
  have hb (σ:Gal(K/ℚ)):f σ - v (σ (t*y))∈cpInt p:=by
    let w:FinEmb K p:=v.comp σ
    change ‖f σ - w (t*y)‖ ≤ 1
    rw [norm_sub_rev,map_mul]
    unfold f
    split
    · rename_i hσ
      have e:w x*w y=z:=by rw [← map_mul,div_mul_cancel₀ _ hne,map_ratCast]
      rw [← e, ← sub_mul,norm_mul, ← le_div_iff₀ (hp w)]
      exact (h w ((mem_stable ..).mp hσ)).le
    · rename_i hσ
      rw [sub_zero,norm_mul, ← le_div_iff₀ (hp w)]
      exact (h' w (mt (mem_stable ..).mpr hσ)).le
  have hsum:(∑ σ,f σ)∈cpInt p:=by
    have ha:(∑ σ:Gal(K/ℚ),v (σ (t*y)))∈cpInt p:=by
      rw [← map_sum, ← trace_eq_sum_automorphisms,eq_ratCast,map_ratCast]
      exact hy t
    rw [← sub_add_cancel (∑ σ,f σ) (∑ σ:Gal(K/ℚ),v (σ (t*y))), ← Finset.sum_sub_distrib]
    exact add_mem (sum_mem fun _ _=>hb _) ha
  have e:(∑ σ,f σ)=Nat.card (stable v)*z:=by
    simp only [f, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
    congr 2
    exact (Fintype.card_subtype _).symm
  obtain ⟨n,hn⟩:=(stable v).card_subgroup_dvd_card
  rw [← IsGalois.card_aut_eq_finrank,hn,mul_comm _ n,Nat.cast_mul,mul_assoc, ← e]
  exact mul_mem (natCast_mem (cpInt p) _) hsum
lemma dual_bound {y:K} (hy:IsDual p y) (v:FinEmb K p) :
    ‖v (((p.val:ℚ)*finrank ℚ K)•y)‖ ≤ 1:=by
  have hd:(finrank ℚ K:Cp p)≠0:=by exact_mod_cast (finrank_pos (R:=ℚ) (M:=K)).ne'
  have hp:(p.val:Cp p)≠0:=by exact_mod_cast p.prop.ne_zero
  by_cases hn:y=0
  · simp [hn]
  rw [Rat.smul_def,map_mul,map_ratCast,norm_mul]
  by_contra! h
  have e:=stable_target hy hn v (((p.val:ℚ)*finrank ℚ K)⁻¹) (by
    rw [Rat.cast_inv,norm_inv,inv_eq_one_div,div_le_iff₀' (by push_cast;exact norm_pos_iff.mpr (mul_ne_zero hp hd))]
    exact h.le)
  push_cast at e
  rw [mul_inv_rev, ← mul_assoc,mul_inv_cancel₀ hd,one_mul,norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr hp)] at e
  exact (cp_p_lt p).not_ge e
open Real
lemma diff_bound :
    diffLog K p≤log p.val - log ‖(finrank ℚ K:Cp p)‖ := by
  have hd:0<(finrank ℚ K:ℝ):=by exact_mod_cast finrank_pos
  have h:=discr_lb (K:=K) p ((p.val:ℚ)*finrank ℚ K) (fun _=>dual_bound)
  push_cast at h
  rw [norm_mul,cp_norm_p] at h
  have hp:0<(p.val:ℝ)⁻¹:=inv_pos.mpr (by exact_mod_cast p.prop.pos)
  have hd':0 < ‖(finrank ℚ K:Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast hd.ne')
  have h:=log_le_log (pow_pos (mul_pos hp hd') _) h
  rw [log_pow,log_mul hp.ne' hd'.ne',log_inv] at h
  rw [diffLog,div_le_iff₀ hd]
  linarith
lemma nat_log_sum {n:ℕ} (hn:n≠0) (s:Finset Nat.Primes) :
    - (∑ p∈s,log ‖(n:Cp p)‖)≤log n:=by
  classical
  obtain ⟨t,ht⟩:=out_finset (cofinite_nat_unit hn)
  have h:=rat_product_formula n
  push_cast at h
  rw [abs_of_nonneg (by positivity),finsum_eq_sum_of_support_subset _ (s:=s ∪ t)] at h
  · rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    intro p _ _
    apply neg_nonneg.mpr;exact log_nonpos (norm_nonneg _) (natCast_mem (cpInt p) n)
  · intro p hp
    exact Finset.mem_union_right _ (by_contra fun hn=>hp (by beta_reduce;rw [ht p hn,log_one]))
lemma rd_bound (s:Finset Nat.Primes) (hs:∀ p,p∉s→Unram K p) :
    rdLog K≤log (finrank ℚ K) + ∑ p∈s,log p.val:=by
  rw [rdLog_sum s hs]
  apply le_trans (Finset.sum_le_sum fun p _=>diff_bound (p:=p) (K:=K))
  rw [Finset.sum_sub_distrib,sub_eq_add_neg,add_comm]
  exact add_le_add (nat_log_sum finrank_pos.ne' s) le_rfl
end PadTrace
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter Real
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace AdFrame
open Matrix Classical
private lemma round_avoid {ι:Type*} [Nonempty ι] {X:Type*} {f:(ι→ℤ)→X}
    (h:Function.Injective f) (x:X) (y:ι→ℝ) :
    ∃ v,f v≠x ∧ ∀ i, |(v i:ℝ) - y i| ≤ 1:=by
  let v i := ⌊y i⌋
  by_cases hv:f v=x
  · refine ⟨v+1,fun he => ?_,fun i => ?_⟩
    · simpa using h (he.trans hv.symm)
    · simp [v,abs_le]
      constructor <;> linarith [Int.floor_le (y i),Int.lt_floor_add_one (y i)]
  · exact ⟨v,hv,fun i=>by
      simp [v,abs_le]
      constructor <;> linarith [Int.floor_le (y i),Int.lt_floor_add_one (y i)]⟩
lemma round_arch (a:Divisor K) (ha:adelicCost K≤a.deg) (x:K) (y:Arch K→ℝ) :
    ∃ t:lat a,(t:K)≠x ∧ ∀ i, |coord a i t - y i| ≤ 1:=by
  obtain ⟨b,hb,_⟩:=reduced a
  let z:=(gl b)⁻¹.val *ᵥ y
  have hz:mat b *ᵥ z=y:=by
    change (gl b).val *ᵥ (_ *ᵥ _)=_
    simp [mulVec_mulVec]
  obtain ⟨v,hne,hv⟩:=round_avoid (Subtype.val_injective.comp b.equivFun.symm.injective) x z
  refine ⟨b.equivFun.symm v,hne,fun i => ?_⟩
  have e:=mulVec_sub (mat b) (Frames.zv v) z
  rw [hz,mat_vec] at e
  change |((fun i=>coord a i (b.equivFun.symm v)) - y) i| ≤ 1
  rw [← e]
  simp only [mulVec,dotProduct,Pi.sub_apply]
  calc
    _ ≤ ∑ _:Arch K,exp (flatCost K - a.deg) :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _=>by
        rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (hv j)).trans (hb i j))
    _≤1:=by
      rw [Finset.sum_const,Finset.card_univ,card_arch,nsmul_eq_mul,
        ← exp_log (deg_cast_pos K), ← exp_add,exp_le_one_iff]
      unfold flatCost
      unfold adelicCost at ha
      nlinarith [Divisor.log_nat_nonneg (finrank ℚ K)]
lemma approx (a:Divisor K) (ha:adelicCost K≤a.deg)
    (b:Place K→K) (hb:∀ᶠ v in cofinite,b v=0)
    (hb':∀ {v w:Place K},v.abs=w.abs→b v=b w) :
    ∃ x≠0, ∀ v:Place K,v.abs (x - b v)≤exp (a v):=by
  obtain ⟨x,hx⟩:=weak_fin (fun v=>b (.fin v)) (fun _ _=>hb')
    (fun v=>exp (a (.fin v))) (fun _=>exp_pos _) (by
      simpa using (cofinite_place _).mp (hb.and a.cofinite))
  obtain ⟨t,hne,ht⟩:=round_arch a ha (-x) (fun σ=>coord a σ (b (.arch σ) - x))
  have he (σ) : |coord a σ (t+x - b (.arch σ))| ≤ 1:=by
    rw [show t+x - b (.arch σ)=(t:K) - (b (.arch σ) - x) by abel,map_sub]
    exact ht σ
  refine ⟨t+x,mt eq_neg_of_add_eq_zero_left hne,?_⟩
  rintro (σ | v)
  · have h':=he (star σ)
    rw [hb' (arch_abs_star _)] at h'
    have h:=norm_scaled _ _ _ _ (he σ) h'
    rwa [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one] at h
  · rw [add_sub_assoc]
    exact (v.ultra ..).trans (max_le (t.prop v) (hx v))
end AdFrame
lemma placeAPI:PlaceAPI where
  approx:=AdFrame.approx
  unram_iff:=unram_iff_inertia
  unram_norm:=Unram.le_inv_p
  frobeniusAt_spec:=pad_frob_spec
  eq_frobeniusAt:=pad_frob_unique
  frobeniusAt_norm v x:=DFunLike.congr_fun (pad_frob_spec v).av x
  diffLog_le _ _ _ _ _:=PadTrace.diff_bound
  rdLog_le _ _ _ _:=PadTrace.rd_bound
  exists_split:=pad_exists_split
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology
variable (p:Nat.Primes)
private def ice:ValuationSubring (QL p):={
  carrier:={x | ‖x‖ ≤ 1}
  zero_mem':=by simp
  , add_mem' hx hy:=(IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  neg_mem':=by simp
  one_mem':=by simp
  mul_mem':=by
    intro x y hx hy
    rw [Set.mem_ofPred_eq,norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  mem_or_inv_mem' x:=by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    exact (le_total _ _).imp_right fun h=>by rw [norm_inv];exact inv_le_one_of_one_le₀ h
}
def OL:Type:=ice p
instance:NormedCommRing (OL p):=inferInstanceAs (NormedCommRing (ice p).toSubring)
instance:IsDomain (OL p):=inferInstanceAs (IsDomain (ice p))
instance:ValuationRing (OL p):=inferInstanceAs (ValuationRing (ice p))
instance:Algebra (OL p) (QL p):=inferInstanceAs (Algebra (ice p) (QL p))
instance:IsFractionRing (OL p) (QL p):=inferInstanceAs (IsFractionRing (ice p) (QL p))
instance:Coe (OL p) (QL p):=⟨algebraMap (OL p) (QL p)⟩
lemma norm_ratQL (x:ℚ_[p]) : ‖algebraMap ℚ_[p] (QL p) x‖ = ‖x‖ := by
  rw [norm_algebraMap,norm_one,mul_one]
lemma norm_intQL (x:ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p],norm_ratQL]
  rfl
lemma bound_intQL (x:ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ ≤ 1:=by
  rw [norm_intQL]
  apply PadicInt.norm_le_one
lemma norm_p : ‖((p:ℕ):QL p)‖ = ((p:ℕ):ℝ)⁻¹:=by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)),norm_ratQL,Padic.norm_p]
lemma norm_p_lt_one : ‖((p:ℕ):QL p)‖ < 1:=by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)),norm_ratQL]
  exact Padic.norm_p_lt_one
instance:NormSMulClass ℤ_[p] (QL p) :=
  ⟨fun _ _=>by rw [Algebra.smul_def,norm_mul,norm_intQL]⟩
instance:Algebra ℤ_[p] (OL p) :=
  ((algebraMap ℤ_[p] (QL p)).codRestrict (ice p).toSubring (bound_intQL p)).toAlgebra
instance:IsScalarTower ℤ_[p] (OL p) (QL p):=IsScalarTower.of_algebraMap_eq fun _=>rfl
namespace OL
variable {p}
def mk (x:QL p) (h : ‖x‖ ≤ 1):OL p:=⟨x,h⟩
@[simp] lemma coe_mk (x:QL p) (h : ‖x‖ ≤ 1):(mk x h:QL p)=x:=by rfl
lemma coe_injective:Function.Injective ((↑):OL p→QL p):=Subtype.val_injective
lemma ext {x y:OL p}:(x:QL p)=y→x=y:=fun h=>coe_injective h
@[simp] lemma norm_coe (x:OL p) : ‖(x:QL p)‖ = ‖x‖ := by rfl
lemma bound (x:OL p) : ‖(x:QL p)‖ ≤ 1:=x.2
lemma norm_le_one (x:OL p) : ‖x‖ ≤ 1:=x.2
lemma coe_int (x:ℤ_[p]) :
    (algebraMap _ (OL p) x:QL p)=algebraMap ℤ_[p] (QL p) x:=by rfl
instance:CharZero (OL p):=by
  constructor
  intro m n h
  simpa using congrArg (algebraMap (OL p) (QL p)) h
instance:IsUltrametricDist (OL p):=inferInstanceAs (IsUltrametricDist (ice p))
instance:NormMulClass (OL p) :=
  ⟨fun x y=>norm_mul (x:QL p) y⟩
instance:NormSMulClass ℤ_[p] (OL p):=⟨fun a x=>by
  rw [Algebra.smul_def,norm_mul, ← norm_coe (algebraMap _ _ a),coe_int,norm_intQL]⟩
instance:NormSMulClass (OL p) (QL p) :=
  ⟨fun a x=>norm_mul (a:QL p) x⟩
lemma isometry_coe:Isometry ((↑):OL p→QL p) :=
  AddMonoidHomClass.isometry_of_norm _ norm_coe
lemma dvd_iff {x y:OL p}:x ∣ y ↔ ‖y‖ ≤ ‖x‖ := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) t.norm_le_one
  intro h
  obtain rfl | hx:=eq_or_ne x 0
  · simp_all
  have hx':(x:QL p)≠0:=(map_ne_zero_iff _ coe_injective).mpr hx
  refine ⟨mk ((y:QL p)/x) ?_, ?_⟩
  · rw [norm_div,div_le_one (norm_pos_iff.mpr hx'),norm_coe,norm_coe]
    exact h
  · apply OL.ext
    rw [map_mul,coe_mk,mul_div_cancel₀ _ hx']
instance:NormOneClass (OL p):=NormMulClass.toNormOneClass
lemma isUnit_iff {x:OL p}:IsUnit x ↔ ‖x‖ = 1:=by
  rw [isUnit_iff_dvd_one,dvd_iff,norm_one,x.norm_le_one.ge_iff_eq]
end OL
open IsLocalRing
def kL:Type:=ResidueField (OL p)
instance:Field (kL p):=inferInstanceAs (Field (ResidueField (OL p)))
instance:TopologicalSpace (kL p):=⊥
instance:DiscreteTopology (kL p):=⟨rfl⟩
instance:Algebra (OL p) (kL p):=(residue (OL p)).toAlgebra
abbrev red:OL p →+* kL p:=algebraMap (OL p) (kL p)
lemma red_surjective:Surjective (red p):=residue_surjective
lemma red_zero_iff {x:OL p}:red p x=0 ↔ ‖x‖ < 1:=by
  refine (residue_eq_zero_iff x).trans ?_
  change ¬IsUnit x↔_
  rw [OL.isUnit_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right x.norm_le_one)).symm
lemma red_eq_iff {x y:OL p}:red p x=red p y ↔ ‖x - y‖ < 1:=by
  rw [← sub_eq_zero, ← map_sub,red_zero_iff]
instance:CharP (kL p) p:=by
  rw [CharP.charP_iff_prime_eq_zero p.2, ← map_natCast (red p),red_zero_iff, ← OL.norm_coe,map_natCast]
  exact norm_p_lt_one p
instance:Algebra (ZMod p) (kL p):=ZMod.algebra _ _
lemma locally_red:IsLocallyConstant (red p):=by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rwa [red_eq_iff, ← dist_eq_norm]
lemma continuous_red:Continuous (red p):=(locally_red p).continuous
lemma red_int (x:ℤ_[p]) :
    red p (algebraMap _ _ x)=algebraMap (ZMod p) _ (PadicInt.toZMod x):=by
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_red p).comp (continuous_algebraMap ..))
      (continuous_of_discreteTopology.comp continuous_toZMod)
  · simp
instance:ContinuousSMul (OL p) (kL p):=continuousSMul_of_algebraMap _ _ (continuous_red p)
def small (x:QL p):kL p:=if h : ‖x‖ ≤ 1 then red p (OL.mk x h) else 0
lemma small_coe (x:OL p):small p x=red p x:=by
  simp only [small,dite_eq_left x.bound]
  rfl
lemma small_of_bound {x:QL p} (hx : ‖x‖ ≤ 1):small p x=red p (OL.mk x hx) :=
  dite_eq_left hx
lemma small_out {x:QL p} (hx:¬‖x‖ ≤ 1):small p x=0:=dite_eq_right hx
lemma small_zero_iff {x:QL p} (hx : ‖x‖ ≤ 1):small p x=0 ↔ ‖x‖ < 1:=by
  rw [small_of_bound p hx,red_zero_iff]
  rfl
lemma small_ne_zero {x:QL p}:small p x≠0 ↔ ‖x‖ = 1:=by
  by_cases hx : ‖x‖ ≤ 1
  · rw [Ne,small_zero_iff p hx,not_lt,hx.ge_iff_eq]
  · simp [small_out p hx,(lt_of_not_ge hx).ne']
lemma small_eq_iff {x y:QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p x=small p y ↔ ‖x - y‖ < 1:=by
  rw [small_of_bound p hx,small_of_bound p hy,red_eq_iff]
  rfl
lemma small_int (x:ℤ_[p]) :
    small p (algebraMap _ _ x)=algebraMap (ZMod p) _ (PadicInt.toZMod x):=by
  rw [← OL.coe_int,small_coe,red_int]
@[simp] lemma small_zero:small p 0=0:=by simpa using small_int p 0
@[simp] lemma small_one:small p 1=1:=by simpa using small_int p 1
@[simp] lemma small_natCast (n:ℕ):small p n=n:=by simpa using small_int p n
@[simp] lemma small_intCast (n:ℤ):small p n=n:=by simpa using small_int p n
lemma small_add {x y:QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x+y)=small p x+small p y:=by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_add,small_coe,small_coe,small_coe,map_add]
lemma small_sub {x y:QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x-y)=small p x - small p y:=by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_sub,small_coe,small_coe,small_coe,map_sub]
lemma small_mul {x y:QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x*y)=small p x*small p y:=by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_mul,small_coe,small_coe,small_coe,map_mul]
@[simp] lemma small_neg (x:QL p):small p (-x) = -small p x:=by
  by_cases hx : ‖x‖ ≤ 1
  · simpa using small_sub p (by simp : ‖(0:QL p)‖ ≤ 1) hx
  rw [small_out p (by simpa using hx),small_out p hx,neg_zero]
@[simp] lemma small_pow (x:QL p) (n:ℕ):small p (x^n)=small p x^n:=by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, ← map_pow,small_coe,small_coe,map_pow]
  obtain rfl | hn:=eq_or_ne n 0
  · simp
  have:1 < ‖x^n‖ := by rw [norm_pow];exact one_lt_pow₀ (lt_of_not_ge hx) hn
  rw [small_out p this.not_ge,small_out p hx,zero_pow hn]
@[simp] lemma small_inv (x:QL p):small p x⁻¹=(small p x)⁻¹:=by
  by_cases hx : ‖x‖ = 1
  · apply eq_inv_of_mul_eq_one_left
    rw [← small_mul p (by simp [hx]) hx.le,inv_mul_cancel₀,small_one]
    intro h;simp [h] at hx
  have h (x:QL p) : ‖x‖ ≠ 1→small p x=0:=by simpa using (small_ne_zero p (x:=x)).not.mpr
  rw [h _ hx,h _ (by simpa using hx),inv_zero]
lemma small_of_close {x y:QL p} (h : ‖x - y‖ < 1):small p x=small p y:=by
  have trans (x y:QL p) (h : ‖x - y‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1:=by
    simpa using (IsUltrametricDist.norm_add_le_max (x-y) y).trans (max_le h.le hy)
  by_cases hy : ‖y‖ ≤ 1
  · exact (small_eq_iff p (trans x y h hy) hy).mpr h
  rw [small_out p (mt (trans y x (by rwa [norm_sub_rev])) hy),small_out p hy]
lemma locally_small:IsLocallyConstant (small p):=by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  exact small_of_close p (by rwa [← dist_eq_norm])
instance:IsLocalHom (red p) :=
  inferInstanceAs (IsLocalHom (residue (OL p)))
lemma OL.norm_int (x:ℤ_[p]) : ‖algebraMap _ (OL p) x‖ = ‖x‖ := norm_intQL p x
instance:IsLocalHom (algebraMap ℤ_[p] (OL p)) where
  map_nonunit x:=by rw [OL.isUnit_iff,OL.norm_int,PadicInt.isUnit_iff];exact id
open Polynomial
instance:IsIntegrallyClosed (OL p):=inferInstanceAs (IsIntegrallyClosed (ice p))
lemma integral_iff (x:QL p):IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1:=by
  constructor
  · intro h
    have:IsIntegral (OL p) x:=h.tower_top
    obtain ⟨y,rfl⟩:=IsIntegrallyClosed.isIntegral_iff.mp this
    exact y.bound
  intro hx
  have hm:=minpoly.monic (Algebra.IsIntegral.isIntegral (R:=ℚ_[p]) x)
  have h:=(spectralValue_le_one_iff hm).mp (show spectralNorm ℚ_[p] (QL p) x≤1 by
    rwa [← NormedAlgebra.norm_eq_spectralNorm])
  have hl:minpoly ℚ_[p] x∈lifts (algebraMap ℤ_[p] ℚ_[p]) :=
    (lifts_iff_coeff_lifts _).mpr fun n=>⟨⟨_,h n⟩,rfl⟩
  obtain ⟨f,he,_,hf⟩:=lifts_and_degree_eq_and_monic hl hm
  refine ⟨f,hf, ?_⟩
  change aeval x f=0
  rw [← aeval_map_algebraMap ℚ_[p],he,minpoly.aeval]
instance:Algebra.IsIntegral ℤ_[p] (OL p) :=
  ⟨fun x=>(isIntegral_algebraMap_iff).mp ((integral_iff p _).mpr x.bound)⟩
instance:IsAlgClosed (kL p):=by
  refine IsAlgClosed.of_exists_root _ ?_
  intro f hf hir
  have hl:f∈lifts (red p):=(lifts_iff_coeff_lifts _).mpr fun _=>red_surjective p _
  obtain ⟨g,he,hd,hg⟩:=lifts_and_degree_eq_and_monic hl hf
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_aeval_eq_zero_of_injective (k:=QL p) OL.coe_injective g
    (by rw [hd];exact hir.degree_pos.ne')
  have hint:IsIntegral (OL p) x:=⟨g,hg,hx⟩
  obtain ⟨x,rfl⟩:=IsIntegrallyClosed.isIntegral_iff.mp hint
  have hx0:g.eval x=0:=by simpa using hx
  exact ⟨red p x,by rw [← he,eval_map,eval₂_at_apply,hx0,map_zero]⟩
instance:IsAlgClosure (ZMod p) (kL p):=by
  refine ⟨inferInstance,⟨fun x => ?_⟩⟩
  obtain ⟨x,rfl⟩:=red_surjective p x
  exact (IsIntegral.map_of_comp_eq PadicInt.toZMod (red p)
    (RingHom.ext fun x=>(red_int p x).symm)
    (Algebra.IsIntegral.isIntegral x)).isAlgebraic
end North
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology
variable (p:Nat.Primes)
instance:IsGalois (ZMod p) (kL p):=⟨⟩
def OL.restrict {R:Type*} [Ring R] (f:R →+* QL p) (hf:∀ x, ‖f x‖ ≤ 1):R →+* OL p where
  toFun x:=OL.mk (f x) (hf x)
  map_zero':=by apply OL.ext;simp
  map_one':=by apply OL.ext;simp
  map_add' x y:=by apply OL.ext;simp
  map_mul' x y:=by apply OL.ext;simp
lemma OL.coe_restrict {R:Type*} [Ring R] (f:R →+* QL p) (hf:∀ x, ‖f x‖ ≤ 1) (x:R) :
    (OL.restrict p f hf x:QL p)=f x:=OL.coe_mk _ _
def OL.act (g:GLoc p):OL p →+* OL p :=
  restrict p (g.toAlgHom.toRingHom.comp (algebraMap _ _))
    (fun x=>by change ‖g _‖ ≤ 1;rw [norm_gloc];exact x.bound)
lemma OL.coe_act (g:GLoc p) (x:OL p):(OL.act p g x:QL p)=g x:=OL.coe_mk _ _
private def gust (g:GLoc p):kL p →+* kL p :=
  (red p).liftOfSurjective (red_surjective p) ⟨(red p).comp (OL.act p g),by
    intro x hx
    rw [RingHom.mem_ker,RingHom.comp_apply,red_zero_iff, ← OL.norm_coe,OL.coe_act,
      norm_gloc,OL.norm_coe, ← red_zero_iff]
    exact hx⟩
private lemma gust_red (g:GLoc p) (x:OL p) :
    gust p g (red p x)=red p (OL.act p g x) :=
  RingHom.liftOfSurjective_comp_apply ..
lemma small_surjective:Surjective (small p):=by
  intro x
  obtain ⟨x,rfl⟩:=red_surjective p x
  exact ⟨x,small_coe p x⟩
private lemma gust_small (g:GLoc p) (x:QL p) :
    gust p g (small p x)=small p (g x):=by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx,small_coe,gust_red, ← OL.coe_act,small_coe]
  rw [small_out p hx,small_out p (by rwa [norm_gloc]),map_zero]
private def galOf (e:kL p ≃+* kL p):Gal(kL p/ZMod p) :=
  { e with
    commutes':=fun a=>by
      change e _=_
      rw [← ZMod.natCast_zmod_val a,map_natCast,map_natCast] }
def air:GLoc p →* Gal(kL p/ZMod p) where
  toFun g:=galOf p
    { gust p g with
      invFun:=gust p g⁻¹
      left_inv:=fun x=>by
        obtain ⟨x,rfl⟩:=small_surjective p x
        change gust _ _ (gust _ _ _)=_
        simp [gust_small]
      right_inv:=fun x=>by
        obtain ⟨x,rfl⟩:=small_surjective p x
        change gust _ _ (gust _ _ _)=_
        simp [gust_small] }
  map_one':=by
    ext x
    obtain ⟨x,rfl⟩:=small_surjective p x
    exact gust_small _ _ _
  map_mul' g h:=by
    ext x
    obtain ⟨x,rfl⟩:=small_surjective p x
    change gust _ _ _=gust _ _ (gust _ _ _)
    simp [gust_small]
lemma air_red (g:GLoc p) (x:OL p) :
    air p g (red p x)=red p (OL.act p g x):=gust_red p g x
lemma air_small (g:GLoc p) (x:QL p) :
    air p g (small p x)=small p (g x):=gust_small p g x
lemma continuous_air:Continuous (air p):=by
  apply continuous_gal
  intro g x
  obtain ⟨x,rfl⟩:=small_surjective p x
  filter_upwards [eventually_eval _ g x] with h hh
  rw [air_small,air_small,hh]
def drift:Gal(kL p/ZMod p):=galOf p (frobeniusEquiv _ p)
lemma drift_apply (x:kL p):drift p x=x^(p:ℕ):=by rfl
lemma air_eq_one {g:GLoc p}:air p g=1↔g∈inertia p:=by
  rw [mem_inertia_iff]
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1) hx).mp
    rw [← air_small,h];rfl
  · intro h
    ext x
    obtain ⟨x,rfl⟩:=red_surjective p x
    rw [air_red,AlgEquiv.one_apply,red_eq_iff, ← OL.norm_coe,map_sub,OL.coe_act]
    exact h _ x.bound
lemma air_eq_drift {g:GLoc p}:air p g=drift p↔Froben p g:=by
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1)
      (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx : ‖x^(p:ℕ)‖ ≤ 1)).mp
    rw [← air_small,h,drift_apply,small_pow]
  · intro h
    ext x
    obtain ⟨x,rfl⟩:=red_surjective p x
    rw [air_red,drift_apply, ← map_pow,red_eq_iff, ← OL.norm_coe,map_sub,OL.coe_act,map_pow]
    exact h _ x.bound
lemma small_inertia {g:GLoc p} (hg:g∈inertia p) (x:QL p) :
    small p (g x)=small p x:=by
  rw [← air_small,(air_eq_one p).mpr hg];rfl
lemma Froben.small_action {p:Nat.Primes} {f:GLoc p} (hf:Froben p f) (x:QL p) :
    small p (f x)=small p x^(p:ℕ):=by
  rw [← air_small,(air_eq_drift p).mpr hf,drift_apply]
section roots
variable {n:ℕ}
lemma norm_of_root (hn:n≠0) {x:QL p} (hx:x^n=1) : ‖x‖ = 1 :=
  pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp (by rw [← norm_pow,hx,norm_one,one_pow])
lemma root_small_one {x:QL p} (hx:x^n=1) (hn:¬(p:ℕ) ∣ n)
    (h:small p x=1):x=1:=by
  let a:=OL.mk x ((small_ne_zero p).mp (h ▸ one_ne_zero)).le
  have ha:red p a=1:=by rw [← small_coe,OL.coe_mk,h]
  have hm:a^n=1:=by apply OL.ext;simpa [a] using hx
  have he:=geom_sum_mul a n
  rw [hm,sub_self] at he
  rcases mul_eq_zero.mp he with h0 | h1
  · have hh:(n:kL p)=0:=by simpa [ha] using congrArg (red p) h0
    exact (hn ((CharP.cast_eq_zero_iff _ (p:ℕ) _).mp hh)).elim
  · simpa [a] using congrArg (algebraMap (OL p) (QL p)) (sub_eq_zero.mp h1)
lemma eq_root {x y:QL p} (hx:x^n=1) (hy:y^n=1) (hn:¬(p:ℕ) ∣ n)
    (h:small p x=small p y):x=y:=by
  have hn':n≠0:=by rintro rfl;exact hn (dvd_zero _)
  have uy:=norm_of_root p hn' hy
  have y0:y≠0:=by intro e;simp [e] at uy
  rw [← div_eq_one_iff_eq y0,div_eq_mul_inv]
  refine root_small_one p (by rw [mul_pow,hx,inv_pow,hy];simp) hn ?_
  rw [small_mul p (norm_of_root p hn' hx).le (by simp [uy]),small_inv,h,
    mul_inv_cancel₀ ((small_ne_zero p).mpr uy)]
lemma primitive_small {x:QL p} (hx:IsPrimitiveRoot x n) (hn:¬(p:ℕ) ∣ n) :
    IsPrimitiveRoot (small p x) n where
  pow_eq_one:=by rw [← small_pow,hx.pow_eq_one,small_one]
  dvd_of_pow_eq_one i hi:=hx.dvd_of_pow_eq_one i (root_small_one p
    (by rw [pow_right_comm,hx.pow_eq_one,one_pow]) hn (by rwa [small_pow]))
lemma inertia_root {g:GLoc p} (hg:g∈inertia p) {x:QL p}
    (hx:x^n=1) (hn:¬(p:ℕ) ∣ n):g x=x :=
  eq_root p (by rw [← map_pow,hx,map_one]) hx hn (small_inertia p hg x)
lemma Froben.root_action {p:Nat.Primes} {f:GLoc p} (hf:Froben p f)
    {x:QL p} (hx:x^n=1) (hn:¬(p:ℕ) ∣ n):f x=x^(p:ℕ) :=
  eq_root p (by rw [← map_pow,hx,map_one])
    (by rw [pow_right_comm,hx,one_pow]) hn (by rw [hf.small_action,small_pow])
lemma lift_root {a:kL p} (ha:a^n=1) (hn:¬(p:ℕ) ∣ n) :
    ∃ x,small p x=a∧x^n=1:=by
  have:NeZero n:=⟨by rintro rfl;exact hn (dvd_zero _)⟩
  have hz:=via_primitive p (NeZero.ne n)
  obtain ⟨i,_,rfl⟩:=(primitive_small p hz hn).eq_pow_of_pow_eq_one ha
  exact ⟨via p (zeta n)^i,small_pow .., by rw [pow_right_comm,hz.pow_eq_one,one_pow]⟩
end roots
section gal
variable (K:Type*) {L:Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
lemma finite_gal_range (x:L):(Set.range fun g:Gal(L/K)=>g x).Finite:=by
  let:TopologicalSpace L:=⊥
  let:DiscreteTopology L:=⟨rfl⟩
  exact (isCompact_range (locally_eval K x).continuous).finite_of_discrete
lemma gal_period (g:Gal(L/K)) (x:L):∃ d:ℕ,0<d∧(g^d) x=x:=by
  have:=(finite_gal_range K x).to_subtype
  obtain ⟨a,b,ne,e⟩:=Finite.exists_ne_map_eq_of_infinite
    (fun i:ℕ=>Set.rangeFactorization (fun g:Gal(L/K)=>g x) (g^i))
  replace e:(g^a) x=(g^b) x:=congrArg Subtype.val e
  wlog h:a<b generalizing a b
  · exact this b a (Ne.symm ne) e.symm (by omega)
  refine ⟨b-a,by omega,(g^a).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add,Nat.add_sub_of_le h.le,e]
lemma whole_of_fixed (H:Subgroup Gal(L/K)) (hc:IsClosed (H:Set Gal(L/K)))
    (h:∀ x:L,(∀ g∈H,g x=x) → ∃ k,algebraMap K L k=x):H = ⊤ := by
  have e:=InfiniteGalois.fixingSubgroup_fixedField (⟨H,hc⟩:ClosedSubgroup Gal(L/K))
  change (IntermediateField.fixedField H).fixingSubgroup=H at e
  have hf:IntermediateField.fixedField H = ⊥ :=
    bot_unique fun x hx=>IntermediateField.mem_bot.mpr (h x ((IntermediateField.mem_fixedField_iff _ _).mp hx))
  rw [hf,IntermediateField.fixingSubgroup_bot] at e
  exact e.symm
end gal
lemma drift_pow (n:ℕ) (x:kL p):(drift p^n) x=x^(p:ℕ)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ',AlgEquiv.mul_apply,ih,drift_apply,pow_succ (p:ℕ),pow_mul]
lemma tame_degree {d:ℕ} (hd:0<d):¬(p:ℕ) ∣ (p:ℕ)^d - 1:=by
  intro h
  have hpos:1<(p:ℕ)^d:=one_lt_pow₀ p.2.one_lt hd.ne'
  have:=Nat.dvd_sub (dvd_pow_self _ hd.ne') h
  rw [Nat.sub_sub_self hpos.le] at this
  exact p.2.not_dvd_one this
lemma residue_torsion {a:kL p} (ha:a≠0):∃ n:ℕ, ¬(p:ℕ) ∣ n∧a^n=1:=by
  obtain ⟨d,hd,e⟩:=gal_period _ (drift p) a
  rw [drift_pow] at e
  refine ⟨_,tame_degree p hd,mul_right_cancel₀ ha ?_⟩
  have hpos:1<(p:ℕ)^d:=one_lt_pow₀ p.2.one_lt hd.ne'
  rw [← pow_succ,Nat.sub_add_cancel hpos.le,e,one_mul]
lemma gloc_fixed {x:QL p} (h:∀ g:GLoc p,g x=x) :
    ∃ y,algebraMap ℚ_[p] (QL p) y=x :=
  IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed x).mpr h)
lemma gloc_fixed_int {x:QL p} (h:∀ g:GLoc p,g x=x) (hx : ‖x‖ ≤ 1) :
    ∃ y,algebraMap ℤ_[p] (QL p) y=x:=by
  obtain ⟨y,rfl⟩:=gloc_fixed p h
  rw [norm_ratQL] at hx
  exact ⟨⟨y,hx⟩,IsScalarTower.algebraMap_apply _ ℚ_[p] _ _⟩
lemma surjective_air:Surjective (air p):=by
  rw [← MonoidHom.range_eq_top]
  refine whole_of_fixed _ _ (isCompact_range (continuous_air p)).isClosed ?_
  intro a h
  obtain rfl | ha:=eq_or_ne a 0
  · exact ⟨0,map_zero _⟩
  obtain ⟨n,hn,he⟩:=residue_torsion p ha
  obtain ⟨x,rfl,hx⟩:=lift_root p he hn
  have hx' : ‖x‖ = 1:=(small_ne_zero p).mp ha
  obtain ⟨y,rfl⟩:=gloc_fixed_int p (fun g=>eq_root p (by rw [← map_pow,hx,map_one]) hx hn
    (by rw [← air_small];exact h _ ⟨g,rfl⟩)) hx'.le
  exact ⟨_,(small_int p y).symm⟩
lemma exists_froben:∃ f,Froben p f:=by
  obtain ⟨f,h⟩:=surjective_air p (drift p)
  exact ⟨f,(air_eq_drift p).mp h⟩
lemma drift_generates (H:Subgroup Gal(kL p/ZMod p))
    (hc:IsClosed (H:Set Gal(kL p/ZMod p))) (hf:drift p∈H):H = ⊤ := by
  refine whole_of_fixed _ _ hc ?_
  intro a h
  have ha:a∈(⊥ : Subfield (kL p)) :=
    (Subfield.mem_bot_iff_pow_eq_self _ p).mpr ((drift_apply p _).symm.trans (h _ hf))
  exact (show (⊥ : Subfield (kL p))≤(algebraMap (ZMod p) (kL p)).fieldRange from bot_le) ha
lemma Froben.generates {p:Nat.Primes} {f:GLoc p} (hf:Froben p f) (H:Subgroup (GLoc p))
    (hc:IsClosed (H:Set (GLoc p))) (hi:inertia p≤H) (h:f∈H):H = ⊤ := by
  have hall:=drift_generates p (H.map (air p)) (hc.isCompact.image (continuous_air p)).isClosed
    ⟨f,h,(air_eq_drift p).mpr hf⟩
  apply top_unique
  intro g _
  obtain ⟨v,hv,e⟩:=show air p g∈H.map (air p) by rw [hall];trivial
  have hgv:g*v⁻¹∈inertia p:=(air_eq_one p).mp (by rw [map_mul,map_inv,e,mul_inv_cancel])
  simpa using H.mul_mem (hi hgv) hv
lemma Froben.fixed {p:Nat.Primes} {f:GLoc p} (hf:Froben p f) {x:QL p}
    (hi:∀ g∈inertia p,g x=x) (h:f x=x) :
    ∃ y,algebraMap ℚ_[p] (QL p) y=x:=by
  have he:=hf.generates (MulAction.stabilizer (GLoc p) x)
    (isClosed_eq (locally_eval _ x).continuous continuous_const) (fun g hg=>hi g hg) h
  exact gloc_fixed p fun g=>show g∈MulAction.stabilizer (GLoc p) x by rw [he];trivial
end North
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology
variable (p:Nat.Primes)
variable {p}
open IsUltrametricDist
def chill (f:GLoc p) (d:ℕ) (x:QL p):QL p :=
  ∑ i∈Finset.range d,(f^i) x
lemma norm_chill (f:GLoc p) (d:ℕ) (x:QL p) : ‖chill f d x‖ ≤ ‖x‖ := by
  exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _=>(norm_gloc _ x).le
variable {f:GLoc p} {d:ℕ} {x:QL p}
lemma inertia_fixed_map (h:∀ g∈inertia p,g x=x) (k:GLoc p) :
    ∀ g∈inertia p,g (k x)=k x:=by
  intro g hg
  simpa using congrArg k (h _ (Subgroup.Normal.conj_mem' inferInstance g hg k))
lemma Froben.chill_mem (hf:Froben p f) (hi:∀ g∈inertia p,g x=x) (h:(f^d) x=x) :
    ∃ y,algebraMap ℚ_[p] (QL p) y=chill f d x:=by
  apply hf.fixed
  · intro g hg
    rw [chill,map_sum]
    exact Finset.sum_congr rfl fun _ _=>inertia_fixed_map hi _ g hg
  rw [chill,map_sum]
  simpa only [pow_zero,AlgEquiv.one_apply,add_left_inj,AlgEquiv.mul_apply,Finset.sum_range_succ,h,pow_succ'] using
    (Finset.sum_range_succ' (fun i:ℕ=>(f^i) x) d).symm
lemma chill_resolve (hd:0<d) {n:ℕ} {z:QL p}
    (hz:z^n=1) (hz':z≠0)
    (hm:∀ i<d,i≠0→(f^i) z≠z) (x:QL p) :
    ∑ j∈Finset.range n,chill f d (x*z^j)*z⁻¹^j=x*n:=by
  simp only [chill,Finset.sum_mul,map_mul,map_pow,mul_assoc, ← mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
  · simp [hz']
  · intro i hi hi'
    have he:(f^i) z*z⁻¹≠1:=by
      rw [← div_eq_mul_inv,Ne,div_eq_one_iff_eq hz'];exact hm _ (Finset.mem_range.mp hi) hi'
    rw [geom_sum_eq he,mul_pow, ← map_pow,inv_pow,hz,map_one,inv_one,one_mul,
      sub_self,zero_div,mul_zero]
lemma Froben.root_iter (hf:Froben p f) {n:ℕ} (hx:x^n=1) (hn:¬(p:ℕ) ∣ n) (i:ℕ) :
    (f^i) x=x^(p:ℕ)^i:=by
  induction i with
  | zero=>simp
  | succ i ih =>
    rw [pow_succ,AlgEquiv.mul_apply,hf.root_action hx hn,map_pow,ih,
      pow_succ,pow_mul]
lemma Froben.cycle (hf:Froben p f) (hd:0<d) (hx:IsPrimitiveRoot x ((p:ℕ)^d - 1)) :
    (f^d) x=x ∧ ∀ i<d,i≠0→(f^i) x≠x:=by
  have hgt (i:ℕ) (hi:i≠0):1<(p:ℕ)^i:=one_lt_pow₀ p.2.one_lt hi
  constructor
  · rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)]
    nth_rw 1 [← Nat.sub_add_cancel (hgt d hd.ne').le]
    rw [pow_succ,hx.pow_eq_one,one_mul]
  intro i hi hi' h
  rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)] at h
  have h₁:=pow_lt_pow_right₀ p.2.one_lt hi
  have h₂:=hgt i hi'
  exact (by omega:¬ (p:ℕ)^d - 1≤(p:ℕ)^i - 1)
    (Nat.le_of_dvd (by omega) (hx.dvd_of_pow_eq_one _ (by
      apply mul_right_cancel₀ (hx.ne_zero (by omega))
      rw [← pow_succ,Nat.sub_add_cancel h₂.le,h,one_mul])))
lemma norm_nat_unit (p:Nat.Primes) {n:ℕ} (hn:¬(p:ℕ) ∣ n) : ‖(n:QL p)‖ = 1:=by
  rw [← small_ne_zero,small_natCast]
  exact mt (CharP.cast_eq_zero_iff _ (p:ℕ) _).mp hn
lemma unram_norm (h:∀ g∈inertia p,g x=x):∃ y:ℚ_[p], ‖x‖ = ‖y‖ := by
  obtain ⟨f,hf⟩:=exists_froben p
  obtain ⟨d,hd,e⟩:=gal_period _ f x
  let n:=(p:ℕ)^d - 1
  have ht:¬(p:ℕ) ∣ n:=tame_degree p hd
  have hn:n≠0:=mt (fun e=>e.symm ▸ dvd_zero _) ht
  let z:=via p (zeta n)
  have hz:IsPrimitiveRoot z n:=via_primitive p hn
  obtain ⟨hp,hm⟩:=hf.cycle hd hz
  have hz1:=norm_of_root p hn hz.pow_eq_one
  obtain ⟨j,_,hj⟩:=exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hn) (fun j=>chill f d (x*z^j)*z⁻¹^j)
  rw [chill_resolve hd hz.pow_eq_one (hz.ne_zero hn) hm,norm_mul,norm_nat_unit p ht,mul_one,
    norm_mul,norm_pow,norm_inv,hz1,inv_one,one_pow,mul_one] at hj
  have hi:∀ g∈inertia p,g (x*z^j)=x*z^j:=by
    intro g hg
    rw [map_mul,map_pow,h g hg,inertia_root p hg hz.pow_eq_one ht]
  obtain ⟨y,hy⟩:=hf.chill_mem hi (d:=d) (by rw [map_mul,map_pow,e,hp])
  refine ⟨y, ?_⟩
  rw [← norm_ratQL p,hy]
  exact le_antisymm hj ((norm_chill ..).trans (by simp [hz1]))
lemma norm_p_pos (p:Nat.Primes):0 < ‖((p:ℕ):QL p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)
lemma unram_zpow (hx:x≠0) (h:∀ g∈inertia p,g x=x) :
    ∃ n:ℤ, ‖x‖ = ‖((p:ℕ):QL p)‖ ^ n:=by
  obtain ⟨y,hy⟩:=unram_norm h
  have hy0:y≠0:=norm_pos_iff.mp (hy ▸ norm_pos_iff.mpr hx)
  exact ⟨y.valuation,by rw [hy,Padic.norm_eq_zpow_neg_valuation hy0,zpow_neg,norm_p,inv_zpow]⟩
lemma unram_bound (h:∀ g∈inertia p,g x=x) (hx : ‖x‖ < 1) :
    ‖x‖ ≤ ‖((p:ℕ):QL p)‖ := by
  obtain rfl | h0:=eq_or_ne x 0
  · simp
  obtain ⟨n,hn⟩:=unram_zpow h0 h
  have ha:=zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)
  have:0<n:=by
    by_contra! hn'
    apply hx.not_ge
    simpa [hn] using ha.antitone hn'
  simpa [hn] using ha.antitone (show 1≤n by omega)
lemma finite_orbit (H:Subgroup (GLoc p)) (x:QL p) :
    (Set.range fun g:H=>(g:GLoc p) x).Finite :=
  (finite_gal_range ℚ_[p] x).subset (Set.range_subset_iff.mpr fun _=>⟨_,rfl⟩)
lemma unram_orbit_norm (hx:x≠0) :
    ∃ n:ℤ, ‖x‖ ^ (Set.range fun g:inertia p=>(g:GLoc p) x).ncard = ‖((p:ℕ):QL p)‖ ^ n:=by
  classical
  let hs:=finite_orbit (inertia p) x
  let s:=hs.toFinset
  let y := ∏ z∈s,z
  have normz (z) (hz:z∈s) : ‖z‖ = ‖x‖ := by
    obtain ⟨g,rfl⟩:=hs.mem_toFinset.mp hz
    exact norm_gloc _ _
  have hy : ‖y‖ = ‖x‖ ^ s.card:=by
    rw [show y = ∏ z∈s,z from rfl,norm_prod,Finset.prod_congr rfl normz,Finset.prod_const]
  have hy0:y≠0:=norm_pos_iff.mp (by rw [hy];exact pow_pos (norm_pos_iff.mpr hx) _)
  rw [Set.ncard_eq_toFinset_card _ hs, ← hy]
  apply unram_zpow hy0
  intro g hg
  dsimp [y]
  rw [map_prod]
  refine Finset.prod_bijective g g.bijective (fun z => ?_) (fun _ _=>rfl)
  rw [hs.mem_toFinset,hs.mem_toFinset]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨g*a,Subgroup.mul_mem _ hg a.2⟩,rfl⟩
  rintro ⟨a,ha⟩
  change (a:GLoc p) x=g z at ha
  exact ⟨⟨g⁻¹*a,Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) a.2⟩,
    show g⁻¹ ((a:GLoc p) x)=z by rw [ha];simp⟩
lemma norm_rational (hx:x≠0) :
    ∃ (d:ℕ) (m:ℤ),0<d ∧ ‖x‖^d = ‖((p:ℕ):QL p)‖^m:=by
  obtain ⟨m,hm⟩:=unram_orbit_norm hx
  exact ⟨_,m,(Set.range_nonempty _).ncard_pos (finite_orbit _ _),hm⟩
lemma orbit_lower {d:ℕ} (hx : ‖x‖^d = ‖((p:ℕ):QL p)‖) :
    d≤(Set.range fun g:inertia p=>(g:GLoc p) x).ncard:=by
  obtain rfl | hd:=eq_or_ne d 0
  · exact Nat.zero_le _
  have h0:x≠0:=by
    intro e
    rw [e,norm_zero,zero_pow hd] at hx
    exact (norm_p_pos p).ne hx
  obtain ⟨m,hm⟩:=unram_orbit_norm h0
  let c:=(Set.range fun g:inertia p=>(g:GLoc p) x).ncard
  have hc:(c:ℤ)=m*d:=by
    apply (zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective
    dsimp only
    rw [zpow_mul,zpow_natCast,zpow_natCast, ← hm,pow_right_comm,hx]
  apply Nat.le_of_dvd ((Set.range_nonempty _).ncard_pos (finite_orbit _ _))
  exact_mod_cast show (d:ℤ) ∣ c from hc ▸ dvd_mul_left _ _
end North
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical
variable {K:Type} [Field K] [NumberField K]
variable {x y:K}
lemma divisor_inv (x:K):divisor x⁻¹ = -divisor x:=by
  by_cases h:x=0
  · simp [h]
  rw [eq_neg_iff_add_eq_zero, ← divisor_mul (inv_ne_zero h) h,inv_mul_cancel₀ h,divisor_one]
lemma divisor_div (hx:x≠0) (hy:y≠0) :
    divisor (x/y)=divisor x - divisor y:=by
  rw [div_eq_mul_inv,divisor_mul hx (inv_ne_zero hy),divisor_inv,sub_eq_add_neg]
lemma divisor_pow (x:K) (n:ℕ):divisor (x^n)=n•divisor x:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    by_cases h:x=0
    · simp [h]
    rw [pow_succ,divisor_mul (pow_ne_zero _ h) h,ih,succ_nsmul]
lemma divisor_zpow (x:K) (n:ℤ):divisor (x^n)=n•divisor x:=by
  cases n with
  | ofNat n=>simp [divisor_pow]
  | negSucc n=>simp [divisor_pow,divisor_inv]
@[simp] lemma divisor_neg (x:K):divisor (-x)=divisor x:=by
  ext v
  have h:=congrArg (fun I:D K↦I v)
    (congrArg divisor (neg_sq x))
  simp only [divisor_pow,Finsupp.smul_apply] at h
  simpa [nsmul_eq_mul] using h
namespace V
def Halo (v:V K) (n:ℤ) (x:K):Prop :=
  x≠0→n≤divisor x v
def At (v:V K) (n:ℤ) (x:K):Prop :=
  x≠0∧divisor x v=n
variable {v:V K} {m n:ℤ}
@[simp] lemma zero_halo (v:V K) (n:ℤ):v.Halo n 0:=fun ne↦(ne rfl).elim
lemma self_halo (v:V K) (x:K):v.Halo (divisor x v) x:=fun _↦le_rfl
lemma Halo.mono (hx:v.Halo n x) (h:m≤n):v.Halo m x:=fun ne↦h.trans (hx ne)
lemma At.halo (hx:v.At n x):v.Halo n x:=hx.2 ▸ v.self_halo x
lemma lat {I:D K}:x∈I.lat ↔ ∀ v:V K,v.Halo (I v) x:=by
  by_cases h:x=0
  · simp [h]
  rw [lat_iff h]
  exact ⟨fun h v _↦h v,fun hx v↦hx v h⟩
lemma Halo.add (hx:v.Halo n x) (hy:v.Halo n y):v.Halo n (x+y):=by
  by_cases h:x=0
  · simpa [h]
  by_cases h':y=0
  · simpa [h']
  have:x+y∈D.lat (divisor x⊓divisor y):=add_mem ((lat_iff h).mpr inf_le_left) ((lat_iff h').mpr inf_le_right)
  exact (lat.mp this v).mono (le_min (hx h) (hy h'))
lemma Halo.neg (hx:v.Halo n x):v.Halo n (-x):=by simpa [Halo]
lemma Halo.sub (hx:v.Halo n x) (hy:v.Halo n y):v.Halo n (x-y):=by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma Halo.mul (hx:v.Halo m x) (hy:v.Halo n y):v.Halo (m+n) (x*y):=by
  intro h
  obtain ⟨nx,ny⟩:=mul_ne_zero_iff.mp h
  rw [divisor_mul nx ny]
  exact add_le_add (hx nx) (hy ny)
lemma At.mul (hx:v.At m x) (hy:v.At n y):v.At (m+n) (x*y) :=
  ⟨mul_ne_zero hx.1 hy.1,by rw [divisor_mul hx.1 hy.1,Finsupp.add_apply,hx.2,hy.2]⟩
lemma At.inv (hx:v.At m x):v.At (-m) x⁻¹ :=
  ⟨inv_ne_zero hx.1,by rw [divisor_inv,Finsupp.neg_apply,hx.2]⟩
lemma At.div (hx:v.At m x) (hy:v.At n y):v.At (m-n) (x/y):=by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul hy.inv
lemma Halo.div (hx:v.Halo m x) (hy:v.At n y):v.Halo (m-n) (x/y):=by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul hy.inv.halo
lemma one_at (v:V K):v.At 0 1:=⟨one_ne_zero,by simp⟩
lemma Halo.at_iff (hx:v.Halo m x):v.At m x ↔ ¬ v.Halo (m+1) x:=by
  simp only [Halo,At,not_forall,not_le,Int.lt_add_one_iff,exists_prop]
  exact ⟨fun h↦⟨h.1,h.2.le⟩,fun h↦⟨h.1,h.2.antisymm (hx h.1)⟩⟩
lemma At.close (hx:v.At m x) (hy:v.Halo n (y-x)) (h:m<n):v.At m y:=by
  have:v.Halo m y:=by simpa using (hy.mono h.le).add hx.halo
  rw [this.at_iff]
  refine fun h'↦hx.halo.at_iff.mp hx ?_
  simpa using h'.sub (hy.mono h)
lemma exists_at (v:V K) (m:ℤ):∃ x,v.At m x:=by
  let i (n:ℤ):D K:=Finsupp.single v n
  have:¬ (i m).lat≤(i (m+1)).lat:=by
    rw [D.lat_le]
    intro h
    simpa [i] using h v
  obtain ⟨x,hx,ne⟩:=Set.not_subset.mp this
  have h:=lat.mp hx
  have:v.Halo m x:=by simpa [i] using h v
  refine ⟨x,this.at_iff.mpr fun h'↦ne (lat.mpr fun w ↦ ?_)⟩
  by_cases he:v=w
  · subst w;simpa [i]
  · simpa [i,he] using h w
end V
namespace D
lemma mul_lat {I J:D K} (hx:x∈I.lat) (hy:y∈J.lat) :
    x*y∈lat (I+J) :=
  V.lat.mpr fun v↦(V.lat.mp hx v).mul (V.lat.mp hy v)
lemma exists_ne (I:D K):∃ x∈I.lat,x≠0:=by
  by_contra! h
  exact I.fi.ne_zero (bot_unique fun _ hx↦by rw [h _ hx];exact FractionalIdeal.zero_mem _)
open scoped nonZeroDivisors in
lemma split {I J:D K} (hx:x∈lat (I⊓J)):∃ y∈I.lat, ∃ z∈J.lat,y+z=x:=by
  have hne:I.fi.val⊔J.fi.val≠0:=fun h↦I.fi.ne_zero
    (bot_unique (le_sup_left.trans (le_of_eq h)))
  let U:FI K:=Units.mk0 _ hne
  have le:U.fac≤I⊓J:=le_inf
    (by rw [← fi_le,fi_fac];exact (le_sup_left (α:=FractionalIdeal (𝓞 K)⁰ K)))
    (by rw [← fi_le,fi_fac];exact (le_sup_right (α:=FractionalIdeal (𝓞 K)⁰ K)))
  have h:=lat_le.mpr le hx
  rw [lat,fi_fac] at h
  exact (Submodule.mem_sup (p:=(I.fi.val:Submodule (𝓞 K) K))
    (p':=(J.fi.val:Submodule (𝓞 K) K))).mp h
end D
private lemma singleApprox (I:D K) (v:V K) (x:K) :
    ∃ z,v.Halo (I v) (z-x) ∧ ∀ w:V K,w≠v→w.Halo (I w) z:=by
  let A:=I.update v (divisor x v)
  let B:=(divisor x).update v (I v)
  have:x∈D.lat (A⊓B):=V.lat.mpr fun w↦(w.self_halo x).mono (by
    by_cases h:w=v <;> simp [A,B,h])
  obtain ⟨z,hz,y,hy,e⟩:=D.split this
  refine ⟨z, ?_,fun w h↦by simpa [A,h] using V.lat.mp hz w⟩
  rw [show z-x = -y by rw [← e];abel]
  simpa [B] using (V.lat.mp hy v).neg
lemma approxD (I:D K) (t:Finset (V K)) (a:V K→K) :
    ∃ x:Kˣ,(∀ v∈t,v.Halo (I v) ((x:K)-a v)) ∧
      ∀ v:V K,v∉t→v.Halo (I v) x:=by
  have aux:∃ x:K,(∀ v∈t,v.Halo (I v) (x-a v)) ∧
      ∀ v:V K,v∉t→v.Halo (I v) x:=by
    induction t using Finset.induction_on with
    | empty=>exact ⟨0,by simp⟩
    | insert v t hv ih =>
      obtain ⟨x,hx,hx'⟩:=ih
      obtain ⟨y,hy,hy'⟩:=singleApprox I v (a v)
      refine ⟨x+y,fun w hw ↦ ?_,fun w hw ↦ ?_⟩
      · rcases Finset.mem_insert.mp hw with rfl|h
        · rw [add_sub_assoc]
          exact (hx' w hv).add hy
        · rw [add_comm,add_sub_assoc]
          exact (hy' w (by rintro rfl;contradiction)).add (hx w h)
      · simp only [Finset.mem_insert,not_or] at hw
        exact (hx' w hw.2).add (hy' w hw.1)
  obtain ⟨x,hx,hx'⟩:=aux
  by_cases h:x=0
  · subst x
    obtain ⟨y,hy,ne⟩:=I.exists_ne
    refine ⟨Units.mk0 y ne,fun v hv ↦ ?_,fun v _↦V.lat.mp hy v⟩
    simpa [sub_eq_add_neg] using (V.lat.mp hy v).add (hx v hv)
  exact ⟨Units.mk0 x h,hx,hx'⟩
section
omit [NumberField K]
def D.fill (I:D K) (t:Finset (V K)) (m:V K→ℤ):D K :=
  Finsupp.ofSupportFinite (fun v↦if v∈t then m v else I v)
    ((t ∪ I.support).finite_toSet.subset (by intro v;simp;split <;> simp_all))
lemma D.fill_apply (I:D K) (t:Finset (V K)) (m:V K→ℤ) (v:V K) :
    I.fill t m v=if v∈t then m v else I v:=rfl
end
lemma approximate (I:D K) (t:Finset (V K)) (a:V K→K) (m:V K→ℤ) :
    ∃ x:Kˣ,(∀ v∈t,v.Halo (m v) ((x:K)-a v)) ∧
      ∀ v∉t,I v≤divisor (x:K) v:=by
  obtain ⟨x,h,h'⟩:=approxD (I.fill t m) t a
  exact ⟨x,fun v hv↦by simpa [D.fill_apply,hv] using h v hv,
    fun v hv↦by simpa [D.fill_apply,hv] using h' v hv x.ne_zero⟩
lemma hit (I:D K) (t:Finset (V K)) :
    ∃ x:Kˣ,I≤divisor (x:K) ∧ ∀ v∈t,divisor (x:K) v=I v:=by
  choose a ha using (fun v:V K↦v.exists_at (I v))
  obtain ⟨x,h,h'⟩:=approximate I t a (fun v↦I v+1)
  have e:=fun v hv↦((ha v).close (h v hv) (by simp)).2
  refine ⟨x,fun v ↦ ?_,e⟩
  by_cases hv:v∈t
  · exact (e v hv).ge
  exact h' v hv
end Seed
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology
variable (p:Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K:Type} [Field K] [NumberField K]
lemma ord_p (v:V K):v.ord (v.p:ℕ)=v.e:=by
  have he:(v.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 K)) =
      Ideal.span {((v.p:ℕ):𝓞 K)}:=by
    rw [v.under_eq,Ideal.map_span,Set.image_singleton,map_natCast]
  have hi:Ideal.span {((v.p:ℕ):𝓞 K)} ≠ ⊥ := by simp [v.p.2.ne_zero]
  rw [v.ord_count (Nat.cast_ne_zero.mpr v.p.2.ne_zero),V.e,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ) v.asIdeal
      (by rwa [he]),he,
    ← map_natCast (algebraMap (𝓞 K) K), ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v hi]
  have h:=congrArg Ideal.absNorm (v.maxPowDividing_eq_pow_multiplicity hi)
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing,map_pow,map_pow] at h
  exact congrArg _ ((pow_right_strictMono₀ v.one_lt_q).injective h)
abbrev here (a:Emb K):K →+* QL p:=(via p).comp a.hom
section
omit [NumberField K]
lemma bound_here (a:Emb K) (x:𝓞 K) : ‖here p a x‖ ≤ 1 :=
  (integral_iff p _).mp (IsIntegral.tower_top
    ((isIntegral_algHom_iff (here p a).toIntAlgHom (here p a).injective).mpr x.2))
def spot (a:Emb K):𝓞 K →+* kL p :=
  (red p).comp (OL.restrict p ((here p a).comp (algebraMap _ K)) (bound_here p a))
lemma spot_eq (a:Emb K) (x:𝓞 K):spot p a x=small p (here p a x):=by
  unfold spot
  rw [RingHom.comp_apply, ← small_coe,OL.coe_restrict];rfl
lemma here_smul (a:Emb K) (g:GLoc p) (x:K) :
    here p (loc p g•a) x=g (here p a x):=via_loc p g _
lemma spot_smul (a:Emb K) (g:GLoc p) (x:𝓞 K) :
    spot p (loc p g•a) x=air p g (spot p a x):=by
  rw [spot_eq,spot_eq,here_smul,air_small]
end
omit [NumberField K] in
private lemma p_mem (a:Emb K):((p:ℕ):𝓞 K)∈RingHom.ker (spot p a):=by
  rw [RingHom.mem_ker,map_natCast,CharP.cast_eq_zero]
def label (a:Emb K):V K :=
  ⟨RingHom.ker (spot p a),RingHom.ker_isPrime _,by
    intro h
    have:=p_mem p a
    rw [h,Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.mpr p.2.ne_zero this⟩
lemma label_ideal (a:Emb K):(label p a).asIdeal=RingHom.ker (spot p a):=by rfl
lemma label_smul (a:Emb K) (g:GLoc p):label p (loc p g•a)=label p a:=by
  ext x
  rw [label_ideal,label_ideal,RingHom.mem_ker,RingHom.mem_ker,spot_smul,map_eq_zero]
lemma prime_label (a:Emb K):(label p a).p=p :=
  Subtype.ext (((Nat.dvd_prime p.2).mp (((label p a).mem_asIdeal_natCast _).mp
    (p_mem p a))).resolve_left (label p a).p.2.ne_one)
lemma unit_integral (a:Emb K) {x:K} (hx:x≠0)
    (hi:0≤divisor x) (h:divisor x (label p a)=0) : ‖here p a x‖ = 1:=by
  obtain ⟨z,rfl⟩:=lat_zero.mp ((lat_iff hx).mpr hi)
  rw [← small_ne_zero, ← spot_eq,Ne, ← RingHom.mem_ker, ← label_ideal,V.mem_iff _ hx]
  exact not_lt.mpr h.le
lemma unit (a:Emb K) {x:K} (hx:x≠0) (h:(label p a).ord x=0) :
    ‖here p a x‖ = 1:=by
  change divisor x (label p a)=0 at h
  obtain ⟨y,hy,e⟩:=hit (0 ⊔ -divisor x) {label p a}
  have e0:divisor (y:K) (label p a)=0:=by
    simp [e _ (Finset.mem_singleton_self _),h]
  have wy:=unit_integral p a y.ne_zero (le_sup_left.trans hy) e0
  have wx : ‖here p a (x*y)‖ = 1:=by
    apply unit_integral p a (mul_ne_zero hx y.ne_zero) <;> rw [divisor_mul hx y.ne_zero]
    · exact neg_le_iff_add_nonneg'.mp (le_sup_right.trans hy)
    · simp [e0,h]
  rwa [map_mul,norm_mul,wy,mul_one] at wx
lemma norm_pow_p (a:Emb K) {x:K} (hx:x≠0) :
    ‖here p a x‖ ^ (label p a).e =
      ‖((p:ℕ):QL p)‖ ^ (label p a).ord x:=by
  let v:=label p a
  have he:divisor ((p:ℕ):K) v=v.e:=by
    have:=ord_p (label p a)
    rw [prime_label] at this
    exact this
  have h₁:=pow_ne_zero v.e hx
  have h₂:=zpow_ne_zero (v.ord x) (show ((p:ℕ):K)≠0 from Nat.cast_ne_zero.mpr p.2.ne_zero)
  have u:=unit p a (div_ne_zero h₁ h₂) (by
    change divisor _ v=0
    rw [divisor_div h₁ h₂,divisor_pow,divisor_zpow]
    simp [he,V.ord,mul_comm])
  rw [map_div₀,map_pow,map_zpow₀,map_natCast,norm_div,norm_pow,norm_zpow] at u
  exact (div_eq_one_iff_eq (zpow_ne_zero _ (norm_p_pos p).ne')).mp u
end Neck
end North
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical
variable {K:Type} [Field K] [NumberField K]
namespace D
open scoped nonZeroDivisors
def norm (I:D K):ℚ:=FractionalIdeal.absNorm I.fi.val
lemma norm_pos (I:D K):0<I.norm :=
  lt_of_le_of_ne' (FractionalIdeal.absNorm_nonneg _)
    (fun h↦I.fi.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h))
lemma norm_ne (I:D K):I.norm≠0:=I.norm_pos.ne'
@[simp] lemma norm_zero:(0:D K).norm=1:=by simp [D.norm]
lemma norm_add (I J:D K):D.norm (I+J)=I.norm*J.norm:=by
  simp [D.norm,fi_add]
lemma norm_neg (I:D K):D.norm (-I)=I.norm⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← norm_add,neg_add_cancel,norm_zero])
lemma norm_sub (I J:D K):D.norm (I-J)=I.norm/J.norm:=by
  rw [sub_eq_add_neg,norm_add,norm_neg,div_eq_mul_inv]
lemma norm_atom (v:V K):v.atom.norm=v.q:=by
  rw [D.norm,fi_atom]
  exact FractionalIdeal.coeIdeal_absNorm ..
lemma norm_divisor (x:Kˣ) :
    (divisor (x:K)).norm = |Algebra.norm ℚ (x:K)| := by
  rw [D.norm,fi_divisor]
  exact FractionalIdeal.absNorm_span_singleton ..
lemma rel_base {I:D K} (hI:0≤I) :
    (I.lat.relIndex (lat 0):ℚ)=I.norm:=by
  let f:=(algebraMap (𝓞 K) K).toAddMonoidHom
  obtain ⟨P,h⟩:=FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (show I.fi.val≤1 from fi_int hI)
  have hc:I.lat.comap f=P.toAddSubgroup:=by
    ext y
    change (y:K)∈I.fi.val↔y∈P
    rw [← h,FractionalIdeal.mem_coeIdeal]
    refine ⟨?_,fun h↦⟨y,h,rfl⟩⟩
    rintro ⟨z,hz,e⟩
    rwa [← Subtype.ext e]
  have hm:(0:D K).lat=AddSubgroup.map f ⊤ := by
    ext x;simp only [lat_zero,AddSubgroup.mem_map,AddSubgroup.mem_top,true_and];rfl
  rw [hm, ← AddSubgroup.relIndex_comap,hc,AddSubgroup.relIndex_top_right,
    D.norm,← h,FractionalIdeal.coeIdeal_absNorm,Ideal.absNorm_apply,
    Submodule.cardQuot_apply,AddSubgroup.index_eq_card]
  congr 1
lemma scale (I:D K) (x:Kˣ) :
    I.lat.map (AddMonoidHom.mulLeft (x:K))=lat (divisor (x:K)+I):=by
  ext y
  refine ⟨?_,fun h ↦ ?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact mul_lat ((lat_iff x.ne_zero).mpr le_rfl) hz
  have:=mul_lat ((lat_iff (inv_ne_zero x.ne_zero)).mpr le_rfl) h
  rw [divisor_inv,neg_add_cancel_left] at this
  exact ⟨_,this,mul_inv_cancel_left₀ x.ne_zero y⟩
lemma rel_add (J:D K) {I:D K} (h:0≤I) :
    ((lat (J+I)).relIndex J.lat:ℚ)=I.norm:=by
  obtain ⟨x,hx,-⟩:=hit (-J) ∅
  rw [← AddSubgroup.relIndex_map_map_of_injective (f:=AddMonoidHom.mulLeft (x:K))
    _ _ (mul_right_injective₀ x.ne_zero),scale,scale, ← add_assoc]
  set S:=divisor (x:K)+J
  have hs:0≤S:=neg_le_iff_add_nonneg.mp hx
  apply mul_right_cancel₀ S.norm_ne
  conv=>rhs;rw [mul_comm, ← norm_add]
  rw [← rel_base hs,← Nat.cast_mul,
    AddSubgroup.relIndex_mul_relIndex _ _ _ (lat_le.mpr (le_add_of_nonneg_right h))
      (lat_le.mpr hs),rel_base (add_nonneg hs h)]
def size (I:D K):=I.lat.relIndex (lat 0)
lemma cast_size {I:D K} (h:0≤I):(I.size:ℚ)=I.norm:=rel_base h
lemma size_pos {I:D K} (h:0≤I):0<I.size :=
  Nat.cast_pos (α:=ℚ) |>.mp (by rw [cast_size h];exact I.norm_pos)
@[simp] lemma size_zero:(0:D K).size=1 :=
  Nat.cast_injective (R:=ℚ) (by rw [cast_size le_rfl,norm_zero,Nat.cast_one])
section
variable (J:D K) {F:D K}
def cellEq (h:0≤F) :
    Fin F.size ≃ (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat):=by
  have hc:Nat.card (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat)=F.size :=
    Nat.cast_injective (R:=ℚ) ((rel_add J h).trans (cast_size h).symm)
  have:=Nat.finite_of_card_ne_zero (hc.trans_ne (size_pos h).ne')
  exact (Finite.equivFinOfCardEq hc).symm
def rep (h:0≤F) (i:Fin F.size):K:=(J.cellEq h i).out.val
lemma rep_mem (h:0≤F) (i:Fin F.size):J.rep h i∈J.lat :=
  (J.cellEq h i).out.prop
lemma rep_cover (h:0≤F) {x:K} (hx:x∈J.lat) :
    ∃ i,x - J.rep h i∈lat (J+F):=by
  let y:J.lat:=⟨x,hx⟩
  obtain ⟨i,e⟩:=(J.cellEq h).surjective (y:J.lat ⧸ _)
  have H:=QuotientAddGroup.eq_iff_sub_mem.mp
    (e.symm.trans (Quotient.out_eq _).symm)
  exact ⟨i,H⟩
lemma rep_sep (h:0≤F) {i j:Fin F.size}
    (he:J.rep h i - J.rep h j∈lat (J+F)):i=j:=by
  apply (J.cellEq h).injective
  refine (Quotient.out_eq _).symm.trans (Eq.trans ?_ (Quotient.out_eq _))
  exact QuotientAddGroup.eq_iff_sub_mem.mpr he
def repEquiv (h:0≤F) :
    Fin F.size×lat (J+F) ≃ J.lat :=
  Equiv.ofBijective
    (fun p↦⟨J.rep h p.1+p.2.val,add_mem (J.rep_mem h _)
      (lat_le.mpr (le_add_of_nonneg_right h) p.2.prop)⟩)
    (by
      constructor
      · rintro ⟨i,x⟩ ⟨j,y⟩ e
        have e:J.rep h i+x.val=J.rep h j+y.val:=congrArg Subtype.val e
        have:i=j:=J.rep_sep h (by
          rw [show J.rep h i - J.rep h j=y.val-x.val by
            rw [sub_eq_sub_iff_add_eq_add,e,add_comm]]
          exact sub_mem y.prop x.prop)
        subst j
        have:=Subtype.ext (add_left_cancel e)
        rw [this]
      · intro x
        obtain ⟨i,hi⟩:=J.rep_cover h x.prop
        exact ⟨(i,⟨_,hi⟩),Subtype.ext (add_sub_cancel ..)⟩)
end
end D
end Seed
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology
variable (p:Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K:Type} [Field K] [NumberField K]
private lemma tail_unit {I:D K} (h:∀ v∈above K p,I v=0) :
    ‖(I.norm:QL p)‖ = 1:=by
  refine D.span_ind (motive:=fun J => ‖(J.norm:QL p)‖ = 1) I (by simp) ?_ ?_ ?_
  · intro J L hj hl
    rw [D.norm_add,Rat.cast_mul,norm_mul,hj,hl,mul_one]
  · intro J hj
    rw [D.norm_neg,Rat.cast_inv,norm_inv,hj,inv_one]
  · intro v hv
    have ne:¬ (p:ℕ) ∣ (v.p:ℕ):=by
      intro d
      have:p=v.p:=Subtype.ext (((Nat.dvd_prime v.p.2).mp d).resolve_left p.2.ne_one)
      exact (Finsupp.mem_support_iff.mp hv) (h v (mem_above.mpr this.symm))
    rw [D.norm_atom,Rat.cast_natCast,v.q_eq,Nat.cast_pow,norm_pow,norm_nat_unit p ne,one_pow]
private lemma norm_product (x:Kˣ) :
    ‖((divisor (x:K)).norm:QL p)‖ = ∏ a:Emb K, ‖here p a x‖ := by
  rw [D.norm_divisor]
  have abs' (q:ℚ) : ‖((|q| : ℚ):QL p)‖ = ‖(q:QL p)‖ := by
    rcases abs_choice q with h|h <;> simp [h]
  rw [abs', ← map_ratCast (via p)]
  change ‖via p (algebraMap ℚ QB (Algebra.norm ℚ (x:K)))‖ = _
  rw [Algebra.norm_eq_prod_embeddings,map_prod,norm_prod]
  exact (Fintype.prod_equiv Emb.alg _ _ (fun _=>rfl)).symm
lemma count (v:V K) (hv:v.p=p) :
    Set.ncard {a:Emb K | label p a=v}=v.e*v.f:=by
  obtain ⟨x,_,hx⟩:=hit v.atom (above K p)
  have t:=tail_unit p (I:=divisor (x:K) - v.atom)
    (fun w hw=>sub_eq_zero.mpr (hx w hw))
  rw [D.norm_sub,D.norm_atom,Rat.cast_div,Rat.cast_natCast,
    v.q_eq,hv,Nat.cast_pow,norm_div,norm_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (norm_p_pos p).ne'),norm_product] at t
  have h (a:Emb K) : ‖here p a (x:K)‖ ^ v.e =
      if label p a=v then ‖((p:ℕ):QL p)‖ else 1:=by
    have val:(label p a).ord x=_:=hx _ (mem_above.mpr (prime_label p a))
    split
    · rename_i eq
      subst v
      rw [norm_pow_p p a x.ne_zero,val,V.atom_apply,ite_eq_left rfl,zpow_one]
    · rename_i ne
      rw [unit p a x.ne_zero (by rw [val,V.atom_apply,ite_eq_right (Ne.symm ne)]),one_pow]
  have u:=congrArg (· ^ v.e) t
  rw [← Finset.prod_pow] at u
  simp only [h, ← Finset.prod_filter,Finset.prod_const, ← pow_mul] at u
  have:{a:Emb K | label p a=v}=(↑(Finset.univ.filter fun a=>label p a=v):Set (Emb K)):=by
    ext;simp
  rw [this,Set.ncard_coe_finset,mul_comm]
  exact (pow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective u
lemma count_spot (a:Emb K) :
    (Set.range (spot p a)).ncard=(p:ℕ)^(label p a).f:=by
  rw [← Nat.card_coe_set_eq]
  calc
    _=Nat.card (𝓞 K ⧸ RingHom.ker (spot p a)) :=
      (Nat.card_congr (RingHom.quotientKerEquivRange _).toEquiv).symm
    _=(label p a).q:=by rw [V.q,label_ideal,Ideal.absNorm_apply];rfl
    _=_:=by rw [V.q_eq,prime_label]
open Polynomial
lemma spot_exponent (a:Emb K) {i j:ℕ} (hi:i<(label p a).f) (hj:j<(label p a).f)
    (h:∀ z,spot p a z^(p:ℕ)^i=spot p a z^(p:ℕ)^j) :
    i=j:=by
  by_contra ne
  have lt:=pow_right_strictMono₀ p.2.one_lt
  let P:Polynomial (kL p):=X^(p:ℕ)^i - X^(p:ℕ)^j
  have pn:P≠0:=fun he=>ne (lt.injective (by
      have:=congrArg natDegree (sub_eq_zero.mp he)
      simpa using this))
  have le:(Set.range (spot p a)).ncard≤P.natDegree:=by
    have:Set.range (spot p a) ⊆ (P.roots.toFinset:Set (kL p)):=by
      rintro _ ⟨z,rfl⟩
      rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots pn]
      simp [IsRoot.def,P,h]
    refine (Set.ncard_le_ncard this).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)
  rw [count_spot] at le
  apply le.not_gt
  refine (natDegree_sub_le ..).trans_lt ?_
  rw [natDegree_X_pow,natDegree_X_pow]
  exact max_lt (lt hi) (lt hj)
private abbrev ringlet (a:Emb K):={b | ∃ g∈inertia p,loc p g•a=b}
private lemma ringlet_card (a:Emb K):(label p a).e≤(ringlet p a).ncard:=by
  obtain ⟨x,hx,hv⟩:=V.exists_at (label p a) 1
  refine (orbit_lower (p:=p) (x:=here p a x) ?_).trans ?_
  · have:(label p a).ord x=1:=hv
    rw [norm_pow_p p _ hx,this,zpow_one]
  · have sub:Set.range (fun g:inertia p=>(g:GLoc p) (here p a x)) ⊆
        (fun b=>here p b x) '' ringlet p a:=by
      rintro _ ⟨g,rfl⟩
      exact ⟨_,⟨g,g.2,rfl⟩,here_smul p a g x⟩
    exact (Set.ncard_le_ncard sub ((ringlet p a).toFinite.image _)).trans Set.ncard_image_le
private lemma wraps (a:Emb K) :
    (ringlet p a).ncard=(label p a).e ∧
    ∀ b,label p a=label p b → ∃ g,loc p g•a=b:=by
  obtain ⟨φ,hφ⟩:=exists_froben p
  let d:=(label p a).f
  let f (t:ringlet p a×Fin d):=loc p (φ^t.2.val)•t.1.val
  have act (t) (x:𝓞 K):spot p (f t) x=spot p a x^(p:ℕ)^t.2.val:=by
    rcases t with ⟨⟨_,g,hg,rfl⟩,i⟩
    change spot p (loc p (φ^i.val)•(loc p g•a)) x=_
    rw [spot_smul,spot_smul,(air_eq_one p).mpr hg,map_pow,(air_eq_drift p).mpr hφ,drift_pow]
    rfl
  have inj:Injective f:=by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have:i.val=j.val:=spot_exponent p a i.isLt j.isLt fun x =>
      (act (b,i) x).symm.trans (h.symm ▸ act (c,j) x)
    obtain rfl:=Fin.ext this
    exact Prod.ext (Subtype.ext (smul_left_cancel _ h)) rfl
  have reached (t):∃ g,loc p g•a=f t:=by
    obtain ⟨g,_,h⟩:=t.1.2
    exact ⟨φ^t.2.val*g,by rw [map_mul,mul_smul,h]⟩
  have c:(Set.range f).ncard=(ringlet p a).ncard*d:=by
    rw [Set.ncard_range_of_injective inj,Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fin]
  have all:Set.range f = {b | label p b=label p a}:=by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨t,rfl⟩
      obtain ⟨g,h⟩:=reached t
      exact Set.mem_ofPred.mpr (by rw [← h,label_smul])
    · rw [count p _ (prime_label p a),c]
      exact Nat.mul_le_mul_right _ (ringlet_card p a)
  constructor
  · rw [all,count p _ (prime_label p a)] at c
    exact Nat.eq_of_mul_eq_mul_right (label p a).f_pos c.symm
  intro b h
  obtain ⟨t,rfl⟩:=show b∈Set.range f by rw [all];exact h.symm
  exact reached t
lemma places:IsPlaceMap p (label (K:=K) p) where
  prime:=prime_label p
  norm_pow a x hx:=by
    change ‖here p a x‖ ^ _=_
    rw [norm_pow_p p a hx,norm_p,inv_zpow,zpow_neg]
  fiber a b:=⟨(wraps p a).2 b,by rintro ⟨g,rfl⟩;rw [label_smul]⟩
  count:=count p
  inertia_count a:=(wraps p a).1
lemma bridge:NFBridge where
  places _ _ _ p:=⟨_,places p⟩
  approx {K} _ _ p a y h ε he:=by
    let S:=Set.range (here p a)
    have base (x:ℚ_[p]):algebraMap ℚ_[p] (QL p) x∈closure S:=by
      refine (Padic.denseRange_ratCast p).induction_on x
        (isClosed_closure.preimage (continuous_algebraMap ℚ_[p] (QL p))) ?_
      exact fun q=>subset_closure ⟨q,by simp⟩
    let F:IntermediateField ℚ_[p] (QL p) :=
      (here p a).fieldRange.topologicalClosure.toIntermediateField base
    have hy:y∈F:=by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F,IntermediateField.mem_fixedField_iff]
      intro g hg
      refine h g (Emb.ext fun x=>(via p).injective ?_)
      change here p (loc p g•a) x=here p a x
      rw [here_smul]
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _
        (subset_closure (s:=S) ⟨x,rfl⟩)
    obtain ⟨_,⟨x,rfl⟩,hx⟩:=Metric.mem_closure_iff.mp (show y∈closure S from hy) ε he
    rw [dist_comm,dist_eq_norm] at hx
    exact ⟨x,hx⟩
end Neck
end North
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
variable {G:Scale}
namespace Cool
namespace Std
variable {k:ℕ}
variable (p:ℝ) (l:0≤p) (u:p≤1)
def mix {J:Type} (p:ℝ) (x y:FProb J):FProb J :=
  let a:=min 1 (max 0 p)
  ⟨x.toFMeasure.scale (1-a)+y.toFMeasure.scale a,by
    change max (1-a) 0*x.mass+max a 0*y.mass=1
    rw [x.2,y.2]
    unfold a;grind⟩
def prev (i:(Fin (k+1))):(Fin (k+1)):=⟨i.val - 1,by omega⟩
def flow (p:ℝ):ℕ→(Fin (k+1))→FProb (Fin (k+1))
| 0,i => .dirac i
| n+1,i=>mix p (flow p n i) (flow p n (prev i))
lemma semigroup (m n:ℕ) (i:(Fin (k+1))) :
    flow p (m+n) i=(flow p m i).bind (flow p n):=by
  induction m generalizing i with
  | zero=>rw [zero_add,flow];rfl
  | succ m ih =>
    rw [Nat.succ_add,flow,flow,ih,ih]
    rfl
include l u
lemma step (n:ℕ) (i:(Fin (k+1))) (f:(Fin (k+1))→ℝ) :
    (flow p (n+1) i).eval f =
    (1-p)*(flow p n i).eval f+p*(flow p n (prev i)).eval f:=by
  rw [flow]
  change max (1-min 1 (max 0 p)) 0*_+max (min 1 (max 0 p)) 0*_=_
  grind
lemma no_weight (n:ℕ) (i j:(Fin (k+1))) (e:i.val<j.val) :
    (flow p n i).weight j=0:=by
  induction n generalizing i with
  | zero =>
    rw [flow,FMeasure.weight]
    exact ite_eq_right (by omega:j≠i)
  | succ n ih =>
    rw [FMeasure.weight,step p l u, ←FMeasure.weight,←FMeasure.weight,
      ih _ e,ih _ (by unfold prev;simp;omega)]
    ring
private lemma pen (x:ℝ) :
    (1-p)*max x 0^2+p*max (x-1) 0^2 ≤ max (x-p) 0^2+1:=by
  let y:=max (x-p) 0
  have major (a:ℝ):max (x-p+a) 0^2≤(y+a)^2:=by
    rcases le_total (x-p+a) 0 with h|h
    · rw [max_eq_right h];simpa using sq_nonneg (y+a)
    rw [max_eq_left h];exact pow_le_pow_left₀ h (add_le_add (le_max_left ..) le_rfl) 2
  have r:=add_le_add
    (mul_le_mul_of_nonneg_left (major p) (sub_nonneg.mpr u))
    (mul_le_mul_of_nonneg_left (major (p-1)) l)
  rw [show x-p+p=x by ring,show x-p+(p-1)=x-1 by ring] at r
  apply r.trans
  change _≤y^2+1
  nlinarith
lemma tail (n:ℕ) (i:(Fin (k+1))) :
    (flow p n i).eval (fun j=>(j.val:ℝ)^2) ≤ max ((i.val:ℝ)-p*n) 0^2+n:=by
  induction n generalizing i with
  | zero =>
    rw [flow];change (i.val:ℝ)^2≤_
    simp
  | succ n ih =>
    rw [step p l u]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr u))
      (mul_le_mul_of_nonneg_left (ih _) l)).trans
    have e:max (((prev i).val:ℝ)-p*n) 0=max ((i.val:ℝ)-p*n-1) 0:=by
      unfold prev;dsimp
      cases i.val with
      | zero => have:0≤p*n:=by positivity
                simp;grind
      | succ _=>simp;ring_nf
    rw [e,Nat.cast_succ,mul_add p _ 1,mul_one,←sub_sub]
    linarith only [pen p l u ((i.val:ℝ)-p*n)]
end Std
end Cool
abbrev Stop (k:(fixed ℕ)):=HFin (k+1)
variable {k:(fixed ℕ)}
def finalStop (k:(fixed ℕ)):Stop k:=(Prog.read ((_:PUnit.{1})×ℕ) (fun ρ=>Fin (ρ.2+1)) (fun ρ=>Fin.last ρ.2) (push _ (fun ρ=>ℕ) _ Prog.empty (k)) _ (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zb (zg (zm zk w2) (rep_hfin (pa w2 (zs (1)))))))))))
def prev (i:Stop k):Stop k:=(Prog.read ((ρ:(_:PUnit.{1})×ℕ)×Fin (ρ.2+1)) (fun ρ=>Fin (ρ.1.2+1)) (fun ρ=>Cool.Std.prev ρ.2) (push _ (fun ρ=>Fin (ρ.2+1)) _ (push _ (fun ρ=>ℕ) _ Prog.empty (k)) (i)) _ (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin (pa w2 (zs (1)))) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (rep_hfin (pa (w2.reidx w3) (zs (1)))))))))))))
private lemma repFinal {j:NSA.ShelfModel.Stage} {K:Sample→ℕ} (hk:Rep j k K) :
    Rep j (finalStop k) (fun i=>Fin.last (K i)):=by exact zr (zm zk hk)
private lemma repPrev {j:NSA.ShelfModel.Stage} {K:Sample→ℕ} (hk:Rep j k K)
    {i:Stop k} {x:∀ r,Fin (K r+1)} (hi:Rep j i x) :
    Rep j (prev i) (fun r=>Cool.Std.prev (x r)):=by exact zr (zm (zm zk hk) hi)
@[simp] theorem val_finalStop:hval (finalStop k)=k:=by (suffices q7:∀ {k:ℕ}, ↑(Fin.last k)=k by exact (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zb (zf (ze (rep_hval (pa w2 (zs (1))) (repFinal w2)) w2) (fun w3=>(@q7 (w1 w3))))))))));intro k;rfl
lemma stop_le (i:Stop k):hval i≤k:=by (suffices q7:∀ {k:ℕ} (i:Fin (k+1)), ↑i≤k by exact (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin (pa w2 (zs (1)))) (fun w3 w4 w5=>(zb (zf (ple (rep_hval (pa (w2.reidx w3) (zs (1))) w5) (w2.reidx w3)) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro k i;omega
@[simp] theorem val_prev (i:Stop k):hval (prev i)=hval i - 1:=by (suffices q7:∀ {k:ℕ} (i:Fin (k+1)),(Cool.Std.prev i).val=i.val - 1 by exact (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin (pa w2 (zs (1)))) (fun w3 w4 w5=>(zb (zf (ze (rep_hval (pa (w2.reidx w3) (zs (1))) (repPrev (w2.reidx w3) w5)) (ps (rep_hval (pa (w2.reidx w3) (zs (1))) w5) (zs (1)))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro k i;rfl
lemma mod_fin (G:Scale) (n:(fixed ℕ)) [G.Small (HFin n)]:G.Mod n :=
  hcard_hFin n ▸ G.small_mod (HFin n)
instance [G.Small (HFin k)]:G.Small (Stop k) :=
  Scale.small_hFin (by rw [hnatCast_add,hnatCast_one];exact (mod_fin G k).add G.mod_one)
def cool (p:(fixed ℝ)) (n:(fixed ℕ)) (i:Stop k):HDist (Stop k) :=
  (Prog.read ((ρ:(_:(_:(_:PUnit.{1})×ℕ)×ℝ)×ℕ)×Fin (ρ.1.1.2+1)) (fun ρ=>FProb (Fin (ρ.1.1.1.2+1))) (fun ρ=>Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2) (push _ (fun ρ=>Fin (ρ.1.1.2+1)) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (k)) (p)) (n)) (i)) _ (zc (fun w0=>(zx (p) (zs (ℝ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zx (k) (zs (ℕ)) (fun w5 w6=>(zd (i) (rep_hfin (pa w6 (zs (1)))) (fun w7 w8 w9=>(zb (zg (zm (zm (zm (zm zk (w6.reidx w7)) (w2.reidx w7)) (w4.reidx w7)) w9) (zt (zm zk (rep_hfin (pa (w6.reidx w7) (zs (1)))))))))))))))))))
lemma repCool {j:NSA.ShelfModel.Stage} {K:Sample→ℕ} (hk:Rep j k K)
    {p:Hy ℝ} {n:Hy ℕ} {i:Stop k} {P:Sample→ℝ} {N:Sample→ℕ} {x:∀ r,Fin (K r+1)}
    (hp:Rep j p P) (hn:Rep j n N) (hi:Rep j i x) :
    Rep j (cool p n i) (fun r=>Cool.Std.flow (P r) (N r) (x r)):=by
  exact zr (zm (zm (zm (zm zk hk) hp) hn) hi)
lemma cool_support {p:(fixed ℝ)} (l:0≤p) (u:p≤1) (n:(fixed ℕ)) (i j:Stop k) :
    j∈HMeasure.supp (HDist.measure (cool p n i))→hval j≤hval i:=by
  (suffices q7:∀ {p:ℝ},0≤p→p≤1 → ∀ {k:ℕ} (n:ℕ) (i j:Fin (k+1)),j∈(Cool.Std.flow p n i).supp→j.val ≤ i.val by exact (zc (fun w0=>(zx (p) (zs (ℝ)) (fun w1 w2=>(zp (l) (ple (zs (0)) w2) (fun w3 w4=>(zp (u) (ple (w2.reidx w3) (zs (1))) (fun w5 w6=>(zx (k) (zs (ℕ)) (fun w7 w8=>(zx (n) (zs (ℕ)) (fun w9 w10=>(zd (i) (rep_hfin (pa w8 (zs (1)))) (fun w11 w12 w13=>(zd (j) (rep_hfin (pa (w8.reidx w11) (zs (1)))) (fun w14 w15 w16=>(zb (zf (zh (zq (zm (zm (zm zk (rep_hfin (pa ((w8.reidx w11).reidx w14) (zs (1))))) (by exact zr (zm (zm zk (rep_hfin (pa ((w8.reidx w11).reidx w14) (zs (1))))) (by exact zr (zm (zm zk (rep_hfin (pa ((w8.reidx w11).reidx w14) (zs (1))))) (by exact zr (zm (zm (zm (zm zk ((w8.reidx w11).reidx w14)) ((((w2.reidx w3).reidx w5).reidx w11).reidx w14)) ((w10.reidx w11).reidx w14)) (w13.reidx w14)))))))) w16)) (ple (rep_hval (pa ((w8.reidx w11).reidx w14) (zs (1))) w16) (rep_hval (pa ((w8.reidx w11).reidx w14) (zs (1))) (w13.reidx w14)))) (fun w17=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w5.run i)) (w11.run i)) (w14.run w17)) ((fun i=>(fun i=>w4 (w5.run i)) (w11.run i)) (w14.run w17)) ((fun i=>w6 (w11.run i)) (w14.run w17)) ((fun i=>w7 (w11.run i)) (w14.run w17)) ((fun i=>w9 (w11.run i)) (w14.run w17)) (w12 (w14.run w17)) (w15 w17))))))))))))))))))))));intro p l u k n i j
  rw [FMeasure.mem_supp_iff]
  intro h;exact not_lt.mp fun e=>h (Cool.Std.no_weight p l u n i j e)
variable [Testable (Stop k)]
lemma cool_zero (p) (i:Stop k) (f:Stop k→G.R) (hf:Legal f:=by assumption) :
    rexpect (cool p 0 i) f=f i:=by
  rw [show cool p 0 i=HDist.dirac i by (suffices q7:∀ {k:ℕ} (p:ℝ) (i:Fin (k+1)),Cool.Std.flow p 0 i=FProb.dirac i by exact (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zx (p) (zs (ℝ)) (fun w3 w4=>(zd (i) (rep_hfin (pa w2 (zs (1)))) (fun w5 w6 w7=>(zb (zf (ze (by exact zr (zm (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) (zs (0))) w7)) (by exact zr (zm (zm zk (rep_hfin (pa (w2.reidx w5) (zs (1))))) w7))) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro k p i;rw [Cool.Std.flow]]
  exact rexpect_dirac i hf
lemma cool_add (p) (m n) (i:Stop k) (f:Stop k→G.R) (hf:Legal f:=by assumption) :
    rexpect (cool p (m+n) i) f =
    rexpect (cool p m i) fun j=>rexpect (cool p n j) f:=by
  rw [←rexpect_bind _ (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)))))) hf]
  congr 1
  refine zc fun _=>zx k (zs ℕ) fun K hk=>zx p (zs ℝ) fun P hp=>zx m (zs ℕ) fun M hm =>
    zx n (zs ℕ) fun N hn=>zd i (rep_hfin (pa hk (zs (1:ℕ)))) fun r x hx =>
      zb (zf (ze (repCool (hk.reidx r) (hp.reidx r) (pa (hm.reidx r) (hn.reidx r)) hx)
        (HDist.rep_bindArr (rep_hfin (pa (hk.reidx r) (zs (1:ℕ)))) (rep_hfin (pa (hk.reidx r) (zs (1:ℕ))))
          (repCool (hk.reidx r) (hp.reidx r) (hm.reidx r) hx)
          (opack_rep _ _ (fun i:Stop k=>cool p n i) _ _ (fun t i=>Cool.Std.flow (P (r t)) (N (r t)) i)
            (rep_hfin (pa (hk.reidx r) (zs (1:ℕ)))) (rep_hDist (rep_hfin (pa (hk.reidx r) (zs (1:ℕ)))))
            (fun _ s _ l=>repCool ((hk.reidx r).reidx s) ((hp.reidx r).reidx s) ((hn.reidx r).reidx s) l)))) ?_)
  intro i
  exact Cool.Std.semigroup ..
lemma cool_one {p} (l:0≤p) (u:p≤1) (i:Stop k) (f:Stop k→G.R)
    (hf:Legal f:=by assumption) :
    rexpect (cool p 1 i) f=(1-G.res p)*f i+G.res p*f (prev i):=by
  obtain ⟨a,ha⟩:=hf.approxRes
  have t:=reval_approx (HDist.measure (cool p 1 i)) (by exact (fun w0=>(legal_ieval_const a w0))) ha
  have e:hexpect (cool p 1 i) (fun j=>a j) =
      (1-p)*a i+p*a (prev i):=by
    refine zc fun _=>zx p (zs ℝ) fun P hp=>zp l (ple (zs (0:ℝ)) hp) fun r hr =>
      zp u (ple (hp.reidx r) (zs (1:ℝ))) fun s hs=>zx k (zs ℕ) fun K hk =>
      zd i (rep_hfin (pa hk (zs (1:ℕ)))) fun q x hx =>
      zd a (rep_arr (rep_hfin (pa (hk.reidx q) (zs (1:ℕ)))) (zs ℝ)) fun t y hy =>
      zb (zf (ze (rep_heval (rep_hfin (pa ((hk.reidx q).reidx t) (zs (1:ℕ))))
        (HDist.rep_measure (rep_hfin (pa ((hk.reidx q).reidx t) (zs (1:ℕ))))
          (repCool ((hk.reidx q).reidx t) ((((hp.reidx r).reidx s).reidx q).reidx t) (zs (1:ℕ)) (hx.reidx t)))
          (fun z=>a z) y (fun _ v _ hz=>rep_ieval
            (rep_hfin (pa (((hk.reidx q).reidx t).reidx v) (zs (1:ℕ)))) (zs ℝ) (hy.reidx v) hz))
        (pa (pm (ps (zs (1:ℝ)) ((((hp.reidx r).reidx s).reidx q).reidx t))
          (rep_ieval (rep_hfin (pa ((hk.reidx q).reidx t) (zs (1:ℕ)))) (zs ℝ) hy (hx.reidx t)))
          (pm ((((hp.reidx r).reidx s).reidx q).reidx t)
            (rep_ieval (rep_hfin (pa ((hk.reidx q).reidx t) (zs (1:ℕ)))) (zs ℝ) hy
              (repPrev ((hk.reidx q).reidx t) (hx.reidx t)))))) ?_)
    intro j
    simpa only [Cool.Std.flow,FProb.dirac,FMeasure.eval_dirac] using Cool.Std.step _ (hr (s (q (t j)))) (hs (q (t j))) 0 (x (t j)) (y j)
  unfold hexpect at e;rw [e] at t
  unfold rexpect
  have val j:f j=G.res (a j):=(Scale.res_eq (ha j)).symm
  have ma j:G.Mod (a j):=(ha j).symm.grow (f j).mod
  have mp:G.Mod p:=Grow.of_nonneg_le l u
  have mq:=G.mod_one.sub mp
  have md:=mq.mulOne (ma i)
  have me:=mp.mulOne (ma (prev i))
  rw [val i,val (prev i),show 1-G.res p=G.res (1-p) by rw [Scale.res_sub G.mod_one mp,Scale.res_one],
    ←Scale.res_mul mq (ma i), ←Scale.res_mul mp (ma (prev i)),←Scale.res_add md me]
  exact (Scale.res_eq t).symm
variable [G.Small (HFin k)]
omit [Testable (Stop k)]
lemma stop_mod (i:Stop k):G.Mod (hval i):=by
  have w:(hval i:(fixed ℝ))≤k:=hnatCast_le.mpr (stop_le i)
  exact (Grow.of_nonneg_le (trop_hnatCast _) w).trans (mod_fin G k)
def index (G:Scale) (i:Stop k):G.R:=G.res (hval i)
lemma legal_index:Legal (index (k:=k) G) :=
  G.legal_res_of_mod (legal_fun fun _ _ hi=>Lift.plot_map (fun n:ℕ=>(n:ℝ)) (legal_hval.map hi)) stop_mod
lemma cool_end {p} (l:0≤p) (u:p≤1) (m:(fixed ℕ))
    (mod:G.Mod m) (fits:(k:(fixed ℝ))≤p*m) {b:G.R} (nn:0≤b) (sq:G.res m≤b^2) :
    rexpect (cool p m (finalStop k)) (index G)≤b:=by
  have ht:=Scale.Small.testable G (Stop k)
  let D:=cool p m (finalStop k)
  let a:=rexpect D (index G)
  apply le_of_sq_le_sq _ nn
  apply le_trans _ sq
  have e:2*a*a-a^2≤rexpect D fun i=>index G i^2:=by
    have li:=legal_index (k:=k) (G:=G)
    have lm:Legal (fun j:Stop k=>(2*a)*index G j):=fun _=>plot_fun fun P _ _ hj =>
      Plot.app (Plot.app (Scale.legal_mul P) (legal_auto _ P)) (Plot.app (li P) hj)
    have lc:Legal (fun _:Stop k=>a^2):=fun _=>plot_fun fun P _ _ _=>legal_auto _ P
    have le:=reval_mono (HDist.measure D) (legal_bin Scale.legal_sub lm lc)
      (f:=fun j=>2*a*index G j - a^2) (g:=fun j=>index G j^2)
      (fun _=>plot_fun fun P _ _ hj=>Plot.app (Scale.legal_pow _ P) (Plot.app (li P) hj))
      (fun j=>by linarith only [sq_nonneg (index G j - a)])
    rw [reval_sub _ lm lc,reval_mul _ _ li,reval_const,HDist.mass_eq,Scale.res_one,one_mul] at le
    exact le
  apply le_trans (show a^2≤_ from (le_of_eq (by ring)).trans e)
  unfold rexpect index
  simp only [←Scale.res_pow (stop_mod _)]
  have val i:G.Mod ((hval (i:Stop k):(fixed ℝ))^2):=(stop_mod (G:=G) i).powOne 2
  have lpow:Legal (fun i:Stop k=>(hval i:Hy ℝ)^2) :=
    legal_fun fun _ _ hi=>Lift.plot_map (fun x:ℝ=>x^2) (Lift.plot_map (fun n:ℕ=>(n:ℝ)) (legal_hval.map hi))
  rw [reval_res _ lpow val]
  rw [Scale.res_le_iff (heval_mod _ lpow (fun i _=>val i)) mod]
  apply AlmostLE.of_le
  unfold D
  refine zc fun _=>zx p (zs ℝ) fun P hp=>zp l (ple (zs (0:ℝ)) hp) fun r hr =>
    zp u (ple (hp.reidx r) (zs (1:ℝ))) fun s hs=>zx k (zs ℕ) fun K hk=>zx m (zs ℕ) fun M hm =>
    zp fits (ple (phnat (α:=ℝ) hk) (pm ((hp.reidx r).reidx s) (phnat (α:=ℝ) hm))) fun t ht =>
    zb (zf (ple (rep_heval (rep_hfin (pa (hk.reidx t) (zs (1:ℕ))))
      (HDist.rep_measure (rep_hfin (pa (hk.reidx t) (zs (1:ℕ))))
        (repCool (hk.reidx t) (((hp.reidx r).reidx s).reidx t) (hm.reidx t) (repFinal (hk.reidx t))))
        (fun i:Stop k=>(hval i:Hy ℝ)^2) (fun _ i=>(i.val:ℝ)^2)
        (fun _ v _ hi=>pnp 2 (phnat (α:=ℝ) (rep_hval (pa ((hk.reidx t).reidx v) (zs (1:ℕ))) hi))))
      (phnat (α:=ℝ) (hm.reidx t))) ?_)
  intro j
  apply (Cool.Std.tail _ (hr (s (t j))) (hs (t j)) (M (t j)) (Fin.last (K (t j)))).trans
  simpa using (show max (((K (t j)):ℝ) - P (r (s (t j)))*M (t j)) 0^2+M (t j)≤(M (t j):ℝ) by rw [max_eq_right (sub_nonpos.mpr (ht j))];simp)
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
variable {G:Scale}
variable (c:Clock G)
variable {n:(fixed ℕ)}
lemma samResGrow {a x:Hy ℝ} (ha:G.Mod a) (hx:Grow a x 1) :
    Grow (G.res a) (G.res x) 1:=by
  have le:=((Scale.res_approx ha).shrink (G.res a).mod).symm.grow (Grow.selfBound _)
  exact ((Scale.res_approx (G:=G) (hx.expand ha)).shrink (G.res a).mod).grow (hx.expand le)
lemma samResTiny {a x:Hy ℝ} (ha:G.Mod a) (hx:Much a x 1) :
    Much (G.res a) (G.res x) 1:=by
  have ha':=((Scale.res_approx ha).shrink ha).grow (Grow.selfBound _)
  have h:=(Scale.res_approx (G:=G) (hx.grow.expand ha)).shrink (G.res a).mod
  have b:=(show Much (G.res a).val ((G.res x).val - x) 1 from h.symm).add (hx.shrink ha')
  change Much (G.res a).val (G.res x).val 1
  simpa using b
lemma samResRange {x:Hy ℝ} (l:0≤x) (u:x≤1):0≤G.res x∧G.res x≤1:=by
  have m:G.Mod x:=Grow.of_nonneg_le l u
  have h:=(Scale.res_le_iff G.mod_zero m).mpr (.of_le l)
  have j:=(Scale.res_le_iff m G.mod_one).mpr (.of_le u)
  rw [Scale.res_zero] at h
  rw [Scale.res_one] at j
  exact ⟨h,j⟩
lemma samSumNonpos {I:Obj.{0}} [G.Small I] (f:I→G.R)
    (hn:Grow (c.q:Hy ℝ) (hcard I:Hy ℝ) 1) (l:Legal f)
    (h:∀ i,AlmostLE c.d (f i) 0):AlmostLE c.d (Scale.sum f) 0:=by
  have m:=Grow.of_not_flip c.q_trigger.1
  have b:=G.below.shrink m
  let g:=Scale.of c.q b
  have r:=Scale.v_of _ b
  have u:g≤G:=Scale.of_le.mpr m
  have lq:Grow (c.q:Hy ℝ) c.d.val 1:=((Scale.res_approx (G:=G) m).shrink m).grow (Grow.selfBound _)
  have uq:Grow c.d.val (c.q:Hy ℝ) 1:=((Scale.res_approx (G:=G) m).shrink c.d.mod).symm.grow (Grow.selfBound _)
  have sg:g.Small I:=⟨G.small_hFinite I,hn.expand r.2⟩
  have hi:∀ i,AlmostLE g.v (f i).val 0 :=
    fun i=>(show AlmostLE c.d.val (f i).val 0 from h i).shrink (r.1.expand uq)
  exact (Scale.sum_nonpos_thru u f l hi).shrink (lq.expand r.2)
lemma descend (f:(fixed ℕ)→G.R) (hn:(Grow ((c.q:(fixed ℝ))) ((n:(fixed ℝ))) 1))
    (step:∀ i<n,(AlmostLE c.d (f (i+1)) (f i))) (lf:Legal f:=by assumption) :
    (AlmostLE c.d (f n) (f 0)):=by
  have:=Scale.small_hFin (G:=G) (n:=n) (hn.expand (Grow.of_not_flip c.q_trigger.1))
  suffices AlmostLE c.d (f n - f 0) 0 by exact this.balance (by simp)
  rw [←lf.sum_step]
  refine samSumNonpos c _ (by rw [hcard_hFin];exact hn) ?_ ?_
  · exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (lf w1) (Lift.plot_map₂ (· + ·) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)) (legal_auto _ w1)))) (Plot.app (lf w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)))))))
  · intro i;apply AlmostLE.balance (step (hval i) (by (suffices q7:∀ {n:ℕ} (i:Fin n), ↑i<n by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin w2) (fun w3 w4 w5=>(zb (zf (plt (rep_hval (w2.reidx w3) w5) (w2.reidx w3)) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;exact i.isLt));simp
lemma ascend (f:(fixed ℕ)→G.R) (hn:(Grow ((c.q:(fixed ℝ))) ((n:(fixed ℝ))) 1))
    (step:∀ i<n,(AlmostLE c.d (f i) (f (i+1)))) (lf:Legal f:=by assumption) :
    (AlmostLE c.d (f 0) (f n)):=by
  have h:=descend c (fun i => -f i) hn (fun i h=>(step i h).balance (by linarith))
    (legal_fun fun _ _ hi=>Scale.legal_neg.map (lf.map hi))
  exact h.balance (by linarith)
private lemma power_range {a:(fixed ℝ)} (i:(fixed ℕ)) (l:0≤a) (r:a≤1) :
    0≤a^i∧a^i≤1:=by (suffices q7:∀ {a:ℝ},0≤a→a≤1 → ∀ (i:ℕ),0≤a^i∧a^i≤1 by exact (zc (fun w0=>(zx (a) (zs (ℝ)) (fun w1 w2=>(zp (l) (ple (zs (0)) w2) (fun w3 w4=>(zp (r) (ple (w2.reidx w3) (zs (1))) (fun w5 w6=>(zx (i) (zs (ℕ)) (fun w7 w8=>(zb (zf (za (ple (zs (0)) (ppow ((w2.reidx w3).reidx w5) w8)) (ple (ppow ((w2.reidx w3).reidx w5) w8) (zs (1)))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w5.run w9)) (w4 (w5.run w9)) (w6 w9) (w7 w9))))))))))))))));intro a l r i;exact ⟨pow_nonneg l _,pow_le_one₀ l r⟩
lemma decay (f:(fixed ℕ)→G.R) (a:(fixed ℝ)) (l:0≤a) (r:a≤1)
    (hn:(Grow ((c.q:(fixed ℝ))) ((n:(fixed ℝ))) 1))
    (step:∀ i<n,(AlmostLE c.d (f (i+1)) (G.res a*f i))) (lf:Legal f:=by assumption) :
    (AlmostLE c.d (f n) (G.res (a^n)*f 0)):=by
  let g i:=G.res (a^(n-i))
  have lg:Legal g:=Scale.legal_res_of_mod (fun _=>plot_fun fun P _ _ hi =>
      Lift.plot_map₂ (fun x:ℝ=>fun n:ℕ=>x^n) (legal_auto a P)
        (Lift.plot_map₂ (· - ·) (legal_auto n P) hi))
    (fun i=>Grow.of_nonneg_le (power_range (n-i) l r).1 (power_range (n-i) l r).2)
  suffices (AlmostLE c.d (g n*f n) (g 0*f 0)) by
    unfold g at this
    rw [show a^(n-n)=1 by (suffices q7:∀ (a:ℝ) {n:ℕ},a^(n - n)=1 by exact (zc (fun w0=>(zx (a) (zs (ℝ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zb (zf (ze (ppow w2 (ps w4 w4)) (zs (1))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro a n;simp,
        show n-0=n by (suffices q7:∀ {n:ℕ},n - 0=n by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zf (ze (ps w2 (zs (0))) w2) (fun w3=>(@q7 (w1 w3))))))))));intro n;simp] at this
    simpa using this
  refine descend c (fun i=>g i*f i) hn ?_ (fun _=>plot_fun fun P _ _ hi=>Plot.app (Plot.app (Scale.legal_mul P) (Plot.app (lg P) hi)) (Plot.app (lf P) hi))
  intro i h
  have p:=power_range (n-(i+1)) l r
  have eq:g i=g (i+1)*G.res a:=by
    unfold g;rw [←Scale.res_mul (Grow.of_nonneg_le p.1 p.2) (Grow.of_nonneg_le l r)]
    congr 1;(suffices q7:∀ (i:ℕ) {n:ℕ},i<n → ∀ (a:ℝ),a^(n - i)=a^(n - (i+1))*a by exact (zc (fun w0=>(zx (i) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (h) (plt w2 w4) (fun w5 w6=>(zx (a) (zs (ℝ)) (fun w7 w8=>(zb (zf (ze (ppow w8 (ps (w4.reidx w5) (w2.reidx w5))) (pm (ppow w8 (ps (w4.reidx w5) (pa (w2.reidx w5) (zs (1))))) w8)) (fun w9=>(@q7 (w1 (w5.run w9)) (w3 (w5.run w9)) (w6 w9) (w7 w9))))))))))))))));intro i n h a;rw [←pow_succ];congr 1;omega
  rw [eq,mul_assoc]
  have bd:0≤g (i+1)∧g (i+1)≤1:=samResRange p.1 p.2
  exact (step i h).mul_left_nonneg bd.1 (Grow.of_nonneg_le bd.1 bd.2)
lemma ascend_decay (f:(fixed ℕ)→G.R) (a:(fixed ℝ)) (l:0≤a) (r:a≤1)
    (hn:(Grow ((c.q:(fixed ℝ))) ((n:(fixed ℝ))) 1))
    (step:∀ i<n,(AlmostLE c.d (G.res a*f i) (f (i+1)))) (lf:Legal f:=by assumption) :
    (AlmostLE c.d (G.res (a^n)*f 0) (f n)):=by
  have h:=decay c (fun i => -f i) a l r hn (fun i w=>by
    rw [mul_neg];exact (step i w).balance (by linarith))
    (legal_fun fun _ _ hi=>Scale.legal_neg.map (lf.map hi))
  rw [mul_neg] at h
  exact h.balance (by linarith)
lemma geometric {a:(fixed ℝ)} (p:0<a) (l:(Grow 2 1 a)) (r:a<1) (g:(Grow 2 1 (1-a))) (n:(fixed ℕ)) :
    let e:=((2^n:(fixed ℕ)):(fixed ℝ))
    let b:=(a^n)⁻¹
    0<a^n∧a^n≤1∧(Grow e b 1)∧(Grow b e 1):=by
  obtain ⟨k,h⟩:=l.invBound
  have wa:Grow 2 1 (a⁻¹-1):=by
    rw [show a⁻¹-1=(1-a)/a by field_simp]
    exact g.trans (Grow.of_nonneg_le (sub_nonneg.mpr r.le) ((le_div_iff₀ p).mpr (mul_le_of_le_one_right (sub_nonneg.mpr r.le) r.le)))
  obtain ⟨m,w⟩:=wa
  have u:1≤a⁻¹:=(one_le_inv₀ p).mpr r.le
  rw [abs_of_nonneg (sub_nonneg.mpr u)] at w
  norm_num at w
  norm_num [abs_of_pos p] at h
  have b:2≤a⁻¹^(2^m):=by
    apply le_trans _ (one_add_mul_sub_le_pow (by linarith only [u]) _)
    push_cast;linarith only [w]
  have R:0<a^n∧(a^n)⁻¹≤((2^n:Hy ℕ):Hy ℝ)^k∧((2^n:Hy ℕ):Hy ℝ)≤(a^n)⁻¹^(2^m:ℕ):=by
    rw [hnatCast_hpow,hnatCast_ofNat]
    refine zc fun _=>zx a (zs ℝ) fun x hx=>zx n (zs ℕ) fun y hy =>
      zp p (plt (zs (0:ℝ)) hx) fun r hr =>
      zp h (ple (pii (hx.reidx r)) (pnp k (zs (2:ℝ)))) fun t ht =>
      zp b (ple (zs (2:ℝ)) (pnp (2^m) (pii ((hx.reidx r).reidx t)))) fun s hs =>
      zb (zf (za (plt (zs (0:ℝ)) (ppow (((hx.reidx r).reidx t).reidx s) (((hy.reidx r).reidx t).reidx s)))
        (za (ple (pii (ppow (((hx.reidx r).reidx t).reidx s) (((hy.reidx r).reidx t).reidx s)))
          (pnp k (ppow (zs (2:ℝ)) (((hy.reidx r).reidx t).reidx s))))
         (ple (ppow (zs (2:ℝ)) (((hy.reidx r).reidx t).reidx s))
          (pnp (2^m) (pii (ppow (((hx.reidx r).reidx t).reidx s) (((hy.reidx r).reidx t).reidx s))))))) ?_)
    intro i
    have hpos:=hr (t (s i))
    refine ⟨pow_pos hpos _,?_,?_⟩
    · rw [← inv_pow,pow_right_comm (2:ℝ)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) (ht (s i)) _
    · rw [← inv_pow,pow_right_comm (x _)⁻¹]
      exact pow_le_pow_left₀ zero_le_two (hs i) _
  refine ⟨R.1,(power_range n p.le r.le).2,⟨k,?_⟩,⟨2^m,?_⟩⟩
  · rw [abs_one,mul_one,abs_of_pos (inv_pos.mpr R.1),abs_of_nonneg (trop_hnatCast _)]
    exact R.2.1.trans (pow_le_pow_left₀ (trop_hnatCast _) (le_max_right _ _) _)
  rw [abs_one,mul_one,abs_of_pos (inv_pos.mpr R.1),abs_of_nonneg (trop_hnatCast _)]
  exact R.2.2.trans (pow_le_pow_left₀ (inv_nonneg.mpr R.1.le) (le_max_right _ _) _)
variable {a:(fixed ℝ)} (p:0<a) (l:(Grow 2 1 a)) (r:a<1) (g:(Grow 2 1 (1-a)))
include p l r g
lemma decay_long :
    (Much c.d (G.res (a^c.t)) 1):=by
  have h:=geometric p l r g c.t
  rw [show (2^c.t:(fixed ℕ))=c.S from rfl] at h
  dsimp at h
  apply samResTiny (Grow.of_not_flip c.q_trigger.1)
  exact fun z=>c.S_trigger.2 (h.2.2.2.expand z.invBound)
lemma decay_mod (w:(Grow 2 ((n:(fixed ℝ))) c.L)) :
    0<G.res (a^n)∧G.res (a^n)≤1∧(Grow c.d 1 (G.res (a^n))):=by
  have h:=geometric p l r g n
  dsimp at h
  have m:=two_mod n c.L w
  rw [show (2^c.L:(fixed ℕ))=c.q from rfl] at m
  have z:=h.2.2.1.expand m
  have q:=Grow.of_not_flip c.q_trigger.1
  have hm:=z.expand q
  have hv:G.Mod (a^n):=Grow.of_nonneg_le h.1.le h.2.1
  have eq:=Scale.res_inv hv (not_not.mpr (hm.inverse h.1.ne'))
  have b:=samResGrow (G:=G) q z
  rw [eq] at b
  have r:=samResRange (G:=G) h.1.le h.2.1
  have ne:G.res (a^n)≠0:=by
    intro he
    have u:=Scale.res_mul hv hm
    rw [he,zero_mul,mul_inv_cancel₀ h.1.ne',Scale.res_one] at u
    exact one_ne_zero u
  exact ⟨lt_of_le_of_ne r.1 (Ne.symm ne),r.2,b.inverse ne⟩
lemma decay_gap :
    (Much 2 (G.res (a^c.L)) 1)∧(Grow ((G.res (a^c.L))⁻¹) c.d 1):=by
  have h:=geometric p l r g c.L
  rw [show (2^c.L:(fixed ℕ))=c.q from rfl] at h
  dsimp at h
  have q:=Grow.of_not_flip c.q_trigger.1
  have hm:=h.2.2.1.expand q
  have hv:G.Mod (a^c.L):=Grow.of_nonneg_le h.1.le h.2.1
  have eq:=Scale.res_inv hv (not_not.mpr (hm.inverse h.1.ne'))
  have b:=samResGrow (G:=G) hm h.2.2.2
  rw [eq] at b
  have t:Much (2:Hy ℝ) (a^c.L) 1:=fun z=>c.q_trigger.2 (h.2.2.2.expand z.invBound)
  exact ⟨(samResTiny (G:=G) (a:=(2:Hy ℝ)) (Grow.twoBound _) t).toWeaker,b⟩
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
variable {G:Scale}
variable {A B C D:Obj.{0}}
variable [Testable A] [Nonempty A] [Testable B] [Nonempty B]
variable [Testable C] [Nonempty C] [Testable D] [Nonempty D]
lemma samLegalRavg {A:Obj.{0}} [Testable A] [Nonempty A]:Legal (fun f:A→G.R=>ravg f) :=
  fun P=>Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg P) (legal_auto A P)) (plot_proof (fun _=>(inferInstance:Testable A)))) (plot_proof _)) (plot_proof _)
lemma ravg_last (f:A→B→C→G.R) (l:Legal f:=by assumption) :
    ravg (fun a=>ravg fun b=>ravg (f a b)) =
      ravg fun b=>ravg fun c=>ravg fun a=>f a b c:=by
  have p:Legal (fun a b=>ravg (f a b)) :=
    fun _=>plot_fun fun _ _ _ ha=>plot_fun fun P r _ hb =>
      Plot.app (samLegalRavg P) (Plot.app (Plot.app (l P) (ha.reindex r)) hb)
  rw [ravg_swap _ p]
  apply congrArg ravg;apply funext;intro b
  exact ravg_swap _ (fun _=>plot_fun fun P _ _ ha=>Plot.app (Plot.app (l P) ha) (legal_auto b P))
lemma ravg_first (f:A→B→C→G.R) (l:Legal f:=by assumption) :
    ravg (fun a=>ravg fun b=>ravg (f a b)) =
      ravg fun c=>ravg fun a=>ravg fun b=>f a b c:=by
  symm
  exact ravg_last (fun c a b=>f a b c)
    (fun _=>plot_fun fun _ _ _ hc=>plot_fun fun _ s _ ha=>plot_fun fun P r _ hb =>
      Plot.app (Plot.app (Plot.app (l P) (ha.reindex r)) hb) ((hc.reindex s).reindex r))
lemma ravg_blocks (f:A→B→C→D→G.R) (l:Legal f:=by assumption) :
    ravg (fun a=>ravg fun b=>ravg fun c=>ravg (f a b c)) =
      ravg fun c=>ravg fun d=>ravg fun a=>ravg fun b=>f a b c d:=by
  have p:Legal (fun a b c=>ravg (f a b c)) :=
    fun _=>plot_fun fun _ _ _ ha=>plot_fun fun _ s _ hb=>plot_fun fun P r _ hc =>
      Plot.app (samLegalRavg P) (Plot.app (Plot.app (Plot.app (l P) ((ha.reindex s).reindex r)) (hb.reindex r)) hc)
  rw [ravg_first _ p]
  apply congrArg ravg;apply funext;intro c
  exact ravg_first _ (fun _=>plot_fun fun _ _ _ ha=>plot_fun fun P r _ hb =>
    Plot.app (Plot.app (Plot.app (l P) (ha.reindex r)) hb) (legal_auto c P))
end OAI.NumberTheory.EllipticRank.SAM
end
