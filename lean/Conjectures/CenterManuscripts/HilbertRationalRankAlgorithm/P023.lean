import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_XL_North_Prime
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Particle_Pin
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P022
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic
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
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleModule.Basic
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
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.HX
variable {G:Scale} {kx:Sig G} {C:HX G kx}
set_option maxHeartbeats 1100000 in
structure Action (e:(fixed Env)) (S:(readType ((_:PUnit.{1})×Env) (fun ρ=>Stock ρ.2.d) (push _ (fun ρ=>Env) _ Prog.empty (e)))) (V:C.Obj) where
  scalar:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))→((HX.Hom V V))
  gate:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))→((HX.Hom V V))
  legal_scalar:Legal scalar
  legal_gate:Legal gate
  identity:scalar (Prog.read ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (fun ρ=>ρ.2.identity) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm (zm zk (w2.reidx w3)) w5)))))))))))=HX.Hom.id V
  mul {a b:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))}:(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar) (fun ρ=>Scalar ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)))→(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar) (fun ρ=>Scalar ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (b))) →
    scalar (Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar)×ρ.1.2.Scalar) (fun ρ=>ρ.1.1.2.Scalar) (fun ρ=>ρ.1.1.2.mul ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.2.Scalar) _ (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (b) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))=(scalar a).comp (scalar b)
  scalarAdd {a b:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))}:(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar) (fun ρ=>Scalar ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)))→(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar) (fun ρ=>Scalar ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (b)))→(readProp ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar)×ρ.1.2.Scalar) (fun ρ=>Scalar ρ.1.1.2 (ρ.1.2+ρ.2)) (push _ (fun ρ=>ρ.1.2.Scalar) _ (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b))) →
    scalar (Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar)×ρ.1.2.Scalar) (fun ρ=>ρ.1.1.2.Scalar) (fun ρ=>ρ.1.2+ρ.2) (push _ (fun ρ=>ρ.1.2.Scalar) _ (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (b) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))=scalar a+scalar b
  gateAdd {a b:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))}:(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)))→(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (b)))→(readProp ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table)×ρ.1.2.Table) (fun ρ=>Gate ρ.1.1.2 (ρ.1.2+ρ.2)) (push _ (fun ρ=>ρ.1.2.Table) _ (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b))) →
    gate (Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table)×ρ.1.2.Table) (fun ρ=>ρ.1.1.2.Table) (fun ρ=>ρ.1.2+ρ.2) (push _ (fun ρ=>ρ.1.2.Table) _ (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (b) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))=gate a+gate b
  post {u:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))} {a:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))}:(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar) (fun ρ=>Scalar ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (u)))→(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a))) →
    gate (Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar)×ρ.1.2.Table) (fun ρ=>ρ.1.1.2.Table) (fun ρ=>ρ.1.1.2.post ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.2.Table) _ (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (u)) (a)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (u) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (a) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))=(scalar u).comp (gate a)
  pre {a:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))} {u:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))}:(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)))→(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar) (fun ρ=>Scalar ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Scalar) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (u))) →
    gate (Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table)×ρ.1.2.Scalar) (fun ρ=>ρ.1.1.2.Table) (fun ρ=>ρ.1.1.2.pre ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.2.Scalar) _ (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (u)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (u) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))=(gate a).comp (scalar u)
  missing {a:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))}:(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)))→(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Missing ρ.1.1.2 ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a))) → gate a=0
  square {a b c d:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))} :
    (readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)))→(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (b)))→(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (c)))→(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (d))) →
    (readProp ((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table)×ρ.1.2.Table)×ρ.1.1.2.Table)×ρ.1.1.1.2.Table) (fun ρ=>Square ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.1.1.2.Table) _ (push _ (fun ρ=>ρ.1.1.2.Table) _ (push _ (fun ρ=>ρ.1.2.Table) _ (push _ (fun ρ=>ρ.2.Table) _ (push _ (fun ρ=>Stock ρ.2.d) _ (push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b)) (c)) (d)))→(gate a).comp (gate b)=(gate c).comp (gate d)
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
variable {A B D H:kx.Wire}
namespace Zone
variable {U V:C.Zone A}
def travel (U V:C.Zone A):G.R:=U.leak V+V.leak U
lemma legal_travel:Legal (@travel G kx C):=by unfold travel;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Scale.legal_add w9) (Plot.app (Plot.app (Plot.app (legal_leak w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12)) (Plot.app (Plot.app (Plot.app (legal_leak w9) ((w4.reindex w6).reindex w10)) w12) (w8.reindex w10))))))))))
lemma travel_nonneg (U V:C.Zone A):0≤U.travel V :=
  ( add_nonneg (leak_nonneg ..) (leak_nonneg ..))
lemma travel_comm (U V:C.Zone A):U.travel V=V.travel U:=add_comm ..
@[simp] theorem travel_zero:U.travel V=0↔U=V:=by
  rw [travel,add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..),leak_eq_zero,
    leak_eq_zero,le_antisymm_iff.symm]
@[simp] theorem travel_self (U:C.Zone A):U.travel U=0:=travel_zero.mpr rfl
@[simp] theorem travel_bot (U:C.Zone A):U.travel ⊥ = U.dim:=by simp [travel]
lemma travel_sup (U V:C.Zone A) :
    U.travel V=2*(U⊔V).dim - U.dim - V.dim:=by
  rw [travel,leak_eq,leak_eq,sup_comm V]
  ring
lemma travel_inf (U V:C.Zone A) :
    U.travel V=U.dim+V.dim - 2*(U⊓V).dim:=by
  rw [travel,leak,leak,inf_comm V]
  ring
lemma travel_triangle (U V W:C.Zone A):U.travel W≤U.travel V+V.travel W:=by
  unfold travel
  linarith [leak_triangle U V W,leak_triangle W V U]
lemma travel_sort (U V W Z:C.Zone A) :
    (U⊓V).travel (W⊓Z)+(U⊔V).travel (W⊔Z)≤U.travel W+V.travel Z:=by
  simp only [travel_inf]
  rw [inf_inf_inf_comm U V W Z]
  have d:(U⊓W)⊔(V⊓Z)≤(U⊔V)⊓(W⊔Z) :=
    sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
  linarith [dim_inf_add_sup U V,dim_inf_add_sup W Z,dim_inf_add_sup (U⊓W) (V⊓Z),dim_mono d]
lemma travel_prod (U:C.Zone A) (V:C.Zone B) (W:C.Zone A) (Z:C.Zone B) :
    (U.prod V).travel (W.prod Z)=U.travel W+V.travel Z:=by
  simp only [travel,leak_prod]
  ring
end Zone
namespace Obj.Sub
variable {X Y:C.Obj}
variable {U V:X.Sub}
def travel (U V:X.Sub):G.R:=U.leak V+V.leak U
lemma legal_travel:Legal (@travel G kx C):=by unfold travel;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Scale.legal_add w9) (Plot.app (Plot.app (Plot.app (legal_leak w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12)) (Plot.app (Plot.app (Plot.app (legal_leak w9) ((w4.reindex w6).reindex w10)) w12) (w8.reindex w10))))))))))
lemma travel_nonneg (U V:X.Sub):0≤U.travel V :=
  ( add_nonneg (leak_nonneg ..) (leak_nonneg ..))
lemma travel_comm (U V:X.Sub):U.travel V=V.travel U:=add_comm ..
@[simp] theorem travel_zero:U.travel V=0↔U=V:=by
  rw [travel,add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..),leak_eq_zero,
    leak_eq_zero,le_antisymm_iff.symm]
@[simp] theorem travel_self (U:X.Sub):U.travel U=0:=travel_zero.mpr rfl
@[simp] theorem travel_bot (U:X.Sub):U.travel ⊥ = U.dim:=by simp [travel]
lemma travel_sup (U V:X.Sub) :
    U.travel V=2*(U⊔V).dim - U.dim - V.dim:=by
  rw [travel,leak_eq,leak_eq,sup_comm V]
  ring
lemma travel_inf (U V:X.Sub) :
    U.travel V=U.dim+V.dim - 2*(U⊓V).dim:=by
  rw [travel,leak,leak,inf_comm V]
  ring
lemma travel_triangle (U V W:X.Sub):U.travel W≤U.travel V+V.travel W:=by
  unfold travel
  linarith [leak_triangle U V W,leak_triangle W V U]
@[simp] theorem travel_zone (U V:X.Sub) :
    U.zone.travel V.zone=U.travel V:=by rw [Zone.travel,leak_zone,leak_zone];rfl
lemma travel_sort (U V W Z:X.Sub) :
    (U⊓V).travel (W⊓Z)+(U⊔V).travel (W⊔Z)≤U.travel W+V.travel Z:=by
  simpa only [← zone_inf, ← zone_sup,travel_zone] using
    Zone.travel_sort U.zone V.zone W.zone Z.zone
lemma travel_prod (U:X.Sub) (V:Y.Sub) (W:X.Sub) (Z:Y.Sub) :
    (U.prod V).travel (W.prod Z)=U.travel W+V.travel Z:=by
  simp only [travel,leak_prod]
  ring
@[simp] theorem travel_top (U:X.Sub):U.travel ⊤ = X.dim-U.dim:=by simp [travel]
lemma travel_of_le (h:U≤V):U.travel V=V.dim-U.dim:=by
  rw [travel_inf,inf_eq_left.mpr h]
  ring
lemma travel_inf_le (U V W Z:X.Sub) :
    (U⊓V).travel (W⊓Z)≤U.travel W+V.travel Z :=
  (le_add_of_nonneg_right (travel_nonneg ..)).trans (travel_sort U V W Z)
lemma travel_sup_le (U V W Z:X.Sub) :
    (U⊔V).travel (W⊔Z)≤U.travel W+V.travel Z :=
  (le_add_of_nonneg_left (travel_nonneg ..)).trans (travel_sort U V W Z)
end Obj.Sub
namespace Hom
variable {X Y:C.Obj}
lemma travel_image_le (f:(HX.Hom X Y)) (U V:X.Sub) :
    (f.image U).travel (f.image V)≤U.travel V :=
  ( add_le_add (leak_image_le ..) (leak_image_le ..))
lemma travel_preimage_le (f:(HX.Hom X Y)) (U V:Y.Sub) :
    (f.preimage U).travel (f.preimage V)≤U.travel V :=
  ( add_le_add (leak_preimage_le ..) (leak_preimage_le ..))
lemma Injective.travel_image {f:(HX.Hom X Y)} (h:f.Injective) (U V:X.Sub) :
    (f.image U).travel (f.image V)=U.travel V:=by
  simp [Obj.Sub.travel,h.leak_image]
lemma Surjective.travel_preimage {f:(HX.Hom X Y)} (h:f.Surjective) (U V:Y.Sub) :
    (f.preimage U).travel (f.preimage V)=U.travel V:=by
  simp [Obj.Sub.travel,h.leak_preimage]
end Hom
end HX
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
open Obj
namespace Viewlift
variable {X Y M X' Y' M':C.Obj} (i:(HX.Hom M X)) (q:(HX.Hom M Y))
def up (U:Y.Sub):=i.image (q.preimage U)
def down (W:X.Sub):=q.image (i.preimage W)
lemma legal_up:Legal (@up G kx C):=by unfold up;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w21) (((w12.reindex w14).reindex w18).reindex w22)) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((w16.reindex w18).reindex w22)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage w21) (((w12.reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (w20.reindex w22)) w24)))))))))))))))
lemma legal_down:Legal (@down G kx C):=by unfold down;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w21) (((w12.reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (w20.reindex w22)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage w21) (((w12.reindex w14).reindex w18).reindex w22)) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((w16.reindex w18).reindex w22)) w24)))))))))))))))
lemma up_mono:Monotone (up i q):=fun _ _ h=>i.image_mono (q.preimage_mono h)
lemma down_mono:Monotone (down i q):=fun _ _ h=>q.image_mono (i.preimage_mono h)
lemma up_top:up i q ⊤ = i.range:=by rw [up,Hom.preimage_top,Hom.image_top]
lemma up_bot:up i q ⊥ = i.image q.ker:=rfl
lemma up_down (W) :
    up i q (down i q W)=up i q ⊥ ⊔ (up i q ⊤ ⊓ W):=by
  rw [down,up,q.preimage_image,i.image_sup,i.image_preimage,up_top,up_bot]
variable {i q}
lemma down_up (hi:i.Injective) (hq:q.Surjective) (U) :
    down i q (up i q U)=U:=by rw [down,up,hi.preimage_image,hq.image_preimage]
lemma up_reflect (hi:i.Injective) (hq:q.Surjective) {U V} :
    up i q U≤up i q V↔U≤V :=
  ⟨fun h=>by simpa only [down_up hi hq] using down_mono i q h,fun h=>up_mono i q h⟩
lemma up_inf (hi:i.Injective) (U V:Y.Sub) :
    up i q (U⊓V)=up i q U⊓up i q V:=by
  unfold up
  rw [q.preimage_inf,← i.image_inf_preimage,hi.preimage_image]
lemma up_sup (hq:q.Surjective) (U V:Y.Sub) :
    up i q (U⊔V)=up i q U⊔up i q V:=by
  unfold up
  rw [← i.image_sup,← q.preimage_sup_image,hq.image_preimage]
variable {i':(HX.Hom M' X')} {q':(HX.Hom M' Y')}
    {f:(HX.Hom X X')} {g:(HX.Hom Y Y')} {h:(HX.Hom M M')}
lemma up_image (hq:q.Surjective) (a:i'.comp h=f.comp i) (b:q'.comp h=g.comp q)
    (U):up i' q' (g.image U)=f.image (up i q U)⊔up i' q' ⊥ := by
  have e:g.image U=q'.image (h.image (q.preimage U)):=by
    rw [← q'.image_comp,b,g.image_comp,hq.image_preimage]
  rw [up,e,q'.preimage_image,i'.image_sup,← i'.image_comp,a,f.image_comp,sup_comm]
  rfl
lemma up_preimage (hi:i'.Injective) (a:i'.comp h=f.comp i) (b:q'.comp h=g.comp q)
    (V):up i q (g.preimage V)=up i q ⊤ ⊓ f.preimage (up i' q' V):=by
  rw [up_top,← i.image_preimage,← f.preimage_comp,← a,i'.preimage_comp,
      up,up,hi.preimage_image,← q'.preimage_comp,b,g.preimage_comp]
end Viewlift
end HX
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Obj
abbrev pow (X:C.Obj) (I:NSA.Obj.{0}) [G.Small I]:C.Obj:=(HX.Obj.pi (fun _:I=>X))
lemma legal_pow:Legal (@pow G kx C):=by unfold pow;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ _=>(Plot.app (Plot.app (Plot.app (legal_pi w9) (w8.reindex w10)) (plot_proof _)) (plot_fun (fun _ w14 _ _=>(((w4.reindex w6).reindex w10).reindex w14)))))))))))
abbrev Sub.pow {X:C.Obj} (U:X.Sub) (I:NSA.Obj.{0}) [G.Small I]:(X.pow I).Sub :=
  .pi fun _=>U
lemma Sub.legal_pow:Legal (@Sub.pow G kx C):=by unfold Sub.pow;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ _=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_pi w13) (w12.reindex w14)) (plot_proof _)) (plot_fun (fun w17 w18 w19 _=>((((w4.reindex w6).reindex w10).reindex w14).reindex w18)))) (plot_fun (fun w17 w18 w19 _=>(((w8.reindex w10).reindex w14).reindex w18)))))))))))))
end Obj
namespace Hom
open Obj
variable {X Y Z:C.Obj}
def pow (f:(HX.Hom X Y)) (I:NSA.Obj.{0}) [G.Small I]:(HX.Hom (X.pow I) (Y.pow I)) :=
  block fun _=>f
lemma legal_pow:Legal (@pow G kx C):=by unfold pow;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun w17 w18 _ _=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_block w17) (w16.reindex w18)) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)))) (plot_fun (fun w21 w22 w23 _=>((((w8.reindex w10).reindex w14).reindex w18).reindex w22)))) (plot_fun (fun w21 w22 w23 _=>(((w12.reindex w14).reindex w18).reindex w22)))))))))))))))
variable [G.Small I] [G.Small J] [G.Small K] {A:I→C.Obj} {B:J→C.Obj} {D:K→C.Obj}
@[simp] theorem eval_pow (f:(HX.Hom X Y)) (x:(X.pow I).El s) (i:I) :
    (f.pow I x).eval i=f (x.eval i):=eval_block (legal_fun fun J _ _=>legal_auto X J) (legal_fun fun J _ _=>legal_auto Y J) (legal_fun fun J _ _=>legal_auto f J)
@[simp] theorem pow_single (f:(HX.Hom X Y)) (x:X.El s) (i:I) :
    f.pow I (single (fun _=>X) i x)=single (fun _=>Y) i (f x):=block_single (legal_fun fun J _ _=>legal_auto X J) (legal_fun fun J _ _=>legal_auto Y J) (legal_fun fun J _ _=>legal_auto f J)
lemma pow_comp (g:(HX.Hom Y Z)) (f:(HX.Hom X Y)) :
    (g.pow I).comp (f.pow I)=(g.comp f).pow I:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp
@[simp] theorem pow_id:(id X).pow I=id _:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp
@[simp] theorem pow_zero:(0:(HX.Hom X Y)).pow I=0:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp
lemma pow_add (f g:(HX.Hom X Y)):(f+g).pow I=f.pow I+g.pow I:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp
lemma pow_neg (f:(HX.Hom X Y)):(-f).pow I = -(f.pow I):=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp
lemma pow_sub (f g:(HX.Hom X Y)):(f-g).pow I=f.pow I - g.pow I:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp
@[simp] theorem pow_preimage (f:(HX.Hom X Y)) (V:Y.Sub) :
    (f.pow I).preimage (V.pow I)=(f.preimage V).pow I:=preimage_block_pi (legal_fun fun J _ _=>legal_auto X J) (legal_fun fun J _ _=>legal_auto Y J) (legal_fun fun J _ _=>legal_auto f J) (legal_fun fun J _ _=>legal_auto V J)
@[simp] theorem pow_image (f:(HX.Hom X Y)) (U:X.Sub) :
    (f.pow I).image (U.pow I)=(f.image U).pow I:=image_block_pi (legal_fun fun J _ _=>legal_auto X J) (legal_fun fun J _ _=>legal_auto Y J) (legal_fun fun J _ _=>legal_auto f J) (legal_fun fun J _ _=>legal_auto U J)
@[simp] theorem pow_ker (f:(HX.Hom X Y)):(f.pow I).ker=f.ker.pow I:=ker_block (legal_fun fun J _ _=>legal_auto X J) (legal_fun fun J _ _=>legal_auto Y J) (legal_fun fun J _ _=>legal_auto f J)
@[simp] theorem pow_range (f:(HX.Hom X Y)):(f.pow I).range=f.range.pow I:=range_block (legal_fun fun J _ _=>legal_auto X J) (legal_fun fun J _ _=>legal_auto Y J) (legal_fun fun J _ _=>legal_auto f J)
def matrix (m:∀ j i,(HX.Hom (A i) (B j))):(HX.Hom ((Obj.pi A)) ((Obj.pi B))) :=
  pi fun j=>copi (m j)
lemma legal_matrix:Legal (@matrix G kx C):=by unfold matrix;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun _ w14 _ _=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun _ w22 _ w24=>(plot_fun (fun w25 w26 _ w28=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi w25) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (plot_proof _)) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (plot_proof _)) ((w20.reindex w22).reindex w26))) (w24.reindex w26)) (plot_fun (fun w29 w30 _ w32=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_copi w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (plot_proof _)) (Plot.app ((w24.reindex w26).reindex w30) w32)) (((w20.reindex w22).reindex w26).reindex w30)) (Plot.app (w28.reindex w30) w32))))))))))))))))))))
def entry (f:(HX.Hom ((Obj.pi A)) ((Obj.pi B)))) (j:J) (i:I):(HX.Hom (A i) (B j)) :=
  (eval B j).comp (f.comp (single A i))
lemma legal_entry:Legal (@entry G kx C):=by unfold entry;exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_fun (fun w5 w6 w7 w8=>(plot_fun (fun w9 w10 w11 _=>(plot_fun (fun w13 w14 w15 _=>(plot_fun (fun w17 w18 w19 w20=>(plot_fun (fun w21 w22 w23 w24=>(plot_fun (fun w25 w26 w27 w28=>(plot_fun (fun w29 w30 w31 w32=>(plot_fun (fun w33 w34 w35 w36=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w33) (Plot.app (Plot.app (Plot.asLegal w20 w33) (Plot.app (legal_ieval_const w22 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33)))))) w36)) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w33) (Plot.app (Plot.asLegal w8 w33) (Plot.app (legal_ieval_const w10 w33) (Plot.app (legal_ieval_const w14 w33) (Plot.app (legal_ieval_const w18 w33) (Plot.app (legal_ieval_const w22 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33)))))))))) (plot_proof _)) (plot_fun (fun w37 w38 w39 w40=>(Plot.app (Plot.app (Plot.asLegal w24 w37) (Plot.app (legal_ieval_const w26 w37) (Plot.app (legal_ieval_const w30 w37) (Plot.app (legal_ieval_const w34 w37) (Plot.app (legal_ieval_const w38 w37) (plot_id w37)))))) w40))))) (Plot.app (Plot.app (Plot.asLegal w24 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33))))) (Plot.app (Plot.asLegal w32 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval w33) (Plot.app (Plot.asLegal w8 w33) (Plot.app (legal_ieval_const w10 w33) (Plot.app (legal_ieval_const w14 w33) (Plot.app (legal_ieval_const w18 w33) (Plot.app (legal_ieval_const w22 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33)))))))))) (plot_proof _)) (Plot.app (Plot.asLegal w24 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33)))))) (Plot.app (Plot.asLegal w32 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w33) (Plot.app (Plot.app (Plot.asLegal w20 w33) (Plot.app (legal_ieval_const w22 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33)))))) w36)) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w33) (Plot.app (Plot.asLegal w4 w33) (Plot.app (legal_ieval_const w6 w33) (Plot.app (legal_ieval_const w10 w33) (Plot.app (legal_ieval_const w14 w33) (Plot.app (legal_ieval_const w18 w33) (Plot.app (legal_ieval_const w22 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33))))))))))) (plot_proof _)) (Plot.app (Plot.asLegal w20 w33) (Plot.app (legal_ieval_const w22 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33)))))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w33) (Plot.app (Plot.asLegal w8 w33) (Plot.app (legal_ieval_const w10 w33) (Plot.app (legal_ieval_const w14 w33) (Plot.app (legal_ieval_const w18 w33) (Plot.app (legal_ieval_const w22 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33)))))))))) (plot_proof _)) (Plot.app (Plot.asLegal w24 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33))))))) (Plot.app (Plot.asLegal w28 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single w33) (Plot.app (Plot.asLegal w4 w33) (Plot.app (legal_ieval_const w6 w33) (Plot.app (legal_ieval_const w10 w33) (Plot.app (legal_ieval_const w14 w33) (Plot.app (legal_ieval_const w18 w33) (Plot.app (legal_ieval_const w22 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33))))))))))) (plot_proof _)) (Plot.app (Plot.asLegal w20 w33) (Plot.app (legal_ieval_const w22 w33) (Plot.app (legal_ieval_const w26 w33) (Plot.app (legal_ieval_const w30 w33) (Plot.app (legal_ieval_const w34 w33) (plot_id w33))))))) w36))))))))))))))))))))))
variable {m:∀ j i,(HX.Hom (A i) (B j))}
private lemma hcopi (hA:Legal A) (hB:Legal B) (hm:Legal m) :
    Legal (fun j=>copi (m j)) :=
  legal_fun fun P _ a=>(((((legal_copi P).app (legal_auto I P)).app
    (plot_proof fun _ => ‹G.Small I›)).app ((hB P).app a)).app (hA P)).app ((hm P).app a)
private lemma hentry (f:HX.Hom (Obj.pi A) (Obj.pi B)) (hA:Legal A) (hB:Legal B) :
    Legal f.entry :=
  fun P=>(((((((legal_entry P).app (legal_auto I P)).app (legal_auto J P)).app
    (plot_proof fun _ => ‹G.Small I›)).app (plot_proof fun _ => ‹G.Small J›)).app
    (hA P)).app (hB P)).app (legal_auto f P)
lemma eval_matrix [s.q.Small I] {x:(Obj.pi A).El s} {j:J}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) (hm:Legal m:=by assumption) :
    (matrix m x).eval j=Obj.El.sum fun i=>m j i (x.eval i):=by rw [matrix,eval_pi hB (hcopi hA hB hm),copi_apply hA (fun P=>(hm P).app (legal_auto j P))]
@[simp] theorem eval_matrix_single {j:J} {i:I} {x:(A i).El s}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) (hm:Legal m:=by assumption) :
    (matrix m (single A i x)).eval j=m j i x:=by rw [matrix,eval_pi hB (hcopi hA hB hm),copi_single hA (fun P=>(hm P).app (legal_auto j P))]
variable (f g:(HX.Hom ((Obj.pi A)) ((Obj.pi B)))) (j:J) (i:I)
lemma entry_apply (x:(A i).El s) :
    f.entry j i x=(f (single A i x)).eval j:=by simp [entry]
@[simp] theorem entry_zero:(0:(HX.Hom (Obj.pi A) (Obj.pi B))).entry j i=0:=by
  apply Hom.ext;intro x;simp [entry_apply]
@[simp] theorem entry_add:(f+g).entry j i=f.entry j i+g.entry j i:=by
  apply Hom.ext;intro x;simp [entry_apply]
@[simp] theorem entry_neg:(-f).entry j i = -(f.entry j i):=by
  apply Hom.ext;intro x;simp [entry_apply]
@[simp] theorem entry_sub:(f-g).entry j i=f.entry j i - g.entry j i:=by
  apply Hom.ext;intro x;simp [entry_apply]
lemma entry_ext {f g:(HX.Hom ((Obj.pi A)) ((Obj.pi B)))}
    (h:∀ j i,f.entry j i=g.entry j i) (hA:Legal A:=by assumption):f=g :=
  pi_left_ext (fun i=>pi_ext (fun j=>h j i)) hA
@[simp] theorem entry_matrix {j:J} {i:I}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) (hm:Legal m:=by assumption) :
    (matrix m).entry j i=m j i:=by apply Hom.ext;intro x;rw [entry_apply,eval_matrix_single]
@[simp] theorem matrix_entry {f:(HX.Hom ((Obj.pi A)) ((Obj.pi B)))}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption):matrix f.entry=f :=
  entry_ext (fun _ _=>entry_matrix hA hB (hentry f hA hB)) hA
lemma eval_eq [s.q.Small I] (x:(Obj.pi A).El s)
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) :
    (f x).eval j=Obj.El.sum fun i=>f.entry j i (x.eval i):=by rw [← eval_matrix hA hB (hentry f hA hB),matrix_entry]
lemma entry_comp {g:(HX.Hom (Obj.pi B) (Obj.pi D))} {f:(HX.Hom (Obj.pi A) (Obj.pi B))} {k:K} {i:I}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) (hD:Legal D:=by assumption) :
    (g.comp f).entry k i=(HX.Hom.sum (fun j=>(g.entry k j).comp (f.entry j i))):=by
  apply Hom.ext;intro x
  rw [entry_apply,comp_apply,g.eval_eq,sum_apply]
  · simp [entry_apply]
  · exact legal_fun fun P _ a=>(((((legal_comp P).app (legal_auto (A i) P)).app
      ((hB P).app a)).app (legal_auto (D k) P)).app
      (((hentry g hB hD P).app (legal_auto k P)).app a)).app
      (((hentry f hA hB P).app a).app (legal_auto i P))
@[simp] theorem entry_pow_comp (g:(HX.Hom Y Z)) (f:(HX.Hom (Obj.pi A) (Y.pow J))) :
    ((g.pow J).comp f).entry j i=g.comp (f.entry j i):=by apply Hom.ext;intro x;simp [entry_apply]
@[simp] theorem entry_comp_pow (g:(HX.Hom (Y.pow I) (Obj.pi B))) (f:(HX.Hom X Y)) :
    (g.comp (f.pow I)).entry j i=(g.entry j i).comp f:=by apply Hom.ext;intro x;simp [entry_apply]
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Hom
open Obj
variable {X Y:C.Obj}
lemma range_bot_iff {f:(HX.Hom X Y)}:f.range = ⊥ ↔ f=0:=by
  constructor
  · intro h;apply Hom.ext;intro x;simpa only [h,Sub.mem_bot,zero_apply] using f.apply_mem_range x
  · rintro rfl;apply Sub.ext;intro x;simp [Hom.mem_range,eq_comm]
lemma rank_eq_zero {f:(HX.Hom X Y)}:f.rank=0↔f=0:=by
  rw [rank,Sub.dim_eq_zero,range_bot_iff]
lemma rank_zero:(0:(HX.Hom X Y)).rank=0:=rank_eq_zero.2 rfl
variable [G.Small I]
open Classical in
def partSum (f:I→((HX.Hom X Y))) (p:IPred I):(HX.Hom X Y) :=
  (HX.Hom.sum (fun i=>if i∈p then f i else 0))
open scoped Classical in
lemma legal_partSum:Legal (@partSum G kx C):=by unfold partSum;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 w15 _=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (plot_proof fun i=>w15 (ieval w18 (ieval w22 i)))) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (((w12.reindex w14).reindex w18).reindex w22)) (plot_fun (fun w25 w26 _ w28=>(plot_ite (Plot.app (legal_truth w25) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w25) ((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) (legal_auto _ w25)) (w24.reindex w26)) w28)) (Plot.app ((w20.reindex w22).reindex w26) w28) (Plot.app (Plot.app (legal_zero w25) (((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)) ((((w12.reindex w14).reindex w18).reindex w22).reindex w26)))))))))))))))))))
@[simp] theorem partSum_emptyP (f:I→((HX.Hom X Y))):partSum f IPred.emptyP=0:=by simp [partSum]
@[simp] theorem partSum_fullP (f:I→((HX.Hom X Y))):partSum f IPred.fullP=sum f:=by simp [partSum]
lemma partSum_plus (f:I→((HX.Hom X Y))) {p:IPred I} {i:I} (hi:i∉p)
    (hf:Legal f:=by exact (fun w0=>(hf w0))):partSum f (IPred.plus i p)=f i+partSum f p:=by
  classical
  unfold partSum
  rw [←sum_ite_eq i f, ←sum_add]
  · apply sum_congr;intro j
    by_cases h:j=i
    · subst j;simp [hi]
    · simp [h]
  · exact legal_fun fun J _ a=>plot_ite ((((legal_internal_eq J).app (legal_auto I J)).app a).app
      (legal_auto i J)) ((hf J).app a) (((legal_zero J).app (legal_auto X J)).app (legal_auto Y J))
  · exact legal_fun fun J _ a=>plot_ite ((legal_truth J).app ((legal_ieval_const p J).app a))
      ((hf J).app a) (((legal_zero J).app (legal_auto X J)).app (legal_auto Y J))
lemma ipred_constant (u:IPred I→((HX.Hom X Y)))
    (step:∀ p i,i∉p→u (IPred.plus i p)=u p)
    (hu:Legal u:=by exact (by assumption)):u IPred.fullP=u IPred.emptyP:=by
  have h:=ipred_telescope (fun p=>(u p - u IPred.emptyP).rank)
    (fun p i hi=>by rw [step p i hi])
    (legal_fun fun J x a=>(((legal_rank J).app (legal_auto X J)).app (legal_auto Y J)).app
      (((((legal_sub J).app (legal_auto X J)).app (legal_auto Y J)).app ((hu J).app a)).app
        ((hu J).app (legal_auto IPred.emptyP J))))
  rw [sub_self,rank_zero] at h
  exact sub_eq_zero.mp (rank_eq_zero.mp (le_antisymm h (rank_nonneg _)))
lemma sum_of_steps (u:IPred I→((HX.Hom X Y))) (f:I→((HX.Hom X Y)))
    (step:∀ p i,i∉p→u (IPred.plus i p)=f i+u p)
    (hu:Legal u:=by assumption) (hf:Legal f:=by assumption) :
    u IPred.fullP=sum f+u IPred.emptyP:=by
  have h:=ipred_constant (fun p=>u p - partSum f p)
    (fun p i hi=>by rw [step p i hi,partSum_plus f hi,add_sub_add_left_eq_sub])
    (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_sub w1) (legal_auto X w1)) (legal_auto Y w1)) (Plot.app (hu w1) w4)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_partSum w1) (legal_auto I w1)) (legal_auto X w1)) (legal_auto Y w1)) (plot_proof fun _ => ‹G.Small I›)) (hf w1)) w4)))))
  rw [partSum_fullP,partSum_emptyP,sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
namespace Obj
class Lucid (X:C.Obj):Prop where den (X):X.den = ⊥
class Whole (X:C.Obj):Prop extends Lucid X where le (X) (U:C.Zone X.wire):U≤X.num
instance [X.Lucid] [Y.Lucid]:Lucid (no_index ((HX.Obj.prod X Y))):=⟨by
  change X.den.prod Y.den = ⊥
  apply Zone.ext;intro x;simp [Lucid.den X,Lucid.den Y,Pin.ext_iff]⟩
instance [X.Whole] [Y.Whole]:Whole (no_index ((HX.Obj.prod X Y))) where
  le U:=by
    change U≤X.num.prod Y.num
    intro t z hz
    exact Zone.mem_prod.mpr ⟨Whole.le X _ (Zone.act_mem_image (Knobs.fst ..) hz),
      Whole.le Y _ (Zone.act_mem_image (Knobs.snd ..) hz)⟩
section
variable [X.Lucid] [Y.Lucid] [Z.Lucid]
lemma Lucid.dim (X:C.Obj) [X.Lucid]:X.dim=X.num.dim:=by
  simp [Obj.dim,Sub.dim,Lucid.den]
lemma Sub.dim_zone (U:X.Sub):U.dim=U.zone.dim:=by
  simp [Sub.dim,Lucid.den]
namespace El
def raw (x:X.El s):C.Pin s X.wire :=
  Obj.lift (fun p _=>p) (by simp [Lucid.den,sub_eq_zero]) x
@[simp] theorem raw_view (p:C.Pin s X.wire) (h):(X.view p h).raw=p:=rfl
@[simp] theorem raw_num (x:X.El s):((X.num).contains x.raw):=by
  induction x using El.ind;assumption
@[simp] theorem view_raw (x:X.El s):X.view _ x.raw_num=x:=by
  induction x using El.ind;rfl
lemma legal_raw:Legal (@raw G kx C s):=by
  refine fun _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ hx => ?_
  obtain ⟨p,hp,h,rfl⟩:=plot_el hx
  exact hp
@[simp] theorem raw_inj {x y:X.El s}:x.raw=y.raw↔x=y:=by
  induction x using El.ind;induction y using El.ind;simp [Lucid.den,sub_eq_zero]
@[simp] theorem raw_zero:(0:X.El s).raw=0:=rfl
@[simp] theorem raw_add (x y:X.El s):(x+y).raw=x.raw+y.raw:=by
  induction x using El.ind;induction y using El.ind;rfl
@[simp] theorem raw_neg (x:X.El s):(-x).raw = -x.raw:=by
  induction x using El.ind;rfl
@[simp] theorem raw_sub (x y:X.El s):(x-y).raw=x.raw - y.raw:=by
  induction x using El.ind;induction y using El.ind;rfl
@[simp] theorem raw_fst (z:((HX.Obj.prod X Y)).El s):z.fst.raw=z.raw.fst:=by
  induction z using El.ind;rfl
@[simp] theorem raw_snd (z:((HX.Obj.prod X Y)).El s):z.snd.raw=z.raw.snd:=by
  induction z using El.ind;rfl
@[simp] theorem raw_pair (x:X.El s) (y:Y.El s):(x.pair y).raw=x.raw.pair y.raw:=by
  induction x using El.ind;induction y using El.ind;rfl
@[simp] theorem raw_hom {f} (h:Descends X Y f) (x:X.El s) :
    (h.hom x).raw=C.act f x.raw:=by
  induction x using El.ind;simp
@[simp] theorem raw_sub_mem (x:X.El s) (U:X.Sub):((U.zone).contains x.raw)↔((U).contains x):=by
  induction x using El.ind;simp
end El
end
variable (X Y) [X.Whole] [Y.Whole]
def subzone (U:C.Zone X.wire):X.Sub :=
  ⟨U,by rw [Lucid.den];exact bot_le,Whole.le X U⟩
lemma legal_subzone:Legal (@subzone G kx C):=by unfold subzone;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ _=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk w9) ((w4.reindex w6).reindex w10)) w12) (plot_proof _)) (plot_proof _)))))))))
@[simp] theorem zone_subzone (U):(X.subzone U).zone=U:=rfl
@[simp] theorem dim_subzone (U):(X.subzone U).dim=U.dim:=Sub.dim_zone _
@[simp] theorem mem_subzone (U) (x:X.El s):((X.subzone U).contains x)↔((U).contains x.raw) :=
  (El.raw_sub_mem x _).symm
lemma descends (f):Descends X Y f :=
  ⟨Whole.le Y _,by rw [Lucid.den X,Zone.image_bot];exact bot_le⟩
def byMap (f:kx.Arr X.wire Y.wire):(HX.Hom X Y):=(X.descends Y f).hom
lemma legal_byMap:Legal (@byMap G kx C):=by unfold byMap;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun _ w14 _ _=>(plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) w20) (plot_proof _)))))))))))))
@[simp] theorem raw_byMap (f) (x:X.El s) :
    (X.byMap Y f x).raw=C.act f x.raw:=El.raw_hom _ _
@[simp] theorem zone_byMap_image (f) (U:X.Sub) :
    ((X.byMap Y f).image U).zone=U.zone.image f:=by
  simp [byMap,Descends.zone_image,Lucid.den]
lemma byMap_comp (Z:C.Obj) [Z.Whole] (f) (g) :
    X.byMap Z (Knobs.Arr.comp g f)=(Y.byMap Z g).comp (X.byMap Y f):=by
  apply Hom.ext;intro;rw [← El.raw_inj];simp
@[simp] theorem byMap_id:X.byMap X (Knobs.id _)=Hom.id X:=rfl
@[simp] theorem byMap_zero:X.byMap Y 0=0:=rfl
@[simp] theorem byMap_add (f g) :
    X.byMap Y (f+g)=X.byMap Y f+X.byMap Y g:=by
  apply Hom.ext;intro
  apply El.raw_inj.mp;rw [Hom.add_apply];simp
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.IsWeight
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {A B:kx.Wire}
variable {w:∀ {A},C.Zone A→G.R}
variable (hw:IsWeight (@w))
include hw
lemma ker_le (U:C.Zone A) (f:kx.Arr A B):w (U.ker f)≤w U :=
  (le_add_of_nonneg_right (hw.nonneg _)).trans (hw.grade U f)
lemma grade_whereIn (U:C.Zone A) (f:kx.Arr A B) (V:C.Zone B) :
    w (U.whereIn f V)+w (U.image f⊔V)≤w U+w V:=by
  let g:=f.comp (Knobs.fst A B) - Knobs.snd A B
  have e:(U.prod V).image g=U.image f⊔V:=by
    apply Zone.ext;intro x
    simp [g,Zone.mem_image,Zone.mem_sup,Pin.exists_pair]
    constructor
    · rintro ⟨a,b,⟨ha,hb⟩,rfl⟩
      exact ⟨a,ha,_,V.neg_mem hb,(sub_eq_add_neg ..).symm⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨_,_,⟨ha,V.neg_mem hb⟩,by simp⟩
  rw [← e,← hw.prod U V]
  refine le_trans (add_le_add ?_ le_rfl) (hw.grade _ g)
  exact hw.image_le _ (Knobs.fst A B)
lemma whereIn_le (U:C.Zone A) (f:kx.Arr A B) (V:C.Zone B) :
    w (U.whereIn f V)≤w U+w V :=
  (le_add_of_nonneg_right (hw.nonneg _)).trans (hw.grade_whereIn U f V)
lemma submod (U V:C.Zone A) :
    w (U⊓V)+w (U⊔V)≤w U+w V:=by
  have e:U⊓V=U.whereIn (Knobs.id A) V:=by apply Zone.ext;intro x;simp
  rw [e]
  have j:U.image (Knobs.id A)=U:=by apply Zone.ext;intro x;simp [Zone.mem_image,Zone.mem_sup]
  simpa only [j] using hw.grade_whereIn U (Knobs.id A) V
lemma inf_le (U V:C.Zone A):w (U⊓V)≤w U+w V :=
  (le_add_of_nonneg_right (hw.nonneg _)).trans (hw.submod U V)
lemma sup_le (U V:C.Zone A):w (U⊔V)≤w U+w V :=
  (le_add_of_nonneg_left (hw.nonneg _)).trans (hw.submod U V)
lemma image_zero {U:C.Zone A} (hu:w U=0) (f:kx.Arr A B) :
    w (U.image f)=0:=(hw.nonneg _).antisymm' ((hw.image_le ..).trans_eq hu)
lemma ker_zero {U:C.Zone A} (hu:w U=0) (f:kx.Arr A B) :
    w (U.ker f)=0:=(hw.nonneg _).antisymm' ((hw.ker_le ..).trans_eq hu)
lemma prod_zero {U:C.Zone A} {V:C.Zone B} (hu:w U=0) (hv:w V=0) :
    w (U.prod V)=0:=by rw [hw.prod,hu,hv,add_zero]
lemma whereIn_zero {U:C.Zone A} {V:C.Zone B} (hu:w U=0) (hv:w V=0)
    (f:kx.Arr A B):w (U.whereIn f V)=0 :=
  (hw.nonneg _).antisymm' ((hw.whereIn_le ..).trans_eq (by rw [hu,hv,add_zero]))
lemma inf_zero {U V:C.Zone A} (hu:w U=0) (hv:w V=0):w (U⊓V)=0 :=
  (hw.nonneg _).antisymm' ((hw.inf_le ..).trans_eq (by rw [hu,hv,add_zero]))
lemma sup_zero {U V:C.Zone A} (hu:w U=0) (hv:w V=0):w (U⊔V)=0 :=
  (hw.nonneg _).antisymm' ((hw.sup_le ..).trans_eq (by rw [hu,hv,add_zero]))
lemma pi_zero {I:NSA.Obj.{0}} [G.Small I] {W:I→kx.Wire}
    {U:∀ i,C.Zone (W i)} (h:∀ i,w (U i)=0)
    (hW:Legal W:=by assumption) (hU:Legal U:=by assumption) :
    w (Zone.pi U)=0:=by rw [hw.pi U hW hU];simp [h,Scale.sum_const]
end OAI.NumberTheory.RankCircuits.HX.IsWeight
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Tiny NSA.ShelfModel NSA.Transfer
namespace Slot
def Cell (s:Slot) (l r:(fixed ℝ)):Prop:=s.a≤l∧l≤r∧r ≤ s.b
def clip (s:Slot) (x:(fixed ℝ)):(fixed ℝ):=min s.b (max s.a x)
def muOn (s:Slot) (l r:(fixed ℝ)):(fixed ℝ) :=
  s.t*(hlog (s.clip r) - hlog (s.clip l))
def nuOn (s:Slot) (l r:(fixed ℝ)):(fixed ℝ) :=
  s.t*((s.clip l)⁻¹ - (s.clip r)⁻¹)
private lemma logQuotient {x y:Hy ℝ}:0<x→0<y→hlog (y/x)=hlog y - hlog x:=by
  refine zc fun _=>zx x (zs ℝ) fun a ha=>zx y (zs ℝ) fun b hb =>
    zb (zf (zh (plt (zs (0:ℝ)) ha) (zh (plt (zs (0:ℝ)) hb)
      (ze (Lift.rep_map Real.log (pd hb ha))
        (ps (Lift.rep_map Real.log hb) (Lift.rep_map Real.log ha))))) ?_)
  exact fun i p q=>Real.log_div q.ne' p.ne'
private lemma logTransfer {x y:Hy ℝ}:0<x→x≤y→hlog x≤hlog y:=by
  refine zc fun _=>zx x (zs ℝ) fun a ha=>zx y (zs ℝ) fun b hb =>
    zb (zf (zh (plt (zs (0:ℝ)) ha) (zh (ple ha hb)
      (ple (Lift.rep_map Real.log ha) (Lift.rep_map Real.log hb)))) ?_)
  exact fun i p h=>Real.log_le_log p h
private lemma logSpan (s:Slot):hlog (s.b/s.a)=s.ell:=by
  refine zc fun _=>zx s (zs Stamp) fun x hx=>zb (zf (ze
    (Lift.rep_map Real.log (pd (Lift.rep_map Band.b (Lift.rep_map Stamp.toBand hx))
      (Lift.rep_map Band.a (Lift.rep_map Stamp.toBand hx))))
    (Lift.rep_map Band.ell (Lift.rep_map Stamp.toBand hx))) ?_)
  exact fun _=>rfl
lemma full (s:Slot):s.Cell s.a s.b:=⟨le_rfl,s.lt.le,le_rfl⟩
lemma clip_bounds (s:Slot) (x:(fixed ℝ)):s.a ≤ s.clip x∧s.clip x ≤ s.b :=
  ⟨le_min s.lt.le (le_max_left ..),min_le_left ..⟩
variable {s:Slot} {l m r:(fixed ℝ)}
lemma clip_fix (h:s.a≤l) (e:l ≤ s.b):s.clip l=l:=by unfold clip;rw [max_eq_right h,min_eq_right e]
lemma Cell.clip_left (c:s.Cell l r):s.clip l=l:=clip_fix c.1 (c.2.1.trans c.2.2)
lemma Cell.clip_right (c:s.Cell l r):s.clip r=r:=clip_fix (c.1.trans c.2.1) c.2.2
lemma Cell.muOn (c:s.Cell l r):s.muOn l r=s.t*hlog (r/l):=by
  rw [Slot.muOn,c.clip_left,c.clip_right]
  have l0:0<l:=s.a_pos.trans_le c.1
  have r0:0<r:=l0.trans_le c.2.1
  rw [logQuotient l0 r0]
lemma Cell.nuOn (c:s.Cell l r):s.nuOn l r=s.t*(l⁻¹ - r⁻¹):=by
  rw [Slot.nuOn,c.clip_left,c.clip_right]
lemma muOn_full (s:Slot):s.muOn s.a s.b=s.mu:=by
  rw [s.full.muOn,mu]
  rw [logSpan]
lemma nuOn_full (s:Slot):s.nuOn s.a s.b=s.nu:=s.full.nuOn
lemma muOn_add (s:Slot) (l m r:(fixed ℝ)) :
    s.muOn l m+s.muOn m r=s.muOn l r:=by unfold muOn;ring
lemma nuOn_add (s:Slot) (l m r:(fixed ℝ)) :
    s.nuOn l m+s.nuOn m r=s.nuOn l r:=by unfold nuOn;ring
lemma muOn_self (s:Slot) (l:(fixed ℝ)):s.muOn l l=0:=by simp [muOn]
lemma nuOn_self (s:Slot) (l:(fixed ℝ)):s.nuOn l l=0:=by simp [nuOn]
lemma clip_mono (s:Slot) (h:l≤r):s.clip l ≤ s.clip r:=min_le_min le_rfl (max_le_max le_rfl h)
lemma muOn_nonneg (s:Slot) (h:l≤r):0 ≤ s.muOn l r:=by
  apply mul_nonneg s.t_pos.le
  have p:=s.a_pos.trans_le (s.clip_bounds l).1
  have h':=s.clip_mono h
  rw [sub_nonneg]
  exact logTransfer p h'
lemma nuOn_nonneg (s:Slot) (h:l≤r):0 ≤ s.nuOn l r:=by
  apply mul_nonneg s.t_pos.le
  exact sub_nonneg.mpr ((inv_le_inv₀ (s.a_pos.trans_le (s.clip_bounds r).1) (s.a_pos.trans_le (s.clip_bounds l).1)).mpr (s.clip_mono h))
private lemma width (p:0<l) (q:0<r) :
    r - l≤r*hlog (r/l)∧l*hlog (r/l)≤r - l:=by
  let core (x y:Hy ℝ):Prop :=
    x - y≤x*hlog (x/y)∧y*hlog (x/y)≤x-y
  suffices aux:0<l→0<r→core r l from aux p q
  refine zc fun _=>zx l (zs ℝ) fun a ha=>zx r (zs ℝ) fun b hb =>
    zb (zf (zh (plt (zs (0:ℝ)) ha) (zh (plt (zs (0:ℝ)) hb)
      (za (ple (ps hb ha) (pm hb (Lift.rep_map Real.log (pd hb ha))))
          (ple (pm ha (Lift.rep_map Real.log (pd hb ha))) (ps hb ha))))) ?_)
  intro i u v
  constructor
  · apply (div_le_iff₀' v).mp
    rw [sub_div,div_self v.ne']
    simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos v u)
  · apply (le_div_iff₀' u).mp
    rw [sub_div,div_self u.ne']
    exact Real.log_le_sub_one_of_pos (div_pos v u)
lemma Cell.width (c:s.Cell l r) :
    s.t*(r-l)≤r*s.muOn l r∧l*s.muOn l r ≤ s.t*(r-l):=by
  rw [c.muOn]
  have p:=s.a_pos.trans_le c.1
  have w:=Slot.width p (p.trans_le c.2.1)
  constructor
  · rw [mul_left_comm r]
    exact mul_le_mul_of_nonneg_left w.1 s.t_pos.le
  · rw [mul_left_comm l]
    exact mul_le_mul_of_nonneg_left w.2 s.t_pos.le
lemma Cell.ratio (c:s.Cell l r) :
    l*s.nuOn l r ≤ s.muOn l r∧s.muOn l r≤r*s.nuOn l r:=by
  rw [c.nuOn]
  have l0:0<l:=s.a_pos.trans_le c.1
  have r0:0<r:=l0.trans_le c.2.1
  rw [show l*(s.t*(l⁻¹ - r⁻¹))=s.t*(r-l)/r by field_simp,
      show r*(s.t*(l⁻¹ - r⁻¹))=s.t*(r-l)/l by field_simp]
  exact ⟨(div_le_iff₀' r0).mpr c.width.1,(le_div_iff₀' l0).mpr c.width.2⟩
lemma Cell.mu_le (c:s.Cell l r):s.muOn l r≤(s.t/s.a)*(r-l):=by
  rw [div_mul_eq_mul_div,le_div_iff₀' s.a_pos]
  exact (mul_le_mul_of_nonneg_right c.1 (s.muOn_nonneg c.2.1)).trans c.width.2
lemma abs_muOn (s:Slot) (l r:(fixed ℝ)) : |s.muOn l r| ≤ s.mu:=by
  have bounds (x:(fixed ℝ)) :
      hlog s.a≤hlog (s.clip x)∧hlog (s.clip x)≤hlog s.b:=by
    have p:=s.a_pos
    have h:=s.clip_bounds x
    exact ⟨logTransfer p h.1,logTransfer (p.trans_le h.1) h.2⟩
  rw [← muOn_full,muOn,muOn,s.full.clip_left,s.full.clip_right]
  rw [abs_mul,abs_of_pos s.t_pos]
  apply mul_le_mul_of_nonneg_left _ s.t_pos.le
  rw [abs_le,neg_sub]
  exact ⟨sub_le_sub (bounds r).1 (bounds l).2,sub_le_sub (bounds r).2 (bounds l).1⟩
lemma abs_nuOn (s:Slot) (l r:(fixed ℝ)) : |s.nuOn l r| ≤ s.nu:=by
  have bounds (x:(fixed ℝ)) :
      s.b⁻¹≤(s.clip x)⁻¹∧(s.clip x)⁻¹ ≤ s.a⁻¹:=by
    have h:=s.clip_bounds x
    have p:=s.a_pos.trans_le h.1
    exact ⟨(inv_le_inv₀ (p.trans_le h.2) p).mpr h.2,(inv_le_inv₀ p s.a_pos).mpr h.1⟩
  unfold nuOn nu
  rw [abs_mul,abs_of_pos s.t_pos]
  apply mul_le_mul_of_nonneg_left _ s.t_pos.le
  rw [abs_le,neg_sub]
  exact ⟨sub_le_sub (bounds l).1 (bounds r).2,sub_le_sub (bounds l).2 (bounds r).1⟩
def trim (s:Slot) (l r:Hy ℝ):Slot :=
  if h:s.a≤l∧l<r∧r ≤ s.b then
    mk (HB.mk l r (s.a_pos.trans_le h.1) h.2.1) s.t s.t_pos
      (by rw [HB.b_mk,HB.a_mk];exact h.2.2.trans (s.b_le.trans
        (mul_le_mul_of_nonneg_left h.1 (by norm_num))))
  else s
lemma trim_t (s:Slot) (l r:Hy ℝ):(s.trim l r).t=s.t:=by
  unfold trim
  split
  · exact t_mk ..
  · rfl
lemma trim_le (s:Slot) (l r:Hy ℝ):s.trim l r ≤ s:=by
  rw [le_def,trim_t,HB.subset]
  refine ⟨?_,le_rfl⟩
  unfold trim
  split
  · rename_i h
    rw [I_mk,HB.a_mk,HB.b_mk]
    exact ⟨h.1,h.2.2⟩
  · exact ⟨le_rfl,le_rfl⟩
lemma Cell.trim (c:s.Cell l r) (h:l<r) :
    (s.trim l r).a=l∧(s.trim l r).b=r:=by
  unfold Slot.trim
  rw [dif_pos (And.intro c.1 ⟨h,c.2.2⟩)]
  simp [a,b]
lemma Cell.trim_mu (c:s.Cell l r) (h:l<r) :
    (s.trim l r).mu=s.muOn l r:=by
  rw [← muOn_full,(full _).muOn,c.muOn,(c.trim h).1,(c.trim h).2,trim_t]
lemma Cell.trim_nu (c:s.Cell l r) (h:l<r) :
    (s.trim l r).nu=s.nuOn l r:=by
  rw [nu,c.nuOn,(c.trim h).1,(c.trim h).2,trim_t]
lemma Mod.trim {g:Scale} (hs:s.Mod g) (l r:(fixed ℝ)) :
    (s.trim l r).Mod g:=by
  have h:=HB.subset.mp ((le_def ..).mp (trim_le s l r)).1
  have mt:g.Mod 2:=by simpa only [one_add_one_eq_two] using g.mod_one.add g.mod_one
  refine ⟨Scale.Mod.of_between (mt.mul hs.1) (s.trim l r).a_pos.le ?_,
    Scale.Mod.of_between hs.2.1 (inv_nonneg.mpr (s.trim l r).a_pos.le)
      ((inv_le_inv₀ (s.trim l r).a_pos s.a_pos).mpr h.1), ?_⟩
  · exact (s.trim l r).lt.le.trans (h.2.trans s.b_le)
  · rw [trim_t];exact hs.2.2
end Slot
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Growth
class Fits (S:NSA.Obj.{0}) (n:(fixed ℕ)):Prop where
  large:(Much 2 1 ((n:(fixed ℝ))))
  small:(Much 2 (hlog (hcard S)) ((n:(fixed ℝ))))
def opObj (S:NSA.Obj.{0}) (K G:Type) [Field K]:NSA.Obj :=
  HMatrix S S (MonoidAlgebra K G)
abbrev Op (S:NSA.Obj.{0}) (K G:Type) [Field K]:=(opObj S K G).El
namespace Op
variable {S:NSA.Obj.{0}} {K G:Type} [Field K]
def coeff (A:Op S K G) (i j:S) (g:Hy G):Hy K :=
  (Prog.read ((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G) (fun ρ=>K) (fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2) (push _ (fun ρ=>G) _ (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>ρ.1.2) _ (push _ (fun ρ=>Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (i)) (j)) (g)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zd (i) (w2.reidx w3) (fun w6 w7 w8=>(zd (j) ((w2.reidx w3).reidx w6) (fun w9 w10 w11=>(zx (g) (zs (G)) (fun w12 w13=>(zb (zg (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) w13) (zs (K)))))))))))))))))
lemma ext {A B:Op S K G}:(∀ i j g,A.coeff i j g=B.coeff i j g)→A=B:=by
  (suffices q7:∀ {S:Type} {A B:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(A i j).coeff g=(B i j).coeff g)→A=B by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zd (B) (zt (zm (zm zk (w2.reidx w3)) (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zh (zl ((w2.reidx w3).reidx w6) (fun w9 w10 w11 w12=>(zl (((w2.reidx w3).reidx w6).reidx w10) (fun w13 w14 w15 w16=>(zl (zs (G)) (fun w17 w18 w19 w20=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) ((((w5.reidx w6).reidx w10).reidx w14).reidx w18)) ((w12.reidx w14).reidx w18)) (w16.reidx w18)) w20)) (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) (((w8.reidx w10).reidx w14).reidx w18)) ((w12.reidx w14).reidx w18)) (w16.reidx w18)) w20))))))))) (ze (w5.reidx w6) w8)) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro S A B
  intro h
  ext
  exact h ..
instance [HIdx S] [Group G]:Ring (Op S K G) :=
  show Ring (HMatrix S S (MonoidAlgebra K G)) from inferInstance
def Integral (A:Op S K G):Prop :=
  (readProp ((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g)) (push _ (fun ρ=>Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)))
def IntegralAt {p:Nat.Primes} (v:FinEmb K p) (A:Op S K G):Prop :=
  (readProp ((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1) (push _ (fun ρ=>Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)))
def Bdd (A:Op S K G) (c:(fixed ℝ)):Prop :=
  (readProp ((_:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ℝ) (fun ρ=>∀ (i j:ρ.1.1.2) (g:G) (v:Arch K), ‖v ((ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (c)))
def logHouse (A:Op S K G):(fixed ℝ) :=
  (Prog.read ((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ=>ℝ) (fun ρ=>sInf {c | 0≤c ∧ ∀ (i j:ρ.1.2) (g:G) (v:Arch K), ‖v ((ρ.2 i j).coeff g)‖ ≤ Real.exp c}) (push _ (fun ρ=>Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zs (ℝ)))))))))))
def cost (n:(fixed ℕ)) (A:Op S K G):ℝ:=sts (A.logHouse/(n:(fixed ℝ)))
def Supported (A:Op S K G) (s:Set G):Prop :=
  (readProp ((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s) (push _ (fun ρ=>Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)))
def FiniteSupport (A:Op S K G):Prop:=∃ s:Set G,s.Finite∧A.Supported s
structure Good (n:(fixed ℕ)) (A:Op S K G):Prop where
  supp:A.FiniteSupport
  integral:A.Integral
  bound:(Grow 2 A.logHouse ((n:(fixed ℝ))))
structure Local {p:Nat.Primes} (v:FinEmb K p) (A:Op S K G):Prop where
  supp:A.FiniteSupport
  integral:A.IntegralAt v
def rename {G':Type} (f:G→G') (A:Op S K G):Op S K G' :=
  (Prog.read ((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G')) (fun ρ=>ρ.2.map (MonoidAlgebra.mapDomain f)) (push _ (fun ρ=>Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm (zm zk (w2.reidx w3)) (w2.reidx w3))))))))))))
variable [Group G]
def Pure (A:Op S K G):Prop:=A.Supported {1}
def ofMatrix (M:HMatrix S S K):Op S K G :=
  (Prog.read ((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 K) (fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ=>ρ.2.map (MonoidAlgebra.single 1)) (push _ (fun ρ=>Matrix ρ.2 ρ.2 K) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (M)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (M) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm (zm zk (w2.reidx w3)) (w2.reidx w3))))))))))))
def matrix (A:Op S K G):HMatrix S S K :=
  (Prog.read ((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ=>Matrix ρ.1.2 ρ.1.2 K) (fun ρ=>ρ.2.map fun a=>a.coeff 1) (push _ (fun ρ=>Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm (zm zk (w2.reidx w3)) (w2.reidx w3))))))))))))
variable [HIdx S]
def rawRank (A:Op S K G):(fixed ℕ) :=
  (Prog.read ((ρ:(ρ:(_:PUnit.{1})×Type)×Fintype ρ.2)×Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ=>ℕ) (fun ρ=>letI:=ρ.1.2;(ρ.2.map fun a=>a.coeff 1).rank) (push _ (fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) _ (push _ (fun ρ=>Fintype ρ.2) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (idxFin (I:=S))) (A)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(discharge _ _ _ (idxFin (I:=S)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zd (A) (zt (zm (zm zk (w2.reidx w3)) (w2.reidx w3))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zs (ℕ)))))))))))))
def rank (A:Op S K G):ℝ :=
  sts ((A.rawRank:(fixed ℝ))/hcard S)
def scalar (x:Hy K):Op S K G :=
  (Prog.read ((_:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×K) (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun x=>MonoidAlgebra.single 1 ρ.2) (push _ (fun ρ=>K) _ (push _ (fun ρ=>DecidableEq ρ.2) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (idxDec (I:=S))) (x)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(discharge _ _ _ (idxDec (I:=S)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zx (x) (zs (K)) (fun w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w3)) w5) w7) (zt (zm (zm zk (w2.reidx w3)) (w2.reidx w3))))))))))))))
def gate (g:G):Op S K G :=
  (Prog.read ((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2) (fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single g 1) (push _ (fun ρ=>DecidableEq ρ.2) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (idxDec (I:=S))) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(discharge _ _ _ (idxDec (I:=S)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm (zm zk (w2.reidx w3)) (w2.reidx w3))))))))))))
open scoped Classical in
def mask (f:IPred S):Op S K G :=
  (Prog.read ((ρ:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×(ρ.1.2→Prop)) (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun i=>if ρ.2 i then 1 else 0) (push _ (fun ρ=>ρ.1.2→Prop) _ (push _ (fun ρ=>DecidableEq ρ.2) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (idxDec (I:=S))) (f)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(discharge _ _ _ (idxDec (I:=S)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zd (f) (rep_arr (w2.reidx w3) (zs (Prop))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) ((w2.reidx w3).reidx w6))))))))))))))
def Scalar (A:Op S K G):Prop:=∃ x:Hy K,A=scalar x
def Rat (n:(fixed ℕ)) (A:Op S K G):Prop :=
  ∃ x:Hy K,x≠0∧Good n (scalar x:Op S K G)∧Good n (scalar x*A)
end Op
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA
def HP (S A:Obj.{0}):Obj:=(readType ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>Port ρ.1.2 ρ.2) (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)))
private lemma repPort {j:Stage}
    {A:Obj.{0}} {X:Sample→Type} (a:Rep j A X)
    {B:Obj.{0}} {Y:Sample→Type} (b:Rep j B Y) :
    Rep j (HP A B) (fun i=>Port (X i) (Y i)) :=
  zt (zm (zm zk a) b)
variable {S A B:Obj.{0}}
def hpGet (x:HP S A):(Arr S A):=(Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×Type)×Port ρ.1.2 ρ.2) (fun ρ=>ρ.1.1.2→ρ.1.2) (fun ρ=>ρ.2.get) (push _ (fun ρ=>Port ρ.1.2 ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (x)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (x) (repPort w2 w4) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7) (rep_arr (w2.reidx w5) (w4.reidx w5)))))))))))))
instance:CoeFun (HP S A) (fun _=>S→A) :=
  ⟨fun x s=>hpGet x s⟩
def hpPut (x:HP S A) (s:S) (a:A):S:=(Prog.read ((ρ:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Port ρ.1.2 ρ.2)×ρ.1.1.2)×ρ.1.1.2) (fun ρ=>ρ.1.1.1.1.2) (fun ρ=>ρ.1.1.2.put ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>Port ρ.1.2 ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (x)) (s)) (a)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (x) (repPort w2 w4) (fun w5 w6 w7=>(zd (s) (w2.reidx w5) (fun w8 w9 w10=>(zd (a) ((w4.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zg (zm (zm (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (((w4.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11)) w13) (((w2.reidx w5).reidx w8).reidx w11))))))))))))))))
def hpFree (x:HP S A) {T:Obj} (f:(Arr S T)):Prop:=(readProp ((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type _)×Port ρ.1.1.2 ρ.1.2)×(ρ.1.1.1.2→ρ.1.2)) (fun ρ=>ρ.1.2.Free ρ.2) (push _ (fun ρ=>ρ.1.1.1.2→ρ.1.2) _ (push _ (fun ρ=>Port ρ.1.1.2 ρ.1.2) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (T)) (x)) (f)))
def hpOrth (x:HP S A) (y:HP S B):Prop:=(readProp ((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Port ρ.1.1.2 ρ.1.2)×Port ρ.1.1.1.2 ρ.1.2) (fun ρ=>ρ.1.2.Orth ρ.2) (push _ (fun ρ=>Port ρ.1.1.1.2 ρ.1.2) _ (push _ (fun ρ=>Port ρ.1.1.2 ρ.1.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (B)) (x)) (y)))
def hpSub (x:HP S A) (y:HP A B):HP S B:=(Prog.read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Port ρ.1.1.2 ρ.1.2)×Port ρ.1.1.2 ρ.1.2) (fun ρ=>Port ρ.1.1.1.1.2 ρ.1.1.2) (fun ρ=>ρ.1.2.sub ρ.2) (push _ (fun ρ=>Port ρ.1.1.2 ρ.1.2) _ (push _ (fun ρ=>Port ρ.1.1.2 ρ.1.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (B)) (x)) (y)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (x) (repPort w2 w4) (fun w5 w6 w7=>(zx (B) (zs (Type)) (fun w8 w9=>(zd (y) (repPort (w4.reidx w5) w9) (fun w10 w11 w12=>(zb (zg (zm (zm (zm (zm (zm zk ((w2.reidx w5).reidx w10)) ((w4.reidx w5).reidx w10)) (w9.reidx w10)) (w7.reidx w10)) w12) (repPort ((w2.reidx w5).reidx w10) (w9.reidx w10)))))))))))))))))
def hpPair (x:HP S A) (y:HP S B) (h:hpOrth x y) :
    HP S ((ProdObj A B)):=(Prog.read ({ ρ:((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Port ρ.1.1.2 ρ.1.2)×Port ρ.1.1.1.2 ρ.1.2) // ρ.1.2.Orth ρ.2 }) (fun ρ=>Port ρ.1.1.1.1.1.2 (ρ.1.1.1.1.2×ρ.1.1.1.2)) (fun ρ=>ρ.1.1.2.pair ρ.1.2 ρ.2) (assumeProof ((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Port ρ.1.1.2 ρ.1.2)×Port ρ.1.1.1.2 ρ.1.2) (fun ρ=>ρ.1.2.Orth ρ.2) _ (push _ (fun ρ=>Port ρ.1.1.1.2 ρ.1.2) _ (push _ (fun ρ=>Port ρ.1.1.2 ρ.1.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (B)) (x)) (y)) (h)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (x) (repPort w2 w4) (fun w5 w6 w7=>(zx (B) (zs (Type)) (fun w8 w9=>(zd (y) (repPort (w2.reidx w5) w9) (fun w10 w11 w12=>(zp (h) (zq (zm (zm (zm (zm (zm zk ((w2.reidx w5).reidx w10)) ((w4.reidx w5).reidx w10)) (w9.reidx w10)) (w7.reidx w10)) w12)) (fun w13 w14=>(zb (zg (zv (Γ:=((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Port ρ.1.1.2 ρ.1.2)×Port ρ.1.1.1.2 ρ.1.2)) (P:=fun ρ=>ρ.1.2.Orth ρ.2) (y:=w14) (zm (zm (zm (zm (zm zk (((w2.reidx w5).reidx w10).reidx w13)) (((w4.reidx w5).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13)) ((w7.reidx w10).reidx w13)) (w12.reidx w13))) (repPort (((w2.reidx w5).reidx w10).reidx w13) (rep_prod (((w4.reidx w5).reidx w10).reidx w13) ((w9.reidx w10).reidx w13))))))))))))))))))))
def hpFull (e:HEquiv S A):HP S A:=(Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2 ≃ ρ.2)) (fun ρ=>Port ρ.1.1.2 ρ.1.2) (fun ρ=>Port.full ρ.2) (push _ (fun ρ=>ρ.1.2 ≃ ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (e)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (e) (zt (zm (zm zk w2) w4)) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7) (repPort (w2.reidx w5) (w4.reidx w5)))))))))))))
def hpFst:HP ((ProdObj A B)) A:=(Prog.read ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>Port (ρ.1.2×ρ.2) ρ.1.2) (fun ρ=>Port.fst) (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (B)) _ (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zx (B) (zs (Type)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (repPort (rep_prod w2 w4) w2))))))))))
def hpSnd:HP ((ProdObj A B)) B:=(Prog.read ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>Port (ρ.1.2×ρ.2) ρ.2) (fun ρ=>Port.snd) (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (B)) _ (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zx (B) (zs (Type)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (repPort (rep_prod w2 w4) w4))))))))))
abbrev zMat (S:Obj.{0}):Obj:=HMatrix S S ℤ
def hpVary (x:HP S A) (M:(Arr S (zMat A))):zMat S :=
  (Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Port ρ.1.2 ρ.2)×(ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ℤ)) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ=>ρ.1.2.vary ρ.2) (push _ (fun ρ=>ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ℤ) _ (push _ (fun ρ=>Port ρ.1.2 ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (x)) (M)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (x) (repPort w2 w4) (fun w5 w6 w7=>(zd (M) (rep_arr (w2.reidx w5) (repMatrix ℤ (w4.reidx w5) (w4.reidx w5))) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)) w10) (repMatrix ℤ ((w2.reidx w5).reidx w8) ((w2.reidx w5).reidx w8)))))))))))))))
def hpInf (x:HP S A) (M:zMat A):zMat S :=
  (Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Port ρ.1.2 ρ.2)×Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ=>ρ.1.2.infM ρ.2) (push _ (fun ρ=>Matrix ρ.1.2 ρ.1.2 ℤ) _ (push _ (fun ρ=>Port ρ.1.2 ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) (x)) (M)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (x) (repPort w2 w4) (fun w5 w6 w7=>(zd (M) (repMatrix ℤ (w4.reidx w5) (w4.reidx w5)) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8)) w10) (repMatrix ℤ ((w2.reidx w5).reidx w8) ((w2.reidx w5).reidx w8)))))))))))))))
lemma hpOrth.symm {x:HP S A} {y:HP S B}:hpOrth x y→hpOrth y x:=by
  (suffices q7:∀ {S A B:Type} {x:Port S A} {y:Port S B},x.Orth y→y.Orth x by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zx (B) (zs (Type)) (fun w5 w6=>(zd (x) (repPort w2 w4) (fun w7 w8 w9=>(zd (y) (repPort (w2.reidx w7) (w6.reidx w7)) (fun w10 w11 w12=>(zb (zf (zh (zq (zm (zm (zm (zm (zm zk ((w2.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10)) (w9.reidx w10)) w12)) (zq (zm (zm (zm (zm (zm zk ((w2.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10)) w12) (w9.reidx w10)))) (fun w13=>(@q7 ((fun i=>w1 (w7.run i)) (w10.run w13)) ((fun i=>w3 (w7.run i)) (w10.run w13)) ((fun i=>w5 (w7.run i)) (w10.run w13)) (w8 (w10.run w13)) (w11 w13))))))))))))))))));intro S A B x y
  exact Port.Orth.symm
lemma hpSub_apply (x:HP S A) (y:HP A B) (s:S) :
    hpSub x y s=y (x s):=by (suffices q7:∀ {B S A:Type} (x:Port S A) (y:Port A B) (s:S),(x.sub y).get s=y.get (x.get s) by exact (zc (fun w0=>(zx (B) (zs (Type)) (fun w1 w2=>(zx (S) (zs (Type)) (fun w3 w4=>(zx (A) (zs (Type)) (fun w5 w6=>(zd (x) (repPort w4 w6) (fun w7 w8 w9=>(zd (y) (repPort (w6.reidx w7) (w2.reidx w7)) (fun w10 w11 w12=>(zd (s) ((w4.reidx w7).reidx w10) (fun w13 w14 w15=>(zb (zf (ze (rep_ieval (((w4.reidx w7).reidx w10).reidx w13) (((w2.reidx w7).reidx w10).reidx w13) (by exact zr (zm (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) (((w2.reidx w7).reidx w10).reidx w13)) (by exact zr (zm (zm (zm (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) (((w2.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13)) (w12.reidx w13))))) w15) (rep_ieval (((w6.reidx w7).reidx w10).reidx w13) (((w2.reidx w7).reidx w10).reidx w13) (by exact zr (zm (zm (zm zk (((w6.reidx w7).reidx w10).reidx w13)) (((w2.reidx w7).reidx w10).reidx w13)) (w12.reidx w13))) (rep_ieval (((w4.reidx w7).reidx w10).reidx w13) (((w6.reidx w7).reidx w10).reidx w13) (by exact zr (zm (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13))) w15))) (fun w16=>(@q7 ((fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>w8 (w10.run i)) (w13.run w16)) (w11 (w13.run w16)) (w14 w16))))))))))))))))))));intro B S A x y s;rfl
lemma hpPair_apply (x:HP S A) (y:HP S B) (h:hpOrth x y) (s:S) :
    hpPair x y h s=ipair (x s) (y s):=by (suffices q7:∀ {A B S:Type} (x:Port S A) (y:Port S B) (h:x.Orth y) (s:S),(x.pair y h).get s=(x.get s,y.get s) by exact (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zx (B) (zs (Type)) (fun w3 w4=>(zx (S) (zs (Type)) (fun w5 w6=>(zd (x) (repPort w6 w2) (fun w7 w8 w9=>(zd (y) (repPort (w6.reidx w7) (w4.reidx w7)) (fun w10 w11 w12=>(zp (h) (zq (zm (zm (zm (zm (zm zk ((w6.reidx w7).reidx w10)) ((w2.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10)) (w9.reidx w10)) w12)) (fun w13 w14=>(zd (s) (((w6.reidx w7).reidx w10).reidx w13) (fun w15 w16 w17=>(zb (zf (ze (rep_ieval ((((w6.reidx w7).reidx w10).reidx w13).reidx w15) (rep_prod ((((w2.reidx w7).reidx w10).reidx w13).reidx w15) ((((w4.reidx w7).reidx w10).reidx w13).reidx w15)) (by exact zr (zm (zm (zm zk ((((w6.reidx w7).reidx w10).reidx w13).reidx w15)) (rep_prod ((((w2.reidx w7).reidx w10).reidx w13).reidx w15) ((((w4.reidx w7).reidx w10).reidx w13).reidx w15))) (by exact zr (zv (Γ:=((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Port ρ.1.1.2 ρ.1.2)×Port ρ.1.1.1.2 ρ.1.2)) (P:=fun ρ=>ρ.1.2.Orth ρ.2) (y:=fun i=>w14 (w15.run i)) (zm (zm (zm (zm (zm zk ((((w6.reidx w7).reidx w10).reidx w13).reidx w15)) ((((w2.reidx w7).reidx w10).reidx w13).reidx w15)) ((((w4.reidx w7).reidx w10).reidx w13).reidx w15)) (((w9.reidx w10).reidx w13).reidx w15)) ((w12.reidx w13).reidx w15)))))) w17) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w7).reidx w10).reidx w13).reidx w15)) ((((w4.reidx w7).reidx w10).reidx w13).reidx w15)) (rep_ieval ((((w6.reidx w7).reidx w10).reidx w13).reidx w15) ((((w2.reidx w7).reidx w10).reidx w13).reidx w15) (by exact zr (zm (zm (zm zk ((((w6.reidx w7).reidx w10).reidx w13).reidx w15)) ((((w2.reidx w7).reidx w10).reidx w13).reidx w15)) (((w9.reidx w10).reidx w13).reidx w15))) w17)) (rep_ieval ((((w6.reidx w7).reidx w10).reidx w13).reidx w15) ((((w4.reidx w7).reidx w10).reidx w13).reidx w15) (by exact zr (zm (zm (zm zk ((((w6.reidx w7).reidx w10).reidx w13).reidx w15)) ((((w4.reidx w7).reidx w10).reidx w13).reidx w15)) ((w12.reidx w13).reidx w15))) w17)))) (fun w18=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w13.run i)) (w15.run w18)) ((fun i=>(fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w13.run i)) (w15.run w18)) ((fun i=>(fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run i)) (w15.run w18)) ((fun i=>(fun i=>w8 (w10.run i)) (w13.run i)) (w15.run w18)) ((fun i=>w11 (w13.run i)) (w15.run w18)) (w14 (w15.run w18)) (w16 w18))))))))))))))))))))));intro A B S x y h s;rfl
end OAI.NumberTheory.RankCircuits.Pas
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
structure Input where
  ready:Oracle.Ready
  f:Hy Frame
  G:Scale
  A:(fixed ℝ)
  age:1≤A∧(Much 2 A ((Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ => ↑ρ.2.s.J) (push _ (fun ρ=>Frame) _ Prog.empty (f)) _ (zc (fun w0=>(zx (f) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))))
  width:Oracle.width≤(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ => ↑ρ.2.s.M) (push _ (fun ρ=>Frame) _ Prog.empty (f)) _ (zc (fun w0=>(zx (f) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
  L_mod:(Grow G.v ((Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ=>ρ.2.s.L) (push _ (fun ρ=>Frame) _ Prog.empty (f)) _ (zc (fun w0=>(zx (f) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))) 1)
  g_large:(Much G.v 1 ((Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ => ↑ρ.2.s.G) (push _ (fun ρ=>Frame) _ Prog.empty (f)) _ (zc (fun w0=>(zx (f) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))))
  marks_light:G.Light (I:=(readType ((_:PUnit.{1})×Frame) (fun ρ=>ρ.2.Label) (push _ (fun ρ=>Frame) _ Prog.empty (f)))) (Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>Finset ρ.2.Label) (fun ρ=>ρ.2.labels) (push _ (fun ρ=>Frame) _ Prog.empty (f)) _ (zc (fun w0=>(zx (f) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (rep_hFinset (zt (zm zk w2))))))))))
  places_test:Testable (readType ((_:PUnit.{1})×Frame) (fun ρ=>ρ.2.K.V) (push _ (fun ρ=>Frame) _ Prog.empty (f)))
namespace Input
variable (z:Input)
def g:Hy Grid:=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>Grid) (fun ρ=>ρ.2.g) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (Grid)))))))))
def loc:NSA.Obj.{0}:=(readType ((_:PUnit.{1})×Frame) (fun ρ=>ρ.2.K.V) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)))
def P:NSA.Obj.{0}:=(readType ((_:PUnit.{1})×Frame) (fun ρ=>ρ.2.Label) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)))
def marks:HFinset z.P:=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>Finset ρ.2.Label) (fun ρ=>ρ.2.labels) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (rep_hFinset (zt (zm zk w2))))))))))
def Ω:NSA.Obj.{0}:=(readType ((_:PUnit.{1})×Frame) (fun ρ=>ρ.2.roll.Ω) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)))
def J:(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ => ↑ρ.2.s.J) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
def l:(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ => ↑ρ.2.s.l) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
def Gbig:(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ => ↑ρ.2.s.G) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
def M:(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ => ↑ρ.2.s.M) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
def B:(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ=>ρ.2.s.B) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
def L:(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ=>ρ.2.s.L) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
def D:(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ=>ρ.2.depth) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
def d:(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ℝ) (fun ρ=>ρ.2.s.disc) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
instance:Testable z.loc:=z.places_test
instance:z.G.Light z.marks:=z.marks_light
lemma age_size:1≤z.A∧(Much 2 z.A z.J):=z.age
lemma j_size :
    ((Much 2 1 z.J))∧0≤z.J∧z.J≤z.l∧z.l≤z.L∧z.G.Mod z.L:=by
  have hpair:z.J≤z.l∧z.l^32≤z.L:=by
    refine zc fun _=>zx (z.f) (zs Frame) fun a ha=>zb (zf (za (ple (by exact zr (zm zk ha)) (by exact zr (zm zk ha))) (ple (pnp 32 (by exact zr (zm zk ha))) (by exact zr (zm zk ha)))) ?_);intro i;let F:=a i;exact ⟨by exact_mod_cast F.s.J_le,F.s.l_le⟩
  have hn:0≤z.J:=by refine zc fun _=>zx (z.f) (zs Frame) fun a ha=>zb (zf (ple (zs (0:ℝ)) (by exact zr (zm zk ha))) ?_);intro i;let F:=a i;positivity
  have hJ:Much 2 1 z.J:=(Grow.of_nonneg_le zero_le_one z.age_size.1).trans_much z.age_size.2
  have hj:1≤z.J:=(hJ.lt_bound (lt_of_le_of_ne hn (Ne.symm hJ.nonzero))).le
  exact ⟨hJ,hn,hpair.1,(le_self_pow₀ (hj.trans hpair.1) (by decide:32≠0)).trans hpair.2,z.L_mod⟩
lemma g_size :
    0≤z.Gbig∧((Much z.G.v 1 z.Gbig))∧z.Gbig≤z.M:=by
  have hn:0≤z.Gbig:=by refine zc fun _=>zx (z.f) (zs Frame) fun a ha=>zb (zf (ple (zs (0:ℝ)) (by exact zr (zm zk ha))) ?_);intro i;let F:=a i;positivity
  have hM:(Much z.G.v 1 z.Gbig):=z.g_large
  have hpow:z.Gbig^64≤z.M:=by refine zc fun _=>zx (z.f) (zs Frame) fun a ha=>zb (zf (ple (pnp 64 (by exact zr (zm zk ha))) (by exact zr (zm zk ha))) ?_);intro i;let F:=a i;exact F.s.G_le
  have hp:1≤z.Gbig:=(hM.lt_bound (lt_of_le_of_ne hn (Ne.symm hM.nonzero))).le
  exact ⟨hn,hM,(le_self_pow₀ hp (by decide:64≠0)).trans hpow⟩
lemma d_size :
    1≤z.B∧0≤z.D∧z.D≤z.B∧z.B≤z.l:=by
  refine zc fun _=>zx (z.f) (zs Frame) fun a ha=>zb (zf (za (ple (zs (1:ℝ)) (by exact zr (zm zk ha))) (za (ple (zs (0:ℝ)) (by exact zr (zm zk ha))) (za (ple (by exact zr (zm zk ha)) (by exact zr (zm zk ha))) (ple (by exact zr (zm zk ha)) (by exact zr (zm zk ha)))))) ?_);intro i;let F:=a i;exact ⟨F.s.B_ge,F.depth_nn,F.depth_le,F.s.B_le⟩
lemma d_eq:z.d=z.l⁻¹:=by refine zc fun _=>zx (z.f) (zs Frame) fun a ha=>zb (zf (ze (by exact zr (zm zk ha)) (pii (by exact zr (zm zk ha)))) ?_);intro i;let F:=a i;rfl
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
section
namespace OAI.NumberTheory.RankCircuits.NSA
open Tiny ShelfModel Transfer
lemma logPair (x:Hy ℝ):0<hexp x∧hlog (hexp x)=x:=by
  refine zc fun _=>zx x (zs ℝ) fun a h=>zb (zf (za (plt (zs (0:ℝ)) (Lift.rep_map Real.exp h)) (ze (Lift.rep_map Real.log (Lift.rep_map Real.exp h)) h)) ?_)
  exact fun i=>⟨Real.exp_pos _,Real.log_exp _⟩
lemma logOrder {x y:Hy ℝ}:0<x→0<y→(hlog x≤hlog y↔x≤y):=by
  refine zc fun _=>zx x (zs ℝ) fun a h=>zx y (zs ℝ) fun b k=>zb (zf (zh (plt (zs (0:ℝ)) h) (zh (plt (zs (0:ℝ)) k) (zi (ple (Lift.rep_map Real.log h) (Lift.rep_map Real.log k)) (ple h k)))) ?_)
  exact fun i p q=>Real.log_le_log_iff p q
lemma logHyperPow (x:Hy ℝ) (n:Hy ℕ):0<x→0<x^n∧hlog (x^n)=(n:Hy ℝ)*hlog x:=by
  refine zc fun _=>zx x (zs ℝ) fun a h=>zx n (zs ℕ) fun b k=>zb (zf (zh (plt (zs (0:ℝ)) h) (za (plt (zs (0:ℝ)) (ppow h k)) (ze (Lift.rep_map Real.log (ppow h k)) (pm (phnat (α:=ℝ) k) (Lift.rep_map Real.log h))))) ?_)
  exact fun i p=>⟨pow_pos p _,Real.log_pow _ _⟩
lemma logNatPow (x:Hy ℝ) (n:ℕ):hlog (x^n)=n*hlog x:=by
  refine zc fun _=>zx x (zs ℝ) fun a h=>zb (zf (ze (Lift.rep_map Real.log (pnp n h)) (pm (zs (n:ℝ)) (Lift.rep_map Real.log h))) ?_)
  exact fun i=>Real.log_pow _ _
lemma logProduct {x y:Hy ℝ}:0<x→0<y→hlog (x*y)=hlog x+hlog y:=by
  refine zc fun _=>zx x (zs ℝ) fun a h=>zx y (zs ℝ) fun b k=>zb (zf (zh (plt (zs (0:ℝ)) h) (zh (plt (zs (0:ℝ)) k) (ze (Lift.rep_map Real.log (pm h k)) (pa (Lift.rep_map Real.log h) (Lift.rep_map Real.log k))))) ?_)
  exact fun i p q=>Real.log_mul p.ne' q.ne'
lemma logInverse (x:Hy ℝ):hlog x⁻¹ = -hlog x:=by
  refine zc fun _=>zx x (zs ℝ) fun a h=>zb (zf (ze (Lift.rep_map Real.log (pii h)) (pn (Lift.rep_map Real.log h))) ?_)
  exact fun i=>Real.log_inv _
lemma logLower {x:Hy ℝ}:1≤x→0≤hlog x:=by
  refine zc fun _=>zx x (zs ℝ) fun a h=>zb (zf (zh (ple (zs (1:ℝ)) h) (ple (zs (0:ℝ)) (Lift.rep_map Real.log h))) ?_)
  exact fun i p=>Real.log_nonneg p
lemma expLower (x:Hy ℝ):x+1≤hexp x:=by
  refine zc fun _=>zx x (zs ℝ) fun a h=>zb (zf (ple (pa h (zs (1:ℝ))) (Lift.rep_map Real.exp h)) ?_)
  exact fun i=>Real.add_one_le_exp _
lemma logEq {x y:Hy ℝ} (a:0<x) (b:0<y) (e:hlog x=hlog y):x=y :=
  le_antisymm ((logOrder a b).mp e.le) ((logOrder b a).mp e.ge)
lemma logOfTwoPow (n:Hy ℕ) :
    0<(hnatCast ((2:Hy ℕ)^n):Hy ℝ)∧hlog (hnatCast ((2:Hy ℕ)^n))=(n:Hy ℝ)*hlog 2:=by
  rw [hnatCast_hpow,hnatCast_ofNat]
  exact logHyperPow _ _ (by norm_num)
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
def QB:Type:=AlgebraicClosure ℚ
instance:Field QB:=inferInstanceAs (Field (AlgebraicClosure ℚ))
instance:CharZero QB:=inferInstanceAs (CharZero (AlgebraicClosure ℚ))
instance:IsAlgClosure ℚ QB:=by
  convert! AlgebraicClosure.instIsAlgClosure ℚ
instance:IsAlgClosed QB:=IsAlgClosure.isAlgClosed ℚ
open Cardinal in
instance:Countable QB:=mk_le_aleph0_iff.mp <| by
  simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ QB
instance:Algebra QB ℂ:=(IsAlgClosed.lift:QB →ₐ[ℚ] ℂ).toRingHom.toAlgebra
abbrev arch:QB →+* ℂ:=algebraMap QB ℂ
def QL (p:Nat.Primes):Type:=PadicAlgCl p
variable (p:Nat.Primes)
instance:NontriviallyNormedField (QL p) :=
  inferInstanceAs (NontriviallyNormedField (PadicAlgCl p))
instance:CharZero (QL p):=inferInstanceAs (CharZero (PadicAlgCl p))
instance:NormedAlgebra ℚ_[p] (QL p) :=
  inferInstanceAs (NormedAlgebra ℚ_[p] (PadicAlgCl p))
instance:IsAlgClosure ℚ_[p] (QL p):=inferInstanceAs (IsAlgClosure ℚ_[p] (PadicAlgCl p))
instance:IsAlgClosed (QL p):=IsAlgClosure.isAlgClosed ℚ_[p]
instance:IsUltrametricDist (QL p):=inferInstanceAs (IsUltrametricDist (PadicAlgCl p))
instance:Algebra ℤ_[p] (QL p) :=
  Algebra.compHom (QL p) (algebraMap ℤ_[p] ℚ_[p])
instance:IsScalarTower ℤ_[p] ℚ_[p] (QL p):=IsScalarTower.of_algebraMap_eq fun _=>rfl
open Cardinal Filter Topology
lemma mk_closure_le_pow {A B:Type} [MetricSpace B]
    (i:A→B) (hi:DenseRange i) : #B ≤ #A^ℵ₀:=by
  have (b:B):∃ s:ℕ→A,Tendsto (i ∘ s) atTop (𝓝 b):=by
    obtain ⟨t,h,ht⟩:=mem_closure_iff_seq_limit.mp (hi b)
    choose s hs using h
    exact ⟨s,by rw [show i ∘ s=t from funext hs];exact ht⟩
  choose s hs using this
  have hinj:Function.Injective s :=
    fun x y h=>tendsto_nhds_unique (hs x) (h.symm ▸ hs y)
  simpa using mk_le_of_injective hinj
lemma mk_padic : #ℚ_[p]=𝔠:=by
  apply le_antisymm _ (continuum_le_cardinal_of_nontriviallyNormedField _)
  simpa using mk_closure_le_pow _ (Padic.denseRange_ratCast p)
lemma mk_QL : #(QL p)=𝔠:=by
  apply le_antisymm
  · simpa only [mk_padic p,max_eq_left aleph0_lt_continuum.le] using
      Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (QL p)
  rw [← mk_padic p]
  exact mk_le_of_injective (algebraMap ℚ_[p] (QL p)).injective
lemma sky_isomorphism {K:Type} [Field K] [IsAlgClosed K] [CharZero K]
    (h : #K=𝔠):Nonempty (ℂ ≃ₐ[ℚ] K):=by
  obtain ⟨e⟩:Nonempty (ℂ ≃+* K) :=
    IsAlgClosed.ringEquiv_of_equiv_of_charZero (by simp [aleph0_lt_continuum]) (Cardinal.eq.mp (by simp [h]))
  exact ⟨{ e with commutes':=fun r=>by simp }⟩
def beam:ℂ ≃ₐ[ℚ] QL p:=(sky_isomorphism (mk_QL p)).some
instance:Algebra QB (QL p) :=
  ((beam p).toAlgHom.toRingHom.comp arch).toAlgebra
abbrev via:QB →+* QL p:=algebraMap QB (QL p)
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
abbrev GQ:=Gal(QB/ℚ)
abbrev GLoc:=Gal(QL p/ℚ_[p])
def resC:Gal(ℂ/ℚ) →* GQ:=AlgEquiv.restrictNormalHom QB
lemma arch_resC (g:Gal(ℂ/ℚ)) (x:QB):arch (resC g x)=g (arch x) :=
  g.restrictNormal_commutes QB x
def loc:GLoc p →* GQ:=(AlgEquiv.restrictNormalHom QB).comp (AlgEquiv.restrictScalarsHom ℚ)
lemma via_loc (g:GLoc p) (x:QB):via p (loc p g x)=g (via p x) :=
  (g.restrictScalars ℚ).restrictNormal_commutes QB x
def conjInf:GQ:=resC (Complex.conjAe.restrictScalars ℚ)
open scoped ComplexConjugate in
lemma arch_conjInf (x:QB):arch (conjInf x)=conj (arch x) :=
  arch_resC (Complex.conjAe.restrictScalars ℚ) x
lemma conjInf_sq:conjInf^2=1:=by
  ext x
  apply arch.injective
  simp [pow_two,arch_conjInf]
section Krull
variable (K:Type*) {L:Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
lemma eventually_eval (g:Gal(L/K)) (x:L):∀ᶠ h:Gal(L/K) in 𝓝 g,h x=g x:=by
  let S:Set Gal(L/K):=MulAction.stabilizer Gal(L/K) x
  have ho:IsOpen S:=stabilizer_isOpen_of_isIntegral x
  have hj:g⁻¹*g∈S:=by rw [inv_mul_cancel];exact Subgroup.one_mem _
  apply ((continuous_const.mul continuous_id).continuousAt.eventually (ho.eventually_mem hj)).mono
  intro h (he:g⁻¹ (h x)=x)
  simpa using congrArg g he
lemma locally_eval (x:L):IsLocallyConstant (fun g:Gal(L/K)=>g x) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr (fun g=>eventually_eval K g x)
end Krull
lemma norm_gloc {p:Nat.Primes} (g:GLoc p) (x:QL p) : ‖g x‖ = ‖x‖ := by
  simpa only [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] using (spectralNorm_eq_of_equiv g x).symm
open Polynomial in
lemma descends (K:Type*) {L:Type*} [Field K] [Field L] [IsAlgClosed K] [Algebra K L]
    {x:L} (h:IsAlgebraic K x):∃ y,algebraMap K L y=x:=by
  obtain ⟨f,hf,he⟩:=h
  exact (IsAlgClosed.splits f).mem_range_of_isRoot hf (by simpa [IsRoot,eval_map,aeval_def] using he)
section zeta
open Real
private lemma zeta_exists (n:ℕ):∃ x,arch x=Complex.exp (2*π*Complex.I/n):=by
  obtain rfl | hn:=eq_or_ne n 0
  · exact ⟨1,by simp⟩
  exact descends QB (((Complex.isPrimitiveRoot_exp n hn).isIntegral
    (Nat.pos_of_ne_zero hn)).tower_top).isAlgebraic
def zeta (n:ℕ):QB:=(zeta_exists n).choose
lemma arch_zeta (n:ℕ):arch (zeta n)=Complex.exp (2*π*Complex.I/n) :=
  (zeta_exists n).choose_spec
lemma primitive_zeta {n:ℕ} (hn:n≠0):IsPrimitiveRoot (zeta n) n:=by
  refine IsPrimitiveRoot.of_map_of_injective ?_ arch.injective
  rw [arch_zeta]
  exact Complex.isPrimitiveRoot_exp n hn
lemma zeta_pow {m:ℕ} (hm:m≠0) (n:ℕ):zeta (m*n)^m=zeta n:=by
  apply arch.injective
  rw [map_pow,arch_zeta,arch_zeta, ← Complex.exp_nat_mul,Nat.cast_mul]
  congr 1
  field_simp
end zeta
def cycl:GQ →* ℤ_[p]ˣ:=(cyclotomicCharacter QB p).comp (MulSemiringAction.toRingAut GQ QB)
lemma continuous_cycl:Continuous (cycl p):=cyclotomicCharacter.continuous ..
lemma cycl_pow (g:GQ) {n:ℕ} {x:QB} (hx:x^(p:ℕ)^n=1) :
    g x=x^(PadicInt.toZModPow n (cycl p g:ℤ_[p])).val :=
  by
    have (i:ℕ):HasEnoughRootsOfUnity QB ((p:ℕ)^i) :=
      ⟨⟨_,primitive_zeta (pow_ne_zero i p.2.ne_zero)⟩,inferInstance⟩
    exact cyclotomicCharacter.spec p g x hx
def cycl₁:GQ →* (ZMod p)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp (cycl p)
lemma cycl₁_val (g:GQ):(cycl₁ p g:ZMod p)=PadicInt.toZMod (cycl p g:ℤ_[p]):=by rfl
lemma continuous_gal {K L A:Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [TopologicalSpace A] {f:A→Gal(L/K)}
    (h:∀ (a:A) (x:L), ∀ᶠ b in 𝓝 a,f b x=f a x):Continuous f:=by
  let:TopologicalSpace L:=⊥
  let:DiscreteTopology L:=⟨rfl⟩
  let i (g:Gal(L/K)):L→L:=g
  have hi:IsEmbedding i :=
    ((continuous_pi fun x=>(locally_eval K x).continuous).isClosedEmbedding
      DFunLike.coe_injective).isEmbedding
  exact hi.continuous_iff.mpr (continuous_pi fun x=>((IsLocallyConstant.iff_eventually_eq _).mpr
    (fun a=>h a x)).continuous)
lemma continuous_loc:Continuous (loc p):=by
  apply continuous_gal
  intro g x
  filter_upwards [eventually_eval _ g (via p x)] with h hh
  exact (via p).injective (by rwa [via_loc,via_loc])
section reduction
variable {p:ℕ} [hp:Fact p.Prime]
lemma local_padic_image {R:Type*} [Ring R] (f:ℤ_[p] →+* R)
    (n:ℕ) (h:(p:R)^n=0):IsLocallyConstant f:=by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have:0<p:=hp.out.pos
  filter_upwards [Metric.ball_mem_nhds x (show 0<(p:ℝ)^(-(n:ℤ)) by positivity)] with y hy
  rw [← sub_eq_zero, ← map_sub]
  rw [Metric.mem_ball,dist_eq_norm] at hy
  obtain ⟨z,hz⟩:=Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp hy.le)
  rw [hz,map_mul,map_pow,map_natCast,h,zero_mul]
lemma continuous_toZMod:Continuous (PadicInt.toZMod (p:=p)) :=
  (local_padic_image _ 1 (by simp)).continuous
lemma continuous_toZModPow (n:ℕ):Continuous (PadicInt.toZModPow (p:=p) n) :=
  (local_padic_image _ n (by rw [← Nat.cast_pow];simp)).continuous
end reduction
lemma continuous_cycl₁:Continuous (cycl₁ p) :=
  (Units.continuous_map (f:=PadicInt.toZMod.toMonoidHom) continuous_toZMod).comp (continuous_cycl p)
def cyclHat:GQ →* (∀ p:Nat.Primes,ℤ_[p]ˣ) where
  toFun g p:=cycl p g
  map_one':=funext fun p=>map_one (cycl p)
  map_mul' g h:=funext fun p=>map_mul (cycl p) g h
lemma cyclHat_apply (g:GQ):cyclHat g p=cycl p g:=by rfl
lemma continuous_cyclHat:Continuous cyclHat:=continuous_pi continuous_cycl
section ram
variable (D:ℝ→Prop) (r:ℝ→ℝ) (hr:∀ t,D t→0<r t)
include hr
private def shade:Subgroup (GLoc p) where
  carrier:={g | ∀ x:QL p,D ‖x‖ → ‖g x - x‖ < r ‖x‖}
  one_mem' x h:=by simpa using hr _ h
  mul_mem':=by
    intro g h hg hh x hx
    have hw:=hg (h x) (by rwa [norm_gloc])
    rw [norm_gloc] at hw
    rw [AlgEquiv.mul_apply, ← sub_add_sub_cancel (g _) (h x) x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hw (hh x hx))
  inv_mem':=by
    intro g hg x hx
    have hw:=hg (g⁻¹ x) (by rwa [norm_gloc])
    rw [norm_sub_rev]
    simpa [norm_gloc] using hw
private lemma shade_normal:(shade p D r hr).Normal:=by
  constructor
  intro g hg h x hx
  have hw:=hg (h⁻¹ x) (by rwa [norm_gloc])
  rw [norm_gloc, ← norm_gloc h (_ - _)] at hw
  simpa using hw
private lemma shade_closed:IsClosed (shade p D r hr:Set (GLoc p)):=by
  change IsClosed {g:GLoc p | ∀ x,D ‖x‖ → ‖g x - x‖ < r ‖x‖}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x=>⟨locally_eval _ x {y | D ‖x‖ → ‖y - x‖ < r ‖x‖}ᶜ⟩
end ram
def inertia:Subgroup (GLoc p):=shade p (· ≤ 1) (fun _=>1) (fun _ _=>one_pos)
lemma mem_inertia_iff {g:GLoc p}:g∈inertia p ↔ ∀ x, ‖x‖ ≤ 1 → ‖g x - x‖ < 1:=by
  exact Iff.rfl
def wild:Subgroup (GLoc p):=shade p (0 < ·) id (fun _ h=>h)
lemma mem_wild_iff {g:GLoc p}:g∈wild p ↔ ∀ x,x≠0 → ‖g x - x‖ < ‖x‖ := by
  simpa only [norm_pos_iff] using
    (show g∈wild p ↔ ∀ x,0 < ‖x‖ → ‖g x - x‖ < ‖x‖ from Iff.rfl)
instance:(inertia p).Normal:=shade_normal ..
lemma isClosed_inertia:IsClosed (inertia p:Set (GLoc p)):=shade_closed ..
instance:CompactSpace (inertia p):=isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact
instance:(wild p).Normal:=shade_normal ..
lemma isClosed_wild:IsClosed (wild p:Set (GLoc p)):=shade_closed ..
instance:CompactSpace (wild p):=isCompact_iff_compactSpace.mp (isClosed_wild p).isCompact
lemma wild_le_inertia:wild p ≤ inertia p:=by
  intro g hg
  refine (mem_inertia_iff p).mpr fun x hx => ?_
  obtain rfl | h:=eq_or_ne x 0
  · simp
  exact ((mem_wild_iff p).mp hg x h).trans_le hx
def Froben (g:GLoc p):Prop :=
  ∀ x, ‖x‖ ≤ 1 → ‖g x - x^(p:ℕ)‖ < 1
structure PairSpec (f t:GLoc p):Prop where
  froben:Froben p f
  mem:t∈inertia p
  period (x:QL p):∃ n:ℕ, ¬(p:ℕ) ∣ n∧(t^n) x=x
  root (n:ℕ) (hn:¬(p:ℕ) ∣ n) (x:QL p) (hx:x^n=(p:ℕ)) :
    t x=via p (zeta n)*x
  comm:f*t=t^(p:ℕ)*f
private def pair:GLoc p×GLoc p :=
  Classical.epsilon fun z=>PairSpec p z.1 z.2
def frob:GLoc p:=(pair p).1
def tau:GLoc p:=(pair p).2
lemma pair_spec_of_exists (h:∃ f t,PairSpec p f t):PairSpec p (frob p) (tau p):=by
  obtain ⟨f,t,ht⟩:=h
  exact Classical.epsilon_spec (show ∃ z:GLoc p×GLoc p,PairSpec p z.1 z.2 from ⟨(f,t),ht⟩)
def tame (n:ℕ) (g:GLoc p):ZMod n:=by
  classical
  exact if ¬(p:ℕ) ∣ n∧g∈inertia p then
    Classical.epsilon fun a:ZMod n =>
      ∀ x:QL p,x^n=(p:ℕ) → g x=via p (zeta n)^a.val*x
  else 0
class Chebot:Prop where
  often (g:GQ) (S:Set GQ) (h:S∈𝓝 g) (n:ℕ) :
    ∃ p:Nat.Primes,n<(p:ℕ) ∧ ∃ τ:GQ,τ*loc p (frob p)*τ⁻¹∈S
end North
end XL
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Frost
open Square HX NSA Growth
variable {z:Params} {kx:HX.Sig z.G}
variable {s t u:Slot} {x y:(fixed ℝ)}
def Notch (s:Slot) (x:(fixed ℝ)):=s.a<x∧x<s.b
namespace Wise
abbrev fore (s:Slot) (x:(fixed ℝ)):=s.trim s.a x
abbrev aft (s:Slot) (x:(fixed ℝ)):=s.trim x s.b
lemma fore_le (s:Slot) (x:(fixed ℝ)):fore s x ≤ s:=s.trim_le ..
lemma aft_le (s:Slot) (x:(fixed ℝ)):aft s x ≤ s:=s.trim_le ..
end Wise
namespace Notch
open Wise
lemma before (h:Notch s x):s.Cell s.a x:=⟨le_rfl,h.1.le,h.2.le⟩
lemma after (h:Notch s x):s.Cell x s.b:=⟨h.1.le,h.2.le,le_rfl⟩
lemma seam (h:Notch s x):(fore s x).b=x∧(aft s x).a=x :=
  ⟨(h.before.trim h.1).2,(h.after.trim h.2).1⟩
lemma apart (h:Notch s x):(fore s x).Apart (aft s x) :=
  Or.inl (h.seam.1.trans h.seam.2.symm).le
lemma sum (h:Notch s x):s.mu=(fore s x).mu+(aft s x).mu:=by
  rw [fore,aft,h.before.trim_mu h.1,h.after.trim_mu h.2,s.muOn_add,s.muOn_full]
lemma le_fore (h:Notch s x) (ht:t ≤ s) (p:t.b≤x):t≤fore s x:=by
  rw [Slot.le_def,HB.subset] at ht ⊢
  rw [fore,s.trim_t]
  exact ⟨⟨(h.before.trim h.1).1.le.trans ht.1.1,p.trans h.seam.1.ge⟩,ht.2⟩
lemma le_aft (h:Notch s x) (ht:t ≤ s) (p:x≤t.a):t≤aft s x:=by
  rw [Slot.le_def,HB.subset] at ht ⊢
  rw [aft,s.trim_t]
  exact ⟨⟨h.seam.2.le.trans p,ht.1.2.trans (h.after.trim h.2).2.ge⟩,ht.2⟩
end Notch
open Wise in
structure Wise (z:Params) {kx:HX.Sig z.G} {C:HX z.G kx} {X:Slot→C.Obj}
    (r:∀ s t,(HX.Hom (X s) (X t))):Prop where
  legal_X:Legal X
  legal_r:Legal r
  self {s:Slot}:z.Live s → r s s=Hom.id _
  trans {s t u:Slot}:z.Live s→t ≤ s→u≤t→(r t u).comp (r s t)=r s u
  split {s:Slot} {x:(fixed ℝ)}:z.Live s→Notch s x →
    ((r s (fore s x)).pair (r s (aft s x))).Bijective
namespace Wise
variable {C:HX z.G kx} {X Y:Slot→C.Obj}
  {r:∀ s t,(HX.Hom (X s) (X t))} (w:Wise z r) {o:Obs z.G}
open Filter NSA.Lift
private def foreStamp (s:Stamp) (x:ℝ):Stamp :=
  if h:s.a<x∧x<s.b then
    ⟨⟨s.a,x,s.pos,h.1⟩,s.t,s.t_pos,h.2.le.trans s.b_le⟩
  else s
private lemma foreLift (h:Notch s x):fore s x=Lift.map₂ foreStamp s x:=by
  obtain ⟨j,S,T,hs,hx⟩:=pair_rep_hy s x
  have a0:=rep_map Band.a (rep_map Stamp.toBand hs)
  have b0:=rep_map Band.b (rep_map Stamp.toBand hs)
  have hl:=(plt a0 hx).mp h.1
  have hr:=(plt hx b0).mp h.2
  have u:=rep_map₂ foreStamp hs hx
  apply Slot.ext
  · apply HB.ext
    · change (fore s x).a=_
      rw [(h.before.trim h.1).1]
      apply (a0.eq_iff (rep_map Band.a (rep_map Stamp.toBand u))).mpr
      filter_upwards [hl,hr] with i l r
      have e:(S i).a<T i∧T i<(S i).b:=⟨l,r⟩
      simp only [foreStamp,dif_pos e]
    · change (fore s x).b=_
      rw [(h.before.trim h.1).2]
      apply (hx.eq_iff (rep_map Band.b (rep_map Stamp.toBand u))).mpr
      filter_upwards [hl,hr] with i l r
      have e:(S i).a<T i∧T i<(S i).b:=⟨l,r⟩
      simp only [foreStamp,dif_pos e]
  · rw [fore,Slot.trim_t]
    apply ((rep_map Stamp.t hs).eq_iff (rep_map Stamp.t u)).mpr
    filter_upwards [hl,hr] with i l r
    have e:(S i).a<T i∧T i<(S i).b:=⟨l,r⟩
    simp only [foreStamp,dif_pos e]
private lemma forePlot {J:Probe} {s:J→Slot} {x:J→Hy ℝ}
    (hs:Plot s) (hx:Plot x) (h:∀ i,Notch (s i) (x i)) :
    Plot (fun i=>fore (s i) (x i)):=by
  simp only [fun i=>foreLift (h i)]
  exact Lift.plot_map₂ foreStamp hs hx
private def aftStamp (s:Stamp) (x:ℝ):Stamp :=
  if h:s.a<x∧x<s.b then
    ⟨⟨x,s.b,s.pos.trans h.1,h.2⟩,s.t,s.t_pos,s.b_le.trans (mul_le_mul_of_nonneg_left h.1.le zero_le_two)⟩
  else s
private lemma aftLift (h:Notch s x):aft s x=Lift.map₂ aftStamp s x:=by
  obtain ⟨j,S,T,hs,hx⟩:=pair_rep_hy s x
  have a0:=rep_map Band.a (rep_map Stamp.toBand hs)
  have b0:=rep_map Band.b (rep_map Stamp.toBand hs)
  have hl:=(plt a0 hx).mp h.1
  have hr:=(plt hx b0).mp h.2
  have u:=rep_map₂ aftStamp hs hx
  apply Slot.ext
  · apply HB.ext
    · change (aft s x).a=_
      rw [(h.after.trim h.2).1]
      apply (hx.eq_iff (rep_map Band.a (rep_map Stamp.toBand u))).mpr
      filter_upwards [hl,hr] with i l r
      have e:(S i).a<T i∧T i<(S i).b:=⟨l,r⟩
      simp only [aftStamp,dif_pos e]
    · change (aft s x).b=_
      rw [(h.after.trim h.2).2]
      apply (b0.eq_iff (rep_map Band.b (rep_map Stamp.toBand u))).mpr
      filter_upwards [hl,hr] with i l r
      have e:(S i).a<T i∧T i<(S i).b:=⟨l,r⟩
      simp only [aftStamp,dif_pos e]
  · rw [aft,Slot.trim_t]
    apply ((rep_map Stamp.t hs).eq_iff (rep_map Stamp.t u)).mpr
    filter_upwards [hl,hr] with i l r
    have e:(S i).a<T i∧T i<(S i).b:=⟨l,r⟩
    simp only [aftStamp,dif_pos e]
private lemma aftPlot {J:Probe} {s:J→Slot} {x:J→Hy ℝ}
    (hs:Plot s) (hx:Plot x) (h:∀ i,Notch (s i) (x i)) :
    Plot (fun i=>aft (s i) (x i)):=by
  simp only [fun i=>aftLift (h i)]
  exact Lift.plot_map₂ aftStamp hs hx
include w
open Classical in
def dial (w:Wise z r) (s:Slot):RadialView (X s):=fun x =>
  if h:z.Live s∧Notch s x then
    (Hom.inv _ (w.split h.1 h.2)).comp ((r s (fore s x)).pair 0)
  else if s.b≤x then Hom.id _ else 0
omit w in
set_option maxHeartbeats 410000 in
lemma legal_dial (z:Params) {kx:HX.Sig z.G} (C:HX z.G kx):Legal (@dial z kx C):=by
  classical
  unfold dial
  intro w1
  refine plot_fun fun w2 w3 X w4 => ?_
  refine plot_fun fun w5 w6 r w8 => ?_
  refine plot_fun fun w9 w10 v _ => ?_
  refine plot_fun fun w13 w14 s w16 => ?_
  refine plot_fun fun w17 w18 x w20 => ?_
  refine plot_dite ?_ ?_ ?_
  · have m:=w16.reindex w18
    have i:=Lift.plot_map Stamp.toBand m
    have ha:=Lift.plot_map Band.a i
    have hb:=Lift.plot_map Band.b i
    have ht:=Lift.plot_map Stamp.t m
    have hi:=Lift.plot_map (fun x:ℝ=>x⁻¹) ha
    have c:=legal_auto z.slotCap w17
    have p:=(legal_truth w17).app (Lift.plot_map₂ (fun a b:ℝ=>a≤b) hb c)
    have q:=(legal_truth w17).app (Lift.plot_map₂ (fun a b:ℝ=>a≤b) hi c)
    have r:=(legal_truth w17).app (Lift.plot_map₂ (fun a b:ℝ=>a≤b) ht c)
    have l:=(legal_truth w17).app (Lift.plot_map₂ (fun a b:ℝ=>a<b) ha w20)
    have u:=(legal_truth w17).app (Lift.plot_map₂ (fun a b:ℝ=>a<b) w20 hb)
    have v:=((legal_and w17).app p).app (((legal_and w17).app q).app r)
    exact ((legal_and w17).app v).app (((legal_and w17).app l).app u)
  · refine plot_fun fun w21 w22 w23 _ => ?_
    have hs:=(w16.reindex w18).reindex w22
    have hx:=w20.reindex w22
    have hf:=forePlot hs hx (fun i=>(w23 i).2)
    have ht:=aftPlot hs hx (fun i=>(w23 i).2)
    exact (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp w21) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ((w16.reindex w18).reindex w22))) (Plot.app (Plot.app (Obj.legal_prod w21) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) hf)) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ht))) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ((w16.reindex w18).reindex w22))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_inv w21) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ((w16.reindex w18).reindex w22))) (Plot.app (Plot.app (Obj.legal_prod w21) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) hf)) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ht))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pair w21) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ((w16.reindex w18).reindex w22))) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) hf)) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ht)) (Plot.app (Plot.app ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) ((w16.reindex w18).reindex w22)) hf)) (Plot.app (Plot.app ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) ((w16.reindex w18).reindex w22)) ht))) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pair w21) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ((w16.reindex w18).reindex w22))) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) hf)) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ht)) (Plot.app (Plot.app ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) ((w16.reindex w18).reindex w22)) hf)) (Plot.app (Plot.app (Hom.legal_zero w21) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ((w16.reindex w18).reindex w22))) (Plot.app (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22) ht))))
  · refine plot_fun fun w21 w22 w23 _ => ?_
    have hs:=(w16.reindex w18).reindex w22
    have hX:=(((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).app hs
    have hb:=Lift.plot_map Band.b (Lift.plot_map Stamp.toBand hs)
    refine plot_ite ?_ ((Hom.legal_id w21).app hX) (((Hom.legal_zero w21).app hX).app hX)
    exact (legal_truth w21).app (Lift.plot_map₂ (fun a b:ℝ=>a≤b) hb (w20.reindex w22))
lemma dial_legal:Legal w.dial:=by
  exact (((legal_dial z C).app w.legal_X).app w.legal_r).app (by exact (fun _=>(plot_proof _)))
lemma test (hs:z.Live s) (x:(fixed ℝ)) {a b:(X s).El o}
    (l:∀ t,t ≤ s→t.b≤x → r s t a=r s t b)
    (p:∀ t,t ≤ s→x≤t.a → r s t a=r s t b):a=b:=by
  rcases le_or_gt s.b x with e|e
  · simpa [w.self hs] using l s le_rfl e
  rcases le_or_gt x s.a with f|f
  · simpa [w.self hs] using p s le_rfl f
  have h:Notch s x:=⟨f,e⟩
  apply (w.split hs h).1
  rw [Hom.pair_apply,Hom.pair_apply,
      l _ (fore_le s x) h.seam.1.le,p _ (aft_le s x) h.seam.2.ge]
lemma halves (hs:z.Live s) (h:Notch s x) (a:(X s).El o) :
    r s (fore s x) (w.dial s x a)=r s (fore s x) a ∧
    r s (aft s x) (w.dial s x a)=0:=by
  rw [dial,dite_eq_left ⟨hs,h⟩,Hom.comp_apply]
  have:=Hom.apply_inv (w.split hs h) (((r s (fore s x)).pair 0) a)
  rw [HX.Obj.El.ext_iff] at this
  simpa only [Hom.pair_apply,Hom.zero_apply,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair] using this
lemma start (h:x ≤ s.a):w.dial s x=0:=by
  rw [dial,dite_eq_right (fun p=>(not_lt_of_ge h) p.2.1),ite_eq_right (not_le.mpr (h.trans_lt s.lt))]
lemma finish (h:s.b≤x):w.dial s x=Hom.id _:=by
  rw [dial,dite_eq_right (fun p=>(not_lt_of_ge h) p.2.2),ite_eq_left h]
lemma before (hs:z.Live s) (ht:t ≤ s) (p:t.b≤x) (a:(X s).El o) :
    r s t (w.dial s x a)=r s t a:=by
  rcases le_or_gt s.b x with e|e
  · rw [w.finish e,Hom.id_apply]
  have l:=HB.subset.mp ((Slot.le_def ..).mp ht).1
  have h:Notch s x:=⟨l.1.trans_lt (t.lt.trans_le p),e⟩
  rw [← w.trans hs (fore_le ..) (h.le_fore ht p),Hom.comp_apply,(w.halves hs h a).1,
      Hom.comp_apply]
lemma after (hs:z.Live s) (ht:t ≤ s) (p:x≤t.a) (a:(X s).El o) :
    r s t (w.dial s x a)=0:=by
  rcases le_or_gt x s.a with e|e
  · simp [w.start e]
  have l:=HB.subset.mp ((Slot.le_def ..).mp ht).1
  have h:Notch s x:=⟨e,p.trans_lt (t.lt.trans_le l.2)⟩
  rw [← w.trans hs (aft_le ..) (h.le_aft ht p),Hom.comp_apply,(w.halves hs h a).2,
      Hom.apply_zero]
lemma dial_res (hs:z.Live s) (ht:t ≤ s) (x) :
    (r s t).comp (w.dial s x)=(w.dial t x).comp (r s t):=by
  apply HX.Hom.ext;intro a
  rw [Hom.comp_apply,Hom.comp_apply]
  apply w.test (hs.mono ht) x
  · intro u hu p
    rw [w.before (hs.mono ht) hu p]
    rw [← Hom.comp_apply,w.trans hs ht hu,w.before hs (hu.trans ht) p,
        ← Hom.comp_apply,w.trans hs ht hu]
  · intro u hu p
    rw [w.after (hs.mono ht) hu p, ← Hom.comp_apply,w.trans hs ht hu]
    exact w.after hs (hu.trans ht) p a
lemma dial_map {q:∀ s t,(HX.Hom (Y s) (Y t))} (v:Wise z q)
    (hs:z.Live s) (f:∀ t,(HX.Hom (X t) (Y t)))
    (comm:∀ t,t ≤ s→(q s t).comp (f s)=(f t).comp (r s t)) (x) :
    (v.dial s x).comp (f s)=(f s).comp (w.dial s x):=by
  apply HX.Hom.ext;intro a
  rw [Hom.comp_apply,Hom.comp_apply]
  apply v.test hs x
  · intro t ht p
    rw [v.before hs ht p, ← Hom.comp_apply, ← Hom.comp_apply,comm t ht,
        Hom.comp_apply,Hom.comp_apply,w.before hs ht p]
  · intro t ht p
    rw [v.after hs ht p, ← Hom.comp_apply,comm t ht,
        Hom.comp_apply,w.after hs ht p,Hom.apply_zero]
lemma dial_on (hs:z.Live s):(w.dial s).On s.a s.b:=by
  refine ⟨w.dial_legal.app (by exact (fun w0=>(legal_auto s w0))), ?_,w.start le_rfl,w.finish le_rfl⟩
  intro x y
  ·
    apply HX.Hom.ext;intro a
    rw [Hom.comp_apply]
    apply w.test hs x
    · intro t ht p
      rw [w.before hs ht p]
      rcases le_total y x with h|h
      · rw [min_eq_right h]
      · rw [min_eq_left h,w.before hs ht (p.trans h),w.before hs ht p]
    · intro t ht p
      rw [w.after hs ht p,w.after hs ht ((min_le_left x y).trans p)]
lemma notch_rank (hs:z.Live s) (h:Notch s x) :
    (w.dial s x).rank=(X (fore s x)).dim:=by
  have surj:(r s (fore s x)).Surjective:=by
    intro o a
    obtain ⟨b,hb⟩:=(w.split hs h).2 (a.pair 0)
    exact ⟨b,by simpa using congrArg HX.Obj.El.fst hb⟩
  have ker:(w.dial s x).ker=(r s (fore s x)).ker:=by
    apply HX.Obj.Sub.ext;intro a
    rw [Hom.mem_ker,Hom.mem_ker]
    constructor
    · intro ha
      rw [← (w.halves hs h a).1,ha,Hom.apply_zero]
    · intro ha
      apply (w.split hs h).1
      simp [(w.halves hs h a).1,(w.halves hs h a).2,ha]
  rw [← surj.rank,Hom.rank,Hom.rank]
  apply add_left_cancel (a:=(w.dial s x).ker.dim)
  rw [Hom.dim_ker_add_range,ker,Hom.dim_ker_add_range]
omit w in
lemma slice_diff {P:C.Obj} {r:RadialView P} {a b:(fixed ℝ)} (h:r.On a b)
    (e:x≤y):(r.slice x y).rank+(r x).rank=(r y).rank:=by
  have step:=(r x).dim_inf_ker_add_image (r y).range
  rw [inf_comm, ← h.range_slice e] at step
  have image:(r x).image (r y).range=(r x).range:=by
    rw [Hom.range, ← Hom.image_comp,h.comp,min_eq_left e]
    rfl
  rwa [image] at step
lemma dial_rank (hs:z.Live s) (k:z.G.R)
    (d:∀ t,t ≤ s→(X t).dim=k*z.G.res t.mu)
    (c:s.Cell x y) :
    ((w.dial s).slice x y).rank=k*z.G.res (s.muOn x y):=by
  have pref (t:(fixed ℝ)) (p:s.a≤t) (q:t ≤ s.b) :
      (w.dial s t).rank=k*z.G.res (s.muOn s.a t):=by
    rcases eq_or_lt_of_le p with rfl|lt
    · simp [w.start (le_refl s.a),Slot.muOn_self,Hom.rank]
      apply HX.Obj.Sub.ext;intro a;simp [Hom.mem_range,eq_comm]
    rcases eq_or_lt_of_le q with rfl|gt
    · have surj:(Hom.id (X s)).Surjective:=by intro _ a;exact ⟨a,by simp⟩
      rw [w.finish le_rfl,surj.rank,d s le_rfl,s.muOn_full]
    have h:Notch s t:=⟨lt,gt⟩
    rw [w.notch_rank hs h,d _ (fore_le ..),fore,h.before.trim_mu h.1]
  apply add_right_cancel (b:=(w.dial s x).rank)
  rw [slice_diff (w.dial_on hs) c.2.1,pref x c.1 (c.2.1.trans c.2.2),
      pref y (c.1.trans c.2.1) c.2.2,add_comm, ← mul_add,
      ← Scale.res_add,Slot.muOn_add]
  all_goals
    have dr:z.d≤z.r:=by
      by_contra! hr
      exact z.gaps_d.2 (z.on_r.2.mono hr.le)
    have mod:z.G.Mod s.mu:=hs.mu.2.mono (dr.trans (z.on_h.2.le.trans z.on_G.2.1.le))
    exact mod.of_between (s.muOn_nonneg (by first | exact c.1 | exact c.2.1))
      ((le_abs_self _).trans (s.abs_muOn _ _))
end Wise
end OAI.NumberTheory.RankCircuits.Frost
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
structure Clock (G:Scale) where
  L:(fixed ℕ)
  g:(fixed ℕ)
  g_inf:(Much 2 1 ((g:(fixed ℝ))))
  g_le:g≤L
  N_mod:G.Mod ((2^(L*g^3):(fixed ℕ)):(fixed ℝ))
  room:(2:(fixed ℕ))^((2^L:(fixed ℕ))^10)≤horizonN
variable {G:Scale}
namespace Clock
variable (c:Clock G)
def q:(fixed ℕ):=2^c.L
def S:(fixed ℕ):=2^(c.L*c.g)
def M:(fixed ℕ):=2^(c.L*c.g^2)
def N:(fixed ℕ):=2^(c.L*c.g^3)
def t:(fixed ℕ):=c.L*c.g
class Fast:Prop where
  gossip:G.Mod ((2^(c.t^2):(fixed ℕ)):(fixed ℝ))
end Clock
lemma nat_bdd (n:ℕ):Grow 2 (n:Hy ℝ) 1:=by
  induction n with
  | zero=>rw [Nat.cast_zero];exact Grow.zero _
  | succ n ih=>rw [Nat.cast_succ];exact Grow.add ih (Grow.refl _)
lemma pow_mod (x:Hy ℝ) (n:ℕ):Grow x (x^n) 1:=(Grow.selfBound _).powOne n
private lemma much_of_pow {x y:Hy ℝ} (hx:2≤x)
    (h:∀ n:ℕ,x^n<y):Much x 1 y:=by
  rintro ⟨n,hn⟩
  rw [abs_one,mul_one,abs_of_pos (zero_lt_two.trans_le hx),max_eq_right hx] at hn
  exact (h n).not_ge ((le_abs_self y).trans hn)
lemma two_fast (x:Hy ℕ) (h:Much 2 1 (x:Hy ℝ)) :
    Much (x:Hy ℝ) 1 ((2^x:Hy ℕ):Hy ℝ):=by
  apply much_of_pow (h.lt_of_mod (Grow.twoBound _) (trop_hnatCast x)).le
  intro n
  obtain ⟨N,hN⟩:=Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num:(1:ℝ)<2)).eventually
      (gt_mem_nhds zero_lt_one))
  have hh:=(h.lt_of_mod (nat_bdd N) (trop_hnatCast x)).le
  refine zc fun _=>zx x (zs ℕ) fun a ha=>zp hh (ple (zs (N:ℝ)) (phnat (α:=ℝ) ha)) fun r hr =>
    zb (zf (plt (pnp n (phnat (α:=ℝ) (ha.reidx r))) (phnat (α:=ℝ) (ppow (zs (2:ℕ)) (ha.reidx r)))) ?_)
  intro i
  simpa using (div_lt_one (by positivity)).mp (hN (a (r i)) (by exact_mod_cast hr i))
lemma two_gap (x y:Hy ℕ) (hx:1≤(x:Hy ℝ)) (h:Much 2 (x:Hy ℝ) y) :
    Much ((2^x:Hy ℕ):Hy ℝ) 1 ((2^y:Hy ℕ):Hy ℝ):=by
  apply much_of_pow
  · refine zc fun _=>zx x (zs ℕ) fun a ha=>zp hx (ple (zs (1:ℝ)) (phnat (α:=ℝ) ha)) fun r hr =>
      zb (zf (ple (zs (2:ℝ)) (phnat (α:=ℝ) (ppow (zs (2:ℕ)) (ha.reidx r)))) ?_)
    intro i
    have u:1≤a (r i):=by exact_mod_cast hr i
    exact_mod_cast le_self_pow₀ (by decide:1≤(2:ℕ)) (Nat.ne_of_gt u)
  intro n
  have hh:(x:Hy ℝ)*n<y:=by
    have u:=Grow.mul (Grow.refl (g:=(2:Hy ℝ)) (x:Hy ℝ)) (nat_bdd n)
    rw [mul_one] at u
    exact h.lt_of_mod u (trop_hnatCast y)
  refine zc fun _=>zx x (zs ℕ) fun a ha=>zx y (zs ℕ) fun b hb =>
    zp hh (plt (pm (phnat (α:=ℝ) ha) (zs (n:ℝ))) (phnat (α:=ℝ) hb)) fun r hr =>
    zb (zf (plt (pnp n (phnat (α:=ℝ) (ppow (zs (2:ℕ)) (ha.reidx r)))) (phnat (α:=ℝ) (ppow (zs (2:ℕ)) (hb.reidx r)))) ?_)
  intro i
  have u:a (r i)*n<b (r i):=by exact_mod_cast hr i
  exact_mod_cast (show ((2:ℕ)^a (r i))^n<2^b (r i) by rw [←pow_mul];exact pow_lt_pow_right₀ (by decide) u)
lemma two_mod (x y:Hy ℕ) (h:Grow 2 (x:Hy ℝ) y) :
    Grow ((2^y:Hy ℕ):Hy ℝ) ((2^x:Hy ℕ):Hy ℝ) 1:=by
  obtain ⟨n,hn⟩:=h
  refine ⟨2^n, ?_⟩
  rw [abs_of_nonneg (trop_hnatCast x),abs_of_nonneg (trop_hnatCast y),abs_of_pos zero_lt_two,max_self] at hn
  rw [abs_one,mul_one,abs_of_nonneg (trop_hnatCast _),abs_of_nonneg (trop_hnatCast _)]
  apply le_trans _ (pow_le_pow_left₀ (trop_hnatCast _) (le_max_right _ _) _)
  refine zc fun _=>zx x (zs ℕ) fun a ha=>zx y (zs ℕ) fun b hb =>
    zp hn (ple (phnat (α:=ℝ) ha) (pm (pnp n (zs (2:ℝ))) (phnat (α:=ℝ) hb))) fun r hr =>
    zb (zf (ple (phnat (α:=ℝ) (ppow (zs (2:ℕ)) (ha.reidx r))) (pnp (2^n) (phnat (α:=ℝ) (ppow (zs (2:ℕ)) (hb.reidx r))))) ?_)
  intro i
  have u:a (r i)≤2^n*b (r i):=by exact_mod_cast hr i
  exact_mod_cast (show (2:ℕ)^a (r i)≤(2^b (r i))^(2^n) by rw [←pow_mul,mul_comm (b _)];exact pow_le_pow_right₀ (by decide) u)
variable (c:Clock G)
lemma Clock.g_trigger:Much 2 1 (c.g:Hy ℝ)∧(c.g:Hy ℝ)≤c.L :=
  ⟨c.g_inf,hnatCast_le.mpr c.g_le⟩
lemma Clock.L_trigger:Much 2 1 (c.L:Hy ℝ)∧Much (c.L:Hy ℝ) 1 (c.q:Hy ℝ):=by
  have h:=c.g_inf.trans_grow (Grow.of_nonneg_le (trop_hnatCast _) c.g_trigger.2)
  exact ⟨h,two_fast _ h⟩
private lemma Clock.growStep (x:Hy ℕ) (h:1≤(x:Hy ℝ)) :
    Much ((2^x:Hy ℕ):Hy ℝ) 1 ((2^(x*c.g):Hy ℕ):Hy ℝ):=by
  apply two_gap _ _ h
  have u:=c.g_inf.mul_cancel_right (zero_lt_one.trans_le h).ne'
  rwa [one_mul,mul_comm,←hnatCast_mul] at u
private lemma Clock.Lone:1≤(c.L:Hy ℝ) :=
  (c.L_trigger.1.lt_of_mod (Grow.refl _) (trop_hnatCast _)).le
private lemma Clock.gone:1≤(c.g:Hy ℝ) :=
  (c.g_inf.lt_of_mod (Grow.refl _) (trop_hnatCast _)).le
lemma Clock.N_trigger :
    G.Mod c.N∧Much (c.M:Hy ℝ) 1 (c.N:Hy ℝ):=by
  refine ⟨c.N_mod,?_⟩
  unfold Clock.M Clock.N
  rw [pow_succ _ 2,←mul_assoc]
  exact c.growStep _ (by rw [hnatCast_mul,hnatCast_pow];exact one_le_mul_of_one_le_of_one_le c.Lone (one_le_pow₀ c.gone))
lemma Clock.M_trigger :
    Much (c.M:Hy ℝ) 1 G.v∧Much (c.S:Hy ℝ) 1 (c.M:Hy ℝ):=by
  constructor
  · exact fun h=>c.N_trigger.2 (Grow.expand c.N_trigger.1 h)
  · unfold Clock.M Clock.S
    rw [sq,←mul_assoc]
    exact c.growStep _ (by rw [hnatCast_mul];exact one_le_mul_of_one_le_of_one_le c.Lone c.gone)
lemma Clock.S_trigger :
    Much (c.S:Hy ℝ) 1 G.v∧Much (c.q:Hy ℝ) 1 (c.S:Hy ℝ) :=
  ⟨c.M_trigger.1.shrink (Grow.of_not_flip c.M_trigger.2),c.growStep _ c.Lone⟩
lemma Clock.q_trigger :
    Much (c.q:Hy ℝ) 1 G.v∧Much 2 1 (c.q:Hy ℝ) :=
  ⟨c.S_trigger.1.shrink (Grow.of_not_flip c.S_trigger.2),c.L_trigger.2.shrink (Grow.twoBound _)⟩
lemma Clock.t_trigger:(c.t:Hy ℝ)=(c.L:Hy ℝ)*c.g:=hnatCast_mul _ _
def Clock.d:G.R:=G.res c.q
lemma Clock.testable {A:Obj} [HFinite A] {n:Hy ℕ}
    (h:hcard A≤2^n) (w:Grow 2 (n:Hy ℝ) ((c.q:Hy ℝ)^10)):Testable A:=by
  have hp:(hcard A:Hy ℝ)≤((2^n:Hy ℕ):Hy ℝ):=hnatCast_le.mpr h
  have r:((2^(c.q^10):Hy ℕ):Hy ℝ)≤horizonH:=hnatCast_le.mpr c.room
  rw [testable_iff_card]
  exact (Grow.of_nonneg_le (trop_hnatCast _) hp).trans ((two_mod n (c.q^10) (by rwa [hnatCast_pow])).expand
    ((Grow.of_nonneg_le (trop_hnatCast _) r).trans (Grow.selfBound _)))
lemma Clock.depth [c.Fast] (n:Hy ℕ) (w:Grow 2 (n:Hy ℝ) ((c.t:Hy ℝ)^2)) :
    G.Mod ((2^n:Hy ℕ):Hy ℝ) :=
  (two_mod n (c.t^2) (by rwa [hnatCast_pow])).expand (Fast.gossip (c:=c))
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Growth Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y:C.Obj}
variable {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
lemma sum_reindex (e:HEquiv I J) (f:J→(Hom X Y)) (hf:Legal f) :
    ((Hom.sum fun i=>f (e i)))=(Hom.sum fun j=>f j):=by
  classical
  calc
    _=(Hom.sum fun i=>(Hom.sum fun j=>(if e i=j then f j else 0))):=by simp
    _=_:=by
      have h:Legal (fun (i:I) (j:J)=>if e i=j then f j else 0) :=
        fun _=>plot_fun fun P _ _ hi=>plot_fun fun Q r _ hj=>plot_ite
          (Plot.app (Plot.app (Plot.app (legal_internal_eq Q) (legal_auto J Q))
            (Prog.plot_read _ _ _ (Prog.plot_push _ _ (legal_auto _ Q) (hi.reindex r)))) hj)
          (Plot.app (hf Q) hj) (legal_auto _ Q)
      rw [sum_comm h];apply sum_congr;intro j
      rw [sum_eq_single (hsymm e j)]
      · simp
      intro i hi
      have:e i≠j:=by intro h;subst j;simp at hi
      simp [this]
lemma sum_pair (f:((ProdObj I J))→(Hom X Y)) (hf:Legal f) :
    ((Hom.sum fun x=>f x))=(Hom.sum fun i=>(Hom.sum fun j=>f (ipair i j))):=by
  classical
  calc
    _=(Hom.sum fun x=>(Hom.sum fun i=>(Hom.sum fun j=>(if ipair i j=x then f x else 0)))):=by
      apply sum_congr;intro x
      have hx (i j):ipair i j=x↔i=ifst x∧j=isnd x:=by
        (suffices q7:∀ {I J:Type} (i:I) (j:J) (x:I×J),(i,j)=x↔i=x.1∧j=x.2 by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (J) (zs (Type)) (fun w3 w4=>(zd (i) w2 (fun w5 w6 w7=>(zd (j) (w4.reidx w5) (fun w8 w9 w10=>(zd (x) (rep_prod ((w2.reidx w5).reidx w8) ((w4.reidx w5).reidx w8)) (fun w11 w12 w13=>(zb (zf (zi (ze (by exact zr (zm (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (((w4.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11))) w13) (za (ze ((w7.reidx w8).reidx w11) (rep_ifst (((w2.reidx w5).reidx w8).reidx w11) (((w4.reidx w5).reidx w8).reidx w11) w13)) (ze (w10.reidx w11) (rep_isnd (((w2.reidx w5).reidx w8).reidx w11) (((w4.reidx w5).reidx w8).reidx w11) w13)))) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>w6 (w8.run i)) (w11.run w14)) (w9 (w11.run w14)) (w12 w14))))))))))))))))));intro I J i j x;cases x;simp
      rw [sum_eq_single (ifst x)]
      · simp [hx]
      intro i hi;simp [hx,hi]
    _=_:=by
      have h:Legal (fun (x:ProdObj I J) (i:I) (j:J)=>if ipair i j=x then f x else 0) :=
        fun _=>plot_fun fun P _ _ hx=>plot_fun fun Q r _ hi=>plot_fun fun R u _ hj=>plot_ite
          (Plot.app (Plot.app (Plot.app (legal_internal_eq R) (legal_auto _ R))
            (Plot.app (Plot.app (legal_ipair R) (hi.reindex u)) hj)) ((hx.reindex r).reindex u))
          (Plot.app (hf R) ((hx.reindex r).reindex u)) (legal_auto _ R)
      have l:Legal (fun (x:ProdObj I J) (i:I)=>Hom.sum fun j:J=>if ipair i j=x then f x else 0) :=
        fun _=>plot_fun fun P _ _ hx=>plot_fun fun Q r _ hi =>
          Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum Q) (legal_auto J Q)) (plot_proof _)) (legal_auto X Q)) (legal_auto Y Q))
            (Plot.app (Plot.app (h Q) (hx.reindex r)) hi)
      rw [sum_comm l];apply sum_congr;intro i
      have v:Legal (fun (x:ProdObj I J) (j:J)=>if ipair i j=x then f x else 0) :=
        fun _=>plot_fun fun P _ _ hx=>Plot.app (Plot.app (h P) hx) (legal_auto i P)
      rw [sum_comm v];simp
lemma sum_bool (f:fixed Bool→(Hom X Y)) :
    ((Hom.sum fun x=>f x))=f (std false)+f (std true):=by
  classical
  calc
    _=(Hom.sum fun x=>((if x=std false then f (std false) else 0) +
        (if x=std true then f (std true) else 0))):=by
      apply sum_congr;intro x
      have ne:std false≠std true:=by refine (finish (j:=Stage.first) _ (fun i=>¬false=true) (zn (ze (zs (false)) (zs (true)))) (fun _ => ?_));simp
      obtain e | e:x=std false∨x=std true:=by (suffices q7:∀ (x:Bool),x=false∨x=true by exact (zc (fun w0=>(zx (x) (zs (Bool)) (fun w1 w2=>(zb (zf (zo (ze w2 (zs (false))) (ze w2 (zs (true)))) (fun w3=>(@q7 (w1 w3))))))))));intro x;simp
      · simp [e,ne]
      · simp [e,ne.symm]
    _=_:=by
      have a (b:Bool):Legal (fun x:fixed Bool=>if x=std b then f (std b) else 0) :=
        fun _=>plot_fun fun P _ _ hx=>plot_ite
          (Plot.app (Plot.app (Plot.app (legal_internal_eq P) (legal_auto _ P)) hx) (legal_auto _ P)) (legal_auto _ P) (legal_auto _ P)
      rw [sum_add (a false) (a true)];simp
lemma copies_two_ker (two:(id Y+id Y).ker = ⊥)
    (f:Hom X Y) (b:(fixed ℕ)) [G.Small (HFin (2^b))] :
    ((Hom.sum fun _:HFin (2^b)=>f)).ker=f.ker:=by
  let n (i:(fixed ℕ)):(fixed ℕ):=2^(min i b)
  have mod:G.Mod (2^b:(fixed ℕ)):=by
    simpa using G.small_mod (HFin (2^b))
  have small (i):G.Small (HFin (n i)):=by
    have le:(n i:(fixed ℝ))≤(2^b:(fixed ℕ)):=by
      unfold n
      refine zc fun _=>zx i (zs ℕ) fun a ha=>zx b (zs ℕ) fun u hu =>
        zb (zf (ple (phnat (α:=ℝ) (ppow (zs (2:ℕ)) (pmin ha hu))) (phnat (α:=ℝ) (ppow (zs (2:ℕ)) hu))) ?_)
      intro j
      exact_mod_cast Nat.pow_le_pow_right (by decide:0<2) (min_le_right (a j) (u j))
    exact Scale.small_hFin ((Grow.of_nonneg_le (trop_hnatCast _) le).trans mod)
  let c (i):=(Hom.sum fun _:HFin (n i)=>f)
  have start:c 0=f:=by
    obtain ⟨x,hx⟩:∃ x:HFin (n 0), ∀ y,y=x:=by
      unfold n
      refine zc fun _=>zx b (zs ℕ) fun u hu=>zb (zf (zw (q:=fun i y=>∀ z,z=y) (rep_hfin (ppow (zs (2:ℕ)) (pmin (zs (0:ℕ)) hu)))
        (fun x r y hy=>zl (p:=fun z=>z=x) (q:=fun i z=>z=y i) (rep_hfin (ppow (zs (2:ℕ)) (pmin (zs (0:ℕ)) (hu.reidx r)))) fun z p g hg=>ze hg (hy.reidx p))) ?_)
      intro j
      rw [min_eq_left (Nat.zero_le _),show (2:ℕ)^0=1 by rfl]
      exact ⟨0,fun _=>Subsingleton.elim _ _⟩
    exact sum_eq_single x fun y hy=>(hy (hx y)).elim
  have stop:c b=(Hom.sum fun _:HFin (2^b)=>f):=by
    obtain ⟨e⟩:Nonempty (HEquiv (HFin (n b)) (HFin (2^b))):=by
      unfold n;rw [min_self]
      refine zc fun _=>zx b (zs ℕ) fun u hu=>zb (zf (zj (zt (zm (zm zk (rep_hfin (ppow (zs (2:ℕ)) hu))) (rep_hfin (ppow (zs (2:ℕ)) hu))))) ?_)
      intro j;exact ⟨Equiv.refl _⟩
    exact sum_reindex e (fun _=>f) (fun _=>plot_fun fun w _ _ _=>legal_auto f w)
  have step (i) (hi:i<b):(c (i+1)).ker=(c i).ker:=by
    have z:c (i+1)=(id Y+id Y).comp (c i):=by
      obtain ⟨e⟩:Nonempty (HEquiv ((ProdObj (fixed Bool) (HFin (n i)))) (HFin (n (i+1)))):=by
        unfold n
        refine zc fun _=>zx i (zs ℕ) fun a ha=>zx b (zs ℕ) fun u hu=>zp hi (plt ha hu) fun r hr =>
          zb (zf (zj (zt (zm (zm zk (rep_prod (zs Bool) (rep_hfin (ppow (zs (2:ℕ)) (pmin (ha.reidx r) (hu.reidx r)))))) (rep_hfin (ppow (zs (2:ℕ)) (pmin (pa (ha.reidx r) (zs (1:ℕ))) (hu.reidx r))))))) ?_)
        intro j;have hi:=hr j
        rw [min_eq_left hi.le,min_eq_left hi]
        exact ⟨Fintype.equivOfCardEq (by simp [pow_succ'])⟩
      unfold c
      rw [← sum_reindex e _ (fun _=>plot_fun fun w _ _ _=>legal_auto f w),sum_pair _ (fun _=>plot_fun fun w _ _ _=>legal_auto f w),sum_bool]
      apply Hom.ext;intro x;simp
    rw [z,ker,preimage_comp,←ker,two];rfl
  have lb:(b:Hy ℝ)≤(2^b:Hy ℕ):=by
    refine zc fun _=>zx b (zs ℕ) fun a ha=>zb (zf (ple (phnat (α:=ℝ) ha) (phnat (α:=ℝ) (ppow (zs (2:ℕ)) ha))) ?_)
    intro j;exact_mod_cast (Nat.lt_two_pow_self (n:=a j)).le
  have ln:Legal n:=fun _=>plot_fun fun P _ _ hi =>
    Lift.plot_map₂ (fun a b:ℕ=>a^b) (legal_auto (2:Hy ℕ) P)
      (Lift.plot_map₂ min hi (legal_auto b P))
  have li:Legal (fun i=>HFin (n i)) :=
    fun _=>plot_fun fun P _ _ hi =>
      Prog.plot_readType _ _ (Prog.plot_push _ _ (legal_auto Prog.empty P) (Plot.app (ln P) hi))
  have lc:Legal c:=fun _=>plot_fun fun P _ _ hi =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum P) (Plot.app (li P) hi)) (plot_proof _)) (legal_auto X P)) (legal_auto Y P))
      (plot_fun fun Q _ _ _=>legal_auto f Q)
  have lk:Legal (fun i=>(c i).ker.dim):=fun _=>plot_fun fun P _ _ hi =>
    Plot.app (Plot.app (Sub.legal_dim P) (legal_auto X P))
      (Plot.app (Plot.app (Plot.app (legal_ker P) (legal_auto X P)) (legal_auto Y P)) (Plot.app (lc P) hi))
  have h:=Legal.descend lk (n:=b) ((Grow.of_nonneg_le (trop_hnatCast _) lb).trans mod) (fun i hi=>by rw [step i hi])
  rw [stop,start] at h
  refine Eq.symm (Sub.eq_of_le_of_dim_ge ?_ h)
  apply Sub.le_iff.mpr
  intro x hx
  simp at hx
  rw [mem_ker,sum_apply (fun _=>plot_fun fun w _ _ _=>legal_auto f w)];simp [hx]
end OAI.NumberTheory.RankCircuits.HX.Hom
end
