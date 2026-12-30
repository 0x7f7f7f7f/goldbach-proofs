import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_XTR_Lookup_Compile
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P024
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P025
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P035
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P041
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P045
import Mathlib.Algebra.Ring.Subring.Defs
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
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth
variable {G g:Scale} {x y z:fixed ℝ}
lemma Mod.by_upper (m:g.Mod y) (l:0≤x) (u:x≤y):g.Mod x :=
  m.dominate ((abs_of_nonneg l).trans_le u)
lemma by_neg_tiny (h:¬ g.Tiny x):g.Mod x⁻¹ :=
  Grow.inv_bounded (Classical.byContradiction h)
lemma Mod.div_nz (m:g.Mod x) (h:¬ g.Tiny y):g.Mod (x/y):=by
  rw [div_eq_mul_inv];exact m.mul (by_neg_tiny h)
lemma Mod.all_res (m:g.Mod x) (G:Scale):g.Mod (G.res x).val:=by
  rcases le_total g G with e|e
  · exact m.raise_res e
  · exact (G.res x).mod.mono e
lemma res_weak_pos (G:Scale) (h:0≤x):0≤G.res x:=by
  by_cases b:G.Mod x
  · exact res_pos_or_zero b h
  · rw [res_of_not_mod b]
lemma Tiny.by_upper (m:g.Tiny y) (l:0≤x) (u:x≤y):g.Tiny x :=
  m.dominate ((abs_of_nonneg l).trans_le u)
lemma Mod.almost (m:g.Mod y) (l:0≤x) (h:AlmostLE g.v x y):g.Mod x:=by
  have q:g.Tiny (Max.max (x-y) 0):=h
  exact (q.mod.add m).by_upper l (by linarith only [le_max_left (x-y) 0])
lemma Tiny.almost (m:g.Tiny y) (l:0≤x) (h:AlmostLE g.v x y):g.Tiny x:=by
  have q:g.Tiny (Max.max (x-y) 0):=h
  exact (q.add m).by_upper l (by linarith only [le_max_left (x-y) 0])
end OAI.NumberTheory.RankCircuits.NSA.Scale
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
omit [Group G] [HIdx S] in
private lemma opTypeRep {d:NSA.ShelfModel.Stage} {a:Sample→Type} (hS:Rep d S a) :
    Rep d (opObj S K G) (fun t=>Matrix (a t) (a t) (MonoidAlgebra K G)) :=
  repMatrix (MonoidAlgebra K G) hS hS
omit [Group G] [HIdx S] in
private lemma opCoeffRep {d:NSA.ShelfModel.Stage} {a:Sample→Type} {i j:S} {g:Hy G}
    {M:∀ t,Matrix (a t) (a t) (MonoidAlgebra K G)}
    {u v:∀ t,a t} {w:Sample→G}
    (hS:Rep d S a) (hA:Rep d A M) (hi:Rep d i u) (hj:Rep d j v) (hg:Rep d g w) :
    Rep d (A.coeff i j g) (fun t=>(M t (u t) (v t)).coeff (w t)) :=
  zr (zm (zm (zm (zm (zm zk hS) hA) hi) hj) hg)
@[simp] theorem coeff_zero (i j:S) (g:Hy G) :
    (0:Op S K G).coeff i j g=0:=by (suffices q7:∀ {S:Type} (i j:S) (g:G),((0:Matrix S S (MonoidAlgebra K G)) i j).coeff g=0 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (i) w2 (fun w3 w4 w5=>(zd (j) (w2.reidx w3) (fun w6 w7 w8=>(zx (g) (zs (G)) (fun w9 w10=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (by exact zr (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))) (f:=(fun ρ=>0)) (zm (zm zk ((w2.reidx w3).reidx w6)) ((w2.reidx w3).reidx w6)))) (w5.reidx w6)) w8) w10)) (zs (0))) (fun w11=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w11)) (w4 (w6.run w11)) (w7 w11) (w9 w11))))))))))))))));intro S i j g;rfl
@[simp] theorem coeff_add (A B:Op S K G) (i j:S) (g:Hy G) :
    (A+B).coeff i j g=A.coeff i j g+B.coeff i j g:=by (suffices q7:∀ {S:Type} (A B:Matrix S S (MonoidAlgebra K G)) (i j:S) (g:G),((A+B) i j).coeff g=(A i j).coeff g+(B i j).coeff g by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zd (B) (opTypeRep (K:=K) (G:=G) (w2.reidx w3)) (fun w6 w7 w8=>(zd (i) ((w2.reidx w3).reidx w6) (fun w9 w10 w11=>(zd (j) (((w2.reidx w3).reidx w6).reidx w9) (fun w12 w13 w14=>(zx (g) (zs (G)) (fun w15 w16=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (by exact zr (Γ:=((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))×Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.1.2+ρ.2)) (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)))) (w11.reidx w12)) w14) w16)) (pa (opCoeffRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w6).reidx w9).reidx w12) (((w5.reidx w6).reidx w9).reidx w12) (w11.reidx w12) w14 w16) (opCoeffRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w6).reidx w9).reidx w12) ((w8.reidx w9).reidx w12) (w11.reidx w12) w14 w16))) (fun w17=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w12.run w17)) ((fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w12.run w17)) ((fun i=>w7 (w9.run i)) (w12.run w17)) (w10 (w12.run w17)) (w13 w17) (w15 w17))))))))))))))))))));intro S A B i j g;rfl
@[simp] theorem coeff_sub (A B:Op S K G) (i j:S) (g:Hy G) :
    (A-B).coeff i j g=A.coeff i j g - B.coeff i j g:=by (suffices q7:∀ {S:Type} (A B:Matrix S S (MonoidAlgebra K G)) (i j:S) (g:G),((A - B) i j).coeff g=(A i j).coeff g - (B i j).coeff g by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zd (B) (opTypeRep (K:=K) (G:=G) (w2.reidx w3)) (fun w6 w7 w8=>(zd (i) ((w2.reidx w3).reidx w6) (fun w9 w10 w11=>(zd (j) (((w2.reidx w3).reidx w6).reidx w9) (fun w12 w13 w14=>(zx (g) (zs (G)) (fun w15 w16=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (by exact zr (Γ:=((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))×Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.1.2 - ρ.2)) (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)))) (w11.reidx w12)) w14) w16)) (ps (opCoeffRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w6).reidx w9).reidx w12) (((w5.reidx w6).reidx w9).reidx w12) (w11.reidx w12) w14 w16) (opCoeffRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w6).reidx w9).reidx w12) ((w8.reidx w9).reidx w12) (w11.reidx w12) w14 w16))) (fun w17=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w12.run w17)) ((fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w12.run w17)) ((fun i=>w7 (w9.run i)) (w12.run w17)) (w10 (w12.run w17)) (w13 w17) (w15 w17))))))))))))))))))));intro S A B i j g;rfl
@[simp] theorem coeff_sum {ι:Type*} (s:Finset ι) (f:ι→Op S K G) (i j:S) (g:Hy G) :
    (∑ a∈s,f a).coeff i j g = ∑ a∈s,(f a).coeff i j g:=by
  classical
  induction s using Finset.induction_on <;> simp_all
open Classical
lemma coeff_scalar (x:Hy K) (i j:S) (g:Hy G) :
    (scalar x).coeff i j g=if i=j∧1=g then x else 0:=by
  split_ifs with h <;> (first | ((suffices q7:∀ {S:Type} (i j:S) (g:G),i=j∧1=g → ∀ [capture:DecidableEq S] (x:K),(Matrix.diagonal (fun (x_1:S)=>MonoidAlgebra.single (1:G) x) i j).coeff g=x by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (i) w2 (fun w3 w4 w5=>(zd (j) (w2.reidx w3) (fun w6 w7 w8=>(zx (g) (zs (G)) (fun w9 w10=>(zp (h) (za (ze (w5.reidx w6) w8) (ze (zs (1)) w10)) (fun w11 w12=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk (((w2.reidx w3).reidx w6).reidx w11))) (fun w13 w14 w15=>(zx (x) (zs (K)) (fun w16 w17=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w11).reidx w13)) (by exact zr (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×K)) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun x=>MonoidAlgebra.single 1 ρ.2)) (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w11).reidx w13)) w15) w17))) (((w5.reidx w6).reidx w11).reidx w13)) ((w8.reidx w11).reidx w13)) ((w10.reidx w11).reidx w13))) w17) (fun w18=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w11.run i)) (w13.run w18)) ((fun i=>(fun i=>w4 (w6.run i)) (w11.run i)) (w13.run w18)) ((fun i=>w7 (w11.run i)) (w13.run w18)) ((fun i=>w9 (w11.run i)) (w13.run w18)) (w12 (w13.run w18)) (w14 w18) (w16 w18))))))))))))))))))))));intro S i j g h capture x) | ((suffices q7:∀ {S:Type} (i j:S) (g:G), ¬(i=j∧1=g) → ∀ [capture:DecidableEq S] (x:K),(Matrix.diagonal (fun (x_1:S)=>MonoidAlgebra.single (1:G) x) i j).coeff g=0 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (i) w2 (fun w3 w4 w5=>(zd (j) (w2.reidx w3) (fun w6 w7 w8=>(zx (g) (zs (G)) (fun w9 w10=>(zp (h) (zn (za (ze (w5.reidx w6) w8) (ze (zs (1)) w10))) (fun w11 w12=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk (((w2.reidx w3).reidx w6).reidx w11))) (fun w13 w14 w15=>(zx (x) (zs (K)) (fun w16 w17=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w11).reidx w13)) (by exact zr (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×K)) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun x=>MonoidAlgebra.single 1 ρ.2)) (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w11).reidx w13)) w15) w17))) (((w5.reidx w6).reidx w11).reidx w13)) ((w8.reidx w11).reidx w13)) ((w10.reidx w11).reidx w13))) (zs (0))) (fun w18=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w11.run i)) (w13.run w18)) ((fun i=>(fun i=>w4 (w6.run i)) (w11.run i)) (w13.run w18)) ((fun i=>w7 (w11.run i)) (w13.run w18)) ((fun i=>w9 (w11.run i)) (w13.run w18)) (w12 (w13.run w18)) (w14 w18) (w16 w18))))))))))))))))))))));intro S i j g h capture x))
  · rcases h with ⟨rfl,rfl⟩;simp
  · rw [Matrix.diagonal_apply]
    split <;> simp_all
@[simp] theorem coeff_scalar_mul (x:Hy K) (A:Op S K G) (i j:S) (g:Hy G) :
    (scalar x*A).coeff i j g=x*A.coeff i j g:=by
  (suffices q7:∀ {S:Type} [capture:Fintype S] [capture_1:DecidableEq S] (x:K) (A:Matrix S S (MonoidAlgebra K G)) (i j:S) (g:G),(((Matrix.diagonal fun (x_1:S)=>MonoidAlgebra.single (1:G) x)*A) i j).coeff g=x*(A i j).coeff g by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zx (x) (zs (K)) (fun w9 w10=>(zd (A) (opTypeRep (K:=K) (G:=G) ((w2.reidx w3).reidx w6)) (fun w11 w12 w13=>(zd (i) (((w2.reidx w3).reidx w6).reidx w11) (fun w14 w15 w16=>(zd (j) ((((w2.reidx w3).reidx w6).reidx w11).reidx w14) (fun w17 w18 w19=>(zx (g) (zs (G)) (fun w20 w21=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w11).reidx w14).reidx w17)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w11).reidx w14).reidx w17)) (((((w2.reidx w3).reidx w6).reidx w11).reidx w14).reidx w17)) (((((w2.reidx w3).reidx w6).reidx w11).reidx w14).reidx w17)) ((((w5.reidx w6).reidx w11).reidx w14).reidx w17)) (by exact zr (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×K)) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun x=>MonoidAlgebra.single 1 ρ.2)) (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w11).reidx w14).reidx w17)) (((w8.reidx w11).reidx w14).reidx w17)) (((w10.reidx w11).reidx w14).reidx w17)))) ((w13.reidx w14).reidx w17)))) (w16.reidx w17)) w19) w21)) (pm (((w10.reidx w11).reidx w14).reidx w17) (opCoeffRep (K:=K) (G:=G) (((((w2.reidx w3).reidx w6).reidx w11).reidx w14).reidx w17) ((w13.reidx w14).reidx w17) (w16.reidx w17) w19 w21))) (fun w22=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w11.run i)) (w14.run i)) (w17.run w22)) ((fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w11.run i)) (w14.run i)) (w17.run w22)) ((fun i=>(fun i=>w7 (w11.run i)) (w14.run i)) (w17.run w22)) ((fun i=>(fun i=>w9 (w11.run i)) (w14.run i)) (w17.run w22)) ((fun i=>w12 (w14.run i)) (w17.run w22)) (w15 (w17.run w22)) (w18 w22) (w20 w22))))))))))))))))))))))));intro S capture capture x A i j g
  rw [Matrix.diagonal_mul,MonoidAlgebra.coeff_single_one_mul]
@[simp] theorem coeff_mul_scalar (x:Hy K) (A:Op S K G) (i j:S) (g:Hy G) :
    (A*scalar x).coeff i j g=A.coeff i j g*x:=by
  (suffices q7:∀ {S:Type} [capture:Fintype S] (A:Matrix S S (MonoidAlgebra K G)) [capture_1:DecidableEq S] (x:K) (i j:S) (g:G),((A*Matrix.diagonal fun (x_1:S)=>MonoidAlgebra.single (1:G) x) i j).coeff g=(A i j).coeff g*x by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zd (A) (opTypeRep (K:=K) (G:=G) (w2.reidx w3)) (fun w6 w7 w8=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk ((w2.reidx w3).reidx w6))) (fun w9 w10 w11=>(zx (x) (zs (K)) (fun w12 w13=>(zd (i) (((w2.reidx w3).reidx w6).reidx w9) (fun w14 w15 w16=>(zd (j) ((((w2.reidx w3).reidx w6).reidx w9).reidx w14) (fun w17 w18 w19=>(zx (g) (zs (G)) (fun w20 w21=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w9).reidx w14).reidx w17)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w9).reidx w14).reidx w17)) (((((w2.reidx w3).reidx w6).reidx w9).reidx w14).reidx w17)) (((((w2.reidx w3).reidx w6).reidx w9).reidx w14).reidx w17)) ((((w5.reidx w6).reidx w9).reidx w14).reidx w17)) (((w8.reidx w9).reidx w14).reidx w17)) (by exact zr (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×K)) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun x=>MonoidAlgebra.single 1 ρ.2)) (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w9).reidx w14).reidx w17)) ((w11.reidx w14).reidx w17)) ((w13.reidx w14).reidx w17)))))) (w16.reidx w17)) w19) w21)) (pm (opCoeffRep (K:=K) (G:=G) (((((w2.reidx w3).reidx w6).reidx w9).reidx w14).reidx w17) (((w8.reidx w9).reidx w14).reidx w17) (w16.reidx w17) w19 w21) ((w13.reidx w14).reidx w17))) (fun w22=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w14.run i)) (w17.run w22)) ((fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w14.run i)) (w17.run w22)) ((fun i=>(fun i=>w7 (w9.run i)) (w14.run i)) (w17.run w22)) ((fun i=>w10 (w14.run i)) (w17.run w22)) ((fun i=>w12 (w14.run i)) (w17.run w22)) (w15 (w17.run w22)) (w18 w22) (w20 w22))))))))))))))))))))))));intro S capture A capture x i j g
  rw [Matrix.mul_diagonal,MonoidAlgebra.coeff_mul_single_one]
lemma scalar_commute (x:Hy K) (A:Op S K G):Commute (scalar x) A :=
  ext fun _ _ _=>by simp [mul_comm]
@[simp] theorem scalar_zero:scalar (0:Hy K)=(0:Op S K G) :=
  ext fun _ _ _=>by simp [coeff_scalar]
@[simp] theorem scalar_one:scalar (1:Hy K)=(1:Op S K G):=by (suffices q7:∀ {S:Type} [capture:DecidableEq S],(Matrix.diagonal fun (x:S)=>MonoidAlgebra.single (1:G) (1:K))=1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×K)) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun x=>MonoidAlgebra.single 1 ρ.2)) (zm (zm (zm zk (w2.reidx w3)) w5) (zs (1)))) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;1)) (zm (zm zk (w2.reidx w3)) w5))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S capture;rfl
lemma scalar_add (x y:Hy K):scalar (x+y)=(scalar x+scalar y:Op S K G) :=
  ext fun _ _ _=>by simp [coeff_scalar,ite_add_ite]
lemma scalar_mul (x y:Hy K):scalar (x*y)=(scalar x*scalar y:Op S K G) :=
  ext fun _ _ _=>by simp [coeff_scalar]
def scalarHom:Hy K →+* Op S K G where
  toFun:=scalar
  map_zero':=scalar_zero
  map_one':=scalar_one
  map_add':=scalar_add
  map_mul':=scalar_mul
lemma scalar_neg (x:Hy K):scalar (-x)=(-scalar x:Op S K G):=map_neg scalarHom x
lemma scalar_injective [Nonempty S]:Function.Injective (scalar:Hy K→Op S K G):=by
  inhabit S.El
  intro x y h
  simpa [coeff_scalar] using congrArg (fun A=>A.coeff default default 1) h
lemma scalar_ne_zero [Nonempty S] {x:Hy K} (hx:x≠0) :
    (scalar x:Op S K G)≠0:=by rw [←scalar_zero];exact fun h=>hx (scalar_injective h)
instance [Nonempty S]:Nontrivial (Op S K G) :=
  ⟨_,_,scalar_ne_zero one_ne_zero⟩
lemma coeff_one (i j:S) (g:Hy G) :
    (1:Op S K G).coeff i j g=if i=j∧1=g then 1 else 0:=by
  rw [←scalar_one,coeff_scalar]
@[simp] theorem scalar_scalar (x:Hy K):(scalar x:Op S K G).Scalar:=⟨_,rfl⟩
lemma Scalar.commute (h:A.Scalar) (B:Op S K G):Commute A B:=by
  obtain ⟨_,rfl⟩:=h;exact scalar_commute ..
@[simp] theorem scalar_zero':(0:Op S K G).Scalar:=⟨_,scalar_zero.symm⟩
@[simp] theorem scalar_one':(1:Op S K G).Scalar:=⟨_,scalar_one.symm⟩
lemma Scalar.add (h:A.Scalar) (k:B.Scalar):(A+B).Scalar:=by
  obtain ⟨_,rfl⟩:=h;obtain ⟨_,rfl⟩:=k
  exact ⟨_,(scalar_add ..).symm⟩
lemma Scalar.mul (h:A.Scalar) (k:B.Scalar):(A*B).Scalar:=by
  obtain ⟨_,rfl⟩:=h;obtain ⟨_,rfl⟩:=k
  exact ⟨_,(scalar_mul ..).symm⟩
lemma Scalar.neg (h:A.Scalar):(-A).Scalar:=by
  obtain ⟨_,rfl⟩:=h
  exact ⟨_,(scalar_neg ..).symm⟩
lemma coeff_gate (g:G) (i j:S) (h:Hy G) :
    (gate g:Op S K G).coeff i j h=if i=j∧(std g)=h then 1 else 0:=by
  split_ifs with e <;> (first | ((suffices q7:∀ {S:Type} (i j:S) (h:G),i=j∧g=h → ∀ [capture:DecidableEq S],(Matrix.diagonal (fun (x:S)=>MonoidAlgebra.single (g:G) (1:K)) i j).coeff h=1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (i) w2 (fun w3 w4 w5=>(zd (j) (w2.reidx w3) (fun w6 w7 w8=>(zx (h) (zs (G)) (fun w9 w10=>(zp (e) (za (ze (w5.reidx w6) w8) (ze (zs (g)) w10)) (fun w11 w12=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk (((w2.reidx w3).reidx w6).reidx w11))) (fun w13 w14 w15=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w11).reidx w13)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single g 1)) (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w11).reidx w13)) w15))) (((w5.reidx w6).reidx w11).reidx w13)) ((w8.reidx w11).reidx w13)) ((w10.reidx w11).reidx w13))) (zs (1))) (fun w16=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w11.run i)) (w13.run w16)) ((fun i=>(fun i=>w4 (w6.run i)) (w11.run i)) (w13.run w16)) ((fun i=>w7 (w11.run i)) (w13.run w16)) ((fun i=>w9 (w11.run i)) (w13.run w16)) (w12 (w13.run w16)) (w14 w16))))))))))))))))))));intro S i j h e capture) | ((suffices q7:∀ {S:Type} (i j:S) (h:G), ¬(i=j∧g=h) → ∀ [capture:DecidableEq S],(Matrix.diagonal (fun (x:S)=>MonoidAlgebra.single (g:G) (1:K)) i j).coeff h=0 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (i) w2 (fun w3 w4 w5=>(zd (j) (w2.reidx w3) (fun w6 w7 w8=>(zx (h) (zs (G)) (fun w9 w10=>(zp (e) (zn (za (ze (w5.reidx w6) w8) (ze (zs (g)) w10))) (fun w11 w12=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk (((w2.reidx w3).reidx w6).reidx w11))) (fun w13 w14 w15=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w11).reidx w13)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single g 1)) (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w11).reidx w13)) w15))) (((w5.reidx w6).reidx w11).reidx w13)) ((w8.reidx w11).reidx w13)) ((w10.reidx w11).reidx w13))) (zs (0))) (fun w16=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w11.run i)) (w13.run w16)) ((fun i=>(fun i=>w4 (w6.run i)) (w11.run i)) (w13.run w16)) ((fun i=>w7 (w11.run i)) (w13.run w16)) ((fun i=>w9 (w11.run i)) (w13.run w16)) (w12 (w13.run w16)) (w14 w16))))))))))))))))))));intro S i j h e capture))
  · rcases e with ⟨rfl,rfl⟩;simp
  · rw [Matrix.diagonal_apply]
    split <;> simp_all
lemma coeff_mul_gate (g:G) (A:Op S K G) (i j:S) (h:Hy G) :
    (A*gate g).coeff i j h=A.coeff i j (h*((std g):Hy G)⁻¹):=by
  (suffices q7:∀ {S:Type} [capture:Fintype S] (A:Matrix S S (MonoidAlgebra K G)) [capture_1:DecidableEq S] (i j:S) (h:G),((A*Matrix.diagonal fun (x:S)=>MonoidAlgebra.single (g:G) (1:K)) i j).coeff h=(A i j).coeff (h*g⁻¹) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zd (A) (opTypeRep (K:=K) (G:=G) (w2.reidx w3)) (fun w6 w7 w8=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk ((w2.reidx w3).reidx w6))) (fun w9 w10 w11=>(zd (i) (((w2.reidx w3).reidx w6).reidx w9) (fun w12 w13 w14=>(zd (j) ((((w2.reidx w3).reidx w6).reidx w9).reidx w12) (fun w15 w16 w17=>(zx (h) (zs (G)) (fun w18 w19=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w9).reidx w12).reidx w15)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w9).reidx w12).reidx w15)) (((((w2.reidx w3).reidx w6).reidx w9).reidx w12).reidx w15)) (((((w2.reidx w3).reidx w6).reidx w9).reidx w12).reidx w15)) ((((w5.reidx w6).reidx w9).reidx w12).reidx w15)) (((w8.reidx w9).reidx w12).reidx w15)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single g 1)) (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w9).reidx w12).reidx w15)) ((w11.reidx w12).reidx w15)))))) (w14.reidx w15)) w17) w19)) (opCoeffRep (K:=K) (G:=G) (((((w2.reidx w3).reidx w6).reidx w9).reidx w12).reidx w15) (((w8.reidx w9).reidx w12).reidx w15) (w14.reidx w15) w17 (pm w19 (pii (zs (g)))))) (fun w20=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w12.run i)) (w15.run w20)) ((fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w12.run i)) (w15.run w20)) ((fun i=>(fun i=>w7 (w9.run i)) (w12.run i)) (w15.run w20)) ((fun i=>w10 (w12.run i)) (w15.run w20)) (w13 (w15.run w20)) (w16 w20) (w18 w20))))))))))))))))))))));intro S capture A capture i j h
  rw [Matrix.mul_diagonal,MonoidAlgebra.coeff_mul_single_apply,mul_one]
@[simp] theorem gate_one:gate (1:G)=(1:Op S K G):=by (suffices q7:∀ {S:Type} [capture:DecidableEq S],(Matrix.diagonal fun (x:S)=>MonoidAlgebra.single (1:G) (1:K))=1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single 1 1)) (zm (zm zk (w2.reidx w3)) w5)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;1)) (zm (zm zk (w2.reidx w3)) w5))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S capture;rfl
lemma gate_mul (g h:G):gate (g*h)=(gate g*gate h:Op S K G):=by
  (suffices q7:∀ {S:Type} [capture:DecidableEq S] [capture_1:Fintype S],(Matrix.diagonal fun (x:S)=>MonoidAlgebra.single ((g*h):G) (1:K))=(Matrix.diagonal fun (x:S)=>MonoidAlgebra.single (g:G) (1:K))*Matrix.diagonal fun (x:S)=>MonoidAlgebra.single h 1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (ze (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single (g*h) 1)) (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk ((w2.reidx w3).reidx w6)) ((w2.reidx w3).reidx w6)) ((w2.reidx w3).reidx w6)) w8) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single g 1)) (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)))) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single h 1)) (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro S capture capture
  simp [Matrix.diagonal_mul_diagonal,MonoidAlgebra.single_mul_single]
lemma coeff_mask_mul (f:IPred S) (A:Op S K G) (i j:S) (g:Hy G) :
    (mask f*A).coeff i j g=if i∈f then A.coeff i j g else 0:=by
  split_ifs with h <;> (first | ((suffices q7:∀ {S:Type} (f:S→Prop) (i:S),f i → ∀ [capture:Fintype S] [capture_1:DecidableEq S] (A:Matrix S S (MonoidAlgebra K G)) (j:S) (g:G),(((Matrix.diagonal fun (i:S)=>if f i then (1:MonoidAlgebra K G) else 0)*A) i j).coeff g=(A i j).coeff g by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (i) (w2.reidx w3) (fun w6 w7 w8=>(zp (h) (rep_truth (rep_ieval ((w2.reidx w3).reidx w6) (zs (Prop)) (w5.reidx w6) w8)) (fun w9 w10=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk (((w2.reidx w3).reidx w6).reidx w9))) (fun w11 w12 w13=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w11))) (fun w14 w15 w16=>(zd (A) (opTypeRep (K:=K) (G:=G) (((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14)) (fun w17 w18 w19=>(zd (j) ((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17) (fun w20 w21 w22=>(zx (g) (zs (G)) (fun w23 w24=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((w13.reidx w14).reidx w17).reidx w20)) (by exact zr (Γ:=((ρ:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×(ρ.1.2→Prop))) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun i=>if ρ.2 i then 1 else 0)) (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) ((w16.reidx w17).reidx w20)) ((((((w5.reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)))) (w19.reidx w20)))) (((((w8.reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) w22) w24)) (opCoeffRep (K:=K) (G:=G) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20) (w19.reidx w20) (((((w8.reidx w9).reidx w11).reidx w14).reidx w17).reidx w20) w22 w24)) (fun w25=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>(fun i=>w7 (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>w10 (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>w12 (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>w15 (w17.run i)) (w20.run w25)) (w18 (w20.run w25)) (w21 w25) (w23 w25))))))))))))))))))))))))));intro S f i h capture capture A j g) | ((suffices q7:∀ {S:Type} (f:S→Prop) (i:S), ¬f i → ∀ [capture:Fintype S] [capture_1:DecidableEq S] (A:Matrix S S (MonoidAlgebra K G)) (j:S) (g:G),(((Matrix.diagonal fun (i:S)=>if f i then (1:MonoidAlgebra K G) else 0)*A) i j).coeff g=0 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (i) (w2.reidx w3) (fun w6 w7 w8=>(zp (h) (zn (rep_truth (rep_ieval ((w2.reidx w3).reidx w6) (zs (Prop)) (w5.reidx w6) w8))) (fun w9 w10=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk (((w2.reidx w3).reidx w6).reidx w9))) (fun w11 w12 w13=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w11))) (fun w14 w15 w16=>(zd (A) (opTypeRep (K:=K) (G:=G) (((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14)) (fun w17 w18 w19=>(zd (j) ((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17) (fun w20 w21 w22=>(zx (g) (zs (G)) (fun w23 w24=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((w13.reidx w14).reidx w17).reidx w20)) (by exact zr (Γ:=((ρ:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×(ρ.1.2→Prop))) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun i=>if ρ.2 i then 1 else 0)) (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) ((w16.reidx w17).reidx w20)) ((((((w5.reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)))) (w19.reidx w20)))) (((((w8.reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) w22) w24)) (zs (0))) (fun w25=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>(fun i=>w7 (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>w10 (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>w12 (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>w15 (w17.run i)) (w20.run w25)) (w18 (w20.run w25)) (w21 w25) (w23 w25))))))))))))))))))))))))));intro S f i h capture capture A j g)) <;> simp [Matrix.diagonal_mul,h]
lemma coeff_mul_mask (A:Op S K G) (f:IPred S) (i j:S) (g:Hy G) :
    (A*mask f).coeff i j g=if j∈f then A.coeff i j g else 0:=by
  split_ifs with h <;> (first | ((suffices q7:∀ {S:Type} (f:S→Prop) (j:S),f j → ∀ [capture:Fintype S] (A:Matrix S S (MonoidAlgebra K G)) [capture_1:DecidableEq S] (i:S) (g:G),((A*Matrix.diagonal fun (i:S)=>if f i then (1:MonoidAlgebra K G) else 0) i j).coeff g=(A i j).coeff g by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (j) (w2.reidx w3) (fun w6 w7 w8=>(zp (h) (rep_truth (rep_ieval ((w2.reidx w3).reidx w6) (zs (Prop)) (w5.reidx w6) w8)) (fun w9 w10=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk (((w2.reidx w3).reidx w6).reidx w9))) (fun w11 w12 w13=>(zd (A) (opTypeRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w6).reidx w9).reidx w11)) (fun w14 w15 w16=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk (((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14))) (fun w17 w18 w19=>(zd (i) ((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17) (fun w20 w21 w22=>(zx (g) (zs (G)) (fun w23 w24=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((w13.reidx w14).reidx w17).reidx w20)) ((w16.reidx w17).reidx w20)) (by exact zr (Γ:=((ρ:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×(ρ.1.2→Prop))) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun i=>if ρ.2 i then 1 else 0)) (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (w19.reidx w20)) ((((((w5.reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)))))) w22) (((((w8.reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) w24)) (opCoeffRep (K:=K) (G:=G) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20) ((w16.reidx w17).reidx w20) w22 (((((w8.reidx w9).reidx w11).reidx w14).reidx w17).reidx w20) w24)) (fun w25=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>(fun i=>w7 (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>w10 (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>w12 (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>w15 (w17.run i)) (w20.run w25)) (w18 (w20.run w25)) (w21 w25) (w23 w25))))))))))))))))))))))))));intro S f j h capture A capture i g) | ((suffices q7:∀ {S:Type} (f:S→Prop) (j:S), ¬f j → ∀ [capture:Fintype S] (A:Matrix S S (MonoidAlgebra K G)) [capture_1:DecidableEq S] (i:S) (g:G),((A*Matrix.diagonal fun (i:S)=>if f i then (1:MonoidAlgebra K G) else 0) i j).coeff g=0 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (j) (w2.reidx w3) (fun w6 w7 w8=>(zp (h) (zn (rep_truth (rep_ieval ((w2.reidx w3).reidx w6) (zs (Prop)) (w5.reidx w6) w8))) (fun w9 w10=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk (((w2.reidx w3).reidx w6).reidx w9))) (fun w11 w12 w13=>(zd (A) (opTypeRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w6).reidx w9).reidx w11)) (fun w14 w15 w16=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk (((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14))) (fun w17 w18 w19=>(zd (i) ((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17) (fun w20 w21 w22=>(zx (g) (zs (G)) (fun w23 w24=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (((w13.reidx w14).reidx w17).reidx w20)) ((w16.reidx w17).reidx w20)) (by exact zr (Γ:=((ρ:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×(ρ.1.2→Prop))) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun i=>if ρ.2 i then 1 else 0)) (zm (zm (zm zk (((((((w2.reidx w3).reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) (w19.reidx w20)) ((((((w5.reidx w6).reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)))))) w22) (((((w8.reidx w9).reidx w11).reidx w14).reidx w17).reidx w20)) w24)) (zs (0))) (fun w25=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>(fun i=>w7 (w9.run i)) (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>(fun i=>w10 (w11.run i)) (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>(fun i=>w12 (w14.run i)) (w17.run i)) (w20.run w25)) ((fun i=>w15 (w17.run i)) (w20.run w25)) (w18 (w20.run w25)) (w21 w25) (w23 w25))))))))))))))))))))))))));intro S f j h capture A capture i g)) <;> simp [Matrix.mul_diagonal,h]
lemma coeff_mask (f:IPred S) (i j:S) (g:Hy G) :
    (mask f:Op S K G).coeff i j g=if i=j∧1=g∧i∈f then 1 else 0:=by
  rw [← mul_one (mask f),coeff_mask_mul,coeff_one]
  by_cases h:i∈f <;> simp [h]
lemma mask_true:mask (S:=S) (Prog.read ((_:PUnit.{1})×Type) (fun ρ=>ρ.2→Prop) (fun ρ x=>True) (Prog.push _ (fun ρ=>Type) _ Prog.empty (S)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zb (zg (zm zk w2) (rep_arr w2 (zs (Prop))))))))))=(1:Op S K G):=by
  (suffices q7:∀ {S:Type} [capture:DecidableEq S],(Matrix.diagonal fun (i:S) => @ite (MonoidAlgebra K G) ((fun (x:S)=>True) i) (Classical.propDecidable _) 1 0)=1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (Γ:=((ρ:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×(ρ.1.2→Prop))) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun i=>if ρ.2 i then 1 else 0)) (zm (x:=((Prog.read ((_:PUnit.{1})×Type) (fun ρ=>ρ.2→Prop) (fun ρ x=>True) (Prog.push _ (fun ρ=>Type) _ Prog.empty (S)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zb (zg (zm zk w2) (rep_arr w2 (zs (Prop)))))))))):IPred S)) (zm (zm zk (w2.reidx w3)) w5) (by exact zr (Γ:=((_:PUnit.{1})×Type)) (α:=(fun ρ=>ρ.2→Prop)) (f:=(fun ρ x=>True)) (zm zk (w2.reidx w3))))) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;1)) (zm (zm zk (w2.reidx w3)) w5))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S capture
  simp
lemma mask_false:mask (S:=S) (Prog.read ((_:PUnit.{1})×Type) (fun ρ=>ρ.2→Prop) (fun ρ x=>False) (Prog.push _ (fun ρ=>Type) _ Prog.empty (S)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zb (zg (zm zk w2) (rep_arr w2 (zs (Prop))))))))))=(0:Op S K G):=by
  (suffices q7:∀ {S:Type} [capture:DecidableEq S],(Matrix.diagonal fun (i:S) => @ite (MonoidAlgebra K G) ((fun (x:S)=>False) i) (Classical.propDecidable _) 1 0)=0 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (Γ:=((ρ:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×(ρ.1.2→Prop))) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun i=>if ρ.2 i then 1 else 0)) (zm (x:=((Prog.read ((_:PUnit.{1})×Type) (fun ρ=>ρ.2→Prop) (fun ρ x=>False) (Prog.push _ (fun ρ=>Type) _ Prog.empty (S)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zb (zg (zm zk w2) (rep_arr w2 (zs (Prop)))))))))):IPred S)) (zm (zm zk (w2.reidx w3)) w5) (by exact zr (Γ:=((_:PUnit.{1})×Type)) (α:=(fun ρ=>ρ.2→Prop)) (f:=(fun ρ x=>False)) (zm zk (w2.reidx w3))))) (by exact zr (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))) (f:=(fun ρ=>0)) (zm (zm zk (w2.reidx w3)) (w2.reidx w3)))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S capture
  simp
lemma mask_mul (f g:IPred S) :
    mask f*mask g=(mask (Prog.read ((ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop))×(ρ.1.2→Prop)) (fun ρ=>ρ.1.1.2→Prop) (fun ρ i=>ρ.1.2 i∧ρ.2 i) (Prog.push _ (fun ρ=>ρ.1.2→Prop) _ (Prog.push _ (fun ρ=>ρ.2→Prop) _ (Prog.push _ (fun ρ=>Type) _ Prog.empty (S)) (f)) (g)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (g) (rep_arr (w2.reidx w3) (zs (Prop))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (rep_arr ((w2.reidx w3).reidx w6) (zs (Prop)))))))))))))):Op S K G):=by
  apply ext
  intro i j t
  let fg:IPred S:=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop))×(ρ.1.2→Prop)) (fun ρ=>ρ.1.1.2→Prop) (fun ρ i=>ρ.1.2 i∧ρ.2 i) (Prog.push _ (fun ρ=>ρ.1.2→Prop) _ (Prog.push _ (fun ρ=>ρ.2→Prop) _ (Prog.push _ (fun ρ=>Type) _ Prog.empty (S)) (f)) (g)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (g) (rep_arr (w2.reidx w3) (zs (Prop))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (rep_arr ((w2.reidx w3).reidx w6) (zs (Prop))))))))))))))
  have hm:i∈fg↔i∈f∧i∈g:=by
    refine zc fun _=>zx S (zs Type) fun _ hS =>
      zd f (rep_arr hS (zs Prop)) fun r _ hf =>
      zd g (rep_arr (hS.reidx r) (zs Prop)) fun u _ hg =>
      zd i ((hS.reidx r).reidx u) fun v _ hi=>zb ?_
    have hs:=((hS.reidx r).reidx u).reidx v
    have ha:=(hf.reidx u).reidx v
    have hb:=hg.reidx v
    refine zf (zi
      (rep_truth (rep_ieval hs (zs Prop) (f:=fg) (by exact zr (zm (zm (zm zk hs) ha) hb)) hi))
      (za (rep_truth (rep_ieval hs (zs Prop) ha hi)) (rep_truth (rep_ieval hs (zs Prop) hb hi)))) ?_
    intro k
    rfl
  change _=(mask fg:Op S K G).coeff i j t
  rw [coeff_mask_mul,coeff_mask,coeff_mask]
  by_cases hf:i∈f <;> simp [hm,hf]
@[simp] theorem mask_idem (f:IPred S) :
    mask f*mask f=(mask f:Op S K G):=by
  rw [mask_mul];congr 1;(suffices q7:∀ {S:Type} (f:S→Prop),(fun (i:S)=>f i∧f i)=f by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (Γ:=((ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop))×(ρ.1.2→Prop))) (α:=(fun ρ=>ρ.1.1.2→Prop)) (f:=(fun ρ i=>ρ.1.2 i∧ρ.2 i)) (zm (zm (zm zk (w2.reidx w3)) w5) w5)) w5) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S f;simp
lemma mask_commute (f g:IPred S) :
    Commute (mask f) (mask g:Op S K G):=by
  show _*_=_*_
  rw [mask_mul,mask_mul]
  congr 1;(suffices q7:∀ {S:Type} (f g:S→Prop),(fun (i:S)=>f i∧g i)=fun (i:S)=>g i∧f i by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (f) (rep_arr w2 (zs (Prop))) (fun w3 w4 w5=>(zd (g) (rep_arr (w2.reidx w3) (zs (Prop))) (fun w6 w7 w8=>(zb (zf (ze (by exact zr (Γ:=((ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop))×(ρ.1.2→Prop))) (α:=(fun ρ=>ρ.1.1.2→Prop)) (f:=(fun ρ i=>ρ.1.2 i∧ρ.2 i)) (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (by exact zr (Γ:=((ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop))×(ρ.1.2→Prop))) (α:=(fun ρ=>ρ.1.1.2→Prop)) (f:=(fun ρ i=>ρ.1.2 i∧ρ.2 i)) (zm (zm (zm zk ((w2.reidx w3).reidx w6)) w8) (w5.reidx w6)))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro S f g;simp [and_comm]
lemma coeff_ofMatrix (M:HMatrix S S K) (i j:S) (g:Hy G) :
    (ofMatrix M).coeff i j g=if 1=g then M i j else 0:=by
  split_ifs with h <;> (first | ((suffices q7:∀ (g:G),1=g → ∀ {S:Type} (M:Matrix S S K) (i j:S),(M.map (MonoidAlgebra.single (1:G)) i j).coeff g=M i j by exact (zc (fun w0=>(zx (g) (zs (G)) (fun w1 w2=>(zp (h) (ze (zs (1)) w2) (fun w3 w4=>(zx (S) (zs (Type)) (fun w5 w6=>(zd (M) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>Matrix ρ.1.2 ρ.2 K)) (zm (zm zk w6) w6)) (fun w7 w8 w9=>(zd (i) (w6.reidx w7) (fun w10 w11 w12=>(zd (j) ((w6.reidx w7).reidx w10) (fun w13 w14 w15=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk (((w6.reidx w7).reidx w10).reidx w13)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 K)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.2.map (MonoidAlgebra.single 1))) (zm (zm zk (((w6.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13)))) (w12.reidx w13)) w15) ((((w2.reidx w3).reidx w7).reidx w10).reidx w13))) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 K)×ρ.1.1.2)×ρ.1.1.2)) (α:=(fun ρ=>K)) (f:=(fun ρ=>ρ.1.1.2 ρ.1.2 ρ.2)) (zm (zm (zm (zm (zm zk (((w6.reidx w7).reidx w10).reidx w13)) (((w6.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13)) (w12.reidx w13)) w15))) (fun w16=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w4 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>w8 (w10.run i)) (w13.run w16)) (w11 (w13.run w16)) (w14 w16))))))))))))))))))));intro g h S M i j) | ((suffices q7:∀ (g:G), ¬1=g → ∀ {S:Type} (M:Matrix S S K) (i j:S),(M.map (MonoidAlgebra.single (1:G)) i j).coeff g=0 by exact (zc (fun w0=>(zx (g) (zs (G)) (fun w1 w2=>(zp (h) (zn (ze (zs (1)) w2)) (fun w3 w4=>(zx (S) (zs (Type)) (fun w5 w6=>(zd (M) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>Matrix ρ.1.2 ρ.2 K)) (zm (zm zk w6) w6)) (fun w7 w8 w9=>(zd (i) (w6.reidx w7) (fun w10 w11 w12=>(zd (j) ((w6.reidx w7).reidx w10) (fun w13 w14 w15=>(zb (zf (ze (by exact zr (Γ:=((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ρ.1.2)×ρ.1.1.2)×G)) (α:=(fun ρ=>K)) (f:=(fun ρ=>(ρ.1.1.1.2 ρ.1.1.2 ρ.1.2).coeff ρ.2)) (zm (zm (zm (zm (zm zk (((w6.reidx w7).reidx w10).reidx w13)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 K)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.2.map (MonoidAlgebra.single 1))) (zm (zm zk (((w6.reidx w7).reidx w10).reidx w13)) ((w9.reidx w10).reidx w13)))) (w12.reidx w13)) w15) ((((w2.reidx w3).reidx w7).reidx w10).reidx w13))) (zs (0))) (fun w16=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w4 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run w16)) ((fun i=>w8 (w10.run i)) (w13.run w16)) (w11 (w13.run w16)) (w14 w16))))))))))))))))))));intro g h S M i j)) <;> simp [h]
@[simp] theorem ofMatrix_zero:ofMatrix (0:HMatrix S S K)=(0:Op S K G) :=
  ext fun _ _ _=>by simp [coeff_ofMatrix]
@[simp] theorem ofMatrix_one:ofMatrix (1:HMatrix S S K)=(1:Op S K G):=by
  (suffices q7:∀ {S:Type} [capture:DecidableEq S],Matrix.map (1:Matrix S S K) (MonoidAlgebra.single (1:G))=1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 K)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.2.map (MonoidAlgebra.single 1))) (zm (zm zk (w2.reidx w3)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 K)) (f:=(fun ρ=>letI:=ρ.2;1)) (zm (zm zk (w2.reidx w3)) w5)))) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;1)) (zm (zm zk (w2.reidx w3)) w5))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S capture
  apply Matrix.ext;intro i j;by_cases h:i=j
  · subst j;simp [MonoidAlgebra.one_def]
  · simp [h]
lemma ofMatrix_add (M N:HMatrix S S K) :
    ofMatrix (M+N)=(ofMatrix M+ofMatrix N:Op S K G) :=
  ext fun _ _ _=>by simp [coeff_ofMatrix,ite_add_ite]
lemma ofMatrix_mul (M N:HMatrix S S K) :
    ofMatrix (M*N)=(ofMatrix M*ofMatrix N:Op S K G):=by
  (suffices q7:∀ {S:Type} [capture:Fintype S] (M N:Matrix S S K),(M*N).map (MonoidAlgebra.single (1:G))=M.map (MonoidAlgebra.single (1:G))*N.map (MonoidAlgebra.single (1:G)) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zd (M) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>Matrix ρ.1.2 ρ.2 K)) (zm (zm zk (w2.reidx w3)) (w2.reidx w3))) (fun w6 w7 w8=>(zd (N) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>Matrix ρ.1.2 ρ.2 K)) (zm (zm zk ((w2.reidx w3).reidx w6)) ((w2.reidx w3).reidx w6))) (fun w9 w10 w11=>(zb (zf (ze (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 K)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.2.map (MonoidAlgebra.single 1))) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 K)×Matrix ρ.1.1.1.2 ρ.1.1.2 K)) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 K)) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11)))) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 K)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.2.map (MonoidAlgebra.single 1))) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (w8.reidx w9)))) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 K)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.2.map (MonoidAlgebra.single 1))) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) w11))))) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w12)) ((fun i=>w4 (w6.run i)) (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))));intro S capture M N
  exact Matrix.map_mul (f:=MonoidAlgebra.singleOneRingHom)
lemma ofMatrix_commute (M:HMatrix S S K) (g:G) :
    Commute (ofMatrix M) (gate g):=by
  show _*_=_*_
  (suffices q7:∀ {S:Type} [capture:Fintype S] (M:Matrix S S K) [capture_1:DecidableEq S],(M.map (MonoidAlgebra.single (1:G))*Matrix.diagonal fun (x:S)=>MonoidAlgebra.single (g:G) (1:K))=(Matrix.diagonal fun (x:S)=>MonoidAlgebra.single (g:G) (1:K))*M.map (MonoidAlgebra.single (1:G)) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zd (M) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>Matrix ρ.1.2 ρ.2 K)) (zm (zm zk (w2.reidx w3)) (w2.reidx w3))) (fun w6 w7 w8=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk ((w2.reidx w3).reidx w6))) (fun w9 w10 w11=>(zb (zf (ze (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 K)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.2.map (MonoidAlgebra.single 1))) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (w8.reidx w9)))) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single g 1)) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) w11)))) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single g 1)) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) w11))) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 K)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.2.map (MonoidAlgebra.single 1))) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (w8.reidx w9)))))) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w12)) ((fun i=>w4 (w6.run i)) (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))));intro S capture M capture
  apply Matrix.ext;intro i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact MonoidAlgebra.single_one_comm ..
lemma matrix_apply (A:Op S K G) (i j:S):A.matrix i j=A.coeff i j 1:=by
  (suffices q7:∀ {S:Type} (A:Matrix S S (MonoidAlgebra K G)) (i j:S),A.map (fun (a:MonoidAlgebra K G)=>a.coeff 1) i j=(A i j).coeff 1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zd (i) (w2.reidx w3) (fun w6 w7 w8=>(zd (j) ((w2.reidx w3).reidx w6) (fun w9 w10 w11=>(zb (zf (ze (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 K)×ρ.1.1.2)×ρ.1.1.2)) (α:=(fun ρ=>K)) (f:=(fun ρ=>ρ.1.1.2 ρ.1.2 ρ.2)) (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 K)) (f:=(fun ρ=>ρ.2.map fun a=>a.coeff 1)) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)))) (w8.reidx w9)) w11)) (opCoeffRep (K:=K) (G:=G) (((w2.reidx w3).reidx w6).reidx w9) ((w5.reidx w6).reidx w9) (w8.reidx w9) w11 (zs (1)))) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w12)) ((fun i=>w4 (w6.run i)) (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))));intro S A i j;rfl
@[simp] theorem matrix_ofMatrix (M:HMatrix S S K):(ofMatrix (G:=G) M).matrix=M :=
  HMatrix.ext fun _ _=>by simp [matrix_apply,coeff_ofMatrix]
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
open scoped Pointwise
variable {s t:Set G}
@[simp] theorem supported_zero (s:Set G):(0:Op S K G).Supported s:=by
  (suffices q7:∀ {S:Type} (i j:S) (g:G),((0:Matrix S S (MonoidAlgebra K G)) i j).coeff g≠0 → g∈s by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk w2) (by exact zr (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))) (f:=(fun ρ=>0)) (zm (zm zk w2) w2)))) (fun w3=>(@q7 (w1 w3))))))))));intro S;simp
lemma Supported.mono (h:A.Supported s) (k:s ⊆ t):A.Supported t:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(A i j).coeff g≠0 → g∈s) → ∀ (i j:S) (g:G),(A i j).coeff g≠0 → g∈t by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈t)) (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w8=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w8)) (w4 (w6.run w8)) (w7 w8))))))))))))));intro S A h;exact fun _ _ _ he=>k (h _ _ _ he)
lemma Supported.add (h:A.Supported s) (k:B.Supported s):(A+B).Supported s:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(A i j).coeff g≠0 → g∈s) → ∀ {B:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(B i j).coeff g≠0 → g∈s) → ∀ (i j:S) (g:G),((A+B) i j).coeff g≠0 → g∈s by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zd (B) (opTypeRep (K:=K) (G:=G) ((w2.reidx w3).reidx w6)) (fun w8 w9 w10=>(zp (k) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w8)) w10)) (fun w11 w12=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) (by exact zr (Γ:=((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))×Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.1.2+ρ.2)) (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) (((w5.reidx w6).reidx w8).reidx w11)) (w10.reidx w11))))) (fun w13=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w8.run i)) (w11.run w13)) ((fun i=>(fun i=>w4 (w6.run i)) (w8.run i)) (w11.run w13)) ((fun i=>w7 (w8.run i)) (w11.run w13)) (w9 (w11.run w13)) (w12 w13))))))))))))))))));intro S A h B k
  intro i j g
  contrapose!
  intro hg
  have ha:=not_imp_comm.mp (h i j g) hg
  have hb:=not_imp_comm.mp (k i j g) hg
  simp_all
lemma Supported.neg (h:A.Supported s):(-A).Supported s:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(A i j).coeff g≠0 → g∈s) → ∀ (i j:S) (g:G),((-A) i j).coeff g≠0 → g∈s by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk ((w2.reidx w3).reidx w6)) (by exact zr (Γ:=((ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ => -ρ.2)) (zm (zm (zm zk ((w2.reidx w3).reidx w6)) ((w2.reidx w3).reidx w6)) (w5.reidx w6))))) (fun w8=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w8)) (w4 (w6.run w8)) (w7 w8))))))))))))));intro S A h;simpa
lemma Supported.sub (h:A.Supported s) (k:B.Supported s):(A-B).Supported s:=by
  rw [sub_eq_add_neg];exact h.add k.neg
lemma Supported.scalar_mul (h:A.Supported s) (x:Hy K):(scalar x*A).Supported s:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(A i j).coeff g≠0 → g∈s) → ∀ [capture:Fintype S] [capture_1:DecidableEq S] (x:K) (i j:S) (g:G),(((Matrix.diagonal fun (x_1:S)=>MonoidAlgebra.single (1:G) x)*A) i j).coeff g≠0 → g∈s by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk ((w2.reidx w3).reidx w6))) (fun w8 w9 w10=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk (((w2.reidx w3).reidx w6).reidx w8))) (fun w11 w12 w13=>(zx (x) (zs (K)) (fun w14 w15=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) (w10.reidx w11)) (by exact zr (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)×K)) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.2;Matrix.diagonal fun x=>MonoidAlgebra.single 1 ρ.2)) (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) w13) w15))) (((w5.reidx w6).reidx w8).reidx w11))))) (fun w16=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w8.run i)) (w11.run w16)) ((fun i=>(fun i=>w4 (w6.run i)) (w8.run i)) (w11.run w16)) ((fun i=>w7 (w8.run i)) (w11.run w16)) (w9 (w11.run w16)) (w12 w16) (w14 w16))))))))))))))))))));intro S A h capture capture x
  intro i j g
  rw [Matrix.diagonal_mul,MonoidAlgebra.coeff_single_one_mul]
  exact fun he=>h i j g (right_ne_zero_of_mul he)
lemma Supported.mul (h:A.Supported s) (k:B.Supported t):(A*B).Supported (s*t):=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(A i j).coeff g≠0 → g∈s) → ∀ {B:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(B i j).coeff g≠0 → g∈t) → ∀ [capture:Fintype S] (i j:S) (g:G),((A*B) i j).coeff g≠0 → g∈s*t by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s)) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zd (B) (opTypeRep (K:=K) (G:=G) ((w2.reidx w3).reidx w6)) (fun w8 w9 w10=>(zp (k) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈t)) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w8)) w10)) (fun w11 w12=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11))) (fun w13 w14 w15=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈s*t)) (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) w15) ((((w5.reidx w6).reidx w8).reidx w11).reidx w13)) ((w10.reidx w11).reidx w13))))) (fun w16=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w8.run i)) (w11.run i)) (w13.run w16)) ((fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w8.run i)) (w11.run i)) (w13.run w16)) ((fun i=>(fun i=>w7 (w8.run i)) (w11.run i)) (w13.run w16)) ((fun i=>w9 (w11.run i)) (w13.run w16)) (w12 (w13.run w16)) (w14 w16))))))))))))))))))));intro S A h B k capture
  intro i j g he
  rw [Matrix.mul_apply,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply] at he
  obtain ⟨l,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero he
  rw [MonoidAlgebra.coeff_mul_apply_left,Finsupp.sum] at he
  obtain ⟨g',_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨_,h _ _ _ (left_ne_zero_of_mul he),_,k _ _ _ (right_ne_zero_of_mul he),
    mul_inv_cancel_left _ _⟩
@[simp] theorem supported_gate (g:G):(gate g:Op S K G).Supported {g}:=by
  (suffices q7:∀ {S:Type} [capture:DecidableEq S] (i j:S) (g_1:G),(Matrix.diagonal (fun (x:S)=>MonoidAlgebra.single (g:G) (1:K)) i j).coeff g_1≠0 → g_1∈({g}:Set G) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (idxDec (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>DecidableEq ρ.2)) (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g_1:G),(ρ.2 i j).coeff g_1≠0 → g_1∈({g}:Set G))) (zm (zm zk (w2.reidx w3)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×DecidableEq ρ.2)) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.2;Matrix.diagonal fun x=>MonoidAlgebra.single g 1)) (zm (zm zk (w2.reidx w3)) w5)))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S capture
  intro i j h
  classical
  by_cases e:i=j <;> simp [e,Finsupp.single_apply]
  exact Eq.symm
lemma Pure.supp (h:A.Pure):A.FiniteSupport:=⟨{1},Set.finite_singleton _,h⟩
lemma pure_iff:A.Pure ↔ ∀ i j g,g≠1→A.coeff i j g=0:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(A i j).coeff g≠0 → g∈({1}:Set G)) ↔ ∀ (i j:S) (g:G), ¬g=1→(A i j).coeff g=0 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zb (zf (zi (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈({1}:Set G))) (zm (zm zk (w2.reidx w3)) w5)) (zl (w2.reidx w3) (fun w6 w7 w8 w9=>(zl ((w2.reidx w3).reidx w7) (fun w10 w11 w12 w13=>(zl (zs (G)) (fun w14 w15 w16 w17=>(zh (zn (ze w17 (zs (1:G)))) (ze (opCoeffRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15) (((w5.reidx w7).reidx w11).reidx w15) ((w9.reidx w11).reidx w15) (w13.reidx w15) w17) (zs (0:K))))))))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S A
  exact forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun _=>not_imp_comm
lemma Pure.ofMatrix_matrix (h:A.Pure):ofMatrix A.matrix=A:=by
  apply ext;intro i j g
  by_cases e:1=g
  · subst g;simp [coeff_ofMatrix,matrix_apply]
  · simp [coeff_ofMatrix,e,pure_iff.mp h i j g (Ne.symm e)]
lemma Pure.commute (h:A.Pure) (g:G):Commute A (gate g):=by
  rw [←h.ofMatrix_matrix];exact ofMatrix_commute ..
@[simp] theorem pure_zero:(0:Op S K G).Pure:=supported_zero _
@[simp] theorem pure_one:(1:Op S K G).Pure:=by rw [←gate_one];exact supported_gate _
@[simp] theorem pure_scalar (x:Hy K):(scalar x:Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h=>by simp [coeff_scalar,Ne.symm h]
@[simp] theorem pure_mask (f:IPred S):(mask f:Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h=>by simp [coeff_mask,Ne.symm h]
@[simp] theorem pure_ofMatrix (M:HMatrix S S K):(ofMatrix M:Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h=>by simp [coeff_ofMatrix,Ne.symm h]
lemma Scalar.pure (h:A.Scalar):A.Pure:=by obtain ⟨_,rfl⟩:=h;exact pure_scalar _
lemma Pure.add (h:A.Pure) (k:B.Pure):(A+B).Pure:=Supported.add h k
lemma Pure.neg (h:A.Pure):(-A).Pure:=Supported.neg h
lemma Pure.sub (h:A.Pure) (k:B.Pure):(A-B).Pure:=Supported.sub h k
lemma Pure.mul (h:A.Pure) (k:B.Pure):(A*B).Pure:=by
  simpa [Pure] using Supported.mul h k
lemma Pure.matrix_mul (h:A.Pure) (k:B.Pure):(A*B).matrix=A.matrix*B.matrix:=by
  rw [←h.ofMatrix_matrix, ←k.ofMatrix_matrix, ←ofMatrix_mul]
  simp
lemma FiniteSupport.add (h:A.FiniteSupport) (k:B.FiniteSupport):(A+B).FiniteSupport:=by
  obtain ⟨s,hs,ha⟩:=h;obtain ⟨t,ht,hb⟩:=k
  exact ⟨_,hs.union ht,(ha.mono Set.subset_union_left).add (hb.mono Set.subset_union_right)⟩
lemma FiniteSupport.neg (h:A.FiniteSupport):(-A).FiniteSupport:=by
  obtain ⟨s,hs,ha⟩:=h;exact ⟨s,hs,ha.neg⟩
lemma FiniteSupport.sub (h:A.FiniteSupport) (k:B.FiniteSupport):(A-B).FiniteSupport:=by
  rw [sub_eq_add_neg];exact h.add k.neg
lemma FiniteSupport.mul (h:A.FiniteSupport) (k:B.FiniteSupport):(A*B).FiniteSupport:=by
  obtain ⟨s,hs,ha⟩:=h;obtain ⟨t,ht,hb⟩:=k
  exact ⟨_,hs.mul ht,ha.mul hb⟩
lemma finiteSupport_gate (g:G):(gate g:Op S K G).FiniteSupport :=
  ⟨_,Set.finite_singleton _,supported_gate g⟩
def piece (A:Op S K G) (g:G):Op S K G :=
  ofMatrix (Prog.read ((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ=>Matrix ρ.1.2 ρ.1.2 K) (fun ρ=>ρ.2.map fun a=>a.coeff g) (Prog.push _ (fun ρ=>Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) _ (Prog.push _ (fun ρ=>Type) _ Prog.empty (S)) (A)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (Γ:=((_:(_:PUnit.{1})×Type)×Type)) (F:=(fun ρ=>Matrix ρ.1.2 ρ.2 K)) (zm (zm zk (w2.reidx w3)) (w2.reidx w3))))))))))))
@[simp] theorem pure_piece (A:Op S K G) (g:G):(A.piece g).Pure:=pure_ofMatrix _
open Classical
lemma coeff_piece (A:Op S K G) (g:G) (i j:S) (h:Hy G) :
    (A.piece g).coeff i j h=if 1=h then A.coeff i j (std g) else 0:=by
  rw [piece,coeff_ofMatrix];congr 1;(suffices q7:∀ {S:Type} (A:Matrix S S (MonoidAlgebra K G)) (i j:S),A.map (fun (a:MonoidAlgebra K G)=>a.coeff g) i j=(A i j).coeff g by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zd (i) (w2.reidx w3) (fun w6 w7 w8=>(zd (j) ((w2.reidx w3).reidx w6) (fun w9 w10 w11=>(zb (zf (ze (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 K)×ρ.1.1.2)×ρ.1.1.2)) (α:=(fun ρ=>K)) (f:=(fun ρ=>ρ.1.1.2 ρ.1.2 ρ.2)) (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (((w2.reidx w3).reidx w6).reidx w9)) (by exact zr (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.2 ρ.1.2 K)) (f:=(fun ρ=>ρ.2.map fun a=>a.coeff g)) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)))) (w8.reidx w9)) w11)) (opCoeffRep (K:=K) (G:=G) (((w2.reidx w3).reidx w6).reidx w9) ((w5.reidx w6).reidx w9) (w8.reidx w9) w11 (zs (g)))) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w12)) ((fun i=>w4 (w6.run i)) (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))));intro S A i j;rfl
lemma piece_scalar_mul (A:Op S K G) (x:Hy K) (g:G) :
    (scalar x*A).piece g=scalar x*A.piece g :=
  ext fun _ _ _=>by simp [coeff_piece]
lemma coeff_piece_gate (A:Op S K G) (g:G) (i j:S) (h:Hy G) :
    (A.piece g*gate g).coeff i j h=if (std g)=h then A.coeff i j h else 0:=by
  rw [coeff_mul_gate,coeff_piece]
  have e:1=h*((std g):Hy G)⁻¹↔(std g)=h:=by
    (suffices q7:∀ (h:G),1=h*g⁻¹↔g=h by exact (zc (fun w0=>(zx (h) (zs (G)) (fun w1 w2=>(zb (zf (zi (ze (zs (1)) (pm w2 (pii (zs (g))))) (ze (zs (g)) w2)) (fun w3=>(@q7 (w1 w3))))))))));intro h;simp [eq_comm,mul_inv_eq_one]
  rw [e];split
  · subst h;rfl
  · rfl
lemma coeff_occurs {s:Finset G} (h:A.Supported s) {i j:S} {g:Hy G}
    (hn:A.coeff i j g≠0):∃ g'∈s,(std g')=g:=by
  have hg:(readProp ((_:PUnit.{1})×G) (fun ρ=>ρ.2∈s) (Prog.push _ (fun ρ=>G) _ Prog.empty (g))):=by (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),(A i j).coeff g≠0 → g∈(s:Set G)) → ∀ {i j:S} {g:G}, ¬(A i j).coeff g=0 → g∈s by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),(ρ.2 i j).coeff g≠0 → g∈(s:Set G))) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zd (i) ((w2.reidx w3).reidx w6) (fun w8 w9 w10=>(zd (j) (((w2.reidx w3).reidx w6).reidx w8) (fun w11 w12 w13=>(zx (g) (zs (G)) (fun w14 w15=>(zp (hn) (zn (ze (opCoeffRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w6).reidx w8).reidx w11) (((w5.reidx w6).reidx w8).reidx w11) (w10.reidx w11) w13 w15) (zs (0:K)))) (fun w16 w17=>(zb (zf (zq (Γ:=((_:PUnit.{1})×G)) (F:=(fun ρ=>ρ.2∈s)) (zm zk (w15.reidx w16))) (fun w18=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w8.run i)) (w11.run i)) (w16.run w18)) ((fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w8.run i)) (w11.run i)) (w16.run w18)) ((fun i=>(fun i=>w7 (w8.run i)) (w11.run i)) (w16.run w18)) ((fun i=>w9 (w11.run i)) (w16.run w18)) (w12 (w16.run w18)) (w14 (w16.run w18)) (w17 w18))))))))))))))))))))));intro S A h i j g hn;exact h _ _ _ hn
  clear h
  induction s using Finset.induction_on with
  | empty=>exfalso;(suffices q7:∀ {g:G},g∈(∅ : Finset G)→False by exact (zc (fun w0=>(zx (g) (zs (G)) (fun w1 w2=>(zp (hg) (zq (Γ:=((_:PUnit.{1})×G)) (F:=(fun ρ=>ρ.2∈(∅ : Finset G))) (zm zk w2)) (fun w3 w4=>(zb (zf (tr_const (j:=w3.stage) False) (fun w5=>(@q7 (w1 (w3.run w5)) (w4 w5))))))))))));intro g hg;simp at hg
  | @insert x s hx ih =>
    rcases (show (std x)=g∨(readProp ((_:PUnit.{1})×G) (fun ρ=>ρ.2∈s) (Prog.push _ (fun ρ=>G) _ Prog.empty (g))) by (suffices q7:∀ {g:G},g∈insert x s→x=g∨g∈s by exact (zc (fun w0=>(zx (g) (zs (G)) (fun w1 w2=>(zp (hg) (zq (Γ:=((_:PUnit.{1})×G)) (F:=(fun ρ=>ρ.2∈insert x s)) (zm zk w2)) (fun w3 w4=>(zb (zf (zo (ze (zs (x)) (w2.reidx w3)) (zq (Γ:=((_:PUnit.{1})×G)) (F:=(fun ρ=>ρ.2∈s)) (zm zk (w2.reidx w3)))) (fun w5=>(@q7 (w1 (w3.run w5)) (w4 w5))))))))))));intro g hg;simpa [eq_comm] using hg) with e|e
    · exact ⟨_,Finset.mem_insert_self .., e⟩
    · obtain ⟨y,hy,h⟩:=ih e
      exact ⟨y,Finset.mem_insert_of_mem hy,h⟩
lemma Supported.expand {s:Finset G} (h:A.Supported s) :
    A = ∑ g∈s,A.piece g*gate g:=by
  apply ext;intro i j g
  rw [coeff_sum]
  by_cases he:A.coeff i j g=0
  · simp [coeff_piece_gate,he]
  obtain ⟨x,hx,rfl⟩:=coeff_occurs h he
  rw [Finset.sum_eq_single_of_mem x hx,coeff_piece_gate,ite_eq_left rfl]
  intro y _ hne
  rw [coeff_piece_gate,ite_eq_right]
  refine (finish (j:=NSA.ShelfModel.Stage.first) _ (fun i=>¬y=x) (zn (ze (zs (y)) (zs (x)))) (fun _ => ?_));exact hne
lemma FiniteSupport.finset (h:A.FiniteSupport):∃ s:Finset G,A.Supported s:=by
  obtain ⟨_,hs,h⟩:=h
  exact ⟨hs.toFinset,by simpa⟩
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
variable {p:Nat.Primes} {v:FinEmb K p}
def From {S':NSA.Obj.{0}} {G':Type} (A:Op S K G) (B:Op S' K G'):Prop :=
  ∀ i j g,A.coeff i j g=0 ∨ ∃ i' j' g',A.coeff i j g=B.coeff i' j' g'
lemma piece_from (A:Op S K G) (g:G):(A.piece g).From A:=by
  intro i j h;rw [coeff_piece];split
  · exact Or.inr ⟨_,_,_,rfl⟩
  · exact Or.inl rfl
def hIntegral (x:Hy K):Prop:=(readProp ((_:PUnit.{1})×K) (fun ρ=>IsIntegral ℤ ρ.2) (Prog.push _ (fun ρ=>K) _ Prog.empty (x)))
def vn (v:FinEmb K p) (x:Hy K):(fixed ℝ):=(Prog.read ((_:PUnit.{1})×K) (fun ρ=>ℝ) (fun ρ => ‖v ρ.2‖) (Prog.push _ (fun ρ=>K) _ Prog.empty (x)) _ (zc (fun w0=>(zx (x) (zs (K)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))
omit [Group G] [HIdx S] in
lemma integral_iff:A.Integral ↔ ∀ i j g,hIntegral (A.coeff i j g):=by (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),IsIntegral ℤ ((A i j).coeff g)) ↔ ∀ (i j:S) (g:G),IsIntegral ℤ ((A i j).coeff g) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zb (zf (zi (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk (w2.reidx w3)) w5)) (zl (w2.reidx w3) (fun w6 w7 w8 w9=>(zl ((w2.reidx w3).reidx w7) (fun w10 w11 w12 w13=>(zl (zs (G)) (fun w14 w15 w16 w17=>(zq (Γ:=((_:PUnit.{1})×K)) (F:=(fun ρ=>IsIntegral ℤ ρ.2)) (zm zk (opCoeffRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15) (((w5.reidx w7).reidx w11).reidx w15) ((w9.reidx w11).reidx w15) (w13.reidx w15) w17)))))))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S A;rfl
omit [Group G] [HIdx S] in
lemma integralAt_iff:A.IntegralAt v ↔ ∀ i j g,vn v (A.coeff i j g)≤1:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G), ‖v ((A i j).coeff g)‖ ≤ 1) ↔ ∀ (i j:S) (g:G), ‖v ((A i j).coeff g)‖ ≤ 1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zb (zf (zi (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk (w2.reidx w3)) w5)) (zl (w2.reidx w3) (fun w6 w7 w8 w9=>(zl ((w2.reidx w3).reidx w7) (fun w10 w11 w12 w13=>(zl (zs (G)) (fun w14 w15 w16 w17=>(ple (by exact zr (Γ:=((_:PUnit.{1})×K)) (α:=(fun ρ=>ℝ)) (f:=(fun ρ => ‖v ρ.2‖)) (zm zk (opCoeffRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w7).reidx w11).reidx w15) (((w5.reidx w7).reidx w11).reidx w15) ((w9.reidx w11).reidx w15) (w13.reidx w15) w17))) (zs (1)))))))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S A;rfl
set_option maxHeartbeats 1000000 in
private lemma hIntegral_std {x:K} (hx:IsIntegral ℤ x):hIntegral (std x):=by
  have h:=tr_readProp (j:=NSA.ShelfModel.Stage.first) ((_:PUnit.{1})×K)
    (fun ρ=>IsIntegral ℤ ρ.2)
    (Prog.push PUnit.{1} (fun _=>K) (fixed K) Prog.empty (std x))
    (fun _=>⟨PUnit.unit,x⟩)
    (models_push PUnit.{1} (fun _=>K) (fixed K) Prog.empty (std x)
      (fun _=>PUnit.unit) (fun _=>x) models_empty (tr_std K x))
  exact h.mpr (Filter.Eventually.of_forall fun _=>hx)
private lemma hIntegral_zero:hIntegral (0:Hy K) :=
  hIntegral_std (x:=(0:K)) isIntegral_zero
private lemma hIntegral_one:hIntegral (1:Hy K) :=
  hIntegral_std (x:=(1:K)) isIntegral_one
private lemma vn_zero_le (v:FinEmb K p):vn v (0:Hy K)≤1:=by
  refine (finish (j:=NSA.ShelfModel.Stage.first) _ (fun i => ‖v 0‖ ≤ 1) (ple (by exact zr (Γ:=((_:PUnit.{1})×K)) (α:=(fun ρ=>ℝ)) (f:=(fun ρ => ‖v ρ.2‖)) (zm zk (zs (0:K)))) (zs (1))) (fun _ => ?_));simp
lemma From.integral {S':NSA.Obj.{0}} {G':Type} {C:Op S' K G'}
    (h:A.From C) (k:C.Integral):A.Integral:=by
  apply integral_iff.mpr
  intro i j g
  rcases h i j g with e | ⟨a,b,c,e⟩ <;> rw [e]
  · exact hIntegral_zero
  · exact integral_iff.mp k a b c
lemma From.integralAt {S':NSA.Obj.{0}} {G':Type} {C:Op S' K G'}
    (h:A.From C) (k:C.IntegralAt v):A.IntegralAt v:=by
  apply integralAt_iff.mpr
  intro i j g
  rcases h i j g with e | ⟨a,b,c,e⟩ <;> rw [e]
  · exact vn_zero_le _
  · exact integralAt_iff.mp k a b c
def Binary (A:Op S K G):Prop:=∀ i j g,A.coeff i j g=0∨A.coeff i j g=1
lemma binary_zero:(0:Op S K G).Binary:=fun _ _ _ => .inl (coeff_zero ..)
lemma binary_one:(1:Op S K G).Binary :=
  fun _ _ _=>by rw [coeff_one];split <;> simp
lemma binary_mask (f:IPred S):(mask f:Op S K G).Binary :=
  fun _ _ _=>by rw [coeff_mask];split <;> simp
lemma binary_gate (g:G):(gate g:Op S K G).Binary :=
  fun _ _ _=>by rw [coeff_gate];split <;> simp
private lemma mul_mem_aux {I:Type} [Fintype I] (R:Subring K)
    (A B:Matrix I I (MonoidAlgebra K G))
    (h:∀ i j g,(A i j).coeff g∈R) (k:∀ i j g,(B i j).coeff g∈R) :
    ∀ i j g,((A*B) i j).coeff g∈R:=by
  intro i j g
  rw [Matrix.mul_apply,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  refine sum_mem fun l _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
  exact sum_mem fun _ _=>mul_mem (h ..) (k ..)
lemma Binary.integral (h:A.Binary):A.Integral:=by
  apply integral_iff.mpr
  intro i j g
  rcases h i j g with e | e <;> rw [e]
  · exact hIntegral_zero
  · exact hIntegral_one
@[simp] theorem integral_zero:(0:Op S K G).Integral:=binary_zero.integral
@[simp] theorem integral_one:(1:Op S K G).Integral:=binary_one.integral
@[simp] theorem integral_mask (f:IPred S):(mask f:Op S K G).Integral :=
  (binary_mask f).integral
lemma Integral.add (h:A.Integral) (k:B.Integral):(A+B).Integral:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),IsIntegral ℤ ((A i j).coeff g)) → ∀ {B:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),IsIntegral ℤ ((B i j).coeff g)) → ∀ (i j:S) (g:G),IsIntegral ℤ (((A+B) i j).coeff g) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zd (B) (opTypeRep (K:=K) (G:=G) ((w2.reidx w3).reidx w6)) (fun w8 w9 w10=>(zp (k) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w8)) w10)) (fun w11 w12=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) (by exact zr (Γ:=((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))×Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.1.2+ρ.2)) (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) (((w5.reidx w6).reidx w8).reidx w11)) (w10.reidx w11))))) (fun w13=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w8.run i)) (w11.run w13)) ((fun i=>(fun i=>w4 (w6.run i)) (w8.run i)) (w11.run w13)) ((fun i=>w7 (w8.run i)) (w11.run w13)) (w9 (w11.run w13)) (w12 w13))))))))))))))))));intro S A h B k;exact fun i j g=>(h i j g).add (k i j g)
lemma Integral.neg (h:A.Integral):(-A).Integral:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),IsIntegral ℤ ((A i j).coeff g)) → ∀ (i j:S) (g:G),IsIntegral ℤ (((-A) i j).coeff g) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk ((w2.reidx w3).reidx w6)) (by exact zr (Γ:=((ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ => -ρ.2)) (zm (zm (zm zk ((w2.reidx w3).reidx w6)) ((w2.reidx w3).reidx w6)) (w5.reidx w6))))) (fun w8=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w8)) (w4 (w6.run w8)) (w7 w8))))))))))))));intro S A h;exact fun i j g=>(h i j g).neg
lemma Integral.sub (h:A.Integral) (k:B.Integral):(A-B).Integral :=
  sub_eq_add_neg A B ▸ h.add k.neg
lemma Integral.mul (h:A.Integral) (k:B.Integral):(A*B).Integral:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),IsIntegral ℤ ((A i j).coeff g)) → ∀ {B:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),IsIntegral ℤ ((B i j).coeff g)) → ∀ [capture:Fintype S] (i j:S) (g:G),IsIntegral ℤ (((A*B) i j).coeff g) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zd (B) (opTypeRep (K:=K) (G:=G) ((w2.reidx w3).reidx w6)) (fun w8 w9 w10=>(zp (k) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w8)) w10)) (fun w11 w12=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11))) (fun w13 w14 w15=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) w15) ((((w5.reidx w6).reidx w8).reidx w11).reidx w13)) ((w10.reidx w11).reidx w13))))) (fun w16=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w8.run i)) (w11.run i)) (w13.run w16)) ((fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w8.run i)) (w11.run i)) (w13.run w16)) ((fun i=>(fun i=>w7 (w8.run i)) (w11.run i)) (w13.run w16)) ((fun i=>w9 (w11.run i)) (w13.run w16)) (w12 (w13.run w16)) (w14 w16))))))))))))))))))));intro S A h B k capture
  exact mul_mem_aux (integralClosure ℤ K).toSubring A B h k
lemma Integral.integralAt (h:A.Integral) (v:FinEmb K p):A.IntegralAt v:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G),IsIntegral ℤ ((A i j).coeff g)) → ∀ (i j:S) (g:G), ‖v ((A i j).coeff g)‖ ≤ 1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G),IsIntegral ℤ ((ρ.2 i j).coeff g))) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w8=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w8)) (w4 (w6.run w8)) (w7 w8))))))))))))));intro S A h
  exact fun i j g=>finEmb_norm_le_one v ⟨_,h i j g⟩
@[simp] theorem integralAt_zero:(0:Op S K G).IntegralAt v:=integral_zero.integralAt v
@[simp] theorem integralAt_one:(1:Op S K G).IntegralAt v:=integral_one.integralAt v
lemma IntegralAt.add (h:A.IntegralAt v) (k:B.IntegralAt v):(A+B).IntegralAt v:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G), ‖v ((A i j).coeff g)‖ ≤ 1) → ∀ {B:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G), ‖v ((B i j).coeff g)‖ ≤ 1) → ∀ (i j:S) (g:G), ‖v (((A+B) i j).coeff g)‖ ≤ 1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zd (B) (opTypeRep (K:=K) (G:=G) ((w2.reidx w3).reidx w6)) (fun w8 w9 w10=>(zp (k) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w8)) w10)) (fun w11 w12=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) (by exact zr (Γ:=((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))×Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>ρ.1.2+ρ.2)) (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) (((w5.reidx w6).reidx w8).reidx w11)) (w10.reidx w11))))) (fun w13=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w8.run i)) (w11.run w13)) ((fun i=>(fun i=>w4 (w6.run i)) (w8.run i)) (w11.run w13)) ((fun i=>w7 (w8.run i)) (w11.run w13)) (w9 (w11.run w13)) (w12 w13))))))))))))))))));intro S A h B k
  intro i j g
  simp only [Matrix.add_apply,MonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h ..) (k ..))
lemma IntegralAt.neg (h:A.IntegralAt v):(-A).IntegralAt v:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G), ‖v ((A i j).coeff g)‖ ≤ 1) → ∀ (i j:S) (g:G), ‖v (((-A) i j).coeff g)‖ ≤ 1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk ((w2.reidx w3).reidx w6)) (by exact zr (Γ:=((ρ:(_:(_:PUnit.{1})×Type)×Type)×Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G))) (f:=(fun ρ => -ρ.2)) (zm (zm (zm zk ((w2.reidx w3).reidx w6)) ((w2.reidx w3).reidx w6)) (w5.reidx w6))))) (fun w8=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w8)) (w4 (w6.run w8)) (w7 w8))))))))))))));intro S A h
  simpa
lemma IntegralAt.sub (h:A.IntegralAt v) (k:B.IntegralAt v):(A-B).IntegralAt v :=
  sub_eq_add_neg A B ▸ h.add k.neg
lemma IntegralAt.mul (h:A.IntegralAt v) (k:B.IntegralAt v):(A*B).IntegralAt v:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G), ‖v ((A i j).coeff g)‖ ≤ 1) → ∀ {B:Matrix S S (MonoidAlgebra K G)},(∀ (i j:S) (g:G), ‖v ((B i j).coeff g)‖ ≤ 1) → ∀ [capture:Fintype S] (i j:S) (g:G), ‖v (((A*B) i j).coeff g)‖ ≤ 1 by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (opTypeRep (K:=K) (G:=G) w2) (fun w3 w4 w5=>(zp (h) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7=>(zd (B) (opTypeRep (K:=K) (G:=G) ((w2.reidx w3).reidx w6)) (fun w8 w9 w10=>(zp (k) (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk (((w2.reidx w3).reidx w6).reidx w8)) w10)) (fun w11 w12=>(zd (idxFin (I:=S)) (zt (Γ:=((_:PUnit.{1})×Type)) (F:=(fun ρ=>Fintype ρ.2)) (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11))) (fun w13 w14 w15=>(zb (zf (zq (Γ:=((ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))) (F:=(fun ρ=>∀ (i j:ρ.1.2) (g:G), ‖v ((ρ.2 i j).coeff g)‖ ≤ 1)) (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) (by exact zr (Γ:=((ρ:(ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Fintype ρ.1.2)×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))×Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G))) (α:=(fun ρ=>Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G))) (f:=(fun ρ=>letI:=ρ.1.1.2;ρ.1.2*ρ.2)) (zm (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) (((((w2.reidx w3).reidx w6).reidx w8).reidx w11).reidx w13)) w15) ((((w5.reidx w6).reidx w8).reidx w11).reidx w13)) ((w10.reidx w11).reidx w13))))) (fun w16=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w8.run i)) (w11.run i)) (w13.run w16)) ((fun i=>(fun i=>(fun i=>w4 (w6.run i)) (w8.run i)) (w11.run i)) (w13.run w16)) ((fun i=>(fun i=>w7 (w8.run i)) (w11.run i)) (w13.run w16)) ((fun i=>w9 (w11.run i)) (w13.run w16)) (w12 (w13.run w16)) (w14 w16))))))))))))))))))));intro S A h B k capture
  exact mul_mem_aux ((cpInt p).toSubring.comap v) A B h k
lemma Local.add (h:A.Local v) (k:B.Local v):(A+B).Local v :=
  ⟨h.supp.add k.supp,h.integral.add k.integral⟩
lemma Local.neg (h:A.Local v):(-A).Local v:=⟨h.supp.neg,h.integral.neg⟩
lemma Local.sub (h:A.Local v) (k:B.Local v):(A-B).Local v :=
  ⟨h.supp.sub k.supp,h.integral.sub k.integral⟩
lemma Local.mul (h:A.Local v) (k:B.Local v):(A*B).Local v :=
  ⟨h.supp.mul k.supp,h.integral.mul k.integral⟩
lemma integral_scalar {x:Hy K} (hx:hIntegral x):(scalar x:Op S K G).Integral :=
  integral_iff.mpr fun _ _ _=>by
    rw [coeff_scalar];split
    · exact hx
    · exact hIntegral_zero
lemma integralAt_scalar {x:Hy K} (hx:vn v x≤1):(scalar x:Op S K G).IntegralAt v :=
  integralAt_iff.mpr fun _ _ _=>by
    rw [coeff_scalar];split
    · exact hx
    · exact vn_zero_le _
lemma integral_scalar_iff [Nonempty S] {x:Hy K} :
    (scalar x:Op S K G).Integral↔hIntegral x:=by
  inhabit S.El
  exact ⟨fun h=>by simpa [coeff_scalar] using integral_iff.mp h default default 1,
    integral_scalar⟩
lemma integralAt_scalar_iff [Nonempty S] {x:Hy K} :
    (scalar x:Op S K G).IntegralAt v↔vn v x≤1:=by
  inhabit S.El
  exact ⟨fun h=>by simpa [coeff_scalar] using integralAt_iff.mp h default default 1,
    integralAt_scalar⟩
lemma Good.integralAt {n:(fixed ℕ)} (h:A.Good n) (v:FinEmb K p):A.IntegralAt v :=
  h.integral.integralAt v
lemma Good.local {n:(fixed ℕ)} (h:A.Good n) (v:FinEmb K p):A.Local v :=
  ⟨h.supp,h.integralAt v⟩
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} {V:C.Obj}
lemma bijective_of_lower {I:NSA.Obj.{0}} [G.Small I] {A:I→C.Obj}
    (D:(HX.Hom (((HX.Obj.pi (fun i=>A i)))) ((HX.Obj.pi (fun i=>A i)))))
    (w:I→(fixed ℝ))
    (diag:∀ i,((eval A i).comp (D.comp (single A i))).Injective)
    (off:∀ i j,i≠j→w i≤w j →
      (eval A i).comp (D.comp (single A j))=0)
    (hA:Legal A)
    (hw:Legal w) :
    D.Bijective:=by
  refine Injective.bijective (injective_iff_dim_le_rank.mpr ?_) le_rfl
  have t:=Sub.triangular_rank w D.range
    (fun i=>D.comp (single A i)) (eval A)
    (fun i=>by rw [range,image_comp];exact image_le_range ..)
    off hw hA hA
    (legal_fun fun P _ a=>(((((legal_comp P).app ((hA P).app a)).app
      (legal_auto (Obj.pi A) P)).app (legal_auto (Obj.pi A) P)).app
      (legal_auto D P)).app
      (((((legal_single P).app (legal_auto I P)).app (plot_proof _)).app (hA P)).app a))
    (fun P=>(((legal_eval P).app (legal_auto I P)).app (plot_proof _)).app (hA P))
  rw [dim_pi A hA,rank]
  simpa only [rank_of_diag] using t
where
  rank_of_diag i:((eval A i).comp (D.comp (single A i))).rank=(A i).dim :=
    (diag i).rank
namespace Advance
abbrev Span (n:(fixed ℕ)):=HFin (n+1)
def point (n k:(fixed ℕ)):Span n :=
  (Prog.read ((_:(_:PUnit.{1})×ℕ)×ℕ) (fun ρ=>Fin (ρ.1.2+1)) (fun ρ=>⟨min ρ.2 ρ.1.2,Nat.lt_succ_of_le (min_le_right _ _)⟩) (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (k)) _ (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zb (zg (zm (zm zk w4) w2) (rep_hfin (pa w4 (zs (1)))))))))))))
lemma val_point {n k} (le:k≤n):hval (point n k)=k:=by
  (suffices q7:∀ {k n:ℕ},k≤n→min k n=k by exact (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (le) (ple w2 w4) (fun w5 w6=>(zb (zf (ze (rep_hval (pa (w4.reidx w5) (zs (1))) (by exact zr (zm (zm zk (w4.reidx w5)) (w2.reidx w5)))) (w2.reidx w5)) (fun w7=>(@q7 (w1 (w5.run w7)) (w3 (w5.run w7)) (w6 w7))))))))))))));intro k n le;exact min_eq_left le
variable (n:(fixed ℕ)) [G.Small (Span n)] (f:(fixed ℕ)→((HX.Hom V V)))
open Classical in
def drive:(HX.Hom (((HX.Obj.pi (fun _:Span n=>V)))) (((HX.Obj.pi (fun _:Span n=>V))))) :=
  pi (fun i =>
    eval (fun _=>V) i - if hval i=0 then 0 else
      (f (hval i-1)).comp (eval (fun _=>V) (point n (hval i-1))))
lemma legal_drive:Legal (@drive G kx C):=by unfold drive;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pi w13) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w13) (Lift.plot_map₂ (· + ·) ((w8.reindex w10).reindex w14) (legal_auto _ w13))))) (plot_proof _)) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w13) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w13) (Lift.plot_map₂ (· + ·) ((w8.reindex w10).reindex w14) (legal_auto _ w13))))) (plot_proof _)) (plot_fun (fun w17 w18 w19 _=>((((w4.reindex w6).reindex w10).reindex w14).reindex w18))))) (plot_fun (fun w17 w18 w19 _=>((((w4.reindex w6).reindex w10).reindex w14).reindex w18)))) (plot_fun (fun w17 w18 w19 w20=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_sub w17) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (((w8.reindex w10).reindex w14).reindex w18) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22))))) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (((w8.reindex w10).reindex w14).reindex w18) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)))) w20)) (plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq w17) (legal_auto _ w17)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (((w8.reindex w10).reindex w14).reindex w18) (legal_auto _ w17))) w20))) (legal_auto _ w17)) (Plot.app (Plot.app (legal_zero w17) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (((w8.reindex w10).reindex w14).reindex w18) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22))))) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w17) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (((w8.reindex w10).reindex w14).reindex w18) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22))))) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Plot.app (w16.reindex w18) (Lift.plot_map₂ (· - ·) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (((w8.reindex w10).reindex w14).reindex w18) (legal_auto _ w17))) w20)) (legal_auto _ w17)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (((w8.reindex w10).reindex w14).reindex w18) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (((w8.reindex w10).reindex w14).reindex w18)) (Lift.plot_map₂ (· - ·) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (((w8.reindex w10).reindex w14).reindex w18) (legal_auto _ w17))) w20)) (legal_auto _ w17))))))))))))))))))))
private lemma family_legal (n:(fixed ℕ)) (V:C.Obj) :
    Legal (fun _:Span n=>V) :=
  legal_fun fun P _ _=>legal_auto V P
open Classical in
private lemma row_legal (hf:Legal f) :
    Legal (fun i:Span n =>
      eval (fun _:Span n=>V) i - if hval i=0 then 0 else
      (f (hval i-1)).comp (eval (fun _:Span n=>V) (point n (hval i-1)))) :=
  fun _=>(plot_fun (fun w17 w18 w19 w20=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_sub w17) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (legal_auto n w17) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(legal_auto V w21))))) (legal_auto V w17)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (legal_auto n w17) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(legal_auto V w21)))) w20)) (plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq w17) (legal_auto _ w17)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (legal_auto n w17) (legal_auto _ w17))) w20))) (legal_auto _ w17)) (Plot.app (Plot.app (legal_zero w17) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (legal_auto n w17) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(legal_auto V w21))))) (legal_auto V w17)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w17) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (legal_auto n w17) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(legal_auto V w21))))) (legal_auto V w17)) (legal_auto V w17)) (Plot.app (hf w17) (Lift.plot_map₂ (· - ·) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (legal_auto n w17) (legal_auto _ w17))) w20)) (legal_auto _ w17)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (legal_auto n w17) (legal_auto _ w17))))) (plot_proof _)) (plot_fun (fun w21 w22 w23 _=>(legal_auto V w21)))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (legal_auto n w17)) (Lift.plot_map₂ (· - ·) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w17) (Lift.plot_map₂ (· + ·) (legal_auto n w17) (legal_auto _ w17))) w20)) (legal_auto _ w17))))))))))
variable (hf:Legal f)
include hf
lemma eval_zero (x:(((HX.Obj.pi (fun _:Span n=>V)))).El ⊤) :
    (drive n f x).eval (point n 0)=x.eval (point n 0):=by
  rw [drive,eval_pi (family_legal n V) (row_legal n f hf),ite_eq_left (val_point (by (suffices q7:∀ (n:ℕ),0≤n by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zf (ple (zs (0)) w2) (fun w3=>(@q7 (w1 w3))))))))));intro n;omega))]
  simp
lemma eval_succ (x:(((HX.Obj.pi (fun _:Span n=>V)))).El ⊤) (k) (hk:k<n) :
    (drive n f x).eval (point n (k+1)) =
      x.eval (point n (k+1)) - f k (x.eval (point n k)):=by
  rw [drive,eval_pi (family_legal n V) (row_legal n f hf),val_point (by (suffices q7:∀ (k n:ℕ),k<n→k+1≤n by exact (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (hk) (plt w2 w4) (fun w5 w6=>(zb (zf (ple (pa (w2.reidx w5) (zs (1))) (w4.reidx w5)) (fun w7=>(@q7 (w1 (w5.run w7)) (w3 (w5.run w7)) (w6 w7))))))))))))));intro k n hk;omega),
    ite_eq_right (by (suffices q7:∀ (k:ℕ), ¬k+1=0 by exact (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zb (zf (zn (ze (pa w2 (zs (1))) (zs (0)))) (fun w3=>(@q7 (w1 w3))))))))));intro k;omega),show k+1-1=k by (suffices q7:∀ (k:ℕ),k+1 - 1=k by exact (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zb (zf (ze (ps (pa w2 (zs (1))) (zs (1))) w2) (fun w3=>(@q7 (w1 w3))))))))));intro k;omega]
  simp
lemma col (i j:Span n) (le:hval i≤hval j) (x:V.El ⊤) :
    (drive n f (single (fun _=>V) j x)).eval i =
      (single (fun _=>V) j x).eval i:=by
  rw [drive,eval_pi (family_legal n V) (row_legal n f hf)]
  split
  · simp
  · next hi =>
    have e:point n (hval i-1)≠j:=by
      (suffices q7:∀ (n:ℕ) (i:Fin (n+1)), ¬i.val=0 → ∀ (j:Fin (n+1)),i.val≤j.val → ¬(⟨min (i.val - 1) n,Nat.lt_succ_of_le (min_le_right _ _)⟩:Fin (n+1))=j by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin (pa w2 (zs (1)))) (fun w3 w4 w5=>(zp (hi) (zn (ze (rep_hval (pa (w2.reidx w3) (zs (1))) w5) (zs (0)))) (fun w6 w7=>(zd (j) (rep_hfin (pa ((w2.reidx w3).reidx w6) (zs (1)))) (fun w8 w9 w10=>(zp (le) (ple (rep_hval (pa (((w2.reidx w3).reidx w6).reidx w8) (zs (1))) ((w5.reidx w6).reidx w8)) (rep_hval (pa (((w2.reidx w3).reidx w6).reidx w8) (zs (1))) w10)) (fun w11 w12=>(zb (zf (zn (ze (by exact zr (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w8).reidx w11)) (ps (rep_hval (pa ((((w2.reidx w3).reidx w6).reidx w8).reidx w11) (zs (1))) (((w5.reidx w6).reidx w8).reidx w11)) (zs (1))))) (w10.reidx w11))) (fun w13=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w8.run i)) (w11.run w13)) ((fun i=>(fun i=>w4 (w6.run i)) (w8.run i)) (w11.run w13)) ((fun i=>w7 (w8.run i)) (w11.run w13)) (w9 (w11.run w13)) (w12 w13))))))))))))))))));intro n i hi j le
      intro h;have:=congrArg Fin.val h;dsimp at this;omega
    rw [sub_apply,comp_apply,eval_apply,eval_apply,eval_single_of_ne e (family_legal n V)];simp
set_option maxHeartbeats 1200000 in
lemma bij:(drive n f).Bijective:=by
  refine bijective_of_lower _ (fun i=>hval i) ?_ ?_ (family_legal n V)
    (legal_fun fun _ _ hx=>NSA.Lift.plot_map (fun k:ℕ=>(k:ℝ)) (legal_hval.map hx))
  · intro i
    apply injective_iff.mpr
    intro x
    rw [comp_apply,comp_apply,eval_apply,col n f hf i i le_rfl,eval_single_self (family_legal n V)]
    exact fun h=>h
  · intro i j ne h
    apply Hom.ext;intro x
    have le:hval i≤hval j:=hnatCast_le.mp h
    rw [comp_apply,comp_apply,eval_apply,col n f hf i j le,eval_single_of_ne ne (family_legal n V),zero_apply]
def path (hf:Legal f) (k:(fixed ℕ)):(HX.Hom V V) :=
  (eval (fun _=>V) (point n k)).comp
    (((drive n f).inv (bij n f hf)).comp (single (fun _=>V) (point n 0)))
omit hf in
lemma legal_path:Legal (@path G kx C):=by unfold path;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w21) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) (Lift.plot_map₂ (· + ·) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) (legal_auto _ w21))))) (plot_proof _)) (plot_fun (fun w25 w26 w27 _=>((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26))))) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval w21) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) (Lift.plot_map₂ (· + ·) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) (legal_auto _ w21))))) (plot_proof _)) (plot_fun (fun w25 w26 w27 _=>((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) w24)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w21) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) (Lift.plot_map₂ (· + ·) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) (legal_auto _ w21))))) (plot_proof _)) (plot_fun (fun w25 w26 w27 _=>((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w21) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) (Lift.plot_map₂ (· + ·) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) (legal_auto _ w21))))) (plot_proof _)) (plot_fun (fun w25 w26 w27 _=>((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_inv w21) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w21) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) (Lift.plot_map₂ (· + ·) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) (legal_auto _ w21))))) (plot_proof _)) (plot_fun (fun w25 w26 w27 _=>((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi w21) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) (Lift.plot_map₂ (· + ·) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) (legal_auto _ w21))))) (plot_proof _)) (plot_fun (fun w25 w26 w27 _=>((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_drive w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (plot_proof _)) ((w16.reindex w18).reindex w22))) (plot_proof _))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single w21) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) (Lift.plot_map₂ (· + ·) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22) (legal_auto _ w21))))) (plot_proof _)) (plot_fun (fun w25 w26 w27 _=>((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26)))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w21) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (legal_auto _ w21)))))))))))))))))))
lemma path_zero:path n f hf 0=id V:=by
  apply Hom.ext;intro x
  rw [path,comp_apply,comp_apply,eval_apply,id_apply, ← eval_zero n f hf,
    apply_inv,eval_single_self (family_legal n V)]
lemma path_succ (k) (hk:k<n) :
    path n f hf (k+1)=(f k).comp (path n f hf k):=by
  apply Hom.ext;intro x
  have ne:point n (k+1)≠point n 0:=by
    (suffices q7:∀ (k n:ℕ),k<n → ¬(⟨min (k+1) n,Nat.lt_succ_of_le (min_le_right _ _)⟩:Fin (n+1))=(⟨min 0 n,Nat.lt_succ_of_le (min_le_right _ _)⟩:Fin (n+1)) by exact (zc (fun w0=>(zx (k) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (hk) (plt w2 w4) (fun w5 w6=>(zb (zf (zn (ze (by exact zr (zm (zm zk (w4.reidx w5)) (pa (w2.reidx w5) (zs (1))))) (by exact zr (zm (zm zk (w4.reidx w5)) (zs (0)))))) (fun w7=>(@q7 (w1 (w5.run w7)) (w3 (w5.run w7)) (w6 w7))))))))))))));intro k n hk;intro h;have:=congrArg Fin.val h;dsimp at this;omega
  simp only [path,comp_apply,eval_apply]
  rw [← sub_eq_zero, ← eval_succ n f hf _ k hk,apply_inv,eval_single_of_ne ne (family_legal n V)]
end Advance
open Advance
lemma Advance.small {n:(fixed ℕ)} (hn:G.Mod (n:(fixed ℝ))) :
    G.Small (Span n):=by
  apply Scale.small_hFin
  have e:((n+1:(fixed ℕ)):(fixed ℝ))=n+1:=by rw [hnatCast_add,hnatCast_one]
  rw [e];(exact Grow.add hn Grow.rfl)
def advance (n:(fixed ℕ)) (hn:G.Mod n) (f:(fixed ℕ)→((HX.Hom V V))) (hf:Legal f)
    (k:(fixed ℕ)):(HX.Hom V V) :=
  @path G kx C V n (small hn) f hf k
lemma legal_advance:Legal (@advance G kx C):=by unfold advance;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_path w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (plot_proof _)) ((w16.reindex w18).reindex w22)) (plot_proof _)) w24))))))))))))))
variable (n:(fixed ℕ)) (hn:G.Mod n) (f:(fixed ℕ)→((HX.Hom V V))) (hf:Legal f)
@[simp] theorem advance_zero:advance n hn f hf 0=id V:=by
  have:=small hn
  exact path_zero ..
lemma advance_succ (k) (hk:k<n) :
    advance n hn f hf (k+1)=(f k).comp (advance n hn f hf k):=by
  have:=small hn
  exact path_succ _ _ _ k hk
end OAI.NumberTheory.RankCircuits.HX.Hom
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Housing.Stencil
open OAI.NumberTheory.RankCircuits NSA
variable (e:(fixed Env))
abbrev Stocks:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Env) (fun ρ=>Stock ρ.2.d) (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)))
variable (S:(readType ((_:PUnit.{1})×Env) (fun ρ=>Stock ρ.2.d) (Prog.push _ (fun ρ=>Env) _ Prog.empty (e))))
abbrev Tables:NSA.Obj.{0}:=(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))
abbrev Scalars:NSA.Obj.{0}:=(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))
abbrev Valid (a:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):=(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Gate ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ρ.2.Table) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)))
abbrev Admits (a:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):=(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar) (fun ρ=>Scalar ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ρ.2.Scalar) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)))
abbrev ReadyAt (tol:(fixed ℝ)) (a:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):=(readProp ((ρ:(_:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ℝ)×ρ.1.2.Table) (fun ρ=>Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ρ.1.2.Table) _ (Prog.push _ (fun ρ=>ℝ) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (tol)) (a)))
abbrev Identity:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S))):=(Prog.read ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (fun ρ=>ρ.2.identity) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm (zm zk (w2.reidx w3)) w5)))))))))))
abbrev Mul (a b:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S))):=(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar)×ρ.1.2.Scalar) (fun ρ=>ρ.1.1.2.Scalar) (fun ρ=>ρ.1.1.2.mul ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ρ.1.2.Scalar) _ (Prog.push _ (fun ρ=>ρ.2.Scalar) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (b) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))
abbrev Plus (a b:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S))):=(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar)×ρ.1.2.Scalar) (fun ρ=>ρ.1.1.2.Scalar) (fun ρ=>ρ.1.2+ρ.2) (Prog.push _ (fun ρ=>ρ.1.2.Scalar) _ (Prog.push _ (fun ρ=>ρ.2.Scalar) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (b) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))
abbrev Sum (a b:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S))):=(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table)×ρ.1.2.Table) (fun ρ=>ρ.1.1.2.Table) (fun ρ=>ρ.1.2+ρ.2) (Prog.push _ (fun ρ=>ρ.1.2.Table) _ (Prog.push _ (fun ρ=>ρ.2.Table) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (b) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))
abbrev Post (u:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))) (a:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S))):=(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Scalar)×ρ.1.2.Table) (fun ρ=>ρ.1.1.2.Table) (fun ρ=>ρ.1.1.2.post ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ρ.1.2.Table) _ (Prog.push _ (fun ρ=>ρ.2.Scalar) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (u)) (a)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (u) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (a) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))
abbrev Pre (a:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))) (u:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Scalar) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S))):=(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table)×ρ.1.2.Scalar) (fun ρ=>ρ.1.1.2.Table) (fun ρ=>ρ.1.1.2.pre ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ρ.1.2.Scalar) _ (Prog.push _ (fun ρ=>ρ.2.Table) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (u)) _ (zc (fun w0=>(zx (e) (zs (Env)) (fun w1 w2=>(zd (S) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (u) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))
abbrev Miss (a:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):=(readProp ((ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table) (fun ρ=>Missing ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ρ.2.Table) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)))
abbrev Comm (a b c d:(readType ((ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d) (fun ρ=>ρ.2.Table) (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)))):=(readProp ((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Env)×Stock ρ.2.d)×ρ.2.Table)×ρ.1.2.Table)×ρ.1.1.2.Table)×ρ.1.1.1.2.Table) (fun ρ=>Square ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ρ.1.1.1.2.Table) _ (Prog.push _ (fun ρ=>ρ.1.1.2.Table) _ (Prog.push _ (fun ρ=>ρ.1.2.Table) _ (Prog.push _ (fun ρ=>ρ.2.Table) _ (Prog.push _ (fun ρ=>Stock ρ.2.d) _ (Prog.push _ (fun ρ=>Env) _ Prog.empty (e)) (S)) (a)) (b)) (c)) (d)))
end OAI.NumberTheory.EllipticRank.Housing.Stencil
end
