import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P005
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P035
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P039
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P045
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P048
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P049
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P050
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {c:Clock G}
def Sampling (c:Clock G) (V:C.Obj):Prop :=
  ∀ [c.Fast],
  Port c V→(Grow c.d V.dim 1) →
  ∀ (I D:NSA.Obj.{0}) [HFinite I] [HFinite D],
    (∃ s:(fixed ℕ),hcard I=2^s) →
    (∃ s:(fixed ℕ),hcard D=2^s) →
    (Grow ((c.q:(fixed ℝ))) ((hcard I:(fixed ℝ))) 1) →
    (Grow ((c.q:(fixed ℝ))) ((hcard D:(fixed ℝ))) 1) →
    ∀ (P:(fixed ℝ)),2≤P→(Grow ((c.q:(fixed ℝ))) P 1) →
    ∀ (ε:G.R),0<ε→(Grow c.d 1 ε) →
    ∀ (a:ℕ) [G.Small (HFin (c.q^a))],
    ∃ M:Menu I D (c.q^a),M.Solves V c P ε
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Params
open Classical
variable (z:Params)
lemma ok_zero:z.OK 0:=by refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zb (zf (NF.rep_OK hk hL hL (NF.rep_matrixZero hk hL hL)) ?_);intro w;exact integral_zero
lemma ok_one:z.OK 1:=by refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zb (zf (NF.rep_OK hk hL hL (NF.rep_matrixOne hk hL)) ?_);intro w;exact integral_one
lemma OK.add {z} {A B} (h:OK z A) (j:z.OK B):z.OK (A+B):=by
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zd (A) (NF.rep_mat hk hL hL) fun rA aA hA=>zd (B) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA)) fun rB aB hB=>zp (h) (NF.rep_OK ((hk.reidx rA).reidx rB) ((hL.reidx rA).reidx rB) ((hL.reidx rA).reidx rB) (hA.reidx rB)) fun rh ah=>zp (j) (NF.rep_OK (((hk.reidx rA).reidx rB).reidx rh) (((hL.reidx rA).reidx rB).reidx rh) (((hL.reidx rA).reidx rB).reidx rh) (hB.reidx rh)) fun rj aj=>zb (zf (NF.rep_OK ((((hk.reidx rA).reidx rB).reidx rh).reidx rj) ((((hL.reidx rA).reidx rB).reidx rh).reidx rj) ((((hL.reidx rA).reidx rB).reidx rh).reidx rj) (NF.rep_matrixAdd ((((hk.reidx rA).reidx rB).reidx rh).reidx rj) ((((hL.reidx rA).reidx rB).reidx rh).reidx rj) ((((hL.reidx rA).reidx rB).reidx rh).reidx rj) (((hA.reidx rB).reidx rh).reidx rj) ((hB.reidx rh).reidx rj))) ?_);intro w;let h:=(fun u=>ah (rj u)) w;let j:=aj w;exact h.add j
lemma OK.neg {z} {A} (h:OK z A):z.OK (-A):=by
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zd (A) (NF.rep_mat hk hL hL) fun rA aA hA=>zp (h) (NF.rep_OK (hk.reidx rA) (hL.reidx rA) (hL.reidx rA) hA) fun rh ah=>zb (zf (NF.rep_OK ((hk.reidx rA).reidx rh) ((hL.reidx rA).reidx rh) ((hL.reidx rA).reidx rh) (NF.rep_matrixNeg ((hk.reidx rA).reidx rh) ((hL.reidx rA).reidx rh) ((hL.reidx rA).reidx rh) (hA.reidx rh))) ?_);intro w;let h:=ah w;exact h.neg
lemma OK.mul {z} {A B} (h:OK z A) (j:z.OK B):z.OK (A*B):=by
  have l:=z.finite
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zd (A) (NF.rep_mat hk hL hL) fun rA aA hA=>zd (B) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA)) fun rB aB hB=>zp (l.out) (rep_finite ((hL.reidx rA).reidx rB)) fun rl al=>zp (h) (NF.rep_OK (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) ((hA.reidx rB).reidx rl)) fun rh ah=>zp (j) (NF.rep_OK ((((hk.reidx rA).reidx rB).reidx rl).reidx rh) ((((hL.reidx rA).reidx rB).reidx rl).reidx rh) ((((hL.reidx rA).reidx rB).reidx rl).reidx rh) ((hB.reidx rl).reidx rh)) fun rj aj=>zb (zf (NF.rep_OK (((((hk.reidx rA).reidx rB).reidx rl).reidx rh).reidx rj) (((((hL.reidx rA).reidx rB).reidx rl).reidx rh).reidx rj) (((((hL.reidx rA).reidx rB).reidx rl).reidx rh).reidx rj) (NF.rep_mmul (((((hk.reidx rA).reidx rB).reidx rl).reidx rh).reidx rj) (((((hL.reidx rA).reidx rB).reidx rl).reidx rh).reidx rj) (((((hL.reidx rA).reidx rB).reidx rl).reidx rh).reidx rj) (((((hL.reidx rA).reidx rB).reidx rl).reidx rh).reidx rj) ((((hA.reidx rB).reidx rl).reidx rh).reidx rj) (((hB.reidx rl).reidx rh).reidx rj) l.out (fun u=>(fun u=>al (rh u)) (rj u)))) ?_);intro w;let l:=(fun u=>(fun u=>al (rh u)) (rj u)) w;let h:=(fun u=>ah (rj u)) w;let j:=aj w
  let := @Fintype.ofFinite _ l
  exact h.mul j
lemma ht_add (A B) :
    z.ht (A+B) ≤ max (z.ht A) (z.ht B)+1/(z.n:(fixed ℝ)):=by
  have l:=z.finite
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zd (A) (NF.rep_mat hk hL hL) fun rA aA hA=>zd (B) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA)) fun rB aB hB=>zp (l.out) (rep_finite ((hL.reidx rA).reidx rB)) fun rl al=>zb (zf (ple (pd (NF.rep_ht (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (NF.rep_matrixAdd (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) ((hA.reidx rB).reidx rl) (hB.reidx rl))) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))) (pa (pmax (pd (NF.rep_ht (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) ((hA.reidx rB).reidx rl)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))) (pd (NF.rep_ht (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (hB.reidx rl)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl)))) (pd (zs (1:ℝ)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))))) ?_);intro w;let l:=al w
  rw [max_div_div_right (by positivity), ← add_div]
  exact div_le_div_of_nonneg_right (rowHt_add ..) (by positivity)
lemma ht_mul (A B) :
    z.ht (A*B)≤z.ht A+z.ht B:=by
  have l:=z.finite
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zd (A) (NF.rep_mat hk hL hL) fun rA aA hA=>zd (B) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA)) fun rB aB hB=>zp (l.out) (rep_finite ((hL.reidx rA).reidx rB)) fun rl al=>zb (zf (ple (pd (NF.rep_ht (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (NF.rep_mmul (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) ((hA.reidx rB).reidx rl) (hB.reidx rl) l.out al)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))) (pa (pd (NF.rep_ht (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) ((hA.reidx rB).reidx rl)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))) (pd (NF.rep_ht (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (hB.reidx rl)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))))) ?_);intro w;let l:=al w
  rw [← add_div]
  let := @Fintype.ofFinite _ l
  exact div_le_div_of_nonneg_right (rowHt_mul ..) (by positivity)
@[simp] theorem ht_neg (A):z.ht (-A)=z.ht A:=by
  have l:=z.finite;refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zd (A) (NF.rep_mat hk hL hL) fun rA aA hA=>zp (l.out) (rep_finite (hL.reidx rA)) fun rl al=>zb (zf (ze (pd (NF.rep_ht ((hk.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) (NF.rep_matrixNeg ((hk.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) (hA.reidx rl))) (phnat (α:=ℝ) ((hn.reidx rA).reidx rl))) (pd (NF.rep_ht ((hk.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) (hA.reidx rl)) (phnat (α:=ℝ) ((hn.reidx rA).reidx rl)))) ?_);intro w;let l:=al w;rw [rowHt_neg]
lemma priceB_add (A B:z.branch) :
    z.priceB (A+B)≤z.priceB A+z.priceB B+1/(z.n:(fixed ℝ)):=by
  have l:=z.finite
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zd (A) (rep_arr (NF.rep_Gal hk) (NF.rep_mat hk hL hL)) fun rA aA hA=>zd (B) (rep_arr (NF.rep_Gal (hk.reidx rA)) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA))) fun rB aB hB=>zp (l.out) (rep_finite ((hL.reidx rA).reidx rB)) fun rl al=>zb (zf (ple (pd (NF.rep_total (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl)) (by exact zr (zm (zm (zm (zm (zm zk (((hk.reidx rA).reidx rB).reidx rl)) (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl))) (((hL.reidx rA).reidx rB).reidx rl)) ((hA.reidx rB).reidx rl)) (hB.reidx rl)))) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))) (pa (pa (pd (NF.rep_total (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl)) ((hA.reidx rB).reidx rl)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))) (pd (NF.rep_total (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl)) (hB.reidx rl)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl)))) (pd (zs (1:ℝ)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))))) ?_);intro w;let l:=al w;let A:=(fun u=>(fun u=>aA (rB u)) (rl u)) w;let B:=(fun u=>aB (rl u)) w
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (commonPrice_add A B) (by positivity)
lemma priceB_mul (A B:z.branch) :
    z.priceB (A*B)≤z.priceB A+z.priceB B:=by
  have l:=z.finite
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zd (A) (rep_arr (NF.rep_Gal hk) (NF.rep_mat hk hL hL)) fun rA aA hA=>zd (B) (rep_arr (NF.rep_Gal (hk.reidx rA)) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA))) fun rB aB hB=>zp (l.out) (rep_finite ((hL.reidx rA).reidx rB)) fun rl al=>zb (zf (ple (pd (NF.rep_total (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl)) (by exact zr (models_assumeProof ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.2.K)))×(ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.2) (IsHFinite z.L) _ z.finite.out _ al (zm (zm (zm (zm (zm zk (((hk.reidx rA).reidx rB).reidx rl)) (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl))) (((hL.reidx rA).reidx rB).reidx rl)) ((hA.reidx rB).reidx rl)) (hB.reidx rl))))) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))) (pa (pd (NF.rep_total (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl)) ((hA.reidx rB).reidx rl)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))) (pd (NF.rep_total (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl)) (hB.reidx rl)) (phnat (α:=ℝ) (((hn.reidx rA).reidx rB).reidx rl))))) ?_);intro w;let l:=al w;let A:=(fun u=>(fun u=>aA (rB u)) (rl u)) w;let B:=(fun u=>aB (rl u)) w
  rw [← add_div]
  let := @Fintype.ofFinite _ l
  exact div_le_div_of_nonneg_right (commonPrice_mul A B) (by positivity)
@[simp] theorem priceB_neg (A:z.branch) :
    z.priceB (-A)=z.priceB A:=by
  have l:=z.finite
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zd (A) (rep_arr (NF.rep_Gal hk) (NF.rep_mat hk hL hL)) fun rA aA hA=>zp (l.out) (rep_finite (hL.reidx rA)) fun rl al=>zb (zf (ze (pd (NF.rep_total ((hk.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) (NF.rep_Gal ((hk.reidx rA).reidx rl)) (by exact zr (zm (zm (zm (zm zk ((hk.reidx rA).reidx rl)) (NF.rep_Gal ((hk.reidx rA).reidx rl))) ((hL.reidx rA).reidx rl)) (hA.reidx rl)))) (phnat (α:=ℝ) ((hn.reidx rA).reidx rl))) (pd (NF.rep_total ((hk.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) ((hL.reidx rA).reidx rl) (NF.rep_Gal ((hk.reidx rA).reidx rl)) (hA.reidx rl)) (phnat (α:=ℝ) ((hn.reidx rA).reidx rl)))) ?_);intro w;let l:=al w;let A:=(fun u=>aA (rl u)) w
  rw [← commonPrice_neg A];rfl
lemma vert_add (A B:z.mat):z.vert (A+B)=(z.vert A+z.vert B):=by refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zd (A) (NF.rep_mat hk hL hL) fun rA aA hA=>zd (B) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA)) fun rB aB hB=>zb (zf (ze (rep_iconst (NF.rep_Gal ((hk.reidx rA).reidx rB)) (NF.rep_mat ((hk.reidx rA).reidx rB) ((hL.reidx rA).reidx rB) ((hL.reidx rA).reidx rB)) (NF.rep_matrixAdd ((hk.reidx rA).reidx rB) ((hL.reidx rA).reidx rB) ((hL.reidx rA).reidx rB) (hA.reidx rB) hB)) (by exact zr (zm (zm (zm (zm (zm zk ((hk.reidx rA).reidx rB)) (NF.rep_Gal ((hk.reidx rA).reidx rB))) ((hL.reidx rA).reidx rB)) (rep_iconst (NF.rep_Gal ((hk.reidx rA).reidx rB)) (NF.rep_mat ((hk.reidx rA).reidx rB) ((hL.reidx rA).reidx rB) ((hL.reidx rA).reidx rB)) (hA.reidx rB))) (rep_iconst (NF.rep_Gal ((hk.reidx rA).reidx rB)) (NF.rep_mat ((hk.reidx rA).reidx rB) ((hL.reidx rA).reidx rB) ((hL.reidx rA).reidx rB)) hB)))) ?_);intro w;rfl
lemma vert_mul (A B:z.mat):z.vert (A*B)=(z.vert A*z.vert B):=by refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zd (A) (NF.rep_mat hk hL hL) fun rA aA hA=>zd (B) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA)) fun rB aB hB=>zp (z.finite.out) (rep_finite ((hL.reidx rA).reidx rB)) fun rl al=>zb (zf (ze (rep_iconst (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl)) (NF.rep_mat (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl)) (NF.rep_mmul (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) ((hA.reidx rB).reidx rl) (hB.reidx rl) z.finite.out al)) (by exact zr (models_assumeProof ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.2→Matrix ρ.2 ρ.2 ρ.1.1.2.K)))×(ρ.1.1.2→Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ=>Finite ρ.1.1.2) (IsHFinite z.L) _ z.finite.out _ al (zm (zm (zm (zm (zm zk (((hk.reidx rA).reidx rB).reidx rl)) (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl))) (((hL.reidx rA).reidx rB).reidx rl)) (rep_iconst (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl)) (NF.rep_mat (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl)) ((hA.reidx rB).reidx rl))) (rep_iconst (NF.rep_Gal (((hk.reidx rA).reidx rB).reidx rl)) (NF.rep_mat (((hk.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl) (((hL.reidx rA).reidx rB).reidx rl)) (hB.reidx rl)))))) ?_);intro w;let l:=al w;rfl
lemma vert_neg (A:z.mat):z.vert (-A)=(-z.vert A):=by refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zd (A) (NF.rep_mat hk hL hL) fun rA aA hA=>zb (zf (ze (rep_iconst (NF.rep_Gal (hk.reidx rA)) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA)) (NF.rep_matrixNeg (hk.reidx rA) (hL.reidx rA) (hL.reidx rA) hA)) (by exact zr (zm (zm (zm (zm zk (hk.reidx rA)) (NF.rep_Gal (hk.reidx rA))) (hL.reidx rA)) (rep_iconst (NF.rep_Gal (hk.reidx rA)) (NF.rep_mat (hk.reidx rA) (hL.reidx rA) (hL.reidx rA)) hA)))) ?_);intro w;rfl
lemma vert_one:z.vert 1=1:=by rfl
lemma vert_zero:z.vert 0=0:=by rfl
lemma price_add (A B) :
    z.price (A+B)≤z.price A+z.price B+1/(z.n:(fixed ℝ)):=by
  simpa only [← vert_add,priceB_vert] using z.priceB_add (z.vert A) (z.vert B)
lemma price_mul (A B) :
    z.price (A*B)≤z.price A+z.price B:=by
  simpa only [← vert_mul,priceB_vert] using z.priceB_mul (z.vert A) (z.vert B)
@[simp] theorem price_neg (A):z.price (-A)=z.price A:=by
  simpa only [← vert_neg,priceB_vert] using z.priceB_neg (z.vert A)
@[simp] theorem ht_zero:z.ht 0=0:=by
  have l:=z.finite;refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zp (l.out) (rep_finite hL) fun rl al=>zb (zf (ze (pd (NF.rep_ht (hk.reidx rl) (hL.reidx rl) (hL.reidx rl) (NF.rep_matrixZero (hk.reidx rl) (hL.reidx rl) (hL.reidx rl))) (phnat (α:=ℝ) (hn.reidx rl))) (zs (0:ℝ))) ?_);intro w;let l:=al w;rw [rowHt_zero,zero_div]
@[simp] theorem price_zero:z.price 0=0 :=
  le_antisymm ((z.price_le z.ok_zero).trans_eq z.ht_zero) (z.price_nonneg _)
@[simp] theorem priceB_zero:z.priceB 0=0:=by
  rw [← z.vert_zero,priceB_vert,price_zero]
@[simp] theorem htB_zero:z.htB 0=0:=by
  rw [← z.vert_zero,htB_vert,ht_zero]
@[simp] theorem ht_one:z.ht 1=0:=by
  have l:=z.finite;refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zp (l.out) (rep_finite hL) fun rl al=>zb (zf (ze (pd (NF.rep_ht (hk.reidx rl) (hL.reidx rl) (hL.reidx rl) (NF.rep_matrixOne (hk.reidx rl) (hL.reidx rl))) (phnat (α:=ℝ) (hn.reidx rl))) (zs (0:ℝ))) ?_);intro w;let l:=al w;rw [rowHt_one,zero_div]
@[simp] theorem price_one:z.price 1=0 :=
  le_antisymm ((z.price_le z.ok_one).trans_eq z.ht_one) (z.price_nonneg _)
@[simp] theorem priceB_one:z.priceB 1=0:=by
  rw [← z.vert_one,priceB_vert,price_one]
private lemma tariffTiny (z:Params):Much z.sharp.v (1/(z.n:fixed ℝ)) 1:=by
  have ha:(1:fixed ℝ) ≤ |(z.T:fixed ℝ)| := by
    simpa using z.bounds.1.abs_lt.le
  have hb:Grow z.sharp.v 1 ((z.T:fixed ℝ)^4) :=
    Grow.of_abs_le (by rw [abs_one,abs_pow];exact one_le_pow₀ ha)
  have hc:=hb.trans_much z.on_n.2
  have hn:=z.on_n.1.ne'
  simpa only [one_div,one_mul,mul_inv_cancel₀ hn] using hc.mul_cancel_right (inv_ne_zero hn)
private lemma tariffMod (z:Params):z.d.Mod (1/(z.n:fixed ℝ)):=by
  refine Scale.Mod.of_between z.d.mod_one (div_nonneg zero_le_one z.on_n.1.le) ?_
  have h:=(tariffTiny z).abs_lt.le
  rwa [abs_of_nonneg (div_nonneg zero_le_one z.on_n.1.le),abs_one] at h
variable {z} in
lemma Cheap.add {A B} (h:z.Cheap A) (j:z.Cheap B):z.Cheap (A+B):=Scale.Mod.of_between (Scale.Mod.add (Scale.Mod.add h j) (tariffMod z)) (z.price_nonneg _) (z.price_add A B)
variable {z} in
lemma Cheap.mul {A B} (h:z.Cheap A) (j:z.Cheap B):z.Cheap (A*B):=Scale.Mod.of_between (Scale.Mod.add h j) (z.price_nonneg _) (z.price_mul A B)
variable {z} in
lemma Cheap.neg {A} (h:z.Cheap A):z.Cheap (-A):=by unfold Cheap;rw [z.price_neg A];exact h
variable {z} in
lemma CheapB.add {A B} (h:z.CheapB A) (j:z.CheapB B):z.CheapB (A+B):=Scale.Mod.of_between (Scale.Mod.add (Scale.Mod.add h j) (tariffMod z)) (z.priceB_nonneg _) (z.priceB_add A B)
variable {z} in
lemma CheapB.mul {A B} (h:z.CheapB A) (j:z.CheapB B):z.CheapB (A*B):=Scale.Mod.of_between (Scale.Mod.add h j) (z.priceB_nonneg _) (z.priceB_mul A B)
variable {z} in
lemma CheapB.neg {A} (h:z.CheapB A):z.CheapB (-A):=by unfold CheapB;rw [z.priceB_neg A];exact h
variable {z}
lemma Pass.neg {x y A} (h:z.Pass x y A):z.Pass x y (-A) :=
  ⟨h.left,h.right,h.ok.neg,by rw [ht_neg];exact h.covers⟩
lemma Pass.add {x y A B} (h:z.Pass x y A) (j:z.Pass x y B):z.Pass x y (A+B) :=
  ⟨h.left,h.right,h.ok.add j.ok,by
    have t:=z.ht_add A B
    rcases max_choice (z.ht A) (z.ht B) with e | e
    · apply AlmostLE.absorb h.covers (AlmostLE.relax (tariffTiny z) (div_nonneg zero_le_one z.on_n.1.le) (show 1/(z.n:fixed ℝ) - 0≤_ from by rw [sub_zero]))
      rw [e] at t;linarith only [t]
    · apply AlmostLE.absorb j.covers (AlmostLE.relax (tariffTiny z) (div_nonneg zero_le_one z.on_n.1.le) (show 1/(z.n:fixed ℝ) - 0≤_ from by rw [sub_zero]))
      rw [e] at t;linarith only [t]⟩
lemma Pass.mul {x y w A B} (h:z.Pass y w A) (j:z.Pass x y B):z.Pass x w (A*B) :=
  ⟨j.left,h.right,h.ok.mul j.ok,by (apply AlmostLE.absorb j.covers h.covers;linarith only [(Settings.on_G z.toSettings).2.2,ht_mul z A B])⟩
lemma Width.pass {x y} (h:z.Width x) (j:z.Width y) (he:(AlmostLE z.sharp.v x y)) :
    z.Pass x y 1 :=
  ⟨h,j,z.ok_one,by (apply AlmostLE.balance he;linarith only [ht_one z])⟩
lemma Width.diag {x} (h:z.Width x):z.Pass x x 1 :=
  h.pass h (by (apply AlmostLE.of_le;linarith only [(Settings.on_r z.toSettings).right,z.gaps.right.left]))
variable (z)
lemma ok_scalar {x} (hx:NF.Whole x):z.OK (z.scalar x):=by
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zd (x) (NF.rep_K hk) fun ru au hu=>zp (hx) (zq (zm (zm zk (hk.reidx ru)) hu)) fun rhx ahx=>zb (zf (NF.rep_OK ((hk.reidx ru).reidx rhx) ((hL.reidx ru).reidx rhx) ((hL.reidx ru).reidx rhx) (NF.rep_matrixSMul ((hk.reidx ru).reidx rhx) ((hL.reidx ru).reidx rhx) ((hL.reidx ru).reidx rhx) (hu.reidx rhx) (NF.rep_matrixOne ((hk.reidx ru).reidx rhx) ((hL.reidx ru).reidx rhx)))) ?_);intro w;let hx:=ahx w;exact integral_one.smul hx
lemma ht_scalar (x):z.ht (z.scalar x)≤NF.home x/z.n:=by
  have l:=z.finite
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zd (x) (NF.rep_K hk) fun ru au hu=>zp (l.out) (rep_finite (hL.reidx ru)) fun rl al=>zb (zf (ple (pd (NF.rep_ht ((hk.reidx ru).reidx rl) ((hL.reidx ru).reidx rl) ((hL.reidx ru).reidx rl) (NF.rep_matrixSMul ((hk.reidx ru).reidx rl) ((hL.reidx ru).reidx rl) ((hL.reidx ru).reidx rl) (hu.reidx rl) (NF.rep_matrixOne ((hk.reidx ru).reidx rl) ((hL.reidx ru).reidx rl)))) (phnat (α:=ℝ) ((hn.reidx ru).reidx rl))) (pd (NF.rep_home ((hk.reidx ru).reidx rl) (hu.reidx rl)) (phnat (α:=ℝ) ((hn.reidx ru).reidx rl)))) ?_);intro w;let l:=al w
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (rowHt_smul ..).trans (by rw [rowHt_one,add_zero])
lemma price_scalar_inv {x} (hx:NF.Whole x) (h:x≠0) :
    z.price (z.scalar x⁻¹)≤NF.home x/z.n:=by
  have l:=z.finite
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (z.n) (zs ℕ) fun an hn=>zd (x) (NF.rep_K hk) fun ru au hu=>zp (l.out) (rep_finite (hL.reidx ru)) fun rl al=>zp (hx) (zq (zm (zm zk ((hk.reidx ru).reidx rl)) (hu.reidx rl))) fun rhx ahx=>zp (h) (zn (ze ((hu.reidx rl).reidx rhx) (NF.rep_fieldZero (((hk.reidx ru).reidx rl).reidx rhx)))) fun rh ah=>zb (zf (ple (pd (NF.rep_price ((((hk.reidx ru).reidx rl).reidx rhx).reidx rh) ((((hL.reidx ru).reidx rl).reidx rhx).reidx rh) ((((hL.reidx ru).reidx rl).reidx rhx).reidx rh) (NF.rep_matrixSMul ((((hk.reidx ru).reidx rl).reidx rhx).reidx rh) ((((hL.reidx ru).reidx rl).reidx rhx).reidx rh) ((((hL.reidx ru).reidx rl).reidx rhx).reidx rh) (NF.rep_fieldInv ((((hk.reidx ru).reidx rl).reidx rhx).reidx rh) (((hu.reidx rl).reidx rhx).reidx rh)) (NF.rep_matrixOne ((((hk.reidx ru).reidx rl).reidx rhx).reidx rh) ((((hL.reidx ru).reidx rl).reidx rhx).reidx rh)))) (phnat (α:=ℝ) ((((hn.reidx ru).reidx rl).reidx rhx).reidx rh))) (pd (NF.rep_home ((((hk.reidx ru).reidx rl).reidx rhx).reidx rh) (((hu.reidx rl).reidx rhx).reidx rh)) (phnat (α:=ℝ) ((((hn.reidx ru).reidx rl).reidx rhx).reidx rh)))) ?_);intro w;let l:=(fun u=>(fun u=>al (rhx u)) (rh u)) w;let hx:=(fun u=>ahx (rh u)) w;let h:=ah w
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Clear.rowPrice_le ⟨h,hx, ?_,le_rfl, ?_⟩
  · rw [smul_smul,mul_inv_cancel₀ h,one_smul];exact integral_one
  · rw [smul_smul,mul_inv_cancel₀ h,one_smul,rowHt_one]
    exact house_nonneg _
def natMat (n:(fixed ℕ)):=z.scalar (z.k.nn n)
lemma ok_natMat (n):z.OK (z.natMat n):=by
  apply ok_scalar;refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (n) (zs ℕ) fun ax hx=>zb (zf (zq (zm (zm zk hk) (NF.rep_nn hk hx))) ?_);intro w;exact isIntegral_natCast _
def logSize (n:(fixed ℕ)):(fixed ℝ):=hlog n/z.n
lemma home_nn (n):NF.home (z.k.nn n)/z.n≤z.logSize n:=by
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (n) (zs ℕ) fun ax hx=>zx (z.n) (zs ℕ) fun an hn=>zb (zf (ple (pd (NF.rep_home hk (NF.rep_nn hk hx)) (phnat (α:=ℝ) hn)) (pd (Lift.rep_map Real.log (phnat (α:=ℝ) hx)) (phnat (α:=ℝ) hn))) ?_);intro w;generalize ax w=n
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h,house_zero]
  rw [house_le]
  have h₁:1≤(n:ℝ):=by exact_mod_cast h
  exact ⟨Real.log_nonneg h₁,fun σ=>by rw [Real.exp_log (by positivity),map_natCast,
    Complex.norm_natCast]⟩
lemma ht_natMat (n):z.ht (z.natMat n)≤z.logSize n :=
  (z.ht_scalar _).trans (z.home_nn n)
lemma price_natMat (n):z.price (z.natMat n)≤z.logSize n :=
  (z.price_le (z.ok_natMat n)).trans (z.ht_natMat n)
lemma powMat_ofNat (p) (e:(fixed ℕ)):z.powMat p e=z.natMat (p.nat^e):=by
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (p) (zs Nat.Primes) fun ap hp=>zx (e) (zs ℕ) fun au hu=>zb (zf (ze (NF.rep_matrixSMul hk hL hL (by exact zr (zm (zm (zm zk hk) hp) (phnat (α:=ℤ) hu))) (NF.rep_matrixOne hk hL)) (NF.rep_matrixSMul hk hL hL (NF.rep_nn hk (ppow (Lift.rep_map (fun x:Nat.Primes=>x.val) hp) hu)) (NF.rep_matrixOne hk hL))) ?_);intro w;simp
lemma ok_powMat (p) (e:(fixed ℕ)):z.OK (z.powMat p e):=by
  rw [powMat_ofNat];exact z.ok_natMat _
lemma logSize_power (p:HPrime) (e:(fixed ℕ)) :
    z.logSize (p.nat^e)=z.fare p e:=by
  refine zc fun _=>zx (z.n) (zs ℕ) fun an hn=>zx (p) (zs Nat.Primes) fun ap hp=>zx (e) (zs ℕ) fun au hu=>zb (zf (ze (pd (Lift.rep_map Real.log (phnat (α:=ℝ) (ppow (Lift.rep_map (fun x:Nat.Primes=>x.val) hp) hu))) (phnat (α:=ℝ) hn)) (pd (pm (phint (α:=ℝ) (phnat (α:=ℤ) hu)) (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun x:Nat.Primes=>x.val) hp)))) (phnat (α:=ℝ) hn))) ?_);intro w;rw [Nat.cast_pow,Real.log_pow,Int.cast_natCast]
lemma ht_powMat (p) (e:(fixed ℕ)) :
    z.ht (z.powMat p e)≤z.fare p e:=by
  rw [powMat_ofNat, ← logSize_power]
  exact z.ht_natMat _
lemma fare_add (p e e'):z.fare p (e+e')=z.fare p e+z.fare p e':=by
  refine zc fun _=>zx (z.n) (zs ℕ) fun an hn=>zx (p) (zs Nat.Primes) fun ap hp=>zx (e) (zs ℤ) fun au hu=>zx (e') (zs ℤ) fun av hv=>zb (zf (ze (pd (pm (phint (α:=ℝ) (pa hu hv)) (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun x:Nat.Primes=>x.val) hp)))) (phnat (α:=ℝ) hn)) (pa (pd (pm (phint (α:=ℝ) hu) (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun x:Nat.Primes=>x.val) hp)))) (phnat (α:=ℝ) hn)) (pd (pm (phint (α:=ℝ) hv) (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun x:Nat.Primes=>x.val) hp)))) (phnat (α:=ℝ) hn)))) ?_);intro w;simp [add_mul,add_div]
lemma powMat_add (p e e'):z.powMat p (e+e')=z.powMat p e*z.powMat p e':=by
  have l:=z.finite
  refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (p) (zs Nat.Primes) fun ap hp=>zx (e) (zs ℤ) fun au hu=>zx (e') (zs ℤ) fun av hv=>zp (l.out) (rep_finite hL) fun rl al=>zb (zf (ze (NF.rep_matrixSMul (hk.reidx rl) (hL.reidx rl) (hL.reidx rl) (by exact zr (zm (zm (zm zk (hk.reidx rl)) (hp.reidx rl)) (pa (hu.reidx rl) (hv.reidx rl)))) (NF.rep_matrixOne (hk.reidx rl) (hL.reidx rl))) (NF.rep_mmul (hk.reidx rl) (hL.reidx rl) (hL.reidx rl) (hL.reidx rl) (NF.rep_matrixSMul (hk.reidx rl) (hL.reidx rl) (hL.reidx rl) (by exact zr (zm (zm (zm zk (hk.reidx rl)) (hp.reidx rl)) (hu.reidx rl))) (NF.rep_matrixOne (hk.reidx rl) (hL.reidx rl))) (NF.rep_matrixSMul (hk.reidx rl) (hL.reidx rl) (hL.reidx rl) (by exact zr (zm (zm (zm zk (hk.reidx rl)) (hp.reidx rl)) (hv.reidx rl))) (NF.rep_matrixOne (hk.reidx rl) (hL.reidx rl))) l.out al)) ?_);intro w;let l:=al w;let p:=(fun u=>ap (rl u)) w
  let := @Fintype.ofFinite _ l
  rw [zpow_add₀ (Nat.cast_ne_zero.mpr p.2.ne_zero),smul_mul_assoc,Matrix.one_mul,smul_smul]
@[simp] theorem powMat_zero (p):z.powMat p 0=1:=by refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (p) (zs Nat.Primes) fun ap hp=>zb (zf (ze (NF.rep_matrixSMul hk hL hL (by exact zr (zm (zm (zm zk hk) hp) (zs (0:ℤ)))) (NF.rep_matrixOne hk hL)) (NF.rep_matrixOne hk hL)) ?_);intro w;simp
lemma price_powMat (p e) :
    z.price (z.powMat p e) ≤ |z.fare p e| := by
  have d:(∃ i:(fixed ℕ),e=i)∨(∃ i:(fixed ℕ),e = -(i:(fixed ℤ))):=by
    refine zc fun _=>zx e (zs ℤ) fun u hu=>zb (zf (zo (zw (q:=fun i (v:ℕ)=>u i=(v:ℤ)) (zs ℕ) (fun _ r _ h=>ze (hu.reidx r) (phnat (α:=ℤ) h))) (zw (q:=fun i (v:ℕ)=>u i = -(v:ℤ)) (zs ℕ) (fun _ r _ h=>ze (hu.reidx r) (pn (phnat (α:=ℤ) h))))) ?_);intro w;generalize u w=e
    cases e with
    | ofNat i=>exact .inl ⟨i,rfl⟩
    | negSucc i=>exact .inr ⟨i+1,rfl⟩
  rcases d with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (z.price_le (z.ok_powMat p i)).trans ((z.ht_powMat p i).trans (le_abs_self _))
  · rw [show z.fare p (-i) = -z.fare p i by refine zc fun _=>zx (z.n) (zs ℕ) fun an hn=>zx (p) (zs Nat.Primes) fun ap hp=>zx (i) (zs ℕ) fun au hu=>zb (zf (ze (pd (pm (phint (α:=ℝ) (pn (phnat (α:=ℤ) hu))) (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun x:Nat.Primes=>x.val) hp)))) (phnat (α:=ℝ) hn)) (pn (pd (pm (phint (α:=ℝ) (phnat (α:=ℤ) hu)) (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun x:Nat.Primes=>x.val) hp)))) (phnat (α:=ℝ) hn)))) ?_);intro w;simp [neg_div],abs_neg,
        show z.powMat p (-i)=z.scalar (z.k.nn (p.nat^i))⁻¹ by refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (z.L) (zs Type) fun aL hL=>zx (p) (zs Nat.Primes) fun ap hp=>zx (i) (zs ℕ) fun au hu=>zb (zf (ze (NF.rep_matrixSMul hk hL hL (by exact zr (zm (zm (zm zk hk) hp) (pn (phnat (α:=ℤ) hu)))) (NF.rep_matrixOne hk hL)) (NF.rep_matrixSMul hk hL hL (NF.rep_fieldInv hk (NF.rep_nn hk (ppow (Lift.rep_map (fun x:Nat.Primes=>x.val) hp) hu))) (NF.rep_matrixOne hk hL))) ?_);intro w;simp]
    refine (z.price_scalar_inv ?_ ?_).trans ((z.home_nn _).trans ?_)
    · refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (p) (zs Nat.Primes) fun ap hp=>zx (i) (zs ℕ) fun au hu=>zb (zf (zq (zm (zm zk hk) (NF.rep_nn hk (ppow (Lift.rep_map (fun x:Nat.Primes=>x.val) hp) hu)))) ?_);intro w;exact isIntegral_natCast _
    · refine zc fun _=>zx (z.k) (zs StationField) fun ak hk=>zx (p) (zs Nat.Primes) fun ap hp=>zx (i) (zs ℕ) fun au hu=>zb (zf (zn (ze (NF.rep_nn hk (ppow (Lift.rep_map (fun x:Nat.Primes=>x.val) hp) hu)) (NF.rep_fieldZero hk))) ?_);intro w;let p:=ap w;let i:=au w;exact_mod_cast pow_ne_zero i p.2.ne_zero
    · rw [logSize_power];exact le_abs_self _
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
namespace Params
variable (z:Params)
abbrev vertical (p:HPrime) (A:z.mat):z.localMat p :=
  z.atPrime p (z.vert A)
end Params
namespace Plates
variable {plain:Bool} (z:Plates plain)
abbrev FliesB (s:Slot) (p:HPrime) (m n:Mode) (A:z.branch) :=
  z.Flies s p m n (z.atPrime p A)
abbrev FliesV (s:Slot) (p:HPrime) (m n:Mode) (A:z.mat) :=
  z.Flies s p m n (z.vertical p A)
abbrev Sub (s:Slot) (p:HPrime) (m n:Mode) :=
  z.Flies s p m n 1
abbrev ver (s:Slot) (A:z.mat):=z.br s (z.vert A)
abbrev brY (s:Slot) (p:HPrime) (m n:Mode) (A:z.branch) :=
  z.fly s p m n (z.atPrime p A)
abbrev verY (s:Slot) (p:HPrime) (m n:Mode) (A:z.mat) :=
  z.fly s p m n (z.vertical p A)
abbrev changeY (s:Slot) (p:HPrime) (m n:Mode) :=
  z.fly s p m n 1
def loOn (s t S:Slot) (p:HPrime) :=
  (z.lo s t p).comp (z.resY S s p .canon)
def hiOn (s t T:Slot) (p:HPrime) :=
  (z.hi s t p).comp (z.resY T t p .canon)
set_option maxHeartbeats 1600000 in
lemma legal_ver:Legal z.ver:=by unfold ver;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (legal_br z w5) (w4.reindex w6)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) w8))))))))
set_option maxHeartbeats 1600000 in
lemma legal_verY:Legal z.verY:=by unfold verY;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_fly z w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) (w16.reindex w18)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w17) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w17) (legal_auto _ w17)) (((w8.reindex w10).reindex w14).reindex w18)))) (legal_auto _ w17)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w17) w20))))))))))))))))
lemma legal_changeY:Legal z.changeY:=by
  refine legal_fun fun _ _ hs=>plot_fun fun _ r _ hp =>
    plot_fun fun _ u _ hm=>plot_fun fun P v _ hn => ?_
  exact ((((z.legal_verY.map (((hs.reindex r).reindex u).reindex v)).app
    ((hp.reindex u).reindex v)).app (hm.reindex v)).app hn).app (legal_auto (1:z.mat) P)
example:Legal z.Flies:=by exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun w17 w18 _ w20=>(Transfer.Prog.plot_readProp _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18)) (w16.reindex w18)) w20)))))))))))))
example:Legal (fun (s:Slot) (t:Slot) (p:HPrime) (x:(fixed ℝ)) =>
    ((z.lo s t p).comp (z.ey s p x)).range.dim):=by exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Obj.Sub.legal_dim w13) (Plot.app (Plot.app (Plot.app (legal_Lens z w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (Hom.legal_range w13) (Plot.app (Plot.app (Sheets.legal_Vy _ w13) w16) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (legal_Lens z w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp w13) (Plot.app (Plot.app (Sheets.legal_Vy _ w13) w16) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (legal_Y z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) (legal_auto _ w13))) (Plot.app (Plot.app (Plot.app (legal_Lens z w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (legal_lo z w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (legal_ey z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) w16)))))))))))))
end Plates
namespace Params
variable (z:Params)
def Pairing (s t:Slot) (p:HPrime) (k:(fixed ℕ)):Prop :=
  z.Live s∧z.Live t∧z.Has p∧0<k ∧
    t.a=(p.num^k)*s.a∧t.b=(p.num^k)*s.b
namespace Pairing
variable {z} {s t:Slot} {p:HPrime} {k:(fixed ℕ)}
lemma low (h:z.Pairing s t p k):z.Live s:=h.1
lemma high (h:z.Pairing s t p k):z.Live t:=h.2.1
lemma has (h:z.Pairing s t p k):z.Has p:=h.2.2.1
lemma pos (h:z.Pairing s t p k):0<k:=h.2.2.2.1
lemma left (h:z.Pairing s t p k):t.a=(p.num^k)*s.a:=h.2.2.2.2.1
lemma right (h:z.Pairing s t p k):t.b=(p.num^k)*s.b:=h.2.2.2.2.2
end Pairing
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
class ColdPage (z:Plates plain):Prop where
  ev_self {s}:z.Live s→z.ev s s.mu=Hom.id (z.X s)
  ev_pi_dim_mass {x} {I:NSA.Obj.{0}} [z.G.Small I] {s:I→Slot} :
    z.Width x→Legal s→(∀ i,z.Live (s i))→(∀ i j,i≠j→(s i).Apart (s j)) →
    (Hom.pi (fun i=>z.ev (s i) x)).range.dim =
      z.unit*min (z.G.res x) (Scale.sum (fun i=>z.G.res (s i).mu))
  br_one {s}:z.Live s→z.br s 1=Hom.id _
  br_add {s A B}:z.Live s→z.CheapB A→z.CheapB B →
    z.br s (A+B)=z.br s A+z.br s B
  br_mul {s A B}:z.Live s→z.CheapB A→z.CheapB B →
    z.br s (A*B)=(z.br s A).comp (z.br s B)
  br_full {s A}:z.Live s→z.CheapB A→(∀ σ,z.Full (A σ)) →
    (z.br s A).Bijective
  ev_vx {s x y A}:z.Live s→z.Pass x y A →
    (z.ev s y).comp (z.vx x y A)=(z.ver s A).comp (z.ev s x)
  res_ev {s t x}:z.Live s→t ≤ s→z.Width x →
    (z.res s t).comp (z.ev s x)=z.ev t x
  res_br {s t A}:z.Live s→t ≤ s→z.CheapB A →
    (z.res s t).comp (z.br s A)=(z.br t A).comp (z.res s t)
  rad_on {s}:z.Live s→(z.rad s).On s.a s.b
  rad_rank_mass {s l r} :
    z.Live s→s.Cell l r→((z.rad s).slice l r).rank=z.unit*z.G.res (s.muOn l r)
  res_rad {s t}:z.Live s→t ≤ s → ∀ a,
    (z.res s t).comp (z.rad s a)=(z.rad t a).comp (z.res s t)
  rad_br {s A}:z.Live s→z.CheapB A → ∀ a,
    (z.rad s a).comp (z.br s A)=(z.br s A).comp (z.rad s a)
namespace Plates
export ColdPage (ev_self ev_pi_dim_mass br_one br_add br_mul br_full ev_vx res_ev res_br rad_on
  rad_rank_mass res_rad rad_br)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
namespace Plates
variable (z:Plates plain)
abbrev powY (s:Slot) (p:HPrime) (m:Mode) (e:(fixed ℕ)) :=
  z.verY s p m m (z.powMat p e)
private lemma plotPrimeNat {P:Probe} {p:P→HPrime} {e:P→fixed ℕ}
    (hp:Plot p) (he:Plot e) :
    Plot (fun i=>z.k.primePow (p i) (e i)):=by
  have hi:Plot (fun i=>((e i:fixed ℕ):fixed ℤ)) :=
    NSA.Lift.plot_map (fun n:ℕ=>(n:ℤ)) he
  exact plot_read ((_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×ℤ)
      (fun ρ=>ρ.1.1.2.K) (fun ρ=>(ρ.1.2.val:ρ.1.1.2.K)^ρ.2)
      (plot_push _ (fun _=>ℤ) (plot_push _ (fun _=>Nat.Primes)
        (plot_push PUnit.{1} (fun _=>StationField) (legal_auto Prog.empty P)
          (legal_auto z.k P)) hp) hi)
private lemma plotScalar {P:Probe} {c:P→z.k.K} (hc:Plot c) :
    Plot (fun i=>z.scalar (c i)):=by
  change Plot (fun i=>NF.matrixSMul (k:=z.k) (I:=z.L) (J:=z.L) (c i) (1:z.mat))
  unfold NF.matrixSMul
  refine plot_read _ _ _ ?_
  refine plot_push _ _ ?_ (legal_auto (1:z.mat) P)
  refine plot_push _ _ ?_ hc
  refine plot_push _ _ ?_ (legal_auto z.L P)
  refine plot_push _ _ ?_ (legal_auto z.L P)
  exact plot_push _ _ (legal_auto Prog.empty P) (legal_auto z.k P)
lemma legal_powY:Legal z.powY:=by
  refine legal_fun fun _ _ hs=>plot_fun fun _ r p hp =>
    plot_fun fun _ u _ hm=>plot_fun fun P v e he => ?_
  have hp':=(hp.reindex u).reindex v
  have hmat:Plot (fun i=>z.powMat (p (u (v i))) (e i)) :=
    z.plotScalar (z.plotPrimeNat hp' he)
  exact ((((z.legal_verY.map (((hs.reindex r).reindex u).reindex v)).app hp').app
    (hm.reindex v)).app (hm.reindex v)).app hmat
end Plates
namespace Params
variable (z:Params)
open Classical in
def mask {p:HPrime} (f:IPred (z.k.fin p)):z.localMat p :=
  Prog.read ((ρ:(_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×Type) ×
      (FinEmb ρ.1.1.2.K ρ.1.2→Prop))
    (fun ρ=>FinEmb ρ.1.1.1.2.K ρ.1.1.2→Gal(ρ.1.1.1.2.K/ℚ) →
      Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)
    (fun ρ v=>if ρ.2 v then 1 else 0)
    (push _ (fun ρ=>FinEmb ρ.1.1.2.K ρ.1.2→Prop) _
      (push _ (fun _=>Type) _ (push _ (fun _=>Nat.Primes) _
        (push _ (fun _=>StationField) _ Prog.empty z.k) p) z.L) f)
    (z.localMat p) (by
      exact zc fun _=>zx z.k (zs StationField) fun _ hk=>zx p (zs Nat.Primes) fun _ hp =>
        zd f (rep_arr (NF.rep_fin hk hp) (zs Prop)) fun r _ hf =>
          zx z.L (zs Type) fun _ hL=>zb (zg
            (zm (zm (zm (zm zk (hk.reidx r)) (hp.reidx r)) hL) hf)
            (rep_arr (NF.rep_fin (hk.reidx r) (hp.reidx r))
              (rep_arr (NF.rep_Gal (hk.reidx r)) (NF.rep_mat (hk.reidx r) hL hL)))))
end Params
namespace Mode
open Classical
def flag (m:Mode):(fixed ℝ):=if m.IsRatio then 0 else 1
end Mode
class HotPage (z:Plates plain):Prop where
  free_Y_mass {s p m} :
    z.Live s→z.Has p→z.Valid m→(z.Y s p m).Free z.B (z.unit*z.G.res s.mu)
  resY_self {s p m} :
    z.Live s→z.Has p→z.Valid m→z.resY s s p m=Hom.id _
  resY_comp {s t p m u} :
    z.Live s→t ≤ s→z.Has p→z.Valid m→u≤t →
    (z.resY t u p m).comp (z.resY s t p m)=z.resY s u p m
  resY_surj_canon {s t p} :
    z.Live s→t ≤ s→z.Has p→(z.resY s t p .canon).Surjective
  resY_surj_thick {s t p m} :
    z.Live s→t ≤ s→z.Has p→z.Valid m→t.t=s.t→(z.resY s t p m).Surjective
  resY_ey {s t p x} :
    z.Live s→t ≤ s→z.Has p→z.Width x →
    (z.resY s t p .canon).comp (z.ey s p x)=z.ey t p x
  radY_on {s p m} :
    z.Live s→z.Has p→z.Valid m→(z.radY s p m).On s.a s.b
  resY_radY {s t p m} :
    z.Live s→t ≤ s→z.Has p→z.Valid m → ∀ a,
    (z.resY s t p m).comp (z.radY s p m a) =
      (z.radY t p m a).comp (z.resY s t p m)
  radY_rank_mass {s p m a b} :
    z.Live s→z.Has p→z.Valid m→s.Cell a b →
    ((z.radY s p m).slice a b).range.dim=z.B*(z.unit*z.G.res (s.muOn a b))
  ey_surj {s p x} :
    z.Live s→z.Has p→z.Width x→((AlmostLE z.sharp.v (s.t*p.log) x))→(z.ey s p x).Surjective
  ey_vy {s p x y A} :
    z.Live s→z.Has p→z.Pass x y A →
    (z.ey s p y).comp (z.vy p x y A)=(z.verY s p .canon .canon A).comp (z.ey s p x)
  fly_one {s p m} :
    z.Live s→z.Has p→z.Valid m→z.fly s p m m 1=Hom.id _
  fly_add {s p m n A B} :
    z.Live s→z.Has p→z.Valid m→z.Valid n →
    z.Flies s p m n A→z.Flies s p m n B →
    z.fly s p m n (A+B)=z.fly s p m n A+z.fly s p m n B
  fly_mul {s p m n o A B} :
    z.Live s→z.Has p→z.Valid m→z.Valid n→z.Valid o →
    z.Flies s p n o A→z.Flies s p m n B →
    z.fly s p m o (A*B)=(z.fly s p n o A).comp (z.fly s p m n B)
  resY_fly {s t p m n A} :
    z.Live s→t ≤ s→z.Has p→z.Valid m→z.Valid n→z.Flies s p m n A →
    (z.resY s t p n).comp (z.fly s p m n A)=(z.fly t p m n A).comp (z.resY s t p m)
  radY_fly {s p m n A} :
    z.Live s→z.Has p→z.Valid m→z.Valid n→z.Flies s p m n A → ∀ a,
    (z.radY s p n a).comp (z.fly s p m n A)=(z.fly s p m n A).comp (z.radY s p m a)
  fly_mask_le {s p m} :
    z.Live s→z.Has p→z.Valid m → ∀ U f,(z.fly s p m m (z.mask f)).image U≤U
  Y_off {s}:¬ z.Live s → ∀ p m,z.Y s p m=z.Vy s.mu p
  powY_range_le {s p m e h} :
    z.Live s→z.Has p→z.Valid m →
    z.G.Mod h →
    ((AlmostLE z.sharp.v (h*s.b) (z.fare p (e:(fixed ℕ)) - s.t*p.log*m.flag))) →
    (z.powY s p m e).range≤(z.Y s p m).rollIm (z.G.res h)
  le_powY_range {s p m e h} :
    z.Live s→z.Has p→z.Valid m →
    z.G.Mod h →
    ((AlmostLE z.sharp.v (z.fare p (e:(fixed ℕ))+s.t*p.log*m.flag) (h*s.a))) →
    (z.Y s p m).rollIm (z.G.res h)≤(z.powY s p m e).range
  cost_canon {s p} :
    z.Live s→z.Has p→z.cost s p .canon=0
  cost_twist_mass {s p m e} :
    z.Live s→z.Has p→z.Valid m→z.d.Mod (z.load e) →
    z.cost s p (m.twist e)=z.cost s p m - (z.unit*z.G.res (z.fare p e*s.nu))
  dim_changeY_mass {s p m n} :
    z.Live s→z.Has p→z.Valid m→z.Valid n→z.Sub s p m n →
    (z.changeY s p m n).range.dim =
      z.B*(z.unit*z.G.res s.mu) - (z.cost s p n - z.cost s p m)
namespace Plates
export HotPage (free_Y_mass resY_self resY_comp resY_surj_canon resY_surj_thick resY_ey radY_on
  resY_radY radY_rank_mass ey_surj ey_vy fly_one fly_add fly_mul resY_fly radY_fly fly_mask_le
  Y_off powY_range_le le_powY_range cost_canon cost_twist_mass dim_changeY_mass)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
class DigitPage (z:Plates plain):Prop where
  cut_vy {p x y} :
    z.Has p→z.Width x→z.Width y→((AlmostLE z.sharp.v x y)) →
    (z.cut p y x).comp (z.vy p x y 1)=Hom.id _
  cut_comp {p x y w} :
    z.Has p→z.Width x→z.Width y→z.Width w →
    ((AlmostLE z.sharp.v x y))→((AlmostLE z.sharp.v y w)) →
    (z.cut p y x).comp (z.cut p w y)=z.cut p w x
  arc_on {p x a} :
    z.Has p→z.Width x→0<a →
    (z.arc p x a).On a (a*p.num)
  arc_step {p x a b c} :
    z.Has p→z.Width x→0<a→a≤b→b≤c→c≤a*p.num →
    (z.arc p x a).slice b c=z.arc p x b c
  arc_shift {p x a} :
    z.Has p→z.Width x→0<a → ∀ b (k:(fixed ℤ)),
    z.arc p x (a*p.num^k) (b*p.num^k)=z.arc p x a b
  arc_free_mass {p x a b} :
    z.Has p→z.Width x→0<a→a≤b→b≤a*p.num →
    (z.arc p x a b).range.Free z.B ((z.unit*z.G.res (x*(hlog (b/a)/p.log))))
  cut_arc {p x y a} :
    z.Has p→z.Width x→z.Width y→((AlmostLE z.sharp.v x y))→0<a → ∀ b,
    (z.cut p y x).comp (z.arc p y a b)=(z.arc p x a b).comp (z.cut p y x)
  arc_vy {p x A a} :
    z.Has p→z.Pass x x A→0<a → ∀ b,
    (z.arc p x a b).comp (z.vy p x x A)=(z.vy p x x A).comp (z.arc p x a b)
  arc_shift_vy {p x y e a} :
    z.Has p→z.Width x→z.Width y→((AlmostEq z.sharp.v (x+z.fare p (e:(fixed ℕ))) y)) →
    0<a → ∀ b,
    (z.arc p y a b).comp (z.vy p x y (z.powMat p e)) =
      (z.vy p x y (z.powMat p e)).comp (z.arc p x a b)
  cut_shift_zero {p x y e b} :
    z.Has p→z.Width x→z.Width y →
    ((AlmostLE z.sharp.v (x+z.fare p (e:(fixed ℕ))) y))→z.Width b→((AlmostLE z.sharp.v b (z.fare p e))) →
    (z.cut p y b).comp (z.vy p x y (z.powMat p e))=0
  ey_arc_surj {s p x} :
    z.Live s→z.Has p→z.Width x→(s.t*p.log=x) →
    ((z.ey s p x).comp (z.arc p x s.a s.b)).Surjective
  ey_prefix_eq {s p x b e h} :
    z.Live s→z.Has p→z.Width x →
    z.Width b→((AlmostLE z.sharp.v b x))→((AlmostEq z.sharp.v b (z.fare p (e:(fixed ℕ))))) →
    z.G.Mod h→((AlmostLE z.sharp.v (b+h*s.b) (s.t*p.log))) →
    (z.ey s p x).preimage
      ((z.powY s p .canon e).range⊔(z.Y s p .canon).rollIm (z.G.res h)) =
      ((z.arc p b s.a s.b).comp (z.cut p x b)).preimage
        ((z.Vy b p).rollIm (z.G.res h))
  prefix_le_ey {s p x b h} :
    z.Live s→z.Has p→z.Width x →
    z.Width b→((AlmostLE z.sharp.v b x)) →
    z.G.Mod h→((AlmostLE z.sharp.v (s.t*p.log+h*s.b) b)) →
    ((z.arc p b s.a s.b).comp (z.cut p x b)).preimage
      ((z.Vy b p).rollIm (z.G.res h)) ≤
      (z.ey s p x).preimage ((z.Y s p .canon).rollIm (z.G.res h))
namespace Plates
export DigitPage (cut_vy cut_comp arc_on arc_step arc_shift arc_free_mass cut_arc arc_vy
  arc_shift_vy cut_shift_zero ey_arc_surj ey_prefix_eq prefix_le_ey)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
namespace Params
variable (z:Params)
def Coherent {p:HPrime} (A:z.localMat p):Prop :=
  (readProp ((ρ:(_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×Type)×(FinEmb ρ.1.1.2.K ρ.1.2→Gal(ρ.1.1.2.K/ℚ)→Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ=>∀ (v:FinEmb ρ.1.1.1.2.K ρ.1.1.2) (g:Gal(ρ.1.1.1.2.K/ℚ)) (σ:Gal(ρ.1.1.1.2.K/ℚ)),IsInertia v g→ρ.2 v (g*σ)=ρ.2 v σ) (push _ (fun ρ=>FinEmb ρ.1.1.2.K ρ.1.2→Gal(ρ.1.1.2.K/ℚ)→Matrix ρ.2 ρ.2 ρ.1.1.2.K) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Nat.Primes) _ (push _ (fun ρ=>StationField) _ Prog.empty (z.toAmbient.1)) (p)) (z.toSettings.12)) (A)))
def sepBill (s:Slot) (p:HPrime):(fixed ℕ) :=
  2*s.m z.n*(Prog.read ((_:(_:PUnit.{1})×StationField)×Nat.Primes) (fun ρ=>ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2/Real.log ↑↑ρ.2⌉₊) (push _ (fun ρ=>Nat.Primes) _ (push _ (fun ρ=>StationField) _ Prog.empty (z.toAmbient.1)) (p)) _ (zc (fun w0=>(zx (z.toAmbient.1) (zs (StationField)) (fun w1 w2=>(zx (p) (zs (Nat.Primes)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (ℕ)))))))))))
def ratioBill (s:Slot):(fixed ℕ):=s.m z.n
end Params
class FlightPage (z:Plates plain):Prop where
  flies_zero (s p m n):z.Flies s p m n 0
  flies_add {s p m n A B} :
    z.Flies s p m n A→z.Flies s p m n B→z.Flies s p m n (A+B)
  flies_neg {s p m n A} :
    z.Flies s p m n A→z.Flies s p m n (-A)
  flies_mul {s p m n o A B} :
    z.Flies s p n o A→z.Flies s p m n B→z.Flies s p m o (A*B)
  flies_res {s t p m n A} :
    z.Live s→t ≤ s→z.Flies s p m n A→z.Flies t p m n A
  flies_ok {s p m n A} :
    z.Flies s p m n A→z.OkLocal (z.vertical p (z.powMat p (m.shift-n.shift))*A)
  flies_sep {p:HPrime} {m n:Mode} {A:z.localMat p} :
    z.OkLocal A→m.shape≤n.shape→n.IsSep→n.shift ≤ m.shift →
      ∀ s,z.Flies s p m n A
  flies_coherent {p:HPrime} {m n:Mode} {A:z.localMat p} :
    z.OkLocal A→z.Coherent A→m.shape≤n.shape→n.shift ≤ m.shift →
      ∀ s,z.Flies s p m n A
  flies_twist (s p m e):z.FliesV s p m (m.twist e) (z.powMat p e)
  sub_shape {m n:Mode} :
    m.shape≤n.shape→n.shift ≤ m.shift → ∀ s p,z.Sub s p m n
  sub_sep (s p) :
    z.Sub s p (Mode.sep.twist (z.sepBill s p)) .canon
  sub_ratio (s p) :
    z.Sub s p (Mode.ratio.twist (z.ratioBill s)) .sep
namespace Plates
export FlightPage (flies_zero flies_add flies_neg flies_mul flies_res flies_ok flies_sep
  flies_coherent flies_twist sub_shape sub_sep sub_ratio)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
class LensPage (z:Plates plain):Prop where
  lo_surj {s t p k} :
    z.Pairing s t p k→(z.lo s t p).Surjective
  hi_surj {s t p k} :
    z.Pairing s t p k→(z.hi s t p).Surjective
  dim_Lens_mass {s t p k} :
    z.Pairing s t p k→(z.Lens s t p).dim=(z.unit*z.G.res (s.t*t.nu*p.log))
  lo_ey {s t p k x} :
    z.Pairing s t p k→z.Width x →
    (z.lo s t p).comp (z.ey s p x)=(z.hi s t p).comp (z.ey t p x)
  ey_joint {s t p k x} :
    z.Pairing s t p k→z.Width x →
    ((s.t+t.t)*p.log=x) →
    ((z.ey s p x).pair (z.ey t p x)).image (z.arc p x s.a s.b).range =
      ((z.lo s t p).copair (-(z.hi s t p))).ker
  le_lo_ker {s t p k} :
    z.Pairing s t p k →
    (z.Y s p .canon).rollIm (z.G.res ((t.t+s.t)*p.log/t.a)) ≤
      (z.lo s t p).ker
  lo_ker_le {s t p k} :
    z.Pairing s t p k →
    (z.lo s t p).ker≤(z.Y s p .canon).rollIm (z.G.res ((t.t - s.t)*p.log/t.b))
  le_hi_ker {s t p k e} :
    z.Pairing s t p k →
    ((AlmostLE z.sharp.v ((s.t+t.t/(p.num^k))*p.log) (z.fare p (e:(fixed ℕ))))) →
    (z.powY t p .canon e).range≤(z.hi s t p).ker
  hi_ker_le {s t p k e} :
    z.Pairing s t p k →
    ((AlmostLE z.sharp.v (z.fare p (e:(fixed ℕ))) ((s.t - t.t/(p.num^k))*p.log))) →
    (z.hi s t p).ker≤(z.powY t p .canon e).range
  lo_ker_layer {s t p k w} :
    z.Pairing s t p k →
    w ≤ s→w.I=s.I →
    (z.lo s t p).ker⊓(z.resY s w p .canon).ker ≤
      (z.Y s p .canon).rollIm (z.G.res ((t.t - (s.t - w.t))*p.log/t.b))
  focus_comm {s t p k r u} :
    z.Pairing s t p k →
    r ≤ s→u≤t→z.Pairing r u p k →
    (z.focus s t r u p).comp (z.lo s t p)=(z.lo r u p).comp (z.resY s r p .canon) ∧
    (z.focus s t r u p).comp (z.hi s t p)=(z.hi r u p).comp (z.resY t u p .canon)
  beam_comm {s t p k A B} :
    z.Pairing s t p k →
    z.OkLocal A→z.OkLocal B→z.Coherent A→z.Coherent B →
    (∀ v σ,A v σ=B v (z.k.asHigh v k σ)) →
    (z.beam s t p A B).comp (z.lo s t p) =
      (z.lo s t p).comp (z.fly s p .canon .canon A) ∧
    (z.beam s t p A B).comp (z.hi s t p) =
      (z.hi s t p).comp (z.fly t p .canon .canon B)
namespace Plates
export LensPage (lo_surj hi_surj dim_Lens_mass lo_ey ey_joint le_lo_ker lo_ker_le le_hi_ker
  hi_ker_le lo_ker_layer focus_comm beam_comm)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
namespace Params
open Classical
variable (z:Params)
def Seat (q:(fixed ℕ)):=z.d.Mod (z.load q)
def unwind (p:HPrime) (q:(fixed ℕ)) (m:Mode) :=
  if p=z.q then m.twist (-(q:(fixed ℤ))) else m
end Params
def Mounts {G:Scale} {kx:Sig G} {C:HX G kx} {X X' Y Y':C.Obj} {Z:X.Sub} {Z':X'.Sub}
    (f:(HX.Hom X X')) (g:(HX.Hom Y Y')) (π:(HX.Hom Z.obj Y)) (π':(HX.Hom Z'.obj Y')) :=
  ∃ h:f.image Z≤Z',π'.comp (f.subMap Z Z' h)=g.comp π
open Classical
class TrayPage (z:Plates plain):Prop where
  free_Y₂_mass {s p} :
    z.Live s→z.Has p→(z.Y₂ s p).Free (2*z.B) (z.unit*z.G.res s.mu)
  ey₂_wide {s p x} :
    z.Live s→z.Has p→z.Wide x →
    (z.ey₂ s p x).Surjective ∧
      (z.ey₂ s p x).ker.zone=z.red₂ p (z.ev s x).ker.zone
  roll_le_tray {s p q} :
    z.Live s→z.Has p→z.Seat q → ∀ m,(z.Y₂ s p).rollIm z.B≤z.tray s p q m
  pour_surj {s p q} :
    z.Live s→z.Has p→z.Seat q → ∀ m,(z.pour s p q m).Surjective
  pour_ker {s p q} :
    z.Live s→z.Has p→z.Seat q → ∀ m,(z.pour s p q m).ker=(z.tray s p q m).obj.rollIm z.B
  tray_unwind {s p q} :
    z.Live s→z.Has p→z.Seat q →
    z.tray s p q (z.unwind p q .canon)=(z.Y₂ s p).rollIm (z.B/2)
  tray_dim_mass {s p q m} :
    z.Live s→z.Has p→z.Seat q→z.Valid m →
    (z.tray s p q m).dim=(3*z.B/2)*(z.unit*z.G.res s.mu) +
      z.cost s p m - (if p=z.q then (z.unit*z.G.res (z.fare z.q q*s.nu)) else 0)
  pour_sub {s p q m n} :
    z.Live s→z.Has p→z.Seat q→z.Valid m→z.Valid n→z.Sub s p m n →
    Mounts (Hom.id _) (z.changeY s p m n) (z.pour s p q m) (z.pour s p q n)
  ey₂_vy₂ {s p x y A} :
    z.Live s→z.Has p→z.Pass x y A →
    (z.ey₂ s p y).comp (z.vy₂ p x y A)=(z.ver₂ s p A).comp (z.ey₂ s p x)
  res₂_ey₂ {s t p x} :
    z.Live s→t ≤ s→z.Has p→z.Width x →
    (z.res₂ s t p).comp (z.ey₂ s p x)=z.ey₂ t p x
  pour_res {s t p q m} :
    z.Live s→t ≤ s→z.Has p→z.Seat q→z.Valid m →
    Mounts (z.res₂ s t p) (z.resY s t p m) (z.pour s p q m) (z.pour t p q m)
  pour_ver {s p q m n A} :
    z.Live s→z.Has p→z.Seat q→z.Valid m→z.Valid n →
    z.OK A→z.FliesV s p m n A →
    Mounts (z.ver₂ s p A) (z.verY s p m n A) (z.pour s p q m) (z.pour s p q n)
  pour_ey {s p q x} :
    z.Live s→z.Has p→z.Seat q→z.Width x →
    Mounts ((z.ver₂ s p (z.powMat z.q q)).comp (z.ey₂ s p x)) (z.ey s p x)
      (z.slice x p) (z.pour s p q .canon)
  pour_more {s p q q' m} :
    z.Live s→z.Has p→z.Seat q→z.Seat q'→z.Valid m→q≤q' →
    Mounts (z.ver₂ s p (z.powMat z.q ((q':(fixed ℤ))-(q:(fixed ℤ))))) (Hom.id _)
      (z.pour s p q m) (z.pour s p q' m)
namespace Plates
export TrayPage (free_Y₂_mass ey₂_wide roll_le_tray pour_surj pour_ker tray_unwind tray_dim_mass
  pour_sub ey₂_vy₂ res₂_ey₂ pour_res pour_ver pour_ey pour_more)
end Plates
namespace Plates
variable (z:Plates plain)
def edge (s t:Slot) (p:HPrime) (m:Mode):(z.Y s p m).Sub :=
  (z.pour s p 0 m).image ((z.tray s p 0 m).inc.preimage (z.res₂ s t p).ker)
lemma legal_edge:Legal z.edge:=by unfold edge;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w13) (Plot.app (Plot.app (Obj.Sub.legal_obj w13) (Plot.app (Plot.app (legal_Y₂ z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) (legal_auto _ w13)) w16))) (Plot.app (Plot.app (Plot.app (legal_Y z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) w16)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pour z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) (legal_auto _ w13)) w16)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage w13) (Plot.app (Plot.app (Obj.Sub.legal_obj w13) (Plot.app (Plot.app (legal_Y₂ z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) (legal_auto _ w13)) w16))) (Plot.app (Plot.app (legal_Y₂ z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Obj.Sub.legal_inc w13) (Plot.app (Plot.app (legal_Y₂ z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) (legal_auto _ w13)) w16))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker w13) (Plot.app (Plot.app (legal_Y₂ z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (legal_Y₂ z w13) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (legal_res₂ z w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))))))))))))))
end Plates
class EdgePage (z:Plates plain):Prop where
  fly_edge_cleared {s t p m n A} :
    z.Live s→t ≤ s→z.Has p→z.Valid m→z.Valid n →
    z.Flies s p m n A→z.Flies s p .canon .canon A →
    (z.fly s p m n A).image (z.edge s t p m)≤z.edge s t p n
namespace Plates
export EdgePage (fly_edge_cleared)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
namespace Plates
variable (z:Plates plain)
def MM (s:Slot) (x y:(fixed ℝ)) (A:z.branch):z.C.Zone (Knobs.prod z.w z.w) :=
  (((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph).zone
def escape (s:Slot) (p:HPrime) (q:(fixed ℕ)) (A:z.branch) :=
  let c:=z.unwind p q .canon
  let m:=z.unwind p q .sep
  let U:=(z.changeY s p c m).range
  ((z.brY s p m m A).image U).leak U
def emit (s:Slot) (p:HPrime) (q:(fixed ℕ)) (x y:(fixed ℝ)) (m n:Mode)
    (U:z.C.Zone (Knobs.prod z.w z.w)):((HX.Obj.prod (z.Y s p m) (z.Y s p n))).Sub :=
  ((z.pour s p q m).prod (z.pour s p q n)).image <|
  ((z.tray s p q m).inc.prod (z.tray s p q n).inc).preimage <|
  ((z.ey₂ s p x).prod (z.ey₂ s p y)).image <|
  ((HX.Obj.prod (z.V₂ x p) (z.V₂ y p))).hull (z.red₂ p U)
lemma legal_MM:Legal z.MM:=by unfold MM;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Obj.Sub.legal_zone w13) (Plot.app (Plot.app (Obj.legal_prod w13) (Plot.app (Sheets.legal_V _ w13) ((w8.reindex w10).reindex w14))) (Plot.app (Sheets.legal_V _ w13) (w12.reindex w14)))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage w13) (Plot.app (Plot.app (Obj.legal_prod w13) (Plot.app (Sheets.legal_V _ w13) ((w8.reindex w10).reindex w14))) (Plot.app (Sheets.legal_V _ w13) (w12.reindex w14)))) (Plot.app (Plot.app (Obj.legal_prod w13) (Plot.app (Sheets.legal_X _ w13) (((w4.reindex w6).reindex w10).reindex w14))) (Plot.app (Sheets.legal_X _ w13) (((w4.reindex w6).reindex w10).reindex w14)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod w13) (Plot.app (Sheets.legal_V _ w13) ((w8.reindex w10).reindex w14))) (Plot.app (Sheets.legal_X _ w13) (((w4.reindex w6).reindex w10).reindex w14))) (Plot.app (Sheets.legal_V _ w13) (w12.reindex w14))) (Plot.app (Sheets.legal_X _ w13) (((w4.reindex w6).reindex w10).reindex w14))) (Plot.app (Plot.app (legal_ev z w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (Plot.app (Plot.app (legal_ev z w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph w13) (Plot.app (Sheets.legal_X _ w13) (((w4.reindex w6).reindex w10).reindex w14))) (Plot.app (Sheets.legal_X _ w13) (((w4.reindex w6).reindex w10).reindex w14))) (Plot.app (Plot.app (legal_br z w13) (((w4.reindex w6).reindex w10).reindex w14)) w16)))))))))))))
lemma legal_emit:Legal z.emit:=by unfold emit;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun _ w22 _ w24=>(plot_fun (fun _ w26 _ w28=>(plot_fun (fun w29 w30 _ w32=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w29) (Plot.app (Plot.app (Obj.legal_prod w29) (Plot.app (Plot.app (Obj.Sub.legal_obj w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((w24.reindex w26).reindex w30)))) (Plot.app (Plot.app (Obj.Sub.legal_obj w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (w28.reindex w30))))) (Plot.app (Plot.app (Obj.legal_prod w29) (Plot.app (Plot.app (Plot.app (legal_Y z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((w24.reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (legal_Y z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (w28.reindex w30)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod w29) (Plot.app (Plot.app (Obj.Sub.legal_obj w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((w24.reindex w26).reindex w30)))) (Plot.app (Plot.app (Plot.app (legal_Y z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((w24.reindex w26).reindex w30))) (Plot.app (Plot.app (Obj.Sub.legal_obj w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (w28.reindex w30)))) (Plot.app (Plot.app (Plot.app (legal_Y z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (w28.reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pour z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((w24.reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pour z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (w28.reindex w30)))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage w29) (Plot.app (Plot.app (Obj.legal_prod w29) (Plot.app (Plot.app (Obj.Sub.legal_obj w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((w24.reindex w26).reindex w30)))) (Plot.app (Plot.app (Obj.Sub.legal_obj w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (w28.reindex w30))))) (Plot.app (Plot.app (Obj.legal_prod w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod w29) (Plot.app (Plot.app (Obj.Sub.legal_obj w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((w24.reindex w26).reindex w30)))) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Obj.Sub.legal_obj w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (w28.reindex w30)))) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Obj.Sub.legal_inc w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((w24.reindex w26).reindex w30)))) (Plot.app (Plot.app (Obj.Sub.legal_inc w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (w28.reindex w30))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w29) (Plot.app (Plot.app (Obj.legal_prod w29) (Plot.app (Plot.app (Sheets.legal_V₂ _ w29) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Sheets.legal_V₂ _ w29) (((w20.reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)))) (Plot.app (Plot.app (Obj.legal_prod w29) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod w29) (Plot.app (Plot.app (Sheets.legal_V₂ _ w29) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Sheets.legal_V₂ _ w29) (((w20.reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (legal_Y₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (legal_ey₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Plot.app (legal_ey₂ z w29) (((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (((w20.reindex w22).reindex w26).reindex w30)))) (Plot.app (Plot.app (Obj.legal_hull w29) (Plot.app (Plot.app (Obj.legal_prod w29) (Plot.app (Plot.app (Sheets.legal_V₂ _ w29) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Sheets.legal_V₂ _ w29) (((w20.reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)))) (Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ _ w29) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30)) (Plot.app (Obj.legal_wire w29) (Plot.app (Plot.app (Obj.legal_prod w29) (Plot.app (Plot.app (Sheets.legal_V₂ _ w29) ((((w16.reindex w18).reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))) (Plot.app (Plot.app (Sheets.legal_V₂ _ w29) (((w20.reindex w22).reindex w26).reindex w30)) ((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30))))) w32))))))))))))))))))))))
end Plates
class MaskPage (z:Plates plain):Prop where
  emit_MM {s p q x y m n A} :
    z.Live s→z.Has p→z.Seat q→z.Width x→z.Width y→z.Valid m→z.Valid n →
    z.CheapB A→z.FliesB s p m n A →
    z.emit s p q x y m n (z.MM s x y A)≤(z.brY s p m n A).graph
namespace Plates
export MaskPage (emit_MM)
end Plates
namespace Params
variable (z:Params)
def booking:(fixed ℕ) :=
  (Prog.read ((_:(_:PUnit.{1})×ℝ)×ℕ) (fun ρ=>ℕ) (fun ρ => ⌈ρ.1.2 * ↑ρ.2⌉₊) (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℝ) _ Prog.empty (z.floorWide)) (z.toSettings.9)) _ (zc (fun w0=>(zx (z.floorWide) (zs (ℝ)) (fun w1 w2=>(zx (z.toSettings.9) (zs (ℕ)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (ℕ)))))))))))
def bookingNum:(fixed ℕ) :=
  (Prog.read ((_:(_:(_:PUnit.{1})×Finset Nat.Primes)×ℝ)×ℕ) (fun ρ=>ℕ) (fun ρ => ∏ p∈ρ.1.1.2, ↑p ^ ⌈ρ.1.2 * ↑ρ.2⌉₊) (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>Finset Nat.Primes) _ Prog.empty (z.toSettings.15)) (z.floorWide)) (z.toSettings.9)) _ (zc (fun w0=>(zx (z.toSettings.15) (rep_hFinset (zs (Nat.Primes))) (fun w1 w2=>(zx (z.floorWide) (zs (ℝ)) (fun w3 w4=>(zx (z.toSettings.9) (zs (ℕ)) (fun w5 w6=>(zb (zg (zm (zm (zm zk w2) w4) w6) (zs (ℕ)))))))))))))
def booked (A:z.branch):z.branch :=
  z.vert (z.natMat z.bookingNum)*A
end Params
class PricePage (z:Plates true):Prop where
  ht_ev {s x} :
    z.Live s→z.Wide x →
    z.height (z.ev s x).ker.zone≤z.G.res (x*s.nu+z.K0*s.self)
  ht_MM {s x y A} :
    z.Live s→z.Wide x→z.Wide y →
    z.Dyad s→z.OkB A→((AlmostLE z.sharp.v (x+z.htB A+z.logSize z.bookingNum) y)) →
    z.height (z.MM s x y (z.booked A))≤z.G.res (y*s.nu+z.K0*s.self)
namespace Plates
export PricePage (ht_ev ht_MM)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
class SectionPage (z:Plates plain):Prop where
  unit_nonneg:0≤z.unit
  dim_V_mass {x} :
    z.Width x→(z.V x).dim=z.unit*z.G.res x
  dim_V_bound_mass (x:(fixed ℝ)) :
    (z.V x).dim≤z.unit*z.B
  ht_v (x:(fixed ℝ)):z.height (z.v x)=0
  ht_den:z.height z.den=0
  vx_desc {x y A}:z.Pass x y A →
    ∃ h:Descends (z.V x) (z.V y) (z.track A),z.vx x y A=h.hom
  vy₂_desc {p x y A}:z.Has p→z.Pass x y A →
    ∃ h:Descends (z.V₂ x p) (z.V₂ y p) (z.track A),z.vy₂ p x y A=h.hom
  slice_vy {p x y A}:z.Has p→z.Pass x y A →
    ∃ h:(z.vy₂ p x y A).image (z.film x p)≤z.film y p,
      (z.slice y p).comp ((z.vy₂ p x y A).subMap _ _ h) =
        (z.vy p x y A).comp (z.slice x p)
  vx_radix {x y w} {m:(fixed ℕ)} :
    z.Width x→z.Width y→z.Width w→0 < m →
    ((AlmostEq z.sharp.v (x+y) w))→((AlmostEq z.sharp.v (z.logSize m) x)) →
    ((z.vx x w 1).copair (z.vx y w (z.natMat m))).Bijective
namespace Plates
export SectionPage (unit_nonneg dim_V_mass dim_V_bound_mass ht_v ht_den vx_desc vy₂_desc slice_vy
  vx_radix)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX NumberField Classical
namespace Chassis
variable (z:Chassis)
lemma track_zero:z.track 0=0:=by
  have t:=z.track_add z.ok_zero z.ok_zero
  have h:(0:z.mat)+0=0:=by
    obtain ⟨_,_,_,hk,hL⟩:=pair_rep_hy z.k z.L
    have h0:=NF.rep_matrixZero hk hL hL
    exact ((NF.rep_matrixAdd hk hL hL h0 h0).eq_iff h0).mpr (.of_forall fun _=>zero_add _)
  rw [h] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)
end Chassis
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spindle
open Surface NumberField WPrism Real
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p:Nat.Primes} {v:FinEmb K p} {J:ℤ}
def period (K:Type) [Field K] [NumberField K] [IsGalois ℚ K] (p:Nat.Primes):ℕ+ :=
  ⟨padF K p,padF_pos⟩
structure Loom (v:FinEmb K p) (J:ℤ) extends Marker v where
  D:ℕ
  large:J≤D
  map:(Surface p (period K p)) →+* Ainf p
  on_base (a):map (inB a)=Base.inc a
  teich:W.IsTeich (map u)
  spec:W.ghost D (map u)=v t - W.ghost 0 c
namespace Loom
variable (P:Loom v J)
def μ:=(log ((p.val:ℝ))/padE K p)*((p.val:ℝ))⁻¹^P.D
def k (j:Shift J):=p.val^(P.D - j.val:ℤ).toNat
def e (j):=P.k j*padE K p
lemma μ_pos:0<P.μ :=
  mul_pos (div_pos (W.log_pos p) (by exact_mod_cast padE_pos)) (pow_pos (inv_pos.mpr (W.q_pos p)) _)
open Filter Topology
lemma fine (v:FinEmb K p) (J:ℤ) (ε:ℝ) (hε:0<ε) :
    ∃ P:Loom v J,P.μ<ε:=by
  have h:=(W.inv_pow_tendsto p).const_mul (log ((p.val:ℝ))/padE K p)
  rw [mul_zero] at h
  obtain ⟨D,hμ,hD⟩:=((h.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop J.toNat)).exists
  obtain ⟨M⟩:=marker_exists v
  have h0 : ‖v M.t - W.ghost 0 M.c‖ < 1:=by
    rw [norm_sub_rev,M.radius];exact padRadius_lt
  obtain ⟨s,hs,e⟩:=W.teich_exists _ h0.le
  let t:=W.phi (-D) s
  have hD':W.ghost D t=v M.t - W.ghost 0 M.c:=by simp [t,e]
  have ht:=hs.phi (-D)
  have ht' : ‖W.ghost 0 t‖ < 1 :=
    (W.norm_ghost_le ..).lt_of_ne (fun h=>by
      rw [← W.unit_ghost,W.unit_ghost _ D,hD'] at h
      exact h0.ne h)
  obtain ⟨F,hu,hb⟩:=Surface.exists_map (f:=period K p) t ht'
  exact ⟨⟨M,D,by omega,F,hb,hu.symm ▸ ht,hu.symm ▸ hD'⟩,hμ⟩
lemma diff_nonneg (j:Shift J):0≤(P.D - j.val:ℤ) :=
  sub_nonneg.mpr (j.prop.trans P.large)
lemma k_pos (j):0<P.k j:=pow_pos p.prop.pos _
lemma e_pos (j):0<P.e j:=mul_pos (P.k_pos _) padE_pos
lemma e_mul (j):P.e j*P.μ=((p.val:ℝ))^(-j.val)*log ((p.val:ℝ)):=by
  have h:(padE K p:ℝ)≠0:=(Nat.cast_pos.mpr padE_pos).ne'
  have hq:=(W.q_pos p).ne'
  rw [e,μ,k,Nat.cast_mul,Nat.cast_pow, ← zpow_natCast,Int.toNat_of_nonneg (P.diff_nonneg j),
    sub_eq_add_neg,zpow_add₀ hq,zpow_natCast,inv_pow]
  field_simp
lemma e_anti:StrictAnti P.e:=by
  intro i j h
  exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ p.prop.one_lt (by
    have:=P.diff_nonneg j;change i.val<j.val at h;omega)) padE_pos
lemma teich_norm : ‖W.ghost 0 (P.map u)‖ = exp (-P.μ):=by
  apply (pow_left_inj₀ (norm_nonneg _) (exp_pos _).le (pow_pos p.prop.pos P.D).ne').mp
  rw [← norm_pow,teich_pow P.teich,zero_add,P.spec,norm_sub_rev,P.radius,
    padRadius, ← exp_nat_mul,μ,Nat.cast_pow,inv_pow]
  congr 1
  have:=W.q_pos p
  field_simp
def ζ (j:Shift J):(Surface p (period K p)) →+* Cp p:=(W.ghost j.val).comp P.map
def ρ (j) := ‖P.ζ j u‖
lemma ζ_t (j):P.ζ j u^P.k j=v P.t - W.ghost 0 P.c:=by
  rw [ζ,RingHom.comp_apply,k,teich_pow P.teich,Int.toNat_of_nonneg (P.diff_nonneg j),add_sub_cancel,P.spec]
lemma ρ_k (j):P.ρ j^P.k j=padRadius K p:=by
  rw [ρ,← norm_pow,P.ζ_t,norm_sub_rev,P.radius]
lemma ρ_e (j):P.ρ j^P.e j = ‖(p.val:Cp p)‖ := by
  rw [e,pow_mul,P.ρ_k];exact padRadius_pow
lemma ρ_lt (j):P.ρ j<1 :=
  lt_of_not_ge (fun h=>(P.ρ_k j |>.trans_lt padRadius_lt).not_ge (one_le_pow₀ h))
lemma ρ_pos (j):0<P.ρ j:=by
  apply (norm_nonneg _).lt_of_ne
  intro h
  exact padRadius_pos.ne (by rw [← P.ρ_k j,ρ,← h,zero_pow (P.k_pos _).ne'])
lemma log_ρ (j):log (P.ρ j) = - P.μ/((p.val:ℝ))^(-j.val):=by
  have h:=congrArg log (P.ρ_e j)
  rw [log_pow,cp_norm_p,log_inv] at h
  apply (eq_div_iff (zpow_pos (W.q_pos p) _).ne').mpr
  apply mul_left_cancel₀ (Nat.cast_pos (α:=ℝ) |>.mpr (P.e_pos j)).ne'
  rw [← mul_assoc,h,mul_neg,P.e_mul];ring
private lemma has_mark (j:Shift J):∃ x,P.ζ j x=v P.t ∧
    Base.age j.val (con x)=W.ghost 0 P.c:=by
  obtain ⟨a,ha⟩:=Base.mem (f:=period K p) (W.phi (-j.val) P.c) (by
    rw [W.phi_phi,add_comm,← W.phi_phi]
    exact congrArg _ P.periodic)
  refine ⟨u^P.k j+inB a, ?_, ?_⟩
  · rw [map_add,map_pow,P.ζ_t,ζ,RingHom.comp_apply,P.on_base,ha,W.ghost_phi,add_neg_cancel,sub_add_cancel]
  · rw [map_add,map_pow,con_u,zero_pow (P.k_pos _).ne',zero_add,con_inB,Base.age,
      RingHom.comp_apply,ha,W.ghost_phi,add_neg_cancel]
def mark (j):=(P.has_mark j).choose
lemma ζ_mark (j):P.ζ j (P.mark j)=v P.t:=(P.has_mark j).choose_spec.1
lemma con_mark (j):Base.age j.val (con (P.mark j))=W.ghost 0 P.c:=(P.has_mark j).choose_spec.2
def β (i:Node K J):=Over.ofL K (P.mark i.1) - Over.ofR (Surface p (period K p)) (i.2⁻¹•P.t)
open Polynomial in
private lemma has_Xi (j:Shift J):∃ x, ∏ σ:(Gal(K/ℚ)),P.β (j,σ⁻¹)=Over.ofL K x:=by
  obtain ⟨g,hg⟩:∃ g:Polynomial ℤ,
      g.map (algebraMap _ _)=MulSemiringAction.charpoly (Gal(K/ℚ)) P.t :=
    Algebra.IsInvariant.charpoly_mem_lifts ..
  refine ⟨eval₂ (algebraMap ℤ (Surface p (period K p))) (P.mark j) g,?_⟩
  have h:(Over.ofL K).comp (algebraMap ℤ (Surface p (period K p)))=(Over.ofR (Surface p (period K p))).comp (algebraMap ℤ _) :=
    Subsingleton.elim ..
  rw [hom_eval₂,h,← eval₂_map,hg]
  change _=eval₂RingHom _ _ _
  rw [MulSemiringAction.charpoly,map_prod]
  simp [β]
def Xi (j):=(P.has_Xi j).choose
lemma prod_beta_inv (j) : ∏ σ,P.β (j,σ⁻¹)=Over.ofL K (P.Xi j) :=
  (P.has_Xi j).choose_spec
lemma prod_beta (j) : ∏ σ,P.β (j,σ)=Over.ofL K (P.Xi j):=by
  rw [← P.prod_beta_inv]
  exact (Fintype.prod_equiv (Equiv.inv (Gal(K/ℚ))) _ _ (fun _=>rfl)).symm
lemma Xi_eval (j) (g:(Surface p (period K p)) →+* Cp p) :
    g (P.Xi j) = ∏ σ:(Gal(K/ℚ)),(g (P.mark j) - v (σ P.t)):=by
  rw [← Over.lift_ofL g (v.comp (algebraMap (𝓞 K) K)), ← P.prod_beta_inv,map_prod]
  exact Finset.prod_congr rfl fun σ _=>by
    simp only [β,map_sub,Over.lift_ofL,Over.lift_ofR,inv_inv]
    rfl
lemma strand (j):Strand (P.ζ j) (P.Xi j) where
  zero:=by
    rw [P.Xi_eval,P.ζ_mark]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  bound _:=W.norm_ghost_le ..
  lt:=P.ρ_lt _
  pos:=P.ρ_pos _
  mass:=⟨j.val,by
    rw [← RingHom.comp_apply,P.Xi_eval,RingHom.comp_apply,P.con_mark]
    exact P.mass⟩
lemma Xi_eq (j):∃ a b:(Surface p (period K p)),IsUnit a∧IsUnit b ∧
    P.Xi j=(p.val:(Surface p (period K p)))*a - u^P.e j*b :=
  (P.strand _).equation _ (P.e_pos _).ne' (P.ρ_e _)
lemma ζ_lifts (j) (x:K) (hx : ‖v x‖ ≤ 1):v x∈(P.ζ j).range :=
  (P.strand _).lifts v _ P.primitive ⟨_,P.ζ_mark j⟩ x hx
lemma Xi_cross {j j'} (hne:j≠j') :
    ‖P.ζ j (P.Xi j')‖ = P.ρ j^P.e (max j j'):=by
  obtain ⟨a,b,ha,hb,h⟩:=P.Xi_eq j'
  have ha' : ‖P.ζ j ((p.val:(Surface p (period K p)))*a)‖ = P.ρ j^P.e j:=by
    rw [map_mul,map_natCast,norm_mul,((P.strand _).unit_norm _).mp ha,mul_one,P.ρ_e]
  have hb' : ‖P.ζ j (u^P.e j'*b)‖ = P.ρ j^P.e j':=by
    rw [map_mul,map_pow,norm_mul,norm_pow,((P.strand _).unit_norm _).mp hb,mul_one,ρ]
  have hg:StrictMono (fun i=>P.ρ j^P.e i) :=
    fun _ _ e=>pow_right_strictAnti₀ (P.ρ_pos _) (P.ρ_lt _) (P.e_anti e)
  rw [h,map_sub]
  rcases lt_or_gt_of_ne hne with e|e
  · rw [norm_sub_rev,max_eq_right e.le,← hb']
    apply cp_norm_eq_of_sub_lt
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,ha',hb']
    exact hg e
  · rw [max_eq_left e.le,← ha']
    apply cp_norm_eq_of_sub_lt
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,ha',hb']
    exact hg e
end Loom
end OAI.NumberTheory.RankCircuits.Spindle
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spindle
open Surface NumberField WPrism Real
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p:Nat.Primes} {v:FinEmb K p} {J:ℤ}
namespace Loom
variable (P:Loom v J)
def eval (i:Node K J):(Over K (Surface p (period K p))) →+* Cp p:=Over.lift (P.ζ i.1) ((PrismRaw.changeColor v i.2).comp (algebraMap _ _))
@[simp] lemma eval_ofL (i) (x):P.eval i (Over.ofL K x)=P.ζ i.1 x :=
  Over.lift_ofL ..
@[simp] lemma eval_ofR (i) (x):P.eval i (Over.ofR _ x)=v (i.2 x) :=
  Over.lift_ofR ..
lemma eval_same_shift (j σ τ) :
    P.eval (j,σ) (P.β (j,τ))=v (P.t - (σ*τ⁻¹) P.t):=by
  rw [β,map_sub,eval_ofL,eval_ofR,map_sub,P.ζ_mark];rfl
lemma eval_zero (i):P.eval i (P.β i)=0:=by
  obtain ⟨_,_⟩:=i
  rw [eval_same_shift,mul_inv_cancel]
  simp
private lemma at_eval (i) (x):Over.atColor (P.ζ i.1) v i.2 x=P.eval i x:=by
  induction x using TensorProduct.inductionWithZero with
  | zero=>simp
  | add x y h g=>simp [h,g]
  | tmul a b=>rw [Over.atColor_tmul,eval,Over.lift_tmul];rfl
lemma beta_dvd (i) (x):P.β i ∣ x↔P.eval i x=0:=by
  rw [← P.at_eval]
  exact Over.dvd_of_color _ v _ (P.strand i.1).regular (P.strand i.1).dvd
    (fun σ=>P.β (i.1,σ)) (P.prod_beta _)
    (fun σ=>(P.at_eval (i.1,σ) _).trans (P.eval_zero _)) i.2 x
lemma beta_factor (i):P.β i ∣ Over.ofL K (P.Xi i.1):=by
  rw [← P.prod_beta]
  exact Finset.dvd_prod_of_mem (fun σ=>P.β (i.1,σ)) (Finset.mem_univ i.2)
lemma beta_reg (i):IsRegular (P.β i):=by
  obtain ⟨x,e⟩:=P.beta_factor i
  have h:=Over.regular_ofL K (P.strand i.1).regular
  rw [e] at h
  exact h.of_mul_left
lemma U_not (i):¬ P.β i ∣ ((Over.ofL K u:(Over K (Surface p (period K p))))):=by
  rw [P.beta_dvd,eval_ofL];exact norm_pos_iff.mp (P.ρ_pos _)
lemma p_not (i):¬ P.β i ∣ (p.val:(Over K (Surface p (period K p)))):=by
  rw [P.beta_dvd,map_natCast];exact (W.p_unit p).ne_zero
lemma eval_range (i) (x):P.eval i x∈(P.ζ i.1).range:=by
  induction x using TensorProduct.inductionWithZero with
  | zero=>simp
  | add x y h g=>rw [map_add];exact add_mem h g
  | tmul a b =>
    rw [← Over.ofL_mul_ofR,map_mul,eval_ofL,eval_ofR]
    exact mul_mem ⟨_,rfl⟩ (P.ζ_lifts _ _ (finEmb_norm_le_one (padTwist v i.2) b))
lemma eval_bound (i) (x) : ‖P.eval i x‖ ≤ 1:=by
  obtain ⟨a,e⟩:=P.eval_range i x
  rw [← e]
  exact (P.strand _).bound _
lemma beta_unit (i) (x) (h : ‖P.eval i x‖ = 1):∃ y,P.β i ∣ x*y - 1:=by
  obtain ⟨a,e⟩:=P.eval_range i x
  obtain ⟨b,eq⟩:=(((P.strand _).unit_norm a).mpr (e ▸ h)).exists_right_inv
  exact ⟨Over.ofL K b,(P.beta_dvd ..).mpr (by
    rw [map_sub,map_one,map_mul,eval_ofL,← e,← map_mul,eq,map_one,sub_self])⟩
lemma pair (i) (x y) :
    x∈Ideal.span {P.β i,y} ↔ ‖P.eval i x‖ ≤ ‖P.eval i y‖ := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,rfl⟩
    rw [map_add,map_mul,eval_zero,mul_zero,zero_add,map_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (P.eval_bound _ _)
  intro h
  obtain ⟨a,ea⟩:=P.eval_range i x
  obtain ⟨b,eb⟩:=P.eval_range i y
  obtain ⟨c,ec⟩:=(P.strand _).quotient a b (by rwa [ea,eb])
  obtain ⟨d,e⟩:P.β i ∣ x - Over.ofL K c*y:=by
    rw [P.beta_dvd,map_sub,map_mul,eval_ofL,ec,ea,eb,sub_eq_zero]
    by_cases hy:P.eval i y=0
    · simp [hy] at h;simp [hy,h]
    · rw [div_mul_cancel₀ _ hy]
  exact ⟨d,Over.ofL K c,by rw [mul_comm d,← e,sub_add_cancel]⟩
open IsLocalRing
lemma beta_card (i) :
    Nat.card ((Over K (Surface p (period K p))) ⧸ Ideal.span {P.β i,((Over.ofL K u:(Over K (Surface p (period K p)))))})=Nat.card ((Surface p (period K p)) ⧸ maximalIdeal (Surface p (period K p))):=by
  let g:=(Ideal.Quotient.mk (Ideal.span {P.β i,((Over.ofL K u:(Over K (Surface p (period K p)))))})).comp (Over.ofL K)
  have hs:Function.Surjective g:=by
    intro z
    obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
    obtain ⟨a,e⟩:=P.eval_range i x
    exact ⟨a,Ideal.Quotient.eq.mpr ((P.pair ..).mpr (by simp [e]))⟩
  have hk:RingHom.ker g=maximalIdeal (Surface p (period K p)):=by
    ext x
    rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,P.pair,
      eval_ofL,eval_ofL]
    constructor
    · intro h hu
      exact (h.trans_lt (P.ρ_lt _)).ne (((P.strand _).unit_norm _).mp hu)
    intro h
    obtain ⟨a,b,rfl⟩:=(P.strand i.1).peel x h
    rw [map_add,map_mul,map_mul,(P.strand _).zero,zero_mul,add_zero,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((P.strand _).bound _)
  rw [← hk]
  exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv.symm
lemma eval_ne {i k} (hne:i≠k):P.eval i (P.β k)≠0:=by
  by_cases he:i.1=k.1
  · obtain ⟨j,σ⟩:=i;obtain ⟨j',τ⟩:=k
    change j=j' at he;subst j'
    rw [eval_same_shift,map_ne_zero,sub_ne_zero]
    intro h
    have hp:=(Field.primitive_element_iff_algHom_eq_of_eval ℚ K (Normal.splits inferInstance)
      (P.t:K) 1).mp P.primitive (σ*τ⁻¹).toAlgHom h
    have he:σ*τ⁻¹=1:=by ext x;exact DFunLike.congr_fun hp.symm x
    exact hne (Prod.ext rfl (mul_inv_eq_one.mp he))
  intro h
  obtain ⟨z,ez⟩:=P.beta_factor k
  have hp:=P.Xi_cross he
  rw [← eval_ofL P i,ez,map_mul,h,zero_mul,norm_zero] at hp
  exact (pow_pos (P.ρ_pos _) _).ne hp
private lemma has_overlap {i k} (hne:i≠k) :
    ∃ (n:ℕ) (a:(Surface p (period K p))),IsUnit a∧P.β i ∣ P.β k - ((Over.ofL K u:(Over K (Surface p (period K p)))))^n*Over.ofL K a:=by
  obtain ⟨b,e⟩:=P.eval_range i (P.β k)
  obtain ⟨n,a,ha,h⟩:=(P.strand _).normalized b (e ▸ P.eval_ne hne)
  exact ⟨n,a,ha,(P.beta_dvd ..).mpr (by simp [← e,h])⟩
def overlap (i k:Node K J):ℕ:=by
  classical
  exact if h:i=k then 0 else (P.has_overlap h).choose
lemma overlap_self (i):P.overlap i i=0:=by simp [overlap]
lemma overlap_eq {i k} (hne:i≠k) :
    ∃ a:(Surface p (period K p)),IsUnit a∧P.β i ∣ P.β k - ((Over.ofL K u:(Over K (Surface p (period K p)))))^P.overlap i k*Over.ofL K a:=by
  rw [overlap,dite_eq_right hne]
  exact (P.has_overlap hne).choose_spec
lemma overlap_norm {i k} (hne:i≠k) :
    ‖P.eval i (P.β k)‖ = P.ρ i.1^P.overlap i k:=by
  obtain ⟨a,h,e⟩:=P.overlap_eq hne
  rw [P.beta_dvd,map_sub,sub_eq_zero] at e
  rw [e,map_mul,map_pow,eval_ofL,eval_ofL,norm_mul,norm_pow,
    ((P.strand _).unit_norm _).mp h,mul_one,ρ]
lemma anti_ρ (j):StrictAnti (fun n:ℕ=>P.ρ j^n) :=
  pow_right_strictAnti₀ (P.ρ_pos _) (P.ρ_lt _)
lemma overlap_pair {i k} (hne:i≠k) (n:ℕ) :
    ((Over.ofL K u:(Over K (Surface p (period K p)))))^n∈Ideal.span {P.β i,P.β k}↔P.overlap i k≤n:=by
  rw [P.pair,map_pow,eval_ofL,norm_pow,P.overlap_norm hne]
  exact (P.anti_ρ _).le_iff_ge
lemma overlap_symm (i k):P.overlap i k=P.overlap k i:=by
  by_cases h:i=k
  · rw [h]
  apply eq_of_forall_ge_iff
  intro n
  rw [← P.overlap_pair h,← P.overlap_pair (Ne.symm h),Set.pair_comm]
lemma overlap_sum_ne (j σ j') (hne:j≠j') :
    ∑ τ,P.overlap (j,σ) (j',τ)=P.e (max j j'):=by
  apply (P.anti_ρ j).injective
  beta_reduce
  rw [← Finset.prod_pow_eq_pow_sum, ← P.Xi_cross hne, ← P.eval_ofL (j,σ), ← P.prod_beta,
    map_prod,norm_prod]
  exact Finset.prod_congr rfl fun τ _=>(P.overlap_norm (fun h=>hne (congrArg Prod.fst h))).symm
lemma clash {i k} (h:0<P.overlap i k) : ‖P.eval i (P.β k)‖ < 1:=by
  have hne:i≠k:=by rintro rfl;simp [overlap_self] at h
  rw [P.overlap_norm hne]
  exact pow_lt_one₀ (P.ρ_pos _).le (P.ρ_lt _) h.ne'
lemma clash_eval {i k} (h:0<P.overlap i k) (m:ℕ)
    (hm:k.1.val=i.1.val+m) (x:(Over K (Surface p (period K p)))) :
    ‖P.eval k x - P.eval i x^(p.val^m)‖ < 1:=by
  obtain ⟨a,e⟩:=P.eval_range i x
  obtain ⟨y,g⟩:P.β i ∣ x - Over.ofL K a :=
    (P.beta_dvd ..).mpr (by simp [e])
  rw [← sub_add_sub_cancel _ (P.ζ k.1 a)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · rw [← P.eval_ofL k,← map_sub,g,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (P.eval_bound ..)).trans_lt
      (P.clash (by rwa [P.overlap_symm]))
  · obtain ⟨t,ht⟩:=residue_pow (P.map a) m
    rw [norm_sub_rev,← e]
    simp only [ζ,RingHom.comp_apply,hm]
    rw [← W.ghost_phi,← map_pow,← map_sub,ht,map_mul,map_natCast,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (W.norm_ghost_le ..)).trans_lt (cp_p_lt p)
lemma overlap_residue {i k} (h:0<P.overlap i k) (m:ℕ)
    (hm:k.1.val=i.1.val+m)
    (x:K) (hx : ‖v (i.2 x)‖ ≤ 1) :
    ‖v (k.2 x) - v (i.2 x)^(p.val^m)‖ < 1 :=
  padCongr_ext (v:=padTwist v i.2) (w:=padTwist v k.2) (pow_ne_zero _ p.prop.ne_zero)
    (fun a=>by simpa using P.clash_eval h m hm (Over.ofR (Surface p (period K p)) a)) x hx
lemma overlap_same_norm {i k} (h:0<P.overlap i k) (x:K) :
    ‖v (k.2 x)‖ = ‖v (i.2 x)‖ := by
  wlog le:i.1.val≤k.1.val generalizing i k
  · exact (this (by rwa [P.overlap_symm]) (le_of_not_ge le)).symm
  let m:=(k.1.val - i.1.val).toNat
  exact DFunLike.congr_fun (padCongr_norm (v:=padTwist v i.2) (w:=padTwist v k.2)
    (pow_ne_zero _ p.prop.ne_zero) (fun a =>
      P.overlap_residue h m (by omega) _ (finEmb_norm_le_one (padTwist v i.2) a))) x
lemma overlap_frob (hu:Unram K p) {i k} (h:0<P.overlap i k) (m:ℕ)
    (hm:k.1.val=i.1.val+m) :
    k.2=frobeniusAt v^m*i.2:=by
  let τ:=frobeniusAt v^m*i.2
  let red:=Ideal.Quotient.mk (padCenter v)
  have hit (x:𝓞 K):red (k.2•x)=red (τ•x):=by
    unfold τ red
    rw [mul_smul,pad_frob_iter,← map_pow,Ideal.Quotient.eq,mem_padCenter]
    change ‖v (k.2 x - i.2 x^_)‖ < 1
    rw [map_sub,map_pow]
    exact P.overlap_residue h m hm _ (finEmb_norm_le_one (padTwist v i.2) x)
  apply mul_inv_eq_one.mp
  apply (unram_iff_inertia v).mp hu
  apply (mem_padInertia ..).mp
  intro x
  apply Ideal.Quotient.eq.mp
  change red ((k.2*τ⁻¹)•x)=red x
  rw [mul_smul,hit,smul_inv_smul]
end Loom
end OAI.NumberTheory.RankCircuits.Spindle
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spindle
open Surface NumberField WPrism Real
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p:Nat.Primes} {v:FinEmb K p} {J:ℤ}
namespace Loom
variable (P:Loom v J)
open Module
variable (j:Shift J)
private def frame (x:(Gal(K/ℚ))→(Over K (Surface p (period K p)))):=Matrix.of fun σ τ:(Gal(K/ℚ))=>P.eval (j,σ) (x τ)
private def spans (x:(Gal(K/ℚ))→(Over K (Surface p (period K p)))):Prop :=
  ∀ y:(Over K (Surface p (period K p))), ∃ a:(Gal(K/ℚ))→(Surface p (period K p)), ∀ σ,P.eval (j,σ) y =
    ∑ τ,P.eval (j,σ) (x τ)*P.ζ j (a τ)
private lemma compare [DecidableEq (Gal(K/ℚ))] {x:(Gal(K/ℚ))→(Over K (Surface p (period K p)))} (hx:P.spans j x) (y:(Gal(K/ℚ))→(Over K (Surface p (period K p)))) :
    ‖(P.frame j y).det‖ ≤ ‖(P.frame j x).det‖ := by
  choose a ha using fun τ=>hx (y τ)
  let A:=Matrix.of fun σ τ=>a τ σ
  have e:P.frame j y=P.frame j x*(P.ζ j).mapMatrix A:=by
    ext σ τ;rw [Matrix.mul_apply];exact ha τ σ
  rw [e,Matrix.det_mul,norm_mul, ← RingHom.map_det]
  exact mul_le_of_le_one_right (norm_nonneg _) ((P.strand j).bound _)
private lemma volume_sq [DecidableEq (Gal(K/ℚ))] {x:(Gal(K/ℚ))→(Over K (Surface p (period K p)))} (hx:P.spans j x) :
    ‖(P.frame j x).det‖ ^ 2 = ‖(discr K:Cp p)‖ := by
  let e:Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (Gal(K/ℚ)) :=
    Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis (integralBasis K),
      ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])
  let b:=(RingOfIntegers.basis K).reindex e
  let y:=fun τ=>(Over.ofR (Surface p (period K p)) (b τ))
  have hy:P.spans j y:=by
    intro z
    refine ⟨fun τ=>Over.coord b τ z,fun σ => ?_⟩
    conv=>lhs;rw [← Over.expand b z]
    simp [map_sum,y,mul_comm]
  have gram:(P.frame j y).transpose*P.frame j y =
      (algebraMap ℚ (Cp p)).mapMatrix
        (Algebra.traceMatrix ℚ (integralBasis K ∘ e.symm)):=by
    ext σ τ
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply,frame,y,Matrix.of_apply,eval_ofR,
      ← map_mul, ← map_sum, ← trace_eq_sum_automorphisms]
    simp [b,Algebra.traceMatrix_apply,Algebra.traceForm_apply,integralBasis_apply]
  rw [le_antisymm (P.compare j hy x) (P.compare j hx y), ← norm_pow,
    sq]
  nth_rw 1 [← Matrix.det_transpose]
  rw [← Matrix.det_mul,gram, ← RingHom.map_det, ← Algebra.discr_def,
    Algebra.discr_reindex, ← coe_discr,map_intCast]
section
variable [LinearOrder Gal(K/ℚ)]
private def flag (s:Finset (Gal(K/ℚ))) (σ:(Gal(K/ℚ))) :=
  ∏ τ∈s with τ<σ,P.β (j,τ)
private lemma flag_expansion (s:Finset (Gal(K/ℚ))) (y:(Over K (Surface p (period K p)))) :
    ∃ a:(Gal(K/ℚ))→(Surface p (period K p)), ∀ σ∈s,P.eval (j,σ) y =
      ∑ τ∈s,P.eval (j,σ) (P.flag j s τ)*P.ζ j (a τ):=by
  induction s using Finset.induction_on_min generalizing y with
  | empty=>exact ⟨0,by simp⟩
  | insert h s lt ih =>
    have nh:h∉s:=fun e=>lt_irrefl _ (lt h e)
    obtain ⟨x,hx⟩:=P.eval_range (j,h) y
    obtain ⟨z,e⟩:P.β (j,h) ∣ y - Over.ofL K x :=
      (P.beta_dvd ..).mpr (by simpa [sub_eq_zero] using hx.symm)
    obtain ⟨a,ha⟩:=ih z
    have f0:P.flag j (insert h s) h=1:=by
      rw [flag,Finset.filter_insert,ite_eq_right (lt_irrefl _),
        Finset.filter_false_of_mem (fun τ ht=>(lt τ ht).not_gt),Finset.prod_empty]
    refine ⟨Function.update a h x,fun σ hσ => ?_⟩
    rw [Finset.sum_insert nh,f0,map_one,one_mul,Function.update_self,
      sub_eq_iff_eq_add.mp e,map_add,map_mul,eval_ofL,add_comm]
    apply congrArg (_ + ·)
    trans P.eval (j,σ) (P.β (j,h)) *
      ∑ τ∈s,P.eval (j,σ) (P.flag j s τ)*P.ζ j (a τ)
    · rcases Finset.mem_insert.mp hσ with rfl|hs
      · simp [P.eval_zero]
      · rw [ha σ hs]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ ht
    have f:P.flag j (insert h s) τ=P.β (j,h)*P.flag j s τ:=by
      rw [flag,Finset.filter_insert,ite_eq_left (lt τ ht),Finset.prod_insert (by simp [nh]),flag]
    rw [f,map_mul,mul_assoc,Function.update_of_ne (lt τ ht).ne']
private lemma flag_discr :
    (P.ρ j^(∑ σ:(Gal(K/ℚ)), ∑ τ:(Gal(K/ℚ)) with τ<σ,P.overlap (j,σ) (j,τ)))^2 =
      ‖(discr K:Cp p)‖ := by
  have hx:P.spans j (P.flag j Finset.univ):=by
    intro y;simpa using P.flag_expansion j Finset.univ y
  rw [← P.volume_sq j hx,Matrix.det_of_isLowerTriangular,norm_prod,
    ← Finset.prod_pow_eq_pow_sum]
  · congr 1
    apply Finset.prod_congr rfl
    intro σ _
    rw [frame,Matrix.of_apply,flag,map_prod,norm_prod,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun τ h=>(P.overlap_norm (fun e =>
      (Finset.mem_filter.mp h).2.ne' (congrArg Prod.snd e))).symm
  · intro σ τ h
    rw [frame,Matrix.of_apply,flag,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ σ,h⟩)
      (P.eval_zero _)
end
lemma full_discr :
    P.ρ j^(∑ σ:(Gal(K/ℚ)), ∑ τ:(Gal(K/ℚ)),P.overlap (j,σ) (j,τ)) = ‖(discr K:Cp p)‖ := by
  let:LinearOrder (Gal(K/ℚ)):=LinearOrder.lift' (Fintype.equivFin (Gal(K/ℚ))) (Fintype.equivFin (Gal(K/ℚ))).injective
  rw [← P.flag_discr j,sq,← pow_add]
  congr 1
  simp only [Finset.sum_filter]
  conv=>rhs;rhs;rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rcases lt_trichotomy τ σ with h|rfl|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt,add_zero]
  · simp [P.overlap_self]
  · rw [ite_eq_left h,ite_eq_right h.not_gt,zero_add,P.overlap_symm]
lemma overlap_translate (σ τ ω:(Gal(K/ℚ))) :
    P.overlap (j,σ) (j,τ)=P.overlap (j,σ*ω) (j,τ*ω):=by
  by_cases h:σ=τ
  · rw [h,P.overlap_self,P.overlap_self]
  apply (P.anti_ρ j).injective
  have h₁:=P.overlap_norm (show (j,σ)≠(j,τ) from fun e=>h (congrArg Prod.snd e))
  have h₂:=P.overlap_norm (show (j,σ*ω)≠(j,τ*ω) from
    fun e=>h (mul_right_cancel (congrArg Prod.snd e)))
  change _=P.ρ j^_ at h₁ h₂
  beta_reduce
  rw [← h₁, ← h₂,P.eval_same_shift,P.eval_same_shift,mul_inv_rev, ← mul_assoc,mul_inv_cancel_right]
lemma overlap_sum (σ:(Gal(K/ℚ))) :
    (∑ τ,(P.overlap (j,σ) (j,τ):ℝ))*P.μ=((p.val:ℝ))^(-j.val)*diffLog K p:=by
  have row (ω:(Gal(K/ℚ))) : ∑ τ,P.overlap (j,ω) (j,τ) = ∑ τ,P.overlap (j,σ) (j,τ):=by
    refine Fintype.sum_equiv (Equiv.mulRight (ω⁻¹*σ)) _ _ (fun τ => ?_)
    rw [P.overlap_translate j ω τ (ω⁻¹*σ),mul_inv_cancel_left]
    rfl
  rw [diffLog, ← P.full_discr j,log_pow,P.log_ρ,Finset.sum_congr rfl (fun ω _=>row ω),
    Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
    smul_eq_mul,Nat.cast_mul,Nat.cast_sum]
  have:0<(finrank ℚ K:ℝ):=by exact_mod_cast finrank_pos
  have:=W.q_pos p
  field_simp
lemma overlap_inertia {σ:(Gal(K/ℚ))} (h:σ∈padInertia v) (hne:σ≠1) :
    P.k j≤P.overlap (j,σ) (j,1):=by
  have e:=P.overlap_norm (show (j,σ)≠(j,1) from fun e=>hne (congrArg Prod.snd e))
  rw [P.eval_same_shift,inv_one,mul_one] at e
  refine (P.anti_ρ j).le_iff_ge.mp ?_
  apply e.symm.le.trans
  rw [P.ρ_k]
  apply le_padRadius
  rw [map_sub,norm_sub_rev]
  exact (mem_padInertia ..).mp h _ (finEmb_norm_le_one _ _)
include P in
lemma ram_lb (h:¬ Unram K p):log ((p.val:ℝ))/2≤diffLog K p:=by
  classical
  let j:Shift J:=⟨J,le_rfl⟩
  have hu:padE K p≠1:=mt unram_iff_padE.mpr h
  have hp:0<padE K p:=padE_pos
  let s:=Finset.univ.filter (· ∈ padInertia v)
  have hs:s.card=padE K p:=by
    rw [← card_padInertia v,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  have hc:padE K p≤2*(s.erase 1).card:=by
    rw [Finset.card_erase_of_mem (by simp [s]),hs];omega
  apply le_of_mul_le_mul_left _ (zpow_pos (W.q_pos p) (-j.val))
  rw [← P.overlap_sum j 1,← mul_div_assoc,← P.e_mul,
    div_le_iff₀' (by norm_num:(0:ℝ)<2),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ P.μ_pos.le
  norm_cast
  rw [e,mul_comm]
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← smul_eq_mul,← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ (s.erase 1)))
  apply Finset.sum_le_sum
  intro σ hσ
  obtain ⟨hne,hs⟩:=Finset.mem_erase.mp hσ
  rw [P.overlap_symm]
  exact P.overlap_inertia _ (Finset.mem_filter.mp hs).2 hne
end Loom
end OAI.NumberTheory.RankCircuits.Spindle
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Bins
variable (g:Bins G)
lemma legal_line2:Legal (fun (p:g.Shift) (i:g.Row)=>g.line p (hval i)) :=
  legal_fun fun _ _ hp=>plot_fun fun _ r _ hi =>
    (g.legal_line.map (hp.reindex r)).app (legal_hval.map hi)
def mark (p j:(fixed ℕ)):(fixed ℝ) :=
  if j<g.n then g.a+j*g.h+p*g.error else g.b
lemma legal_mark:Legal g.mark :=
  legal_fun fun _ _ hp=>plot_fun fun P r _ hj =>
    plot_ite ((legal_truth _).app (Lift.plot_map₂ (· < ·) hj (legal_auto g.n P)))
      (Lift.plot_map₂ (· + ·)
        (Lift.plot_map₂ (· + ·) (legal_auto g.a P)
          (Lift.plot_map₂ (· * ·) (Lift.plot_map (fun x:ℕ=>(x:ℝ)) hj) (legal_auto g.h P)))
        (Lift.plot_map₂ (· * ·)
          (Lift.plot_map (fun x:ℕ=>(x:ℝ)) (hp.reindex r)) (legal_auto g.error P)))
      (legal_auto g.b P)
private lemma mark_cast (p:g.Shift) (j:(fixed ℕ)) :
    g.mark (hval p) j=if j<g.n then g.line p j else g.b:=rfl
private lemma mark_step (p j:(fixed ℕ)) (h:j<g.n) :
    g.mark (p+1) j=g.mark p j+g.error:=by
  simp only [mark,h,↓reduceIte]
  simp only [hnatCast_add,hnatCast_one,hnatCast_zero,zero_mul];ring
private lemma mark_next (j:(fixed ℕ)):g.mark g.k j=g.mark 0 (j+1):=by
  have e:(g.k:(fixed ℝ))*g.error=g.h:=mul_div_cancel₀ _ g.kp.ne'
  unfold mark
  by_cases h:j<g.n
  · rw [ite_eq_left h,e]
    split
    · simp only [hnatCast_add,hnatCast_one,hnatCast_zero,zero_mul];ring
    · rename_i d
      have l:j+1=g.n:=by (suffices q7:∀ (j capture:ℕ),j<capture → ¬j+1<capture→j+1=capture by exact (zc (fun w0=>(zx (j) (zs (ℕ)) (fun w1 w2=>(zx (g.1) (zs (ℕ)) (fun w3 w4=>(zp (h) (plt w2 w4) (fun w5 w6=>(zp (d) (zn (plt (pa (w2.reidx w5) (zs (1))) (w4.reidx w5))) (fun w7 w8=>(zb (zf (ze (pa ((w2.reidx w5).reidx w7) (zs (1))) ((w4.reidx w5).reidx w7)) (fun w9=>(@q7 ((fun i=>w1 (w5.run i)) (w7.run w9)) ((fun i=>w3 (w5.run i)) (w7.run w9)) (w6 (w7.run w9)) (w8 w9))))))))))))))));intro j capture h d;omega
      unfold b;rw [←l];simp only [hnatCast_add,hnatCast_one,hnatCast_zero,zero_mul];ring
  · rw [ite_eq_right h,ite_eq_right (by (suffices q7:∀ (j capture:ℕ), ¬j<capture → ¬j+1<capture by exact (zc (fun w0=>(zx (j) (zs (ℕ)) (fun w1 w2=>(zx (g.1) (zs (ℕ)) (fun w3 w4=>(zp (h) (zn (plt w2 w4)) (fun w5 w6=>(zb (zf (zn (plt (pa (w2.reidx w5) (zs (1))) (w4.reidx w5))) (fun w7=>(@q7 (w1 (w5.run w7)) (w3 (w5.run w7)) (w6 w7))))))))))))));intro j capture h;omega)]
lemma sumRows {I:NSA.Obj} {f:I → g.Row→G.R} (h:Legal f) :
    Legal (fun i=>Scale.sum (f i)):=legal_fun fun P _ hi =>
  (((Scale.legal_sum P).app (legal_auto g.Row P)).app (plot_proof _)).app (h.map hi)
private lemma evalRow (F:fixed ℝ→G.R) (l:Legal F) (p:fixed ℕ) :
    Legal (fun i:g.Row=>F (g.mark p (hval i))):=legal_fun fun P _ hi =>
  l.map ((g.legal_mark.map (legal_auto p P)).app (legal_hval.map hi))
private lemma telescope (F:(fixed ℝ)→G.R) (l:Legal F) :
    Scale.sum (fun p:g.Shift=>Scale.sum (fun i:g.Row =>
      F (g.mark (hval p+1) (hval i)) - F (g.mark (hval p) (hval i)))) =
      F g.b - F g.a:=by
  have a:g.mark 0 0=g.a:=by
    unfold mark
    split
    · simp
    · rename_i h;have:g.n=0:=by (suffices q7:∀ (capture:ℕ), ¬0<capture→capture=0 by exact (zc (fun w0=>(zx (g.1) (zs (ℕ)) (fun w1 w2=>(zp (h) (zn (plt (zs (0)) w2)) (fun w3 w4=>(zb (zf (ze (w2.reidx w3) (zs (0))) (fun w5=>(@q7 (w1 (w3.run w5)) (w4 w5))))))))))));intro capture h;omega
      simp [b,this]
  have b:g.mark 0 (g.n+1)=g.b:=by rw [mark,ite_eq_right (by (suffices q7:∀ (capture:ℕ), ¬capture+1<capture by exact (zc (fun w0=>(zx (g.1) (zs (ℕ)) (fun w1 w2=>(zb (zf (zn (plt (pa w2 (zs (1))) w2)) (fun w3=>(@q7 (w1 w3))))))))));intro capture;omega)]
  rw [← a, ← b]
  have d:Legal (fun j=>F (g.mark 0 j)):=by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (l w1) (Plot.app (Plot.app (legal_mark g w1) (legal_auto _ w1)) w4)))))
  rw [← d.sum_step]
  have q:Legal (fun p=>Scale.sum (fun i:g.Row=>F (g.mark p (hval i)))) :=
    g.sumRows (legal_fun fun _ _ hp=>plot_fun fun _ r _ hi =>
      l.map ((g.legal_mark.map (hp.reindex r)).app (legal_hval.map hi)))
  have y:=q.sum_step g.k
  refine Eq.trans ?_ (y.trans ?_)
  · apply congrArg Scale.sum
    funext p
    exact Scale.sum_sub (g.evalRow F l _) (g.evalRow F l _)
  · rw [← Scale.sum_sub (g.evalRow F l g.k) (g.evalRow F l 0)]
    apply congrArg Scale.sum
    funext i
    rw [g.mark_next]
lemma fee (f:g.Shift→G.R) (l:Legal f:=by assumption) :
    g.ht*ravg f=Scale.sum (fun p=>g.err*f p):=by
  have c:hcard g.Shift=g.k:=hcard_hFin _
  have d:g.ht/G.res (hcard g.Shift)=g.err:=by
    rw [c]
    unfold ht err error
    exact (Scale.res_div g.mh g.mk' g.nk).symm
  letI:Testable g.Shift:=Scale.Small.testable G _
  rw [ravg,rexpect_unif l, ← mul_div_assoc,mul_div_right_comm,d]
  exact (Scale.sum_mul g.err l).symm
private lemma sum_bound {I:NSA.Obj} [G.Small I] {a b c:I→G.R}
    (ha:Legal a) (hb:Legal b) (hc:Legal c)
    (h:∀ i, |a i - b i| ≤ -c i) :
    |Scale.sum a - Scale.sum b| ≤ -Scale.sum c:=by
  rw [abs_le,neg_neg]
  constructor
  · rw [← Scale.sum_sub ha hb]
    refine Scale.sum_mono hc (legal_bin Scale.legal_sub ha hb) ?_
    intro i
    simpa only [neg_neg] using (abs_le.mp (h i)).1
  · have e:=Scale.sum_mono ha (legal_bin Scale.legal_sub hb hc)
      (fun i=>by linarith only [(abs_le.mp (h i)).2])
    rw [Scale.sum_sub hb hc] at e
    linarith only [e]
private lemma delta (F:fixed ℝ→G.R) (l:Legal F) :
    Legal (fun (p:g.Shift) (i:g.Row) =>
      F (g.mark (hval p+1) (hval i)) - F (g.mark (hval p) (hval i))):=by
  refine legal_fun fun _ _ hp=>plot_fun fun I r _ hi => ?_
  have x:=legal_hval.map (hp.reindex r)
  have y:=legal_hval.map hi
  exact (Scale.legal_sub.map (l.map ((g.legal_mark.map
    (Lift.plot_map₂ (· + ·) x (legal_auto (1:fixed ℕ) I))).app y))).app
      (l.map ((g.legal_mark.map x).app y))
lemma quadrature (F P:(fixed ℝ)→G.R) (r:g.Shift → g.Row→G.R)
    (h:∀ p i,hval i<g.n →
      ∀ t,t=g.line p (hval i) → g.a≤t→t+g.error≤g.b →
        |g.err*r p i - (F (t+g.error)-F t)| ≤ P t - P (t+g.error))
    (stop:∀ p i, ¬ hval i<g.n → r p i=0)
    (l:Legal F:=by assumption) (m:Legal P:=by assumption) (n:Legal r:=by assumption) :
    |g.ht*ravg (fun p=>Scale.sum (r p)) - (F g.b - F g.a)| ≤ P g.a - P g.b:=by
  rw [g.fee (fun p=>Scale.sum (r p)) (g.sumRows n), ← g.telescope F l,
    ← neg_sub (P g.b), ← g.telescope P m]
  suffices s:∀ p i, |g.err*r p i - (F (g.mark (hval p+1) (hval i)) -
      F (g.mark (hval p) (hval i)))| ≤ -(P (g.mark (hval p+1) (hval i)) -
      P (g.mark (hval p) (hval i))) by
    have lf:=g.delta F l
    have lp:=g.delta P m
    refine sum_bound (legal_bin Scale.legal_mul (legalK g.err) (g.sumRows n))
      (g.sumRows lf) (g.sumRows lp) ?_
    intro p
    have z:=n.app (legal_auto p)
    rw [← Scale.sum_mul g.err z]
    exact sum_bound (legal_bin Scale.legal_mul (legalK g.err) z)
      (lf.app (legal_auto p)) (lp.app (legal_auto p)) (s p)
  intro p i
  by_cases ok:hval i<g.n
  · rw [g.mark_step _ _ ok,neg_sub,g.mark_cast,ite_eq_left ok]
    refine h p i ok _ rfl ?_ ?_
    · exact (le_add_of_nonneg_right (mul_nonneg (trop_hnatCast _) g.nn)).trans
        (le_add_of_nonneg_right (g.error_range p).1)
    · have u:(hval p:(fixed ℝ))+1≤g.k:=by
        simpa only [hnatCast_add,hnatCast_one] using
          (hnatCast_le (α:=ℝ)).mpr (finBound p).2
      have v:(hval i:(fixed ℝ))+1≤g.n:=by
        obtain ⟨q,A,B,ha,hb⟩:=pair_rep_hy (hval i) g.n
        exact (ple (pa (phnat (α:=ℝ) ha) (po _)) (phnat (α:=ℝ) hb)).mpr
          (((plt ha hb).mp ok).mono fun _ h=>by exact_mod_cast Nat.succ_le_of_lt h)
      have k:(g.k:(fixed ℝ))*g.error=g.h:=mul_div_cancel₀ _ g.kp.ne'
      have e:=g.error_nn
      unfold line b
      linarith only [k,mul_le_mul_of_nonneg_right u e,mul_le_mul_of_nonneg_right v g.nn]
  · simp [mark,ok,stop p i ok]
end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth Filter NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog
variable {x y:(fixed ℝ)}
private lemma posExpPrecision (x:Hy ℝ):0<hexp x:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy x
  exact (plt (pz j) (rep_map Real.exp h)).mpr (Eventually.of_forall fun _=>Real.exp_pos _)
private lemma step (hA:(Grow 2 x (hexp y))) (hB:(Grow 2 (hexp y) x)) (hx:0<x)
    (hy:0<y) (hY:(Much 2 1 y)) :
    (Grow 2 (hlog x) y)∧(Grow 2 y (hlog x))∧0<hlog x:=by
  have pos:=posExpPrecision y
  have big:=(hexp_fast y hy hY).toWeaker
  have huge:=big.trans_grow hB
  have sqaux {x z:Hy ℝ} (h:Grow 2 z x) (hp:0<x) (hg:Much 2 1 x):z≤x^2:=by
    have q:=hg.mul_cancel_right hp.ne'
    rw [one_mul] at q
    rw [sq];exact ((h.trans_much q).lt_bound (mul_pos hp hp)).le
  have l:=sqaux hB hx huge
  have r:=sqaux hA pos big
  have a:y≤2*hlog x:=by
    obtain ⟨j,a,b,u,v⟩:=pair_rep_hy x y
    apply (ple v (pm (rep_std j (2:ℝ)) (rep_map Real.log u))).mpr
    filter_upwards [(ple (rep_map Real.exp v) (pnp 2 u)).mp l] with i hi
    simpa using Real.log_le_log (Real.exp_pos _) hi
  have p:0<x:=by (assumption)
  have b:hlog x≤2*y:=by
    obtain ⟨j,a,b,u,v⟩:=pair_rep_hy x y
    apply (ple (rep_map Real.log u) (pm (rep_std j (2:ℝ)) v)).mpr
    filter_upwards [(ple u (pnp 2 (rep_map Real.exp v))).mp r,(plt (pz j) u).mp p] with i hi hp
    simpa using Real.log_le_log hp hi
  have q:0<hlog x:=by linarith only [hy,a]
  exact ⟨(Grow.of_nonneg_le q.le b).trans ((Grow.twoBound _).leftOne _),
    (Grow.of_nonneg_le hy.le a).trans ((Grow.twoBound _).leftOne _),q⟩
lemma log_horizon:(Grow 2 (hlog horizonH) logHorizonCore) ∧
    (Grow 2 logHorizonCore (hlog horizonH))∧0<hlog horizonH:=by
  have p:=logHorizonCore_pos
  have t:=Slack_horizon_gap (show 0<1 from by decide)
  have pp:=posExpPrecision logHorizonCore
  have b:=hexp_fast _ p (by (exact Much.toWeaker t))
  have h:=horizonH_bounds
  have hp:=pp.trans_le h.1
  apply step _ (Grow.of_nonneg_le pp.le h.1) hp p t.toWeaker
  exact (Grow.of_nonneg_le hp.le h.2).trans ((Grow.refl _).add (Grow.notSmall (b.le_one pp)))
lemma log2_horizon :
    (Grow 2 (hlog (hlog horizonH)) ((Qbits 510000000:(fixed ℝ)))) ∧
    (Grow 2 ((Qbits 510000000:(fixed ℝ))) (hlog (hlog horizonH))) ∧
    0<hlog (hlog horizonH):=by
  have h:=log_horizon
  unfold logHorizonCore at h
  have q:=logQ_large 510000000
  have qb:=Qbits_cmp 510000000
  let z:=hlog (Q 510000000)
  have p:0<z:=q.1
  have b:Grow (2:Hy ℝ) z (57/100000*z):=by
    refine ⟨11,?_⟩
    rw [abs_of_pos p,abs_of_pos (mul_pos (by norm_num:(0:Hy ℝ)<57/100000) p),abs_of_pos zero_lt_two,max_self]
    linarith only [p]
  have hz:0<57/100000*z:=mul_pos (by norm_num) p
  have t:=step h.1 h.2.1 h.2.2 hz (q.2.1.trans_grow b)
  have ua:=Grow.of_nonneg_le (g:=(2:Hy ℝ)) hz.le (show 57/100000*z≤z by linarith only [p])
  have ub:=Grow.of_nonneg_le (g:=(2:Hy ℝ)) p.le qb.1
  have uc:=Grow.of_nonneg_le (g:=(2:Hy ℝ)) (p.le.trans qb.1) qb.2
  exact ⟨t.1.trans (ua.trans ub),uc.trans (((Grow.twoBound _).leftOne _).trans (b.trans t.2.1)),t.2.2⟩
private lemma expTwoPrecision (n:Hy ℕ):hexp ((n:Hy ℝ)*hlog 2)=((2^n:Hy ℕ):Hy ℝ):=by
  obtain ⟨j,a,h⟩:=exists_rep_hy n
  apply ((rep_map Real.exp (pm (phnat (α:=ℝ) h) (rep_map Real.log (rep_std j (2:ℝ))))).eq_iff
    (phnat (α:=ℝ) (ppow (rep_std j (2:ℕ)) h))).mpr
  apply Eventually.of_forall
  intro i
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  norm_cast
private lemma oraclePower (i:ℕ) :
    hexp ((idx:Hy ℝ)^(i+1)*hlog 2)=Qbits i:=by
  rw [← hnatCast_pow]
  exact expTwoPrecision _
private lemma powPrecision (i:ℕ) :
    Grow (2:Hy ℝ) idx ((idx:Hy ℝ)^(i+1)*hlog 2) ∧
    Grow (idx:Hy ℝ) ((idx:Hy ℝ)^(i+1)*hlog 2) 1∧0<(idx:Hy ℝ)^(i+1)*hlog 2:=by
  let X:=(idx:Hy ℝ)^(i+1)
  have e:(idx:Hy ℝ)≤X:=le_self_pow₀ (idx_growth.2.1.le_one idx_growth.1) (Nat.succ_ne_zero _)
  have p:0<X:=idx_growth.1.trans_le e
  have u:Grow (idx:Hy ℝ) X 1:=by
    simpa only [one_pow] using (Grow.selfBound (idx:Hy ℝ)).pow (i+1)
  have hp:=mul_pos p (show 0<hlog 2 by linarith only [hlog_two.1])
  have l:(idx:Hy ℝ)≤2*(X*hlog 2):=e.trans (by linarith only [mul_le_mul_of_nonneg_left hlog_two.1 p.le])
  exact ⟨(Grow.of_nonneg_le idx_growth.1.le l).trans ((Grow.twoBound _).leftOne _),
    u.boundedBy hp.le (mul_le_of_le_one_right p.le hlog_two.2),hp⟩
lemma log3_horizon :
    (Grow 2 ((idx:(fixed ℝ))) (hlog (hlog (hlog horizonH)))) ∧
    (Grow ((idx:(fixed ℝ))) (hlog (hlog (hlog horizonH))) 1) ∧
    0<hlog (hlog (hlog horizonH)):=by
  have h:=log2_horizon
  rw [← oraclePower] at h
  have u:=powPrecision 510000000
  have r:=step h.1 h.2.1 h.2.2 u.2.2 (idx_growth.2.1.trans_grow u.1)
  exact ⟨u.1.trans r.2.1,(r.1.expand (Grow.twoBound _)).trans u.2.1,r.2.2⟩
private lemma slow (hx:1<x) (b:(Grow ((idx:(fixed ℝ))) x 1)):0<hlog x∧(Much 2 (hlog x) ((idx:(fixed ℝ)))):=by
  have p:0<hlog x:=by
    obtain ⟨j,a,h⟩:=exists_rep_hy x
    exact (plt (pz j) (rep_map Real.log h)).mpr (((plt (rep_std j (1:ℝ)) h).mp hx).mono fun _ e=>Real.log_pos e)
  have e:hexp (hlog x)=x:=by
    obtain ⟨j,a,h⟩:=exists_rep_hy x
    exact ((rep_map Real.exp (rep_map Real.log h)).eq_iff h).mpr (((plt (rep_std j (1:ℝ)) h).mp hx).mono fun _ e=>Real.exp_log (zero_lt_one.trans e))
  refine ⟨p,fun h => ?_⟩
  have q:=hexp_fast _ p (idx_growth.2.1.trans_grow h)
  rw [e] at q
  exact q (b.expand (h.expand (Grow.twoBound _) |>.trans (Grow.selfBound _)))
open Oracle
lemma slack_precision:(Much (Slack 1) 1 precision):=by
  let l:=hlog (hlog horizonH)
  have f:=log2_horizon
  change (Grow 2 l _)∧(Grow 2 _ l)∧0<l at f
  have m:=log3_horizon
  change (Grow 2 _ (hlog l))∧(Grow _ (hlog l) 1)∧0<hlog l at m
  have u:=idx_growth.2.1.trans_grow m.1
  have s:=slow (u.gt_one m.2.2) m.2.1
  have pos:=posExpPrecision (l/hlog (hlog l))
  have g:(Much (Slack 1) 1 (hexp (l/hlog (hlog l)))):=by
    rw [← exp_ln_Slack]
    apply hexp_gap
    · rw [exp_ln_Slack];(exact Much.le_two (Slack_growth 1).right.left (Slack_growth 1).left)
    · exact div_pos f.2.2 s.1
    · let d:=hlog (hlog l)
      let j:=(idx:Hy ℝ)
      have jp:0<j:=idx_growth.1
      have dp:0<d:=s.1
      have lp:0<l:=f.2.2
      have a:0≤hlog (Slack 1):=by
        linarith only [trop_hnatCast (Slackbits 1),(Slackbits_growth 1).2]
      have c:=(ln_Slack_bound 1).1
      rw [pow_one] at c
      have cmp:Grow (2:Hy ℝ) (hlog (Q 510000000)) l :=
        (Grow.of_nonneg_le (logQ_large _).1.le (Qbits_cmp _).1).trans f.2.1
      have cb:=cmp.mul (Grow.refl j⁻¹)
      rw [←div_eq_mul_inv,←div_eq_mul_inv] at cb
      have sm:=s.2.mul_cancel_right (show l/(j*d)≠0 from (div_pos lp (mul_pos jp dp)).ne')
      change Much 2 (d*(l/(j*d))) (j*(l/(j*d))) at sm
      rw [show d*(l/(j*d))=l/j by field_simp,show j*(l/(j*d))=l/d by field_simp] at sm
      exact (Grow.of_nonneg_le a c).trans_much (cb.trans_much sm)
  change (Much (Slack 1) 1 (max 2 (hexp (l/hlog (hlog l)))))
  exact g.trans_grow (Grow.of_nonneg_le pos.le (le_max_right ..))
lemma low_slack {j} (h:0<j):Oracle.Low (SlackS j):=by
  rcases Nat.eq_or_lt_of_le (show 1≤j from h) with rfl|k
  · exact slack_precision.shrink (SlackS_cmp 1).1
  · exact slack_precision.shrink ((SlackS_cmp j).1.expand (Grow.of_not_flip (Slack_gap k)))
lemma cloud_thin:Oracle.Thin (Cloud 1):=by
  have:2≤precision:=le_max_left ..
  apply hexp_gap
  · change 2≤Cloud 1;(exact Much.le_two (Cloud_growth 1).right.left (Cloud_growth 1).left)
  · exact zero_lt_two.trans_le this
  · (exact Much.scaleLess slack_precision)
end ScaleSeq
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Stage
open Classical
variable {X Y:V.Flag} {s:Stage X Y}
lemma Eval.moment {A:V.Flag} {f:Fn} {a:V.Sub} {p:Pred}
    (h:s.Eval A f) (m:s.Mark a p) :
    s.Val (A.moment a) (fun x y=>if p x y then f x y else 0):=by
  obtain ⟨u,e⟩:=h
  have l:=Frame.Marks.legal m
  refine ⟨fun i=>if s.run p i then u.res i else 0,by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_ite (Plot.app (l w1) w4) (Plot.app (Frame.Code.legal_res u w1) w4) (legal_auto _ w1))))),?_,?_⟩
  · rw [u.moment m]
    congr 1;funext i;split <;> simp [*]
  · intro i;dsimp only [run] at *; rw [← e]
    split
    · exact ⟨u.mod i,if_pos (by assumption)⟩
    · exact ⟨G.mod_zero,(if_neg (by assumption)).trans Scale.res_zero.symm⟩
end Stage
namespace Flag
def wiggle (X:V.Flag) (A):=(X⊔0).moment A - (X⊓0).moment A
lemma legal_wiggle:Legal (@wiggle G κ C):=by unfold wiggle;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Scale.legal_sub w9) (Plot.app (Plot.app (Plot.app (legal_moment w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (Plot.app (legal_sup w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) (Plot.app (legal_zero w9) ((w4.reindex w6).reindex w10)))) w12)) (Plot.app (Plot.app (Plot.app (legal_moment w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (Plot.app (legal_inf w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) (Plot.app (legal_zero w9) ((w4.reindex w6).reindex w10)))) w12)))))))))
variable (X Z:V.Flag)
private lemma wiggleVal {s:Stage X Z} (t:fixed ℝ) :
    s.Val (X.wiggle (Z.cut t)) (fun x z=>if t≤z then |x| else 0):=by
  have u:=Stage.Eval.x s
  have o:=Stage.Eval.zero s
  have c:=(Stage.Eval.y s).cut t
  refine (((u.sup o).moment c).sub ((u.inf o).moment c)).congr _ ?_
  intro x z
  by_cases e:t≤z
  · rw [if_pos e,if_pos e,if_pos e]
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,min_eq_right h,sub_zero,abs_of_nonneg h]
    · rw [max_eq_right h,min_eq_left h,zero_sub,abs_of_nonpos h]
  · simp [e]
lemma wiggle_range (a b:(fixed ℝ)) :
    X.wiggle (Z.cut a) - X.wiggle (Z.cut b)≤X.d₁ 0:=by
  let s:=stageOf X Z
  refine s.finish (Stage.le ((wiggleVal X Z a).sub (wiggleVal X Z b))
    ((Stage.Eval.x s).d₁ (Stage.Eval.zero s))) ?_
  intro x z _ _
  rw [sub_zero]
  split_ifs <;> linarith only [abs_nonneg x]
lemma wiggle_cell {a t d:(fixed ℝ)} (m:G.Mod a) (l:G.Mod t) (e:G.Mod d)
    (p:a≤t) (n:0≤d) :
    |G.res' d e*X.moment (Z.cut t) -
      (X.pair (Z.clamp a (t+d) m (l.add e)) - X.pair (Z.clamp a t m l))| ≤
      G.res' d e*X.wiggle (Z.cut t) - G.res' d e*X.wiggle (Z.cut (t+d)):=by
  let s:=stageOf X Z
  have u:=Stage.Eval.x s
  have v:=Stage.Eval.y s
  have c:=Stage.scalar_rep d e
  refine s.finish (Stage.goal_abs (((u.moment (v.cut t)).mul_l c).sub
    ((u.pair (v.clamp a (t+d) m (l.add e))).sub (u.pair (v.clamp a t m l))))
    (((wiggleVal X Z t).mul_l c).sub ((wiggleVal X Z (t+d)).mul_l c))) ?_
  intro x z _ _
  have k:=le_add_of_nonneg_right (a:=t) n
  by_cases h:t≤z
  · rw [if_pos h,if_pos h,max_eq_left (p.trans h),min_eq_right h]
    by_cases b:t+d≤z
    · rw [if_pos b,min_eq_right b,sub_self]
      ring_nf
      simp
    · have r:=(not_le.mp b).le
      rw [if_neg b,min_eq_left r,mul_zero,sub_zero,
        show d*x - (x*z - x*t)=(t+d-z)*x by ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr r)]
      exact mul_le_mul_of_nonneg_right (by linarith only [h]) (abs_nonneg x)
  · have q:=max_le (le_of_not_ge h) p
    rw [if_neg h,if_neg h,if_neg (mt (fun b=>k.trans b) h),min_eq_left q,
      min_eq_left (q.trans k)]
    simp
end Flag
namespace Bins
variable (g:Bins G) (X Z:V.Flag)
lemma moments :
    |g.ht*ravg (fun p=>Scale.sum (fun i=>X.moment (g.part p Z i).lo)) -
      (X.pair (g.trim Z) - G.res g.a*X.tr)| ≤ g.err*X.d₁ 0:=by
  have m (t:(fixed ℝ)):G.Mod (max g.a (min t g.b)) :=
    mod_of_bounds g.ma g.mb (le_max_left ..) (max_le g.ab (min_le_right ..))
  let F t:=X.pair (Z.clamp g.a _ g.ma (m t))
  have q (t:(fixed ℝ)) (l:g.a≤t) (h:t≤g.b) (mt:G.Mod t) :
      F t=X.pair (Z.clamp g.a t g.ma mt):=by
    unfold F
    simp only [min_eq_left h,max_eq_right l]
  have qa:F g.a=G.res g.a*X.tr:=by
    rw [q _ le_rfl g.ab g.ma]
    have eq:Z.clamp g.a g.a g.ma g.ma=V.const g.a g.ma:=by
      apply Flag.ext
      intro t
      rw [Flag.cut_clamp,Flag.cut_const]
      by_cases h:g.a<t
      · rw [if_pos h,if_neg h.not_ge]
      · rw [if_neg h,if_pos (le_of_not_gt h),if_pos (le_of_not_gt h)]
    rw [eq,Flag.pair_const]
  have qb:F g.b=X.pair (g.trim Z):=by
    exact q _ g.ab le_rfl g.mb
  have lf:Legal F:=by
    refine legal_fun fun I _ ht => ?_
    have va:=legal_auto V I
    have cf:=((((Flag.legal_clamp I).app va).app (legal_auto Z I)).app
      (legal_auto g.a I)).app (Lift.plot_map₂ max (legal_auto g.a I)
        (Lift.plot_map₂ min ht (legal_auto g.b I)))
    exact (((Flag.legal_pair I).app va).app (legal_auto X I)).app
      ((cf.app (plot_proof _)).app (plot_proof _))
  have lw:Legal (fun t=>g.err*X.wiggle (Z.cut t)) :=
    legal_fun fun I _ ht=>(Scale.legal_mul.map (legal_auto g.err I)).app
      ((((Flag.legal_wiggle I).app (legal_auto V I)).app (legal_auto X I)).app
        ((((Flag.legal_cut I).app (legal_auto V I)).app (legal_auto Z I)).app ht))
  have lx:Legal (fun p i=>X.moment (g.part p Z i).lo) :=
    legal_fun fun _ _ hp=>plot_fun fun I r _ hi =>
      (((Flag.legal_moment I).app (legal_auto V I)).app (legal_auto X I)).app
        (((Sector.legal_lo I).app (legal_auto V I)).app
          (((((g.legal_part I).app (legal_auto V I)).app
            (hp.reindex r)).app (legal_auto Z I)).app hi))
  rw [←qa,←qb]
  apply (g.quadrature F (fun t=>g.err*X.wiggle (Z.cut t))
    (fun p i=>X.moment (g.part p Z i).lo) ?_ ?_ lf lw lx).trans
  · rw [← mul_sub];exact mul_le_mul_of_nonneg_left (X.wiggle_range ..) g.err_nn
  · intro p i hi t e l u
    have n:=g.error_nn
    have nt:t≤t+g.error:=le_add_of_nonneg_right n
    have mt:=mod_of_bounds g.ma g.mb l (nt.trans u)
    rw [q t l (nt.trans u) mt,
      q (t+g.error) (l.trans nt) u (mt.add g.me),
      show (g.part p Z i).lo=Z.cut t by
        change g.post p Z (hval i+1)=_
        rw [post_succ,ite_eq_left hi,e]]
    exact X.wiggle_cell _ _ _ _ l n
  · intro p i h
    change X.moment (g.post p Z (hval i+1))=_
    rw [post_succ,ite_eq_right h,Flag.moment_bot]
end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def double (x y:P.T):=P.lat x⊓P.lat y
lemma lat_double (x y:P.T):P.lat (x*y)≤P.double x y :=
  le_inf (P.lat_mono (dvd_mul_right ..)) (P.lat_mono (dvd_mul_left ..))
variable {P} {x y:P.T} {a b:P.F} {L M:P.Lattice}
namespace Fork
variable (h:P.Fork x y)
include h
lemma goes (ha:a∈P.lat x):P.focusOn x y*a∈P.double x y :=
  ⟨(P.on_lat x).of_eq (by simp [h.focus]) ha,
    (P.on_lat y).of_zero (by simp [h.focus])⟩
lemma lands:P.focusOn x y*a∈P.lat (x*y)↔a∈P.cut x y:=by
  rw [mem_lat,mem_cut]
  constructor
  · rintro ⟨t,e⟩
    have ey:=P.atX_mono (dvd_mul_left y x) e.symm
    rw [map_mul,h.focus.2,zero_mul,P.atX_ι_zero h.right] at ey
    obtain ⟨t,rfl⟩:=ey
    exact ⟨t,by simpa only [map_mul,h.focus.1,one_mul]
      using P.atX_mono (dvd_mul_right x y) e⟩
  · rintro ⟨t,e⟩
    exact ⟨y*t,h.combine (by rw [map_mul,h.focus.1,one_mul,e])
      (by simp [h.focus,P.atX_self])⟩
lemma onto (ha:a∈P.double x y) :
    ∃ z∈P.lat x,a - P.focusOn x y*z∈P.lat (x*y):=by
  obtain ⟨t,e⟩:=P.mem_lat.mp ha.2
  refine ⟨a - P.ι t,sub_mem ha.1 (P.ι_lat _ _),P.mem_lat.mpr ⟨t,h.combine ?_ ?_⟩⟩
  · simp [h.focus]
  · rw [map_sub,map_mul,h.focus.2,zero_mul,sub_zero,e]
lemma rix_double :
    rix (P.lat (x*y)) (P.double x y)=mult x y:=by
  rw [← P.rix_cut h.left]
  symm
  exact rix_via ((P.focusOn x y)•LinearMap.id)
    (fun _ _=>h.lands.symm) (fun _=>h.goes) (fun _=>h.onto)
lemma joint :
    P.focusOn x y*a+P.focusOn y x*b∈P.lat (x*y) ↔
      ∃ z∈P.lat (x*y),P.atX x z=P.atX x a∧P.atX y z=P.atX y b:=by
  constructor
  · exact fun e=>⟨_,e,by simp [h.focus,h.symm.focus]⟩
  · rintro ⟨z,g,l,r⟩
    exact (P.on_lat _).of_eq (h.combine (by simp [h.focus,h.symm.focus,l])
      (by simp [h.focus,h.symm.focus,r])) g
lemma rix_relax (k:P.lat y≤L) :
    rix (P.lat (x*y)) (P.lat x⊓L)=mult x y*rix (P.lat y) L:=by
  have m:=(P.on_lat y).mono k
  have i:rix (P.double x y) (P.lat x⊓L)=rix (P.lat y) L:=by
    refine rix_via LinearMap.id
      (fun _ e=>⟨fun g=>g.2,fun g=>⟨e.1,g⟩⟩) (fun _ e=>e.2) ?_
    intro z hz
    obtain ⟨w,l,r⟩:=h.glue 0 z
    refine ⟨w,⟨(P.on_lat _).of_eq l (zero_mem _),m.of_eq r hz⟩,(P.on_lat _).of_zero ?_⟩
    simp [r]
  rw [← i, ← h.rix_double]
  exact (rix_mul (P.lat_double x y) (inf_le_inf le_rfl k)).symm
end Fork
end OAI.NumberTheory.RankCircuits.WPrism
end
