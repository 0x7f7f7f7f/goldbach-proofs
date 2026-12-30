import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Particle_Ledger
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P018
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P021
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P022
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P031
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P033
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
def apart (a a':V.Sub) :=
  (a⊓a').dim+(V.dim - (a⊔a').dim)
def bad (a a' b b' c:V.Sub) :=
  apart a a'+apart b b'+(V.dim - (a'⊔(a⊓b')⊔(a⊓b⊓c)).dim)
lemma legal_apart:Legal (@apart G κ C):=by unfold apart;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Scale.legal_add w9) (Plot.app (Plot.app (HX.Obj.Sub.legal_dim w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12))) (Plot.app (Plot.app (Scale.legal_sub w9) (Plot.app (HX.Obj.legal_dim w9) ((w4.reindex w6).reindex w10))) (Plot.app (Plot.app (HX.Obj.Sub.legal_dim w9) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_sup w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12)))))))))))
lemma legal_bad:Legal (@bad G κ C):=by unfold bad;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ w20=>(plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Scale.legal_add w21) (Plot.app (Plot.app (Scale.legal_add w21) (Plot.app (Plot.app (Plot.app (legal_apart w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (((w12.reindex w14).reindex w18).reindex w22))) (Plot.app (Plot.app (Plot.app (legal_apart w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((w16.reindex w18).reindex w22)) (w20.reindex w22)))) (Plot.app (Plot.app (Scale.legal_sub w21) (Plot.app (HX.Obj.legal_dim w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22))) (Plot.app (Plot.app (HX.Obj.Sub.legal_dim w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_sup w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_sup w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (((w12.reindex w14).reindex w18).reindex w22)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (w20.reindex w22)))) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) ((w16.reindex w18).reindex w22))) w24))))))))))))))))))
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
variable {A B D H:kx.Wire}
namespace Zone
open Knobs
lemma image_comp (U:C.Zone A) (g:kx.Arr B D) (f:kx.Arr A B) :
    U.image (g.comp f)=(U.image f).image g:=by
  apply Zone.ext;intro x;simp [mem_image]
@[simp] theorem image_id (U:C.Zone A):U.image (Knobs.id _)=U:=by
  apply Zone.ext;intro x;simp [mem_image]
lemma image_prod (U:C.Zone A) (V:C.Zone B) (f:kx.Arr A D) (g:kx.Arr B H) :
    (U.prod V).image (f.prod g)=(U.image f).prod (V.image g):=by
  apply Zone.ext;intro z
  simp only [mem_image,mem_prod,act_prod]
  constructor
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨_,hx,by simp⟩,⟨_,hy,by simp⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨x.pair y,by simp [hx,hy,ex,ey]⟩
end Zone
lemma IsWeight.image_retract {w:∀ {A},C.Zone A→G.R} (hw:IsWeight (@w))
    (U:C.Zone A) (f:kx.Arr A B) (g:kx.Arr B A)
    (h:g.comp f=Knobs.id _):w (U.image f)=w U:=by
  apply le_antisymm (hw.image_le ..)
  simpa only [←Zone.image_comp,h,Zone.image_id] using hw.image_le (U.image f) g
namespace Zone
variable [G.Small I] {W Z:I→kx.Wire}
  (U:∀ i,C.Zone (W i)) (f:∀ i,kx.Arr (W i) (Z i))
lemma ker_block (hW:Legal W:=by exact (fun w0=>(hW w0))) (hZ:Legal Z:=by exact (fun w0=>(hZ w0)))
    (hU:Legal U:=by exact (fun w0=>(hU w0))) (hf:Legal f:=by exact (fun w0=>(hf w0))) :
    (pi U).ker (Knobs.block f)=pi (fun i=>(U i).ker (f i)):=by
  have hK:Legal (fun i=>(U i).ker (f i)) :=
    legal_fun fun J _ a=>((((legal_ker J).app ((hW J).app a)).app ((hZ J).app a)).app
      ((hU J).app a)).app ((hf J).app a)
  apply Zone.ext;intro x
  simp [mem_pi hW hU,mem_pi hW hK]
  constructor
  · rintro ⟨hx,e⟩ i
    have:=congrArg (fun p=>p.eval i) e
    exact ⟨hx i,by simpa [Pin.eval_act_block hW hZ hf] using this⟩
  · exact fun h=>⟨fun i=>(h i).1,Pin.pi_ext (fun i=>by simpa [Pin.eval_act_block hW hZ hf] using (h i).2) hZ⟩
lemma image_block (hW:Legal W:=by assumption) (hZ:Legal Z:=by assumption)
    (hU:Legal U:=by assumption) (hf:Legal f:=by assumption) :
    (pi U).image (Knobs.block f)=pi (fun i=>(U i).image (f i)):=by
  have hK:Legal (fun i=>(U i).ker (f i)) :=
    legal_fun fun J _ a=>((((legal_ker J).app ((hW J).app a)).app ((hZ J).app a)).app
      ((hU J).app a)).app ((hf J).app a)
  have hL:Legal (fun i=>(U i).image (f i)) :=
    legal_fun fun J _ a=>((((legal_image J).app ((hW J).app a)).app ((hZ J).app a)).app
      ((hU J).app a)).app ((hf J).app a)
  apply eq_of_le_of_dim_ge
  · rw [image_le_iff]
    simp [mem_pi hW hU,mem_pi hZ hL,Pin.eval_act_block hW hZ hf]
    exact fun x hx i=>act_mem_image _ (hx i)
  · apply le_of_eq
    have ht:=(pi U).dim_ker_add_image (Knobs.block f)
    rw [ker_block U f] at ht
    apply add_left_cancel (a:=(pi fun i=>(U i).ker (f i)).dim)
    rw [ht]
    rw [dim_pi _ hW hU,dim_pi _ hW hK,dim_pi _ hZ hL]
    rw [←Scale.sum_add (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (legal_dim w1) (Plot.app (hW w1) w4)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ker w1) (Plot.app (hW w1) w4)) (Plot.app (hZ w1) w4)) (Plot.app (hU w1) w4)) (Plot.app (hf w1) w4))))))) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (legal_dim w1) (Plot.app (hZ w1) w4)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image w1) (Plot.app (hW w1) w4)) (Plot.app (hZ w1) w4)) (Plot.app (hU w1) w4)) (Plot.app (hf w1) w4)))))))]
    simp [dim_ker_add_image]
end Zone
end HX
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Params
variable (z:Params)
def step (p:HPrime) (x:(fixed ℝ)):(fixed ℕ) :=
  (Prog.read ((_:(_:(_:PUnit.{1})×ℝ)×ℕ)×Nat.Primes) (fun ρ=>ℕ) (fun ρ => ⌈ρ.1.1.2 * ↑ρ.1.2/Real.log ↑↑ρ.2⌉₊) (push _ (fun ρ=>Nat.Primes) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℝ) _ Prog.empty (x)) (z.n)) (p)) _ (zc (fun w0=>(zx (z.n) (zs (ℕ)) (fun w1 w2=>(zx (p) (zs (Nat.Primes)) (fun w3 w4=>(zx (x) (zs (ℝ)) (fun w5 w6=>(zb (zg (zm (zm (zm zk w6) w2) w4) (zs (ℕ)))))))))))))
lemma fare_mono (p:HPrime) (e d:(fixed ℤ)) :
    z.fare p e≤z.fare p d↔e≤d:=by
  unfold fare
  rw [div_le_div_iff_of_pos_right z.toSettings.on_n.1,mul_le_mul_iff_left₀ p.log_pos,hintCast_le]
private lemma fareCast (e:fixed ℕ):(0:fixed ℝ)≤((e:fixed ℤ):fixed ℝ):=by
  rw [hintCast_hnatCast]
  obtain ⟨j,E,h⟩:=exists_rep_hy e
  exact (ple (pz j) (phnat (α:=ℝ) h)).mpr (Filter.Eventually.of_forall fun _=>Nat.cast_nonneg _)
lemma fare_nonneg (p:HPrime) (e:(fixed ℕ)):0≤z.fare p e:=by
  have h:=fareCast e
  exact div_nonneg (mul_nonneg h p.log_pos.le) z.toSettings.on_n.1.le
private lemma repStep {p:HPrime} {x:fixed ℝ} {j:Stage}
    {P:Sample→Nat.Primes} {X:Sample→ℝ} {N:Sample→ℕ}
    (h:Rep j x X) (n:Rep j z.n N) (a:Rep j p P) :
    Rep j (z.step p x) (fun i => ⌈X i*N i/Real.log (P i).val⌉₊):=by
  unfold step
  exact zr (s:=fun i=>(⟨⟨⟨(),X i⟩,N i⟩,P i⟩ :
    (_:(_:(_:PUnit.{1})×ℝ)×ℕ)×Nat.Primes)) (zm (zm (zm zk h) n) a)
lemma fare_step (p:HPrime) (x) :
    x≤z.fare p (z.step p x)∧z.fare p (z.step p x) ≤ max x 0+p.log/z.n:=by
  have h:=z.n_pos;have g:=p.log_pos
  (suffices q7:∀ (capture:ℕ),0<capture → ∀ (p:Nat.Primes),0<Real.log ↑↑p → ∀ (x:ℝ),x≤((⌈x * ↑capture/Real.log ↑↑p⌉₊:ℤ):ℝ)*Real.log ↑↑p / ↑capture∧((⌈x * ↑capture/Real.log ↑↑p⌉₊:ℤ):ℝ)*Real.log ↑↑p / ↑capture ≤ max x 0+Real.log ↑↑p / ↑capture by exact (zc (fun w0=>(zx (z.n) (zs (ℕ)) (fun w1 w2=>(zp (h) (plt (zs (0)) w2) (fun w3 w4=>(zx (p) (zs (Nat.Primes)) (fun w5 w6=>(zp (g) (plt (zs (0)) (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun q:Nat.Primes=>q.val) w6)))) (fun w7 w8=>(zx (x) (zs (ℝ)) (fun w9 w10=>(zb (zf (za (ple w10 (pd (pm (phint (α:=ℝ) (phnat (α:=ℤ) (id (id (repStep z w10 ((w2.reidx w3).reidx w7) (w6.reidx w7)))))) (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun q:Nat.Primes=>q.val) (w6.reidx w7))))) (phnat (α:=ℝ) ((w2.reidx w3).reidx w7)))) (ple (pd (pm (phint (α:=ℝ) (phnat (α:=ℤ) (id (id (repStep z w10 ((w2.reidx w3).reidx w7) (w6.reidx w7)))))) (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun q:Nat.Primes=>q.val) (w6.reidx w7))))) (phnat (α:=ℝ) ((w2.reidx w3).reidx w7))) (pa (pmax w10 (zs (0:ℝ))) (pd (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun q:Nat.Primes=>q.val) (w6.reidx w7)))) (phnat (α:=ℝ) ((w2.reidx w3).reidx w7)))))) (fun w11=>(@q7 ((fun i=>w1 (w3.run i)) (w7.run w11)) (w4 (w7.run w11)) (w5 (w7.run w11)) (w8 w11) (w9 w11))))))))))))))))));intro capture h p g x
  simp only [Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ (by positivity), ← div_le_iff₀ g]
    exact Nat.le_ceil _
  · rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),
      ← le_div_iff₀ g,add_div,div_self g.ne']
    apply le_trans _ (Nat.ceil_lt_add_one (by positivity)).le
    gcongr
    exact le_max_left _ _
lemma fare_step_trigger (p:HPrime) (x) :
    (0:(fixed ℝ))≤((z.step p x:(fixed ℤ)):(fixed ℝ)) ∧
    x≤z.fare p (z.step p x)∧z.fare p (z.step p x) ≤ max x 0+p.log/z.n :=
  ⟨fareCast _,z.fare_step p x⟩
lemma step_sharp {p} (hp:z.Has p) {x} (hx:0≤x) :
    (AlmostEq z.sharp.v (z.fare p (z.step p x)) x):=by
  have ht:Grow z.sharp.v 1 ((z.T:fixed ℝ)^4):=by
    apply Grow.of_abs_le
    rw [abs_one,abs_pow]
    exact one_le_pow₀ (by simpa using z.toSettings.bounds.1.abs_lt.le)
  have hg:=(z.toSettings.on_p p hp).mono
    ((z.toSettings.ur.trans z.toSettings.rG).le.trans z.sharp_ge)
  have he:Much z.sharp.v p.log (z.n:fixed ℝ) :=
    (Grow.trans hg ht).trans_much z.toSettings.on_n.2
  have hn:=z.toSettings.on_n.1.ne'
  have hs:=he.mul_cancel_right (inv_ne_zero hn)
  rw [mul_inv_cancel₀ hn, ← div_eq_mul_inv] at hs
  obtain ⟨a,b⟩:=z.fare_step p x
  rw [max_eq_left hx] at b
  exact (Grow.of_nonneg_le (sub_nonneg.mpr a)
    (sub_le_iff_le_add'.mpr b)).trans_much hs
lemma step_approx {p} (hp:z.Has p) {x} (hx:0≤x) :
    (AlmostEq z.G.v (z.fare p (z.step p x)) x) :=
  (z.step_sharp hp hx).shrink (Scale.le_def.mp z.sharp_ge)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
abbrev AlphabetH:=Hy Alphabet
variable (s:AlphabetH)
def tags:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Tag) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)))
abbrev Tag:Type 1:=tags s
def targets:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Target) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)))
abbrev Target:Type 1:=targets s
def owners:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Owner) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)))
abbrev Owner:Type 1:=owners s
def stores:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Store) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)))
abbrev Store:Type 1:=stores s
def keys:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Key) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)))
abbrev Key:Type 1:=keys s
def claims:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Claim) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)))
abbrev Claim:Type 1:=claims s
def sockets:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Socket) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)))
abbrev Socket:Type 1:=sockets s
def ops:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Op) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)))
abbrev Op:Type 1:=ops s
abbrev Guard:Type 1:=HFinset (claims s)
abbrev Board:Type 1:=HFinset (owners s)
variable {s}
def coefs (k:Tag s) (a:Target s):NSA.Obj.{0}:=(readType ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Tag)×ρ.1.2.Target) (fun ρ=>ρ.1.1.2.Coef ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Tag) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (k)) (a)))
abbrev Coef (k:Tag s) (a:Target s):Type:=coefs k a
def sensors (a:Target s):NSA.Obj.{1}:=(readType ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target) (fun ρ=>ρ.1.2.Sensor ρ.2) (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)))
abbrev Sensor (a:Target s):Type 1:=sensors a
def exprs (a:Target s):NSA.Obj.{1}:=(readType ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target) (fun ρ=>ρ.1.2.Expr ρ.2) (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)))
abbrev Expr (a:Target s):Type 1:=exprs a
def maps (a b:Target s):NSA.Obj.{1}:=(readType ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Target) (fun ρ=>ρ.1.1.2.WireMap ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)) (b)))
abbrev WireMap (a b:Target s):Type 1:=maps a b
section
variable (k:Tag s) (a b:Target s)
instance:Zero (Coef k a):=⟨(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Tag)×ρ.1.2.Target) (fun ρ=>ρ.1.1.2.Coef ρ.1.2 ρ.2) (fun ρ=>0) (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Tag) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (k)) (a)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)))))))))))))⟩
instance:Add (Coef k a):=⟨fun x y=>(Prog.read ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Tag)×ρ.1.2.Target)×ρ.1.1.2.Coef ρ.1.2 ρ.2)×ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) (fun ρ=>ρ.1.1.1.1.2.Coef ρ.1.1.1.2 ρ.1.1.2) (fun ρ=>ρ.1.2+ρ.2) (push _ (fun ρ=>ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) _ (push _ (fun ρ=>ρ.1.1.2.Coef ρ.1.2 ρ.2) _ (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Tag) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (k)) (a)) (x)) (y)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11=>(zd (y) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))) (fun w12 w13 w14=>(zb (zg (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)) (w11.reidx w12)) w14) (zt (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12))))))))))))))))))⟩
instance:Neg (Coef k a):=⟨fun x=>(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Tag)×ρ.1.2.Target)×ρ.1.1.2.Coef ρ.1.2 ρ.2) (fun ρ=>ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) (fun ρ => -ρ.2) (push _ (fun ρ=>ρ.1.1.2.Coef ρ.1.2 ρ.2) _ (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Tag) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (k)) (a)) (x)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))))))))))))))))⟩
instance:Sub (Coef k a):=⟨fun x y=>(Prog.read ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Tag)×ρ.1.2.Target)×ρ.1.1.2.Coef ρ.1.2 ρ.2)×ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) (fun ρ=>ρ.1.1.1.1.2.Coef ρ.1.1.1.2 ρ.1.1.2) (fun ρ=>ρ.1.2 - ρ.2) (push _ (fun ρ=>ρ.1.1.1.2.Coef ρ.1.1.2 ρ.1.2) _ (push _ (fun ρ=>ρ.1.1.2.Coef ρ.1.2 ρ.2) _ (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Tag) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (k)) (a)) (x)) (y)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11=>(zd (y) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))) (fun w12 w13 w14=>(zb (zg (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)) (w11.reidx w12)) w14) (zt (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12))))))))))))))))))⟩
instance:AddCommGroup (Coef k a):={ nsmul:=nsmulRec,zsmul:=zsmulRec,sub_eq_add_neg:=by (suffices q7:∀ {s:Alphabet} (k:s.Tag) (a:s.Target) (a_1 b:s.Coef k a),a_1 - b=a_1 + -b by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(zl (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)) w16)) (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) w16))))))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s k a;exact sub_eq_add_neg,zero_add:=by (suffices q7:∀ {s:Alphabet} (k:s.Tag) (a:s.Target) (a_1:s.Coef k a),0+a_1=a_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)))) w12)) w12))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s k a;exact zero_add,add_zero:=by (suffices q7:∀ {s:Alphabet} (k:s.Tag) (a:s.Target) (a_1:s.Coef k a),a_1+0=a_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) w12) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))))) w12))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s k a;exact add_zero,add_assoc:=by (suffices q7:∀ {s:Alphabet} (k:s.Tag) (a:s.Target) (a_1 b c:s.Coef k a),a_1+b+c=a_1+(b+c) by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (q:=fun i=>∀ (a b c:(w1 (w3.run (w6.run i))).Coef (w4 (w6.run i)) (w7 i)),a+b+c=a+(b+c)) (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(zl (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))) (fun w13 w14 w15 w16=>(zl (zt (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14))) (fun w17 w18 w19 w20=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) ((((w5.reidx w6).reidx w10).reidx w14).reidx w18)) (((w8.reidx w10).reidx w14).reidx w18)) (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) ((((w5.reidx w6).reidx w10).reidx w14).reidx w18)) (((w8.reidx w10).reidx w14).reidx w18)) ((w12.reidx w14).reidx w18)) (w16.reidx w18)))) w20)) (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) ((((w5.reidx w6).reidx w10).reidx w14).reidx w18)) (((w8.reidx w10).reidx w14).reidx w18)) ((w12.reidx w14).reidx w18)) (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) ((((w5.reidx w6).reidx w10).reidx w14).reidx w18)) (((w8.reidx w10).reidx w14).reidx w18)) (w16.reidx w18)) w20))))))))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s k a;exact add_assoc,add_comm:=by (suffices q7:∀ {s:Alphabet} (k:s.Tag) (a:s.Target) (a_1 b:s.Coef k a),a_1+b=b+a_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(zl (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)) w16)) (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) w16) (w12.reidx w14)))))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s k a;exact add_comm,neg_add_cancel:=by (suffices q7:∀ {s:Alphabet} (k:s.Tag) (a:s.Target) (a_1:s.Coef k a), -a_1+a_1=0 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (a) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) w12))) w12)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s k a;exact neg_add_cancel }
instance:Zero (Expr a):=⟨(Prog.read ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target) (fun ρ=>ρ.1.2.Expr ρ.2) (fun ρ=>0) (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm (zm zk (w2.reidx w3)) w5)))))))))))⟩
instance:Add (Expr a):=⟨fun x y=>(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Expr ρ.2)×ρ.1.1.2.Expr ρ.1.2) (fun ρ=>ρ.1.1.1.2.Expr ρ.1.1.2) (fun ρ=>ρ.1.2+ρ.2) (push _ (fun ρ=>ρ.1.1.2.Expr ρ.1.2) _ (push _ (fun ρ=>ρ.1.2.Expr ρ.2) _ (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)) (x)) (y)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (x) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (y) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))⟩
instance:Neg (Expr a):=⟨fun x=>(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Expr ρ.2) (fun ρ=>ρ.1.1.2.Expr ρ.1.2) (fun ρ => -ρ.2) (push _ (fun ρ=>ρ.1.2.Expr ρ.2) _ (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)) (x)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (x) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))))))))))))))⟩
instance:Sub (Expr a):=⟨fun x y=>(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Expr ρ.2)×ρ.1.1.2.Expr ρ.1.2) (fun ρ=>ρ.1.1.1.2.Expr ρ.1.1.2) (fun ρ=>ρ.1.2 - ρ.2) (push _ (fun ρ=>ρ.1.1.2.Expr ρ.1.2) _ (push _ (fun ρ=>ρ.1.2.Expr ρ.2) _ (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)) (x)) (y)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (x) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (y) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))))))))))))))))⟩
instance:AddCommGroup (Expr a):={ nsmul:=nsmulRec,zsmul:=zsmulRec,sub_eq_add_neg:=by (suffices q7:∀ {s:Alphabet} (a:s.Target) (a_1 b:s.Expr a),a_1 - b=a_1 + -b by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8 w9=>(zl (zt (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7))) (fun w10 w11 w12 w13=>(ze (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w7).reidx w11)) ((w5.reidx w7).reidx w11)) (w9.reidx w11)) w13)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w7).reidx w11)) ((w5.reidx w7).reidx w11)) (w9.reidx w11)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w7).reidx w11)) ((w5.reidx w7).reidx w11)) w13))))))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro s a;exact sub_eq_add_neg,zero_add:=by (suffices q7:∀ {s:Alphabet} (a:s.Target) (a_1:s.Expr a),0+a_1=a_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8 w9=>(ze (by exact zr (zm (zm (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7)))) w9)) w9))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro s a;exact zero_add,add_zero:=by (suffices q7:∀ {s:Alphabet} (a:s.Target) (a_1:s.Expr a),a_1+0=a_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8 w9=>(ze (by exact zr (zm (zm (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7)) w9) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7))))) w9))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro s a;exact add_zero,add_assoc:=by (suffices q7:∀ {s:Alphabet} (a:s.Target) (a_1 b c:s.Expr a),a_1+b+c=a_1+(b+c) by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (q:=fun i=>∀ (a b c:(w1 (w3.run i)).Expr (w4 i)),a+b+c=a+(b+c)) (zl (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8 w9=>(zl (zt (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7))) (fun w10 w11 w12 w13=>(zl (zt (zm (zm zk (((w2.reidx w3).reidx w7).reidx w11)) ((w5.reidx w7).reidx w11))) (fun w14 w15 w16 w17=>(ze (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) ((w9.reidx w11).reidx w15)) (w13.reidx w15)))) w17)) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) ((w9.reidx w11).reidx w15)) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w7).reidx w11).reidx w15)) (((w5.reidx w7).reidx w11).reidx w15)) (w13.reidx w15)) w17))))))))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro s a;exact add_assoc,add_comm:=by (suffices q7:∀ {s:Alphabet} (a:s.Target) (a_1 b:s.Expr a),a_1+b=b+a_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8 w9=>(zl (zt (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7))) (fun w10 w11 w12 w13=>(ze (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w7).reidx w11)) ((w5.reidx w7).reidx w11)) (w9.reidx w11)) w13)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w7).reidx w11)) ((w5.reidx w7).reidx w11)) w13) (w9.reidx w11)))))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro s a;exact add_comm,neg_add_cancel:=by (suffices q7:∀ {s:Alphabet} (a:s.Target) (a_1:s.Expr a), -a_1+a_1=0 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (zl (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8 w9=>(ze (by exact zr (zm (zm (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7)) (by exact zr (zm (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7)) w9))) w9)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w7)) (w5.reidx w7)))))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro s a;exact neg_add_cancel }
instance:Zero (Op s):=⟨(Prog.read ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Op) (fun ρ=>0) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zb (zg (zm zk w2) (zt (zm zk w2)))))))))⟩
instance:Add (Op s):=⟨fun x y=>(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Op)×ρ.1.2.Op) (fun ρ=>ρ.1.1.2.Op) (fun ρ=>ρ.1.2+ρ.2) (push _ (fun ρ=>ρ.1.2.Op) _ (push _ (fun ρ=>ρ.2.Op) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (x)) (y)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (x) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (y) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm zk ((w2.reidx w3).reidx w6))))))))))))))⟩
instance:Neg (Op s):=⟨fun x=>(Prog.read ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Op) (fun ρ=>ρ.1.2.Op) (fun ρ => -ρ.2) (push _ (fun ρ=>ρ.2.Op) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (x)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (x) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm zk (w2.reidx w3))))))))))))⟩
instance:Sub (Op s):=⟨fun x y=>(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Op)×ρ.1.2.Op) (fun ρ=>ρ.1.1.2.Op) (fun ρ=>ρ.1.2 - ρ.2) (push _ (fun ρ=>ρ.1.2.Op) _ (push _ (fun ρ=>ρ.2.Op) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (x)) (y)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (x) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (y) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm zk ((w2.reidx w3).reidx w6))))))))))))))⟩
instance:AddCommGroup (Op s):={ nsmul:=nsmulRec,zsmul:=zsmulRec,sub_eq_add_neg:=by (suffices q7:∀ {s:Alphabet} (a b:s.Op),a - b=a + -b by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zb (zf (zl (zt (zm zk w2)) (fun w3 w4 w5 w6=>(zl (zt (zm zk (w2.reidx w4))) (fun w7 w8 w9 w10=>(ze (by exact zr (zm (zm (zm zk ((w2.reidx w4).reidx w8)) (w6.reidx w8)) w10)) (by exact zr (zm (zm (zm zk ((w2.reidx w4).reidx w8)) (w6.reidx w8)) (by exact zr (zm (zm zk ((w2.reidx w4).reidx w8)) w10))))))))) (fun w3=>(@q7 (w1 w3))))))))));intro s;exact sub_eq_add_neg,zero_add:=by (suffices q7:∀ {s:Alphabet} (a:s.Op),0+a=a by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zb (zf (zl (zt (zm zk w2)) (fun w3 w4 w5 w6=>(ze (by exact zr (zm (zm (zm zk (w2.reidx w4)) (by exact zr (zm zk (w2.reidx w4)))) w6)) w6))) (fun w3=>(@q7 (w1 w3))))))))));intro s;exact zero_add,add_zero:=by (suffices q7:∀ {s:Alphabet} (a:s.Op),a+0=a by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zb (zf (zl (zt (zm zk w2)) (fun w3 w4 w5 w6=>(ze (by exact zr (zm (zm (zm zk (w2.reidx w4)) w6) (by exact zr (zm zk (w2.reidx w4))))) w6))) (fun w3=>(@q7 (w1 w3))))))))));intro s;exact add_zero,add_assoc:=by (suffices q7:∀ {s:Alphabet} (a b c:s.Op),a+b+c=a+(b+c) by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zb (zf (q:=fun i=>∀ (a b c:(w1 i).Op),a+b+c=a+(b+c)) (zl (zt (zm zk w2)) (fun w3 w4 w5 w6=>(zl (zt (zm zk (w2.reidx w4))) (fun w7 w8 w9 w10=>(zl (zt (zm zk ((w2.reidx w4).reidx w8))) (fun w11 w12 w13 w14=>(ze (by exact zr (zm (zm (zm zk (((w2.reidx w4).reidx w8).reidx w12)) (by exact zr (zm (zm (zm zk (((w2.reidx w4).reidx w8).reidx w12)) ((w6.reidx w8).reidx w12)) (w10.reidx w12)))) w14)) (by exact zr (zm (zm (zm zk (((w2.reidx w4).reidx w8).reidx w12)) ((w6.reidx w8).reidx w12)) (by exact zr (zm (zm (zm zk (((w2.reidx w4).reidx w8).reidx w12)) (w10.reidx w12)) w14))))))))))) (fun w3=>(@q7 (w1 w3))))))))));intro s;exact add_assoc,add_comm:=by (suffices q7:∀ {s:Alphabet} (a b:s.Op),a+b=b+a by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zb (zf (zl (zt (zm zk w2)) (fun w3 w4 w5 w6=>(zl (zt (zm zk (w2.reidx w4))) (fun w7 w8 w9 w10=>(ze (by exact zr (zm (zm (zm zk ((w2.reidx w4).reidx w8)) (w6.reidx w8)) w10)) (by exact zr (zm (zm (zm zk ((w2.reidx w4).reidx w8)) w10) (w6.reidx w8)))))))) (fun w3=>(@q7 (w1 w3))))))))));intro s;exact add_comm,neg_add_cancel:=by (suffices q7:∀ {s:Alphabet} (a:s.Op), -a+a=0 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zb (zf (zl (zt (zm zk w2)) (fun w3 w4 w5 w6=>(ze (by exact zr (zm (zm (zm zk (w2.reidx w4)) (by exact zr (zm (zm zk (w2.reidx w4)) w6))) w6)) (by exact zr (zm zk (w2.reidx w4)))))) (fun w3=>(@q7 (w1 w3))))))))));intro s;exact neg_add_cancel }
instance:Zero (WireMap a b):=⟨(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Target) (fun ρ=>ρ.1.1.2.WireMap ρ.1.2 ρ.2) (fun ρ=>0) (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)) (b)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)))))))))))))⟩
instance:Add (WireMap a b):=⟨fun x y=>(Prog.read ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Target)×ρ.1.1.2.WireMap ρ.1.2 ρ.2)×ρ.1.1.1.2.WireMap ρ.1.1.2 ρ.1.2) (fun ρ=>ρ.1.1.1.1.2.WireMap ρ.1.1.1.2 ρ.1.1.2) (fun ρ=>ρ.1.2+ρ.2) (push _ (fun ρ=>ρ.1.1.1.2.WireMap ρ.1.1.2 ρ.1.2) _ (push _ (fun ρ=>ρ.1.1.2.WireMap ρ.1.2 ρ.2) _ (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)) (b)) (x)) (y)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11=>(zd (y) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))) (fun w12 w13 w14=>(zb (zg (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)) (w11.reidx w12)) w14) (zt (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12))))))))))))))))))⟩
instance:Neg (WireMap a b):=⟨fun x=>(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Target)×ρ.1.1.2.WireMap ρ.1.2 ρ.2) (fun ρ=>ρ.1.1.1.2.WireMap ρ.1.1.2 ρ.1.2) (fun ρ => -ρ.2) (push _ (fun ρ=>ρ.1.1.2.WireMap ρ.1.2 ρ.2) _ (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)) (b)) (x)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))))))))))))))))⟩
instance:Sub (WireMap a b):=⟨fun x y=>(Prog.read ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×ρ.1.2.Target)×ρ.1.1.2.WireMap ρ.1.2 ρ.2)×ρ.1.1.1.2.WireMap ρ.1.1.2 ρ.1.2) (fun ρ=>ρ.1.1.1.1.2.WireMap ρ.1.1.1.2 ρ.1.1.2) (fun ρ=>ρ.1.2 - ρ.2) (push _ (fun ρ=>ρ.1.1.1.2.WireMap ρ.1.1.2 ρ.1.2) _ (push _ (fun ρ=>ρ.1.1.2.WireMap ρ.1.2 ρ.2) _ (push _ (fun ρ=>ρ.1.2.Target) _ (push _ (fun ρ=>ρ.2.Target) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (a)) (b)) (x)) (y)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11=>(zd (y) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))) (fun w12 w13 w14=>(zb (zg (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)) (w11.reidx w12)) w14) (zt (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12))))))))))))))))))⟩
instance:AddCommGroup (WireMap a b):={ nsmul:=nsmulRec,zsmul:=zsmulRec,sub_eq_add_neg:=by (suffices q7:∀ {s:Alphabet} (a b:s.Target) (a_1 b_1:s.WireMap a b),a_1 - b_1=a_1 + -b_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(zl (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)) w16)) (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) w16))))))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s a b;exact sub_eq_add_neg,zero_add:=by (suffices q7:∀ {s:Alphabet} (a b:s.Target) (a_1:s.WireMap a b),0+a_1=a_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)))) w12)) w12))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s a b;exact zero_add,add_zero:=by (suffices q7:∀ {s:Alphabet} (a b:s.Target) (a_1:s.WireMap a b),a_1+0=a_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) w12) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))))) w12))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s a b;exact add_zero,add_assoc:=by (suffices q7:∀ {s:Alphabet} (a b:s.Target) (a_1 b_1 c:s.WireMap a b),a_1+b_1+c=a_1+(b_1+c) by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (q:=fun i=>∀ (a b c:(w1 (w3.run (w6.run i))).WireMap (w4 (w6.run i)) (w7 i)),a+b+c=a+(b+c)) (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(zl (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))) (fun w13 w14 w15 w16=>(zl (zt (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14))) (fun w17 w18 w19 w20=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) ((((w5.reidx w6).reidx w10).reidx w14).reidx w18)) (((w8.reidx w10).reidx w14).reidx w18)) (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) ((((w5.reidx w6).reidx w10).reidx w14).reidx w18)) (((w8.reidx w10).reidx w14).reidx w18)) ((w12.reidx w14).reidx w18)) (w16.reidx w18)))) w20)) (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) ((((w5.reidx w6).reidx w10).reidx w14).reidx w18)) (((w8.reidx w10).reidx w14).reidx w18)) ((w12.reidx w14).reidx w18)) (by exact zr (zm (zm (zm (zm (zm zk (((((w2.reidx w3).reidx w6).reidx w10).reidx w14).reidx w18)) ((((w5.reidx w6).reidx w10).reidx w14).reidx w18)) (((w8.reidx w10).reidx w14).reidx w18)) (w16.reidx w18)) w20))))))))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s a b;exact add_assoc,add_comm:=by (suffices q7:∀ {s:Alphabet} (a b:s.Target) (a_1 b_1:s.WireMap a b),a_1+b_1=b_1+a_1 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(zl (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)) w16)) (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) w16) (w12.reidx w14)))))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s a b;exact add_comm,neg_add_cancel:=by (suffices q7:∀ {s:Alphabet} (a b:s.Target) (a_1:s.WireMap a b), -a_1+a_1=0 by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) w12))) w12)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s a b;exact neg_add_cancel }
end
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace NF
lemma repDiff {j:Stage} {k:NF} {p:HPrime}
    {K:Sample→StationField} {P:Sample→Nat.Primes}
    (a:Rep j k K) (b:Rep j p P) :
    Rep j (k.diff p) (fun i=>diffLog (K i).K (P i)):=by
  unfold NF.diff
  exact zr (s:=fun i=>(⟨⟨(),K i⟩,P i⟩:(_:(_:PUnit.{1})×StationField)×Nat.Primes)) (zm (zm zk a) b)
lemma repRam {j:Stage} {k:NF} {p:HPrime}
    {K:Sample→StationField} {P:Sample→Nat.Primes}
    (a:Rep j k K) (b:Rep j p P) :
    Tr j (k.Ram p) (fun i=>((P i).val:ℤ) ∣ NumberField.discr (K i).K):=by
  unfold NF.Ram
  exact zq (s:=fun i=>(⟨⟨(),K i⟩,P i⟩:(_:(_:PUnit.{1})×StationField)×Nat.Primes)) (zm (zm zk a) b)
variable (k:NF)
lemma diff_nonneg (p):0≤k.diff p:=by
  (suffices q7:∀ (k:StationField) (p:Nat.Primes),0≤diffLog k.K p by exact (zc (fun w0=>(zx (k) (zs (StationField)) (fun w1 w2=>(zx (p) (zs (Nat.Primes)) (fun w3 w4=>(zb (zf (ple (zs (0)) (NF.repDiff w2 w4)) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro k p;exact diffLog_nonneg _ _
lemma diff_zero {p} (h:¬ k.Ram p):k.diff p=0:=by
  (suffices q7:∀ {p:Nat.Primes} (k:StationField), ¬↑↑p ∣ NumberField.discr k.K→diffLog k.K p=0 by exact (zc (fun w0=>(zx (p) (zs (Nat.Primes)) (fun w1 w2=>(zx (k) (zs (StationField)) (fun w3 w4=>(zp (h) (zn (NF.repRam w4 w2)) (fun w5 w6=>(zb (zf (ze (NF.repDiff (w4.reidx w5) (w2.reidx w5)) (zs (0))) (fun w7=>(@q7 (w1 (w5.run w7)) (w3 (w5.run w7)) (w6 w7))))))))))))));intro p k h;exact Unram.diffLog_eq h
end NF
namespace Params
variable (z:Params)
private lemma diffSum_rep {j:Stage} {k:NF} {K:Sample→StationField}
    (a:Rep j k K) {s:HFinset hPrimes} {P:Sample→Finset Nat.Primes} (b:Rep j s P) :
    Rep j (hsumOn s (fun p=>k.diff p))
      (fun i=>(FMeasure.count (P i)).eval (fun p=>diffLog (K i).K p)) :=
  rep_heval (zs Nat.Primes) (HMeasure.rep_count (zs Nat.Primes) b)
    _ (fun i p=>diffLog (K i).K p)
    (fun p r q h=>NF.repDiff (a.reidx r) h)
lemma sum_diff:hsumOn z.primes (fun p=>z.k.diff p)=z.k.rd:=by
  have h:=z.fits.ram
  (suffices q7:∀ (capture:StationField) (capture_1:Finset Nat.Primes),(∀ (p:Nat.Primes), ↑↑p ∣ NumberField.discr capture.K→p∈capture_1)→((FMeasure.count capture_1).eval fun (p:Nat.Primes)=>diffLog capture.K p)=rdLog capture.K by exact (zc (fun w0=>(zx (z.k) (zs (StationField)) (fun w1 w2=>(zx (z.primes) (rep_hFinset (zs (Nat.Primes))) (fun w3 w4=>(zp (h) (zl (q:=fun i (p:Nat.Primes)=>(p.val:ℤ) ∣ NumberField.discr (w1 i).K→p∈w3 i) (zs (Nat.Primes)) (fun w5 w6 w7 w8=>(zh (NF.repRam (w2.reidx w6) w8) (HFinset.rep_mem (zs Nat.Primes) (w4.reidx w6) w8)))) (fun w5 w6=>(zb (zf (ze (diffSum_rep (w2.reidx w5) (w4.reidx w5)) (Lift.rep_map (fun k:StationField=>rdLog k.K) (w2.reidx w5))) (fun w7=>(@q7 (w1 (w5.run w7)) (w3 (w5.run w7)) (w6 w7))))))))))))));intro K P h
  rw [FMeasure.eval_count]
  exact (rdLog_sum _ (fun p hp hr=>hp (h p hr))).symm
lemma diff_le (p):z.k.diff p≤z.k.rd:=by
  by_cases h:z.k.Ram p
  · have hp:=z.fits.ram p h
    rw [← sum_diff]
    (suffices q7:∀ (capture:Finset Nat.Primes), ∀ p∈capture, ∀ (capture_1:StationField),diffLog capture_1.K p≤(FMeasure.count capture).eval fun (p:Nat.Primes)=>diffLog capture_1.K p by exact (zc (fun w0=>(zx (z.primes) (rep_hFinset (zs (Nat.Primes))) (fun w1 w2=>(zx (p) (zs (Nat.Primes)) (fun w3 w4=>(zp (hp) (HFinset.rep_mem (zs Nat.Primes) w2 w4) (fun w5 w6=>(zx (z.k) (zs (StationField)) (fun w7 w8=>(zb (zf (ple (NF.repDiff w8 (w4.reidx w5)) (diffSum_rep w8 (w2.reidx w5))) (fun w9=>(@q7 (w1 (w5.run w9)) (w3 (w5.run w9)) (w6 w9) (w7 w9))))))))))))))));intro P p hp K
    rw [FMeasure.eval_count]
    exact Finset.single_le_sum (fun p _=>diffLog_nonneg _ p) hp
  · rw [z.k.diff_zero h];exact z.k.rd_nonneg
lemma mod_rd:z.u.Mod z.k.rd:=z.fits.rd
lemma mod_diff (p):z.u.Mod (z.k.diff p):=Scale.Mod.of_between z.mod_rd (z.k.diff_nonneg p) (z.diff_le p)
lemma sum_res_diff :
    Scale.sumOn z.primes (fun p=>z.G.res (z.k.diff p))=z.G.res z.k.rd:=by
  rw [Scale.sumOn_res _ (g:=fun p=>z.k.diff p) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)))))) (fun p _=>(z.mod_diff p).mono ((z.toSettings.ur.trans z.toSettings.rG).le)),sum_diff]
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def wpre (k:ℕ):=k*log 2+10*s.P
def z (k:ℕ):=k*log 2+20*s.P
def v (k:ℕ):=s.L*(k*log 2)+s.W
lemma z_nonneg (k):0 ≤ s.z k:=by
  unfold z
  have:0≤log (2:ℝ):=by linarith [ln2_dn]
  have:=s.P0
  positivity
lemma v_exp (k):exp (s.v k)=(2:ℝ)^(k*s.L)*exp s.W:=by
  rw [v,exp_add, ← exp_bits,Nat.cast_mul]
  ring_nf
variable {k:ℕ}
lemma parcel_small (p:Parcel K k) (σ:Arch K) :
    ‖σ p.val‖ ≤ exp (k*log 2+s.P):=by
  rw [exp_add,exp_bits]
  apply (p.size σ).trans
  gcongr
  linarith [add_one_le_exp s.P,s.highRad,s.HP]
lemma parcel_size (p:Parcel K k) (σ:Arch K) :
    ‖σ p.val‖ ≤ exp (s.z k) :=
  (s.parcel_small p σ).trans (exp_le_exp.mpr (by unfold z;linarith [s.P0]))
lemma parcel_tint (p:Parcel K k) (j:Fin s.L) (σ:Arch K) :
    ‖σ ↑(tint s.ϖ s.m j*p.val)‖ ≤ exp (s.wpre k - 2*s.g):=by
  have h : ‖σ (tint s.ϖ s.m j)‖ ≤ exp s.P:=by
    rw [tint]
    split
    · simpa using one_le_exp_iff.mpr s.P0.le
    · linarith [add_one_le_exp s.P,s.highTint σ,s.HP]
  change ‖σ ((tint s.ϖ s.m j:K)*p.val)‖ ≤ _
  rw [map_mul,norm_mul]
  apply (mul_le_mul h (s.parcel_small p σ) (norm_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,wpre]
  linarith [s.gP,s.g0]
lemma parcel_noisy {b x:𝓞 K} {σ:Arch K}
    (hb : ‖σ b‖ ≤ exp (s.wpre k - 2*s.g))
    (hx : ‖σ x‖ ≤ exp (s.wpre k+2*s.g)) :
    ‖σ ↑(b+x)‖ ≤ exp (s.z k):=by
  have hb':=hb.trans (exp_le_exp.mpr (show _ ≤ s.wpre k+2*s.g by linarith [s.g0]))
  change ‖σ ((b:K)+x)‖ ≤ _
  rw [map_add]
  apply ((norm_add_le ..).trans (add_le_add hb' hx)).trans
  rw [← two_mul]
  exact soak (by unfold z wpre;linarith [s.gP,s.huge])
lemma room_x (k:ℕ) :
    s.L*s.z k+s.B*s.L*(s.g+log s.L) ≤ s.v k - 9*s.g:=by
  have hp:s.L*s.P ≤ s.R:=mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) s.hA) s.P0.le
  have hb:s.B*(s.g+log s.L) ≤ s.P :=
    mul_le_mul_of_nonneg_right s.highB (by linarith [s.g0,s.log0])
  unfold z v
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg s.L),
    s.wide,s.gP,s.PR,s.R0]
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def tolerance (v:ℝ) (sp:Bool) :=
  s.L*exp (v+s.margin sp/2 - 9*s.g)
lemma tolerant (v sp):exp (v - 9*s.g) ≤ s.tolerance v sp:=by
  unfold tolerance
  calc
    _≤exp (v+s.margin sp/2 - 9*s.g) :=
      exp_le_exp.mpr (by linarith [s.margin_pos sp])
    _≤_:=le_mul_of_one_le_left (exp_pos _).le s.hL
lemma slack (v sp):exp v+12*s.tolerance v sp≤exp (v+s.margin sp):=by
  have h:12*(s.L*exp (-9*s.g)) ≤ s.margin sp/2:=by
    have e:24*exp (-9*s.g)≤exp (-s.g):=soak (by linarith [s.huge])
    linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg s.L),s.useful sp]
  let z:=v+s.margin sp/2
  have hz:exp v≤exp z:=exp_le_exp.mpr (by unfold z;linarith [s.margin_pos sp])
  calc
    _=exp v+(12*(s.L*exp (-9*s.g)))*exp z:=by
      unfold tolerance z;rw [sub_eq_add_neg,exp_add];ring_nf
    _≤exp z+(s.margin sp/2)*exp z:=by gcongr
    _≤exp (s.margin sp/2)*exp z:=by
      linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (s.margin sp/2)) (exp_pos z).le]
    _=_:=by rw [← exp_add];unfold z;ring_nf
lemma tol_scale (k sp) :
    s.tolerance (s.v k) sp=(2:ℝ)^(k*s.L)*s.tolerance s.W sp:=by
  simp only [tolerance,sub_eq_add_neg,exp_add,v_exp]
  ring
lemma cube_mix (k sp) (x r:𝓞 K) (e:K)
    (hx:∀ σ:Arch K, ‖σ x‖ ≤ exp (s.L*s.z k+s.B*s.L*(s.g+log s.L)))
    (hr:Cube s.W r)
    (he:∀ σ:Arch K, ‖σ e‖ ≤ 2*s.tolerance s.W sp)
    (hi:∃ y:𝓞 K,2^(k*s.L)*e=y) :
    ∃ y:𝓞 K,(y:K)=x+2^(k*s.L)*(r+e)∧Cube (s.v k+s.margin sp) y:=by
  obtain ⟨z,hz⟩:=hi
  refine ⟨x+(2^(k*s.L)*r+z), ?_,fun σ => ?_⟩
  · rw [mul_add,hz];rfl
  have bx : |har σ x| ≤ 2*s.tolerance (s.v k) sp:=by
    apply (abs_har_le ..).trans
    gcongr
    exact (hx σ).trans ((exp_le_exp.mpr (s.room_x k)).trans (s.tolerant _ _))
  have bz : |har σ z| ≤ 4*s.tolerance (s.v k) sp:=by
    apply (abs_har_le ..).trans
    rw [← hz,map_mul,map_pow,map_ofNat,norm_mul,norm_pow,Complex.norm_ofNat,
      tol_scale]
    linarith [mul_le_mul_of_nonneg_left (he σ)
      (show 0≤(2:ℝ)^(k*s.L) by positivity)]
  have br : |har σ (2^(k*s.L)*r)| ≤ exp (s.v k)/2:=by
    rw [har_pow,abs_mul,abs_of_pos (show 0<(2:ℝ)^(k*s.L) by positivity),
      v_exp,mul_div_assoc]
    gcongr
    exact hr σ
  rw [map_add,map_add]
  apply (abs_add_le ..).trans
  apply (add_le_add bx ((abs_add_le ..).trans (add_le_add br bz))).trans
  linarith [s.slack (s.v k) sp]
structure Mixer (answer:s.Call→Finset K) (k:ℕ) where
  coeff:s.Call→K
  repr (a y) : ∑ j,coeff j*s.bit a y j.2=s.boost a y
  output (x:𝓞 K)
      (hx:∀ σ:Arch K, ‖σ x‖ ≤ exp (s.L*s.z k+s.B*s.L*(s.g+log s.L)))
      (a y sp) (e:s.Call→K)
      (he:∀ j,e j∈answer j∧Half (e j))
      (he':∀ j, ‖s.focus j (e j)‖ ≤ exp (s.allowance sp j)) :
    ∃ z:𝓞 K,
      (z:K)=x+2^(k*s.L)*(s.boost a y + ∑ j,coeff j*e j) ∧
      Cube (s.v k+s.margin sp) z
lemma mixers [IsTotallyComplex K] (answer):∀ᶠ k in atTop,Nonempty (s.Mixer answer k):=by
  let E:=(j:s.Call) → {x:answer j // Half x.val}
  let val (e:E) (j):K:=(e j).val
  obtain ⟨h,hsum,leak,clear⟩:=mix
    (fun e=>s.raw (val e))
    (fun e=>s.raw_half _ (fun j=>(e j).property))
    (exp_pos (s.W - 9*s.g))
  have lim:Tendsto (fun k:ℕ=>k*s.L) atTop atTop :=
    tendsto_atTop_mono (fun k=>Nat.le_mul_of_pos_right k s.lpos) tendsto_id
  filter_upwards [lim.eventually clear] with k hk
  refine ⟨⟨fun j=>h j.1*s.coeff j.2, ?_, ?_⟩⟩
  · intro a y
    simp only [Fintype.sum_prod_type,mul_assoc, ← Finset.mul_sum,s.repr]
    rw [← Finset.sum_mul,hsum,one_mul]
  intro x hx a y sp e he he'
  let t:E:=fun j=>⟨⟨_,(he j).1⟩,(he j).2⟩
  have eqn:(∑ j:s.Call,h j.1*s.coeff j.2*e j) = ∑ v,h v*s.raw (val t) v:=by
    simp only [Fintype.sum_prod_type,mul_assoc, ← Finset.mul_sum,raw]
    rfl
  rw [eqn]
  apply s.cube_mix _ _ _ _ _ hx (s.boost_cube a y) _ (hk t)
  intro σ
  apply (leak t σ).trans
  rw [two_mul]
  exact add_le_add (s.raw_small sp e he' σ) (s.tolerant ..)
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def dust:=exp (-2*s.g)
lemma dust_pos:0<s.dust:=exp_pos _
lemma dust_small:s.dust≤1/1000:=by
  have h:1000*exp (-2*s.g)≤1:=soak_one (by linarith [s.huge])
  unfold dust;linarith
def mesh:=if s.soft then s.dust else 1/1000
lemma mesh_ge:s.dust ≤ s.mesh:=by
  unfold mesh
  split
  · exact le_rfl
  · exact s.dust_small
lemma mesh_le:s.mesh≤1/1000:=by
  unfold mesh
  split
  · exact s.dust_small
  · exact le_rfl
lemma mesh_pos:0<s.mesh:=s.dust_pos.trans_le s.mesh_ge
structure Spot where
  x:ℝ
  lo : -log s.A≤x
  hi:x≤log s.A
  r:ℝ
  ge:s.dust≤r
  le:r ≤ s.mesh
def central:s.Spot :=
  ⟨0,neg_nonpos.mpr (log_nonneg s.hA),log_nonneg s.hA,s.dust,le_rfl,s.mesh_ge⟩
def samples := ⌊2*log s.A/s.mesh⌋₊ + 1
lemma sample_bound:(⌊2*log s.A/s.mesh⌋₊ : ℝ)≤2*log s.A/s.mesh :=
  Nat.floor_le (div_nonneg (by linarith [log_nonneg s.hA]) s.mesh_pos.le)
def sample (i:Fin s.samples):s.Spot where
  x := -log s.A+i.val*s.mesh
  lo:=le_add_of_nonneg_right (mul_nonneg (by positivity) s.mesh_pos.le)
  hi:=by
    have h:(i.val:ℝ)≤2*log s.A/s.mesh:=by
      apply le_trans _ s.sample_bound
      exact_mod_cast Nat.le_of_lt_succ i.isLt
    rw [le_div_iff₀ s.mesh_pos] at h
    linarith
  r:=s.mesh
  ge:=s.mesh_ge
  le:=le_rfl
lemma cover {u:ℝ} (h:1/s.A≤u) (h':u ≤ s.A) :
    ∃ i, |log u - (s.sample i).x| ≤ (s.sample i).r:=by
  rw [one_div] at h
  have pos:=inv_pos.mpr s.A0
  have hlu:=log_le_log pos h
  rw [log_inv] at hlu
  let y:=(log u+log s.A)/s.mesh
  have hi : ⌊y⌋₊ < s.samples:=by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith [log_le_log (pos.trans_le h) h']) s.mesh_pos.le
  have hlo:=(le_div_iff₀ s.mesh_pos).mp
    (Nat.floor_le (show 0≤y from div_nonneg (by linarith) s.mesh_pos.le))
  have hup:=(div_lt_iff₀ s.mesh_pos).mp (Nat.lt_floor_add_one y)
  refine ⟨⟨_,hi⟩, ?_⟩
  rw [abs_le]
  dsimp [sample]
  constructor <;> linarith [s.mesh_pos]
lemma samples_count:s.samples*s.mesh≤3*s.A:=by
  unfold samples
  push_cast
  have h:=(le_div_iff₀ s.mesh_pos).mp s.sample_bound
  linarith [log_le_sub_one_of_pos s.A0,s.mesh_le,s.hA]
lemma samples_all:(s.samples:ℝ)≤exp (3*s.g):=by
  rw [← mul_le_mul_iff_left₀ s.dust_pos]
  have h:=(mul_le_mul_of_nonneg_left s.mesh_ge (Nat.cast_nonneg s.samples)).trans s.samples_count
  apply h.trans
  rw [dust, ← exp_add]
  linarith [add_one_le_exp (3*s.g + -2*s.g),s.hg,s.largeC,s.hA]
lemma samples_hard (h:s.soft=false):(s.samples:ℝ)≤3000*s.A:=by
  have:=s.samples_count
  rw [show s.mesh=1/1000 by simp [mesh,h]] at this
  linarith
def floor:=s.a/(4*s.A)
lemma floor_pos:0<s.floor:=div_pos s.a0 (by linarith [s.A0])
lemma floor_ge:s.a/s.C ≤ s.floor :=
  div_le_div_of_nonneg_left s.a0.le (by linarith [s.A0]) (by linarith [s.largeC,s.A0])
namespace Spot
variable {s} (p:s.Spot) (b:Band)
lemma pos:0<p.r:=s.dust_pos.trans_le p.ge
lemma tiny:p.r≤1/1000:=p.le.trans s.mesh_le
def band:Band where
  a:=exp (p.x - 2*p.r)*b.a
  b:=exp (p.x+2*p.r)*b.b
  pos:=mul_pos (exp_pos _) b.pos
  lt:=mul_lt_mul'' (exp_lt_exp.mpr (by linarith [p.pos])) b.lt (exp_pos _).le b.pos.le
lemma width:(p.band b).ell=b.ell+4*p.r:=by
  rw [Band.ell_eq,Band.ell_eq]
  simp only [band]
  rw [log_mul (exp_pos _).ne' b.pos'.ne',log_mul (exp_pos _).ne' b.pos.ne',log_exp,log_exp]
  ring
variable {b}
lemma lower (hb:Fit s.a b):s.floor≤(p.band b).a:=by
  have hl:exp (-(2*p.r))≥1/2:=by
    linarith [add_one_le_exp (-(2*p.r)),p.tiny]
  have hx:(s.A)⁻¹≤exp p.x:=by
    simpa [exp_neg,exp_log s.A0] using exp_le_exp.mpr p.lo
  have ha:=s.a0
  have hA:=s.A0
  calc
    s.floor=(s.A⁻¹*(1/2))*(s.a/2):=by unfold floor;field_simp;ring
    _≤exp p.x*exp (-(2*p.r))*b.a:=by
      gcongr
      exact hb.lower
    _=_:=by rw [← exp_add];rfl
lemma upper (hb:Fit s.a b):(p.band b).a ≤ s.C*s.a:=by
  have hx:exp (p.x - 2*p.r) ≤ s.A :=
    (le_log_iff_exp_le s.A0).mp (by linarith [p.pos,p.hi])
  calc
    _ ≤ s.A*(2*s.a) :=
      mul_le_mul hx (b.lt.le.trans hb.upper) b.pos.le s.A0.le
    _≤_:=by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [s.largeC,s.A0]) s.a0.le
lemma expansion:exp (4*p.r)≤1+8*p.r:=by
  have h:=add_one_le_exp (-(4*p.r))
  rw [exp_neg, ← one_div,le_div_iff₀ (exp_pos _)] at h
  apply le_of_mul_le_mul_left _ (show 0 < -(4*p.r)+1 by linarith [p.tiny])
  nlinarith [p.tiny,p.pos]
lemma ratio (hb:Fit s.a b):(p.band b).b≤2*(p.band b).a:=by
  calc
    _=exp (4*p.r)*(exp (p.x - 2*p.r)*b.b):=by
      rw [← mul_assoc, ← exp_add,show 4*p.r+(p.x - 2*p.r)=p.x+2*p.r by ring];rfl
    _≤(20/17)*(exp (p.x - 2*p.r)*((17/10)*b.a)):=by
      have:=b.pos'
      gcongr
      · linarith [p.expansion,p.tiny]
      · exact hb.ratio
    _=_:=by simp only [band];ring
lemma gap (hb:Fit s.a b):s.dust*s.floor≤(p.band b).b - (p.band b).a:=by
  rw [le_sub_iff_add_le]
  calc
    _≤exp (4*p.r)*(p.band b).a:=by
      have h:s.dust≤exp (4*p.r) - 1:=by linarith [p.ge,p.pos,add_one_le_exp (4*p.r)]
      have:=mul_le_mul h (p.lower hb) s.floor_pos.le (s.dust_pos.le.trans h)
      linarith
    _≤_:=by
      simp only [band]
      rw [← mul_assoc, ← exp_add,show 4*p.r+(p.x - 2*p.r)=p.x+2*p.r by ring]
      exact mul_le_mul_of_nonneg_left b.lt.le (exp_pos _).le
lemma mass (hb:Fit s.a b) (y:ℝ)
    (hl:p.x - 2*p.r<y) (hu:y<p.x+2*p.r) :
    exp y*(s.a*(p.band b).mu) ≤ s.a*b.mu+24*p.r:=by
  let lo:=s.a*b.a⁻¹
  let hi:=s.a*b.b⁻¹
  have l0:0<lo:=mul_pos s.a0 (inv_pos.mpr b.pos)
  have h0:0<hi:=mul_pos s.a0 (inv_pos.mpr b.pos')
  have l2:lo≤2:=by
    rw [show lo=s.a/b.a from (div_eq_mul_inv ..).symm,div_le_iff₀ b.pos]
    linarith [hb.lower]
  have h2:hi≤2:=by
    rw [show hi=s.a/b.b from (div_eq_mul_inv ..).symm,div_le_iff₀ b.pos']
    linarith [hb.lower,b.lt]
  calc
    _=exp (y-(p.x-2*p.r))*lo - exp (y-(p.x+2*p.r))*hi:=by
      simp only [Band.mu,band,mul_inv_rev,lo,hi]
      rw [exp_sub y,exp_sub y];ring
    _≤(1+8*p.r)*lo - (1 - 4*p.r)*hi:=by
      gcongr
      · exact le_trans (exp_le_exp.mpr (by linarith)) p.expansion
      · linarith [add_one_le_exp (y-(p.x+2*p.r))]
    _≤_:=by
      rw [Band.mu,mul_sub s.a]
      change _≤lo-hi+_
      linarith [mul_le_mul_of_nonneg_left l2 p.pos.le,
        mul_le_mul_of_nonneg_left h2 p.pos.le]
lemma supplies (hb:Fit s.a b) (u) (hu : |log u - p.x| ≤ p.r) :
    Supplies s.soft s.a s.g b u (p.band b):=by
  intro w hw he
  rw [abs_le] at hu he
  have h:exp (-4*s.g)<p.r :=
    lt_of_lt_of_le (exp_lt_exp.mpr (by linarith [s.g0])) p.ge
  have hl:p.x - 2*p.r<log w:=by linarith
  have hr:log w<p.x+2*p.r:=by linarith
  constructor
  · rw [Band.Inside,b.a_scale hw,b.b_scale hw]
    rw [← exp_log hw]
    exact ⟨mul_lt_mul_of_pos_right (exp_lt_exp.mpr hl) b.pos,
      mul_lt_mul_of_pos_right (exp_lt_exp.mpr hr) b.pos'⟩
  intro hs
  rw [← exp_log hw]
  apply (p.mass hb _ hl hr).trans
  have hrd:p.r=s.dust :=
    le_antisymm (by simpa [mesh,hs] using p.le) p.ge
  rw [hrd]
  exact add_le_add le_rfl (soak (by linarith [s.huge]))
end Spot
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def overhead (A H:ℝ) :=
  1+H*(1000*H*(A*H))*(3000*A)+H
namespace Stage
variable [NumberField K] (s:Stage K)
abbrev Sensor:=(Fin s.L) ⊕ (s.Call×Fin s.samples)
def spot:s.Sensor→s.Spot
  | .inl _=>s.central
  | .inr (_,i)=>s.sample i
lemma roster_hard (h:s.soft=false) :
    (Fintype.card s.Sensor:ℝ)≤overhead s.A s.H*s.L*(s.g+log s.L):=by
  let b:=s.g+log s.L
  have hb:1≤b:=by unfold b;linarith [s.huge,s.log0]
  have hh:=s.H0
  have ha:=s.A0
  have rt:=row_count.trans s.highD
  have ht:0 ≤ s.tokens:=(Nat.cast_nonneg _).trans s.key_count
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]
  push_cast
  calc
    _ ≤ s.L*b+s.H*s.tokens*(3000*s.A):=add_le_add
      (le_mul_of_one_le_right (by positivity) hb)
      (mul_le_mul (mul_le_mul rt s.key_count (by positivity) hh.le)
        (s.samples_hard h) (by positivity) (by positivity))
    _=(1+s.H*(1000*s.H*(s.A*s.H))*(3000*s.A))*s.L*b:=by
      unfold tokens R M P deep b
      ring
    _≤overhead s.A s.H*s.L*b:=by
      have:0<b:=by linarith
      gcongr
      exact le_add_of_nonneg_right hh.le
def initial:Fin s.m ↪ s.Sensor where
  toFun i := .inl (Fin.castLE s.scale.lower i)
  inj':=by
    intro i j he
    have hv:=congrArg Fin.val (Sum.inl.inj he)
    exact Fin.ext hv
def bare:=Finset.univ.map s.initial
open scoped Classical in
def pad:=Finset.univ \ s.bare
lemma pad_prefix (j:Fin s.L) (h:Sum.inl j∈s.pad):¬ j.val<s.m:=by
  classical
  intro hj
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_map.mpr ⟨⟨_,hj⟩,Finset.mem_univ _,rfl⟩)
lemma bare_cost (b:Band) :
    ∑ i∈s.bare,((s.spot i).band b).ell=s.m*(b.ell+4*s.dust):=by
  rw [bare,Finset.sum_map]
  change ∑ _i:Fin s.m,(s.central.band b).ell=_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,s.central.width]
  rfl
def far (j:s.Call):=2*s.t j+dim K
open scoped Classical in
def sensitivity (j:s.Call) (σ:Arch K) :=
  if row σ=j.1 then 2*s.t j else s.far j
lemma at_focus (j:s.Call):s.sensitivity j (s.focus j)=2*s.t j:=by
  rw [sensitivity]
  exact ite_eq_left (InfinitePlace.mk_embedding j.1)
def precision:s.Sensor→Arch K→ℝ
  | .inl _=>fun _=>2*s.g
  | .inr (j,_)=>s.sensitivity j
lemma sensitivity_ge (j σ):10 ≤ s.sensitivity j σ:=by
  unfold sensitivity far
  split <;> linarith [s.precise j,s.huge,dim_ge (K:=K)]
lemma precision_ge (i σ):10 ≤ s.precision i σ:=by
  rcases i with _|⟨j,_⟩
  · rw [precision];linarith [s.huge]
  · exact s.sensitivity_ge j σ
lemma precision_star (i σ):s.precision i (star σ)=s.precision i σ:=by
  rcases i with _|⟨j,_⟩
  · rfl
  · simp only [precision,sensitivity]
    rw [row_star]
variable [IsTotallyComplex K]
lemma errors_single (j:s.Call) :
    ∑ σ,exp (-(s.sensitivity j σ))≤3*exp (-(2*s.t j)):=by
  classical
  have bound σ:exp (-(s.sensitivity j σ)) ≤
      (if row σ=j.1 then exp (-(2*s.t j)) else 0)+exp (-(s.far j)):=by
    unfold sensitivity
    split
    · exact le_add_of_nonneg_right (exp_pos _).le
    · simp
  apply (Finset.sum_le_sum (fun σ _=>bound σ)).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    row_filter,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,arch_count]
  have:dim K*exp (-(s.far j))≤exp (-(2*s.t j)):=soak (by unfold far;linarith)
  push_cast
  linarith
lemma errors_call (j:s.Call) :
    s.samples * ∑ σ,exp (-(s.sensitivity j σ))≤exp (-(s.t j)):=by
  apply (mul_le_mul s.samples_all (s.errors_single j) (by positivity) (exp_pos _).le).trans
  rw [mul_left_comm, ← exp_add]
  exact soak (by linarith [s.precise j,s.huge])
lemma errors :
    ∑ i, ∑ σ,exp (-(s.precision i σ))≤dim K*s.L*exp (-s.g):=by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [precision,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,arch_count]
  nth_rw 1 [← add_halves (dim K*s.L*exp (-s.g))]
  apply add_le_add
  · have h:2*exp (-(2*s.g))≤exp (-s.g):=soak (by linarith [s.huge])
    have hd:0<dim K:=by linarith [dim_ge (K:=K)]
    linarith [mul_le_mul_of_nonneg_left h (show 0≤dim K*s.L by positivity)]
  · exact (Finset.sum_le_sum (fun j _=>s.errors_call j)).trans s.budget
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
abbrev Other (k:ℕ) :=
  s.alphabet×(Fin s.L→Parcel K k)×(s.pad→Bool)
def Msg (k:ℕ):=s.Map×s.Other k
instance (k:ℕ):Finite (s.Msg k):=by unfold Msg;infer_instance
instance (k:ℕ):Nonempty (s.Msg k):=by unfold Msg;infer_instance
def rootRow (K:Type) [Field K] [NumberField K]:Row K:=Classical.ofNonempty
abbrev Cue (k:ℕ) (v:Row K) :=
  ((σ:Arch K) → row σ=v→Fin s.J→Bool)×(rootRow K=v→s.Other k)
def post {k:ℕ} (v:Row K) (m:s.Msg k):s.Cue k v :=
  (fun σ _=>m.1 σ,fun _=>m.2)
lemma posting (k):Bijective (fun (m:s.Msg k) v=>s.post v m):=by
  let undo (p:∀ v,s.Cue k v):s.Msg k :=
    (fun σ=>(p _).1 σ rfl,(p _).2 rfl)
  constructor
  · exact LeftInverse.injective (g:=undo) (fun _=>rfl)
  intro p
  refine ⟨undo p, ?_⟩
  funext v
  apply Prod.ext
  · funext σ h;subst v;rfl
  · funext h;subst v;rfl
lemma msg_log (k) :
    log (Nat.card (s.Msg k)) =
      dim K*(s.J*log 2) +
      (log s.alphabet.card+(s.L*(dim K*(k*log 2))+s.pad.card*log 2)):=by
  have pos:=Finset.card_pos.mpr s.abundant.1
  simp only [Msg,Map,Other,Nat.card_prod,Nat.card_fun,Parcel.count]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_bool,
    Fintype.card_fin,Embeddings.card]
  push_cast
  rw [log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
  simp [log_pow,dim]
lemma entropy (k:ℕ) (b:Band) :
    dim K*(s.v k - rdLog K/2 - s.L*exp (-s.g)) - s.m*b.ell ≤
    log (Nat.card (s.Msg k)) -
      ((∑ i∈s.bare,((s.spot i).band b).ell)+s.pad.card*log 2):=by
  have hd:=dim_ge (K:=K)
  have hd0:0<dim K:=by linarith
  have h:s.loss+4*s.dust≤exp (-s.g):=by
    have h₁:2*s.loss≤exp (-s.g):=soak (by linarith [s.huge])
    have h₂:8*s.dust≤exp (-s.g):=soak (by linarith [s.huge])
    linarith
  have alloc:dim K*s.loss+s.m*(4*s.dust)≤dim K*s.L*exp (-s.g):=by
    have high:=mul_le_mul_of_nonneg_left h (show 0≤dim K*s.L by positivity)
    rw [mul_add] at high
    have a:dim K≤dim K*s.L:=le_mul_of_one_le_right hd0.le s.hL
    have b:s.m≤dim K*s.L :=
      s.mL.trans (le_mul_of_one_le_left (by positivity) hd)
    have hl:0<s.loss:=exp_pos _
    have hp:=s.dust_pos
    apply le_trans _ high
    exact add_le_add (mul_le_mul_of_nonneg_right a hl.le)
      (mul_le_mul_of_nonneg_right b (by positivity))
  have lb:=s.abundant.2
  unfold fine at lb
  rw [s.msg_log,s.bare_cost,v]
  linarith
namespace Msg
variable {s} {k:ℕ}
def digit (m:s.Msg k) (j:s.Call):ℤ:=s.bit m.1 m.2.1 j.2
def parcel (m:s.Msg k) (j:Fin s.L):=m.2.2.1 j
def r (m:s.Msg k):=s.boost m.1 m.2.1
def mark (b:Bool):𝓞 K:=if b then 1 else 0
open scoped Classical in
def offset (m:s.Msg k) (i:s.Sensor):𝓞 K :=
  if h:i∈s.pad then mark (m.2.2.2 ⟨i,h⟩) else 0
lemma gap (m:s.Msg k) (i):m.offset i=0∨(i∈s.pad∧m.offset i=1):=by
  unfold offset mark
  split
  · split <;> simp_all
  · exact Or.inl rfl
lemma bits (m:s.Msg k) (j):m.digit j=0∨m.digit j=1:=s.bits _ _ _
lemma posted {m m':s.Msg k} {j} (hj:s.thin j=true)
    (eqn:s.post j.1 m=s.post j.1 m'):m.digit j=m'.digit j:=by
  apply s.posted j.1 _ ((s.thin_iff _).mp hj).2
  intro σ h
  exact congrArg (fun p=>p.1 σ h) eqn
omit [NumberField K] in
lemma mark_inj:Injective (mark (K:=K)):=by
  intro a b h
  cases a <;> cases b <;> simp_all [mark]
lemma recover {m m':s.Msg k} (hr:m.r=m'.r)
    (hp:∀ j,(m.parcel j).val=(m'.parcel j).val)
    (ho:∀ i,m.offset i=m'.offset i):m=m':=by
  obtain ⟨ha,hy⟩:=s.boost_inj hr
  refine Prod.ext ha (Prod.ext hy (Prod.ext ?_ ?_))
  · funext j
    apply Parcel.recover
    change _ ∣ (m.parcel j).val - (m'.parcel j).val
    rw [hp,sub_self]
    exact dvd_zero _
  · funext i
    have he:=ho i
    rw [offset,dite_eq_left i.property,offset,dite_eq_left i.property] at he
    exact mark_inj he
end Msg
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
open DeskTheory.Coupon
lemma forecast_zero {M U:Type} (b:Band) (w g:ℝ) (z:M→ℂ) (d:ℝ)
    (cue:M→U) (h:∀ m, ‖z m‖ ≤ exp (w-g)):Forecast b w g z d cue :=
  ⟨fun _=>0,fun m=>⟨by simpa using h m,by rw [norm_zero];positivity⟩⟩
lemma forecast_exact {M U:Type} [Nonempty M] (b:Band) (w g:ℝ)
    (z:M→ℂ) (d:ℝ) (cue:M→U)
    (h:∀ m m',cue m=cue m'→z m=z m')
    (bound:∀ m, ‖z m‖ ≤ exp (w+d*b.a - 3*g)):Forecast b w g z d cue:=by
  refine ⟨fun u=>z (invFun cue u),fun m=>⟨?_,bound _⟩⟩
  dsimp only
  rw [h (invFun cue (cue m)) m (invFun_eq ⟨m,rfl⟩),sub_self,norm_zero]
  positivity
namespace Stage
variable [NumberField K] (s:Stage K)
def height (j:s.Call) :=
  if s.thin j then s.A*(s.t j)^2+2*s.t j else -(2*s.t j)
def fee:=if s.soft then exp (-s.g) else s.C*s.g^2
lemma fee_pos:0<s.fee:=by
  have:=s.C0
  have:=s.g0
  unfold fee
  split <;> positivity
lemma t_pos (j):0<s.t j:=by linarith [s.precise j,s.g0]
lemma fee_covers {j} (hj:s.thin j=true) {r:ℝ} (hr:s.floor≤r) :
    s.height j+3*(2*s.t j) ≤ s.fee/s.a*r:=by
  obtain ⟨hard,ht⟩:=(s.thin_iff _).mp hj
  have htg:s.t j≤120*s.g:=by unfold t;linarith
  have ht0:=s.t_pos j
  have hg:=s.g0
  have ha:=s.A0
  have hc:=s.C0
  have hap:=s.a0
  rw [height,ite_eq_left hj,fee,ite_eq_right (by simp [hard])]
  calc
    _ ≤ s.A*(120*s.g)^2+2*(120*s.g)+3*(2*(120*s.g)):=by gcongr
    _≤250000*s.A*s.g^2:=by
      have le:s.g ≤ s.A*s.g^2:=(le_self_pow₀ (by linarith [s.huge]) (by decide)).trans
        (le_mul_of_one_le_left (by positivity) s.hA)
      linarith
    _=((1000000*s.A*s.A)*s.g^2/s.a)*s.floor:=by
      unfold floor;field_simp;ring
    _≤_:=mul_le_mul (by gcongr;exact s.hC) hr s.floor_pos.le (by positivity)
structure Radio (j:s.Call) where
  u:𝓞 K
  c:K
  w:ℝ
  pos:0≤w
  strong:s.A*(s.t j)^2≤w+s.height j
  peak:j.1 u=exp (w+s.height j)
  half:Half c
  hit:c*u=1
  even:2 ∣ u
  weak (σ:Arch K):row σ≠j.1 → ‖σ u‖ ≤ exp (w - s.far j)
lemma radios (w₀:ℝ):∃ r:∀ j,s.Radio j, ∀ j,w₀≤(r j).w:=by
  have h (j):∃ r:s.Radio j,w₀≤r.w:=by
    obtain ⟨w,u,c,hw,peak,half,hit,even,weak⟩:=beacon j.1 (s.height j)
      (max w₀ (max 0 (s.A*(s.t j)^2 - s.height j))) (s.far j)
    obtain ⟨h0,hp,hs⟩:w₀≤w∧0≤w∧s.A*(s.t j)^2≤w+s.height j:=by
      simpa only [max_le_iff,sub_le_iff_le_add] using hw
    exact ⟨⟨u,c,w,hp,hs,peak,half,hit,even,weak⟩,h0⟩
  choose r hr using h
  exact ⟨r,hr⟩
namespace Radio
variable {s} {j:s.Call} (r:s.Radio j) {k:ℕ}
def signal (m:s.Msg k):𝓞 K :=
  if m.digit j=0 then 0 else r.u
lemma signal_even (m:s.Msg k):2 ∣ r.signal m:=by
  unfold signal
  split
  · exact dvd_zero _
  · exact r.even
lemma decode (m:s.Msg k):r.c*r.signal m=m.digit j:=by
  rcases m.bits j with e|e
  · simp [signal,e]
  · simpa [signal,e] using r.hit
lemma level (m:s.Msg k) (σ:Arch K) :
    ‖σ (r.signal m)‖ ≤ ‖σ r.u‖ := by
  unfold signal
  split <;> simp
lemma tiny (σ:Arch K) (quiet:¬(row σ=j.1∧s.thin j=true)) (m:s.Msg k) :
    ‖σ (r.signal m)‖ ≤ exp (r.w - s.sensitivity j σ):=by
  apply (r.level ..).trans
  rw [sensitivity]
  split
  · rename_i e
    change row σ r.u≤_
    rw [e,r.peak,height,ite_eq_right (fun h=>quiet ⟨e,h⟩)]
    exact le_rfl
  · exact r.weak _ ‹_›
lemma forecast (k:ℕ) (b:Band) (hb:s.floor≤b.a) (σ:Arch K) :
    Forecast b r.w (s.sensitivity j σ) (fun m:s.Msg k=>σ (r.signal m))
      (s.fee/s.a) (s.post (row σ)):=by
  by_cases h:row σ=j.1∧s.thin j=true
  · apply forecast_exact
    · intro m m' eqn
      rw [h.1] at eqn
      simp [signal,Msg.posted h.2 eqn]
    · intro m
      apply (r.level ..).trans
      change row σ r.u≤_
      rw [sensitivity,ite_eq_left h.1,h.1,r.peak,exp_le_exp]
      linarith [s.fee_covers h.2 hb]
  · exact forecast_zero _ _ _ _ _ _ (r.tiny σ h)
open scoped Classical in
def pool :=
  (HR.box (K:=K) 0 (fun σ=>4*exp (r.w+s.sensitivity j σ))).image
    (fun x:𝓞 K=>r.c*x)
def address:Address K where
  focus:=s.focus j
  t:=s.t j
  thin:=s.thin j
  pool:=r.pool
lemma pool_mem (x:𝓞 K) (hx:∀ σ:Arch K, ‖σ x‖ ≤ exp (r.w+s.sensitivity j σ)) :
    r.c*x∈r.pool:=by
  classical
  refine Finset.mem_image.mpr ⟨x,HR.mem_box.mpr (fun σ => ?_),rfl⟩
  rw [Pi.zero_apply,sub_zero]
  linarith [hx σ,abs_har_le σ x]
lemma calibrated (x:K) {a b:ℝ} (hx : ‖s.focus j x‖ ≤ exp a)
    (hab:a≤b+(r.w+s.height j)) :
    ‖s.focus j (r.c*x)‖ ≤ exp b:=by
  have hu : ‖s.focus j r.u‖ = exp (r.w+s.height j) :=
    (InfinitePlace.norm_embedding_eq ..).trans r.peak
  rw [← mul_le_mul_iff_left₀ (exp_pos (r.w+s.height j)), ← exp_add, ← hu,
    ← norm_mul, ← map_mul,mul_right_comm,r.hit,one_mul]
  exact hx.trans (exp_le_exp.mpr hab)
lemma normal (x:𝓞 K) (hx:∀ σ:Arch K, ‖σ x‖ ≤ exp (r.w+s.sensitivity j σ)) :
    r.c*x∈r.pool ∧ ‖s.focus j (r.c*x)‖ ≤
      exp (if s.thin j then -s.A*(s.t j)^2 else 100*s.t j):=by
  refine ⟨r.pool_mem x hx,r.calibrated _ (hx _) ?_⟩
  rw [s.at_focus,height]
  split <;> linarith [s.t_pos j]
lemma special (x:𝓞 K) (hx:∀ σ:Arch K, ‖σ x‖ ≤ 1) :
    r.c*x∈r.pool ∧ ‖s.focus j (r.c*x)‖ ≤ exp (-s.A*(s.t j)^2):=by
  constructor
  · exact r.pool_mem x (fun σ=>(hx _).trans (one_le_exp_iff.mpr (by
      linarith [s.sensitivity_ge j σ,r.pos])))
  · exact r.calibrated _ ((hx _).trans_eq exp_zero.symm) (by linarith [r.strong])
end Radio
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
structure Enough (U:ℝ):Prop where
  count:(Fintype.card s.Sensor:ℝ)≤U
  gap:1/U ≤ s.dust*s.floor
  hi (i σ):s.precision i σ≤U
lemma enough:∀ᶠ U in atTop,s.Enough U:=by
  have high:∀ᶠ U in atTop, ∀ i σ,s.precision i σ≤U :=
    eventually_all.mpr fun _=>eventually_all.mpr fun _=>eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (Fintype.card s.Sensor:ℝ),
    eventually_ge_atTop (1/(s.dust*s.floor)),eventually_gt_atTop 0,high] with U a b c h
  exact ⟨a,(div_le_iff₀ c).mpr (by
    rwa [mul_comm, ← div_le_iff₀ (mul_pos s.dust_pos s.floor_pos)]),h⟩
structure Trial where
  radio:∀ j,s.Radio j
  k:ℕ
  responses:Responses K
  mixer:s.Mixer (fun j=>responses (radio j).address) k
  b:Band
  fit:Fit s.a b
namespace Trial
variable {s} (d:s.Trial)
def w:s.Sensor→ℝ
  | .inl _=>s.wpre d.k
  | .inr (j,_)=>(d.radio j).w
def center:s.Sensor→s.Msg d.k→𝓞 K
  | .inl j,m=>tint s.ϖ s.m j*(m.parcel j).val
  | .inr (j,_),m=>(d.radio j).signal m
variable [IsTotallyComplex K]
def design:Design K where
  J:=Row K
  owner:=row
  pair:=row_pair
  M:=s.Msg d.k
  Message:=s.Cue d.k
  post:=s.post
  equiv:=s.posting d.k
  v:=s.v d.k
  I:=s.Sensor
  band i:=(s.spot i).band d.b
  w:=d.w
  prec:=s.precision
  fee:=s.fee
  center:=d.center
  goal i m:=m.offset i+d.center i m
  pad:=s.pad
def layout:Layout s.L d.design where
  k:=d.k
  p j m:=(Msg.parcel m j).val
  z:=s.z d.k
  r:=Msg.r
  T:=s.Call
  atTok j:=(d.radio j).address
  bit j m:=Msg.digit m j
  coeff:=d.mixer.coeff
lemma offset (i:d.design.I) (m:d.design.M) :
    (d.design.goal - d.design.center) i m=Msg.offset m i:=add_sub_cancel_right _ _
lemma close (i:d.design.I) (σ:Arch K) (m:d.design.M) :
    ‖σ ((d.design.goal - d.design.center) i m)‖ ≤ 1:=by
  rw [d.offset]
  rcases Msg.gap m i with h|⟨_,h⟩ <;> simp [h]
lemma unpad:d.design.unpad=s.bare:=by
  classical
  ext i
  rw [Design.unpad,Finset.mem_sdiff]
  change s.Sensor at i
  change (i∈Finset.univ∧i∉s.pad)↔i∈s.bare
  simp [pad] <;> exact fun _=>Finset.mem_univ _
lemma good {U} (h:s.Enough U) :
    d.design.Good s.soft s.m s.L s.a d.b s.g s.C (overhead s.A s.H) U where
  entropy:=by rw [d.unpad];exact s.entropy d.k d.b
  count:=h.count
  hard:=s.roster_hard
  lower i:=s.floor_ge.trans ((s.spot i).lower d.fit)
  upper i:=(s.spot i).upper d.fit
  ratio i:=(s.spot i).ratio d.fit
  gap i:=h.gap.trans ((s.spot i).gap d.fit)
  lo:=s.precision_ge
  hi:=h.hi
  symm:=s.precision_star
  errors:=s.errors
  fee_pos:=s.fee_pos
  fee_le:=le_rfl
  forecast:=by
    rintro (j|⟨j,n⟩) σ
    · exact forecast_zero _ _ _ _ _ _ (fun m=>s.parcel_tint (Msg.parcel m j) j σ)
    · exact (d.radio j).forecast d.k _ ((s.sample n).lower d.fit) σ
  tiny:=by
    rintro soft (j|⟨j,n⟩) σ m
    · exact s.parcel_tint (Msg.parcel m j) j σ
    · have hf:s.thin j=false:=by simp [thin,soft]
      exact (d.radio j).tiny σ (by simp [hf]) m
  close:=d.close
lemma lift (j) (m m') (h:2^d.layout.k ∣ d.layout.p j m - d.layout.p j m') :
    d.layout.p j m=d.layout.p j m' :=
  congrArg Parcel.val (Parcel.recover (Msg.parcel m j) (Msg.parcel m' j) h)
lemma feed (j:s.Call) (n:Fin s.samples) :
    Feed d.design s.A (d.layout.atTok j) (d.layout.bit j) (Sum.inr (j,n)) (d.radio j).c where
  half:=(d.radio j).half
  center:=(d.radio j).decode
  normal x hx:=(d.radio j).normal x hx
  special m:=(d.radio j).special _ (fun σ=>d.close (Sum.inr (j,n)) σ m)
lemma valid:d.layout.Valid s.ϖ s.soft s.m s.a d.b s.g s.A s.B s.C d.responses where
  bits j m:=Msg.bits m j
  repr m:=d.mixer.repr (Prod.fst m) (Prod.snd m).1
  injective:=by
    intro x y h
    simp only [Prod.mk.injEq] at h
    apply Msg.recover h.1 (fun j=>congrFun h.2.1 j)
    intro i
    exact (d.offset i x).symm.trans ((congrFun h.2.2 i).trans (d.offset i y))
  gap i m:=by rw [d.offset];exact Msg.gap m i
  divisible:=by
    rintro (j|⟨j,n⟩) h m
    · left
      change _ ∣ tint s.ϖ s.m j*_
      rw [tint,ite_eq_right (s.pad_prefix j h)]
      exact dvd_mul_right _ _
    · exact Or.inr ((d.radio j).signal_even m)
  lift:=d.lift
  nonneg:=s.z_nonneg d.k
  size j m:=s.parcel_size (Msg.parcel m j)
  pre j:=by
    refine ⟨Sum.inl j,s.central.supplies d.fit 1 ?_,fun _=>rfl, ?_⟩
    · simpa [central] using s.dust_pos.le
    · intro m x hx σ
      exact s.parcel_noisy (s.parcel_tint (Msg.parcel m j) j σ) (hx σ)
  tokens j:=by
    change s.g ≤ s.t j
    linarith [s.precise j,s.g0]
  budget:=s.budget
  booster j u lo hi:=by
    obtain ⟨n,hn⟩:=s.cover lo hi
    exact ⟨Sum.inr (j,n),(s.sample n).supplies d.fit u hn,_,d.feed j n⟩
  output x hx m:=d.mixer.output x hx (Prod.fst m) (Prod.snd m).1
end Trial
lemma deliver [IsTotallyComplex K] (responses:Responses K) {U} (h:s.Enough U)
    (w₀:ℝ) :
    ∀ᶠ k in atTop, ∀ b,Fit s.a b →
      ∃ d:Design K,
        d.Good s.soft s.m s.L s.a b s.g s.C (overhead s.A s.H) U ∧
        d.v=s.v k∧(∀ i,w₀≤d.w i) ∧
        ∃ l:Layout s.L d,l.Valid s.ϖ s.soft s.m s.a b s.g s.A s.B s.C responses:=by
  obtain ⟨r,hr⟩:=s.radios w₀
  filter_upwards [s.mixers (fun j=>responses (r j).address),
    eventually_ge_atTop ⌈2*w₀⌉₊] with k mix hk
  intro b hb
  obtain ⟨mixer⟩:=mix
  let t:s.Trial:=⟨r,k,responses,mixer,b,hb⟩
  refine ⟨t.design,t.good h,rfl,?_,t.layout,t.valid⟩
  rintro (_|⟨j,_⟩)
  · change w₀ ≤ s.wpre k
    have:2*w₀≤k:=(Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    unfold wpre
    linarith [mul_le_mul_of_nonneg_left ln2_dn (Nat.cast_nonneg k),s.P0]
  · exact hr _
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def boostWidth (W:ℝ) {L:ℕ} (i:Fin L):=W+i.val*log 2
lemma cofinal {L:ℕ} (hL:0<L) (W:ℝ) {P:Fin L→ℕ→Prop}
    (h:∀ i, ∀ᶠ k in atTop,P i k) :
    ∀ᶠ v:ℝ in atTop, ∃ i k,P i k ∧
      v≤L*(k*log 2)+boostWidth W i∧L*(k*log 2)+boostWidth W i≤v+1:=by
  obtain ⟨k₀,h₀⟩:=eventually_atTop.1 (eventually_all.2 h)
  have pos:0<log 2:=by linarith [ln2_dn]
  filter_upwards [eventually_ge_atTop (W+k₀*L*log 2)] with v hv
  let z:=(v-W)/log 2
  let n := ⌈z⌉₊
  have hz:k₀*(L:ℝ)≤z:=(le_div_iff₀ pos).mpr (by linarith)
  have hk:k₀≤n/L:=by
    rw [Nat.le_div_iff_mul_le hL]
    exact_mod_cast hz.trans (Nat.le_ceil z)
  let i:Fin L:=⟨n % L,Nat.mod_lt _ hL⟩
  let k:=n/L
  have e:i.val+L*k=n:=Nat.mod_add_div n L
  refine ⟨i,k,h₀ k hk i, ?_⟩
  rw [show L*(k*log 2)+boostWidth W i=W+n*log 2 by
    rw [boostWidth, ← e];push_cast;ring]
  have lo:v-W≤n*log 2:=(div_le_iff₀ pos).mp (Nat.le_ceil z)
  have upper:(n:ℝ)-1≤z:=sub_le_iff_le_add.mpr
    (Nat.ceil_lt_add_one (le_trans (by positivity) hz)).le
  have:=(le_div_iff₀ pos).mp upper
  constructor <;> linarith [ln2_up]
lemma high_exists [NumberField K] (ϖ:𝓞 K) (A B:ℝ) :
    ∃ H:ℝ,1000≤H∧A≤H∧B≤H∧dim K≤H∧HR.rad K≤H ∧
      (∀ σ:Arch K, ‖σ ϖ‖ ≤ H)∧Fintype.card (Chip (.wide (K:=K)))≤H:=by
  apply Eventually.exists (f:=atTop)
  simp only [eventually_and,eventually_all]
  exact ⟨eventually_ge_atTop _,eventually_ge_atTop _,eventually_ge_atTop _,
    eventually_ge_atTop _,eventually_ge_atTop _,fun _=>eventually_ge_atTop _,
    eventually_ge_atTop _⟩
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder
open Payload Real Filter
lemma layouts:Layouts:=by
  intro A hA
  let C:=1000000*A*A
  have hC:A≤C:=by unfold C;nlinarith
  refine ⟨C,hC, ?_⟩
  intro K _ _ _ _ ϖ B hB
  obtain ⟨H,high,highA,highB,highD,highRad,highTint,highN⟩:=high_exists ϖ A B
  have ha:0<A:=by linarith
  have hh:0<H:=by linarith
  refine ⟨overhead A H,highB.trans (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro soft m L a scale g hg responses
  have hL:=scale.pos.trans_le scale.lower
  have hL':1≤(L:ℝ):=by exact_mod_cast hL
  let W:=Payload.span A H g L
  have big:(L:ℝ)≤W:=by
    have h₁:1≤deep H g L :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [log_nonneg hL'])
    calc
      _=1*(1*L*1:ℝ):=by ring
      _≤100*(A*L*deep H g L):=by gcongr;norm_num
  let s (i:Fin L):OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload.Stage K :=
    { A,hA,C
      hC:=le_rfl
      ϖ,B,hB,H,high,highA,highB,highD,highRad,highTint,highN
      soft,m,L,a,scale,g,hg
      W:=boostWidth W i
      lo:=le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (by linarith [ln2_dn]))
      hi:=by
        have hi:(i.val:ℝ)≤L:=by exact_mod_cast i.isLt.le
        have:=(mul_le_of_le_one_right (Nat.cast_nonneg i.val) ln2_up).trans (hi.trans big)
        change W+i.val*log 2≤2*W
        linarith }
  obtain ⟨U,hu,enough⟩:=((eventually_ge_atTop (1:ℝ)).and
    (eventually_all.mpr fun i=>(s i).enough)).exists
  refine ⟨U,hu,fun w₀ => ?_⟩
  filter_upwards [cofinal hL W (fun i=>(s i).deliver responses (enough i) w₀)] with v h
  obtain ⟨i,k,hk,lo,hi⟩:=h
  intro b hb
  obtain ⟨d,good,dv,wide,l,valid⟩:=hk b hb
  exact ⟨d,good,dv.symm ▸ lo,dv.symm ▸ hi,wide,l,valid⟩
end OAI.NumberTheory.RankCircuits.Sharp.Encoder
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum
lemma reserve_band {r:ℝ} (hr:0<r) {U:Set ℝ} (h:IsOpen U) (hu:r∈U) :
    ∃ b:Band,b.a<r∧r<b.b∧Set.Ioo b.a b.b ⊆ U:=by
  obtain ⟨a,c,hac,e⟩:=mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds hu)
  exact ⟨⟨max a (r/2),c,by positivity,by grind⟩,
    max_lt hac.1 (by linarith),hac.2,fun _ ht=>e ⟨(le_max_left ..).trans_lt ht.1,ht.2⟩⟩
namespace Stage
variable {K:Type} [Field K] {R:Stage K} (F:Frame R.S)
  {U:Set F.M} {x:R.A} {P:R.Port}
lemma e_slab (b:Band) (x:R.A) :
    R.p.e F (F.slab b) x=R.slab b.a b.b x:=by
  let G:=(hdir R.S).f
  rw [R.p.cross_eq (F.slab_tandem G b),G.slab_eq, ← R.p.inter G
    (isCell_half _ (neg_ne_zero.mpr b.pos.ne')) (isCell_half _ b.pos'.ne')]
  rfl
lemma slab_pos {S:Scene} (F:Frame S) (b:Band):PosBand (F.slab b):=⟨_,_,b.pos,Set.Subset.rfl⟩
variable {F}
def Port.Stable (P:R.Port) :=
  ∀ (F:Frame R.S) U,IsCell U → ∀ x,P x→P (R.p.e F U x)
lemma Port.stable_bot:(⊥ : R.Port).Stable:=by
  intro _ _ _ x hx
  rw [bot_iff.mp hx,map_zero]
  exact Port.zero _
lemma Port.Stable.cell (st:P.Stable) (hu:IsCell U) (hp:PosBand U)
    {C:Set ℝ} (hc:IsClosed C) (hC:∀ q∈U,q.fst∈C)
    (h:∀ p:R.Point,p.r∈C→P (p.e x)) :
    P (R.p.e F U x):=by
  have on:P.On (R.p.e F U x):=by
    intro p
    change P (R.slice p.i _)
    rw [R.slice_comm _ _ _ hu x]
    by_cases hr:p.r∈C
    · exact st F U hu _ (h p hr)
    obtain ⟨b,l,r,e⟩:=reserve_band p.pos hc.isOpen_compl hr
    rw [← (p.loc x).slab_eq b.pos.ne' b.pos'.ne' l r, ← e_slab F,
      R.p.inter F hu (F.slab_cell b),
      show U ∩ F.slab b = ∅ from
         Set.eq_empty_iff_forall_notMem.mpr (fun q hq=>e hq.2 (hC q hq.1)),
      R.p.empty]
    exact P.zero
  obtain ⟨a,c,ha,sub⟩:=hp
  let b:Band:=⟨a,max c (a+1),ha,by norm_num⟩
  have hle:U ⊆ F.slab b :=
    fun _ hq=>⟨(sub hq).1,(sub hq).2.trans_le (le_max_left ..)⟩
  have k:=on.slab b.pos b.pos'
  rwa [← e_slab F,R.p.inter F (F.slab_cell b) hu,
    Set.inter_eq_right.mpr hle] at k
lemma Port.Stable.on_iff (st:P.Stable) :
    P.On x ↔ ∀ F U,IsCell U→PosBand U→P (R.p.e F U x):=by
  refine ⟨fun h _ _ hu hp=>st.cell hu hp isClosed_univ
    (fun _ _=>Set.mem_univ _) (fun p _=>h p),fun h=>on_of_slab ?_⟩
  intro a b ha hb
  let F:Frame R.S:=Classical.ofNonempty
  rw [← e_slab F ⟨a,b,ha,hb⟩ x]
  exact h _ _ (F.slab_cell _) (slab_pos ..)
lemma Port.ok.of_band {b:Band} (h:P (R.p.e F (F.slab b) x))
    (p:R.Point) (l:b.a<p.r) (r:p.r<b.b):P (p.e x):=by
  rw [e_slab] at h
  exact h.of_slab b.pos.ne' b.pos'.ne' l r p.loc
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
open scoped TensorProduct
structure Radio (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (S:Scene) (p:Nat.Primes) (α:Type) [Finite α] where
  T:Tripods S
  w:World S p α
  pos:w.Forward
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
  (u:Radio K S p α)
abbrev A:=W p u.w.M.A
abbrev B:=Over K u.A
abbrev Q:=K ⊗[ℤ] u.A
def spectrum:Action S K u.Q :=
  Widen.action K u.w.M.wact
def inc:u.B →+* u.Q :=
  Over.lift Algebra.TensorProduct.includeRight.toRingHom
    ((algebraMap K u.Q).comp (algebraMap (𝓞 K) K))
lemma inc_tmul (a:u.A) (b:𝓞 K) :
    u.inc (a ⊗ₜ b)=(b:K) ⊗ₜ a:=by
  rw [inc,Over.lift_tmul]
  change (1 ⊗ₜ a)*((b:K) ⊗ₜ 1)=_
  simp
lemma inc_ofR (b:𝓞 K) :
    u.inc (Over.ofR _ b)=algebraMap K u.Q (b:K):=by
  rw [Over.ofR_apply,u.inc_tmul];rfl
lemma spectrum_inc (F:Frame S) (U:Set F.M) (x:u.B) :
    u.spectrum.e F U (u.inc x)=u.inc (u.w.M.oe F U x):=by
  induction x using TensorProduct.inductionWithZero with
  | tmul=>rw [inc_tmul,spectrum,Widen.tmul,Model.oe_tmul,inc_tmul]
  | _=>simp_all
lemma atColor_zero (v:K →+* u.w.M.A) (j:ℤ) {x:u.B} (h:u.inc x=0) (σ:Gal(K/ℚ)) :
    Over.atColor (W.ghost j) v σ x=0:=by
  let f:u.Q →ₐ[ℤ] u.w.M.A :=
    Algebra.TensorProduct.lift (v.comp σ.toAlgHom.toRingHom).toIntAlgHom
      (W.ghost j).toIntAlgHom (fun _ _=>Commute.all ..)
  have e (y:u.B):Over.atColor (W.ghost j) v σ y=f (u.inc y):=by
    induction y using TensorProduct.inductionWithZero with
    | zero=>simp
    | add _ _ ha hb=>rw [map_add,map_add,map_add,ha,hb]
    | tmul=>rw [Over.atColor_tmul,inc_tmul,mul_comm];simp [f]
  rw [e,h,map_zero]
lemma inc_inj:Function.Injective u.inc:=by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let v:=(algebraMap (Cp p) u.w.M.A).comp (Classical.ofNonempty:FinEmb K p)
  exact Over.ext (RingOfIntegers.basis K) fun i =>
    W.ext fun j=>by
      rw [map_zero,map_zero]
      exact Over.coord_zero_of_colors _ v x (u.atColor_zero v j hx) i
def rational (I:Ideal u.B):AddSubgroup u.Q:={
  carrier:={x | ∃ n:ℕ,0<n ∧ ∃ y∈I,n•x=u.inc y}
  zero_mem':=⟨1,one_pos,0,I.zero_mem,by simp⟩
  neg_mem':=by
    rintro _ ⟨n,h,y,hy,e⟩
    exact ⟨n,h,-y,I.neg_mem hy,by rw [smul_neg,e,map_neg]⟩
  , add_mem':=by
    rintro _ _ ⟨n,h,y,hy,e⟩ ⟨m,g,z,hz,f⟩
    exact ⟨m*n,mul_pos g h,m•y+n•z,I.add_mem (I.toAddSubgroup.nsmul_mem hy _)
      (I.toAddSubgroup.nsmul_mem hz _),by
        rw [map_add,map_nsmul,map_nsmul,← e, ← f,smul_add,← mul_smul,← mul_smul,mul_comm n m]⟩
}
lemma rational_full (x:u.Q):x∈u.rational ⊤ := by
  induction x using TensorProduct.inductionWithZero with
  | zero=>exact zero_mem _
  | add _ _ ha hb=>exact add_mem ha hb
  | tmul b a =>
    have:=IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hb:IsAlgebraic ℤ b :=
      IsAlgebraic.restrictScalars ℤ (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) b)
    obtain ⟨n,t,h,e⟩:=hb.exists_nsmul_eq (𝓞 K)
    exact ⟨n,Nat.pos_of_ne_zero h,a ⊗ₜ t,Submodule.mem_top,
      by rw [inc_tmul,TensorProduct.smul_tmul',e]⟩
lemma rational_product {I J H:Ideal u.B} (h:I*J≤H)
    {x y:u.Q} (hx:x∈u.rational I) (hy:y∈u.rational J) :
    x*y∈u.rational H:=by
  obtain ⟨n,hn,a,ha,e⟩:=hx
  obtain ⟨m,hm,b,hb,f⟩:=hy
  exact ⟨n*m,mul_pos hn hm,a*b,h (Ideal.mul_mem_mul ha hb),
    by rw [map_mul, ← e, ← f,smul_mul_assoc,mul_smul_comm, ← mul_smul]⟩
lemma rational_inc {I:Ideal u.B}
    (h:∀ n:ℕ,0<n → ∀ y:u.B,n•y∈I→y∈I) (x:u.B) :
    u.inc x∈u.rational I↔x∈I:=by
  refine ⟨?_,fun hx=>⟨1,one_pos,x,hx,one_smul ..⟩⟩
  rintro ⟨n,hn,y,hy,e⟩
  rw [← map_nsmul] at e
  exact h n hn x ((u.inc_inj e).symm ▸ hy)
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Radio
lemma extendEval {O K α A:Type*} [CommRing O] [Field K] [Finite α]
    [CommRing A] [Algebra K A]
    (ι:O →+* K) (s:(α→O) →+* A)
    (hs:∀ x,s (fun _=>x)=algebraMap K A (ι x)) :
    ∃ e:(α→K) →ₐ[K] A, ∀ x:α→O,e (ι ∘ x)=s x:=by
  classical
  let:=Fintype.ofFinite α
  let d (i j:α):O:=if i=j then 1 else 0
  let f (x:α→K) := ∑ i,x i•s (d i)
  have const (c:K):f (fun _=>c)=algebraMap K A c:=by
    have one : ∑ i,d i=1:=by ext j;simp [d]
    simp only [f, ← Finset.mul_sum, ← map_sum,one,map_one,Algebra.smul_def,mul_one]
  have eval (x:α→K) (j:α):f x*s (d j)=x j•s (d j):=by
    have key (i):d i*d j=if i=j then d j else 0:=by
      ext k
      by_cases h:j=k
      · subst k;by_cases g:i=j <;> simp [d,g]
      · split <;> simp [d,h]
    simp [f,Finset.sum_mul, ← map_mul,key,apply_ite s]
  let e:(α→K) →ₐ[K] A :=
    { toFun:=f
      map_one':=(const 1).trans (map_one _)
      map_zero':=(const 0).trans (map_zero _)
      map_add':=by simp [f,add_smul,Finset.sum_add_distrib]
      map_mul' x y:=by
        change _=f x * ∑ i,y i•s (d i)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_smul_comm,eval,smul_smul,Pi.mul_apply,mul_comm (y i)]
      commutes':=const }
  exact ⟨e,fun x=>by
    have z : ∑ i,(fun _=>x i)*d i=x:=by ext j;simp [d]
    change f _=_
    simp only [f,Function.comp_apply,Algebra.smul_def, ← hs, ← map_mul, ← map_sum,z]⟩
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
  (u:Radio K S p α)
def R:Stage K:=Microscope.lens u.spectrum u.T
def embed:u.B →+* u.R.A :=
  (Microscope.embed u.spectrum u.T).toRingHom.comp u.inc
lemma embed_inj:Function.Injective u.embed :=
  (Microscope.embed_inj _ _).comp u.inc_inj
lemma embed_e (F:Frame S) (U:Set F.M) (x:u.B) :
    u.R.p.e F U (u.embed x)=u.embed (u.w.M.oe F U x) :=
  (Microscope.embed_e ..).trans (congrArg _ (u.spectrum_inc ..))
lemma embed_ofR (b:𝓞 K) :
    u.embed (Over.ofR _ b)=algebraMap K u.R.A (b:K):=by
  change Microscope.embed u.spectrum u.T (u.inc _)=_
  rw [u.inc_ofR]
  exact AlgHom.commutes ..
lemma has_tuner:∃ e:(α→K) →ₐ[K] u.R.A,
    ∀ x:α→𝓞 K,e (fun a=>x a)=u.embed (u.w.signal x) :=
  extendEval (algebraMap (𝓞 K) K) (u.embed.comp u.w.signal)
    (fun x=>(congrArg u.embed (u.w.signal_const x)).trans (u.embed_ofR x))
def tune:=u.has_tuner.choose
def hear:(α→𝓞 K) →+* u.R.A :=
  u.tune.toRingHom.comp
    (RingHom.pi fun a=>(algebraMap (𝓞 K) K).comp (Pi.evalRingHom _ a))
lemma hear_eq (x:α→𝓞 K):u.hear x=u.embed (u.w.signal x) :=
  u.has_tuner.choose_spec x
lemma e_hear (F:Frame S) (U:Set F.M) (x:α→𝓞 K) :
    u.R.p.e F U (u.hear x)=u.embed (u.w.M.oe F U (u.w.signal x)):=by
  rw [hear_eq,embed_e]
lemma tune_rec {β:Type} [Finite β] (f:α→β) (P:u.R.A→Prop)
    (zero:P 0)
    (add:∀ ⦃x y⦄, P x→P y→P (x+y))
    (smul:∀ ⦃x⦄, P x → ∀ c:K,P (c•x))
    (binary:∀ g:β→𝓞 K,(∀ b,g b=0∨g b=1)→P (u.hear (g ∘ f)))
    (x:β→K):P (u.tune (x ∘ f)):=by
  classical
  let:=Fintype.ofFinite β
  let d (b i:β):𝓞 K:=if b=i then 1 else 0
  have e:x ∘ f = ∑ b,x b•(fun a=>(d b (f a):K)):=by ext;simp [d]
  rw [e,map_sum]
  exact Finset.sum_induction _ P add zero fun b _=>by
    rw [map_smul]
    exact smul (binary (d b) (fun i=>by unfold d;split <;> simp)) _
abbrev Coord (K:Type) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)
section
omit [IsGalois ℚ K]
def coeff (i:Coord K):=(RingOfIntegers.basis K).coord i
lemma coeff_ext {x y:𝓞 K} (h:∀ i,coeff i x=coeff i y):x=y :=
  (RingOfIntegers.basis K).repr.injective (Finsupp.ext h)
end
variable (F:Frame S) (U:Set F.M)
def recd (x:α→𝓞 K):u.B :=
  u.w.M.oe F U (u.w.signal x)
def coord (i:Coord K):u.B →ₗ[u.A] u.A:=Over.coord (RingOfIntegers.basis K) i
lemma coord_oe (x:u.B) (i:Coord K) :
    u.coord i (u.w.M.oe F U x)=u.w.M.wact.e F U (u.coord i x) :=
  u.w.M.coord_oe ..
lemma coord_recd (x:α→𝓞 K) (i:Coord K) :
    u.coord i (u.recd F U x)=u.w.proj F U (fun a=>coeff i (x a)):=by
  rw [recd,coord_oe,coord,World.coord_signal]
  rfl
lemma ehear_zero (x:α→𝓞 K) :
    u.R.p.e F U (u.hear x)=0 ↔
      ∀ i,u.w.proj F U (fun a=>coeff i (x a))=0:=by
  simp only [← coord_recd,e_hear,map_eq_zero_iff _ u.embed_inj,recd]
  exact ⟨fun h i=>h ▸ map_zero _,fun h =>
    Over.ext _ fun i=>(h i).trans (map_zero _).symm⟩
lemma hear_pos (x:α→𝓞 K):u.R.Pos (u.hear x):=by
  intro d hd hd'
  have c : -d<0:=by simpa using hd
  have e:u.R.below (-d) (u.hear x)=0:=by
    unfold Stage.below Normal.cut
    erw [ehear_zero]
    intro i
    exact u.pos _ _ (isCell_half _ c.ne) ⟨-d,c,fun q hq=>by
      rw [← Frame.inner_H]
      exact hq⟩ _
  have g:=u.R.split c.ne (u.hear x)
  rw [e,zero_add,Stage.above,neg_neg] at g
  exact ⟨hd',g⟩
lemma tune_pos (x:α→K):u.R.Pos (u.tune x) :=
  u.tune_rec id u.R.Pos u.R.Pos.zero (fun _ _=>Stage.Port.ok.add)
    Stage.ge_scalar (fun _ _=>u.hear_pos _) x
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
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
def tone (P:WPrism ν J) (x:α→ι→ℤ) (r:ι→P.R):α→Ainf p :=
  fun a=>P.map (r ⬝ᵥ (fun i=>x a i))
lemma tone_zero (x:α→ι→ℤ):P.tone x 0=0:=by ext;simp [tone]
lemma tone_add (x:α→ι→ℤ) (r s) :
    P.tone x (r+s)=P.tone x r+P.tone x s:=by funext;simp [tone,add_dotProduct]
lemma tone_smul (x:α→ι→ℤ) (c) (r) :
    P.tone x (c•r)=P.map c•P.tone x r:=by
  funext;simp [tone,smul_dotProduct,smul_eq_mul]
structure Ray (P:WPrism ν J) (S:Scene) where
  D:P.Pane
  E:Frame S
  c:Band
namespace Ray
variable (R:Ray P S) {h:ℝ}
abbrev label:=bandLabel R.E R.c R.D.k
def Fits (h:ℝ):Prop:=R.c.b*h≤R.D.d*P.μ
def hears (h:ℝ) (w:World S p α) (x:α→ι→ℤ):Subspace P ι:={
  carrier:={r | w.Hit R.label 0 h (P.tone x r)}
  zero_mem':=by simp only [Set.mem_ofPred,tone_zero];exact hit_zero
  , add_mem':=by simp only [Set.mem_ofPred,tone_add];exact fun {_ _}=>World.Hit.add
  smul_mem':=by
    simp only [Set.mem_ofPred,tone_smul]
    exact fun _ _ h=>hit_smul h _
}
lemma heard {w:World S p α} {x:α→ι→ℤ} {r} :
    r∈R.hears h w x↔w.Hit R.label 0 h (P.tone x r):=Iff.rfl
def imageTone (w:World S p α) (x:α→ι→ℤ) (i:ι):W p w.M.A :=
  w.proj R.label.F R.label.U (fun a=>x a i)
lemma proj_tone (w:World S p α) (x:α→ι→ℤ) (r) :
    w.proj R.label.F R.label.U (P.tone x r) =
      (fun i=>(P.wmap w.M.A) (r i)) ⬝ᵥ R.imageTone w x:=by
  rw [show P.tone x r = ∑ i,P.map (r i)•(fun a=>(x a i:Ainf p)) by
    funext;simp [tone,dotProduct]]
  rw [map_sum];simp_rw [proj_smul];rfl
lemma hear_of_proj (fit:R.Fits h) {w:World S p α} {x:α→ι→ℤ} {r}
    (mem:((fun i=>(P.wmap w.M.A) (r i)) ⬝ᵥ R.imageTone w x) ∈
      R.D.ideal.map (P.wmap w.M.A)):r∈R.hears h w x:=by
  rw [R.heard]
  refine World.hit_of_deep (b:=R.D.d*P.μ) ?_ ?_
  · rw [R.proj_tone,W.deep_ideal (P.teich.power R.D.d)
      (by rw [map_pow,norm_pow,P.teich_norm,← Real.exp_nat_mul,mul_neg])]
    refine (Ideal.map_le_iff_le_comap.mpr (box_le ?_ ?_)) mem
    · rw [Ideal.mem_comap,map_pow,map_pow,map_natCast]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · rw [Ideal.mem_comap,map_pow,map_pow]
      exact Ideal.subset_span (Set.mem_insert _ _)
  · intro q hq
    rw [zero_add]
    by_cases s:0≤h
    · exact (mul_le_mul_of_nonneg_right hq.2.le s).trans fit
    exact (mul_nonpos_of_nonneg_of_nonpos (R.label.pos.fst_pos hq).le (not_le.mp s).le).trans
      (mul_nonneg (by positivity) P.μ_pos.le)
lemma hear_floor (fit:R.Fits h) (w:World S p α) (x:α→ι→ℤ) :
    R.D.floor ι≤R.hears h w x :=
  fun _ m=>R.hear_of_proj fit (sum_mem fun i _ =>
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_lanes.mp m i)))
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
namespace Tin
open Flow Real
variable {F:Flow} {A B I:Type} [AddCommGroup A] [AddCommGroup B]
def Small (f:A →+ (I→ℤ)) (w:ℝ) (d:Deck F A) :=
  ∀ a∈d.support, ∀ i, |(f a i:ℝ)| ≤ w
variable {f:A →+ (I→ℤ)} {w z:ℝ} {d e:Deck F A}
namespace Small
lemma mono (h:Small f w d) (l:w≤z):Small f z d :=
  fun _ m i=>(h _ m i).trans l
lemma map {g:B →+ (I→ℤ)} {p:A →+ B} (h:Small (g.comp p) w d) :
    Small g w (d.map p):=by
  intro a m;rw [Deck.support_map] at m
  obtain ⟨b,m,rfl⟩:=m
  exact h b m
lemma of_map {g:B →+ (I→ℤ)} {p:A →+ B} (h:Small g w (d.map p)) :
    Small (g.comp p) w d :=
  fun _ m=>h _ (by rw [Deck.support_map];exact ⟨_,m,rfl⟩)
lemma zero (f:A →+ (I→ℤ)):Small f 0 (0:Deck F A):=by
  simp [Small]
lemma add (h:Small f w d) (k:Small f z e):Small f (w+z) (d+e):=by
  intro a m i;rw [Deck.support_add] at m
  obtain ⟨x,m,y,n,rfl⟩:=m
  rw [map_add,Pi.add_apply,Int.cast_add]
  exact (abs_add_le ..).trans (add_le_add (h _ m i) (k _ n i))
lemma both (h:Small f (exp w) d) (k:Small f (exp z) e) :
    Small f (exp (max w z+1)) (d+e):=by
  apply (h.add k).mono
  rw [exp_add]
  nlinarith [exp_le_exp.mpr (le_max_left w z),exp_le_exp.mpr (le_max_right w z),
    exp_pos (max w z),add_one_le_exp 1]
lemma nsmul (h:Small f w d) (n:ℕ):Small f (n*w) (n•d):=by
  induction n with
  | zero=>simpa using zero f
  | succ _ ih=>simpa [add_mul,add_smul] using ih.add h
lemma expand (h:Small f (exp w) d) {n:ℕ} {x:ℝ} (nx:n≤exp x) :
    Small f (exp (w+x)) (n•d):=by
  rw [add_comm,exp_add]
  exact (h.nsmul _).mono (by gcongr)
lemma ent_le [Flow.Laws F] [Finite I] (h:Small f (exp w) d) (hw:0≤w)
    (inj:Function.Injective f) :
    d.ent≤Nat.card I*(w+2):=by
  have:=d.support_nonempty.coe_sort
  have:=d.support_finite.to_subtype
  exact d.ent_le_log.trans (log_card_le hw (inj.comp Subtype.val_injective) (fun a=>h _ a.2))
end Small
section
variable (e:A ≃+ (I→ℤ)) (w:ℝ)
def embed (b:I→X w):=e.symm (fun i=>put (b i))
lemma injective:Function.Injective (embed e w) :=
  fun _ _ h=>funext fun _=>inj_put w (congrFun (e.symm.injective h) _)
def Box (a:A):=∀ i,In w (e a i)
lemma box_embed (b:I→X w):Box e w (embed e w b):=by
  intro i;simpa [embed] using in_put (b i)
lemma box_iff (a:A):Box e w a ↔ ∃ b,embed e w b=a:=by
  refine ⟨fun h => ?_,by rintro ⟨_,rfl⟩;apply box_embed⟩
  choose b g using fun i=>(h i).surj
  exact ⟨b,e.symm_apply_eq.mpr (funext g)⟩
variable (F) [Finite I] [Good F]
def cube:Packet F A :=
  let p:=(Good.fresh (F:=F) (I→X w)).choose
  ⟨p.desk,embed e w ∘ p.signal,(injective ..).comp p.inj⟩
end
end Tin
end OAI.NumberTheory.RankCircuits.Square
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
namespace Ray
variable (R:Ray P S) {h:ℝ}
lemma generators (D:P.Pane) {X:Subspace P ι} (hx:D.floor ι≤X) :
    ∃ s:Finset (ι→P.R), ∀ Y:Subspace P ι,D.floor ι≤Y →
      (X≤Y ↔ ∀ r∈s,r∈Y):=by
  classical
  suffices ∃ s:Finset (ι→P.R), ∀ Y:Subspace P ι,
      X≤Y↔(D.floor ι≤Y ∧ ∀ r∈s,r∈Y) by
    obtain ⟨s,h⟩:=this
    exact ⟨s,fun Y k=>by rw [h];exact and_iff_right k⟩
  refine D.induct (fun A B=>∃ s:Finset (ι→P.R), ∀ Y:Subspace P ι,
    B≤Y↔(A≤Y ∧ ∀ r∈s,r∈Y)) (fun _ _=>⟨∅,by simp⟩) ?_ le_rfl hx
  rintro A x B _ _ _ ⟨s,k⟩
  exact ⟨insert x s,fun Y=>by rw [k,annex_le];simp [and_assoc]⟩
def gens (D:P.Pane) (X:Subspace P ι) :=
  (generators D (X:=D.floor ι⊔X) le_sup_left).choose
def radio (h:ℝ) (x:α→ι→ℤ) (X:Subspace P ι):Sheet S p α :=
  ∑ r:(gens R.D X),Test.probe h R.label (P.tone x r.val)
lemma radio_pull {β:Type} (h:ℝ) (x:α→ι→ℤ) (X) (g:β→α) :
    (R.radio h x X).pull g=R.radio h (x ∘ g) X:=by
  rw [radio,Test.sum_pull];rfl
lemma radio_shift (h:ℝ) (x:α→ι→ℤ) (X) (e:ℝ) :
    (R.radio h x X).shift e=R.radio (h+e) x X:=by
  rw [radio,Test.sum_shift];rfl
lemma radio_bounded (h:ℝ) (x:α→ι→ℤ) (X) :
    (R.radio h x X).Bounded h:=by simp [radio,Test.bounded_sum]
def toneHom [AddCommGroup α] (x:α →+ (ι→ℤ)) (r:ι→P.R):α →+ Ainf p where
  toFun:=P.tone x r
  map_zero':=by simp [tone,dotProduct]
  map_add' a b:=by
    simp [tone,dotProduct,mul_add,Finset.sum_add_distrib]
lemma radio_additive [AddCommGroup α] (h:ℝ) (x:α →+ (ι→ℤ)) (X) :
    (R.radio h x X).Additive :=
  Test.additive_sum (fun r _=>Test.additive_probe (P:=port S p) h R.label (toneHom x r.val))
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
  {C:Ctx G.flow} {v:FinEmb F p}
lemma checks [Flow.Laws G.flow] (fit:R.Fits h) (x:C.Ω→ι→ℤ) (X) :
    Checks C v (R.radio h x X) (fun w=>X≤R.hears h w x):=by
  refine (Checks.sum fun r=>Checks.probe).iff ?_
  intro w
  have g:=R.hear_floor fit w x
  have e:=(generators R.D (X:=R.D.floor ι⊔X) le_sup_left).choose_spec _ g
  rw [sup_le_iff,and_iff_right g] at e
  rw [e,Subtype.forall]
  rfl
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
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
namespace Ray
variable (R:Ray P S) {h:ℝ}
open MeasureTheory Momentum
open scoped RealInnerProductSpace
lemma slab_est (E:Frame S) (c:Band):E.mass (E.slab c)≤c.mu:=by
  have one : ‖E.H‖ = 1:=by
    have e:=E.inner_H E.H
    rw [real_inner_self_eq_norm_sq] at e
    change ‖E.H‖ ^ 2=1 at e
    nlinarith [norm_nonneg E.H]
  let t (r:ℝ):={x | r < ⟪E.H,x⟫}
  have val {r} (hr:0<r):(Λ E.M).real (t r)=r⁻¹:=by
    rw [measureReal_def,Λ_halfspace _ hr,one,one_div,ENNReal.toReal_ofReal (by positivity)]
  have fin:Λ E.M (t c.a) < ⊤ := by rw [Λ_halfspace _ c.pos];exact ENNReal.ofReal_lt_top
  have sub:t c.b ⊆ t c.a:=fun _ h=>c.lt.trans h
  have in':E.slab c ⊆ t c.a \ t c.b:=by
    intro x hx
    simp only [Set.mem_sdiff,t,Set.mem_ofPred,E.inner_H]
    exact ⟨hx.1,not_lt.mpr hx.2.le⟩
  refine (measureReal_mono in' ((measure_mono Set.sdiff_subset).trans_lt fin).ne).trans ?_
  rw [measureReal_sdiff sub (measurableSet_halfspace ..) fin.ne,val c.pos,
    val (c.pos.trans c.lt)]
  exact le_rfl
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
  {C:Ctx G.flow} {v:FinEmb F p}
lemma pay_row {t w} (att:Attest C v t w) (x:C.Ω→ι→ℤ) (r)
    (pHit:(p.val:P.R)•r∈R.hears h w x)
    (uHit:P.u•r∈R.hears h w x) :
    Pays C v t (.probe h R.label (P.tone x r)) (R.c.mu*P.μ):=by
  rw [R.heard,tone_smul,map_natCast,hit_p] at pHit
  rw [R.heard,tone_smul,hit_teich P.teich P.teich_norm,zero_sub] at uHit
  intro z
  refine (att.add_probe z h R.label _ P.μ 0 (R.label.k-1) (Nat.sub_le ..)
    (fun _ _=>by simpa using P.μ_pos.le) (by simpa only [sub_zero]) (by simpa)).trans
      (add_le_add le_rfl ?_)
  rw [mul_zero,add_zero]
  calc
    _≤_*(R.c.mu*P.μ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (slab_est R.E R.c)
        P.μ_pos.le) (by positivity)
    _≤_:=mul_le_of_le_one_left (mul_nonneg R.c.mu_pos.le P.μ_pos.le)
      (by exact_mod_cast show R.label.k - (R.label.k - 1)≤1 by omega)
variable [Flow.Laws G.flow] [Probing G]
lemma pay_step (fit:R.Fits h) (x:C.Ω→ι→ℤ) {X r} (s:Step X r) :
    Pays C v (R.radio h x X) (R.radio h x (annex X r)) (R.c.mu*P.μ):=by
  have old:=R.checks (v:=v) fit x X
  obtain ⟨w,att⟩:=attest C v (R.radio h x X)
  have hX:=old.forces_self att
  rw [← add_zero (R.c.mu*P.μ)]
  refine (R.pay_row att x r (hX s.p) (hX s.u)).step ?_
  exact (old.add Checks.probe).implies (R.checks fit x _)
    (fun _ ww=>annex_le.mpr ww)
lemma tune (fit:R.Fits h) (x:C.Ω→ι→ℤ) {X Y}
    (hx:R.D.floor ι≤X) (k:X≤Y) :
    Pays C v (R.radio h x X) (R.radio h x Y) (R.c.mu*P.len X Y):=by
  refine R.D.induct (fun A B=>Pays C v (R.radio h x A) (R.radio h x B)
    (R.c.mu*P.len A B)) ?_ ?_ hx k
  · intro A _
    rw [P.len_zero le_rfl,mul_zero]
    exact Pays.free le_rfl
  · intro A r B m s b ih
    have a:A≤annex A r:=le_sup_left
    rw [← P.len_add (R.D.finite m B) a b,s.len_annex,mul_add]
    exact (R.pay_step fit x s).chain ih
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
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
structure Scanner (g:Mesh p) (P:WPrism ν J) (S:Scene) where
  E:Frame S
  k:ℕ
  d:g.Tile→ℕ
namespace Scanner
variable {g:Mesh p} (M:Scanner g P S)
abbrev Panel (g:Mesh p) (P:WPrism ν J) (ι:Type):=g.Tile→Subspace P ι
def pane (i:g.Tile):P.Pane:=⟨M.k,M.d i⟩
def ray (i:g.Tile):Ray P S:=⟨M.pane i,M.E,g.cell i⟩
def Fits (h:ℝ):Prop:=∀ i,(M.ray i).Fits h
def floor (ι):Panel g P ι:=fun i=>(M.pane i).floor ι
def scan (h:ℝ) (x:α→ι→ℤ) (X:Panel g P ι):Sheet S p α :=
  ∑ i,(M.ray i).radio h x ((M.pane i).dual (X i))
def state (h:ℝ) (w:World S p α) (x:α→ι→ℤ):Panel g P ι :=
  fun i=>(M.pane i).dual ((M.ray i).hears h w x)
def Reads (h:ℝ) (w:World S p α) (x:α→ι→ℤ) (X:Panel g P ι) :=
  ∀ i,(M.pane i).dual (X i)≤(M.ray i).hears h w x
variable {h:ℝ} {X Y:Panel g P ι}
lemma reads_iff (fit:M.Fits h) (hx:M.floor ι≤X) {w:World S p α} {x} :
    M.Reads h w x X↔M.state h w x≤X:=by
  constructor
  · intro r i
    exact ((M.pane i).dual_anti (r i)).trans ((M.pane i).dual_dual (hx i)).le
  · intro s i
    exact ((M.pane i).dual_anti (s i)).trans ((M.pane i).dual_dual
      ((M.ray i).hear_floor (fit i) w x)).le
lemma reads_top (fit:M.Fits h) (w:World S p α) (x:α→ι→ℤ) :
    M.Reads h w x ⊤ :=
  (M.reads_iff fit le_top).mpr le_top
lemma scan_pull {β:Type} (h:ℝ) (x:α→ι→ℤ) (X) (f:β→α) :
    (M.scan h x X).pull f=M.scan h (x ∘ f) X:=by
  simp only [scan,Test.sum_pull,Ray.radio_pull]
lemma scan_shift (h:ℝ) (x:α→ι→ℤ) (X) (e:ℝ) :
    (M.scan h x X).shift e=M.scan (h+e) x X:=by
  simp only [scan,Test.sum_shift,Ray.radio_shift]
lemma scan_additive [AddCommGroup α] (h:ℝ) (x:α →+ (ι→ℤ)) (X) :
    (M.scan h x X).Additive :=
  Test.additive_sum (fun _ _=>Ray.radio_additive ..)
lemma scan_bounded (h:ℝ) (x:α→ι→ℤ) (X) :
    (M.scan h x X).Bounded h :=
  Test.bounded_sum.mpr (fun _ _=>Ray.radio_bounded _ _ _ _)
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
  {C:Ctx G.flow} {v:FinEmb F p}
variable [Flow.Laws G.flow]
lemma checks (fit:M.Fits h) (x:C.Ω→ι→ℤ) (X) :
    Checks C v (M.scan h x X) (fun w=>M.Reads h w x X) :=
  Checks.sum (fun i=>(M.ray i).checks (fit i) x _)
variable [Probing G]
lemma tune (fit:M.Fits h) (x:C.Ω→ι→ℤ) (hx:M.floor ι≤X) (hy:X≤Y) :
    Pays C v (M.scan h x Y) (M.scan h x X)
      (∑ i,(g.cell i).mu*P.len (X i) (Y i)):=by
  refine Pays.sum (fun i => ?_) _
  rw [← (M.pane i).len_dual (hx i) (hy i)]
  exact ((M.ray i).tune (fit i) x ((M.pane i).floor_dual _) ((M.pane i).dual_anti (hy i))).enlarge
    (Test.le_total (fun j=>(M.ray j).radio h x ((M.pane j).dual (Y j))) i)
lemma price (fit:M.Fits h) (x:C.Ω→ι→ℤ) (hx:M.floor ι≤X) :
    Pays C v 0 (M.scan h x X) (∑ i,(g.cell i).mu*P.len (X i) ⊤):=by
  obtain ⟨w,att⟩:=attest C v 0
  exact ((M.checks fit x ⊤).free att (M.reads_top fit w x)).after_free
    (M.tune fit x hx le_top)
end Scanner
end OAI.NumberTheory.RankCircuits.WPrism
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
open Pane
variable {K:Type} [Field K] [NumberField K]
  {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {I:Type} [Fintype I]
variable {a:Chart S ι} {k:Sector ι}
variable (R:Ray P S) {h:ℝ} {x:C.Ω→I→ℤ}
variable [Flow.Laws G.flow] [Probing G]
lemma pay_row (focused:R.E=frame a) (hv:Baffled C v a k x)
    {t w} (att:Attest C v t w) (r)
    (pHit:(p.val:P.R)•r∈R.hears h w x)
    (uHit:P.u•r∈R.hears h w x) :
    Pays C v t (.probe h R.label (P.tone x r)) (k.mass*(R.c.mu*P.μ)):=by
  rw [R.heard,tone_smul,map_natCast,hit_p] at pHit
  rw [R.heard,tone_smul,hit_teich P.teich P.teich_norm,zero_sub] at uHit
  rcases R with ⟨D,E,b⟩
  change E=_ at focused
  subst E
  exact pay_probe hv att P.μ_pos.le (g:=P.tone id r) (m:=D.k) (b:=b) (h:=h)
    pHit uHit
lemma ray_step (focused:R.E=frame a) (hv:Baffled C v a k x)
    (fit:R.Fits h) {X r} (s:Step X r) :
    Pays C v (R.radio h x X) (R.radio h x (annex X r)) (k.mass*(R.c.mu*P.μ)):=by
  have old:=R.checks (v:=v) fit x X
  obtain ⟨w,att⟩:=attest C v (R.radio h x X)
  have hX:=old.forces_self att
  rw [← add_zero (k.mass*(R.c.mu*P.μ))]
  refine (pay_row R focused hv att r (hX s.p) (hX s.u)).step ?_
  exact (old.add Checks.probe).implies (R.checks fit x _)
    (fun _ ww=>annex_le.mpr ww)
lemma ray_tune (focused:R.E=frame a) (hv:Baffled C v a k x)
    (fit:R.Fits h) {X Y} (hx:R.D.floor I≤X) (xy:X≤Y) :
    Pays C v (R.radio h x X) (R.radio h x Y) (k.mass*(R.c.mu*P.len X Y)):=by
  refine R.D.induct (fun A B=>Pays C v (R.radio h x A) (R.radio h x B)
    (k.mass*(R.c.mu*P.len A B))) ?_ ?_ hx xy
  · intro A _
    rw [P.len_zero le_rfl,mul_zero,mul_zero]
    exact Pays.free le_rfl
  · intro A r B m s b ih
    have i:A≤annex A r:=le_sup_left
    rw [← P.len_add (R.D.finite m B) i b,s.len_annex,mul_add,mul_add]
    exact (ray_step R focused hv fit s).chain ih
lemma tune {g:Mesh p} (M:Scanner g P S)
    (focused:M.E=frame a) (hv:Baffled C v a k x)
    (fit:M.Fits h) {X Y} (hx:M.floor I≤X) (hy:X≤Y) :
    Pays C v (M.scan h x Y) (M.scan h x X)
      (k.mass*(∑ i,(g.cell i).mu*P.len (X i) (Y i))):=by
  rw [Finset.mul_sum]
  refine Pays.sum (fun i => ?_) _
  rw [← (M.pane i).len_dual (hx i) (hy i)]
  exact (ray_tune (M.ray i) focused hv (fit i) ((M.pane i).floor_dual _)
      ((M.pane i).dual_anti (hy i))).enlarge
    (Test.le_total (fun j=>(M.ray j).radio h x ((M.pane j).dual (Y j))) i)
end Earshot
end OAI.NumberTheory.EllipticRank.Casting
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
def digit (p:Nat.Primes) (n:ℕ) {ι:Type} (x:ι→ℤ) (i:ι) :
    ZMod (p.val^n):=x i
namespace Scanner
variable {g:Mesh p} (M:Scanner g P S)
variable {h:ℝ}
def pad (n:ℕ) (ι):Panel g P ι:=({ M with k:=n }).floor ι
lemma hit_pad {n:ℕ} (hn:n≤M.k) {w:World S p α} {x:α→ι→ℤ}
    (k:M.Reads h w x (M.pad n ι)) (j:ι) :
    w.Hit (bandLabel M.E (Mesh.shell p) n) 0 h (fun a=>x a j):=by
  classical
  refine g.hit_shell (fun i => ?_)
  let e:ι→P.R:=Pi.single j (1:P.R)
  have mem:(p.val:P.R)^(M.k-n)•e∈(M.pane i).dual (M.pad n ι i):=by
    intro y hy
    rw [smul_dotProduct,single_dotProduct,one_mul]
    have m:y j∈box ((p.val:P.R)^n) (P.u^M.d i):=mem_lanes.mp hy j
    rw [box_comm] at m
    have t:=mul_box ((p.val:P.R)^(M.k-n)) m
    rw [← pow_add,Nat.sub_add_cancel hn,box_comm] at t
    exact t
  have d:=(M.ray i).heard.mp (k i mem)
  rw [tone_smul,map_pow,map_natCast,hit_p_pow] at d
  rw [show (M.ray i).label.k - (M.k-n)=n from show M.k - (M.k-n)=n by omega,
    show P.tone x e=(fun a=>(x a j:Ainf p)) by funext;simp [tone,e]] at d
  exact d
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
  {C:Ctx G.flow} {v:FinEmb F p}
variable [Flow.Laws G.flow] [Probing G]
lemma pad_free (fit:M.Fits h) (hs:0≤h) (x:C.Ω→ι→ℤ)
    {n} (hn:n≤M.k) :
    Pays C v (M.scan h x (M.pad n ι)) (Test.exact h (digit p n ∘ x)) 0:=by
  obtain ⟨w,att⟩:=attest C v (M.scan h x (M.pad n ι))
  have heard:=M.hit_pad hn ((M.checks fit x _).forces_self att)
  let t (j):Sheet S p C.Ω := .exact h (fun a=>digit p n (x a) j)
  refine Pays.smaller (Pays.gratis (f:=t) (fun j z => ?_) Finset.univ) ?_
  · rw [add_zero]
    exact att.add_digit z h M.E (Mesh.shell p) n (fun a=>x a j)
      (one_mul _) hs (by simpa only [sub_zero] using heard j)
  · exact Test.exact_le.mpr (fun _ _ ag=>funext fun j=>ag.eq (Test.le_total t j))
lemma digit_price (fit:M.Fits h) (hs:0≤h) (x:C.Ω→ι→ℤ) {X}
    (hx:M.floor ι≤X) :
    Pays C v (M.scan h x X) (Test.exact h (digit p M.k ∘ x))
      (∑ i,(g.cell i).mu*P.len (M.floor ι i) (X i)) :=
  (M.tune fit x le_rfl hx).then_free (M.pad_free fit hs x le_rfl)
omit [Flow.Laws G.flow] [Probing G] in
lemma budget {X} (hx:M.floor ι≤X) :
    (∑ i,(g.cell i).mu*P.len (M.floor ι i) (X i)) =
    (∑ i,(g.cell i).mu*P.len (M.floor ι i) ⊤) -
    (∑ i,(g.cell i).mu*P.len (X i) ⊤):=by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_add]
  exact congrArg (fun z=>(g.cell i).mu*z)
    (P.len_add ((M.pane i).finite le_rfl ⊤) (hx i) le_top)
lemma rebate (x:Desk G α) (f:x.ctx.Ω→ι→ℤ) (fit:M.Fits h) (hs:0≤h)
    {X} (hx:M.floor ι≤X) (read:M.Reads h (x.world ⟨p,v⟩) f X) :
    Pays x.ctx v 0 (Test.exact h (digit p M.k ∘ f))
      ((∑ i,(g.cell i).mu*P.len (M.floor ι i) ⊤) -
       (∑ i,(g.cell i).mu*P.len (X i) ⊤)):=by
  have free:=(M.checks (C:=x.ctx) (v:=v) fit f X).free (Probing.single x _) read
  rw [← M.budget hx]
  exact free.after_free (M.digit_price fit hs f hx)
end Scanner
end OAI.NumberTheory.RankCircuits.WPrism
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
def ceilDepth (P:WPrism ν J) (x:ℝ) := ⌈x/P.μ⌉₊
lemma ceilDepth_le {x:ℝ} {n}:P.ceilDepth x≤n↔x≤n*P.μ:=by
  rw [ceilDepth,Nat.ceil_le,div_le_iff₀ P.μ_pos]
lemma ceilDepth_fit (P:WPrism ν J) (x):x≤P.ceilDepth x*P.μ :=
  ceilDepth_le.mp le_rfl
lemma ceilDepth_over {x:ℝ} (hx:0≤x) :
    P.ceilDepth x*P.μ≤x+P.μ:=by
  rw [← sub_le_iff_le_add, ← sub_one_mul, ← le_div_iff₀ P.μ_pos]
  exact sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg hx P.μ_pos.le)).le
namespace Mesh
variable (g:Mesh p)
def depth (P:WPrism ν J) (h:ℝ) (i):=P.ceilDepth ((g.cell i).b*h)
lemma depth_fit (P:WPrism ν J) (h:ℝ) (i) :
    (g.cell i).b*h≤g.depth P h i*P.μ:=P.ceilDepth_fit _
lemma weighted_depth (P:WPrism ν J) {h:ℝ} (hs:0≤h) (i) :
    (g.cell i).ell*h≤(g.cell i).mu*(g.depth P h i*P.μ):=by
  refine (mul_le_mul_of_nonneg_right (g.cell_upper i) hs).trans ?_
  rw [mul_comm (g.cell i).b,mul_assoc]
  exact mul_le_mul_of_nonneg_left (g.depth_fit ..) (g.cell i).mu_pos.le
lemma weighted_upper (P:WPrism ν J) {h:ℝ} (hs:0≤h) (i) :
    (g.cell i).mu*(g.depth P h i*P.μ) ≤
      (g.cell i).ell*(h*(1+g.err))+(g.cell i).mu*P.μ:=by
  refine (mul_le_mul_of_nonneg_left (ceilDepth_over (mul_nonneg (g.cell i).pos'.le hs))
    (g.cell i).mu_pos.le).trans ?_
  rw [mul_add,add_le_add_iff_right, ← mul_assoc,mul_comm (g.cell i).mu]
  exact (mul_le_mul_of_nonneg_right (g.cell_over i) hs).trans (by apply le_of_eq;ring)
lemma depth_total (P:WPrism ν J) {h:ℝ} (hs:0≤h) :
    ∑ i,(g.cell i).mu*(g.depth P h i*P.μ)≤ell p*(h*(1+g.err))+P.μ:=by
  refine (Finset.sum_le_sum (fun i _=>g.weighted_upper P hs i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,g.shell_ell, ← Finset.sum_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left P.μ_pos.le g.shell_mu)
def scanner (P:WPrism ν J) (E:Frame S) (k:ℕ) (h:ℝ):Scanner g P S :=
  ⟨E,k,g.depth P h⟩
lemma scanner_fits (P:WPrism ν J) (E:Frame S) (k:ℕ) (h:ℝ) :
    (g.scanner P E k h).Fits h:=fun i=>g.depth_fit P h i
end Mesh
namespace Scanner
variable {g:Mesh p} (M:Scanner g P S)
lemma total (ι:Type) [Finite ι] :
    ∑ i,(g.cell i).mu*P.len (M.floor ι i) ⊤ =
    Nat.card ι*M.k * ∑ i,(g.cell i).mu*(M.d i*P.μ):=by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show M.floor ι i=(M.pane i).floor ι from rfl,
    P.len_pow ((M.pane i).rix_floor _)]
  simp only [pane,Nat.cast_mul];ring
end Scanner
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Module Pane
variable {K:Type} [Field K] {L ι:Type} [Fintype ι]
  (b:Basis ι ℤ (𝓞 K))
def stave:(L→𝓞 K) →+ (L×ι→ℤ) where
  toFun x j:=b.repr (x j.1) j.2
  map_zero':=by ext;simp
  map_add' _ _:=by ext;simp
section Raw
variable {R:Type*} [CommRing R]
def xray:(L→Over K R) ≃ₗ[R] (L×ι→R) where
  toFun x j:=Over.coord b j.2 (x j.1)
  invFun y i:=(Over.surj b (fun t=>y (i,t))).choose
  map_add' _ _:=by ext;simp
  map_smul' _ _:=by ext;simp
  left_inv x:=funext fun i =>
    Over.ext b ((Over.surj b (fun t=>Over.coord b t (x i))).choose_spec)
  right_inv y:=funext fun j=>(Over.surj b (fun t=>y (j.1,t))).choose_spec j.2
lemma xray_apply (x:L→Over K R) (j) :
    xray b x j=Over.coord b j.2 (x j.1):=rfl
end Raw
variable [NumberField K] {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
abbrev Plane (P:WPrism ν J) (L:Type):=Submodule P.T (L→P.T)
def flat (X:Plane P L):Subspace P (L×ι) :=
  (X.restrictScalars P.R).map (xray b).toLinearMap
lemma xray_flat {X:Plane P L} {x}:xray b x∈flat b X↔x∈X :=
  ⟨fun ⟨_,m,e⟩=>((xray b).injective e) ▸ m,fun m=>⟨_,m,rfl⟩⟩
lemma flat_le {X Y:Plane P L}:flat b X≤flat b Y↔X≤Y:=by
  constructor
  · intro h _ m
    exact (xray_flat b).mp (h ((xray_flat b).mpr m))
  · exact fun h=>Submodule.map_mono h
lemma flat_top:flat b (⊤ : Plane P L) = ⊤ := by
  apply top_unique
  rintro y _
  obtain ⟨x,rfl⟩:=(xray b).surjective y
  exact (xray_flat b).mpr Submodule.mem_top
lemma rix_restrict {T:Type} [CommRing T] (R:Type) [CommRing R] [Algebra R T]
    {M:Type} [AddCommGroup M] [Module T M] [Module R M] [IsScalarTower R T M]
    (X Y:Submodule T M) :
    rix (X.restrictScalars R) (Y.restrictScalars R)=rix X Y:=rfl
lemma rix_flat (X Y:Plane P L):rix (flat b X) (flat b Y)=rix X Y:=by
  rw [flat,flat,rix_map _ (xray b).injective,rix_restrict]
lemma len_flat (X Y:Plane P L):P.len (flat b X) (flat b Y)=P.len X Y:=by
  rw [len,rix_flat,len]
lemma colength_flat (X:Plane P L):P.len (flat b X) ⊤ = P.len X ⊤ := by
  rw [← flat_top b,len_flat]
namespace Pane
variable (D:P.Pane)
def slab:=box (P.pi^D.k) (P.U^D.d)
lemma coord_slab {x:P.T} :
    x∈D.slab ↔ ∀ t,Over.coord b t x∈D.ideal:=by
  have e:Over.ofL K ((p.val:P.R)^D.k)=P.pi^D.k:=by rw [map_pow,map_natCast]
  have f:Over.ofL K (P.u^D.d)=P.U^D.d:=map_pow _ _ _
  constructor
  · intro m t
    obtain ⟨y,z,rfl⟩:=mem_box.mp m
    rw [← e, ← f,map_add,Over.coord_ofL_mul,Over.coord_ofL_mul]
    exact mem_box.mpr ⟨_,_,rfl⟩
  · intro m
    have into:D.ideal≤D.slab.comap (Over.ofL K):=by
      apply box_le
      · rw [Ideal.mem_comap,e];exact box_left _ _
      · rw [Ideal.mem_comap,f];exact box_right _ _
    rw [← Over.expand b x]
    exact sum_mem (fun i _=>Ideal.mul_mem_right _ _ (into (m i)))
def plinth (L):Plane P L:=lanes L D.slab
lemma flat_plinth:flat b (D.plinth L)=D.floor (L×ι):=by
  ext y
  obtain ⟨x,rfl⟩:=(xray b).surjective y
  rw [xray_flat,plinth,mem_lanes,floor,mem_lanes,Prod.forall]
  simp_rw [D.coord_slab b,xray_apply]
end Pane
end OAI.NumberTheory.RankCircuits.WPrism
end
