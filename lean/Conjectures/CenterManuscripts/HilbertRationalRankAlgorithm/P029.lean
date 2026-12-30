import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort02.OAI_Algebra_Order_MultiplicationBounds
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Geo_Prism
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Particle_Ledger
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Zeta_Period
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P019
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P026
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P027
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P028
import Mathlib
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Mag
variable {p:Stage} {x y:ℝ} {c a b:ℕ}
set_option maxRecDepth 4096 in
lemma divide (h:Mag p x c a) (hy:1≤y):Mag p (x/y) c a:=by
  constructor
  rw [abs_div,abs_of_nonneg (zero_le_one.trans hy)]
  exact (div_le_self (abs_nonneg x) hy).trans h.le
set_option maxRecDepth 4096 in
lemma byD (h:Mag p x c a) (e:200+b=a):Mag p ((p.e.d:ℝ)*x) c b:=by
  constructor
  rw [abs_mul,Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)).trans_eq ?_
  rw [←e,p.cast_d,pow_add]
  have:=p.N_pos
  field_simp
set_option maxRecDepth 4096 in
lemma absBound (h:|x| ≤ (c:ℝ)/p.N^a):Mag p x c a:=⟨h⟩
set_option maxRecDepth 4096 in
lemma one (h:|x| ≤ 1/p.N^a):Mag p x 1 a:=⟨by simpa only [Nat.cast_one]⟩
set_option maxRecDepth 4096 in
lemma num (p:Stage) (d:ℕ):Mag p (d:ℝ) d 0:=by constructor;simp
set_option maxRecDepth 4096 in
lemma times (h:Mag p x c a) (d:ℕ):Mag p (↑d*x) (d*c) a:=h.dot d
end Mag
namespace Shape
open Hue
variable {p:Stage} (s:Shape p)
def lanes:ℕ:=2^(s.bits+4*p.cat)
def price:=(s.lanes:ℝ)*s.B^p.e.d/s.P^(p.e.d+8)
set_option maxRecDepth 4096 in
lemma lanes_pos:0<s.lanes:=pow_pos (by decide) _
set_option maxRecDepth 4096 in
lemma lanes_rule:0<(s.lanes:ℝ):=by exact_mod_cast s.lanes_pos
set_option maxRecDepth 4096 in
lemma price_pos:0<s.price :=
  div_pos (mul_pos s.lanes_rule (pow_pos s.B_pos _)) (pow_pos s.P_pos _)
variable (t:Shape p)
def toll (i:Hue) (k:ℕ) :=
  p.x k*(s.erase i).defect/(t.P*s.B)
def tax (i:Hue) (k:ℕ) :=
  p.q (s.n i)*p.x k/t.P
namespace Move
variable {s t:Shape p} {i:Hue} {k:ℕ} (h:s.Move t i k)
include h
set_option maxRecDepth 4096 in
lemma lanes:t.lanes=s.lanes*2^k:=by
  unfold Shape.lanes
  rw [h.bits,add_right_comm,pow_add _ (_+_)]
set_option maxRecDepth 4096 in
lemma ratio :
    t.price/s.price=(2:ℝ)^k*(t.B/s.B)^p.e.d*(s.P/t.P)^(p.e.d+8):=by
  unfold price
  rw [h.lanes,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,div_pow]
  have:=s.lanes_rule.ne'
  field_simp
set_option maxRecDepth 4096 in
lemma one_toll :
    1 - s.toll t i k=p.q k*(t.B/s.B)*(s.P/t.P):=by
  rw [toll, ←h.reciprocity]
  field_simp [s.B_pos.ne',t.P_pos.ne']
  ring
set_option maxRecDepth 4096 in
lemma one_tax :
    1 - s.tax t i k=s.P/t.P:=by
  rw [tax,show _=t.P-s.P from (eq_sub_of_add_eq' h.P_eq.symm)]
  field_simp [t.P_pos.ne']
  ring
set_option maxRecDepth 4096 in
lemma ratio_toll :
    t.price/s.price=(1 - s.toll t i k)^p.e.d*(1 - s.tax t i k)^8:=by
  rw [h.one_toll,h.one_tax,h.ratio,mul_pow,mul_pow,Stage.q_pow,pow_add]
  ring
omit h in
set_option maxRecDepth 4096 in
lemma oneP (s:Shape p):1 ≤ s.P:=by linarith only [s.P_rule.1]
omit h in
set_option maxRecDepth 4096 in
lemma oneB (s:Shape p):1 ≤ s.B:=by linarith only [s.B_rule.1]
omit h in
set_option maxRecDepth 4096 in
lemma qMag (s:Shape p) (i:Hue):Mag p (p.q (s.n i)) 2 0:=by
  apply Mag.fromNonneg (p.q_pos _).le
  rw [(p.q_x _).1,pow_zero,div_one]
  push_cast
  have e:=(p.x_rule (s.n i)).2.resolve_left (not_lt.mpr (s.kspec i))
  linarith only [e,p.path_half _ (s.kspec i)]
set_option maxRecDepth 4096 in
lemma tollMag {a b c l :ℕ} (hp:Mag p (p.path k) 1 a)
    (hd:Mag p (s.erase i).defect c b) (e:200+l=a+b) :
    Mag p (p.e.d*s.toll t i k) (2*c) l :=
  (((p.xMag h.k_le hp).mul hd).divide
    (one_le_mul_of_one_le_of_one_le (oneP t) (oneB s))).byD e
set_option maxRecDepth 4096 in
lemma taxMag {a:ℕ} (hp:Mag p (p.path k) 1 a) :
    Mag p (8*s.tax t i k) 32 a:=by
  simpa only [Nat.cast_ofNat,Nat.zero_add,tax] using
    ((((qMag s i).mul (p.xMag h.k_le hp)).divide (oneP t)).dot 8)
set_option maxRecDepth 4096 in
lemma toll_01:s.toll t i k∈Set.Icc (0:ℝ) 1:=by
  constructor
  · exact div_nonneg (mul_nonneg (p.x_nn _) (s.erase i).nonneg) (mul_pos t.P_pos s.B_pos).le
  · rw [← sub_nonneg,h.one_toll]
    exact (mul_pos (mul_pos (p.q_pos _) (div_pos t.B_pos s.B_pos)) (div_pos s.P_pos t.P_pos)).le
set_option maxRecDepth 4096 in
lemma tax_01:s.tax t i k∈Set.Icc (0:ℝ) 1:=by
  constructor
  · exact div_nonneg (mul_nonneg (p.q_pos _).le (p.x_nn _)) t.P_pos.le
  · rw [← sub_nonneg,h.one_tax]
    exact (div_pos s.P_pos t.P_pos).le
set_option maxRecDepth 4096 in
lemma price_le:t.price ≤ s.price:=by
  rw [← div_le_one s.price_pos,h.ratio_toll]
  obtain ⟨ha,hb⟩:=h.toll_01
  obtain ⟨hc,hd⟩:=h.tax_01
  apply OAI.OrderedMultiplication.mul_le_one_of_nonneg_right
  · exact pow_le_one₀ (sub_nonneg.mpr hb) (sub_le_self _ ha)
  · exact pow_nonneg (sub_nonneg.mpr hd) _
  · exact pow_le_one₀ (sub_nonneg.mpr hd) (sub_le_self _ hc)
end Move
private lemma path_loss (n m:ℕ) (x y:ℝ)
    (hx:x∈Set.Icc (0:ℝ) 1) (hy:y∈Set.Icc (0:ℝ) 1) :
    let loss:=1 - (1-x)^n*(1-y)^m
    loss≤n*x+m*y∧n*x - (n*x)^2≤loss:=by
  obtain ⟨xa,xb⟩:=hx
  obtain ⟨ya,yb⟩:=hy
  have pa:=pow_nonneg (sub_nonneg.mpr xb) n
  have pb:=pow_le_one₀ (sub_nonneg.mpr xb) (sub_le_self 1 xa) (n:=n)
  have qb:=pow_le_one₀ (sub_nonneg.mpr yb) (sub_le_self 1 ya) (n:=m)
  have f:1 - n*x≤(1-x)^n:=by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -x by linarith) n
  have g:1 - m*y≤(1-y)^m:=by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -y by linarith) m
  constructor
  · nlinarith
  · have b:(1-x)^n*(1+n*x)≤1:=by
      apply (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) pa).trans
      rw [←mul_pow]
      apply pow_le_one₀ <;> (first | (positivity;done) | (nlinarith;done))
    nlinarith
namespace Move
variable {s t:Shape p} {i:Hue} {k:ℕ} (h:s.Move t i k)
include h
set_option maxRecDepth 4096 in
lemma loss :
    1 - t.price/s.price≤p.e.d*s.toll t i k+8*s.tax t i k ∧
    p.e.d*s.toll t i k - (p.e.d*s.toll t i k)^2≤1 - t.price/s.price:=by
  rw [h.ratio_toll]
  have z:=path_loss p.e.d 8 _ _ h.toll_01 h.tax_01
  norm_num only [Nat.cast_ofNat] at z
  exact z
set_option maxRecDepth 4096 in
lemma one_loss (hk:k=1) :
    1 - t.price/s.price≤1/p.N^138:=by
  apply h.loss.1.trans
  subst k
  have a:Mag p (p.path 1) 1 200:=p.pathMag (a:=0) (by simp) (by decide)
  have b:Mag p (s.erase i).defect 1 139 :=
    Mag.fromNonneg (s.erase i).nonneg (by simpa using (s.erase i).defect_rule.1)
  have z:=(h.tollMag a b (l:=139) (by decide)).add (h.taxMag a)
  exact (le_abs_self _).trans (z.pay (by decide) (by decide))
set_option maxRecDepth 4096 in
lemma clear_loss (hi:i≠fog) (h₀:s.n fog=0) :
    1 - t.price/s.price≤1/p.N^59:=by
  apply h.loss.1.trans
  have hm:k≤p.marker :=
    (Nat.le_add_left _ _).trans (h.le.trans (p.full_mark hi))
  have hd:=(s.erase i).clear_bound (by rw [s.erase_off i fog (Ne.symm hi),h₀])
  have a:Mag p (p.path k) 1 80 :=
    p.pathMag ((Nat.cast_le.mpr hm).trans p.cast_marker.le) rfl
  have b:Mag p (s.erase i).defect 2000 180:=Mag.fromNonneg hd.1 (by simpa using hd.2)
  have z:=(h.tollMag a b (l:=60) (by decide)).add (h.taxMag a)
  exact (le_abs_self _).trans (z.pay (by decide) (by decide))
set_option maxRecDepth 4096 in
lemma fog_loss (hi:i=fog) :
    1 - t.price/s.price≤100000/p.N^40:=by
  subst i
  apply h.loss.1.trans
  have a:Mag p (p.path k) 1 60 :=
    p.pathMag ((Nat.cast_le.mpr h.k_le).trans p.cast_spec.le) rfl
  have hd:=(s.erase fog).clear_bound s.erase_fog
  have b:Mag p (s.erase fog).defect 2000 180:=Mag.fromNonneg hd.1 (by simpa using hd.2)
  have z:=(h.tollMag a b (l:=40) (by decide)).add (h.taxMag a)
  simpa using (z.bump (d:=100000) (b:=40) (by decide) (by decide)).up
set_option maxRecDepth 4096 in
lemma fog_lead (hi:i=fog) :
    |1 - t.price/s.price - p.e.d*(p.path k*(s.erase fog).pair/4)| ≤ 1/p.N^44:=by
  subst i
  have hk:=h.k_le
  have hd:=(s.erase fog).clear_bound s.erase_fog
  have a:Mag p (p.path k) 1 60 :=
    p.pathMag ((Nat.cast_le.mpr h.k_le).trans p.cast_spec.le) rfl
  have b:Mag p (s.erase fog).defect 2000 180:=Mag.fromNonneg hd.1 (by simpa using hd.2)
  have herr:(p.e.d*s.toll t fog k)^2≤1/p.N^58:=by
    exact (le_abs_self _).trans ((h.tollMag a b (l:=40) (by decide)).sq.pay (by decide) (by decide))
  have he:8*s.tax t fog k≤1/p.N^58:=by
    exact (le_abs_self _).trans ((h.taxMag a).pay (by decide) (by decide))
  have hl : |1 - t.price/s.price - p.e.d*s.toll t fog k| ≤ 1/p.N^58:=by
    (simp only [abs_le,abs_lt] at *; constructor <;> linarith [herr,he,h.loss])
  have hv : |4 - t.P*s.B| ≤ 1/p.N^58:=by
    rw [show 4-t.P*s.B = -((t.P-2)*s.B+2*(s.B-2)) by ring]
    have mb:Mag p s.B 3 0:=Mag.fromNonneg s.B_pos.le (by norm_num;linarith only [s.B_rule.2])
    exact ((((Mag.one t.P_tight).mul mb).add (Mag.one s.B_tight).twice).neg).pay (by decide) (by decide)
  have hd' : |(s.erase fog).defect - (s.erase fog).pair| ≤ 2/p.N^186 :=
    ((s.erase fog).clear_close s.erase_fog).1
  have hn : |p.x k*(s.erase fog).defect - p.path k*(s.erase fog).pair| ≤ 20/p.N^246:=by
    rw [← sub_add_sub_cancel _ (p.path k*(s.erase fog).defect), ← sub_mul, ← mul_sub]
    have x:=a.sq.dominates (p.x_close k hk)
    have diff:Mag p ((s.erase fog).defect - (s.erase fog).pair) 2 186:=⟨by simpa using hd'⟩
    have c:=(x.mul b).cut (b:=247) (by decide) (by decide)
    simpa using ((c.add (a.mul diff)).bump (d:=20) (b:=246) (by decide) (by decide)).le
  have hu : |s.toll t fog k - p.path k*(s.erase fog).pair/4| ≤ 1/p.N^245:=by
    have hq (a b z:ℝ) (hz:z≠0) :
        a/z - b/4=(a-b)/z+b*(4-z)/(4*z):=by field_simp;ring
    rw [toll,hq _ _ _ (mul_pos t.P_pos s.B_pos).ne']
    have m:1≤t.P*s.B:=one_le_mul_of_one_le_of_one_le (oneP t) (oneB s)
    have mq:1≤4*(t.P*s.B):=one_le_mul_of_one_le_of_one_le (by norm_num) m
    have sub:Mag p (p.x k*(s.erase fog).defect - p.path k*(s.erase fog).pair) 20 246 :=
      ⟨by simpa using hn⟩
    have mp:Mag p (s.erase fog).pair 1000 180 :=
      Mag.fromNonneg (s.erase fog).pair_nonneg (by simpa using (s.erase fog).pair_hi.1)
    exact ((sub.divide m).add (((a.mul mp).mul (Mag.one hv)).divide mq)).pay (by decide) (by decide)
  rw [← sub_add_sub_cancel _ (p.e.d*s.toll t fog k), ← mul_sub]
  have m:=(Mag.one hu).byD (b:=45) (by decide)
  exact ((Mag.one hl).add m).pay (by decide) (by decide)
end Move
end Shape
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open Hue Housing
namespace Stage
variable (p:Stage)
def clear:Shape p where
  n:=Function.update p.full fog 0
  le:=by intro i;by_cases hi:i=fog <;> simp [hi]
  hit:=⟨red,by decide,rfl⟩
def unit:=p.clear.price
set_option maxRecDepth 4096 in
lemma unit_pos:0<p.unit:=p.clear.price_pos
def signal:=(Real.log 2)^3/(2*p.N^40)
set_option maxRecDepth 4096 in
lemma signal_pos:0<p.signal:=by exact div_pos (pow_pos (Real.log_pos (by norm_num)) _) (mul_pos zero_lt_two (pow_pos p.N_pos _))
def base:Shape p where
  n i:=if i=red then p.w else 0
  le:=by
    intro i
    by_cases hi:i=red <;> simp [hi,full]
  hit:=⟨red,by decide,rfl⟩
end Stage
namespace Shape
variable {p:Stage} {s t:Shape p}
set_option maxRecDepth 4096 in
private lemma near {a:ℝ} {i:Hue} {k:ℕ} (h:s.Move t i k)
    (ha:0≤a) (hl:2*a≤1) (he:1 - t.price/s.price≤a) :
    Close (2*a) s.price t.price:=by
  apply Close.symm
  apply Close.of_abs s.price_pos.le (by positivity) hl
  have hc:1-a≤t.price/s.price:=by linarith
  have hr:=(le_div_iff₀ s.price_pos).mp hc
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [hr,h.price_le])
variable (s)
set_option maxRecDepth 4096 in
lemma near_clear (h₀:s.n fog=0) :
    Close (1/p.N^58) s.price p.unit:=by
  have hf (r:Shape p) (i) (hi:i≠fog) (hr:r.n fog=0) :
      Close (2*(1/p.N^59)) r.price (r.finish i).price :=
    near (r.finish_move i) (by have:=p.N_pos;positivity) (by linarith only [p.tiny (a:=59) (by decide)]) ((r.finish_move i).clear_loss hi hr)
  have he:p.clear=((s.finish red).finish blue).finish mark:=by
    apply Shape.ext;funext i;cases i <;> simp [Stage.clear,finish,h₀]
  rw [Stage.unit,he]
  exact (((hf s red (by decide) h₀).trans (hf _ blue (by decide) h₀)).trans
    (hf _ mark (by decide) h₀)).widen (by
      have:=p.N_pos
      field_simp
      linarith only [p.Nbig])
set_option maxRecDepth 4096 in
lemma near_unit:Close (10^6/p.N^40) s.price p.unit:=by
  have hc:=near s.fog_move (by have:=p.N_pos;positivity) (by
    have:=p.N_pos
    field_simp
    linarith only [p.Nbig,le_self_pow₀ p.N1 (by decide:40≠0)]) (s.fog_move.fog_loss rfl)
  exact (hc.symm.trans ((s.erase fog).near_clear s.erase_fog)).widen (by
    have hm:1/p.N^58≤1/p.N^40:=one_div_le_one_div_of_le (pow_pos p.N_pos _) (pow_le_pow_right₀ p.N1 (by decide))
    simp only [div_eq_mul_inv] at hm ⊢
    linarith only [hm,inv_pos.mpr (pow_pos p.N_pos 40)])
set_option maxRecDepth 4096 in
private lemma base_price (p:Stage):p.base.price≤1:=by
  have hl:p.base.lanes=2^(4*p.cat):=by simp [lanes,bits,Stage.base,Hue.sum]
  have hk:4*p.cat≤p.spec:=p.npay (by decide) (by decide)
  have hq:2*p.q (4*p.cat)≤p.base.P:=by
    have hm:=(p.x_rule (4*p.cat)).2.resolve_left (not_lt.mpr hk)
    have hχ:p.path (4*p.cat)=4*p.path p.cat:=by
      rw [Stage.path,Stage.path]
      push_cast;ring
    linarith [hm,hχ,p.path_nn p.cat,(p.q_x (4*p.cat)).1,p.base.P_rise]
  rw [price,div_le_one (pow_pos p.base.P_pos _),hl,Nat.cast_pow,Nat.cast_ofNat,
    ← p.q_pow, ←mul_pow]
  apply le_trans (b:=p.base.P^p.e.d)
  · apply pow_le_pow_left₀ (mul_nonneg (p.q_pos _).le p.base.B_pos.le)
    exact (mul_le_mul_of_nonneg_left p.base.B_le (p.q_pos _).le).trans (by rwa [mul_comm])
  · exact pow_le_pow_right₀ (by linarith [p.base.P_ge]) (by omega)
set_option maxRecDepth 4096 in
lemma price_le:s.price≤2:=by
  have h:=s.near_unit.trans p.base.near_unit.symm
  simpa [one_add_one_eq_two] using (h.up.trans_le (base_price p)).upper (b:=1) zero_le_one le_rfl (by
    have:=p.N_pos
    field_simp
    linarith only [p.Nbig,le_self_pow₀ p.N1 (by decide:40≠0)])
set_option maxRecDepth 4096 in
lemma lanes_load:(s.lanes:ℝ)*(s.B/s.P)^p.e.d≤100000:=by
  have he:(s.lanes:ℝ)*(s.B/s.P)^p.e.d=s.price*s.P^8:=by
    unfold price
    rw [div_pow,pow_add]
    field_simp [s.P_pos.ne']
  rw [he]
  calc
    _≤2*(5/2:ℝ)^8 :=
      mul_le_mul s.price_le (pow_le_pow_left₀ s.P_pos.le s.P_rule.2 _)
        (pow_nonneg s.P_pos.le _) (by norm_num)
    _≤_:=by norm_num
def count:ℝ :=
  1+(((s.n red:ℝ)+s.n blue - p.w)/p.w)*((s.n mark:ℝ)/p.marker)
set_option maxRecDepth 4096 in
lemma count_erase:(s.erase fog).count=s.count:=by
  simp [count,erase_off]
set_option maxRecDepth 4096 in
lemma signal_eq :
    p.e.d*(p.path p.spec*s.pair/4)=p.signal*s.count:=by
  simp only [pair,drift,count,Stage.signal,Stage.path,Stage.chip,p.cast_w,p.cast_marker,
    p.cast_spec,p.cast_d]
  field_simp [p.N_pos.ne']
  ring
set_option maxRecDepth 4096 in
lemma lead_fog (hf:s.n fog=p.spec) :
    |1 - s.price/p.unit - p.signal*s.count| ≤ 1/p.N^43:=by
  have hh:=s.fog_move.fog_lead rfl
  rw [hf,signal_eq,count_erase,count_erase] at hh
  have hc:=(s.erase fog).near_clear s.erase_fog
  have he:=hc.abs (b:=1/p.N^57) (by have:=p.N_pos;positivity)
    ((p.tiny (by decide)).trans (by norm_num)) (by
      have:=p.N_pos
      field_simp
      linarith only [p.Nbig])
  have hd : |(s.erase fog).price/p.unit - 1| ≤ 1/p.N^57:=by
    rw [div_sub_one p.unit_pos.ne',abs_div,abs_of_pos p.unit_pos]
    exact (div_le_iff₀ p.unit_pos).mpr he
  have hr : |s.price/(s.erase fog).price| ≤ 1:=by
    rw [abs_of_pos (div_pos s.price_pos (s.erase fog).price_pos)]
    exact (div_le_one (s.erase fog).price_pos).mpr s.fog_move.price_le
  rw [show s.price/p.unit=s.price/(s.erase fog).price*((s.erase fog).price/p.unit) by
      field_simp [(s.erase fog).price_pos.ne'],
    show (s.erase fog).price/p.unit=1+((s.erase fog).price/p.unit-1) by ring,mul_add,mul_one,
    ←sub_sub,sub_right_comm]
  have a:Mag p (s.price/(s.erase fog).price) 1 0:=⟨by simpa using hr⟩
  exact ((Mag.one hh).sub (a.mul (Mag.one hd))).pay (by decide) (by decide)
end Shape
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
structure Rise (p:Stage) where
  src:Shape p
  dst:Shape p
  hue:Hue
  move:src.Move dst hue 1
def Stage.width (p:Stage) (b:ℕ):ℕ:=2^(p.cat+b)
set_option maxRecDepth 4096 in
lemma Stage.spec_pos (p:Stage):1≤p.spec:=one_le_pow₀ p.n1
set_option maxRecDepth 4096 in
lemma Stage.spec_pay (p:Stage):8*p.spec≤p.e.d:=p.npay (by decide) (by decide)
set_option maxRecDepth 4096 in
lemma Stage.cat_le (p:Stage):p.cat≤p.spec:=pow_le_pow_right₀ p.n1 (by decide:90≤140)
set_option maxRecDepth 4096 in
lemma Stage.d1000 (p:Stage):(1000:ℝ)≤p.e.d:=p.valid.d_lo
namespace Rise
variable {p:Stage} (r:Rise p)
def bit:=r.src.n r.hue
def t:=p.q r.bit*p.x 1/r.src.P
def u:=(p.q r.bit)⁻¹*p.y 1/r.src.B
def h:=1 - r.u
def I:=p.width r.bit
def alpha:=(r.h/(1+r.t))^p.e.d
set_option maxRecDepth 4096 in
lemma dst_bit:r.dst.n r.hue=r.bit+1:=r.move.on
set_option maxRecDepth 4096 in
lemma bit_bound:(r.bit:ℝ)≤p.spec:=r.src.bound _
set_option maxRecDepth 4096 in
private lemma coeff {a z b d:ℝ} (hd:0<d) (ha:1/2≤a∧a≤2)
    (hz:1/4≤z*d∧z*d≤2) (hb:3/2≤b∧b≤5/2) :
    1/(100*d)≤a*z/b∧a*z/b≤100/d:=by
  have hb0:0<b:=by linarith only [hb.1]
  have h0:0≤z*d:=by linarith only [hz.1]
  have l:=mul_le_mul ha.1 hz.1 (by norm_num) (show 0≤a by linarith only [ha.1])
  have u:=mul_le_mul ha.2 hz.2 h0 (by norm_num)
  constructor
  · rw [div_le_div_iff₀ (by positivity) hb0]
    linarith only [l,hb.2]
  · rw [div_le_div_iff₀ hb0 hd]
    linarith only [u,hb.1]
set_option maxRecDepth 4096 in
lemma chip_eq_one:p.path 1*p.e.d=Real.log 2:=by
  rw [Stage.path,Nat.cast_one,one_mul,Stage.chip_eq,div_mul_cancel₀ _ p.d_posR.ne']
set_option maxRecDepth 4096 in
lemma qbit:1≤p.q r.bit∧p.q r.bit≤2:=by
  refine ⟨(p.q_x _).2,?_⟩
  have h:r.bit≤p.spec:=by exact_mod_cast r.bit_bound
  rw [(p.q_x _).1]
  have e:=(p.x_rule r.bit).2.resolve_left (not_lt.mpr h)
  linarith only [e,p.path_half r.bit h]
set_option maxRecDepth 4096 in
lemma t_rule :
    (1:ℝ)/(100*p.e.d)≤r.t∧r.t≤100/p.e.d:=by
  refine coeff p.d_posR ⟨by linarith only [r.qbit.1],r.qbit.2⟩ ?_ r.src.P_rule
  have a:=mul_le_mul_of_nonneg_right (p.x_lo 1) p.d_posR.le
  have b:=mul_le_mul_of_nonneg_right ((p.x_rule 1).2.resolve_left (not_lt.mpr p.spec_pos)) p.d_posR.le
  constructor <;> linarith only [a,b,chip_eq_one (p:=p),Stage.logtwo.1,Stage.logtwo.2]
set_option maxRecDepth 4096 in
lemma u_rule :
    (1:ℝ)/(100*p.e.d)≤r.u∧r.u≤100/p.e.d:=by
  refine coeff p.d_posR ?_ ?_ r.src.B_rule
  · rw [←one_div]
    exact ⟨one_div_le_one_div_of_le (p.q_pos _) r.qbit.2,((div_le_one (p.q_pos _)).mpr r.qbit.1).trans (by norm_num)⟩
  have a:=mul_le_mul_of_nonneg_right (p.y_hi 1) p.d_posR.le
  have b:=mul_le_mul_of_nonneg_right ((p.y_rule 1).2.2.resolve_left (not_lt.mpr p.spec_pos)) p.d_posR.le
  constructor <;> linarith only [a,b,chip_eq_one (p:=p),Stage.logtwo.1,Stage.logtwo.2]
set_option maxRecDepth 4096 in
lemma t_pos:0<r.t:=lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) p.d_posR)) r.t_rule.1
set_option maxRecDepth 4096 in
lemma u_pos:0<r.u:=lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) p.d_posR)) r.u_rule.1
set_option maxRecDepth 4096 in
lemma h_rule:1/2≤r.h∧r.h≤1:=by
  unfold h
  have:r.u≤1/2:=r.u_rule.2.trans ((div_le_iff₀ p.d_posR).mpr (by linarith only [p.d1000]))
  constructor <;> (first | (linarith;done) | (linarith [r.u_pos];done))
set_option maxRecDepth 4096 in
lemma P_mul:(1+r.t)*r.src.P=r.dst.P:=by
  rw [t,add_mul,one_mul,div_mul_cancel₀ _ r.src.P_pos.ne'];exact r.move.P_eq.symm
set_option maxRecDepth 4096 in
lemma B_mul:r.h*r.src.B=r.dst.B:=by
  rw [h,u,sub_mul,one_mul,div_mul_cancel₀ _ r.src.B_pos.ne'];exact r.move.B_eq.symm
set_option maxRecDepth 4096 in
lemma h_eq:r.h=r.dst.B/r.src.B :=
  (eq_div_iff r.src.B_pos.ne').mpr r.B_mul
set_option maxRecDepth 4096 in
lemma alpha_pos:0<r.alpha:=pow_pos (div_pos (lt_of_lt_of_le (by norm_num) r.h_rule.1) (by linarith only [r.t_pos])) _
set_option maxRecDepth 4096 in
lemma price_ratio :
    r.dst.price/r.src.price=2*r.alpha/(1+r.t)^8:=by
  have hp:r.src.P/r.dst.P=(1+r.t)⁻¹:=by
    rw [← r.P_mul];field_simp [r.src.P_pos.ne']
  rw [r.move.ratio,alpha,pow_one,hp,← r.h_eq,pow_add,div_pow,inv_pow,inv_pow]
  ring
set_option maxRecDepth 4096 in
lemma charge:1 - 1/p.N^138≤r.dst.price/r.src.price :=
  sub_le_comm.mp (r.move.one_loss rfl)
set_option maxRecDepth 4096 in
lemma charge_le:r.dst.price/r.src.price≤1:=(div_le_one r.src.price_pos).mpr r.move.price_le
set_option maxRecDepth 4096 in
lemma alpha_rule:1/4≤r.alpha∧r.alpha≤1:=by
  constructor
  · have h1:1/2≤r.dst.price/r.src.price :=
      le_trans (by
        have hz:1/p.N^138≤1/2:=p.tiny (by decide)
        linarith) r.charge
    rw [r.price_ratio] at h1
    have hs:1≤(1+r.t)^8:=one_le_pow₀ (by linarith [r.t_pos])
    rw [le_div_iff₀ (zero_lt_one.trans_le hs)] at h1
    generalize (1+r.t)^8=z at hs h1
    linarith
  · apply pow_le_one₀
    · exact div_nonneg ((by norm_num:(0:ℝ)≤1/2).trans r.h_rule.1) (by linarith only [r.t_pos])
    · exact (div_le_one (by linarith only [r.t_pos])).mpr (r.h_rule.2.trans (by linarith [r.t_pos]))
set_option maxRecDepth 4096 in
lemma aspect:r.t/r.u =
    (r.src.B/r.src.P)*(p.q 1*p.q r.bit^2):=by
  have hy:0<p.y 1:=by
    have t:0<p.path 1:=by simpa only [Stage.path,Nat.cast_one,one_mul] using p.chip_pos
    exact lt_of_lt_of_le (half_pos t) ((p.y_rule 1).2.2.resolve_left (not_lt.mpr p.spec_pos))
  rw [t,u,←p.qy]
  field_simp [hy.ne',r.src.B_pos.ne',(p.q_pos r.bit).ne']
set_option maxRecDepth 4096 in
private lemma tinyq (k:ℕ) (hk:k≤p.spec):p.q k≤101/100:=by
  rw [(p.q_x k).1]
  have:p.x k≤1/100:=by
    have h:Mag p (p.path k) 1 60:=p.pathMag ((Nat.cast_le.mpr hk).trans p.cast_spec.le) rfl
    have k1:=(p.xMag hk h).pay (b:=59) (by decide) (by decide)
    refine (le_abs_self _).trans (k1.trans (one_div_le_one_div_of_le (by norm_num) ?_))
    exact (show (100:ℝ)≤p.N by linarith only [p.Nbig]).trans (le_self_pow₀ p.N1 (by decide))
  linarith
set_option maxRecDepth 4096 in
lemma aspect_lo:3/5≤r.t/r.u:=by
  rw [r.aspect]
  have h₁:3/5≤r.src.B/r.src.P:=by
    rw [le_div_iff₀ r.src.P_pos]
    linarith [r.src.B_rule,r.src.P_rule]
  exact le_trans h₁ (le_mul_of_one_le_right (div_pos r.src.B_pos r.src.P_pos).le
    (one_le_mul_of_one_le_of_one_le (p.q_x 1).2 (one_le_pow₀ (p.q_x r.bit).2)))
set_option maxRecDepth 4096 in
lemma aspect_hi:r.t/r.u≤11/10:=by
  rw [r.aspect]
  trans 1*(101/100*(101/100)^2)
  · apply mul_le_mul
    · rw [div_le_one r.src.P_pos]
      exact r.src.B_le.trans r.src.P_ge
    · exact mul_le_mul (tinyq _ p.spec_pos) (pow_le_pow_left₀ (p.q_pos _).le
        (tinyq _ (by exact_mod_cast r.bit_bound)) _) (sq_nonneg _) (by norm_num)
    · exact mul_nonneg (p.q_pos _).le (sq_nonneg _)
    · norm_num
  · norm_num
set_option maxRecDepth 4096 in
lemma I_eq:(r.I:ℝ)=(2:ℝ)^p.cat*(2:ℝ)^r.bit:=by
  rw [I,Stage.width,Nat.cast_pow,Nat.cast_ofNat,pow_add]
set_option maxRecDepth 4096 in
lemma I_reserve:1/p.e.s^100000≤(r.I:ℝ):=by
  rw [r.I_eq]
  exact p.cat_reserve.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
set_option maxRecDepth 4096 in
lemma I_bound:(r.I:ℝ)≤p.e.zmin:=by
  rw [I,Stage.width,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num) (show p.cat+r.bit≤p.e.d by
    have a:r.bit≤p.spec:=by exact_mod_cast r.bit_bound
    have:=p.cat_le
    have:=p.spec_pay
    omega)).trans p.lane_budget
set_option maxRecDepth 4096 in
lemma I_pos:0<r.I:=pow_pos (by decide) _
set_option maxRecDepth 4096 in
lemma reserve :
    r.src.lanes/(r.I:ℝ)*(r.t/r.u)^p.e.d≤p.e.s^90000*r.I:=by
  rw [r.aspect,mul_pow,mul_pow,Stage.q_pow,pow_one,pow_right_comm,Stage.q_pow,
    div_mul_eq_mul_div,←mul_assoc]
  have hs:=p.s_rule.1
  have h1:1≤p.e.s^90000*(2:ℝ)^p.cat:=by
    have a:p.e.s^100000≤p.e.s^90000 :=
      pow_le_pow_of_le_one hs.le (p.s_rule.2.trans (by
        exact (div_le_one (pow_pos p.L_pos _)).mpr (one_le_pow₀ p.L1))) (by decide)
    rw [mul_comm,← div_le_iff₀ (pow_pos hs _)]
    exact (one_div_le_one_div_of_le (pow_pos hs _) a).trans p.cat_reserve
  have k:18≤p.cat:=by
    have a:p.n≤p.cat:=le_self_pow₀ p.n1 (by decide:90≠0)
    have:=p.nbig
    omega
  have z:200000≤(2:ℝ)^p.cat:=(by norm_num:(200000:ℝ)≤2^18) |>.trans (pow_le_pow_right₀ (by norm_num) k)
  rw [r.I_eq,div_le_iff₀ (by positivity)]
  have d:=mul_le_mul h1 z (by norm_num) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg ((2:ℝ)^r.bit)),mul_le_mul_of_nonneg_right r.src.lanes_load (sq_nonneg ((2:ℝ)^r.bit))]
end Rise
namespace Shape
variable {p:Stage} (s:Shape p)
set_option maxRecDepth 4096 in
lemma lanes_bound:(s.lanes:ℝ)≤p.e.zmin:=by
  have hb:s.bits≤Hue.sum s.n:=Nat.sub_le ..
  have he:Hue.sum s.n+4*p.cat≤p.e.d:=by
    unfold Hue.sum
    have a:=s.kspec Hue.red
    have b:=s.kspec Hue.blue
    have c:=s.kspec Hue.mark
    have d:=s.kspec Hue.fog
    have:=p.spec_pay
    have:=p.cat_le
    omega
  rw [lanes,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num)
    ((Nat.add_le_add_right hb _).trans he)).trans p.lane_budget
end Shape
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open Finset Housing Apex
open scoped Classical
lemma fin_occ {n:ℕ} {l u:ℝ} (h:l≤u) :
    let x:=n*freq (fun i:Fin n=>l≤(i.val:ℝ)∧(i.val:ℝ)≤u)
    x≤u-l+1∧(-1<l→u<n→u-l-1≤x):=by
  dsimp only
  let s:=Icc ⌈l⌉ ⌊u⌋
  have hs (i:ℤ):i∈s↔l≤(i:ℝ)∧(i:ℝ)≤u :=
    mem_Icc.trans (and_congr Int.ceil_le Int.le_floor)
  have count : |(Fintype.card s:ℝ) - (u-l)| ≤ 1:=by
    rw [Fintype.card_coe,Int.card_Icc]
    (have v:0 ≤ ⌊u⌋ + 1 - ⌈l⌉ := (by have a : ⌈l⌉ ≤ ⌊u⌋+1:=(by apply Int.ceil_le.mpr;push_cast;linarith [Int.lt_floor_add_one u]);omega);rw [← Int.cast_natCast,Int.toNat_of_nonneg v];push_cast;rw [abs_le];constructor <;> linarith [Int.floor_le u,Int.lt_floor_add_one u,Int.le_ceil l,Int.ceil_lt_add_one l])
  let P:=fun i:Fin n=>l≤(i.val:ℝ)∧(i.val:ℝ)≤u
  have hc:=card_mul_freq P
  rw [Fintype.card_fin] at hc
  rw [hc]
  let f (i:{i // P i}):s :=
    ⟨i.val.val,(hs _).mpr (by rw [Int.cast_natCast];exact i.property)⟩
  constructor
  · have:=Fintype.card_le_of_injective f (by
      intro i j eq
      apply Subtype.ext;apply Fin.ext
      exact Int.ofNat_inj.mp (congrArg Subtype.val eq:(f i).val=(f j).val))
    linarith [abs_le.mp count,Nat.cast_le (α:=ℝ) |>.mpr this]
  · intro hl hu
    have hf:Function.Surjective f:=by
      rintro ⟨z,hz⟩
      obtain ⟨a,b⟩:=(hs _).mp hz
      have zl : -1<z:=by exact_mod_cast (show (-1:ℝ)<(z:ℝ) by linarith)
      have zu:z<(n:ℤ):=by (rify at *; bound)
      have:z.toNat<n:=by omega
      have e:(z.toNat:ℤ)=z:=by omega
      refine ⟨⟨⟨z.toNat,this⟩, ?_⟩,Subtype.ext e⟩
      change _≤(z.toNat:ℝ)∧(z.toNat:ℝ)≤_
      rw [← Int.cast_natCast,e]
      exact ⟨a,b⟩
    linarith [abs_le.mp count,Nat.cast_le (α:=ℝ) |>.mpr (Fintype.card_le_of_surjective f hf)]
variable {n d:ℕ} {w s e:ℝ}
lemma knot_occ (hn:0<n) (hw:0<w) (hs:0 ≤ s) (x:ℝ) :
    let f:=freq (fun i:Fin n => |knot w i - x| ≤ s/2)
    f ≤ s/w+1/n∧(|x| + s/2≤w/2→s/w - 1/n≤f):=by
  let l:=(x - s/2+w/2)*(n/w) - 1/2
  let u:=(x+s/2+w/2)*(n/w) - 1/2
  have m:l≤u:=by bound
  have len:u - l=s/w*n:=by dsimp [l,u];ring
  have a (i:Fin n) :
      |knot w i - x| ≤ s/2↔l≤(i.val:ℝ)∧(i.val:ℝ)≤u:=by
    have p:0<(n:ℝ):=by positivity
    unfold knot l u
    rw [abs_le]
    field_simp
    constructor <;> rintro ⟨al,au⟩ <;> constructor <;> linarith only [al,au]
  rw [freq_congr a]
  obtain ⟨b,c⟩:=fin_occ (n:=n) m
  rw [len] at b c
  constructor
  · (field_simp at *; linarith [hn,b])
  · intro h
    (have hl : -1<l:=(by unfold l;linarith [mul_nonneg (show 0≤x-s/2+w/2 by linarith [neg_le_abs x]) (show 0≤(n:ℝ)/w by positivity)]);have hu:u<n:=(by unfold u;have a:=mul_le_mul_of_nonneg_right (show x+s/2+w/2≤w by linarith [le_abs_self x]) (show 0≤(n:ℝ)/w by positivity);rw [mul_div_cancel₀ _ hw.ne'] at a;linarith);have f:=c hl hu;rw [← mul_le_mul_iff_left₀ (show (0:ℝ)<n by positivity),sub_mul,div_mul_cancel₀ _ (show (n:ℝ)≠0 by positivity)];linarith)
abbrev Pad (d n:ℕ):=Fin d→Fin n
lemma card_pad:Fintype.card (Pad d n)=n^d:=by simp [Pad]
lemma knotOccUp (hn:0<n) (hw:0<w) (hs:0 ≤ s) (he:1/(n:ℝ)≤e*(s/w))
    (x:Fin d→ℝ) :
    Up (d*e) (freq (fun i:Pad d n=>∀ j, |knot w (i j) - x j| ≤ s/2)) ((s/w)^d):=by
  let Q:=fun j (i:Fin n) => |knot w i - x j| ≤ s/2
  refine ((Up.of_linear (by positivity:0 ≤ s/w+1/n) (by positivity:0 ≤ s/w)
    (by linarith only [he]:_≤(1+e)*_)).pow d).of_left (freq_nonneg _) ?_
  have k:∀ j,freq (Q j) ≤ s/w+1/n:=fun j=>(knot_occ hn hw hs (x j)).1
  rw [freq_pi Q]
  simpa using prod_le_prod₀ (s:=univ) (fun j _=>freq_nonneg (Q j)) (fun j _=>k j)
lemma knotOccClose (hn:0<n) (hw:0<w) (hs:0 ≤ s) (he₀:0≤e) (he₁:e≤1)
    (he:1/(n:ℝ)≤e/2*(s/w)) {x:Fin d→ℝ} (hx:∀ j, |x j| + s/2≤w/2) :
    Close (d*e) (freq (fun i:Pad d n=>∀ j, |knot w (i j) - x j| ≤ s/2)) ((s/w)^d):=by
  refine ⟨knotOccUp hn hw hs (by (field_simp at *; linarith )) x, ?_⟩
  let Q:=fun j (i:Fin n) => |knot w i - x j| ≤ s/2
  have c:Close e (s/w - 1/n) (s/w) :=
    Close.of_abs (by positivity) he₀ he₁ (by (rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)];exact he))
  refine (c.down.pow d).trans_le ?_
  rw [freq_pi Q]
  have k:∀ j,s/w - 1/n≤freq (Q j):=fun j=>(knot_occ hn hw hs _).2 (hx j)
  simpa using prod_le_prod₀ (s:=univ) (fun _ _=>c.up.left) (fun j _=>k j)
lemma knot_bound (hw:0<w) (i:Fin n) : |knot w i| ≤ w/2 :=
  (le_add_of_nonneg_right (by positivity)).trans (abs_knot_add hw i)
lemma knot_mul (a w:ℝ) (i:Fin n):knot (a*w) i=a*knot w i:=by
  unfold knot;ring
lemma knot_gap (hw:0<w) {i j:Fin n} (h:i<j) :
    knot w i+w/n≤knot w j:=by
  (have p:0<n:=Nat.zero_lt_of_lt j.isLt;have a:(i.val:ℝ)+1≤j.val:=(by exact_mod_cast (show i.val+1≤j.val from h));unfold knot;field_simp;linarith [mul_le_mul_of_nonneg_left a hw.le])
lemma knot_mono (hw:0<w):Monotone (@knot w n):=by
  intro i j h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (le_add_of_nonneg_right (by positivity)).trans (knot_gap hw lt)
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW
open scoped Classical
structure Block where
  hue:Hue
  glyph:Glyph
set_option maxRecDepth 4096 in
lemma Block.ext {a b:Block} (h:a.hue=b.hue) (g:a.glyph=b.glyph):a=b:=by
  cases a;cases b;congr
def Block.Compat (a b:Block):=FW.Compat a.hue a.glyph b.hue b.glyph
set_option maxRecDepth 4096 in
lemma Block.Compat.symm {a b:Block}:a.Compat b→b.Compat a:=FW.Compat.symm
def Block.rank (a:Block) (p:Stage):=p.width (p.full a.hue)
variable {p:Stage}
def block (s:Board p) (i:Hue):Block:=⟨i,s.glyph i⟩
def Pending (s:Board p) (i:Hue):=s.n i<p.full i
set_option maxRecDepth 4096 in
lemma compat {s:Board p} {i j:Hue} (hi:Pending s i) (hj:Pending s j) (ne:i≠j) :
    (block s i).Compat (block s j) :=
  s.compat hi hj ne
def Stage.blank (p:Stage):Board p where
  n:=p.full
  le _:=le_rfl
  hit:=⟨.red,by decide,rfl⟩
  glyph _:=default
  blank _ _:=rfl
  grey:=rfl
  compat h:=(lt_irrefl _ h).elim
instance:Nonempty (Board p):=⟨p.blank⟩
def encodeBoard (p:Stage):Board p ↪ (Hue→Fin (p.spec+1)×Glyph) where
  toFun s i:=(⟨s.n i,Nat.lt_succ_of_le ((s.le i).trans (p.full_hi i))⟩,s.glyph i)
  inj':=by
    intro s t e
    refine Board.ext (fun i => ?_) (fun i _ => ?_)
    · exact congrArg Fin.val (congrArg Prod.fst (congrFun e i))
    · exact congrArg Prod.snd (congrFun e i)
instance:Fintype (Board p) :=
  Fintype.ofInjective _ (encodeBoard p).injective
namespace Stage
set_option maxRecDepth 4096 in
lemma card_board (p:Stage) :
    1≤(Fintype.card (Board p):ℝ)∧(Fintype.card (Board p):ℝ)≤(p.A:ℝ)^2:=by
  refine ⟨by exact_mod_cast Fintype.card_pos,?_⟩
  have h:=Fintype.card_le_of_embedding (encodeBoard p)
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,hue_card] at h
  have a:(p.spec+1)*Fintype.card Glyph≤p.n^141:=by
    rw [show Fintype.card Glyph=4096 by simp only [Glyph,Fintype.card_prod,Fintype.card_fin]]
    have h1:8192*p.spec≤p.n^141:=p.npay (by decide) (by decide)
    have:=p.spec_pos
    omega
  have b:Fintype.card (Board p)≤p.A^2:=by
    have h2:=Nat.pow_le_pow_left a 4
    simp only [Glyph,Fintype.card_prod,Fintype.card_fin] at h h2
    refine (h.trans h2).trans ?_
    rw [A,←pow_mul,←pow_mul]
    exact pow_le_pow_right₀ p.n1 (by decide)
  exact_mod_cast b
end Stage
structure PortID where
  block:Block
  bit:ℕ
structure Step (p:Stage) where
  s:Board p
  i:Hue
  active:Pending s i
set_option maxRecDepth 4096 in
lemma PortID.ext {a b:PortID} (h:a.block=b.block) (g:a.bit=b.bit):a=b:=by
  cases a;cases b;congr
set_option maxRecDepth 4096 in
lemma Step.ext {a b:Step p} (h:a.s=b.s) (g:a.i=b.i):a=b:=by
  cases a;cases b;congr
namespace Step
variable (f:Step p)
def t:=f.s.push f.i 1
def a:=block f.s f.i
def r:Rise p :=
  ⟨f.s.toShape,f.t.toShape,f.i,f.s.push_move _ _ f.active⟩
def id:PortID:=⟨f.a,f.r.bit⟩
@[simp] theorem src:f.r.src=f.s.toShape:=rfl
@[simp] theorem dst:f.r.dst=f.t.toShape:=rfl
@[simp] theorem hue:f.r.hue=f.i:=rfl
def encode (p:Stage):Step p ↪ Board p×Hue :=
  ⟨fun f=>(f.s,f.i),fun _ _ e=>Step.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
instance:Fintype (Step p):=Fintype.ofInjective _ (encode p).injective
end Step
namespace Stage
set_option maxRecDepth 4096 in
lemma card_step (p:Stage) :
    (Fintype.card (Step p):ℝ)≤(p.A:ℝ)^3:=by
  have h:=Fintype.card_le_of_embedding (Step.encode p)
  rw [Fintype.card_prod,hue_card] at h
  have b:(4:ℝ)≤p.A:=by rw [p.cast_A];exact (show (4:ℝ)≤p.N by linarith only [p.Nbig]).trans (le_self_pow₀ p.N1 (by decide))
  have a:(Fintype.card (Step p):ℝ)≤(Fintype.card (Board p):ℝ)*4:=by exact_mod_cast h
  exact a.trans (mul_le_mul p.card_board.2 b (by norm_num) (sq_nonneg _))
set_option maxRecDepth 4096 in
lemma width_mono (p:Stage):Monotone p.width:=by
  intro a b h
  unfold width
  gcongr
set_option maxRecDepth 4096 in
lemma width_pos (p:Stage) (k):0<p.width k:=pow_pos (by decide) _
end Stage
set_option maxRecDepth 4096 in
lemma push_pending {s:Board p} {i j} (k) (ne:i≠j) :
    Pending (s.push j k) i↔Pending s i:=by
  simp [Pending,ne]
set_option maxRecDepth 4096 in
lemma push_block (s:Board p) {i j} (k) (ne:i≠j) :
    block (s.push j k) i=block s i:=by
  rw [block,s.push_glyph_off j k i ne]
  rfl
namespace Step
variable (f:Step p)
def slide (j) (ne:f.i≠j):Step p :=
  ⟨f.s.push j 1,f.i,(push_pending 1 ne).mpr f.active⟩
set_option maxRecDepth 4096 in
lemma slide_id (j ne):(f.slide j ne).id=f.id :=
  PortID.ext (push_block f.s 1 ne) (f.s.push_off j 1 f.i ne)
set_option maxRecDepth 4096 in
lemma slide_t (j ne):(f.slide j ne).t=f.t.push j 1 :=
  f.s.push_comm j 1 f.i 1
end Step
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open Housing
namespace Stage
variable (p:Stage)
def K:=p.A^500
def tests:=p.A^400
def samples:=p.A^1000
def cut:=1/(p.A:ℝ)^200
def band:=1 - p.cut
def swing:=p.cut/5
def retained:=p.band^p.e.d
set_option maxRecDepth 4096 in
lemma cast_K:(p.K:ℝ)=(p.A:ℝ)^500:=Nat.cast_pow _ _
set_option maxRecDepth 4096 in
lemma cast_tests:(p.tests:ℝ)=(p.A:ℝ)^400:=Nat.cast_pow _ _
set_option maxRecDepth 4096 in
lemma cast_samples:(p.samples:ℝ)=(p.A:ℝ)^1000:=Nat.cast_pow _ _
set_option maxRecDepth 4096 in
lemma cut_eq:p.cut=1/(p.A:ℝ)^200:=rfl
set_option maxRecDepth 4096 in
lemma swing_eq:p.swing=p.cut/5:=rfl
set_option maxRecDepth 4096 in
lemma A_big:(2:ℝ)^40≤p.A:=by
  rw [p.cast_A];exact p.Nbig.trans (le_self_pow₀ p.N1 (by decide))
set_option maxRecDepth 4096 in
lemma A1:(1:ℝ)≤p.A:=by linarith only [p.A_big]
set_option maxRecDepth 4096 in
lemma A_d:100000*(p.e.d:ℝ)≤p.A:=by
  rw [p.cast_d,p.cast_A]
  exact p.powPay (by norm_num) (by decide)
set_option maxRecDepth 4096 in
lemma A_tiny {j:ℕ} (hj:0<j):1/(p.A:ℝ)^j≤1/2 :=
  one_div_le_one_div_of_le (by norm_num)
    ((show (2:ℝ)≤p.A by linarith only [p.A_big]).trans (le_self_pow₀ p.A1 hj.ne'))
set_option maxRecDepth 4096 in
lemma AK:(p.A:ℝ)≤p.K:=by rw [p.cast_K];exact le_self_pow₀ p.A1 (by decide)
set_option maxRecDepth 4096 in
lemma K_pos:(0:ℝ)<p.K:=p.A_pos'.trans_le p.AK
instance:NeZero p.K:=⟨(pow_pos p.A_pos _).ne'⟩
instance:NeZero p.tests:=⟨(pow_pos p.A_pos _).ne'⟩
instance:NeZero p.samples:=⟨(pow_pos p.A_pos _).ne'⟩
set_option maxRecDepth 4096 in
lemma cut_pos:0<p.cut:=one_div_pos.mpr (pow_pos p.A_pos' _)
set_option maxRecDepth 4096 in
lemma band_rule:1/2≤p.band∧p.band≤1:=by
  have:p.cut≤1/2:=p.A_tiny (by decide:0<200)
  constructor <;> (simp only [band] at *; linarith [this,p.cut_pos])
set_option maxRecDepth 4096 in
lemma band_close:Close (2*p.cut) p.band 1 :=
  Close.of_unit (by rw [p.cut_eq];linarith only [p.A_tiny (j:=200) (by decide)])
    (by unfold band;rw [abs_le];constructor <;> linarith only [p.cut_pos])
set_option maxRecDepth 4096 in
lemma retained_close:Close (1/(p.A:ℝ)^195) p.retained 1:=by
  simpa only [retained,one_pow] using
    (p.band_close.pow p.e.d).widen (b:=1/(p.A:ℝ)^195) (by
      have:=p.A_pos'
      rw [p.cut_eq]
      field_simp
      have a:=le_self_pow₀ p.A1 (by decide:5≠0)
      linarith only [p.A_d,p.d_posR,a])
set_option maxRecDepth 4096 in
lemma retained_ge:1 - 1/(p.A:ℝ)^195≤p.retained:=by
  simpa only [mul_one,one_mul] using p.retained_close.down.lower
set_option maxRecDepth 4096 in
lemma retained_rule:1/2≤p.retained∧p.retained≤1:=by
  constructor
  · have:1/(p.A:ℝ)^195≤1/2:=p.A_tiny (by decide)
    linarith [this,p.retained_ge]
  · exact pow_le_one₀ ((show (0:ℝ)≤1/2 by norm_num).trans p.band_rule.1) p.band_rule.2
end Stage
namespace Rise
variable {p:Stage} (r:Rise p)
def bypass:=r.src.lanes/r.I
def zone:=p.band*r.h
def row:=r.zone/p.K
def side:=r.row/(1+r.t)
def span:=r.t*r.side
def target:=p.band*r.u/r.span
def T := ⌊r.target⌋₊
def field:=r.T*r.span
def rate:=p.K/(r.T:ℝ)
set_option maxRecDepth 4096 in
lemma zone_eq:r.zone=p.band*r.h:=rfl
set_option maxRecDepth 4096 in
lemma row_eq:r.row=r.zone/p.K:=rfl
set_option maxRecDepth 4096 in
lemma side_eq:r.side=r.row/(1+r.t):=rfl
set_option maxRecDepth 4096 in
lemma span_eq:r.span=r.t*r.side:=rfl
set_option maxRecDepth 4096 in
lemma target_eq:r.target=p.band*r.u/r.span:=rfl
set_option maxRecDepth 4096 in
lemma field_eq:r.field=r.T*r.span:=rfl
set_option maxRecDepth 4096 in
lemma row_split:r.row=r.side+r.span:=by
  unfold span side
  have:=r.t_pos
  field_simp
set_option maxRecDepth 4096 in
lemma side_K:r.side*p.K=p.band*(r.h/(1+r.t)):=by
  unfold side row zone
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ p.K_pos.ne',mul_div_assoc]
set_option maxRecDepth 4096 in
lemma side_volume:(r.side*p.K)^p.e.d=p.retained*r.alpha:=by
  rw [r.side_K,mul_pow];rfl
set_option maxRecDepth 4096 in
lemma band_pos:0<p.band:=lt_of_lt_of_le (by norm_num) p.band_rule.1
set_option maxRecDepth 4096 in
lemma h_pos:0<r.h:=lt_of_lt_of_le (by norm_num) r.h_rule.1
set_option maxRecDepth 4096 in
lemma zone_pos:0<r.zone:=mul_pos (band_pos (p:=p)) r.h_pos
set_option maxRecDepth 4096 in
lemma row_pos:0<r.row:=div_pos r.zone_pos p.K_pos
set_option maxRecDepth 4096 in
lemma plus_t:0<1+r.t:=add_pos zero_lt_one r.t_pos
set_option maxRecDepth 4096 in
lemma side_pos:0<r.side:=div_pos r.row_pos r.plus_t
set_option maxRecDepth 4096 in
lemma span_pos:0<r.span:=mul_pos r.t_pos r.side_pos
set_option maxRecDepth 4096 in
lemma target_pos:0<r.target :=
  div_pos (mul_pos (band_pos (p:=p)) r.u_pos) r.span_pos
set_option maxRecDepth 4096 in
lemma target_lo:(p.K:ℝ)/2≤r.target:=by
  have h1:r.t≤2*r.u:=(div_le_iff₀ r.u_pos).mp (r.aspect_hi.trans (by norm_num))
  have h2:r.side*p.K≤p.band:=by
    rw [r.side_K]
    exact mul_le_of_le_one_right (band_pos (p:=p)).le ((div_le_one r.plus_t).mpr
      (r.h_rule.2.trans (by linarith only [r.t_pos])))
  rw [target,le_div_iff₀ r.span_pos,span]
  linarith only [mul_le_mul_of_nonneg_left h2 r.t_pos.le,mul_le_mul_of_nonneg_right h1 (band_pos (p:=p)).le]
set_option maxRecDepth 4096 in
lemma T_le:(r.T:ℝ)≤r.target:=Nat.floor_le r.target_pos.le
set_option maxRecDepth 4096 in
lemma T_gt:r.target<(r.T:ℝ)+1:=Nat.lt_floor_add_one _
set_option maxRecDepth 4096 in
lemma T_rule:r.target/2≤(r.T:ℝ)∧(r.T:ℝ)≤r.target:=by
  have:2≤r.target:=by linarith only [p.A_big,p.AK,r.target_lo]
  exact ⟨by linarith only [this,r.T_gt],r.T_le⟩
set_option maxRecDepth 4096 in
instance:NeZero r.T:=⟨by intro q;have a:=r.T_rule.1;rw [q,Nat.cast_zero] at a;linarith only [a,r.target_pos]⟩
set_option maxRecDepth 4096 in
lemma field_div:r.field/r.T=r.span:=by
  rw [field,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]
set_option maxRecDepth 4096 in
lemma field_width : |p.band*r.u-r.field| ≤ r.span∧r.field≤p.band*r.u:=by
  have sp:=r.span_pos
  have a:=(le_div_iff₀ sp).mp r.T_le
  have b:=(div_lt_iff₀ sp).mp r.T_gt
  rw [field,abs_le];constructor;constructor <;> linarith only [a,b,sp];exact a
set_option maxRecDepth 4096 in
lemma joint_width:r.zone+r.field≤p.band:=by
  (simp only [zone,h] at *; linarith [r.field_width.2])
set_option maxRecDepth 4096 in
lemma nominal_rate:p.K/r.target=(r.t/r.u)*(r.h/(1+r.t)):=by
  unfold target span
  have b:p.band≠0:=(band_pos (p:=p)).ne'
  calc
    _=(r.t/r.u)*((r.side*p.K)/p.band):=by rw [div_div_eq_mul_div];ring
    _=_:=by rw [r.side_K,mul_div_cancel_left₀ _ b]
set_option maxRecDepth 4096 in
lemma rate_le:r.rate+3/p.A≤r.t/r.u:=by
  have diff:r.rate - p.K/r.target≤p.K/(r.T:ℝ)/r.target:=by
    have t:=r.target_pos
    have a:(0:ℝ)<r.T:=by exact_mod_cast NeZero.pos _
    have k:=p.K_pos
    unfold rate
    field_simp
    linarith only [r.T_gt]
  have gap:r.t/r.u - p.K/r.target =
      (r.t/r.u)*((r.t+r.u)/(1+r.t)):=by
    rw [r.nominal_rate, ← mul_one_sub,one_sub_div r.plus_t.ne']
    unfold h
    ring
  have slack:p.K/(r.T:ℝ)/r.target+3/p.A≤r.t/r.u - p.K/r.target:=by
    rw [gap]
    have ht:1+r.t≤2:=by
      have t:=r.t_rule.2.trans (show 100/p.e.d≤(1:ℝ) from (div_le_one p.d_posR).mpr (by linarith only [p.d1000]))
      linarith
    have lo:(3:ℝ)/5*((1/(100*p.e.d))/2)≤(r.t/r.u)*((r.t+r.u)/(1+r.t)):=by
      refine mul_le_mul r.aspect_lo ?_ (by have:=p.d_posR;positivity) (div_pos r.t_pos r.u_pos).le
      exact div_le_div₀ (add_pos r.t_pos r.u_pos).le (r.t_rule.1.trans (le_add_of_nonneg_right r.u_pos.le)) r.plus_t ht
    refine le_trans ?_ lo
    have ha:=p.A_pos'
    have d:=p.d_posR
    have e:(0:ℝ)<r.T:=by exact_mod_cast NeZero.pos _
    have a:p.K/(r.T:ℝ)≤4:=(div_le_iff₀ e).mpr (by linarith only [r.target_lo,r.T_rule.1])
    have v:(p.A:ℝ)/2≤r.target:=by linarith only [r.target_lo,p.AK]
    have z:=div_le_div₀ (by norm_num:(0:ℝ)≤4) a (half_pos ha) v
    refine (add_le_add z le_rfl).trans ?_
    field_simp
    linarith only [p.A_d,d]
  linarith only [diff,slack]
set_option maxRecDepth 4096 in
lemma rate_rule:11/20≤r.rate∧r.rate≤11/10:=by
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_left p.K_pos.le (show (0:ℝ)<r.T by exact_mod_cast NeZero.pos _) r.T_le)
    rw [r.nominal_rate]
    have:r.t+r.u≤1/100:=by
      have h:(100:ℝ)/p.e.d≤1/200:=by
        rw [div_le_div_iff₀ p.d_posR (by norm_num)]
        have a:=le_self_pow₀ p.N1 (by decide:200≠0)
        rw [p.cast_d]
        linarith only [p.Nbig,a]
      linarith only [h,r.t_rule.2,r.u_rule.2]
    have a:11/12≤r.h/(1+r.t):=by
      rw [le_div_iff₀ r.plus_t]
      unfold h;linarith only [this,r.t_pos]
    exact le_trans (by norm_num) (mul_le_mul r.aspect_lo a (by norm_num) (div_pos r.t_pos r.u_pos).le)
  · linarith only [r.rate_le,r.aspect_hi,show 0<(3:ℝ)/p.A by have:=p.A_pos';positivity]
set_option maxRecDepth 4096 in
lemma bypass_rule':(r.bypass:ℝ)≤r.src.lanes/(r.I:ℝ) :=
  (le_div_iff₀ (show (0:ℝ)<r.I by exact_mod_cast r.I_pos)).mpr (by exact_mod_cast Nat.div_mul_le_self ..)
set_option maxRecDepth 4096 in
lemma bypass_rule:(r.bypass:ℝ)≤r.src.lanes :=
  by exact_mod_cast Nat.div_le_self _ _
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Frames
open Hue FW
abbrev Bit:=ZMod 2
abbrev Strip:=Fin 16→Bit
abbrev Tape:=Strip×Strip×Strip
set_option maxRecDepth 4096 in
def spot (i:Fin 16) (b:Bit):Strip:=fun j=>if j=i then b else 0
set_option maxRecDepth 4096 in
def spread (g:Glyph):Bit →+ Tape where
  toFun b:=(spot g.1 b,spot g.2.1 b,spot g.2.2 b)
  map_zero':=by ext <;> simp [spot]
  map_add':=by intros;ext <;> simp [spot] <;> split_ifs <;> simp
set_option maxRecDepth 4096 in
def detect (g:Glyph):Tape →+ Bit where
  toFun x:=x.1 g.1+x.2.1 g.2.1+x.2.2 g.2.2
  map_zero':=by simp
  map_add':=by intros;simp;abel
set_option maxRecDepth 4096 in
lemma cross (g h:Glyph) (b):detect g (spread h b)=(g.cross h:Bit)*b:=by
  simp [detect,spread,spot,Glyph.cross,add_mul]
set_option maxRecDepth 4096 in
lemma detect_self (g:Glyph) (b):detect g (spread g b)=b:=by
  rw [cross,Glyph.cross_self,show ((3:ℕ):Bit)=1 by decide,one_mul]
set_option maxRecDepth 4096 in
def redLight (g:Glyph):Prism Tape where
  pro:=(spread g).comp (detect g)
  idem x:=by rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,detect_self]
set_option maxRecDepth 4096 in
@[simp] theorem mass_redLight (g):(redLight g).mass=2:=by
  rw [(redLight g).mass_of (detect g) (spread g) (fun _=>rfl) (detect_self g),
    Nat.card_eq_fintype_card,ZMod.card]
set_option maxRecDepth 4096 in
lemma card_tape:Nat.card Tape=2^48:=by
  simp only [Tape,Strip,Bit,Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  norm_num
set_option maxRecDepth 4096 in
@[simp] theorem mass_other (g):(redLight g).other.mass=2^47:=by
  have:=(redLight g).mass_other
  rw [mass_redLight,card_tape] at this
  omega
set_option maxRecDepth 4096 in
lemma orth {g h:Glyph} (o:g.Orthogonal h) :
    (redLight g).Apart (redLight h):=by
  intro x
  have z:(g.cross h:Bit)=0:=by rcases o with a|a <;> rw [a] <;> decide
  change spread g (detect g (spread h _))=_
  rw [cross,z,zero_mul,map_zero]
set_option maxRecDepth 4096 in
def tapeLight (a:Block):Prism Tape :=
  match a.hue with
  | red | mark=>redLight a.glyph
  | blue=>(redLight a.glyph).other
  | fog=>Prism.black _
set_option maxRecDepth 4096 in
lemma tape_apart {a b} (h:Block.Compat a b) :
    (tapeLight a).Apart (tapeLight b):=by
  rcases a with ⟨i,g⟩;rcases b with ⟨j,k⟩
  cases i <;> cases j <;> simp [Block.Compat,Compat] at h <;>
    simp only [tapeLight,Prism.apart_black,Prism.black_apart]
  · rw [h];exact Prism.apart_other _
  · exact orth h
  · rw [h];exact Prism.other_apart _
  · rw [h];exact Prism.other_apart _
  · exact orth h
  · rw [h];exact Prism.apart_other _
abbrev Row (n:ℕ):=Fin n→Bit
set_option maxRecDepth 4096 in
@[simp] theorem card_row (n):Nat.card (Row n)=2^n:=by
  simp [Row,Bit,Nat.card_eq_fintype_card]
variable (p:Stage)
abbrev Extras:=Hue→Row p.cat
set_option maxRecDepth 4096 in
def extra (i:Hue) (b:Row p.cat):Extras p:=fun j=>if j=i then b else 0
set_option maxRecDepth 4096 in
def addOn (i:Hue):Prism (Extras p) where
  pro:={
    toFun x:=extra p i (x i)
    map_zero':=by funext;simp [extra]
    map_add':=by intros;funext;simp [extra];split_ifs <;> simp
  }
  idem x:=by simp [extra]
set_option maxRecDepth 4096 in
@[simp] theorem mass_addOn (i):(addOn p i).mass=2^p.cat:=by
  rw [(addOn p i).mass_of (fun x=>x i) (extra p i) (fun _=>rfl) (by simp [extra]),
    card_row]
set_option maxRecDepth 4096 in
def onlyAt (n:ℕ) (k i:Hue):Prism (Row n) :=
  if i=k then Prism.full _ else Prism.black _
set_option maxRecDepth 4096 in
lemma apart_onlyAt (n k) {i j} (ne:i≠j) :
    (onlyAt n k i).Apart (onlyAt n k j):=by
  unfold onlyAt
  split_ifs <;> first | exact Prism.apart_black _ | exact Prism.black_apart _ | grind
abbrev Space :=
  Extras p×(Fin p.w→Tape)×Row (p.marker - p.w)×Row p.spec
set_option maxRecDepth 4096 in
def lights (a:Block):Prism (Space p) :=
  (addOn p a.hue).prod (((tapeLight a).repeatOn _).prod
    ((onlyAt _ mark a.hue).prod (onlyAt _ fog a.hue)))
set_option maxRecDepth 4096 in
lemma lights_apart {a b} (h:Block.Compat a b) :
    (lights p a).Apart (lights p b):=by
  have ne:=FW.Compat.ne h
  refine Prism.apart_prod ?_ (Prism.apart_prod (Prism.apart_repeatOn (tape_apart h))
    (Prism.apart_prod (apart_onlyAt _ _ ne) (apart_onlyAt _ _ ne)))
  intro x
  funext
  simp [addOn,extra,ne]
set_option maxRecDepth 4096 in
lemma lights_mass (a):(lights p a).mass=a.rank p:=by
  have:p.w≤p.marker:=p.full_lo mark
  rcases a with ⟨i,g⟩
  cases i <;>
    simp [lights,tapeLight,onlyAt,Block.rank,Stage.full,Stage.width,←pow_add,
      Nat.add_sub_of_le this]
  rw [pow_add,pow_mul]
  norm_num
set_option maxRecDepth 4096 in
lemma space_card:Fintype.card (Space p)=p.blank.lanes:=by
  have le:p.w≤p.marker:=p.full_lo mark
  rw [← Nat.card_eq_fintype_card]
  simp only [Space,Extras,Nat.card_prod,Nat.card_fun,Nat.card_fin,
    Shape.lanes,Shape.bits,Hue.sum,Stage.blank,Stage.full,←pow_mul,←pow_add]
  rw [Nat.card_eq_fintype_card,ZMod.card,Nat.card_eq_fintype_card,hue_card]
  congr 1
  omega
end Frames
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW
structure Medium (p:Stage) where
  Tape:Type
  [fin:Fintype Tape]
  read:Block→Tape→ℕ
  write:Block→ℕ→Tape→Tape
  card:Fintype.card Tape=p.blank.lanes
  bound (a x):read a x<a.rank p
  recover {a k} (h:k<Block.rank a p) (x):read a (write a k x)=k
  rewrite (a x):write a (read a x) x=x
  overwrite (a k l x):write a k (write a l x)=write a k x
  apart {a b} (h:Block.Compat a b) (l x):read a (write b l x)=read a x
  swap {a b} (h:Block.Compat a b) (k l x) :
    write a k (write b l x)=write b l (write a k x)
set_option maxRecDepth 4096 in
instance {p:Stage} (m:Medium p):Fintype m.Tape:=m.fin
set_option maxRecDepth 4096 in
lemma hasMedium (p:Stage):Nonempty (Medium p):=by
  classical
  let P:=Frames.lights p
  have eq (a):Fintype.card (P a).Fix=a.rank p :=
    (Nat.card_eq_fintype_card.symm.trans (Frames.lights_mass ..))
  let code (a):=Fintype.equivFinOfCardEq (eq a)
  let parse (a:Block) (k:ℕ):=(code a).symm ⟨k % a.rank p,Nat.mod_lt _ (p.width_pos _)⟩
  refine ⟨{
    Tape:=Frames.Space p
    read:=fun a x=>(code a ((P a).raw x)).val
    write:=fun a k x=>(P a).write (parse a k) x
    card:=Frames.space_card p
    bound:=fun _ _=>Fin.isLt _
    recover := ?_
    rewrite := ?_
    overwrite:=fun a _ _ _=>(P a).overwrite ..
    apart := ?_
    swap:=fun h _ _ _=>Prism.write_comm _ _ (Frames.lights_apart p h)
      (Frames.lights_apart p h.symm) ..
  }⟩
  · intro a k h x
    rw [Prism.raw_write]
    unfold parse
    rw [Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt h
  · intro a x
    have inv (f):parse a (code a f).val=f:=by
      apply (code a).injective
      unfold parse
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (Nat.mod_eq_of_lt (code a f).isLt)
    rw [inv,Prism.write_raw]
  · intro a b h l x
    rw [(P a).raw_apart (P b) (Frames.lights_apart p h)]
set_option maxRecDepth 4096 in
def medium (p):=(hasMedium p).some
abbrev Celluloid (p:Stage):=(medium p).Tape
namespace Block
variable {p:Stage}
set_option maxRecDepth 4096 in
def read (a:Block) (x:Celluloid p):=(medium p).read a x
set_option maxRecDepth 4096 in
def put (a:Block) (k:ℕ) (x:Celluloid p):=(medium p).write a k x
set_option maxRecDepth 4096 in
def wipe (a:Block) (x:Celluloid p):=a.put 0 x
variable (a:Block)
set_option maxRecDepth 4096 in
lemma bound (x:Celluloid p):a.read x<a.rank p:=(medium p).bound ..
set_option maxRecDepth 4096 in
@[simp] theorem put_read (x:Celluloid p):a.put (a.read x) x=x :=
  (medium p).rewrite ..
set_option maxRecDepth 4096 in
@[simp] theorem put_put (k l) (x:Celluloid p):a.put k (a.put l x)=a.put k x :=
  (medium p).overwrite ..
set_option maxRecDepth 4096 in
@[simp] theorem read_put {k} (h:k<a.rank p) (x:Celluloid p):a.read (a.put k x)=k :=
  (medium p).recover h x
set_option maxRecDepth 4096 in
@[simp] theorem read_wipe (x:Celluloid p):a.read (a.wipe x)=0 :=
  a.read_put (p.width_pos _) _
set_option maxRecDepth 4096 in
@[simp] theorem put_wipe (k) (x:Celluloid p):a.put k (a.wipe x)=a.put k x:=a.put_put ..
set_option maxRecDepth 4096 in
@[simp] theorem wipe_put (k) (x:Celluloid p):a.wipe (a.put k x)=a.wipe x:=a.put_put ..
variable {a b:Block} {x y:Celluloid p}
set_option maxRecDepth 4096 in
lemma wipe_eq_iff:a.wipe x=a.wipe y↔a.put (a.read y) x=y :=
  ⟨fun e=>by rw [←a.put_wipe _ x,e,put_wipe,put_read],
   fun e=>(a.wipe_put _ _).symm.trans (congrArg a.wipe e)⟩
set_option maxRecDepth 4096 in
lemma wipe_ext (e:a.wipe x=a.wipe y) (g:a.read x=a.read y):x=y:=by
  rw [wipe_eq_iff,←g,put_read] at e
  exact e
set_option maxRecDepth 4096 in
lemma Compat.apart (h:a.Compat b) (l) (x:Celluloid p) :
    a.read (b.put l x)=a.read x:=(medium p).apart h ..
set_option maxRecDepth 4096 in
lemma Compat.swap (h:a.Compat b) (k l) (x:Celluloid p) :
    a.put k (b.put l x)=b.put l (a.put k x):=(medium p).swap h ..
set_option maxRecDepth 4096 in
lemma Compat.read (h:a.Compat b) (e:b.wipe x=b.wipe y):a.read x=a.read y :=
  (h.apart (b.read y) x).symm.trans (congrArg a.read (wipe_eq_iff.mp e))
end Block
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW
open scoped Classical
variable {p:Stage}
set_option maxRecDepth 4096 in
def On (s:Board p) (x:Celluloid p) :=
  ∀ i,Pending s i→(block s i).read x<p.width (s.n i)
abbrev Lane (s:Board p):={x // On s x}
structure Cylinder (s:Board p) (a:Block) (n:ℕ) (pool:Celluloid p→Prop):Prop where
  bound:n≤a.rank p
  clear {x}:pool x→a.wipe x=x
  valid (x):On s x↔pool (a.wipe x)∧a.read x<n
namespace Cylinder
variable {s t:Board p} {a:Block} {m n:ℕ} {pool:Celluloid p→Prop}
  (c:Cylinder s a m pool)
include c
set_option maxRecDepth 4096 in
lemma lt {x} (h:On s x):a.read x < m:=((c.valid _).mp h).2
set_option maxRecDepth 4096 in
lemma put {x} (d:Cylinder t a n pool) (h:On s x) {k} (lt:k<n) :
    On t (a.put k x):=by
  rw [d.valid,a.read_put (lt.trans_le d.bound),a.wipe_put]
  exact ⟨((c.valid x).mp h).1,lt⟩
set_option maxRecDepth 4096 in
def split:Lane s ≃ {x // pool x}×Fin m where
  toFun l :=
    (⟨a.wipe l.val,((c.valid _).mp l.property).1⟩,
     ⟨a.read l.val,c.lt l.property⟩)
  invFun l:=⟨a.put l.2.val l.1.val,by
    rw [c.valid,a.wipe_put,c.clear l.1.property,a.read_put (l.2.isLt.trans_le c.bound)]
    exact ⟨l.1.property,l.2.isLt⟩⟩
  left_inv l:=Subtype.ext ((a.put_wipe _ _).trans (a.put_read l.val))
  right_inv l:=Prod.ext
    (Subtype.ext ((a.wipe_put _ _).trans (c.clear l.1.property)))
    (Fin.ext (a.read_put (l.2.isLt.trans_le c.bound) l.1.val))
set_option maxRecDepth 4096 in
lemma card:Fintype.card (Lane s)=Fintype.card {x // pool x}*m:=by
  rw [Fintype.card_congr c.split,Fintype.card_prod,Fintype.card_fin]
end Cylinder
variable {s:Board p} {i:Hue}
set_option maxRecDepth 4096 in
def pool (s:Board p) (i:Hue) (x:Celluloid p) :=
  (block s i).wipe x=x ∧
  ∀ j,Pending s j→j≠i→(block s j).read x<p.width (s.n j)
set_option maxRecDepth 4096 in
lemma expose (h:Pending s i) (k) :
    Cylinder (s.push i k) (block s i) (p.width ((s.push i k).n i)) (pool s i) where
  bound:=p.width_mono ((s.push i k).le i)
  clear:=fun hp=>hp.1
  valid x:=by
    have same (j) (hj:Pending s j) (ne:j≠i) :
        (block s j).read ((block s i).wipe x)=(block s j).read x :=
      (compat hj h ne).apart ..
    have eq (hi:Pending (s.push i k) i):block (s.push i k) i=block s i :=
      Block.ext rfl (s.push_glyph i k i hi)
    constructor
    · intro hx
      refine ⟨⟨Block.wipe_put .., fun j hj ne => ?_⟩, ?_⟩
      · rw [same j hj ne, ← push_block s k ne, ← s.push_off i k j ne]
        exact hx j ((push_pending k ne).mpr hj)
      · rcases ((s.push i k).le i).eq_or_lt with done | lt
        · rw [done];exact (block s i).bound x
        · rw [← eq lt]
          exact hx i lt
    · rintro ⟨⟨-,hp⟩,lt⟩ j hj
      by_cases e:j=i
      · subst j;rw [eq hj];exact lt
      have pend:=(push_pending k e).mp hj
      rw [push_block s k e,s.push_off i k j e, ←same j pend e]
      exact hp j pend e
set_option maxRecDepth 4096 in
lemma expose0 (h:Pending s i) :
    Cylinder s (block s i) (p.width (s.n i)) (pool s i):=by
  simpa only [Board.push_zero] using expose h 0
namespace Step
variable (f:Step p)
set_option maxRecDepth 4096 in
lemma source:Cylinder f.s f.a f.r.I (pool f.s f.i):=expose0 f.active
set_option maxRecDepth 4096 in
lemma target:Cylinder f.t f.a (2*f.r.I) (pool f.s f.i):=by
  have e:p.width (f.t.n f.i)=2*f.r.I:=by
    have:f.t.n f.i=f.r.bit+1:=f.r.dst_bit
    rw [this,Rise.I,Stage.width,Stage.width,←add_assoc,pow_succ,mul_comm]
  rw [←e]
  exact expose f.active 1
set_option maxRecDepth 4096 in
lemma card_dbl:Fintype.card (Lane f.t)=2*Fintype.card (Lane f.s):=by
  rw [f.target.card,f.source.card]
  ac_rfl
set_option maxRecDepth 4096 in
lemma lanes_dbl:f.t.lanes=2*f.s.lanes:=by
  rw [mul_comm]
  exact (f.r.move.lanes.trans (by rw [pow_one];rfl))
end Step
set_option maxRecDepth 4096 in
private lemma blank_card:Fintype.card (Lane p.blank)=p.blank.lanes:=by
  have all (x):On p.blank x:=fun i h=>((lt_irrefl _:¬ Pending p.blank i) h).elim
  rw [← (medium p).card]
  exact Fintype.card_congr ⟨Subtype.val,fun x=>⟨x,all x⟩,fun _=>rfl,fun _=>rfl⟩
set_option maxRecDepth 4096 in
lemma card_lane (s:Board p):Fintype.card (Lane s)=s.lanes:=by
  let bad:={t:Board p | Fintype.card (Lane t)≠t.lanes}
  by_contra h
  obtain ⟨u,hu,max⟩:=bad.exists_max_image (fun t=>t.bits) bad.toFinite ⟨s,h⟩
  change Fintype.card (Lane u)≠u.lanes at hu
  have pend:∃ i,Pending u i:=by
    by_contra! g
    have e:u=p.blank:=Board.ext (fun i=>(u.le i).antisymm (not_lt.mp (g i)))
      (fun i hi=>(g i hi).elim)
    rw [e] at hu
    exact hu blank_card
  obtain ⟨i,hi⟩:=pend
  let f:Step p:=⟨u,i,hi⟩
  have worse:f.t∈bad:=by
    change Fintype.card (Lane f.t)≠f.t.lanes
    rw [f.card_dbl,f.lanes_dbl]
    exact fun eq=>hu (mul_left_cancel₀ (by decide:(2:ℕ)≠0) eq)
  have e:f.t.bits=u.bits+1:=f.r.move.bits
  have le:f.t.bits≤u.bits:=max _ worse
  omega
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW
variable {p:Stage}
namespace Step
variable {f g:Step p}
set_option maxRecDepth 4096 in
lemma same_a (e:f.id=g.id):f.a=g.a:=congrArg PortID.block e
set_option maxRecDepth 4096 in
lemma same_bit (e:f.id=g.id):f.r.bit=g.r.bit:=congrArg PortID.bit e
set_option maxRecDepth 4096 in
lemma same_I (e:f.id=g.id):f.r.I=g.r.I:=congrArg p.width (same_bit e)
end Step
namespace Block
variable {a b:Block} {x y z:Celluloid p}
set_option maxRecDepth 4096 in
def mix (a:Block) (x z:Celluloid p):=a.put (a.read z) x
set_option maxRecDepth 4096 in
@[simp] theorem read_mix (a:Block) (x z:Celluloid p) :
    a.read (a.mix x z)=a.read z:=a.read_put (a.bound z) x
set_option maxRecDepth 4096 in
@[simp] theorem wipe_mix (a:Block) (x z:Celluloid p) :
    a.wipe (a.mix x z)=a.wipe x:=a.wipe_put ..
set_option maxRecDepth 4096 in
def Link (a b:Block) (x z:Celluloid p):=b.mix (a.mix x z) z=z
set_option maxRecDepth 4096 in
lemma Compat.link (h:a.Compat b):a.Link b x z↔b.Link a x z:=by
  unfold Link mix
  rw [h.swap]
set_option maxRecDepth 4096 in
lemma Compat.bridge (h:a.Compat b) :
    a.wipe x=a.wipe y∧b.wipe y=b.wipe z↔a.Link b x z∧y=a.mix x z:=by
  constructor
  · rintro ⟨g,e⟩
    have m:y=a.mix x z:=by
      rw [mix,←h.read e]
      exact (wipe_eq_iff.mp g).symm
    subst y
    exact ⟨wipe_eq_iff.mp e,rfl⟩
  · rintro ⟨l,rfl⟩
    exact ⟨(wipe_mix ..).symm,wipe_eq_iff.mpr l⟩
end Block
structure Diamond (f g f' g':Step p):Prop where
  src:f.s=g.s
  dst:g'.t=f'.t
  west:f.t=g'.s
  east:g.t=f'.s
  fid:f'.id=f.id
  gid:g'.id=g.id
  compat:f.a.Compat g.a
namespace Diamond
variable {f g f' g':Step p}
set_option maxRecDepth 4096 in
lemma make (e:f.s=g.s) (ne:f.i≠g.i) :
    Diamond f g (f.slide g.i ne) (g.slide f.i ne.symm) :=
  ⟨e,by
    rw [Step.slide_t,Step.slide_t]
    unfold Step.t
    rw [e,Board.push_comm],
   congrArg (fun s=>Board.push s f.i 1) e,
   congrArg (fun s=>Board.push s g.i 1) e.symm,
   f.slide_id .., g.slide_id .., by
     unfold Step.a
     rw [←e]
     exact Geo.compat f.active (by rw [e];exact g.active) ne⟩
set_option maxRecDepth 4096 in
lemma flip (d:Diamond f g f' g'):Diamond g f g' f' :=
  ⟨d.src.symm,d.dst.symm,d.east,d.west,d.gid,d.fid,d.compat.symm⟩
set_option maxRecDepth 4096 in
lemma on_mix (d:Diamond f g f' g') {x z} (hx:On f.s x) (hz:On g'.t z) :
    On f.t (f.a.mix x z):=by
  refine f.source.put f.target hx ?_
  rw [d.dst] at hz
  rw [← Step.same_a d.fid, ← Step.same_I d.fid]
  exact f'.target.lt hz
end Diamond
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Rise
variable {p:Stage} (r:Rise p)
inductive Turn | take | keep | emit
def buckets (w:ℕ) := ⌈r.rate*w⌉₊
def turn (w:ℕ) :=
  if r.buckets w<p.A then Turn.take
  else if r.buckets w>4*p.A then Turn.emit
  else Turn.keep
def Turn.main (t:Turn) (m:ℕ) :=
  match t with
  | .take=>2*m
  | .keep=>m
  | .emit=>(m+1)/2
def Turn.extra (t:Turn) (n:ℕ) :=
  match t with
  | .take=>(n+1)/2
  | .keep=>n
  | .emit=>2*n
def width:ℕ→ℕ
  | 0=>p.A
  | i+1=>(r.turn (width i)).main (r.buckets (width i))
def depth:ℕ→ℕ
  | 0=>r.bypass
  | i+1=>(r.turn (r.width i)).extra (depth i)
def mode (i):=r.turn (r.width i)
set_option maxRecDepth 4096 in
lemma buckets_range (w:ℕ) :
    r.rate*w≤(r.buckets w:ℝ)∧(r.buckets w:ℝ)<r.rate*w+1 :=
  ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (mul_nonneg ((by norm_num:(0:ℝ)≤11/20).trans r.rate_rule.1) (Nat.cast_nonneg _))⟩
set_option maxRecDepth 4096 in
lemma width_range (i):p.A≤r.width i∧r.width i≤4*p.A:=by
  induction i with
  | zero=>rw [width];omega
  | succ i ih =>
    have l:p.A≤2*r.buckets (r.width i):=by
      apply Nat.cast_le (α:=ℝ) |>.mp
      push_cast
      linarith only [Nat.cast_le (α:=ℝ) |>.mpr ih.1,(r.buckets_range (r.width i)).1,
        Nat.cast_nonneg (α:=ℝ) (r.width i),
        mul_le_mul_of_nonneg_right r.rate_rule.1 (Nat.cast_nonneg (r.width i))]
    have u:r.buckets (r.width i)≤8*p.A:=by
      have a:(r.width i:ℝ)≤4*p.A:=by exact_mod_cast ih.2
      apply Nat.cast_le (α:=ℝ) |>.mp
      push_cast
      linarith only [a,(r.buckets_range (r.width i)).2,p.A1,
        mul_le_mul_of_nonneg_right r.rate_rule.2 (Nat.cast_nonneg (r.width i))]
    rw [width,turn]
    split_ifs <;> dsimp [Turn.main] <;> omega
set_option maxRecDepth 4096 in
lemma width_rule (i) :
    (p.A:ℝ)≤(r.width i:ℝ)∧(r.width i:ℝ)≤4*p.A :=
  by exact_mod_cast r.width_range i
set_option maxRecDepth 4096 in
instance (i):NeZero (r.width i):=⟨(p.A_pos.trans_le (r.width_range i).1).ne'⟩
set_option maxRecDepth 4096 in
lemma width_succ (i) :
    r.width (i+1)=(r.mode i).main (r.buckets (r.width i)) :=
  by rw [width,mode]
set_option maxRecDepth 4096 in
lemma depth_succ (i):r.depth (i+1)=(r.mode i).extra (r.depth i) :=
  by rw [depth,mode]
set_option maxRecDepth 4096 in
lemma buckets_amp (i) :
    (r.buckets (r.width i):ℝ)+1≤(r.t/r.u)*r.width i:=by
  have:=mul_le_mul_of_nonneg_right r.rate_le (Nat.cast_nonneg (r.width i))
  have:3≤(3/(p.A:ℝ))*r.width i:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ p.A_pos']
    linarith only [(r.width_rule i).1]
  linarith [(r.buckets_range (r.width i)).2]
set_option maxRecDepth 4096 in
lemma buckets_le (h:r.rate≤1) (w):r.buckets w≤w :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) h)
set_option maxRecDepth 4096 in
lemma no_emit (h:r.rate≤1) (i):r.mode i ≠ .emit:=by
  have:=(r.buckets_le h (r.width i)).trans (r.width_range i).2
  simp [mode,turn,not_lt.mpr this]
  split_ifs <;> simp
set_option maxRecDepth 4096 in
lemma no_take (h:1≤r.rate) (i):r.mode i ≠ .take:=by
  have:p.A≤r.buckets (r.width i):=by
    exact_mod_cast (r.width_rule i).1.trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg _) h).trans
        (r.buckets_range (r.width i)).1)
  simp [mode,turn,not_lt.mpr this]
  split_ifs <;> simp
def capacity (i:ℕ):ℝ:=r.width i*(r.depth i:ℝ)
set_option maxRecDepth 4096 in
private lemma half_up (m:ℕ) :
    2*((((m+1)/2:ℕ)):ℝ) ≤ m+1:=by
  exact_mod_cast (by omega:2*((m+1)/2) ≤ m+1)
set_option maxRecDepth 4096 in
private lemma capacity_hi (h:1≤r.rate) (i) :
    r.capacity i≤p.A*(r.bypass*(r.t/r.u)^i):=by
  induction i with
  | zero=>simp only [capacity,depth,width,pow_zero,mul_one,Nat.cast_zero,mul_zero,zero_mul,add_zero,le_refl]
  | succ i ih =>
    calc
      _≤((r.buckets (r.width i):ℝ)+1)*r.depth i:=by
        rw [capacity,width_succ,depth_succ]
        cases e:r.mode i with
        | take=>cases r.no_take h i e
        | keep=>dsimp [Turn.main,Turn.extra];linarith
        | emit =>
          simp only [Turn.main,Turn.extra,Nat.cast_mul,Nat.cast_ofNat]
          rw [←mul_assoc,mul_comm _ (2:ℝ)]
          exact mul_le_mul_of_nonneg_right (half_up _) (Nat.cast_nonneg _)
      _≤(r.t/r.u)*r.capacity i:=by
        rw [capacity,←mul_assoc]
        gcongr
        exact r.buckets_amp i
      _≤_:=(mul_le_mul_of_nonneg_left ih (div_pos r.t_pos r.u_pos).le).trans_eq (by rw [pow_succ];ring)
set_option maxRecDepth 4096 in
lemma capacity_bound (i) :
    r.capacity i≤p.A*(r.bypass*(r.t/r.u)^i)+4*(i:ℝ)*(p.A:ℝ):=by
  rcases le_total 1 r.rate with h|h
  · exact (r.capacity_hi h i).trans (le_add_of_nonneg_right (by positivity))
  induction i with
  | zero=>simp only [capacity,depth,width,pow_zero,mul_one,Nat.cast_zero,mul_zero,zero_mul,add_zero,le_refl]
  | succ i ih =>
    let g:=(r.buckets (r.width i):ℝ)/r.width i
    have e:g*r.capacity i=(r.buckets (r.width i):ℝ)*r.depth i:=by
      unfold g capacity
      rw [←mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]
    have gl:g≤1:=(div_le_one (Nat.cast_pos.mpr (NeZero.pos _))).mpr (by exact_mod_cast r.buckets_le h _)
    have gu:g≤r.t/r.u :=
      (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))).mpr ((le_add_of_nonneg_right zero_le_one).trans (r.buckets_amp i))
    have gn:0≤g:=by unfold g;positivity
    calc
      _≤(r.buckets (r.width i):ℝ)*((r.depth i:ℝ)+1):=by
        rw [capacity,width_succ,depth_succ]
        cases t:r.mode i with
        | emit=>cases r.no_emit h i t
        | keep=>dsimp [Turn.main,Turn.extra];linarith
        | take =>
          simp only [Turn.main,Turn.extra,Nat.cast_mul,Nat.cast_ofNat]
          rw [mul_comm (2:ℝ),mul_assoc]
          exact mul_le_mul_of_nonneg_left (half_up _) (Nat.cast_nonneg _)
      _≤g*r.capacity i+4*p.A:=by
        rw [e,mul_add,mul_one]
        exact add_le_add le_rfl (by exact_mod_cast (r.buckets_le h _).trans (r.width_range i).2)
      _≤_:=by
        apply (add_le_add (mul_le_mul_of_nonneg_left ih gn) le_rfl).trans
        rw [mul_add]
        apply (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right gu (by have:=r.t_pos;have:=r.u_pos;positivity))
            (mul_le_of_le_one_left (by positivity) gl)) le_rfl).trans_eq
        rw [pow_succ,Nat.cast_succ]
        ring
set_option maxRecDepth 4096 in
lemma load_bound:r.capacity p.e.d≤p.e.s^80000*r.I:=by
  have h:=(mul_le_mul_of_nonneg_right r.bypass_rule' (pow_pos (div_pos r.t_pos r.u_pos) _).le).trans r.reserve
  have a0:=p.A_pos'
  have e1:2*(p.A:ℝ)≤p.L:=by
    rw [p.cast_A]
    exact (p.powPay (b:=501) (by norm_num) (by decide)).trans (p.NpowL (by decide))
  have e2:8*(p.e.d:ℝ)*p.A≤p.L:=by
    rw [p.cast_A,p.cast_d,mul_assoc,←pow_add]
    exact (p.powPay (b:=701) (by norm_num) (by decide)).trans (p.NpowL (by decide))
  have pz:=p.s_rule.1
  have e3 (k:ℕ) (hk:0<k):p.L*p.e.s^k≤1:=by
    have a:=p.s_rule_any 1 (by norm_num)
    rw [pow_one] at a
    have a1:=a.trans ((div_le_one p.L_pos).mpr p.L1)
    have b:p.e.s^k≤p.e.s:=by simpa only [pow_one] using pow_le_pow_of_le_one pz.le a1 hk
    rw [mul_comm,←le_div_iff₀ p.L_pos]
    exact b.trans a
  have i0:(0:ℝ)<r.I:=by exact_mod_cast r.I_pos
  suffices haux:∀ a b c:ℕ,a+b=100000→c+a=90000→0<b→0<c → r.capacity p.e.d≤p.e.s^a*r.I by
    exact haux 80000 20000 10000 (by decide) (by decide) (by decide) (by decide)
  intro a b c eab eca hb hc
  have e4:p.L≤p.e.s^a*r.I:=by
    have v:=(div_le_iff₀ (pow_pos pz _)).mp r.I_reserve
    apply le_of_mul_le_mul_right _ (pow_pos pz b)
    rw [mul_right_comm,←pow_add,eab,mul_comm (p.e.s^100000)]
    exact (e3 b hb).trans v
  have a1:=mul_le_mul_of_nonneg_right e1 (pow_pos pz c).le
  have a2:2*(p.A:ℝ)*p.e.s^c≤1:=a1.trans (e3 c hc)
  have a3:=mul_le_mul_of_nonneg_right a2 (mul_pos (pow_pos pz a) i0).le
  have a4:2*((p.A:ℝ)*(p.e.s^90000*r.I))≤p.e.s^a*r.I:=by
    rw [←eca,pow_add]
    linarith only [a3]
  refine (r.capacity_bound p.e.d).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h a0.le,a4,e2,e4]
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Rise
variable {p:Stage} (r:Rise p)
namespace Turn
def mainNext (t:Turn) (digit bit:ℕ) :=
  match t with
  | .take=>2*digit+bit
  | .keep=>digit
  | .emit=>digit/2
def extraNext (t:Turn) (a digit:ℕ) :=
  match t with
  | .take=>a/2
  | .keep=>a
  | .emit=>2*a+digit % 2
def pair (t:Turn) (a digit:ℕ) :=
  (t.mainNext digit (a % 2),t.extraNext a digit)
set_option maxRecDepth 4096 in
lemma pair_inj {t:Turn} {a b x y} (e:t.pair a x=t.pair b y):a=b∧x=y:=by
  cases t <;> simp [pair,mainNext,extraNext] at e <;> omega
set_option maxRecDepth 4096 in
lemma pair_ok {t:Turn} {a depth x m} (ha:a<depth) (hx:x < m) :
    (t.pair a x).1<t.main m∧(t.pair a x).2<t.extra depth:=by
  cases t <;> dsimp [pair,mainNext,extraNext,main,extra] <;> omega
end Turn
def divby (i:ℕ):ℝ:=r.rate*r.width i
def ticket (i s:ℕ) (k:Fin p.K):ℕ:=k.val*r.width i+s
def stamp (i s:ℕ) (k:Fin p.K):ℕ := ⌊r.ticket i s k/r.divby i⌋₊
def digit (i s:ℕ) (k:Fin p.K):ℕ:=r.ticket i s k % r.buckets (r.width i)
def send (i s:ℕ) (k:Fin p.K):Fin r.T:=⟨min (r.stamp i s k) (r.T-1),by
  have:=NeZero.pos r.T
  omega⟩
def live (i:ℕ) (v:ℕ×ℕ):=v.1<r.width i∧v.2<r.depth i
def step (i:ℕ) (v:ℕ×ℕ) (k:Fin p.K):ℕ×ℕ :=
  (r.mode i).pair v.2 (r.digit i v.1 k)
variable {i s t:ℕ} {k l:Fin p.K}
set_option maxRecDepth 4096 in
lemma divby_rule (i):r.divby i=r.rate*r.width i:=rfl
set_option maxRecDepth 4096 in
lemma divby_pos (i:ℕ):0<r.divby i :=
  mul_pos (lt_of_lt_of_le (by norm_num) r.rate_rule.1) (Nat.cast_pos.mpr (NeZero.pos _))
set_option maxRecDepth 4096 in
lemma digit_ok (i s k):r.digit i s k<r.buckets (r.width i) :=
  Nat.mod_lt _ (Nat.cast_pos.mp ((r.divby_pos i).trans_le (r.buckets_range (r.width i)).1))
set_option maxRecDepth 4096 in
lemma step_live {v} (h:r.live i v) (k):r.live (i+1) (r.step i v k):=by
  rw [live,width_succ,depth_succ]
  exact Turn.pair_ok h.2 (r.digit_ok ..)
set_option maxRecDepth 4096 in
lemma send_stamp (hs:s<r.width i) (k) :
    (r.send i s k).val=r.stamp i s k:=by
  have e:r.T*r.divby i=p.K*(r.width i:ℝ):=by
    rw [divby,rate]
    rw [← mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]
  have b:r.stamp i s k<r.T:=by
    rw [stamp,Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) (r.divby_pos i).le),div_lt_iff₀ (r.divby_pos i),e,ticket]
    exact_mod_cast (Nat.add_lt_add_left hs _).trans_le (by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ k.isLt)
  exact min_eq_left (by omega)
set_option maxRecDepth 4096 in
lemma send_mono (i s):Monotone (r.send i s):=by
  intro k l h
  change min (r.stamp i s k) (r.T-1) ≤ min (r.stamp i s l) (r.T-1)
  unfold stamp
  have:r.ticket i s k≤r.ticket i s l :=
    by
      unfold ticket
      have:k.val≤l.val:=h
      gcongr
  have:0≤r.divby i:=(r.divby_pos i).le
  gcongr
set_option maxRecDepth 4096 in
lemma send_range (hs:s<r.width i) (k) :
    (r.send i s k).val*r.divby i≤r.ticket i s k ∧
    r.ticket i s k<((r.send i s k).val+1:ℝ)*r.divby i:=by
  rw [send_stamp _ hs,stamp, ← le_div_iff₀ (r.divby_pos i), ← div_lt_iff₀ (r.divby_pos i)]
  exact ⟨Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (r.divby_pos i).le),Nat.lt_floor_add_one _⟩
set_option maxRecDepth 4096 in
lemma track (hs:s<r.width i) (k) :
    |r.rate*(r.send i s k).val - k.val| ≤ 2:=by
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<r.width i from Nat.cast_pos.mpr (NeZero.pos _))
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (r.width i)), ←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (r.width i))]
  have h:=r.send_range hs k
  have h1:(s:ℝ)<r.width i:=by exact_mod_cast hs
  rw [ticket,divby] at h
  push_cast at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,h1,Nat.cast_nonneg (α:=ℝ) s,mul_le_mul_of_nonneg_right r.rate_rule.2 (Nat.cast_nonneg (r.width i))]
set_option maxRecDepth 4096 in
lemma step_inj {v w} (hv:r.live i v) (hw:r.live i w)
    (send:r.send i v.1 k=r.send i w.1 l)
    (e:r.step i v k=r.step i w l):v=w∧k=l:=by
  obtain ⟨addr,dig⟩:=Turn.pair_inj e
  have eq:r.ticket i v.1 k=r.ticket i w.1 l:=by
    apply Nat.ModEq.eq_of_abs_lt (m:=r.buckets (r.width i)) dig
    have b:r.divby i≤(r.buckets (r.width i):ℝ):=(r.buckets_range _).1
    have f:=r.send_range hv.1 k
    rw [send] at f
    have g:=r.send_range hw.1 l
    apply Int.cast_lt (R:=ℝ) |>.mp
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [f.1,f.2,g.1,g.2,b]
  have a:v.1=w.1:=by
    have:=congrArg (· % r.width i) eq
    simpa [ticket,Nat.mod_eq_of_lt hv.1,Nat.mod_eq_of_lt hw.1] using this
  refine ⟨Prod.ext a addr,Fin.ext ?_⟩
  rw [ticket,ticket,a] at eq
  exact mul_right_cancel₀ (NeZero.ne _) (Nat.add_right_cancel eq)
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Rise
variable {p:Stage} (r:Rise p)
abbrev Pass:=Fin r.bypass
abbrev RID (p:Stage):=Pad p.e.d p.K
abbrev YID:=Pad p.e.d r.T
set_option maxRecDepth 4096 in
def reg (a:r.Pass) (j:RID p):ℕ→ℕ×ℕ
  | 0=>(0,a.val)
  | i+1=>r.step i (reg a j i) (if h:i<p.e.d then j ⟨i,h⟩ else 0)
set_option maxRecDepth 4096 in
def state (a:r.Pass) (j:RID p) (i:ℕ):=(r.reg a j i).1
set_option maxRecDepth 4096 in
def assign (a:r.Pass) (j:RID p):r.YID :=
  fun i=>r.send i (r.state a j i) (j i)
set_option maxRecDepth 4096 in
def advance (i s:ℕ) (k:Fin p.K) (bit:Fin 2) :=
  (r.mode i).mainNext (r.digit i s k) bit.val
set_option maxRecDepth 4096 in
def probe (a:r.Pass) (i:ℕ):Fin 2 :=
  ⟨(r.reg a 0 i).2 % 2,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 4096 in
lemma reg_live (a j i):r.live i (r.reg a j i):=by
  induction i with
  | zero=>simpa [reg,live,depth] using And.intro (NeZero.pos (r.width 0)) a.isLt
  | succ i ih=>rw [reg];exact r.step_live ih _
set_option maxRecDepth 4096 in
lemma reg_succ (a j) (i:Fin p.e.d) :
    r.reg a j (i.val+1)=r.step i (r.reg a j i) (j i):=by
  rw [reg,dite_eq_left i.isLt]
set_option maxRecDepth 4096 in
lemma state_ok (a j i):r.state a j i<r.width i:=(r.reg_live a j i).1
set_option maxRecDepth 4096 in
@[simp] theorem state_zero (a j):r.state a j 0=0:=by simp [state,reg]
set_option maxRecDepth 4096 in
private lemma addr_eq (h:r.rate≤1) (a j i) :
    (r.reg a j i).2=(r.reg a 0 i).2:=by
  induction i with
  | zero=>simp [reg]
  | succ i ih =>
    simp only [reg]
    simp only [step,Turn.pair]
    rw [ih]
    cases e:r.mode i with
    | take=>rfl
    | keep=>rfl
    | emit=>cases r.no_emit h i e
set_option maxRecDepth 4096 in
lemma state_succ (a j) (i:Fin p.e.d) :
    r.state a j (i.val+1)=r.advance i (r.state a j i) (j i) (r.probe a i):=by
  unfold state advance probe
  rw [reg_succ,step,Turn.pair]
  dsimp only
  rcases le_total r.rate 1 with h|h
  · rw [r.addr_eq h]
  · cases e:r.mode i.val with
    | take=>cases r.no_take h i e
    | emit=>rfl
    | keep=>rfl
set_option maxRecDepth 4096 in
lemma advance_ok (i s k b):r.advance i s k b<r.width (i+1):=by
  rw [width_succ,advance]
  have:=r.digit_ok i s k
  have:=b.isLt
  cases r.mode i <;> dsimp [Turn.mainNext,Turn.main] <;> omega
variable {j j':RID p}
set_option maxRecDepth 4096 in
lemma state_prefix (a:r.Pass) {i:ℕ} (h:i≤p.e.d)
    (g:∀ k:Fin p.e.d,k.val < i→j k=j' k) :
    r.state a j i=r.state a j' i:=by
  induction i with
  | zero=>simp
  | succ i ih =>
    let k:Fin p.e.d:=⟨i,h⟩
    change r.state a j (k.val+1)=r.state a j' (k.val+1)
    rw [state_succ,state_succ,g k (Nat.lt_succ_self _)]
    have e:r.state a j k.val=r.state a j' k.val :=
      ih (by omega) (fun l lt=>g l (by omega))
    rw [e]
set_option maxRecDepth 4096 in
lemma assign_mono (a:r.Pass) {i:Fin p.e.d}
    (g:∀ k,k < i→j k=j' k) (le:j i≤j' i) :
    r.assign a j i≤r.assign a j' i:=by
  unfold assign
  rw [r.state_prefix a i.isLt.le g]
  exact r.send_mono _ _ le
set_option maxRecDepth 4096 in
lemma assign_inj {a b:r.Pass} (e:r.assign a j=r.assign b j')
    (g:r.reg a j p.e.d=r.reg b j' p.e.d):a=b∧j=j':=by
  have step (n:ℕ) (le:n≤p.e.d) (e':r.reg a j n=r.reg b j' n) :
      a=b ∧ ∀ i:Fin p.e.d,i.val<n→j i=j' i:=by
    induction n with
    | zero =>
      simp [reg] at e'
      simp [Fin.ext e']
    | succ n ih =>
      let i:Fin p.e.d:=⟨n,le⟩
      change r.reg a j (i.val+1)=r.reg b j' (i.val+1) at e'
      rw [reg_succ,reg_succ] at e'
      obtain ⟨pr,cur⟩:=r.step_inj (r.reg_live ..) (r.reg_live ..) (congrFun e i) e'
      obtain ⟨ab,jj⟩:=ih (by omega) pr
      refine ⟨ab,fun k h => ?_⟩
      rcases (show k.val≤n by omega).eq_or_lt with eq|lt
      · rw [show k=i from Fin.ext eq];exact cur
      · exact jj k lt
  obtain ⟨ab,jj⟩:=step _ le_rfl g
  exact ⟨ab,funext fun i=>jj i i.isLt⟩
abbrev Tail:=Fin (r.width p.e.d)×Fin (r.depth p.e.d)
set_option maxRecDepth 4096 in
def tail (a:r.Pass) (j:RID p):r.Tail :=
  (⟨_,(r.reg_live a j p.e.d).1⟩,⟨_,(r.reg_live a j p.e.d).2⟩)
set_option maxRecDepth 4096 in
lemma tail_inj {a b:r.Pass} (e:r.assign a j=r.assign b j')
    (g:r.tail a j=r.tail b j'):a=b∧j=j' :=
  r.assign_inj e (Prod.ext (congrArg (fun t:r.Tail=>t.1.val) g)
    (congrArg (fun t:r.Tail=>t.2.val) g))
set_option maxRecDepth 4096 in
lemma card_tail:(Fintype.card r.Tail:ℝ)≤p.e.s^80000*r.I:=by
  simpa [Tail,capacity] using r.load_bound
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW
open scoped Classical
namespace Step
variable {p:Stage} (f:Step p)
abbrev Rest:={x // pool f.s f.i x}
set_option maxRecDepth 4096 in
lemma card_rest:Fintype.card f.Rest=f.r.bypass:=by
  change _=f.s.lanes/f.r.I
  rw [← card_lane,f.source.card,Nat.mul_div_cancel _ f.r.I_pos]
set_option maxRecDepth 4096 in
lemma bypass_src:f.r.bypass*f.r.I=f.s.lanes:=by
  rw [←card_lane,f.source.card,f.card_rest]
set_option maxRecDepth 4096 in
lemma bypass_dst:f.r.bypass*(2*f.r.I)=f.t.lanes:=by
  rw [←card_lane,f.target.card,f.card_rest]
instance:NeZero f.r.bypass:=⟨left_ne_zero_of_mul (f.bypass_src ▸ f.s.lanes_pos.ne')⟩
set_option maxRecDepth 4096 in
def number:f.Rest ≃ f.r.Pass:=Fintype.equivFinOfCardEq f.card_rest
set_option maxRecDepth 4096 in
def chart {u m} (h:Cylinder u f.a m (pool f.s f.i)) :
    Lane u ≃ f.r.Pass×Fin m :=
  h.split.trans (f.number.prodCongr (Equiv.refl _))
set_option maxRecDepth 4096 in
def pass (x:Celluloid p):f.r.Pass :=
  if h:pool f.s f.i (f.a.wipe x) then f.number ⟨_,h⟩ else 0
set_option maxRecDepth 4096 in
lemma pass_congr {x y} (h:f.a.wipe x=f.a.wipe y):f.pass x=f.pass y:=by
  unfold pass;simp only [h]
set_option maxRecDepth 4096 in
@[simp] theorem pass_put (k x):f.pass (f.a.put k x)=f.pass x :=
  f.pass_congr (f.a.wipe_put _ _)
variable {u:Board p} {m:ℕ} (h:Cylinder u f.a m (pool f.s f.i))
set_option maxRecDepth 4096 in
@[simp] theorem chart_pass (l:Lane u):(f.chart h l).1=f.pass l.val:=by
  rw [pass,dite_eq_left (((h.valid _).mp l.property).1)]
  rfl
set_option maxRecDepth 4096 in
@[simp] theorem chart_read (l:Lane u):(f.chart h l).2.val=f.a.read l.val:=rfl
set_option maxRecDepth 4096 in
@[simp] theorem pass_chart (v):f.pass (((f.chart h).symm v).val)=v.1:=by
  rw [← f.chart_pass h,Equiv.apply_symm_apply]
set_option maxRecDepth 4096 in
@[simp] theorem read_chart (v):f.a.read (((f.chart h).symm v).val)=v.2.val:=by
  rw [← f.chart_read h,Equiv.apply_symm_apply]
set_option maxRecDepth 4096 in
lemma pass_eq {x y} (hx:On f.s x) (hy:On f.t y) :
    f.pass x=f.pass y↔f.a.wipe x=f.a.wipe y:=by
  rw [pass,pass,dite_eq_left ((f.source.valid _).mp hx).1,dite_eq_left ((f.target.valid _).mp hy).1,
    Equiv.apply_eq_iff_eq,Subtype.mk.injEq]
end Step
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Rise
variable {p:Stage} (r:Rise p)
open Apex Housing
abbrev Design (p:Stage):=Pad p.e.d p.samples
def shift (σ:Design p) (i):=knot p.swing (σ i)
def zmid (σ:Design p) (i:Fin p.e.d) (k:Fin p.K) :=
  shift σ i+knot r.zone k
def ymid (t:Fin r.T):=knot r.field t
def xmid (σ:Design p) (i:Fin p.e.d) (s:ℕ) (k:Fin p.K) :=
  r.zmid σ i k+r.ymid (r.send i s k)
def cz (σ:Design p) (j:RID p) (i:Fin p.e.d):=r.zmid σ i (j i)
def cy (u:r.YID) (i:Fin p.e.d):=r.ymid (u i)
def cx (σ:Design p) (a:r.Pass) (j:RID p) (i:Fin p.e.d) :=
  r.xmid σ i (r.state a j i) (j i)
def Inside (w:ℝ) (c x:Fin p.e.d→ℝ) :=
  ∀ i, |x i - c i| ≤ w/2
def keepX (σ:Design p) (a:r.Pass) (x:Fin p.e.d→ℝ) :=
  ∃ j,Inside r.side (r.cx σ a j) x
def keepZ (σ:Design p) (z:Fin p.e.d→ℝ) :=
  Inside r.zone (shift σ) z
variable {σ:Design p} {a:r.Pass} {j j':RID p} {i:Fin p.e.d} {k l:Fin p.K}
set_option maxRecDepth 4096 in
lemma cx_eq:r.cx σ a j i=r.cz σ j i+r.cy (r.assign a j) i:=rfl
set_option maxRecDepth 4096 in
lemma field_pos:0<r.field :=
  mul_pos (Nat.cast_pos.mpr (NeZero.pos _)) r.span_pos
set_option maxRecDepth 4096 in
lemma swing_pos:0<p.swing:=div_pos p.cut_pos (by norm_num)
set_option maxRecDepth 4096 in
lemma field_le:r.field≤1:=by
  linarith only [r.zone_pos,r.joint_width,p.band_rule.2]
set_option maxRecDepth 4096 in
lemma zone_le:r.zone≤1:=by
  linarith only [r.field_pos,r.joint_width,p.band_rule.2]
set_option maxRecDepth 4096 in
lemma span_K:r.span*p.K≤1:=by
  have a:r.row*p.K≤1:=by rw [row,div_mul_cancel₀ _ p.K_pos.ne'];exact r.zone_le
  linarith only [a,mul_le_mul_of_nonneg_right (show r.span≤r.row by linarith only [r.side_pos,r.row_split]) p.K_pos.le]
set_option maxRecDepth 4096 in
lemma zone_bound (σ:Design p) (i) :
    |shift σ i| + r.zone/2≤r.h/2:=by
  have h : |shift σ i| ≤ p.swing/2:=knot_bound (swing_pos (p:=p)) _
  (simp only [Stage.swing,zone,Stage.band] at *; nlinarith [h,r.h_rule,p.cut_pos])
set_option maxRecDepth 4096 in
lemma zmid_bound (σ i k) : |r.zmid σ i k| + r.row/2≤r.h/2:=by
  rw [row,zmid]
  linarith only [abs_add_le (shift σ i) (knot r.zone k),r.zone_bound σ i,abs_knot_add r.zone_pos k]
set_option maxRecDepth 4096 in
lemma ymid_field (t) : |r.ymid t| + r.span/2≤r.field/2:=by
  rw [← r.field_div]
  exact abs_knot_add r.field_pos _
set_option maxRecDepth 4096 in
lemma ymid_bound (t) : |r.ymid t| + r.span/2≤(1-p.cut)*r.u/2 :=
  (r.ymid_field t).trans (by gcongr;exact r.field_width.2)
set_option maxRecDepth 4096 in
lemma xmid_bound (σ i s k) : |r.xmid σ i s k| + r.side/2≤1/2:=by
  rw [xmid]
  linarith only [r.zmid_bound σ i k,r.ymid_bound (r.send i s k),r.row_split,abs_add_le (r.zmid σ i k) (r.ymid (r.send i s k)),mul_pos p.cut_pos r.u_pos,r.span_pos,show r.h=1-r.u from rfl]
set_option maxRecDepth 4096 in
lemma cz_bound (σ j i) : |r.cz σ j i| + r.row/2≤r.h/2:=r.zmid_bound ..
set_option maxRecDepth 4096 in
lemma cy_bound (u i) : |r.cy u i| + r.span/2≤(1-p.cut)*r.u/2:=r.ymid_bound ..
set_option maxRecDepth 4096 in
lemma cx_bound (σ a j i) : |r.cx σ a j i| + r.side/2≤1/2:=r.xmid_bound ..
set_option maxRecDepth 4096 in
lemma xmid_gap (σ i s) (lt:k<l) :
    r.xmid σ i s k+r.side<r.xmid σ i s l:=by
  have y:r.ymid (r.send i s k)≤r.ymid (r.send i s l) :=
    knot_mono r.field_pos (r.send_mono i s lt.le)
  have z:r.zmid σ i k+r.row≤r.zmid σ i l:=by
    rw [zmid,zmid,add_assoc]
    exact add_le_add le_rfl (knot_gap r.zone_pos lt)
  (simp only [xmid] at *; linarith [y,z,r.row_split,r.span_pos])
set_option maxRecDepth 4096 in
lemma xmid_unique {x:ℝ} {s}
    (h : |x-r.xmid σ i s k| ≤ r.side/2)
    (g : |x-r.xmid σ i s l| ≤ r.side/2):k=l:=by
  rcases lt_trichotomy k l with lt|eq|lt
  · (simp only [abs_le,abs_lt] at *; nlinarith [h,g,r.xmid_gap σ i s lt])
  · exact eq
  · (simp only [abs_le,abs_lt] at *; nlinarith [h,g,r.xmid_gap σ i s lt])
set_option maxRecDepth 4096 in
lemma cx_unique {x}
    (h:Inside r.side (r.cx σ a j) x)
    (g:Inside r.side (r.cx σ a j') x):j=j':=by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine r.xmid_unique (h i) ?_
    rw [r.state_prefix a i.isLt.le ih]
    exact g i
set_option maxRecDepth 4096 in
lemma keepZ_iff {z} :
    r.keepZ σ z ↔ ∃ j,Inside r.row (r.cz σ j) z:=by
  constructor
  · intro h
    choose j hj using fun i=>knot_cover r.zone_pos (NeZero.pos p.K) (h i)
    exact ⟨j,fun i=>by rw [cz,zmid, ← sub_sub];exact hj i⟩
  · rintro ⟨j,h⟩ i
    have a:=h i
    rw [row,cz,zmid,←sub_sub] at a
    rw [abs_le]
    have b:=abs_knot_add r.zone_pos (j i)
    constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,le_abs_self (knot r.zone (j i)),neg_le_abs (knot r.zone (j i)),b]
set_option maxRecDepth 4096 in
lemma ymid_track {s} (hs:s<r.width i) (k) :
    |r.ymid (r.send i s k) - knot r.field k| ≤ 4*(r.field/p.K):=by
  let t:=r.send i s k
  have e:r.ymid (r.send i s k) - knot r.field k =
      ((r.rate*t.val - k.val)+(r.rate-1)/2)*(r.field/p.K):=by
    change knot r.field t - _=_
    have aux {u v:ℕ} (i:Fin u) (j:Fin v) (x:ℝ) :
        knot x i - knot x j=(((v:ℝ)/u*i.val - j.val)+((v:ℝ)/u-1)/2)*(x/v):=by
      have hu:=Nat.zero_lt_of_lt i.isLt
      have hv:=Nat.zero_lt_of_lt j.isLt
      unfold knot
      field_simp
      ring
    exact aux t k _
  rw [e,abs_mul,abs_of_nonneg (div_pos r.field_pos p.K_pos).le]
  apply mul_le_mul_of_nonneg_right _ (div_pos r.field_pos p.K_pos).le
  have : |r.rate*t.val-k.val| ≤ 2:=r.track hs k
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [this,r.rate_rule])
set_option maxRecDepth 4096 in
lemma cx_track (σ a j i) :
    |r.cx σ a j i - shift σ i - knot p.band (j i)| ≤ 1/(p.A:ℝ)^495:=by
  have y:=r.ymid_track (i:=i) (r.state_ok a j i) (j i)
  have d : |knot r.zone (j i)+knot r.field (j i) - knot p.band (j i)| ≤ r.span:=by
    have e:knot r.zone (j i)+knot r.field (j i) - knot p.band (j i)=(r.zone+r.field - p.band)*knot 1 (j i):=by
      unfold knot;ring
    rw [e,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((knot_bound zero_lt_one _).trans (by norm_num))).trans
      (by rw [zone,h,abs_le];constructor <;> linarith only [(abs_le.mp r.field_width.1).1,(abs_le.mp r.field_width.1).2])
  have:r.span+4*(r.field/p.K)≤1/(p.A:ℝ)^495:=by
    have e:r.span+4*(r.field/p.K)≤5/(p.K:ℝ):=by
      have:=p.K_pos
      field_simp
      linarith only [r.span_K,r.field_le]
    refine e.trans ?_
    rw [p.cast_K]
    have:=p.A_pos'
    field_simp
    linarith only [p.A_big,le_self_pow₀ p.A1 (by decide:5≠0)]
  rw [cx,xmid,zmid,abs_le]
  constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,(abs_le.mp y).1,(abs_le.mp y).2,this]
set_option maxRecDepth 4096 in
lemma cx_shift (σ a j i) :
    r.cx σ a j i=shift σ i+(knot r.zone (j i)+r.cy (r.assign a j) i):=by
  rw [r.cx_eq,cz,zmid,add_assoc]
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Rise
variable {p:Stage} (r:Rise p)
open Apex Finset
def ysep (t:Fin r.T):=r.ymid t+r.span/2
set_option maxRecDepth 4096 in
lemma zsep_exists (σ:Design p) (i:Fin p.e.d) (s:ℕ) (t:Fin r.T) :
    ∃ b:ℝ, |b| ≤ 1 ∧ ∀ k:Fin p.K,
      (t<r.send i s k→b≤r.zmid σ i k - r.row/2) ∧
      (¬ t<r.send i s k → r.zmid σ i k+r.row/2≤b):=by
  let M:Finset (Fin p.K):={k | ¬ t<r.send i s k}
  have mem (k):k∈M ↔ ¬ t<r.send i s k:=by simp only [M,mem_filter,mem_univ,true_and]
  have bounds (k):=r.zmid_bound σ i k
  by_cases h:M.Nonempty
  · let m:=M.max' h
    have hm:¬ t<r.send i s m:=(mem m).mp (M.max'_mem h)
    refine ⟨r.zmid σ i m+r.row/2,
      by rw [abs_le];constructor <;> linarith only [r.row_pos,bounds m,r.h_rule.2,le_abs_self (r.zmid σ i m),neg_le_abs (r.zmid σ i m)],fun k=>⟨?_,?_⟩⟩
    · intro pos
      have:m<k:=lt_of_not_ge (fun le=>hm (pos.trans_le (r.send_mono _ _ le)))
      (simp only [zmid,row] at *; linarith [knot_gap (w:=r.zone) r.zone_pos this])
    · intro neg
      have:k ≤ m:=M.le_max' k ((mem k).mpr neg)
      (simp only [zmid] at *; linarith [knot_mono (w:=r.zone) r.zone_pos this])
  · refine ⟨-1,by norm_num,fun k=>⟨fun _ => ?_,fun neg => ?_⟩⟩
    · linarith only [bounds k,r.h_rule.2,neg_le_abs (r.zmid σ i k)]
    · exact (h ⟨k,(mem k).mpr neg⟩).elim
def zsep (σ i s t):=(r.zsep_exists σ i s t).choose
def gap:=p.e.margin*r.span/2
set_option maxRecDepth 4096 in
lemma gap_eq:r.gap=p.e.margin*r.span/2:=rfl
def yTone (u t:Fin r.T) (y:ℝ):=yn (t<u)*(y - r.ysep t)
def zTone (σ:Design p) (i:Fin p.e.d) (s:ℕ) (k:Fin p.K) (t:Fin r.T) (z:ℝ) :=
  yn (t<r.send i s k)*(z - r.zsep σ i s t)
def xTone (σ:Design p) (i:Fin p.e.d) (s:ℕ) (k:Fin p.K) (t:Fin r.T) (x:ℝ) :=
  yn (t<r.send i s k)*(x - (r.ysep t+r.zsep σ i s t))
set_option maxRecDepth 4096 in
lemma xTone_add (σ i s k t y z) :
    r.xTone σ i s k t (y+z)=r.yTone (r.send i s k) t y+r.zTone σ i s k t z:=by
  unfold xTone yTone zTone;ring
variable {σ:Design p} {i:Fin p.e.d} {s:ℕ} {k l:Fin p.K}
  {u v t:Fin r.T} {y z:ℝ}
set_option maxRecDepth 4096 in
lemma zTone_dom (s k t) (h : |z - r.zmid σ i l| ≤ r.row/2) :
    r.zTone σ i s k t z≤r.zTone σ i s l t z:=by
  obtain ⟨a,b⟩:=(r.zsep_exists σ i s t).choose_spec.2 l
  unfold zTone yn zsep
  split_ifs <;> first | exact le_rfl | grind | grind
set_option maxRecDepth 4096 in
lemma zTone_cost (s s' k t) (h : |z - r.zmid σ i l| ≤ r.row/2) :
    r.zTone σ i s k t z≤r.zTone σ i s' l t z+2:=by
  have e:r.zTone σ i s k t z≤yn (t<r.send i s k)*(z-r.zsep σ i s' t)+2:=by
    unfold zTone zsep yn
    split_ifs <;>
      (first | (grind;done) | (norm_num;done))
  apply e.trans
  obtain ⟨a,b⟩:=(r.zsep_exists σ i s' t).choose_spec.2 l
  unfold zTone yn zsep
  split_ifs <;> first | exact le_rfl | grind | grind
set_option maxRecDepth 4096 in
lemma yTone_gap (h : |y-r.ymid v| ≤ (1-p.e.margin)*r.span/2)
    (ne:¬ (t<u↔t<v)) :
    r.yTone u t y+r.gap≤r.yTone v t y:=by
  unfold yTone yn ysep gap
  by_cases p:t<v
  · have:¬ t<u:=by tauto
    rw [ite_eq_left p,ite_eq_right this]
    have e:r.ymid t+r.span≤r.ymid v:=by
      rw [← r.field_div]
      exact knot_gap r.field_pos p
    grind
  · have:t<u:=by tauto
    rw [ite_eq_right p,ite_eq_left this]
    have e:r.ymid v≤r.ymid t:=knot_mono r.field_pos (not_lt.mp p)
    grind
set_option maxRecDepth 4096 in
lemma yTone_dom (u t) (h : |y-r.ymid v| ≤ (1-p.e.margin)*r.span/2) :
    r.yTone u t y≤r.yTone v t y:=by
  by_cases ne:t<u↔t<v
  · unfold yTone
    rw [ne]
  · exact (le_add_of_nonneg_right (by rw [gap,p.margin_rule];have:=p.s_rule.1;have:=r.span_pos;positivity)).trans (r.yTone_gap h ne)
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Rise
variable {p:Stage} (r:Rise p)
open Finset Apex
def volume (i:Fin p.e.d):=(p.e.s^500)^i.val
set_option maxRecDepth 4096 in
lemma volume_pos (i:Fin p.e.d):0<volume i:=pow_pos (pow_pos p.s_rule.1 _) _
set_option maxRecDepth 4096 in
lemma volume_decay {i m:Fin p.e.d} (lt:i < m) :
    volume m≤volume i*p.e.s^500:=by
  unfold volume
  rw [←pow_succ]
  exact pow_le_pow_of_le_one (pow_nonneg p.s_rule.1.le _) (pow_le_one₀ p.s_rule.1.le (by simpa using p.s_rule_any 0 (by norm_num))) lt
abbrev Coord (p:Stage):=Fin p.e.d→ℝ
def yScore (u:r.YID) (y:Coord p) :=
  ∑ i, ∑ t,volume i*r.yTone (u i) t (y i)
def zScore (σ:Design p) (a:r.Pass) (j:RID p) (z:Coord p) :=
  ∑ i, ∑ t,volume i*r.zTone σ i (r.state a j i) (j i) t (z i)
def xScore (σ:Design p) (a:r.Pass) (j:RID p) (x:Coord p) :=
  ∑ i, ∑ t,volume i*r.xTone σ i (r.state a j i) (j i) t (x i)
set_option maxRecDepth 4096 in
lemma xScore_add (σ a j y z) :
    r.xScore σ a j (y+z)=r.yScore (r.assign a j) y+r.zScore σ a j z:=by
  simp [xScore,xTone_add,yScore,zScore,mul_add,sum_add_distrib,assign]
set_option maxRecDepth 4096 in
lemma xScore_cont (σ a j):Continuous (r.xScore σ a j):=by
  unfold xScore xTone
  fun_prop
set_option maxRecDepth 4096 in
lemma yScore_cont (u):Continuous (r.yScore u):=by
  unfold yScore yTone
  fun_prop
set_option maxRecDepth 4096 in
lemma zScore_cont (σ a j):Continuous (r.zScore σ a j):=by
  unfold zScore zTone
  fun_prop
variable {σ:Design p} {a:r.Pass} {j l:RID p} {u v:r.YID} {x y z:Coord p}
set_option maxRecDepth 4096 in
private lemma scoreAux {d T s w L v:ℝ}
    (hd:0<d) (hT:0<T) (hs:0<s) (hv:0<v)
    (hdL:d≤L) (hTL:T≤2*L)
    (hl:6400<L) (hsL:s≤1/L) (hw:1≤400*d*(T*w)) :
    d*(T*(v*s^500*2))<v*(s^100*w/2):=by
  have hL:0<L:=by linarith only [hl]
  have a:4*d*T*s^400<w:=by
    apply lt_of_mul_lt_mul_left _ (show 0≤400*d*T by positivity)
    calc
      _=1600*d^2*T^2*s^400:=by ring
      _≤1600*L^2*(2*L)^2*(1/L)^5:=by
        have le:s^400≤(1/L)^5 :=
          (pow_le_pow_of_le_one hs.le (hsL.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hl]:1≤L) |>.trans (by norm_num))) (by decide:5≤400)).trans
            (pow_le_pow_left₀ hs.le hsL 5)
        gcongr
      _=6400/L:=by field_simp;ring
      _<1:=(div_lt_one hL).mpr hl
      _≤_:=by linarith only [hw]
  have e:=mul_lt_mul_of_pos_left a (show 0<v*s^100 by positivity)
  linarith only [e]
set_option maxRecDepth 4096 in
private lemma scoreSmall {i:Fin p.e.d} :
    (p.e.d:ℝ)*(r.T*(volume i*p.e.s^500*2))<volume i*r.gap:=by
  have ht:(0:ℝ)<r.T:=Nat.cast_pos.mpr (NeZero.pos _)
  have k:(p.K:ℝ)≤p.L:=by
    rw [p.cast_K]
    exact (pow_le_pow_right₀ p.A1 (by decide:500≤10000)).trans p.gap_A
  have td:(p.e.d:ℝ)≤p.L:=by linarith only [p.A_d,p.AK,p.d_posR,k]
  have tt:(r.T:ℝ)≤2*p.L:=by linarith only [(le_div_iff₀ ht).mp r.rate_rule.1,k,ht]
  rw [r.gap_eq,p.margin_rule]
  apply scoreAux p.d_posR ht p.s_rule.1 (volume_pos i) td tt (by linarith only [p.Lbig])
    (by simpa only [pow_one] using p.s_rule_any 1 (by norm_num))
  have a:p.band*r.u≤(2*r.T)*r.span :=
    (div_le_iff₀ r.span_pos).mp (by rw [←r.target_eq];linarith only [r.T_rule.1])
  have b:=(div_le_iff₀ (mul_pos (by norm_num) p.d_posR)).mp r.u_rule.1
  have c:=mul_le_mul_of_nonneg_right p.band_rule.1 r.u_pos.le
  linarith only [b,mul_le_mul_of_nonneg_right (c.trans a) p.d_posR.le]
set_option maxRecDepth 4096 in
lemma zScore_dom {i} (pre:∀ m,m < i→j m=l m)
    (hz:Inside r.row (r.cz σ l) z) :
    r.zScore σ a j z<r.zScore σ a l z+volume i*r.gap:=by
  calc
    _ ≤ ∑ m, ∑ t,(volume m*r.zTone σ m (r.state a l m) (l m) t (z m) +
        volume i*p.e.s^500*2):=by
      refine sum_le_sum fun m _=>sum_le_sum fun t _ => ?_
      rcases le_or_gt m i with le|lt
      · rw [r.state_prefix a m.isLt.le (fun k h=>pre k (lt_of_lt_of_le (show k < m from h) le))]
        exact (mul_le_mul_of_nonneg_left (r.zTone_dom _ _ _ (hz m)) (volume_pos m).le).trans
          (le_add_of_nonneg_right (by have:=volume_pos i;have:=p.s_rule.1;positivity))
      · apply (mul_le_mul_of_nonneg_left (r.zTone_cost _ (r.state a l m) _ _ (hz m))
          (volume_pos m).le).trans
        rw [mul_add]
        gcongr
        exact volume_decay lt
    _<_:=by
      simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,zScore]
      exact add_lt_add_of_le_of_lt le_rfl (r.scoreSmall (i:=i))
set_option maxRecDepth 4096 in
lemma yScore_gap {i} (ne:u i≠v i)
    (hy:Inside ((1-p.e.margin)*r.span) (r.cy v) y) :
    volume i*r.gap≤r.yScore v y - r.yScore u y:=by
  obtain ⟨t,h⟩:∃ t, ¬ (t<u i↔t<v i):=by
    rcases ne.lt_or_gt with l|l
    · exact ⟨_,fun e=>lt_irrefl _ (e.mpr l)⟩
    · exact ⟨_,fun e=>lt_irrefl _ (e.mp l)⟩
  have pos (m t):0≤volume m*(r.yTone (v m) t (y m) - r.yTone (u m) t (y m)) :=
    mul_nonneg (volume_pos m).le (sub_nonneg.mpr (r.yTone_dom _ _ (hy m)))
  simp only [yScore, ←sum_sub_distrib, ←mul_sub]
  apply le_trans _ (single_le_sum (fun m _=>sum_nonneg fun t _=>pos m t) (mem_univ i))
  apply le_trans _ (single_le_sum (fun t _=>pos i t) (mem_univ t))
  exact mul_le_mul_of_nonneg_left (le_sub_comm.mp
    (le_sub_iff_add_le.mpr (r.yTone_gap (hy i) h))) (volume_pos i).le
set_option maxRecDepth 4096 in
lemma select
    (hx:Inside ((1-p.e.margin)*r.side) (r.cx σ a j) x)
    (hy:Inside ((1-p.e.margin)*r.span) (r.cy u) y)
    (hz:Inside r.row (r.cz σ l) z)
    (eq:x=y+z)
    (le:r.yScore u y+r.zScore σ a l z≤r.xScore σ a j x) :
    j=l∧r.assign a j=u:=by
  rw [eq,xScore_add] at le
  have both (i):j i=l i∧r.assign a j i=u i:=by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have E:r.assign a j i=u i:=by
        by_contra ne
        linarith [le,r.zScore_dom (a:=a) (fun m h=>(ih m h).1) hz,r.yScore_gap ne hy]
      refine ⟨?_,E⟩
      have decomp:r.cx σ a j i=r.cz σ j i+r.cy u i:=by
        rw [r.cx_eq,cy,E]
        rfl
      have sum:x i=y i+z i:=congrFun eq i
      have loc : |z i - r.cz σ j i| < r.row/2:=by
        have m:0<p.e.margin:=by rw [p.margin_rule];exact pow_pos p.s_rule.1 _
        rw [abs_lt]
        constructor <;> linarith only [(abs_le.mp (hx i)).1,(abs_le.mp (hx i)).2,(abs_le.mp (hy i)).1,(abs_le.mp (hy i)).2,sum,decomp,r.row_split,mul_pos m r.side_pos,mul_pos m r.span_pos]
      have h:=hz i
      unfold cz zmid row at loc h
      rw [← sub_sub] at loc h
      exact knot_unique loc h
  exact ⟨funext (fun i=>(both i).1),funext (fun i=>(both i).2)⟩
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DirSeries
open PNT Set Filter
open scoped Topology
abbrev PP:=Nat.Primes×ℕ+
namespace PP
variable (q:PP)
abbrev p:=q.1
abbrev k:=q.2.val
lemma k_pos:0<q.k:=q.2.property
def y:ℝ:=q.k*logp q.p
lemma y_pos:0<q.y :=
  mul_pos (by exact_mod_cast q.k_pos) (logp_pos q.p)
end PP
def Abs (c:PP→ℂ) (σ:ℝ):Prop :=
  Summable fun q ↦ ‖c q‖ * Real.exp (-σ*q.y)
variable {c:PP→ℂ} {σ τ:ℝ}
lemma summable_prime (h:1<σ) :
    Summable fun p:Nat.Primes↦Real.exp (-σ*logp p):=by
  refine ((Real.summable_one_div_nat_rpow.mpr h).comp_injective
    (Subtype.val_injective (p:=Nat.Prime))).congr fun p ↦ ?_
  dsimp
  rw [one_div,Real.rpow_def_of_pos (by exact_mod_cast p.property.pos), ← Real.exp_neg]
  congr 1
  (simp only [logp] at *; ring)
lemma summable_geo {a:ℝ} (ha:0<a) (b:ℝ) :
    Summable fun n:ℕ+ ↦ Real.exp (-a*(n.val - b)):=by
  have h:=summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  refine ((h.mul_right (Real.exp (a*b))).comp_injective
    (show Function.Injective (fun n:ℕ+ ↦ n.val) from Subtype.val_injective)).congr fun n ↦ ?_
  dsimp
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring
lemma abs_of_power_bound (b:ℝ) (hs:0<σ) (hb:1<σ*b) (C:ℝ) (hC:0≤C)
    (hc:∀ q,c q≠0→b≤q.k ∧ ‖c q‖ ≤ C):Abs c σ:=by
  have hl:0<Real.log 2:=Real.log_pos (by norm_num)
  refine (((summable_prime hb).mul_of_nonneg
    (summable_geo (mul_pos hs hl) b)
    (fun _↦(Real.exp_pos _).le)
    (fun _↦(Real.exp_pos _).le)).mul_left C).of_nonneg_of_le
      (fun q↦mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun q ↦ ?_
  rw [← Real.exp_add]
  by_cases h:c q=0
  · rw [h,norm_zero,zero_mul]
    positivity
  obtain ⟨hk,hc'⟩:=hc q h
  refine mul_le_mul hc' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC
  have hlp:Real.log 2≤logp q.p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast q.p.property.two_le)
  (simp only [PP.y] at *; field_simp;nlinarith [q.k - b])
lemma abs_of_bound (h:1<σ) (C:ℝ) (hC:0≤C)
    (hc:∀ q, ‖c q‖ ≤ C):Abs c σ :=
  abs_of_power_bound 1 (lt_trans zero_lt_one h) (by rwa [mul_one]) C hC
    (fun q _↦⟨by exact_mod_cast q.k_pos,hc q⟩)
lemma summable_pp (h:1<σ) :
    Summable (fun q:PP↦Real.exp (-σ*q.y)):=by
  simpa only [Abs,norm_one,one_mul] using
    abs_of_bound (c:=fun _↦1) h 1 zero_le_one (by simp)
lemma finite_y_le (x:ℝ):{q:PP | q.y≤x}.Finite:=by
  have hf:=(summable_pp (σ:=2) (by norm_num)).tendsto_cofinite_zero
  refine (mem_cofinite.mp (hf.eventually (gt_mem_nhds (Real.exp_pos (-2*x))))).subset ?_
  intro q (hq:q.y≤x)
  change ¬ Real.exp (-2*q.y)<Real.exp (-2*x)
  rw [Real.exp_lt_exp]
  linarith
def through (x:ℝ):Finset PP:=(finite_y_le x).toFinset
@[simp] lemma mem_through {x:ℝ} {q:PP}:q∈through x↔q.y≤x :=
  Set.Finite.mem_toFinset _
lemma Abs.mono (h:Abs c σ) (hle:σ≤τ):Abs c τ :=
  Summable.of_nonneg_of_le
    (fun _↦mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q↦mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [q.y_pos])) (norm_nonneg _))
    h
def diff (c:PP→ℂ) (q:PP):ℂ:=c q*q.y
lemma Abs.diff (h:Abs c σ) (hlt:σ<τ):Abs (diff c) τ:=by
  refine (Summable.mul_left (τ-σ)⁻¹ h).of_nonneg_of_le
    (fun _↦mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun q ↦ ?_)
  rw [DirSeries.diff,norm_mul,Complex.norm_real,Real.norm_of_nonneg q.y_pos.le]
  have he:=Real.exp_add ((τ-σ)*q.y) (-τ*q.y)
  rw [show (τ-σ)*q.y + -τ*q.y = -σ*q.y by ring] at he
  rw [he]
  rw [le_inv_mul_iff₀ (sub_pos.mpr hlt)]
  (have x:=Real.add_one_le_exp ((τ-σ)*q.y);have u:=mul_nonneg (norm_nonneg (c q)) (Real.exp_pos (-τ*q.y)).le;linarith [mul_le_mul_of_nonneg_left x u])
def term (c:PP→ℂ) (s:ℂ) (q:PP):=c q*Complex.exp (-s*q.y)
def total (c:PP→ℂ) (s:ℂ) := ∑' q,term c s q
variable {s:ℂ}
lemma norm_term (q:PP) : ‖term c s q‖ = ‖c q‖ * Real.exp (-s.re*q.y):=by
  simp [term,Complex.norm_exp]
lemma Abs.sum (h:Abs c s.re):Summable (term c s) :=
  .of_norm (by simp_rw [norm_term];exact h)
lemma Abs.hasSum (h:Abs c s.re):HasSum (term c s) (total c s) :=
  h.sum.hasSum
lemma half_open (x:ℝ):IsOpen {s:ℂ | x<s.re} :=
  isOpen_lt continuous_const Complex.continuous_re
lemma half_conn (x:ℝ):IsPreconnected {s:ℂ | x<s.re} :=
  (convex_halfSpace_gt Complex.reLm.isLinear x).isPreconnected
lemma Abs.hasDerivAt (h:Abs c σ) (hs:σ<s.re) :
    HasDerivAt (total c) (-total (DirSeries.diff c) s) s:=by
  obtain ⟨τ,hτ,hτ'⟩:=exists_between hs
  rw [total, ← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=fun q s↦term c s q)
    (g':=fun q s ↦ -term (DirSeries.diff c) s q)
    (h.diff hτ) (half_open τ) (half_conn τ) ?_ ?_ hτ' (h.mono hs.le).sum hτ'
  · intro q z _
    unfold term DirSeries.diff
    refine (((hasDerivAt_id' z).neg.mul_const (q.y:ℂ)).cexp.const_mul (c q)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  · intro q z (hz:τ<z.re)
    rw [norm_neg,norm_term]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [q.y_pos])) (norm_nonneg _)
end OAI.NumberTheory.RankCircuits.DirSeries
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta.Moments
open Set MeasureTheory Filter
variable {𝕜:Type*} [RCLike 𝕜]
abbrev I:=Icc (0:ℝ) 1
structure Moment (n:ℕ) (f:ℝ→𝕜) (v:𝕜):Prop where
  cont:ContinuousOn (fun x:ℝ↦(x:𝕜)^n*f x) I
  val:((n+2:𝕜)*(n+1))*(∫ x in (0:ℝ)..1,(x:𝕜)^n*f x)=v
namespace Moment
variable {n:ℕ} {f g:ℝ→𝕜} {a b:𝕜}
lemma int (h:Moment n f a):IntervalIntegrable (fun x:ℝ↦(x:𝕜)^n*f x) volume (0:ℝ) 1 :=
  h.cont.intervalIntegrable_of_Icc zero_le_one
lemma add (hf:Moment n f a) (hg:Moment n g b):Moment n (fun x↦f x+g x) (a+b) where
  cont:=by simp only [mul_add];exact hf.cont.add hg.cont
  val:=by
    rw [← hf.val, ← hg.val]
    simp only [mul_add,intervalIntegral.integral_add hf.int hg.int]
lemma sub (hf:Moment n f a) (hg:Moment n g b):Moment n (fun x↦f x - g x) (a-b) where
  cont:=by simp only [mul_sub];exact hf.cont.sub hg.cont
  val:=by simp only [mul_sub,intervalIntegral.integral_sub hf.int hg.int,hf.val,hg.val]
lemma smul (c:𝕜) (hf:Moment n f a):Moment n (fun x↦c*f x) (c*a):=by
  constructor <;> simp only [mul_left_comm _ c]
  · exact continuousOn_const.mul hf.cont
  · rw [intervalIntegral.integral_const_mul,mul_left_comm _ c,hf.val]
lemma div (c:𝕜) (hf:Moment n f a):Moment n (fun x↦f x/c) (a/c):=by
  simpa only [div_eq_inv_mul] using hf.smul c⁻¹
lemma reval (hf:Moment n f a) (e:a=b):Moment n f b:=e ▸ hf
lemma cast {f:ℝ→ℝ} {a:ℝ} (hf:Moment n f a) :
    Moment n (fun x↦(f x:ℂ)) (a:ℂ) where
  cont:=by simpa [Function.comp_def] using (Complex.continuous_ofReal.comp_continuousOn hf.cont)
  val:=by rw [← hf.val];simp [← intervalIntegral.integral_ofReal]
lemma tsum_both {ι:Type*} [Countable ι] {F:ι→ℝ→𝕜} {v:ι→𝕜} {u:ι→ℝ}
    (hm:∀ i,Moment n (F i) (v i)) (hu:Summable u)
    (hb:∀ i, ∀ x∈I, ‖(x:𝕜)^n*F i x‖ ≤ u i) :
    Moment n (fun x ↦ ∑' i,F i x) (∑' i,v i)∧Summable v:=by
  have aeI:∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),x∈I :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx↦Ioc_subset_Icc_self hx
  have hs:HasSum (fun i ↦ ∫ x in (0:ℝ)..1,(x:𝕜)^n*F i x)
      (∫ x in (0:ℝ)..1,(x:𝕜)^n * ∑' i,F i x):=by
    simp only [intervalIntegral.integral_of_le zero_le_one, ← tsum_mul_left]
    refine hasSum_integral_of_dominated_convergence (fun i _↦u i)
      (fun i↦(hm i).int.1.aestronglyMeasurable) (fun i↦aeI.mono fun _ hx↦hb i _ hx)
      (Eventually.of_forall (fun _↦hu)) (integrable_const _) (aeI.mono fun x hx ↦ ?_)
    exact (hu.of_norm_bounded (fun i↦hb i _ hx)).hasSum
  have hv:=(hs.mul_left _).congr_fun fun i↦(hm i).val.symm
  refine ⟨⟨?_,hv.tsum_eq.symm⟩,hv.summable⟩
  simp only [← tsum_mul_left]
  exact continuousOn_tsum (fun i↦(hm i).cont) hu hb
end Moment
private lemma real_unique {f:ℝ→ℝ} (hc:ContinuousOn f I)
    (h:∀ n:ℕ, ∫ x in (0:ℝ)..1,(x^2)^n*f x=0) {x:ℝ} (hx:x∈I) :
    f x=0:=by
  by_contra hn
  let L := ∫ x in (0:ℝ)..1,(f x)^2
  have hp:0<L :=
    intervalIntegral.integral_pos zero_lt_one (hc.pow _) (fun _ _↦sq_nonneg _)
      ⟨_,hx,sq_pos_of_ne_zero hn⟩
  have hi (p:Polynomial ℝ) :
      IntervalIntegrable (fun x↦p.eval (x^2)*f x) volume 0 1 :=
    ((p.continuous.comp (continuous_id'.pow _)).continuousOn.mul hc).intervalIntegrable_of_Icc
      zero_le_one
  have hz (p:Polynomial ℝ) : ∫ x in (0:ℝ)..1,p.eval (x^2)*f x=0:=by
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simp only [Polynomial.eval_add,add_mul,intervalIntegral.integral_add (hi p) (hi q),
        ih,jh,add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial,mul_assoc,intervalIntegral.integral_const_mul,
        h,mul_zero]
  have hsqrt:MapsTo Real.sqrt I I:=by
    rintro y ⟨h0,h1⟩
    exact ⟨Real.sqrt_nonneg _,by simpa using Real.sqrt_le_sqrt h1⟩
  obtain ⟨p,hq⟩:=exists_polynomial_near_of_continuousOn 0 1 _
    (hc.comp Real.continuous_sqrt.continuousOn hsqrt) (√(L/2)) (by positivity)
  have hh:L≤L/2:=calc
    _ ≤ ∫ y in (0:ℝ)..1,2*(p.eval (y^2)*f y)+L/2:=by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hc.pow 2).intervalIntegrable_of_Icc zero_le_one)
        (((hi p).const_mul _).add intervalIntegrable_const) ?_
      rintro y ⟨hy,hy'⟩
      have he:=hq (y^2) ⟨by positivity,by nlinarith⟩
      simp only [Function.comp_apply,Real.sqrt_sq hy] at he
      (have k:=pow_le_pow_left₀ (abs_nonneg _) he.le 2;rw [sq_abs,Real.sq_sqrt (by positivity)] at k;linarith [sq_nonneg (p.eval (y^2))])
    _=_:=by
      rw [intervalIntegral.integral_add ((hi p).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,hz]
      simp
  linarith
lemma moment_unique {f g:ℝ→ℂ}
    (h:∀ n:ℕ, ∃ v,Moment (2*n+2) f v∧Moment (2*n+2) g v)
    {x:ℝ} (hx:x∈Ioc 0 1):f x=g x:=by
  let d (x):=f x - g x
  have hd (n):Moment (2*n+2) d 0:=by
    obtain ⟨v,hf,hg⟩:=h n
    exact (hf.sub hg).reval (sub_self _)
  let e (y:ℝ):=(y:ℂ)^2*d y
  have hc:ContinuousOn e I:=(hd 0).cont
  have hh (L:ℂ →L[ℝ] ℝ):L (e x)=0:=by
    refine real_unique (L.continuous.comp_continuousOn hc) ?_ (Ioc_subset_Icc_self hx)
    intro n
    have he (y:ℝ):(y^2)^n*(L ∘ e) y=L ((y:ℂ)^(2*n+2)*d y):=by
      rw [Function.comp_apply, ← smul_eq_mul, ← map_smul]
      simp [e,pow_add,pow_mul,mul_assoc]
    simp only [he]
    erw [L.intervalIntegral_comp_comm (hd n).int,
      (mul_eq_zero.mp (hd n).val).resolve_left (by norm_cast),map_zero]
  have h0:e x=0:=Complex.ext (hh Complex.reCLM) (hh Complex.imCLM)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.1.ne')))
end OAI.NumberTheory.RankCircuits.Zeta.Moments
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.GScan
open Real Set
lemma exp_pair (x:ℝ):exp x*exp (-x)=1:=by rw [← exp_add];simp
def free (s:ℝ):ℝ:=(s*log s - s)/2
def plane (s h:ℝ):ℝ:=s*h - (exp h)^2/2
def gauge (g s:ℝ):ℝ :=
  sSup (plane s '' Icc (-g) g)
lemma gauge_support {g:ℝ} (hg:0≤g) (s:ℝ) :
    ∃ h, |h| ≤ g∧gauge g s=plane s h ∧
      ∀ k, |k| ≤ g→plane s k≤gauge g s:=by
  obtain ⟨h,hh,hm⟩:=isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -g≤g by linarith))
    (f:=plane s) (by unfold plane;fun_prop)
  have hi:IsGreatest (plane s '' Icc (-g) g) (plane s h) :=
    ⟨⟨h,hh,rfl⟩,by rintro _ ⟨k,hk,rfl⟩;exact hm hk⟩
  unfold gauge
  rw [hi.csSup_eq]
  exact ⟨h,abs_le.mpr hh,rfl,fun _ hk↦hm (abs_le.mp hk)⟩
lemma le_gauge (s:ℝ) {g h:ℝ} (hh : |h| ≤ g) :
    plane s h≤gauge g s :=
  (gauge_support (g:=g) (by (simp only [abs_le,abs_lt] at *; nlinarith )) s).choose_spec.2.2 _ hh
lemma gauge_lip {g:ℝ} (hg:0≤g) (x y:ℝ) :
    |gauge g x - gauge g y| ≤ g * |x-y| := by
  obtain ⟨hx,hx1,hx2,-⟩:=gauge_support hg x
  obtain ⟨hy,hy1,hy2,-⟩:=gauge_support hg y
  (have a:=le_gauge y hx1;have b:=le_gauge x hy1;unfold plane at a b hx2 hy2;have u:=mul_le_mul_of_nonneg_right hx1 (abs_nonneg (x-y));have v:=mul_le_mul_of_nonneg_right hy1 (abs_nonneg (x-y));rw [← abs_mul] at u v;rw [abs_le];constructor <;> linarith [abs_le.mp u,abs_le.mp v])
lemma gauge_lipschitz {g:ℝ} (hg:0≤g):LipschitzWith ⟨g,hg⟩ (gauge g) :=
  LipschitzWith.of_dist_le_mul (gauge_lip hg)
lemma gauge_le_free {g x:ℝ} (hg:0≤g) (hx:0<x) :
    gauge g x≤free x:=by
  obtain ⟨h,-,e,-⟩:=gauge_support hg x
  have han:=add_one_le_exp (2*h - log x)
  rw [exp_sub,exp_log hx,two_mul,exp_add] at han
  (rw [e,plane,free];linarith [(le_div_iff₀ hx).mp han])
lemma free_le_gauge {g x:ℝ} (hg:0≤g) (hx:0<x) :
    free x≤gauge g x+exp (-g)*(1+x^2)/2:=by
  let v:=(x+exp (-g))/(1+x*exp (-g))
  have hv:0<v:=by positivity
  have el:exp (-g)≤v:=by (unfold v;rw [le_div_iff₀ (by positivity:0<1+x*exp (-g))];have h:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg);linarith [mul_le_mul_of_nonneg_left (show exp (-g)^2≤1 by nlinarith [Real.exp_pos (-g)]) hx.le])
  have eh:v≤exp g:=by (unfold v;rw [div_le_iff₀ (by positivity:0<1+x*exp (-g))];linarith [Real.exp_le_exp.mpr (show -g≤g by linarith),congrArg (fun u=>x*u) (exp_pair g)])
  have e : |log v/2| ≤ g:=by
    (simp only [abs_le,abs_lt] at *; constructor <;> linarith [(le_log_iff_exp_le hv).mpr el,(log_le_iff_le_exp hv).mpr eh])
  have ha:=le_gauge x e
  rw [plane,pow_two, ← exp_add,add_halves,exp_log hv] at ha
  have iv:v≤x+exp (-g):=by (unfold v;exact div_le_self (by positivity) (by linarith [mul_nonneg hx.le (Real.exp_pos (-g)).le]))
  have hv':log x - x*exp (-g)≤log v:=by
    rw [log_div (by positivity) (by positivity)]
    linarith only [Real.log_le_log hx (le_add_of_nonneg_right (Real.exp_pos (-g)).le),Real.log_le_sub_one_of_pos (show 0<1+x*exp (-g) by positivity)]
  (simp only [free] at *; nlinarith )
variable {t g:ℝ}
def G (t g:ℝ) (n:ℕ):=t*gauge g (n/t)
lemma G_lip (ht:0<t) (hg:0≤g) {m n:ℕ} (h:m≤n) :
    |G t g m - G t g n| ≤ g*(n - (m:ℝ)):=by
  (unfold G;rw [← mul_sub,abs_mul,abs_of_pos ht];apply (mul_le_mul_of_nonneg_left (gauge_lip hg (m/t) (n/t)) ht.le).trans;rw [← sub_div,abs_div,abs_of_pos ht,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),mul_left_comm,mul_div_cancel₀ _ ht.ne',neg_sub])
lemma G_support (ht:0<t) (hg:0≤g) (m:ℕ) :
    ∃ h, |h| ≤ g∧G t g m=m*h - t*((exp h)^2/2):=by
  obtain ⟨h,hh,e,-⟩:=gauge_support hg (m/t)
  exact ⟨h,hh,by (rw [G,e,plane,mul_sub,← mul_assoc,mul_div_cancel₀ _ ht.ne'])⟩
lemma pow_bound (ht:0<t) (hg:0≤g) (m:ℕ) {r:ℝ} (hr:0≤r)
    (he:r≤exp g) :
    r^m≤exp (G t g m+t*(r^2+exp (-g))/2):=by
  let s:=max r (exp (-g))
  have hs:0<s:=by positivity
  have hl : |log s| ≤ g:=by
    exact abs_le.mpr ⟨(le_log_iff_exp_le hs).mpr (by exact le_max_right _ _),
      (log_le_iff_le_exp hs).mpr (by exact max_le he (Real.exp_le_exp.mpr (by linarith)))⟩
  refine (pow_le_pow_left₀ hr (show r ≤ s by exact le_max_left _ _) _).trans ?_
  nth_rw 1 [← exp_log hs, ← exp_nat_mul]
  apply exp_le_exp.mpr
  have sh:s^2≤r^2+exp (-g):=by (have p:=Real.exp_pos (-g);have e:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg);unfold s;rw [max_def];split <;> nlinarith)
  (have a:=le_gauge (m/t) hl;rw [plane,Real.exp_log hs] at a;have k:= mul_le_mul_of_nonneg_left a ht.le;rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ ht.ne'] at k;unfold G;linarith [mul_le_mul_of_nonneg_left sh ht.le])
end OAI.NumberTheory.RankCircuits.GScan
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
open Polynomial
namespace Build
variable {K:Type} [Field K] [NumberField K] {H:IntermediateField K (L K)}
lemma finiteCover (s:Set (L K)) (hs:s.Finite) :
    ∃ H:IntermediateField K (L K),NumberField H∧Normal ℚ H ∧ ∀ x∈s,x∈H:=by
  let J:=IntermediateField.adjoin K s
  have:=hs.to_subtype
  have hJ:FiniteDimensional K J :=
    IntermediateField.finiteDimensional_adjoin fun x _=>Algebra.IsIntegral.isIntegral x
  have hn:NumberField J:=NumberField.of_module_finite K J
  let U:=J.restrictScalars ℚ
  have hu:FiniteDimensional ℚ U:=by change FiniteDimensional ℚ J;infer_instance
  let N:=IntermediateField.normalClosure ℚ U (L K)
  have hN:=IntermediateField.le_normalClosure U
  let H:IntermediateField K (L K) :=
    N.toSubfield.toIntermediateField (fun x=>hN (J.algebraMap_mem x))
  have hf:FiniteDimensional ℚ H:=by change FiniteDimensional ℚ N;infer_instance
  have:Algebra.IsAlgebraic ℚ (L K):=Algebra.IsAlgebraic.trans ℚ K (L K)
  have:Normal ℚ (L K):=Normal.mk (fun x=>IsAlgClosed.splits _)
  have hnorm:Normal ℚ H:=by change Normal ℚ N;infer_instance
  exact ⟨H,NumberField.mk,hnorm,fun x hx=>hN (IntermediateField.mem_adjoin_of_mem K hx)⟩
def Holds (H:IntermediateField K (L K)) (u:A) :=
  ∀ w∈(pol u).aroots (L K),w∈H
lemma cover_words (ws:List A) (x:L K) :
    ∃ H:IntermediateField K (L K),NumberField H∧Normal ℚ H ∧
      x∈H ∧ ∀ u∈ws,Holds H u:=by
  let U:=fun u=>{w | w∈(pol u).aroots (L K)}
  have ht:∀ u,(U u).Finite:=fun u=>by
    exact (((pol u).aroots (L K)).toFinset.finite_toSet.subset (fun _ h=>Multiset.mem_toFinset.mpr h))
  let s := ⋃ u ∈ {u | u∈ws},U u
  have hs:s.Finite:=ws.finite_toSet.biUnion (fun u _=>ht u)
  obtain ⟨H,hf,hn,hh⟩:=finiteCover (insert x s) (hs.insert x)
  refine ⟨H,hf,hn,hh _ (Set.mem_insert _ _),?_⟩
  exact fun u hu w hw=>hh w (.inr (Set.mem_biUnion hu hw))
lemma list_witness {X Y:Type} (f:X→Y) (l:List Y)
    (hl:∀ y∈l, ∃ x,f x=y):∃ xs:List X,xs.map f=l:=by
  induction l with
  | nil=>exact ⟨[],rfl⟩
  | cons y ys ih =>
    obtain ⟨x,rfl⟩:=hl y List.mem_cons_self
    obtain ⟨xs,rfl⟩:=ih (fun y hy=>hl y (List.mem_cons_of_mem _ hy))
    exact ⟨x::xs,rfl⟩
variable [NumberField H] {β:H} {h:A}
lemma read_eq (u:A):readH β u=aeval (β:L K) (pol u):=via H.val.toRingHom β u
omit [NumberField K] in
lemma read_mem (u:A):readH β u∈H:=(val β u).property
omit [NumberField K] in
lemma read_surj (hb:valid β h) (x:L K) (hx:x∈H):∃ u:A,readH β u=x:=by
  obtain ⟨u,hu⟩:=(show Function.Surjective (val β) from FieldRect.val_onto β hb.2) ⟨x,hx⟩
  exact ⟨u,congrArg H.val hu⟩
lemma table_exists (T:Ops) (hb:valid β h) {u:A} (hu:(pol u).Monic)
    (ht:Holds H u):∃ xs,table T h u xs=true:=by
  obtain ⟨xs,hx⟩:=list_witness (readH β) ((pol u).aroots (L K)).toList
    (fun w hw=>read_surj hb w (ht w (Multiset.mem_toList.mp hw)))
  have hv:T.Models h (readH β):=(T.models β hb).map H.val.toRingHom
  exact ⟨xs,(table_spec hv hu _).mpr (by rw [hx,Multiset.coe_toList])⟩
lemma holds_of_table {T:Ops} (hb:valid β h) {u:A} (hu:(pol u).Monic)
    {xs:List A} (ht:table T h u xs=true):Holds H u:=by
  have hv:T.Models h (readH β):=(T.models β hb).map H.val.toRingHom
  intro w hw
  rw [← (table_spec hv hu _).mp ht,Multiset.mem_coe,List.mem_map] at hw
  obtain ⟨u,_,rfl⟩:=hw
  exact read_mem _
lemma normal_iff (hb:valid β h):Normal ℚ H↔Holds H h:=by
  have:Algebra.IsAlgebraic ℚ (L K):=Algebra.IsAlgebraic.trans ℚ K (L K)
  have:Normal ℚ (L K):=Normal.mk (fun x=>IsAlgClosed.splits _)
  let U:=H.restrictScalars ℚ
  change Normal ℚ U↔_
  rw [IntermediateField.normal_iff_forall_fieldRange_le]
  constructor
  · intro hn w hw
    have he:=(mem_aroots.mp hw).2
    rw [← hb.1] at he
    obtain ⟨σ,rfl⟩:=IntermediateField.exists_algHom_of_splits_of_aeval
      (fun y=>⟨IsIntegral.of_finite ℚ y,IsAlgClosed.splits _⟩) he
    exact hn σ ⟨β,rfl⟩
  intro hr σ x hx
  obtain ⟨y,rfl⟩:=hx
  change σ y∈H
  change (H →ₐ[ℚ] L K) at σ
  change H at y
  have hm:σ β∈H:=by
    apply hr
    rw [mem_aroots,← hb.1,aeval_algHom_apply,minpoly.aeval,map_zero]
    exact ⟨minpoly.ne_zero (IsIntegral.of_finite ℚ β),rfl⟩
  obtain ⟨c,hc⟩:=(show Function.Surjective (val β) from FieldRect.val_onto β hb.2) y
  have he:σ y=readH (⟨σ β,hm⟩:H) c:=by
    rw [← hc,read_eq];exact via σ.toRingHom β c
  exact he.symm ▸ (read_mem (β:=⟨σ β,hm⟩) (H:=H) c)
end Build
end
end PRank
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage
variable {K:Type} [Field K]
namespace Stage
variable {R:Stage K} {x y:R.A} {l:Line} {a b c H:ℝ}
structure Bounded (R:Stage K) (l:Line) (H:ℝ) (x:R.A):Prop where
  lo:R.Slope l (-H) x
  hi:R.Slope (-l) (-H) x
structure Near (R:Stage K) (l:Line) (ε a:ℝ) (x:R.A):Prop where
  lo:R.Slope l (a-ε) x
  hi:R.Slope (-l) (-(a+ε)) x
variable {ε δ:ℝ}
lemma Near.mono (h:R.Near l ε a x) (e:ε≤δ):R.Near l δ a x :=
  ⟨h.lo.lower (by linarith),h.hi.lower (by linarith)⟩
lemma Near.keep (h:R.Near l ε a x) (e:ε<δ) :
    R.Matches (R.box l (a-δ) (a+δ)) x x:=by
  intro p
  rw [box_def,h.lo.high_eq (by linarith),h.hi.high_zero (by linarith),sub_zero]
lemma Near.flip (h:R.Near l ε a x):R.Near (-l) ε (-a) x :=
  ⟨h.hi.lower (by linarith),by rw [neg_neg];exact h.lo.lower (by norm_num)⟩
lemma Near.clip (h:R.Near l ε a x) (hs:R.Slope l b x) (he:0≤ε) :
    R.Near l ε (max a b) x:=by
  rcases le_total b a with e|e
  · rwa [max_eq_left e]
  exact ⟨hs.lower (by grind),h.hi.lower (by grind)⟩
lemma Matches.keep (h:R.Matches (R.box l a b) x y) {m} (e:m.Compatible l)
    (hx:R.Slope m c x):R.Slope m c y:=by
  intro p;rw [h p];exact (hx p).box (mark_safe e) _ _
end Stage
structure Mesh where
  step:ℝ
  rad:ℝ
  pos:0<step
  room:step≤rad
namespace Mesh
variable (m:Mesh)
def n:ℤ := ⌈m.rad/m.step⌉ + 1
def tick (i:ℤ):=i*m.step
lemma tick_mono:Monotone m.tick:=by
  intro _ _ e
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) m.pos.le
lemma tick_add (i:ℤ):m.tick (i+1)=m.tick i+m.step:=by
  (unfold tick;push_cast;ring)
lemma edges :
    m.tick (-m.n) < -m.rad∧m.rad < m.tick m.n∧m.tick m.n≤3*m.rad:=by
  constructor
  · (have h:=(div_le_iff₀ m.pos).mp (Int.le_ceil (m.rad/m.step));unfold tick n;push_cast;linarith [m.pos])
  constructor
  · (have h:=(div_le_iff₀ m.pos).mp (Int.le_ceil (m.rad/m.step));unfold tick n;push_cast;linarith [m.pos])
  (have h:=(lt_div_iff₀ m.pos).mp (show ((⌈m.rad/m.step⌉ : ℤ):ℝ) - 1 < m.rad/m.step by linarith [Int.ceil_lt_add_one (m.rad/m.step)]);unfold tick n;push_cast;linarith [m.pos,m.room])
lemma length : -m.n < m.n:=by
  (by_contra! h;have h₁:=m.tick_mono h;linarith [m.edges.1,m.edges.2.1,m.pos,m.room])
abbrev I := ↥(Finset.Ico (-m.n) m.n)
lemma size:(Fintype.card m.I:ℝ)=m.n - (-m.n:ℤ):=by
  rw [Fintype.card_coe,Int.card_Ico]
  (have v:=Int.toNat_of_nonneg (sub_nonneg.mpr m.length.le);exact_mod_cast v)
lemma short:Fintype.card m.I≤6*(m.rad/m.step):=by
  rw [m.size]
  (have h:=(one_le_div m.pos).mpr m.room;unfold n;push_cast;linarith [Int.ceil_lt_add_one (m.rad/m.step)])
def label (i:m.I):=m.tick i
def right (i:m.I):=m.label i+m.step
lemma bound (i:m.I) : |m.label i| ≤ 3*m.rad:=by
  have h:=Finset.mem_Ico.mp i.property
  (have h1:=m.tick_mono h.1;have h2:=m.tick_mono h.2.le;have h3:=m.edges.2.2;unfold label tick at *; push_cast at *; rw [abs_le];constructor <;> linarith)
lemma order (i:m.I):m.label i ≤ m.right i:=by (simp only [right] at *; linarith [m.pos])
lemma near {R:Stage K} {x y:R.A} {l:Line} {i:m.I}
    (h:R.Matches (R.box l (m.label i) (m.right i)) x y) :
    R.Near l m.step (m.label i) y :=
  ⟨(h.low (m.order i)).lower (by linarith [m.pos]),h.upper (m.order i)⟩
end Mesh
namespace Game
variable (G:Game K) [G.Live] {g:ℝ} {x:G.Signal}
lemma mesh (m:Mesh) (hg:1≤g) (cnt:Fintype.card m.I≤exp g)
    (hx:Integer g x) (l:Line) :
    G.Get g (fun U=>∃ f:m.I→G.Signal,(∑ i,f i)=x ∧
      (∀ i,Integer (65*g) (f i)) ∧
      ∀ w∈U,w.R.Bounded l m.rad (w.e x) →
        ∀ i,w.Box l (m.label i) (m.right i) x (f i)):=by
  rw [m.size] at cnt
  refine (G.bin hg hx l _ m.tick_mono _ _ m.length cnt).map ?_
  rintro U ⟨f,e,_,sm,h⟩
  refine ⟨fun i=>f i,(Finset.sum_attach _ f).trans e,fun i=>sm i, ?_⟩
  intro w hw hb i
  simpa only [m.tick_add,Mesh.right,Mesh.label] using
    h w hw _ (-m.rad) m.edges.1 (by rw [neg_neg];exact m.edges.2.1) hb.lo hb.hi i
end Game
namespace Mesh
lemma cover (m:Mesh) {R:Stage K} {r:ℝ} (hr:0<r)
    {x:R.A} (hx:R.Rate r x) {l:Line}
    (lo:R.Mark l (-m.rad*r) x) (hi:R.Mark (-l) (-m.rad*r) x) :
    ∑ i,R.box l (m.label i) (m.right i) x=x:=by
  simp only [box_def,right,label, ← tick_add]
  refine (Finset.sum_attach _ (fun i=>R.high l (m.tick i) x - R.high l (m.tick (i+1)) x)).trans ?_
  rw [Game.telescope (fun i=>R.high l (m.tick i) x) m.length.le,
      hx.high_eq lo (by (gcongr <;> linarith [m.edges.1])),
      hx.high_zero hi (by nlinarith [m.edges.2.1]),sub_zero]
end Mesh
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.Disk
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Jet Filter
variable {E:Geo} {w:World} {D:Disk E w} {P:Pt}
  {L L':Chart E P} {A B C:ℝ} {f:FF E} {n:ℕ}
structure Price (D:Disk E w) (L:Chart E P) (C:ℝ):Prop where
  mem:P∈D
  nonneg:0≤C
  tail:∀ {A f},D.Holds f A→D.Holds (L.tail f) (A*C)
lemma Price.mono (h:D.Price L B) (u:B≤C):D.Price L C :=
  ⟨h.mem,h.nonneg.trans u,fun hf =>
    (h.tail hf).mono (mul_le_mul_of_nonneg_left u hf.nonneg)⟩
lemma Price.change (h:D.Price L B) (h':D.Holds (L.t/L'.t) C) :
    D.Price L' (B*C):=by
  refine ⟨h.mem,mul_nonneg h.nonneg h'.nonneg, ?_⟩
  intro A f hf
  rw [show L'.tail f=L.tail f*(L.t/L'.t) by rw [← mul_div_assoc,L.tail_eq];rfl,
    ← mul_assoc]
  exact (h.tail hf).mul h'
lemma price_of_shell (hp:P∈D) (hj:∀ Q∈D,Q≠P→L.t.Jump Q 0)
    (hc:0<C) (hl:∀ b,b<C → ∀ᶠ X in D.shell,b≤w.v (L.t.eval X)) :
    D.Price L (w.loss 2/C):=by
  refine ⟨hp,by exact div_nonneg (by rcases w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num) hc.le, ?_⟩
  intro A f hf
  rw [← mul_div_assoc,mul_comm A]
  apply (hf.sub (holds_constant (hf.le hp))).over _ hc hl
  intro Q hq
  rcases eq_or_ne Q P with rfl|hne
  · exact L.tail_reg (hf.reg hp)
  · exact ((hf.reg hq).sub (reg_constant ..)).over (hj Q hq hne)
set_option maxHeartbeats 460000 in
lemma Tiny.price (h:D.Tiny) :
    D.Price (Chart.std E D.center) (E.slack w^13/D.r):=by
  apply Price.mono (price_of_shell (L:=Chart.std E D.center) (C:=D.r/E.slack w^12) D.mem
    (fun _ hq=>param_jump (h.lt hq)) (by exact div_pos D.pos (pow_pos (zero_lt_one.trans_le (E.one_le_slack w)) _)) _) (by rw [div_div_eq_mul_div,pow_succ (E.slack w) 12,mul_comm (w.loss 2)];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (E.slack_basic _).2 (pow_nonneg (zero_lt_one.trans_le (E.one_le_slack w)).le _)) D.pos.le)
  intro b hb
  have hb':b*E.slack w^12<D.r:=by exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le (E.one_le_slack w)) _)).mp hb
  filter_upwards [D.near,D.far hb'] with X hx hx'
  rw [Chart.std_t]
  exact le_of_mul_le_mul_right (hx'.le.trans (param_local (h.lt hx)).2.2)
    (pow_pos (zero_lt_one.trans_le (E.one_le_slack w)) _)
lemma Holds.cauchy (hf:D.Holds f A) (h:D.Price L C) (i:Fin n) :
    w.v (cf i ((L.jet n).get f))≤A*C^i.val:=by
  obtain ⟨i,hi⟩:=i
  induction i generalizing A f with
  | zero =>
    rw [L.get_peel (hf.reg h.mem) n,map_add,cf_con,
      ← pow_one (ind:Jet n ℂ),cf_mul_ind_pow]
    simpa using hf.le h.mem
  | succ i ih =>
    rw [L.get_peel (hf.reg h.mem) n,map_add,cf_con,
      ← pow_one (ind:Jet n ℂ),cf_mul_ind_pow]
    simp only [Nat.succ_ne_zero, ↓reduceIte,zero_add]
    rw [ite_eq_left (by omega),show diff (⟨i+1,hi⟩:Fin n) 1=⟨i,by omega⟩
      from Fin.ext (by simp [diff_val]),pow_succ', ← mul_assoc]
    exact ih (h.tail hf) _
lemma Holds.taylor (hf:D.Holds f A) (h:D.Tiny) (i:Fin n) :
    w.v (cf i ((taylorAt E n D.center).get f))≤A*(E.slack w^13/D.r)^i.val :=
  hf.cauchy h.price i
lemma Holds.moving (hf:D.Holds f A) (h:D.Tiny) (i:Fin n) :
    D.half.Holds (cf i (OAI.NumberTheory.RFS.Jets.moving n f)) (A*(E.slack w^14/D.r)^i.val):=by
  refine ⟨fun hp=>moving_reg i (hf.reg (D.half_sub _ hp)), ?_⟩
  intro P hp
  rw [moving_eval i (hf.reg (D.half_sub _ hp))]
  exact (hf.restrict (D.half_sub' hp)).cauchy ((h.half.recenter P).price.mono
    (by rw [recenter_r,half_r];rw [div_div_eq_mul_div,pow_succ (E.slack w) 13];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (E.slack_basic _).2 (pow_nonneg (zero_lt_one.trans_le (E.one_le_slack w)).le _)) D.pos.le)) i
end OAI.NumberTheory.RFS.Jets.Disk
end
