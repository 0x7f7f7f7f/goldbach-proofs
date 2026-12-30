import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Particle_Ledger
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Zeta_Period
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Sharp_Payload_Residue
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P020
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P026
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P028
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P029
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P030
import Mathlib.Algebra.Module.Submodule.Union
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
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
import Mathlib.Topology.MetricSpace.Contracting
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real
namespace Token
structure Allocation (k:ℕ) (s:Share) where
  n:Trio ℕ
  total:n.total=k
  shrinks j:n j≤0.99*(k:ℝ)
  close j : |(n j:ℝ) - s.val j*k| ≤ 4
  le j:n j≤50*s.val j*(k:ℝ)
private lemma two_large (s:Share) :
    ∃ i j,i≠j∧1/50 ≤ s.val i∧1/50 ≤ s.val j:=by
  have e:=s.property.total
  unfold Trio.total at e
  by_cases h:s.val 0<1/50
  · exact ⟨1,2,by decide,by linarith [s.property.upper 2],by linarith [s.property.upper 1]⟩
  by_cases g:s.val 1<1/50
  · exact ⟨0,2,by decide,by linarith,by linarith [s.property.upper 0]⟩
  exact ⟨0,1,by decide,by linarith,by linarith⟩
private lemma side {n:Trio ℕ} (i:Fin 3):n i≤n.total:=by
  refine three (P:=fun j=>n j≤n.total) ?_ ?_ ?_ i <;> (simp only [Trio.total] at *; linarith )
private lemma sum_total (n:Trio ℕ) : ∑ i,n i=n.total:=by
  rw [Fin.sum_univ_three,add_assoc];rfl
private lemma sides {n:Trio ℕ} {i j} (h:i≠j) :
    n i+n j≤n.total:=by
  rw [← sum_total, ← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
lemma allocate {k:ℕ} (hk:2≤k) (s:Share):Nonempty (Allocation k s):=by
  obtain ⟨i,j,hij,hi,hj⟩:=two_large s
  let f:Trio ℕ:=fun l => ⌊s.val l*(k - 2:ℝ)⌋₊
  have hf l:(f l:ℝ) ≤ s.val l*(k - 2:ℝ) ∧
      s.val l*(k - 2:ℝ)<f l+1:=by
    constructor <;> (first | exact Nat.floor_le (mul_nonneg (s.property.nonneg l) (sub_nonneg.mpr (by exact_mod_cast hk))) | exact Nat.lt_floor_add_one _)
  let r:=k - 1 - f.total
  have hr:1≤r∧r≤3∧f.total+r+1=k:=by
    have e:f.total+2≤k∧k<f.total+5:=by
      constructor <;> (have hs:=s.property.total;unfold Trio.total at hs ⊢; rify;have he:=congrArg (fun x:ℝ=>x*((k:ℝ)-2)) hs;nlinarith [hf 0,hf 1,hf 2])
    unfold r;omega
  let n:Trio ℕ:=fun l =>
    f l+(if l=i then r else 0)+(if l=j then 1 else 0)
  have e:n.total=k:=by
    rw [← sum_total]
    simpa [n,Finset.sum_add_distrib,sum_total] using hr.2.2
  have n0 (l):n l≤k:=e ▸ side l
  refine ⟨n,e,?_,?_,?_⟩
  · have ni:k*(0.01:ℝ)≤n i:=by
      simp [n,hij];(have hr1:(1:ℝ)≤r:=(by exact_mod_cast hr.1);have hk1:(2:ℝ)≤k:=(by exact_mod_cast hk);by_cases hh:(4:ℝ)≤k <;> nlinarith [hf i,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hk1),Nat.cast_nonneg (α:=ℝ) (f i)])
    have nj:k*(0.01:ℝ)≤n j:=by
      simp [n,Ne.symm hij];nlinarith [hf j]
    intro l
    by_cases h:l=i
    · rw [h]
      (have q:=sides (n:=n) hij;rw [e] at q;rify at q;linarith)
    (have q:=sides (n:=n) h;rw [e] at q;rify at q;linarith)
  · intro l
    have h:f l≤n l∧n l≤f l+4:=by
      unfold n;split_ifs <;> omega
    (have h1:=h.1;have h2:=h.2;rify at h1 h2;rw [abs_le];constructor <;> linarith [hf l,s.property.nonneg l,s.property.upper l])
  · intro l
    by_cases a:l=i
    · rw [a];(have q:=n0 i;rify at q;nlinarith [mul_nonneg (sub_nonneg.mpr hi) (Nat.cast_nonneg (α:=ℝ) k)])
    by_cases b:l=j
    · rw [b];(have q:=n0 j;rify at q;nlinarith [mul_nonneg (sub_nonneg.mpr hj) (Nat.cast_nonneg (α:=ℝ) k)])
    simp [n,a,b]
    linarith [hf l,s.property.nonneg l]
def precision (t:ℝ) (k:ℕ):=100*(t+log k)
def radius (t:ℝ) (k:ℕ):=exp (-5*t)/k
def Center (k:ℕ) (a:ℝ) := |a - log k| ≤ 2+10^5/k
lemma Center.root {k L:ℕ} (hk:1≤k) (hle:k≤L) (h:L≤2*k) :
    Center k (log L):=by
  have : |log L - log k| ≤ 2:=by rw [abs_le];constructor <;> (have a:(0:ℝ)<k:=(by positivity);have b:(0:ℝ)<L:=(by exact_mod_cast (show 0<L by omega));have c:=Real.log_le_log a (show (k:ℝ)≤L by exact_mod_cast hle);have d:=Real.log_le_log b (show (L:ℝ)≤2*k by exact_mod_cast h);rw [Real.log_mul (by norm_num) a.ne'] at d;linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])
  (unfold Center;exact this.trans (le_add_of_nonneg_right (by positivity)))
lemma radius_pos (t) {k} (hk:0<k):0<radius t k:=by
  (simp only [radius] at *; positivity)
lemma precision_big {t} (ht:32≤t) {k} (hk:0<k):32≤precision t k:=by
  (unfold precision;linarith [Real.log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk)])
private lemma log_bound {x y d:ℝ} (hx:0<x) (hy:0<y)
    (a:x - y≤d*y) (b:y - x≤d*x) :
    |log x - log y| ≤ d:=by
  have h:=log_le_sub_one_of_pos (div_pos hx hy)
  have g:=log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at h
  rw [log_div hy.ne' hx.ne'] at g
  (have h1:x/y≤d+1:=(div_le_iff₀ hy).mpr (by linarith);have h2:y/x≤d+1:=(div_le_iff₀ hx).mpr (by linarith);rw [abs_le];constructor <;> linarith)
namespace Allocation
variable {k:ℕ} {s:Share} {j:Fin 3} (m:Allocation k s) {t:ℝ}
lemma lt (hk:0<k) (j):m.n j<k:=by (rify at hk ⊢; linarith [m.shrinks j,Nat.cast_nonneg (α:=ℝ) k])
lemma positive (hj:0 < m.n j):0<k:=by (rify at hj ⊢; linarith [m.shrinks j])
lemma share_pos (hj:0 < m.n j):0<s.val j:=by (have q:(0:ℝ) < m.n j:=(by exact_mod_cast hj);by_contra! h;nlinarith [m.le j,mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α:=ℝ) k)])
lemma zero (ht:32≤t) (h:s.val j≤exp (-precision t k)) :
    m.n j=0:=by
  by_contra! ne
  have:0 < m.n j:=by omega
  (have hk:=m.positive this;have hx:(0:ℝ)<k:=(by exact_mod_cast hk);have h1:(1:ℝ) ≤ m.n j:=(by exact_mod_cast this);have h2:exp (-precision t k)*k<(1:ℝ)/50:=(by rw [show exp (-precision t k)*(k:ℝ)=exp (-precision t k)*exp (log (k:ℝ)) by rw [Real.exp_log hx], ← Real.exp_add, ← neg_neg (-precision t k+log (k:ℝ)),Real.exp_neg,one_div];apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr;have h3:=Real.add_one_le_exp (-(-precision t k+log (k:ℝ)));unfold precision at *; linarith [Real.log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk)]);nlinarith [m.le j,mul_le_mul_of_nonneg_right h hx.le])
lemma center (hj:0 < m.n j) {a} (ha:Center k a) :
    Center (m.n j) (a+log (s.val j)):=by
  have hk:=m.positive hj
  have hs:=m.share_pos hj
  have h : |log (s.val j*k) - log (m.n j)| ≤ 200/(m.n j) :=
    log_bound (by positivity) (by positivity) (by (rw [div_mul_cancel₀ _ (by positivity)];linarith [(abs_le.mp (m.close j)).1]))
      (by (have h1:=(abs_le.mp (m.close j)).2;have h2:=m.le j;have hp:(0:ℝ) < m.n j:=(by exact_mod_cast hj);field_simp;nlinarith [mul_nonneg (show 0≤(s.val j*k - m.n j)+4 by linarith) hp.le]))
  rw [log_mul hs.ne' (by positivity)] at h
  (have h1:(10:ℝ)^5/k+200/(m.n j)≤10^5/(m.n j):=(by field_simp;linarith [m.shrinks j]);unfold Center at *; simp only [abs_le] at *; constructor <;> linarith)
lemma window (ht:32≤t) (hj:0 < m.n j) {a z r q:ℝ}
    (hr:0<r) (h : |log r - (z+a)| ≤ 1.001*radius t k)
    (hq:0<q) (g : |q/r - s.val j| ≤ exp (-precision t k)) :
    |log q - (z+(a+log (s.val j)))| ≤ radius t (m.n j):=by
  have hk:=m.positive hj
  have hs:=m.share_pos hj
  have e:exp (-precision t k)≤(radius t k/1000)*(s.val j/2):=by
    (have hx:(0:ℝ)<k:=(by exact_mod_cast hk);have h1:(1:ℝ) ≤ m.n j:=(by exact_mod_cast hj);have h2:(100000:ℝ)≤exp 2000:=(by rw [show (2000:ℝ)=1000+1000 by norm_num,Real.exp_add];nlinarith [Real.add_one_le_exp 1000]);have h3:exp (-precision t k)*k*k*100000≤exp (-5*t):=(by refine (mul_le_mul_of_nonneg_left h2 (by positivity:(0:ℝ)≤exp (-precision t k)*k*k)).trans ?_;rw [show exp (-precision t k)*(k:ℝ)*k=exp (-precision t k)*exp (log (k:ℝ))*exp (log (k:ℝ)) by rw [Real.exp_log hx], ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,Real.exp_le_exp];unfold precision;linarith [Real.log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk)]);have h4:(1:ℝ)≤50*s.val j*k:=h1.trans (m.le j);unfold radius;field_simp;apply le_of_mul_le_mul_right _ hx;rw [← neg_mul];linarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-5*t)).le])
  have r0:=radius_pos t hk
  have r1:radius t k≤1:=by (unfold radius;apply (div_le_one (by positivity)).mpr;exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by exact_mod_cast hk))
  have hq':s.val j/2≤q/r:=by (have h0:=(abs_le.mp g).1;nlinarith [mul_le_mul_of_nonneg_right r1 hs.le])
  have b : |log (q/r) - log (s.val j)| ≤ radius t k/1000 :=
    log_bound (div_pos hq hr) hs (by (have h0:=(abs_le.mp g).2;nlinarith [mul_pos r0 hs])) (by (have h0:=(abs_le.mp g).1;nlinarith [mul_le_mul_of_nonneg_left hq' r0.le]))
  rw [log_div hq.ne' hr.ne'] at b
  have e':1.002*radius t k≤radius t (m.n j):=by
    (unfold radius;field_simp;nlinarith [m.shrinks j,mul_nonneg (sub_nonneg.mpr (m.shrinks j)) (Real.exp_pos (-5*t)).le,mul_pos (Real.exp_pos (-5*t)) (show (0:ℝ)<k by positivity)])
  (simp only [abs_le] at *; constructor <;> linarith)
end Allocation
end Token
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Encoder
namespace Token
variable {k:ℕ}
def shape (k:ℕ):ℝ:=k - 0.5 * √(k:ℝ)
lemma shape_nonneg (k):0 ≤ shape k:=by
  rcases Nat.eq_zero_or_pos k with h|h <;> (unfold shape;first | (subst k;simp) | (have u:(1:ℝ)≤k:=(by exact_mod_cast (show 1≤k by omega));nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k),sq_nonneg (√(k:ℝ)-1)]))
lemma Allocation.gap {s} (m:Allocation k s) (hk:0<k) :
    Trio.total (fun j=>shape (m.n j)) + √(k:ℝ)/1000 ≤ shape k:=by
  have h j:1.003*(m.n j:ℝ) ≤ √(m.n j:ℝ) * √(k:ℝ):=by
    have:1.003 * √(m.n j:ℝ) ≤ √(k:ℝ):=by (apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr;rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)];linarith [m.shrinks j,Nat.cast_nonneg (α:=ℝ) k])
    (have h:=mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg (m.n j:ℝ));rw [← mul_assoc,mul_comm _ (1.003:ℝ),mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at h;exact h)
  have e:=m.total
  dsimp only [Trio.total,shape] at *
  (rify at e;have hs:0 < √(k:ℝ):=(by positivity);apply le_of_mul_le_mul_right _ hs;have he:=congrArg (fun x:ℝ=>x*√(k:ℝ)) e;linarith [h 0,h 1,h 2,Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) k),Nat.cast_nonneg (α:=ℝ) k])
def reserve (C:ℝ):=max (exp (10^6)) (10^40*C)
lemma reserve_big (C):32≤reserve C:=by
  exact le_trans (le_trans (by norm_num) (Real.add_one_le_exp (10^6))) (le_max_left _ _)
def speed (A t:ℝ) (thin:Bool):=if thin then exp (-t) else A*t
def bonus (A t:ℝ) (thin:Bool) (k:ℕ) :=
  if thin then t+(A/100)*t*max 0 (10*t - log k) else 0
def cost (A t:ℝ) (thin:Bool) (k:ℕ) :=
  speed A t thin*shape k - bonus A t thin k
variable {A C t:ℝ}
lemma speed_nonneg (hA:32≤A) (ht:A≤t) (thin):0 ≤ speed A t thin:=by
  unfold speed;split <;> (first | (positivity;done) | (nlinarith;done))
lemma bonus_nonneg (hA:32≤A) (ht:A≤t) (thin k) :
    0≤bonus A t thin k:=by
  unfold bonus;split <;> (have a:0≤A:=(by linarith);have b:0≤t:=(by linarith);first | exact le_rfl | exact add_nonneg b (mul_nonneg (by positivity) (le_max_left ..)))
lemma cost_le (hA:32≤A) (ht:A≤t) (thin k) :
    cost A t thin k≤tokError k A t thin:=by
  unfold cost tokError speed shape bonus
  split <;> (have a:0≤A:=(by linarith);have b:0≤t:=(by linarith);have c:0≤A/100*t*max 0 (10*t-log k):=(mul_nonneg (by positivity) (le_max_left ..));linarith [show 0≤exp (-t) * √(k:ℝ) by positivity,show 0≤A*t*√(k:ℝ) by positivity])
lemma one (hA:1000≤A) (ht:A≤t) (thin:Bool) :
    (if thin then -A*t^2 else 100*t)+1≤cost A t thin 1:=by
  simp only [cost,speed,shape,bonus,Nat.cast_one,log_one,sqrt_one]
  split <;> (first | ((simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith [exp_pos (-t)]);done) | (nlinarith! [exp_pos (-t)];done))
def needed (C A t:ℝ) (thin:Bool) (k:ℕ) :=
  max 0 (bonus A t thin k+10^29*C*precision t k -
    speed A t thin*(√(k:ℝ)/1000))
private lemma slow (hk:1≤k):log k≤4 * √(√(k:ℝ)):=by
  have h:=log_le_sub_one_of_pos (show 0 < √(√(k:ℝ)) by positivity)
  rw [log_sqrt (by positivity),log_sqrt (by positivity)] at h
  linarith
lemma fat (hC:1≤C) (hA:reserve C≤A) (ht:A≤t) (hk:1≤k) :
    needed C A t false k=0:=by
  simp [needed,speed,bonus,precision]
  have h:t+log k≤10*t*√(k:ℝ):=by (have g:(1:ℝ)≤k:=(by exact_mod_cast hk);have u:(1:ℝ) ≤ √(k:ℝ):=(Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using g);have v : √(√(k:ℝ)) ≤ √(k:ℝ):=(by nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (k:ℝ)),sq_nonneg (√(√(k:ℝ))-1)]);have t1:1≤t:=(by linarith [reserve_big C]);linarith [slow hk,mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr u)])
  (have a:=(le_max_right _ _).trans hA;have a₀:0≤t:=(by linarith [reserve_big C]);have c₀:0≤C:=(by linarith);have x:=mul_le_mul_of_nonneg_left h c₀;have y:=mul_le_mul_of_nonneg_right a (show 0≤t * √(k:ℝ) by positivity);linarith [show 0≤C*t*√(k:ℝ) by positivity])
lemma large_k (hC:1≤C) (hA:reserve C≤A) (ht:A≤t) (hk:1≤k)
    (large:10*t≤log k) :
    10^29*C*precision t k≤exp (-t)*(√(k:ℝ)/1000):=by
  have ht':=((reserve_big C).trans hA).trans ht
  have h:precision t k≤1000 * √(√(k:ℝ)):=by (simp only [precision] at *; linarith [slow hk])
  have high:10^40*C≤exp t:=by exact ((le_max_right _ _).trans (hA.trans ht)).trans (by linarith [Real.add_one_le_exp t])
  (have u:exp t*exp t ≤ √(√(k:ℝ)):=(by rw [← Real.exp_add,← Real.le_log_iff_exp_le (by positivity),Real.log_sqrt (by positivity),Real.log_sqrt (by positivity)];linarith);have c₀:0≤C:=(by linarith);have i:=mul_le_mul_of_nonneg_left h (show 0≤C*exp t by positivity);have j:=mul_le_mul_of_nonneg_right high (show 0≤exp t * √(√(k:ℝ)) by positivity);have v:=mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg (√(k:ℝ)));rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)] at v;rw [Real.exp_neg,inv_mul_eq_div];apply (le_div_iff₀ (Real.exp_pos _)).mpr;linarith [Real.sqrt_nonneg (k:ℝ)])
lemma covered (hC:1≤C) (hA:reserve C≤A) (ht:A≤t)
    (hk:1≤k) {j:ℕ} (hj:1≤j) (shrinks:j≤0.99*(k:ℝ)) (thin) :
    needed C A t thin k≤bonus A t thin j:=by
  have ha:=(reserve_big C).trans hA
  have b:=bonus_nonneg ha ht thin j
  cases thin
  · rwa [fat hC hA ht hk]
  refine max_le b ?_
  by_cases large:10*t≤log k
  · have paid:=large_k hC hA ht hk large
    simp only [bonus,speed, ↓reduceIte]
    (rw [max_eq_left (sub_nonpos.mpr large)];have g:0≤A/100*t*max 0 (10*t-log j):=mul_nonneg (by have a:0≤A:=(by linarith);have t0:0≤t:=(by linarith);positivity) (le_max_left ..);linarith)
  have e:log j≤log k - 0.01:=by
    have l:=log_le_sub_one_of_pos (show 0<(j:ℝ)/k by positivity)
    rw [log_div (by positivity) (by positivity)] at l
    linarith [(div_le_iff₀ (show (0:ℝ)<k by positivity)).mpr shrinks]
  have paid:10^29*C*precision t k≤(A/100)*t*0.01:=by
    (unfold precision;have t0:0≤t:=(by linarith);have c₀:0≤C:=(by linarith);have v:=mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hA) t0;linarith [mul_le_mul_of_nonneg_left (le_of_not_ge large) c₀,mul_nonneg c₀ t0])
  simp only [bonus,speed, ↓reduceIte]
  (have a:0≤A:=(by linarith);have t0:=a.trans ht;rw [max_eq_right (show 0≤10*t-log k by linarith),max_eq_right (show 0≤10*t-log j by linarith)];linarith [mul_le_mul_of_nonneg_left e (show 0≤A*t by positivity),show 0≤exp (-t)*(√(k:ℝ)/1000) by positivity])
lemma pay (hC:1≤C) (hA:reserve C≤A) (ht:A≤t)
    (hk:1≤k) {s} (m:Allocation k s) (thin) :
    ∃ a:Trio ℝ, ∃ b:ℝ,
      (∀ j,0≤a j)∧0≤b ∧
      (∀ j,0 < m.n j→cost A t thin (m.n j)≤a j - b) ∧
      a.total - b+10^29*C*precision t k≤cost A t thin k:=by
  have v:=speed_nonneg ((reserve_big C).trans hA) ht thin
  refine ⟨fun j=>speed A t thin*shape (m.n j),needed C A t thin k,
    fun _=>mul_nonneg v (shape_nonneg _),le_max_left .., ?_, ?_⟩
  · intro j hj
    exact sub_le_sub_left (covered hC hA ht hk hj (m.shrinks j) thin) _
  dsimp only [Trio.total]
  (have g:=m.gap hk;unfold Trio.total at g;have q:=mul_le_mul_of_nonneg_left g v;have h:=le_max_right 0 (bonus A t thin k+10^29*C*precision t k - speed A t thin*(√(k:ℝ)/1000));unfold cost needed;linarith)
lemma Center.leaf {a} (h:Center 1 a) (hA:reserve C≤A) :
    1/A≤exp a∧exp a≤A:=by
  have:exp (10^6)≤A:=(le_max_left ..).trans hA
  constructor <;> (simp only [Center,Nat.cast_one,Real.log_one,sub_zero,div_one,abs_le] at h;first | exact (one_div_le_one_div_of_le (Real.exp_pos _) this).trans (by rw [one_div,← Real.exp_neg];exact Real.exp_le_exp.mpr (by linarith)) | exact (Real.exp_le_exp.mpr (by linarith)).trans this)
lemma reserve1000 (C):1000≤reserve C:=by
  exact le_trans (le_trans (by norm_num) (Real.add_one_le_exp (10^6))) (le_max_left _ _)
end Token
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real
namespace Token
variable {t:ℝ} {k:ℕ}
lemma centers (ht:32≤t) (hk:1≤k) :
    ∃ s:Finset ℝ,s.card≤exp (20*(t+log k)) ∧
      (∀ a∈s,Center k a) ∧
      ∀ a,Center k a → ∃ a'∈s, |a' - a| ≤ 0.001*radius t k:=by
  classical
  let d:=0.001*radius t k
  let h:=(2+10^5/k:ℝ)
  let b (i:ℕ):=log k - h+i*d
  have d0:0<d:=by (simp only [d] at *; linarith [radius_pos t hk])
  have h0:0<h:=by positivity
  refine ⟨(Finset.range (⌊2*h/d⌋₊ + 1)).image b, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_range]
    have:h≤10^6:=by (unfold h;have v:=div_le_self (by norm_num:(0:ℝ)≤10^5) (by exact_mod_cast hk:(1:ℝ)≤k);linarith)
    have q:2*h/d≤exp (20*(t+log k))/2:=by (have u:(1:ℝ)≤k:=(by exact_mod_cast hk);have l:=Real.log_nonneg u;have h₁:4*10^9≤exp (20*(t+log k) + -5*t - log k):=(by have a:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤33) (show 33≤exp 32 by linarith [Real.add_one_le_exp 32]) 8;rw [← Real.exp_nat_mul] at a;norm_num at a;exact ((by norm_num:(4:ℝ)*10^9≤1406408618241).trans a).trans (Real.exp_le_exp.mpr (by linarith)));rw [Real.exp_sub,Real.exp_log (zero_lt_one.trans_le u),Real.exp_add] at h₁;have v:=(le_div_iff₀ (zero_lt_one.trans_le u)).mp h₁;have z:=mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α:=ℝ) k);unfold d radius;field_simp;rw [← neg_mul];linarith)
    have:2≤exp (20*(t+log k)):=by linarith [Real.add_one_le_exp (20*(t+log k)),Real.log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk)]
    (push_cast;linarith [Nat.floor_le (show 0≤2*h/d by positivity)])
  · intro a ha
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
    rw [Finset.mem_range] at hi
    change |_ - _| ≤ h
    (have u:(i:ℝ) ≤ ⌊2*h/d⌋₊ := (by exact_mod_cast (Nat.le_of_lt_succ hi));have q:=(le_div_iff₀ d0).mp (u.trans (Nat.floor_le (show 0≤2*h/d by positivity)));unfold b;rw [abs_le];constructor <;> linarith [show 0≤(i:ℝ)*d by positivity])
  · intro a ha
    change |_ - _| ≤ h at ha
    let i := ⌊(a - log k+h)/d⌋₊
    have e:i ≤ ⌊2*h/d⌋₊ := Nat.floor_mono (by exact div_le_div_of_nonneg_right (by linarith [abs_le.mp ha]) d0.le)
    refine ⟨b i,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)), ?_⟩
    change _≤d
    (have a0:=div_nonneg (show 0≤a - log k+h by linarith [abs_le.mp ha]) d0.le;have u:=(le_div_iff₀ d0).mp (Nat.floor_le a0);have v:=(div_lt_iff₀ d0).mp (Nat.lt_floor_add_one ((a-log k+h)/d));unfold b i;rw [abs_le];constructor <;> linarith)
variable {K:Type} [Field K] {G:Game K}
def Through (P:G.Scope→ℕ→ℝ→Prop) (n:ℕ) (U:G.Scope) :=
  ∀ k<n,1≤k → ∀ a,Center k a→P U k a
open Game
lemma share (ht:32≤t)
    (P:G.Scope→ℕ→ℝ→Prop)
    (mono:∀ U V,V ⊆ U → ∀ k a,P U k a→P V k a)
    (step:∀ k,1≤k → ∀ a,Center k a → ∀ U,Through P k U →
      G.Get (precision t k) (fun V=>V ⊆ U →
        ∀ b, |a-b| ≤ 0.001*radius t k→P V k b))
    (n:ℕ) (hn:1≤n) :
    G.Get t (Through P n):=by
  suffices h:G.Win (exp (-t)*(1-1/n)) (Through P n) from
    h.weaken (by (field_simp;linarith [exp_pos (-t)]))
  induction n,hn using Nat.le_induction with
  | base=>exact Win.pure (by simp) (fun _ k h g=>by omega)
  | succ k hk ih =>
    obtain ⟨s,small,c,cover⟩:=centers ht hk
    let g:=10*(t+log k)
    have e:exp (-g)≤exp (-t)/(k*(k+1:ℝ)):=by
      have:(k:ℝ)+1≤2*k:=by (rify at *; linarith )
      (have hp:(0:ℝ)<k:=(by positivity);have hl:=Real.log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk);have q:2≤exp (-t - (-g+log k+log k)):=(by unfold g;apply le_trans _ (Real.add_one_le_exp _);linarith);rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log hp] at q;have u:=(le_div_iff₀ (by positivity)).mp q;apply (le_div_iff₀ (by positivity)).mpr;linarith [mul_le_mul_of_nonneg_left this (show 0≤exp (-g)*k by positivity)])
    refine ih.bind (b:=exp (-g)) ?_ ?_
    · refine (add_le_add le_rfl e).trans (le_of_eq ?_)
      push_cast
      have hk0:0<(k:ℝ):=by positivity
      field_simp
      ring
    intro U h
    refine (Get.batchOn (fun a ha=>step k hk a (c a ha) U h)
      g (by (apply small.trans;apply Real.exp_le_exp.mpr;unfold g precision;linarith [Real.log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk)]))).win.map ?_
    intro V f sub j hj pos b hb
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt|rfl
    · exact mono _ _ sub _ _ (h _ lt pos _ hb)
    · obtain ⟨a,ha,e'⟩:=cover b hb
      exact f a ha sub b e'
end Token
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
variable [NumberField K]
open scoped Topology
lemma beacon (v:Row K) (h W q:ℝ) :
    ∃ (w:ℝ) (u:𝓞 K) (c:K),
      W≤w∧v u=exp (w+h)∧Half c∧c*u=1∧2 ∣ u ∧
      (∀ σ:Arch K,row σ≠v → ‖σ u‖ ≤ exp (w-q)):=by
  obtain ⟨e,he⟩:=NumberField.Units.dirichletUnitTheorem.exists_unit K v
  let x:K:=(e.val:K)
  have ne:x≠0:=fun h=>e.ne_zero (Subtype.ext h)
  have off (σ:Arch K) (hσ:row σ≠v) : ‖σ x‖ < 1 :=
    (log_neg_iff (InfinitePlace.pos_iff.mpr ne)).mp (he (row σ) hσ)
  have high:1≤v x:=by
    by_contra! hh
    refine ne (tiny_zero e.val fun σ => ?_)
    by_cases hσ:row σ=v
    · rw [← hσ] at hh;exact hh
    exact off σ hσ
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (exp (W+h)) (show (1:ℝ)<2 by norm_num)
  let f (n:ℕ):𝓞 K:=2^(k+1)*e.val^n
  have image n (σ:Arch K) : ‖σ (f n)‖ = 2^(k+1) * ‖σ x‖^n:=by
    change ‖σ (2^(k+1)*x^n)‖ = _
    simp [map_ofNat]
  have far:∀ᶠ n in atTop, ∀ σ:Arch K,row σ≠v → ‖σ (f n)‖ ≤ exp (W-q):=by
    refine eventually_all.mpr fun σ=>eventually_all.mpr fun hσ => ?_
    have ht:Tendsto (fun n => ‖σ (f n)‖) atTop (𝓝 0):=by
      simpa [image] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (norm_nonneg _) (off σ hσ)).const_mul ((2:ℝ)^(k+1))
    exact ht.eventually (ge_mem_nhds (exp_pos _))
  obtain ⟨n,hn⟩:=far.exists
  have big:exp (W+h)≤v (f n):=by
    rw [← InfinitePlace.norm_embedding_eq,image,InfinitePlace.norm_embedding_eq]
    exact hk.le.trans ((pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ high)))
  let w:=log (v (f n)) - h
  have hit:v (f n)=exp (w+h):=by
    rw [show w+h=log (v (f n)) by dsimp [w];ring,exp_log ((exp_pos _).trans_le big)]
  rw [hit,exp_le_exp] at big
  let y:K:=e⁻¹.val
  refine ⟨w,f n,2⁻¹^(k+1)*y^n,by linarith,hit,
    (Half.inv_two.pow _).mul ((Half.integral _).pow _), ?_, ?_, ?_⟩
  · have hy:y*x=1:=congrArg (fun u:𝓞 K=>(u:K)) e.inv_val
    change _*(2^(k+1)*x^n)=_
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow,hy,inv_mul_cancel₀ (by norm_num)]
    simp
  · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  · exact fun σ hσ=>(hn σ hσ).trans (exp_le_exp.mpr (by linarith))
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
structure Chips where
  C:Type
  [finite:Fintype C]
  bucket:ℝ→ℂ→C
  close {w x y} (hx : ‖x‖ ≤ exp w) (hy : ‖y‖ ≤ exp w)
    (e:bucket w x=bucket w y) : ‖x-y‖ ≤ exp (w-1)
instance rinste5445473:rankInstanceType (@Chips.finite) := @Chips.finite
lemma has_chips:Nonempty Chips:=by
  classical
  obtain ⟨s, -, hs,hall⟩:=(isCompact_closedBall (0:ℂ) 1).finite_cover_balls
    (show 0<exp (-1)/2 by positivity)
  simp only [Set.subset_def,Metric.mem_closedBall,dist_zero_right,
    Set.mem_iUnion,exists_prop,Metric.mem_ball] at hall
  obtain ⟨c₀,hc₀, -⟩:=hall 0 (by simp)
  have h (w:ℝ) (x:ℂ) :
      ∃ c:s, ‖x‖ ≤ exp w→dist ((exp w)⁻¹•x) c<exp (-1)/2:=by
    by_cases hx : ‖x‖ ≤ exp w
    · obtain ⟨c,h,h'⟩:=hall ((exp w)⁻¹•x) (by
        rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (exp_pos _),mul_one]
        exact hx)
      exact ⟨⟨c,h⟩,fun _=>h'⟩
    · exact ⟨⟨c₀,hc₀⟩,fun h=>False.elim (hx h)⟩
  choose f hf using h
  let:=hs.fintype
  refine ⟨⟨s,f, ?_⟩⟩
  intro w x y hx hy e
  rw [sub_eq_add_neg w,exp_add, ← inv_mul_le_iff₀ (exp_pos _)]
  have hh:=dist_triangle_right ((exp w)⁻¹•x) ((exp w)⁻¹•y) (f w y)
  rw [dist_eq_norm, ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at hh
  apply hh.trans
  have:=hf w x hx
  rw [e] at this
  exact (add_le_add this.le (hf w y hy).le).trans_eq (add_halves _)
def chips:=has_chips.some
def Chip (z:Zoom K):=Bool×Bool×({σ:Arch K // z.active σ}→chips.C)
noncomputable instance [NumberField K] (z:Zoom K):Fintype (Chip z):=by unfold Chip;exact Fintype.ofFinite _
lemma focus_count [NumberField K] (σ:Arch K) :
    Fintype.card (Chip (.focus σ))=4*Fintype.card chips.C:=by
  classical
  rw [← Nat.card_eq_fintype_card]
  simp [Chip,Zoom.active,Nat.card_eq_fintype_card]
  ring
lemma zoom_sub {z:Zoom K} {x y:K}
    (hx:z.integral x) (hy:z.integral y):z.integral (x-y):=by
  cases z with
  | focus=>exact Half.sub hx hy
  | wide =>
    obtain ⟨x',rfl⟩:=hx
    obtain ⟨y',rfl⟩:=hy
    exact ⟨x'-y',rfl⟩
lemma zoom_zero (z:Zoom K) (w:ℝ):z.Bound w 0:=by
  constructor
  · cases z
    · exact ⟨0,rfl⟩
    · exact Half.zero
  · intros
    rw [map_zero,norm_zero]
    exact (exp_pos _).le
lemma peel_one (z:Zoom K) (w:ℝ) (p:K) :
    ∃ (tag:K→Chip z) (c:Chip z→K),
      (∀ i,z.Bound w (c i)) ∧
      ∀ x,z.Bound w x →
        z.Bound (w-1) (x - c (tag x)) ∧
        (x=0∨x=p→x - c (tag x)=0):=by
  classical
  let tag:K→Chip z:=fun x =>
    (decide (x=0),decide (x=p),fun σ=>chips.bucket w (σ.1 x))
  have h i:∃ y,z.Bound w y∧((∃ x,z.Bound w x∧tag x=i)→tag y=i):=by
    by_cases h:∃ x,z.Bound w x∧tag x=i
    · obtain ⟨x,bx,tx⟩:=h
      exact ⟨x,bx,fun _=>tx⟩
    · exact ⟨0,zoom_zero .., fun a=>False.elim (h a)⟩
  choose c hc ht using h
  refine ⟨tag,c,hc, ?_⟩
  intro x hx
  let y:=c (tag x)
  have hy:z.Bound w y:=hc _
  have e:tag x=tag y:=(ht _ ⟨x,hx,rfl⟩).symm
  simp only [tag,Chip,Prod.mk.injEq,decide_eq_decide] at e
  refine ⟨⟨zoom_sub hx.integral hy.integral,fun σ hσ => ?_⟩, ?_⟩
  · rw [map_sub]
    exact chips.close (hx.norm σ hσ) (hy.norm σ hσ) (congrFun e.2.2 ⟨σ,hσ⟩)
  · rw [sub_eq_zero]
    rintro (h|h)
    · exact h.trans (e.1.mp h).symm
    · exact h.trans (e.2.1.mp h).symm
structure Strip (z:Zoom K) (n:ℕ) (w:ℝ) where
  c:Fin n→Chip z→K
  tag:Fin n→K→Chip z
  size i j:z.Bound (w-i.val) (c i j)
namespace Strip
variable {z:Zoom K} {w:ℝ} {n:ℕ}
def error (s:Strip z n w) (x:K):K :=
  x - ∑ i,s.c i (s.tag i x)
lemma peel (z:Zoom K) (w:ℝ) (p:Fin n→K) :
    ∃ s:Strip z n w, ∀ x,z.Bound w x →
      z.Bound (w-n) (s.error x)∧(∀ i,x=p i→s.error x=0):=by
  induction n with
  | zero =>
    let s:Strip z 0 w:=⟨Fin.elim0,Fin.elim0,fun i=>i.elim0⟩
    exact ⟨s,fun x hx=>⟨by simpa [error],fun i=>i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨s,hs⟩:=ih (fun i=>p i.castSucc)
    obtain ⟨t,c,hc,ht⟩:=peel_one z (w-n) (s.error (p (Fin.last n)))
    let s':Strip z (n+1) w :=
      { c:=Fin.lastCases c s.c
        tag:=Fin.lastCases (t ∘ s.error) s.tag
        size:=by
          intro i j
          induction i using Fin.lastCases
          · simpa using hc j
          · simpa using s.size _ j }
    refine ⟨s',fun x hx => ?_⟩
    have:s'.error x=s.error x - c (t (s.error x)):=by
      rw [error,Fin.sum_univ_castSucc, ← sub_sub]
      simp [s',error]
    rw [this,Nat.cast_succ, ← sub_sub]
    obtain ⟨b,e⟩:=hs x hx
    obtain ⟨b',e'⟩:=ht _ b
    refine ⟨b',fun i => ?_⟩
    induction i using Fin.lastCases
    · exact fun h=>e' (.inr (congrArg _ h))
    · exact fun h=>e' (.inl (e _ h))
open scoped Classical in
def bit (s:Strip z n w) (i:Fin n) (j:Chip z) (x:K):ℤ :=
  if j=s.tag i x then 1 else 0
lemma bits (s:Strip z n w) (i j x):s.bit i j x=0∨s.bit i j x=1:=by
  unfold bit
  split <;> simp
lemma repr [NumberField K] (s:Strip z n w) {x:K} (h:s.error x=0) :
    ∑ i, ∑ j,s.c i j*s.bit i j x=x:=by
  classical
  rw [error,sub_eq_zero] at h
  simpa [bit] using h.symm
end Strip
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
lemma geometric (n:ℕ) (b:ℝ) {h:ℝ} (hh:0<h) :
    ∑ i:Fin n,exp (b - i.val/h)≤(1+h)*exp b:=by
  induction n generalizing b with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.sum_empty]
    positivity
  | succ n ih =>
    rw [Fin.sum_univ_succ,Fin.val_zero,Nat.cast_zero,zero_div,sub_zero,add_mul,one_mul]
    refine add_le_add le_rfl (le_trans ?_ ((ih (b-1/h)).trans ?_))
    · exact (Finset.sum_congr rfl fun i _=>by rw [Fin.val_succ,Nat.cast_add,Nat.cast_one];ring_nf).le
    rw [exp_sub, ← mul_div_assoc,div_le_iff₀ (exp_pos _),mul_right_comm h]
    gcongr
    have:=Real.add_one_le_exp (1/h)
    field_simp at this
    linarith
def charge (H:ℝ) (N:ℕ):ℝ :=
  1+(H+1)*(N*(1+(H+1)))
lemma charged {H:ℝ} (hH:0<H) (N):1≤charge H N :=
  le_add_of_nonneg_right (by positivity)
lemma supply [NumberField K] {H:ℝ} (hH:0<H) (z:Zoom K) :
    Digitizes z H (charge H (Fintype.card (Chip z))):=by
  intro w S
  let e:=(Fintype.equivFin S).symm
  let n:=Fintype.card S
  obtain ⟨s,hs⟩:=Strip.peel z w (fun i=>e i)
  let N:=Fintype.card (Chip z)
  let p:ℝ:=N*(1+(H+1))
  let fee (x:Fin n×Chip z):=p+x.1.val/(H+1)
  have total : ∑ x,exp (-fee x)≤1:=by
    simp only [Fintype.sum_prod_type,fee,neg_add, ← sub_eq_add_neg,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (geometric n (-p) (show 0<H+1 by positivity))
      (Nat.cast_nonneg N)).trans
    rw [← mul_assoc,exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p)
  refine ⟨{
    I:=Fin n×Chip z
    bit:=fun x=>s.bit x.1 x.2
    bits:=fun _=>s.bits _ _
    coeff:=fun x=>s.c x.1 x.2
    integral:=fun _=>(s.size ..).integral
    repr := ?_
    cost:=fee
    nonneg:=fun _=>by dsimp [fee,p];positivity
    total:=total
    weighted := ?_ }⟩
  · intro x hx hb
    rw [Fintype.sum_prod_type]
    apply s.repr
    apply (hs x hb).2 (e.symm ⟨x,hx⟩)
    simp
  · intro σ hσ
    apply le_trans _ (mul_le_of_le_one_right (exp_pos _).le total)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    apply (mul_le_mul_of_nonneg_right ((s.size x.1 x.2).norm σ hσ) (exp_pos _).le).trans
    rw [← exp_add, ← exp_add,exp_le_exp]
    change _≤1+(H+1)*p+w + -fee x
    unfold fee
    field_simp
    linarith
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder
open Payload
lemma digitSupply:DigitSupply:=by
  intro H hH
  have hH':0<H:=by linarith
  refine ⟨charge H (4*Fintype.card chips.C),charged hH' _, ?_⟩
  intro K _ _ _ _
  refine ⟨fun σ => ?_,⟨_,charged hH' _,supply hH' .wide⟩⟩
  rw [← focus_count σ]
  exact supply hH' (.focus σ)
end OAI.NumberTheory.RankCircuits.Sharp.Encoder
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def deep (H g:ℝ) (L:ℕ):=H*(g+log L)
def span (A H g:ℝ) (L:ℕ):=100*(A*L*deep H g L)
structure Stage (K:Type) [Field K] [NumberField K] where
  A:ℝ
  hA:1≤A
  C:ℝ
  hC:1000000*A*A≤C
  ϖ:𝓞 K
  B:ℝ
  hB:1≤B
  H:ℝ
  high:1000≤H
  highA:A≤H
  highB:B≤H
  highD:dim K≤H
  highRad:HR.rad K≤H
  highTint:∀ σ:Arch K, ‖σ ϖ‖ ≤ H
  highN:Fintype.card (Chip (.wide (K:=K)))≤H
  soft:Bool
  m:ℕ
  L:ℕ
  a:ℝ
  scale:Scale m L a
  g:ℝ
  hg:C≤g
  W:ℝ
  lo:span A H g L≤W
  hi:W≤2*span A H g L
lemma soak {c x y:ℝ} (h:c≤y-x+1):c*exp x≤exp y:=by
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
  exact h.trans (add_one_le_exp _)
lemma soak_one {c x:ℝ} (h:c≤0-x+1):c*exp x≤1:=by
  simpa using soak h
lemma ln2_up:log 2≤1 :=
  (log_le_iff_le_exp (by norm_num)).mpr (by linarith [add_one_le_exp (1:ℝ)])
lemma ln2_dn:1/2≤log 2:=by
  linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
lemma exp_bits (n:ℕ):exp (n*log 2)=(2:ℝ)^n:=by
  rw [exp_nat_mul,exp_log (by norm_num)]
namespace Stage
variable [NumberField K] (s:Stage K)
def M:=s.A*s.L
def P:=deep s.H s.g s.L
def R:=s.M*s.P
def tokens:=1000*s.H*s.R
lemma largeC:1000000*s.A ≤ s.C :=
  (le_mul_of_one_le_right (by linarith [s.hA]) s.hA).trans s.hC
lemma huge:1000000 ≤ s.g:=by linarith [s.hA,s.largeC,s.hg]
lemma g0:0<s.g:=by linarith [s.huge]
lemma H0:0<s.H:=by linarith [s.high]
lemma C0:0<s.C:=by linarith [s.largeC,s.hA]
lemma A0:0<s.A:=by linarith [s.hA]
lemma a0:0<s.a:=s.scale.freq
lemma lpos:0<s.L:=s.scale.pos.trans_le s.scale.lower
lemma hL:1≤(s.L:ℝ):=by exact_mod_cast s.lpos
lemma mL:(s.m:ℝ) ≤ s.L:=by exact_mod_cast s.scale.lower
lemma log0:0≤log s.L:=log_nonneg s.hL
lemma hM:1 ≤ s.M:=one_le_mul_of_one_le_of_one_le s.hA s.hL
lemma price:s.H*s.g ≤ s.P :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right s.log0) s.H0.le
lemma gP:1000*s.g ≤ s.P :=
  (mul_le_mul_of_nonneg_right s.high s.g0.le).trans s.price
lemma HP:s.H ≤ s.P :=
  (le_mul_of_one_le_right s.H0.le (by linarith [s.huge])).trans s.price
lemma P0:0<s.P:=s.H0.trans_le s.HP
lemma PR:s.P ≤ s.R:=le_mul_of_one_le_left s.P0.le s.hM
lemma HR_le:s.H ≤ s.R:=s.HP.trans s.PR
lemma highR:1000 ≤ s.R:=s.high.trans s.HR_le
lemma R0:0<s.R:=s.P0.trans_le s.PR
lemma wide:100*s.R ≤ s.W:=s.lo
lemma narrow:s.W≤200*s.R :=
  s.hi.trans_eq (by change 2*(100*s.R)=_;ring)
lemma tokens_bound:s.tokens ≤ s.L*exp s.P:=by
  have hh:=s.H0
  have ha:=s.A0
  have hp:=s.P0
  have h₁:4000*s.H≤exp (s.P/4):=by
    apply le_trans _ (add_one_le_exp _)
    have:=(mul_le_mul_of_nonneg_left s.huge hh.le).trans s.price
    linarith
  have h₂:s.A≤exp (s.P/4):=by linarith [s.highA]
  have h₃:s.P/4≤exp (s.P/2):=by linarith [add_one_le_exp (s.P/2)]
  calc
    s.tokens=s.L*((4000*s.H)*s.A*(s.P/4)):=by unfold tokens R M;ring
    _ ≤ s.L*(exp (s.P/4)*exp (s.P/4)*exp (s.P/2)):=by gcongr
    _=_:=by rw [← exp_add, ← exp_add];ring_nf
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def jump (W:ℝ) (j:ℕ):ℝ:=exp (W - j*log 2)/4
def step (W:ℝ) (j:ℕ) (b:Bool) :=
  if b then jump W j else -jump W j
lemma jump_pos (W:ℝ) (j:ℕ):0<jump W j:=by unfold jump;positivity
lemma step_abs (W:ℝ) (j:ℕ) (b:Bool) : |step W j b| = jump W j:=by
  cases b <;> simp [step,abs_of_pos (jump_pos ..)]
lemma step_succ (W:ℝ) (j:ℕ) (b:Bool) :
    step W (j+1) b=step (W-log 2) j b:=by
  have:W - (↑(j+1:ℕ):ℝ)*log 2=W - log 2 - j*log 2:=by push_cast;ring
  unfold step jump
  rw [this]
variable {n:ℕ} {W x:ℝ}
def axis (W:ℝ) (a:Fin n→Bool) :=
  ∑ i,step W i.val (a i)
def Inside (W:ℝ) (a:Fin n→Bool) (x:ℝ):Prop :=
  |x - axis W a| < exp (W - n*log 2)/2
lemma Inside.tail {a:Fin (n+1)→Bool} (h:Inside W a x) :
    Inside (W-log 2) (fun i=>a i.succ) (x - step W 0 (a 0)):=by
  unfold Inside axis at *
  rw [Fin.sum_univ_succ] at h
  rw [Nat.cast_succ,show W - (n+1:ℝ)*log 2=W - log 2 - n*log 2 by ring] at h
  simpa only [Fin.val_zero,Fin.val_succ,step_succ,sub_sub] using h
lemma Inside.small {a:Fin n→Bool} (h:Inside W a x) : |x| < exp W/2:=by
  induction n generalizing W x with
  | zero=>simpa [Inside,axis] using h
  | succ n ih =>
    have ht:=ih h.tail
    rw [exp_sub,exp_log (by norm_num)] at ht
    have he:=step_abs W 0 (a 0)
    simp [jump] at he
    rw [← sub_add_cancel x (step W 0 (a 0))]
    exact (abs_add_le ..).trans_lt (by linarith)
lemma Inside.sign {a:Fin (n+1)→Bool} (h:Inside W a x):a 0=decide (0<x):=by
  have ht:=h.tail.small
  rw [exp_sub,exp_log (by norm_num),abs_lt] at ht
  cases h0:a 0 <;> simp [h0,step,jump] at ht ⊢ <;> linarith
lemma Inside.unique {a b:Fin n→Bool} (ha:Inside W a x) (hb:Inside W b x):a=b:=by
  induction n generalizing W x with
  | zero=>funext i;exact i.elim0
  | succ n ih =>
    have e:=ha.sign.trans hb.sign.symm
    have t:=ha.tail
    rw [e] at t
    funext i
    exact Fin.cases e (fun j=>congrFun (ih t hb.tail) j) i
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def J := ⌈20*s.R⌉₊
lemma Jlo:20*s.R ≤ s.J:=Nat.le_ceil _
lemma Jhi:(s.J:ℝ)≤21*s.R :=
  (Nat.ceil_lt_add_one (show 0≤20*s.R by linarith [s.R0])).le.trans
    (by linarith [s.highR])
def fine:=s.W - s.J*log 2
lemma fine_big:79*s.R ≤ s.fine:=by
  have h:=(mul_le_of_le_one_right (Nat.cast_nonneg s.J) ln2_up).trans s.Jhi
  unfold fine
  linarith [s.wide]
lemma fine_small:s.fine ≤ s.W - 10*s.R:=by
  unfold fine
  have h:=mul_le_mul_of_nonneg_left ln2_dn (Nat.cast_nonneg s.J)
  linarith [s.Jlo]
def loss:=exp (-3*s.g)
def side:=exp (s.fine - s.loss)+2*HR.rad K
def roundErr:=dim K*(s.J*HR.rad K)
lemma err_nonneg:0 ≤ s.roundErr:=by
  have hr:=HR.rad_pos K
  have hd:0<dim K:=by linarith [dim_ge (K:=K)]
  unfold roundErr
  positivity
lemma room:s.roundErr+s.side/2<exp s.fine/2:=by
  have hr:=HR.rad_pos K
  have hh:s.H≤exp s.R :=
    s.HR_le.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have herr:s.roundErr≤exp (23*s.R):=by
    have hj:(s.J:ℝ)≤exp (21*s.R):=by
      linarith [s.Jhi,add_one_le_exp (21*s.R)]
    calc
      s.roundErr≤exp s.R*(exp (21*s.R)*exp s.R) :=
        mul_le_mul (s.highD.trans hh)
          (mul_le_mul hj (s.highRad.trans hh) hr.le (exp_pos _).le) (by positivity) (exp_pos _).le
      _=_:=by rw [← exp_add, ← exp_add];ring_nf
  have hup:s.loss≤1:=exp_le_one_iff.mpr (by linarith [s.g0])
  have hgap:exp (40*s.R)+exp (s.fine - s.loss)≤exp s.fine:=by
    have h:exp (40*s.R) ≤ s.loss*exp (s.fine - s.loss):=by
      change _≤exp (-3*s.g)*_
      rw [← exp_add,exp_le_exp]
      linarith [s.fine_big,s.gP,s.PR,s.highR]
    calc
      _≤(s.loss+1)*exp (s.fine - s.loss):=by linarith
      _≤exp s.loss*_:=mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
      _=_:=by rw [← exp_add];ring_nf
  have h1:5*exp (23*s.R)≤exp (40*s.R):=soak (by linarith [s.highR])
  have h2:5*exp s.R≤exp (40*s.R):=soak (by linarith [s.highR])
  unfold side
  linarith [exp_pos (40*s.R),s.highRad.trans hh]
def alphabet:=HR.ball (K:=K) 0 s.side
lemma abundant:s.alphabet.Nonempty ∧
    dim K*(s.fine - s.loss) - dim K*rdLog K/2≤log s.alphabet.card:=by
  simpa only [alphabet,HR.ball,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,arch_count,dim] using HR.box_lower (K:=K) 0
    (fun _=>s.side) (fun _=>s.fine - s.loss) (fun _=>le_refl _)
instance:Nonempty s.alphabet:=s.abundant.1.to_subtype
lemma little (y:s.alphabet) (σ:Arch K) :
    |har σ y| ≤ s.side/2:=by simpa using HR.mem_ball.mp y.prop σ
open scoped Classical in
def target (τ:Arch K) (i:Fin s.J) (b:Bool) (σ:Arch K) :=
  if τ=σ then step s.W i.val b else 0
def stone (τ:Arch K) (i:Fin s.J) (b:Bool):𝓞 K :=
  HR.approx (s.target τ i b)
abbrev Map:=Arch K→Fin s.J→Bool
def boost (a:s.Map) (y:s.alphabet) :=
  (∑ τ, ∑ i,s.stone τ i (a τ i))+y.val
lemma in_tile (a:s.Map) (y:s.alphabet) (σ:Arch K) :
    Inside s.W (a σ) (har σ (s.boost a y)):=by
  classical
  have ax:axis s.W (a σ) = ∑ τ, ∑ i,s.target τ i (a τ i) σ:=by
    rw [Finset.sum_comm]
    simp [axis,target]
  unfold Inside boost
  rw [map_add,add_sub_right_comm,ax]
  apply (abs_add_le ..).trans_lt
  apply lt_of_le_of_lt _ s.room
  refine add_le_add ?_ (s.little y σ)
  have h:s.roundErr = ∑ _τ:Arch K, ∑ _i:Fin s.J,HR.rad K:=by
    simp [roundErr,arch_count]
  simp only [map_sum, ← Finset.sum_sub_distrib,h]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun τ _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _=>HR.approx_close ..))
lemma boost_cube (a:s.Map) (y:s.alphabet):Cube s.W (s.boost a y) :=
  fun σ=>(s.in_tile a y σ).small.le
lemma boost_inj {a a':s.Map} {y y':s.alphabet} (h:s.boost a y=s.boost a' y') :
    a=a'∧y=y':=by
  have:a=a':=by
    funext σ
    exact (s.in_tile a y σ).unique (by rw [h];exact s.in_tile a' y' σ)
  subst a'
  exact ⟨rfl,Subtype.ext (add_left_cancel h)⟩
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def n := ⌈200*s.R⌉₊
lemma nhi:(s.n:ℝ)≤201*s.R :=
  (Nat.ceil_lt_add_one (show 0≤200*s.R by linarith [s.R0])).le.trans
    (by linarith [s.highR])
def tail:Strip (.wide (K:=K)) s.n s.fine :=
  (Strip.peel _ _ (fun _=>0)).choose
lemma tail_exact (y:s.alphabet):s.tail.error y.val=0:=by
  have hwidth:exp (s.fine - s.n)<1:=by
    apply exp_lt_one_iff.mpr
    have:200*s.R ≤ s.n:=Nat.le_ceil _
    linarith [s.narrow,s.fine_small,s.R0]
  have hy:Zoom.Bound .wide s.fine (y.val:K):=by
    refine ⟨⟨y.val,rfl⟩,fun σ _ => ?_⟩
    apply (norm_le_har (s.little y σ) (s.little y _)).trans
    linarith [s.room,s.err_nonneg,exp_pos s.fine]
  have he:Zoom.Bound .wide (s.fine - s.n) (s.tail.error y.val) :=
    ((Strip.peel _ _ (fun _=>0)).choose_spec _ hy).1
  obtain ⟨z,e⟩:=he.integral
  rw [e] at he ⊢
  exact tiny_zero z (fun σ=>(he.norm σ trivial).trans_lt hwidth)
abbrev Key:=(Arch K×Fin s.J×Bool) ⊕ (Fin s.n×Chip (.wide (K:=K)))
lemma key_count:(Fintype.card s.Key:ℝ) ≤ s.tokens:=by
  have hh:=s.H0
  have hr:=s.R0
  simp [Key,arch_count]
  calc
    _ ≤ s.H*(21*s.R*2)+201*s.R*s.H:=by
      gcongr
      · exact s.highD
      · exact s.Jhi
      · exact s.nhi
      · exact s.highN
    _ ≤ s.tokens:=by unfold tokens;nlinarith [mul_pos hh hr]
def coeff:s.Key→K
  | .inl (τ,i,b)=>s.stone τ i b
  | .inr (i,j)=>s.tail.c i j
def bit (a:s.Map) (y:s.alphabet):s.Key→ℤ
  | .inl (τ,i,b)=>if b=a τ i then 1 else 0
  | .inr (i,j)=>s.tail.bit i j y.val
lemma bits (a y t):s.bit a y t=0∨s.bit a y t=1:=by
  rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
  · rw [bit];split <;> simp
  · exact s.tail.bits ..
lemma coeff_half (t):Half (s.coeff t):=by
  rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
  · exact Half.integral _
  · obtain ⟨x,h⟩:=(s.tail.size i j).integral
    rw [coeff,h]
    exact Half.integral _
lemma repr (a y) : ∑ t,s.coeff t*s.bit a y t=s.boost a y:=by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,coeff,bit,
    s.tail.repr (s.tail_exact y)]
  simp [boost]
open scoped Classical in
def fare (v:Row K):s.Key→ℝ
  | .inl (τ,i,_)=>if row τ=v then i.val/(32*s.M) else s.P
  | .inr _=>s.P
lemma fare_nonneg (v t):0 ≤ s.fare v t:=by
  have hp:=s.P0
  have hm:0<s.M:=by linarith [s.hM]
  rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
  · rw [fare]
    split <;> positivity
  · exact hp.le
lemma fare_le (v t):s.fare v t ≤ s.P:=by
  rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
  · rw [fare]
    split
    · rw [div_le_iff₀ (by linarith [s.hM])]
      calc
        _≤(s.J:ℝ):=by exact_mod_cast i.isLt.le
        _≤32*s.R:=by linarith [s.Jhi,s.R0]
        _=_:=by unfold R;ring
    · exact le_rfl
  · exact le_rfl
lemma posted (v t) (ht:s.fare v t≤100*s.g)
    (a a':s.Map) (y y') (ha:∀ σ,row σ=v→a σ=a' σ) :
    s.bit a y t=s.bit a' y' t:=by
  have h:100*s.g<s.P:=by linarith [s.gP,s.g0]
  rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
  · rw [fare] at ht
    split at ht
    · rename_i e
      rw [bit,bit,ha _ e]
    · exact (h.not_ge ht).elim
  · exact (h.not_ge ht).elim
lemma coeff_small (σ:Arch K) (t) :
    ‖σ (s.coeff t)‖ ≤ exp (s.W - 4*s.M*s.fare (row σ) t):=by
  let q:=s.W - 4*s.M*s.fare (row σ) t
  have hm:0<s.M:=by linarith [s.hM]
  have hq:s.fine≤q:=by
    have h:=mul_le_mul_of_nonneg_left (s.fare_le (row σ) t)
      (show 0≤4*s.M by positivity)
    rw [mul_assoc 4 s.M s.P] at h
    change _≤4*s.R at h
    unfold q
    linarith [s.fine_small,s.R0]
  change _≤exp q
  rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
  · have hr:HR.rad K≤exp q/2:=by
      linarith [s.highRad,s.HR_le,s.fine_big,s.R0,add_one_le_exp q]
    rw [coeff]
    suffices hh:∀ γ,row γ=row σ → |har γ (s.stone τ i b)| ≤ exp q from
      norm_le_har (hh _ rfl) (hh _ (row_star _))
    intro γ hg
    have ht : |s.target τ i b γ| ≤ exp q/4:=by
      rw [target]
      split
      · subst γ
        unfold q
        rw [fare,ite_eq_left hg,step_abs,jump]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [exp_le_exp,sub_le_sub_iff_left]
        calc
          _=i.val*(1/8:ℝ):=by field_simp;ring
          _≤_:=mul_le_mul_of_nonneg_left (by linarith [ln2_dn]) (Nat.cast_nonneg _)
      · rw [abs_zero];positivity
    rw [← sub_add_cancel (har γ (s.stone τ i b)) (s.target τ i b γ)]
    apply (abs_add_le ..).trans
    have step : |har γ (s.stone τ i b) - s.target τ i b γ| ≤ exp q/2 :=
      (HR.approx_close ..).trans hr
    linarith [exp_pos q]
  · rw [coeff]
    apply ((s.tail.size i j).norm σ trivial).trans
    rw [exp_le_exp]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans hq
lemma fares [IsTotallyComplex K] (v:Row K) :
    ∑ t,exp (-(s.fare v t)) ≤ s.L*exp s.g:=by
  classical
  let bonus:s.Key→ℝ
    | .inl (τ,i,_)=>if row τ=v then exp (0 - i.val/(32*s.M)) else 0
    | .inr _=>0
  have bound t:exp (-(s.fare v t))≤exp (-s.P)+bonus t:=by
    rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
    · by_cases e:row τ=v <;> simp [bonus,fare,e,(exp_pos _).le]
    · simp [bonus,fare]
  have bs : ∑ t,bonus t≤4*(1+32*s.M):=by
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,bonus,Finset.sum_const,
      Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,mul_zero]
    rw [add_zero,Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_filter,Finset.sum_const,row_filter,
      nsmul_eq_mul]
    have h:=geometric s.J 0 (show 0<32*s.M by linarith [s.hM])
    rw [exp_zero] at h
    push_cast
    linarith
  apply (Finset.sum_le_sum (fun t _=>bound t)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have tv:Fintype.card s.Key*exp (-s.P)≤(s.L:ℝ):=by
    rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    exact s.key_count.trans s.tokens_bound
  apply (add_le_add tv bs).trans
  calc
    _ ≤ s.L*(5+128*s.A):=by unfold M;linarith [s.hL]
    _≤_:=by
      gcongr
      linarith [s.hg,s.largeC,s.hA,add_one_le_exp s.g]
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
namespace Wharf
open Real
variable (d:Gate.Dial)
lemma bound:0<d.eps∧d.eps≤(d.n:ℝ)⁻¹^100:=by
  exact ⟨d.eps_pos,by
    (have h:=d.n_H.trans ((le_self_pow₀ (show 1≤d.I.H by linarith [d.H_large]) (by decide:(10000:ℕ)≠0)).trans d.H_s);have b:=inv_anti₀ (show (0:ℝ)<d.n by linarith [d.n_large]) h;rw [inv_inv] at b;exact d.eps_s.trans ((pow_le_pow_of_le_one d.s_pos.le (by linarith [d.s_small]) (by decide:(100:ℕ)≤1000000)).trans (pow_le_pow_left₀ d.s_pos.le b _)))⟩
lemma small:d.eps≤1/4:=by (rw [one_div];apply (bound d).2.trans;rw [inv_pow];exact inv_anti₀ (by norm_num) ((show (4:ℝ)≤d.n by linarith [d.n_large]).trans (le_self_pow₀ (show (1:ℝ)≤d.n by linarith [d.n_large]) (by decide))))
lemma beat:(d.N*((d.n:ℝ)*d.N+1))*d.eps≤1:=by
  have u:(d.n:ℝ)*d.N+1≤(d.n:ℝ)^3:=by
    have le:(d.N:ℝ)≤d.n:=by exact (le_self_pow₀ (show (1:ℝ)≤d.N by linarith [d.N_large]) (by decide:(10000:ℕ)≠0)).trans d.N_n
    (have l:=d.n_large;have x:=mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) d.n);nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg (d.n:ℝ))])
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left u (by positivity)) d.eps_pos.le)
  (have hn:=d.n_large;apply (mul_le_mul_of_nonneg_left (bound d).2 (by positivity:0≤(d.N:ℝ)*(d.n:ℝ)^3)).trans;rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul];apply (mul_le_mul_of_nonneg_right ((le_self_pow₀ (show (1:ℝ)≤d.N by linarith [d.N_large]) (by decide:(10000:ℕ)≠0)).trans d.N_n) (by positivity:0≤(d.n:ℝ)^3)).trans;rw [← pow_succ'];exact pow_le_pow_right₀ (show (1:ℝ)≤d.n by linarith [d.n_large]) (by decide))
lemma room:d.N+7+(d.N:ℝ)^2+d.n*(d.N*(d.N*(2*(d.N:ℝ)⁻¹^100))) ≤
    d.n*(d.N:ℝ)⁻¹^10:=by
  have a:d.N+7+(d.N:ℝ)^2≤(d.N:ℝ)^3:=by nlinarith [d.N_large]
  have b:(d.N:ℝ)^3≤d.n*(d.N:ℝ)⁻¹^10/2:=by
    (have hn:=d.N_large;have a:=(pow_le_pow_right₀ (show (1:ℝ)≤d.N by linarith [d.N_large]) (by decide:(14:ℕ)≤10000)).trans d.N_n;have b:=mul_le_mul_of_nonneg_right (show (2:ℝ)≤d.N by linarith [d.N_large]) (show 0≤(d.N:ℝ)^13 by positivity);field_simp;linarith)
  apply (add_le_add (a.trans b)
    (show _≤d.n*(d.N:ℝ)⁻¹^10/2 from ?_)).trans_eq
  · ring
  · (have hx:=d.n_large;have hn:=d.N_large;have h:=le_self_pow₀ (show (1:ℝ)≤d.N by linarith [d.N_large]) (by decide:(88:ℕ)≠0);field_simp;linarith [d.N_large])
lemma wage:100*exp (-((d.N:ℝ)^2)) ≤
    d.eps^2/(1+d.eps^2)*d.eps^101:=by
  have a:200*log d.eps⁻¹≤(d.N:ℝ)^2:=by
    (have h:log d.eps⁻¹≤d.N:=(by rcases le_total (log d.eps⁻¹) 1 with e|e;exact e.trans (show (1:ℝ)≤d.N by linarith [d.N_large]);exact (le_self_pow₀ e (by decide:(10000:ℕ)≠0)).trans d.eps_N);nlinarith [d.N_large])
  have b:exp (-((d.N:ℝ)^2))≤d.eps^200:=by (apply (Real.log_le_log_iff (Real.exp_pos _) (pow_pos d.eps_pos _)).mp;rw [Real.log_exp,Real.log_pow];rw [Real.log_inv] at a;push_cast;linarith)
  (have h:=small d;have p:=d.eps_pos;have u:=pow_le_pow_of_le_one p.le (show d.eps≤1 by linarith) (by decide:(4:ℕ)≤97);have v:=pow_le_pow_left₀ p.le h 4;have w:=pow_le_pow_left₀ p.le h 2;apply (mul_le_mul_of_nonneg_left b (by norm_num:(0:ℝ)≤100)).trans;field_simp;nlinarith [mul_le_mul (u.trans v) w (sq_nonneg _) (by positivity)])
end Wharf
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Classical
variable {K:Amb} {ι κ:Type*}
def castDown (K:Amb) (z:ℂ):K:=if h:z∈K then ⟨z,h⟩ else 0
@[simp] lemma coe_castDown {z:ℂ} (h:z∈K):(castDown K z:ℂ)=z:=by
  simp [castDown,h]
def Copy (A:Matrix ι ι K) (B:Matrix ι ι ℂ):=∀ x y,(A x y:ℂ)=B x y
def copy (K:Amb) (B:Matrix ι ι ℂ):Matrix ι ι K:=B.map (castDown K)
lemma copy_of_mem {B:Matrix ι ι ℂ} (h:∀ x y,B x y∈K) :
    Copy (copy K B) B:=fun x y=>coe_castDown (h x y)
namespace Copy
variable {A A':Matrix ι ι K} {B B':Matrix ι ι ℂ}
lemma unique (h:Copy A B) (h':Copy A' B):A=A' :=
  Matrix.ext fun i j=>Subtype.ext ((h i j).trans (h' i j).symm)
lemma sub (h:Copy A B) (h':Copy A' B'):Copy (A-A') (B-B') :=
  fun i j=>by simp [h i j,h' i j]
lemma scalar (h:Copy A B) {a:K} {b:ℂ} (he:(a:ℂ)=b) :
    Copy (a•A) (b•B) :=
  fun i j=>by simp [he,h i j]
lemma one [DecidableEq ι]:Copy (1:Matrix ι ι K) 1:=by
  intro x y;by_cases h:x=y <;> simp [Matrix.one_apply,h]
lemma restrict (h:Copy A B) (f:κ→ι) :
    Copy (A.submatrix f f) (B.submatrix f f):=fun _ _=>h _ _
lemma map_eq (h:Copy A B):A.map K.val.toRingHom=B:=Matrix.ext h
variable [Fintype ι]
lemma mul (h:Copy A B) (h':Copy A' B'):Copy (A*A') (B*B'):=by
  rw [← h.map_eq, ← h'.map_eq, ← Matrix.map_mul]
  intro _ _;rfl
lemma rank (h:Copy A B):A.rank=B.rank:=by rw [← h.map_eq,rank_map]
lemma unit [DecidableEq ι] (h:Copy A B) (hb:IsUnit B):IsUnit A:=by
  rw [← h.map_eq] at hb
  change IsUnit (K.val.toRingHom.mapMatrix A) at hb
  rwa [Matrix.isUnit_iff_isUnit_det, ← K.val.toRingHom.map_det,isUnit_iff_ne_zero,
    map_ne_zero_iff _ K.val.toRingHom.injective, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det] at hb
end Copy
variable [NumberField K]
lemma extendInfinite (v:Arch K) :
    ∃ e:AutC, ∀ x:K,e x=v x:=by
  obtain ⟨(_|_),h⟩:=place_surjective K (.arch v)
  · rw [place] at h
    exact ⟨_,RingHom.congr_fun (Place.arch.inj h)⟩
  · cases h
lemma extendFinite {p:Nat.Primes} (v:FinEmb K p) :
    ∃ e:ℂ ≃+* Cp p, ∀ x:K,e x=v x:=by
  obtain ⟨(_|_),h⟩:=place_surjective K (.fin ⟨p,v⟩)
  · cases h
  · simp only [place,Place.fin.injEq,Sigma.mk.injEq] at h
    obtain ⟨rfl,h⟩:=h
    exact ⟨_,RingHom.congr_fun (eq_of_heq h)⟩
lemma integral_fin {x:K}
    (h:∀ (p:Nat.Primes) (e:ℂ ≃+* Cp p), ‖e x‖ ≤ 1):IsIntegral ℤ x :=
  integral_of_fin fun p v=>by obtain ⟨e,he⟩:=extendFinite v;rw [← he];exact h p e
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.Divisor
open OAI.NumberTheory.RankCircuits.EC
variable (d:ℕ) [NeZero d]
def fiber (P:Pt):Divisor :=
  ∑ g:Grid d,atom (pr (Z.frac d P.up)+g.val)
lemma fiber_apply (P Q):fiber d P Q=atom P (d•Q):=by
  let R:=pr (Z.frac d P.up)
  have hR:d•R=P:=by rw [show R=pr _ from rfl, ← map_nsmul];simp
  rw [fiber,Finsupp.finsetSum_apply]
  change ∑ g:Grid d,atom (R+g.val) Q=_
  by_cases he:d•Q=P
  · let g:Grid d:=⟨Q - R,mem_grid.mpr (by rw [smul_sub,he,hR,sub_self])⟩
    have h:R+g.val=Q:=add_sub_cancel ..
    rw [Finset.sum_eq_single g,h,atom_self,he,atom_self]
    · intro g' _ ne
      apply atom_ne
      rw [← h]
      exact fun k=>ne (Subtype.ext (add_left_cancel k).symm)
    · simp
  rw [atom_ne he]
  apply Finset.sum_eq_zero
  intro g _
  apply atom_ne
  intro k
  exact he (by rw [k,smul_add,hR,g.val_killed,add_zero])
lemma fiber_nonneg (P):0≤fiber d P:=by
  intro Q;rw [fiber_apply];exact atom_nonneg _ _
@[simp] lemma degree_fiber (P):degree (fiber d P)=(d:ℤ)^2:=by
  simp [fiber,map_sum,Grid.card]
lemma realizes_fiber (E:Geo) (P:Pt) :
    Realizes E ((d:ℤ)^2) (d • -P.up)
      (fun x=>E.T.psi (-P.up) (d•x)) (fiber d P):=by
  obtain ⟨D,h⟩:=Realizes.of_sec (E:=E)
    (((E.T.sec_psi (-P.up)).pull_nat d).adjust (mul_one _) rfl) (by
      obtain ⟨Q,hQ⟩:=exists_ne P
      intro e
      have:=congrFun e (Z.frac d Q.up)
      simp [← sub_eq_add_neg,sub_eq_zero,hQ] at this)
  have he:fiber d P=D:=by
    apply eq_of_degree _ (by rw [degree_fiber,h.deg])
    intro Q
    rw [fiber_apply]
    have hQ:0≤D Q:=h.effective Q
    by_cases he:d•Q=P
    · rw [he,atom_self]
      have:D Q≠0:=fun k =>
        (h.ne_iff Q.up).mpr (by simpa) (by simp [he])
      omega
    rwa [atom_ne he]
  rwa [he]
lemma abel_fiber (E:Geo) (P):abelSum (fiber d P)=d•P:=by
  rw [(realizes_fiber d E P).abel];simp
lemma green_fiber (E:Geo) (w:World) (P) :
    ∃ c:ℝ,0<c ∧ ∀ Q,d•Q≠P →
      green E w (fiber d P) Q=c*E.delta w (d•Q - P):=by
  obtain ⟨a,ha,h⟩:=(realizes_fiber d E P).norm w
  let z := -P.up
  refine ⟨Real.exp (E.logN w (pr z))/a,by positivity, ?_⟩
  intro Q hQ
  rw [div_mul_eq_mul_div,eq_div_iff ha.ne',mul_comm, ← pr_up Q, ← h]
  · have e:E.weight w 1 z (d•Q.up)=E.weight w ((d:ℤ)^2) (d•z) Q.up:=by
      simpa using E.weight_pull w d 1 z Q.up
    rw [← e]
    simpa [z,sub_eq_add_neg] using E.cost_psi w z (d•Q.up)
  · simp [← sub_eq_add_neg,sub_eq_zero,hQ]
end OAI.NumberTheory.RFS.Jets.Divisor
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Real
def Tag {K:Amb} {ι:Type*} (B:Matrix ι ι K) (b:ℝ):Prop :=
  ∃ f:World→ℝ,WFinite f∧(∀ w,0≤f w)∧asum f≤b ∧
    ∀ w i j,w.v (B i j)≤exp (f w)
structure Stamp (E:Geo) where
  w:World
  M:ℝ
  ok:E.slack w≤M
variable {E:Geo}
def postage (E:Geo):Filter (Stamp E) where
  sets:={s | ∃ f:World→ℝ,WFinite f ∧ ∀ x,exp (f x.w)≤x.M→x∈s}
  univ_sets:=⟨_, .zero,fun _ _=>Set.mem_univ _⟩
  sets_of_superset:=by
    rintro s t ⟨f,hf,h⟩ hst
    exact ⟨f,hf,fun x hx=>hst (h x hx)⟩
  inter_sets:=by
    rintro s t ⟨f,hf,h⟩ ⟨g,hg,k⟩
    refine ⟨_,hf.max hg,fun x hx =>
      ⟨h x ((exp_le_exp.mpr le_sup_left).trans hx),k x ((exp_le_exp.mpr le_sup_right).trans hx)⟩⟩
namespace Stamp
variable (x:Stamp E)
lemma slack:E.slack x.w≤x.M:=x.ok
lemma one:1≤x.M:=by exact (E.one_le_slack _).trans x.ok
lemma pos:0<x.M:=one_pos.trans_le x.one
def boost (n:ℕ) [NeZero n]:Stamp E :=
  ⟨x.w,x.M^n,x.ok.trans (le_self_pow₀ x.one (NeZero.ne _))⟩
@[simp] lemma boost_M (n) [NeZero n]:(x.boost n).M=x.M^n:=rfl
@[simp] lemma boost_w (n) [NeZero n]:(x.boost n).w=x.w:=rfl
end Stamp
namespace Postage
variable {p:Stamp E→Prop}
lemma extract (h:∀ᶠ x in postage E,p x) :
    ∃ f,WFinite f∧(∀ w,E.slack w≤exp (f w)) ∧ ∀ x,exp (f x.w)≤x.M→p x:=by
  obtain ⟨f,hf,h⟩:=h
  exact ⟨_,hf.max (WFinite.log_slack E),
    fun w=>(log_le_iff_le_exp (by exact zero_lt_one.trans_le (E.one_le_slack _))).mp le_sup_right,
    fun x hx=>h x ((exp_le_exp.mpr le_sup_left).trans hx)⟩
lemma boost (n:ℕ) [NeZero n] (h:∀ᶠ x in postage E,p (x.boost n)) :
    ∀ᶠ x in postage E,p x:=by
  obtain ⟨f,hf,k,h⟩:=extract h
  refine ⟨_,hf.const_mul n, ?_⟩
  rintro ⟨w,M,ok⟩ hx
  change exp (n*f w)≤M at hx
  have s:(0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  let a:=exp (log M/n)
  have ha:exp (f w)≤a :=
    exp_le_exp.mpr ((le_div_iff₀' s).mpr ((le_log_iff_exp_le (by exact zero_lt_one.trans_le ((E.one_le_slack _).trans ok))).mpr hx))
  have e:a^n=M:=by
    rw [show a=_ from rfl, ← exp_nat_mul,mul_div_cancel₀ _ s.ne',exp_log (by exact zero_lt_one.trans_le ((E.one_le_slack _).trans ok))]
  simpa only [Stamp.boost,e,Set.mem_ofPred_eq] using h ⟨w,a,(k w).trans ha⟩ ha
lemma scalar (E:Geo) {z:ℂ} (hz:z∈alg) :
    ∀ᶠ x in postage E,x.w.v z≤x.M :=
  ⟨_,.log_v hz,fun _ hx=>(le_exp_log _).trans hx⟩
lemma rho {P} (hp:P∈Algebraic E) (hne:P≠0) :
    ∀ᶠ x in postage E,1≤E.rho x.w P*x.M:=by
  apply boost 2
  refine ⟨_,(WFinite.log_green hp).neg, ?_⟩
  intro x hx
  change exp (-log (green E x.w P))≤_ at hx
  rw [exp_neg,green,ite_eq_right hne,exp_log (E.delta_pos _ hne)] at hx
  change 1≤E.rho x.w P*x.M^2
  have a:=(inv_le_iff_one_le_mul₀ (E.delta_pos x.w hne)).mp hx
  have b:=(E.delta_compare x.w P).1.trans (mul_le_mul_of_nonneg_right x.ok (E.rho_nonneg ..))
  convert a.trans (mul_le_mul_of_nonneg_left b x.pos.le) using 1
  ring
lemma tag {K:Amb} (h:∀ᶠ x in postage E,p x) :
    ∃ c:ℝ,0≤c ∧ ∀ {ι:Type*} (B:Matrix ι ι K) (n:ℕ),
      (∀ x,p x → ∀ i j,x.w.v (B i j)≤x.M^n)→Tag B (n*c):=by
  obtain ⟨f,hf,k,h⟩:=extract h
  have hn w:0≤f w:=one_le_exp_iff.mp ((E.one_le_slack w).trans (k w))
  refine ⟨asum f,asum_nonneg hf hn,fun B n hB =>
    ⟨_,hf.const_mul n,fun w=>mul_nonneg (Nat.cast_nonneg _) (hn w),(asum_const_mul _ _).le, ?_⟩⟩
  intro w i j
  rw [exp_nat_mul]
  exact hB ⟨w,_,k w⟩ (h _ le_rfl) i j
end Postage
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Filter Real
variable {E:Geo} {K:Amb} [NumberField K] {P:Pt}
namespace Stamp
variable (x:Stamp E)
def disk (P:Pt):Disk E x.w :=
  ⟨P,(x.M^32)⁻¹,by exact inv_pos.mpr (pow_pos x.pos _),by rw [←div_eq_mul_inv,div_le_one (pow_pos x.pos _)];exact ((E.slack_basic _).2.trans x.ok).trans (le_self_pow₀ x.one (by decide:32≠0))⟩
@[simp] lemma radius:(x.disk P).r=(x.M^32)⁻¹:=rfl
@[simp] lemma center:(x.disk P).center=P:=rfl
lemma tiny:(x.disk P).Tiny:=by rw [Disk.Tiny,radius];exact (inv_mul_le_one₀ (pow_pos x.pos _)).mpr (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack _)) x.ok _)
lemma smaller (n) [NeZero n] (Q) (h:Q∈(x.boost n).disk P):Q∈x.disk P:=by
  rw [Disk.mem_iff,radius,center,boost_M,boost_w] at h
  rw [Disk.mem_iff,radius,center]
  exact h.trans_le (inv_anti₀ (pow_pos x.pos _) (pow_le_pow_left₀ x.pos.le (le_self_pow₀ x.one (NeZero.ne n)) _))
lemma param:(x.disk P).Holds (param E P) x.M :=
  x.tiny.param.mono (by rw [radius];exact le_trans ((inv_mul_le_one₀ (pow_pos x.pos _)).mpr ((pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack _)) x.ok 12).trans (pow_le_pow_right₀ x.one (by decide:12≤32)))) x.one)
private lemma kernel (D:Divisor)
    (h:∀ Q∈D.support,1≤E.rho x.w (P-Q)*x.M)
    (Y) (hy:Y∈x.disk P) :
    D Y=0 ∧
    |log (Divisor.green E x.w D Y)| ≤
      (∑ Q∈D.support,(D Q).natAbs:ℕ)*log (x.M^4):=by
  rw [Disk.mem_iff,radius,center] at hy
  have hl Q (hq:Q∈D.support):(x.M^4)⁻¹≤E.delta x.w (Y-Q):=by
    have:=h Q hq
    rw [show P-Q=Y-Q - (Y-P) by abel] at this
    have hsmall:=(lt_div_iff₀ (pow_pos x.pos 32)).mp (show E.rho x.w (Y-P)<1/x.M^32 by rwa [one_div])
    have L2:=(E.slack_basic x.w).2.trans x.ok
    have Lpos:=zero_lt_one.trans_le x.one
    have L3:=LE.le.trans x.one (le_self_pow₀ x.one (by decide:2≠0))
    have pk:=(E.rho_sub_rules x.w (Y-Q) (Y-P)).1
    have g:=(this).trans (mul_le_mul_of_nonneg_right
      (pk.trans (mul_le_mul_of_nonneg_right L2 ((E.rho_nonneg ..).trans (le_max_left _ _)))) Lpos.le)
    rw [mul_comm x.M,mul_assoc,←sq,max_mul_of_nonneg _ _ (sq_nonneg _)] at g
    have small:E.rho x.w (Y-P)*x.M^2<1:=by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x.one (by decide:2≤32)) (E.rho_nonneg ..))
      exact hsmall
    have hlarge:=(le_max_iff.mp g).resolve_right small.not_ge
    rw [inv_le_iff_one_le_mul₀ (pow_pos x.pos 4)]
    have cmp:=(E.delta_compare x.w (Y-Q)).2.trans
      (mul_le_mul_of_nonneg_right x.ok (E.delta_nonneg ..))
    apply (hlarge.trans (mul_le_mul_of_nonneg_right cmp (sq_nonneg _))).trans
    rw [show x.M*E.delta x.w (Y-Q)*x.M^2=x.M^3*E.delta x.w (Y-Q) by ring,mul_comm (E.delta x.w (Y-Q))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ x.one (by decide:3≤4)) (E.delta_nonneg ..)
  constructor
  · by_contra ne
    have:=hl Y (Finsupp.mem_support_iff.mpr ne)
    rw [sub_self,E.delta_zero] at this
    exact (inv_pos.mpr (pow_pos x.pos 4)).not_ge this
  rw [Divisor.green,log_exp,Divisor.extend_apply,Nat.cast_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun Q hq => ?_)
  beta_reduce
  rw [zsmul_eq_mul,abs_mul,show ((D Q).natAbs:ℝ) = |((D Q):ℝ)| by norm_cast;simp]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _)
  · rw [← log_inv]
    exact log_le_log (by exact inv_pos.mpr (pow_pos x.pos _)) (hl Q hq)
  · exact log_le_log (by exact (inv_pos.mpr (pow_pos x.pos 4)).trans_le (hl Q hq)) (by exact ((E.delta_le ..).trans x.ok).trans (le_self_pow₀ x.one (by decide:4≠0)))
end Stamp
namespace Postage
lemma unit {f:FF E} (hf:f.Based K) (hp:P∈Defined E K) (h:f.Jump P 0) :
    ∀ᶠ x in postage E,(x.disk P).Holds f x.M:=by
  obtain ⟨D,hd⟩:=exists_div h.ne
  have hp0:=(hd P).unique h
  have alg' Q (hq:Q∈D.support):Q∈Algebraic E:=by
    apply algebraic_of_finite_orbit D.support.finite_toSet
    intro s hs
    have he:D (E.auto s Q)=D Q:=by
      apply (hd _).unique
      rw [← hf s (fun _ hz=>hs _ (le_alg K hz)),jump_galois]
      exact hd _
    exact Finsupp.mem_support_iff.mpr (by rw [he];exact Finsupp.mem_support_iff.mp hq)
  have hr:∀ᶠ x in postage E, ∀ Q∈D.support,1≤E.rho x.w (P-Q)*x.M:=by
    rw [eventually_all_finset];exact fun Q hq=>rho
      (sub_mem (Defined.algebraic K hp) (alg' Q hq))
      (sub_ne_zero.mpr (by rintro rfl;exact Finsupp.mem_support_iff.mp hq hp0))
  apply boost (8*(∑ Q∈D.support,(D Q).natAbs)+1)
  filter_upwards [hr,scalar E (le_alg K (hf.eval hp))] with x hx heval
  refine ⟨fun hy => ?_, ?_⟩
  · exact ((hd _).congr (x.kernel D hx _ (x.smaller _ _ hy)).1).reg
  intro Y hy
  rw [Stamp.boost_w,Stamp.boost_M]
  obtain ⟨hy0,hY⟩:=x.kernel D hx Y (x.smaller _ _ hy)
  obtain ⟨c,hc,k⟩:=hd.green_eq x.w
  have hP:=(x.kernel D hx P (x.disk P).mem).2
  rw [k P hp0] at heval
  rw [k Y hy0, ← log_le_log_iff (mul_pos hc (Divisor.green_pos ..)) (pow_pos x.pos _),
    log_mul hc.ne' (Divisor.green_pos ..).ne',log_pow]
  have hv:=log_le_log (mul_pos hc (Divisor.green_pos ..)) heval
  rw [log_mul hc.ne' (Divisor.green_pos ..).ne'] at hv
  rw [abs_le,log_pow] at hP hY
  push_cast at hP hY ⊢
  linarith only [hv,hP.1,hY.2]
lemma chart {L:Chart E P} (h:L.Based K) :
    ∀ᶠ x in postage E,(x.disk P).half.Holds L.t x.M ∧
      (x.disk P).half.Price L (x.M^47):=by
  have b:=Chart.based_std h.point
  have j:=jump_param E P
  filter_upwards [unit (h.t.div b.t) h.point ((L.jump.div j).congr (sub_self _)),
    unit (b.t.div h.t) h.point ((j.div L.jump).congr (sub_self _))] with x hx hx'
  constructor
  · have q:=hx.mul x.tiny.param
    rw [Chart.std_t,Stamp.center,div_mul_cancel₀ _ j.ne] at q
    exact (q.restrict (x.disk P).half_sub).mono (by rw [Stamp.radius];exact mul_le_of_le_one_right x.pos.le ((inv_mul_le_one₀ (pow_pos x.pos _)).mpr ((pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack _)) x.ok 12).trans (pow_le_pow_right₀ x.one (by decide:12≤32)))))
  · exact (x.tiny.half.price.change (hx'.restrict (x.disk P).half_sub)).mono
      (by rw [Disk.half_r,Stamp.radius];rw [div_div_eq_mul_div,div_inv_eq_mul];have l:=(E.slack_basic x.w).2.trans x.ok;have p:=pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack _)) x.ok 13;have h:0≤x.w.loss 2:=(by rcases x.w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num);exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul p l h (pow_nonneg x.pos.le _)) (pow_nonneg x.pos.le _)) x.pos.le).trans (le_of_eq (by ring)))
end Postage
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Filter Jet
variable {E:Geo} {K:Amb} {P:Pt}
namespace Stamp
variable {x:Stamp E} {j k n:ℕ} {z z':ℂ}
def Paid (x:Stamp E) (n:ℕ) (z:ℂ):Prop:=x.w.v z≤x.M^n
lemma Paid.inc (h:x.Paid j z) (hle:j≤n):x.Paid n z :=
  le_trans h (pow_le_pow_right₀ x.one hle)
lemma Paid.raise [NeZero n] (h:x.Paid j z) (hle:j≤n*k) :
    (x.boost n).Paid k z:=by
  simpa only [Paid,boost_M,boost_w,pow_mul] using h.inc hle
lemma paid_zero:x.Paid n 0:=by
  rw [Paid,map_zero]
  exact pow_nonneg x.pos.le _
lemma Paid.mul (h:x.Paid j z) (h':x.Paid k z'):x.Paid (j+k) (z*z'):=by
  rw [Paid,map_mul,pow_add]
  exact mul_le_mul h h' (x.w.v.nonneg _) (pow_nonneg x.pos.le _)
lemma paid_pow (h:x.w.v z≤x.M) (n):x.Paid n (z^n):=by
  rw [Paid,map_pow]
  exact pow_le_pow_left₀ (x.w.v.nonneg _) h _
lemma loss (x:Stamp E) (n):x.w.loss (n:ℕ)≤x.M^n:=by
  have h:(n:ℝ)≤2^n:=by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  rcases x.w.loss_cases n with ⟨h₁,h₂⟩|⟨h₁,-⟩
  · rw [h₁];exact h.trans (pow_le_pow_left₀ (by norm_num) (by have u:=(x.w.loss_cases 2).resolve_right (fun h=>h₂ h.2);exact u.1.symm.le.trans ((E.slack_basic _).2.trans x.ok)) _)
  · rw [h₁];exact one_le_pow₀ x.one
lemma paid_sum {f:Fin k→ℂ} (h:∀ i,x.Paid n (f i)) :
    x.Paid (k+n) (∑ i,f i):=by
  apply (x.w.v_sum _ _ (pow_nonneg x.pos.le n) (fun i _=>h i)).trans
  rw [Finset.card_univ,Fintype.card_fin,pow_add]
  exact mul_le_mul_of_nonneg_right (x.loss _) (pow_nonneg x.pos.le _)
def Ready (x:Stamp E) (L:Chart E P) :=
  (x.disk P).half.Holds L.t x.M∧(x.disk P).half.Price L (x.M^47)
variable {L M:Chart E P} {f:FF E}
lemma Ready.jet (h:x.Ready L) (hf:(x.disk P).half.Holds f (x.M^n)) (i:Fin k) :
    x.Paid (n+47*k) (cf i ((L.jet k).get f)):=by
  apply (hf.cauchy h.2 i).trans
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ x.one (by omega)
lemma Ready.change_pow (hL:x.Ready L) (hM:x.Ready M) (i j:Fin k) :
    x.Paid (48*k) (cf i (L.changeParam M k (ind^j.val))):=by
  rw [Chart.change_pow]
  exact (hM.jet (hL.1.pow _) i).inc (by omega)
lemma Ready.change (hL:x.Ready L) (hM:x.Ready M)
    {p:Jet k ℂ} (hp:∀ i,x.Paid n (cf i p)) (i) :
    x.Paid (n+49*k) (cf i (L.changeParam M k p)):=by
  rw [expand p,map_sum,map_sum,show n+49*k=k+(n+48*k) by omega]
  apply paid_sum
  intro j
  rw [map_mul,← Jet.algebraMap_eq,AlgEquiv.commutes,Jet.algebraMap_eq,cf_con_mul]
  exact (hp j).mul (hL.change_pow hM i j)
def Funded (x:Stamp E) (a:Option (Arc E K)) :=
  ∀ {P f n},(x.disk P).half.Holds f (x.M^n) → ∀ {k} (i:Fin k),
    x.Paid (n+96*k) (cf i ((along P a k).get f))
variable {a:Option (Arc E K)}
lemma Funded.move (h:x.Funded a) (hf:(x.disk P).Holds f (x.M^n)) (i:Fin j) (r:Fin k) :
    x.Paid (n+46*j+96*k) (cf r (cf i (((along P a k).move j).get f))):=by
  rw [Read.cf_move (along P a k) (hf.reg (x.disk P).mem)]
  apply h
  apply (hf.moving x.tiny i).mono
  rw [pow_add,pow_mul,Stamp.radius]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by rw [div_inv_eq_mul];exact mul_nonneg (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _) (pow_nonneg x.pos.le _)) (show _≤x.M^46 by rw [div_inv_eq_mul,show 46=14+32 from rfl,pow_add];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack _)) x.ok _) (pow_nonneg x.pos.le _)) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ x.one) i.isLt.le))
    (pow_nonneg x.pos.le _)
end Stamp
open Stamp
namespace Postage
variable [NumberField K]
lemma ready {L:Chart E P} (h:L.Based K) :
    ∀ᶠ x in postage E,x.Ready L:=chart h
lemma funded (a:Option (Arc E K)) :
    ∀ᶠ x in postage E,x.Funded a:=by
  cases a with
  | none =>
    refine Eventually.of_forall ?_
    intro x P f n hf k i
    rw [along,Read.constantAt_get,Jet.algebraMap_eq,cf_con]
    split
    · exact Paid.inc hf.center (by omega)
    · exact paid_zero
  | some a =>
    filter_upwards [ready a.hL,ready a.hM,ready (Chart.based_std a.hL.point)] with x hL hM hS
    intro P f n hf k i
    rw [along,Read.atPoint_get,Arc.read_get,
      show n+96*k=n+47*k+49*k by omega]
    apply hM.change hS
    intro r
    apply hL.jet
    exact hf.shift _ (by simp [Disk.mem_iff])
end Postage
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.FF
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Divisor Filter
variable {E:Geo} {w:World} {P:Pt} {f g:FF E}
lemma Fits.single {D:Divisor} (h:f.Fits D) (hd:degree D=1) :
    f.Fits (D - atom (abelSum D)):=by
  rcases eq_or_ne f 0 with rfl|hne
  · exact fits_zero _
  obtain ⟨d,hf⟩:=exists_div hne
  have h0:0≤d+D:=neg_le_iff_add_nonneg.mp (hf.fits_iff.mp h)
  have hd':degree (d+D)=1:=by simp [hf.deg,hd]
  obtain ⟨Q,hQ⟩:=has_pos h0 (by intro e;simp [e] at hd')
  have e:=eq_of_degree (atom_le h0 hQ) (by simp [hd'])
  have ha:Q=abelSum D:=by simpa [hf.abel] using congrArg abelSum e
  rw [← ha,e,hf.fits_iff,neg_sub,add_sub_cancel_right]
lemma symmetry (h:f.Fits (atom 0+atom P)):reflect (shift P f)=f:=by
  apply ext
  have avoid (R:Pt):∀ᶠ Q in cofinite,Q≠R:=le_cofinite_iff_eventually_ne.mp le_rfl _
  filter_upwards [avoid 0,avoid P] with Q hQ hQ'
  rw [eval_reflect,eval_shift,add_comm, ← sub_eq_add_neg]
  rcases eq_or_ne (P-Q) Q with e|e
  · rw [e]
  have hc:(constant (E:=E) (f.eval Q)).Fits (atom 0+atom P) :=
    fun R=>(reg_constant ..).mono (neg_nonpos.mpr
      (add_nonneg (atom_nonneg 0 R) (atom_nonneg P R)))
  have hreg:f.Reg Q:=h.reg (by simp [hQ,hQ'])
  have hs:=(fits_sub_atom.mpr ⟨h.sub hc,
    by simpa [hQ,hQ'] using hreg.peel⟩ :
    (f - constant (f.eval Q)).Fits (atom 0+atom P - atom Q)).single (by simp)
  have ne:=sub_ne_zero.mpr hQ'.symm
  have ne':P-Q≠P:=by simpa using hQ
  have hv:(f - constant (f.eval Q)).Van (P-Q) 1:=by
    simpa [e,ne,ne'] using hs (P-Q)
  simpa [eval_sub (show f.Reg (P-Q) from h.reg (by simp [ne,ne']))
    (reg_constant ..),sub_eq_zero] using hv.eval_eq
def coeff (f:FF E) (P):=(f*param E P).eval P
lemma coeff_opposite (h:f.Fits (atom 0+atom P)):coeff f P = -coeff f 0:=by
  have:reflect (shift P (f*param E P)) = -(f*param E 0):=by
    simp [symmetry h]
  simpa only [coeff,eval_reflect,eval_shift,eval_neg,neg_zero,zero_add] using congrArg (fun g:FF E=>g.eval 0) this
lemma coeff_eq (hf:f.Van P (-1)) (h:(g - f).Reg P) :
    coeff g P=coeff f P:=by
  have hv:=h.mul_right (jump_param E P).van
  unfold coeff
  rw [← sub_add_cancel g f,add_mul,eval_add (hv.reg (by decide))
    (show (f*param E P).Reg P from hf.mul (jump_param E P).van),hv.eval_eq,zero_add]
lemma pole_large (hn:P≠0) (hp:E.rho w P*E.slack w^32<1) (n) :
    1≤w.v ((pole E n).eval P):=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [pole]
  | one =>
    rw [pole,eval_inv,map_inv₀]
    have t:=(u_local hp).2
    have hu:0<w.v ((u E).eval P):=lt_of_le_of_ne (w.v.nonneg _) (fun z=>by
      have a:=t.2;rw [←z,zero_mul] at a;exact (E.rho_pos w hn).not_ge a)
    exact (one_le_inv₀ hu).mpr (t.1.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (E.one_le_slack _) (by decide:12≤32)) (E.rho_nonneg ..)).trans hp.le))
  | more n h _ =>
    have hj:(pole E n).Jump P 0:=by
      rw [jump_zero_iff, ← w.v.pos_iff];exact one_pos.trans_le h
    rw [pole,eval_mul (reg_x hn) hj.reg,map_mul]
    have h₁:=(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (E.one_le_slack w) (by decide:3≤32)) (E.rho_nonneg w P)).trans hp.le
    have b:E.rho w P^2*E.slack w^3≤1:=by
      rw [sq,mul_assoc]
      exact (mul_le_of_le_one_right (E.rho_nonneg ..) h₁).trans (E.rho_le_one ..)
    have u:=x_lower hn hp
    rw [mul_assoc] at u
    exact one_le_mul_of_one_le_of_one_le (u.trans (mul_le_of_le_one_right (w.v.nonneg _) b)) h
variable {D:Disk E w}
lemma peel_ratio (h:D.Tiny) (h0:D.center=0) (n) :
    ∃ k,D.Holds k (E.slack w^27)∧k*pole E n=u E*pole E (n+1):=by
  rcases pole_ratio E n with e|e
  · refine ⟨1,⟨fun _=>reg_one _,fun _=>by rw [eval_one];rw [map_one];exact one_le_pow₀ (E.one_le_slack _)⟩, ?_⟩
    rw [e, ← mul_assoc,mul_inv_cancel₀ (jump_u E).ne]
  refine ⟨x E*u E^2, ?_,by rw [e];ring⟩
  have ht (P) (hp:P∈D):E.rho w P*E.slack w^32<1:=by
    simpa [h0] using h.lt hp
  apply D.holds_of_shell
  · intro P hp
    rcases eq_or_ne P 0 with rfl|hne
    · exact ((jump_x E).mul ((jump_u E).pow 2)).van
    · exact (reg_x hne).times ((u_local (ht P hp)).1.power 2)
  filter_upwards [D.near,D.avoid 0] with P hp hne
  obtain ⟨hu,hu',_⟩:=u_local (ht P hp)
  rw [eval_mul (reg_x hne) (hu.power 2),eval_pow]
  rw [map_mul,map_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w.v.nonneg _) hu' 2) (w.v.nonneg _)).trans
  rw [mul_pow,←mul_assoc,←pow_mul]
  convert mul_le_mul_of_nonneg_right (x_upper E w P)
    (pow_nonneg (zero_le_one.trans (E.one_le_slack w)) 24) using 1
  ring
lemma peel (h:D.Tiny) (h0:D.center=0) (hne:P≠0) {B:ℝ} {j:ℕ}
    (hj:0<j) (hp:f.Van P (-1))
    (hf:∀ Q,Q≠0→Q≠P→f.Reg Q)
    (hg:D.Holds g B) (hfg:(f - g*pole E j).Reg 0) :
    w.v (coeff f P)≤B*(E.slack w^40/D.r)^j:=by
  have hz:(0:Pt)∈D:=h0 ▸ D.mem
  induction j,hj using Nat.le_induction generalizing f g B with
  | base =>
    have hv:(g*pole E 1).Van 0 (-1) :=
      (hg.reg hz).mul_right (jump_pole E 1).van
    have hv':f.Van 0 (-1):=by simpa using (hfg.mono (show (-1:ℤ)≤0 by decide)).add hv
    have hs:f.Fits (atom 0+atom P):=by
      intro Q
      rcases eq_or_ne Q 0 with rfl|hq
      · simpa [hne.symm] using hv'
      rcases eq_or_ne Q P with rfl|hq'
      · simpa [hq] using hp
      · simpa [hq,hq'] using hf Q hq hq'
    rw [coeff_opposite hs,coeff_eq hv hfg,coeff,param_zero,pole,
      inv_mul_cancel_right₀ (jump_u E).ne,pow_one]
    rw [w.v.map_neg]
    exact (hg.le hz).trans (le_mul_of_one_le_right hg.nonneg ((one_le_div D.pos).mpr
      (D.le_one.trans (one_le_pow₀ (E.one_le_slack _)))))
  | succ j hj ih =>
    obtain ⟨k,hk,he⟩:=peel_ratio h h0 j
    let L:=Chart.std E 0
    have hl:D.Price L (E.slack w^13/D.r):=by
      have:=h.price
      rw [h0] at this
      exact this
    have hg':=(hl.tail hg).mul hk
    let a:=constant (g.eval 0)*pole E (j+1)
    have ha Q (hq:Q≠0):a.Reg Q :=
      (reg_constant ..).times (reg_pole E (by omega) hq)
    have hfg':(f-a - L.tail g*k*pole E j).Reg 0:=by
      have e:L.tail g*u E=g - constant (g.eval 0):=by
        simpa [L] using L.tail_eq g
      rw [mul_assoc,he, ← mul_assoc,e,sub_mul]
      change (f-a-(g*pole E (j+1)-a)).Reg 0
      simpa
    have hp':=hp.sub ((ha P hne).mono (by decide))
    rw [coeff_eq hp' (by simpa using ha P hne),pow_succ', ← mul_assoc]
    have:=ih hp' (fun Q hq hq'=>(hf Q hq hq').sub (ha Q hq)) hg' hfg'
    rwa [show B*(E.slack w^13/D.r)*E.slack w^27 =
      B*(E.slack w^40/D.r) by ring] at this
end OAI.NumberTheory.RFS.Jets.FF
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open Module Jet
open scoped Matrix
variable {K R ι κ ν:Type*} [Field K] [CommRing R] {m k:ℕ}
def Thin (m:ℕ) (M:Matrix ι κ R):Prop :=
  ∃ n ≤ m, ∃ (A:Matrix ι (Fin n) R) (B:Matrix (Fin n) κ R),M=A*B
lemma Thin.left [Fintype ι] {M:Matrix ι κ R} (h:Thin m M) (N:Matrix ν ι R) :
    Thin m (N*M):=by
  obtain ⟨n,hn,A,B,rfl⟩:=h
  exact ⟨n,hn,N*A,B,(Matrix.mul_assoc ..).symm⟩
lemma Thin.right [Fintype κ] {M:Matrix ι κ R} (h:Thin m M) (N:Matrix κ ν R) :
    Thin m (M*N):=by
  obtain ⟨n,hn,A,B,rfl⟩:=h
  exact ⟨n,hn,A,B*N,Matrix.mul_assoc ..⟩
lemma Thin.rank [Fintype κ] {M:Matrix ι κ K} (h:Thin m M):M.rank ≤ m:=by
  obtain ⟨n,hn,A,B,rfl⟩:=h
  exact (Matrix.rank_mul_le_left A B).trans <| (Matrix.rank_le_card_width A).trans (by simpa)
lemma Thin.flat_rank [Fintype ι] [DecidableEq ι] {M:Matrix ι ι (Jet k K)}
    (h:Thin m M):(flat M).rank ≤ m*k:=by
  obtain ⟨n,hn,A,B,rfl⟩:=h
  rw [flat_eq,flatten_mul]
  exact (Matrix.rank_mul_le_left ..).trans <| (Matrix.rank_le_card_width _).trans (by
    simpa using Nat.mul_le_mul_right k hn)
variable [Algebra K R] [Fintype κ]
variable {V:Type*} [AddCommGroup V] [Module K V]
lemma thin_of_kernel (M:Matrix ι κ R) (s:V →ₗ[K] (κ→K))
    (hs:Function.Injective s) (hm:Fintype.card κ ≤ m+finrank K V)
    (h:∀ v,M *ᵥ (algebraMap K R ∘ s v)=0) :
    Thin m M:=by
  classical
  let L:(κ→K) →ₗ[K] (ι→R) :=
    (M.mulVecLin.restrictScalars K).comp
      (LinearMap.compLeft (Algebra.linearMap K R) κ)
  have hk:LinearMap.range s≤LinearMap.ker L:=by rintro _ ⟨v,rfl⟩;exact h v
  have hr:=L.finrank_range_add_finrank_ker
  have hd:=Submodule.finrank_mono hk
  rw [LinearMap.finrank_range_of_inj hs] at hd
  rw [finrank_fintype_fun_eq_card] at hr
  refine ⟨finrank K (LinearMap.range L),by omega, ?_⟩
  let b:=finBasis K (LinearMap.range L)
  have hh (j):M.col j∈LinearMap.range L:=by
    refine ⟨Pi.single j 1, ?_⟩
    change M *ᵥ (algebraMap K R ∘ Pi.single j 1)=_
    rw [show algebraMap K R ∘ Pi.single j 1=Pi.single j 1 by
      ext;simp [Pi.single_apply]]
    simp [Matrix.mulVec_single]
  refine ⟨Matrix.of (fun i t=>(b t).val i),
    Matrix.of (fun t j=>algebraMap K R (b.repr ⟨_,hh j⟩ t)), ?_⟩
  ext i j
  have he:=congrArg (·.val i) (b.sum_repr ⟨_,hh j⟩)
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
    Algebra.smul_def] at he
  rw [Matrix.mul_apply]
  exact he.symm.trans (Finset.sum_congr rfl fun _ _=>mul_comm _ _)
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Op.Approx
open OAI.NumberTheory.RankCircuits Divisor Module Filter
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
section
variable {T:Type} [Zero T]
private def fill (f:VPlace K p→T) (x:T):Place K→T
  | .arch _=>x
  | .fin ⟨q,v⟩=>if h:q=p then f (VPlace.mk (h ▸ v)) else 0
variable (f:VPlace K p→T) (x:T)
private lemma fill_zero:∀ᶠ v in cofinite,fill f x v=0:=by
  rw [cofinite_place,cofinite_finPlace]
  filter_upwards [eventually_cofinite_ne p] with q h v
  simp [fill,h]
private lemma fill_eq {v w:Place K} (h:v.abs=w.abs) :
    fill f x v=fill f x w:=by
  rcases v with v|v <;> rcases w with w|w
  · rfl
  · exact (arch_fin_ne v w h).elim
  · exact (arch_fin_ne w v h.symm).elim
  change v.av=w.av at h
  have e:v.1=w.1:=FinPlace.prime_eq (by rw [h];exact .refl _)
  obtain ⟨q,v⟩:=v;obtain ⟨r,w⟩:=w
  cases e
  by_cases hq:q=p
  · subst q
    have he:VPlace.mk v=VPlace.mk w:=VPlace.mk_eq_mk.mpr fun y=>DFunLike.congr_fun h y
    simp [fill,he]
  · simp [fill,hq]
end
private lemma fill_psum (r:VPlace K p→ℝ) (x:ℝ) :
    psum (fill (fun v => -r v) x)=x - ∑ v,v.weight*r v:=by
  rw [psum_finite {p},VPlace.sum_weight_mul]
  · simp [fill,Arch,FinEmb,NumberField.Embeddings.card,add_div,
      neg_div,Module.finrank_pos.ne',sub_eq_add_neg]
  · intro q h v
    simp only [Finset.mem_singleton] at h
    simp [fill,h]
lemma approx (r:VPlace K p→ℝ) (t:VPlace K p→K) (c:ℝ)
    (hr:∀ u,0≤r u)
    (he:∀ v:FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r (VPlace.mk v)))
    (ht:∀ v:FinEmb K p, ‖v (t (VPlace.mk v))‖ ≤ 1)
    (hc:adelicCost K + ∑ v,v.weight*r v≤c) :
    ∃ x:K,x≠0∧IsIntegral ℤ x∧(∀ v:Arch K, ‖v x‖ ≤ Real.exp c) ∧
      ∀ v:FinEmb K p, ‖v (x - t (VPlace.mk v))‖ ≤ Real.exp (-r (VPlace.mk v)):=by
  let d:Divisor K :=
    { val:=fill (fun v => -r v) c
      cofinite:=fill_zero _ _
      consistent:=fill_eq _ _
      realized:=by
        rintro ⟨q,v⟩
        by_cases h:q=p
        · subst q;simpa [fill] using he v
        · exact ⟨1,by simp [fill,h]⟩ }
  have hd:adelicCost K≤d.deg:=by
    change _≤psum (fill (fun v => -r v) c)
    rw [fill_psum]
    exact le_sub_iff_add_le.mpr hc
  obtain ⟨x,hx,h⟩:=AdFrame.approx d hd (fill t 0) (fill_zero ..) (fill_eq t 0)
  have hv (v:FinEmb K p) :
      ‖v (x - t (VPlace.mk v))‖ ≤ Real.exp (-r (VPlace.mk v)):=by
    simpa [d,fill] using h (.fin ⟨p,v⟩)
  refine ⟨x,hx,integral_of_fin ?_,fun v=>by simpa [d,fill] using h (.arch v),hv⟩
  intro q v
  by_cases he:q=p
  · subst q
    rw [←sub_add_cancel x (t (VPlace.mk v)),map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hv v).trans ?_) (ht v))
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hr _))
  · simpa [d,fill,he] using h (.fin ⟨q,v⟩)
end OAI.NumberTheory.RFS.Op.Approx
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes}
open XL.North
private def qe (p:Nat.Primes):QL p ≃ₐ[ℚ_[p.val]] PadicAlgCl p.val :=
  IsAlgClosure.equiv _ _ _
private def j (p:Nat.Primes):QL p →ₐ[ℚ_[p.val]] Cp p :=
  (IsScalarTower.toAlgHom _ _ _).comp (qe p).toAlgHom
private lemma j_norm (x:QL p) : ‖j p x‖ = ‖x‖ := by
  change ‖algebraMap _ _ (qe p x)‖ = _
  rw [norm_algebraMap,norm_one,mul_one,NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val],
      NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val]]
  simp [spectralNorm]
private lemma j_lift {e:Pad p} {x:ℂ} (hx:x∈padAlg e):∃ y,j p y=e x:=by
  obtain ⟨z,hz⟩:=exists_coe_padicAlgCl (mem_padAlg.mp hx)
  obtain ⟨y,rfl⟩:=(qe p).surjective z
  exact ⟨y,hz⟩
lemma ur_le (e:Pad p):ur e≤padAlg e:=by
  refine sup_le (padQ_le e) (adjoin_le_iff.mpr ?_)
  rintro x ⟨m,hm,hx⟩
  have h:0 < m:=Nat.pos_of_ne_zero fun h=>hm (h ▸ dvd_zero _)
  exact alg_le_padAlg e (mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow h (by rw [hx];exact isAlgebraic_one)))
lemma root_mem_ur (e:Pad p) {x:ℂ} {m:ℕ} (hm:¬ p.val ∣ m)
    (hx:x^m=1):x∈ur e :=
  (show adjoin ℚ _≤ur e from le_sup_right) (subset_adjoin _ _ ⟨m,hm,hx⟩)
lemma ur_bound {e:Pad p} {x:ℂ} (hx:x∈ur e) (hn : ‖e x‖ < 1) :
    ‖e x‖ ≤ (p.val:ℝ)⁻¹:=by
  let F:=fixedField (XL.North.inertia p)
  have h:ur e≤(((F.map (j p)).restrictScalars ℚ).comap e.toRingHom.toRatAlgHom):=by
    refine sup_le ?_ (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨z,rfl⟩
      exact ⟨_,F.algebraMap_mem z,((j p).commutes z).trans (apply_padMap e z).symm⟩
    rintro z ⟨m,hm,hz⟩
    obtain ⟨y,hy⟩:=j_lift (ur_le e (root_mem_ur _ hm hz))
    have hy':y^m=1:=(j p).injective (show j p _=j p _ by
      rw [map_pow,hy, ← map_pow,hz,map_one,map_one])
    exact ⟨y,(mem_fixedField_iff ..).mpr (fun g hg=>inertia_root p hg hy' hm),hy⟩
  obtain ⟨y,hy,he⟩:=h hx
  change j p y=e x at he
  rw [← he,j_norm] at hn ⊢
  exact (unram_bound ((mem_fixedField_iff ..).mp hy) hn).trans_eq (norm_p p)
lemma residue_lift {e:Pad p} {x:ℂ} (hx:x∈padAlg e) (hi : ‖e x‖ ≤ 1) :
    ∃ z∈ur e, ‖e (x - z)‖ < 1:=by
  rcases hi.lt_or_eq with hi'|hi'
  · exact ⟨0,zero_mem _,by simpa⟩
  obtain ⟨y,hy⟩:=j_lift hx
  rw [← hy,j_norm] at hi hi'
  have hy0:=(small_ne_zero p).mpr hi'
  obtain ⟨n,hn,h⟩:=residue_torsion p hy0
  obtain ⟨z,hz,hzn⟩:=lift_root p h hn
  refine ⟨e.symm (j p z),root_mem_ur e hn ?_, ?_⟩
  · rw [← map_pow, ← map_pow,hzn,map_one,map_one]
  rw [map_sub,e.apply_symm_apply, ← hy, ← map_sub,j_norm]
  exact (small_eq_iff p hi ((small_ne_zero p).mp (hz ▸ hy0)).le).mp hz.symm
lemma residue {e:Pad p} {g:AutC} (hg:g∈OAI.NumberTheory.RFS.inertia e)
    {x:ℂ} (hx:x∈padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1:=by
  obtain ⟨z,hz,h⟩:=residue_lift hx hi
  rw [show g x - x=g (x - z) - (x - z) by rw [map_sub,(show Fixes g _ from hg) z hz];ring,map_sub]
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  rw [(fixes_padQ_of_inertia hg).pad_norm (sub_mem hx (ur_le e hz)),norm_neg,max_self]
  exact h
open XL.Seed XL.North.Neck
variable {K:Type} [Field K] [NumberField K]
private def push (p:Nat.Primes) (a:Emb K):FinEmb K p :=
  (j p).toRingHom.comp (here p a)
private lemma surj:Function.Surjective (push (K:=K) p) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h=>Emb.ext fun x =>
      (via p).injective ((j p).injective (DFunLike.congr_fun h x)),
      (Emb.card K).trans (Embeddings.card K (Cp p)).symm⟩).2
open scoped Classical in
def cluster (v:FinEmb K p):Finset (FinEmb K p) :=
  Finset.univ.filter fun w=>∀ x:𝓞 K, ‖w x - v x‖ < 1
lemma mem_cluster {v w:FinEmb K p} :
    w∈cluster v ↔ ∀ x:𝓞 K, ‖w x - v x‖ < 1:=by
  simp [cluster]
private lemma cluster_bound (a:Emb K) :
    (cluster (push p a)).card≤(label p a).e:=by
  obtain ⟨φ,hφ⟩:=exists_froben p
  let c:=cluster (push p a)
  choose b hb using fun w:c=>surj w.val
  have sb (w:c):spot p (b w)=spot p a:=by
    refine RingHom.ext fun x => ?_
    rw [spot_eq,spot_eq,small_eq_iff p (bound_here ..) (bound_here ..), ← j_norm,map_sub]
    change ‖push p (b w) _ - _‖ < 1
    rw [hb]
    exact mem_cluster.mp w.property x
  let v:=label p a
  have lb (w:c):label p (b w)=label p a:=by
    ext;rw [label_ideal,label_ideal,sb]
  let s:={x:Emb K | label p x=v}
  let f (t:c×Fin v.f):s :=
    ⟨loc p (φ^t.2.val)•b t.1,(label_smul ..).trans (lb _)⟩
  have hit (t) (x:𝓞 K):spot p (f t) x=spot p a x^p.val^t.2.val:=by
    dsimp only [f]
    rw [spot_smul,sb,map_pow,(air_eq_drift p).mpr hφ,drift_pow]
  have hf:Function.Injective f:=by
    rintro ⟨w,i⟩ ⟨z,k⟩ h
    obtain rfl:i=k:=Fin.ext (spot_exponent p a i.isLt k.isLt fun x =>
      (hit (w,i) x).symm.trans (h.symm ▸ hit (z,k) x))
    have he:b w=b z:=smul_left_cancel _ (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (by rw [← hb w, ← hb z,he])) rfl
  have hc:=Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_finsetCard,Nat.card_coe_set_eq] at hc
  rw [show s.ncard=_ from count p _ (prime_label p a)] at hc
  exact Nat.le_of_mul_le_mul_right hc v.f_pos
lemma exists_uniform_aux (v:FinEmb K p) :
    ∃ x:K, ∃ n≥(cluster v).card, ‖v x‖ ^ n=(p.val:ℝ)⁻¹:=by
  obtain ⟨a,rfl⟩:=surj v
  obtain ⟨x,h0,hx⟩:=V.exists_at (label p a) 1
  refine ⟨x,_,cluster_bound a,?_⟩
  change ‖j p (here p a x)‖ ^ _=_
  rw [j_norm,norm_pow_p p a h0,show (label p a).ord x=1 from hx,zpow_one,norm_p]
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes}
section
variable (K:Amb) (e:Pad p)
def loc:Amb:=K⊔ur e
def stab:Subgroup (inertia e):=(fixer K).subgroupOf _
abbrev Orbit:=inertia e ⧸ stab K e
def mk {e:Pad p} (g:inertia e):Orbit K e:=g
def idx:ℕ:=(stab K e).index
end
variable {K L:Amb} {e:Pad p}
instance [NumberField K]:(stab K e).FiniteIndex :=
  Subgroup.instFiniteIndex_subgroupOf _ _
scoped instance [NumberField K]:Fintype (Orbit K e) :=
  Fintype.ofFinite _
lemma le_loc:K≤loc K e:=le_sup_left
lemma ur_le_loc:ur e≤loc K e:=le_sup_right
lemma mem_loc {x:ℂ} :
    x∈loc K e ↔ ∀ g:inertia e,g∈stab K e → g.val x=x:=by
  rw [mem_iff_fixed]
  exact ⟨fun h g hg=>h _ (fixes_sup.mpr ⟨hg,g.property⟩),
    fun h g hg=>h ⟨g,(fixes_sup.mp hg).2⟩ (fixes_sup.mp hg).1⟩
lemma loc_mono (h:K≤L):loc K e≤loc L e :=
  sup_le_sup_right h _
lemma stab_anti (h:K≤L):stab L e ≤ stab K e :=
  fun _ hg=>fixer_le.mpr h hg
lemma mk_surjective:Function.Surjective (mk K (e:=e)) :=
  QuotientGroup.mk_surjective
lemma mk_out (a:Orbit K e):mk K a.out=a :=
  Quotient.out_eq a
scoped instance:One (Orbit K e):=⟨mk K 1⟩
lemma mk_one:mk K (1:inertia e)=1:=rfl
lemma mk_eq {g h:inertia e} :
    mk K g=mk K h↔g⁻¹*h∈stab K e :=
  QuotientGroup.eq
lemma mk_eq_one {g:inertia e}:mk K g=1↔g∈stab K e:=by
  rw [eq_comm, ← mk_one,mk_eq,inv_one,one_mul]
lemma smul_mk (g h:inertia e):g•mk K h=mk K (g*h):=rfl
def rep (a:Orbit K e):AutC:=a.out.val
lemma rep_mk (g:inertia e) {x:ℂ} (hx:x∈loc K e) :
    rep (mk K g) x=g.val x:=by
  have h:=mem_loc.mp hx _ (mk_eq.mp (mk_out (mk K g)))
  exact (rep (mk K g)).eq_symm_apply.mp h.symm
lemma rep_one {x:ℂ} (hx:x∈loc K e):rep (1:Orbit K e) x=x :=
  rep_mk 1 hx
lemma rep_smul (g:inertia e) (a:Orbit K e) {x:ℂ} (hx:x∈loc K e) :
    rep (g•a) x=g.val (rep a x):=by
  obtain ⟨h,rfl⟩:=mk_surjective a
  rw [smul_mk,rep_mk _ hx,rep_mk _ hx];rfl
def emb (a:Orbit K e):FinEmb K p :=
  padRes K ((rep a).trans e)
lemma emb_one:emb (1:Orbit K e)=padRes K e :=
  RingHom.ext fun x=>congrArg e (rep_one (le_loc x.property))
lemma emb_mk (g:inertia e) (x:K) :
    emb (mk K g) x=e (g.val x) :=
  congrArg e (rep_mk g (le_loc x.property))
lemma emb_injective:Function.Injective (emb (K:=K) (e:=e)):=by
  intro a b h
  rw [← mk_out a, ← mk_out b,mk_eq]
  change a.out.val⁻¹*b.out.val∈fixer K
  exact mem_fixer_iff.mpr fun x hx=>e.injective (DFunLike.congr_fun h ⟨x,hx⟩)
variable [NumberField K]
lemma card_orbit:Fintype.card (Orbit K e)=idx K e :=
  Nat.card_eq_fintype_card.symm
lemma idx_pos:0 < idx K e:=by
  rw [← card_orbit];exact Fintype.card_pos
lemma loc_le:loc K e≤padAlg e :=
  sup_le ((le_alg K).trans (alg_le_padAlg e)) (ur_le e)
lemma rep_mem (a:Orbit K e) {x:ℂ} (hx:x∈loc K e):rep a x∈padAlg e :=
  (fixes_padQ_of_inertia a.out.property).map_mem_padAlg (loc_le hx)
lemma rep_norm (a:Orbit K e) {x:ℂ} (hx:x∈loc K e) :
    ‖e (rep a x)‖ = ‖e x‖ :=
  (fixes_padQ_of_inertia a.out.property).pad_norm (loc_le hx)
lemma emb_mem (a:Orbit K e):emb a∈cluster (padRes K e):=by
  refine mem_cluster.mpr fun x => ?_
  change ‖e (rep a x) - e x‖ < 1
  rw [← map_sub]
  exact residue a.out.property (loc_le (le_loc (x:K).property))
    (finEmb_norm_le_one (padRes K e) x)
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {K:Amb} [NumberField K] {e:Pad p}
open Real
def rad (K:Amb) (e:Pad p):ℝ:=exp (-log p.val/idx K e)
lemma invp_pos (p:Nat.Primes):0<(p.val:ℝ)⁻¹ :=
  inv_pos_of_pos (by exact_mod_cast p.property.pos)
omit [NumberField K] in
lemma rad_pos:0<rad K e:=exp_pos _
lemma rad_lt:rad K e<1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.property.one_lt)))
    (Nat.cast_pos.mpr idx_pos))
lemma rad_pow:rad K e^idx K e=(p.val:ℝ)⁻¹:=by
  rw [rad, ← exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_pos.mpr idx_pos).ne',exp_neg,
    exp_log (by exact_mod_cast p.property.pos)]
open scoped Classical
private def images (K:Amb) [NumberField K] (e:Pad p) (x:ℂ) :=
  Finset.univ.image (fun a:Orbit K e=>rep a x)
private lemma image_pow {x:ℂ} (hx:x∈loc K e) (lt : ‖e x‖ < 1) :
    ‖e x‖ ^ (images K e x).card≤(p.val:ℝ)⁻¹:=by
  let s:=images K e x
  have perm {g:AutC} (hg:g∈inertia e) {y} (hy:y∈s):g y∈s:=by
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rep_smul ⟨g,hg⟩ a hx⟩
  have hm:(∏ y∈s,y)∈ur e:=by
    refine mem_iff_fixed.mpr fun g hg => ?_
    rw [map_prod]
    refine Finset.prod_bijective g g.bijective
      (fun y=>⟨perm hg,fun hy => ?_⟩) (fun _ _=>rfl)
    exact g.symm_apply_apply y ▸ perm ((inertia e).inv_mem hg) hy
  have he : ‖e (∏ y∈s,y)‖ = ‖e x‖ ^ s.card:=by
    rw [map_prod,norm_prod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun y hy => ?_
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hy
    exact rep_norm a hx
  have hs:0<s.card:=by simp [s,images]
  exact he ▸ ur_bound hm (he.trans_lt (pow_lt_one₀ (norm_nonneg _) lt hs.ne'))
lemma le_rad {x:ℂ} (hx:x∈loc K e) (lt : ‖e x‖ < 1) : ‖e x‖ ≤ rad K e:=by
  apply le_of_pow_le_pow_left₀ (idx_pos (K:=K) (e:=e)).ne' rad_pos.le
  rw [rad_pow]
  refine le_trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le ?_) (image_pow hx lt)
  rw [← card_orbit, ← Finset.card_univ]
  exact Finset.card_image_le
structure Uniform (K:Amb) (e:Pad p) (x:ℂ):Prop where
  mem:x∈loc K e
  norm : ‖e x‖ = rad K e
lemma Uniform.inj {x} (hx:Uniform K e x) :
    Function.Injective (fun a:Orbit K e=>rep a x):=by
  have h:=image_pow hx.mem (hx.norm.trans_lt rad_lt)
  rw [hx.norm, ← rad_pow (K:=K) (e:=e)] at h
  have hi:=(pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp h
  rw [← card_orbit, ← Finset.card_univ] at hi
  simpa using Finset.card_image_iff.mp (hi.antisymm' Finset.card_image_le)
private lemma orbit_result (K:Amb) [NumberField K] (e:Pad p) :
    cluster (padRes K e)=Finset.univ.image (emb (K:=K) (e:=e)) ∧
      ∃ x:K,Uniform K e x:=by
  obtain ⟨x,n,hn,hx⟩:=exists_uniform_aux (padRes K e)
  change ‖e x‖ ^ n=_ at hx
  let S:=Finset.univ.image (emb (K:=K) (e:=e))
  have hc:S.card=idx K e:=(Finset.card_image_of_injective _ emb_injective).trans
    (Finset.card_univ.trans card_orbit)
  have hs:S ⊆ cluster (padRes K e):=Finset.image_subset_iff.mpr fun a _=>emb_mem a
  have hm:=le_loc (e:=e) x.property
  have hl : ‖e x‖ < 1:=by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)).not_ge
      ((one_le_pow₀ h).trans_eq hx)
  have hu:=le_rad hm hl
  have hn':n ≤ idx K e:=(pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp
    ((rad_pow (K:=K) (e:=e)).trans_le
      (hx.symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) hu _)))
  refine ⟨(Finset.eq_of_subset_of_card_le hs (by rw [hc];exact hn.trans hn')).symm,
    x,hm,hu.antisymm (le_of_pow_le_pow_left₀
      (idx_pos (K:=K) (e:=e)).ne' (norm_nonneg _) ?_)⟩
  rw [rad_pow, ← hx,hn'.antisymm (by rw [← hc];exact (Finset.card_le_card hs).trans hn)]
lemma exists_uniform (K:Amb) [NumberField K] (e:Pad p):∃ x:𝓞 K,Uniform K e x:=by
  obtain ⟨y,hy⟩:=(orbit_result K e).2
  let v:=padRes K e
  obtain ⟨x,hx,_⟩:=weak_single v y (hy.norm.trans_le rad_lt.le)
    (fun _=>rad K e) (fun _=>rad_pos)
  exact ⟨x,le_loc (x:K).property,(cp_norm_eq_of_sub_lt
    ((hx v rfl).trans_eq hy.norm.symm)).trans hy.norm⟩
lemma cluster_iff {w:FinEmb K p} :
    w∈cluster (padRes K e) ↔ ∃ a:Orbit K e,emb a=w:=by
  simp [(orbit_result K e).1]
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {e:Pad p}
open Polynomial
lemma cp_sum_dominant {ι:Type*} {s:Finset ι} {f:ι→Cp p}
    {i:ι} (hi:i∈s) (pos:0 < ‖f i‖)
    (h:∀ j∈s,j≠i → ‖f j‖ < ‖f i‖) :
    ‖∑ j∈s,f j‖ = ‖f i‖ := by
  classical
  apply cp_norm_eq_of_sub_lt
  rw [← Finset.sum_erase_eq_sub hi]
  rcases (s.erase i).eq_empty_or_nonempty with h0|hne
  · simpa [h0] using pos
  obtain ⟨j,hj,hj'⟩:=IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
  exact hj'.trans_lt (h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
lemma term_le (N:Amb) {x:ℂ} (pos:0 < ‖e x‖) (lt : ‖e x‖ < 1) {d:ℕ}
    (gap:∀ y∈N, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖ ^ d)
    {P:ℂ[X]} (hP:∀ i,P.coeff i∈N) (hd:P.natDegree<d)
    {i:ℕ} (hi:i<d) :
    ‖e (P.coeff i)‖ * ‖e x‖ ^ i ≤ ‖e (P.eval x)‖ := by
  let f j:=e (P.coeff j*x^j)
  have eh j : ‖f j‖ = ‖e (P.coeff j)‖ * ‖e x‖ ^ j:=by simp [f,norm_mul]
  have ne {j k:ℕ} (l:j<k) (hk:k<d) (pk:0 < ‖f k‖) :
      ‖f j‖ ≠ ‖f k‖ := by
    intro eq
    have rat : ‖e (P.coeff j/P.coeff k)‖ = ‖e x‖ ^ (k - j):=by
      rw [eh] at pk
      rw [map_div₀,norm_div,div_eq_iff (left_ne_zero_of_mul pk.ne')]
      apply mul_right_cancel₀ (pow_pos pos j).ne'
      rw [← eh,eq,eh,mul_comm (_^(k-j)),mul_assoc, ← pow_add,Nat.sub_add_cancel l.le]
    have h:=gap _ (N.div_mem (hP j) (hP k))
      (rat.trans_lt (pow_lt_one₀ pos.le lt (by omega)))
    exact (pow_right_strictAnti₀ pos lt (by omega)).not_ge (rat.symm.trans_le h)
  rw [← eh,eval_eq_sum_range' hd,map_sum]
  obtain ⟨k,hk,h⟩:=Finset.exists_max_image (Finset.range d) (fun j => ‖f j‖)
    ⟨i,Finset.mem_range.mpr hi⟩
  refine (h i (Finset.mem_range.mpr hi)).trans ?_
  by_cases pk:0 < ‖f k‖
  · refine (cp_sum_dominant hk pk fun j hj hn=>(h j hj).lt_of_ne ?_).ge
    rcases hn.lt_or_gt with l|l
    · exact ne l (Finset.mem_range.mp hk) pk
    · exact fun e=>ne l (Finset.mem_range.mp hj) (pk.trans_eq e.symm) e.symm
  exact (not_lt.mp pk).trans (norm_nonneg _)
variable {K:Amb} [NumberField K] {x:ℂ}
lemma Uniform.expand (hx:Uniform K e x) {y:ℂ} (hy:y∈loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P:ℂ[X],(∀ i, ‖e (P.coeff i)‖ ≤ 1) ∧
      ∀ a:Orbit K e,P.eval (rep a x)=rep a y:=by
  classical
  let s:Finset (Orbit K e):=Finset.univ
  let r (a:Orbit K e):=rep a y
  let P:=Lagrange.interpolate s (fun a=>rep a x) r
  have he (a:Orbit K e):P.eval (rep a x)=rep a y :=
    Lagrange.eval_interpolate_at_node _ hx.inj.injOn (Finset.mem_univ a)
  have h0:=he 1
  rw [rep_one hx.mem,rep_one hy] at h0
  have hd:P.degree<s.card:=Lagrange.degree_interpolate_lt _ hx.inj.injOn
  have hP i:P.coeff i∈ur e:=by
    rw [mem_iff_fixed]
    intro g hg
    have h:P.map g.toRingHom=P:=by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hx.inj.injOn
        (degree_map_le.trans_lt hd) hd (fun a _ => ?_)
      let u:inertia e:=⟨g,hg⟩
      rw [he, ← smul_inv_smul u a,rep_smul _ _ hx.mem,rep_smul _ _ hy]
      change (P.map g.toRingHom).eval (g.toRingHom _)=_
      rw [eval_map_apply,he]
      rfl
    exact (coeff_map g.toRingHom i).symm.trans (congrArg (fun Q=>Q.coeff i) h)
  have hdn:P.natDegree < idx K e:=by
    by_cases hz:P=0
    · simpa [hz] using (idx_pos (K:=K) (e:=e))
    rw [natDegree_lt_iff_degree_lt hz]
    simpa only [s,Finset.card_univ,card_orbit] using hd
  refine ⟨P,fun i => ?_,he⟩
  rcases lt_or_ge i (idx K e) with hil|hig
  · have pos:=rad_pos.trans_eq hx.norm.symm
    have lt:=hx.norm.trans_lt rad_lt
    have hb:=term_le _ pos lt
      (fun _ hm hlt=>(ur_bound hm hlt).trans_eq (by rw [hx.norm,rad_pow])) hP hdn hil
    rw [h0,hx.norm] at hb
    by_contra! hn
    have hi' : ‖e (P.coeff i)‖⁻¹≤(p.val:ℝ)⁻¹:=by
      have hv : ‖e (P.coeff i)⁻¹‖ < 1:=by rw [map_inv₀,norm_inv];exact inv_lt_one_of_one_lt₀ hn
      simpa using ur_bound ((ur e).inv_mem (hP i)) hv
    have hr:=pow_right_strictAnti₀ (rad_pos (K:=K) (e:=e)) rad_lt hil
    refine (hi'.trans_lt (rad_pow.symm.trans_lt hr)).not_ge ?_
    rw [← one_div,le_div_iff₀' (zero_lt_one.trans hn)]
    exact hb.trans hi
  · simp [coeff_eq_zero_of_natDegree_lt (hdn.trans_le hig)]
lemma cp_le {a b:cpInt p} (h:a ∣ b) : ‖(b:Cp p)‖ ≤ ‖(a:Cp p)‖ := by
  obtain ⟨z,rfl⟩:=h
  change ‖(a:Cp p)*z‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.property
def Uniform.node (hx:Uniform K e x) (a:Orbit K e):cpInt p :=
  ⟨e (rep a x),(rep_norm a hx.mem).trans_le (hx.norm.trans_le rad_lt.le)⟩
lemma Uniform.node_injective (hx:Uniform K e x):Function.Injective hx.node :=
  fun _ _ h=>hx.inj (e.injective (congrArg Subtype.val h))
lemma Uniform.expand_cp (hx:Uniform K e x) {y:ℂ} (hy:y∈loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P:Polynomial (cpInt p),
      ∀ a,(↑(P.eval (hx.node a):cpInt p):Cp p)=e (rep a y):=by
  obtain ⟨P,hP,h⟩:=hx.expand hy hi
  let i:=algebraMap (cpInt p) (Cp p)
  have hl:P.map e.toRingHom∈lifts i:=(lifts_iff_coeff_lifts ..).mpr (fun j=>by
    rw [coeff_map];exact ⟨⟨_,hP j⟩,rfl⟩)
  obtain ⟨Q,hQ⟩:=(mem_lifts ..).mp hl
  refine ⟨Q,fun a => ?_⟩
  change i _=_
  rw [← eval_map_apply,hQ]
  change (P.map _).eval (e.toRingHom _)=_
  rw [eval_map_apply,h]
  rfl
lemma Uniform.distance_le (hx:Uniform K e x) {y:ℂ} (hy:y∈loc K e)
    (hi : ‖e y‖ ≤ 1) (a b:Orbit K e) :
    ‖e (rep a y) - e (rep b y)‖ ≤ ‖e (rep a x) - e (rep b x)‖ := by
  obtain ⟨P,hP⟩:=hx.expand_cp hy hi
  rw [← hP, ← hP]
  exact cp_le (sub_dvd_eval_sub (hx.node a) (hx.node b) P)
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.RFS.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField
variable {p:Nat.Primes} {K:Amb} [NumberField K] {e:Pad p}
open Real
section
variable {v w:FinEmb K p}
section
omit [NumberField K]
def sep (v w:FinEmb K p):ℝ :=
  ⨆ x:𝓞 K, ‖v x - w x‖
lemma sep_symm (v w:FinEmb K p):sep v w=sep w v :=
  iSup_congr fun _=>norm_sub_rev _ _
private lemma up (v w:FinEmb K p) (x:𝓞 K) : ‖v x - w x‖ ≤ 1:=by
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le (finEmb_norm_le_one ..) (finEmb_norm_le_one ..)
lemma sep_le (v w:FinEmb K p):sep v w≤1 :=
  ciSup_le (up v w)
lemma le_sep (v w:FinEmb K p) (x:𝓞 K) : ‖v x - w x‖ ≤ sep v w :=
  le_ciSup (f:=fun x:𝓞 K => ‖v x - w x‖) ⟨1,by rintro _ ⟨y,rfl⟩;exact up _ _ _⟩ x
lemma contact_eq (v w:FinEmb K p):padContact v w = -log (sep v w) :=
  rfl
lemma contact_self (v:FinEmb K p):padContact v v=0:=by
  simp [padContact]
lemma contact_nonneg (v w:FinEmb K p):0≤padContact v w :=
  neg_nonneg.mpr (log_nonpos ((norm_nonneg _).trans (le_sep v w 0)) (sep_le v w))
end
private lemma outside (h:w∉cluster v):∃ x:𝓞 K, ‖v x - w x‖ = 1:=by
  rw [mem_cluster] at h
  push Not at h
  obtain ⟨x,h⟩:=h
  exact ⟨x,(norm_sub_rev ..).trans (h.antisymm' (up ..))⟩
lemma sep_one (h:w∉cluster v):sep v w=1:=by
  obtain ⟨x,h⟩:=outside h
  exact (sep_le ..).antisymm (h ▸ le_sep v w x)
end
variable {x:ℂ}
lemma Uniform.sep (hx:Uniform K e x) (a b:Orbit K e) :
    sep (emb a) (emb b) = ‖e (rep a x) - e (rep b x)‖ := by
  apply le_antisymm
  · exact ciSup_le fun y=>hx.distance_le (le_loc (y:K).property)
      (finEmb_norm_le_one (padRes K e) y) a b
  · obtain ⟨y,hy⟩:=exists_uniform K e
    exact (hy.distance_le hx.mem (hx.norm.trans_le rad_lt.le) a b).trans (le_sep (emb a) (emb b) y)
lemma sep_orbit_pos {a b:Orbit K e} (h:a≠b):0<sep (emb a) (emb b):=by
  obtain ⟨x,hx⟩:=exists_uniform K e
  rw [hx.sep,norm_pos_iff,sub_ne_zero]
  exact e.injective.ne (hx.inj.ne h)
lemma sep_pos {v w:FinEmb K p} (h:v≠w):0<sep v w:=by
  by_cases hw:w∈cluster v
  · obtain ⟨e,rfl⟩:=padRes_surjective K p v
    obtain ⟨b,rfl⟩:=cluster_iff.mp hw
    rw [← emb_one] at h ⊢
    exact sep_orbit_pos (ne_of_apply_ne _ h)
  · rw [sep_one hw];exact zero_lt_one
lemma sep_attained (v w:FinEmb K p):∃ x:𝓞 K, ‖v x - w x‖ = sep v w:=by
  by_cases hw:w∈cluster v
  · obtain ⟨e,rfl⟩:=padRes_surjective K p v
    obtain ⟨b,rfl⟩:=cluster_iff.mp hw
    obtain ⟨x,hx⟩:=exists_uniform K e
    rw [← emb_one]
    exact ⟨x,(hx.sep 1 b).symm⟩
  · rw [sep_one hw];exact outside hw
def cost (a:Orbit K e):ℝ:=padContact (padRes K e) (emb a)
lemma Uniform.cost (hx:Uniform K e x) (a:Orbit K e) :
    cost a = -log ‖e x - e (rep a x)‖ := by
  rw [Ram.cost, ← emb_one,contact_eq,hx.sep,rep_one hx.mem]
omit [NumberField K] in
lemma cost_nonneg (a:Orbit K e):0≤cost a:=contact_nonneg _ _
omit [NumberField K] in
lemma cost_one:cost (1:Orbit K e)=0:=by
  rw [cost,emb_one,contact_self]
lemma Uniform.sep_pos (hx:Uniform K e x) {a:Orbit K e} (h:a≠1) :
    0 < ‖e x - e (rep a x)‖ := by
  have hp:=sep_orbit_pos h.symm
  rwa [hx.sep,rep_one hx.mem] at hp
lemma cost_lb {a:Orbit K e} (h:a≠1):log p.val/idx K e≤cost a:=by
  obtain ⟨x,hx⟩:=exists_uniform K e
  rw [hx.cost,le_neg, ← neg_div, ← log_exp (-log p.val/idx K e)]
  refine log_le_log (hx.sep_pos h) ?_
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg,rep_norm a hx.mem,hx.norm,max_self]
  exact le_rfl
lemma diff_eq (K:Amb) [NumberField K] (e:Pad p) :
    localDiff K e = ∑ a:Orbit K e,cost a:=by
  rw [localDiff,localDiffAt,finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective _ emb_injective _ _ (fun w hw => ?_) (fun _=>rfl)).symm
  rw [contact_eq,sep_one (fun h=>hw (cluster_iff.mp h)),log_one,neg_zero]
lemma diff_nonneg (K:Amb) [NumberField K] (e:Pad p):0≤localDiff K e:=by
  rw [diff_eq]
  exact Finset.sum_nonneg fun _ _=>cost_nonneg _
lemma diff_zero_of (h:∀ a:Orbit K e,a=1):localDiff K e=0:=by
  rw [diff_eq]
  exact Finset.sum_eq_zero fun a _=>by rw [h a,cost_one]
lemma diff_lb (h:∃ a:Orbit K e,a≠1):log p.val/2≤localDiff K e:=by
  classical
  have h2:2 ≤ idx K e:=by
    rw [← card_orbit]
    obtain ⟨a,ha⟩:=h
    have:Nontrivial (Orbit K e):=⟨a,1,ha⟩
    exact Fintype.one_lt_card
  have hp:=log_pos (show (1:ℝ)<p.val by exact_mod_cast p.property.one_lt)
  rw [diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1:Orbit K e)),cost_one,zero_add]
  refine le_trans ?_ (Finset.sum_le_sum (fun a ha=>cost_lb (Finset.ne_of_mem_erase ha)))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,card_orbit,Nat.cast_sub (by omega),Nat.cast_one, ← mul_div_assoc]
  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr idx_pos)]
  nlinarith [show (2:ℝ) ≤ idx K e by exact_mod_cast h2]
lemma diff_zero_iff:localDiff K e=0 ↔ ∀ g∈inertia e,Fixes g K:=by
  constructor
  · intro h g hg
    suffices mk K (⟨g,hg⟩:inertia e)=1 from mk_eq_one.mp this
    by_contra ne
    have hp:=log_pos (show (1:ℝ)<p.val by exact_mod_cast p.property.one_lt)
    have:=diff_lb ⟨_,ne⟩
    linarith
  · intro h
    apply diff_zero_of
    intro a
    rw [← mk_out a,mk_eq_one]
    exact h _ a.out.property
end OAI.NumberTheory.RFS.Ram
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
open OAI.NumberTheory.RankCircuits.NSA.Oracle
namespace Tickets
def bounded:Submodule ℝ Reader:={
  carrier:={f | ∃ b, ∀ w, |f w| ≤ b}
  zero_mem':=⟨0,by simp⟩
  , add_mem':=by
    rintro f g ⟨a,h⟩ ⟨b,k⟩
    exact ⟨a+b,fun w=>(abs_add_le ..).trans (add_le_add (h w) (k w))⟩
  smul_mem':=by
    rintro a f ⟨b,h⟩
    refine ⟨|a| * b,fun w => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (h w) (abs_nonneg _)
}
def clamp:Reader →ₗ[ℝ] Reader :=
  bounded.subtype.comp bounded.subtype.leftInverse
lemma clamp_bounded (f):∃ b, ∀ w, |clamp f w| ≤ b :=
  (bounded.subtype.leftInverse f).property
lemma clamp_eq (f) (h:f∈bounded):clamp f=f :=
  congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj bounded.ker_subtype ⟨f,h⟩)
variable (p:ℝ)
def run (w:World):Point Reader:=fun f=>p - clamp f w
def desk:Desk Reader where
  domain:=Set.Icc (fun f=>p-(clamp_bounded f).choose) (fun f=>p+(clamp_bounded f).choose)
  compact:=isCompact_Icc
  convex:=convex_Icc _ _
lemma mem_domain (w):run p w∈(desk p).domain:=by
  constructor <;> intro f
  · exact sub_le_sub_left (le_of_abs_le ((clamp_bounded f).choose_spec w)) p
  · unfold run
    have:=(clamp_bounded f).choose_spec w
    linarith [neg_abs_le (clamp f w)]
def filterCell (A:Set World):Cell Reader where
  zone:=closedConvexHull ℝ (run p '' A)
  closed:=isClosed_closedConvexHull
  convex:=convex_closedConvexHull
variable {A:Set World} {x:Point Reader}
private lemma rule (h:x∈(filterCell p A).zone)
    (f:Point Reader →ₗ[ℝ] ℝ) {b} (cp:Continuous f)
    (hw:∀ w∈A,f (run p w)=b):f x=b:=by
  have:run p '' A ⊆ f ⁻¹' ({b}:Set ℝ):=by
    rintro _ ⟨w,a,rfl⟩;exact hw w a
  exact closedConvexHull_min this ((convex_singleton _).linear_preimage f)
    (isClosed_singleton.preimage cp) h
private abbrev π (f:Reader):Point Reader →ₗ[ℝ] ℝ:=LinearMap.proj f
lemma realizes (h:x∈(filterCell p A).zone) :
    ∃ σ:Form,Supports σ (· ∈ A) ∧ ∀ f,σ f=p - x f:=by
  have add (f g):p - x (f+g)=(p-x f)+(p-x g):=by
    have:x (f+g) - (x f+x g) = -p :=
      rule p h (π (f+g) - (π f+π g))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _))) (by
          intro w _
          simp [π,run]
          ring)
    linarith
  have mul (c:ℝ) f:p - x (c•f)=c*(p-x f):=by
    have:x (c•f) - c*x f=p - c*p :=
      rule p h (π (c•f) - c•π f)
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _))) (by
          intro w _
          simp [π,run]
          ring)
    linarith
  refine ⟨⟨⟨fun f=>p - x f,add⟩,mul⟩,⟨?_,?_⟩,fun _=>rfl⟩
  · intro c
    let f:Reader:=fun _=>c
    have:x f=p-c :=
      rule p h (π f) (continuous_apply _) (fun w _ =>
        congrArg (fun g:Reader=>p - g w)
          (clamp_eq _ ⟨|c|,fun _=>le_rfl⟩))
    change p - x f=c;rw [this];ring
  · intro f b hb hp
    have:run p '' A ⊆ π f ⁻¹' Set.Iic p:=by
      rintro _ ⟨w,a,rfl⟩
      change p - clamp f w≤p
      rw [clamp_eq _ ⟨b,hb⟩]
      exact sub_le_self _ (hp w a)
    exact sub_nonneg.mpr (closedConvexHull_min this
      ((convex_Iic _).linear_preimage (π f)) (isClosed_Iic.preimage (continuous_apply _)) h)
variable (width:ℝ) (N:ℕ)
def holds (t:World):=filterCell p {w | (w.card:ℝ)≤width∧t ⊆ w}
def base:Ledger Reader :=
  {c | ∃ t:World,t.card≤N∧c=holds p width t}
lemma honored {L} (b:base p width N ⊆ L) (t:World) (wt:t.card≤N) :
    (desk p).Ded L 1 (fun x =>
      ∃ σ:Form,Supports σ (fun w=>(w.card:ℝ)≤width∧t ⊆ w) ∧
        ∀ f,σ f=p - x f) :=
  (Desk.ax (b ⟨t,wt,rfl⟩)).implies (fun _ h=>realizes p h)
lemma feasible {n:ℕ} (h:(n:ℝ)*N≤width) :
    (desk p).Viable (base p width N) n:=by
  rintro ⟨s,sub,w,no⟩
  choose t wt ht using fun c:s=>sub c.property
  let z:=univ.biUnion t
  have wz:z.card≤n*N:=by
    refine (card_biUnion_le_card_mul _ _ _ (fun c _=>wt c)).trans ?_
    rw [card_univ,Fintype.card_coe]
    gcongr
  refine no (run p z) ⟨mem_domain ..,?_⟩
  intro c hc
  rw [show c=holds p width (t ⟨c,hc⟩) from ht ⟨c,hc⟩]
  exact subset_closedConvexHull ⟨z,⟨le_trans (by exact_mod_cast wz) h,
    subset_biUnion_of_mem _ (mem_univ _)⟩,rfl⟩
end Tickets
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
abbrev Call:=Row K×s.Key
def focus (j:s.Call):Arch K:=j.1.embedding
def t (j:s.Call):=20*s.g+s.fare j.1 j.2
lemma precise (j):20*s.g ≤ s.t j :=
  le_add_of_nonneg_right (s.fare_nonneg ..)
def thin (j:s.Call):Bool :=
  !s.soft && decide (s.fare j.1 j.2≤100*s.g)
lemma thin_iff (j):s.thin j=true↔s.soft=false∧s.fare j.1 j.2≤100*s.g:=by
  simp [thin]
lemma budget [IsTotallyComplex K] :
    ∑ j,exp (-(s.t j))≤dim K*s.L*exp (-s.g)/2:=by
  have hrow (v:Row K) : ∑ i,exp (-(s.t (v,i))) ≤ s.L*exp (-s.g)/2:=by
    simp only [t,neg_add,exp_add, ← Finset.mul_sum]
    calc
      _≤exp (-(20*s.g))*(s.L*exp s.g) :=
        mul_le_mul_of_nonneg_left (s.fares v) (exp_pos _).le
      _=s.L*exp (-19*s.g):=by rw [mul_left_comm, ← exp_add];ring_nf
      _≤_:=by
        rw [mul_div_assoc]
        have:2*exp (-19*s.g)≤exp (-s.g):=soak (by linarith [s.huge])
        gcongr
        linarith
  rw [Fintype.sum_prod_type]
  apply (Finset.sum_le_sum (fun v _=>hrow v)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_div_assoc, ← mul_assoc]
  gcongr
  exact row_count
def margin (special:Bool) :=
  (s.L:ℝ)*(if s.soft && !special then s.C*s.g else exp (-s.g))
lemma useful (sp):s.L*exp (-s.g) ≤ s.margin sp:=by
  unfold margin
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split
  · apply (exp_le_one_iff.mpr (by linarith [s.g0])).trans
    exact one_le_mul_of_one_le_of_one_le (by linarith [s.largeC,s.hA]) (by linarith [s.huge])
  · exact le_rfl
lemma margin_pos (sp):0<s.margin sp :=
  lt_of_lt_of_le (mul_pos (by exact_mod_cast s.lpos) (exp_pos _)) (s.useful sp)
def allowance (sp:Bool) (j:s.Call) :=
  tokError s.m s.A (s.t j) (sp || s.thin j)
lemma allowance_le (sp) (j:s.Call) :
    s.allowance sp j ≤
    s.margin sp/2 - 10*s.g+3*s.M*s.fare j.1 j.2:=by
  have hm:0<s.M:=by linarith [s.hM]
  have hf:=s.fare_nonneg j.1 j.2
  have hg:=s.g0
  unfold allowance tokError
  split
  · have em:2*exp (-(s.t j))≤exp (-s.g):=soak (by linarith [s.precise j,s.huge])
    have h:=(mul_le_mul s.mL em (by positivity) (by positivity)).trans (s.useful sp)
    linarith [mul_nonneg hm.le hf,s.precise j]
  · rename_i notThin
    have hsp:sp=false:=by cases sp <;> simp_all only [Bool.true_or,not_true_eq_false]
    have ha:=s.A0
    have htg:s.g ≤ s.M*s.g:=le_mul_of_one_le_left hg.le s.hM
    have hc:100*s.M*s.g ≤ s.margin sp∨100*s.g<s.fare j.1 j.2:=by
      cases hs:s.soft
      · right
        by_contra! he
        exact notThin (by rw [(s.thin_iff j).mpr ⟨hs,he⟩,Bool.or_true])
      · left
        simp [margin,hs,hsp]
        rw [M,mul_comm s.A,mul_left_comm,mul_assoc]
        gcongr
        linarith [s.largeC]
    calc
      _≤(s.A*s.L)*s.t j:=by
        have:0 ≤ s.t j:=by linarith [s.precise j]
        gcongr
        exact_mod_cast s.scale.lower
      _=s.M*(20*s.g+s.fare j.1 j.2):=rfl
      _≤_:=by
        rcases hc with h|h
        · linarith [mul_nonneg hm.le hf]
        · linarith [mul_le_mul_of_nonneg_left h.le hm.le,s.margin_pos sp]
def raw (e:s.Call→K) (v:Row K) :=
  ∑ i,s.coeff i*e (v,i)
lemma raw_half (e) (he:∀ j,Half (e j)) (v):Half (s.raw e v) :=
  Half.sum (fun i _=>(s.coeff_half i).mul (he _))
lemma raw_small [IsTotallyComplex K] (sp) (e:s.Call→K)
    (he:∀ j, ‖s.focus j (e j)‖ ≤ exp (s.allowance sp j)) (σ:Arch K) :
    ‖σ (s.raw e (row σ))‖ ≤ s.L*exp (s.W+s.margin sp/2 - 9*s.g):=by
  let z:=s.W+s.margin sp/2 - 10*s.g
  have bill (i) :
      ‖σ (s.coeff i*e (row σ,i))‖ ≤ exp z*exp (-(s.fare (row σ) i)):=by
    have hh:=he (row σ,i)
    rw [focus,InfinitePlace.norm_embedding_eq] at hh
    change ‖σ _‖ ≤ _ at hh
    rw [map_mul,norm_mul]
    apply (mul_le_mul (s.coeff_small σ i) hh (norm_nonneg _) (exp_pos _).le).trans
    rw [← exp_add, ← exp_add,exp_le_exp]
    have h:=s.allowance_le sp (row σ,i)
    have hM:=le_mul_of_one_le_left (s.fare_nonneg (row σ) i) s.hM
    dsimp [z] at h ⊢
    linarith
  rw [raw,map_sum]
  apply (norm_sum_le_of_le _ (fun i _=>bill i)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (s.fares _) (exp_pos z).le).trans_eq
  rw [mul_left_comm, ← exp_add]
  unfold z;ring_nf
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta.Moments
open Real Set MeasureTheory
lemma pow (n m:ℕ) :
    Moment n (fun x:ℝ↦x^m) (((n:ℝ)+2)*((n:ℝ)+1)/(n+m+1)) where
  cont:=by fun_prop
  val:=by
    simp [← pow_add,integral_pow,div_eq_mul_inv]
lemma unit (n:ℕ):Moment n (fun _↦(1:ℝ)) (n+2):=by
  simpa [mul_div_cancel_right₀ _ (show ((n:ℝ)+1)≠0 by positivity)] using pow n 0
lemma linear (n:ℕ):Moment n (fun x↦(x:ℝ)) (n+1):=by
  simpa using ((pow n 1).reval (b:=(n:ℝ)+1) (by push_cast;grind))
lemma line (n:ℕ):Moment n (fun x↦(1-x:ℝ)) 1 :=
  ((unit n).sub (linear n)).reval (by norm_num)
private lemma continuous_power_log (n:ℕ) (hn:0<n) :
    Continuous (fun x:ℝ↦x^n*log x):=by
  cases n with
  | zero=>cases hn
  | succ n =>
    simp only [pow_succ,mul_assoc]
    exact (continuous_id'.pow n).mul continuous_mul_log
private lemma integral_power_log (n:ℕ) (hn:0<n) :
    ∫ x in (0:ℝ)..1,x^n*log x = -1/(n+1:ℝ)^2:=by
  have hd (x) (hx:x∈Ioo (0:ℝ) 1):HasDerivAt (fun x↦x^(n+1)*log x)
      ((n+1:ℝ)*(x^n*log x)+x^n) x:=by
    refine ((hasDerivAt_pow (n+1) x).mul (Real.hasDerivAt_log hx.1.ne')).congr_deriv ?_
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    grind
  have h₁:=((continuous_power_log n hn).intervalIntegrable 0 1 (μ:=volume)).const_mul
    (n+1:ℝ)
  have h₂:IntervalIntegrable (fun x↦x^n) volume (0:ℝ) 1 :=  (continuous_id'.pow n).intervalIntegrable (0:ℝ) 1 (μ:=volume)
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_power_log (n+1) (by omega)).continuousOn hd (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,integral_pow] at h
  simp at h
  grind
lemma entropy (n:ℕ):Moment n (fun x↦x*log x) (-((n+1)/(n+2))) where
  cont:=((continuous_id'.pow n).mul continuous_mul_log).continuousOn
  val:=by
    simp only [RCLike.ofReal_real_eq_id,id_eq, ← mul_assoc, ← pow_succ]
    rw [integral_power_log _ (by omega)]
    push_cast
    grind
lemma poleTerm (n:ℕ) (hn:0<n) :
    Moment n (fun x↦(1-x)*log x) (-(1/(n+1)+1/(n+2))):=by
  have hl:Moment n log (-((n+2)/(n+1))) :=
    ⟨(continuous_power_log n hn).continuousOn,by
      simp [integral_power_log n hn]
      grind⟩
  simp only [sub_mul,one_mul]
  exact (hl.sub (entropy n)).reval (by grind)
lemma ramp (n:ℕ) {c:ℝ} (hc:c∈I) :
    Moment n (fun x↦max (c-x) 0) (c^(n+2)):=by
  have h:Continuous (fun x↦x^n*max (c-x) 0):=by fun_prop
  refine ⟨h.continuousOn,?_⟩
  have h0:(∫ x in c..1,x^n*max (c-x) 0)=0:=by
    rw [intervalIntegral.integral_congr (g:=fun _↦0) ?_]
    · simp
    rw [uIcc_of_le hc.2];exact fun x hx↦by simp [hx.1]
  have hi (m:ℕ):IntervalIntegrable (fun x↦x^m) volume 0 c :=
    (continuous_id'.pow m).intervalIntegrable 0 c
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 c) (h.intervalIntegrable c 1),h0,add_zero,
    intervalIntegral.integral_congr (g:=fun x↦c*x^n - x^(n+1)) ?_,
    intervalIntegral.integral_sub ((hi _).const_mul _) (hi _),
    intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  · simp
    field_simp
    ring
  · rw [uIcc_of_le hc.1]
    intro x hx
    simp only [max_eq_left (sub_nonneg.mpr hx.2)]
    ring
open Complex in
lemma cpow (n:ℕ) {z:ℂ} (hz:0<z.re) :
    Moment n (fun x↦(x:ℂ)^z) (((n:ℂ)+2)*((n:ℂ)+1)/(n+z+1)):=by
  have hn:0<((n:ℂ)+z).re:=by simp;positivity
  have he (x:ℝ):(x:ℂ)^n*(x:ℂ)^z=(x:ℂ)^((n:ℂ)+z):=by
    by_cases hx:x=0
    · simp only [hx,ofReal_zero,zero_cpow (show z≠0 from fun e↦by simp [e] at hz),
        zero_cpow (show (n:ℂ)+z≠0 from fun e↦by simp [e] at hn),mul_zero]
    rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx),Complex.cpow_natCast]
  have hn':(n:ℂ)+z+1≠0:=by intro e;rw [eq_neg_of_add_eq_zero_left e,neg_re,one_re] at hn;linarith
  constructor <;> simp only [RCLike.ofReal_eq_complex_ofReal,he]
  · exact (continuous_ofReal_cpow_const hn).continuousOn
  · rw [integral_cpow (.inl (by linarith))]
    rw [ofReal_zero,ofReal_one,zero_cpow hn',Complex.one_cpow,sub_zero, ← mul_div_assoc,
      mul_one]
end OAI.NumberTheory.RankCircuits.Zeta.Moments
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Scenery
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems
variable (s:Scenery) (r:Shard)
abbrev Stereo:=s.stage.S r
abbrev Raw:Shape (s.stage.g r) :=
  .of _ fun a:s.stage.stock.slot×s.Rows=>s.stage.stock.color a.1
local instance rawGrp:AddCommGroup (s.Raw r).Sig:=(s.Raw r).add
local instance padGrp:AddCommGroup (Shape.pi fun _:s.Pad=>s.Raw r).Sig:=(Shape.pi fun _:s.Pad=>s.Raw r).add
local instance rawMod:Module (s.stage.g r).𝕜 (s.Raw r).Sig:=(s.Raw r).mod
local instance padMod:Module (s.stage.g r).𝕜 (Shape.pi fun _:s.Pad=>s.Raw r).Sig:=(Shape.pi fun _:s.Pad=>s.Raw r).mod
def pick (j:s.Pad):(s.Stereo r).Hom (s.Raw r) where
  toFun x z:=x (z.1,j,z.2)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def pack:(s.Stereo r).Iso (.pi fun _:s.Pad=>s.Raw r) where
  toFun x j:=s.pick r j x
  invFun v z:=v z.2.1 (z.1,z.2.2)
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
@[simp] theorem raw_vol:(s.Raw r).vol=s.dial.width:=by
  have h:=Shape.vol_eq_of_iso (s.pack r)
  rw [Shape.vol_pi,Stage.vol,finsum_eq_sum_of_fintype,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,Fintype.card_fin] at h
  exact mul_left_cancel₀ s.stage.ratio_pos.ne' h.symm
def poke (j:s.Pad):(s.Raw r).Hom (s.Stereo r) where
  toFun x z:=if z.2.1=j then x (z.1,z.2.2) else 0
  map_add' _ _:=by
    funext z;by_cases h:z.2.1=j <;> simp [h] <;> rfl
  map_smul' _ _:=by
    funext z;by_cases h:z.2.1=j <;> simp [h] <;> rfl
lemma pick_coord (j x i t) :
    (s.Raw r).coord (s.pick r j x) (i,t)=(s.Stereo r).coord x (i,j,t):=rfl
lemma poke_coord (j x i k t) :
    (s.Stereo r).coord (s.poke r j x) (i,k,t) =
      if k=j then (s.Raw r).coord x (i,t) else 0:=by
  change Layer.get _ _ (if k=j then x (i,t) else 0)=_
  split; · rfl
  exact map_zero _
lemma pick_poke (j) :
    (s.pick r j).comp (s.poke r j)=LinearMap.id:=by
  apply LinearMap.ext
  intro x;apply (s.Raw r).coord.injective
  funext t;obtain ⟨i,t⟩:=t
  rw [LinearMap.comp_apply,pick_coord,s.poke_coord r j x i j t,ite_eq_left rfl,LinearMap.id_apply]
abbrev Beam:=Matrix s.Rows s.Rows ℤ
def strut (M:s.Beam):(s.Raw r).Hom (s.Raw r) :=
  Stage.taps _ (fun z j=>(z.1,j)) (fun z=>M z.2) fun _ _ _=>rfl
lemma strut_coord (M x i j) :
    (s.Raw r).coord (s.strut r M x) (i,j) =
      ∑ᶠ k,M j k•(s.Raw r).coord x (i,k):=by
  simp [strut,Stage.taps]
lemma strut_one [DecidableEq s.Rows] :
    s.strut r 1=LinearMap.id:=by
  let:=Fintype.ofFinite s.Rows
  apply LinearMap.ext
  intro x;apply (s.Raw r).coord.injective
  funext t;obtain ⟨i,j⟩:=t
  rw [strut_coord];simp [Matrix.one_apply,finsum_eq_sum_of_fintype,ite_smul]
lemma strut_add (M N) :
    s.strut r (M+N)=s.strut r M+s.strut r N:=by
  let:=Fintype.ofFinite s.Rows
  apply LinearMap.ext
  intro x;apply (s.Raw r).coord.injective
  funext t;obtain ⟨i,j⟩:=t
  simp -proj only [LinearMap.add_apply,map_add,Pi.add_apply,strut_coord,Matrix.add_apply,add_smul,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
lemma strut_mul [Fintype s.Rows] (M N) :
    s.strut r (M*N)=(s.strut r M).comp (s.strut r N):=by
  apply LinearMap.ext
  intro x;apply (s.Raw r).coord.injective
  funext t;obtain ⟨i,j⟩:=t
  simp -proj only [LinearMap.comp_apply,strut_coord,finsum_eq_sum_of_fintype,
    Matrix.mul_apply,Finset.smul_sum,Finset.sum_smul,mul_smul]
  exact Finset.sum_comm
def block (j k:s.Pad) (M:s.Beam):s.stage.D→s.stage.D→ℤ :=
  fun z t=>if z.1=j then if t.1=k then M z.2 t.2 else 0 else 0
lemma block_eq (j k M) :
    s.stage.laneMul r (s.block j k M) =
      (s.poke r j).comp ((s.strut r M).comp (s.pick r k)):=by
  let:=Fintype.ofFinite s.Rows
  apply LinearMap.ext
  intro x;apply (s.Stereo r).coord.injective
  funext z;obtain ⟨i,l,u⟩:=z
  simp -proj only [LinearMap.comp_apply,Stage.laneMul_coord,poke_coord,strut_coord,pick_coord,
    finsum_eq_sum_of_fintype]
  change (∑ᶠ k1:s.Pad×s.Rows,s.block j k M (l,u) k1•(s.Stereo r).coord x (i,k1))=_
  rw [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_prod_type]
  by_cases h:l=j
  · rw [Finset.sum_eq_single k]
    · simp [block,h]
    · intro b _ hb;simp [block,hb]
    · simp
  · simp [block,h]
end OAI.NumberTheory.EllipticRank.Casting.Scenery
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {c:Clock G}
def phaseShift (c:Clock G) (a b:HFin c.N) (i:(fixed ℕ)):(fixed ℤ) :=
  (hval a:(fixed ℤ))*i+(hval b:(fixed ℤ))*(i:(fixed ℤ))^2
variable {X Z:C.Obj} {I:NSA.Obj.{0}} [G.Small I]
def echo (v:Beat c Z) (num:(Arr I (fixed ℕ)))
    (f:I→(HX.Hom X Z)) (a b:HFin c.N):HX.Hom X Z :=
  HX.Hom.sum fun i=>(v.w (phaseShift c a b (num i))).comp (f i)
def Synchrony (c:Clock G) (C:HX G kx):Prop :=
  ∀ [G.Small (HFin c.N)] [Nonempty (HFin c.N)],
  ∀ {X Z:C.Obj} {I:NSA.Obj.{0}} [G.Small I]
    (u:Beat c X) (v:Beat c Z) (num:(Arr I (fixed ℕ)))
    (f:I→(HX.Hom X Z)) (U:X.Sub),
    (∀ i j,num i=num j→i=j) →
    (∀ i,(Grow ((c.q:(fixed ℝ))) ((num i:(fixed ℝ))) 1)) →
    Legal f→(∀ i,u.Locks v (f i))→u.Stable U→(Grow c.d U.dim 1) →
    ∀ j,(AlmostLE c.d (((f j).image U).dim) (ravg fun a=>ravg fun b=>((echo v num f a b).image U).dim))
end OAI.NumberTheory.EllipticRank.SAM
end
