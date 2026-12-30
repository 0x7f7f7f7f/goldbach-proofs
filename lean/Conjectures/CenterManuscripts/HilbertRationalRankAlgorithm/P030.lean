import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Sharp_Payload_Residue
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P029
import Mathlib
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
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
namespace OAI.NumberTheory.RankCircuits.Sharp
structure Knife where
  t:ℝ
  eta:ℝ
  pos:0<eta
  left:eta<t
  right:t+eta<1
namespace Knife
open Real Filter Stage
variable (d:Knife)
def g (k:ℤ):=exp (k*(d.eta/8))
lemma g_pos (k):0<d.g k:=exp_pos _
lemma g_mono:StrictMono d.g :=
  fun _ _ h=>exp_lt_exp.mpr (by (rify at *; nlinarith [d.pos]))
lemma g_step (k):d.g k≤d.g (k+1):=d.g_mono.monotone (by omega)
lemma g_upper (k):d.g (k+1)≤d.g k+d.eta/4*d.g k:=by
  have e:exp (d.eta/8)≤1+d.eta/4:=by
    have e:=add_one_le_exp (-(d.eta/8))
    rw [exp_neg] at e
    (field_simp at *; nlinarith [d.pos,d.left,d.right,exp_pos (d.eta/8)])
  unfold g
  rw [Int.cast_add,Int.cast_one,add_mul,one_mul,exp_add]
  (field_simp;linarith [exp_pos ((k:ℝ)*(d.eta/8))])
def threshold (k j:ℤ):=d.t*d.g k - (1-d.t)*d.g j
def lo (r:ℝ):=(d.t-d.eta)*r
def hi (r:ℝ):=(d.t+d.eta)*r
variable {a b r:ℝ}
lemma lo_pos (hr:0<r):0<d.lo r:=by unfold lo;nlinarith [d.left]
lemma sep (hr:0<r):d.lo r<d.hi r:=by unfold lo hi;(gcongr <;> linarith [d.pos])
lemma hi_pos (hr:0<r):0<d.hi r:=(d.lo_pos hr).trans (d.sep hr)
lemma room (hr:0<r):d.hi r<r:=by unfold hi;nlinarith [d.right]
lemma threshold_lt (hr:0<r) (ha:0≤a) (hb:0≤b) (e:a+b=r)
    (h:d.hi r≤a) (k j) :
    d.threshold k j*r<d.g k*a + -d.g (j+1)*b:=by
  subst r
  unfold hi at h
  unfold threshold
  (have u:=mul_le_mul_of_nonneg_right h (d.g_pos k).le;have v:=mul_le_mul_of_nonneg_right h (d.g_pos j).le;have w:=mul_le_mul_of_nonneg_right (d.g_upper j) hb;linarith [mul_pos (mul_pos d.pos hr) (d.g_pos k),mul_nonneg (mul_nonneg d.pos.le ha) (d.g_pos j).le,mul_nonneg (mul_nonneg d.pos.le hb) (d.g_pos j).le])
lemma threshold_gt (hr:0<r) (ha:0≤a) (hb:0≤b) (e:a+b=r)
    (h:a≤d.lo r) (k j) :
    -(-d.g (k+1)*a+d.g j*b)<d.threshold k j*r:=by
  subst r
  unfold lo at h
  unfold threshold
  (have u:=mul_le_mul_of_nonneg_right h (d.g_pos k).le;have v:=mul_le_mul_of_nonneg_right h (d.g_pos j).le;have w:=mul_le_mul_of_nonneg_right (d.g_upper k) ha;linarith [mul_pos (mul_pos d.pos hr) (d.g_pos j),mul_nonneg (mul_nonneg d.pos.le ha) (d.g_pos k).le,mul_nonneg (mul_nonneg d.pos.le hb) (d.g_pos k).le])
def north:=(Line.base spindle).turn
def south (u:Bool):=(north u).away
def line (u:Bool):=(north u).meet
@[simp] lemma axis_north (u):(north u).axis=spindle:=by simp [north]
@[simp] lemma axis_south (u v):(south u v).axis=spindle:=by simp [south]
@[simp] lemma axis_line (u v):(line u v).axis=spindle:=by simp [line]
def board (N:ℕ):=Finset.Ico (-(N:ℤ)) (N:ℤ)
lemma board_mono:Monotone board :=
  fun _ _ h=>Finset.Ico_subset_Ico (by omega) (by omega)
variable {K:Type} [Field K]
section
variable (R:Stage K)
def partX (u v:Bool) (k:ℤ) (x:R.A) :=
  R.box (line u v) (d.g k) (d.g (k+1)) (R.high (north u) 0 x)
def partY (u v:Bool) (j:ℤ) (y:R.A) :=
  R.box (-line u v) (d.g j) (d.g (j+1)) (R.high (south u v) 0 y)
def gate (u v:Bool) (k j:ℤ) (x y:R.A) :=
  R.high (line u v) (d.threshold k j) (x*y)
def geo (N:ℕ) (x y:R.A) :=
  ∑ u, ∑ v, ∑ k∈board N, ∑ j∈board N,
    d.gate R u v k j (d.partX R u v k x) (d.partY R u v j y)
lemma partX_blade (u v k):R.Blade (d.partX R u v k) :=
  (blade_box (axis_line u v) _ _).comp (.high (axis_north u) _)
lemma partY_blade (u v j):R.Blade (d.partY R u v j) :=
  (blade_box (l := -line u v) (by simp) _ _).comp (.high (axis_south u v) _)
lemma gate_form (u v k j):R.Form (d.gate R u v k j) :=
  Form.mul.post (.high (axis_line _ _) _)
lemma geo_form (N):R.Form (d.geo R N) :=
  Form.sum (fun _=>Form.sum (fun _=>Form.sum (fun _=>Form.sum (fun _ =>
    (d.gate_form ..).pre (d.partX_blade ..) (d.partY_blade ..)) _) _) _) _
end
variable {R:Stage K}
def select (N:ℕ) (p:R.Point) (x y:R.A) :=
  p.e (
    R.above (d.hi p.r) x*y
    + d.geo R N (R.above (d.lo p.r) x - R.above (d.hi p.r) x) y)
variable (N:ℕ) (p:R.Point) {x:R.A}
lemma form:R.Form (d.select N p):=by
  have l:=Blade.above (R:=R) (d.lo_pos p.pos).ne'
  have h:=Blade.above (R:=R) (d.hi_pos p.pos).ne'
  exact ((Form.mul.pre h .id).plus ((d.geo_form R N).pre (l.minus h) .id)).post (.slice p.i)
lemma rate (x y):R.Rate p.r (d.select N p x y):=p.loc _
lemma top (h:R.Gt (d.hi p.r) x) (y:R.A):d.select N p x y=p.e (x*y):=by
  have l:=(h.ge (d.hi_pos p.pos).ne').gt (d.sep p.pos)
  rw [select,l.above_eq (d.lo_pos p.pos).ne',h.above_eq (d.hi_pos p.pos).ne',sub_self,
    (d.geo_form R N).zero1,add_zero]
lemma bottom (h:R.Lt (d.lo p.r) x) (y:R.A):d.select N p x y=0:=by
  have g:=(h.le (d.lo_pos p.pos).ne').lt (d.sep p.pos)
  rw [select,h.above_zero (d.lo_pos p.pos).ne',g.above_zero (d.hi_pos p.pos).ne',sub_self,
    (d.geo_form R N).zero1,zero_mul,add_zero,map_zero]
lemma middle (l:R.Gt (d.lo p.r) x) (h:R.Lt (d.hi p.r) x) (y:R.A) :
    d.select N p x y=p.e (d.geo R N x y):=by
  rw [select,l.above_eq (d.lo_pos p.pos).ne',h.above_zero (d.hi_pos p.pos).ne',sub_zero,
    zero_mul,zero_add]
lemma raw (hx:R.Rate a x) (h:d.hi p.r<a) (y):d.select N p x y=p.e (x*y) :=
  d.top N p (hx.ge.gt h) y
lemma zero (hx:R.Rate a x) (h:a<d.lo p.r) (y):d.select N p x y=0 :=
  d.bottom N p (hx.le.lt h) y
private lemma side {i:R.I} {c:ℝ} (hi:R.At i a) (hc:c≠0) (z:R.A) :
    (a≤c∧R.Lt c (R.slice i z))∨(c≤a∧R.Gt c (R.slice i z)):=by
  rcases lt_trichotomy a c with h|rfl|h
  · exact .inl ⟨h.le,(hi.le z).lt h⟩
  · exact (R.decides i a hc).imp
      (fun g=>⟨le_rfl,fun _=>(g z).eq⟩) (fun g=>⟨le_rfl,fun _=>(g z).eq⟩)
  · exact .inr ⟨h.le,(hi.ge z).gt h⟩
lemma cases_slice {i:R.I} (hi:R.At i a) (x y) :
    (d.hi p.r≤a∧d.select N p (R.slice i x) y=p.e (R.slice i x*y)) ∨
    (a≤d.lo p.r∧d.select N p (R.slice i x) y=0) ∨
    (d.lo p.r≤a∧a≤d.hi p.r ∧
      d.select N p (R.slice i x) y=p.e (d.geo R N (R.slice i x) y)):=by
  rcases side hi (d.lo_pos p.pos).ne' x with ⟨ha,h⟩|⟨ha,h⟩
  · exact .inr (.inl ⟨ha,d.bottom N p h y⟩)
  rcases side hi (d.hi_pos p.pos).ne' x with ⟨ha',g⟩|⟨ha',g⟩
  · exact .inr (.inr ⟨ha,ha',d.middle N p h g y⟩)
  · exact .inl ⟨ha',d.top N p g y⟩
lemma double {x y:R.A} (hx:R.Pos x) (hy:R.Pos y) :
    R.Double p.r (fun i j=>d.select N p (R.slice i x) (R.slice j y))
      (d.select N p x y) :=
  (d.form N p).double (d.rate N p) hx hy
lemma unit (hx:R.Pos x):d.select N p x 1=p.e x:=by
  apply Eq.trans (b:=p.e (x*1)) _ (by rw [mul_one])
  refine (d.double N p hx R.rate_one.ge).eq_of
    ((Form.mul.post (.slice p.i)).double (fun _ _=>p.loc _) hx R.rate_one.ge) ?_
  intro i j a b h
  change d.select _ _ _ _=p.e (R.slice i x*R.slice j 1)
  by_cases hz:R.slice j 1=0
  · rw [hz,(d.form N p).zero2,mul_zero,map_zero]
  · have e:=(h.right 1).unique (R.rate_one.slice j) hz
    exact d.raw N p (h.left x) (by linarith [h.eq,d.room p.pos]) _
def Cuts (x y z:R.A) :=
  ∀ᶠ n in atTop, ∀ p:R.Point,p.e z=d.select n p x y
end Knife
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Knife
open Stage Filter
variable {K:Type} [Field K] {R:Stage K}
structure Range (d:Knife) (n:ℕ) (l:Line) (x:R.A) (f:ℤ→R.A):Prop where
  pos k:R.Pos (f k)
  root k:R.Rooted (f k)
  cut k:R.Matches (R.box l (d.g k) (d.g (k+1))) x (f k)
  off k:k∉board n→f k=0
  sum : ∑ k∈board n,f k=x
structure Scatter (l:Line) (x:R.A) (f:Bool→R.A):Prop where
  cut u:R.Matches (R.high (l.turn u) 0) x (f u)
  sum : ∑ u,f u=x
variable {n:ℕ} {d:Knife}
namespace Range
variable {l:Line} {x:R.A} {f:ℤ→R.A} {a:ℝ} {i:R.I}
lemma low (h:d.Range n l x f) (hi:R.At i a) (ha:0≤a) (k) :
    R.Mark l (d.g k*a) (R.slice i (f k)) :=
  ((h.cut k).low (d.g_step k)).slice (h.root k) hi ha
lemma upper (h:d.Range n l x f) (hi:R.At i a) (ha:0≤a) (k) :
    R.Mark (-l) (-d.g (k+1)*a) (R.slice i (f k)) :=
  ((h.cut k).upper (d.g_step k)).slice (h.root k) hi ha
end Range
structure Prep (d:Knife) (n:ℕ) (x y:R.A) where
  X:Bool→R.A
  Y:Bool→Bool→R.A
  F:Bool→Bool→ℤ→R.A
  G:Bool→Bool→ℤ→R.A
  xs:Scatter (Line.base spindle) x X
  ys u:Scatter (north u).other y (Y u)
  xb u v:d.Range n (line u v) (X u) (F u v)
  yb u v:d.Range n (-line u v) (Y u v) (G u v)
variable {x y:R.A}
namespace Prep
variable (w:d.Prep n x y)
lemma xcut (p:R.Point) (u v k) :
    p.e (w.F u v k)=d.partX R u v k (p.e x) :=
  (w.xs.cut u).trans ((w.xb u v).cut k) p
lemma ycut (p:R.Point) (u v k) :
    p.e (w.G u v k)=d.partY R u v k (p.e y) :=
  ((w.ys u).cut v).trans ((w.yb u v).cut k) p
lemma raw_sum (i j:R.I) :
    (∑ u, ∑ v, ∑ k∈board n, ∑ m∈board n,
      R.slice i (w.F u v k)*R.slice j (w.G u v m)) =
    R.slice i x*R.slice j y:=by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum,(w.xb _ _).sum,(w.yb _ _).sum,
    w.xs.sum,(w.ys _).sum]
def ideal :=
  ∑ u, ∑ v, ∑ k∈board n, ∑ m∈board n,
    d.gate R u v k m (w.F u v k) (w.G u v m)
def pairTerm (i j:R.I) :=
  ∑ u, ∑ v, ∑ k∈board n, ∑ m∈board n,
    d.gate R u v k m (R.slice i (w.F u v k)) (R.slice j (w.G u v m))
lemma double (p:R.Point) :
    R.Double p.r (fun i j=>p.e (w.pairTerm i j)) (p.e w.ideal):=by
  simp only [pairTerm,ideal,map_sum]
  apply Double.sum;intro u
  apply Double.sum;intro v
  apply Double.sum;intro k
  apply Double.sum;intro m
  exact ((d.gate_form ..).post (.slice p.i)).double (fun _ _=>p.loc _)
    ((w.xb u v).pos k) ((w.yb u v).pos m)
variable {i j:R.I} {a b r:ℝ}
lemma top (h:R.Join i j a b r) (hr:0<r) (ha:d.hi r≤a) :
    w.pairTerm i j=R.slice i x*R.slice j y:=by
  unfold pairTerm
  rw [← w.raw_sum]
  refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun m _ => ?_
  have yhi:=(w.yb u v).upper h.right h.nn2 m
  rw [neg_neg] at yhi
  exact ((h.left _).mul (h.right _)).high_eq
    (mark_prod ((w.xb u v).low h.left h.nn1 k) yhi)
    (by rw [h.eq];exact d.threshold_lt hr h.nn1 h.nn2 h.eq ha k m)
lemma bottom (h:R.Join i j a b r) (hr:0<r) (ha:a≤d.lo r) :
    w.pairTerm i j=0:=by
  refine Finset.sum_eq_zero fun u _=>Finset.sum_eq_zero fun v _ =>
    Finset.sum_eq_zero fun k _=>Finset.sum_eq_zero fun m _ => ?_
  exact ((h.left _).mul (h.right _)).high_zero
    (mark_prod ((w.xb u v).upper h.left h.nn1 k) ((w.yb u v).low h.right h.nn2 m))
    (by rw [h.eq];exact d.threshold_gt hr h.nn1 h.nn2 h.eq ha k m)
lemma middle (i j:R.Point) (N:ℕ) (hn:n≤N) :
    w.pairTerm i.i j.i=d.geo R N (i.e x) (j.e y):=by
  unfold geo pairTerm
  simp only [← w.xcut i, ← w.ycut j]
  change (∑ u, ∑ v, ∑ k∈board n, ∑ m∈board n,
    d.gate R u v k m (i.e (w.F u v k)) (j.e (w.G u v m)))=_
  refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _ =>
    Finset.sum_subset_zero_on_sdiff (board_mono hn) ?_ ?_
  · intro k hk
    exact Finset.sum_eq_zero fun m _=>by
      rw [(w.xb u v).off k (Finset.mem_sdiff.mp hk).2,map_zero,(d.gate_form ..).zero1]
  · intro k _
    exact Finset.sum_subset (board_mono hn) fun m _ hm=>by
      rw [(w.yb u v).off m hm,map_zero,(d.gate_form ..).zero2]
lemma cuts_ideal (hx:R.Pos x) (hy:R.Pos y):d.Cuts x y w.ideal:=by
  filter_upwards [eventually_ge_atTop n] with N hn
  intro p
  refine (w.double p).eq_of (d.double N p hx hy) ?_
  intro i j a b h
  rcases d.cases_slice N p h.left x (R.slice j y) with
    ⟨ha,e⟩ | ⟨ha,e⟩ | ⟨alo,ahi,e⟩
  · rw [e,w.top h p.pos ha]
  · rw [e,w.bottom h p.pos ha,map_zero]
  · rw [e]
    exact congrArg p.e (w.middle
      ⟨i,a,(d.lo_pos p.pos).trans_le alo,h.left⟩
      ⟨j,b,by linarith [h.eq,d.room p.pos],h.right⟩ N hn)
lemma cuts (hx:R.Pos x) (hy:R.Pos y) (z:Bool→Bool→ℤ→ℤ→R.A)
    (hz:∀ u v, ∀ k∈board n, ∀ m∈board n,
      R.Matches (R.high (line u v) (d.threshold k m)) (w.F u v k*w.G u v m) (z u v k m)) :
    d.Cuts x y (∑ u, ∑ v, ∑ k∈board n, ∑ m∈board n,z u v k m):=by
  filter_upwards [w.cuts_ideal hx hy] with N h
  intro p
  rw [← h p]
  simp only [ideal,map_sum]
  refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun k hk=>Finset.sum_congr rfl fun m hm =>
      (hz u v k hk m hm p).trans (R.high_slice ..)
end Prep
lemma Cuts.sum {I J:Type} [Fintype I] [Fintype J] {x:I→R.A} {y:J→R.A}
    {z:I→J→R.A} (h:∀ i j,d.Cuts (x i) (y j) (z i j)) (a:I→K) (b:J→K) :
    d.Cuts (∑ i,a i•x i) (∑ j,b j•y j) (∑ i, ∑ j,(a i*b j)•z i j):=by
  unfold Cuts at *
  filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (h i))] with n hn
  intro p
  simp only [map_sum,map_smul,(d.form n p).sum1,(d.form n p).sum2,
    (d.form n p).smul1,(d.form n p).smul2,hn,smul_smul]
end Knife
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Knife
open Real
variable {K:Type} [Field K] {G:Game K} [G.Live]
         {d:Knife} {x y:G.Signal} {p:ℝ}
private def n (p:ℝ) := ⌈exp (4*p)⌉₊
private lemma count (hp:32≤p):2*(n p:ℝ)≤exp (5*p):=by
  have h:4*exp (4*p)≤exp (5*p):=by (have v:=mul_le_mul_of_nonneg_right (show 4≤exp p by linarith [Real.add_one_le_exp p]) (Real.exp_pos (4*p)).le;rw [← Real.exp_add,show p+4*p=5*p by ring] at v;exact v)
  (unfold n;linarith [Nat.ceil_lt_add_one (Real.exp_pos (4*p)).le,Real.add_one_le_exp (4*p)])
private lemma card (hp:32≤p):(board (n p)).card≤exp (5*p):=by
  rw [board,Int.card_Ico]
  (rw [show ((n p:ℤ)- -(n p:ℤ)).toNat=n p+n p by omega,Nat.cast_add];linarith [count hp])
private lemma reach (hp:32≤p) (hd:exp (-p)≤d.eta) :
    d.g (-(n p:ℤ))<exp (-32*(2*p))∧exp (32*(100*p))<d.g (n p):=by
  have h:32*(100*p)<(n p)*(d.eta/8):=by
    (have j:0≤p:=(by linarith);have hy:25600*p<exp (3*p):=(by have i:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤p/2) (show p/2≤exp (p/2) by linarith [Real.add_one_le_exp (p/2)]) 6;rw [← Real.exp_nat_mul,show ((6:ℕ):ℝ)*(p/2)=3*p by norm_num <;> ring] at i;have z:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num:(0:ℝ)≤32) hp 5) j;linarith);have v:=mul_le_mul (Nat.le_ceil (exp (4*p))) hd (Real.exp_pos _).le (Nat.cast_nonneg _);rw [← Real.exp_add,show 4*p+ -p=3*p by ring] at v;unfold n;linarith)
  constructor <;> apply exp_lt_exp.mpr <;> (first | ((rify at *; linarith );done) | (assumption;done))
private lemma makeRange (hp:32≤p) (hd:exp (-p)≤d.eta)
    (hx:Integer (32*(2*p)) x) (l:Line) :
    G.Get (90*p) (fun U =>
      ∃ f:ℤ→G.Signal,(∀ k,Integer (65*(100*p)) (f k)) ∧
        ∀ w∈U,w.Slope l (exp (-32*(2*p))) x →
          d.Range (n p) l (w.e x) (fun k=>w.e (f k))):=by
  have hn:0<n p:=by unfold n;positivity
  have hg:1≤100*p:=by linarith
  have hx':Integer (100*p) x:=hx.mono (by linarith)
  refine ((G.bin hg hx' l d.g d.g_mono.monotone (-(n p:ℤ)) (n p) (by omega)
    (by (push_cast;have h:=Real.exp_le_exp.mpr (show 5*p≤100*p by linarith);linarith [count hp]))).both (Game.Live.compact (G:=G) hg hx' (-l))
      (by linarith) (by linarith)).map ?_
  rintro U ⟨⟨f,sum,off,size,box⟩,up⟩
  refine ⟨f,size,fun w hw low =>
    ⟨fun _=>w.pos _,fun _=>w.root _,?_,?_,?_⟩⟩
  · exact box w hw _ _ (reach hp hd).1 (by rw [neg_neg];exact (reach hp hd).2)
      low (up w hw)
  · exact fun k hk=>by rw [off k hk,map_zero]
  · rw [← map_sum];exact congrArg _ sum
private lemma calls (hp:32≤p)
    (u v:Bool) {f g:ℤ→G.Signal}
    (hf:∀ k,Integer (65*(100*p)) (f k))
    (hg:∀ k,Integer (65*(100*p)) (g k))
    (d:Knife) :
    G.Get (1000*p) (fun U =>
      ∀ k∈board (n p), ∀ j∈board (n p),
        ∃ z,Integer (32*(20000*p)) z ∧
          ∀ w∈U,w.Take (line u v) (d.threshold k j) (f k*g j) z) :=
  Game.Get.batchOn (fun k _=>Game.Get.batchOn (fun j _ =>
    G.take_int (show 1≤20000*p by linarith) (((hf k).mul (hg j)).mono (by linarith)) _ _)
    (2000*p) (by exact (card hp).trans (Real.exp_le_exp.mpr (by linarith))))
    _ (by exact (card hp).trans (Real.exp_le_exp.mpr (by linarith)))
lemma small (hp:32≤p) (hd:exp (-p)≤d.eta)
    (hx:Integer p x) (hy:Integer p y) :
    G.Get p (fun U =>
      ∃ z:G.Signal,Integer (1000000*p) z ∧
        ∀ w∈U,d.Cuts (w.e x) (w.e y) (w.e z)):=by
  have h2:1≤2*p:=by linarith
  refine (G.scatter h2 (hx.mono (by linarith)) (Line.base spindle)).bind (by linarith) ?_
  rintro Ux ⟨X,sx,wx,cx⟩
  refine (Game.Get.pair (fun u =>
    G.scatter h2 (hy.mono (by linarith)) (north u).other)).bind (by linarith) ?_
  intro Uy h
  choose Y sy wy cy using h
  refine (Game.Get.pair (fun u=>Game.Get.pair (fun v =>
    makeRange hp hd (wx u) (line u v)))).bind (by linarith) ?_
  intro Uf h
  choose f wf cf using h
  refine (Game.Get.pair (fun u=>Game.Get.pair (fun v =>
    makeRange hp hd (wy u v) (-line u v)))).bind (by linarith) ?_
  intro Ug h
  choose g wg cg using h
  refine (Game.Get.pair (fun u=>Game.Get.pair (fun v =>
    calls hp u v (wf u v) (wg u v) d))).use (by linarith) ?_
  intro U h ug uf uy ux
  choose! z wz cz using h
  refine ⟨∑ u, ∑ v, ∑ k∈board (n p), ∑ j∈board (n p),z u v k j, ?_,?_⟩
  · exact (Integer.sum_bool (fun u=>Integer.sum_bool (fun v =>
      Integer.sum (fun k hk =>
        Integer.sum (fun j hj=>wz u v k hk j hj) (700000*p) (by exact (card hp).trans (Real.exp_le_exp.mpr (by linarith))))
        (800000*p) (by exact (card hp).trans (Real.exp_le_exp.mpr (by linarith)))))).mono (by linarith)
  intro w hw
  let w':d.Prep (n p) (w.e x) (w.e y) :=
    { X:=fun u=>w.e (X u)
      Y:=fun u v=>w.e (Y u v)
      F:=fun u v k=>w.e (f u v k)
      G:=fun u v k=>w.e (g u v k)
      xs:=⟨fun u=>(cx w (ux hw) u).1,by rw [← map_sum,sx]⟩
      ys:=fun u=>⟨fun v=>(cy u w (uy hw) v).1,by rw [← map_sum,sy]⟩
      xb:=fun u v=>cf u v w (uf hw)
        ((cx w (ux hw) u).2.fork ((north u).fork_meet v))
      yb:=fun u v=>cg u v w (ug hw)
        ((cy u w (uy hw) v).2.fork ((north u).fork_away v)) }
  simp only [map_sum]
  refine w'.cuts (w.pos x) (w.pos y) (fun u v k j=>w.e (z u v k j)) ?_
  intro u v k hk j hj
  have:=cz u v k hk j hj w hw
  unfold Watch.Take at this
  rw [map_mul] at this
  exact this
end Knife
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Encoder
open NumberField
variable {K:Type} [Field K] {x y:K}
namespace Half
lemma integral (x:𝓞 K):Half (x:K) :=
  ⟨0,x,by simp⟩
lemma zero:Half (0:K) :=
  integral (0:𝓞 K)
lemma one:Half (1:K) :=
  integral (1:𝓞 K)
lemma add (hx:Half x) (hy:Half y):Half (x+y):=by
  obtain ⟨m,u,hu⟩:=hx
  obtain ⟨n,v,hv⟩:=hy
  refine ⟨m+n,2^n*u+2^m*v, ?_⟩
  push_cast
  change _=(2:K)^n*(u:K)+2^m*(v:K)
  rw [← hu, ← hv,pow_add];ring
lemma neg (hx:Half x):Half (-x):=by
  obtain ⟨m,u,hu⟩:=hx
  exact ⟨m,-u,by rw [mul_neg,hu];rfl⟩
lemma mul (hx:Half x) (hy:Half y):Half (x*y):=by
  obtain ⟨m,u,hu⟩:=hx
  obtain ⟨n,v,hv⟩:=hy
  exact ⟨m+n,u*v,by rw [pow_add,mul_mul_mul_comm,hu,hv];rfl⟩
def ring (K:Type) [Field K]:Subring K:={
  carrier:={x | Half x}
  zero_mem':=zero
  , add_mem':=add
  neg_mem':=neg
  one_mem':=one
  mul_mem':=mul
}
lemma mem_ring:x∈ring K↔Half x:=Iff.rfl
lemma sub (hx:Half x) (hy:Half y):Half (x-y) :=
  (ring K).sub_mem hx hy
lemma sum {I:Type*} {f:I→K} {s:Finset I} (h:∀ i∈s,Half (f i)) :
    Half (∑ i∈s,f i) :=
  (ring K).sum_mem h
lemma pow (hx:Half x) (n:ℕ):Half (x^n) :=
  (ring K).pow_mem hx n
lemma intCast (n:ℤ):Half (n:K) :=
  intCast_mem (ring K) n
lemma natCast (n:ℕ):Half (n:K) :=
  natCast_mem (ring K) n
lemma inv_two:Half (2⁻¹:K):=by
  by_cases h:(2:K)=0
  · rw [h,inv_zero]
    exact zero
  exact ⟨1,1,by rw [pow_one,mul_inv_cancel₀ h];rfl⟩
lemma div_two (hx:Half x):Half (x/2):=by
  rw [div_eq_mul_inv];exact hx.mul inv_two
lemma zpow_two (n:ℤ):Half ((2:K)^n):=by
  have h:Half (2:K):=natCast 2
  cases n with
  | ofNat n=>simpa using h.pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact inv_two.pow _
lemma eventually (h:Half x) :
    ∀ᶠ n:ℕ in Filter.atTop, ∃ y:𝓞 K,(2:K)^n*x=y:=by
  obtain ⟨m,u,e⟩:=h
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
  refine ⟨2^k*u, ?_⟩
  rw [add_comm m k,pow_add,mul_assoc,e]
  push_cast
  rfl
end Half
end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real NumberField Encoder
variable {K:Type} [Field K] {Ω:Type}
structure Width (z:Zoom K) (w:ℝ) (x:Ω→K):Prop where
  finite:(Set.range x).Finite
  integral i:z.integral (x i)
  norm i σ:z.active σ → ‖σ (x i)‖ ≤ exp w
namespace Encoder.Zoom
def ring (z:Zoom K):Subring K :=
  match z with
  | .wide=>(integralClosure ℤ K).toSubring
  | .focus _=>Half.ring K
lemma mem_ring {z:Zoom K} {x:K}:x∈z.ring↔z.integral x:=by
  cases z with
  | wide =>
    exact ⟨fun h=>⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩
  | focus=>exact Iff.rfl
end Encoder.Zoom
namespace Width
variable {z:Zoom K} {x y:Ω→K} {a b c:ℝ}
def ring (z:Zoom K) (Ω:Type):Subring (Ω→K):={
  carrier:={x | (Set.range x).Finite ∧ ∀ i,x i∈z.ring}
  zero_mem':=⟨Set.finite_range_const,fun _=>z.ring.zero_mem⟩
  one_mem':=⟨Set.finite_range_const,fun _=>z.ring.one_mem⟩
  , add_mem' {x y} hx hy :=
    ⟨(hx.1.add hy.1).subset (by rintro _ ⟨i,rfl⟩;exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩),
      fun i=>z.ring.add_mem (hx.2 i) (hy.2 i)⟩
  mul_mem' {x y} hx hy :=
    ⟨(hx.1.mul hy.1).subset (by rintro _ ⟨i,rfl⟩;exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩),
      fun i=>z.ring.mul_mem (hx.2 i) (hy.2 i)⟩
  neg_mem' {x} hx :=
    ⟨(hx.1.image Neg.neg).subset (by rintro _ ⟨i,rfl⟩;exact ⟨_,⟨i,rfl⟩,rfl⟩),
      fun i=>z.ring.neg_mem (hx.2 i)⟩
}
lemma mem (h:Width z a x):x∈ring z Ω :=
  ⟨h.finite,fun i=>Zoom.mem_ring.mpr (h.integral i)⟩
lemma build (h:x∈ring z Ω)
    (e:∀ i σ,z.active σ → ‖σ (x i)‖ ≤ exp a):Width z a x :=
  ⟨h.1,fun i=>Zoom.mem_ring.mp (h.2 i),e⟩
lemma mono (h:Width z a x) (e:a≤b):Width z b x :=
  build h.mem (fun i σ hσ=>(h.norm i σ hσ).trans (exp_le_exp.mpr e))
lemma zero:Width z a (0:Ω→K) :=
  build (ring _ _).zero_mem (fun i _ _=>by simpa using (exp_pos a).le)
lemma one:Width z 0 (1:Ω→K) :=
  build (ring _ _).one_mem (by simp)
lemma neg (h:Width z a x):Width z a (-x) :=
  build ((ring ..).neg_mem h.mem) (fun i σ hσ=>by simpa using h.norm i σ hσ)
lemma mul (h:Width z a x) (g:Width z b y):Width z (a+b) (x*y):=by
  refine build ((ring ..).mul_mem h.mem g.mem) ?_
  intro i σ hσ
  rw [Pi.mul_apply,map_mul,norm_mul,exp_add]
  exact mul_le_mul (h.norm i σ hσ) (g.norm i σ hσ) (norm_nonneg _) (exp_pos _).le
lemma plus (h:Width z a x) (g:Width z b y) (e:exp a+exp b≤exp c) :
    Width z c (x+y):=by
  refine build ((ring ..).add_mem h.mem g.mem) ?_
  intro i σ hσ
  rw [Pi.add_apply,map_add]
  exact (norm_add_le ..).trans ((add_le_add (h.norm i σ hσ) (g.norm i σ hσ)).trans e)
lemma add (h:Width z a x) (g:Width z a y):Width z (a+1) (x+y) :=
  h.plus g (by rw [← two_mul];(rw [Real.exp_add,mul_comm 2];exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le))
lemma sub (h:Width z a x) (g:Width z a y):Width z (a+1) (x-y):=by
  rw [sub_eq_add_neg];exact h.add g.neg
lemma const_mem {c:K} (h:z.integral c):(fun _=>c)∈ring z Ω :=
  ⟨Set.finite_range_const,fun _=>Zoom.mem_ring.mpr h⟩
lemma const {c:K} (h:z.Bound a c):Width z a (fun _:Ω=>c) :=
  ⟨Set.finite_range_const,fun _=>h.integral,fun _=>h.norm⟩
lemma smul (h:Width z a x) {c:K} (hc:z.Bound b c):Width z (b+a) (c•x) :=
  (const hc).mul h
lemma smul_mem (h:Width z a x) {c:K} (hc:z.integral c) :
    c•x∈ring z Ω :=
  (ring ..).mul_mem (const_mem hc) h.mem
lemma total {I:Type} {x:I→Ω→K} {s:Finset I}
    (h:∀ i∈s,x i∈ring z Ω)
    (g:∀ t σ,z.active σ → ∑ i∈s, ‖σ (x i t)‖ ≤ exp a) :
    Width z a (∑ i∈s,x i):=by
  refine build ((ring z Ω).sum_mem h) ?_
  intro t σ hσ
  rw [Finset.sum_apply,map_sum]
  exact (norm_sum_le ..).trans (g t σ hσ)
lemma sum {I:Type} {x:I→Ω→K} {s:Finset I}
    (h:∀ i∈s,Width z a (x i)) (e:s.card≤exp (b-a)) :
    Width z b (∑ i∈s,x i):=by
  refine total (fun i hi=>(h i hi).mem) ?_
  intro t σ hσ
  refine (Finset.sum_le_sum (fun i hi=>(h i hi).norm t σ hσ)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  (refine (mul_le_mul_of_nonneg_right e (Real.exp_pos a).le).trans ?_;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith))
lemma pull (h:Width z a x) {Ω':Type} (f:Ω'→Ω) :
    Width z a (x ∘ f) :=
  ⟨h.finite.subset (Set.range_comp_subset_range ..),fun _=>h.integral _,fun _=>h.norm _⟩
lemma bound (h:Width z a x) (i):z.Bound a (x i):=⟨h.integral i,h.norm i⟩
end Width
lemma Integer.finite {a:ℝ} {x:Ω→K} (hx:Integer a x) :
    (Set.range x).Finite:=by
  refine ((Set.finite_Icc (-⌊exp a⌋) ⌊exp a⌋).image (Int.cast (R:=K))).subset ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨k,h,e⟩:=hx t
  exact ⟨k,⟨by (rw [neg_le];apply Int.le_floor.mpr;rw [Int.cast_neg];linarith [abs_le.mp e]),by exact Int.le_floor.mpr (abs_le.mp e).2⟩,h.symm⟩
lemma Integer.width {a:ℝ} {x:Ω→K} (hx:Integer a x) (z:Zoom K):Width z a x where
  finite:=hx.finite
  integral t:=by
    obtain ⟨k,e,_⟩:=hx t
    rw [e]
    exact Zoom.mem_ring.mp (intCast_mem _ _)
  norm t σ _:=by
    obtain ⟨k,e,g⟩:=hx t
    simpa [e] using g
namespace Encoder.Digits
variable {z:Zoom K} {a D H:ℝ} {s:Finset K} (d:Digits z H D a s)
def chunk (x:Ω→K) (i:d.I) (t:Ω):K :=
  d.bit i (x t)
lemma small (x:Ω→K) (i):Integer 0 (d.chunk x i):=by
  intro t
  refine ⟨_,rfl,?_⟩
  rcases d.bits i (x t) with h|h <;> simp [h]
lemma combine {x:d.I→Ω→K} (b:ℝ)
    (h:∀ i,Width z (b+H*d.cost i) (x i)) :
    Width z (D+a+b) (∑ i,d.coeff i•x i):=by
  refine Width.total (fun i _=>(h i).smul_mem (d.integral i)) ?_
  intro t σ hσ
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (d.weighted σ hσ) (exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,map_mul,norm_mul,mul_assoc,← exp_add,add_comm _ b]
  exact mul_le_mul_of_nonneg_left ((h i).norm t σ hσ) (norm_nonneg _)
end Encoder.Digits
lemma Width.digits {z:Zoom K} {a H D:ℝ} {x:Ω→K} (hx:Width z a x)
    (hd:Digitizes z H D) :
    ∃ s, ∃ d:Digits z H D a s, ∑ i,d.coeff i•d.chunk x i=x:=by
  let s:=hx.finite.toFinset
  obtain ⟨d⟩:=hd a s
  refine ⟨_,d, ?_⟩
  funext t
  rw [Finset.sum_apply]
  exact d.repr (x t) (hx.finite.mem_toFinset.mpr ⟨t,rfl⟩) (hx.bound t)
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Encoder Real NumberField
variable {K:Type} [Field K]
structure Fuel (z:Zoom K) (C:ℝ):Prop where
  big:1≤C
  digits:∃ D:ℝ,1≤D∧1000000+D≤C∧Digitizes z 1000000 D
lemma fuel_supply (h:DigitSupply) :
    ∃ C:ℝ,1≤C ∧
      ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K],
      (∀ σ:Arch K,Fuel (.focus σ) C) ∧
      (∃ D,Fuel (.wide (K:=K)) D):=by
  obtain ⟨C,hC,h⟩:=h 1000000 (by norm_num)
  refine ⟨1000000+C,by linarith, ?_⟩
  intro K _ _ _ _
  obtain ⟨hf,D,hD,hw⟩:=h K
  exact ⟨fun σ=>⟨by linarith,C,hC,le_rfl,hf σ⟩,1000000+D,by linarith,D,hD,le_rfl,hw⟩
namespace Game
variable (G:Game K) [G.Live] {z:Zoom K} {C g a b:ℝ} {x y:G.Signal}
lemma take (hf:Fuel z C) (hg:32≤g)
    (hx:Width z a x) (l:Line) (t:ℝ) :
    G.Get g (fun U =>
      ∃ v:G.Signal,Width z (a+C*g) v ∧
        ∀ w∈U,w.Take l t x v):=by
  obtain ⟨D,hD,hC,dig⟩:=hf.digits
  obtain ⟨_,d,dx⟩:=hx.digits dig
  have hi i:1≤g+d.cost i:=by linarith [d.nonneg i]
  refine (Get.fraction d.total (fun i =>
    G.take_int (hi i) ((d.small x i).mono (by linarith [hi i])) l t)).map ?_
  intro U h
  choose v hv hc using h
  refine ⟨∑ i,d.coeff i•v i,
    (d.combine (32*g) (fun i=>((hv i).width z).mono (by linarith [d.nonneg i]))).mono (by nlinarith),
    ?_⟩
  intro w hw p
  conv_rhs=>rw [←dx]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _=>by rw [hc i w hw p]
lemma selector (hf:Fuel z C) {d:Knife} (hg:32≤g)
    (hd:exp (-g)≤d.eta) (hx:Width z a x) (hy:Width z b y) :
    G.Get g (fun U =>
      ∃ v:G.Signal,Width z (a+b+C*g) v ∧
        ∀ w∈U,d.Cuts (w.e x) (w.e y) (w.e v)):=by
  obtain ⟨D,hD,hC,dig⟩:=hf.digits
  obtain ⟨_,e,ex⟩:=hx.digits dig
  obtain ⟨_,f,fy⟩:=hy.digits dig
  have sm i j:g≤g+e.cost i+f.cost j:=by linarith [e.nonneg i,f.nonneg j]
  refine (Get.fraction e.total (fun i =>
    Get.fraction f.total (fun j =>
      Knife.small (G:=G) (hg.trans (sm i j))
        ((exp_le_exp.mpr (neg_le_neg (sm i j))).trans hd)
        ((e.small x i).mono (by linarith [sm i j]))
        ((f.small y j).mono (by linarith [sm i j]))))).map ?_
  intro U h
  choose v hv hc using h
  refine ⟨∑ i,e.coeff i • ∑ j,f.coeff j•v i j, ?_, ?_⟩
  · exact (e.combine (D+b+1000000*g) (fun i =>
      (f.combine (1000000*(g+e.cost i))
        (fun j=>((hv i j).width z).mono (by linarith))).mono (by linarith))).mono (by nlinarith)
  · intro w hw
    rw [← ex, ← fy]
    simp only [map_sum,map_smul,Finset.smul_sum,smul_smul]
    exact Knife.Cuts.sum (fun i j=>hc i j w hw) _ _
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Stage Filter
variable {K:Type} [Field K] {R:Stage K}
namespace Knife
variable (d:Knife)
def tie (N:ℕ) (p:R.Point) (x y:R.A) :=
  p.e (x*y) - d.select N p x y - d.select N p y x
def Near (r a:ℝ):=d.lo r≤a∧a≤d.hi r
lemma Near.pos {d:Knife} {r a} (h:d.Near r a) (hr:0<r):0<a :=
  (d.lo_pos hr).trans_le h.1
def Tied (x y z:R.A) :=
  ∀ᶠ n in atTop, ∀ p:R.Point,p.e z=d.tie n p x y
variable (N:ℕ) (p:R.Point) {x y z:R.A}
lemma symmetric (x y):d.tie N p x y=d.tie N p y x:=by
  rw [tie,tie,mul_comm x y,sub_right_comm]
lemma tie_form:R.Form (d.tie N p) :=
  ((Form.mul.post (.slice _)).minus (d.form N p)).minus (d.form N p).flip
lemma tie_rate (x y):R.Rate p.r (d.tie N p x y) :=
  ⟨((p.loc.ge _).sub (d.rate N p _ _).ge).sub (d.rate N p _ _).ge,
   ((p.loc.le _).sub (d.rate N p _ _).le).sub (d.rate N p _ _).le⟩
variable {d N p}
lemma near (hd:d.t=1/2) {a b}
    (hx:R.Rate a x) (hy:R.Rate b y) (e:a+b=p.r)
    (h:d.tie N p x y≠0):d.Near p.r a:=by
  have mid:d.lo p.r+d.hi p.r=p.r:=by (unfold lo hi;rw [hd];ring)
  constructor
  · by_contra! lt
    exact h (by rw [tie,d.zero N p hx lt,d.raw N p hy (by linarith),mul_comm x y,sub_zero,sub_self])
  · by_contra! gt
    exact h (by rw [tie,d.raw N p hx gt,d.zero N p hy (by linarith),sub_self,sub_zero])
variable {P Q V:R.Port}
lemma tie_port (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
    (h:∀ u v:R.Point,u.r+v.r=p.r→d.Near p.r u.r→d.Near p.r v.r →
      V (d.tie N p (u.e x) (v.e y))) :
    V (d.tie N p x y):=by
  refine ((d.tie_form N p).double (d.tie_rate N p) hx hy).port ?_
  intro i j a b jn
  by_cases hz:d.tie N p (R.slice i x) (R.slice j y)=0
  · rw [hz];exact V.zero
  have ha:=near hd (jn.left _) (jn.right _) jn.eq hz
  rw [symmetric] at hz
  have hb:=near hd (jn.right _) (jn.left _) jn.flip.eq hz
  exact h ⟨i,a,ha.pos p.pos,jn.left⟩ ⟨j,b,hb.pos p.pos,jn.right⟩ jn.eq ha hb
lemma tie_on (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
    (hp:P.All) (hq:Q.All) (hv:V.All) (prod:P.Product Q V)
    (mx:P.On x) (my:Q.On y):V (d.tie N p x y) :=
  tie_port hd hx hy (fun u v _ _ _ =>
    (d.tie_form N p).pass hp.hardy hq.hardy hv.hardy prod (mx u) (my v))
namespace Tied
lemma localize (h:d.Tied x y z) (hd:d.t=1/2)
    (hx:R.Pos x) (hy:R.Pos y)
    (hv:V.All)
    (g:∀ u v:R.Point,u.r+v.r=p.r→d.Near p.r u.r→d.Near p.r v.r →
      ∃ P Q:R.Port,P.All∧Q.All∧P.Product Q V∧P (u.e x)∧Q (v.e y)) :
    V (p.e z):=by
  obtain ⟨N,e⟩:=h.exists
  rw [e]
  refine tie_port hd hx hy (fun u v r a b => ?_)
  obtain ⟨P,Q,hp,hq,m,f,g⟩:=g u v r a b
  exact (d.tie_form N p).pass hp.hardy hq.hardy hv.hardy m f g
lemma on (h:d.Tied x y z) (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
    (hp:P.All) (hq:Q.All) (hv:V.All) (prod:P.Product Q V)
    (mx:P.On x) (my:Q.On y):V.On z :=
  fun _=>h.localize hd hx hy hv (fun _ _ _ _ _=>⟨P,Q,hp,hq,prod,mx _,my _⟩)
lemma ideal (h:d.Tied x y z) (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
    (hp:P.All) (hi:P.Ideal) (mx:P.On x):P.On z :=
  h.on hd hx hy hp Port.top_all hp hi.product_top mx (fun _=>trivial)
lemma congr (h:d.Tied x y z) {x' y' z':R.A} (h':d.Tied x' y' z')
    (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
    (hx':R.Pos x') (hy':R.Pos y')
    (hp:P.All) (hi:P.Ideal) (mx:P.On (x-x')) (my:P.On (y-y')) :
    P.On (z-z'):=by
  obtain ⟨N,e,e'⟩:=(h.and h').exists
  intro p
  have a:P (d.tie N p (x-x') y) :=
    tie_on hd (hx.sub hx') hy hp Port.top_all hp hi.product_top mx (fun _=>trivial)
  have b:P (d.tie N p x' (y-y')) :=
    tie_on hd hx' (hy.sub hy') Port.top_all hp hp hi.product_top.symm (fun _=>trivial) my
  rw [(d.tie_form ..).sub1] at a
  rw [(d.tie_form ..).sub2] at b
  rw [map_sub,e,e', ← sub_add_sub_cancel _ (d.tie N p x' y)]
  exact a.add b
lemma scale (h:d.Tied x y z) (a b:K) :
    d.Tied (a•x) (b•y) ((a*b)•z):=by
  filter_upwards [h] with n e
  intro p
  rw [map_smul,e,(d.tie_form ..).smul1,(d.tie_form ..).smul2,smul_smul]
end Tied
section
variable (hd:d.t=1/2) (hp:P.All) (hq:Q.All)
         (prod:P.Product P Q) (twice:∀ x,Q x→V (x+x))
include hd hp hq prod twice in
private lemma split_diag
    (hx:R.Pos x) (mx:P.On x)
    (h:V (d.tie N p x x)) {c:ℝ} (hc:c≠0) :
    V (d.tie N p (R.below c x) (R.below c x)) ∧
    V (d.tie N p (R.above c x) (R.above c x)):=by
  let u:=R.below c x
  let v:=R.above c x
  have e:u+v=x:=R.split hc x
  have quv:Q (d.tie N p u v):=by
    apply tie_on hd (hx.below hc) (hx.above hc) hp hp hq prod
    · intro s
      change P (R.slice s.i (R.below c x))
      rw [R.slice_below s.i hc x]
      exact (mx s).below hc
    · intro s
      change P (R.slice s.i (R.above c x))
      rw [R.slice_above s.i hc x]
      exact (mx s).above hc
  have m:=d.tie_form N p
  have sum:V (d.tie N p u u+d.tie N p v v):=by
    rw [← e,m.add1,m.add2,m.add2,d.symmetric N p v u] at h
    have:=h.sub (twice _ quv)
    convert this using 1
    abel
  have lu:R.Lt (c+c) (d.tie N p u u) :=
    m.pass lt_all.hardy lt_all.hardy lt_all.hardy
      (lt_prod hc hc) (R.below_lt _ _) (R.below_lt _ _)
  have gv:R.Gt (c+c) (d.tie N p v v) :=
    m.pass gt_all.hardy gt_all.hardy gt_all.hardy
      (gt_prod hc hc) (R.above_gt _ _) (R.above_gt _ _)
  have ne:c+c≠0:=by grind
  have uok:=sum.below ne
  have vok:=sum.above ne
  rw [map_add,lu.below_eq ne,gv.below_zero ne,add_zero] at uok
  rw [map_add,lu.above_zero ne,gv.above_eq ne,zero_add] at vok
  exact ⟨uok,vok⟩
include hd hp hq prod twice in
lemma diagonal {W:R.Port}
    (strict:∀ x,P x→V (x^2)→W x)
    (hx:R.Pos x) (mx:P.On x) (t:d.Tied x x z) (hz:V.On z) :
    W.On x:=by
  obtain ⟨N,e⟩:=t.exists
  apply W.on_of_slab
  intro a b ha hab
  have hb:=ha.trans hab
  let y:=R.slab a b x
  have py:P y:=mx.slab ha hb
  have sqon (p:R.Point):V (p.e (y*y)):=by
    have got:V (d.tie N p y y):=by
      have bb:=(split_diag hd hp hq prod twice hx mx (e p ▸ hz p) hb.ne').1
      exact (split_diag hd hp hq prod twice (hx.below hb.ne')
        (by
          intro s
          unfold Point.e
          rw [R.slice_below s.i hb.ne' x]
          exact (mx s).below hb.ne') bb ha.ne').2
    have sel:=(d.form N p).pass hp.hardy hp.hardy hq.hardy prod py py
    rw [tie,sub_sub] at got
    simpa only [sub_add_cancel] using got.add (twice _ sel)
  have lo:R.Ge a y:=(R.slab_gt _ _ _).ge ha.ne'
  have hi:R.Le b y:=(R.slab_lt ha.ne' _ _).le hb.ne'
  apply strict _ py
  rw [sq]
  apply V.of_slice
  intro i
  by_cases g:R.slice i (y*y)=0
  · rw [g];exact V.zero
  obtain ⟨r,l,_,hr⟩:=bounded_slice ((ge_prod lo lo).slice i) ((le_prod hi hi).slice i) g
  exact sqon ⟨i,r,(add_pos ha ha).trans_le l,hr⟩
end
end Knife
namespace Game
open Real Encoder
variable (G:Game K) [G.Live] {z:Zoom K} {C g a b:ℝ} {x y:G.Signal}
lemma tie (hf:Fuel z C) {d:Knife} (hg:32≤g)
    (hd:exp (-g)≤d.eta) (hx:Width z a x) (hy:Width z b y) :
    G.Get g (fun U =>
      ∃ v,Width z (a+b+2*C*g) v ∧ ∀ w∈U,d.Tied (w.e x) (w.e y) (w.e v)):=by
  have hg':32≤g+1:=by linarith
  have hd':exp (-(g+1))≤d.eta :=
    (exp_le_exp.mpr (by norm_num : -(g+1) ≤ -g)).trans hd
  refine ((G.selector hf hg' hd' hx hy).both
    (G.selector hf hg' hd' hy hx) le_rfl le_rfl).map ?_
  rintro U ⟨⟨u,wu,cu⟩,⟨v,wv,cv⟩⟩
  have:=hf.big
  refine ⟨x*y-u-v, ?_, ?_⟩
  · exact ((((hx.mul hy).mono (by nlinarith)).sub wu).sub (wv.mono (by linarith))).mono (by nlinarith)
  intro w hw
  filter_upwards [cu w hw,cv w hw] with N e f
  intro p
  simp only [map_sub,map_mul,e,f,Knife.tie]
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Stage
variable {K:Type} [Field K]
structure Hue (R:Stage K) where
  ink:R.Port
  all:ink.All
  ideal:ink.Ideal
namespace Hue
variable {R:Stage K}
def zero (R:Stage K):R.Hue:=⟨⊥,Port.bot_all,Port.bot_ideal⟩
def Like (h:R.Hue) (x y:R.A):=h.ink.On (x-y)
namespace Like
variable {h:R.Hue} {x y z x' y':R.A}
lemma refl (x):h.Like x x:=by rw [Like,sub_self];exact .zero
lemma symm (p:h.Like x y):h.Like y x:=by
  rw [Like,← neg_sub]
  exact Port.On.neg p
lemma trans (p:h.Like x y) (q:h.Like y z):h.Like x z:=by
  rw [Like,← sub_add_sub_cancel _ y]
  exact Port.On.add p q
lemma add (p:h.Like x x') (q:h.Like y y'):h.Like (x+y) (x'+y'):=by
  rw [Like,add_sub_add_comm]
  exact Port.On.add p q
lemma sub (p:h.Like x x') (q:h.Like y y'):h.Like (x-y) (x'-y'):=by
  rw [Like,sub_sub_sub_comm]
  exact Port.On.sub p q
lemma smul (p:h.Like x y) (s:K):h.Like (s•x) (s•y):=by
  rw [Like, ← smul_sub]
  exact Port.On.smul p h.ideal.scalar _
lemma sum {I:Type*} {x y:I→R.A} {s:Finset I} (p:∀ i∈s,h.Like (x i) (y i)) :
    h.Like (∑ i∈s,x i) (∑ i∈s,y i):=by
  rw [Like, ← Finset.sum_sub_distrib]
  exact Port.On.sum p
lemma ink (p:h.Like x y) (hy:h.ink.On y):h.ink.On x:=by
  simpa only [sub_add_cancel] using Port.On.add p hy
lemma dif (p:h.Like x y) (u:R.Point):h.ink (u.e x - u.e y):=by
  rw [← map_sub]
  exact p u
end Like
end Hue
structure Track (R:Stage K) where
  port:ℕ→ℝ→R.Port
  free (x):port 0 0 x
  all k r:(port k r).All
  scalar k r:(port k r).Scalar
  prod j k a b:(port j a).Product (port k b) (port (j+k) (a+b))
namespace Track
open Real
variable {R:Stage K} {T:R.Track}
def On (T:R.Track) (k:ℕ) (x:R.A) :=
  ∀ p:R.Point,T.port k p.r (p.e x)
def Window (T:R.Track) (k:ℕ) (z ε:ℝ) (x:R.A) :=
  ∀ p:R.Point, |log p.r - z| ≤ ε→T.port k p.r (p.e x)
variable {k:ℕ} {z ε δ:ℝ} {x y:R.A}
lemma prod_eq (T:R.Track) {j k m:ℕ} {a b r:ℝ} (e:j+k=m) (g:a+b=r) :
    (T.port j a).Product (T.port k b) (T.port m r):=by
  rw [← e, ← g];exact T.prod _ _ _ _
lemma On.window (h:T.On k x):T.Window k z ε x:=fun p _=>h p
namespace Window
lemma shrink (h:T.Window k z ε x) (e:δ≤ε):T.Window k z δ x :=
  fun p g=>h p (g.trans e)
lemma smul (h:T.Window k z ε x) (a:K):T.Window k z ε (a•x):=by
  intro p g;rw [map_smul];exact T.scalar _ _ (h p g) a
lemma one:T.Window k z ε 1:=by
  intro p _;rw [p.one];exact Port.zero _
lemma add (h:T.Window k z ε x) (h':T.Window k z ε y):T.Window k z ε (x+y):=by
  intro p g;rw [map_add];exact (h p g).add (h' p g)
lemma sub (h:T.Window k z ε x) (h':T.Window k z ε y):T.Window k z ε (x-y):=by
  intro p g;rw [map_sub];exact (h p g).sub (h' p g)
lemma sum {I:Type*} {x:I→R.A} {s:Finset I}
    (h:∀ i∈s,T.Window k z ε (x i)):T.Window k z ε (∑ i∈s,x i):=by
  intro p g;rw [map_sum];exact Port.sum _ (fun i hi=>h i hi p g)
end Window
end Track
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage Filter
variable {K:Type} [Field K] {R:Stage K}
namespace Stage
structure Layers (R:Stage K) where
  port:ℕ→R.Port
  all n:(port n).All
  anti:Antitone port
  product a b:(port a).Product (port b) (port (a+b))
  twice n x:port n x→port (n+1) (x+x)
  strict n x:port n x→port (2*n+1) (x^2)→port (n+1) x
namespace Layers
def Level (B:R.Layers) (n:ℕ):=(B.port n).On
namespace Level
variable {B:R.Layers} {m n:ℕ} {x y:R.A}
lemma lower (h:B.Level n x) (e:m≤n):B.Level m x :=
  fun p=>B.anti e (h p)
lemma add (h:B.Level n x) (g:B.Level n y):B.Level n (x+y):=Port.On.add h g
lemma sub (h:B.Level n x) (g:B.Level n y):B.Level n (x-y):=Port.On.sub h g
lemma sum {I:Type*} {x:I→R.A} {s:Finset I} (h:∀ i∈s,B.Level n (x i)) :
    B.Level n (∑ i∈s,x i) :=
  Port.On.sum h
end Level
end Layers
end Stage
namespace Crown
structure Pure (L:ℕ) (p y:R.A):Prop where
  quiet (h:R.Hue):h.ink.On p→h.ink.On y
  level (B:R.Layers) (n:ℕ):B.Level n p→B.Level (L*n) y
  next (B:R.Layers) (n:ℕ):B.Level n p→B.Level (L*n+1) y→B.Level (n+1) p
variable {x p y:R.A} {L:ℕ} {d:Knife}
lemma Pure.refl (p:R.A):Pure 1 p p :=
  ⟨fun _=>id,fun _ _=>by rw [one_mul];exact id,
    fun _ _ _=>by rw [one_mul];exact id⟩
lemma Pure.tie (g:Pure L p x) (hx:R.Pos x)
    (hd:d.t=1/2) (h:d.Tied x x y):Pure (2*L) p y where
  quiet c hp:=h.ideal hd hx hx c.all c.ideal (g.quiet c hp)
  level B n hp:=by
    rw [mul_assoc,two_mul]
    exact h.on hd hx hx (B.all _) (B.all _) (B.all _) (B.product _ _)
      (g.level B n hp) (g.level B n hp)
  next B n hp hy:=by
    rw [mul_assoc] at hy
    exact g.next B n hp
      (Knife.diagonal hd (B.all (L*n)) (B.all (2*(L*n)))
        (by rw [two_mul];exact B.product _ _)
        (B.twice _) (B.strict _) hx (g.level B n hp) h hy)
structure Row (L:ℕ) (η:ℝ) (x p:R.A) (out:ℕ→R.A):Prop where
  pure:Pure L p (out 0)
  specialize (h:R.Hue) (a:K) (matchup:h.Like x (a•p)) (m:ℕ) (hm:m≤L) :
    h.Like (out m) (a^m•out 0)
  track (T:R.Track) (z ε:ℝ) :
    T.Window 1 z ε x→T.On 0 p → ∀ m,m≤L →
    T.Window m (z+log L) (ε-4*η*L) (out m)
lemma Row.single {η:ℝ} (hη:0≤η) {u:ℕ→R.A} (hp:u 0=p) (hx:u 1=x) :
    Row 1 η x p u:=by
  subst p;subst x
  refine ⟨.refl _,?_,?_⟩
  · rintro c a cmp (_|_|m) hm
    · rw [pow_zero,one_smul];exact .refl _
    · rw [pow_one];exact cmp
    · omega
  · rintro T z ε hx hp (_|_|m) hm
    · exact hp.window
    · rw [Nat.cast_one,log_one,add_zero]
      exact hx.shrink (by linarith)
    · omega
lemma log_near (hd:d.t=1/2) (small:d.eta≤1/8)
    {r a:ℝ} (hr:0<r) (h:d.Near r a) :
    |log a+log 2 - log r| ≤ 4*d.eta:=by
  have ha:=h.pos hr
  rcases h with ⟨l,u⟩
  unfold Knife.lo at l;unfold Knife.hi at u
  rw [hd] at l u
  have up:(a*2)/r≤1+4*d.eta:=by (field_simp;linarith [d.pos])
  have low:r/(a*2)≤1+4*d.eta:=by
    have:r≤4*a:=by nlinarith
    (field_simp;nlinarith [d.pos])
  have h1:=log_le_sub_one_of_pos (by positivity:0<a*2/r)
  have h2:=log_le_sub_one_of_pos (by positivity:0<r/(a*2))
  rw [log_div (by positivity) (by positivity),log_mul ha.ne' (by norm_num)] at h1 h2
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [up,low,h1,h2])
lemma Row.double {u v:ℕ→R.A} (hu:Row L d.eta x p u) (hL:1≤L)
    (fwd:∀ m,R.Pos (u m)) (hd:d.t=1/2) (small:d.eta≤1/8)
    (hv:∀ m,m≤2*L → ∃ i j,i≤L∧j≤L∧i+j=m∧d.Tied (u i) (u j) (v m)) :
    Row (2*L) d.eta x p v:=by
  have tied0:d.Tied (u 0) (u 0) (v 0):=by
    obtain ⟨i,j,_,_,e,g⟩:=hv 0 (Nat.zero_le _)
    obtain ⟨rfl,rfl⟩:=Nat.add_eq_zero_iff.mp e
    exact g
  refine ⟨hu.pure.tie (fwd _) hd tied0,?_,?_⟩
  · intro h a cmp m hm
    obtain ⟨i,j,hi,hj,rfl,g⟩:=hv m hm
    rw [pow_add]
    exact g.congr (tied0.scale _ _) hd (fwd _) (fwd _)
      (ge_scalar (fwd 0) _) (ge_scalar (fwd 0) _) h.all h.ideal
      (hu.specialize h a cmp i hi) (hu.specialize h a cmp j hj)
  · intro T z ε hx hp m hm o ho
    obtain ⟨i,j,hi,hj,rfl,g⟩:=hv m hm
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at ho
    have hu':=hu.track T z ε hx hp
    have closer (s) (hs:d.Near o.r s) :
        |log s - (z+log L)| ≤ ε-4*d.eta*L:=by
      (have H:(1:ℝ)≤L:=(by exact_mod_cast hL);rw [abs_le];constructor <;> linarith only [abs_le.mp ho,abs_le.mp (log_near hd small o.pos hs),mul_le_mul_of_nonneg_right H d.pos.le])
    exact g.localize hd (fwd _) (fwd _) (T.all _ _) (fun s t e a b =>
      ⟨_,_,T.all i s.r,T.all j t.r,T.prod_eq rfl e,
        hu' i hi s (closer _ a),hu' j hj t (closer _ b)⟩)
open Encoder Game
lemma make (G:Game K) [G.Live] {z:Zoom K} {g C w:ℝ} {x p:G.Signal}
    (fuel:Fuel z C) (hx:Width z w x) (hp:Width z w p)
    (hg:32≤g)
    (L:ℕ) (dyadic:∃ k:ℕ,L=2^k) :
    G.Win (4*L*exp (-g)) (fun U =>
      ∃ y:ℕ→G.Signal,
        (∀ i,i≤L→Width z (L*w+(L-1)*(2*C*g)) (y i)) ∧
        ∀ v∈U,Row L (exp (-g)) (v.e x) (v.e p) (fun i=>v.e (y i))):=by
  have small:exp (-g)≤1/8:=by (rw [Real.exp_neg,one_div];exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp g]))
  let d:Knife:=⟨1/2,exp (-g),exp_pos _,by linarith,by linarith⟩
  obtain ⟨k,rfl⟩:=dyadic
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_one,one_mul,sub_self,zero_mul,add_zero]
    exact Win.pure (by positivity) (fun _ =>
      ⟨fun i=>if i=0 then p else x,
       fun i _=>by dsimp only;split;exact hp;exact hx,
       fun _ _=>Row.single (exp_pos _).le (by simp) (by simp)⟩)
  | succ k ih =>
    rw [pow_succ']
    generalize hL:(2:ℕ)^k=L at *
    have pos:1≤L:=hL ▸ Nat.one_le_pow _ _ (by decide)
    refine ih.bind (b:=(∑ _i∈Finset.range (2*L+1),exp (-g))) ?_ ?_
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      (rify at *; nlinarith [pos,exp_pos (-g)])
    rintro U ⟨u,wid,hrow⟩
    let s:=Finset.range (2*L+1)
    have sub (i) (h:i∈s):i - L≤L:=by
      have:=Finset.mem_range.mp h
      omega
    have mem (i) (h:i≤2*L):i∈s:=Finset.mem_range.mpr (by omega)
    refine (Win.batchOn (fun i hi =>
      (G.tie fuel (d:=d) hg le_rfl
        (wid (min i L) (min_le_right ..)) (wid _ (sub i hi))).win)).map ?_
    intro V h vu
    choose! v wv hv using h
    refine ⟨v,fun i hi=>(wv i (mem i hi)).mono (by (rify at *; linarith )),?_⟩
    intro t ht
    exact Row.double (d:=d) (hrow t (vu ht)) pos (fun _=>t.pos _) rfl small (fun i hi =>
      ⟨min i L,i-L,min_le_right .., sub i (mem i hi),by omega,hv i (mem i hi) t ht⟩)
end Crown
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Stage Encoder
variable {K:Type} [Field K] {R:Stage K} {l:Line}
inductive Cuts
  | high (l:Line) (a:ℝ)
  | box (l:Line) (a b:ℝ)
  | thenDo (u v:Cuts)
namespace Cuts
def length:Cuts→ℕ
  | .thenDo u v=>u.length+v.length
  | .high .. | .box .. => 1
lemma pos (u:Cuts):1≤u.length:=by
  induction u <;> unfold length <;> omega
def Over:Cuts→Axis→Prop
  | .high l _,i | .box l _ _,i=>l.axis=i
  | .thenDo u v,i=>u.Over i∧v.Over i
def act (R:Stage K):Cuts→(R.A →ₗ[K] R.A)
  | .high l a=>R.high l a
  | .box l a b=>R.box l a b
  | .thenDo u v=>(v.act R).comp (u.act R)
variable (u:Cuts) {x:R.A}
lemma lin:R.Lin (u.act R):=by
  induction u with
  | high=>exact .high _ _
  | box=>exact lin_box _ _ _
  | thenDo _ _ h g=>exact g.comp h
lemma port {P:R.Port} (h:P.All):∀ {x},P x→P (u.act R x):=by
  induction u with
  | high=>exact fun hx=>hx.high (h _) _
  | box=>exact fun hx=>hx.box (h _) _ _
  | thenDo _ _ f g=>exact fun hx=>g (f hx)
lemma rate {r} (hx:R.Rate r x):R.Rate r (u.act R x) :=
  ⟨u.port ge_all hx.ge,u.port le_all hx.le⟩
variable {u:Cuts} {i:Axis}
lemma Over.mark (hu:u.Over i) (hi:l.axis≠i) {a} :
    ∀ {x},R.Mark l a x→R.Mark l a (u.act R x):=by
  induction u with
  | high m a =>
    have hl:l.axis≠m.axis:=fun e=>hi (e.trans hu)
    exact fun {_} hx=>hx.high (mark_safe (.diff hl)) _
  | box m a b =>
    have hl:l.axis≠m.axis:=fun e=>hi (e.trans hu)
    exact fun {_} hx=>hx.box (mark_safe (.diff hl)) _ _
  | thenDo _ _ f g=>exact fun hx=>g hu.2 (f hu.1 hx)
lemma Over.comm (hu:u.Over i) (hi:l.axis≠i) (t) :
    Function.Commute (R.high l t) (u.act R):=by
  induction u with
  | high=>exact R.high_high (.diff (fun e=>hi (e.trans hu))) _ _
  | box m a b =>
    have h:l.Compatible m := .diff (fun e=>hi (e.trans hu))
    intro x
    rw [act,box_def,box_def,map_sub,R.high_high h _ _ _,R.high_high h _ _ _]
  | thenDo _ _ f g=>exact (g hu.2).comp_right (f hu.1)
lemma Over.comm_box (hu:u.Over i) (hi:l.axis≠i) (a b) :
    Function.Commute (R.box l a b) (u.act R):=by
  intro x
  rw [box_def,box_def,map_sub,hu.comm hi a _,hu.comm hi b _]
end Cuts
namespace Watch
variable {Ω:Type}
abbrev Reads (w:Watch K Ω) (u:Cuts) (x y:Ω→K) :=
  w.R.Matches (u.act w.R) (w.e x) (w.e y)
variable {w:Watch K Ω} {u v:Cuts} {x y z:Ω→K}
lemma Reads.chain (h:w.Reads u x y) (g:w.Reads v y z) :
    w.Reads (.thenDo u v) x z :=
  fun p=>(g p).trans (congrArg (v.act _) (h p))
lemma Reads.mark (h:w.Reads u x y) {i} (hu:u.Over i) (hi:l.axis≠i) {a}
    (hx:w.Slope l a x):w.Slope l a y:=by
  intro p;rw [h p];exact hu.mark hi (hx p)
end Watch
namespace Game
variable (G:Game K) [G.Live] {z:Zoom K} {C g a:ℝ} {x:G.Signal}
lemma read (hf:Fuel z C) (hg:32≤g) (hx:Width z a x) (u:Cuts) :
    G.Get g (fun U =>
      ∃ y:G.Signal,Width z (a+C*(g+u.length+1)*u.length) y ∧
        ∀ w∈U,w.Reads u x y):=by
  have hC:=hf.big
  induction u generalizing g a x with
  | high l t =>
    refine (G.take hf hg hx l t).map ?_
    rintro U ⟨y,hy,h⟩
    exact ⟨y,hy.mono (by rw [Cuts.length];(rify at *; linarith )),h⟩
  | box l s t =>
    have hg':32≤g+1:=by linarith
    refine ((G.take hf hg' hx l s).both (G.take hf hg' hx l t) le_rfl le_rfl).map ?_
    rintro U ⟨⟨y,hy,h⟩,y',hy',h'⟩
    refine ⟨y-y',(hy.sub hy').mono (by rw [Cuts.length];(rify at *; linarith )),?_⟩
    intro w hw
    rw [Watch.Reads,map_sub];exact (h w hw).diff (h' w hw)
  | thenDo u v ih jh =>
    have hg':32≤g+1:=by linarith
    refine (ih hg' hx).bind le_rfl ?_
    rintro U ⟨y,hy,h⟩
    refine (jh hg' hy).map ?_
    rintro V ⟨d,hd,t⟩ sub
    exact ⟨d,hd.mono (by rw [Cuts.length];(push_cast;have h1:(1:ℝ)≤u.length:=(by exact_mod_cast u.pos);have h2:(1:ℝ)≤v.length:=(by exact_mod_cast v.pos);have hc:0≤C:=(zero_le_one.trans hf.big);linarith [mul_nonneg (mul_nonneg hc (sub_nonneg.mpr h1)) (Nat.cast_nonneg (α:=ℝ) v.length),mul_nonneg (mul_nonneg hc (sub_nonneg.mpr h2)) (Nat.cast_nonneg (α:=ℝ) u.length)])),
      fun w hw=>(h w (sub hw)).chain (t w hw)⟩
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage
variable {K:Type} [Field K] {R:Stage K}
namespace Crown
variable {L:ℕ}
structure Prefix (m:ℕ) (g:ℝ) (ϖ:K) (tint:Fin L→K)
    (x p:Fin L→R.A) (y:R.A):Prop where
  track (T:R.Track) (o:R.Point) :
    (∀ i,T.Window 1 (log o.r - log L) (exp (-4*g)) (x i)) →
    (∀ i,T.On 0 (p i)) →
    T.port m o.r (o.e y)
  specialize (h:R.Hue) (cmp:∀ i,h.Like (x i) (tint i•p i)) :
    ∃ u:Fin L→R.A,(∀ i,Pure L (p i) (u i))∧h.Like y (∑ i,ϖ^i.val•u i)
namespace Prefix
variable {m:ℕ} {g:ℝ} {ϖ:K} {tint:Fin L→K}
lemma of_rows (hm:m≤L) {η:ℝ} (e:4*η*L≤exp (-4*g)) {coeff:Fin L→K}
    (factor:∀ i,coeff i*tint i^m=ϖ^i.val)
    {x p:Fin L→R.A} {u:Fin L→ℕ→R.A}
    (hu:∀ i,Row L η (x i) (p i) (u i)) :
    Prefix m g ϖ tint x p (∑ i,coeff i•u i m) where
  track T o hx hp:=by
    simp only [map_sum,map_smul]
    refine Port.sum _ (fun i _=>T.scalar _ _ ?_ _)
    exact (hu i).track T _ _ (hx i) (hp i) m hm o (by (simp only [abs_le,abs_lt] at *; constructor <;> linarith ))
  specialize h cmp:=by
    refine ⟨fun i=>u i 0,fun i=>(hu i).pure,Hue.Like.sum ?_⟩
    intro i _
    simpa only [smul_smul,factor] using
      ((hu i).specialize h _ (cmp i) m hm).smul (coeff i)
variable {x p:Fin L→R.A} {y:R.A}
lemma quiet (c:Prefix m g ϖ tint x p y) (h:R.Hue) (cmp:∀ i,h.Like (x i) (tint i•p i))
    (hp:∀ i,h.ink.On (p i)):h.ink.On y:=by
  obtain ⟨u,pu,e⟩:=c.specialize h cmp
  exact e.ink (Port.On.sum (fun i _ =>
    ((pu i).quiet h (hp i)).smul h.ideal.scalar _))
end Prefix
end Crown
namespace Stage.Layers
variable {B:R.Layers} {ϖ:K} {h:R.Hue}
structure Decode (B:R.Layers) (h:R.Hue) (ϖ:K):Prop where
  quiet {x:R.A}:B.port 0 x→h.ink x → ∀ n,B.port n x
  step n x:B.port 0 x→(B.port (n+1) (ϖ•x)↔B.port n x)
namespace Decode
variable {x y:R.A} {n:ℕ}
lemma transfer (d:B.Decode h ϖ) (hx:B.Level n x) (hy:B.Level 0 y)
    (e:h.Like y x):B.Level n y:=by
  have:=hy.sub (hx.lower (Nat.zero_le _))
  have hh:B.Level n (y-x):=fun p=>d.quiet (this p) (e p) n
  simpa only [sub_add_cancel] using hh.add hx
lemma raise (d:B.Decode h ϖ) (hx:B.Level n x) :
    B.Level (n+1) (ϖ•x):=by
  intro o;rw [map_smul]
  exact (d.step n _ (hx.lower (Nat.zero_le _) o)).mpr (hx o)
lemma power (d:B.Decode h ϖ) (k:ℕ) (hx:B.Level n x) :
    B.Level (n+k) (ϖ^k•x):=by
  induction k with
  | zero=>simpa
  | succ k ih=>rw [pow_succ',mul_smul];exact d.raise ih
lemma unpower (d:B.Decode h ϖ) (hx:B.Level 0 x) (k:ℕ)
    (g:B.Level (n+k) (ϖ^k•x)):B.Level n x:=by
  induction k with
  | zero=>simpa using g
  | succ k ih =>
    rw [pow_succ',mul_smul] at g
    have f:=(d.power k hx).lower (Nat.zero_le _)
    apply ih;intro o
    exact (d.step _ _ (f o)).mp (by rw [← map_smul];exact g o)
open Crown
variable {L:ℕ} {u p:Fin L→R.A}
lemma recover (d:B.Decode h ϖ) (pure:∀ i,Pure L (p i) (u i))
    (bits:∀ i,B.Level 0 (p i))
    (paid:B.Level (L*n) (∑ i,ϖ^i.val•u i)):∀ i,B.Level n (p i):=by
  induction n with
  | zero=>exact bits
  | succ n ih =>
    have prev:=ih (paid.lower (by linarith))
    intro i
    induction i using WellFoundedLT.induction with
    | ind i rec =>
      have hp j:=(pure j).level B n (prev j)
      have paid':=paid.lower (show L*n+1+i.val≤L*(n+1) by grind)
      have other:B.Level (L*n+1+i.val)
          (∑ j∈Finset.univ.erase i,ϖ^j.val•u j):=by
        apply Level.sum
        intro j hj
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with e|e
        · exact (d.power j.val ((pure j).level B _ (rec j e))).lower (by grind)
        · exact (d.power j.val (hp j)).lower (by omega)
      apply (pure i).next B n (prev i)
      refine d.unpower ((hp i).lower (Nat.zero_le _)) i.val ?_
      have c:=paid'.sub other
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i),add_sub_cancel_right] at c
end Decode
end Stage.Layers
namespace Crown
variable {m L:ℕ} {g:ℝ} {ϖ:K} {tint:Fin L→K}
lemma Prefix.decode {x p:Fin L→R.A} {y b:R.A} (c:Prefix m g ϖ tint x p y)
    {B:R.Layers} {h:R.Hue} (d:B.Decode h ϖ)
    (cmp:∀ i,h.Like (x i) (tint i•p i))
    (bits:∀ i,B.Level 0 (p i))
    (e:h.Like y b) {n:ℕ} (hb:B.Level (L*n) b) :
    ∀ i,B.Level n (p i):=by
  obtain ⟨u,pu,t⟩:=c.specialize h cmp
  apply d.recover pu bits
  exact d.transfer hb (Layers.Level.sum (fun i _ =>
    (d.power i.val ((pu i).level B _ (bits i))).lower (Nat.zero_le _))) (t.symm.trans e)
open Encoder Game
def budget (C W:ℝ):=16*C+W+1
lemma code (G:Game K) [G.Live] {C w W:ℝ} (fuel:Fuel (.wide (K:=K)) C)
    (hg:32≤g) (hm:m≤L) (dyadic:∃ k:ℕ,L=2^k)
    (hW:0≤W)
    (factor:∀ i:Fin L, ∃ c,c*tint i^m=ϖ^i.val ∧
      Zoom.Bound .wide (L*W) c)
    {x p:Fin L→G.Signal} (hx:∀ i,Width .wide w (x i)) (hp:∀ i,Width .wide w (p i)) :
    G.Get (g+1) (fun U=>∃ y,
      Width .wide (L*w+budget C W*L*(g+log L)) y ∧
      ∀ v∈U,Prefix m g ϖ tint (fun i=>v.e (x i)) (fun i=>v.e (p i)) (v.e y)):=by
  choose c f hc using factor
  have hl:1≤L:=by obtain ⟨k,rfl⟩:=dyadic;exact Nat.one_le_pow _ _ (by decide)
  have log:=log_nonneg (show 1≤(L:ℝ) by exact_mod_cast hl)
  let t:=8*(g+Real.log L)
  have ht:32≤t:=by unfold t;linarith
  refine Win.weaken ((Win.batch (fun i =>
    make G fuel (hx i) (hp i) ht L dyadic)).map ?_) ?_
  · intro U h
    choose u hu row using h
    refine ⟨∑ i,c i•u i m,Width.sum (fun i _=>(hu i m hm).smul (hc i)) ?_,
      fun v hv => ?_⟩
    · rw [Finset.card_univ,Fintype.card_fin, ← log_le_iff_le_exp (by positivity)]
      (unfold t budget;have h:(1:ℝ)≤L:=(by exact_mod_cast hl);have hc:=fuel.big;have a:0≤C:=zero_le_one.trans hc;have b:1≤g+Real.log L:=(by linarith);linarith [mul_nonneg a (zero_le_one.trans b),mul_le_mul_of_nonneg_left b (mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) hW),mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) L),mul_le_mul_of_nonneg_right h log,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (show 0≤g by linarith)])
    · simp only [map_sum,map_smul]
      refine Prefix.of_rows hm ?_ f (fun i=>row i v hv)
      (have v:=mul_le_mul_of_nonneg_right (show 4≤exp g by linarith [Real.add_one_le_exp g]) (Real.exp_pos (-t)).le;refine (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg L)).trans ?_;rw [← Real.exp_add,← Real.exp_log (show (0:ℝ)<L by positivity),← Real.exp_add];exact Real.exp_le_exp.mpr (by unfold t;linarith))
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    (have v:=mul_le_mul_of_nonneg_right (show 4≤exp g by linarith [Real.add_one_le_exp g]) (Nat.cast_nonneg (α:=ℝ) L);refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (Real.exp_pos _).le) (Nat.cast_nonneg L)).trans ?_;rw [← Real.exp_log (show (0:ℝ)<L by positivity),← Real.exp_add,← Real.exp_add,← Real.exp_add];exact Real.exp_le_exp.mpr (by unfold t;linarith))
end Crown
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real NumberField Encoder
variable {K:Type} [Field K] {Ω:Type}
abbrev liftO (x:Ω→𝓞 K) (i:Ω):K:=x i
abbrev Watch.oe (w:Watch K Ω) (x:Ω→𝓞 K):=w.e (liftO x)
variable [NumberField K]
lemma Width.integer {a} {x:Ω→𝓞 K} (h:∀ i (σ:Arch K), ‖σ (x i)‖ ≤ exp a) :
    Width .wide a (liftO x) where
  finite:=(Embeddings.finite_of_norm_le K ℂ _).subset
    (by rintro _ ⟨i,rfl⟩;exact ⟨(x i).property,h i⟩)
  integral i:=⟨_,rfl⟩
  norm i σ _:=h i σ
structure Crown.Fuel (ϖ:𝓞 K) where
  C:ℝ
  ready:Sharp.Fuel (.wide (K:=K)) C
  W:ℝ
  nonneg:0≤W
  bound (σ:Arch K) : ‖σ ϖ‖ ≤ exp W
namespace Crown
lemma fuel (ϖ:𝓞 K) {C} (h:Sharp.Fuel (.wide (K:=K)) C):Nonempty (Fuel ϖ):=by
  obtain ⟨t,ht⟩:=(Set.finite_range (fun σ:Arch K => ‖σ ϖ‖)).bddAbove
  exact ⟨C,h,max t 0,le_max_right ..,fun σ =>
    (ht (Set.mem_range_self σ)).trans (by linarith [le_max_left t 0,Real.add_one_le_exp (max t 0)])⟩
namespace Fuel
variable {ϖ:𝓞 K} (f:Fuel ϖ)
def B:=1000*budget f.C f.W
omit [NumberField K] in
lemma budget_ok:1≤budget f.C f.W:=by
  (simp only [budget] at *; linarith [f.nonneg,f.ready.big])
omit [NumberField K] in
lemma big:1≤f.B:=by (simp only [B] at *; linarith [f.budget_ok])
variable (G:Game K) [G.Live] {m L:ℕ} {g a w:ℝ}
    {x p:Fin L→G.Ω→𝓞 K}
lemma integral
    (hs:Scale m L a) (hg:32≤g)
    (hx:∀ i s (σ:Arch K), ‖σ (x i s)‖ ≤ exp w)
    (hp:∀ i s (σ:Arch K), ‖σ (p i s)‖ ≤ exp w)
    {t:Fin L→K}
    (factor:∀ i, ∃ n≤L,(ϖ:K)^n*t i^m=ϖ^i.val) :
    G.Get (g+1) (fun U =>
      ∃ y:G.Ω→𝓞 K,
        (∀ s (σ:Arch K), ‖σ (y s)‖ ≤
          exp (L*w+budget f.C f.W*L*(g+log L))) ∧
        ∀ v∈U,Prefix m g (ϖ:K) t
          (fun i=>v.oe (x i)) (fun i=>v.oe (p i)) (v.oe y)):=by
  refine (code G (ϖ:=(ϖ:K)) (tint:=t) f.ready hg hs.lower hs.dyadic
    f.nonneg ?_ (fun i => .integer (hx i)) (fun i => .integer (hp i))).map ?_
  · intro i
    obtain ⟨n,hn,e⟩:=factor i
    refine ⟨_,e,⟨ϖ^n,by simp⟩,?_⟩
    intro σ _
    rw [map_pow,norm_pow]
    calc
      _≤exp f.W^n:=pow_le_pow_left₀ (norm_nonneg _) (f.bound _) _
      _=exp (n*f.W):=(exp_nat_mul ..).symm
      _≤_:=exp_le_exp.mpr (by (rify at *; nlinarith [f.nonneg]))
  · rintro U ⟨y,hy,h⟩
    have int (s):∃ z:𝓞 K,y s=z:=hy.integral s
    choose z e using int
    have eq:y=liftO z:=funext e
    subst y
    exact ⟨z,fun s σ=>hy.norm s σ trivial,h⟩
omit [NumberField K] in
lemma tint_factor (i:Fin L):∃ n≤L,(ϖ:K)^n*(tint ϖ m i:K)^m=ϖ^i.val:=by
  unfold tint
  split
  · exact ⟨i.val,i.isLt.le,by simp⟩
  · exact ⟨i.val-m,by omega,by rw [← pow_add,Nat.sub_add_cancel (by omega)]⟩
def seedPrecision (ε:ℝ):=32 - log ε
variable {ε D:ℝ}
lemma seed_big (hε:0<ε) (hle:ε≤1):32 ≤ seedPrecision ε:=by
  (unfold seedPrecision;linarith [Real.log_nonpos hε.le hle])
lemma seed_small (hε:0<ε) (hle:ε≤1) :
    exp (-4*seedPrecision ε)≤ε/100:=by
  (rw [le_div_iff₀ (by norm_num:(0:ℝ)<100)];let u := -4*seedPrecision ε;have e:100≤exp (log ε-u):=(by unfold u seedPrecision;linarith [Real.log_nonpos hε.le hle,Real.add_one_le_exp (log ε- -4*(32-log ε))]);refine (mul_le_mul_of_nonneg_left e (Real.exp_pos u).le).trans ?_;rw [← Real.exp_add,add_sub_cancel,Real.exp_log hε])
lemma seed
    (hs:Scale m L a) (hε:0<ε) (hle:ε≤1) (hD:f.B≤D)
    (hx:∀ i s,Cube w (x i s))
    (hp:∀ i s,Cube w (p i s)) :
    G.Win (0.9*(L*ε)) (fun U =>
      ∃ y:G.Ω→𝓞 K,
        (∀ s,Cube (L*w+L*(D*log (2*L/ε))) (y s)) ∧
        ∀ v∈U,Prefix m (seedPrecision ε) (ϖ:K) (fun _=>1)
          (fun i=>v.oe (x i)) (fun i=>v.oe (p i)) (v.oe y)):=by
  have size {z:𝓞 K} (h:Cube w z) (σ:Arch K) : ‖σ z‖ ≤ exp w :=
    (norm_le_har (h σ) (h _)).trans (by linarith [exp_pos w])
  have hL:1≤L:=hs.pos.trans_le hs.lower
  refine ((f.integral G hs (seed_big hε hle)
    (fun i s=>size (hx i s)) (fun i s=>size (hp i s))
    (t:=fun _=>1) (fun i=>⟨i.val,i.isLt.le,by simp⟩)).win.weaken
      (by (unfold seedPrecision;rw [show -(32-log ε+1)=log ε - 33 by ring,Real.exp_sub,Real.exp_log hε,div_le_iff₀ (Real.exp_pos _)];have k:(1:ℝ)≤L:=(by exact_mod_cast hL);have u:=mul_le_mul_of_nonneg_right k hε.le;linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 33) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) hε.le)]))).map ?_
  rintro U ⟨y,hy,g⟩
  refine ⟨y,fun s σ=>(abs_har_le ..).trans
    ((mul_le_mul_of_nonneg_left (hy s σ) (by positivity)).trans ?_),g⟩
  have:seedPrecision ε+log L+2≤100*log (2*L/ε):=by
    (unfold seedPrecision;rw [Real.log_div (by positivity) hε.ne',Real.log_mul (by norm_num) (by positivity)];have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 2⁻¹);rw [Real.log_inv] at h;linarith [Real.log_nonpos hε.le hle,Real.log_nonneg (show (1:ℝ)≤L by exact_mod_cast hL)])
  have g0:=seed_big hε hle
  have l:=log_nonneg (show 1≤(L:ℝ) by (rify at *; linarith ))
  have e:(L*w+budget f.C f.W*L*(seedPrecision ε+log L))+2 ≤
      L*w+L*(D*log (2*L/ε)):=by
    have e0:budget f.C f.W*(seedPrecision ε+log L)+2≤D*log (2*L/ε):=by
      (simp only [B] at *; nlinarith [this,hD,g0,l,f.budget_ok])
    (rify at *; nlinarith [e0,hL])
  (rw [le_div_iff₀ (by norm_num:(0:ℝ)<2),mul_comm 2,mul_assoc];refine (mul_le_mul_of_nonneg_left (show (2:ℝ)*2≤exp 2 by have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1+1) (Real.add_one_le_exp 1) 2;rw [← Real.exp_nat_mul] at h;norm_num at h;linarith) (Real.exp_pos _).le).trans ?_;rw [← Real.exp_add];exact Real.exp_le_exp.mpr e)
end Fuel
end Crown
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Filter Spectrum
namespace Microscope
abbrev Index:=Finset {x:ℝ // x≠0}×OrderDual {x:ℝ // 0<x}
def ultra:Ultrafilter Index:=Ultrafilter.of atTop
abbrev flt:Filter Index:=ultra
lemma large (i:Index):∀ᶠ j in flt,i≤j :=
  (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
lemma all {F:Index→Type} [∀ i,Nonempty (F i)] {p:∀ i,F i→Prop}
    (h:∀ x:∀ i,F i, ∀ᶠ i in flt,p i (x i)) :
    ∀ᶠ i in flt, ∀ x,p i x:=by
  have aux (i:Index):∃ a,p i a → ∀ x,p i x:=by
    by_cases h:∀ x,p i x
    · exact ⟨Classical.ofNonempty,fun _=>h⟩
    obtain ⟨a,ha⟩:=not_forall.mp h
    exact ⟨a,fun e=>(ha e).elim⟩
  choose a ha using aux
  exact (h a).mono ha
abbrev Big (A:Type 1):=Germ flt A
variable {A:Type 1}
def mk (x:Index→A):Big A:=(x:Big A)
lemma ind {p:Big A→Prop} (x:Big A) (h:∀ x,p (mk x)):p x :=
  Germ.inductionOn x h
lemma equal {x y:Index→A} :
    mk x=mk y ↔ ∀ᶠ i in flt,x i=y i :=
  Germ.coe_eq
lemma byRow {x y:Index→A} (h:∀ i,x i=y i):mk x=mk y :=
  congrArg _ (funext h)
lemma pred (p:A→Prop) (x) :
    Germ.LiftPred p (mk x) ↔ ∀ᶠ i in flt,p (x i):=Iff.rfl
lemma plus [Add A] (x y:Index→A):mk x+mk y=mk (fun i=>x i+y i):=rfl
lemma minus [Neg A] (x:Index→A) : - mk x=mk (fun i => -x i):=rfl
lemma times [Mul A] (x y:Index→A):mk x*mk y=mk (fun i=>x i*y i):=rfl
lemma zero [Zero A]:(0:Big A)=mk (fun _=>0):=rfl
lemma one [One A]:(1:Big A)=mk (fun _=>1):=rfl
lemma scale {K:Type} [SMul K A] (c:K) (x:Index→A) :
    c•mk x=mk (fun i=>c•x i):=rfl
variable {K:Type} [Field K] [CommRing A]
abbrev bigAlg [Algebra K A]:Algebra K (Big A) :=
  Algebra.ofModule
    (by
      intro c x y
      induction x using ind;induction y using ind
      simp only [times,scale,smul_mul_assoc])
    (by
      intro c x y
      induction x using ind;induction y using ind
      simp only [times,scale,mul_smul_comm])
local instance rinst682dcc66:rankInstanceType (@bigAlg) := @bigAlg
section
variable [Algebra K A]
def lift (f:Index→A →ₗ[K] A):Big A →ₗ[K] Big A where
  toFun:=Germ.map' (fun x i=>f i (x i))
    (fun _ _ h=>h.mono (fun _ hi=>congrArg _ hi))
  map_add' x y:=by
    induction x using ind with | _ x =>
    induction y using ind with | _ y =>
    exact byRow (fun i=>map_add (f i) (x i) (y i))
  map_smul' c x:=by
    induction x using ind with | _ x =>
    exact byRow (fun i=>map_smul (f i) c (x i))
lemma apply (f:Index→A →ₗ[K] A) (x) :
    lift f (mk x)=mk (fun i=>f i (x i)):=rfl
lemma commute {f g:Index→A →ₗ[K] A} (h:∀ i,Function.Commute (f i) (g i)) :
    Function.Commute (lift f) (lift g):=by
  intro x
  induction x using ind with | _ x=>exact byRow (fun i=>h i (x i))
end
section
variable {F:Index→Type} [∀ i,Fintype (F i)]
def Total (f:(∀ i,F i)→Big A) (x:Big A) :=
  ∃ g:∀ i,F i→A,
    (∀ j,f j=mk (fun i=>g i (j i)))∧x=mk (fun i => ∑ k,g i k)
variable {f g:(∀ i,F i)→Big A} {x y:Big A}
lemma total_zero:Total (fun _:∀ i,F i=>0) (0:Big A) :=
  ⟨fun _ _=>0,fun _=>rfl,by rw [zero];simp only [Finset.sum_const_zero]⟩
lemma total_add (hf:Total f x) (hg:Total g y):Total (fun j=>f j+g j) (x+y):=by
  obtain ⟨a,ha,rfl⟩:=hf
  obtain ⟨b,hb,rfl⟩:=hg
  exact ⟨fun i k=>a i k+b i k,
    fun j=>by simp only [ha,hb,plus],by simp only [plus,Finset.sum_add_distrib]⟩
lemma total_right (h:Total f x) (y):Total (fun j=>f j*y) (x*y):=by
  obtain ⟨a,ha,rfl⟩:=h
  induction y using ind with | _ y =>
  exact ⟨fun i k=>a i k*y i,
    fun j=>by simp only [ha,times],by simp only [times,Finset.sum_mul]⟩
lemma total_map [Algebra K A] (h:Total f x) (l:Index→A →ₗ[K] A) :
    Total (fun j=>lift l (f j)) (lift l x):=by
  obtain ⟨a,ha,rfl⟩:=h
  exact ⟨fun i k=>l i (a i k),fun j=>by simp only [ha,apply],by simp only [apply,map_sum]⟩
variable [∀ i,Nonempty (F i)]
lemma total_unique (h:Total f x) (g:Total f y):x=y:=by
  obtain ⟨a,ha,rfl⟩:=h
  obtain ⟨b,hb,rfl⟩:=g
  have e:∀ᶠ i in flt, ∀ j,a i j=b i j :=
    all (fun j=>equal.mp ((ha j).symm.trans (hb j)))
  exact equal.mpr (e.mono fun i hi=>by rw [funext hi])
lemma total_subgroup (V:AddSubgroup A) (h:Total f x)
    (hf:∀ j,Germ.LiftPred (· ∈ V) (f j)) :
    Germ.LiftPred (· ∈ V) x:=by
  obtain ⟨a,ha,rfl⟩:=h
  simp only [ha,pred] at hf ⊢
  have e:∀ᶠ i in flt, ∀ j,a i j∈V:=all hf
  exact e.mono fun i hi=>V.sum_mem (fun j _=>hi j)
end
variable [Algebra K A] {S:Scene} (p:Action S K A)
def action:Action S K (Big A) where
  e F U:=lift (fun _=>p.e F U)
  univ F x:=by
    induction x using ind
    simp only [apply,p.univ]
  empty F x:=by
    induction x using ind
    simp only [apply,p.empty,zero]
  cut F _ _ _ h x:=by
    induction x using ind
    simp only [apply,plus,p.cut F h]
  inter F _ _ hu hv x:=by
    induction x using ind
    simp only [apply,p.inter F hu hv]
  one F _ hu h0:=by simp only [one,apply,p.one F hu h0]
  one_zero F _ hu h0:=by simp only [one,apply,p.one_zero F hu h0,zero]
  mul F _ _ _ hu hv hw h:=by
    intro a b ha hb
    induction a using ind;induction b using ind
    simp only [times,apply,equal] at *
    exact (ha.and hb).mono fun _ g=>p.mul F hu hv hw h g.1 g.2
  cross h:=by
    intro a ha
    induction a using ind
    simp only [apply,equal] at *
    exact ha.mono fun _ g=>p.cross h g
lemma cut_big (n:Normal S) (c:ℝ) :
    n.cut (action p) c=lift (fun _=>n.cut p c):=rfl
lemma lift_bound (f:Index→A →ₗ[K] A) {n:Normal S} {c:ℝ} (hc:c≠0)
    (h:∀ᶠ i in flt, ∀ x,Below n p c (f i x))
    (x:Big A):Below n (action p) c (lift f x):=by
  induction x using ind
  refine ⟨hc, ?_⟩
  simp only [cut_big,apply,equal]
  exact h.mono fun _ hi=>(hi _).eq
def Stable (V:AddSubgroup A) :=
  ∀ (F:Frame S) U,IsCell U → ∀ x∈V,p.e F U x∈V
structure Piece where
  l:A →ₗ[K] A
  comm F U:IsCell U→Function.Commute l (p.e F U)
  idem x:l (l x)=l x
  mem V (h:Stable p V):∀ x∈V,l x∈V
variable {p}
lemma Piece.commCut (s:Piece p) (n:Normal S) {c:ℝ} (hc:c≠0) :
    Function.Commute s.l (n.cut p c) :=
  s.comm _ _ (isCell_half _ hc)
def Piece.cut (s:Piece p) {n:Normal S} (hn:n.Horizontal)
    {c:ℝ} (hc:c≠0):Piece p where
  l:=(n.cut p c).comp s.l
  comm F U hu:=(hn.comm hu hc).comp_left (s.comm F U hu)
  idem x:=by
    simp only [LinearMap.comp_apply]
    rw [s.commCut n hc _,s.idem]
    exact (n.below p hc _).eq
  mem V h x hx:=h _ _ (isCell_half _ hc) _ (s.mem V h x hx)
def Piece.Decides (s:Piece p) (c:ℝ) :=
  (∀ x,Below (hdir S) p c (s.l x)) ∨
  (∀ x,Below (-hdir S) p (-c) (s.l x))
lemma Piece.Decides.cut {s:Piece p} {c:ℝ} (h:s.Decides c)
    {n:Normal S} (hn:n.Horizontal) {d:ℝ} (hd:d≠0) :
    (s.cut hn hd).Decides c:=by
  have e (x):(s.cut hn hd).l x=s.l (n.cut p d x) :=
    (s.commCut n hd x).symm
  unfold Piece.Decides
  simp only [e]
  exact h.imp (fun g _=>g _) (fun g _=>g _)
variable (p)
structure Partition (t:Finset {x:ℝ // x≠0}) where
  J:Type
  [fin:Fintype J]
  [ne:Nonempty J]
  piece:J→Piece p
  dec j:∀ c∈t,(piece j).Decides c
  total x : ∑ j,(piece j).l x=x
instance rinsta010e116:rankInstanceType (@Partition.fin) := @Partition.fin
instance rinst6421325a:rankInstanceType (@Partition.ne) := @Partition.ne
lemma parts (t):Nonempty (Partition p t):=by
  classical
  induction t using Finset.induction with
  | empty =>
    let s:Piece p :=
      ⟨LinearMap.id,fun _ _ _ _=>rfl,fun _=>rfl,fun _ _ _=>id⟩
    exact ⟨⟨Unit,fun _=>s,by simp,by simp [s]⟩⟩
  | @insert c t _ ih =>
    let z:=ih.some
    have h:=c.property
    have hn:=neg_ne_zero.mpr h
    let f (j:z.J):=(z.piece j).cut Normal.horiz_pos h
    let g (j:z.J):=(z.piece j).cut Normal.horiz_neg hn
    refine ⟨⟨z.J ⊕ z.J,Sum.elim f g, ?_, ?_⟩⟩
    · intro j d hd
      rcases Finset.mem_insert.mp hd with rfl|hd
      · cases j
        · exact Or.inl (fun _=>Normal.below _ _ h _)
        · exact Or.inr (fun _=>Normal.below _ _ hn _)
      cases j
      · exact (z.dec _ _ hd).cut Normal.horiz_pos h
      · exact (z.dec _ _ hd).cut Normal.horiz_neg hn
    · intro x
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact Eq.trans (Finset.sum_congr rfl (fun j _ =>
        (hdir S).split p h ((z.piece j).l x))) (z.total x)
def row (i:Index):=(parts p i.1).some
def pr (j:∀ i,(row p i).J) (i:Index):=((row p i).piece (j i)).l
lemma split_decides (j) {c:ℝ} (hc:c≠0) :
    (∀ x,Below (hdir S) (action p) c (lift (pr p j) x)) ∨
    (∀ x,Below (-hdir S) (action p) (-c) (lift (pr p j) x)):=by
  have e:∀ᶠ i in flt,((row p i).piece (j i)).Decides c:=by
    apply (large ({⟨c,hc⟩},⟨1,one_pos⟩)).mono
    intro i hi
    exact (row p i).dec _ ⟨c,hc⟩ (hi.1 (Finset.mem_singleton_self _))
  unfold Piece.Decides at e
  exact (Ultrafilter.eventually_or.mp e).imp (lift_bound _ _ hc)
    (lift_bound _ _ (neg_ne_zero.mpr hc))
def eps (i:Index):ℝ:=i.2.1
lemma eps_pos (i):0<eps i:=i.2.2
def offset (l:Line) (i:Index):=if l.fst<l.snd then eps i else -eps i
lemma offset_ne (l i):offset l i≠0:=by
  unfold offset;split
  · exact (eps_pos i).ne'
  · exact neg_ne_zero.mpr (eps_pos i).ne'
lemma offset_neg (l i):offset (-l) i = -offset l i:=by
  rcases lt_or_gt_of_ne l.ne with h|h <;>
    simp [offset,h,h.not_gt]
lemma offset_small (l) {d:ℝ} (hd:0<d) :
    ∀ᶠ i in flt,offset l i≤d:=by
  apply (large (∅, ⟨d,hd⟩)).mono
  intro i hi
  unfold offset;split
  · exact hi.2
  · linarith [eps_pos i]
variable (T:Tripods S)
def angular (l:Line) (t:ℝ) (i:Index) :=
  (l.tilt T t).cut p (offset l i)
def lens:Stage K where
  S:=S
  T:=T
  A:=Big A
  p:=action p
  I:=∀ i,(row p i).J
  Tot:=Total
  zero:=total_zero
  add:=total_add
  unique:=total_unique
  right:=total_right
  cell h _ _:=total_map h _
  slice j:=lift (pr p j)
  slices x:=by
    induction x using ind with | _ x =>
    exact ⟨fun i j=>((row p i).piece j).l (x i),fun _=>rfl,
      byRow (fun _=>((row p _).total _).symm)⟩
  slice_tot h j:=total_map h _
  slice_comm j F U hu:=commute (fun i=>((row p i).piece (j i)).comm F U hu)
  slice_id j x:=by
    induction x using ind
    simp only [apply]
    exact byRow (fun i=>((row p i).piece (j i)).idem _)
  decides j _ hc:=split_decides p j hc
  high l t:=lift (angular p T l t)
  high_tot h _ _:=total_map h _
  high_slice l t j:=commute (fun i =>
    (((row p i).piece (j i)).commCut _ (offset_ne l i)).symm)
  high_cut l t _ h _ hc:=commute (fun i=>h.comm (offset_ne l i) hc)
  high_high h t u:=commute (fun i =>
    (h.tilt T t u).comm (offset_ne _ i) (offset_ne _ i))
  high_split l t x:=by
    induction x using ind
    simp only [apply,plus]
    apply byRow
    intro i
    unfold angular
    rw [(l.flip T t).cut_eq p (offset_ne _ i),offset_neg,Normal.split _ _ (offset_ne l i)]
  high_bound l t x:=by
    intro d hd hd'
    refine lift_bound _ _ hd' ((offset_small l hd).mono ?_) x
    intro i hi y
    exact ((l.tilt T t).below p (offset_ne l i) y).mono hi hd'
def seq (x:Index→A):(lens p T).A:=mk x
lemma seq_ind {P:(lens p T).A→Prop} (x) (h:∀ x,P (seq p T x)):P x :=
  ind x h
def embed:A →ₐ[K] (lens p T).A where
  toFun x:=seq p T (fun _=>x)
  map_add' _ _:=rfl
  map_mul' _ _:=rfl
  map_one':=rfl
  map_zero':=rfl
  commutes' c:=by
    change mk (fun _=>algebraMap K A c)=mk (fun _=>c•(1:A))
    simp only [Algebra.smul_def,mul_one]
lemma embed_inj:Function.Injective (embed p T) :=
  fun _ _ h=>(equal.mp h).exists.choose_spec
lemma embed_e (F:Frame S) (U:Set F.M) (x:A) :
    (lens p T).p.e F U (embed p T x)=embed p T (p.e F U x):=rfl
variable {V W Z:AddSubgroup A}
lemma stable_lift
    (f:Index→A →ₗ[K] A) (hf:∀ i, ∀ y∈V,f i y∈V)
    {x:Big A} (hx:Germ.LiftPred (· ∈ V) x) :
    Germ.LiftPred (· ∈ V) (lift f x):=by
  induction x using ind
  simp only [apply,pred] at hx ⊢
  exact hx.mono (fun i=>hf i _)
variable {p}
def Stable.port (h:Stable p V):(lens p T).Port where
  ok:=Germ.LiftPred (· ∈ V)
  zero:=(pred _ _).mpr (.of_forall (fun _=>V.zero_mem))
  addition:=by
    change ∀ {x y:Big A},_→_→Germ.LiftPred (· ∈ V) (x+y)
    intro x y
    induction x using ind;induction y using ind
    simp only [pred,plus]
    exact fun hx hy=>(hx.and hy).mono (fun _ a=>V.add_mem a.1 a.2)
  negative:=by
    change ∀ {x:Big A},_→Germ.LiftPred (· ∈ V) (-x)
    intro x
    induction x using ind
    simp only [pred,minus]
    exact fun hx=>hx.mono (fun _ a=>V.neg_mem a)
  total:=total_subgroup V
  slicing hx j:=stable_lift (pr p j) (fun i=>((row p i).piece (j i)).mem V h) hx
  cutting:=by
    intro x n hx _ c hc
    exact stable_lift (fun _=>n.cut p c) (fun _=>h _ _ (isCell_half _ hc)) hx
namespace Stable
variable (hV:Stable p V) (hW:Stable p W) (hZ:Stable p Z)
lemma port_all:(hV.port T).All :=
  fun l _ hx t=>stable_lift (angular p T l t)
    (fun i=>hV _ _ (isCell_half _ (offset_ne l i))) hx
lemma seq_iff {x:Index→A}:hV.port T (seq p T x) ↔ ∀ᶠ i in flt,x i∈V:=Iff.rfl
lemma embed_iff {x}:hV.port T (embed p T x)↔x∈V:=eventually_const
lemma mono (e:V≤W):hV.port T≤hW.port T:=by
  intro x
  induction x using seq_ind
  rw [seq_iff,seq_iff]
  exact fun h=>h.mono (fun _ a=>e a)
lemma product (h:∀ x∈V, ∀ y∈W,x*y∈Z) :
    (hV.port T).Product (hW.port T) (hZ.port T):=by
  intro x y
  induction x using seq_ind with | _ x =>
  induction y using seq_ind with | _ y =>
  rw [seq_iff,seq_iff]
  intro hx hy
  change hZ.port T (seq p T (fun i=>x i*y i))
  rw [seq_iff]
  exact (hx.and hy).mono (fun _ a=>h _ a.1 _ a.2)
lemma ideal (h:∀ x∈V, ∀ y,x*y∈V):(hV.port T).Ideal:=by
  intro x hx y
  induction x using seq_ind with | _ x =>
  induction y using seq_ind with | _ y =>
  change hV.port T (seq p T (fun i=>x i*y i))
  rw [seq_iff] at hx ⊢
  exact hx.mono (fun _ a=>h _ a _)
end Stable
lemma seq_sq (x):(seq p T x)^2=seq p T (fun i=>(x i)^2):=by
  simp only [sq];rfl
end Microscope
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Stage Real
variable {K:Type} [Field K]
structure Resolution where
  p:ℝ
  big:32≤p
namespace Resolution
variable (r:Resolution)
def gap:=exp (-256*r.p)
def radius:=exp (10^7*r.p)
def eta:=exp (-(10^9)*r.p)
lemma gap_pos:0<r.gap:=exp_pos _
lemma eta_pos:0<r.eta:=exp_pos _
lemma eta_small:r.eta≤r.gap:=by exact Real.exp_le_exp.mpr (by linarith [r.big])
lemma gap_le:r.gap≤1:=by exact Real.exp_le_one_iff.mpr (by linarith [r.big])
lemma radius_big:100≤r.radius:=by exact (le_trans (by linarith [r.big]) (Real.add_one_le_exp (10^7*r.p)))
def coarse:Mesh:=⟨r.gap,exp (256*r.p),r.gap_pos,by exact Real.exp_le_exp.mpr (by linarith [r.big])⟩
def fine:Mesh:=⟨r.eta,r.radius,r.eta_pos,by exact Real.exp_le_exp.mpr (by linarith [r.big])⟩
def out:Mesh:=⟨r.eta,8*r.radius,r.eta_pos,by linarith [r.eta_small,r.gap_le,r.radius_big]⟩
lemma room:3*r.coarse.rad+4≤r.radius:=by
  change 3*exp (256*r.p)+_≤_
  have a:1≤exp (256*r.p):=by exact Real.one_le_exp_iff.mpr (by linarith [r.big])
  have b:8*exp (256*r.p)≤r.radius:=by (unfold radius;refine (mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp ((10^7*r.p)-(256*r.p)))) (Real.exp_pos (256*r.p)).le).trans ?_ <;> first | (rw [← Real.exp_add,sub_add_cancel]) | linarith [r.big])
  linarith
lemma coarse_size:Fintype.card r.coarse.I≤exp (600*r.p):=by
  refine r.coarse.short.trans ?_
  dsimp only [coarse]
  (unfold gap;rw [← Real.exp_sub];refine (mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp ((600*r.p)-(256*r.p-(-256*r.p))))) (Real.exp_pos (256*r.p-(-256*r.p))).le).trans ?_ <;> first | (rw [← Real.exp_add,sub_add_cancel]) | linarith [r.big])
lemma fine_size:Fintype.card r.fine.I≤exp (10^10*r.p):=by
  refine r.fine.short.trans ?_
  dsimp only [fine]
  (unfold radius eta;rw [← Real.exp_sub];refine (mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp ((10^10*r.p)-(10^7*r.p-(-(10^9)*r.p))))) (Real.exp_pos (10^7*r.p-(-(10^9)*r.p))).le).trans ?_ <;> first | (rw [← Real.exp_add,sub_add_cancel]) | linarith [r.big])
lemma out_size:Fintype.card r.out.I≤exp (10^10*r.p):=by
  refine r.out.short.trans ?_
  dsimp only [out]
  (unfold radius eta;rw [mul_div_assoc, ← Real.exp_sub,← mul_assoc];refine (mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp ((10^10*r.p)-(10^7*r.p-(-(10^9)*r.p))))) (Real.exp_pos (10^7*r.p-(-(10^9)*r.p))).le).trans ?_ <;> first | (rw [← Real.exp_add,sub_add_cancel]) | linarith [r.big])
variable {R:Stage K}
def After (f:R.A→R.A) (l:Line) (a:ℝ) (x:R.A) :=
  ∀ p:R.Point,R.Mark l (a*p.r) (f (p.e x))
def Small (axis:Axis) (f:R.A→R.A) (x:R.A) :=
  ∀ m:Line,m.axis=axis→After f m (-r.radius) x
structure Prepared (axis:Axis) (x:R.A):Prop where
  first:R.Bounded (Line.base axis) r.coarse.rad x
  bin k:r.Small axis (R.box (Line.base axis) (r.coarse.label k) (r.coarse.right k)) x
  sign (l:Line):l.axis=axis →
    After (R.high l 0) l (2*r.gap) x∧r.Small axis (R.high l 0) x
variable {r} {f:R.A→R.A} {l:Line} {a:ℝ} {x y:R.A} {axis:Axis}
lemma after_iff (h:R.Matches f x y):After f l a x↔R.Slope l a y:=by
  unfold After Slope;exact forall_congr' fun p=>by rw [h p]
lemma Small.bound (g:r.Small axis f x) (h:R.Matches f x y) (hl:l.axis=axis) :
    R.Bounded l r.radius y :=
  ⟨(after_iff h).mp (g _ hl),(after_iff h).mp (g (-l) hl)⟩
lemma After.keep (g:After f l a x) {u:Cuts} {i}
    (h:R.Matches (u.act R) x y) (hu:u.Over i) (hi:l.axis≠i)
    (e:Function.Commute f (u.act R)) :
    After f l a y:=by
  intro p
  rw [h p,e _]
  exact hu.mark hi (g p)
lemma Prepared.take (g:r.Prepared axis x) {u:Cuts} {i}
    (h:R.Matches (u.act R) x y) (hu:u.Over i) (hi:axis≠i) :
    r.Prepared axis y where
  first :=
    ⟨fun p=>by rw [h p];exact hu.mark hi (g.first.lo p),
     fun p=>by rw [h p];exact hu.mark hi (g.first.hi p)⟩
  bin k m hm:=(g.bin k m hm).keep h hu (hm ▸ hi) (hu.comm_box hi _ _)
  sign l hl :=
    let e:=hu.comm (R:=R) (l:=l) (hl ▸ hi) 0
    ⟨(g.sign l hl).1.keep h hu (hl ▸ hi) e,
     fun m hm=>((g.sign l hl).2 m hm).keep h hu (hm ▸ hi) e⟩
end Resolution
namespace Game
open Resolution
private lemma lines {G:Game K} {P:Line→G.Scope→Prop} {g}
    (h:∀ l,G.Get g (P l)) :
    G.Get (g-8) (fun U=>∀ l,P l U):=by
  let:=Fintype.ofFinite Line
  refine Get.batch h _ ?_
  have n:=Fintype.card_le_of_injective (fun l:Line=>(l.axis,l.fst,l.snd))
    (by rintro ⟨i,r,s,h⟩ ⟨j,t,u,f⟩ e;cases e;rfl)
  simp only [Axis,Fintype.card_prod,Fintype.card_fin] at n
  (have h:(Fintype.card Line:ℝ)≤81:=(by exact_mod_cast (show Fintype.card Line≤81 by omega));have t:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2+1) (Real.add_one_le_exp 2) 4;rw [← Real.exp_nat_mul] at t;rw [show g-(g-8)=(8:ℝ) by ring];exact h.trans (by norm_num at t;exact t))
variable (G:Game K) [G.Live] {r:Resolution} {x:G.Signal}
private lemma bound (hx:Integer (100000*r.p) x) :
    G.Get (50000*r.p) (fun U=>∀ w∈U, ∀ l,w.Slope l (-r.radius) x):=by
  have hr:=r.big
  refine (lines (Live.compact (by linarith) hx)).use (by linarith) ?_
  exact fun _ h w hw l=>(h l w hw).lower (by exact neg_le_neg (Real.exp_le_exp.mpr (by linarith [r.big])))
private lemma sign (hx:Integer r.p x) (axis) (l:Line) :
    G.Get (3*r.p) (fun U=>∀ w∈U,
      After (w.R.high l 0) l (2*r.gap) (w.e x)∧r.Small axis (w.R.high l 0) (w.e x)):=by
  have hr:=r.big
  refine (G.scatter (show 1≤4*r.p by linarith) (hx.mono (by linarith)) l).bind (by linarith) ?_
  rintro U ⟨y,_,hy,h⟩
  refine (G.bound (r:=r) ((hy false).mono (by linarith))).use (by linarith) ?_
  intro V g sub w hw
  obtain ⟨e,s⟩:=h w (sub hw) false
  exact ⟨(after_iff e).mpr (s.lower (by (unfold gap;refine (mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp ((-32*(4*r.p))-(-256*r.p)))) (Real.exp_pos (-256*r.p)).le).trans ?_ <;> first | (rw [← Real.exp_add,sub_add_cancel]) | linarith [r.big]))),
    fun m _=>(after_iff e).mpr (g w hw m)⟩
private lemma cell (hx:Integer r.p x) (axis) (k:r.coarse.I) :
    G.Get (900*r.p) (fun U=>∀ w∈U,r.Small axis
      (w.R.box (Line.base axis) (r.coarse.label k) (r.coarse.right k)) (w.e x)):=by
  have hr:=r.big
  have h:=G.take_int (show 1≤1000*r.p by linarith) (hx.mono (by linarith)) (Line.base axis)
  refine (h (r.coarse.label k)).bind (by linarith) ?_
  rintro U ⟨y,hy,f⟩
  refine (h (r.coarse.right k)).bind (by linarith) ?_
  rintro V ⟨z,hz,g⟩
  refine (G.bound (r:=r) ((hy.sub hz).mono (by linarith))).use (by linarith) ?_
  intro W t sv su w hw m _
  have b:=t w hw m
  rw [Watch.Slope,map_sub] at b
  exact (after_iff ((f w (su hw)).diff (g w (sv hw)))).mpr b
lemma prepare (hx:Integer r.p x) (axis) :
    G.Get (2*r.p) (fun U=>∀ w∈U,r.Prepared axis (w.e x)):=by
  have hr:=r.big
  have f:=lines (Live.compact (G:=G) (show 1≤4*r.p by linarith) (hx.mono (by linarith)))
  have s:=lines (G.sign hx axis)
  have c:=Get.batch (G.cell hx axis) (10*r.p) (by exact r.coarse_size.trans (Real.exp_le_exp.mpr (by linarith [r.big])))
  refine (((f.both s (c:=2*r.p+1) (by linarith) (by linarith))).both c le_rfl (by linarith)).map ?_
  rintro U ⟨⟨first,sg⟩,bin⟩ w hw
  have e' : -r.coarse.rad ≤ -exp (32*(4*r.p)):=by dsimp [coarse];exact neg_le_neg (Real.exp_le_exp.mpr (by linarith [r.big]))
  exact ⟨⟨(first _ w hw).lower e',(first _ w hw).lower e'⟩,
    fun k=>bin k w hw,fun l _=>sg l w hw⟩
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
abbrev Trio (α:Type*):=Fin 3→α
def tray {α:Type*} (a b c:α):Trio α := ![a,b,c]
section
variable {α:Type*}
@[simp] lemma tray0 (a b c:α):tray a b c 0=a:=rfl
@[simp] lemma tray1 (a b c:α):tray a b c 1=b:=rfl
@[simp] lemma tray2 (a b c:α):tray a b c 2=c:=rfl
lemma tray_eta (x:Trio α):tray (x 0) (x 1) (x 2)=x:=by
  funext i;fin_cases i <;> rfl
lemma three {P:Fin 3→Prop} (a:P 0) (b:P 1) (c:P 2):∀ i,P i:=by
  intro i;fin_cases i
  · exact a
  · exact b
  · exact c
def Trio.total [Add α] (x:Trio α):=x 0+(x 1+x 2)
def Trio.shift (j:Fin 3) (x:Trio α):Trio α:=fun i=>x (j+i)
@[simp] lemma Trio.total_shift [AddCommMonoid α] (j) (x:Trio α) :
    (x.shift j).total=x.total:=by
  unfold total shift
  simp only [← add_assoc]
  refine three (P:=fun j=>x (j+0)+x (j+1)+x (j+2)=_) rfl ?_ ?_ j
  · exact (add_rotate _ _ _).symm
  · exact add_rotate _ _ _
end
def Trio.avg (t x:Trio ℝ):=t 0*x 0+(t 1*x 1+t 2*x 2)
structure Interior (t:Trio ℝ):Prop where
  nonneg i:0≤t i
  upper i:t i≤0.95
  total:t.total=1
variable {K:Type} [Field K]
namespace Stage
def corner:Knife:=⟨0.9,0.01,by positivity,by norm_num,by norm_num⟩
variable {R:Stage K} (n:ℕ) (p:R.Point)
def tri (X:Trio R.A) :=
  p.e (X 0*(X 1*X 2)) -
    (corner.select n p (X 0) (X 1*X 2) +
      (corner.select n p (X 1) (X 2*X 0) +
        corner.select n p (X 2) (X 0*X 1)))
namespace tri
lemma sign {x:R.A} (hx:R.Pos x) (sq:x*x=1) :
    tri n p (fun _=>x)=(-2:K)•p.e x:=by
  rw [tri,sq,mul_one,corner.unit _ _ hx,neg_smul,two_smul K];abel
lemma tray_eq (X:Trio R.A):tri n p (tray (X 0) (X 1) (X 2))=tri n p X:=rfl
lemma cycle (x y z):tri n p (tray y z x)=tri n p (tray x y z):=by
  simp only [tri,tray0,tray1,tray2,mul_comm,mul_left_comm,add_comm,add_left_comm]
lemma shift (X):∀ j,tri n p (Trio.shift j X)=tri n p X :=
  three rfl (cycle n p (X 0) (X 1) (X 2)) (cycle n p (X 2) (X 0) (X 1)).symm
lemma lin1 (y z):R.Lin (fun x=>tri n p (tray x y z)):=by
  have f:=corner.form n p
  exact ((Lin.slice p.i).comp (Lin.right (y*z))).minus
    ((f.lin1 (y*z)).plus (((f.lin2 y).comp (Lin.left z)).plus
      ((f.lin2 z).comp (Lin.right y))))
lemma lin2 (x z):R.Lin (fun y=>tri n p (tray x y z)):=by
  simp_rw [← cycle n p x]
  exact lin1 n p z x
lemma lin3 (x y):R.Lin (fun z=>tri n p (tray x y z)):=by
  simp_rw [fun z=>cycle n p z x y]
  exact lin1 n p x y
variable {X Y:Trio R.A}
lemma diff (X Y:Trio R.A) :
    tri n p X - tri n p Y =
      tri n p (tray (X 0 - Y 0) (X 1) (X 2)) +
      tri n p (tray (Y 0) (X 1 - Y 1) (X 2)) +
      tri n p (tray (Y 0) (Y 1) (X 2 - Y 2)):=by
  have a:=(lin1 n p (X 1) (X 2)).sub (X 0) (Y 0)
  have b:=(lin2 n p (Y 0) (X 2)).sub (X 1) (Y 1)
  have c:=(lin3 n p (Y 0) (Y 1)).sub (X 2) (Y 2)
  rw [a,b,c,tray_eq,tray_eq,sub_add_sub_cancel,sub_add_sub_cancel]
lemma rate (X):R.Rate p.r (tri n p X):=by
  have add:∀ {x y},R.Rate p.r x→R.Rate p.r y→R.Rate p.r (x+y) :=
    fun a b=>⟨a.ge.add b.ge,a.le.add b.le⟩
  have sub:∀ {x y},R.Rate p.r x→R.Rate p.r y→R.Rate p.r (x-y) :=
    fun a b=>⟨a.ge.sub b.ge,a.le.sub b.le⟩
  exact sub (p.loc _) (add (corner.rate ..) (add (corner.rate ..) (corner.rate ..)))
lemma grade {M:Type*} [AddCommMonoid M] {B:M→R.Port}
    (st:∀ a,(B a).Hardy) (mul:∀ {a b},(B a).Product (B b) (B (a+b)))
    {d:Trio M} (hx:∀ i,B (d i) (X i)) :
    B d.total (tri n p X):=by
  have s i j k (e:d i+(d j+d k)=d.total) :
      B d.total (corner.select n p (X i) (X j*X k)):=by
    rw [← e]
    exact (corner.form n p).pass (st _) (st _) (st _) mul (hx i) (mul (hx j) (hx k))
  exact ((mul (hx 0) (mul (hx 1) (hx 2))).slice p.i).sub
    ((s 0 1 2 rfl).add
      ((s 1 2 0 (d.total_shift 1)).add (s 2 0 1 (d.total_shift 2))))
variable {d:Trio ℝ} {l:Line}
lemma ge (hx:∀ i,R.Ge (d i) (X i)):R.Ge d.total (tri n p X) :=
  grade n p (B:=R.Ge) (fun _=>ge_all.hardy) (fun {_ _}=>ge_prod) hx
lemma graded (hx:∀ i,R.Rate (d i) (X i)):R.Rate d.total (tri n p X) :=
  ⟨ge n p (fun i=>(hx i).ge),
   grade n p (B:=R.Le) (fun _=>le_all.hardy) (fun {_ _}=>le_prod) (fun i=>(hx i).le)⟩
lemma mark (hl:l.axis≠spindle) (hx:∀ i,R.Mark l (d i) (X i)) :
    R.Mark l d.total (tri n p X) :=
  grade n p (B:=R.Mark l) (fun _=>mark_hardy hl) (fun {_ _}=>mark_prod) hx
lemma track {T:R.Track} {k:Trio ℕ} (hx:∀ i,T.port (k i) (d i) (X i)) :
    T.port k.total d.total (tri n p X) :=
  grade n p (B:=fun e:ℕ×ℝ=>T.port e.1 e.2)
    (fun _=>(T.all _ _).hardy) (fun {_ _}=>T.prod _ _ _ _)
    (d:=fun i=>(k i,d i)) hx
lemma ink1 {h:R.Hue} {x} (hx:h.ink x) (y z) :
    h.ink (tri n p (tray x y z)):=by
  have f:=corner.form n p
  have t:=h.all.hardy
  have u:=Port.top_all (R:=R) |>.hardy
  have m:=h.ideal.product_top
  exact ((h.ideal hx (y*z)).slice p.i).sub
    ((f.pass t u t m hx trivial).add
      ((f.pass u t t m.symm (x:=y) trivial (m.symm (x:=z) trivial hx)).add
        (f.pass u t t m.symm (x:=z) trivial (h.ideal hx y))))
lemma ink {h:R.Hue} (e:∀ i,h.ink (X i - Y i)) :
    h.ink (tri n p X - tri n p Y):=by
  rw [diff, ← cycle n p (Y 0) (X 1 - Y 1),cycle n p (X 2 - Y 2)]
  exact ((ink1 n p (e 0) ..).add (ink1 n p (e 1) ..)).add (ink1 n p (e 2) ..)
lemma exclude (hx:∀ i,R.Rate (d i) (X i)) (h:∀ i,0≤d i) (e:d.total=p.r)
    (t:0.95*p.r<d 0) :
    tri n p X=0:=by
  rw [tri,corner.raw n p (hx 0),corner.zero n p (hx 1),corner.zero n p (hx 2),add_zero,add_zero,sub_self]
  all_goals
    simp only [Knife.lo,Knife.hi,corner]
    (first | ((simp only [Trio.total] at *; linarith [p.pos,h 1,h 2]);done) | (linarith [p.pos,h 1,h 2];done))
end tri
def diced (i:Trio R.I) (X:Trio R.A):Trio R.A :=
  fun j=>R.slice (i j) (X j)
namespace tri
variable {X:Trio R.A} {i:Trio R.I}
lemma locate0 (hx:∀ j,R.Pos (X j))
    (hne:tri n p (diced i X)≠0) :
    ∃ a,0≤a∧R.At (i 0) a:=by
  let Y:=diced i X
  refine input (hx 0) ?_ (rate n p Y) hne ?_
  · intro e
    change Y 0=0 at e
    exact hne (by rw [← tray_eq n p Y,e];exact (lin1 n p _ _).zero)
  intro c hc
  have z (j):R.Pos (Y j):=(hx j).slice _
  simpa only [Trio.total,tray0,tray1,tray2,add_zero] using
    ge n p (X:=Y) (d:=tray c 0 0) (three hc (z 1) (z 2))
lemma locate (hx:∀ j,R.Pos (X j)) (hne:tri n p (diced i X)≠0) (j) :
    ∃ a,0≤a∧R.At (i j) a:=by
  have e:=locate0 (X:=X.shift j) (i:=i.shift j) n p (fun _=>hx _)
    (by change tri n p ((diced i X).shift j)≠0;rwa [shift])
  simpa [Trio.shift] using e
lemma shape (hx:∀ j,R.Pos (X j)) (hne:tri n p (diced i X)≠0) :
    ∃ t,Interior t ∧ ∀ j,R.At (i j) (t j*p.r):=by
  choose d hd hi using locate n p hx hne
  let Y:=diced i X
  have hy j:R.Rate (d j) (Y j):=hi j _
  have e:=(graded n p hy).unique (rate n p _) hne
  refine ⟨fun j=>d j/p.r,⟨?_,?_,?_⟩,fun j => ?_⟩
  · exact fun j=>div_nonneg (hd j) p.pos.le
  · intro j
    rw [div_le_iff₀ p.pos]
    by_contra! h
    apply hne
    rw [← shift n p Y j]
    exact exclude (d:=Trio.shift j d) n p (fun _=>hy _) (fun _=>hd _)
      (by rwa [Trio.total_shift]) (by simpa [Trio.shift])
  · unfold Trio.total
    dsimp only
    rw [← add_div,← add_div]
    exact (div_eq_one_iff_eq p.pos.ne').mpr e
  · rw [div_mul_cancel₀ _ p.pos.ne'];exact hi _
end tri
def Triple (R:Stage K) (d:Trio R.I→R.A) (x:R.A) :=
  ∃ g, ∃ h:R.I→_,R.Tot g x∧(∀ i,R.Tot (h i) (g i)) ∧
    ∀ i j,R.Tot (fun k=>d (tray i j k)) (h i j)
lemma tri.triple (X:Trio R.A) :
    R.Triple (fun i=>tri n p (diced i X)) (tri n p X) :=
  ⟨_,(fun i j=>tri n p (tray (R.slice i (X 0)) (R.slice j (X 1)) (X 2))),
    (lin1 n p (X 1) (X 2)).tot (R.slices (X 0)),
    fun _=>(lin2 n p _ _).tot (R.slices (X 1)),
    fun i j=>(lin3 n p (R.slice i (X 0)) (R.slice j (X 1))).tot (R.slices (X 2))⟩
namespace Triple
variable {d d':Trio R.I→R.A} {x y:R.A}
lemma port (hx:R.Triple d x) {P:R.Port} (h:∀ i,P (d i)):P x:=by
  obtain ⟨_,_,a,b,c⟩:=hx
  exact a.port fun i=>(b i).port fun j=>(c i j).port fun _=>h _
lemma map (hx:R.Triple d x) {f} (hf:R.Regular f) :
    R.Triple (fun i=>f (d i)) (f x):=by
  obtain ⟨_,g,a,b,c⟩:=hx
  exact ⟨_,(fun i j=>f (g i j)),hf a,fun i=>hf (b i),fun i j=>hf (c i j)⟩
lemma sub (hx:R.Triple d x) (hy:R.Triple d' y) :
    R.Triple (fun i=>d i - d' i) (x-y):=by
  obtain ⟨_,g,a,b,c⟩:=hx
  obtain ⟨_,g',u,v,w⟩:=hy
  exact ⟨_,g-g',a.sub u,fun i=>(b i).sub (v i),fun i j=>(c i j).sub (w i j)⟩
end Triple
end Stage
namespace Watch
variable {Ω:Type} (w:Watch K Ω) (n:ℕ) (p:w.R.Point)
abbrev triple (X:Trio (Ω→K)):Trio w.R.A:=fun j=>w.e (X j)
abbrev tri (X:Trio (Ω→K)):=Stage.tri n p (w.triple X)
lemma tri_shift (X:Trio (Ω→K)) (j):w.tri n p (X.shift j)=w.tri n p X :=
  Stage.tri.shift n p (w.triple X) j
lemma tri_eta (X:Trio (Ω→K)):w.tri n p (tray (X 0) (X 1) (X 2))=w.tri n p X:=rfl
lemma tri_tray (x y z) :
    w.tri n p (tray x y z)=Stage.tri n p (tray (w.e x) (w.e y) (w.e z)):=rfl
variable {I:Type*} [Fintype I]
lemma tri_sum1 {x:I→Ω→K} {a} (e : ∑ i,x i=a) (y z) :
    ∑ i,w.tri n p (tray (x i) y z)=w.tri n p (tray a y z):=by
  simp only [tri_tray, ← e,map_sum]
  exact ((Stage.tri.lin1 n p (w.e y) (w.e z)).sum _ (fun i=>w.e (x i))).symm
lemma tri_sum2 {y:I→Ω→K} {a} (e : ∑ i,y i=a) (x z) :
    ∑ i,w.tri n p (tray x (y i) z)=w.tri n p (tray x a z):=by
  simp only [tri_tray, ← e,map_sum]
  exact ((Stage.tri.lin2 n p (w.e x) (w.e z)).sum _ (fun i=>w.e (y i))).symm
lemma tri_sum3 {z:I→Ω→K} {a} (e : ∑ i,z i=a) (x y) :
    ∑ i,w.tri n p (tray x y (z i))=w.tri n p (tray x y a):=by
  simp only [tri_tray, ← e,map_sum]
  exact ((Stage.tri.lin3 n p (w.e x) (w.e y)).sum _ (fun i=>w.e (z i))).symm
lemma tri_sum {J:Type*} [Fintype J] {X:Trio (Ω→K)}
    {x y:I→Ω→K} {z:I→I→J→Ω→K}
    (ex : ∑ i,x i=X 0) (ey : ∑ i,y i=X 1) (ez:∀ i j, ∑ k,z i j k=X 2) :
    ∑ a:I×I×J,w.tri n p (tray (x a.1) (y a.2.1) (z a.1 a.2.1 a.2.2)) =
      w.tri n p X:=by
  simp only [Fintype.sum_prod_type,w.tri_sum3 n p (ez _ _),
    w.tri_sum2 n p ey,w.tri_sum1 n p ex,tri_eta]
end Watch
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage
variable {K:Type} [Field K] {Ω:Type}
namespace Resolution
variable (r:Resolution)
abbrev FenceIndex:=r.coarse.I×r.coarse.I×Bool
abbrev FineIndex:=r.fine.I×r.fine.I×r.fine.I
abbrev RowIndex:=r.FenceIndex×r.FineIndex
lemma fence_size:Fintype.card r.FenceIndex≤exp (2000*r.p):=by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  (have h:(2:ℝ)≤exp (800*r.p):=(by linarith [r.big,Real.add_one_le_exp (800*r.p)]);push_cast;refine (mul_le_mul r.coarse_size (mul_le_mul r.coarse_size h (by norm_num) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans ?_;rw [← Real.exp_add,← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith))
lemma fine_index_size:Fintype.card r.FineIndex≤exp (3*10^10*r.p):=by
  rw [Fintype.card_prod,Fintype.card_prod]
  (push_cast;refine (mul_le_mul r.fine_size (mul_le_mul r.fine_size r.fine_size (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans ?_;rw [← Real.exp_add,← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith))
lemma row_size:Fintype.card r.RowIndex≤exp (10^11*r.p):=by
  rw [Fintype.card_prod]
  (push_cast;refine (mul_le_mul r.fence_size r.fine_index_size (by positivity) (Real.exp_pos _).le).trans ?_;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith [r.big]))
structure Stencil (axis:Axis) where
  l:Line
  axis_eq:l.axis=axis
  s:Trio ℝ
  bound j : |s j| ≤ 3*r.radius
structure Row (K Ω:Type) (axis:Axis) extends r.Stencil axis where
  x:Trio (Ω→K)
  cut:Trio Cuts
  onAxis j:(cut j).Over axis
variable {r:Resolution} {axis:Axis}
def Stencil.Near (c:r.Stencil axis) (ε:ℝ)
    (w:Watch K Ω) (X:Trio (Ω→K)) :=
  ∀ j,w.R.Near c.l ε (c.s j) (w.e (X j))
namespace Row
structure Spec (c:r.Row K Ω axis) (a b cost:ℝ) (n:ℕ):Prop where
  separation:(a+b)*(c.s 2+r.gap)≤a*c.s 0+b*c.s 1
  int j:Integer cost (c.x j)
  length j:(c.cut j).length=n
structure Fence (c:r.Row K Ω axis) (w:Watch K Ω) (X:Trio (Ω→K)):Prop where
  read j:w.Reads (c.cut j) (X j) (c.x j)
  small j:w.R.Bounded c.l r.radius (w.e (c.x j))
  lo0:w.Slope c.l (c.s 0) (c.x 0)
  lo1:w.Slope c.l (c.s 1) (c.x 1)
  hi2:w.Slope (-c.l) (-c.s 2) (c.x 2)
structure Sound (c:r.Row K Ω axis) (w:Watch K Ω) (X:Trio (Ω→K)):Prop where
  read j:w.Reads (c.cut j) (X j) (c.x j)
  near:c.Near r.eta w c.x
end Row
def Total {I:Type} [Fintype I] (X:Trio (Ω→K)) (Y:I→Trio (Ω→K)) :=
  ∀ w:Watch K Ω, ∀ n p,(∑ i,w.tri n p (Y i))=w.tri n p X
lemma Total.trans {I J:Type} [Fintype I] [Fintype J] {X:Trio (Ω→K)}
    {Y:I→Trio (Ω→K)} {Z:I→J→Trio (Ω→K)}
    (h:Total X Y) (h':∀ i,Total (Y i) (Z i)) :
    Total X (fun ij:I×J=>Z ij.1 ij.2):=by
  intro w n p
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun i _=>h' i w n p).trans (h w n p)
def shelf (u:Bool) (i:r.coarse.I) :=
  (if u then -r.coarse.label i else r.coarse.label i) - r.gap
lemma shelf_bound (u:Bool) (i:r.coarse.I) :
    |shelf u i| ≤ 3*r.radius:=by
  unfold shelf
  split <;> (rw [abs_le];constructor <;> linarith [abs_le.mp (r.coarse.bound i),r.room,r.radius_big,r.gap_pos,r.gap_le])
lemma orient (a b:ℝ) (i j:r.coarse.I) :
    ∃ u,(a+b)*(-2*r.gap+r.gap)≤a*shelf u i+b*shelf u j:=by
  by_cases h:0≤a*r.coarse.label i+b*r.coarse.label j
  · exact ⟨false,by simp only [shelf,Bool.false_eq_true, ↓reduceIte];linarith⟩
  exact ⟨true,by simp only [shelf, ↓reduceIte];linarith⟩
lemma above_shelf {w:Watch K Ω} {x y:Ω→K} {l:Line} {i:r.coarse.I}
    (h:w.Box l (r.coarse.label i) (r.coarse.right i) x y) (u v:Bool) :
    w.Slope ((l.turn u).meet v) (shelf u i) y:=by
  have near:=r.coarse.near h
  cases u
  · exact near.lo.fork (l.fork_meet v)
  · exact near.flip.lo.fork ((-l).fork_meet v)
open Game
variable (G:Game K) [G.Live] {q:ℝ}
lemma fence (r:Resolution) (hq:10^10*r.p≤q)
    {X:Trio G.Signal} (hx:∀ j,Integer q (X j)) (axis:Axis) (a b:ℝ) :
    G.Get (2*q) (fun U=>∃ c:r.FenceIndex → r.Row K G.Ω axis,
      Total X (fun i=>(c i).x) ∧
      (∀ i,(c i).Spec a b (1000*q) 1) ∧
      ∀ w∈U,(∀ j,r.Prepared axis (w.e (X j))) →
        ∀ i,(c i).Fence w X):=by
  have hr:=r.big
  have q4:1≤4*q:=by linarith
  let l:=Line.base axis
  have bin j:=G.mesh r.coarse q4 (by exact r.coarse_size.trans (Real.exp_le_exp.mpr (by linarith [r.big]))) ((hx j).mono (by linarith)) l
  have bins:=(bin 0).both (bin 1) (c:=3*q) (by linarith) (by linarith)
  have sign:=Get.pair (fun u=>G.scatter q4 ((hx 2).mono (by linarith)) (l.turn u).other)
  refine (bins.both sign (by linarith) (by linarith)).map ?_
  rintro U ⟨⟨⟨x,ex,xs,xc⟩,⟨y,ey,ys,yc⟩⟩,h⟩
  choose z ez zs zc using h
  choose turn sep using orient (r:=r) a b
  let cut i:=Cuts.box l (r.coarse.label i) (r.coarse.right i)
  have ax u v:((l.turn u).away v).axis=axis:=by simp [l]
  let row i j v:r.Row K G.Ω axis :=
    let u:=turn i j
    { l:=(l.turn u).meet v
      axis_eq:=by simp [l]
      s:=tray (shelf u i) (shelf u j) (-2*r.gap)
      bound:=three (shelf_bound u i) (shelf_bound u j)
        (by rw [tray2];(simp only [abs_le,abs_lt] at *; constructor <;> linarith [r.radius_big,r.gap_pos,r.gap_le]))
      x:=tray (x i) (y j) (z u v)
      cut:=tray (cut i) (cut j) (.high ((l.turn u).away v) 0)
      onAxis:=three rfl rfl (ax u v) }
  refine ⟨fun t=>row t.1 t.2.1 t.2.2, ?_, ?_, ?_⟩
  · exact fun w n p=>w.tri_sum n p (X:=X) (x:=x) (y:=y)
      (z:=fun i j=>z (turn i j)) ex ey (fun i j=>ez (turn i j))
  · rintro ⟨i,j,v⟩
    exact ⟨sep i j,three ((xs i).mono (by linarith)) ((ys j).mono (by linarith))
      ((zs (turn i j) v).mono (by linarith)),three rfl rfl rfl⟩
  rintro w hw prep ⟨i,j,v⟩
  let u:=turn i j
  have bx:=xc w hw (prep 0).first i
  have by':=yc w hw (prep 1).first j
  have bz:w.Take ((l.turn u).away v) 0 (X 2) (z u v):=(zc u w hw v).1
  obtain ⟨gap,small⟩:=(prep 2).sign _ (ax u v)
  have hi:=((after_iff bz).mp gap).fork ((l.turn u).fork_away v)
  have e:=(row i j v).axis_eq
  refine ⟨three bx by' bz,three (((prep 0).bin i).bound bx e)
    (((prep 1).bin j).bound by' e) (small.bound bz e),
    above_shelf bx u v,above_shelf by' u v, ?_⟩
  change w.Slope _ (-(-2*r.gap)) _
  rw [neg_mul,neg_neg]
  exact hi
variable {a b:ℝ}
def clip (j:Fin 3) (x y:ℝ) :=
  if j=2 then min x y else max x y
lemma clip_bound (j) {x y B:ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |clip j x y| ≤ B:=by
  unfold clip;split <;> grind
lemma clip_third {R:Stage K} {l:Line} {ε} {x:R.A}
    (hx:R.Near l ε a x) (h:R.Slope (-l) (-b) x) (he:0≤ε) :
    R.Near l ε (clip 2 a b) x:=by
  simpa [clip,show -max (-a) (-b)=min a b by grind] using (hx.flip.clip h he).flip
lemma clip_separated {s t:Trio ℝ} (ha:0≤a) (hb:0≤b)
    (h:(a+b)*(s 2+r.gap)≤a*s 0+b*s 1) :
    (a+b)*(clip 2 (t 2) (s 2)+r.gap) ≤
      a*clip 0 (t 0) (s 0)+b*clip 1 (t 1) (s 1):=by
  simp [clip];(simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith )
lemma total_cube {I:Type} [Fintype I] {X:Trio (Ω→K)}
    {f:Trio (I→Ω→K)} (h:∀ j, ∑ i,f j i=X j) :
    Total X (fun i:I×I×I=>fun j=>f j (tray i.1 i.2.1 i.2.2 j)):=by
  intro w n p
  have e:=w.tri_sum n p (X:=X) (x:=f 0) (y:=f 1) (z:=fun _ _=>f 2)
    (h 0) (h 1) (fun _ _=>h 2)
  refine (Finset.sum_congr rfl fun i _ => ?_).trans e
  congr 1
  exact (tray_eta _).symm
lemma refine_row (ha:0≤a) (hb:0≤b) (hq:10^10*r.p≤q)
    {c:r.Row K G.Ω axis} (hc:c.Spec a b (1000*q) 1) :
    G.Get (3*q) (fun U=>∃ d:r.FineIndex → r.Row K G.Ω axis,
      Total c.x (fun i=>(d i).x) ∧
      (∀ i,(d i).Spec a b (10^6*q) 2) ∧
      ∀ w∈U, ∀ X,c.Fence w X → ∀ i,(d i).Sound w X):=by
  have hr:=r.big
  refine (Get.batch (fun j=>G.mesh r.fine (by linarith) (by exact r.fine_size.trans (Real.exp_le_exp.mpr (by linarith [r.big])))
    (hc.int j) c.l) (3*q) (by rw [Fintype.card_fin];(push_cast;linarith [Real.add_one_le_exp (1000*q-3*q)]))).map ?_
  intro U h
  choose f e fs fc using h
  let cut i:=Cuts.box c.l (r.fine.label i) (r.fine.right i)
  let k (i:r.FineIndex):=tray i.1 i.2.1 i.2.2
  let s i j:=r.fine.label (k i j)
  let d (i:r.FineIndex):r.Row K G.Ω axis :=
    { l:=c.l,axis_eq:=c.axis_eq
      s:=fun j=>clip j (s i j) (c.s j)
      bound:=fun j=>clip_bound j (r.fine.bound _) (c.bound j)
      x:=fun j=>f j (k i j)
      cut:=fun j=>(c.cut j).thenDo (cut (k i j))
      onAxis:=fun j=>⟨c.onAxis j,c.axis_eq⟩ }
  refine ⟨d,total_cube (f:=f) e,fun i => ?_,?_⟩
  · exact ⟨clip_separated (t:=s i) ha hb hc.separation,
      fun j=>(fs j _).mono (by linarith),fun j=>by simp [d,cut,Cuts.length,hc.length]⟩
  intro w hw X fence i
  have g j:=fc j w hw (fence.small j) (k i j)
  have n j:=r.fine.near (g j)
  have pos:=r.fine.pos.le
  exact
    { read:=fun j=>(fence.read j).chain (v:=cut (k i j)) (g j)
      near:=three
        ((n 0).clip ((g 0).keep (.refl _) fence.lo0) pos)
        ((n 1).clip ((g 1).keep (.refl _) fence.lo1) pos)
        (clip_third (n 2) ((g 2).keep ((Line.Compatible.refl _).neg) fence.hi2) pos) }
lemma separate (r:Resolution) (hq:10^10*r.p≤q)
    {X:Trio G.Signal} (hx:∀ j,Integer q (X j)) (axis:Axis)
    (ha:0≤a) (hb:0≤b) :
    G.Get q (fun U=>∃ c:r.RowIndex → r.Row K G.Ω axis,
      Total X (fun i=>(c i).x) ∧
      (∀ i,(c i).Spec a b (10^6*q) 2) ∧
      ∀ w∈U,(∀ j,r.Prepared axis (w.e (X j))) →
        ∀ i,(c i).Sound w X):=by
  have hr:=r.big
  refine (fence G r hq hx axis a b).bind (by linarith) ?_
  rintro U ⟨c,t,hc,h⟩
  refine (Get.batch (fun i=>refine_row G ha hb hq (hc i)) _ (by exact r.fence_size.trans (Real.exp_le_exp.mpr (by linarith [r.big])))).map ?_
  intro V f sub
  choose d u hd g using f
  exact ⟨fun i=>d i.1 i.2,
    t.trans (Z:=fun i j=>(d i j).x) u,fun _=>hd _ _,
    fun w hw prep i=>g i.1 w hw X (h w (sub hw) prep i.1) i.2⟩
end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage Game
variable {K:Type} [Field K] {Ω:Type}
namespace Resolution
def det (s t:Trio ℝ) :=
  (s 0 - s 2)*(t 1 - t 2) - (s 1 - s 2)*(t 0 - t 2)
variable {r:Resolution}
lemma pick {s:Trio ℝ} (h:s 2+r.gap ≤ s 0) :
    ∃ j:Fin 3, ∃ a b:ℝ,0≤a∧0≤b ∧
      ∀ t:Trio ℝ,(a+b)*(t 2+r.gap)≤a*t 0+b*t 1 →
        r.gap^2 ≤ |det (s.shift j) t| := by
  have hg:=r.gap_pos
  by_cases low:s 1 ≤ s 2
  · refine ⟨0,s 2 - s 1,s 0 - s 2,by positivity,by linarith,fun t e => ?_⟩
    change _ ≤ |(s 0 - s 2)*(t 1 - t 2) - (s 1 - s 2)*(t 0 - t 2)|
    (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith )
  by_cases high:s 0 ≤ s 1
  · refine ⟨1,s 0 - s 2,s 1 - s 0,by linarith,by positivity,fun t e => ?_⟩
    change _ ≤ |(s 1 - s 0)*(t 1 - t 2) - (s 2 - s 0)*(t 0 - t 2)|
    (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith )
  refine ⟨2,s 0 - s 1,s 1 - s 2,by linarith,by linarith,fun t e => ?_⟩
  change _ ≤ |(s 2 - s 1)*(t 1 - t 2) - (s 0 - s 1)*(t 0 - t 2)|
  (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith )
structure Triangle (r:Resolution) where
  left:r.Stencil 0
  right:r.Stencil 1
  sep:r.gap^2 ≤ |det left.s right.s|
namespace Triangle
variable (t:r.Triangle)
def Fits (w:Watch K Ω) (x:Trio (Ω→K)) :=
  t.left.Near (2*r.eta) w x∧t.right.Near (2*r.eta) w x
lemma diff:t.left.l.axis≠t.right.l.axis:=by
  rw [t.left.axis_eq,t.right.axis_eq]
  decide
lemma compat:t.left.l.Compatible t.right.l := .diff t.diff
lemma left_axis:t.left.l.axis≠spindle:=by rw [t.left.axis_eq];decide
lemma right_axis:t.right.l.axis≠spindle:=by rw [t.right.axis_eq];decide
end Triangle
structure Tile (r:Resolution) (K Ω:Type) [Field K] where
  t:r.Triangle
  x:Trio (Ω→K)
  int j:Integer (10^25*r.p) (x j)
  raw:Trio Cuts
  length_raw j:(raw j).length=4
structure Tile.Sound (e:r.Tile K Ω) (w:Watch K Ω) (v:Ω→K):Prop where
  read_raw j:w.Reads (e.raw j) v (e.x j)
  left:e.t.left.Near r.eta w e.x
  right:e.t.right.Near r.eta w e.x
lemma Tile.Sound.fits {e:r.Tile K Ω} {w v} (h:e.Sound w v) :
    e.t.Fits w e.x :=
  ⟨fun i=>(h.left i).mono (by linarith [r.eta_pos]),
    fun i=>(h.right i).mono (by linarith [r.eta_pos])⟩
def Stencil.shift {axis} (c:r.Stencil axis) (j:Fin 3):r.Stencil axis :=
  { c with s:=c.s.shift j,bound:=fun _=>c.bound _ }
abbrev Index (r:Resolution):=r.RowIndex×r.RowIndex
lemma index_size:Fintype.card r.Index≤exp (2*10^11*r.p):=by
  rw [Fintype.card_prod]
  (push_cast;refine (mul_le_mul r.row_size r.row_size (by positivity) (Real.exp_pos _).le).trans ?_;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith))
variable (G:Game K) [G.Live]
lemma second {c:r.Row K G.Ω 0} (hc:c.Spec 1 0 (10^6*(10^11*r.p)) 2) :
    G.Get (10^18*r.p) (fun U=>∃ e:r.RowIndex → r.Tile K G.Ω,
      Total c.x (fun i=>(e i).x) ∧
      ∀ w∈U, ∀ v,c.Sound w (fun _=>v) → r.Prepared 1 (w.e v) →
        ∀ i,(e i).Sound w v):=by
  have hr:=r.big
  obtain ⟨k,a,b,ha,hb,pick⟩:=pick (r:=r) (s:=c.s) (by linarith [hc.separation])
  refine (separate G r (by linarith) (X:=c.x.shift k)
    (fun j=>(hc.int (k+j)).mono (by linarith)) 1 ha hb).map ?_
  rintro U ⟨d,total,hd,h⟩
  let f:=c.shift k
  let e (i:r.RowIndex):r.Tile K G.Ω :=
    { t:=⟨f,(d i).toStencil,pick _ (hd i).separation⟩
      x:=(d i).x
      int:=fun j=>((hd i).int j).mono (by linarith)
      raw:=fun j=>(c.cut (k+j)).thenDo ((d i).cut j)
      length_raw:=by simp [Cuts.length,hc.length,(hd i).length] }
  refine ⟨e,fun w n p=>(total w n p).trans (w.tri_shift n p c.x k), ?_⟩
  intro w hw v g prep i
  have h':=h w hw (fun j =>
    prep.take (g.read (k+j)) (c.onAxis _) (by decide)) i
  refine ⟨fun j=>(g.read (k+j)).chain (h'.read j),fun j => ?_,h'.near⟩
  have hl:c.l.axis≠1:=by rw [c.axis_eq];decide
  exact ⟨(h'.read j).mark ((d i).onAxis j) hl (g.near (k+j)).lo,
    (h'.read j).mark ((d i).onAxis j) (l := -c.l) hl (g.near (k+j)).hi⟩
lemma decompose (r:Resolution) {v:G.Signal} (hv:Integer r.p v) :
    G.Get (r.p+1) (fun U=>∃ e:r.Index → r.Tile K G.Ω,
      Total (fun _=>v) (fun i=>(e i).x) ∧
      ∀ w∈U, ∀ i,(e i).Sound w v):=by
  have hr:=r.big
  refine ((G.prepare hv 0).both (G.prepare hv 1) (c:=r.p+1+1) (by linarith) (by linarith)).bind le_rfl ?_
  rintro U ⟨p0,p1⟩
  refine (separate G r (q:=10^11*r.p) (by linarith)
    (fun _=>hv.mono (by linarith)) 0 zero_le_one (le_refl 0)).bind (by linarith) ?_
  rintro V ⟨c,total,hc,s⟩
  refine (Get.batch (fun i=>second G (hc i)) _ (by exact r.row_size.trans (Real.exp_le_exp.mpr (by linarith [r.big])))).map ?_
  intro W h sv su
  choose e t g using h
  exact ⟨fun i=>e i.1 i.2,total.trans (Z:=fun i j=>(e i j).x) t,
    fun w hw i=>g i.1 w hw v (s w (sv hw) (fun _=>p0 w (su hw)) i.1)
      (p1 w (su hw)) i.2⟩
def Stencil.cap {a} (c:r.Stencil a) (j) :=
  Cuts.box c.l (c.s j - 2*r.eta) (c.s j+2*r.eta)
namespace Tile
def cut (e:r.Tile K Ω) (j) :=
  ((e.raw j).thenDo (e.t.left.cap j)).thenDo (e.t.right.cap j)
lemma length (e:r.Tile K Ω) (j):(e.cut j).length=6:=by
  simp [cut,Cuts.length,length_raw,Stencil.cap]
variable {e:r.Tile K Ω} {w:Watch K Ω}
lemma Sound.read {v} (h:e.Sound w v) (j) :
    w.Reads (e.cut j) v (e.x j) :=
  have a:r.eta<2*r.eta:=by linarith [r.eta_pos]
  ((h.read_raw j).chain (v:=e.t.left.cap j) ((h.left j).keep a)).chain
    (v:=e.t.right.cap j) ((h.right j).keep a)
lemma fits {X Y:Trio (Ω→K)} (h:∀ j,w.Reads (e.cut j) (X j) (Y j)) :
    e.t.Fits w Y:=by
  have le (a:ℝ):a - 2*r.eta≤a+2*r.eta:=by linarith [r.eta_pos]
  have f j (p:w.R.Point):=(e.raw j).rate (p.loc (w.e (X j)))
  have g j p:=(e.t.left.cap j).rate (f j p)
  constructor
  · intro j
    constructor <;> intro p <;> rw [h j p]
    · exact ((f j p).box_lo p.pos.le (le _) _).box (mark_safe e.t.compat) _ _
    · exact ((f j p).box_hi p.pos.le (le _) _).box (mark_safe e.t.compat.neg) _ _
  · intro j
    constructor <;> intro p <;> rw [h j p]
    · exact (g j p).box_lo p.pos.le (le _) _
    · exact (g j p).box_hi p.pos.le (le _) _
end Tile
end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage
namespace Resolution
variable {r:Resolution} {K:Type} [Field K] {Ω:Type}
abbrev Pair (r:Resolution):=r.out.I×r.out.I
lemma pair_size:Fintype.card r.Pair≤exp (2*10^10*r.p):=by
  rw [Fintype.card_prod];(push_cast;refine (mul_le_mul r.out_size r.out_size (by positivity) (Real.exp_pos _).le).trans ?_;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith))
namespace Triangle
structure Compatible (t:r.Triangle) (b:r.Pair) (v:Trio ℝ):Prop extends Interior v where
  left : |v.avg t.left.s - r.out.label b.1| ≤ 4*r.eta
  right : |v.avg t.right.s - r.out.label b.2| ≤ 4*r.eta
variable {t:r.Triangle} {b:r.Pair} {u v:Trio ℝ}
private lemma cramer (s t:Trio ℝ) (e:u.total=v.total) :
    (u 0 - v 0)*det s t =
      (u.avg s - v.avg s)*(t 1 - t 2) - (u.avg t - v.avg t)*(s 1 - s 2)
    ∧ (u 1 - v 1)*det s t =
      (u.avg t - v.avg t)*(s 0 - s 2) - (u.avg s - v.avg s)*(t 0 - t 2):=by
  have h:u 2=v.total - u 0 - u 1:=by (simp only [Trio.total] at *; linarith )
  simp only [Trio.avg,h,Trio.total,det]
  constructor <;> ring
private lemma det_small {x D a b s t:ℝ}
    (eq:x*D=a*t - b*s) (sep:r.gap^2 ≤ |D|)
    (ha : |a| ≤ 8*r.eta) (hb : |b| ≤ 8*r.eta)
    (hs : |s| ≤ 6*r.radius) (ht : |t| ≤ 6*r.radius) :
    |x| ≤ exp (-r.p)/2:=by
  have small:2*(8*r.eta)*(6*r.radius)≤exp (-r.p)/2*r.gap^2:=by
    (let x := -(10^9)*r.p+10^7*r.p;let y := -r.p+(-256*r.p + -256*r.p);have h:192*exp x≤exp y:=(by have t:=mul_le_mul_of_nonneg_right (show 192≤exp (y-x) by unfold y x;linarith [Real.add_one_le_exp (-r.p+(-256*r.p + -256*r.p) - (-(10^9)*r.p+10^7*r.p)),r.big]) (Real.exp_pos x).le;rw [← Real.exp_add,sub_add_cancel] at t;exact t);unfold x y at h;simp only [Real.exp_add] at h;unfold eta radius gap;convert div_le_div_of_nonneg_right h (by norm_num:(0:ℝ)≤2) using 1 <;> ring)
  rw [← mul_le_mul_iff_of_pos_right (by nlinarith [r.gap_pos]:0 < |D|), ← abs_mul,eq]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  (have h₁:=mul_le_mul ha ht (abs_nonneg _) ((abs_nonneg _).trans ha);have h₂:=mul_le_mul hb hs (abs_nonneg _) ((abs_nonneg _).trans hb);have h₃:=mul_le_mul_of_nonneg_left sep (show 0≤exp (-r.p)/2 by positivity);linarith)
lemma Compatible.close (hu:t.Compatible b u) (hv:t.Compatible b v) :
    ∀ j, |u j - v j| ≤ exp (-r.p):=by
  have e:=hu.total.trans hv.total.symm
  obtain ⟨p,q⟩:=cramer t.left.s t.right.s e
  have hs : |u.avg t.left.s - v.avg t.left.s| ≤ 8*r.eta:=by
    (rw [abs_le];constructor <;> linarith [abs_le.mp hu.left,abs_le.mp hv.left])
  have ht : |u.avg t.right.s - v.avg t.right.s| ≤ 8*r.eta:=by
    (rw [abs_le];constructor <;> linarith [abs_le.mp hu.right,abs_le.mp hv.right])
  have bd {a} (c:r.Stencil a) i : |c.s i - c.s 2| ≤ 6*r.radius:=by
    (rw [abs_le];constructor <;> linarith [abs_le.mp (c.bound i),abs_le.mp (c.bound 2)])
  have h0:=det_small p t.sep hs ht (bd _ _) (bd _ _)
  have h1:=det_small q t.sep ht hs (bd _ _) (bd _ _)
  apply three <;> (unfold Trio.total at e;rw [abs_le];constructor <;> linarith [abs_le.mp h0,abs_le.mp h1,Real.exp_pos (-r.p)])
lemma anchor (t:r.Triangle) (b:r.Pair) :
    ∃ v,Interior v ∧ ∀ u,t.Compatible b u → ∀ j, |u j - v j| ≤ exp (-r.p):=by
  by_cases h:∃ v,t.Compatible b v
  · obtain ⟨v,hv⟩:=h
    exact ⟨v,hv.toInterior,fun _ hu=>hu.close hv⟩
  · exact ⟨fun _=>1/3,⟨fun _=>by positivity,fun _=>by norm_num,
      by (simp only [Trio.total] at *; ring)⟩,fun _ hu=>(h ⟨_,hu⟩).elim⟩
end Triangle
namespace Stencil
variable {axis:Axis}
lemma avg_bound (c:r.Stencil axis) {v} (hv:Interior v) :
    |v.avg c.s| ≤ 3*r.radius:=by
  (have h:=hv.total;unfold Trio.total at h;have d:=congrArg (fun y:ℝ=>3*r.radius*y) h;have q (i:Fin 3):=And.intro (mul_le_mul_of_nonneg_left (abs_le.mp (c.bound i)).1 (hv.nonneg i)) (mul_le_mul_of_nonneg_left (abs_le.mp (c.bound i)).2 (hv.nonneg i));unfold Trio.avg;rw [abs_le];constructor <;> linarith [q 0,q 1,q 2])
variable {w:Watch K Ω} {X:Trio (Ω→K)} {c:r.Stencil axis}
    (n:ℕ) (p:w.R.Point)
lemma Near.mark (h:c.Near (2*r.eta) w X)
    (hl:c.l.axis≠spindle)
    {i:Trio w.R.I} {v} (hv:Interior v)
    (hi:∀ j,w.R.At (i j) (v j*p.r)) :
    w.R.Mark c.l ((v.avg c.s - 2*r.eta)*p.r) (tri n p (diced i (w.triple X))) ∧
    w.R.Mark (-c.l) ((-v.avg c.s - 2*r.eta)*p.r) (tri n p (diced i (w.triple X))):=by
  have pos j:=mul_nonneg (hv.nonneg j) p.pos.le
  constructor
  · let d:Trio ℝ:=fun j=>(c.s j - 2*r.eta)*(v j*p.r)
    have e:(v.avg c.s - 2*r.eta)*p.r=d.total:=by
      (have h:=hv.total;unfold Trio.total at h;unfold d Trio.total Trio.avg;linarith [congrArg (fun x:ℝ=>r.eta*p.r*x) h])
    rw [e]
    exact tri.mark n p hl (fun j=>(h j).lo.slice (w.root _) (hi j) (pos j))
  · let d:Trio ℝ:=fun j => -(c.s j+2*r.eta)*(v j*p.r)
    have e:(-v.avg c.s - 2*r.eta)*p.r=d.total:=by
      (have h:=hv.total;unfold Trio.total at h;unfold d Trio.total Trio.avg;linarith [congrArg (fun x:ℝ=>r.eta*p.r*x) h])
    rw [e]
    exact tri.mark n p (l := -c.l) hl (fun j=>(h j).hi.slice (w.root _) (hi j) (pos j))
def output (c:r.Stencil axis) (k:r.out.I) :=
  Cuts.box c.l (r.out.label k) (r.out.right k)
lemma Near.label (h:c.Near (2*r.eta) w X) (hl:c.l.axis≠spindle)
    {i:Trio w.R.I} {v} (hv:Interior v)
    (hi:∀ j,w.R.At (i j) (v j*p.r)) {k}
    (hne:(c.output k).act _ (tri n p (diced i (w.triple X)))≠0) :
    |v.avg c.s - r.out.label k| ≤ 4*r.eta:=by
  obtain ⟨lo,up⟩:=h.mark n p hl hv hi
  have rt:=tri.rate n p (diced i (w.triple X))
  have e:r.out.right k=r.out.label k+r.eta:=rfl
  have pr:=p.pos
  have sm:=r.eta_pos
  rw [abs_le]
  constructor <;> by_contra! bad <;> apply hne
  · rw [output,Cuts.act,box_def,e,rt.high_zero up (by nlinarith),
      rt.high_zero up (by nlinarith),sub_self]
  · rw [output,Cuts.act,box_def,e,rt.high_eq lo (by nlinarith),
      rt.high_eq lo (by nlinarith),sub_self]
lemma Near.cover (h:c.Near (2*r.eta) w X) (hl:c.l.axis≠spindle) :
    ∑ k,(c.output k).act _ (w.tri n p X)=w.tri n p X:=by
  have both i :
      w.R.Mark c.l (-r.out.rad*p.r) (tri n p (diced i (w.triple X))) ∧
      w.R.Mark (-c.l) (-r.out.rad*p.r) (tri n p (diced i (w.triple X))):=by
    by_cases zero:tri n p (diced i (w.triple X))=0
    · rw [zero];exact ⟨Port.zero _,Port.zero _⟩
    obtain ⟨v,hv,hi⟩:=tri.shape n p (X:=w.triple X) (fun j=>w.pos _) zero
    obtain ⟨lo,up⟩:=h.mark n p hl hv hi
    refine ⟨lo.lower ?_,up.lower ?_⟩
    all_goals (apply mul_le_mul_of_nonneg_right _ p.pos.le;change -(8*r.radius)≤_;linarith [abs_le.mp (c.avg_bound hv),r.eta_small,r.gap_le,r.radius_big])
  have t:=tri.triple n p (w.triple X)
  exact Mesh.cover _ p.pos (tri.rate n p (w.triple X))
    (l:=c.l) (t.port fun i=>(both i).1) (t.port fun i=>(both i).2)
end Stencil
namespace Triangle
variable {t:r.Triangle} {w:Watch K Ω} {X:Trio (Ω→K)}
    (n:ℕ) (p:w.R.Point)
def post (t:r.Triangle) (b:r.Pair) :=
  (t.left.output b.1).thenDo (t.right.output b.2)
lemma Fits.sum (h:t.Fits w X) :
    ∑ b,(t.post b).act _ (w.tri n p X)=w.tri n p X:=by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [post,Cuts.act,LinearMap.comp_apply, ← map_sum,
    h.1.cover n p t.left_axis,h.2.cover n p t.right_axis]
lemma Fits.compatible (h:t.Fits w X)
    {b:r.Pair} {i:Trio w.R.I}
    (hne:(t.post b).act _ (tri n p (diced i (w.triple X)))≠0) :
    ∃ v,t.Compatible b v ∧ ∀ j,w.R.At (i j) (v j*p.r):=by
  obtain ⟨v,hv,hi⟩:=tri.shape n p (X:=w.triple X) (i:=i)
    (fun _=>w.pos _) (fun e=>hne (by rw [e,map_zero]))
  rw [post,Cuts.act,LinearMap.comp_apply] at hne
  refine ⟨v,⟨hv,h.1.label n p t.left_axis hv hi ?_,
    h.2.label n p t.right_axis hv hi ?_⟩,hi⟩
  · exact fun e=>hne (by rw [e,map_zero])
  · have onAxis:(t.right.output b.2).Over t.right.l.axis:=rfl
    have e:Function.Commute ((t.left.output b.1).act w.R) ((t.right.output b.2).act w.R) :=
      onAxis.comm_box t.diff _ _
    exact fun z=>hne (by rw [← e _,z,map_zero])
end Triangle
end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Resolution Stage Real Filter
variable {K:Type} [Field K] {Ω:Type} {r:Resolution}
abbrev Share:={ v // Interior v }
abbrev Children (α:Type*):=Share→Trio α
def Spare (p:ℝ) {α:Type*} (v:α) (x:Children α) :=
  ∀ (s:Share) (j),s.val j≤exp (-p)→x s j=v
set_option maxHeartbeats 2000000 in
structure Patch (K Ω:Type) [Field K] (r:Resolution) where
  tile:r.Tile K Ω
  box:r.Pair
  share:Share
  near u:tile.t.Compatible box u → ∀ j, |u j - share.val j| ≤ exp (-r.p)
namespace Patch
variable (a:Patch K Ω r)
abbrev post:=a.tile.t.post a.box
def value (w:Watch K Ω) (n:ℕ) (p:w.R.Point) (Z:Trio (Ω→K)) :=
  a.post.act _ (w.tri n p Z)
structure Replaces (w:Watch K Ω) (x:Children (Ω→K)) (Z:Trio (Ω→K)):Prop where
  read j:w.Reads (a.tile.cut j) (x a.share j) (Z j)
  spare j:a.share.val j≤exp (-r.p)→Z j=a.tile.x j
variable {a:Patch K Ω r} {w:Watch K Ω}
    {x y:Children (Ω→K)} {Z Z':Trio (Ω→K)}
lemma reference {v} (h:a.tile.Sound w v) :
    a.Replaces w (fun _ _=>v) a.tile.x :=
  ⟨h.read,fun _ _=>rfl⟩
lemma Replaces.fits (h:a.Replaces w x Z):a.tile.t.Fits w Z :=
  Tile.fits h.read
variable (n:ℕ) (p:w.R.Point)
lemma triple (a:Patch K Ω r) (Z) :
    w.R.Triple (fun i=>a.post.act _ (tri n p (diced i (w.triple Z))))
      (a.value w n p Z) :=
  (tri.triple ..).map a.post.lin.tot
lemma Replaces.ink (h:a.Replaces w x Z) (h':a.Replaces w y Z') {c:w.R.Hue}
    (like:∀ s j,c.Like (w.e (x s j)) (w.e (y s j))) :
    c.ink (a.value w n p Z - a.value w n p Z'):=by
  refine ((a.triple n p Z).sub (a.triple n p Z')).port (fun i => ?_)
  by_cases bad:¬ ∃ u,a.tile.t.Compatible a.box u ∧ ∀ j,w.R.At (i j) (u j*p.r)
  · have z:=not_ne_iff.mp (mt (h.fits.compatible n p) bad)
    have z':=not_ne_iff.mp (mt (h'.fits.compatible n p) bad)
    rw [z,z',sub_self];exact c.ink.zero
  obtain ⟨u,hu,hi⟩:=not_not.mp bad
  rw [← map_sub]
  apply a.post.port c.all
  apply tri.ink
  intro j
  rcases (hu.nonneg j).eq_or_lt with z|pos
  · have e:a.share.val j≤exp (-r.p):=by linarith [abs_le.mp (a.near u hu j)]
    simp only [diced,Watch.triple,h.spare j e,h'.spare j e,sub_self]
    exact c.ink.zero
  · let q:w.R.Point:=⟨i j,_,mul_pos pos p.pos,hi j⟩
    change c.ink (q.e (w.e (Z j)) - q.e (w.e (Z' j)))
    rw [h.read j q,h'.read j q, ← map_sub]
    exact (a.tile.cut j).port c.all ((like _ _).dif q)
end Patch
def Funded (prec:ℝ) (w:Watch K Ω) (T:w.R.Track) (x:Children (Ω→K))
    (p:w.R.Point) (k:ℕ) :=
  ∀ s:Share, ∃ m:Trio ℕ,m.total=k ∧
    (∀ j,s.val j≤exp (-prec)→m j=0) ∧
    ∀ (j) (q:w.R.Point), |q.r/p.r - s.val j| ≤ exp (-prec) →
      T.port (m j) q.r (q.e (w.e (x s j)))
lemma Patch.Replaces.track {a:Patch K Ω r} {w:Watch K Ω}
    {x:Children (Ω→K)} {Z} {T:w.R.Track} {p:w.R.Point} {k} (n:ℕ)
    (h:a.Replaces w x Z) (hx:Funded r.p w T x p k) :
    T.port k p.r (a.value w n p Z):=by
  obtain ⟨m,mk,small,paid⟩:=hx a.share
  refine (a.triple n p Z).port (fun i => ?_)
  by_cases zero:a.post.act _ (tri n p (diced i (w.triple Z)))=0
  · rw [zero];exact Port.zero _
  obtain ⟨u,hu,hi⟩:=h.fits.compatible n p zero
  apply a.post.port (T.all _ _)
  let d:Trio ℝ:=fun j=>u j*p.r
  have e:d.total=p.r:=by (have h:=hu.total;unfold Trio.total at h;unfold Trio.total d;linarith [congrArg (fun t:ℝ=>t*p.r) h])
  rw [← mk, ← e]
  apply tri.track
  intro j
  rcases (hu.nonneg j).eq_or_lt with z|pos
  · rw [small j (by linarith [abs_le.mp (a.near u hu j)]),show d j=0 by grind]
    exact T.free _
  · let q:w.R.Point:=⟨i j,_,mul_pos pos p.pos,hi j⟩
    have g:q.r/p.r=u j:=mul_div_cancel_right₀ _ p.pos.ne'
    change T.port (m j) q.r (q.e (w.e (Z j)))
    rw [h.read j q]
    exact (a.tile.cut j).port (T.all _ _) (paid j q (by rw [g];exact a.near u hu j))
namespace Resolution
abbrev Pages (r:Resolution):=r.Index×r.Pair
lemma pages_size:Fintype.card r.Pages≤exp (10^12*r.p):=by
  rw [Fintype.card_prod]
  (push_cast;refine (mul_le_mul r.index_size r.pair_size (by positivity) (Real.exp_pos _).le).trans ?_;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith [r.big]))
abbrev Folio (r:Resolution) (K Ω:Type) [Field K] :=
  r.Pages→Patch K Ω r
namespace Folio
structure Sound (f:r.Folio K Ω) (w:Watch K Ω) (v:Ω→K):Prop where
  sound i:(f i).tile.Sound w v
  decomp n (p:w.R.Point):p.e (w.e v)=((-2:K)⁻¹) •
    ∑ i,(f i).value w n p (f i).tile.x
def Eval (f:r.Folio K Ω) (w:Watch K Ω) (x:Children (Ω→K)) (v:Ω→K) :=
  ∃ Z:_→_,(∀ i,(f i).Replaces w x (Z i)) ∧
    ∀ᶠ n in atTop, ∀ p:w.R.Point,p.e (w.e v)=((-2:K)⁻¹) •
      ∑ i,(f i).value w n p (Z i)
variable {f:r.Folio K Ω} {w:Watch K Ω} {x y:Children (Ω→K)} {u v:Ω→K}
lemma Sound.eval (h:f.Sound w v):f.Eval w (fun _ _=>v) v :=
  ⟨_,fun i=>Patch.reference (h.sound i),Eventually.of_forall h.decomp⟩
lemma Eval.like (h:f.Eval w x u) (h':f.Eval w y v) {c:w.R.Hue}
    (g:∀ s j,c.Like (w.e (x s j)) (w.e (y s j))) :
    c.Like (w.e u) (w.e v):=by
  obtain ⟨_,a,e⟩:=h
  obtain ⟨_,b,e'⟩:=h'
  obtain ⟨n,hn,hn'⟩:=(e.and e').exists
  intro p
  rw [map_sub,hn p,hn' p, ← smul_sub, ← Finset.sum_sub_distrib]
  exact c.ideal.scalar (c.ink.sum fun i _=>(a i).ink n p (b i) g) _
lemma Eval.track (h:f.Eval w x u) {T:w.R.Track} {p:w.R.Point} {k}
    (hx:Funded r.p w T x p k) :
    T.port k p.r (p.e (w.e u)):=by
  obtain ⟨_,a,e⟩:=h
  obtain ⟨n,hn⟩:=e.exists
  rw [hn p]
  exact T.scalar _ _ (Port.sum _ (fun i _=>(a i).track n hx)) _
end Folio
end Resolution
def Sign (x:Ω→K):=∀ i,x i=1∨x i = -1
lemma Sign.int {x:Ω→K} (h:Sign x):Integer 0 x:=by
  intro i
  rcases h i with a|a
  · exact ⟨1,by simp [a],by simp⟩
  · exact ⟨-1,by simp [a],by simp⟩
lemma Sign.sq {x:Ω→K} (h:Sign x):x*x=1:=by
  funext i
  rcases h i with a|a <;> simp [a]
lemma Game.folio [CharZero K] (G:Game K) [G.Live] (r:Resolution)
    {v:G.Signal} (hv:Sign v) :
    G.Get (r.p+1) (fun U=>∃ f:r.Folio K G.Ω, ∀ w∈U,f.Sound w v):=by
  refine (decompose G r (hv.int.mono (by linarith [r.big]))).map ?_
  rintro U ⟨e,total,h⟩
  choose u hu g using fun i b=>(e i).t.anchor b
  let f:r.Folio K G.Ω :=
    fun (i,b)=>⟨e i,b,⟨u i b,hu i b⟩,g i b⟩
  refine ⟨f,fun w hw=>⟨fun _=>h w hw _,fun n p => ?_⟩⟩
  have sum i : ∑ b,(f (i,b)).value w n p (f (i,b)).tile.x=w.tri n p (e i).x :=
    (h w hw i).fits.sum n p
  have sq:w.e v*w.e v=1:=by rw [← map_mul,hv.sq,map_one]
  have tri:w.tri n p (fun _=>v)=(-2:K)•p.e (w.e v) :=
    Stage.tri.sign n p (w.pos v) sq
  rw [Fintype.sum_prod_type]
  simp_rw [sum]
  rw [total w n p,tri,inv_smul_smul₀ (by norm_num:(-2:K)≠0)]
end OAI.NumberTheory.RankCircuits.Sharp
end
section
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
variable {K:Type} [Field K] [NumberField K] (E:WeierstrassCurve K) [E.IsElliptic]
variable {V:Type} [Field V] [CharZero V] [Algebra K V] [DecidableEq V]
variable {p:ℕ} [Fact p.Prime]
lemma extract {H:Type} [Field H] [NumberField H] (ι:H →+* V) (j:ℚ_[p] →+* V)
    {P:ℕ→Rows H→Prop}
    (h:∀ᶠ n in u, ∃ A,InBox (IsIntegral ℤ) A∧P n A) :
    ∃ X:ℕ→Rows H, ∃ Y:Rows V,Tracks ι j X Y ∧ ∀ᶠ n in u,P n (X n):=by
  have hh (n):∃ A,InBox (IsIntegral ℤ) A ∧
      ((∃ B,InBox (IsIntegral ℤ) B∧P n B)→P n A):=by
    by_cases hm:∃ B,InBox (IsIntegral ℤ) B∧P n B
    · obtain ⟨A,ha,hp⟩:=hm
      exact ⟨A,ha,fun _=>hp⟩
    exact ⟨0,fun _ _=>isIntegral_zero,fun a=>(hm a).elim⟩
  choose X hx hk using hh
  choose Y hy using fun a b=>lift_int ι j (f:=fun n=>X n a b) (fun n=>hx n a b)
  exact ⟨X,Y,hy,h.mono hk⟩
variable {H M:IntermediateField K (L K)} [NumberField M] [NumberField H] {q:ℕ}
lemma pass_local (ι:H →ₐ[K] V) (j:ℚ_[p] →+* V)
    (hq:4≤q) (d:SplitData E q M H) {c:Cand E H q}
    (h:∀ᶠ n in u,trial E c n (IsIntegral ℤ)) :
    ∃ P:Pts E V, ∀ (τ:GalH K V) (σ:GalH K H),(∀ b,τ (ι b)=ι (σ b)) →
      (∀ a,τ (j a)=j a)→embed E ι (c σ).val=Action E τ P - P:=by
  unfold trial at h
  obtain ⟨U,Y,hy,hu⟩:=extract ι.toRingHom j h
  have hf:=pass_frame hy (W:=E.baseChange H) (hu.mono fun _ hn=>hn.1)
  rw [map_base] at hf
  have ell:(E.baseChange V).IsElliptic :=
    ⟨by simpa [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ] using
        E.isUnit_Δ.map (algebraMap K V)⟩
  obtain ⟨i,hi⟩:=select_row _ hf
  let P:=pt (E.baseChange V) (Y i)
  refine ⟨P,fun τ σ hτσ hj => ?_⟩
  have hs:Tracks ι.toRingHom j (fun n=>move σ (U n)) (move τ Y) :=
    fun a b=>(hy a b).natural τ.toAlgHom.toRingHom σ.toAlgHom.toRingHom hτσ hj
  obtain ⟨t,ht,ht'⟩:=avoid E ι hq d P (embed E ι (c σ).val)
  obtain ⟨Z,D,hd,hz⟩:=extract ι.toRingHom j (hu.mono fun _ hn=>hn.2 σ t)
  have hg:=pass_frame hd (W:=E.baseChange H) (hz.mono fun _ hn=>hn.1)
  have hb:=pass_bridge hy hd (W:=E.baseChange H) (w:=row t.val) (hz.mono fun _ hn=>hn.2.1)
  have hb':=pass_bridge hd hs (W:=E.baseChange H) (w:=row ((c σ).val-t.val))
    (hz.mono fun _ hn=>hn.2.2)
  rw [map_base] at hg hb hb'
  change Bridge exactP (E.baseChange V) Y (ι ∘ row t.val) D at hb
  change Bridge exactP (E.baseChange V) D (ι ∘ row ((c σ).val-t.val)) (move τ Y) at hb'
  rw [← row_embed] at hb
  rw [← row_embed,map_sub] at hb'
  obtain ⟨k,hk⟩:=select_row _ hg
  have a:=cross_sum hi (ns _) hk ((bridge_iff _ _ _ _).mp hb i k) (by rw [rep];exact ht)
  rw [rep] at a
  obtain ⟨htau,he⟩:=move_pt E τ hi
  have b:=cross_sum hk (ns _) htau ((bridge_iff _ _ _ _).mp hb' k i) (by rw [rep,a];exact ht')
  rw [rep,he,a] at b
  unfold P;rw [b];abel
end Witness
end
end PRank
end
end
