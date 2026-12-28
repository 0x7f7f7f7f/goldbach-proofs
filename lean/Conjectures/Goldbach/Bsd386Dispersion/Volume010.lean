import Conjectures.Goldbach.Bsd386Dispersion.Volume006
import Conjectures.Goldbach.Bsd386Dispersion.Volume009
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, David Loeffler
-/
noncomputable section
section
open Filter
namespace CurveBSD
namespace BSD.Flat.Envelope
open Filter Filter Topology
variable {P Q K L:Type} [Field K] [Field L]
namespace Rate
variable {l:LogVal K} {C:Finset P → ℝ} (R:Rate l C)
variable (F:TF Q L) (e:Ten Q L → Ten P K)
lemma preserve
  (em : ∀ t u,e (t*u)=e t*e u)
  (ep : ∀ t (n:ℕ),e (t^n)=(e t)^n)
  (agree : ∀ t r,R.cheap (e t) r ↔ F t≤(r:WithBot ℝ)):
  ∃ G:TF P K,G.logVal=l∧(∀ x,G x≤R.price x) ∧ ∀ t,G (e t)=F t:=by
 classical
 have le (t):R.price (e t)≤F t:=
  le_wb fun _ h => R.price_le ((agree ..).mpr h.le)
 have goal (s:Finset (Ten Q L)) (t:Ten Q L) (ht:t.NZ):
   ∃ G:TF P K,G.logVal=l∧(∀ x,G x≤R.price x) ∧
    (∀ x∈s,G (e x)=F x)∧G (e t)=F t:=by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    obtain ⟨G,hG,hb,hw⟩:=R.minorant (e t)
    refine ⟨G,hG,hb,by simp,le_antisymm ((hb _).trans (le t)) ?_⟩
    rw [← F.coe_real ht]
    apply le_wb
    intro r hr
    obtain ⟨n,hn,h⟩:=((eventually_gt_atTop 0).and (hw r hr)).exists
    rw [← ep,agree, ← F.coe_real (t:=t^n) (by simp [ht]),
     F.real_pow,WithBot.coe_le_coe] at h
    exact WithBot.coe_le_coe.mpr
     ((mul_le_mul_iff_right₀ (by positivity:0<(n:ℝ))).mp h)
  | @insert x s _ ih =>
    by_cases hx:x.NZ
    · obtain ⟨G,hG,hb,hs,hxt⟩:=ih (x*t) (hx.mul ht)
      rw [em,G.mul,F.mul] at hxt
      have hx₁:=(hb _).trans (le x)
      have ht₁:=(hb _).trans (le t)
      have hx₂:F x≤G (e x):=by
       apply (WithBot.add_le_add_iff_right ((F.ne_bot_iff t).mpr ht)).mp
       rw [← hxt]
       exact add_le_add le_rfl ht₁
      have ht₂:F t≤G (e t):=by
       apply (WithBot.add_le_add_iff_left ((F.ne_bot_iff x).mpr hx)).mp
       rw [← hxt]
       exact add_le_add hx₁ le_rfl
      exact ⟨G,hG,hb,(Finset.forall_mem_insert ..).mpr ⟨hx₁.antisymm hx₂,hs⟩,ht₁.antisymm ht₂⟩
    · obtain ⟨G,hG,hb,hs,h⟩:=ih t ht
      refine ⟨G,hG,hb,(Finset.forall_mem_insert ..).mpr ⟨?_,hs⟩,h⟩
      exact le_antisymm ((hb _).trans (le x)) (by rw [(F.eq_bot_iff _).mpr hx]; exact bot_le)
 choose g hv hb he _ using fun s => goal s 1 (by simp)
 obtain ⟨G,h⟩:=TF.ultralimit_of_bdd (Ultrafilter.of atTop) g
  (fun x => ⟨_,Eventually.of_forall (fun i => hb i x)⟩)
 refine ⟨G,tendsto_nhds_unique ((TF.continuous_logVal.tendsto _).comp h)
  (tendsto_const_nhds.congr (fun i => (hv i).symm)), ?_, ?_⟩
 · exact fun x => le_of_tendsto' (TF.tendsto_iff.mp h x) (fun i => hb i x)
 · intro t
   apply tendsto_nhds_unique (TF.tendsto_iff.mp h (e t))
   apply tendsto_const_nhds.congr'
   filter_upwards [(eventually_ge_atTop ({t}:Finset _)).filter_mono (Ultrafilter.of_le _)]
    with i hi
   exact (he i t (hi (by simp))).symm
end Rate
structure Allowance (F:TF Q K) (c:ℝ):Prop where
 nonneg:0≤c
 add {b:Box Q} {x y:b.I → K} {r:ℝ}:
  F (b.tensor x)≤(r:WithBot ℝ) → F (b.tensor y)≤(r:WithBot ℝ) →
  F (b.tensor (x+y))≤((r+c:ℝ):WithBot ℝ)
lemma exists_allowance [Finite Q] (F:TF Q K) : ∃ c,Allowance F c:=by
 obtain ⟨d,hd⟩:=F.sumControl (full Q)
 refine ⟨max d 0,le_max_right ..,?_⟩
 exact fun hx hy => (hd _ (Box.on_full _) ..).trans
  (add_le_add (max_le hx hy) (WithBot.coe_le_coe.mpr (le_max_left ..)))
namespace Base
variable {l:LogVal K} (B:Base P l)
variable (F:TF Q K) (ι:Q → P)
lemma preserve_push {c:ℝ} (hc:Allowance F c)
  (agree : ∀ t:Ten Q K, ∀ r,B.leaf (t.push ι) r ↔ F t≤(r:WithBot ℝ)):
  ∃ G:TF P K,G.pull ι=F ∧ ∀ t r,B.leaf t r → G t≤(r:WithBot ℝ):=by
 let R:=B.rate c hc.nonneg
 have lower (b:Box Q) (x:(b.push ι).I → K) (r)
   (h:B.Tree c (b.push ι) x r):F (b.tensor x)≤(r:WithBot ℝ):=by
  induction h with
  | leaf h => exact (agree ..).mp h
  | mono _ e ih => exact ih.trans (WithBot.coe_le_coe.mpr e)
  | add _ _ ix iy => exact hc.add ix iy
 obtain ⟨G,_,hG,he⟩:=R.preserve F (fun t => t.push ι)
  (fun _ _ => Ten.push_mul ..) (fun _ _ => Ten.push_pow ..)
  (fun t _ => ⟨lower _ _ _,fun h => .leaf ((agree t _).mpr h)⟩)
 exact ⟨G,TF.ext he,fun t _ h => (hG t).trans (R.price_le (.leaf h))⟩
end Base
variable (F:TF Q K)
lemma resource {c:ℝ} (hc:Allowance F c)
  (ι:Q → P) (R:Ten P K) (r:ℝ)
  (safe : ∀ X Y:Ten Q K, ∀ k:ℕ,
   F.logVal.Restr (Y.push ι) (X.push ι*R^k) →
   F Y≤F X+((k*r:ℝ):WithBot ℝ)):
  ∃ G:TF P K,G.pull ι=F∧G R≤(r:WithBot ℝ):=by
 let leaf (t:Ten P K) (s:ℝ):Prop:=
  ∃ X:Ten Q K, ∃ k:ℕ,F.logVal.Restr t (X.push ι*R^k) ∧
   F X+((k*r:ℝ):WithBot ℝ)≤(s:WithBot ℝ)
 have agree (Y:Ten Q K) (s):leaf (Y.push ι) s ↔ F Y≤(s:WithBot ℝ):=by
  constructor
  · rintro ⟨_,_,h₁,h₂⟩; exact (safe _ _ _ h₁).trans h₂
  · intro h
    exact ⟨Y,0,F.logVal.restrict_iso
     ((((Ten.Iso.refl _).mul (.powZero _)).trans (.mulOne _)).symm),by simpa⟩
 let B:Base P F.logVal:={
  leaf:=leaf
  scalar:=fun x s => by simpa using agree (Ten.scalar x) s
  restrict:=by
   rintro _ _ _ ⟨_,_,h,h'⟩ g
   exact ⟨_,_,g.trans h,h'⟩
  mul:=by
   rintro _ _ _ _ ⟨X,k,h,h'⟩ ⟨X',k',g,g'⟩
   refine ⟨X*X',k+k',?_,?_⟩
   · rw [Ten.push_mul]
     exact (h.mul g).trans (F.logVal.restrict_iso ((interchange ..).trans
      ((Ten.Iso.refl _).mul (Ten.Iso.powAdd ..).symm)))
   · rw [F.mul,Nat.cast_add,add_mul,WithBot.coe_add,add_add_add_comm]
     exact add_le_add h' g'
 }
 obtain ⟨G,hG,he⟩:=B.preserve_push F ι hc agree
 refine ⟨G,hG,he _ _ (show leaf R r from ⟨1,1,?_,by simp⟩)⟩
 rw [Ten.push_one]
 exact F.logVal.restrict_iso (((Ten.Iso.oneMul _).trans (.powOne _)).symm)
lemma resource_le [Finite Q] (ι:Q → P) (R:Ten P K) (r:ℝ)
  (safe : ∀ X Y:Ten Q K, ∀ k:ℕ,Y.push ι≤X.push ι*R^k →
   F Y≤F X+((k*r:ℝ):WithBot ℝ)):
  ∃ G:TF P K,G.pull ι=F∧G R≤(r:WithBot ℝ):=by
 obtain ⟨_,hc⟩:=exists_allowance F
 apply resource F hc
 rintro X Y k ⟨a,_,h⟩; exact safe X Y k ⟨a,h⟩
lemma interpolate {c:ℝ} (hc:Allowance F c)
  (ι:Q → P) (A B:TF P K) (ha:A.pull ι=F) (hb:B.pull ι=F):
  ∃ G:TF P K,G.pull ι=F ∧ ∀ p q:P,
   G.dist p q≤(A.dist p q+B.dist p q)/2:=by
 have hla:A.logVal=F.logVal:=by rw [← ha]; rfl
 have hlb:B.logVal=F.logVal:=by rw [← hb]; rfl
 let leaf (t:Ten P K) (r:ℝ):=A t+B t≤((2*r:ℝ):WithBot ℝ)
 have agree (t:Ten Q K) (r):leaf (t.push ι) r ↔ F t≤(r:WithBot ℝ):=by
  unfold leaf
  rw [← TF.pull_apply,← TF.pull_apply,ha,hb]
  induction F t
  · simp
  · rw [← WithBot.coe_add,WithBot.coe_le_coe,WithBot.coe_le_coe]
    constructor <;> intro <;> linarith
 let L:Base P F.logVal:={
  leaf:=leaf
  scalar:=fun x r => by simpa using agree (Ten.scalar x) r
  restrict:=fun h g =>
   (add_le_add (A.restrict (by rw [hla]; exact g))
    (B.restrict (by rw [hlb]; exact g))).trans h
  mul:=by
   intro _ _ _ _ h g
   unfold leaf
   rw [mul_add,A.mul,B.mul,add_add_add_comm]
   exact add_le_add h g
 }
 obtain ⟨G,hG,he⟩:=L.preserve_push F ι hc agree
 refine ⟨G,hG,fun p q => ?_⟩
 have hlog:0<Real.log (Nat.card Bool):=by
  apply Real.log_pos; norm_num [Nat.card_eq_fintype_card]
 apply (mul_le_mul_iff_left₀ hlog).mp
 apply WithBot.coe_le_coe.mp
 rw [← G.wire]
 apply he
 change leaf _ _
 unfold leaf
 rw [A.wire,B.wire,← WithBot.coe_add,WithBot.coe_le_coe]
 exact le_of_eq (by ring)
end BSD.Flat.Envelope
namespace BSD.Flat.ClassTF
open Envelope
lemma all_midpoint (K:Type) [Field K]:(all K).Midpoint:=by
 intro P _ F _ x y
 obtain ⟨_,hc⟩:=exists_allowance F
 let A (x:P):TF (Option P) K:=F.pull fun p => p.getD x
 have ha (x:P):(A x).pull some=F:=
  (F.pull_pull ..).trans F.pull_id
 obtain ⟨G,hG,h⟩:=interpolate F hc some (A x) (A y) (ha x) (ha y)
 exact ⟨G,trivial,hG,by simpa [A] using h (some x) none,
  by simpa [A] using h none (some y)⟩
end BSD.Flat.ClassTF
namespace BSD.Flat.Envelope
open Filter Filter Topology
variable {P K:Type} [Field K]
lemma of_finite_limit (F:TF P K) (C:TF P K → Prop)
  (hfin : ∀ (Q:Type) [Finite Q] (f:Q → P) (g:P → Q),C ((F.pull f).pull g))
  (hlim : ∀ (u:Ultrafilter (Finset P)) (H:Finset P → TF P K),
   (∀ s,C (H s)) → Tendsto H ↑u (𝓝 F) → C F):
  C F:=by
 classical
 have approx (s:Finset P):
   ∃ f:P → P,C (F.pull f) ∧ ∀ x∈s,f x=x:=by
  cases isEmpty_or_nonempty P
  · refine ⟨id,?_,fun _ _ => rfl⟩
    simpa using hfin _ id id
  · let x:P:=Classical.ofNonempty
    let g (y:P) : ↥(insert x s):=
     if h:y∈s then ⟨y,by simp [h]⟩ else ⟨x,by simp⟩
    exact ⟨fun y => g y,by simpa using hfin _ Subtype.val g,fun y hy => by simp [g,hy]⟩
 choose f hC h using approx
 have hd (x):Tendsto (fun s => F.dist (f s x) (id x)) atTop (𝓝 0):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({x}:Finset P)] with s hs
  simp [h s x (hs (by simp))]
 apply hlim (Ultrafilter.of atTop) (fun s => F.pull (f s)) hC
 simpa using (TF.tendsto_pull tendsto_const_nhds hd).mono_left (Ultrafilter.of_le _)
variable {L:Type} [Field L]
lemma extend_coeff_finite (F:TF P K) (e:K →+* L) (l:LogVal L)
  (hfin : ∀ (Q:Type) [Finite Q] (f:Q → P),
   ∃ G:TF Q L,G.logVal=l∧G.pullCoeff e=F.pull f):
  ∃ G:TF P L,G.logVal=l∧G.pullCoeff e=F:=by
 apply of_finite_limit F (fun H => ∃ G:TF P L,G.logVal=l∧G.pullCoeff e=H)
 · intro Q _ f g
   obtain ⟨G,hG,h⟩:=hfin _ f
   exact ⟨G.pull g,hG,by rw [← h]; apply TF.ext; intro t; rfl⟩
 · intro u H hc ht
   choose g hv he using hc
   have hd (p q) : ∃ y, ∀ᶠ s in (u:Filter _),(g s).dist p q≤y:=by
    obtain ⟨y,hy⟩:=exists_gt (F.dist p q)
    refine ⟨y,?_⟩
    filter_upwards [(((TF.continuous_dist ..).tendsto _).comp ht).eventually (ge_mem_nhds hy)]
     with s hs
    simpa [← he] using show (H s).dist p q≤y from hs
   obtain ⟨G,hG⟩:=TF.ultralimit u g (fun x => ⟨l x,by simp [hv]⟩) hd
   exact ⟨G,tendsto_nhds_unique ((TF.continuous_logVal.tendsto _).comp hG)
     (tendsto_const_nhds.congr (fun s => (hv s).symm)),
    tendsto_nhds_unique (((TF.continuous_pullCoeff e).tendsto _).comp hG)
     (ht.congr (fun s => (he s).symm))⟩
end BSD.Flat.Envelope
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.Flat.Capacity
open BSD.H
variable {P Q K L M:Type}
open Set Filter Filter Topology
open scoped RealInnerProductSpace Classical
variable {n:ℕ}
open CAT MeasureTheory
variable [MetricSpace P]
structure Motion (P:Type) [MetricSpace P] (n:ℕ) where
 f:E n → P
 iso:Isometry f
 y:P
 v:D n
 vnorm : ‖v‖ = dist (f 0) y
 slope (z:E n):Tendsto (fun h:ℝ => (dist (f (h•z)) y^2-dist (f 0) y^2)/h)
  (𝓝[>] 0) (𝓝 (-2*⟪embed n z,v⟫))
namespace Motion
lemma extend_unit (a:E n) (ha : ‖a‖ ≤ 1):
  ∃ v:D n, ‖v‖ = 1 ∧ ∀ z,⟪embed n z,v⟫=⟪z,a⟫:=by
 let b:D n:=EuclideanSpace.single none (Real.sqrt (1-‖a‖^2))
 have hb (z):⟪embed n z,b⟫=0:=by simp [b,EuclideanSpace.inner_single_right]
 refine ⟨embed n a+b, ?_,fun z => by simp [inner_add_right,hb]⟩
 have h:0≤1-‖a‖^2:=by nlinarith [norm_nonneg a]
 apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
 rw [norm_add_sq_real,hb]
 simp [b,h]
lemma ae_motion {w:E n → P} (hw:Isometry w) (y:P):
  ∀ᵐ p:E n, ∃ m:Motion P n,m.f=(fun z => w (p+z))∧m.y=y:=by
 have h:LipschitzWith 1 (fun p => dist (w p) y):=by
  simpa [Function.comp_def] using (LipschitzWith.dist_left y).comp hw.lipschitzWith
 filter_upwards [h.ae_differentiableAt] with p hp
 obtain ⟨L,hL⟩:=hp
 obtain ⟨a,ha,ha'⟩:=extend_unit ((InnerProductSpace.toDual ℝ _).symm L)
  (by simpa using hL.le_of_lipschitz h)
 refine ⟨⟨_,hw.comp (isometry_add_left p),y,(-dist (w p) y)•a, ?_, ?_⟩,rfl,rfl⟩
 · simp [norm_smul,ha]
 intro z
 have hg:=(HasDerivAt.tendsto_slope_zero
  (HasDerivAt.pow (hL.hasLineDerivAt z) 2)).mono_left (nhdsGT_le_nhdsNE 0)
 rw [real_inner_smul_right,ha',real_inner_comm,InnerProductSpace.toDual_symm_apply]
 simpa [← mul_assoc,div_eq_inv_mul] using hg
variable (m:Motion P n)
def pose (z:E n) (s:ℝ):D n:=embed n z+s•m.v
lemma pose_sq (z w:E n) (s t:ℝ):
  dist (m.pose z s) (m.pose w t)^2 =
   dist z w^2+2*(s-t)*(⟪embed n z,m.v⟫-⟪embed n w,m.v⟫) +
   (s-t)^2*dist (m.f 0) m.y^2:=by
 have he:m.pose z s-m.pose w t=(embed n z-embed n w)+(s-t)•m.v:=by
  rw [pose,pose,sub_smul]
  abel
 rw [dist_eq_norm,he,norm_add_sq_real, ← dist_eq_norm,LinearIsometry.dist_map,
  real_inner_smul_right,inner_sub_left,norm_smul,m.vnorm,Real.norm_eq_abs,
  mul_pow,sq_abs]
 ring
def base (h:ℝ) (z:E n):=m.f (h•z)
lemma dist_base {h:ℝ} (hh:0<h) (z w):
  dist (m.base h z) (m.base h w)=h*dist z w:=by
 rw [base,base,m.iso.dist_eq,dist_smul₀,Real.norm_of_nonneg hh.le]
lemma len_lim (z):
  Tendsto (fun h => dist (m.base h z) m.y) (𝓝[>] 0) (𝓝 (dist (m.f 0) m.y)):=by
 have h:=(show Continuous (fun h => dist (m.base h z) m.y) from
  (m.iso.continuous.comp (continuous_id.smul continuous_const)).dist continuous_const).tendsto 0
 simpa [base] using h.mono_left (nhdsWithin_le_nhds (s:=Ioi _))
lemma diff_lim (z w):
  Tendsto (fun h => (dist (m.base h z) m.y^2-dist (m.base h w) m.y^2)/h)
   (𝓝[>] 0) (𝓝 (-2*(⟪embed n z,m.v⟫-⟪embed n w,m.v⟫))):=by
 simpa [base, ← sub_div,mul_sub] using (m.slope z).sub (m.slope w)
lemma tend_zero:Tendsto (fun h:ℝ => h) (𝓝[>] 0) (𝓝 0):=
 tendsto_id.mono_left nhdsWithin_le_nhds
lemma small_pos : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h:=self_mem_nhdsWithin
lemma small_time {s : ℝ} (hs : 0 ≤ s) :
  ∀ᶠ h in 𝓝[>] 0,s*h∈Icc 0 1:=by
 filter_upwards [small_pos,(tend_zero.const_mul s).eventually_le_const (by simp:s*0<1)]
  with h hh hle
 exact ⟨mul_nonneg hs hh.le,hle⟩
def upper (h:ℝ) (z w) (s:ℝ):=
 (1-s*h)*dist z w^2+s*((dist (m.base h w) m.y^2-dist (m.base h z) m.y^2)/h) +
  s^2*dist (m.base h z) m.y^2
lemma upper_lim (z w) (s:ℝ):
  Tendsto (fun h => m.upper h z w s) (𝓝[>] 0)
   (𝓝 (dist (m.pose z s) (m.pose w 0)^2)):=by
 rw [pose_sq]
 convert! ((((tend_zero.const_mul s).const_sub 1).mul_const (dist z w^2)).add
  ((m.diff_lim w z).const_mul s)).add (((m.len_lim z).pow 2).const_mul (s^2)) using 2
 ring
variable [CAT0 P]
def send (h:ℝ) (z:E n) (s:ℝ):P:=mix (s*h) (m.base h z) m.y
lemma upper_bound (z w) {s h:ℝ} (hh:0<h) (hs:s*h∈Icc 0 1):
  (dist (m.send h z s) (m.base h w) / h)^2 ≤ m.upper h z w s := by
 rw [div_pow,div_le_iff₀ (sq_pos_of_pos hh),dist_comm]
 refine (dist_mix_sq_le hs _ _ _).trans (le_of_eq ?_)
 rw [dist_comm (m.base h w) (m.base h z),dist_base _ hh,upper]
 field_simp
 ring
lemma map_mix {X:Type} [MetricSpace X] [CAT0 X] {f:X → P} (hf:Isometry f)
  {s:ℝ} (hs:s∈Icc 0 1) (x y:X):
  mix s (f x) (f y)=f (mix s x y):=by
 refine (IsMix.eq_mix ?_ hs).symm
 simpa [IsMix,hf.dist_eq] using isMix_mix hs x y
omit [CAT0 P] in
lemma pose_dist (z w) (s:ℝ):dist (m.pose z s) (m.pose w s)=dist z w:=by
 simp [pose]
lemma one_sided (z w) {s : ℝ} (hs : 0 ≤ s) :
  Tendsto (fun h => (dist (m.send h z s) (m.base h w)/h)^2)
   (𝓝[>] 0) (𝓝 (dist (m.pose z s) (m.pose w 0)^2)):=by
 let W:=z+z-w
 have hpm:mix (1/2) (m.pose w 0) (m.pose W 0)=m.pose z 0:=by
  rw [mix_eq_smul in_half]
  simp [pose,W]
  module
 have hbm (h):mix (1/2) (m.base h w) (m.base h W)=m.base h z:=by
  rw [base,base,base,map_mix m.iso in_half,mix_eq_smul in_half]
  congr 1
  dsimp [W]
  module
 have hpose:=dist_mix_sq_eq in_half (m.pose z s) (m.pose w 0) (m.pose W 0)
 rw [hpm,pose_sq,dist_self,m.pose_dist w W] at hpose
 have low:=((((m.len_lim z).pow 2).const_mul (2*s^2)).add_const
  (dist w W^2/2)).sub (m.upper_lim z W s)
 have e:2*s^2*dist (m.f 0) m.y^2+dist w W^2/2 -
   dist (m.pose z s) (m.pose W 0)^2=dist (m.pose z s) (m.pose w 0)^2:=by
  linarith only [hpose]
 rw [e] at low
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low (m.upper_lim z w s) ?_ ?_
 · filter_upwards [small_pos,small_time hs] with h hh hs'
   refine (sub_le_sub_left (m.upper_bound z W hh hs') _).trans ?_
   have hcat:=dist_mix_sq_le in_half (m.send h z s) (m.base h w) (m.base h W)
   have he:dist (m.send h z s) (m.base h z)=s*h*dist (m.base h z) m.y:=
    (dist_comm ..).trans (dist_mix_left hs' ..)
   rw [hbm,he,m.dist_base hh] at hcat
   field_simp
   linarith only [hcat]
 · filter_upwards [small_pos,small_time hs] with h hh hs'
   exact m.upper_bound z w hh hs'
lemma send_sq (z w) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
  Tendsto (fun h => (dist (m.send h z s) (m.send h w t)/h)^2)
   (𝓝[>] 0) (𝓝 (dist (m.pose z s) (m.pose w t)^2)):=by
 have low:=(((m.one_sided z w hs).add (m.one_sided w z ht)).sub_const (dist z w^2)).sub
  (((m.len_lim z).mul (m.len_lim w)).const_mul (2*s*t))
 have e:dist (m.pose z s) (m.pose w 0)^2+dist (m.pose w t) (m.pose z 0)^2 -
   dist z w^2-2*s*t*(dist (m.f 0) m.y*dist (m.f 0) m.y) =
   dist (m.pose z s) (m.pose w t)^2:=by
  rw [pose_sq,pose_sq,pose_sq,dist_comm w z]
  ring
 rw [e] at low
 have up:=(((((tend_zero.const_mul t).const_sub 1).mul (m.one_sided z w hs)).add
  ((m.diff_lim z w).const_mul t)).add
  ((((tend_zero.const_mul (s^2)).const_add (-2*s)).const_mul t).mul ((m.len_lim z).pow 2))).add
  (((m.len_lim w).pow 2).const_mul (t^2))
 have e:(1-t*0)*dist (m.pose z s) (m.pose w 0)^2 +
   t*(-2*(⟪embed n z,m.v⟫-⟪embed n w,m.v⟫)) +
   t*(-2*s+s^2*0)*dist (m.f 0) m.y^2+t^2*dist (m.f 0) m.y^2 =
   dist (m.pose z s) (m.pose w t)^2:=by
  rw [pose_sq,pose_sq]
  ring
 rw [e] at up
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
 · filter_upwards [small_pos,small_time hs,small_time ht] with h hh hs' ht'
   have hq:=quad (m.send h z s) (m.base h z) (m.base h w) (m.send h w t)
   have h1:dist (m.send h z s) (m.base h z)=s*h*dist (m.base h z) m.y:=
    (dist_comm ..).trans (dist_mix_left hs' ..)
   have h2:dist (m.base h w) (m.send h w t)=t*h*dist (m.base h w) m.y:=
    dist_mix_left ht' ..
   rw [m.dist_base hh,h1,h2,dist_comm (m.base h z)] at hq
   field_simp
   linear_combination hq
 · filter_upwards [small_pos,small_time hs,small_time ht] with h hh hs' ht'
   have hcat:dist (m.send h z s) (m.send h w t)^2≤_:=
    dist_mix_sq_le ht' (m.send h z s) (m.base h w) m.y
   have h1:dist (m.send h z s) m.y=(1-s*h)*dist (m.base h z) m.y:=
    dist_mix_right hs' ..
   rw [h1] at hcat
   field_simp
   linear_combination hcat
lemma send_dist (z w) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
  Tendsto (fun h => dist (m.send h z s) (m.send h w t)/h)
   (𝓝[>] 0) (𝓝 (dist (m.pose z s) (m.pose w t))):=by
 have h:=(m.send_sq z w hs ht).sqrt
 rw [Real.sqrt_sq dist_nonneg] at h
 refine h.congr' ?_
 filter_upwards [small_pos] with a ha
 exact Real.sqrt_sq (by positivity)
lemma send_mix (w) {s a : ℝ} (hs : 0 ≤ s) (ha : a ∈ Icc 0 1) :
  Tendsto (fun h => dist (m.send h (a•w) s)
   (mix a (m.send h 0 s) (m.send h w s))/h) (𝓝[>] 0) (𝓝 0):=by
 have u:=(((m.send_sq (a•w) 0 hs hs).const_mul (1-a)).add
  ((m.send_sq (a•w) w hs hs).const_mul a)).sub
  ((m.send_sq 0 w hs hs).const_mul (a*(1-a)))
 rw [pose_dist,pose_dist,pose_dist, ← dist_mix_sq_eq ha,mix_eq_smul ha] at u
 simp only [smul_zero,zero_add,dist_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
  zero_pow] at u
 have v:=u.sqrt
 rw [Real.sqrt_zero] at v
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v ?_ ?_
 · filter_upwards [small_pos] with h hh
   positivity
 filter_upwards [small_pos] with h hh
 apply Real.le_sqrt_of_sq_le
 field_simp
 exact dist_mix_sq_le ha _ _ _
def chord (w:E n) (Y:P) (R h s:ℝ):=
 mix (R*h) (m.send h 0 s) (mix (s*h) (m.f w) Y)
lemma chord_rough (w) (Y) {s : ℝ} (hs : 0 ≤ s) :
  ∃ C:ℝ,0≤C ∧ ∀ R,0≤R → ∀ᶠ h in 𝓝[>] 0,
   dist (m.send h (R•w) s) (m.chord w Y R h s)/h≤C:=by
 refine ⟨s*((dist (m.f 0) m.y+dist (m.f w) m.y) +
  (dist (m.f 0) m.y+dist (m.f w) Y)),by positivity,fun R hR => ?_⟩
 filter_upwards [small_pos,small_time hs,small_time hR] with h hh hs' hr
 apply (div_le_iff₀ hh).mpr
 have he:m.base h (R•w)=mix (R*h) (m.f 0) (m.f w):=by
  rw [map_mix m.iso hr,mix_eq_smul hr,smul_zero,zero_add,base,smul_smul,mul_comm h]
 have hc (x y:ℝ) (hx:0≤x) (hy:0≤y):(1-R*h)*x+R*h*y≤x+y:= add_le_add (mul_le_of_le_one_left hx (in_flip hr).2) (mul_le_of_le_one_left hy hr.2)

 refine (dist_triangle _ (m.base h (R•w)) _).trans ?_
 rw [dist_comm,send,dist_mix_left hs',he,chord]
 have h1:dist (mix (R*h) (m.f 0) (m.f w)) m.y ≤
   dist (m.f 0) m.y+dist (m.f w) m.y:=by
  rw [dist_comm,dist_comm _ m.y,dist_comm (m.f w)]
  exact (dist_mix_le hr ..).trans (hc _ _ dist_nonneg dist_nonneg)
 refine (add_le_add (mul_le_mul_of_nonneg_left h1 hs'.1)
  ((dist_mix_mix_le hr ..).trans (hc _ _ dist_nonneg dist_nonneg))).trans ?_
 rw [send,base,smul_zero,dist_mix_left hs',dist_mix_left hs']
 exact le_of_eq (by ring)
lemma chord_close (w) (Y) {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) :
  Tendsto (fun h => dist (m.send h (R•w) s) (m.chord w Y R h s)/h)
   (𝓝[>] 0) (𝓝 0):=by
 obtain ⟨C,-,hC⟩:=m.chord_rough w Y hs
 refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
 · filter_upwards [small_pos] with h hh
   exact hb.trans_le (by positivity)
 have : ∀ᶠ a in 𝓝[>] (0:ℝ),a*C<b:=
  (tend_zero.mul_const C).eventually (gt_mem_nhds (by simpa))
 obtain ⟨a,ha,ha',ha''⟩:=(small_pos.and
  ((tend_zero.eventually_le_const zero_lt_one).and this)).exists
 have A:a∈Icc 0 1:=⟨ha.le,ha'⟩
 let S:=R/a
 have hS:0≤S:=div_nonneg hR ha.le
 have hSR:a*S=R:=mul_div_cancel₀ _ ha.ne'
 have v:=(m.send_mix (S•w) hs A).eventually (gt_mem_nhds (sub_pos.mpr ha''))
 filter_upwards [v,small_pos,hC S hS,small_time hS] with h hv hh hc hs'
 have hmix:mix a (m.send h 0 s) (m.chord w Y S h s)=m.chord w Y R h s:=by
  rw [chord,chord,mix_comp A hs', ← mul_assoc,hSR]
 have h1:=dist_mix_mix_le A (m.send h 0 s) (m.send h (S•w) s)
  (m.send h 0 s) (m.chord w Y S h s)
 rw [dist_self,mul_zero,zero_add,hmix] at h1
 change dist _ _/h<b-a*C at hv
 rw [smul_smul,hSR,div_lt_iff₀ hh] at hv
 rw [div_le_iff₀ hh] at hc
 apply (div_lt_iff₀ hh).mpr
 refine (dist_triangle _ (mix a (m.send h 0 s) (m.send h (S•w) s)) _).trans_lt ?_
 linear_combination hv+h1+a*hc
end CurveBSD.BSD.Flat.Capacity.Motion
end
section
open Filter
namespace CurveBSD.BSD.CAT
open Filter Filter Topology
namespace UL
variable {I:Type*} {X:I → Type*} [∀ i,MetricSpace (X i)]
 {l:Ultrafilter I} {o x y z : ∀ i,X i} {a b c:UL l o}
lemma Rep.isMix {r:I → ℝ} {t:ℝ}
  (hx:a.Rep x) (hy:b.Rep y) (hz:c.Rep z)
  (h : ∀ᶠ i in (l:Filter I),IsMix (r i) (x i) (y i) (z i))
  (hr:Tendsto r (l:Filter I) (𝓝 t)):
  IsMix t a b c:=
 ⟨le_of_tendsto_of_tendsto (hx.dist_lim hz) (hr.mul (hx.dist_lim hy))
   (h.mono fun _ h => h.1),
  le_of_tendsto_of_tendsto (hz.dist_lim hy) (((tendsto_const_nhds (x:=(1:ℝ))).sub hr).mul (hx.dist_lim hy))
    (h.mono fun _ h => h.2)⟩
lemma Bd.mix [∀ i,Busemann (X i)] (hx:Bd l o x) (hy:Bd l o y) (r:I → ℝ):
  Bd l o (fun i => CAT.mix (r i) (x i) (y i)):=by
 refine hx.trans (bd_of_le (hy.symm.trans hx).tendsto ?_)
 filter_upwards with i
 rw [dist_comm,(isMix_mix_clip ..).left]
 exact mul_le_of_le_one_left dist_nonneg (clip_mem _).2
instance [∀ i,CAT0 (X i)]:CAT0 (UL l o) where
 exists_strong {t} ht a b:=by
  have h:=(a.rep.bd.mix b.rep.bd (fun _ => t)).rep
  refine ⟨_,fun c => le_of_tendsto_of_tendsto' ((c.rep.dist_lim h).pow 2)
   (((((c.rep.dist_lim a.rep).pow 2).const_mul (1-t)).add
    (((c.rep.dist_lim b.rep).pow 2).const_mul t)).sub
     (((a.rep.dist_lim b.rep).pow 2).const_mul (t*(1-t)))) ?_⟩
  exact fun _ => dist_mix_sq_le ht ..
section
variable [∀ i,Busemann (X i)] [Busemann (UL l o)]
lemma Rep.mix_lim {r:I → ℝ} {t:ℝ}
  (hx:a.Rep x) (hy:b.Rep y)
  (hr:Tendsto r (l:Filter I) (𝓝 t)):
  (mix t a b).Rep (fun i => mix (r i) (x i) (y i)):=by
 have hb:=hx.bd.mix hy.bd r
 exact ⟨hb,(hx.isMix hy hb.rep (Eventually.of_forall fun _ => isMix_mix_clip ..)
   (show Tendsto (fun i => clip (r i)) _ (𝓝 (clip t)) from
    tendsto_const_nhds.max (tendsto_const_nhds.min hr))).unique (clip_mem _)
   (isMix_mix_clip ..)⟩
end
end UL
structure Zoom (r:ℝ) (X:Type*) where
 val:X
namespace Zoom
def factor (r:ℝ):ℝ:=if 0<r then r else 1
lemma factor_pos (r:ℝ):0<factor r:=by
 unfold factor
 split
 · assumption
 · exact zero_lt_one
variable {X:Type*} [MetricSpace X] {r:ℝ}
def zoom (r:ℝ) (x:X):Zoom r X:=⟨x⟩
instance:MetricSpace (Zoom r X) where
 dist x y:=factor r*dist x.val y.val
 dist_self x:=by simp
 dist_comm x y:=by rw [dist_comm x.val]
 dist_triangle x y z:=by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle ..) (factor_pos r).le
 eq_of_dist_eq_zero:=by
  rintro ⟨x⟩ ⟨y⟩ h
  change factor r*dist x y=0 at h
  have he:x=y:=dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (factor_pos _).ne')
  cases he; rfl
lemma dist_def (x y:Zoom r X):dist x y=factor r*dist x.val y.val:=rfl
lemma dist_of_pos (hr:0<r) (x y:Zoom r X):dist x y=r*dist x.val y.val:=by
 rw [dist_def,factor,ite_eq_left hr]
lemma dist_zoom (hr:0<r) (x y:X):dist (zoom r x) (zoom r y)=r*dist x y:=
 dist_of_pos hr _ _
lemma isMix_iff {x y z:Zoom r X} {t:ℝ}:
  IsMix t x y z ↔ IsMix t x.val y.val z.val:=by
 unfold IsMix
 rw [dist_def _ z,dist_def z,dist_def x y,mul_left_comm t,mul_left_comm (1-t),
  mul_le_mul_iff_right₀ (factor_pos _),mul_le_mul_iff_right₀ (factor_pos _)]
instance [Busemann X]:Busemann (Zoom r X) where
 exists_mix ht x y:=⟨zoom r (mix _ x.val y.val),isMix_iff.mpr (isMix_mix ht ..)⟩
 dist_mix_mix_le {t} ht x y z x' y' z' h h':=by
  rw [dist_def _ z',dist_def x x',dist_def y y',mul_left_comm t,
   mul_left_comm (1-t), ← mul_add]
  exact mul_le_mul_of_nonneg_left
   (Busemann.dist_mix_mix_le ht (isMix_iff.mp h) (isMix_iff.mp h')) (factor_pos _).le
@[simp] theorem val_mix [Busemann X] (t:ℝ) (x y:Zoom r X):
  (mix t x y).val=mix t x.val y.val:=
 (isMix_iff.mp (isMix_mix_clip ..)).unique (clip_mem _) (isMix_mix_clip ..)
instance [CAT0 X]:CAT0 (Zoom r X) where
 exists_strong {t} ht x y:=by
  refine ⟨mix t x y,fun a => ?_⟩
  rw [dist_def a _,dist_def a x,dist_def a y,dist_def x y,mul_pow,val_mix]
  refine (mul_le_mul_of_nonneg_left (dist_mix_sq_le ht a.val x.val y.val)
   (sq_nonneg (factor r))).trans ?_
  exact le_of_eq (by ring)
instance [CompleteSpace X]:CompleteSpace (Zoom r X):=by
 refine Metric.complete_of_cauchySeq_tendsto fun f h => ?_
 have hc:CauchySeq (fun n => (f n).val):=by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩:=Metric.cauchySeq_iff.mp h _ (mul_pos (factor_pos r) hε)
  exact ⟨n,fun i hi j hj => (mul_lt_mul_iff_right₀ (factor_pos r)).mp (hn i hi j hj)⟩
 obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete hc
 refine ⟨⟨x⟩,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
 change Tendsto (fun n => factor r*dist (f n).val x) _ _
 simpa using (tendsto_iff_dist_tendsto_zero.mp hx).const_mul (factor r)
end Zoom
end CurveBSD.BSD.CAT
end
section
open Filter
namespace CurveBSD.BSD.CAT
open Set Filter Filter Topology
namespace Rigidity
def wire {X:Type*} [MetricSpace X] (a b c d x x':X):ℝ:=
 2*dist x x'-dist x a-dist x' b-dist x c-dist x' d
def Flux (X:Type*) [MetricSpace X]:Prop:=
 ∀ a b c d x x' y y':X, ∀ t≥0, ∀ u≥0,
  t*wire a b c d x x'+u*wire a b d c y y' ≤
   t^2+u^2+(dist a b^2+dist c d^2)/2
private lemma dual {i j a b t u:ℝ}
  (ha:0≤a) (hb:0≤b)
  (hi:i≤(t+u)*a) (hj:j≤(t+u)*b)
  (h : ∀ p>0, ∀ q>0,2*(t^2+u^2)<p^2+q^2 → i≤p*a∨j≤q*b):
  i+j≤t^2+u^2+(a^2+b^2)/2:=by
 by_contra! h'
 obtain ⟨ε,he,hbig⟩ : ∃ ε > 0, t^2+u^2+(a^2+b^2)/2 < i+j-2*ε := by
  exact ⟨(i+j-(t^2+u^2+(a^2+b^2)/2))/3,by linarith,by linarith⟩
 have hi' : 0 < i-ε := by
  linarith only [he,hbig,hj,sq_nonneg (t+u-b),sq_nonneg (t-u),sq_nonneg a]
 have hj':0<j-ε:=by
  linarith only [he,hbig,hi,sq_nonneg (t+u-a),sq_nonneg (t-u),sq_nonneg b]
 have ha':0<a:=ha.lt_of_ne (by rintro rfl; linarith)
 have hb':0<b:=hb.lt_of_ne (by rintro rfl; linarith)
 let p:=(i-ε)/a
 let q:=(j-ε)/b
 have pi:p*a=i-ε:=div_mul_cancel₀ _ ha'.ne'
 have qj:q*b=j-ε:=div_mul_cancel₀ _ hb'.ne'
 have hsq:2*(t^2+u^2)<p^2+q^2:=by
  linarith only [hbig,pi,qj,sq_nonneg (p-a),sq_nonneg (q-b)]
 rcases h p (div_pos hi' ha') q (div_pos hj' hb') hsq with h|h <;>
  linarith only [h,pi,qj,he]
variable {X:Type*} [MetricSpace X]
lemma flux (h:CrossingIneq X):Flux X:=by
 intro a b c d x x' y y'
 have pos (t u:ℝ) (ht:0<t) (hu:0<u):
   t*wire a b c d x x'+u*wire a b d c y y'≤t^2+u^2+(dist a b^2+dist c d^2)/2:=by
  let K:=t*dist x x'+u*dist y y'
  let i:=K-(t*(dist x a+dist x' b)+u*(dist y a+dist y' b))
  let j:=K-(t*(dist x c+dist x' d)+u*(dist y' c+dist y d))
  rw [show _+_=i+j by unfold wire i j K; ring]
  apply dual dist_nonneg dist_nonneg
  · have h1:=mul_le_mul_of_nonneg_left (dist_triangle4 x a b x') ht.le
    have h2:=mul_le_mul_of_nonneg_left (dist_triangle4 y a b y') hu.le
    rw [dist_comm b x'] at h1; rw [dist_comm b y'] at h2
    unfold i K; linarith only [h1,h2]
  · have h1:=mul_le_mul_of_nonneg_left (dist_triangle4 x c d x') ht.le
    have h2:=mul_le_mul_of_nonneg_left (dist_triangle4 y' c d y) hu.le
    rw [dist_comm d x'] at h1; rw [dist_comm d y,dist_comm y' y] at h2
    unfold j K; linarith only [h1,h2]
  · intro p hp q hq hsq
    exact (le_max_iff.mp (h ht hu hp hq hsq x x' y y' a b c d)).imp
     sub_le_iff_le_add'.mpr sub_le_iff_le_add'.mpr
 intro t ht u hu
 have eps (t:ℝ):Tendsto (fun r => t+r) (𝓝[>] (0:ℝ)) (𝓝 t):=by
  have h:Tendsto (fun r:ℝ => r) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using h.const_add t
 apply le_of_tendsto_of_tendsto (((eps t).mul_const _).add ((eps u).mul_const _))
  ((((eps t).pow 2).add ((eps u).pow 2)).add_const _)
 filter_upwards [self_mem_nhdsWithin] with r hr using pos _ _ (add_pos_of_nonneg_of_pos ht hr) (add_pos_of_nonneg_of_pos hu hr)
lemma Flux.zoom (H:Flux X) (r:ℝ):Flux (Zoom r X):=by
 intro a b c d x x' y y' t ht u hu
 let s:=Zoom.factor r
 have hs:=Zoom.factor_pos r
 obtain ⟨T,rfl⟩ : ∃ T,t=T*s:=⟨t/s,(div_mul_cancel₀ _ hs.ne').symm⟩
 obtain ⟨U,rfl⟩ : ∃ U,u=U*s:=⟨u/s,(div_mul_cancel₀ _ hs.ne').symm⟩
 have h:=mul_le_mul_of_nonneg_left (H a.val b.val c.val d.val x.val x'.val y.val y'.val
  T (nonneg_of_mul_nonneg_left ht hs) U (nonneg_of_mul_nonneg_left hu hs)) (sq_nonneg s)
 unfold wire at h ⊢
 simp only [Zoom.dist_def]
 unfold s at *
 linarith only [h]
section Ultra
variable {I:Type*} {Y:I → Type*} [∀ i,MetricSpace (Y i)]
  (l:Ultrafilter I) (o : ∀ i,Y i)
private lemma wire_lim (a b c d x z:UL l o):
  Tendsto (fun i => wire (a.repr i) (b.repr i) (c.repr i) (d.repr i)
    (x.repr i) (z.repr i)) l (𝓝 (wire a b c d x z)):=
 (((((x.rep.dist_lim z.rep).const_mul 2).sub (x.rep.dist_lim a.rep)).sub
  (z.rep.dist_lim b.rep)).sub (x.rep.dist_lim c.rep)).sub (z.rep.dist_lim d.rep)
lemma flux_ul (H : ∀ i,Flux (Y i)):Flux (UL l o):=by
 intro a b c d x z y w t ht u hu
 exact le_of_tendsto_of_tendsto'
  (((wire_lim l o a b c d x z).const_mul t).add ((wire_lim l o a b d c y w).const_mul u))
  (((((a.rep.dist_lim b.rep).pow 2).add ((c.rep.dist_lim d.rep).pow 2)).div_const 2).const_add _)
  (fun i => H i _ _ _ _ _ _ _ _ t ht u hu)
end Ultra
def Aligned (x y:X) (t:ℝ) (z:X):Prop:=
 dist x z=t∧dist z y=dist x y-t
private lemma aligned_prev (hm:HasMix X) {x y b:X} {t h:ℝ}
  (ht:0≤t) (hh:0<h) (hb:Aligned x y (t+h) b):
  ∃ a,Aligned x y t a∧dist a b=h:=by
 have hpos:0<t+h:=add_pos_of_nonneg_of_pos ht hh
 obtain ⟨a,ha⟩:=hm (show t/(t+h)∈Icc 0 1 from ⟨by positivity,
  (div_le_one hpos).mpr (by linarith)⟩) x b
 have f:=ha.left
 have g:=ha.right
 rw [hb.1,div_mul_cancel₀ _ hpos.ne'] at f
 rw [hb.1,sub_mul,div_mul_cancel₀ _ hpos.ne'] at g
 exact ⟨a,⟨f,by linarith only [f,g,hb.2,dist_triangle x a y,dist_triangle a b y]⟩,
  by linarith only [g]⟩
private lemma grid (hm:HasMix X) (H:Flux X)
  {x y:X} {h:ℝ} (hh:0<h) {N i j:ℕ} (hN:i+j<N)
  {b d:X} (hb:Aligned x y (i*h) b) (hd:Aligned x y (j*h) d):
  dist b d^2≤((i-j:ℝ)^2+i+j)*h^2:=by
 induction N generalizing i j b d with
 | zero => omega
 | succ N ih =>
   cases i with
   | zero =>
     obtain rfl:x=b:=by simpa using hb.1
     rw [hd.1,Nat.cast_zero]
     linarith only [show (0:ℝ)≤j*h^2 by positivity]
   | succ i =>
   cases j with
   | zero =>
     obtain rfl:x=d:=by simpa using hd.1
     rw [dist_comm,hb.1,Nat.cast_zero]
     linarith only [show (0:ℝ) ≤ i.succ*h^2 by positivity]
   | succ j =>
   have hb':Aligned x y (i*h+h) b:=by simpa [add_mul] using hb
   have hd':Aligned x y (j*h+h) d:=by simpa [add_mul] using hd
   obtain ⟨a,ha,hab⟩:=aligned_prev hm (by positivity) hh hb'
   obtain ⟨c,hc,hcd⟩:=aligned_prev hm (by positivity) hh hd'
   have hf:wire a b c d x y=2*h:=by
    rw [wire,ha.1,hc.1,dist_comm y b,dist_comm y d,hb'.2,hd'.2]
    ring
   have hg:wire a b d c d b≤0:=by
    by_contra! g
    have k:=H a b c d x y d b h hh.le _ (half_pos g).le
    rw [hf,hab,hcd] at k
    linarith only [k,sq_pos_of_pos g]
   have bound:dist b d≤(dist a d+dist b c)/2:=by
    rw [wire,dist_self,dist_self,dist_comm d b,dist_comm d a] at hg
    linarith only [hg]
   apply (pow_le_pow_left₀ dist_nonneg bound 2).trans
   have h1:=ih (by omega) ha hd
   have h2:=ih (by omega) hb hc
   push_cast at h1 h2 ⊢
   linarith only [h1,h2,sq_nonneg (dist a d-dist b c)]
lemma Flux.unique (H:Flux X) (hm:HasMix X) {x y b d:X} {t:ℝ}
  (hb:IsMix t x y b) (hd:IsMix t x y d):b=d:=by
 let s:=t*dist x y
 rcases le_or_gt s 0 with hs|hs
 · obtain rfl:x=b:=dist_le_zero.mp (hb.left.trans_le hs)
   exact dist_le_zero.mp (hd.left.trans_le hs)
 by_contra h
 obtain ⟨n,hn⟩:=exists_nat_gt (2*s^2/dist b d^2)
 have hn':0<(n:ℝ):=lt_of_le_of_lt (by positivity) hn
 have aux (z) (hz:IsMix t x y z):Aligned x y (n*(s/n)) z:=by
  rw [mul_div_cancel₀ _ hn'.ne']
  exact ⟨hz.left,hz.right.trans (by unfold s;ring)⟩
 have bound:=grid hm H (div_pos hs hn') (Nat.lt_succ_self _) (aux _ hb) (aux _ hd)
 rw [show _*(s/(n:ℝ))^2=2*s^2/n by field_simp; ring] at bound
 exact ((div_lt_iff₀' hn').mpr ((div_lt_iff₀ (sq_pos_of_pos (dist_pos.mpr h))).mp hn)).not_ge bound
lemma busemann_ul {I:Type*} {Y:I → Type*} [∀ i,MetricSpace (Y i)]
  [∀ i,Busemann (Y i)] (l:Ultrafilter I) (o : ∀ i,Y i)
  (H : ∀ i,Flux (Y i)):Busemann (UL l o):=by
 have hex (t:ℝ) (ht:t∈Icc 0 1) (x y:UL l o) : ∃ z,IsMix t x y z ∧
   z.Rep (fun i => mix t (x.repr i) (y.repr i)):=by
  have h:=(x.rep.bd.mix y.rep.bd (fun _ => t)).rep
  exact ⟨_,x.rep.isMix y.rep h (Eventually.of_forall fun _ => isMix_mix ht ..)
   tendsto_const_nhds,h⟩
 have hm:HasMix (UL l o):=fun ht x y => (hex _ ht x y).imp fun _ h => h.1
 refine ⟨hm, ?_⟩
 intro t ht x y z a b c hz hc
 obtain ⟨z',hz',gz⟩:=hex t ht x y
 obtain ⟨c',hc',gc⟩:=hex t ht a b
 obtain rfl:=(flux_ul l o H).unique hm hz hz'
 obtain rfl:=(flux_ul l o H).unique hm hc hc'
 exact le_of_tendsto_of_tendsto' (gz.dist_lim gc)
  (((x.rep.dist_lim a.rep).const_mul _).add ((y.rep.dist_lim b.rep).const_mul _))
  (fun _ => dist_mix_mix_le ht ..)
end Rigidity
end CurveBSD.BSD.CAT
end
section
open CurveBSD Filter
namespace CurveBSD.BSD.CAT
open CurveBSD
namespace Rigidity
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Busemann X]
abbrev Plane:=ℝ×ℝ
def QAffine (f:Plane → X):Prop:=
 ∀ {t:ℝ},t∈Icc 0 1 → ∀ {a b},0≤a → 0≤b →
  f ((1-t)•a+t•b)=mix t (f a) (f b)
private lemma convex {t:ℝ} (ht:t∈Icc 0 1) {a b:Plane}
  (ha:0≤a) (hb:0≤b):
  0≤(1-t)•a+t•b:= add_nonneg (smul_nonneg (in_flip ht).1 ha) (smul_nonneg ht.1 hb)

namespace QAffine
variable {f:Plane → X} (hf:QAffine f)
include hf
private lemma transfer {a b c d:Plane}
  (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d) (h:a-b=c-d):
  dist (f a) (f b)≤dist (f c) (f d):=by
 have ht0:Tendsto (fun t:ℝ => t) (𝓝[>] 0) (𝓝 0):=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 have lim (x y:X):Tendsto (fun t => mix t x y) (𝓝[>] 0) (𝓝 x):=by
  nth_rw 2 [← mix_zero x y]
  exact ht0.catMix tendsto_const_nhds tendsto_const_nhds
 apply le_of_tendsto ((lim (f a) (f c)).dist (lim (f b) (f d)))
 filter_upwards [self_mem_nhdsWithin,ht0.eventually (ge_mem_nhds zero_lt_one)] with t ht ht1
 have ht':t∈Icc 0 1:=⟨(show 0<t from ht).le,ht1⟩
 apply (mul_le_mul_iff_right₀ (show 0<t from ht)).mp
 rw [← dist_mix_left ht', ← hf ht' ha hc, ← hf ht' hb hd,
  ← hf ht' (convex ht' ha hc) (convex ht' hb hd)]
 rw [show _•_+t•((1-t)•b+t•d)=(1-t)•a+t•d by
  rw [sub_eq_iff_eq_add.mp h]; module,hf ht' ha hc,hf ht' ha hd]
 exact dist_mix_right_le ht' ..
def p (f:Plane → X) (x:Plane):ℝ:=
 dist (f (x+(-x⊔0))) (f (-x⊔0))
lemma dist_eq {a b:Plane} (ha:0≤a) (hb:0≤b):
  dist (f a) (f b)=p f (a-b):=by
 let z:=(-(a-b)⊔0)
 have hz:0≤(a-b)+z:=neg_le_iff_add_nonneg'.mp le_sup_left
 exact le_antisymm (hf.transfer ha hb hz le_sup_right (by abel))
  (hf.transfer hz le_sup_right ha hb (by abel))
lemma neg (x:Plane):p f (-x)=p f x:=by
 let z:=(-x⊔0)
 have hz:0≤x+z:=neg_le_iff_add_nonneg'.mp le_sup_left
 rw [show -x=z-(x+z) by abel, ← hf.dist_eq le_sup_right hz,dist_comm]
 rfl
private lemma hom_small {t:ℝ} (ht:t∈Icc 0 1) (x:Plane):
  p f (t•x)=t*p f x:=by
 let z:=(-x⊔0)
 have hz:0≤x+z:=neg_le_iff_add_nonneg'.mp le_sup_left
 have hz0:0≤z:=le_sup_right
 rw [show t•x=(1-t)•z+t•(x+z)-z by module,
  ← hf.dist_eq (convex ht hz0 hz) hz0,hf ht hz0 hz,
  dist_comm,dist_mix_left ht,dist_comm]
 rfl
lemma hom {t:ℝ} (ht:0≤t) (x:Plane):
  p f (t•x)=t*p f x:=by
 rcases le_total t 1 with h|h
 · exact hf.hom_small ⟨ht,h⟩ x
 have ht':0<t:=zero_lt_one.trans_le h
 have h':=hf.hom_small (show t⁻¹∈Icc 0 1 from
  ⟨by positivity,inv_le_one_of_one_le₀ h⟩) (t•x)
 rw [smul_smul,inv_mul_cancel₀ ht'.ne',one_smul] at h'
 rw [h',mul_inv_cancel_left₀ ht'.ne']
lemma hom_abs (t:ℝ) (x:Plane):p f (t•x) = |t| * p f x:=by
 rcases le_total 0 t with h|h
 · rw [abs_of_nonneg h,hf.hom h]
 rw [abs_of_nonpos h, ← hf.hom (neg_nonneg.mpr h),neg_smul,hf.neg]
lemma double (x:Plane):p f (x - -x)=2*p f x:=by
 rw [show x - -x=(2:ℝ)•x by module,hf.hom (by norm_num)]
private lemma lift_bracket (u v:Plane) {t M:ℝ}
  (h : ∀ x,t*(2*p f x-p f (x-u)-p f (x-v))≤M):
  t*p f (u+v)≤M:=by
 by_contra! hbad
 let e:=(t*p f (u+v)-M)/4
 have he:0<e:=by unfold e; linarith
 let P:=t*p f (u-v)
 let C:=P^2/(16*e)
 let w (n r:ℝ):=(n/2)•(u+v)+(r/2)•(u-v)
 have bound (n:ℕ) (r:ℝ):
   t*p f (w n r)≤n*M/2+C+(n+r^2)*e:=by
  induction n generalizing r with
  | zero =>
    simp only [Nat.cast_zero,w,zero_div,zero_smul,zero_add,zero_mul,hf.hom_abs,
     abs_div,show |(2:ℝ)|=2 by norm_num]
    have hC:C*(16*e)=P^2:=div_mul_cancel₀ _ (by positivity)
    apply (mul_le_mul_iff_left₀ (show 0<16*e by positivity)).mp
    have hs:=sq_nonneg (P-4*e*|r|)
    rw [sub_sq,mul_pow (4*e),sq_abs] at hs
    unfold P at hC hs; linarith only [hC,hs]
  | succ n ih =>
    rw [Nat.cast_succ]
    have g:=h (w (n+1) r)
    rw [show w (n+1) r-u=w n (r-1) by unfold w; module,
     show w (n+1) r-v=w n (r+1) by unfold w; module] at g
    linarith only [g,ih (r-1),ih (r+1)]
 obtain ⟨n,hn⟩:=exists_nat_gt (C/e)
 have g:=bound n 0
 simp only [w,zero_div,zero_smul,add_zero,hf.hom (show 0≤(n:ℝ)/2 by positivity)] at g
 have hlt:=(div_lt_iff₀ he).mp hn
 unfold e at g hlt
 linarith only [g,hlt]
private lemma dist_shift (x y:Plane):
  ∀ᶠ z in atTop,dist (f (x+z)) (f (y+z))=p f (x-y):=by
 filter_upwards [eventually_ge_atTop (-x),eventually_ge_atTop (-y)] with z hx hy
 rw [hf.dist_eq (neg_le_iff_add_nonneg'.mp hx) (neg_le_iff_add_nonneg'.mp hy), add_sub_add_right_eq_sub]

private lemma wire_shift (u v x:Plane):
  ∀ᶠ z in atTop,
   wire (f (u+z)) (f (-u+z)) (f (v+z)) (f (-v+z)) (f (x+z)) (f (-x+z)) =
    2*(2*p f x-p f (x-u)-p f (x-v)):=by
 filter_upwards [hf.dist_shift x (-x),hf.dist_shift x u,hf.dist_shift x v,
  hf.dist_shift (-x) (-u),hf.dist_shift (-x) (-v)]
  with z h hu hv hu' hv'
 rw [wire,h,hu,hv,hu',hv',hf.double,
  show -x - -u = -(x-u) by abel,show -x - -v = -(x-v) by abel,
  hf.neg,hf.neg]
 ring
lemma parallelogram (g:Flux X) (u v:Plane):
  p f (u+v)^2+p f (u-v)^2≤2*p f u^2+2*p f v^2:=by
 let t:=p f (u+v)
 let s:=p f (u-v)
 let B:=(t^2+s^2)/2+p f u^2+p f v^2
 have aux:t*p f (u+v)≤B-s*p f (u + -v):=by
  apply hf.lift_bracket
  intro x
  rw [le_sub_comm]
  apply hf.lift_bracket
  intro y
  obtain ⟨z,hx,hy,hu,hv⟩:=((hf.wire_shift u v x).and ((hf.wire_shift u (-v) y).and
   ((hf.dist_shift u (-u)).and (hf.dist_shift v (-v))))).exists
  have h:=g (f (u+z)) (f (-u+z)) (f (v+z)) (f (-v+z))
   (f (x+z)) (f (-x+z)) (f (y+z)) (f (-y+z))
   t dist_nonneg s dist_nonneg
  rw [neg_neg] at hy
  rw [hx,hy,hu,hv,hf.double,hf.double] at h
  unfold B
  linarith only [h]
 rw [← sub_eq_add_neg] at aux
 unfold B t s at aux
 linarith only [aux]
lemma cn (g:Flux X) {a b c:Plane} (ha:0≤a) (hb:0≤b) (hc:0≤c):
  dist (f a) (mid (f b) (f c))^2≤(dist (f a) (f b)^2+dist (f a) (f c)^2)/2
   - dist (f b) (f c)^2/4:=by
 have h:=hf.parallelogram g (a-c) (a-b)
 let z:=(1-1/2:ℝ)•b+(1/2:ℝ)•c
 rw [show (a-c)+(a-b)=(a-z) - -(a-z) by unfold z; module,
  show (a-c)-(a-b)=b-c by abel,hf.double] at h
 rw [mid,← hf in_half hb hc,hf.dist_eq ha (convex in_half hb hc),
  hf.dist_eq ha hb,hf.dist_eq ha hc,hf.dist_eq hb hc]
 unfold z at h
 linarith only [h]
end QAffine
structure Sector (α β:ℝ → X) (r s k:ℝ):Prop where
 left:Ray α r
 right:Ray β s
 linear : ∀ t≥0,dist (α t) (β t)=t*k
namespace Sector
variable {α β:ℝ → X} {r s k:ℝ} (h:Sector α β r s k)
def len (a:Plane):ℝ:=a.1+a.2
lemma len_nonneg {a:Plane} (ha:0≤a):0≤len a:= add_nonneg ha.1 ha.2

def f (α β:ℝ → X) (a:Plane):X:=
 mix (a.2/len a) (α (len a)) (β (len a))
include h
omit [Busemann X] in
lemma base:α 0=β 0:=by simpa using h.linear 0 le_rfl
private lemma char {a:Plane} (ha:0≤a) (x:X):
  x=f α β a ↔
   dist (α (len a)) x≤a.2*k∧dist x (β (len a))≤a.1*k:=by
 have ha1:0≤a.1:=ha.1
 have ha2:0≤a.2:=ha.2
 have ha':a.2≤len a:=le_add_of_nonneg_left ha1
 have ht:=in_div ha2 ha'
 have iff:x=f α β a ↔ IsMix (a.2/len a) (α (len a)) (β (len a)) x:=
  ⟨by rintro rfl; exact isMix_mix ht .., fun g => g.eq_mix ht⟩
 have e:a.2/len a*len a=a.2:=by
  by_cases g:len a=0
  · rw [g,mul_zero]; linarith
  · exact div_mul_cancel₀ _ g
 rw [iff,IsMix,h.linear _ (len_nonneg ha), ← mul_assoc, ← mul_assoc,sub_mul,e,
  show 1*len a-a.2=a.1 by unfold len; ring]
omit h in
private lemma affine_ray {v:ℝ → X} {p t u w:ℝ} (hv:Ray v p)
  (ht:t∈Icc 0 1) (hu:0≤u) (hw:0≤w):
  v ((1-t)*u+t*w)=mix t (v u) (v w):=by
 have h0:0≤(1-t)*u+t*w:= add_nonneg (mul_nonneg (in_flip ht).1 hu) (mul_nonneg ht.1 hw)

 apply IsMix.eq_mix _ ht
 rw [IsMix,hv hu h0,hv h0 hw,hv hu hw,
  show u-_=t*(u-w) by ring,show ((1-t)*u+t*w)-w=(1-t)*(u-w) by ring,
  abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (in_flip ht).1,
  mul_assoc,mul_assoc]
 exact ⟨le_rfl,le_rfl⟩
lemma affine:QAffine (f α β):=by
 intro t ht a b ha hb
 symm
 rw [h.char (convex ht ha hb),
  show len ((1-t)•a+t•b)=(1-t)*len a+t*len b by
   simp [len];ring,
  affine_ray h.left ht (len_nonneg ha) (len_nonneg hb),
  affine_ray h.right ht (len_nonneg ha) (len_nonneg hb)]
 obtain ⟨al,ar⟩:=(h.char ha _).mp rfl
 obtain ⟨bl,br⟩:=(h.char hb _).mp rfl
 constructor
 · apply (dist_mix_mix_le ht ..).trans
   apply (add_le_add (mul_le_mul_of_nonneg_left al (in_flip ht).1)
    (mul_le_mul_of_nonneg_left bl ht.1)).trans
   exact le_of_eq (by simp; ring)
 · apply (dist_mix_mix_le ht ..).trans
   apply (add_le_add (mul_le_mul_of_nonneg_left ar (in_flip ht).1)
    (mul_le_mul_of_nonneg_left br ht.1)).trans
   exact le_of_eq (by simp; ring)
lemma axisL {t:ℝ} (ht:0≤t):α t=f α β (t,0):=by
 rw [h.char (a:=(t,0)) ⟨ht,le_rfl⟩]
 simp [len,h.linear _ ht]
lemma axisR {t:ℝ} (ht:0≤t):β t=f α β (0,t):=by
 rw [h.char (a:=(0,t)) ⟨le_rfl,ht⟩]
 simp [len,h.linear _ ht]
lemma step (g:Flux X) {t:ℝ} (ht:0≤t):
  dist (α 1) (β ((1/2)*t))^2≤(r^2+dist (α 1) (β t)^2)/2-(t*s)^2/4:=by
 have he:dist (α 1) (β 0)=r:=by
  rw [← h.base,dist_comm,h.left.dist_one]
 rw [(h.right.radial in_half ht).eq_mix in_half,← h.right.dist_zero ht,← he,
  h.axisL zero_le_one,h.axisR le_rfl,h.axisR ht]
 exact QAffine.cn h.affine g ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,le_rfl⟩ ⟨le_rfl,ht⟩
lemma steps (g:Flux X) (n:ℕ):
  dist (α 1) (β ((1/2)^n))^2 ≤
   r^2+((1/2)^n*s)^2+(1/2)^n*(k^2-r^2-s^2):=by
 induction n with
 | zero =>
   rw [pow_zero,h.linear 1 zero_le_one]
   exact le_of_eq (by ring)
 | succ n ih =>
   rw [pow_succ' _ n]
   apply (h.step g (by positivity)).trans
   linarith only [ih]
lemma opposite (g:Flux X)
  {γ:ℝ → X} {m:ℝ} (j:Sector γ β r s m)
  (hopp:dist (α 1) (γ 1)=2*r):
  2*r^2+2*s^2≤k^2+m^2:=by
 have bound (t:ℝ):2*r^2≤dist (α 1) (β t)^2+dist (γ 1) (β t)^2:=by
  have hle:=pow_le_pow_left₀ dist_nonneg (dist_triangle (α 1) (β t) (γ 1)) 2
  rw [hopp,dist_comm (β t)] at hle
  linarith only [hle,sq_nonneg (dist (α 1) (β t)-dist (γ 1) (β t))]
 have hl:Tendsto (fun n:ℕ => k^2+m^2+2*(1/2)^n*s^2) atTop (𝓝 (k^2+m^2)):=by
  have h0:Tendsto (fun n:ℕ => ((1:ℝ)/2)^n) atTop (𝓝 0):=
   tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ((h0.const_mul 2).mul_const (s^2)).const_add (k^2+m^2)
 apply ge_of_tendsto' hl
 intro n
 apply (mul_le_mul_iff_right₀ (show 0<((1:ℝ)/2)^n by positivity)).mp
 linarith only [h.steps g n,j.steps g n,bound ((1/2)^n)]
end Sector
end Rigidity
end CurveBSD.BSD.CAT
end
section
open Filter
namespace CurveBSD.BSD.CAT
open Set Filter Filter Topology
namespace Rigidity
variable {X:Type*} [MetricSpace X] [Busemann X] (o:X) {s t:ℝ}
def l:Ultrafilter ℝ:=Ultrafilter.of atTop
lemma sub:(l:Filter ℝ)≤atTop:=Ultrafilter.of_le _
abbrev Micro (o:X):=UL l (fun r => Zoom.zoom r o)
def microPoint (x:X) (t:ℝ):Micro o:=
 UL.mk _ _ (fun r => Zoom.zoom r (mix (t/r) o x))
lemma rep (x:X) (ht:0≤t):
  (microPoint o x t).Rep (fun r => Zoom.zoom r (mix (t/r) o x)):=by
 apply UL.Bd.rep
 refine ⟨t*dist o x,sub ?_⟩
 filter_upwards [eventually_gt_atTop t] with r hr
 have hr':=ht.trans_lt hr
 rw [dist_comm,Zoom.dist_zoom hr',dist_mix_left (in_div ht hr.le),
  ← mul_assoc,mul_div_cancel₀ _ hr'.ne']
lemma ray (x:X):Ray (microPoint o x) (dist o x):=by
 intro s t hs ht
 apply tendsto_nhds_unique_of_eventuallyEq
  ((rep o x hs).dist_lim (rep o x ht)) tendsto_const_nhds
 apply sub
 filter_upwards [eventually_ge_atTop s,eventually_ge_atTop t,eventually_gt_atTop (0:ℝ)]
  with r h1 h2 hr
 rw [Zoom.dist_zoom hr,dist_mix_mix (in_div hs h1) (in_div ht h2),
  ← sub_div,abs_div,abs_of_pos hr, ← mul_assoc,mul_div_cancel₀ _ hr.ne']
def len (x y:X) (t:ℝ):ℝ:=dist (microPoint o x t) (microPoint o y t)
lemma len_dom (x y:X) (ht:0≤t) (hs:s∈Icc 0 1):
  s*len o x y t≤t*dist (mix s o x) (mix s o y):=by
 rcases hs.1.eq_or_lt with h|h
 · subst s; simp
 apply le_of_tendsto (((rep o x ht).dist_lim (rep o y ht)).const_mul s)
 apply sub
 filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (t/s)] with r hr h1
 rw [Zoom.dist_zoom hr]
 have hm:=in_div (div_nonneg ht hr.le) ((div_le_iff₀ hr).mpr ((div_le_iff₀' h).mp h1))
 have g:=dist_mix_right_le hm o (mix s o x) (mix s o y)
 rw [mix_comp hm hs,mix_comp hm hs,div_mul_cancel₀ _ h.ne'] at g
 apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g hr.le) h.le).trans
 exact le_of_eq (by field_simp)
lemma len_le (x y:X):len o x y 1≤dist x y:=by
 simpa using len_dom o x y zero_le_one ⟨zero_le_one,le_rfl⟩
theorem len_scale (x y : X) (ht : 0 ≤ t) (hs : 0 ≤ s) :
  s*len o x y t≤t*len o x y s:=by
 apply ge_of_tendsto (((rep o x hs).dist_lim (rep o y hs)).const_mul t)
 apply sub
 filter_upwards [eventually_gt_atTop s] with r h
 have hr:=hs.trans_lt h
 have g:=mul_le_mul_of_nonneg_left (len_dom o x y ht (in_div hs h.le)) hr.le
 rw [← mul_assoc,mul_div_cancel₀ _ hr.ne'] at g
 rw [Zoom.dist_zoom hr,mul_left_comm t]
 exact g
lemma sector (x y:X):
  Sector (microPoint o x) (microPoint o y) (dist o x) (dist o y) (len o x y 1):=
 ⟨ray o x,ray o y,fun t ht => by
  simpa [len] using le_antisymm (len_scale o x y ht zero_le_one)
   (len_scale o x y zero_le_one ht)⟩
lemma len_opposite (x y:X) (h:dist x o+dist o y=dist x y):
  len o x y 1=dist x y:=by
 refine (len_le ..).antisymm ?_
 apply ge_of_tendsto ((rep o x zero_le_one).dist_lim (rep o y zero_le_one))
 apply sub
 filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
 have hr':=zero_lt_one.trans_le hr
 rw [Zoom.dist_zoom hr', ← div_le_iff₀' hr']
 have hm:=in_div zero_le_one hr
 have g:=dist_triangle4 x (mix (1/r) o x) (mix (1/r) o y) y
 rw [dist_comm x (mix ..),dist_mix_right hm,dist_mix_right hm,
  dist_comm o x,← h] at g
 rw [← h]
 simp only [div_eq_mul_inv] at g ⊢
 linarith only [g]
lemma Flux.cat0 (F:Flux X):CAT0 X:=by
 apply CAT0.of_mid' (hasMix X)
 intro x y o hm z
 have:Busemann (Micro o):=busemann_ul _ _ (fun _ => F.zoom _)
 have f:Flux (Micro o):=flux_ul _ _ (fun _ => F.zoom _)
 have he:dist o x=dist o y:=by rw [dist_comm,hm.left,hm.right]; ring
 have opp:len o x y 1=2*dist o x:=by
  rw [len_opposite,dist_comm o x,hm.left]
  · ring
  · rw [hm.left,hm.right]; ring
 have sy:=sector o y z
 rw [← he] at sy
 have g:=(sector o x z).opposite f sy opp
 rw [dist_comm o x,hm.left] at g
 rw [dist_comm z o,dist_comm z x,dist_comm z y]
 have gl (a):len o a z 1^2≤dist a z^2:=
  pow_le_pow_left₀ dist_nonneg (len_le o a z) 2
 linarith only [g,gl x,gl y]
end Rigidity
lemma CrossingIneq.cat0_core {X:Type*} [MetricSpace X] [Busemann X]
  (h:CrossingIneq X):CAT0 X:=Rigidity.Flux.cat0 (Rigidity.flux h)
end CurveBSD.BSD.CAT
end
namespace CurveBSD.BSD.CAT
lemma CrossingIneq.cat0 {X:Type*} [MetricSpace X] [Busemann X]
  (h:CrossingIneq X):CAT0 X:=by
 exact h.cat0_core
end CurveBSD.BSD.CAT
section
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
open Set Filter Filter Topology CAT
variable [Field K]
namespace ClassTF
variable (C:ClassTF K)
private lemma seq_dense [PseudoMetricSpace Q] {f:P → Q} (h:DenseRange f) (x:Q):
  ∃ u:ℕ → P,Tendsto (fun n => f (u n)) atTop (𝓝 x):=by
 obtain ⟨v,hv,e⟩:=mem_closure_iff_seq_limit.mp (h x)
 choose u hu using hv
 exact ⟨u,by simpa only [hu]⟩
lemma extend_dense [PseudoMetricSpace Q] {F:TF P K} (hF:C F)
  (f:P → Q) (hf:DenseRange f) (hd : ∀ x y,F.dist x y=dist (f x) (f y)):
  ∃ G:TF Q K,C G∧G.Realizes∧G.pull f=F:=by
 choose u hu using seq_dense hf
 let b (n:ℕ):=F.pull (fun x => u x n)
 let U:Ultrafilter ℕ:=Ultrafilter.of atTop
 have hbd (x y):Tendsto (fun n => (b n).dist x y) ↑U (𝓝 (dist x y)):=by
  simp only [b,TF.pull_dist,hd]
  exact ((hu x).dist (hu y)).mono_left (Ultrafilter.of_le _)
 obtain ⟨G,hG⟩:=TF.ultralimit U b
  (fun x => ⟨F.logVal x,Eventually.of_forall fun _ => le_rfl⟩)
  (fun x y => by
   obtain ⟨B,hB⟩:=exists_gt (dist x y)
   exact ⟨B,(hbd x y).eventually (ge_mem_nhds hB)⟩)
 refine ⟨G,(C.closed Q).mem_of_tendsto hG (Eventually.of_forall fun n => C.pull hF _),
  fun x y => tendsto_nhds_unique (((TF.continuous_dist x y).tendsto _).comp hG) (hbd x y),
  tendsto_nhds_unique (((TF.continuous_pull f).tendsto _).comp hG) ?_⟩
 have ha (p):Tendsto (fun n => F.dist (u (f p) n) (id p)) ↑U (𝓝 0):=by
  simp only [hd]
  exact (tendsto_iff_dist_tendsto_zero.mp (hu (f p))).mono_left (Ultrafilter.of_le _)
 simpa only [Function.comp_def,b,TF.pull_pull,TF.pull_id] using TF.tendsto_pull tendsto_const_nhds ha
end ClassTF
section
variable [MetricSpace Q] {F:TF Q K}
lemma TF.Realizes.cat0 (hF:F.Realizes) (hm:HasMix Q):CAT0 Q:=by
 have:=hF.busemann hm
 exact CrossingIneq.cat0 hF.crossing
lemma TF.Realizes.cat0_mid (hF:F.Realizes) [CompleteSpace Q] (hm:HasMid Q):
  CAT0 Q:=
 hF.cat0 hm.hasMix
lemma TF.Realizes.hasMid_of_dense (hF:F.Realizes) [CompleteSpace Q]
  (f:P → Q) (hf:DenseRange f)
  (h : ∀ x y, ∃ z,IsMix (1/2) (f x) (f y) z):HasMid Q:=by
 intro x y
 obtain ⟨a,ha⟩:=ClassTF.seq_dense hf x
 obtain ⟨b,hb⟩:=ClassTF.seq_dense hf y
 choose z hz using fun n => h (a n) (b n)
 have hc:CauchySeq z:=by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨A,hA⟩:=Metric.cauchySeq_iff.mp ha.cauchySeq ε hε
  obtain ⟨B,hB⟩:=Metric.cauchySeq_iff.mp hb.cauchySeq ε hε
  refine ⟨max A B,fun m hm n hn => ?_⟩
  have e:=F.dist_convex in_half ((hF.between_iff ..).mpr (hz m))
   ((hF.between_iff ..).mpr (hz n))
  unfold Realizes at hF
  simp only [hF] at e
  linarith only [e,hA m (by omega) n (by omega),hB m (by omega) n (by omega)]
 obtain ⟨c,hc⟩:=cauchySeq_tendsto_of_complete hc
 exact ⟨c,
  le_of_tendsto_of_tendsto' (ha.dist hc) ((ha.dist hb).const_mul _) (fun n => (hz n).1),
  le_of_tendsto_of_tendsto' (hc.dist hb) ((ha.dist hb).const_mul _) (fun n => (hz n).2)⟩
end
namespace ClassTF
open UniformSpace
lemma complete (C:ClassTF K) {F:TF P K} (hF:C F):
  ∃ (X:Type) (_:MetricSpace X) (_:CompleteSpace X)
   (G:TF X K) (f:P → X),C G∧G.Realizes∧G.pull f=F∧DenseRange f:=by
 let:=F.pseudoMetricSpace
 obtain ⟨G,hG,r,e⟩:=C.extend_dense hF ((↑):P → Completion P)
  Completion.denseRange_coe (fun x y => (Completion.dist_eq x y).symm)
 exact ⟨_,inferInstance,inferInstance,G,_,hG,r,e,Completion.denseRange_coe⟩
namespace Midpoint
lemma extend {C:ClassTF K} (hmid:C.Midpoint) {F:TF P K} (hF:C F):
  ∃ (X:Type) (_:MetricSpace X) (_:CompleteSpace X) (_:CAT0 X)
   (G:TF X K) (f:P → X),C G∧G.Realizes∧G.pull f=F:=by
 obtain ⟨H,hH,e,m⟩:=hmid.tree hF
 obtain ⟨X,_,_,G,f,hG,r,rfl,d⟩:=C.complete hH
 refine ⟨X,inferInstance,inferInstance,?_,G,_,hG,r,(G.pull_pull _ _).symm.trans e⟩
 apply r.cat0_mid
 exact r.hasMid_of_dense f d fun x y =>
  ⟨_,(r.between_iff ..).mp ((G.pull_between ..).mp (m x y))⟩
end Midpoint
end ClassTF
end CurveBSD.BSD.Flat
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
class TranslationHaar {G:Type} [TopologicalSpace G] [MeasurableSpace G]
  (L:G → G → G) (μ:Measure G):Prop where
 finite:IsFiniteMeasureOnCompacts μ
 positive:μ.IsOpenPosMeasure
 invariant (g:G):open scoped Classical in
  (if h:AEMeasurable (L g) μ then Measure.mapₗ (h.mk (L g)) μ else 0)=μ
namespace TranslationHaar
variable {G:Type} [TopologicalSpace G] [MeasurableSpace G] {L:G → G → G} {μ:Measure G}
lemma map_eq (h:TranslationHaar L μ) (g:G):μ.map (L g)=μ:=by
 have e:=h.invariant g
 by_cases hm:AEMeasurable (L g) μ
 · simpa only [dite_eq_left hm,Measure.mapₗ_mk_apply_of_aemeasurable hm] using e
 · rw [dite_eq_right hm] at e
   rw [← e,Measure.map_zero]
lemma of_measurable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  (hm : ∀ g,Measurable (L g)) (hi : ∀ g,μ.map (L g)=μ):TranslationHaar L μ where
 finite:=inferInstance
 positive:=inferInstance
 invariant g:=by
  have h:AEMeasurable (L g) μ:=(hm g).aemeasurable
  rw [dite_eq_left h,Measure.mapₗ_mk_apply_of_aemeasurable h,hi]
end TranslationHaar
variable {C:Type} [CommGroup C] [TopologicalSpace C] [MeasurableSpace C]
structure Theta (μ:Measure C) where
 L:C → ℝ
 A:ℝ
 χ:C →* ℂ
 f:C → ℂ
 δ:ℂ
 b:C
 ε:ℂ
 L_mul : ∀ x y,L (x*y)=L x+L y
 cont:Continuous L
 surj:Function.Surjective L
 centered:L b = -2*A
 order : ∃ n:ℕ,0<n ∧ ∀ x,χ x^n=1
 trivial:χ=1 → δ=1
 positivity:δ≠0 → δ=1 ∧ ∀ x, ∃ a:ℝ,0≤a∧f x=χ x*(a:ℂ)
 inv : ∀ x,f x+χ x*δ =
  ε*Complex.exp (-((A+L x:ℝ):ℂ))*conj (f (b/x)+χ (b/x)*δ)
 int : ∀ s:ℂ,1<s.re →
  Integrable (fun x => Complex.exp (s*((A+L x:ℝ):ℂ))*f x) μ
 nonzero:(∫ x,Complex.exp (2*((A+L x:ℝ):ℂ))*f x ∂μ)≠0
namespace Theta
variable {μ:Measure C} (T:Theta μ)
def P (x:C):=T.A+T.L x
def term (s:ℂ) (x:C):=Complex.exp (s*T.P x)*T.f x
def value (s:ℂ) := ∫ x,T.term s x ∂μ
private lemma norm_χ (x:C) : ‖T.χ x‖ = 1:=by
 obtain ⟨n,hn,h⟩:=T.order
 apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne' |>.mp
 rw [← norm_pow,h,norm_one,one_pow]
private lemma P_invert (x:C):T.P (T.b/x) = -T.P x:=by
 have:=T.L_mul (T.b/x) x
 rw [div_mul_cancel,T.centered] at this
 unfold P; linarith
private lemma positive_extra (h:T.δ≠0) (x:C):
  ∃ r:ℝ,1≤r∧T.f x+T.χ x*T.δ=T.χ x*(r:ℂ):=by
 obtain ⟨a,ha,he⟩:=(T.positivity h).2 x
 exact ⟨a+1,by linarith,by simp [he,(T.positivity h).1,mul_add]⟩
lemma norm_ε : ‖T.ε‖ = 1:=by
 obtain ⟨x,hx⟩ : ∃ x,T.f x+T.χ x*T.δ≠0:=by
  by_cases h:T.δ=0
  · by_contra! j
    simp only [h,mul_zero,add_zero] at j
    exact T.nonzero (by simp [j])
  · obtain ⟨r,hr,e⟩:=T.positive_extra h 1
    exact ⟨1,by rw [e,map_one,one_mul]; exact_mod_cast (show (0:ℝ)<r from lt_of_lt_of_le zero_lt_one hr).ne'⟩
 have n (x) : ‖T.f x+T.χ x*T.δ‖ =
   ‖T.ε‖ * Real.exp (-T.P x) * ‖T.f (T.b/x)+T.χ (T.b/x)*T.δ‖ := by
  rw [T.inv,norm_mul,norm_mul,Complex.norm_exp,Complex.neg_re,
   Complex.ofReal_re,RCLike.norm_conj]
  rfl
 have e:=n x
 rw [n (T.b/x),T.P_invert,div_div_cancel,neg_neg,Real.exp_neg] at e
 field_simp at e
 nlinarith [norm_nonneg T.ε]
private lemma positive_triv (h:T.χ=1) (x:C):
  ∃ r:ℝ,1≤r∧T.f x+T.χ x*T.δ=(r:ℂ):=by
 have d:T.δ≠0:=by rw [T.trivial h]; exact one_ne_zero
 simpa [h] using T.positive_extra d x
lemma ε_triv (h:T.χ=1):T.ε=1:=by
 obtain ⟨x,hx⟩:=T.surj (-T.A)
 obtain ⟨r,hr,e⟩:=T.positive_triv h x
 obtain ⟨q,hq,j⟩:=T.positive_triv h (T.b/x)
 rw [T.inv,j,hx] at e
 simp at e
 have v:=congrArg norm e
 rw [norm_mul,T.norm_ε,one_mul,Complex.norm_real,Complex.norm_real,
  Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by linarith)] at v
 subst q
 have nz:(r:ℂ)≠0:=by exact_mod_cast (show (0:ℝ)<r by linarith).ne'
 exact mul_right_cancel₀ nz (e.trans (one_mul _).symm)
private lemma P_cont:Continuous T.P:=continuous_const.add T.cont
private lemma norm_term (s:ℂ) (x:C):
  ‖T.term s x‖ = Real.exp (s.re*T.P x) * ‖T.f x‖ := by simp [term,Complex.norm_exp]
private lemma norm_f_low (h:T.χ=1) (x:C) (hx:T.P x ≤ -1):1 ≤ ‖T.f x‖ := by
 have e:=congrArg norm (T.inv x)
 obtain ⟨r,hr,j⟩:=T.positive_triv h (T.b/x)
 rw [j,norm_mul,norm_mul,T.norm_ε,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,
  RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (by linarith),one_mul] at e
 have l:2≤Real.exp (-(T.P x)):=
  (Real.add_one_le_exp _).trans' (by linarith)
 have k:2 ≤ ‖T.f x‖ + ‖T.χ x*T.δ‖ :=
  ((l.trans (le_mul_of_one_le_right (Real.exp_pos _).le hr)).trans_eq e.symm).trans (norm_add_le ..)
 rw [T.trivial h,mul_one,T.norm_χ] at k
 linarith
private lemma int_term {s:ℂ} (h:1<s.re):Integrable (T.term s) μ:=T.int _ h
private lemma low_finite (h:T.χ=1):μ (T.P ⁻¹' Set.Icc (-2) (-1)) < ∞ := by
 refine (measure_mono ?_).trans_lt
  ((T.int_term (s:=2) (by norm_num)).norm.measure_ge_lt_top (Real.exp_pos (-4)))
 rintro x ⟨hx,kx⟩
 rw [Set.mem_ofPred_eq,norm_term]
 refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le (T.norm_f_low h x kx))
 rw [Real.exp_le_exp]; norm_num; linarith
private lemma P_mul (x y):T.P (x*y)=T.L x+T.P y:=by
 rw [P,P,T.L_mul]
 ring
variable [BorelSpace C]
section
variable [IsTopologicalGroup C] [μ.IsHaarMeasure]
omit [BorelSpace C] [IsTopologicalGroup C] [μ.IsHaarMeasure] in
private lemma low_pos [TranslationHaar (· * ·) μ]:
  0<μ (T.P ⁻¹' Set.Ioo (-2) (-1)):=by
 have:=TranslationHaar.positive (L:=(· * ·)) (μ:=μ)
 obtain ⟨x,h⟩:=T.surj (-T.A-1.5)
 exact (isOpen_Ioo.preimage T.P_cont).measure_pos μ
  ⟨x,show T.P x∈Set.Ioo (-2) (-1) by rw [P,h]; constructor <;> linarith⟩
local instance:TranslationHaar (· * ·) μ:=
 TranslationHaar.of_measurable (fun g ↦ measurable_const_mul g) (map_mul_left_eq_self μ)
lemma compact_kernel [T2Space C] [SecondCountableTopology C] [LocallyCompactSpace C]
  (h:T.χ=1):IsCompact {x | T.L x=0}:=by
 let s:=T.P ⁻¹' Set.Ioo (-2) (-1)
 have m:μ s/2<μ s:=ENNReal.half_lt_self T.low_pos.ne'
  ((measure_mono (Set.preimage_mono Set.Ioo_subset_Icc_self)).trans_lt (T.low_finite h)).ne
 obtain ⟨K,hs,hk,hμ⟩:=(isOpen_Ioo.preimage T.P_cont).exists_lt_isCompact m
 refine ((hk.prod hk).image (continuous_div')).of_isClosed_subset
  (isClosed_eq T.cont continuous_const) fun x (hx:T.L x=0) => ?_
 have : ¬ Disjoint ((fun y => x*y) ⁻¹' K) K:=by
  intro hd
  have e:((fun y => x*y) ⁻¹' K)∪K⊆s:=by
   refine Set.union_subset ?_ hs
   intro y hy
   have:T.P (x*y)∈Set.Ioo (-2) (-1):=hs hy
   rw [T.P_mul,hx,zero_add] at this
   exact this
  have j:=measure_mono (μ:=μ) e
  rw [measure_union hd hk.measurableSet,measure_preimage_mul] at j
  exact (ENNReal.add_lt_add hμ hμ).not_ge (by rwa [ENNReal.add_halves])
 obtain ⟨y,ha,hb⟩:=Set.not_disjoint_iff.mp this
 exact ⟨(x*y,y),⟨ha,hb⟩,mul_div_cancel_right _ _⟩
private lemma map_P (h:T.χ=1) : ∃ c:ℝ≥0,μ.map T.P=c•volume∧0<c:=by
 have m:=T.P_cont.measurable
 have:(μ.map T.P).IsAddLeftInvariant:=by
  constructor; intro r
  obtain ⟨x,hx⟩:=T.surj r
  subst r
  rw [Measure.map_map (by fun_prop) m,
   show (T.L x + ·)∘T.P=T.P∘(x * ·) from funext fun y => (T.P_mul x y).symm,
   ← Measure.map_map m (by fun_prop),measurePreserving_mul_left μ x |>.map_eq]
 have:(μ.map T.P).IsAddHaarMeasure:=by
  refine Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _
   (Set.Icc (-2) (-1)) isCompact_Icc (by simp) ?_ ?_ <;>
    rw [Measure.map_apply m measurableSet_Icc]
  · exact (T.low_pos.trans_le (measure_mono (Set.preimage_mono Set.Ioo_subset_Icc_self))).ne'
  · exact (T.low_finite h).ne
 exact ⟨_,Measure.isAddLeftInvariant_eq_smul_of_regular ..,
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ..⟩
end
private def cut (r:ℝ):ℂ:=if r<0 then 0 else if 0<r then 1 else 1/2
private lemma cut_meas:Measurable cut:=
 Measurable.ite measurableSet_Iio measurable_const
  (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
private lemma cut_neg (r:ℝ):conj (cut (-r))=1-cut r:=by
 unfold cut
 split_ifs <;> first | linarith | norm_num [map_ofNat]
private def high (s:ℂ) (x:C):=T.term s x*cut (T.P x)
def upper (s:ℂ) := ∫ x,T.high s x ∂μ
omit [BorelSpace C] in
private lemma high_bound (s:ℂ) (r:ℝ) (hr:s.re+1≤r) (x:C):
    ‖T.high s x‖ ≤ ‖T.term r x‖ ∧
    ‖(T.P x:ℂ)*T.high s x‖ ≤ ‖T.term r x‖ := by
  by_cases h:T.P x<0
  · simp [high,cut,h]
  replace h:=not_lt.mp h
  have lead:Real.exp (T.P x) * ‖T.high s x‖ ≤ ‖T.term r x‖ := by
    calc _≤Real.exp (T.P x) * ‖T.term s x‖ := by
          gcongr
          rw [high,norm_mul]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          unfold cut; split_ifs <;> norm_num
         _≤_:=by
          rw [norm_term,norm_term,Complex.ofReal_re,← mul_assoc,← Real.exp_add]
          gcongr
          nlinarith
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h]
  exact ⟨(le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp h)).trans lead,
    (mul_le_mul_of_nonneg_right (show T.P x≤Real.exp (T.P x) by linarith [Real.add_one_le_exp (T.P x)]) (norm_nonneg _)).trans lead⟩
private lemma int_high (s:ℂ):Integrable (T.high s) μ:=by
 let r:=max (s.re+1) 2
 have i:=T.int_term (s:=r) (by rw [Complex.ofReal_re]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _))
 refine i.mono ?_ (.of_forall fun x => (T.high_bound _ _ (le_max_left _ _) x).1)
 have eq:T.high s=fun x =>
   Complex.exp ((s-r)*T.P x)*T.term r x*cut (T.P x):=by
  ext x
  rw [high,term,term, ← mul_assoc _ _ (T.f x), ← Complex.exp_add,
   sub_mul,sub_add_cancel]
 rw [eq]
 exact (((continuous_const.mul (Complex.continuous_ofReal.comp T.P_cont)).cexp).aestronglyMeasurable.mul
  i.aestronglyMeasurable).mul (cut_meas.comp T.P_cont.measurable).aestronglyMeasurable
lemma diff_upper:Differentiable ℂ T.upper:=by
 intro s
 obtain ⟨r,hr⟩:=exists_gt (max (s.re+1) 1)
 have b:=T.int_term (s:=r) (by rw [Complex.ofReal_re]; exact lt_of_le_of_lt (le_max_right _ _) hr)
 have n:{z:ℂ | z.re+1<r}∈𝓝 s:=(Complex.continuous_re.add continuous_const).continuousAt
  (gt_mem_nhds (lt_of_le_of_lt (le_max_left _ _) hr))
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=T.high)
  (F':=fun z x => T.P x*T.high z x) n
  (.of_forall fun z => (T.int_high z).aestronglyMeasurable)
  (T.int_high s)
  ((Complex.continuous_ofReal.comp T.P_cont).aestronglyMeasurable.mul (T.int_high s).aestronglyMeasurable)
  (.of_forall fun x z hz => (T.high_bound z r (le_of_lt hz) x).2) b.norm
  (.of_forall fun x z _ => ?_)).2.differentiableAt
 unfold high term
 convert! ((((hasDerivAt_id' z).mul_const _).cexp.mul_const _).mul_const _) using 1
 ring
omit [BorelSpace C] in
lemma bound_upper (a:ℝ) : ∃ K, ∀ s:ℂ,s.re≤a → ‖T.upper s‖ ≤ K:=by
 obtain ⟨r,hr⟩:=exists_gt (max (a+1) 1)
 have b:=T.int_term (s:=r) (by rw [Complex.ofReal_re]; exact lt_of_le_of_lt (le_max_right _ _) hr)
 refine ⟨_,fun s hs => norm_integral_le_of_norm_le b.norm (.of_forall fun x =>
  (T.high_bound s r ?_ x).1)⟩
 linarith [le_max_left (a+1) 1]
def entire (s:ℂ):=
 T.upper s+T.ε*conj (T.upper (1-conj s))
lemma diff_entire:Differentiable ℂ T.entire:=by
 let g:=fun s => T.upper (1-s)
 have h:Differentiable ℂ g:=
  T.diff_upper.comp ((differentiable_const _).sub differentiable_id)
 intro s
 have j:=(h (conj s)).conj_conj
 rw [starRingEnd_self_apply] at j
 exact (T.diff_upper s).add (j.const_mul _)
omit [BorelSpace C] in
lemma bound_entire : ∃ K, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖T.entire s‖ ≤ K := by
 obtain ⟨K,b⟩:=T.bound_upper 2
 refine ⟨K+K,fun s h k => (norm_add_le ..).trans (add_le_add (b s k) ?_)⟩
 rw [norm_mul,T.norm_ε,one_mul,RCLike.norm_conj]
 exact b _ (by simp; linarith)
omit [BorelSpace C] in
lemma entire_fe (s:ℂ):T.ε*conj (T.entire (1-conj s))=T.entire s:=by
 unfold entire
 simp only [map_sub,map_one,map_add,map_mul,starRingEnd_self_apply,sub_sub_cancel]
 rw [mul_add, ← mul_assoc _ (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,T.norm_ε]
 simp; ring
private def low (s:ℂ) (r:ℝ):=Complex.exp (s*r)*(1-cut r)
private def residual (s:ℂ) (r:ℝ):=
 T.ε*conj (T.χ T.b*T.δ)*low (s-1) r-T.δ*low s r
omit [BorelSpace C] in
private lemma split (s:ℂ) (x:C):
  T.χ x*T.residual s (T.P x) =
   T.term s x-T.high s x-T.ε*conj (T.high (1-conj s) (T.b/x)):=by
 have e:conj (T.χ (T.b/x))=conj (T.χ T.b)*T.χ x:=by
  have a:T.b/x*x=T.b:=div_mul_cancel ..
  calc
   _=conj (T.χ (T.b/x))*(conj (T.χ x)*T.χ x):=by
    rw [mul_comm _ (T.χ x),Complex.mul_conj,Complex.normSq_eq_norm_sq,T.norm_χ]
    simp
   _=_:=by rw [← mul_assoc, ← map_mul, ← map_mul,a]
 unfold residual low high term
 rw [T.P_invert,Complex.ofReal_neg,map_mul (starRingEnd ℂ) _ (cut _),
  cut_neg,map_mul (starRingEnd ℂ) _ (T.f _), ← Complex.exp_conj,map_mul,map_mul,map_sub,
  map_one,starRingEnd_self_apply,map_neg,Complex.conj_ofReal]
 have p:T.f x =
   T.ε*Complex.exp (-(T.P x:ℂ))*(conj (T.f (T.b/x))+conj (T.χ T.b)*T.χ x*conj T.δ)
    - T.χ x*T.δ:=by
  rw [eq_sub_iff_add_eq,T.inv,map_add,map_mul,e]
  rfl
 rw [p,show (1-s)* -(T.P x:ℂ)=(s-1)*T.P x by ring,
  sub_mul,one_mul,sub_eq_add_neg (s*_),Complex.exp_add]
 ring
section
variable [IsTopologicalGroup C] [LocallyCompactSpace C] [SecondCountableTopology C]
 [T2Space C] [μ.IsHaarMeasure]
private lemma remainder (s:ℂ) (h:1<s.re):
  (∫ x,T.χ x*T.residual s (T.P x) ∂μ)=T.value s-T.entire s:=by
 simp_rw [T.split]
 have i:Integrable (fun x => conj (T.high (1-conj s) (T.b/x))) μ:=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp ((T.int_high _).comp_div_left _)
 rw [integral_sub ((T.int_term h).sub' (T.int_high _)) (i.const_mul _),
  integral_sub (T.int_term h) (T.int_high _),
  integral_const_mul,integral_conj,integral_div_left_eq_self]
 unfold value entire upper
 ring
end
omit [BorelSpace C] in
private lemma separator (h:T.χ≠1) : ∃ x,T.L x=0∧T.χ x≠1:=by
 obtain ⟨n,hn,e⟩:=T.order
 have p (x:C) (m:ℕ):T.L (x^m)=m*T.L x:=by
  induction m with
  | zero =>
    have:=T.L_mul 1 1
    rw [mul_one] at this
    rw [pow_zero,Nat.cast_zero,zero_mul]
    linarith
  | succ m ih => rw [pow_succ,T.L_mul,ih,Nat.cast_succ]; ring
 by_contra! a
 apply h
 ext x
 change T.χ x=1
 obtain ⟨y,l⟩:=T.surj (-T.L x/n)
 have:T.χ (x*y^n)=1:=a _ (by
  rw [T.L_mul,p,l,mul_div_cancel₀ _ (by positivity),add_neg_cancel])
 rwa [map_mul,map_pow,e,mul_one] at this
private lemma int_low (s:ℂ) (h:0<s.re):
  Integrable (low s) volume ∧ ∫ x,low s x=s⁻¹:=by
 have e:(Set.Iic (0:ℝ)).indicator (fun x => Complex.exp (s*x)) =ᵐ[volume] low s:=by
  filter_upwards [show ∀ᵐ x:ℝ ∂volume,x≠0 by simp [ae_iff]] with x hx
  unfold low cut
  rcases lt_or_gt_of_ne hx with h | h
  · simp [Set.indicator,h,h.le]
  · simp [Set.indicator,h,h.not_ge,not_lt.mpr h.le]
 refine ⟨((integrable_indicator_iff measurableSet_Iic).mpr
  (integrableOn_exp_mul_complex_Iic h 0)).congr e, ?_⟩
 rw [← integral_congr_ae e,integral_indicator measurableSet_Iic,integral_exp_mul_complex_Iic h]
 simp
variable [IsTopologicalGroup C] [LocallyCompactSpace C] [SecondCountableTopology C]
 [T2Space C] [μ.IsHaarMeasure]
lemma value_nontrivial (h:T.χ≠1) (s:ℂ) (hs:1<s.re):T.value s=T.entire s:=by
 obtain ⟨x,l,c⟩:=T.separator h
 rw [← sub_eq_zero, ← remainder T s hs]
 let f (y:C):=T.χ y*T.residual s (T.P y)
 have e:(∫ y,f y ∂μ)=T.χ x*(∫ y,f y ∂μ):=by
  rw [← integral_const_mul]
  refine (integral_mul_left_eq_self f x).symm.trans ?_
  simp [f,T.P_mul,l,mul_assoc]
 nth_rw 1 [← one_mul (∫ y,f y ∂μ)] at e
 exact by_contra fun he => c (mul_right_cancel₀ he e.symm)
lemma value_trivial (h:T.χ=1) : ∃ c:ℝ,0<c ∧
  ∀ s:ℂ,1<s.re → T.value s=T.entire s+c/(s*(s-1)):=by
 obtain ⟨c,map,p⟩:=T.map_P h
 refine ⟨c,p,fun s hs => ?_⟩
 rw [add_comm, ← sub_eq_iff_eq_add, ← remainder T s hs]
 have m (z):Measurable (low z):=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.mul
   (measurable_const.sub cut_meas)
 have a:0<(s-1).re:=by simpa
 have b:0<s.re:=by linarith
 simp only [residual,T.trivial h,T.ε_triv h,h,MonoidHom.one_apply,one_mul,map_one]
 rw [← integral_map (f:=fun r => low (s-1) r-low s r) T.P_cont.measurable.aemeasurable
    ((m _).sub (m _)).aestronglyMeasurable,
  map,integral_smul_nnreal_measure,integral_sub (int_low _ a).1 (int_low _ b).1,
  (int_low _ a).2,(int_low _ b).2]
 rw [NNReal.smul_def,Complex.real_smul]
 have:s-1≠0:=fun e => by simp [e] at a
 have:s≠0:=fun e => by simp [e] at b
 field_simp
 ring
end Theta
end CurveBSD.BSD.CFT
end
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter MeasureTheory
private lemma exists_section_aux {A B:Type} [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] [SecondCountableTopology A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  {q:A → B} (h:Function.Surjective q) (o:IsOpenMap q)
  (loc : ∀ x, ∃ U∈𝓝 x,Set.InjOn q U):
  ∃ s,(∀ x,q (s x)=x)∧Measurable s:=by
 classical
 choose U uh ui using loc
 obtain ⟨a,ha⟩:=isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
  (fun _ => isOpen_interior)
  (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (uh x)⟩)
 have cover (b:B) : ∃ n,b∈q '' interior (U (a n)):=by
  obtain ⟨x,rfl⟩:=h b
  obtain ⟨n,hn⟩:=Set.mem_iUnion.mp (ha (Set.mem_univ x))
  exact ⟨n,x,hn,rfl⟩
 let f:=fun b => Nat.find (cover b)
 have fm:Measurable f:=measurable_find cover fun _ => (o _ isOpen_interior).measurableSet
 choose s hs se using fun b => Nat.find_spec (cover b)
 refine ⟨s,se,measurable_of_isOpen fun V v => ?_⟩
 have:s ⁻¹' V = ⋃ n,(f ⁻¹' {n})∩q '' (interior (U (a n))∩V):=by
  ext b
  rw [Set.mem_iUnion]
  refine ⟨fun hb => ⟨_,rfl,s b,⟨hs b,hb⟩,se b⟩, ?_⟩
  rintro ⟨n,e,x,⟨hx,hv⟩,xb⟩
  change f b=n at e
  subst n
  change s b∈V
  exact (ui _ (interior_subset hx) (interior_subset (hs b)) (xb.trans (se b).symm)) ▸ hv
 rw [this]
 exact MeasurableSet.iUnion fun _ => (fm (measurableSet_singleton _)).inter
  (o _ (isOpen_interior.inter v)).measurableSet
variable {A B K:Type}
def Unfold [MeasurableSpace A] [MeasurableSpace B]
  (q:A → B) (act:A → K → A) (μ:Measure A) (ν:Measure B):Prop:=
 ∀ f:A → ℂ,Integrable f μ →
  (∀ᵐ y ∂ν, ∀ x,q x=y → Summable (fun k => ‖f (act x k)‖)) ∧
  ∃ F:B → ℂ,Integrable F ν∧(∀ x,F (q x) = ∑' k,f (act x k)) ∧
   ∫ x,f x ∂μ = ∫ y,F y ∂ν
section
variable [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
 [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
 [SecondCountableTopology B] [LocallyCompactSpace B] [Countable K]
open scoped ENNReal
lemma exists_unfold_add [AddCommGroup A] [IsTopologicalAddGroup A]
  [AddCommGroup B] [IsTopologicalAddGroup B] [AddCommGroup K]
  (ν:Measure B) [ν.IsAddHaarMeasure]
  (i:K →+ A) (q:A →+ B) (hq:IsOpenQuotientMap q)
  (hi:i.range=q.ker) (hd : ∃ U∈𝓝 0, ∀ k,i k∈U → k=0):
  ∃ μ:Measure A,μ.IsAddHaarMeasure∧Unfold q (fun x k => x+i k) μ ν:=by
 obtain ⟨U,hU,d⟩:=hd
 have loc (x:A) : ∃ V∈𝓝 x,Set.InjOn q V:=by
  have hv:(fun z:A×A => z.1-z.2) ⁻¹' U∈𝓝 (x,x):=
   (continuous_fst.sub continuous_snd).continuousAt (by simpa)
  rw [nhds_prod_eq] at hv
  obtain ⟨V,hV,v⟩:=mem_prod_same_iff.mp hv
  refine ⟨V,hV,fun a ha b hb e => ?_⟩
  have:a-b∈i.range:=by rw [hi]; simp [e]
  obtain ⟨k,h⟩:=this
  rw [← sub_eq_zero, ← h,d k (h.symm ▸ show a-b∈U from v (a:=(a,b)) ⟨ha,hb⟩),map_zero]
 obtain ⟨s,p,ms⟩:=exists_section_aux hq.surjective hq.isOpenMap loc
 have qi (k:K):q (i k)=0:=
  show i k∈q.ker by rw [← hi]; exact ⟨k,rfl⟩
 have shift (x y:A) (e:q x=q y):
   ∃ k, ∀ j,x+i j=y+i (k+j):=by
  have:x-y∈i.range:=by rw [hi]; simp [e]
  obtain ⟨k,h⟩:=this
  exact ⟨k,fun j => by rw [map_add,h,← add_assoc,add_sub_cancel]⟩
 let:MeasurableSpace K:=⊤
 have:MeasurableSingletonClass K:=⟨fun _ => trivial⟩
 let r:=fun z:B×K => s z.1+i z.2
 have mr:Measurable r:=
  (ms.comp measurable_fst).add ((measurable_of_countable i).comp measurable_snd)
 let μ:=(ν.prod Measure.count).map r
 have val (V:Set A) (hV:MeasurableSet V):μ V =
   ∫⁻ y, ∑' k,V.indicator (fun _ => (1:ℝ≥0∞)) (s y+i k) ∂ν:=by
  have h:Measurable (V.indicator (1:A → ℝ≥0∞)):=measurable_const.indicator hV
  unfold μ
  rw [← lintegral_indicator_one hV,lintegral_map h mr,lintegral_prod]
  swap; exact (h.comp mr).aemeasurable
  simp only [lintegral_count]
  rfl
 have:μ.IsAddLeftInvariant:=by
  constructor; intro x; ext V hV
  have mx:Measurable (x + ·):=measurable_const.add measurable_id'
  rw [Measure.map_apply mx hV,val _ (mx hV),val _ hV]
  nth_rw 2 [← lintegral_add_left_eq_self _ (q x)]
  congr 1; funext y
  obtain ⟨k,h⟩:=shift (x+s y) (s (q x+y)) (by rw [p,map_add,p])
  rw [← Equiv.tsum_eq (Equiv.addLeft k) (fun j => V.indicator _ (s _+i j))]
  refine tsum_congr fun j => ?_
  rw [← show x+(s y+i j)=s (q x+y)+i ((Equiv.addLeft k) j) by rw [← add_assoc,h]; rfl]
  rfl
 have sheet (V:Set A) (o:IsOpen V) (u:Set.InjOn q V):
   μ V=ν (q '' V):=by
  rw [val V o.measurableSet, ← lintegral_indicator_one (hq.isOpenMap _ o).measurableSet]
  congr 1; funext y
  have l (j):q (s y+i j)=y:=by rw [map_add,p,qi,add_zero]
  by_cases h:y∈q '' V
  · rw [Set.indicator_of_mem h]
    obtain ⟨x,hx,e⟩:=h
    obtain ⟨k,hk⟩:=shift x (s y) (e.trans (p y).symm)
    have a:s y+i k∈V:=by simpa [← show x=_ by simpa using hk 0] using hx
    rw [tsum_eq_single k,Set.indicator_of_mem a]; rfl
    intro j h
    apply Set.indicator_of_notMem
    intro b
    have eq:=add_left_cancel (u b a ((l _).trans (l _).symm))
    apply h
    rw [← sub_eq_zero]
    apply d; simpa [eq] using mem_of_mem_nhds hU
  · rw [Set.indicator_of_notMem h]
    exact (tsum_congr (fun j => Set.indicator_of_notMem (fun hx => h ⟨_,hx,l j⟩) _)).trans
     tsum_zero
 have basis (x:A) {W} (hW:W∈𝓝 x):
   ∃ V∈𝓝 x,V⊆W∧0<μ V∧μ V < ∞ := by
  obtain ⟨L,hL,v⟩:=loc x
  obtain ⟨K,c,k⟩:=exists_compact_mem_nhds (q x)
  obtain ⟨V,sub,o,h⟩:=mem_nhds_iff.mp (inter_mem hW
   (inter_mem hL (hq.continuous.continuousAt k)))
  refine ⟨V,o.mem_nhds h,fun y hy => (sub hy).1, ?_⟩
  rw [sheet V o (v.mono fun y hy => (sub hy).2.1)]
  exact ⟨ν.measure_pos_of_mem_nhds ((hq.isOpenMap V o).mem_nhds ⟨x,h,rfl⟩),
   (measure_mono (Set.image_subset_iff.mpr fun y hy => (sub hy).2.2)).trans_lt c.measure_lt_top⟩
 have:IsLocallyFiniteMeasure μ:=
  ⟨fun x => by obtain ⟨V,hV,_,_,m⟩:=basis x univ_mem; exact ⟨V,hV,m⟩⟩
 have:μ.IsOpenPosMeasure:=by
  constructor
  rintro W o ⟨x,h⟩
  obtain ⟨V,_,s,m,_⟩:=basis x (o.mem_nhds h)
  exact (m.trans_le (measure_mono s)).ne'
 refine ⟨μ,⟨⟩,fun f hf => ?_⟩
 have g:=(show Integrable f ((ν.prod Measure.count).map r) from hf).comp_measurable mr
 let F:=fun y => ∑' k,f (s y+i k)
 have ae:=g.prod_right_ae
 constructor
 · filter_upwards [ae] with y hy x hx
   obtain ⟨k,h⟩:=shift x (s y) (hx.trans (p y).symm)
   exact ((Equiv.addLeft k).summable_iff.mpr (integrable_count_iff.mp hy)).congr
    fun j => by rw [h]; rfl
 have eq:(fun y => ∫ k,f (r (y,k)) ∂Measure.count) =ᵐ[ν] F:=by
  filter_upwards [ae] with y hy
  change ∫ k,f (s y+i k) ∂Measure.count=F y
  rw [integral_countable]
  · simp [F,Measure.real]
  · exact hy
 refine ⟨F,g.integral_prod_left.congr eq,fun x => ?_, ?_⟩
 · obtain ⟨k,h⟩:=shift x (s (q x)) (p _).symm
   exact ((Equiv.addLeft k).tsum_eq _).symm.trans
    (tsum_congr (fun j => congrArg f (h j).symm))
 · unfold μ
   rw [integral_map mr.aemeasurable hf.aestronglyMeasurable,integral_prod (fun x => f (r x)) g]
   exact integral_congr_ae eq
lemma exists_unfold_mul [CommGroup A] [IsTopologicalGroup A]
  [CommGroup B] [IsTopologicalGroup B] [CommGroup K]
  (ν:Measure B) [ν.IsHaarMeasure]
  (i:K →* A) (q:A →* B) (hq:IsOpenQuotientMap q)
  (hi:i.range=q.ker) (hd : ∃ U∈𝓝 1, ∀ k,i k∈U → k=1):
  ∃ μ:Measure A,μ.IsHaarMeasure∧Unfold q (fun x k => x*i k) μ ν:=by
 let _:AddCommGroup A:=inferInstanceAs (AddCommGroup (Additive A))
 let _:AddCommGroup B:=inferInstanceAs (AddCommGroup (Additive B))
 let _:AddCommGroup K:=inferInstanceAs (AddCommGroup (Additive K))
 have:IsTopologicalAddGroup A:=inferInstanceAs (IsTopologicalAddGroup (Additive A))
 have:IsTopologicalAddGroup B:=inferInstanceAs (IsTopologicalAddGroup (Additive B))
 have:ν.IsAddHaarMeasure:={
  map_add_left_eq_self:=Measure.IsMulLeftInvariant.map_mul_left_eq_self }
 let ia:K →+ A:=i.toAdditive
 let qa:A →+ B:=q.toAdditive
 obtain ⟨μ,h,e⟩:=exists_unfold_add ν ia qa hq
  (SetLike.ext fun x => SetLike.ext_iff.mp hi x) hd
 exact ⟨μ,{map_mul_left_eq_self:=Measure.IsAddLeftInvariant.map_add_left_eq_self},e⟩
end
section Inversion
variable [AddCommGroup K] [AddCommGroup B] [TopologicalSpace B]
structure DualTable (K B:Type) [AddCommGroup K] [AddCommGroup B] [TopologicalSpace B] where
 χ:K → C(B,ℂ)
 norm : ∀ k x, ‖χ k x‖ = 1
 right : ∀ k x y,χ k (x+y)=χ k x*χ k y
 left : ∀ k l,χ (k+l)=χ k*χ l
 separates : ∀ x y,x≠y → ∃ k,χ k x≠χ k y
 inj:Function.Injective χ
namespace DualTable
variable (D:DualTable K B)
lemma ne (k:K) (x:B):D.χ k x≠0:=norm_pos_iff.mp (by rw [D.norm]; exact one_pos)
lemma at_zero (k:K):D.χ k 0=1:=by
 apply mul_left_cancel₀ (D.ne k 0)
 rw [← D.right,zero_add,mul_one]
lemma zero:D.χ 0=1:=by
 ext x
 have:=D.left 0 0
 apply mul_left_cancel₀ (D.ne 0 x)
 change (D.χ 0*D.χ 0) x=D.χ 0 x*1
 rw [← this,zero_add,mul_one]
lemma star_χ (k:K):star (D.χ k)=D.χ (-k):=by
 ext x
 apply mul_left_cancel₀ (D.ne k x)
 rw [ContinuousMap.star_apply,Complex.star_def,Complex.mul_conj,
  ← ContinuousMap.mul_apply, ← D.left,add_neg_cancel,zero]
 simp [Complex.normSq_eq_norm_sq,D.norm]
variable [CompactSpace B]
open Algebra in
private lemma dense:Dense (Submodule.span ℂ (Set.range D.χ):Set C(B,ℂ)):=by
 let M:Submonoid C(B,ℂ):={
  carrier:=Set.range D.χ
  one_mem':=⟨0,D.zero⟩
  mul_mem':=by rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩; exact ⟨_,D.left k l⟩ }
 let S:StarSubalgebra ℂ C(B,ℂ):={
  adjoin ℂ (M:Set C(B,ℂ)) with
  star_mem':=by
   change adjoin ℂ (M : Set C(B,ℂ)) ≤ star (adjoin ℂ (M : Set C(B,ℂ)))
   refine adjoin_le ?_
   rintro _ ⟨k,rfl⟩
   exact subset_adjoin ⟨_,(D.star_χ k).symm⟩ }
 have sep:S.SeparatesPoints:=by
  intro x y h
  obtain ⟨k,hk⟩:=D.separates x y h
  exact ⟨_,⟨_,subset_adjoin ⟨k,rfl⟩,rfl⟩,hk⟩
 have e:S.toSubalgebra.toSubmodule=Submodule.span ℂ (Set.range D.χ):=by
  change (adjoin ℂ (M:Set C(B,ℂ))).toSubmodule=_
  rw [adjoin_eq_span,M.closure_eq]
  rfl
 rw [← e]
 intro x
 change x∈S.topologicalClosure
 rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S sep]
 trivial
lemma invert [IsTopologicalAddGroup B] [MeasurableSpace B] [BorelSpace B]
  (ν:Measure B) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
  (F:C(B,ℂ)) (c:K → ℂ)
  (coef : ∀ k,c k = ∫ x,F x*D.χ k x ∂ν) (h:Summable fun k => ‖c k‖):
  F 0 = ∑' k,c k:=by
 have int (f:C(B,ℂ)):Integrable f ν:=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
 let i:C(B,ℂ) →ₗ[ℂ] ℂ:={
  toFun:=fun f => ∫ x,f x ∂ν
  map_add' f g:=integral_add (int f) (int g)
  map_smul' z f:=integral_const_mul z f }
 let j:=i.mkContinuous 1 (fun f => by
  change ‖∫ x,f x ∂ν‖ ≤ _
  simpa using norm_integral_le_of_norm_le_const (μ:=ν)
   (Eventually.of_forall f.norm_coe_le_norm))
 let p (f:C(B,ℂ)):=j.comp (ContinuousLinearMap.mul ℂ _ f)
 have lin (f g):p f g=j (f*g):=rfl
 have sym (f g):p f g=p g f:=by rw [lin,lin,mul_comm]
 have ortho (k:K) (hk:k≠0):j (D.χ k)=0:=by
  by_contra ne
  apply hk; apply D.inj; rw [D.zero]
  ext x
  apply mul_right_cancel₀ ne
  change D.χ k x * ∫ y,D.χ k y ∂ν=1 * ∫ y,D.χ k y ∂ν
  rw [← integral_const_mul,one_mul]
  simp_rw [← D.right]
  exact integral_add_left_eq_self _ _
 let G := ∑' k,c k•D.χ (-k)
 have s:Summable (fun k => c k•D.χ (-k)):=by
  apply h.of_norm_bounded
  intro k
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _)
   (((D.χ _).norm_le zero_le_one).mpr fun _ => (D.norm ..).le)
 have e:p (F-G)=0:=ContinuousLinearMap.ext_on D.dense (by
  rintro _ ⟨k,rfl⟩
  rw [sym,map_sub,zero_apply,sub_eq_zero,sym _ F]
  change p F (D.χ k)=p (D.χ k) (∑' l,c l•D.χ (-l))
  rw [ContinuousLinearMap.map_tsum _ s,tsum_eq_single k]
  · rw [map_smul,lin (D.χ k), ← D.left,add_neg_cancel,D.zero,
     show j 1=1 from by change (∫ _:B,(1:ℂ) ∂ν)=1; simp]
    rw [smul_eq_mul,mul_one]
    exact (coef k).symm
  · intro l h
    rw [map_smul,lin, ← D.left, ← sub_eq_add_neg,ortho _ (sub_ne_zero.mpr (Ne.symm h)),smul_zero])
 let H:=F-G
 have cn:Continuous (fun x => ‖H x‖^2):=by fun_prop
 have en:(fun x => ‖H x‖^2)=0:=by
  rw [← cn.ae_eq_iff_eq ν (g:=0) continuous_const,
   ← integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖H x‖)
    (cn.integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_zero]
  have eh:(∫ x,H x*star (H x) ∂ν)=0:=DFunLike.congr_fun e (star H)
  simpa only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] using eh
 have h0:F 0=G 0:=by simpa [H,sub_eq_zero] using congrFun en 0
 rw [h0]
 change ContinuousMap.evalCLM ℂ 0 (∑' k,c k•D.χ (-k))=_
 rw [ContinuousLinearMap.map_tsum _ s]
 refine tsum_congr fun k => ?_
 change c k•D.χ (-k) 0=_
 rw [D.at_zero,smul_eq_mul,mul_one]
end DualTable
end Inversion
variable [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
 [MeasurableSpace A]
 [AddCommGroup B] [TopologicalSpace B] [MeasurableSpace B]
 {q:A →+ B} {i:K → A}
 {μ:Measure A} {ν:Measure B}
def Majorized (f:A → ℂ) (μ:Measure A):Prop:=
 Continuous f ∧ ∃ g:A → ℂ,Integrable g μ ∧ ∃ U∈𝓝 (0:A),
  ∀ x y:A,x-y∈U → ‖f x‖ ≤ ‖g y‖
lemma Unfold.tsum [ν.IsOpenPosMeasure]
  (h:Unfold q (fun x k => x+i k) μ ν)
  (hq:IsOpenQuotientMap q)
  {f:A → ℂ} (hf:Majorized f μ):
  (∀ x,Summable (fun k => ‖f (x+i k)‖)) ∧
  Continuous (fun x => ∑' k,f (x+i k)):=by
 rw [continuous_iff_continuousAt, ← forall_and]
 intro x
 obtain ⟨cf,g,ig,U,o,dom⟩:=hf
 have hu:(fun z:A×A => z.1-z.2) ⁻¹' U∈𝓝 (x,x):=
  (continuous_fst.sub continuous_snd).continuousAt (by simpa)
 rw [nhds_prod_eq] at hu
 obtain ⟨V,hV,v⟩:=mem_prod_same_iff.mp hu
 have de:=(Measure.dense_of_ae (h g ig).1).preimage hq.isOpenMap
 obtain ⟨y,hy,ey⟩:=mem_closure_iff_nhds.mp (de x) V hV
 have s:Summable (fun k => ‖g (y+i k)‖):=ey y rfl
 have le (k z) (hz:z∈V) : ‖f (z+i k)‖ ≤ ‖g (y+i k)‖ := by
  apply dom
  rw [add_sub_add_right_eq_sub]
  exact v (a:=(z,y)) ⟨hz,hy⟩
 refine ⟨s.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => le k x (mem_of_mem_nhds hV)),
  (continuousOn_tsum (f:=fun k z => f (z+i k)) (fun k => ?_) s le).continuousAt hV⟩
 exact (cf.comp (continuous_id.add continuous_const)).continuousOn
lemma Unfold.poisson [AddCommGroup K]
  [BorelSpace B] [CompactSpace B] [IsTopologicalAddGroup B]
  [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] [BorelSpace A]
  (h:Unfold q (fun x k => x+i k) μ ν)
  (hq:IsOpenQuotientMap q)
  (hi : ∀ k,q (i k)=0)
  (D:DualTable K B)
  {f:A → ℂ} (hf:Majorized f μ)
  (c:K → ℂ) (hs:Summable fun k => ‖c k‖)
  (hc : ∀ k,c k = ∫ x,f x*D.χ k (q x) ∂μ):
  ∑' k,f (i k) = ∑' k,c k:=by
 have int:Integrable f μ:=by
  obtain ⟨cf,g,ig,U,o,dom⟩:=hf
  exact ig.mono cf.aestronglyMeasurable (.of_forall fun x => dom x x (by simpa using mem_of_mem_nhds o))
 obtain ⟨F,_,e,_⟩:=(h f int).2
 have cont:Continuous F:=
  hq.isQuotientMap.continuous_iff.mpr ((h.tsum hq hf).2.congr fun x => (e x).symm)
 rw [← show F 0 = ∑' k,f (i k) by simpa using e 0]
 refine D.invert ν ⟨F,cont⟩ c (fun k => ?_) hs
 let g x:=f x*D.χ k (q x)
 have ig:Integrable g μ:=
  int.mono (hf.1.mul ((D.χ k).continuous.comp hq.continuous)).aestronglyMeasurable
   (.of_forall fun x => by simp [g,D.norm])
 obtain ⟨G,_,eg,l⟩:=(h g ig).2
 refine (hc k).trans (l.trans ?_)
 congr 1
 funext y
 obtain ⟨x,rfl⟩:=hq.surjective y
 change G (q x)=F (q x)*_
 rw [eg,e, ← tsum_mul_right]
 exact tsum_congr fun a => by simp [g,hi]
end CurveBSD.BSD.CFT
end
noncomputable section
namespace CurveBSD.BSD.CFT
abbrev Act (G A:Type*) [Group G] [CommGroup A]:=G →* Monoid.End A
namespace Act
open Function Subgroup
variable {G A B C:Type*} [Group G] [CommGroup A] [CommGroup B] [CommGroup C]
private lemma split_index {H L:Subgroup B} (h:H≤L) (q:B →* C):
  H.relIndex (q.ker⊓L)*(H.map q).relIndex (L.map q)=H.relIndex L:=by
 rw [← relIndex_comap,comap_map_eq,
  ← relIndex_sup_left _ H, ← sup_inf_assoc_of_le _ h,relIndex_inf_mul_relIndex,
  inf_of_le_left le_sup_left]
private def defect (d:B →* B) (K:Subgroup B):=
 (K.map d).relIndex (d.range⊓K)
private lemma count {i:A →* B} {q:B →* C}
  (hi:Injective i) (he:i.range=q.ker) (hq:Surjective q)
  (da ra:A →* A) (d r:B →* B) (dc rc:C →* C)
  (id' : ∀ x,i (da x)=d (i x)) (ir : ∀ x,i (ra x)=r (i x))
  (qd : ∀ x,q (d x)=dc (q x)) (qr : ∀ x,q (r x)=rc (q x))
  (h:r.range≤d.ker):
  ra.range.relIndex da.ker*rc.range.relIndex dc.ker =
   (defect r q.ker*defect d q.ker)*r.range.relIndex d.ker ∧
  defect r q.ker∣ra.range.relIndex da.ker:=by
 have z:da.ker.map i=q.ker⊓d.ker:=by
  have e:da.ker=d.ker.comap i:=by
   ext x
   rw [mem_comap,MonoidHom.mem_ker,MonoidHom.mem_ker, ← id', ← hi.eq_iff,map_one]
  rw [e,map_comap_eq,he]
 have rr:ra.range.map i=q.ker.map r:=by
  rw [← MonoidHom.range_comp, ← he, ← MonoidHom.range_comp,
   show i.comp ra=r.comp i from MonoidHom.ext ir]
 have ha:ra.range.relIndex da.ker =
   defect r q.ker*r.range.relIndex (q.ker⊓d.ker):=by
  rw [← relIndex_map_map_of_injective _ _ hi,rr,z,defect,
   ← relIndex_mul_relIndex _ (r.range⊓q.ker)]
  · rw [← inf_relIndex_right r.range, ← inf_assoc,
     inf_of_le_left (show r.range⊓q.ker≤d.ker from inf_le_left.trans h)]
  · exact le_inf (map_le_range ..) (rr ▸ ((map_le_range ..).trans_eq he))
  · exact le_inf inf_le_right (inf_le_left.trans h)
 have rc':r.range.map q=rc.range:=by
  rw [← MonoidHom.range_comp,show q.comp r=rc.comp q from MonoidHom.ext qr,
   MonoidHom.range_comp,MonoidHom.range_eq_top.mpr hq, ← MonoidHom.range_eq_map]
 have e:dc.ker.comap q=q.ker.comap d:=by
  ext x
  simp only [mem_comap,MonoidHom.mem_ker,qd]
 have hc:(d.ker.map q).relIndex dc.ker=defect d q.ker:=by
  rw [defect, ← map_comap_eq, ← e, ← relIndex_comap,comap_map_eq,sup_comm,
   ← comap_map_eq q,relIndex_comap,map_comap_eq,MonoidHom.range_eq_top.mpr hq,top_inf_eq]
 rw [ha]
 refine ⟨?_,dvd_mul_right ..⟩
 rw [← rc', ← relIndex_mul_relIndex _ _ _ (map_mono h),hc, ← split_index h q]
 · ac_rfl
 · rw [map_le_iff_le_comap,e]
   exact ker_le_comap ..
abbrev Intertwines (a:Act G A) (b:Act G B) (f:A →* B):Prop:=
 ∀ g x,f (a g x)=b g (f x)
variable (a:Act G A) (b:Act G B) (c:Act G C)
lemma one_apply (x):a 1 x=x:=by rw [map_one]; rfl
lemma mul_apply (g h x):a (g*h) x=a g (a h x):=by rw [map_mul]; rfl
def sub (H:Subgroup A) (stable : ∀ g,H≤H.comap (a g)):Act G H where
 toFun g:=((a g).comp H.subtype).codRestrict H (fun x => stable g x.property)
 map_one':=MonoidHom.ext (fun _ => Subtype.ext (a.one_apply _))
 map_mul' _ _:=MonoidHom.ext (fun _ => Subtype.ext (a.mul_apply ..))
def quo (H:Subgroup A) (stable : ∀ g,H≤H.comap (a g)):Act G (A ⧸ H) where
 toFun g:=QuotientGroup.map _ _ (a g) (stable g)
 map_one':=MonoidHom.ext (by
  rintro ⟨x⟩
  exact congrArg (QuotientGroup.mk' H) (a.one_apply x))
 map_mul' g h:=MonoidHom.ext (by
  rintro ⟨x⟩
  exact congrArg (QuotientGroup.mk' H) (a.mul_apply g h x))
def prod:Act G (A×B) where
 toFun g:=MonoidHom.prodMap (a g) (b g)
 map_one':=MonoidHom.ext (fun _ => Prod.ext (a.one_apply _) (b.one_apply _))
 map_mul' _ _:=MonoidHom.ext (fun _ => Prod.ext (a.mul_apply ..) (b.mul_apply ..))
section Average
variable [Fintype G]
def norm:A →* A where
 toFun x := ∏ g,a g x
 map_one':=by simp
 map_mul' _ _:=by simp only [map_mul,Finset.prod_mul_distrib]
lemma norm_apply (x):a.norm x = ∏ g,a g x:=rfl
lemma norm_act (g x):a.norm (a g x)=a.norm x:=by
 simp only [norm_apply, ← mul_apply]
 exact Equiv.prod_comp (Equiv.mulRight g) (fun h => a h x)
lemma act_norm (g x):a g (a.norm x)=a.norm x:=by
 simp only [norm_apply,map_prod, ← mul_apply]
 exact Equiv.prod_comp (Equiv.mulLeft g) (fun h => a h x)
variable {a b} in
lemma map_norm {f:A →* B} (h:a.Intertwines b f) (x):
  f (a.norm x)=b.norm (f x):=by
 simp only [norm_apply,map_prod,h]
end Average
variable [IsCyclic G]
variable (G) in
def gen:G:=IsCyclic.exists_generator.choose
lemma gen_generates (g:G):g∈zpowers (gen G):=IsCyclic.exists_generator.choose_spec g
def diff:A →* A where
 toFun x:=a (gen G) x/x
 map_one':=by simp
 map_mul' _ _:=by rw [map_mul,div_mul_div_comm]
lemma diff_apply (x):a.diff x=a (gen G) x/x:=rfl
variable {a b} in
lemma map_diff {f:A →* B} (h:a.Intertwines b f) (x):
  f (a.diff x)=b.diff (f x):=by rw [diff_apply,map_div,h,diff_apply]
variable [Fintype G]
lemma gen_induction {P:G → Prop} (one:P 1) (step : ∀ g,P g → P (gen G*g)) (g:G):
  P g:=by
 obtain ⟨n,rfl⟩:=mem_powers_iff_mem_zpowers.mpr (gen_generates g)
 change P (gen G^n)
 induction n with
 | zero => rw [pow_zero]; exact one
 | succ n ih => rw [pow_succ']; exact step _ ih
lemma mem_diff_ker {x}:x∈a.diff.ker ↔ ∀ g,a g x=x:=by
 rw [MonoidHom.mem_ker,diff_apply,div_eq_one]
 exact ⟨fun h => gen_induction (one_apply ..) (by intros; rw [mul_apply]; simp_all),
  fun h => h _⟩
lemma mem_diff_range (x:A) : ∀ g,a g x/x∈a.diff.range:=by
 refine gen_induction (by simp) ?_
 intro g h
 rw [mul_apply, ← div_mul_div_cancel _ (a g x)]
 exact mul_mem ⟨a g x,rfl⟩ h
lemma norm_le:a.norm.range≤a.diff.ker:=by
 rintro _ ⟨x,rfl⟩
 exact a.mem_diff_ker.mpr (fun _ => act_norm ..)
lemma diff_le:a.diff.range≤a.norm.ker:=by
 rintro _ ⟨x,rfl⟩
 rw [MonoidHom.mem_ker,diff_apply,map_div,norm_act,div_self']
def h0:=a.norm.range.relIndex a.diff.ker
def h1:=a.diff.range.relIndex a.norm.ker
def h:ℚ:=a.h0/a.h1
lemma h_ne_zero:a.h≠0 ↔ a.h0≠0∧a.h1≠0:=by simp [h]
lemma h_exact (i:A →* B) (q:B →* C)
  (fi:a.Intertwines b i) (fq:b.Intertwines c q)
  (hi:Injective i) (he:i.range=q.ker) (hq:Surjective q)
  (ha:a.h≠0):b.h=a.h*c.h:=by
 obtain ⟨e₀,h₀⟩:=count hi he hq _ _ _ _ _ _
  (map_diff fi) (map_norm fi) (map_diff fq) (map_norm fq) b.norm_le
 obtain ⟨e₁,h₁⟩:=count hi he hq _ _ _ _ _ _
  (map_norm fi) (map_diff fi) (map_norm fq) (map_diff fq) b.diff_le
 obtain ⟨ha₀,ha₁⟩:=a.h_ne_zero.mp ha
 unfold h h0 h1
 rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul,e₀,e₁,mul_comm (defect b.norm _),
  Nat.cast_mul,Nat.cast_mul (defect _ _*_),mul_div_mul_left _ _]
 exact_mod_cast mul_ne_zero (ne_zero_of_dvd_ne_zero ha₁ h₁) (ne_zero_of_dvd_ne_zero ha₀ h₀)
lemma h_finite [Finite A]:a.h=1:=by
 have e:a.h0=a.h1:=by
  apply mul_right_cancel₀ (mul_ne_zero a.diff.ker.index_ne_zero_of_finite a.norm.ker.index_ne_zero_of_finite)
  rw [h0,h1, ← mul_assoc,relIndex_mul_index a.norm_le,
   mul_comm a.diff.ker.index a.norm.ker.index, ← mul_assoc,relIndex_mul_index a.diff_le,
   index_ker,index_ker,index_mul_card,index_mul_card]
 rw [h,e,div_self]
 exact Nat.cast_ne_zero.mpr (show (a.diff.range.subgroupOf a.norm.ker).index≠0 from index_ne_zero_of_finite)
lemma h_of_finiteIndex (i:A →* B) (fi:a.Intertwines b i)
  (hi:Injective i) (hk:i.range.index≠0) (ha:a.h≠0):b.h=a.h:=by
 let c:=b.quo i.range (by
  rintro g _ ⟨x,rfl⟩
  exact ⟨_,fi g x⟩)
 have:=index_ne_zero_iff_finite.mp hk
 rw [h_exact a b c i (QuotientGroup.mk' _) fi (fun _ _ => rfl) hi
  (QuotientGroup.ker_mk' _).symm (QuotientGroup.mk'_surjective _) ha,
  h_finite c,mul_one]
lemma h_prod (ha:a.h≠0):(a.prod b).h=a.h*b.h:=by
 refine h_exact a _ b (MonoidHom.inl _ _) (MonoidHom.snd _ _)
  (fun g _ => Prod.ext rfl (map_one (b g)).symm) (fun _ _ => rfl)
  (fun _ _ e => congrArg Prod.fst e) ?_ Prod.snd_surjective ha
 ext ⟨x,y⟩
 change (∃ z,(z,1)=(x,y)) ↔ y=1
 simp [eq_comm]
variable (G B)
def induced:Act G (G → B) where
 toFun g:={
  toFun:=fun f h => f (g⁻¹*h)
  map_one':=rfl
  map_mul':=fun _ _ => rfl }
 map_one':=MonoidHom.ext (fun f => funext (fun _ => congrArg f (by simp)))
 map_mul' _ _:=MonoidHom.ext (fun f => funext (fun _ => congrArg f (by simp [mul_assoc])))
lemma h_induced:(induced G B).h=1:=by
 classical
 let a:=induced G B
 have nm (f:G → B) (h:G):a.norm f h = ∏ g,f g:=by
  rw [norm_apply,Finset.prod_apply]
  exact Equiv.prod_comp ((Equiv.inv G).trans (Equiv.mulRight h)) f
 have h0:a.h0=1:=relIndex_eq_one.mpr (by
  intro f hf
  refine ⟨Pi.mulSingle 1 (f 1),funext fun h => ?_⟩
  have t:f (h⁻¹*h)=f h:=congrFun (a.mem_diff_ker.mp hf h) h
  rw [nm]
  simpa using t)
 have h1:a.h1=1:=relIndex_eq_one.mpr (by
  intro f hf
  have e : ∏ g,f g=1:=(nm f 1).symm.trans (congrFun hf _)
  let x (g:G):G → B:=Pi.mulSingle 1 (f g)
  have : ∏ g,a g (x g)/x g=f:=by
   funext h
   rw [Finset.prod_apply]
   change ∏ g,x g (g⁻¹*h)/x g h=f h
   rw [Finset.prod_div_distrib]
   simp only [x,Pi.mulSingle_apply,inv_mul_eq_one,Finset.prod_ite_eq']
   simp [e]
  rw [← this]
  exact prod_mem fun _ _ => a.mem_diff_range ..)
 rw [h,h0,h1,Nat.cast_one,div_one]
def trivial:Act G B:=1
open Multiplicative in
lemma h_int:(trivial G (Multiplicative ℤ)).h=Fintype.card G:=by
 let a:=trivial G (Multiplicative ℤ)
 have nm (x:ℤ):a.norm (ofAdd x)=ofAdd (x•(Fintype.card G:ℤ)):=by
  rw [norm_apply]
  change ∏ _:G,ofAdd x=_
  apply toAdd.injective
  simp [mul_comm]
 have h1:a.h1=1:=relIndex_eq_one.mpr (by
  rintro x hx
  rw [MonoidHom.mem_ker, ← ofAdd_toAdd x,nm] at hx
  have:x=1:=by simpa using hx
  rw [this]; exact one_mem _)
 have z:a.diff.ker=⊤:=top_unique fun _ _ => a.mem_diff_ker.mpr (fun _ => rfl)
 have r:a.norm.range =
   (AddSubgroup.zmultiples (Fintype.card G:ℤ)).toSubgroup:=by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨toAdd y,congrArg toAdd (nm _).symm⟩
  · rintro ⟨y,h⟩
    exact ⟨_,(nm y).trans (congrArg ofAdd h)⟩
 rw [h,h1,Nat.cast_one,div_one,h0,z,relIndex_top_right,r,
  AddSubgroup.index_toSubgroup,Int.index_zmultiples,Int.natAbs_natCast]
universe u
variable {G} {I:Type u} {M:I → Type*} [∀ i,CommGroup (M i)] (v : ∀ i,Act G (M i))
def pi:Act G (∀ i,M i) where
 toFun g:=MonoidHom.pi fun i => (v i g).comp (Pi.evalMonoidHom M i)
 map_one':=MonoidHom.ext (fun x => funext (fun i => (v i).one_apply (x i)))
 map_mul' g h:=MonoidHom.ext (fun x => funext (fun i => (v i).mul_apply g h (x i)))
end Act
end CurveBSD.BSD.CFT
section
open Filter
namespace CurveBSD.BSD.CFT
open NormedSpace Topology Filter
variable (F:Type) [NontriviallyNormedField F] [LocalFld F]
 {R:Type*} [NormedCommRing R] [NormedAlgebra F R] [NormOneClass R]
open IsLocalRing in
private lemma local_exp_pos:0<(expSeries F R).radius:=by
 let p:=ringChar (LocalRes F)
 have hp:Fact p.Prime:=⟨CharP.char_is_prime (LocalRes F) p⟩
 let r:NNReal := ‖(p:F)‖₊
 have le (m:ℕ) : ‖(m:F)‖ ≤ 1:=by
  simpa using (LocalInt.norm_le_one (m:LocalInt F))
 have good (m:ℕ) (hm : ¬p∣m) : ‖(m:F)‖ = 1:=by
  apply (le m).eq_or_lt.resolve_right
  have h : ¬ ‖(m:LocalInt F)‖ < 1:=by rwa [← LocalInt.residue_eq_zero,map_natCast,ringChar.spec]
  simpa using h
 refine lt_of_lt_of_le (show 0<(r:ENNReal) by simp [r,hp.out.ne_zero])
  (FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_)
 rw [expSeries,norm_smul,ContinuousMultilinearMap.norm_mkPiAlgebraFin,mul_one,norm_inv,
  inv_mul_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))),mul_one]
 rw [← Nat.ordProj_mul_ordCompl_eq_self n.factorial p,Nat.cast_mul,Nat.cast_pow,norm_mul,
  norm_pow,good _ (Nat.not_dvd_ordCompl hp.out (Nat.factorial_ne_zero _)),mul_one,
  Nat.factorization_def _ hp.out]
 exact pow_le_pow_of_le_one (norm_nonneg _) (le p) (padicValNat_factorial_le ..)
private lemma small_smul {K X E:Type*} [NontriviallyNormedField K]
  [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace K E]
  {f:X → E} (hf:Continuous f) {U:Set E} (hU:U∈𝓝 0):
  ∃ c:K,c≠0 ∧ ∀ x,c•f x∈U:=by
 obtain ⟨V,sub,o,h⟩:=mem_nhds_iff.mp hU
 obtain ⟨u,v,ou,_,zu,hv,H⟩:=generalized_tube_lemma
  (isCompact_singleton (x:=(0:K))) isCompact_univ
  (o.preimage (continuous_fst.smul (hf.comp continuous_snd)))
  (by rintro ⟨_,x⟩ ⟨rfl,_⟩; simpa)
 obtain ⟨c,cu,ne⟩:=(show ∀ᶠ c in 𝓝[≠] (0:K),c∈u∧c≠0 from
  inter_mem (mem_nhdsWithin_of_mem_nhds (ou.mem_nhds (zu rfl))) self_mem_nhdsWithin).exists
 exact ⟨c,ne,fun x => sub (H (a:=(c,x)) ⟨cu,hv trivial⟩)⟩
open Multiplicative
variable {F}
lemma exp_lattice [CompleteSpace R] {G:Type*} [Fintype G] [Group G]
  (e:(G → F) ≃ₗ[F] R) (act:G → R →ₐ[F] R)
  (he : ∀ g x,act g (e x)=e (fun h => x (g⁻¹*h)))
  {Z:Type*} [AddCommGroup Z] [TopologicalSpace Z] [CompactSpace Z]
  (j:Z →+ F) (hj:IsOpenEmbedding j)
  {U:Set R} (hU:U∈𝓝 1):
  ∃ t:(G → Multiplicative Z) →* Rˣ,
   Function.Injective t∧IsOpen (t.range:Set Rˣ) ∧
   (∀ x, ↑(t x)∈U) ∧
   ∀ g x,act g (t x)=t (fun h => x (g⁻¹*h)):=by
 have pos:=local_exp_pos (R:=R) F
 have hd:HasStrictFDerivAt exp (ContinuousLinearEquiv.refl F R).toContinuousLinearMap 0:=
  hasStrictFDerivAt_exp_zero_of_radius_pos pos
 let p:=hd.toOpenPartialHomeomorph exp
 have hi:=p.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
 have hv:exp ⁻¹' U∈𝓝 0:=hd.continuousAt (by simpa)
 have J:=IsOpenEmbedding.piMap (fun _:G => hj)
 obtain ⟨c,hc,H⟩:=small_smul (K:=F)
  (e.toContinuousLinearEquiv.continuous.comp J.continuous)
  (inter_mem (Metric.eball_mem_nhds _ pos) (inter_mem hi hv))
 let f (x:G → Multiplicative Z):=c•e (fun h => j (x h).toAdd)
 have mem (x):f x∈Metric.eball 0 (expSeries F R).radius:=(H _).1
 let u:(G → Multiplicative Z) →* R:={
  toFun:=fun x => exp (f x)
  map_one':=by simp [f, ← Pi.zero_def]
  map_mul' x y:=by
   rw [← exp_add_of_mem_ball (mem x) (mem y)]
   simp [f, ← smul_add, ← map_add,Pi.add_def] }
 have hp (x):f x∈p.source:=(H _).2.1
 refine ⟨u.toHomUnits, ?_, ?_,fun x => (H _).2.2, ?_⟩
 · intro x y h
   have E:=p.injOn (hp x) (hp y) (congrArg Units.val h)
   exact J.injective (e.injective (smul_right_injective _ hc E))
 · apply Units.isOpenEmbedding_val.isOpen_iff_image_isOpen.mpr
   change IsOpen (Units.val '' Set.range _)
   rw [← Set.range_comp]
   change IsOpen (Set.range (p∘f))
   rw [Set.range_comp]
   refine p.isOpen_image_of_subset_source ?_ (Set.range_subset_iff.mpr hp)
   exact ((isOpenMap_smul₀ hc).comp
    (e.toContinuousLinearEquiv.isOpenMap.comp J.isOpenMap)).isOpen_range
 · intro g x
   have:FiniteDimensional F R:=Module.Finite.equiv e
   change act g (exp (f x))=exp (f _)
   rw [map_exp_of_mem_ball (act g) (act g).toLinearMap.continuous_of_finiteDimensional _ (mem x)]
   unfold f
   rw [map_smul,he]
lemma basis_perm {G k V:Type*} [Group G] [Fintype G] [Field k]
  [AddCommGroup V] [Module k V]
  (b:Module.Basis G k V) (g:G) (f:V →ₗ[k] V) (h : ∀ x,f (b x)=b (g*x)) (y:G → k):
  f (b.equivFun.symm y)=b.equivFun.symm (fun x => y (g⁻¹*x)):=by
 rw [Module.Basis.equivFun_symm_apply,map_sum,Module.Basis.equivFun_symm_apply]
 refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun x => ?_)
 rw [map_smul,h,Equiv.coe_mulLeft,inv_mul_cancel_left]
lemma compact_annulus (K:Type*) [NormedField K] [ProperSpace K]
  {r:ℝ} (hr:0<r) (s:ℝ):
  IsCompact {x:Kˣ | ‖(x:K)‖ ∈ Set.Icc r s}:=by
 apply Units.isOpenEmbedding_val.isInducing.isCompact_iff.mpr
 have:Units.val '' {x:Kˣ | ‖(x:K)‖ ∈ Set.Icc r s} =
   Metric.closedBall (0:K) s \ Metric.ball 0 r:=by
  ext x
  simp only [Set.mem_sdiff,Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,not_lt]
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨hy.2,hy.1⟩,
   fun h => ⟨Units.mk0 _ (norm_pos_iff.mp (hr.trans_le h.2)),⟨h.2,h.1⟩,rfl⟩⟩
 rw [this]
 exact (isCompact_closedBall ..).diff Metric.isOpen_ball
private lemma index_ne_zero {L:Type} [NormedField L] [ProperSpace L]
  (H:Subgroup Lˣ) (o:IsOpen (H:Set Lˣ)) (x:Lˣ) (hx:x∈H)
  (n:1 < ‖(x:L)‖):H.index≠0:=by
 have:=QuotientGroup.discreteTopology_iff.mpr o
 apply Subgroup.index_ne_zero_iff_finite.mpr
 rw [← Set.finite_univ_iff]
 refine ((compact_annulus L one_pos ‖(x:L)‖).image
  (QuotientGroup.continuous_mk (N:=H))).finite_of_discrete.subset ?_
 rintro ⟨y⟩ -
 obtain ⟨k,le,lt⟩:=exists_mem_Ico_zpow (norm_pos_iff.mpr y.ne_zero) n
 have pos:=zpow_pos (zero_lt_one.trans n) k
 refine ⟨y/x^k, ?_, ?_⟩
 · rw [Set.mem_ofPred,Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,norm_div,norm_zpow]
   rw [zpow_add₀ (by positivity),zpow_one] at lt
   exact ⟨(one_le_div pos).mpr le,(div_le_iff₀' pos).mpr lt.le⟩
 · change (QuotientGroup.mk' H) _=_
   rw [map_div,map_zpow,show (QuotientGroup.mk' H) x=1 from
    (QuotientGroup.eq_one_iff _).mpr hx,one_zpow,div_one]
   rfl
variable (F) (L:Type) [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra F L]
 [FiniteDimensional F L] [IsGalois F L]
private lemma local_lattice {Z:Type*}
  [AddCommGroup Z] [TopologicalSpace Z] [CompactSpace Z]
  (j:Z →+ F) (hj:IsOpenEmbedding j):
  ∃ e:(Gal(L/F) → Multiplicative Z)×Multiplicative ℤ →* Lˣ,
   Function.Injective e∧e.range.index≠0 ∧
   ∀ g:Gal(L/F), ∀ x,e ((fun h => x.1 (g⁻¹*h)),x.2)=g•e x:=by
 have he (g:Gal(L/F)):=basis_perm (IsGalois.normalBasis F L) g g.toLinearMap (fun h => by
  rw [IsGalois.normalBasis_apply h,IsGalois.normalBasis_apply (g*h)]
  rfl)
 have o:{x:L | ‖x‖ = 1}∈𝓝 1:=by
  simpa [Metric.sphere] using (IsUltrametricDist.isOpen_sphere (0:L) one_ne_zero).mem_nhds
   (show (1:L)∈Metric.sphere 0 1 by simp)
 obtain ⟨t,it,ot,nt,at'⟩:=exp_lattice (IsGalois.normalBasis F L).equivFun.symm
  (fun g => g.toAlgHom) he j hj o
 obtain ⟨c,hc⟩:=NormedField.exists_one_lt_norm F
 have h:1 < ‖algebraMap F L c‖ := by simpa
 let z:=Units.mk0 _ (norm_pos_iff.mp (zero_lt_one.trans h))
 let e:(Gal(L/F) → Multiplicative Z)×Multiplicative ℤ →* Lˣ:=
  MonoidHom.mk' (fun x => t x.1*z^x.2.toAdd) (by
   intros; simp [zpow_add,mul_mul_mul_comm])
 have ne (x) : ‖(e x:L)‖ = ‖(z:L)‖ ^ x.2.toAdd:=by
  change ‖(t _:L)*_‖ = _
  rw [norm_mul,show ‖(t x.1:L)‖ = 1 from nt _,one_mul,
   Units.val_zpow_eq_zpow_val,norm_zpow]
 refine ⟨e, ?_,index_ne_zero _ ?_ z ?_ h, ?_⟩
 · intro x y eq
   have eq2:x.2=y.2:=toAdd.injective ((zpow_right_strictMono₀
    (show 1 < ‖(z:L)‖ from h)).injective (by rw [← ne, ← ne,eq]))
   refine Prod.ext (it ?_) eq2
   change t x.1*z^x.2.toAdd=t y.1*z^y.2.toAdd at eq
   rw [eq2] at eq
   exact mul_right_cancel eq
 · refine e.range.isOpen_of_mem_nhds (mem_of_superset (ot.mem_nhds t.range.one_mem) ?_)
   rintro _ ⟨x,rfl⟩
   exact ⟨(x,1),by simp [e]⟩
 · exact ⟨(1,ofAdd 1),by simp [e]⟩
 · intro g x
   apply Units.ext
   change ((t _*z^x.2.toAdd:Lˣ):L)=g (t x.1*(z^x.2.toAdd:Lˣ))
   simp [z, ← at']
section Field
variable (K E:Type) [Field K] [Field E] [Algebra K E]
abbrev up:=Units.map (algebraMap K E).toMonoidHom
lemma up_inj:Function.Injective (up K E):=
 Units.map_injective (algebraMap K E).injective
abbrev fieldAct:Act Gal(E/K) Eˣ:=MulDistribMulAction.toMonoidEnd _ _
variable [FiniteDimensional K E] [IsGalois K E]
lemma norm_units (x:Eˣ):
  up K E (Units.map (Algebra.norm K) x)=(fieldAct K E).norm x:=by
 rw [Act.norm_apply]
 apply Units.ext
 rw [Units.coe_prod]
 exact Algebra.norm_eq_prod_automorphisms K _
lemma mem_up (x:Eˣ):x∈(up K E).range ↔ ∀ g:Gal(E/K),g•x=x:=by
 constructor
 · rintro ⟨y,rfl⟩ g
   exact Units.ext (g.commutes _)
 · intro h
   obtain ⟨y,e⟩:=(IsGalois.mem_range_algebraMap_iff_fixed (F:=K) (x:E)).mpr
    (fun g => congrArg Units.val (h g))
   exact ⟨Units.mk0 y (by rintro rfl; exact x.ne_zero (e.symm.trans (map_zero _))),Units.ext e⟩
variable [IsCyclic Gal(E/K)]
lemma hilbert:(fieldAct K E).norm.ker≤(fieldAct K E).diff.range:=by
 intro x hx
 have hx':Units.map (Algebra.norm K) x=1:=up_inj K E (by rw [norm_units,map_one]; exact hx)
 obtain ⟨y,hy⟩:=groupCohomology.exists_div_of_norm_eq_one Act.gen_generates
  (show Algebra.norm K (x:E)=1 from congrArg Units.val hx')
 refine ⟨y⁻¹, ?_⟩
 rw [map_inv,Act.diff_apply,inv_div]
 apply Units.ext
 rw [Units.val_div_eq_div_val]
 exact hy
end Field
lemma Act.h0_eq_index {G A B:Type*} [Group G] [Fintype G] [IsCyclic G]
  [CommGroup A] [CommGroup B] (a:Act G B) (i:A →* B) (n:B →* A)
  (hi:Function.Injective i) (hr : ∀ x,x∈i.range ↔ ∀ g,a g x=x)
  (hn : ∀ x,i (n x)=a.norm x):
  a.h0=n.range.index:=by
 have:i.range=a.diff.ker:=SetLike.ext fun x => (hr x).trans a.mem_diff_ker.symm
 rw [Act.h0, ← this, ← show i.comp n=a.norm from MonoidHom.ext hn,
  MonoidHom.range_comp,i.range_eq_map,Subgroup.relIndex_map_map_of_injective _ _ hi,
  Subgroup.relIndex_top_right]
lemma local_index [IsCyclic Gal(L/F)]:
  (Units.map (Algebra.norm F (S:=L))).range.index=Module.finrank F L:=by
 let j:LocalInt F →+ F:={ toFun:=Subtype.val,map_zero':=rfl,map_add':=fun _ _ => rfl }
 obtain ⟨e,ie,idx,eq⟩:=local_lattice F L j (LocalInt.isOpenEmbedding_coe F)
 let a:=(Act.induced Gal(L/F) (Multiplicative (LocalInt F))).prod (Act.trivial _ (Multiplicative ℤ))
 have ha:a.h=Fintype.card Gal(L/F):=by
  unfold a
  rw [Act.h_prod,Act.h_induced,Act.h_int,one_mul]
  rw [Act.h_induced]; exact one_ne_zero
 have h:=Act.h_of_finiteIndex a (fieldAct F L) e eq ie idx (by rw [ha]; positivity)
 have h1:(fieldAct F L).h1=1:=Subgroup.relIndex_eq_one.mpr (hilbert F L)
 rw [ha,Act.h,h1,Nat.cast_one,div_one,Nat.cast_inj,
  Act.h0_eq_index _ _ _ (up_inj F L) (mem_up F L) (norm_units F L)] at h
 rw [h, ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
end CurveBSD.BSD.CFT
end
end
namespace CurveBSD.BSD
lemma local_cyclic_norm_index (F L:Type)
  [NontriviallyNormedField F] [NontriviallyNormedField L]
  [LocalFld F] [LocalFld L] [NormedAlgebra F L]
  [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)]:
  (Units.map (Algebra.norm F (S:=L))).range.index=Module.finrank F L:=by
 exact CFT.local_index F L
end CurveBSD.BSD
noncomputable section
namespace CurveBSD.BSD
def qbarConj:GalAbs ℚ:=galRestrict qbarComplex Complex.conjAe
@[simp]
lemma qbarComplex_qbarConj (x:AlgebraicClosure ℚ):
  qbarComplex (qbarConj x)=(starRingEnd ℂ) (qbarComplex x):=
 galRestrict_apply qbarComplex Complex.conjAe x
@[simp]
lemma qbarConj_qbarConj (x:AlgebraicClosure ℚ):qbarConj (qbarConj x)=x:=
 qbarComplex.injective (by simp)
@[simp]
lemma qbarConj_mul_qbarConj:qbarConj*qbarConj=1:=
 AlgEquiv.ext qbarConj_qbarConj
@[simp]
lemma inv_qbarConj:qbarConj⁻¹=qbarConj:=
 inv_eq_of_mul_eq_one_right qbarConj_mul_qbarConj
end CurveBSD.BSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.GalAbs
variable {K E:Type*} [Field K] [Field E] [Algebra K E]
end GalAbs
section
variable {K E:Type*} [Field K] [Field E] [Algebra K E]
lemma exists_factor_of_surjective
  {G H M:Type*} [Group G] [Group H] [Monoid M]
  (f:G →* H) (hf:Function.Surjective f)
  (g:G →* M) (h:f.ker≤g.ker):
  ∃ t:H →* M,g=t.comp f:=by
 let e:=QuotientGroup.quotientKerEquivOfSurjective f hf
 refine ⟨(QuotientGroup.lift _ g h).comp e.symm,MonoidHom.ext fun x => ?_⟩
 change g x=QuotientGroup.lift _ g h (e.symm (e x))
 rw [e.symm_apply_apply,QuotientGroup.lift_mk]
end
namespace GalAbs
variable {K E:Type*} [Field K] [Field E] [Algebra K E]
lemma quotient_openKer [Normal K E] [FiniteDimensional K E]
  (i:E →ₐ[K] AlgebraicClosure K):
  IsOpen ((quotient i).ker:Set (GalAbs K)):=
 (isOpen_discrete ({1}:Set Gal(E/K))).preimage (quotient i).continuous
lemma mem_quotient_ker [Normal K E] (i:E →ₐ[K] AlgebraicClosure K)
  (σ:GalAbs K):
  σ∈(quotient i).ker ↔ ∀ x,σ (i x)=i x:=by
 change quotient i σ=1 ↔ _
 constructor
 · intro h x
   rw [← quotient_apply,h]
   rfl
 · intro h
   exact AlgEquiv.ext fun x => i.injective ((quotient_apply i σ x).trans (h x))
lemma quotient_ker_val (L:IntermediateField K (AlgebraicClosure K)) [Normal K L]:
  (quotient L.val).ker=L.fixingSubgroup:=by
 ext σ
 rw [mem_quotient_ker,IntermediateField.mem_fixingSubgroup_iff]
 exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x x.2⟩
section
variable [Normal K E]
end
end GalAbs
section
open CurveBSD.BSD.GalAbs
variable {K E:Type*} [Field K] [Field E] [Algebra K E]
variable [Normal K E]
lemma normal_embedding_trans {L:Type*} [Field L] [Algebra K L]
  (i j:E →ₐ[K] L) : ∃ σ:Gal(E/K), ∀ x,i (σ x)=j x:=
 letI:=i.toRingHom.toAlgebra
 haveI:IsScalarTower K E L:=
  .of_algebraMap_eq (fun x => (i.commutes x).symm)
 ⟨AlgEquiv.ofBijective (j.restrictNormal E) (Algebra.IsAlgebraic.algHom_bijective _),
  j.restrictNormal_commutes E⟩
end
namespace GalAbs
variable {K E:Type*} [Field K] [Field E] [Algebra K E]
section
variable [Normal K E]
lemma quotient_conj (i j:E →ₐ[K] AlgebraicClosure K):
  ∃ σ:Gal(E/K), ∀ τ,quotient i τ=σ*quotient j τ*σ⁻¹:=by
 obtain ⟨σ,hσ⟩:=normal_embedding_trans i j
 refine ⟨σ,fun τ => ?_⟩
 rw [eq_mul_inv_iff_mul_eq]
 ext x
 apply i.injective
 change i (quotient i τ (σ x))=i (σ (quotient j τ x))
 rw [quotient_apply,hσ,hσ,quotient_apply]
lemma quotient_ker_eq (i j:E →ₐ[K] AlgebraicClosure K):
  (quotient i).ker=(quotient j).ker:=by
 obtain ⟨σ,hσ⟩:=quotient_conj i j
 ext τ
 change quotient i τ=1 ↔ quotient j τ=1
 rw [hσ]
 exact (map_eq_one_iff (MulAut.conj σ) (MulAut.conj σ).injective)
end
variable [CharZero K]
lemma exists_quotient_ker_subset {s:Set (GalAbs K)} (hs:s∈𝓝 1):
  ∃ L:FiniteGaloisIntermediateField K (AlgebraicClosure K),
   ((quotient L.val).ker:Set (GalAbs K))⊆s:=by
 obtain ⟨L,hL⟩:=
  (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois s).mp hs
 exact ⟨L,by rw [quotient_ker_val]; exact hL⟩
lemma exists_quotient_ker_le (S:Subgroup (GalAbs K)) (hS:IsOpen (S:Set (GalAbs K))):
  ∃ L:FiniteGaloisIntermediateField K (AlgebraicClosure K),
   (quotient L.val).ker≤S:=
 exists_quotient_ker_subset (hS.mem_nhds S.one_mem)
lemma fixingSubgroup_fixedField (S:Subgroup (GalAbs K)) (hS:IsOpen (S:Set (GalAbs K))):
  (IntermediateField.fixedField S).fixingSubgroup=S:=
 InfiniteGalois.fixingSubgroup_fixedField ⟨S,S.isClosed_of_isOpen hS⟩
lemma finite_fixedField (S:Subgroup (GalAbs K)) (hS:IsOpen (S:Set (GalAbs K))):
  FiniteDimensional K (IntermediateField.fixedField S):=by
 rw [← InfiniteGalois.isOpen_iff_finite,fixingSubgroup_fixedField S hS]
 exact hS
lemma exists_quotient_ker_eq (S:Subgroup (GalAbs K)) [S.Normal]
  (hS:IsOpen (S:Set (GalAbs K))):
  ∃ L:FiniteGaloisIntermediateField K (AlgebraicClosure K),
   (quotient L.val).ker=S:=by
 have:=finite_fixedField S hS
 exact ⟨{ toIntermediateField:=IntermediateField.fixedField S },by
  rw [quotient_ker_val]; exact fixingSubgroup_fixedField S hS⟩
end BSD.GalAbs
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.Common
open Function Topology
variable (K:Type) [Field K] [NumberField K] [Places K] (s:Set Nat.Primes)
def GalRam.generated:Subgroup (GalAbs K):=
 (Subgroup.normalClosure (⋃ (v:FPlace K) (_:v.p∉s),(v.inertia:Set (GalAbs K)))).topologicalClosure
noncomputable def GalRam.rel:{N:Subgroup (GalAbs K) // N=GalRam.generated K s}:=
 ⟨_,rfl⟩
def GalRam.subgroup:=(GalRam.rel K s).1
lemma GalRam.subgroup_eq:GalRam.subgroup K s=GalRam.generated K s:=(GalRam.rel K s).2
instance:(GalRam.subgroup K s).Normal:=by
 rw [GalRam.subgroup_eq]
 exact Subgroup.is_normal_topologicalClosure _
instance:IsClosed (GalRam.subgroup K s:Set (GalAbs K)):=by
 rw [GalRam.subgroup_eq]
 exact isClosed_closure
def GalRam:Type:=GalAbs K ⧸ GalRam.subgroup K s
deriving Group,TopologicalSpace,IsTopologicalGroup,T2Space,CompactSpace
abbrev GalS (S:Finset Nat.Primes):=GalRam K S
namespace GalRam
instance [SecondCountableTopology (GalAbs K)]:SecondCountableTopology (GalRam K s):=
 inferInstanceAs (SecondCountableTopology (GalAbs K ⧸ GalRam.subgroup K s))
def proj:GalAbs K →ₜ* GalRam K s:=
 ⟨QuotientGroup.mk' (subgroup K s),(QuotientGroup.isQuotientMap_mk _).continuous⟩
lemma proj_ker:(proj K s).ker=subgroup K s:=QuotientGroup.ker_mk' _
lemma isQuotientMap_proj:IsQuotientMap (proj K s):=QuotientGroup.isQuotientMap_mk _
lemma proj_surjective:Surjective (proj K s):=(isQuotientMap_proj K s).surjective
lemma isOpenMap_proj:IsOpenMap (proj K s):=QuotientGroup.isOpenMap_coe
instance:TotallySeparatedSpace (GalRam K s):=by
 apply totallySeparatedSpace_iff_exists_isClopen.mpr
 intro x y h
 obtain ⟨x,rfl⟩:=proj_surjective K s x
 obtain ⟨U,hU,hx,hy⟩:=compact_exists_isClopen_in_isOpen
  (isOpen_compl_singleton.preimage (proj K s).continuous)
  (show x∈proj K s ⁻¹' {y}ᶜ from h)
 exact ⟨proj K s '' U,
  ⟨(proj K s).continuous.isClosedMap _ hU.isClosed,isOpenMap_proj K s _ hU.isOpen⟩,
  ⟨x,hx,rfl⟩,by rintro ⟨z,hz,e⟩; exact hy hz e⟩
variable {K s} {t u:Set Nat.Primes}
lemma inertia_le_subgroup (v : FPlace K) (hv : v.p ∉ s) : v.inertia ≤ subgroup K s := by
 rw [subgroup_eq]
 intro σ hσ
 exact Subgroup.le_topologicalClosure _
  (Subgroup.subset_normalClosure (Set.mem_iUnion₂.mpr ⟨v,hv,hσ⟩))
lemma inertia_proj (v:FPlace K) (hv:v.p∉s):v.inertia≤(proj K s).ker:=
 (proj_ker K s).symm ▸ inertia_le_subgroup v hv
lemma subgroup_le {H:Subgroup (GalAbs K)} [H.Normal] (hclosed:IsClosed (H:Set (GalAbs K)))
  (hi : ∀ v:FPlace K,v.p∉s → v.inertia≤H):subgroup K s≤H:=by
 rw [subgroup_eq]
 exact Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal
  (Set.iUnion₂_subset fun v hv => hi v hv)) hclosed
section Lift
variable {H:Type*} [Monoid H] [TopologicalSpace H]
lemma hom_ext {f g:GalRam K s →ₜ* H} (h : ∀ σ,f (proj K s σ)=g (proj K s σ)):f=g:=by
 ext x
 obtain ⟨σ,rfl⟩:=proj_surjective K s x
 exact h σ
variable [T1Space H] (f:GalAbs K →ₜ* H)
  (hf : ∀ v:FPlace K,v.p∉s → v.inertia≤f.ker)
def lift:GalRam K s →ₜ* H where
 toMonoidHom:=QuotientGroup.lift _ f
  (subgroup_le (isClosed_singleton.preimage f.continuous) hf)
 continuous_toFun:=(isQuotientMap_proj K s).continuous_iff.mpr f.continuous
@[simp]
lemma lift_proj (σ):lift f hf (proj K s σ)=f σ:=rfl
end Lift
variable (K)
def transition (h:s⊆t):GalRam K t →ₜ* GalRam K s:=
 lift (proj K s) (fun v hv => inertia_proj v (mt (@h _) hv))
@[simp]
lemma transition_proj (h:s⊆t) (σ):
  transition K h (proj K t σ)=proj K s σ:=lift_proj _ _ _
@[simp]
lemma transition_refl:
  transition K (Set.Subset.refl s)=ContinuousMonoidHom.id _:=
 hom_ext fun _ => transition_proj K _ _
end GalRam
namespace GalS
abbrev proj (S:Finset Nat.Primes):GalAbs K →ₜ* GalS K S:=
 GalRam.proj K S
abbrev transition {S T:Finset Nat.Primes} (h:S⊆T):GalS K T →ₜ* GalS K S:=
 GalRam.transition K (show (↑S:Set Nat.Primes) ⊆ ↑T from h)
end GalS
abbrev Ref:=(v:Place K) → (AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion)
namespace Ref
def canon:Ref K:=Place.prolong
variable {K} (r r':Ref K) (v:Place K)
def loc:GalAbs v.Completion →ₜ* GalAbs K:=
 GalAbs.restrict (r v)
lemma loc_apply (σ) (x):r v (r.loc v σ x)=σ (r v x):=
 GalAbs.restrict_apply _ _ _
lemma exists_transport : ∃! g:GalAbs K, ∀ x,r' v (g x)=r v x:=by
 let:=(r' v).toRingHom.toAlgebra
 have:IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure v.Completion):=
  .of_algebraMap_eq (fun x => ((r' v).commutes x).symm)
 let g:=(r v).restrictNormal' (AlgebraicClosure K)
 have hg (x):r' v (g x)=r v x:=(r v).restrictNormal_commutes (AlgebraicClosure K) x
 refine ⟨g,hg,fun g' hg' => AlgEquiv.ext fun x => ?_⟩
 exact (r' v).injective ((hg' x).trans (hg x).symm)
def transport:GalAbs K:=r.exists_transport r' v |>.exists.choose
lemma transport_apply (x):r' v (r.transport r' v x)=r v x:=
 (r.exists_transport r' v).exists.choose_spec x
lemma transport_unique {g:GalAbs K} (h : ∀ x,r' v (g x)=r v x):
  r.transport r' v=g:=
 (r.exists_transport r' v).unique (r.transport_apply r' v) h
@[simp]
lemma transport_self:r.transport r v=1:=
 r.transport_unique _ _ fun _ => rfl
lemma transport_loc (σ):
  r.transport r' v*r.loc v σ=r'.loc v σ*r.transport r' v:=by
 apply AlgEquiv.ext
 intro x
 refine (show Injective (r' v) from (r' v).injective) ?_
 simp only [AlgEquiv.mul_apply,transport_apply,loc_apply]
lemma loc_eq_conj (σ):
  r'.loc v σ=r.transport r' v*r.loc v σ*(r.transport r' v)⁻¹:=by
 rw [transport_loc,mul_inv_cancel_right]
end Ref
variable {K}
namespace GalRam
def loc (r:Ref K) (v:Place K):GalAbs v.Completion →ₜ* GalRam K s:=
 (proj K s).comp (r.loc v)
variable {s}
lemma inertia_le_ker_loc (r:Ref K) (v:FPlace K) (hv:v.p∉s):
  localInertia v.Completion≤(loc s r (.finite v)).ker:=by
 intro σ hσ
 change proj K s (r.loc (.finite v) σ)=1
 rw [(Ref.canon K).loc_eq_conj,map_mul,map_mul,map_inv]
 have:proj K s ((Ref.canon K).loc (.finite v) σ)=1:=
  inertia_proj v hv ⟨σ,hσ,rfl⟩
 rw [this,mul_one,mul_inv_cancel]
end GalRam
abbrev GalS.loc (S:Finset Nat.Primes) (r:Ref K) (v:Place K):
  GalAbs v.Completion →ₜ* GalS K S:=
 GalRam.loc S r v
end CurveBSD.BSD.Common
section
open CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CategoryTheory Function Topology
variable {R:Type} [CommRing R]
section Descent
variable {G H:Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {X Y:CRep R G}
abbrev ofRes (φ:H →ₜ* G) (hs:Surjective φ)
  (f:X.res φ ⟶ Y.res φ):X ⟶ Y:=
 ⟨f.hom,fun g x => by obtain ⟨h,rfl⟩:=hs g; exact f.comm h x,f.cont⟩
lemma isClosed_ker (X:CRep R G) [T2Space X]:
  IsClosed (X.ρ.ker:Set G):=by
 have:(X.ρ.ker:Set G)={g | ∀ x,X.ρ g x=x}:=by
  ext g
  exact LinearMap.ext_iff (f:=X.ρ g) (g:=(1:Module.End R X))
 rw [this,Set.ofPred_forall]
 exact isClosed_iInter fun x => isClosed_eq
  (continuous_ρ continuous_id' continuous_const) continuous_const
end Descent
variable {K:Type} [Field K] [NumberField K] [Places K]
  {s t:Set Nat.Primes} {M N:CRep R (GalRam K s)}
abbrev loc (M:CRep R (GalRam K s)) (r:Ref K) (v:Place K):
  CRep R (GalAbs v.Completion):=
 M.res (GalRam.loc s r v)
abbrev Hom.loc (f:M ⟶ N) (r:Ref K) (v:Place K):
  M.loc r v ⟶ N.loc r v:=
 f.res (GalRam.loc s r v)
abbrev absGal (M:CRep R (GalRam K s)):CRep R (GalAbs K):=
 M.res (GalRam.proj K s)
abbrev Hom.absGal (f:M ⟶ N):M.absGal ⟶ N.absGal:=
 f.res (GalRam.proj K s)
abbrev enlarge (M:CRep R (GalRam K s)) (h:s⊆t):CRep R (GalRam K t):=
 M.res (GalRam.transition K h)
abbrev Hom.enlarge (f:M ⟶ N) (h:s⊆t):
  M.enlarge h ⟶ N.enlarge h:=
 f.res (GalRam.transition K h)
section Descend
abbrev UnramOutside (M:CRep R (GalAbs K)) (s:Set Nat.Primes):Prop:=
 ∀ v:FPlace K,v.p∉s → v.inertia≤M.ρ.ker
abbrev descend (M:CRep R (GalAbs K)) [T2Space M] (h:M.UnramOutside s):
  CRep R (GalRam K s):=
 of (QuotientGroup.lift (GalRam.subgroup K s) M.ρ (GalRam.subgroup_le M.isClosed_ker h)) (by
  have hq:IsQuotientMap (Prod.map (GalRam.proj K s) (id:M → M)):=
   ((GalRam.isOpenMap_proj K s).prodMap .id).isQuotientMap
    ((GalRam.proj K s).continuous.prodMap continuous_id)
    ((GalRam.proj_surjective K s).prodMap surjective_id)
  exact hq.continuous_iff.mpr M.cont)
abbrev Hom.descend {M N:CRep R (GalAbs K)} [T2Space M] [T2Space N] (f:M ⟶ N)
  (hM:M.UnramOutside s) (hN:N.UnramOutside s):
  M.descend hM ⟶ N.descend hN:=
 ofRes _ (GalRam.proj_surjective K s) f
end Descend
section FiniteLevel
variable {S T:Finset Nat.Primes}
end FiniteLevel
section Transport
variable (r r':Ref K) (v:Place K)
end Transport
end CurveBSD.BSD.Common.CRep
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory Function
section Local
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
def localFrobSection:Multiplicative ZHat →ₜ* GalAbs F:=
 ZHat.lift (localFrob F)
@[simp]
lemma localFrobSection_gen:
  localFrobSection F ZHat.gen=localFrob F:=
 ZHat.lift_gen _
lemma degree_frobSection (z):
  localDegreeMap F (localFrobSection F z)=z:=
 have:(localDegreeMap F).comp (localFrobSection F)=ContinuousMonoidHom.id _:=
  ZHat.hom_ext (by simp)
 DFunLike.congr_fun this z
lemma div_frobSection_mem_inertia (σ):
  σ/localFrobSection F (localDegreeMap F σ)∈localInertia F:=by
 rw [← localDegreeMap_eq_one_iff,map_div,degree_frobSection,div_self']
end Local
variable {K:Type} [Field K] [NumberField K] [Places K]
  {s t:Set Nat.Primes}
namespace GalRam
variable (s) in
def unramLoc (r:Ref K) (v:FPlace K):Multiplicative ZHat →ₜ* GalRam K s:=
 (loc s r (.finite v)).comp (localFrobSection v.Completion)
variable (r:Ref K) (v:FPlace K)
lemma unramLoc_degree (hv:v.p∉s) (σ):
  unramLoc s r v (localDegreeMap v.Completion σ)=loc s r (.finite v) σ:=by
 have h:=inertia_le_ker_loc r v hv (div_frobSection_mem_inertia _ σ)
 rw [MonoidHom.mem_ker,map_div,div_eq_one] at h
 exact h.symm
end GalRam
namespace CRep
variable {R:Type} [CommRing R]
section Local
variable {F:Type} [NontriviallyNormedField F] [LocalFld F]
abbrev frobRes (M:CRep R (GalAbs F)):=
 M.res (localFrobSection F)
abbrev UnramifiedLocal (M:CRep R (GalAbs F)):=
 localInertia F≤M.ρ.ker
lemma UnramifiedLocal.frobRes_degree {M:CRep R (GalAbs F)} (h:M.UnramifiedLocal) (σ):
  M.frobRes.ρ (localDegreeMap F σ)=M.ρ σ:=by
 change M.ρ (localFrobSection F (localDegreeMap F σ))=M.ρ σ
 rw [← one_mul (M.ρ (localFrobSection F (localDegreeMap F σ))),
  ← MonoidHom.mem_ker.mp (h (div_frobSection_mem_inertia F σ)), ← map_mul,div_mul_cancel]
abbrev frobResIso (M:CRep R (GalAbs F)) (h:M.UnramifiedLocal):
  M.frobRes.res (localDegreeMap F) ≅ M where
 hom:=⟨LinearMap.id,fun σ x => LinearMap.congr_fun (h.frobRes_degree σ) x,continuous_id⟩
 inv:=⟨LinearMap.id,fun σ x => LinearMap.congr_fun (h.frobRes_degree σ).symm x,continuous_id⟩
 hom_inv_id:=rfl
 inv_hom_id:=rfl
end Local
variable {M N:CRep R (GalRam K s)}
abbrev unram (M:CRep R (GalRam K s)) (r:Ref K) (v:FPlace K):=
 M.res (GalRam.unramLoc s r v)
abbrev Hom.unram (f:M ⟶ N) (r:Ref K) (v:FPlace K):
  M.unram r v ⟶ N.unram r v:=
 f.res _
lemma unramified_loc (M:CRep R (GalRam K s)) (r:Ref K) (v:FPlace K)
  (hv:v.p∉s):(M.loc r (.finite v)).UnramifiedLocal:=by
 intro σ hσ
 change M.ρ (GalRam.loc s r (.finite v) σ)=1
 have:GalRam.loc s r (.finite v) σ=1:=GalRam.inertia_le_ker_loc r v hv hσ
 rw [this,map_one]
abbrev unramIso (M:CRep R (GalRam K s)) (r:Ref K) (v:FPlace K)
  (hv:v.p∉s):
  (M.unram r v).res (localDegreeMap v.Completion) ≅ M.loc r (.finite v):=
 frobResIso _ (M.unramified_loc r v hv)
abbrev unramHom (M:CRep R (GalRam K s)) (r:Ref K) (v:FPlace K)
  (hv:v.p∉s):=
 (M.unramIso r v hv).hom
end CRep
end CurveBSD.BSD.Common
end
section
open Filter
namespace CurveBSD.BSD.Common
local instance (p:Nat.Primes):Fact (p:ℕ).Prime:=⟨p.2⟩
variable (K:Type*) [Field K]
def cyc (p:Nat.Primes):Gal(AlgebraicClosure K/K) →* ℤ_[p.val]ˣ:=
 (cyclotomicCharacter (AlgebraicClosure K) p).comp
  (MulSemiringAction.toRingAut _ _)
lemma cyc_continuous (p:Nat.Primes):Continuous (cyc K p):=
 cyclotomicCharacter.continuous _ _ _
variable [CharZero K]
def cycMod (n:ℕ) [NeZero n]:Gal(AlgebraicClosure K/K) →* (ZMod n)ˣ:=
 (modularCyclotomicCharacter (AlgebraicClosure K)
  (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n)).comp
   (MulSemiringAction.toRingAut _ _)
variable {K} {m n:ℕ} [NeZero m] [NeZero n]
lemma cycMod_spec (g:Gal(AlgebraicClosure K/K)) {ζ:AlgebraicClosure K}
  (h:ζ^n=1):
  g ζ=ζ^(cycMod K n g).val.val:=
 modularCyclotomicCharacter.spec _ (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n)
  g.toRingEquiv (rootsOfUnity.mkOfPowEq ζ h).property
lemma cyc_toZModPow (g:Gal(AlgebraicClosure K/K)) (p:Nat.Primes) (i:ℕ):
  PadicInt.toZModPow i (cyc K p g).val=(cycMod K (p.val^i) g).val:=
 cyclotomicCharacter.toZModPow p _
lemma cycMod_unique (g:Gal(AlgebraicClosure K/K)) {ζ:AlgebraicClosure K}
  (h:IsPrimitiveRoot ζ n) (a:ZMod n):
  (cycMod K n g).val=a ↔ g ζ=ζ^a.val:=by
 rw [cycMod_spec _ h.pow_eq_one]
 exact ⟨fun e ↦ congrArg (fun z:ZMod n ↦ ζ^z.val) e,fun e ↦
  ZMod.val_injective _ <| h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e⟩
lemma cycMod_unique_nat (g:Gal(AlgebraicClosure K/K)) {ζ:AlgebraicClosure K}
  (h:IsPrimitiveRoot ζ n) (a:ℕ):
  (cycMod K n g).val=a ↔ g ζ=ζ^a:=by
 rw [cycMod_unique _ h,ZMod.val_natCast, ← pow_eq_pow_mod _ h.pow_eq_one]
lemma cycMod_cast (g:Gal(AlgebraicClosure K/K)) (d:m∣n):
  (cycMod K m g).val=ZMod.castHom d (ZMod m) (cycMod K n g).val:=by
 obtain ⟨ζ,h⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
 have H:ζ^n=1:=by
  obtain ⟨k,hk⟩:=d
  rw [hk,pow_mul,h.pow_eq_one,one_pow]
 change _=ZMod.cast (cycMod K n g).val
 rw [← ZMod.natCast_val]
 exact (cycMod_unique_nat g h _).mpr <| cycMod_spec g H
open IntermediateField Filter Topology in
lemma cycMod_open_ker (K:Type*) [Field K] [CharZero K] (n:ℕ) [NeZero n]:
  IsOpen ((cycMod K n).ker:Set Gal(AlgebraicClosure K/K)):=by
 obtain ⟨ζ,h⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
 let:=adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R:=K) ζ)
 refine (cycMod K n).ker.isOpen_of_mem_nhds (mem_of_superset
  (K⟮ζ⟯.fixingSubgroup_isOpen.mem_nhds K⟮ζ⟯.fixingSubgroup.one_mem) ?_)
 intro g hg
 have:g ζ=ζ:=hg ⟨ζ,mem_adjoin_simple_self K ζ⟩
 change cycMod K n g=1
 apply Units.ext
 simpa using ((cycMod_unique_nat g h 1).mpr <| by rw [pow_one,this])
variable {L:Type*} [Field L] [CharZero L]
lemma cycMod_restrict (g:Gal(AlgebraicClosure L/L)) (g':Gal(AlgebraicClosure K/K))
  (i:AlgebraicClosure K →+* AlgebraicClosure L)
  (h : ∀ x,g (i x)=i (g' x)):
  cycMod L n g=cycMod K n g':=by
 obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
 have hiζ:(i ζ)^n=1:=by rw [← map_pow,hζ.pow_eq_one,map_one]
 symm
 apply Units.ext
 rw [cycMod_unique _ hζ]
 exact i.injective <| by rw [← h,map_pow,cycMod_spec _ hiζ]
lemma cyc_restrict (p:Nat.Primes)
  (g:Gal(AlgebraicClosure L/L)) (g':Gal(AlgebraicClosure K/K))
  (i:AlgebraicClosure K →+* AlgebraicClosure L)
  (h : ∀ x,g (i x)=i (g' x)):
  cyc L p g=cyc K p g':=by
 apply Units.ext
 refine PadicInt.ext_of_toZModPow.mp fun j ↦ ?_
 rw [cyc_toZModPow,cyc_toZModPow,cycMod_restrict g g' i h]
end CurveBSD.BSD.Common
end
end
