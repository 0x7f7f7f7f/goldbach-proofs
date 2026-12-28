import Conjectures.Goldbach.Bsd386Dispersion.Volume000
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Homeomorph.TransferInstance
import Mathlib.RepresentationTheory.Invariants
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
open CurveBSD
namespace CurveBSD.BSD.CAT
open CurveBSD
open Set
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
def IsMix (t:ℝ) (x y z:X):Prop:=
 dist x z≤t*dist x y∧dist z y≤(1-t)*dist x y
class Busemann (X:Type*) [MetricSpace X]:Prop where
 exists_mix {t:ℝ}:t∈Icc 0 1 → ∀ x y:X, ∃ z,IsMix t x y z
 dist_mix_mix_le {t:ℝ}:t∈Icc 0 1 →
  ∀ {x y z x' y' z':X},IsMix t x y z → IsMix t x' y' z' →
   dist z z'≤(1-t)*dist x x'+t*dist y y'
class CAT0 (X:Type*) [MetricSpace X]:Prop where
 exists_strong {t:ℝ}:t∈Icc 0 1 → ∀ x y:X, ∃ z, ∀ a,
  dist a z^2≤(1-t)*dist a x^2+t*dist a y^2-t*(1-t)*dist x y^2
variable {x y z w:X} {s t:ℝ}
lemma IsMix.left (h:IsMix t x y z):
  dist x z=t*dist x y:=by
 exact h.1.antisymm (by linarith only [h.2,dist_triangle x z y])
lemma IsMix.right (h:IsMix t x y z):
  dist z y=(1-t)*dist x y:=by
 exact h.2.antisymm (by linarith only [h.1,dist_triangle x z y])
lemma IsMix.symm (h:IsMix t x y z):IsMix (1-t) y x z:=by
 constructor
 · rw [dist_comm y,dist_comm y,h.right]
 · rw [dist_comm z,dist_comm y,h.left,sub_sub_cancel]
@[simp] theorem isMix_self:IsMix t x x z ↔ z=x:=by simp [IsMix,eq_comm]
@[simp] theorem isMix_zero:IsMix 0 x y z ↔ z=x:=by
 refine ⟨fun h => ?_,by rintro rfl; simp [IsMix]⟩
 simpa [eq_comm] using h.1
@[simp] theorem isMix_one:IsMix 1 x y z ↔ z=y:=by
 refine ⟨fun h => ?_,by rintro rfl; simp [IsMix]⟩
 simpa using h.2
lemma IsMix.comp (h:IsMix t x y z) (h':IsMix s x z w):
  IsMix (s*t) x y w:=by
 constructor
 · rw [h'.left,h.left,mul_assoc]
 refine (dist_triangle w z y).trans ?_
 rw [h'.right,h.left,h.right]
 exact le_of_eq (by ring)
section
private lemma strong_mix (ht:t∈Icc 0 1)
  (h : ∀ a,dist a z^2≤(1-t)*dist a x^2+t*dist a y^2 -
   t*(1-t)*dist x y^2):IsMix t x y z:=by
 constructor
 · apply (sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).mp
   refine (h x).trans ?_
   rw [dist_self]
   exact le_of_eq (by ring)
 · rw [dist_comm z]
   apply (sq_le_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)).mp
   refine (h y).trans ?_
   rw [dist_self,dist_comm y x]
   exact le_of_eq (by ring)
variable [CAT0 X]
lemma IsMix.dist_sq_le (hz:IsMix t x y z) (ht:t∈Icc 0 1) (a:X):
  dist a z^2≤(1-t)*dist a x^2+t*dist a y^2-t*(1-t)*dist x y^2:=by
 obtain ⟨w,hw⟩:=CAT0.exists_strong ht x y
 have h:=hw z
 rw [dist_comm z x,hz.left,hz.right] at h
 have:z=w:=by
  suffices dist z w^2=0 by simpa using this
  apply le_antisymm _ (sq_nonneg _)
  exact h.trans (le_of_eq (by ring))
 subst z; apply hw
omit [CAT0 X] in
lemma in_flip (ht:t∈Icc 0 1):1-t∈Icc 0 1:=
 ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
private lemma same_start {y' z':X} (ht:t∈Icc 0 1)
  (h:IsMix t x y z) (h':IsMix t x y' z'):
  dist z z'≤t*dist y y':=by
 apply (sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).mp
 refine (h'.dist_sq_le ht z).trans ?_
 rw [dist_comm z x,h.left,dist_comm z y']
 have g:=h.dist_sq_le ht y'
 rw [dist_comm y' x,dist_comm y' y] at g
 linarith only [mul_le_mul_of_nonneg_left g ht.1]
instance:Busemann X where
 exists_mix ht x y:=(CAT0.exists_strong ht x y).imp fun _ => strong_mix ht
 dist_mix_mix_le ht:=by
  intro x y z x' y' z' hz hz'
  obtain ⟨w,hw⟩:=CAT0.exists_strong ht x' y
  have hw:=strong_mix ht hw
  exact (dist_triangle z w z').trans (add_le_add
   (same_start (in_flip ht) hz.symm hw.symm)
   (same_start ht hw hz'))
end
section
variable [Busemann X]
lemma IsMix.unique (hz:IsMix t x y z) (ht:t∈Icc 0 1)
  (hw:IsMix t x y w):z=w:=by
 simpa using Busemann.dist_mix_mix_le ht hz hw
end
def clip (t:ℝ):ℝ:=max 0 (min 1 t)
lemma clip_mem (t:ℝ):clip t∈Icc 0 1:=
 ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
lemma clip_eq (ht:t∈Icc 0 1):clip t=t:=by
 simp [clip,min_eq_right ht.2,max_eq_right ht.1]
lemma clip_flip (t:ℝ):clip (1-t)=1-clip t:=by
 unfold clip
 rcases le_total t 1 with h|h
 · rw [min_eq_right h]
   rcases le_total t 0 with ht|ht
   · rw [max_eq_left ht,min_eq_left (by linarith),max_eq_right zero_le_one,sub_zero]
   rw [max_eq_right ht,min_eq_right (by linarith),max_eq_right (by linarith)]
 rw [min_eq_left h,max_eq_right zero_le_one,min_eq_right (by linarith),
  max_eq_left (by linarith),sub_self]
section
variable [Busemann X]
def mix (t:ℝ) (x y:X):X:=
 (Busemann.exists_mix (clip_mem t) x y).choose
lemma isMix_mix_clip (t:ℝ) (x y:X):
  IsMix (clip t) x y (mix t x y):=
 (Busemann.exists_mix (clip_mem t) x y).choose_spec
lemma isMix_mix (ht:t∈Icc 0 1) (x y:X):IsMix t x y (mix t x y):=
 by simpa only [clip_eq ht] using isMix_mix_clip t x y
lemma IsMix.eq_mix (h:IsMix t x y z) (ht:t∈Icc 0 1):
  z=mix t x y:=
 h.unique ht (isMix_mix ht x y)
@[simp] theorem mix_clip (t:ℝ) (x y:X):mix (clip t) x y=mix t x y:=
 ((isMix_mix_clip t x y).eq_mix (clip_mem t)).symm
@[simp] theorem mix_zero (x y:X):mix 0 x y=x:=
 isMix_zero.mp (isMix_mix (left_mem_Icc.mpr zero_le_one) ..)
@[simp] theorem mix_one (x y:X):mix 1 x y=y:=
 isMix_one.mp (isMix_mix (right_mem_Icc.mpr zero_le_one) ..)
@[simp] theorem mix_self (t:ℝ) (x:X):mix t x x=x:=
 isMix_self.mp (isMix_mix_clip ..)
lemma mix_flip (t:ℝ) (x y:X):mix (1-t) x y=mix t y x:=by
 have h:=(isMix_mix_clip (1-t) x y).symm
 rw [clip_flip,sub_sub_cancel] at h
 exact h.unique (clip_mem _) (isMix_mix_clip ..)
lemma dist_mix_mix_le (ht:t∈Icc 0 1) (x y x' y':X):
  dist (mix t x y) (mix t x' y')≤(1-t)*dist x x'+t*dist y y':=
 Busemann.dist_mix_mix_le ht (isMix_mix ht ..) (isMix_mix ht ..)
lemma dist_mix_le (ht:t∈Icc 0 1) (a x y:X):
  dist a (mix t x y)≤(1-t)*dist a x+t*dist a y:=
 by simpa using dist_mix_mix_le ht a a x y
lemma dist_mix_left (ht:t∈Icc 0 1) (x y:X):
  dist x (mix t x y)=t*dist x y:=(isMix_mix ht ..).left
lemma dist_mix_right (ht:t∈Icc 0 1) (x y:X):
  dist (mix t x y) y=(1-t)*dist x y:=(isMix_mix ht ..).right
omit [MetricSpace X] [Busemann X] in
lemma in_mul (hs:s∈Icc 0 1) (ht:t∈Icc 0 1):s*t∈Icc 0 1:=
 ⟨mul_nonneg hs.1 ht.1,(mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
lemma mix_comp (hs:s∈Icc 0 1) (ht:t∈Icc 0 1) (x y:X):
  mix s x (mix t x y)=mix (s*t) x y:=
 ((isMix_mix ht ..).comp (isMix_mix hs ..)).eq_mix (in_mul hs ht)
omit [MetricSpace X] [Busemann X] in
lemma in_combo {r:ℝ} (hs:s∈Icc 0 1) (ht:t∈Icc 0 1)
  (hr:r∈Icc 0 1):(1-r)*s+r*t∈Icc 0 1:=
 ⟨add_nonneg (in_mul (in_flip hr) hs).1 (in_mul hr ht).1,by
  linarith only [mul_le_mul_of_nonneg_left hs.2 (in_flip hr).1,
   mul_le_mul_of_nonneg_left ht.2 hr.1]⟩
lemma mix_mix {r:ℝ} (hs:s∈Icc 0 1) (ht:t∈Icc 0 1)
  (hr:r∈Icc 0 1) (x y:X):
  mix r (mix s x y) (mix t x y)=mix ((1-r)*s+r*t) x y:=by
 refine IsMix.eq_mix ⟨?_,?_⟩ (in_combo hs ht hr)
 · refine (dist_mix_le hr ..).trans ?_
   rw [dist_mix_left hs,dist_mix_left ht]
   exact le_of_eq (by ring)
 rw [dist_comm]
 refine (dist_mix_le hr ..).trans ?_
 rw [dist_comm y,dist_mix_right hs,dist_comm y,dist_mix_right ht]
 exact le_of_eq (by ring)
theorem dist_mix_mix_of_le (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (x y : X) :
    dist (mix s x y) (mix t x y) = (t-s) * dist x y := by
  have hm : t ∈ Icc 0 1 := ⟨hs.trans hst, ht⟩
  rcases hst.eq_or_lt with rfl|hst
  · simp
  have ht0 := lt_of_le_of_lt hs hst
  have hd : s/t ∈ Icc 0 1 := ⟨div_nonneg hs ht0.le, (div_le_one ht0).mpr hst.le⟩
  calc
    _ = dist (mix (s/t) x (mix t x y)) (mix t x y) := by
      rw [mix_comp hd hm, div_mul_cancel₀ _ ht0.ne']
    _ = _ := by
      rw [dist_mix_right hd, dist_mix_left hm, ← mul_assoc, sub_mul, div_mul_cancel₀ _ ht0.ne',
        one_mul]
lemma dist_mix_mix (hs:s∈Icc 0 1) (ht:t∈Icc 0 1) (x y:X):
  dist (mix s x y) (mix t x y) = |s-t| * dist x y:=by
 rcases le_total s t with h|h
 · rw [dist_mix_mix_of_le hs.1 h ht.2,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
 rw [dist_comm,dist_mix_mix_of_le ht.1 h hs.2,abs_of_nonneg (sub_nonneg.mpr h)]
end
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
variable {x y z w:X} {s t:ℝ}
variable [Busemann X]
open Filter Topology in
lemma Filter.Tendsto.catMix {ι:Type*} {r:ι → ℝ} {f g:ι → X}
  {l:Filter ι} (ht:Tendsto r l (𝓝 t)) (hf:Tendsto f l (𝓝 x))
  (hg:Tendsto g l (𝓝 y)):
  Tendsto (fun i => mix (r i) (f i) (g i)) l (𝓝 (mix t x y)):=by
 have hc:Tendsto (fun i => clip (r i)) l (𝓝 (clip t)):=
  tendsto_const_nhds.max (tendsto_const_nhds.min ht)
 have hlim:Tendsto (fun i =>
   (1-clip (r i))*dist (f i) x+clip (r i)*dist (g i) y +
    |clip (r i)-clip t| * dist x y) l (𝓝 0):=by
  simpa using ((((hc.const_sub 1).mul (hf.dist tendsto_const_nhds (b:=x))).add
   (hc.mul (hg.dist tendsto_const_nhds (b:=y)))).add
    ((hc.sub_const (clip t)).abs.mul_const (dist x y)))
 rw [tendsto_iff_dist_tendsto_zero]
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  (fun _ => dist_nonneg) ?_
 intro i
 have he:=(dist_triangle (mix (clip (r i)) (f i) (g i)) (mix (clip (r i)) x y)
  (mix (clip t) x y)).trans (add_le_add_left (dist_mix_mix_le (clip_mem (r i)) _ _ _ _) _)
 rw [dist_mix_mix (clip_mem _) (clip_mem _)] at he
 simpa only [mix_clip] using he
end
namespace BSD
namespace CAT
open CurveBSD
open Set
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
variable {x y z w:X} {s t:ℝ}
section
variable [Busemann X]
end
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
variable {x y z w:X} {s t:ℝ}
variable [Busemann X]
lemma Continuous.catMix {ι:Type*} [TopologicalSpace ι]
  {r:ι → ℝ} {f g:ι → X} (ht:Continuous r) (hf:Continuous f)
  (hg:Continuous g):
  Continuous (fun i => mix (r i) (f i) (g i)):=by
 apply continuous_iff_continuousAt.mpr
 intro x
 exact Filter.Tendsto.catMix (ht.tendsto x) (hf.tendsto x) (hg.tendsto x)
end
namespace BSD
namespace CAT
open CurveBSD
open Set
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
variable {x y z w:X} {s t:ℝ}
section
variable [Busemann X]
def mid (x y:X):X:=mix (1/2) x y
omit [MetricSpace X] [Busemann X] in
lemma in_half:(1/2:ℝ)∈Icc 0 1:=by constructor <;> norm_num
lemma isMix_mid (x y:X):IsMix (1/2) x y (mid x y):=isMix_mix in_half x y
@[simp] theorem mid_self (x:X):mid x x=x:=mix_self _ _
lemma mid_comm (x y:X):mid x y=mid y x:=by
 unfold mid
 rw [← mix_flip]
 norm_num
lemma dist_mid_mid_le (x y x' y':X):
  dist (mid x y) (mid x' y')≤(dist x x'+dist y y')/2:=
 (dist_mix_mix_le in_half ..).trans (le_of_eq (by ring))
@[simp] theorem dist_mid_left (x y:X):dist x (mid x y)=dist x y/2:=
 (isMix_mid x y).left.trans (by ring)
@[simp] theorem dist_mid_right (x y:X):dist (mid x y) y=dist x y/2:=
 (isMix_mid x y).right.trans (by ring)
end
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
variable {x y z w:X} {s t:ℝ}
variable [Busemann X]
lemma Continuous.catMid {ι:Type*} [TopologicalSpace ι]
  {f g:ι → X} (hf:Continuous f) (hg:Continuous g):
  Continuous (fun i => mid (f i) (g i)):=
 continuous_const.catMix hf hg
end
namespace BSD
namespace CAT
open CurveBSD
open Set
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
variable {x y z w:X} {s t:ℝ}
section
variable [Busemann X]
end
section
variable [CAT0 X]
lemma dist_mix_sq_le (ht:t∈Icc 0 1) (a x y:X):
  dist a (mix t x y)^2 ≤
   (1-t)*dist a x^2+t*dist a y^2-t*(1-t)*dist x y^2:=
 (isMix_mix ht x y).dist_sq_le ht a
lemma dist_mid_sq_le (a x y:X):
  dist a (mid x y)^2 ≤
   (dist a x^2+dist a y^2)/2-dist x y^2/4:=
 (dist_mix_sq_le in_half a x y).trans (le_of_eq (by ring))
lemma quad_strong (a b c d:X):
  dist a c^2+dist b d^2+4*dist (mid a c) (mid b d)^2 ≤
   dist a b^2+dist b c^2+dist c d^2+dist d a^2:=by
 have h:=dist_mid_sq_le (mid a c) b d
 rw [dist_comm _ b,dist_comm _ d] at h
 rw [dist_comm a b,dist_comm c d]
 linarith only [h,dist_mid_sq_le b a c,dist_mid_sq_le d a c]
end
end CurveBSD.BSD.CAT
end
namespace CurveBSD.BSD.CAT
def CrossingIneq (X:Type*) [PseudoMetricSpace X]:Prop:=
 ∀ {t u p q:ℝ},0<t → 0<u → 0<p → 0<q →
  2*(t^2+u^2)<p^2+q^2 →
  ∀ x x' y y' a b c d:X,
   t*dist x x'+u*dist y y' ≤
    max (t*(dist x a+dist x' b)+u*(dist y a+dist y' b)+p*dist a b)
      (t*(dist x c+dist x' d)+u*(dist y' c+dist y d)+q*dist c d)
end CurveBSD.BSD.CAT
section
open Filter
namespace CurveBSD.BSD.CAT
open Filter Filter Topology Set
variable {X:Type*} [MetricSpace X]
def HasMid (X:Type*) [MetricSpace X]:Prop:=
 ∀ x y:X, ∃ m,IsMix (1/2) x y m
def HasMix (X:Type*) [MetricSpace X]:Prop:=
 ∀ {t:ℝ},t∈Icc 0 1 → ∀ x y:X, ∃ m,IsMix t x y m
lemma hasMix (X:Type*) [MetricSpace X] [Busemann X]:HasMix X:=
 fun ht => Busemann.exists_mix ht
private structure Lens (X : Type*) [MetricSpace X] where
  x : X
  y : X
  r : ℝ
  s : ℝ
  hr : 0 ≤ r
  hs : 0 ≤ s
  bound : dist x y ≤ r+s
private lemma lens_step (h:HasMid X) (p:Lens X):
  ∃ q:Lens X,dist p.x q.x+q.r≤p.r∧dist p.y q.y+q.s≤p.s ∧
   q.r+q.s=(p.r+p.s)/2:=by
 obtain ⟨z,hz⟩:=h p.x p.y
 rcases le_total p.r p.s with hr|hs
 · refine ⟨⟨p.x,z,p.r,(p.s-p.r)/2,p.hr,by linarith,?_⟩, ?_, ?_, ?_⟩
   · linarith only [hz.left,p.bound]
   · simp
   · rw [dist_comm]; dsimp; linarith only [hz.right,p.bound]
   · dsimp; ring
 refine ⟨⟨z,p.y,(p.r-p.s)/2,p.s,by linarith,p.hs,?_⟩, ?_, ?_, ?_⟩
 · linarith only [hz.right,p.bound]
 · dsimp; linarith only [hz.left,p.bound]
 · simp
 · dsimp; ring
private theorem radius_step {f : ℕ → X} {r : ℕ → ℝ}
    (h : ∀ n, dist (f n) (f (n+1)) + r (n+1) ≤ r n)
    {n m : ℕ} (hnm : n ≤ m) : dist (f n) (f m) + r m ≤ r n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    linarith only [ih, h m, dist_triangle (f n) (f m) (f (m+1))]
private theorem lens_point [CompleteSpace X] (h : HasMid X) (p : Lens X) :
    ∃ x, dist p.x x ≤ p.r ∧ dist p.y x ≤ p.s := by
  choose step hx hy hsum using lens_step h
  let L (n : ℕ) : Lens X := Nat.rec p (fun _ q => step q) n
  have hsize (n : ℕ) : (L n).r + (L n).s = (p.r+p.s)*(1/2)^n := by
    induction n with
    | zero => rw [pow_zero,mul_one]; rfl
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← ih]
      exact (hsum (L n)).trans (by ring)
  have hl : Tendsto (fun n => (L n).r + (L n).s) atTop (𝓝 0) := by
    simpa only [hsize,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (p.r+p.s)
  have hxp {n m : ℕ} (hnm : n ≤ m) : dist (L n).x (L m).x ≤ (L n).r :=
    (le_add_of_nonneg_right (L m).hr).trans
      (radius_step (f:=fun n => (L n).x) (r:=fun n => (L n).r) (fun n => hx (L n)) hnm)
  have hc : CauchySeq (fun n => (L n).x) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
    exact ⟨n,fun m hm => (dist_comm ..).trans_lt ((hxp hm).trans_lt
      ((le_add_of_nonneg_right (L n).hs).trans_lt hn))⟩
  obtain ⟨x,hlim⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, le_of_tendsto' (tendsto_const_nhds.dist hlim) (fun n => hxp (Nat.zero_le n)), ?_⟩
  rw [← add_zero p.s]
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hlim)
    (tendsto_const_nhds.add hl) fun n => ?_
  have g := radius_step (f:=fun n => (L n).y) (r:=fun n => (L n).s)
      (fun n => hy (L n)) (Nat.zero_le n)
  exact (dist_triangle p.y (L n).y _).trans
    (add_le_add ((le_add_of_nonneg_right (L n).hs).trans g)
      ((dist_comm ..).trans_le (L n).bound))
lemma HasMid.hasMix [CompleteSpace X] (h:HasMid X):HasMix X:=by
 intro t ht x y
 obtain ⟨z,hx,hy⟩:=lens_point h ⟨x,y,t*dist x y,(1-t)*dist x y,
  mul_nonneg ht.1 dist_nonneg,mul_nonneg (in_flip ht).1 dist_nonneg,
   le_of_eq (by ring)⟩
 exact ⟨z,hx,(dist_comm ..).trans_le hy⟩
lemma IsMix.extend_two (hm:HasMix X) {t:ℝ} (ht:0≤t) (hle:t≤1/2)
  {x y z:X} (h:IsMix t x y z):
  ∃ w,IsMix (2*t) x y w∧IsMix (1/2) x w z:=by
 have hp:0<1-t:=by linarith
 obtain ⟨w,g⟩:=hm (show t/(1-t)∈Icc 0 1 from
  ⟨div_nonneg ht hp.le,(div_le_one hp).mpr (by linarith)⟩) z y
 have h0:(1-t/(1-t))*(1-t)=1-2*t:=by
  rw [sub_mul,div_mul_cancel₀ _ hp.ne']
  ring
 have gw:=h.symm.comp g.symm
 rw [h0] at gw
 have gw':IsMix (2*t) x y w:=by simpa using gw.symm
 refine ⟨w,gw',?_⟩
 unfold IsMix
 rw [h.left,gw'.left,g.left,h.right, ← mul_assoc (t/(1-t)),div_mul_cancel₀ _ hp.ne']
 constructor <;> exact le_of_eq (by ring)
theorem no_double {s : Set ℝ} (hb : BddAbove s)
    (hd : ∀ a ∈ s, ∃ b ∈ s, 2*a ≤ b)
    {a : ℝ} (ha : a ∈ s) : a ≤ 0 := by
  have h : sSup s ≤ sSup s / 2 := by
    refine csSup_le ⟨a,ha⟩ fun x hx => ?_
    obtain ⟨y,hy,hxy⟩ := hd x hx
    linarith [le_csSup hb hy]
  linarith [le_csSup hb ha]
lemma strong_mix_le_of_mid (hm:HasMix X) (f:X → ℝ) (k:ℝ) (hk:0≤k)
  (hmid : ∀ {x y z:X},IsMix (1/2) x y z →
   f z≤(f x+f y)/2-k*dist x y^2/4)
  {x y z:X} (hb : ∃ B:ℝ, ∀ {s:ℝ},s∈Icc 0 1 →
   ∀ {w},IsMix s x y w → f w≤B)
  {t:ℝ} (ht:t∈Icc 0 1) (hz:IsMix t x y z):
  f z≤(1-t)*f x+t*f y-k*(t*(1-t))*dist x y^2:=by
 let s:Set ℝ:={d | ∃ t∈Icc (0:ℝ) 1, ∃ w,IsMix t x y w ∧
  d=f w-((1-t)*f x+t*f y-k*(t*(1-t))*dist x y^2)}
 refine sub_nonpos.mp (no_double (s:=s) ?_ ?_ ⟨t,ht,z,hz,rfl⟩)
 · obtain ⟨B,hB⟩:=hb
   refine ⟨B-(min (f x) (f y)-k*dist x y^2), ?_⟩
   rintro _ ⟨t,ht,w,hw,rfl⟩
   refine sub_le_sub (hB ht hw) (sub_le_sub ?_
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk (in_mul ht (in_flip ht)).2)
     (sq_nonneg _)))
   generalize f x=a; generalize f y=b
   linarith only [mul_le_mul_of_nonneg_left (min_le_left a b) (in_flip ht).1,
    mul_le_mul_of_nonneg_left (min_le_right a b) ht.1]
 rintro _ ⟨t,ht,w,hw,rfl⟩
 rcases le_total t (1/2) with ht'|ht'
 · obtain ⟨u,hu,gu⟩:=hw.extend_two hm ht.1 ht'
   refine ⟨_,⟨2*t,⟨by linarith [ht.1],by linarith⟩,u,hu,rfl⟩, ?_⟩
   have h:=hmid gu
   rw [hu.left] at h
   linarith only [h]
 · obtain ⟨u,hu,gu⟩:=hw.symm.extend_two hm (in_flip ht).1 (by linarith)
   refine ⟨_,⟨_, ?_,u,hu.symm,rfl⟩, ?_⟩
   · exact ⟨by linarith,by linarith [ht.2]⟩
   · have h:=hmid gu
     rw [hu.left,dist_comm y] at h
     linarith only [h]
lemma CAT0.of_mid' (hm:HasMix X)
  (hmid : ∀ {x y z:X},IsMix (1/2) x y z → ∀ a,
   dist a z^2≤(dist a x^2+dist a y^2)/2-dist x y^2/4):
  CAT0 X where
 exists_strong {t} ht x y:=by
  obtain ⟨z,hz⟩:=hm ht x y
  refine ⟨z,fun a => ?_⟩
  rw [← one_mul (t*(1-t))]
  refine strong_mix_le_of_mid hm (fun u => dist a u^2) 1 zero_le_one ?_ ?_ ht hz
  · intro x y w h
    simpa using hmid h a
  refine ⟨(dist a x+dist x y)^2,fun {_} hs {w} hw => ?_⟩
  apply pow_le_pow_left₀ dist_nonneg
  refine (dist_triangle a x w).trans ?_
  rw [hw.left]
  exact add_le_add_right (mul_le_of_le_one_left dist_nonneg hs.2) _
lemma CAT0.of_mid [CompleteSpace X] (hm:HasMid X)
  (hmid : ∀ {x y z:X},IsMix (1/2) x y z → ∀ a,
   dist a z^2≤(dist a x^2+dist a y^2)/2-dist x y^2/4):
  CAT0 X:=CAT0.of_mid' hm.hasMix hmid
lemma CAT0.of_exists_mid [CompleteSpace X] (h : ∀ x y:X, ∃ z, ∀ a,
   dist a z^2≤(dist a x^2+dist a y^2)/2-dist x y^2/4):
  CAT0 X:=by
 refine CAT0.of_mid ?_ ?_
 · intro x y
   obtain ⟨z,hz⟩:=h x y
   refine ⟨z,(sq_le_sq₀ dist_nonneg (mul_nonneg in_half.1 dist_nonneg)).mp ?_,
    (sq_le_sq₀ dist_nonneg (mul_nonneg (in_flip in_half).1 dist_nonneg)).mp ?_⟩
   · refine (hz x).trans ?_
     rw [dist_self]
     exact le_of_eq (by ring)
   · rw [dist_comm z]
     refine (hz y).trans ?_
     rw [dist_self,dist_comm y]
     exact le_of_eq (by ring)
 · intro x y z hz
   obtain ⟨w,hw⟩:=h x y
   have hzw:dist z w^2≤0:=by
    refine (hw z).trans ?_
    rw [dist_comm z x,hz.left,hz.right]
    exact le_of_eq (by ring)
   have he:z=w:=by simpa using hzw.antisymm (sq_nonneg _)
   subst z; exact hw
end CurveBSD.BSD.CAT
end
section
open CurveBSD Filter
namespace CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X]
lemma exists_center [CompleteSpace X] {ι:Type*} [Nonempty ι]
  (g:ι → X) (f:ι → ℝ)
  (hb:BddBelow (range f))
  (h : ∀ i j t,t∈Icc (0:ℝ) 1 →
   ∃ k,f k≤(1-t)*f i+t*f j-t*(1-t)*dist (g i) (g j)^2):
  ∃ x:X,(∃ u:ℕ → ι,Tendsto (g∘u) atTop (𝓝 x) ∧
    Tendsto (f∘u) atTop (𝓝 (⨅ i,f i))) ∧
   ∀ i,(⨅ j,f j)+dist x (g i)^2≤f i:=by
 let F := ⨅ i,f i
 obtain ⟨s,_,hs,hs'⟩:=exists_seq_tendsto_sInf (range_nonempty f) hb
 choose u hu using hs'
 have hf:Tendsto (fun n => f (u n)) atTop (𝓝 F):=
  hs.congr (fun n => (hu n).symm)
 have bound (i j:ι) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
   F≤(1-t)*f i+t*f j-t*(1-t)*dist (g i) (g j)^2:=by
  obtain ⟨k,hk⟩:=h i j t ht
  exact ciInf_le_of_le hb k hk
 have hc:CauchySeq (fun n => g (u n)):=by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hp:F<F+ε^2/4:=lt_add_of_pos_right _ (by positivity)
  obtain ⟨N,hN⟩:=eventually_atTop.mp ((tendsto_order.mp hf).2 _ hp)
  refine ⟨N,fun m hm n hn => (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
  linarith only [bound (u m) (u n) in_half,hN m hm,hN n hn]
 obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete hc
 refine ⟨x,⟨u,hx,hf⟩,fun i => ?_⟩
 have hl:Tendsto (fun t => F+(1-t)*dist x (g i)^2) (𝓝[>] 0)
   (𝓝 (F+dist x (g i)^2)):=by
  simpa using (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
   tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_sub 1).mul_const
   (dist x (g i)^2)).const_add F
 apply le_of_tendsto hl
 filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
 have h0:F≤(1-t)*F+t*f i-t*(1-t)*dist x (g i)^2:=
  ge_of_tendsto' (((hf.const_mul _).add_const _).sub
   (((hx.dist tendsto_const_nhds).pow 2).const_mul _))
   (fun n => bound (u n) i ⟨ht.1.le,ht.2⟩)
 apply le_of_mul_le_mul_left _ ht.1
 linarith only [h0]
lemma interval_of_mid {s:Set ℝ} (h:IsClosed s)
  (h0:0∈s) (h1:1∈s)
  (hm : ∀ x∈s, ∀ y∈s,(x+y)/2∈s):Icc (0:ℝ) 1⊆s:=by
 have hmid:HasMid s:=by
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨⟨(x+y)/2,hm x hx y hy⟩, ?_⟩
  change IsMix (1/2) x y ((x+y)/2)
  rw [IsMix,Real.dist_eq,Real.dist_eq,Real.dist_eq,
   show x-(x+y)/2=(x-y)/2 by ring,show (x+y)/2-y=(x-y)/2 by ring,abs_div]
  norm_num
  exact le_of_eq (by ring)
 intro t ht
 obtain ⟨⟨x,hx⟩,he⟩:=hmid.hasMix ht ⟨0,h0⟩ ⟨1,h1⟩
 change IsMix t 0 1 x at he
 rw [IsMix,Real.dist_eq,Real.dist_eq,Real.dist_eq] at he
 norm_num [abs_le] at he
 have:x=t:=by linarith [he.1.2,he.2.1]
 exact this ▸ hx
section
variable [Busemann X]
class MixClosed (s:Set X):Prop where
 mix_mem : ∀ ⦃t:ℝ⦄,t∈Icc (0:ℝ) 1 → ∀ ⦃x y:X⦄,x∈s → y∈s → mix t x y∈s
namespace MixClosed
variable {s:Set X} {x y:X}
lemma mem (h:MixClosed s) (hx:x∈s) (hy:y∈s) (t:ℝ):
  mix t x y∈s:=by
 simpa using h.mix_mem (clip_mem t) hx hy
instance univ:MixClosed (univ:Set X):=⟨fun _ _ _ _ _ _ => trivial⟩
private lemma closedMixing (h:MixClosed s):MixClosed (closure s):=by
 constructor
 intro t ht x y hx hy
 refine closure_minimal (t:=(mix t x) ⁻¹' (closure s)) ?_ ?_ hy
 · intro b hb
   exact MapsTo.closure (f:=fun a => mix t a b)
    (fun _ ha => h.mix_mem ht ha hb)
    (continuous_const.catMix continuous_id' continuous_const) hx
 · exact isClosed_closure.preimage (continuous_const.catMix continuous_const continuous_id')
lemma closure (h:MixClosed s):MixClosed (closure s):=closedMixing h
lemma of_mid (hc:IsClosed s)
  (h : ∀ x∈s, ∀ y∈s,mid x y∈s):MixClosed s:=by
 constructor
 intro t ht x y hx hy
 let S:=Icc (0:ℝ) 1∩{t | mix t x y∈s}
 refine (interval_of_mid (s:=S) ?_ ?_ ?_ ?_ ht).2
 · exact isClosed_Icc.inter
    (hc.preimage (continuous_id'.catMix continuous_const continuous_const))
 · simpa [S]
 · simpa [S]
 · rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩
   rw [show (a+b)/2=(1-1/2)*a+(1/2)*b by ring]
   refine ⟨in_combo ha hb in_half, ?_⟩
   simp only [Set.mem_ofPred]
   rw [← mix_mix ha hb in_half]
   exact h _ ha' _ hb'
instance [h:MixClosed s]:Busemann s where
 exists_mix ht x y:=⟨⟨_,h.mix_mem ht x.property y.property⟩,isMix_mix ht x.val y.val⟩
 dist_mix_mix_le ht:=by
  intro x y z x' y' z' h h'
  exact Busemann.dist_mix_mix_le (X:=X) (z:=z.val) ht h h'
end MixClosed
@[simp] theorem coe_mix {s:Set X} [MixClosed s] (t:ℝ) (x y:s):
  (mix t x y:s).val=mix t x.val y.val:=
 IsMix.unique (z:=(mix t x y:s).val) (isMix_mix_clip t x y)
  (clip_mem _) (isMix_mix_clip ..)
@[simp] theorem coe_mid {s:Set X} [MixClosed s] (x y:s):
  (mid x y:s).val=mid x.val y.val:=coe_mix ..
end
instance [CAT0 X] {s:Set X} [MixClosed s]:CAT0 s where
 exists_strong {t} ht x y:=by
  refine ⟨mix t x y,fun a => ?_⟩
  simpa only [Subtype.dist_eq,coe_mix] using dist_mix_sq_le ht a.val x.val y.val
section
variable [Busemann X] {s:Set X} {f:X → ℝ}
lemma MixClosed.exists_min [CompleteSpace X]
  (hs:MixClosed s) (hne:s.Nonempty)
  (hb:BddBelow (f '' s))
  (hc : ∀ a,IsClosed {x | x∈s∧f x≤a})
  (h : ∀ x∈s, ∀ y∈s, ∀ t∈Icc (0:ℝ) 1,
   f (mix t x y)≤(1-t)*f x+t*f y-t*(1-t)*dist x y^2):
  ∃ x∈s, ∀ y∈s,f x+dist x y^2≤f y:=by
 have:=hne.to_subtype
 obtain ⟨x,⟨u,hx,hf⟩,hu⟩:=exists_center (Subtype.val:s → X) (fun x => f x.val)
  (hb.mono (by rintro _ ⟨x,rfl⟩; exact ⟨x,x.property,rfl⟩))
  (fun x y t ht => ⟨⟨_,hs.mix_mem ht x.property y.property⟩,
   h _ x.property _ y.property _ ht⟩)
 have hg (a:ℝ) (ha:(⨅ x:s,f x.val)<a):x∈s∧f x≤a:=by
  apply (hc a).mem_of_tendsto hx
  filter_upwards [(tendsto_order.mp hf).2 a ha] with n hn using ⟨(u n).property,hn.le⟩
 refine ⟨x,(hg _ (lt_add_one _)).1,fun y hy => ?_⟩
 exact (add_le_add (le_of_forall_gt_imp_ge_of_dense (fun a ha => (hg a ha).2)) le_rfl).trans
  (hu ⟨y,hy⟩)
lemma exists_strong_min [CompleteSpace X] [Nonempty X]
  (hc:Continuous f) (hb:BddBelow (range f))
  (h : ∀ x y, ∀ t∈Icc (0:ℝ) 1,
   f (mix t x y)≤(1-t)*f x+t*f y-t*(1-t)*dist x y^2):
  ∃ x, ∀ y,f x+dist x y^2≤f y:=by
 simpa using MixClosed.univ.exists_min (f:=f) univ_nonempty (by simpa)
  (fun a => by simpa using isClosed_le hc (continuous_const (y:=a)))
  (fun x _ y _ => h x y)
end
lemma MixClosed.exists_project [CAT0 X] [CompleteSpace X] {s:Set X}
  (hs:MixClosed s) (hc:IsClosed s) (hne:s.Nonempty) (x:X):
  ∃ p∈s, ∀ y∈s,dist x p^2+dist p y^2≤dist x y^2:=
 hs.exists_min (f:=fun y => dist x y^2) hne
  ⟨0,by rintro _ ⟨y,_,rfl⟩; exact sq_nonneg _⟩
  (fun _ => hc.inter (isClosed_le ((continuous_const.dist continuous_id').pow 2)
   continuous_const))
  (fun y _ z _ _ ht => dist_mix_sq_le ht x y z)
end CurveBSD.BSD.CAT
end
namespace CurveBSD.BSD.CAT
open Set
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma euclid_mix (a x y:E) (t:ℝ):
  dist a ((1-t)•x+t•y)^2 =
   (1-t)*dist a x^2+t*dist a y^2-t*(1-t)*dist x y^2:=by
 simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
  inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
 ring
instance (priority:=low):CAT0 E where
 exists_strong _ x y:=⟨_,fun a => (euclid_mix a x y _).le⟩
lemma mix_eq_smul {t:ℝ} (ht:t∈Icc 0 1) (x y:E):
  mix t x y=(1-t)•x+t•y:=by
 apply dist_eq_zero.mp
 have h:=euclid_mix (mix t x y) x y t
 rw [dist_comm _ x,dist_mix_left ht,dist_mix_right ht] at h
 exact sq_eq_zero_iff.mp (h.trans (by ring))
lemma dist_mix_sq_eq {t:ℝ} (ht:t∈Icc 0 1) (a x y:E):
  dist a (mix t x y)^2 =
   (1-t)*dist a x^2+t*dist a y^2-t*(1-t)*dist x y^2:=by
 rw [mix_eq_smul ht,euclid_mix]
lemma mix_real {t:ℝ} (ht:t∈Icc 0 1) (x y:ℝ):
  mix t x y=(1-t)*x+t*y:=mix_eq_smul ht x y
variable {Y:Type*} [MetricSpace Y]
namespace Extension
structure Point (E Y:Type*) where
 x:E
 y:Y
 k:ℝ
private def Ok (L:ℝ) (p q:Point E Y):Prop:=
 dist p.y q.y ^2≤(L^2*dist p.x q.x ^2+q.k)+p.k
private def Compatible (L:ℝ) (s:Set (Point E Y)):Prop:=
 ∀ p∈s, ∀ q∈s,Ok L p q
variable {L:ℝ} {s:Set (Point E Y)}
private def MaxGraph (L:ℝ) (s:Set (Point E Y)):Prop:=
 Maximal (Compatible (E:=E) (Y:=Y) L) s
section
omit [InnerProductSpace ℝ E]
private lemma Ok.symm {p q:Point E Y} (h:Ok L p q):Ok L q p:=by
 unfold Ok
 rw [dist_comm,dist_comm q.x,add_right_comm]
 exact h
private lemma maximal (h:Compatible L s):
  ∃ u,s⊆u∧MaxGraph L u:=by
 refine zorn_subset_nonempty {s | Compatible L s} ?_ s h
 intro c hc hch _
 refine ⟨⋃₀ c, ?_,fun _ h => subset_sUnion_of_mem h⟩
 rintro p ⟨a,ha,hp⟩ q ⟨b,hb,hq⟩
 obtain ⟨t,ht,hat,hbt⟩:=hch.directedOn a ha b hb
 exact hc ht p (hat hp) q (hbt hq)
private lemma addPoint (h:MaxGraph L s) (p:Point E Y)
  (hp:Ok L p p) (hok : ∀ q∈s,Ok L p q):p∈s:=by
 have hc:Compatible L (insert p s):=by
  rintro q (rfl|hq) r (rfl|hr)
  · exact hp
  · exact hok r hr
  · exact (hok q hq).symm
  · exact h.1 q hq r hr
 rw [Maximal.eq_of_subset h hc (subset_insert ..)]
 exact mem_insert _ _
end
variable [CAT0 Y]
private def cost (L:ℝ) (a:E) (p:Point E Y):ℝ:=
 L^2*dist a p.x^2+p.k
private def blend (L:ℝ) (p q:Point E Y) (t:ℝ):Point E Y:=
 ⟨mix t p.x q.x,mix t p.y q.y,
  (1-t)*p.k+t*q.k+t*(1-t)*(L^2*dist p.x q.x^2-dist p.y q.y^2)⟩
private lemma cost_blend (a:E) (L:ℝ) (p q:Point E Y) {t:ℝ}
  (ht:t∈Icc 0 1):
  cost L a (blend L p q t) =
   (1-t)*cost L a p+t*cost L a q-t*(1-t)*dist p.y q.y^2:=by
 simp only [blend,cost,dist_mix_sq_eq ht]
 ring
private lemma Ok.blend {r p q:Point E Y} {t:ℝ} (ht:t∈Icc 0 1)
  (hp:Ok L r p) (hq:Ok L r q):
  Ok L r (blend L p q t):=by
 change dist r.y p.y^2≤cost L r.x p+r.k at hp
 change dist r.y q.y^2≤cost L r.x q+r.k at hq
 change dist r.y (mix t p.y q.y)^2≤cost L r.x (Extension.blend L p q t)+r.k
 rw [cost_blend _ _ _ _ ht]
 linarith only [dist_mix_sq_le ht r.y p.y q.y,
  mul_le_mul_of_nonneg_left hp (in_flip ht).1,mul_le_mul_of_nonneg_left hq ht.1]
private lemma blend_mem (h:MaxGraph L s) {p q:Point E Y}
  (hp:p∈s) (hq:q∈s) {t:ℝ} (ht:t∈Icc 0 1):
  blend L p q t∈s:=by
 have hok (r) (hr:r∈s):Ok L (blend L p q t) r:=
  (Ok.blend ht (h.1 r hr p hp) (h.1 r hr q hq)).symm
 exact addPoint h _ (Ok.blend ht (hok p hp) (hok q hq)) hok
variable [CompleteSpace Y] [Nonempty Y]
private lemma full (h:MaxGraph L s) (a:E) : ∃ b,(⟨a,b,0⟩:Point E Y)∈s:=by
 by_cases he:s.Nonempty
 swap
 · let b:Y:=Classical.ofNonempty
   exact ⟨b,addPoint h _ (by simp [Ok]) (fun q hq => False.elim (he ⟨q,hq⟩))⟩
 have:=he.to_subtype
 have hb (p:s):0≤cost L a p.val:=by
  refine add_nonneg (by positivity) ?_
  have g:=h.1 _ p.property _ p.property
  rw [Ok,dist_self,dist_self] at g
  linarith only [g]
 obtain ⟨b,_,hx⟩:=exists_center (fun p:s => p.val.y) (fun p => cost L a p.val)
  ⟨0,by rintro _ ⟨p,rfl⟩; exact hb p⟩
  (fun p q _ ht => ⟨⟨_,blend_mem h p.property q.property ht⟩,(cost_blend _ _ _ _ ht).le⟩)
 refine ⟨b,addPoint h _ (by simp [Ok]) ?_⟩
 intro q hq
 change dist b q.y^2≤cost L a q+0
 rw [add_zero]
 exact (le_add_of_nonneg_left (le_ciInf hb)).trans (hx ⟨q,hq⟩)
omit [InnerProductSpace ℝ E] [CAT0 Y] [CompleteSpace Y] [Nonempty Y] in
private lemma ok_iff {a a':E} {b b':Y} (hL:0≤L):
  Ok L (⟨a,b,0⟩:Point E Y) ⟨a',b',0⟩ ↔ dist b b'≤L*dist a a':=by
 simp only [Ok,add_zero, ← mul_pow]
 exact sq_le_sq₀ dist_nonneg (mul_nonneg hL dist_nonneg)
end Extension
variable [CAT0 Y] [CompleteSpace Y] [Nonempty Y]
open Extension in
lemma kirszbraun {ι:Type*} (x:ι → E) (y:ι → Y) {L:ℝ} (hL:0≤L)
  (h : ∀ i j,dist (y i) (y j)≤L*dist (x i) (x j)):
  ∃ f:E → Y,(∀ a b,dist (f a) (f b)≤L*dist a b) ∧ ∀ i,f (x i)=y i:=by
 obtain ⟨s,hs,hm⟩:=Extension.maximal (s:=range (fun i => (⟨x i,y i,0⟩:Point E Y))) (L:=L) (by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (ok_iff hL).mpr (h i j))
 choose f hf using full hm
 refine ⟨f,(fun a b => (ok_iff hL).mp (hm.1 _ (hf a) _ (hf b))),fun i => ?_⟩
 simpa using (ok_iff hL).mp (hm.1 _ (hf (x i)) ⟨x i,y i,0⟩ (hs ⟨i,rfl⟩))
end CurveBSD.BSD.CAT
section
open CurveBSD Filter
namespace CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X]
theorem in_div {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : s/t ∈ Icc 0 1 := by
  refine ⟨div_nonneg hs (hs.trans hst), ?_⟩
  rcases (hs.trans hst).eq_or_lt with ht|ht
  · simp [← ht]
  exact (div_le_one ht).mpr hst
lemma cauchy_of_dist_small {f:ℝ → X}
  (h : ∀ ε>0, ∀ᶠ s in atTop, ∀ t≥s,dist (f s) (f t)<ε):
  Cauchy (map f atTop):=by
 rw [cauchy_map_iff',Metric.uniformity_basis_dist.tendsto_right_iff]
 intro ε hε
 filter_upwards [tendsto_fst.eventually (h ε hε),tendsto_snd.eventually (h ε hε)] with ⟨s,t⟩ hs ht
 change dist (f s) (f t)<ε
 rcases le_total s t with a|a
 · exact hs _ a
 rw [dist_comm]
 exact ht _ a
lemma convergence_mono {f:ℝ → ℝ} {M:ℝ}
  (h : ∀ s>0, ∀ t≥s,f s≤f t) (hM : ∀ t>0,f t≤M):
  ∃ a,Tendsto f atTop (𝓝 a):=by
 refine ⟨sSup (f '' Ioi 0),tendsto_order.mpr ⟨?_,?_⟩⟩
 · intro b hb
   obtain ⟨_,⟨s,hs,rfl⟩,hbs⟩:=exists_lt_of_lt_csSup (nonempty_Ioi.image _) hb
   filter_upwards [eventually_ge_atTop s] with t ht using hbs.trans_le (h s hs t ht)
 · intro b hb
   have bd:BddAbove (f '' Ioi 0):=⟨M,by rintro _ ⟨t,ht,rfl⟩; exact hM t ht⟩
   filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (le_csSup bd ⟨t,ht,rfl⟩).trans_lt hb
lemma slope_eq {f g:ℝ → ℝ} {C a:ℝ}
  (hf:Tendsto (fun t => f t/t) atTop (𝓝 a))
  (h : ∀ᶠ t in atTop, |f t-g t| ≤ C):
  Tendsto (fun t => g t/t) atTop (𝓝 a):=by
 have hC:Tendsto (fun t => C/t) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
 have hl:=hf.sub hC
 have hu:=hf.add hC
 rw [sub_zero] at hl; rw [add_zero] at hu
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_ <;>
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t h ht
 · rw [← sub_div]
   exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (by linarith [(abs_le.mp h).2])) ht
 · rw [← add_div]
   exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h).1]) ht
def Ray (v : ℝ → X) (speed : ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → dist (v s) (v t) = |s-t| * speed
namespace Ray
variable {v:ℝ → X} {p:ℝ} (hv:Ray v p)
variable {s t:ℝ}
include hv
lemma dist_zero (ht:0≤t):dist (v 0) (v t)=t*p:=by
 rw [hv le_rfl ht,zero_sub,abs_neg,abs_of_nonneg ht]
lemma dist_one:dist (v 0) (v 1)=p:=by rw [hv.dist_zero zero_le_one,one_mul]
lemma nonneg:0≤p:=hv.dist_one ▸ dist_nonneg
lemma slope (x:X):
  Tendsto (fun t => dist x (v t)/t) atTop (𝓝 p):=by
 apply slope_eq (f:=fun t => dist (v 0) (v t))
 · apply tendsto_const_nhds.congr'
   filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
   rw [hv.dist_zero ht.le,mul_div_cancel_left₀ _ ht.ne']
 · exact Eventually.of_forall fun t => abs_dist_sub_le (v 0) x (v t)
theorem shift (hs : 0 ≤ s) : Ray (fun t => v (s+t)) p := by
  intro t u ht hu
  rw [hv (add_nonneg hs ht) (add_nonneg hs hu), add_sub_add_left_eq_sub]
lemma radial (hs:s∈Icc 0 1) (ht:0≤t):
  IsMix s (v 0) (v t) (v (s*t)):=by
 have hn:=mul_nonneg hs.1 ht
 constructor
 · rw [hv.dist_zero hn,hv.dist_zero ht,mul_assoc]
 · rw [hv hn ht,abs_sub_comm,show t-s*t=(1-s)*t by ring,
    abs_of_nonneg (mul_nonneg (in_flip hs).1 ht),hv.dist_zero ht,mul_assoc]
theorem radial_div (hs : 0 ≤ s) (hst : s ≤ t) :
    IsMix (s/t) (v 0) (v t) (v s) := by
  rcases (hs.trans hst).eq_or_lt with rfl|ht
  · simp [hs.antisymm' hst]
  simpa only [div_mul_cancel₀ _ ht.ne'] using hv.radial (in_div hs hst) ht.le
variable [Busemann X]
theorem short {w : ℝ → X} {q C : ℝ} (hw : Ray w q)
    (h : ∀ᶠ t in atTop, dist (v t) (w t) ≤ C) (hs : 0 ≤ s) :
    dist (v s) (w s) ≤ dist (v 0) (w 0) := by
  have hu : Tendsto (fun t => s/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hl := ((hu.const_sub 1).mul_const (dist (v 0) (w 0))).add (hu.mul_const C)
  rw [sub_zero, one_mul, zero_mul, add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [h, eventually_ge_atTop s] with t h ht
  exact (Busemann.dist_mix_mix_le (in_div hs ht) (hv.radial_div hs ht) (hw.radial_div hs ht)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (in_div hs ht).1))
theorem unique {w : ℝ → X} {q C : ℝ} (hw : Ray w q) (h0 : v 0 = w 0)
    (h : ∀ᶠ t in atTop, dist (v t) (w t) ≤ C) (hs : 0 ≤ s) : v s = w s := by
  simpa [h0] using hv.short hw h hs
end Ray
structure Direction (X:Type*) [MetricSpace X] where
 flow (x:X) (t:ℝ):X
 speed:ℝ
 ray (x:X):Ray (flow x) speed
 start (x:X) {t}:t≤0 → flow x t=x
 short (x y:X) (t:ℝ):dist (flow x t) (flow y t)≤dist x y
namespace Direction
variable (D E:Direction X) {s t:ℝ}
@[simp] theorem flow_zero (x:X):D.flow x 0=x:=D.start x le_rfl
@[simp] theorem flow_max (x:X) (t:ℝ):D.flow x (max t 0)=D.flow x t:=by
 rcases le_total 0 t with h|h
 · rw [max_eq_left h]
 rw [max_eq_right h,flow_zero,D.start x h]
lemma speed_nonneg [Nonempty X]:0≤D.speed:=(D.ray (Classical.ofNonempty)).nonneg
lemma dist_flow (x:X) (ht:0≤t):dist x (D.flow x t)=t*D.speed:=by
 simpa using (D.ray x).dist_zero ht
@[simp] theorem dist_flow_one (x:X):dist x (D.flow x 1)=D.speed:=by
 simpa using D.dist_flow x zero_le_one
theorem flow_radial_div (x : X) (hs : 0 ≤ s) (hst : s ≤ t) :
    IsMix (s/t) x (D.flow x t) (D.flow x s) := by
  simpa using (D.ray x).radial_div hs hst
instance:Zero (Direction X):=⟨{
 flow x _:=x
 speed:=0
 ray _ _ _ _ _:=by simp
 start _ _ _:=rfl
 short _ _ _:=le_rfl
}⟩
@[simp] theorem zero_flow (x:X) (t:ℝ):(0:Direction X).flow x t=x:=rfl
@[simp] theorem zero_speed:(0:Direction X).speed=0:=rfl
variable [Busemann X]
theorem flow_add (x : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D.flow x (s+t) = D.flow (D.flow x s) t := by
  refine ((D.ray x).shift hs).unique (D.ray _) (by simp)
    (C:=2*(s*D.speed)) ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  apply (dist_triangle _ (D.flow x u) _).trans
  rw [D.ray x (add_nonneg hs hu) hu, add_sub_cancel_right, abs_of_nonneg hs, two_mul]
  exact add_le_add le_rfl ((D.short ..).trans (D.dist_flow _ hs).le)
lemma ext (x:X) (h : ∀ t≥0,D.flow x t=E.flow x t):D=E:=by
 have hs:D.speed=E.speed:=by
  rw [← D.dist_flow_one x, ← E.dist_flow_one x,h 1 zero_le_one]
 have hf:D.flow=E.flow:=by
  funext y t
  rcases le_total t 0 with ht|ht
  · rw [D.start _ ht,E.start _ ht]
  refine (D.ray y).unique (E.ray y) (by simp)
   (C:=dist y x+dist x y) ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply (dist_triangle _ (D.flow x t) _).trans
  apply add_le_add (D.short ..)
  rw [h _ ht]
  apply E.short
 cases D; cases E; congr
end Direction
variable [Busemann X]
lemma dist_mix_left_change (x x' y:X) (t:ℝ):
  dist (mix t x y) (mix t x' y)≤dist x x':=by
 have h:=dist_mix_mix_le (clip_mem t) x y x' y
 rw [mix_clip,mix_clip,dist_self,mul_zero,add_zero] at h
 exact h.trans (mul_le_of_le_one_left dist_nonneg (in_flip (clip_mem t)).2)
lemma dist_mix_right_le {t:ℝ} (ht:t∈Icc 0 1) (x y y':X):
  dist (mix t x y) (mix t x y')≤t*dist y y':=by
 simpa using dist_mix_mix_le ht x y x y'
def ApproxRay (o:X) (v:ℝ → X):Prop:=
 ∀ ε>0, ∀ᶠ s in atTop, ∀ t≥s,dist (v s) (mix (s/t) o (v t))/s<ε
namespace ApproxRay
variable {o:X} {v:ℝ → X}
lemma of_cost (cost:ℝ → ℝ) {C:ℝ} (hC : ∀ t>0,cost t≤C)
  (h : ∀ s>0, ∀ t≥s,
   (dist (v s) (mix (s/t) o (v t))/s)^2≤cost t-cost s):
  ApproxRay o v:=by
 obtain ⟨c,hc⟩:=convergence_mono (fun s hs t ht =>
  sub_nonneg.mp ((sq_nonneg _).trans (h s hs t ht))) hC
 have ub (s:ℝ) (hs:0<s):cost s≤c:=by
  apply ge_of_tendsto hc
  filter_upwards [eventually_ge_atTop s] with t ht
  exact sub_nonneg.mp ((sq_nonneg _).trans (h s hs t ht))
 intro ε hε
 filter_upwards [hc.eventually (lt_mem_nhds (sub_lt_self c (pow_pos hε 2))),
  eventually_gt_atTop (0:ℝ)] with s hc hs t ht
 change c-ε^2<cost s at hc
 apply (sq_lt_sq₀ (div_nonneg dist_nonneg hs.le) hε.le).mp
 exact (h s hs t ht).trans_lt (by linarith [ub t (hs.trans_le ht)])
lemma rebase (hv:ApproxRay o v) (x:X):ApproxRay x v:=by
 intro ε hε
 have hlim:Tendsto (fun s => dist o x/s) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_id
 filter_upwards [hv _ (half_pos hε),hlim.eventually (gt_mem_nhds (half_pos hε)),
  eventually_ge_atTop (0:ℝ)] with s hv h hs t ht
 calc
  _≤(dist (v s) (mix (s/t) o (v t))+dist o x)/s:=by
   apply div_le_div_of_nonneg_right _ hs
   exact (dist_triangle ..).trans (add_le_add le_rfl (dist_mix_left_change ..))
  _<_:=by
   rw [add_div]
   exact lt_of_lt_of_eq (add_lt_add (hv t ht) h) (add_halves ε)
variable [CompleteSpace X]
private lemma proj_limit (hv:ApproxRay o v) {r:ℝ} (hr:0≤r):
  ∃ z,Tendsto (fun t => mix (r/t) o (v t)) atTop (𝓝 z):=by
 rcases hr.eq_or_lt with rfl|hr
 · exact ⟨o,by simp⟩
 apply cauchy_map_iff_exists_tendsto.mp
 apply cauchy_of_dist_small
 intro ε hε
 filter_upwards [hv _ (div_pos hε hr),eventually_ge_atTop r] with s hv hs t ht
 have hs':=hr.trans_le hs
 rw [show r/t=r/s*(s/t) by field_simp,
  ← mix_comp (in_div hr.le hs) (in_div hs'.le ht)]
 refine (dist_mix_right_le (in_div hr.le hs) ..).trans_lt ?_
 rw [div_mul_eq_mul_div,mul_div_assoc]
 exact (lt_div_iff₀' hr).mp (hv t ht)
lemma exists_direction (hv:ApproxRay o v):
  ∃ D:Direction X, ∀ x r,0≤r →
   Tendsto (fun t => mix (r/t) x (v t)) atTop (𝓝 (D.flow x r)):=by
 choose f hf using fun x (r:ℝ) =>
  (hv.rebase x).proj_limit (le_max_right r 0)
 have hf' (x:X) (r:ℝ) (hr:0≤r):
   Tendsto (fun t => mix (r/t) x (v t)) atTop (𝓝 (f x r)):=
  by simpa only [max_eq_left hr] using hf x r
 let p:=dist o (f o 1)
 have hp:Tendsto (fun t => dist o (v t)/t) atTop (𝓝 p):=by
  apply ((tendsto_const_nhds (x:=o)).dist (hf' o 1 zero_le_one)).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [dist_mix_left (in_div zero_le_one ht),div_mul_eq_mul_div,one_mul]
 refine ⟨⟨f,p, ?_, ?_, ?_⟩,hf'⟩
 · intro x r s hr hs
   have hx:Tendsto (fun t => dist x (v t)/t) atTop (𝓝 p):=
    slope_eq hp (Eventually.of_forall fun t => abs_dist_sub_le o x (v t))
   apply tendsto_nhds_unique ((hf' x r hr).dist (hf' x s hs))
   apply (hx.const_mul |r-s|).congr'
   filter_upwards [eventually_ge_atTop r,eventually_ge_atTop s] with t ht ht'
   rw [dist_mix_mix (in_div hr ht) (in_div hs ht'), ← sub_div,
    abs_div,abs_of_nonneg (hr.trans ht),div_mul_eq_mul_div,mul_div_assoc]
 · intro x r hr
   apply tendsto_nhds_unique (hf x r)
   simp [max_eq_right hr]
 · intro x y r
   exact le_of_tendsto ((hf x r).dist (hf y r))
    (Eventually.of_forall fun _ => dist_mix_left_change ..)
def dir (hv:ApproxRay o v):Direction X:=
 hv.exists_direction.choose
lemma project (hv:ApproxRay o v) (x:X) {r:ℝ} (hr:0≤r):
  Tendsto (fun t => mix (r/t) x (v t)) atTop (𝓝 (hv.dir.flow x r)):=
 hv.exists_direction.choose_spec x r hr
lemma capture (hv:ApproxRay o v) (x:X):
  Tendsto (fun t => dist (v t) (hv.dir.flow x t)/t) atTop (𝓝 0):=by
 refine tendsto_order.mpr ⟨fun a ha => ?_,fun ε hε => ?_⟩
 · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
   exact ha.trans_le (div_nonneg dist_nonneg ht)
 · filter_upwards [hv.rebase x _ (half_pos hε),eventually_ge_atTop (0:ℝ)] with s h hs
   apply lt_of_le_of_lt _ (half_lt_self hε)
   apply le_of_tendsto (((tendsto_const_nhds (x:=v s)).dist (hv.project x hs)).div_const s)
   filter_upwards [eventually_ge_atTop s] with t ht using (h t ht).le
end ApproxRay
variable {v:ℝ → X} {p:ℝ}
lemma Ray.approx (hv:Ray v p):ApproxRay (v 0) v:=by
 intro ε hε
 filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs t ht
 rw [← (hv.radial_div hs ht).eq_mix (in_div hs ht),dist_self,zero_div]
 exact hε
section
variable [CompleteSpace X]
def Ray.dir (hv:Ray v p):Direction X:=
 hv.approx.dir
lemma Ray.dir_flow (hv:Ray v p) {t:ℝ} (ht:0≤t):
  hv.dir.flow (v 0) t=v t:=by
 apply tendsto_nhds_unique (hv.approx.project (v 0) ht)
 apply tendsto_const_nhds.congr'
 filter_upwards [eventually_ge_atTop t] with s hs
 exact (hv.radial_div ht hs).eq_mix (in_div ht hs)
@[simp] theorem Ray.dir_speed (hv:Ray v p):hv.dir.speed=p:=by
 rw [← hv.dir.dist_flow_one (v 0),hv.dir_flow zero_le_one,hv.dist_one]
@[simp] theorem Direction.dir_ray (D:Direction X) (x:X):(D.ray x).dir=D:=by
 refine Direction.ext _ _ x fun t ht => ?_
 simpa only [flow_zero] using (D.ray x).dir_flow ht
end
namespace Direction
variable (D E:Direction X) {s t:ℝ}
theorem dist_project (x y : X) (hs : 0 ≤ s) (ht : s ≤ t) :
    dist (D.flow x s) (mix (s/t) x (D.flow y t)) ≤ (s/t) * dist x y := by
  rw [(D.flow_radial_div x hs ht).eq_mix (in_div hs ht)]
  exact (dist_mix_right_le (in_div hs ht) ..).trans
    (mul_le_mul_of_nonneg_left (D.short ..) (in_div hs ht).1)
theorem project (x y : X) (hs : 0 ≤ s) :
    Tendsto (fun t => mix (s/t) x (D.flow y t)) atTop (𝓝 (D.flow x s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hu : Tendsto (fun t => (s/t) * dist x y) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=s)).div_atTop tendsto_id).mul_const (dist x y))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [dist_comm]
  exact D.dist_project x y hs ht
lemma dist_div_mono (x:X) (hs:0<s) (ht:s≤t):
  dist (D.flow x s) (E.flow x s)/s≤dist (D.flow x t) (E.flow x t)/t:=by
 rw [div_le_iff₀' hs, ← mul_div_assoc, ← div_mul_eq_mul_div]
 simpa using Busemann.dist_mix_mix_le (in_div hs.le ht)
  (D.flow_radial_div x hs.le ht) (E.flow_radial_div x hs.le ht)
omit [Busemann X] in
lemma dist_perturb (x y x' y':X):
  |dist x y-dist x' y'| ≤ dist x x'+dist y y':=by
 refine (abs_sub_le _ (dist x' y) _).trans (add_le_add (abs_dist_sub_le ..) ?_)
 rw [dist_comm x',dist_comm x']
 exact abs_dist_sub_le ..
variable [Nonempty X]
lemma dist_exists:
  ∃ d, ∀ x y:X,Tendsto (fun t => dist (D.flow x t) (E.flow y t)/t) atTop (𝓝 d):=by
 let o:X:=Classical.ofNonempty
 obtain ⟨d,h⟩:=convergence_mono (f:=fun t => dist (D.flow o t) (E.flow o t)/t)
  (fun _ hs _ ht => dist_div_mono D E o hs ht) (M:=D.speed+E.speed) (by
   intro t ht
   rw [div_le_iff₀' ht,mul_add, ← D.dist_flow o ht.le, ← E.dist_flow o ht.le,dist_comm o]
   exact dist_triangle ..)
 refine ⟨d,fun x y => slope_eq h (Eventually.of_forall fun t =>
  (dist_perturb ..).trans (add_le_add (D.short o x t) (E.short o y t)))⟩
instance:Dist (Direction X) where
 dist D E:=(dist_exists D E).choose
lemma dist_lim (x y:X):
  Tendsto (fun t => dist (D.flow x t) (E.flow y t)/t) atTop (𝓝 (dist D E)):=
 (dist_exists D E).choose_spec x y
lemma dist_flow_le (x:X) (ht:0≤t):
  dist (D.flow x t) (E.flow x t)≤t*dist D E:=by
 rcases ht.eq_or_lt with rfl|ht
 · simp
 rw [← div_le_iff₀' ht]
 apply ge_of_tendsto (dist_lim D E x x)
 filter_upwards [eventually_ge_atTop t] with s hs using dist_div_mono D E x ht hs
lemma dist_le (x:X) {c:ℝ} (h : ∀ t>0,dist (D.flow x t) (E.flow x t)≤t*c):
  dist D E≤c:=by
 apply le_of_tendsto (dist_lim D E x x)
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (div_le_iff₀' ht).mpr (h t ht)
instance:MetricSpace (Direction X) where
 dist_self D:=by
  let x:X:=Classical.ofNonempty
  exact tendsto_nhds_unique (dist_lim D D x x) (by simp)
 dist_comm D E:=by
  let x:X:=Classical.ofNonempty
  apply tendsto_nhds_unique (dist_lim D E x x)
  exact (dist_lim E D x x).congr fun _ => by rw [dist_comm]
 dist_triangle D E F:=by
  let x:X:=Classical.ofNonempty
  refine dist_le D F x fun t ht => ?_
  rw [mul_add]
  exact (dist_triangle ..).trans (add_le_add (dist_flow_le D E x ht.le)
   (dist_flow_le E F x ht.le))
 eq_of_dist_eq_zero {D E} h:=by
  let x:X:=Classical.ofNonempty
  exact Direction.ext D E x fun t ht => by simpa [h] using dist_flow_le D E x ht
@[simp] theorem dist_zero:dist D 0=D.speed:=by
 let x:X:=Classical.ofNonempty
 exact tendsto_nhds_unique (dist_lim D 0 x x) ((D.ray x).slope x |>.congr fun _ => by
  rw [dist_comm,zero_flow])
@[simp] theorem zero_dist:dist 0 D=D.speed:=by rw [dist_comm,dist_zero]
@[simp] theorem speed_eq_zero:D.speed=0 ↔ D=0:=by rw [← dist_zero,dist_eq_zero]
lemma uniformContinuous_flow (x:X) (t:ℝ):
  UniformContinuous (fun D:Direction X => D.flow x t):=by
 rw [Metric.uniformContinuous_iff]
 intro ε hε
 rcases le_or_gt t 0 with h|h
 · exact ⟨_,hε,fun D E _ => by simpa [D.start x h,E.start x h]⟩
 exact ⟨_,div_pos hε h,fun D E hst =>
  (dist_flow_le D E x h.le).trans_lt ((lt_div_iff₀' h).mp hst)⟩
instance [CompleteSpace X]:CompleteSpace (Direction X) where
 complete:=by
  intro l hl
  let x:X:=Classical.ofNonempty
  have:=hl.1
  choose v hv using fun t =>
   cauchy_map_iff_exists_tendsto.mp (hl.map (uniformContinuous_flow x t))
  have hz:v 0=x:=tendsto_nhds_unique (hv 0) (by simp)
  have hr:Ray v (dist x (v 1)):=by
   intro s t hs ht
   apply tendsto_nhds_unique ((hv s).dist (hv t))
   refine ((tendsto_const_nhds.dist (hv 1)).const_mul |s-t|).congr fun D => ?_
   rw [dist_flow_one,D.ray x hs ht]
  refine ⟨hr.dir,tendsto_id'.mp (Metric.tendsto_nhds.mpr ?_)⟩
  intro ε hε
  obtain ⟨S,hS,h⟩:=(Metric.cauchy_iff.mp hl).2 _ (half_pos hε)
  filter_upwards [hS] with D hD
  refine lt_of_le_of_lt (dist_le D hr.dir (v 0) ?_) (half_lt_self hε)
  intro t ht
  rw [hr.dir_flow ht.le,hz]
  apply le_of_tendsto ((tendsto_const_nhds (x:=D.flow x t)).dist (hv t))
  filter_upwards [hS] with E hE
  exact (dist_flow_le D E x ht.le).trans (mul_le_mul_of_nonneg_left (h D hD E hE).le ht.le)
end Direction
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X]
variable [Busemann X]
variable {v:ℝ → X} {p:ℝ}
open CurveBSD.BSD.CAT.Direction
variable (D E:Direction X) {s t:ℝ}
variable [Nonempty X]
lemma Filter.Tendsto.directionFlow {ι:Type*} {l:Filter ι}
  {d:ι → Direction X} {f:ι → X} {r:ι → ℝ} {D:Direction X} {x:X} {t:ℝ}
  (hd:Tendsto d l (𝓝 D)) (hf:Tendsto f l (𝓝 x)) (hr:Tendsto r l (𝓝 t)):
  Tendsto (fun i => (d i).flow (f i) (r i)) l (𝓝 (D.flow x t)):=by
 rw [tendsto_iff_dist_tendsto_zero]
 have hm:=hr.max (tendsto_const_nhds (x:=(0:ℝ)))
 have hu:=(hf.dist (tendsto_const_nhds (x:=x))).add
  ((hm.mul (hd.dist (tendsto_const_nhds (x:=D)))).add
   ((hm.sub_const (max t 0)).abs.mul_const D.speed))
 simp only [dist_self,mul_zero,sub_self,abs_zero,zero_mul,add_zero] at hu
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  (fun _ => dist_nonneg) (fun i => ?_)
 rw [← flow_max _ _ (r i), ← flow_max _ _ t]
 refine (dist_triangle ..).trans (add_le_add ((d i).short ..) ?_)
 refine (dist_triangle ..).trans (add_le_add
  (dist_flow_le _ D x (le_max_right ..))
  (D.ray x (le_max_right ..) (le_max_right ..)).le)
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X]
variable [Busemann X]
variable {v:ℝ → X} {p:ℝ}
namespace Direction
variable (D E:Direction X) {s t:ℝ}
variable [Nonempty X]
end Direction
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X]
variable [Busemann X]
variable {v:ℝ → X} {p:ℝ}
open CurveBSD.BSD.CAT.Direction
variable (D E:Direction X) {s t:ℝ}
variable [Nonempty X]
lemma Continuous.directionFlow {ι:Type*} [TopologicalSpace ι]
  {d:ι → Direction X} {f:ι → X} {r:ι → ℝ}
  (hd:Continuous d) (hf:Continuous f) (hr:Continuous r):
  Continuous (fun i => (d i).flow (f i) (r i)):=
 continuous_iff_continuousAt.mpr fun i =>
  (hd.tendsto i).directionFlow (hf.tendsto i) (hr.tendsto i)
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X]
variable [Busemann X]
variable {v:ℝ → X} {p:ℝ}
namespace Direction
variable (D E:Direction X) {s t:ℝ}
variable [Nonempty X]
lemma continuous_speed:Continuous (fun D:Direction X => D.speed):=by
 simpa using (continuous_id' (X:=Direction X)).dist (continuous_const (y:=0))
end Direction
end CurveBSD.BSD.CAT
end
section
open CurveBSD Filter
namespace CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [CAT0 X]
lemma quad_mix {t:ℝ} (ht:t∈Icc 0 1) (a b x y:X):
  dist (mix t a x) (mix t b y)^2 ≤
   (1-t)^2*dist a b^2+t^2*dist x y^2 -
   t*(1-t)*(dist a x^2-dist b x^2-dist a y^2+dist b y^2):=by
 refine (dist_mix_sq_le ht ..).trans ?_
 rw [dist_comm _ b,dist_comm _ y]
 refine (sub_le_sub_right (add_le_add
  (mul_le_mul_of_nonneg_left (dist_mix_sq_le ht b a x) (in_flip ht).1)
  (mul_le_mul_of_nonneg_left (dist_mix_sq_le ht y a x) ht.1)) _).trans ?_
 rw [dist_comm b a,dist_comm y a,dist_comm y x]
 exact le_of_eq (by ring)
lemma quad (a b x y:X):
  dist a x^2-dist b x^2-dist a y^2+dist b y^2 ≤
   2*dist a b*dist x y:=by
 by_cases hab:a=b
 · simp [hab]
 by_cases hxy:x=y
 · rw [hxy,dist_self]
   exact le_of_eq (by ring)
 have hp:=dist_pos.mpr hab
 have hq:=dist_pos.mpr hxy
 let t:=dist a b/(dist a b+dist x y)
 have ht0:0<t:=div_pos hp (add_pos hp hq)
 have ht1:t<1:=(div_lt_one (add_pos hp hq)).mpr (lt_add_of_pos_right _ hq)
 have h:=quad_mix ⟨ht0.le,ht1.le⟩ a b x y
 have h:=sub_nonneg.mp ((sq_nonneg _).trans h)
 apply le_of_mul_le_mul_right ?_ (mul_pos ht0 (sub_pos.mpr ht1))
 rw [mul_comm]
 refine h.trans (le_of_eq ?_)
 dsimp [t]
 have:=add_pos hp hq
 field_simp
 ring
lemma quad_abs (a b x y:X):
  |dist a x^2-dist b x^2-dist a y^2+dist b y^2| ≤
   2*dist a b*dist x y:=by
 refine abs_le.mpr ⟨?_,quad ..⟩
 rw [dist_comm x y]
 linarith only [quad a b y x]
namespace Direction
variable (D E:Direction X) {s t:ℝ}
def q (o x:X) (t:ℝ):ℝ:=
 (dist x (D.flow o t)^2-t^2*D.speed^2)/(2*t)
def bus (o x:X):ℝ:=limUnder atTop (D.q o x)
omit [CAT0 X] in
lemma q_anti (o x:X) (hs:0<s) (ht:s≤t):
  D.q o x t≤D.q o x s:=by
 have hp:0<t:=hs.trans_le ht
 have h:=dist_triangle x (D.flow o s) (D.flow o t)
 rw [D.ray o hs.le hp.le,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)] at h
 rw [q,q,div_le_div_iff₀ (mul_pos (by norm_num) hp) (mul_pos (by norm_num) hs)]
 linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h 2) hs.le,
  mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (dist x (D.flow o s)-s*D.speed))]
omit [CAT0 X] in
lemma q_lb (o x:X) (ht:0<t):
  -D.speed*dist o x≤D.q o x t:=by
 have:Nonempty X:=⟨o⟩
 rw [q,le_div_iff₀ (mul_pos (by norm_num) ht)]
 have h:=dist_triangle o x (D.flow o t)
 rw [D.dist_flow o ht.le] at h
 linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ht.le D.speed_nonneg),
  sq_nonneg (dist x (D.flow o t)-t*D.speed)]
omit [CAT0 X] in
lemma q_lim (o x:X):
  Tendsto (D.q o x) atTop (𝓝 (D.bus o x)):=by
 obtain ⟨a,ha⟩:=convergence_mono (f:=fun t => -D.q o x t)
  (fun _ hs _ ht => neg_le_neg (D.q_anti _ _ hs ht)) (fun _ ht => neg_le_neg (D.q_lb _ _ ht))
 have h:Tendsto (D.q o x) atTop (𝓝 (-a)):=by simpa using ha.neg
 rwa [bus,h.limUnder_eq]
omit [CAT0 X] in
lemma bus_le_q (o x:X) (ht:0<t):D.bus o x≤D.q o x t:=by
 apply le_of_tendsto (D.q_lim o x)
 filter_upwards [eventually_ge_atTop t] with u hu using D.q_anti o x ht hu
omit [CAT0 X] in
@[simp] theorem bus_self (x:X):D.bus x x=0:=by
 apply tendsto_nhds_unique (D.q_lim x x)
 apply tendsto_const_nhds.congr'
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 rw [q,D.dist_flow _ ht,mul_pow,sub_self,zero_div]
theorem prox (o x : X) (hs : 0 ≤ s) :
    dist x (D.flow o s) ^ 2 ≤ dist x o ^ 2 + 2*s*D.bus o x + s^2 * D.speed^2 := by
  refine ge_of_tendsto ((((D.q_lim o x).const_mul (2*s)).const_add _).add_const _) ?_
  filter_upwards [eventually_gt_atTop s] with t h
  have ht := hs.trans_lt h
  refine ((D.flow_radial_div o hs h.le).dist_sq_le (in_div hs h.le) x).trans ?_
  rw [D.dist_flow o ht.le]
  calc
    _ = dist x o^2 + 2*s*D.q o x t + s^2 * D.speed^2 - s/t * dist x o^2 := by
      unfold q
      field_simp
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (div_nonneg hs ht.le) (sq_nonneg _))
lemma q_le (o x:X) (ht:0<t):
  D.q o x t≤D.bus o x+dist x o^2/(2*t):=by
 have h2:0<2*t:=by linarith
 rw [q,div_le_iff₀ h2,add_mul,div_mul_cancel₀ _ h2.ne']
 linarith only [D.prox o x ht.le]
lemma bus_mix (o x y:X) (hs:s∈Icc 0 1):
  D.bus o (mix s x y)≤(1-s)*D.bus o x+s*D.bus o y:=by
 apply le_of_tendsto_of_tendsto (D.q_lim ..)
  (((D.q_lim o x).const_mul (1-s)).add ((D.q_lim o y).const_mul s))
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 unfold q
 rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
 apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) ht)
 rw [dist_comm _ (D.flow o t),dist_comm x,dist_comm y]
 linarith only [dist_mix_sq_le hs (D.flow o t) x y,
  mul_nonneg (in_mul hs (in_flip hs)).1 (sq_nonneg (dist x y))]
lemma bus_mixed [Nonempty X] (o p x y:X):
  |(D.bus o x-D.bus o y)-(E.bus p x-E.bus p y)| ≤ dist x y*dist D E:=by
 apply le_of_tendsto_of_tendsto
  (((D.q_lim o x).sub (D.q_lim o y)).sub ((E.q_lim p x).sub (E.q_lim p y))).abs
  ((dist_lim D E o p).const_mul (dist x y))
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
 unfold q
 have h2:0<2*t:=by linarith
 rw [← sub_div, ← sub_div, ← sub_div,
  sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
  sub_sub_eq_add_sub,add_sub_right_comm,abs_div,abs_of_pos h2]
 refine (div_le_div_of_nonneg_right (quad_abs x y (D.flow o t) (E.flow p t)) h2.le).trans ?_
 exact le_of_eq (by field_simp)
lemma bus_sub (o x y:X):
  D.bus o x-D.bus o y=D.bus y x:=by
 have:Nonempty X:=⟨o⟩
 simpa [sub_eq_zero] using bus_mixed D D o y x y
lemma bus_add (o x y:X):
  D.bus o x+D.bus x y=D.bus o y:=by
 rw [← D.bus_sub o y x]
 ring
lemma bus_swap (x y:X):D.bus x y = -D.bus y x:=by
 linarith only [D.bus_add x y x,D.bus_self x]
lemma bus_abs (x y:X):
  |D.bus x y| ≤ D.speed*dist x y:=by
 have hl (a b:X) : -(D.speed*dist a b)≤D.bus a b:=by
  rw [← neg_mul]
  apply ge_of_tendsto (D.q_lim a b)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using D.q_lb a b ht
 refine abs_le.mpr ⟨hl .., ?_⟩
 rw [bus_swap,dist_comm]
 linarith only [hl y x]
@[simp] theorem zero_bus (x y:X):(0:Direction X).bus x y=0:=by
 simpa using (0:Direction X).bus_abs x y
lemma bus_diff [Nonempty X] (x y:X):
  |D.bus x y-E.bus x y| ≤ dist D E*dist x y:=by
 rw [mul_comm,dist_comm x y]
 simpa using bus_mixed D E x x y x
lemma bus_lipschitz (o x y:X):
  |D.bus o x-D.bus o y| ≤ D.speed*dist x y:=by
 rw [bus_sub,dist_comm]
 exact D.bus_abs ..
omit [CAT0 X] in
theorem bus_flow_self (x : X) (hs : 0 ≤ s) :
    D.bus x (D.flow x s) = -(s * D.speed^2) := by
  apply tendsto_nhds_unique (D.q_lim ..)
  have h0 : Tendsto (fun t => (s^2 * D.speed^2 / 2) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu := h0.const_add (-(s * D.speed^2))
  rw [add_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [q, D.ray x hs ht.le, mul_pow, sq_abs]
  field_simp
  ring
theorem bus_flow (o x : X) (hs : 0 ≤ s) :
    D.bus o (D.flow x s) = D.bus o x - s * D.speed^2 := by
  rw [← D.bus_add o x, D.bus_flow_self x hs, sub_eq_add_neg]
lemma bus_change [Nonempty X] (x y z w:X):
  |D.bus x y-E.bus z w| ≤
   dist D E*dist x y+E.speed*dist x z+E.speed*dist y w:=by
 rw [add_assoc]
 refine (abs_sub_le ..).trans (add_le_add (bus_diff D E x y) ?_)
 refine (abs_sub_le ..).trans (add_le_add ?_ (E.bus_lipschitz z y w))
 rw [E.bus_swap x y,E.bus_swap z y,neg_sub_neg,abs_sub_comm]
 apply E.bus_lipschitz
end Direction
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [CAT0 X]
open CurveBSD.BSD.CAT.Direction
variable (D E:Direction X) {s t:ℝ}
lemma Filter.Tendsto.directionBus [Nonempty X] {ι:Type*} {l:Filter ι}
  {d:ι → Direction X} {f g:ι → X} {D:Direction X} {x y:X}
  (hd:Tendsto d l (𝓝 D)) (hf:Tendsto f l (𝓝 x)) (hg:Tendsto g l (𝓝 y)):
  Tendsto (fun i => (d i).bus (f i) (g i)) l (𝓝 (D.bus x y)):=by
 rw [tendsto_iff_dist_tendsto_zero]
 have hu:=(((hd.dist (tendsto_const_nhds (x:=D))).mul (hf.dist hg)).add
  ((hf.dist (tendsto_const_nhds (x:=x))).const_mul D.speed)).add
  ((hg.dist (tendsto_const_nhds (x:=y))).const_mul D.speed)
 simp only [dist_self,zero_mul,mul_zero,add_zero] at hu
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  (fun _ => dist_nonneg) (fun _ => bus_change ..)
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [CAT0 X]
namespace Direction
variable (D E:Direction X) {s t:ℝ}
end Direction
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [CAT0 X]
open CurveBSD.BSD.CAT.Direction
variable (D E:Direction X) {s t:ℝ}
lemma Continuous.directionBus [Nonempty X]
  {ι:Type*} [TopologicalSpace ι]
  {d:ι → Direction X} {f g:ι → X}
  (hd:Continuous d) (hf:Continuous f) (hg:Continuous g):
  Continuous (fun i => (d i).bus (f i) (g i)):=
 continuous_iff_continuousAt.mpr fun i =>
  (hd.tendsto i).directionBus (hf.tendsto i) (hg.tendsto i)
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [CAT0 X]
namespace Direction
variable (D E:Direction X) {s t:ℝ}
omit [CAT0 X]
variable {ι:Type*} {l:Filter ι}
 {Y:ι → Type*} [∀ i,MetricSpace (Y i)] [∀ i,CAT0 (Y i)]
 (o x:X) {d : ∀ i,Direction (Y i)} {a b : ∀ i,Y i}
lemma bus_zoom_lim {c k:ι → ℝ} (hk : ∀ᶠ i in l,0<k i)
  (hs:Tendsto (fun i => c i*(k i*(d i).speed)) l (𝓝 D.speed))
  (hd : ∀ t≥0,Tendsto (fun i => c i*dist (b i) ((d i).flow (a i) (k i*t))) l
   (𝓝 (dist x (D.flow o t)))):
  Tendsto (fun i => (c i^2*k i)*(d i).bus (a i) (b i)) l (𝓝 (D.bus o x)):=by
 have hq (t:ℝ) (ht:0<t):
   Tendsto (fun i => (c i^2*k i)*(d i).q (a i) (b i) (k i*t)) l
    (𝓝 (D.q o x t)):=by
  apply ((((hd t ht.le).pow 2).sub ((hs.pow 2).const_mul (t^2))).div_const (2*t)).congr'
  filter_upwards [hk] with i hi
  unfold q
  field_simp
 have hl:Tendsto (fun t => D.q o x t-dist x o^2/(2*t)) atTop (𝓝 (D.bus o x)):=by
  have h0:Tendsto (fun t => dist x o^2/(2*t)) atTop (𝓝 0):=by
   simp only [← div_div]
   exact tendsto_const_nhds.div_atTop tendsto_id
  simpa using (D.q_lim o x).sub h0
 rw [tendsto_order]
 constructor
 · intro z hz
   obtain ⟨t,ht,hz⟩:=((eventually_gt_atTop (0:ℝ)).and ((tendsto_order.mp hl).1 z hz)).exists
   have h0:=hd 0 le_rfl
   simp only [mul_zero,flow_zero] at h0
   have h:=(tendsto_order.mp ((hq t ht).sub ((h0.pow 2).div_const (2*t)))).1 z hz
   filter_upwards [hk,h] with i hi h
   refine h.trans_le ?_
   rw [show (c i*dist (b i) (a i))^2/(2*t) =
     (c i^2*k i)*(dist (b i) (a i)^2/(2*(k i*t))) by field_simp,
    ← mul_sub]
   exact mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mpr ((d i).q_le _ _ (mul_pos hi ht))) (mul_nonneg (sq_nonneg _) hi.le)
 · intro z hz
   obtain ⟨t,ht,hz⟩:=((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_order.mp (D.q_lim o x)).2 z hz)).exists
   filter_upwards [hk,(tendsto_order.mp (hq t ht)).2 z hz] with i hi h
   exact (mul_le_mul_of_nonneg_left ((d i).bus_le_q _ _ (mul_pos hi ht))
    (mul_nonneg (sq_nonneg _) hi.le)).trans_lt h
lemma bus_lim
  (hs:Tendsto (fun i => (d i).speed) l (𝓝 D.speed))
  (hd : ∀ t≥0,Tendsto (fun i => dist (b i) ((d i).flow (a i) t)) l
   (𝓝 (dist x (D.flow o t)))):
  Tendsto (fun i => (d i).bus (a i) (b i)) l (𝓝 (D.bus o x)):=by
 simpa using D.bus_zoom_lim (l:=l) (d:=d) (a:=a) (b:=b) o x
  (c:=fun _ => 1) (k:=fun _ => 1) (by simp) (by simpa) (by simpa)
end Direction
end CurveBSD.BSD.CAT
end
section
open CurveBSD Filter
namespace CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
def pair (x y:X):ℝ:=
 (dist 0 x^2+dist 0 y^2-dist x y^2)/2
lemma dist_sq_pair (x y:X):
  dist x y^2=dist 0 x^2+dist 0 y^2-2*pair x y:=by
 unfold pair
 ring
lemma pair_comm (x y:X):pair x y=pair y x:=by
 unfold pair
 rw [dist_comm x,add_comm]
@[simp] theorem pair_self (x:X):pair x x=dist 0 x^2:=by
 rw [pair,dist_self]
 ring
@[simp] theorem pair_zero_left (x:X):pair 0 x=0:=by simp [pair]
@[simp] theorem pair_zero_right (x:X):pair x 0=0:=by rw [pair_comm]; simp
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
lemma Filter.Tendsto.catPair {ι:Type*} {l:Filter ι}
  {f g:ι → X} {x y:X} (hf:Tendsto f l (𝓝 x)) (hg:Tendsto g l (𝓝 y)):
  Tendsto (fun i => pair (f i) (g i)) l (𝓝 (pair x y)):=
 ((((tendsto_const_nhds.dist hf).pow 2).add ((tendsto_const_nhds.dist hg).pow 2)).sub
  ((hf.dist hg).pow 2)).div_const _
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
lemma Continuous.catPair {ι:Type*} [TopologicalSpace ι]
  {f g:ι → X} (hf:Continuous f) (hg:Continuous g):
  Continuous (fun i => pair (f i) (g i)):=
 continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).catPair (hg.tendsto i)
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
structure Dilations (f:ℝ → X → X):Prop where
 zero (x:X):f 0 x=0
 one (x:X):f 1 x=x
 ray (x:X):Ray (fun t => f t x) (dist 0 x)
 dist_eq {t:ℝ}:0≤t → ∀ x y,dist (f t x) (f t y)=t*dist x y
class IsCone (X:Type*) [MetricSpace X] [CAT0 X] [Zero X]:Prop where
 exists_dilations : ∃ f:ℝ → X → X,Dilations f
variable [CAT0 X]
lemma pair_quad (x y z w:X):
  |pair x z-pair x w-pair y z+pair y w| ≤ dist x y*dist z w:=by
 unfold pair
 rw [abs_le]
 constructor <;> linarith only [(abs_le.mp (quad_abs x y z w)).1,
  (abs_le.mp (quad_abs x y z w)).2]
lemma pair_lipschitz (x y z:X):
  |pair x y-pair x z| ≤ dist 0 x*dist y z:=by
 rw [dist_comm 0]
 simpa using pair_quad x 0 y z
lemma pair_abs (x y:X) : |pair x y| ≤ dist 0 x*dist 0 y:=by
 rw [dist_comm 0 y]
 simpa using pair_lipschitz x y 0
variable [IsCone X] {s t:ℝ}
def scale (t:ℝ) (x:X):X:=
 (IsCone.exists_dilations (X:=X)).choose (max t 0) x
lemma dilations_scale:Dilations (scale (X:=X)):=by
 have h:=(IsCone.exists_dilations (X:=X)).choose_spec
 unfold scale
 constructor
 · simpa using h.zero
 · simpa using h.one
 · intro x s t hs ht
   simp only [max_eq_left hs,max_eq_left ht]
   exact h.ray x hs ht
 · intro t ht x y
   rw [max_eq_left ht,h.dist_eq ht]
@[simp] theorem scale_max (t:ℝ) (x:X):scale (max t 0) x=scale t x:=by
 simp [scale]
@[simp] theorem scale_zero (x:X):scale 0 x=0:=dilations_scale.zero _
@[simp] theorem scale_one (x:X):scale 1 x=x:=dilations_scale.one _
lemma scale_nonpos (ht:t≤0) (x:X):scale t x=0:=by
 rw [← scale_max,max_eq_right ht,scale_zero]
lemma ray_scale (x:X):Ray (fun t => scale t x) (dist 0 x):=dilations_scale.ray _
lemma dist_scale_scale (ht:0≤t) (x y:X):
  dist (scale t x) (scale t y)=t*dist x y:=
 dilations_scale.dist_eq ht ..
lemma dist_zero_scale (ht:0≤t) (x:X):
  dist 0 (scale t x)=t*dist 0 x:=by
 simpa using (ray_scale x).dist_zero ht
@[simp] theorem scale_zero_right (t:ℝ):scale t (0:X)=0:=by
 simpa [eq_comm] using dist_zero_scale (le_max_right t 0) (0:X)
lemma scale_injective (ht:0<t):Function.Injective (scale t:X → X):=by
 intro x y h
 have g:=dist_scale_scale ht.le x y
 rw [h,dist_self] at g
 exact dist_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_left ht.ne')
lemma mix_zero_eq_scale (ht:t∈Icc 0 1) (x:X):
  mix t 0 x=scale t x:=by
 simpa using ((ray_scale x).radial ht zero_le_one).eq_mix ht |>.symm
theorem scale_scale (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    scale s (scale t x) = scale (s*t) x := by
  have small {r u : ℝ} (hr : r ∈ Icc 0 1) (hu : 0 ≤ u) (x : X) :
      scale r (scale u x) = scale (r*u) x := by
    simpa [mix_zero_eq_scale hr] using (((ray_scale x).radial hr hu).eq_mix hr).symm
  rcases le_total s 1 with h|h
  · exact small ⟨hs,h⟩ ht x
  have hp : 0 < s := zero_lt_one.trans_le h
  have hi : s⁻¹ ∈ Icc 0 1 := ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ h⟩
  apply scale_injective (inv_pos.mpr hp)
  rw [small hi hs, small hi (mul_nonneg hs ht), inv_mul_cancel_left₀ hp.ne',
    inv_mul_cancel₀ hp.ne', scale_one]
lemma Ray.eq_scale {p:ℝ} {v:ℝ → X} (hv:Ray v p) (h0:v 0=0)
  (ht:0≤t):v t=scale t (v 1):=by
 have small {r u:ℝ} (hr:r∈Icc 0 1) (hu:0≤u):
   v (r*u)=scale r (v u):=by
  rw [(hv.radial hr hu).eq_mix hr,h0,mix_zero_eq_scale hr]
 rcases le_total t 1 with h|h
 · simpa using small ⟨ht,h⟩ zero_le_one
 have hp:=zero_lt_one.trans_le h
 have he:=small (in_div zero_le_one h) ht
 rw [div_mul_cancel₀ _ hp.ne'] at he
 rw [he,scale_scale ht (in_div zero_le_one h).1,
  mul_one_div,div_self hp.ne',scale_one]
lemma Dilations.eq_scale {f:ℝ → X → X} (hf:Dilations f)
  (ht:0≤t) (x:X):f t x=scale t x:=by
 simpa [hf.one] using (hf.ray x).eq_scale (hf.zero x) ht
lemma scale_mix (s t:ℝ) (x y:X):
  scale s (mix t x y)=mix t (scale s x) (scale s y):=by
 rcases le_total s 0 with h|h
 · simp [scale_nonpos h]
 refine IsMix.unique ⟨?_,?_⟩ (clip_mem t) (isMix_mix_clip ..)
 · rw [dist_scale_scale h,dist_scale_scale h,(isMix_mix_clip ..).left,
    mul_left_comm]
 · rw [dist_scale_scale h,dist_scale_scale h,(isMix_mix_clip ..).right,
    mul_left_comm]
lemma scale_mid (s:ℝ) (x y:X):
  scale s (mid x y)=mid (scale s x) (scale s y):=scale_mix ..
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
variable [CAT0 X]
variable [IsCone X] {s t:ℝ}
lemma Filter.Tendsto.catScale {ι:Type*} {l:Filter ι}
  {f:ι → X} {r:ι → ℝ} {x:X}
  (hr:Tendsto r l (𝓝 t)) (hf:Tendsto f l (𝓝 x)):
  Tendsto (fun i => scale (r i) (f i)) l (𝓝 (scale t x)):=by
 have hm:=hr.max (tendsto_const_nhds (x:=0))
 have hu:=(hm.mul (hf.dist (tendsto_const_nhds (x:=x)))).add
  ((hm.sub_const (max t 0)).abs.mul_const (dist 0 x))
 simp only [dist_self,mul_zero,sub_self,abs_zero,zero_mul,add_zero] at hu
 rw [tendsto_iff_dist_tendsto_zero]
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  (fun _ => dist_nonneg) ?_
 intro i
 dsimp only
 rw [← scale_max, ← scale_max t]
 refine (dist_triangle _ (scale (max (r i) 0) x) _).trans ?_
 rw [dist_scale_scale (le_max_right ..)]
 exact add_le_add le_rfl (ray_scale x (le_max_right ..) (le_max_right ..)).le
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
variable [CAT0 X]
variable [IsCone X] {s t:ℝ}
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
variable [CAT0 X]
variable [IsCone X] {s t:ℝ}
lemma Continuous.catScale {ι:Type*} [TopologicalSpace ι]
  {f:ι → X} {r:ι → ℝ} (hr:Continuous r) (hf:Continuous f):
  Continuous (fun i => scale (r i) (f i)):=
 continuous_iff_continuousAt.mpr fun i => (hr.tendsto i).catScale (hf.tendsto i)
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
variable [CAT0 X]
variable [IsCone X] {s t:ℝ}
private lemma pair_scale_unit (ht:t∈Icc 0 1) (x y:X):
  pair x (scale t y)=t*pair x y:=by
 have lb (a b:X):t*pair a b≤pair a (scale t b):=by
  have h:=dist_mix_sq_le ht a 0 b
  rw [mix_zero_eq_scale ht,dist_comm a 0] at h
  unfold pair
  rw [dist_zero_scale ht.1]
  linarith only [h]
 rcases ht.1.eq_or_lt with he|hp
 · simp [← he]
 refine le_antisymm ?_ (lb x y)
 apply le_of_mul_le_mul_left _ hp
 rw [pair_comm]
 refine (lb ..).trans ?_
 rw [pair_comm]
 unfold pair
 rw [dist_zero_scale hp.le,dist_zero_scale hp.le,dist_scale_scale hp.le]
 exact le_of_eq (by ring)
lemma pair_scale_right (ht:0≤t) (x y:X):
  pair x (scale t y)=t*pair x y:=by
 rcases le_total t 1 with h|h
 · exact pair_scale_unit ⟨ht,h⟩ x y
 have hp:=zero_lt_one.trans_le h
 have he:=pair_scale_unit (in_div zero_le_one h) x (scale t y)
 rw [scale_scale (in_div zero_le_one h).1 ht,div_mul_cancel₀ _ hp.ne',scale_one] at he
 rw [he, ← mul_assoc,mul_one_div,div_self hp.ne',one_mul]
lemma pair_scale_left (ht:0≤t) (x y:X):
  pair (scale t x) y=t*pair x y:=by
 rw [pair_comm,pair_scale_right ht,pair_comm]
private lemma dist_double (x y:X):
  dist (scale 2 x) y^2=2*dist x y^2+2*dist 0 x^2-dist 0 y^2:=by
 rw [dist_sq_pair,dist_zero_scale (by norm_num),pair_scale_left (by norm_num)]
 unfold pair
 ring
lemma dist_zero_mix_sq (ht:t∈Icc 0 1) (x y:X):
  dist 0 (mix t x y)^2 =
   (1-t)*dist 0 x^2+t*dist 0 y^2-t*(1-t)*dist x y^2:=by
 refine (dist_mix_sq_le ht ..).antisymm ?_
 have h:=dist_mix_sq_le ht (scale 2 (mix t x y)) x y
 rw [dist_double,dist_double,dist_double,dist_self,dist_comm _ x,
  dist_mix_left ht,dist_mix_right ht] at h
 linarith only [h]
lemma pair_mix (ht:t∈Icc 0 1) (z x y:X):
  (1-t)*pair z x+t*pair z y≤pair z (mix t x y):=by
 unfold pair
 rw [dist_zero_mix_sq ht]
 linarith only [dist_mix_sq_le ht z x y]
lemma pair_mix_mix (hs:s∈Icc 0 1) (ht:t∈Icc 0 1) (x y:X):
  pair (mix s x y) (mix t x y) =
   (1-s)*(1-t)*dist 0 x^2+s*t*dist 0 y^2+((1-s)*t+s*(1-t))*pair x y:=by
 unfold pair
 rw [dist_zero_mix_sq hs,dist_zero_mix_sq ht,dist_mix_mix hs ht,mul_pow,sq_abs]
 ring
def plus (x y:X):X:=scale 2 (mid x y)
lemma plus_comm (x y:X):plus x y=plus y x:=by rw [plus,plus,mid_comm]
@[simp] theorem plus_self (x:X):plus x x=scale 2 x:=by simp [plus]
@[simp] theorem plus_zero_left (x:X):plus 0 x=x:=by
 rw [plus,mid,mix_zero_eq_scale in_half,
  scale_scale (by norm_num) in_half.1]
 norm_num
@[simp] theorem plus_zero_right (x:X):plus x 0=x:=by rw [plus_comm]; simp
lemma scale_plus (t:ℝ) (x y:X):
  scale t (plus x y)=plus (scale t x) (scale t y):=by
 rcases le_total 0 t with h|h
 · rw [plus,plus, ← scale_mid,scale_scale h (by norm_num),
    scale_scale (by norm_num) h,mul_comm]
 simp [scale_nonpos h]
lemma dist_plus_plus_le (x y x' y':X):
  dist (plus x y) (plus x' y')≤dist x x'+dist y y':=by
 rw [plus,plus,dist_scale_scale (by norm_num)]
 linarith only [dist_mid_mid_le x y x' y']
lemma pair_plus (z x y:X):pair z x+pair z y≤pair z (plus x y):=by
 rw [plus,pair_scale_right (by norm_num),mid]
 linarith only [pair_mix in_half z x y]
lemma dist_zero_plus_sq (x y:X):
  dist 0 (plus x y)^2=dist 0 x^2+dist 0 y^2+2*pair x y:=by
 rw [plus,dist_zero_scale (by norm_num),mul_pow,mid,dist_zero_mix_sq in_half,pair]
 ring
theorem scale_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    scale (s+t) x = plus (scale s x) (scale t x) := by
  let u := (s+t)/2
  have hu : 0 ≤ u := div_nonneg (add_nonneg hs ht) (by norm_num)
  have hm : scale u x = mix (1/2) (scale s x) (scale t x) := by
    refine IsMix.eq_mix ⟨?_,?_⟩ in_half
    · rw [ray_scale x hs hu, ray_scale x hs ht,
        show s-u = (s-t)/2 by unfold u; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact le_of_eq (by ring)
    · rw [ray_scale x hu ht, ray_scale x hs ht,
        show u-t = (s-t)/2 by unfold u; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact le_of_eq (by ring)
  rw [plus, mid, ← hm, scale_scale (by norm_num) hu, show 2*u=s+t by unfold u; ring]
lemma mix_eq_plus (ht:t∈Icc 0 1) (x y:X):
  mix t x y=plus (scale (1-t) x) (scale t y):=by
 refine (IsMix.eq_mix ⟨?_,?_⟩ ht).symm
 · have h:=dist_plus_plus_le (scale (1-t) x) (scale t x) (scale (1-t) x) (scale t y)
   rwa [← scale_add (in_flip ht).1 ht.1,sub_add_cancel,scale_one,dist_self,zero_add,
    dist_scale_scale ht.1] at h
 · have h:=dist_plus_plus_le (scale (1-t) x) (scale t y) (scale (1-t) y) (scale t y)
   rwa [← scale_add (in_flip ht).1 ht.1,sub_add_cancel,scale_one,dist_self,add_zero,
    dist_scale_scale (in_flip ht).1] at h
theorem plus_eq_scale_mix (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ r ∈ Icc (0:ℝ) 1, (s+t)*(1-r)=s ∧ (s+t)*r=t ∧
      ∀ x y : X, plus (scale s x) (scale t y) = scale (s+t) (mix r x y) := by
  let r := t/(s+t)
  have hr := in_div ht (le_add_of_nonneg_left hs)
  have hrt : (s+t)*r=t := by
    rcases (add_nonneg hs ht).eq_or_lt with h|h
    · rw [← h, zero_mul]; linarith
    · exact mul_div_cancel₀ _ h.ne'
  have hrs : (s+t)*(1-r)=s := by linarith
  refine ⟨r,hr,hrs,hrt, fun x y => ?_⟩
  rw [mix_eq_plus hr, scale_plus, scale_scale (add_nonneg hs ht) (in_flip hr).1,
    scale_scale (add_nonneg hs ht) hr.1, hrs, hrt]
lemma pair_sector {a b c d:ℝ} (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d)
  (x y:X):
  pair (plus (scale a x) (scale b y)) (plus (scale c x) (scale d y)) =
   a*c*dist 0 x^2+b*d*dist 0 y^2+(a*d+b*c)*pair x y:=by
 obtain ⟨s,hs,hsa,hsb,hs'⟩:=plus_eq_scale_mix (X:=X) ha hb
 obtain ⟨t,ht,htc,htd,ht'⟩:=plus_eq_scale_mix (X:=X) hc hd
 rw [hs',ht',pair_scale_left (add_nonneg ha hb),pair_scale_right (add_nonneg hc hd),
  pair_mix_mix hs ht]
 calc
  _=((a+b)*(1-s))*((c+d)*(1-t))*dist 0 x^2+((a+b)*s)*((c+d)*t)*dist 0 y^2 +
    (((a+b)*(1-s))*((c+d)*t)+((a+b)*s)*((c+d)*(1-t)))*pair x y:=by ring
  _=_:=by rw [hsa,hsb,htc,htd]
lemma dist_sector_sq {a b c d:ℝ} (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d)
  (x y:X):
  dist (plus (scale a x) (scale b y)) (plus (scale c x) (scale d y))^2 =
   (a-c)^2*dist 0 x^2+(b-d)^2*dist 0 y^2+2*(a-c)*(b-d)*pair x y:=by
 rw [dist_sq_pair, ← pair_self, ← pair_self,
  pair_sector ha hb ha hb,pair_sector hc hd hc hd,pair_sector ha hb hc hd]
 ring
lemma ray_plus_scale (x y:X):
  Ray (fun t => plus x (scale t y)) (dist 0 y):=by
 intro s t hs ht
 apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
 rw [mul_pow,sq_abs]
 simpa using dist_sector_sq zero_le_one hs zero_le_one ht x y
@[simp] theorem dist_plus (x y:X):dist x (plus x y)=dist 0 y:=by
 simpa using (ray_plus_scale x y).dist_one
lemma pair_plus_same (x y:X):
  pair x (plus x y)=dist 0 x^2+pair x y:=by
 rw [pair,dist_zero_plus_sq,dist_plus]
 ring
def asDir (y:X):Direction X where
 flow x t:=plus x (scale t y)
 speed:=dist 0 y
 ray x:=ray_plus_scale x y
 start x t ht:=by simp [scale_nonpos ht]
 short a b t:=by simpa using dist_plus_plus_le a (scale t y) b (scale t y)
@[simp] theorem asDir_flow (y x:X) (t:ℝ):
  (asDir y).flow x t=plus x (scale t y):=rfl
@[simp] theorem asDir_speed (y:X):(asDir y).speed=dist 0 y:=rfl
@[simp] theorem dist_asDir (x y:X):dist (asDir x) (asDir y)=dist x y:=by
 apply tendsto_nhds_unique (Direction.dist_lim _ _ 0 0)
 apply tendsto_const_nhds.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
 simp [dist_scale_scale ht.le,mul_div_cancel_left₀ _ ht.ne']
@[simp] theorem asDir_zero:asDir (0:X)=0:=by
 rw [← Direction.speed_eq_zero]
 simp
@[simp] theorem asDir_bus (x y:X):(asDir y).bus 0 x = -pair x y:=by
 apply tendsto_nhds_unique ((asDir y).q_lim ..)
 have h:Tendsto (fun t => (dist 0 x^2/2)/t) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_id
 have hl:=h.const_add (-pair x y)
 rw [add_zero] at hl
 apply hl.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
 rw [Direction.q,asDir_flow,plus_zero_left,asDir_speed,dist_sq_pair x,
  dist_zero_scale ht.le,pair_scale_right ht.le]
 field_simp
 ring
def Direction.point (D:Direction X):X:=D.flow 0 1
@[simp] theorem point_asDir (x:X):(asDir x).point=x:=by simp [Direction.point]
@[simp] theorem Direction.asDir_point (D:Direction X):asDir D.point=D:=by
 refine Direction.ext _ _ 0 fun t ht => ?_
 rw [asDir_flow,plus_zero_left]
 exact ((D.ray 0).eq_scale (D.flow_zero _) ht).symm
lemma Direction.flow_eq_plus (D:Direction X) (x:X) (t:ℝ):
  D.flow x t=plus x (scale t D.point):=by
 rw [← asDir_flow,asDir_point]
lemma Direction.bus_eq_neg_pair (D:Direction X) (x:X):
  D.bus 0 x = -pair x D.point:=by
 rw [← asDir_bus,asDir_point]
@[simp] theorem Direction.dist_point (D E:Direction X):
  dist D.point E.point=dist D E:=by
 rw [← dist_asDir,asDir_point,asDir_point]
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
variable [CAT0 X]
variable [IsCone X] {s t:ℝ}
lemma Filter.Tendsto.catPlus {ι:Type*} {l:Filter ι}
  {f g:ι → X} {x y:X} (hf:Tendsto f l (𝓝 x)) (hg:Tendsto g l (𝓝 y)):
  Tendsto (fun i => plus (f i) (g i)) l (𝓝 (plus x y)):=
 tendsto_const_nhds.catScale (tendsto_const_nhds.catMix hf hg)
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
variable [CAT0 X]
variable [IsCone X] {s t:ℝ}
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
variable [CAT0 X]
variable [IsCone X] {s t:ℝ}
lemma Continuous.catPlus {ι:Type*} [TopologicalSpace ι]
  {f g:ι → X} (hf:Continuous f) (hg:Continuous g):
  Continuous (fun i => plus (f i) (g i)):=
 continuous_const.catScale (hf.catMid hg)
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X] [Zero X]
variable [CAT0 X]
variable [IsCone X] {s t:ℝ}
lemma continuous_asDir:Continuous (asDir (X:=X)):=by
 apply continuous_iff_continuousAt.mpr
 intro x
 rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
 simpa using (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (x:=𝓝 x)))
omit [IsCone X] in
lemma Direction.continuous_point:Continuous (Direction.point (X:=X)):=
 continuous_id'.directionFlow continuous_const continuous_const
end CurveBSD.BSD.CAT
end
section
open CurveBSD Filter
namespace CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
structure Splitter (X:Type*) [MetricSpace X] where
 shift (t:ℝ) (x:X):X
 speed:ℝ
 shift_zero (x:X):shift 0 x=x
 line (x:X) (s t:ℝ):dist (shift s x) (shift t x) = |s-t| * speed
 short (x y:X) (t:ℝ):dist (shift t x) (shift t y)≤dist x y
@[simp] theorem rewrite2195L33p1:BsdAux.TypeOf (@Splitter.shift_zero) := @Splitter.shift_zero
namespace Splitter
variable {X:Type*} [MetricSpace X] (S:Splitter X)
def rev:Splitter X where
 shift t:=S.shift (-t)
 speed:=S.speed
 shift_zero x:=by simp
 line x s t:=by rw [line,neg_sub_neg,abs_sub_comm]
 short x y t:=S.short x y (-t)
@[simp] theorem rev_shift (t:ℝ):S.rev.shift t=S.shift (-t):=rfl
@[simp] theorem rev_speed:S.rev.speed=S.speed:=rfl
lemma dist_shift (x:X) (t:ℝ):dist x (S.shift t x) = |t| * S.speed:=by
 simpa using S.line x 0 t
@[simp] theorem dist_shift_one (x:X):dist x (S.shift 1 x)=S.speed:=by
 simpa using S.dist_shift x 1
def dir:Direction X where
 flow x t:=S.shift (max t 0) x
 speed:=S.speed
 ray x s t hs ht:=by simp only [max_eq_left hs,max_eq_left ht,line]
 start x t ht:=by rw [max_eq_right ht,shift_zero]
 short x y t:=S.short ..
@[simp] theorem dir_speed:S.dir.speed=S.speed:=rfl
lemma dir_flow (x:X) {t:ℝ} (ht:0≤t):S.dir.flow x t=S.shift t x:=
 congrArg (fun t => S.shift t x) (max_eq_left ht)
def coord (o x:X):ℝ := -S.dir.bus o x
@[simp] theorem coord_self (x:X):S.coord x x=0:=by simp [coord]
lemma ray (x:X) (s:ℝ):Ray (fun t => S.shift (t+s) x) S.speed:=by
 intro t u _ _
 rw [line,add_sub_add_right_eq_sub]
end Splitter
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
open CurveBSD.BSD.CAT.Splitter
variable {X:Type*} [MetricSpace X] (S:Splitter X)
lemma Filter.Tendsto.splitShift {ι:Type*} {l:Filter ι}
  {f:ι → X} {r:ι → ℝ} {x:X} {t:ℝ}
  (hr:Tendsto r l (𝓝 t)) (hf:Tendsto f l (𝓝 x)):
  Tendsto (fun i => S.shift (r i) (f i)) l (𝓝 (S.shift t x)):=by
 rw [tendsto_iff_dist_tendsto_zero]
 have hu:=(hf.dist (tendsto_const_nhds (x:=x))).add ((hr.sub_const t).abs.mul_const S.speed)
 simp only [dist_self,sub_self,abs_zero,zero_mul,add_zero] at hu
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  (fun _ => dist_nonneg) (fun _ =>
   (dist_triangle ..).trans (add_le_add (S.short ..) (S.line ..).le))
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
namespace Splitter
variable {X:Type*} [MetricSpace X] (S:Splitter X)
end Splitter
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
open CurveBSD.BSD.CAT.Splitter
variable {X:Type*} [MetricSpace X] (S:Splitter X)
lemma Continuous.splitShift {ι:Type*} [TopologicalSpace ι]
  {f:ι → X} {r:ι → ℝ} (hr:Continuous r) (hf:Continuous f):
  Continuous (fun i => S.shift (r i) (f i)):=
 continuous_iff_continuousAt.mpr fun i => (hr.tendsto i).splitShift S (hf.tendsto i)
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
namespace Splitter
variable {X:Type*} [MetricSpace X] (S:Splitter X)
section
variable [Busemann X]
private theorem shift_add_pos (s t : ℝ) (hs : 0 ≤ s) (x : X) :
    S.shift (s+t) x = S.shift s (S.shift t x) := by
  rw [← S.dir_flow _ hs]
  refine (S.ray x t).unique (S.dir.ray _) (by simp)
    (C:= |t| * S.speed + dist x (S.shift t x)) ?_ hs
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  rw [S.dir_flow _ hu]
  refine (dist_triangle ..).trans (add_le_add ?_ (S.short ..))
  rw [line, add_sub_cancel_left]
lemma shift_add (s t:ℝ) (x:X):S.shift (s+t) x=S.shift s (S.shift t x):=by
 rcases le_total 0 s with h|h
 · exact S.shift_add_pos s t h x
 simpa only [rev_shift, ← neg_add,neg_neg] using
  S.rev.shift_add_pos (-s) (-t) (neg_nonneg.mpr h) x
@[simp] theorem shift_neg_shift (t:ℝ) (x:X):S.shift (-t) (S.shift t x)=x:=by
 rw [← shift_add,neg_add_cancel,shift_zero]
@[simp] theorem shift_shift_neg (t:ℝ) (x:X):S.shift t (S.shift (-t) x)=x:=by
 rw [← shift_add,add_neg_cancel,shift_zero]
@[simp] theorem dist_shift_shift (x y:X) (t:ℝ):
  dist (S.shift t x) (S.shift t y)=dist x y:=
 (S.short ..).antisymm (by simpa using S.short (S.shift t x) (S.shift t y) (-t))
lemma dist_shift_swap (x y:X) (t:ℝ):
  dist (S.shift t x) y=dist x (S.shift (-t) y):=by
 rw [← S.dist_shift_shift _ y (-t),shift_neg_shift]
def ofInverse (D E : Direction X)
    (h : ∀ x t, 0 ≤ t → D.flow (E.flow x t) t = x) : Splitter X where
  shift t x := if 0 ≤ t then D.flow x t else E.flow x (-t)
  speed := D.speed
  shift_zero x := by simp
  line x s t := by
    have he : E.speed = D.speed := by
      rw [← D.dist_flow_one (E.flow x 1), h x 1 zero_le_one, dist_comm,
        E.dist_flow_one]
    have cross (s t : ℝ) (hs : 0 ≤ s) (ht : t < 0) :
        dist (D.flow x s) (E.flow x (-t)) = |s-t| * D.speed := by
      have h' := neg_nonneg.mpr ht.le
      have g := D.dist_flow (E.flow x (-t)) (add_nonneg h' hs)
      rw [D.flow_add _ h' hs, h x _ h'] at g
      rwa [dist_comm, abs_of_nonneg (by linarith), sub_eq_neg_add]
    split_ifs with hs ht ht
    · exact D.ray x hs ht
    · exact cross _ _ hs (lt_of_not_ge ht)
    · rw [dist_comm, cross _ _ ht (lt_of_not_ge hs), abs_sub_comm]
    · rw [E.ray x (by linarith) (by linarith), neg_sub_neg, abs_sub_comm, he]
  short x y t := by
    split_ifs
    · exact D.short ..
    · exact E.short ..
variable (D E:Direction X) (h : ∀ x t,0≤t → D.flow (E.flow x t) t=x)
lemma ofInverse_shift (x:X) {t:ℝ} (ht:0≤t):
  (ofInverse D E h).shift t x=D.flow x t:=ite_eq_left ht
lemma ofInverse_shift_neg (x:X) {t:ℝ} (ht:0≤t):
  (ofInverse D E h).shift (-t) x=E.flow x t:=by
 rcases ht.eq_or_lt with rfl|ht
 · simp
 simp [ofInverse,not_le.mpr ht]
@[simp] theorem ofInverse_speed:(ofInverse D E h).speed=D.speed:=rfl
@[simp] theorem ofInverse_dir [Nonempty X]:(ofInverse D E h).dir=D:=by
 refine Direction.ext _ _ Classical.ofNonempty fun t ht => ?_
 rw [dir_flow _ _ ht,ofInverse_shift _ _ _ _ ht]
@[simp] theorem ofInverse_rev_dir [Nonempty X]:(ofInverse D E h).rev.dir=E:=by
 refine Direction.ext _ _ Classical.ofNonempty fun t ht => ?_
 rw [dir_flow _ _ ht,rev_shift,ofInverse_shift_neg _ _ _ _ ht]
end
variable [CAT0 X]
@[simp] theorem rev_coord (x y:X):S.rev.coord x y = -S.coord x y:=by
 rw [coord,coord,S.dir.bus_swap,neg_neg]
 congr 1
 apply tendsto_nhds_unique (S.rev.dir.q_lim x y)
 apply (S.dir.q_lim y x).congr'
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 unfold Direction.q
 rw [dir_flow _ _ ht,dir_flow _ _ ht,rev_shift, ← dist_shift_swap,dist_comm x]
 rfl
lemma coord_add (o x y:X):S.coord o x+S.coord x y=S.coord o y:=by
 unfold coord
 rw [← neg_add,S.dir.bus_add]
lemma coord_sub (o x y:X):S.coord o x-S.coord o y=S.coord y x:=by
 rw [← S.coord_add o y x]
 ring
lemma coord_swap (x y:X):S.coord x y = -S.coord y x:=by
 unfold coord
 rw [S.dir.bus_swap]
end Splitter
end CAT
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
open CurveBSD.BSD.CAT.Splitter
variable {X:Type*} [MetricSpace X] (S:Splitter X)
variable [CAT0 X]
lemma Continuous.splitCoord {ι:Type*} [TopologicalSpace ι]
  {f g:ι → X} (hf:Continuous f) (hg:Continuous g):
  Continuous (fun i => S.coord (f i) (g i)):=by
 apply continuous_iff_continuousAt.mpr
 intro i
 have:Nonempty X:=⟨f i⟩
 exact ((continuous_const (y:=S.dir)).directionBus hf hg).neg.continuousAt
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
namespace Splitter
variable {X:Type*} [MetricSpace X] (S:Splitter X)
variable [CAT0 X]
lemma coord_mix {t:ℝ} (ht:t∈Icc 0 1) (o x y:X):
  S.coord o (mix t x y)=(1-t)*S.coord o x+t*S.coord o y:=by
 have h (S:Splitter X):
   (1-t)*S.coord o x+t*S.coord o y≤S.coord o (mix t x y):=by
  unfold coord
  linarith only [S.dir.bus_mix o x y ht]
 refine le_antisymm ?_ (h S)
 have h':=h S.rev
 simp only [rev_coord] at h'
 linarith only [h']
theorem coord_shift (o x : X) (t : ℝ) :
    S.coord o (S.shift t x) = S.coord o x + t * S.speed^2 := by
  have h (S : Splitter X) (s : ℝ) (hs : 0 ≤ s) :
      S.coord o (S.shift s x) = S.coord o x + s * S.speed^2 := by
    unfold coord
    rw [← S.dir_flow _ hs, S.dir.bus_flow _ _ hs, dir_speed]
    ring
  rcases le_total 0 t with ht|ht
  · exact h S t ht
  have h' := h S.rev (-t) (neg_nonneg.mpr ht)
  simp only [rev_coord, rev_shift, neg_neg, rev_speed] at h'
  linarith only [h']
private lemma dist_upper_pos (x y:X) {t:ℝ} (ht:0≤t):
  dist x (S.shift t y)^2≤dist x y^2+2*t*S.coord x y+t^2*S.speed^2:=by
 rw [← S.dir_flow _ ht,coord,S.dir.bus_swap,neg_neg]
 apply S.dir.prox _ _ ht
private lemma dist_upper (x y:X) (t:ℝ):
  dist x (S.shift t y)^2≤dist x y^2+2*t*S.coord x y+t^2*S.speed^2:=by
 rcases le_total 0 t with h|h
 · exact S.dist_upper_pos _ _ h
 simpa using S.rev.dist_upper_pos x y (neg_nonneg.mpr h)
lemma dist_shift_sq (x y:X) (t:ℝ):
  dist x (S.shift t y)^2=dist x y^2+2*t*S.coord x y+t^2*S.speed^2:=by
 refine (S.dist_upper ..).antisymm ?_
 have h:=S.dist_upper x (S.shift t y) (-t)
 rw [shift_neg_shift,coord_shift] at h
 linarith only [h]
lemma dist_shift_shift_sq (x y:X) (s t:ℝ):
  dist (S.shift s x) (S.shift t y)^2 =
   dist x y^2+2*(t-s)*S.coord x y+(t-s)^2*S.speed^2:=by
 rw [dist_shift_swap, ← shift_add,dist_shift_sq,sub_eq_neg_add]
lemma mix_shift {t:ℝ} (ht:t∈Icc 0 1) (x y:X) (a b:ℝ):
  mix t (S.shift a x) (S.shift b y)=S.shift ((1-t)*a+t*b) (mix t x y):=by
 symm
 refine IsMix.eq_mix ⟨?_,?_⟩ ht
 · apply (sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).mp
   rw [mul_pow,dist_shift_shift_sq,dist_shift_shift_sq,
    dist_mix_left ht,coord_mix _ ht,coord_self]
   exact le_of_eq (by ring)
 · apply (sq_le_sq₀ dist_nonneg (mul_nonneg (in_flip ht).1 dist_nonneg)).mp
   rw [mul_pow,dist_shift_shift_sq,dist_shift_shift_sq,
    dist_mix_right ht, ← S.coord_sub x y (mix ..),coord_mix _ ht,coord_self]
   exact le_of_eq (by ring)
def dot [Nonempty X] (D:Direction X):ℝ:=
 (S.speed^2+D.speed^2-dist S.dir D^2)/2
variable [Nonempty X]
end Splitter
end CurveBSD.BSD.CAT
end
section
open Filter
namespace CurveBSD.BSD.CAT
open Filter Filter Set Topology
variable {X Y Z:Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
namespace Direction
variable [Busemann X] [Busemann Y] [Busemann Z]
 (D:Direction X) (E:Direction Y) (F:Direction Z)
lemma map_flow (f:X → Y) (hf:Continuous f)
  (hm : ∀ t x y,f (mix t x y)=mix t (f x) (f y))
  (o:X) (h : ∀ t≥0,f (D.flow o t)=E.flow (f o) t)
  (x:X) (t:ℝ):f (D.flow x t)=E.flow (f x) t:=by
 rw [← D.flow_max, ← E.flow_max]
 apply tendsto_nhds_unique (((hf.tendsto _).comp (D.project x o (le_max_right ..))))
 refine (E.project _ (f o) (le_max_right ..)).congr' ?_
 filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
 rw [Function.comp_apply,hm,h s hs]
lemma map₂_flow (f:X → Y → Z) (hf:Continuous (fun p:X×Y => f p.1 p.2))
  (hm : ∀ t a b c d,f (mix t a b) (mix t c d)=mix t (f a c) (f b d))
  (o:X) (p:Y) (h : ∀ t≥0,f (D.flow o t) (E.flow p t)=F.flow (f o p) t)
  (x:X) (y:Y) (t:ℝ):f (D.flow x t) (E.flow y t)=F.flow (f x y) t:=by
 rw [← D.flow_max, ← E.flow_max, ← F.flow_max]
 apply tendsto_nhds_unique ((hf.tendsto _).comp
  ((D.project x o (le_max_right ..)).prodMk_nhds (E.project y p (le_max_right ..))))
 refine (F.project _ (f o p) (le_max_right ..)).congr' ?_
 filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
 dsimp only [Function.comp_apply]
 rw [hm,h s hs]
lemma flow_mem {s:Set X} (closed:IsClosed s)
  (hm : ∀ t {a b},a∈s → b∈s → mix t a b∈s)
  (o:X) (h : ∀ t≥0,D.flow o t∈s)
  {x:X} (hx:x∈s) (t:ℝ):D.flow x t∈s:=by
 rw [← D.flow_max]
 apply closed.mem_of_tendsto (D.project x o (le_max_right ..))
 exact (eventually_ge_atTop _).mono (fun t ht => hm _ hx (h t ht))
lemma flow_rel {r:X → Y → Prop} (closed:IsClosed {p:X×Y | r p.1 p.2})
  (hm : ∀ t {a b c d},r a c → r b d → r (mix t a b) (mix t c d))
  (o:X) (p:Y) (h : ∀ t≥0,r (D.flow o t) (E.flow p t))
  {x:X} {y:Y} (hxy:r x y) (t:ℝ):r (D.flow x t) (E.flow y t):=by
 rw [← D.flow_max, ← E.flow_max]
 exact closed.mem_of_tendsto
  ((D.project x o (le_max_right ..)).prodMk_nhds (E.project y p (le_max_right ..)))
  ((eventually_ge_atTop _).mono fun t ht => hm _ hxy (h t ht))
end Direction
namespace Splitter
variable (D:Splitter X) (E:Splitter Y) (F:Splitter Z)
section
variable [Busemann X] [Busemann Y] [Busemann Z]
lemma map_shift (f:X → Y) (hf:Continuous f)
  (hm : ∀ t x y,f (mix t x y)=mix t (f x) (f y))
  (o:X) (h : ∀ t,f (D.shift t o)=E.shift t (f o))
  (x:X) (t:ℝ):f (D.shift t x)=E.shift t (f x):=by
 rcases le_total 0 t with ht | ht
 · rw [← dir_flow _ _ ht, ← dir_flow _ _ ht]
   exact Direction.map_flow _ _ _ hf hm o (fun _ _ => h _) x t
 simpa [dir_flow _ _ (neg_nonneg.mpr ht)] using
  D.rev.dir.map_flow E.rev.dir f hf hm o (fun _ _ => h _) x (-t)
lemma map₂_shift (f:X → Y → Z) (hf:Continuous (fun p:X×Y => f p.1 p.2))
  (hm : ∀ t a b c d,f (mix t a b) (mix t c d)=mix t (f a c) (f b d))
  (o:X) (p:Y) (h : ∀ t,f (D.shift t o) (E.shift t p)=F.shift t (f o p))
  (x:X) (y:Y) (t:ℝ):f (D.shift t x) (E.shift t y)=F.shift t (f x y):=by
 rcases le_total 0 t with ht | ht
 · simp only [← dir_flow _ _ ht]
   exact Direction.map₂_flow _ _ _ _ hf hm o p (fun _ _ => h _) x y t
 simpa [dir_flow _ _ (neg_nonneg.mpr ht)] using
  D.rev.dir.map₂_flow E.rev.dir F.rev.dir f hf hm o p (fun _ _ => h _) x y (-t)
lemma shift_mem {s:Set X} (closed:IsClosed s)
  (hm : ∀ t {a b},a∈s → b∈s → mix t a b∈s)
  (o:X) (h : ∀ t,D.shift t o∈s)
  {x:X} (hx:x∈s) (t:ℝ):D.shift t x∈s:=by
 rcases le_total 0 t with ht | ht
 · rw [← dir_flow _ _ ht]
   exact Direction.flow_mem _ closed hm o (fun _ _ => h _) hx t
 simpa [dir_flow _ _ (neg_nonneg.mpr ht)] using
  D.rev.dir.flow_mem closed hm o (fun _ _ => h _) hx (-t)
end
def restrict (s:Set X) (h : ∀ t {x},x∈s → D.shift t x∈s):Splitter s where
 shift t x:=⟨D.shift t x,h _ x.2⟩
 speed:=D.speed
 shift_zero _:=Subtype.ext (D.shift_zero _)
 line _:=D.line _
 short _ _:=D.short _ _
@[simp] theorem restrict_speed (s:Set X) (h):(D.restrict s h).speed=D.speed:=rfl
@[simp] theorem coe_restrict_shift (s:Set X) (h) (x:s) (t:ℝ):
  ((D.restrict s h).shift t x:X)=D.shift t x:=rfl
variable [CAT0 X] [CAT0 Y]
private lemma const_slope {d b:ℝ} (h : ∀ t:ℝ,t*d≤b):d=0:=by
 by_contra e
 have:=h ((b+1)/d)
 rw [div_mul_cancel₀ _ e] at this
 linarith
section
variable (f:X → Y) (hf : ∀ x y,dist (f x) (f y)≤dist x y)
  (hs:D.speed=E.speed)
  (o:X) (h : ∀ t,f (D.shift t o)=E.shift t (f o))
include hf hs h
lemma coord_map_of_short (x y:X):
  E.coord (f x) (f y)=D.coord x y:=by
 have g (z:X):E.coord (f z) (f o)=D.coord z o:=by
  apply sub_eq_zero.mp
  apply const_slope (b:=(dist z o^2-dist (f z) (f o)^2)/2)
  intro t
  have h':=(sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hf z (D.shift t o))
  rw [h,dist_shift_sq,dist_shift_sq,hs] at h'
  linarith only [h']
 rw [← E.coord_sub (f o),coord_swap,g y,E.coord_swap,g x]
 linarith only [D.coord_add x y o]
lemma map_shift_of_short (x:X) (t:ℝ):
  f (D.shift t x)=E.shift t (f x):=by
 have h':=(sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hf (D.shift t x) x)
 apply dist_eq_zero.mp
 suffices dist (f (D.shift t x)) (E.shift t (f x))^2≤0 by nlinarith only [this]
 rw [dist_shift_sq,D.coord_map_of_short E f hf hs o h, ← hs]
 have h'':=D.dist_shift_sq (D.shift t x) x t
 rw [dist_self] at h''
 linarith only [h',h'']
end
section
variable [Zero X]
lemma pair_shift_zero (t:ℝ) (x:X):pair x (D.shift t 0)=t*D.coord 0 x:=by
 rw [pair,dist_shift_sq,dist_shift_sq,coord_self,coord_swap,
  dist_self,dist_comm x 0]
 ring
variable [IsCone X]
lemma plus_shift_zero (x:X) (t:ℝ):
  plus x (D.shift t 0)=D.shift t x:=by
 rcases le_total 0 t with ht | ht
 · rw [← dir_flow _ _ ht, ← dir_flow _ _ ht,
    Direction.flow_eq_plus,plus_zero_left,Direction.flow_eq_plus]
 have h:plus x (D.rev.dir.flow 0 (-t))=D.rev.dir.flow x (-t):=by
  rw [Direction.flow_eq_plus,plus_zero_left,Direction.flow_eq_plus]
 simpa [dir_flow _ _ (neg_nonneg.mpr ht)] using h
theorem scale_shift_zero {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    scale s (D.shift t 0) = D.shift (s*t) 0 := by
  have h : Ray (fun r => D.shift (r*t) 0) (|t| * D.speed) := by
    intro u v _ _
    rw [line, ← sub_mul, abs_mul, mul_assoc]
  simpa using (h.eq_scale (by simp) hs).symm
theorem scale_shift {s : ℝ} (hs : 0 ≤ s) (x : X) (t : ℝ) :
    scale s (D.shift t x) = D.shift (s*t) (scale s x) := by
  rw [← plus_shift_zero, scale_plus, scale_shift_zero _ hs, plus_shift_zero]
end
end Splitter
end CurveBSD.BSD.CAT
end
section
open Filter
namespace CurveBSD.BSD.CAT
open Set Filter Filter Topology
variable {X:Type*} [MetricSpace X]
variable {D E:Direction X} {v w:ℝ → X}
def Tracks (D:Direction X) (v:ℝ → X):Prop:=
 ∀ x,Tendsto (fun t => dist (v t) (D.flow x t)/t) atTop (𝓝 0)
lemma Tracks.of (x:X)
  (h:Tendsto (fun t => dist (v t) (D.flow x t)/t) atTop (𝓝 0)):
  Tracks D v:=by
 intro y
 refine slope_eq h (C:=dist x y) (Eventually.of_forall fun t => ?_)
 rw [dist_comm (v t),dist_comm (v t)]
 exact (abs_dist_sub_le ..).trans (D.short ..)
lemma Direction.tracks (D:Direction X) (x:X):Tracks D (D.flow x):=
 Tracks.of x (by simp)
lemma squeeze_slope {g:ℝ → ℝ} (hg:Tendsto g atTop (𝓝 0))
  (h : ∀ᶠ t in atTop,dist (v t) (w t)/t≤g t):
  Tendsto (fun t => dist (v t) (w t)/t) atTop (𝓝 0):=by
 refine squeeze_zero' ?_ h hg
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using div_nonneg dist_nonneg ht
lemma Tracks.close (hv:Tracks D v)
  (h:Tendsto (fun t => dist (v t) (w t)/t) atTop (𝓝 0)):Tracks D w:=by
 intro x
 have hu:=h.add (hv x)
 rw [add_zero] at hu
 apply squeeze_slope hu
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 rw [← add_div,dist_comm (v t) (w t)]
 exact div_le_div_of_nonneg_right (dist_triangle ..) ht
section
variable [Busemann X]
lemma ApproxRay.tracks [CompleteSpace X] {o:X} (hv:ApproxRay o v):
  Tracks hv.dir v:=hv.capture
variable [Nonempty X]
lemma Tracks.dist_lim (hv:Tracks D v) (hw:Tracks E w):
  Tendsto (fun t => dist (v t) (w t)/t) atTop (𝓝 (dist D E)):=by
 let x:=v 0
 apply (Direction.dist_lim D E x x).congr_dist
 have hu:=(hv x).add (hw x)
 rw [add_zero] at hu
 refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 rw [dist_comm,Real.dist_eq, ← sub_div,abs_div,abs_of_nonneg ht, ← add_div]
 exact div_le_div_of_nonneg_right (Direction.dist_perturb ..) ht
lemma Tracks.unique (hv:Tracks D v) (he:Tracks E v):D=E:=by
 exact dist_eq_zero.mp (tendsto_nhds_unique (hv.dist_lim he) (by simp))
end
lemma ApproxRay.closed [Busemann X] {o:X}
  (h : ∀ ε>0, ∃ w:ℝ → X,ApproxRay o w ∧
   ∀ᶠ t in atTop,dist (v t) (w t)/t≤ε):
  ApproxRay o v:=by
 intro ε hε
 have hp:0<ε/3:=by linarith
 obtain ⟨w,hw,he⟩:=h _ hp
 obtain ⟨r,hr⟩:=eventually_atTop.mp he
 filter_upwards [hw _ hp,eventually_ge_atTop r,eventually_gt_atTop (0:ℝ)]
  with s h hs hs' t ht
 have ht':=hs'.trans_le ht
 calc
  _≤(dist (v s) (w s)+(dist (w s) (mix (s/t) o (w t)) +
    (s/t)*dist (w t) (v t)))/s:=
   div_le_div_of_nonneg_right ((dist_triangle ..).trans (add_le_add le_rfl
    ((dist_triangle ..).trans (add_le_add le_rfl (dist_mix_right_le (in_div hs'.le ht) ..)))))
    hs'.le
  _<_:=by
   rw [add_div,add_div,dist_comm (w t),show s/t*dist (v t) (w t)/s =
    dist (v t) (w t)/t by field_simp]
   linarith only [hr s hs,hr t (hs.trans ht),h t ht]
lemma Tracks.approx [Busemann X] (hv:Tracks D v) (o:X):ApproxRay o v:=
 ApproxRay.closed fun _ hε => ⟨D.flow o,(D.ray o).approx.rebase o,
  ((hv o).eventually (gt_mem_nhds hε)).mono fun _ h => le_of_lt h⟩
namespace Direction
variable [CAT0 X] [Nonempty X]
omit [Nonempty X] in
private lemma mix_gap {r:ℝ} (hr:r∈Icc 0 1) (z a b:X) {L:ℝ}
  (ha:dist z a≤r*L) (hb:dist z b≤(1-r)*L):
  dist (mix r a b) z^2≤r*(1-r)*(L^2-dist a b^2):=by
 rw [dist_comm]
 refine (dist_mix_sq_le hr ..).trans ?_
 linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ha 2) (in_flip hr).1,
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hb 2) hr.1]
lemma approx_mix (D E:Direction X) (o:X) {r:ℝ} (hr:r∈Icc 0 1):
  ApproxRay o (fun t => mix r (D.flow o t) (E.flow o t)):=by
 apply ApproxRay.of_cost (fun t => r*(1-r)*(dist (D.flow o t) (E.flow o t)/t)^2)
  (C:=r*(1-r)*dist D E^2)
 · intro t ht
   exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg dist_nonneg ht.le)
    ((div_le_iff₀' ht).mpr (dist_flow_le D E o ht.le)) 2)
    (in_mul hr (in_flip hr)).1
 intro s hs t ht
 have hst:=in_div hs.le ht
 have ht':=hs.trans_le ht
 rw [div_pow,div_le_iff₀ (pow_pos hs 2)]
 refine (mix_gap hr _ _ _ (L:=s/t*dist (D.flow o t) (E.flow o t)) ?_ ?_).trans ?_
 · rw [(D.flow_radial_div o hs.le ht).eq_mix hst]
   refine (dist_mix_right_le hst ..).trans ?_
   rw [dist_comm,dist_mix_left hr,mul_left_comm]
 · rw [(E.flow_radial_div o hs.le ht).eq_mix hst]
   refine (dist_mix_right_le hst ..).trans ?_
   rw [dist_mix_right hr,mul_left_comm]
 · exact le_of_eq (by field_simp)
instance [CompleteSpace X]:CAT0 (Direction X) where
 exists_strong {r} hr D E:=by
  let o:X:=Classical.ofNonempty
  have hm:=(approx_mix D E o hr).tracks
  refine ⟨_,fun F => le_of_tendsto_of_tendsto' (((F.tracks o).dist_lim hm).pow 2)
   (((((dist_lim F D o o).pow 2).const_mul (1-r)).add
    (((dist_lim F E o o).pow 2).const_mul r)).sub
    (((dist_lim D E o o).pow 2).const_mul (r*(1-r)))) ?_⟩
  intro t
  simp only [div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (dist_mix_sq_le hr ..) (sq_nonneg _)
lemma tracks_mix [CompleteSpace X] (D E:Direction X) (o:X) {r:ℝ} (hr:r∈Icc 0 1):
  Tracks (mix r D E) (fun t => mix r (D.flow o t) (E.flow o t)):=by
 have hm:=approx_mix D E o hr
 have h:IsMix r D E hm.dir:=by
  constructor
  · apply le_of_tendsto_of_tendsto' ((D.tracks o).dist_lim hm.tracks)
     ((dist_lim D E o o).const_mul r)
    intro t
    rw [dist_mix_left hr,mul_div_assoc]
  · apply le_of_tendsto_of_tendsto' (hm.tracks.dist_lim (E.tracks o))
     ((dist_lim D E o o).const_mul (1-r))
    intro t
    rw [dist_mix_right hr,mul_div_assoc]
 rw [← h.eq_mix hr]
 exact hm.tracks
def stretch (s:ℝ) (D:Direction X):Direction X where
 flow x t:=D.flow x (max s 0*t)
 speed:=max s 0*D.speed
 ray x:=by
  have hs:=le_max_right s 0
  intro t u ht hu
  rw [D.ray x (mul_nonneg hs ht) (mul_nonneg hs hu),
   ← mul_sub,abs_mul,abs_of_nonneg hs]
  ring
 start _ _ ht:=D.start _ (mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) ht)
 short x y t:=D.short x y _
omit [CAT0 X] [Nonempty X] in
theorem stretch_flow (D : Direction X) {s : ℝ} (hs : 0 ≤ s) (x : X) (t : ℝ) :
    (stretch s D).flow x t = D.flow x (s*t) := by
  simp [stretch, max_eq_left hs]
@[simp] theorem stretch_zero (D:Direction X):stretch 0 D=0:=by
 rw [← speed_eq_zero]
 simp [stretch]
lemma dilations_stretch:Dilations (stretch (X:=X)) where
 zero:=stretch_zero
 one D:=by
  refine Direction.ext _ _ Classical.ofNonempty fun t _ => ?_
  rw [stretch_flow _ zero_le_one,one_mul]
 ray D:=by
  intro s t hs ht
  let x:X:=Classical.ofNonempty
  apply tendsto_nhds_unique (dist_lim (stretch s D) (stretch t D) x x)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [stretch_flow _ hs,stretch_flow _ ht,zero_dist,
   D.ray x (mul_nonneg hs hu.le) (mul_nonneg ht hu.le),
   ← sub_mul,abs_mul,abs_of_nonneg hu.le]
  field_simp
 dist_eq {s} hs D E:=by
  rcases hs.eq_or_lt with rfl|hs
  · simp
  let x:X:=Classical.ofNonempty
  apply tendsto_nhds_unique (dist_lim (stretch s D) (stretch s E) x x)
  apply (((dist_lim D E x x).comp (tendsto_id.const_mul_atTop hs)).const_mul s).congr
  intro t
  simp only [Function.comp_apply,id_eq,stretch_flow _ hs.le]
  rw [← div_div, ← mul_div_assoc,mul_div_cancel₀ _ hs.ne']
variable [CompleteSpace X]
instance:IsCone (Direction X) where
 exists_dilations:=⟨_,dilations_stretch⟩
theorem scale_flow (D : Direction X) {s : ℝ} (hs : 0 ≤ s) (x : X) (t : ℝ) :
    (scale s D).flow x t = D.flow x (s*t) := by
  rw [← dilations_stretch.eq_scale hs, stretch_flow _ hs]
end Direction
variable [CAT0 X] [Nonempty X] [CompleteSpace X]
lemma Tracks.mix (hv:Tracks D v) (hw:Tracks E w) (r:ℝ):
  Tracks (mix r D E) (fun t => mix r (v t) (w t)):=by
 let o:=v 0
 rw [← mix_clip]
 apply (Direction.tracks_mix D E o (clip_mem r)).close
 have h:=((hv o).const_mul (1-clip r)).add ((hw o).const_mul (clip r))
 rw [mul_zero,mul_zero,add_zero] at h
 apply squeeze_slope h
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 rw [dist_comm, ← mix_clip r, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
 exact div_le_div_of_nonneg_right (dist_mix_mix_le (clip_mem r) ..) ht
lemma Tracks.bus_lim (hv:Tracks E v) (D:Direction X) (o:X):
  Tendsto (fun t => D.bus o (v t)/t) atTop (𝓝 (-pair E D)):=by
 have h:Tendsto (fun t => ((t:ℝ)⁻¹^2*t)*D.bus o (v t)) atTop
   (𝓝 ((asDir D).bus 0 E)):=by
  refine (asDir D).bus_zoom_lim 0 E (b:=v) (eventually_gt_atTop (0:ℝ)) ?_ ?_
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [asDir_speed,Direction.zero_dist,inv_mul_cancel_left₀ ht.ne']
  · intro s hs
    rw [asDir_flow,plus_zero_left]
    apply (hv.dist_lim ((CAT.scale s D).tracks o)).congr
    intro t
    rw [D.scale_flow hs,mul_comm s t,inv_mul_eq_div]
 rw [asDir_bus] at h
 apply h.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
 field_simp
lemma Direction.bus_slope (D E:Direction X) (x:X):
  Tendsto (fun t => D.bus x (E.flow x t)/t) atTop (𝓝 (-pair E D)):=
 (E.tracks x).bus_lim D x
end CurveBSD.BSD.CAT
end
section
open Filter
namespace CurveBSD.BSD.CFT.RP
open Topology Filter MeasureTheory RestrictedProduct
open scoped ENNReal
variable {I:Type} {M:I → Type}
abbrev Space (A : ∀ i,Set (M i)):=Πʳ i,[M i,A i]
variable {A : ∀ i,Set (M i)}
def box (B : ∀ i,Set (M i)):Set (Space A):={x | ∀ i,x i∈B i}
def block (A : ∀ i,Set (M i)) (S:Finset I):Set (Space A):=
 {x | ∀ i,i∉S → x i∈A i}
lemma all_blocks (x:Space A) : ∀ᶠ S in atTop,x∈block A S:=by
 have h:{i | x i∉A i}.Finite:=x.2
 filter_upwards [eventually_ge_atTop h.toFinset] with S hS i hi
 by_contra H
 exact hi (hS (h.mem_toFinset.mpr H))
variable [∀ i,TopologicalSpace (M i)]
lemma eventually_all_of_cofinite {X:Type*} {l:Filter X} {p:X → I → Prop} {q:I → Prop}
  (hp : ∀ i, ∀ᶠ x in l,p x i) (hq : ∀ᶠ i in cofinite,q i)
  (h : ∀ᶠ x in l, ∀ i,q i → p x i) : ∀ᶠ x in l, ∀ i,p x i:=by
 have t : ∀ᶠ x in l, ∀ i∈{i | ¬q i},p x i:=(eventually_all_finite hq).mpr fun i _ => hp i
 filter_upwards [h,t] with x hx ht i
 exact (em (q i)).elim (hx i) (ht i)
variable (ha : ∀ i,IsOpen (A i))
include ha
lemma open_block (S:Finset I):IsOpen (block A S):=isOpen_forall_imp_mem ha
lemma box_nhds {x:Space A} {B : ∀ i,Set (M i)}
  (h : ∀ i,B i∈𝓝 (x i)) (e : ∀ᶠ i in cofinite,A i⊆B i):
  box B∈𝓝 x:=by
 apply eventually_all_of_cofinite (fun i => (continuous_eval i).continuousAt.eventually (h i))
  (x.2.and e)
 let p:=fun i => x i∈A i
 filter_upwards [(isOpen_forall_imp_mem ha (p:=p)).mem_nhds
  (show ∀ i,p i → x i∈A i from fun _ => id)] with y hy i hi
 exact hi.2 (hy i hi.1)
lemma basis (x:Space A):
  (𝓝 x).HasBasis (fun B => (∀ i,B i∈𝓝 (x i))∧(∀ᶠ i in cofinite,B i=A i)) box:=by
 classical
 constructor
 intro U
 refine ⟨fun h => ?_, ?_⟩
 · let S:={i | x i∈A i}
   have hS:cofinite≤𝓟 S:=le_principal_iff.mpr x.2
   let z:Πʳ i,[M i,A i]_[𝓟 S]:=⟨x.1,eventually_principal.mpr (fun _ => id)⟩
   rw [show x=inclusion M A hS z from rfl,nhds_eq_map_inclusion ha,mem_map,
    isEmbedding_coe_of_principal.toIsInducing.nhds_eq_comap,mem_comap,nhds_pi] at h
   obtain ⟨V,hV,sub⟩:=h
   obtain ⟨T,hT,B,hB,hBV⟩:=mem_pi.mp hV
   let D:=fun i => {u | (i∈S → u∈A i)∧(i∈T → u∈B i)}
   refine ⟨D,⟨fun i => ?_, ?_⟩, ?_⟩
   · have t : ∀ᶠ u in 𝓝 (x i),i∈S → u∈A i:=
      eventually_all.mpr fun h => (ha i).mem_nhds h
     exact t.and (eventually_all.mpr fun _ => hB i)
   · filter_upwards [show S∈cofinite from x.2,hT.compl_mem_cofinite] with i hi ht
     simp [D,hi,show i∉T from ht]
   · intro y hy
     let w:Πʳ i,[M i,A i]_[𝓟 S]:=
      ⟨y.1,eventually_principal.mpr (fun i => (hy i).1)⟩
     exact sub (a:=w) (hBV (fun i => (hy i).2))
 · rintro ⟨B,⟨h,e⟩,s⟩
   exact mem_of_superset (box_nhds ha h (e.mono fun _ t => t.ge)) s
lemma tendsto {X:Type*} {f:X → Space A} {x:Space A} {l:Filter X}
  (h : ∀ i,Tendsto (fun y => f y i) l (𝓝 (x i)))
  {q:I → Prop} (hq : ∀ᶠ i in cofinite,q i)
  (hu : ∀ᶠ y in l, ∀ i,q i → f y i∈A i):Tendsto f l (𝓝 x):=by
 refine (basis ha x).tendsto_right_iff.mpr ?_
 rintro B ⟨n,e⟩
 apply eventually_all_of_cofinite (fun i => (h i).eventually (n i)) (hq.and e)
 exact hu.mono fun _ hy i hi => hi.2.symm ▸ hy i hi.1
lemma isCompact_box {B : ∀ i,Set (M i)}
  (h : ∀ i,IsCompact (B i)) (e : ∀ᶠ i in cofinite,B i⊆A i):
  IsCompact (box B:Set (Space A)):=by
 let f (x : ∀ i,B i):Space A:=
  ⟨fun i => x i,e.mono fun i hi => hi (x i).2⟩
 have:box B=Set.range f:=Set.ext fun x => ⟨fun hx => ⟨fun i => ⟨_,hx i⟩,rfl⟩,
  by rintro ⟨y,rfl⟩; exact fun i => (y i).2⟩
 rw [this]
 have:=fun i => isCompact_iff_compactSpace.mp (h i)
 apply isCompact_range
 exact continuous_iff_continuousAt.mpr fun _ =>
  tendsto ha (fun i => (continuous_subtype_val.comp (continuous_apply i)).continuousAt)
   e (Eventually.of_forall fun y i hi => hi (y i).2)
lemma block_embedding (S:Finset I):
  IsEmbedding (fun x:block A S => x.val.1):=by
 refine ⟨isInducing_iff_nhds.mpr (fun x => le_antisymm ?_ ?_),
  fun _ _ h => Subtype.ext (Subtype.ext h)⟩
 · exact map_le_iff_le_comap.mp (continuous_coe.comp continuous_subtype_val).continuousAt
 · rw [nhds_subtype_eq_comap, ← map_le_iff_le_comap]
   exact tendsto ha
    (tendsto_pi_nhds.mp (tendsto_comap:Tendsto (fun x:block A S => x.val.1) _ _))
    (q:=fun i => i∉S) S.finite_toSet.compl_mem_cofinite
    (Eventually.of_forall fun y => y.2)
lemma second_countable [Countable I] [∀ i,SecondCountableTopology (M i)]:
  SecondCountableTopology (Space A):=by
 have:=fun S => (block_embedding ha S).secondCountableTopology
 exact TopologicalSpace.secondCountableTopology_of_countable_cover (open_block ha)
  (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (all_blocks x).exists)
omit ha
lemma tail {p:I → Prop} (hp : ∀ᶠ i in cofinite,p i):
  ∀ᶠ S:Finset I in atTop, ∀ i,i∉S → p i:=by
 have h:{i | ¬p i}.Finite:=hp
 filter_upwards [eventually_ge_atTop h.toFinset] with S hS i hi
 by_contra H
 exact hi (hS (h.mem_toFinset.mpr H))
omit [∀ i,TopologicalSpace (M i)] in
lemma eventually_block_eq {R:Type*} [CommMonoid R] {f : ∀ i,M i → R}
  (h : ∀ᶠ i in cofinite, ∀ x∈A i,f i x=1):
  ∀ᶠ S in atTop, ∀ x∈block A S, ∏ᶠ i,f i (x i) = ∏ i∈S,f i (x i):=by
 filter_upwards [tail h] with S hs x hx
 apply finprod_eq_prod_of_mulSupport_subset
 exact fun i hi => by_contra fun H => hi (hs i H _ (hx i H))
include ha in
lemma continuous_finprod {R:Type*} [TopologicalSpace R] [CommMonoid R] [ContinuousMul R]
  {f : ∀ i,M i → R} (h : ∀ᶠ i in cofinite, ∀ x∈A i,f i x=1)
  (hf : ∀ i,Continuous (f i)):
  Continuous (fun x:Space A => ∏ᶠ i,f i (x i)):=by
 apply continuous_iff_continuousAt.mpr
 intro x
 obtain ⟨S,hS,hx⟩:=((eventually_block_eq h).and (all_blocks x)).exists
 exact (continuous_finsetProd S (fun i _ => (hf i).comp (continuous_eval i))).continuousAt.congr
  (Eventually.mono ((open_block ha S).mem_nhds hx) fun _ hy => (hS _ hy).symm)
def proj (S:Finset I) (x:Space A):=fun i:S => x i
lemma continuous_proj (S:Finset I):Continuous (proj (A:=A) S):=
 continuous_pi fun _ => continuous_eval _
variable [∀ i,MeasurableSpace (M i)] [∀ i,BorelSpace (M i)]
def Compatible [MeasurableSpace (Space A)] (μ:Measure (Space A))
  (ν : ∀ i,Measure (M i)) (c:NNReal):Prop:=
 open scoped Classical in
 ∀ᶠ S in atTop,(if h:AEMeasurable (proj S) (μ.restrict (block A S)) then
  Measure.mapₗ (h.mk (proj S)) (μ.restrict (block A S)) else 0) =
  c•Measure.pi (fun i:S => ν i)
variable [∀ i,SecondCountableTopology (M i)]
section
variable [MeasurableSpace (Space A)] [BorelSpace (Space A)]
 {μ:Measure (Space A)} {ν : ∀ i,Measure (M i)} [∀ i,SigmaFinite (ν i)]
 {c:NNReal}
include ha
private lemma blocks (hc:Compatible μ ν c) {R:Type} [RCLike R]
  (f : ∀ i,M i → R) {F:Space A → R}
  (he : ∀ᶠ S in atTop, ∀ x∈block A S,F x = ∏ i∈S,f i (x i))
  (hf : ∀ i,Integrable (f i) (ν i)):
  (∀ S,IntegrableOn F (block A S) μ) ∧
  ∀ {z},HasProd (fun i => ∫ x,f i x ∂(ν i)) z →
   Tendsto (fun S => ∫ x in block A S,F x ∂μ) atTop (𝓝 (c•z)):=by
 have aux : ∀ᶠ S in atTop,IntegrableOn F (block A S) μ ∧
   ∫ x in block A S,F x ∂μ=c • ∏ i∈S, ∫ x,f i x ∂(ν i):=by
  filter_upwards [he,hc] with S e H
  have hm:AEMeasurable (proj S) (μ.restrict (block A S)):=
   (continuous_proj S).measurable.aemeasurable
  rw [dite_eq_left hm,Measure.mapₗ_mk_apply_of_aemeasurable hm] at H
  let g:=fun x : ∀ i:S,M i => ∏ i:S,f i (x i)
  have hg:Integrable g ((μ.restrict (block A S)).map (proj S)):=by
   rw [H]
   exact (Integrable.fintype_prod_dep (fun i => hf _)).smul_measure_nnreal
  have ae:F =ᵐ[μ.restrict (block A S)] g∘proj S:=by
   filter_upwards [ae_restrict_mem (open_block ha S).measurableSet] with x hx
   rw [e x hx, ← Finset.prod_attach]
   rfl
  refine ⟨(hg.comp_measurable (continuous_proj S).measurable).congr ae.symm, ?_⟩
  rw [integral_congr_ae ae,Function.comp_def, ← integral_map (continuous_proj S).measurable.aemeasurable
   hg.aestronglyMeasurable,H,integral_smul_nnreal_measure,integral_fintype_prod_eq_prod (fun i:S => f i)]
  exact congrArg _ (Finset.prod_attach S (fun i => ∫ x,f i x ∂(ν i)))
 constructor
 · intro S
   obtain ⟨T,⟨hT,_⟩,h⟩:=(aux.and (eventually_ge_atTop S)).exists
   exact hT.mono_set fun x hx i hi => hx i fun hi' => hi (h hi')
 intro z hz
 exact (hz.const_smul c).congr' (aux.mono fun _ h => h.2.symm)
lemma Compatible.integral [Countable I] (hc:Compatible μ ν c)
  {R:Type} [RCLike R] (f : ∀ i,M i → R)
  (tail : ∀ᶠ i in cofinite, ∀ x∈A i,f i x=1)
  (hf : ∀ i,Integrable (f i) (ν i))
  (abs:Multipliable (fun i => ∫ x, ‖f i x‖ ∂(ν i))) {z}
  (hz:HasProd (fun i => ∫ x,f i x ∂(ν i)) z):
  Integrable (fun x => ∏ᶠ i,f i (x i)) μ ∧
  ∫ x, ∏ᶠ i,f i (x i) ∂μ=c•z:=by
 have e:=eventually_block_eq tail
 have b:=blocks ha hc f e hf
 have a:AECover μ atTop (block A):=
  ⟨Eventually.of_forall all_blocks,fun i => (open_block ha i).measurableSet⟩
 have hi:Integrable (fun x => ∏ᶠ i,f i (x i)) μ:=
  a.integrable_of_integral_norm_tendsto _ b.1
   ((blocks ha hc (fun i x => ‖f i x‖)
    (e.mono (fun _ h x hx => by rw [h x hx,norm_prod])) (fun i => (hf i).norm)).2 abs.hasProd)
 exact ⟨hi,a.integral_eq_of_tendsto _ hi (b.2 hz)⟩
end
lemma left_unique {G:Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {μ ν:Measure G} [μ.IsMulLeftInvariant] [ν.IsHaarMeasure]
  {S:Set G} (h:S∈𝓝 1) (hν:ν S ≠ ∞)
  {c:NNReal} (e:μ S=c*(ν S:ENNReal)):μ=c•ν:=by
 have:IsLocallyFiniteMeasure μ:=
  ⟨fun x => ⟨(x⁻¹ * ·) ⁻¹' S,(continuous_const.mul continuous_id').continuousAt
   (show S∈𝓝 (x⁻¹*x) by rwa [inv_mul_cancel]),by
    rw [measure_preimage_mul,e]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr hν)⟩⟩
 have eq:=μ.isMulLeftInvariant_eq_smul ν
 have eq':μ S=(μ.haarScalarFactor ν:ENNReal)*ν S:=by
  simpa using congrArg (· S) eq
 exact eq.trans (by rw [ENNReal.coe_injective
  (ENNReal.mul_left_inj (ν.measure_pos_of_mem_nhds h).ne' hν |>.mp (eq'.symm.trans e))])
section Group
variable [∀ i,Group (M i)] [∀ i,IsTopologicalGroup (M i)] (U : ∀ i,Subgroup (M i))
variable [MeasurableSpace (Πʳ i,[M i,U i])] [BorelSpace (Πʳ i,[M i,U i])]
private lemma proj_invariant (o : ∀ i,IsOpen (U i:Set (M i)))
  (μ:Measure (Πʳ i,[M i,U i])) [μ.IsMulLeftInvariant] (S:Finset I):
  ((μ.restrict (block _ S)).map (proj S)).IsMulLeftInvariant:=by
 classical
 have:Fact (∀ i,IsOpen (U i:Set (M i))):=⟨o⟩
 constructor
 intro x
 let y:(Πʳ i,[M i,U i]):=⟨(fun i => if h:i∈S then x ⟨i,h⟩ else 1),by
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with i hi
  simp [show i∉S from hi]⟩
 have hp:=(continuous_proj (A:=fun i => (U i:Set (M i))) S).measurable
 have mx:Measurable (x * ·):=by fun_prop
 rw [Measure.map_map mx hp]
 ext s hs
 rw [Measure.map_apply ((mx.comp hp)) hs,
  Measure.map_apply hp hs,
  Measure.restrict_apply ((mx.comp hp) hs),
  Measure.restrict_apply (hp hs), ← measure_preimage_mul μ y (proj _ ⁻¹' s∩_)]
 congr 1
 ext z
 have h1:proj S (y*z)=x*proj S z:=funext (by
  intro i
  change (if h:i.val∈S then x ⟨i.val,h⟩ else 1)*z i.val=x i*z i.val
  rw [dif_pos i.property])
 have h2 (i) (h:i∉S):(y*z) i=z i:=by
  change (if h:i∈S then x ⟨i,h⟩ else 1)*z i=z i
  rw [dif_neg h,one_mul]
 simp only [Set.mem_inter_iff,Set.mem_preimage,Function.comp_apply,h1,block,Set.mem_ofPred]
 exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun h => by rw [h2 i h]
variable [∀ i,LocallyCompactSpace (M i)] [∀ i,T2Space (M i)]
lemma compatible_mul
  (μ:Measure (Πʳ i,[M i,U i])) [μ.IsHaarMeasure]
  (ν : ∀ i,Measure (M i)) [∀ i,(ν i).IsHaarMeasure]
  (o : ∀ i,IsOpen (U i:Set (M i)))
  (v : ∀ᶠ i in cofinite,IsCompact (U i:Set (M i))∧ν i (U i)=1):
  ∃ c,0<c∧Compatible μ ν c:=by
 classical
 obtain ⟨T,hT⟩:=(tail v).exists
 obtain ⟨B,hB,hb,out⟩ : ∃ B : ∀ i,Set (M i),(∀ i,IsCompact (B i)) ∧
   (∀ i,B i∈𝓝 1) ∧ ∀ i,i∉T → B i=U i:=by
  choose C hC hc using fun i => exists_compact_mem_nhds (1:M i)
  refine ⟨fun i => if i∈T then C i else U i, ?_, ?_,fun _ h => ite_eq_right h⟩
  · intro i; dsimp only; split
    · exact hC i
    · exact (hT i ‹_›).1
  · intro i; dsimp only; split
    · exact hc i
    · exact (o i).mem_nhds (U i).one_mem
 have e : ∀ᶠ i in cofinite,B i=U i:=
  mem_of_superset T.finite_toSet.compl_mem_cofinite out
 have m0:μ (box B)≠0:=(μ.measure_pos_of_mem_nhds
  (box_nhds o (x:=(1:Πʳ i,[M i,U i])) hb (e.mono fun _ h => h.ge))).ne'
 have mt:μ (box B) ≠ ∞ :=
  (isCompact_box o hB (e.mono fun _ h => h.le)).measure_lt_top.ne
 let d := ∏ i∈T,ν i (B i)
 have d0:d≠0:=
  Finset.prod_ne_zero_iff.mpr fun i _ => ((ν i).measure_pos_of_mem_nhds (hb i)).ne'
 have dt:d ≠ ∞ := (ENNReal.prod_lt_top fun i _ => (hB i).measure_lt_top).ne
 have q:=ENNReal.div_ne_top mt d0
 refine ⟨_,ENNReal.toNNReal_pos (ENNReal.div_ne_zero.mpr ⟨m0,dt⟩) q, ?_⟩
 filter_upwards [eventually_ge_atTop T] with S hS
 have hm:=(continuous_proj (A:=fun i => (U i:Set (M i))) S).measurable
 rw [dite_eq_left hm.aemeasurable,Measure.mapₗ_mk_apply_of_aemeasurable hm.aemeasurable]
 have:=proj_invariant U o μ S
 let K:=Set.univ.pi (fun i:S => B i)
 have hK:IsCompact K:=isCompact_univ_pi (fun i => hB _)
 have nK:K∈𝓝 1:=by
  rw [nhds_pi,mem_pi]
  exact ⟨_,Set.finite_univ,_,fun i => hb i,le_rfl⟩
 have dK:Measure.pi (fun i:S => ν i) K=d:=by
  rw [Measure.pi_pi]
  exact (Finset.prod_attach S (fun i => ν i (B i))).trans (Finset.prod_subset hS
   (fun i _ hi => by rw [out i hi]; exact (hT i hi).2)).symm
 apply left_unique nK hK.measure_lt_top.ne
 rw [Measure.map_apply (continuous_proj S).measurable hK.measurableSet,
  Measure.restrict_apply ((continuous_proj S).measurable hK.measurableSet),dK,
  ENNReal.coe_toNNReal q,ENNReal.div_mul_cancel d0 dt]
 congr 1
 ext x
 have e' (i) (h:i∉S):x i∈B i ↔ x i∈(U i:Set (M i)):=by
  rw [out i (fun p => h (hS p))]
 constructor
 · rintro ⟨p,b⟩ i
   by_cases h:i∈S
   · exact p (i:=⟨i,h⟩) trivial
   · exact (e' i h).mpr (b i h)
 · exact fun p => ⟨fun _ _ => p _,fun i h => (e' i h).mp (p i)⟩
end Group
lemma compatible_add [∀ i,AddGroup (M i)] [∀ i,IsTopologicalAddGroup (M i)]
  [∀ i,LocallyCompactSpace (M i)] [∀ i,T2Space (M i)]
  (U : ∀ i,AddSubgroup (M i))
  [ms:MeasurableSpace (Πʳ i,[M i,U i])] [bs:BorelSpace (Πʳ i,[M i,U i])]
  (μ:Measure (Πʳ i,[M i,U i])) [hm:μ.IsAddHaarMeasure]
  (ν : ∀ i,Measure (M i)) [∀ i,(ν i).IsAddHaarMeasure]
  (o : ∀ i,IsOpen (U i:Set (M i)))
  (v : ∀ᶠ i in cofinite,IsCompact (U i:Set (M i))∧ν i (U i)=1):
  ∃ c,0<c∧Compatible μ ν c:=by
 let grp (i):Group (M i):=inferInstanceAs (Group (Multiplicative (M i)))
 have top (i):IsTopologicalGroup (M i):=
  inferInstanceAs (IsTopologicalGroup (Multiplicative (M i)))
 let V : ∀ i,Subgroup (M i):=fun i => (U i).toSubgroup
 have haar (i):(ν i).IsHaarMeasure:={
  map_mul_left_eq_self:=Measure.IsAddLeftInvariant.map_add_left_eq_self }
 let ms':MeasurableSpace (Πʳ i,[M i,V i]):=ms
 exact @compatible_mul I M _ _ _ _ grp top V ms bs _ _ μ {
  hm with
  map_mul_left_eq_self:=Measure.IsAddLeftInvariant.map_add_left_eq_self (μ:=μ)
 } ν haar o v
end CurveBSD.BSD.CFT.RP
end
namespace CurveBSD
section
open MeasureTheory
namespace BSD.P2
structure TimeType (G:Type*) where
 t:ℝ
 g:G
 deriving Inhabited
lemma TimeType.ext {G:Type*} {a₁ a₂:TimeType G}
  (h1:a₁.t=a₂.t) (h2:a₁.g=a₂.g):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [TimeType.mk.injEq]
 exact ⟨h1,h2⟩
lemma TimeType.ext_iff {G:Type*} {a₁ a₂:TimeType G}:
  a₁=a₂ ↔ a₁.t=a₂.t∧a₁.g=a₂.g:=by
 constructor
 · rintro rfl
   exact ⟨rfl,rfl⟩
 · exact fun h => TimeType.ext h.1 h.2
namespace TimeType
variable {G:Type*}
def equivProd:TimeType G ≃ ℝ×G:=
 ⟨fun z => (z.t,z.g),fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩
section Group
variable [Group G]
instance:Group (TimeType G) where
 one:=⟨0,1⟩
 mul x y:=⟨x.t+y.t,x.g*y.g⟩
 inv x:=⟨-x.t,x.g⁻¹⟩
 div x y:=⟨x.t-y.t,x.g/y.g⟩
 npow n x:=⟨n•x.t,x.g^n⟩
 zpow n x:=⟨n•x.t,x.g^n⟩
 one_mul _:=TimeType.ext (zero_add _) (one_mul _)
 mul_one _:=TimeType.ext (add_zero _) (mul_one _)
 mul_assoc _ _ _:=TimeType.ext (add_assoc ..) (mul_assoc ..)
 inv_mul_cancel _:=TimeType.ext (neg_add_cancel _) (inv_mul_cancel _)
 div_eq_mul_inv _ _:=TimeType.ext (sub_eq_add_neg ..) (div_eq_mul_inv ..)
 npow_zero _:=TimeType.ext (zero_nsmul _) (pow_zero _)
 npow_succ _ _:=TimeType.ext (succ_nsmul ..) (pow_succ ..)
 zpow_zero' _:=TimeType.ext (zero_zsmul _) (zpow_zero _)
 zpow_succ' n x:=TimeType.ext (add_one_zsmul x.t n) (zpow_add_one x.g n)
 zpow_neg' n x:=TimeType.ext (negSucc_zsmul ..) (zpow_neg x.g n.succ)
variable (x y:TimeType G)
@[simp] theorem one_t:(1:TimeType G).t=0:=rfl
@[simp] theorem one_g:(1:TimeType G).g=1:=rfl
@[simp] theorem mul_t:(x*y).t=x.t+y.t:=rfl
@[simp] theorem mul_g:(x*y).g=x.g*y.g:=rfl
@[simp] theorem inv_t:x⁻¹.t = -x.t:=rfl
@[simp] theorem inv_g:x⁻¹.g=x.g⁻¹:=rfl
@[simp] theorem div_t:(x/y).t=x.t-y.t:=rfl
@[simp] theorem div_g:(x/y).g=x.g/y.g:=rfl
@[simp] theorem pow_t (n:ℕ):(x^n).t=n•x.t:=rfl
@[simp] theorem pow_g (n:ℕ):(x^n).g=x.g^n:=rfl
@[simp] theorem zpow_t (n:ℤ):(x^n).t=n•x.t:=rfl
@[simp] theorem zpow_g (n:ℤ):(x^n).g=x.g^n:=rfl
def R (z:TimeType G):ℝ:=Real.exp z.t
end Group
section Topology
variable [TopologicalSpace G]
instance:TopologicalSpace (TimeType G):=equivProd.topologicalSpace
def homeo:TimeType G ≃ₜ ℝ×G:=equivProd.homeomorph
lemma continuous_t:Continuous (@t G):=homeo.continuous.fst
lemma continuous_g:Continuous (@g G):=homeo.continuous.snd
lemma continuous_mk {X:Type*} [TopologicalSpace X]
  {f:X → ℝ} {h:X → G} (hf:Continuous f) (hh:Continuous h):
  Continuous fun x => TimeType.mk (f x) (h x):=
 homeo.symm.continuous.comp (hf.prodMk hh)
instance [LocallyCompactSpace G]:LocallyCompactSpace (TimeType G):=
 homeo.locallyCompactSpace_iff.mpr inferInstance
instance [T2Space G]:T2Space (TimeType G):=homeo.symm.t2Space
instance [SecondCountableTopology G]:SecondCountableTopology (TimeType G):=
 homeo.secondCountableTopology
instance [Group G] [IsTopologicalGroup G]:IsTopologicalGroup (TimeType G) where
 continuous_mul:=continuous_mk
  (by exact (continuous_t.comp continuous_fst).add (continuous_t.comp continuous_snd))
  (by exact (continuous_g.comp continuous_fst).mul (continuous_g.comp continuous_snd))
 continuous_inv:=continuous_mk continuous_t.neg continuous_g.inv
instance:MeasurableSpace (TimeType G):=borel _
instance:BorelSpace (TimeType G):=⟨rfl⟩
end Topology
open TopologicalSpace
section Measure
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
def haarProb (G:Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]:Measure G:=
 Measure.haarMeasure ⊤
instance:IsProbabilityMeasure (haarProb G) where
 measure_univ:=Measure.haarMeasure_self
instance:Measure.IsHaarMeasure (haarProb G):=by unfold haarProb; infer_instance
instance:MeasureSpace (TimeType G) where
 volume:=Measure.map homeo.symm (volume.prod (haarProb G))
lemma measurePreserving_homeo_symm:
  MeasurePreserving (homeo (G:=G)).symm (volume.prod (haarProb G)) volume:=
 ⟨homeo.symm.measurable,rfl⟩
lemma measurePreserving_homeo:
  MeasurePreserving homeo volume (volume.prod (haarProb G)):=
 ⟨homeo.measurable,by
  rw [← measurePreserving_homeo_symm.map_eq,Measure.map_map homeo.measurable homeo.symm.measurable]
  simp⟩
end Measure
section Map
variable {H:Type*} [Group G] [Group H]
def map (φ:G →* H):TimeType G →* TimeType H where
 toFun z:=⟨z.t,φ z.g⟩
 map_one':=TimeType.ext rfl (map_one _)
 map_mul' x y:=TimeType.ext rfl (map_mul φ x.g y.g)
@[simp] theorem map_t (φ:G →* H) (z):(map φ z).t=z.t:=rfl
@[simp] theorem map_g (φ:G →* H) (z):(map φ z).g=φ z.g:=rfl
lemma continuous_map [TopologicalSpace G] [TopologicalSpace H]
  {φ:G →* H} (hφ:Continuous φ):Continuous (map φ):=
 continuous_mk continuous_t (hφ.comp continuous_g)
end Map
end TimeType
end BSD.P2
end
namespace BSD.Common
variable {k G V:Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
variable (ρ:Representation k G V) (I:Subgroup G)
abbrev inertiaSpace:Submodule k V:=
 Representation.invariants (ρ.comp I.subtype)
lemma mem_inertiaSpace {x:V}:
  x∈inertiaSpace ρ I ↔ ∀ i∈I,ρ i x=x:=
 ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.2⟩
def inertiaRep:Representation k (Subgroup.normalizer (I:Set G)) (inertiaSpace ρ I):=
 Representation.subrepresentation
  (ρ.comp (Subgroup.normalizer (I:Set G)).subtype) _
  (by
   rintro ⟨g,hg⟩ x hx ⟨i,hi⟩
   change ρ i (ρ g x)=_
   have hi':=(Subgroup.mem_normalizer_iff''.mp hg i).mp hi
   have hv:=(mem_inertiaSpace ρ I).mp hx _ hi'
   simpa using congr(ρ g $hv))
@[simp] theorem inertiaRep_apply (g:Subgroup.normalizer (I:Set G)) (x:inertiaSpace ρ I):
  (inertiaRep ρ I g x:V)=ρ g x:=rfl
end CurveBSD.BSD.Common
end
