import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Finprod
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase08
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_ExtendedRiemannHypothesis_Pressure_Tag_Data
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase06
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase04
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Aero_Strict -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Interior form -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero

open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


def Strict (x : Config S K α) : Prop := ∀ z ∈ x.sensors, 0 < z.size

def Interior (x : Config S K α) : Prop := x.Sep ∧ Strict x

variable {x y : Config S K α}

lemma Strict.good (h : Strict x) : x.Good := fun z hz => (h z hz).le

lemma Interior.valid (h : Interior x) : x.Valid := ⟨h.1,h.2.good⟩

@[simp] lemma strict_zero : Strict (0 : Config S K α) := by simp [Strict]

@[simp] lemma strict_add : Strict (x+y) ↔ Strict x ∧ Strict y := by
  simp [Strict,or_imp,forall_and]

@[simp] lemma strict_record (p : S.Site) {B : Type*} (f : α → B) :
    Strict (record (K:=K) p f) := by simp [Strict]

@[simp] lemma strict_sensor (z : Sensor K α) :
    Strict (sensor (S:=S) z) ↔ 0 < z.size := by simp [Strict]

@[simp] lemma strict_pull (g : β → α) : Strict (pull g x) ↔ Strict x := by
  simp [Strict,pull]

lemma Interior.add (hx : Interior x) (hy : Strict y) : Interior (x+y) :=
  ⟨hx.1.add,strict_add.mpr ⟨hx.2,hy⟩⟩

lemma Interior.record (hx : Interior x) {p : S.Site} {B : Type*} {f : α → B} :
    Interior (x + record p f) :=
  hx.add (strict_record _ _)

lemma Interior.pull (hx : Interior x) {g : β → α} (hg : Function.Injective g) :
    Interior (pull g x) :=
  ⟨(hx.valid.pull hg).sep,(strict_pull g).mpr hx.2⟩


lemma Interior.prod {y : Config S K β} (hx : Interior x) (hy : Interior y) :
    Interior (x.prod y) :=
  ⟨(hx.valid.prod hy.valid).sep,by simp [Config.prod,hx.2,hy.2]⟩

lemma Interior.scale (hx : Interior x) {t} (ht : 0 < t) :
    Interior (scale t x) := by
  refine ⟨(hx.valid.scale ht.le).sep,?_⟩
  simp [Strict,Config.scale]
  exact fun z hz => mul_pos ht (hx.2 z (by simpa using hz))

lemma Interior.move {p q : S.Site} {B : Type*} {f : α → B}
    (h : Interior (x + Config.record p f)) :
    Interior (x + Config.record q f) :=
  ⟨((valid_move_record _).mp h.valid).sep,by simpa using h.2⟩

variable {t : ℝ} {z : Config S K α}

lemma strict_mix (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : Strict x) (hy : Strict y) : Strict z := by
  induction h with
  | refl => exact hx
  | record => simp
  | mask =>
    simp only [mask,strict_sensor] at *
    rcases ht.1.eq_or_lt with e|e
    · simpa [← e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos e hy)
  | add _ _ ix iy =>
    rw [strict_add] at hx hy ⊢
    exact ⟨ix hx.1 hy.1,iy hx.2 hy.2⟩

lemma interior_mix (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : Interior x) (hy : Interior y) : Interior z :=
  ⟨(h.valid ht hx.valid hy.valid).sep,strict_mix h ht hx.2 hy.2⟩


def inflate (r : ℝ) (z : Sensor K α) : Sensor K α :=
  {z with center := z.center - r, size := z.size + r}

/-- Grow sensors holding plus fixed. -/
def swell (r : ℝ) : Config S K α →+ Config S K α := Config.map id (inflate r)

@[simp] lemma inflate_plus (r) (z : Sensor K α) : (inflate r z).plus = z.plus := by
  unfold Sensor.plus; dsimp [inflate]; ring

@[simp] lemma records_swell (r) : (swell r x).records = x.records := by simp [swell]

@[simp] lemma sensors_swell (r) : (swell r x).sensors = x.sensors.map (inflate r) := rfl

@[simp] lemma swell_record (r) (p : S.Site) {B : Type*} (f : α → B) :
    swell r (record (K:=K) p f) = record p f := by apply Config.ext <;> simp

lemma swell_sensor (r) (z : Sensor K α) :
    swell r (sensor (S:=S) z) = sensor (inflate r z) := by apply Config.ext <;> simp

@[simp] lemma swell_mask (r) (b : Band) (f : α → 𝓞 K) (c s) :
    swell r (mask (S:=S) b f c s) = mask b f (c-r) (s+r) := swell_sensor ..

@[simp] lemma sep_swell (r) : (swell r x).Sep ↔ x.Sep := by simp [Config.Sep]

@[simp] lemma holds_swell (r) (p : S.Site) {B : Type*} (f : α → B) :
    (swell r x).Holds p f ↔ x.Holds p f := by simp [Holds]

@[simp] lemma swell_zero : swell 0 x = x := by induction x using Config.induction_on <;> simp [*]

lemma swell_pull (r) (g : β → α) : swell r (pull g x) = pull g (swell r x) := by
  induction x using Config.induction_on <;> simp [*]


lemma swell_prod (r) (y : Config S K β) :
    swell r (x.prod y) = (swell r x).prod (swell r y) := by simp [Config.prod,swell_pull]

lemma scale_swell (r a) : scale a (swell r x) = swell (a*r) (scale a x) := by
  induction x using Config.induction_on <;> simp [*,mul_sub,mul_add]

lemma swell_mix (h : Mix t x y z) (a b) :
    Mix t (swell a x) (swell b y) (swell ((1-t)*a+t*b) z) := by
  have md (c s c' s') (r : Band) (f : α → 𝓞 K) :
      Mix t (swell a (mask (S:=S) r f c s)) (swell b (mask r f c' s'))
        (swell ((1-t)*a+t*b) (mask r f ((1-t)*c+t*c') ((1-t)*s+t*s'))) := by
    rw [swell_mask,swell_mask,swell_mask]
    convert Mix.mask using 2 <;> ring
  induction h with
  | add _ _ i j => simpa using i.add j
  | record f h => simp only [swell_record]; exact Mix.record _ h
  | mask => exact md ..
  | refl x =>
    induction x using Config.induction_on with
    | add _ _ i j => simpa using i.add j
    | mask r f c s =>
      simpa [← add_mul] using md c s c s r f
    | _ => simp; exact Mix.refl _


lemma swell_mix' (h : Mix t x y z) (a) :
    Mix t (swell a x) (swell a y) (swell a z) := by
  simpa [← add_mul] using swell_mix h a a

lemma swell_strict (hx : x.Good) {r} (hr : 0 < r) : Strict (swell r x) := by
  simp [Strict,inflate]
  exact fun z hz => add_pos_of_nonneg_of_pos (hx z hz) hr

lemma swell_interior (hx : x.Valid) {r} (hr : 0 < r) : Interior (swell r x) :=
  ⟨(sep_swell r).mpr hx.sep,swell_strict hx.good hr⟩

lemma Interior.nhds (hx : Interior x) : ∀ᶠ r in 𝓝 0, Interior (swell r x) := by
  simp [Interior,hx.1,Strict,inflate]
  simp_rw [← Multiset.mem_toFinset]
  rw [eventually_all_finset]
  intro z hz
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr (hx.2 z (by simpa using hz)))] with r hr
  exact neg_lt_iff_pos_add'.mp hr
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Linearize -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open MeasureTheory
open scoped CompactlySupported

section Linear

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A ray of translations preserving the graph. -/
def Extends (S : Set (V × ℝ)) (x : V × ℝ) : Prop :=
  ∀ y ∈ S, ∀ r : ℝ, 0 < r → y + r • x ∈ S

variable {S : Set (V × ℝ)} {x y : V × ℝ}

lemma Extends.zero : Extends S 0 :=
  fun _ hy _ _ => by simpa

lemma Extends.add (hx : Extends S x) (hy : Extends S y) :
    Extends S (x+y) := fun z hz r hr => by
  rw [smul_add, ← add_assoc]
  exact hy _ (hx _ hz r hr) _ hr

lemma Extends.smul (hx : Extends S x) {t : ℝ} (ht : 0 < t) :
    Extends S (t • x) := fun z hz r hr => by
  rw [smul_smul]
  exact hx _ hz _ (mul_pos hr ht)


private def rel (S : Set (V × ℝ)) (x : V × ℝ) : Submodule ℝ (V × ℝ) := {
  carrier := {y | ∃ a b, Extends S a ∧ Extends S b ∧ ∃ r : ℝ, y = a - b + r • x}
  zero_mem' := ⟨0,0,.zero,.zero,0,by simp⟩
  , add_mem' := by
    rintro _ _ ⟨a,b,ha,hb,r,rfl⟩ ⟨c,d,hc,hd,t,rfl⟩
    exact ⟨_,_,ha.add hc,hb.add hd,r+t,by rw [add_smul]; abel⟩
  smul_mem' := by
    rintro r _ ⟨a,b,ha,hb,t,rfl⟩
    rcases lt_trichotomy 0 r with h | rfl | h
    · exact ⟨_,_,ha.smul h,hb.smul h,r*t,by rw [smul_add,smul_sub,smul_smul]⟩
    · exact ⟨0,0,.zero,.zero,0,by simp⟩
    · exact ⟨_,_, hb.smul (neg_pos.mpr h),ha.smul (neg_pos.mpr h),r*t,
        by rw [smul_add,smul_sub,smul_smul,neg_smul,neg_smul]; abel⟩
}

private lemma rotate (h0 : 0 ∈ S) (hx : x ∈ S) (hy : y ∈ rel S x) :
    ∃ c ∈ S, ∃ d ∈ S, ∃ s : ℝ, 0 < s ∧ s • y = d - c := by
  obtain ⟨a,b,ha,hb,r,rfl⟩ := hy

  rcases lt_trichotomy 0 r with h | rfl | h
  · have hp := inv_pos.mpr h
    exact ⟨_,hb _ h0 _ hp,_,ha _ hx _ hp,_,hp, by
      rw [smul_add,smul_sub,smul_smul,inv_mul_cancel₀ h.ne',one_smul]; abel⟩
  · exact ⟨_,hb _ h0 _ zero_lt_one,_,ha _ h0 _ zero_lt_one,_,zero_lt_one,by simp⟩
  · have hp : 0 < -r⁻¹ := neg_pos.mpr (inv_neg''.mpr h)
    exact ⟨_,hb _ hx _ hp,_,ha _ h0 _ hp,_,hp,by
      rw [smul_add,smul_sub,smul_smul,neg_mul,inv_mul_cancel₀ h.ne,neg_smul (1:ℝ),one_smul]
      abel⟩

variable [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]

lemma linearize (h0 : 0 ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2)
    (hd : ∀ v : V, ∃ y, Extends S y ∧ v ≤ y.1) :
    ∃ g : V →ₗ[ℝ] ℝ, Monotone g ∧ g x.1 = x.2 ∧ ∀ y, Extends S y → g y.1 = y.2 := by
  have pos y (hy : y ∈ rel S x) (h : 0 ≤ y.1) : 0 ≤ y.2 := by
    obtain ⟨a,ha,b,hb,r,hr,e⟩ := rotate h0 hx hy

    have h' : 0 ≤ (r • y).1 := smul_nonneg hr.le h
    rw [e] at h'
    have h'' : 0 ≤ (r • y).2 := by
      rw [e]
      exact sub_nonneg.mpr (hm _ ha _ hb (sub_nonneg.mp h'))
    exact nonneg_of_mul_nonneg_right h'' hr
  let f := (rel S x).toLinearPMap
  have hf : f.graph = rel S x := by
    apply Submodule.toLinearPMap_graph_eq
    intro y hy he
    exact le_antisymm (neg_nonneg.mp (pos _ ((rel S x).neg_mem hy)
      (by simp [he]))) (pos _ hy he.ge)
  have mem y (he : Extends S y) : y ∈ rel S x := ⟨y,0,he,.zero,0,by simp⟩
  obtain ⟨g,hg,hpos⟩ := riesz_extension (PointedCone.positive ℝ V) f
    (fun y hy => pos (y,f y) (by rw [← hf]; exact f.mem_graph y) hy)
    (fun v => by
      obtain ⟨y,he,hle⟩ := hd (-v)
      have := mem _ he
      rw [← hf,f.mem_graph_iff] at this
      obtain ⟨a,ha,-⟩ := this
      exact ⟨a,neg_le_iff_add_nonneg.mp (by rw [ha]; exact hle)⟩)
  have hg' y (hy : y ∈ rel S x) : g y.1 = y.2 := by
    rw [← hf, f.mem_graph_iff] at hy
    obtain ⟨a,ha,he⟩ := hy
    rw [← ha,hg,he]

  refine ⟨g,?_,hg' _ ⟨0,0,.zero,.zero,1,by simp⟩,fun y hy => hg' y (mem y hy)⟩
  intro a b hab
  rw [← sub_nonneg, ← map_sub]
  exact hpos _ (sub_nonneg.mpr hab)

omit [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V] in
lemma Extends.sum {ι : Type*} (s : Finset ι) (e : ι → V × ℝ) (h : ∀ i, Extends S (e i)) :
    Extends S (∑ i ∈ s, e i) :=
  Finset.sum_induction _ _ (@Extends.add _ _ _ S) .zero (fun i _ => h i)

end Linear

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma representing {S : Set ((X →C_c ℝ) × ℝ)} {x} (h0 : 0 ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 → a.2 ≤ b.2)
    (hc : ∀ z : X, ∃ y, Extends S y ∧ 0 ≤ y.1 ∧ 0 < y.1 z) :
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧ (∫ z, x.1 z ∂μ) = x.2 ∧
      ∀ y, Extends S y → (∫ z, y.1 z ∂μ) = y.2 := by
  have : PosSMulMono ℝ (X →C_c ℝ) :=
    ⟨fun _ hs _ _ h z => mul_le_mul_of_nonneg_left (h z) hs⟩
  suffices hd : ∀ v, ∃ y, Extends S y ∧ v ≤ y.1 by
    obtain ⟨g,hg,h1,h2⟩ := linearize h0 hx hm hd
    exact ⟨RealRMK.rieszMeasure ⟨g,hg⟩,inferInstance,
      (RealRMK.integral_rieszMeasure _ _).trans h1,
      fun y hy => (RealRMK.integral_rieszMeasure _ _).trans (h2 y hy)⟩
  intro f
  have cov z : ∃ y, Extends S y ∧ 0 ≤ y.1 ∧ f z < y.1 z := by
    obtain ⟨y,hy,hn,hp⟩ := hc z
    obtain ⟨r,hr,h⟩ : ∃ r : ℝ, 0 < r ∧ f z / y.1 z < r :=
      (exists_gt (max 0 (f z / y.1 z))).imp (fun r => max_lt_iff.mp)
    exact ⟨_,hy.smul hr,smul_nonneg hr.le hn,(div_lt_iff₀ hp).mp h⟩
  choose e he hn hp using cov
  obtain ⟨s,hs⟩ := f.hasCompactSupport.elim_finite_subcover
    (fun z => {w | f w < (e z).1 w}) (fun z => isOpen_lt f.continuous (e z).1.continuous)
    (fun w _ => Set.mem_iUnion.mpr ⟨w,hp w⟩)

  refine ⟨_,.sum s e he,fun z => ?_⟩
  rw [Prod.fst_sum,CompactlySupportedContinuousMap.sum_apply]
  by_cases hz : z ∈ tsupport f
  · obtain ⟨w,hw,h⟩ := Set.mem_iUnion₂.mp (hs hz)
    exact le_trans (show f z < (e w).1 z from h).le
      (Finset.single_le_sum (fun i _ => hn i z) hw)
  · rw [image_eq_zero_of_notMem_tsupport hz]
    exact Finset.sum_nonneg (fun i _ => hn i z)
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Housing_Basic -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

/-- Center and width of a rectangle. No sign requirements here. -/
structure Rect (d : ℕ) where
  c : Fin d → ℝ
  w : Fin d → ℝ

theorem Rect.ext {d : ℕ} {x y : Rect d}
    (h1 : x.c = y.c) (h2 : x.w = y.w) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Tag := Fin 6
abbrev Tags := Tag → ℝ
/-- Ballast then tags; tag zero is H. -/
abbrev Axis (d : ℕ) := Fin d ⊕ Tag

abbrev Momentum (d : ℕ) := Option (Axis d) → ℝ

namespace Rect

variable {d : ℕ}

def Mem (R : Rect d) (x : Point d) : Prop :=
  ∀ i, |x i - R.c i| ≤ R.w i / 2

def vol (R : Rect d) : ℝ := ∏ i, R.w i

def core (R : Rect d) (σ : ℝ) : Rect d :=
  ⟨R.c, fun i ↦ (1 - σ) * R.w i⟩

end Rect

/-- Numeric parameters; further scale constraints to be imposed separately.
Convention: d large; s small (e.g., exp(-d^.2)); choose radial levels in
[zmin,M]. epsilon very small even vs 1/M.
-/
structure Env where
  d : ℕ
  s : ℝ
  zmin : ℝ
  M : ℝ
  eps : ℝ

/-- Y vertical share center, essentially pinned on paths. -/
def Env.delta (e : Env) : ℝ := e.eps * e.s ^ 20

/-- Path endpoint tag trim fraction. -/
def Env.guard (e : Env) : ℝ := e.s ^ 5

/-- Fine fraction for activation certificate premises. -/
def Env.margin (e : Env) : ℝ := e.s ^ 100

/-- Radius/gap coarse marker (upper bound on e.g. cell ballast widths). -/
def Env.dust (e : Env) : ℝ := e.s ^ 1000

/-- Numeric regime sufficient for basic housing geometry. -/
structure Env.Valid (e : Env) : Prop where
  d_lo : 1000 ≤ (e.d : ℝ)
  s_pos : 0 < e.s
  s_hi : (e.d : ℝ) ^ 2 * e.s ≤ 1
  z_lo : 1 / e.s ^ 1000 ≤ e.zmin
  m_lo : e.zmin ≤ e.M
  eps_pos : 0 < e.eps
  eps_hi : e.eps * e.M ^ 10 ≤ 1

/-- Slot sector data. `z` is nominal level of each ballast coordinate;
so under validity/admissibility, in the section at vertical coordinate 1,
the Euclidean norm is close in ratio to `√d * z`. -/
structure Cell (d : ℕ) where
  z : ℝ
  tag : Tags
  box : Rect d

theorem Cell.ext {d : ℕ} {x y : Cell d}
    (h1 : x.z = y.z) (h2 : x.tag = y.tag) (h3 : x.box = y.box) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

/-- Multiplier sector data. Under admissibility the active shift is a signed unit;
`box` is measured per unit of active-tag travel. -/
structure Brick (d : ℕ) where
  active : Tag
  shift : Tags
  box : Rect d

theorem Brick.ext {d : ℕ} {x y : Brick d}
    (h1 : x.active = y.active) (h2 : x.shift = y.shift) (h3 : x.box = y.box) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

/-- Instance with H re-centered (for the two parities). -/
def Cell.withH {d} (x : Cell d) (h : ℝ) : Cell d :=
  { x with tag := fun i => if i = 0 then h else x.tag i }

structure GoodCell (e : Env) (x : Cell e.d) : Prop where
  z_lo : e.zmin ≤ x.z
  z_hi : x.z ≤ e.M
  tag_bdd (i) : |x.tag i| ≤ e.d
  near (i) : |x.box.c i - x.z| ≤ e.dust
  lo (i) : 1 / e.M ≤ x.box.w i
  hi (i) : x.box.w i ≤ e.dust

structure GoodBrick (e : Env) (b : Brick e.d) : Prop where
  step : |b.shift b.active| = 1
  shift_bdd (i) : |b.shift i| ≤ 2 * e.d
  far (i) : |b.box.c i| ≤ e.M
  lo (i) : 1 / e.M ≤ b.box.w i
  hi (i) : b.box.w i ≤ e.dust

/-- Homogeneous cell condition; trims tags by fraction `t` when requested. -/
structure CellCone (e : Env) (x : Cell e.d)
    (v : Momentum e.d) (t : ℝ := 0) : Prop where
  r0 : 0 ≤ v none
  tags (i) : |v (some (.inr i)) - v none * x.tag i| ≤ v none * ((1 - t) * e.eps / 2)
  ball (i) : |v (some (.inl i)) - v none * x.box.c i| ≤ v none * (x.box.w i / 2)

def Brick.travel {d} (b : Brick d) (v : Momentum d) : ℝ :=
  v (some (.inr b.active)) * b.shift b.active

/-- Homogeneous brick condition keyed to the signed active coordinate.
Inactive-tag errors are much smaller than tag widths. -/
structure BrickCone (e : Env) (b : Brick e.d) (v : Momentum e.d) :
    Prop where
  travel_nonneg : 0 ≤ b.travel v
  vertical :
    |v none - b.travel v * e.delta| ≤ b.travel v * e.delta * e.s ^ 10
  tags (i) : |v (some (.inr i)) - b.travel v * b.shift i| ≤
    b.travel v * e.eps * e.s ^ 10
  ball (i) : |v (some (.inl i)) - b.travel v * b.box.c i| ≤
    b.travel v * (b.box.w i / 2)

/-- Payload up to a common mass normalization, per nominal
volume times nominal density. -/
def Cell.payload {d} (x : Cell d) : ℝ :=
  x.box.vol / x.z ^ (d + 8)

/-- One whole primitive stack. Slots have color; cell depends only on color.
No model-mass normalization included. -/
structure Stock (d : ℕ) where
  C : Type
  [cfin : Finite C]
  cell : C → Cell d
  Y : Type
  [yfin : Finite Y]
  brick : Y → Brick d
  slot : Type
  [sfin : Finite slot]
  color : slot → C

instance {d : ℕ} (x : Stock d) : Finite x.C := x.cfin
instance {d : ℕ} (x : Stock d) : Finite x.Y := x.yfin
instance {d : ℕ} (x : Stock d) : Finite x.slot := x.sfin

def Stock.place {d} (S : Stock d) (i : S.slot) : Cell d := S.cell (S.color i)

/-- Basic admissibility; counts deliberately capped **without** tag-width
losses. -/
structure Fits (e : Env) (S : Stock e.d) : Prop where
  cells (c) : GoodCell e (S.cell c)
  bricks (y) : GoodBrick e (S.brick y)
  tag_h (c) : (S.cell c).tag 0 = 0
  shift_h (y) : (S.brick y).shift 0 = 0
  inhabited : Nonempty S.slot
  count_cell : Nat.card S.C ≤ e.M
  count_brick : Nat.card S.Y ≤ e.M
  count_slot : Nat.card S.slot ≤ e.M

abbrev Stock.Table {d} (S : Stock d) := S.slot → S.slot → S.Y → ℤ

/-- Trit gate, shape `z x y` (target slot, source slot, fuel label).
Support restriction by exact tag centers. -/
structure Gate {d} (S : Stock d) (G : S.Table) : Prop where
  trit (z x y) : |G z x y| ≤ 1
  tags {z x y} : G z x y ≠ 0 →
    ∀ i, (S.place z).tag i - (S.place x).tag i = (S.brick y).shift i

end OAI.NumberTheory.EllipticRank.Housing
end
end
end

/- OAI_NumberTheory_EllipticRank_Housing_Ops -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

abbrev Stock.Scalar {d} (S : Stock d) := S.slot → S.slot → ℤ

section Scalar
variable {d : ℕ} (S : Stock d)

/-- Signed incomplete permutation preserving color. -/
structure Scalar (u : S.Scalar) : Prop where
  trit (z x) : |u z x| ≤ 1
  row {z x x'} : u z x ≠ 0 → u z x' ≠ 0 → x = x'
  col {z z' x} : u z x ≠ 0 → u z' x ≠ 0 → z = z'
  color {z x} : u z x ≠ 0 → S.color z = S.color x

def Stock.identity : S.Scalar := fun z x => if z = x then 1 else 0

def Stock.mul (u v : S.Scalar) : S.Scalar := fun z x => ∑ᶠ i, u z i * v i x

def Stock.post (u : S.Scalar) (G : S.Table) : S.Table :=
  fun z x y => ∑ᶠ i, u z i * G i x y

def Stock.pre (G : S.Table) (u : S.Scalar) : S.Table :=
  fun z x y => ∑ᶠ i, G z i y * u i x
end Scalar

/-- Boxes interior-disjoint by separation. -/
def Rect.Apart {d} (R T : Rect d) : Prop :=
  ∃ i, (R.w i + T.w i) / 2 ≤ |R.c i - T.c i|

variable (e : Env) (S : Stock e.d)

/-- Zero criterion: no nonzero-term path normalized to vertical endpoint 1. -/
def Missing (G : S.Table) : Prop :=
  ∀ z x y h, |h| ≤ 1 →
  ∀ p q, CellCone e ((S.place x).withH h) p →
    BrickCone e (S.brick y) q →
    CellCone e ((S.place z).withH h) (p + q) → (p + q) none = 1 →
    G z x y = 0

/-- Every contributing link agrees with a predicted coefficient of the
raw triple product. Such links have interior-disjoint intermediate boxes, covering all
normalized path intermediates between tag-trimmed endpoints if required. -/
structure Vote (F G : S.Table) (z x : S.slot) (v y : S.Y) (c : ℤ) : Prop where
  agrees i : F z i v ≠ 0 → G i x y ≠ 0 → F z i v * G i x y = c
  apart i j : i ≠ j → F z i v ≠ 0 → G i x y ≠ 0 → F z j v ≠ 0 → G j x y ≠ 0 →
    (S.place i).box.Apart (S.place j).box
  cover : c ≠ 0 → ∀ h, |h| ≤ 1 →
    ∀ p q r, CellCone e ((S.place x).withH h) p e.guard →
      BrickCone e (S.brick y) q → BrickCone e (S.brick v) r →
      CellCone e ((S.place z).withH h) (p + q + r) e.guard →
      (p + q + r) none = 1 →
      ∃ i, F z i v ≠ 0 ∧ G i x y ≠ 0 ∧ CellCone e ((S.place i).withH h) (p + q)

/-- Criterion for `F ∘ G = F' ∘ G'` in an action satisfying the square law. -/
def Square (F G F' G' : S.Table) : Prop :=
  ∀ z x v y, ∃ c, Vote e S F G z x v y c ∧ Vote e S F' G' z x y v c

end OAI.NumberTheory.EllipticRank.Housing
end
end
end

/- OAI_NumberTheory_EllipticRank_Housing_Region -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank.Wind

def zoneOf {ι : Type} [Fintype ι] (P : Mom ι → Prop) : Sector ι :=
  if h : ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔ P p then h.choose
  else Classical.ofNonempty

def cellSector (e : Env) (x : Cell e.d) (t : ℝ := 0) : Sector (Axis e.d) :=
  zoneOf (fun p => CellCone e x p t)

def brickSector (e : Env) (b : Brick e.d) : Sector (Axis e.d) :=
  zoneOf (BrickCone e b)

end OAI.NumberTheory.EllipticRank.Housing
end
end
end

/- OAI_NumberTheory_EllipticRank_Housing_Ready -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank Wind Apex

variable (e : Env) (S : Stock e.d)

/-- Sector problem after repeating slots with shared fuel, and recentering tag 0. -/
def activation (G : S.Table) {D : Type} [Finite D] (h : D → ℝ) :
    Problem (Axis e.d) where
  X := S.slot × D
  Y := S.Y
  Z := S.slot × D
  sx x := cellSector e ((S.place x.1).withH (h x.2))
  sy y := brickSector e (S.brick y)
  sz z := cellSector e ((S.place z.1).withH (h z.2))
  edge x y z := x.2 = z.2 ∧ G z.1 x.1 y ≠ 0

def Env.repeatCap : ℝ := 1 / e.s ^ 10

def activationMass {D : Type} [Finite D] (h : D → ℝ) : ℝ :=
  ∑ᶠ x : S.slot × D, (cellSector e ((S.place x.1).withH (h x.2))).mass

/-- Criterion for when `Geo.Active` will demand a gate's monicity. Requires
near-full ACT claims even on repetition, within a budget also tracking N. -/
structure Ready (tol : ℝ) (G : S.Table) : Prop where
  gate : Gate S G
  nonneg (z x y) : 0 ≤ G z x y
  activates {D : Type} [Finite D] (h : D → ℝ) (N : ℝ) :
    (∀ i, |h i| ≤ 1) → 1 ≤ N → Nat.card D * N ≤ e.repeatCap →
      ACT.Activates (activation e S G h) N
        ((1 - tol) * Real.log 2 * activationMass e S h)

end OAI.NumberTheory.EllipticRank.Housing
end
end
end

/- OAI_NumberTheory_ExtendedRiemannHypothesis_Pressure_Tag_Valuation -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Legendre estimates for local comparison

We state the bounds on **logarithmic charges** used in mask exchange. Uniformity
about which place lies over the prime is important here: the hot price (including
the absolute value) may vary with `t`, with our control coming entirely from its value
on the rational integer `p`.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {p : ℕ}

section
variable {K : Type*} [Field K]

/-! ## Restriction of a hot absolute value -/

lemma av_natCast_of_not_dvd (hp : p.Prime) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hv' : v p < 1) {n : ℕ} (hn : ¬p ∣ n) : v n = 1 := by
  refine le_antisymm (hv.apply_natCast_le_one (by simp) (map_one v)) ?_
  by_contra! hvn
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have h : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (fun z : ℤ => (z : K)) hab
  apply lt_irrefl (1 : ℝ)
  calc
    1 = v ((a : K) * p + (b : K) * n) := by rw [h, map_one]
    _ ≤ max (v ((a : K) * p)) (v ((b : K) * n)) := hv _ _
    _ < 1 := by
      simp only [map_mul, max_lt_iff]
      have hbnd (z : ℤ) : v z ≤ 1 :=
        hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg
      exact ⟨(mul_le_of_le_one_left (v.nonneg _) (hbnd a)).trans_lt hv',
        (mul_le_of_le_one_left (v.nonneg _) (hbnd b)).trans_lt hvn⟩

variable [hp : Fact p.Prime]

lemma av_natCast {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    {n : ℕ} (hn : n ≠ 0) : v n = v p ^ padicValNat p n := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, av_natCast_of_not_dvd hp.out hv hv'
    (Nat.not_dvd_ordCompl hp.out hn), mul_one, Nat.cast_pow, map_pow,
    Nat.factorization_def _ hp.out, Nat.padicValNat_def]

end

variable [hp : Fact p.Prime]

/-! ## Legendre defect -/

/-- The digit sum divided by `p-1`, in charge units. -/
def defect (p j : ℕ) : ℝ := (j : ℝ) / ((p : ℝ) - 1) - padicValNat p j.factorial

lemma defect_nonneg (j : ℕ) : 0 ≤ defect p j := by
  by_cases hj : j = 0
  · simp [hj, defect, Nat.padicValNat_def]
  unfold defect
  rw [sub_nonneg, le_div_iff₀' (sub_pos.mpr (by exact_mod_cast hp.out.one_lt) :
    0 < (p : ℝ) - 1)]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le, Nat.padicValNat_def]
  exact_mod_cast (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hj).le

lemma defect_div (j : ℕ) :
    defect p j = defect p (j / p) + ((j % p : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  unfold defect
  simp only [Nat.padicValNat_def]
  rw [← multiplicity_mul_div_factorial (p := p) j, multiplicity_factorial_mul,
    Nat.cast_add]
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hj : (j : ℝ) = p * ((j / p : ℕ) : ℝ) + ((j % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j p).symm
  field_simp [(sub_pos.mpr h).ne']
  linarith

/-- Sub-linearity; no explicit logarithmic estimate needed. -/
lemma defect_le (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    defect p j ≤ ε * j + 2 / ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases le_or_gt (j : ℝ) (2 / ε) with hj | hj
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hε.le (Nat.cast_nonneg _)))
      exact ((sub_le_self _ (Nat.cast_nonneg _)).trans
        (div_le_self (Nat.cast_nonneg _) (by linarith))).trans hj
    have hj0 : 0 < j := by exact_mod_cast lt_trans (by positivity : 0 < 2 / ε) hj
    have hm : ((j % p : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast Nat.mod_lt j hp.out.pos
    have hdiv : 2 * ((j / p : ℕ) : ℝ) ≤ j := by
      refine (mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast Nat.mul_div_le j p
    rw [defect_div]
    calc
      _ ≤ (ε * ((j / p : ℕ) : ℝ) + 2 / ε) + 1 := add_le_add (ih _ (Nat.div_lt_self hj0 hp.out.one_lt))
          ((div_le_one (by linarith)).mpr (by linarith))
      _ ≤ _ := by
        have hk := mul_le_mul_of_nonneg_left hdiv hε.le
        linarith only [hk, (div_lt_iff₀ hε).mp hj]

/-! ## Charges of the roots and exponential -/

variable {R K : Type} [CommRing R] [Field K] (D : LocalData R K p)

lemma log_pi (v : AbsoluteValue K ℝ) :
    Real.log (v D.pi) = Real.log (v p) / ((p : ℝ) - 1) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  apply (eq_div_iff (sub_pos.mpr h).ne').mpr
  rw [mul_comm]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le,
    ← Real.log_pow, ← map_pow, D.pi_spec, v.map_neg]

lemma log_s (v : AbsoluteValue K ℝ) :
    Real.log (v D.s) = -Real.log (v p) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := congrArg (fun x => Real.log (v x)) D.s_spec
  simp only [map_pow, Real.log_pow, map_inv₀, Real.log_inv, Nat.cast_sub hp.out.one_lt.le,
    Nat.cast_one, Nat.cast_pow] at h
  field_simp
  linarith only [h]

lemma log_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    Real.log (v (D.coeff j)) = defect p j * Real.log (v p) := by
  rw [coeff, map_div₀, Real.log_div (v.pos (pow_ne_zero _ D.pi_ne_zero)).ne'
    (v.pos (Nat.cast_ne_zero.mpr j.factorial_ne_zero)).ne', map_pow,
    av_natCast hv hv' j.factorial_ne_zero, Real.log_pow, Real.log_pow, log_pi, defect]
  ring

lemma av_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    v (D.coeff j) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), D.log_coeff hv hv']
  exact mul_nonpos_of_nonneg_of_nonpos (defect_nonneg _) (Real.log_nonpos (v.nonneg _) hv'.le)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Value -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Limit stock cost, continuous on finite cones. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open Filter Topology

lemma limit_between {I : Type*} {u : Ultrafilter I} {a b f : I → ℝ} {x y : ℝ}
    (ha : Tendsto a u (𝓝 x)) (hb : Tendsto b u (𝓝 y))
    (h : ∀ᶠ i in (u : Filter I), a i ≤ f i ∧ f i ≤ b i) :
    ∃ z, Tendsto f u (𝓝 z) := by
  have hk : ∀ᶠ i in (u : Filter I), f i ∈ Set.Icc (x-1) (y+1) := by
    filter_upwards [h, ha.eventually (lt_mem_nhds (show x-1 < x from by linarith)),
      hb.eventually (gt_mem_nhds (show y < y+1 from by linarith))]
    exact fun i h a b => ⟨a.le.trans h.1, h.2.trans b.le⟩

  obtain ⟨z,_,hz⟩ := (isCompact_Icc (a := x-1) (b := y+1)).ultrafilter_le_nhds
    (u.map f) (le_principal_iff.mpr hk)
  exact ⟨z,hz⟩

namespace Session

variable (s : Session P K) {a b : ℕ → Goods S K} {x y : Stock (Goods S K)}

def Q (x : Stock (Goods S K)) : ℝ :=
  sInf {r | ∃ a, Rate P a x ∧ Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 r)}

variable [Fintype V] [Nonempty V]

private lemma inc_limit (a : ℕ → Goods S K) (h : Rate P b y) :
    ∃ z, Tendsto (fun n => P.ρ n * (s.raw (a n * b n) - s.raw (a n))) P.ultra (𝓝 z) ∧
      s.k * bill s.high y ≤ z ∧ z ≤ s.k * bill s.high y + P.spread * bill size y := by
  have hl := (h.cost _ s.high_mul).const_mul s.k
  have hu := hl.add ((h.cost _ size_mul).const_mul P.spread)
  have hz n : let lo := s.k * (P.ρ n * s.high (b n))
      let f := P.ρ n * (s.raw (a n * b n) - s.raw (a n))
      lo ≤ f ∧ f ≤ lo + P.spread * (P.ρ n * size (b n)) := by
    dsimp
    obtain ⟨h₁,h₂⟩ := s.raw_inc (a n) (b n)
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₁ (P.ρpos n).le]
    · linarith only [mul_le_mul_of_nonneg_left h₂ (P.ρpos n).le]
  obtain ⟨z,t⟩ := limit_between hl hu (Eventually.of_forall hz)
  exact ⟨z,t, le_of_tendsto_of_tendsto' hl t (fun n => (hz n).1),
    le_of_tendsto_of_tendsto' t hu (fun n => (hz n).2)⟩


private lemma same_limit {r r' : ℝ} (ha : Rate P a x) (hb : Rate P b x)
    (ta : Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 r))
    (tb : Tendsto (fun n => P.ρ n * s.raw (b n)) P.ultra (𝓝 r')) :
    r = r' := by
  have aux {a c : ℕ → Goods S K} {r : ℝ} (hc : Rate P c 0)
      (t : Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 r)) :
      Tendsto (fun n => P.ρ n * s.raw (a n * c n)) P.ultra (𝓝 r) := by
    obtain ⟨z,hz,h⟩ := s.inc_limit a hc
    simp only [map_zero,mul_zero,add_zero] at h
    simpa only [le_antisymm h.2 h.1,zero_add,mul_sub,sub_add_cancel]
      using hz.add t
  obtain ⟨c,d,hc,hd,e⟩ := ha.equalize hb
  exact tendsto_nhds_unique (aux hc ta) (by simpa only [e] using aux hd tb)

lemma limit (ha : Rate P a x) :
    Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 (s.Q x)) := by
  obtain ⟨z,hz,_⟩ := s.inc_limit (fun _ => 1) ha
  have t : Tendsto (fun n => P.ρ n * s.raw (a n)) P.ultra (𝓝 z) := by
    simpa [mul_sub] using hz.add (P.ρsmall.mul_const (s.raw 1))
  have e : s.Q x = z :=
    IsLeast.csInf_eq ⟨⟨a,ha,t⟩, fun _ ⟨_,hb,tb⟩ => (s.same_limit ha hb t tb).le⟩
  exact e.symm ▸ t


lemma Q_inc (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s.k * bill s.high y ≤ s.Q (x+y) - s.Q x ∧
    s.Q (x+y) - s.Q x ≤ s.k * bill s.high y + P.spread * bill size y := by
  obtain ⟨a,ha⟩ := P.realize hx
  obtain ⟨b,hb⟩ := P.realize hy
  obtain ⟨z,hz,h⟩ := s.inc_limit a hb
  have e := tendsto_nhds_unique ((s.limit (ha.mul hb)).sub (s.limit ha))
    (by simpa only [mul_sub] using hz)
  exact e.symm ▸ h

@[simp] lemma Q_zero : s.Q 0 = 0 :=
  tendsto_nhds_unique (s.limit .one) (by simpa using P.ρsmall.mul_const (s.raw 1))

def modulus (x y : Stock (Goods S K)) : ℝ :=
  s.k * bill s.high (x-y) + P.spread * bill size ((x ⊔ y) - y)

lemma Q_diff (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s.Q x - s.Q y ≤ s.modulus x y := by
  have h := (s.Q_inc hx (sub_nonneg.mpr (le_sup_left (a := x) (b := y)))).1
  have g := (s.Q_inc hy (sub_nonneg.mpr (le_sup_right (b := y) (a := x)))).2
  rw [add_sub_cancel, map_sub] at h g
  rw [modulus, map_sub]
  linarith only [h,g]

end Session

namespace Offers
variable {E A : Type*} [TopologicalSpace A] {f g : A → Stock E}

lemma sub (h : Offers f) (k : Offers g) : Offers (fun a => f a - g a) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (continuous_const (y := -1)))


lemma max (h : Offers f) (k : Offers g) : Offers (fun a => f a ⊔ g a) :=
  ⟨fun i => (h.cont i).max (k.cont i), (h.fin.and k.fin).mono
    (fun _ t a i hi => by simp [t.1 a i hi,t.2 a i hi])⟩

end Offers

namespace Session
variable (s : Session P K) {A : Type*} [TopologicalSpace A]
  {f g : A → Stock (Goods S K)}

lemma cont_modulus (h : Offers f) (k : Offers g) :
    Continuous (fun a => s.modulus (f a) (g a)) := by
  unfold modulus
  apply Continuous.add
  · exact continuous_const.mul ((h.sub k).pay (p := fun _ => s.high) (fun _ => continuous_const))
  · exact continuous_const.mul (((h.max k).sub k).pay (p := fun _ => size) (fun _ => continuous_const))

lemma cont [Fintype V] [Nonempty V] (h : Offers f) (hp : ∀ a, 0 ≤ f a) :
    Continuous (fun a => s.Q (f a)) := by
  refine continuous_iff_continuousAt.mpr (fun a => tendsto_sub_nhds_zero_iff.mp ?_)
  have lo := (s.cont_modulus (Offers.const (f a)) h).tendsto a |>.neg
  have hi := (s.cont_modulus h (Offers.const (f a))).tendsto a
  have hz : s.modulus (f a) (f a) = 0 := by simp [modulus]
  simp only [hz, neg_zero] at lo hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun b => by linarith only [s.Q_diff (hp a) (hp b)])
    (fun b => s.Q_diff (hp b) (hp a))

end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Digits -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Multiplicity queries

Splitting local masks into binary digits, analogous to
`OAI.NumberTheory.RankCircuits.Modular.Digits`.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

/-- Binary place. -/
def byte (a i : ℕ) := a / 2^i % 2

lemma byte_sum {a n : ℕ} (ha : a ≤ 2^n) :
    a = ∑ i : Fin (n+1), 2^i.val * byte a i.val := by
  induction n generalizing a with
  | zero => interval_cases a <;> simp [byte]
  | succ n ih =>
    rw [pow_succ] at ha
    have h := ih (a := a/2) (by omega)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, byte, pow_succ', pow_zero, Nat.div_one, one_mul,
      mul_assoc, ← Nat.div_div_eq_div_mul, ← Finset.mul_sum]
    unfold byte at h
    rw [← h]
    omega

lemma box_digits [Fintype S] [Nonempty S] [DecidableEq S]
    {L : Layout S X} {g : X → ℕ} {n : ℕ} (hg : L.Pure g) (ha : ∀ x, g x ≤ 2^n) :
    ∃ (d : (S → Fin (n+1)) → ℕ) (f : (S → Fin (n+1)) → X → ℕ),
      (∀ i, Box L (f i)) ∧
      ∀ x, g x = ∑ i, d i * f i x := by
  obtain ⟨G,hG,b,e⟩ := bounded_factors hg ha
  refine ⟨fun i => ∏ s, 2^(i s).val, fun i x => ∏ s, byte (G s x) (i s).val, ?_, ?_⟩

  · intro i
    refine ⟨Layout.pure_prod (fun s _ => ((hG s).then_apply (fun z => byte z _)).pure),
      fun x => Finset.prod_le_one (fun _ _ => by unfold byte; omega)⟩
  intro x
  rw [e, Finset.prod_congr rfl (fun i _ => byte_sum (b i x)), Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

variable [Fintype V] [Nonempty V]

lemma Market.quote_many {M : Layout V A} {b : ℝ}
    {I : Type} [Fintype I] {u : I → A → UnitAddCircle} {n e : ℕ}
    (hd : Fintype.card I ≤ (n+1)^e) (h : ∀ i, P.Quote M (u i) b) :
    P.Quote M (fun a => ∑ i, u i a) (b + P.spread * e * log (n+1)) := by
  have he : fmt I ≤ e * log (n+1) := by
    rw [← Real.log_pow, fmt, Nat.card_eq_fintype_card]
    rcases Nat.eq_zero_or_pos (Fintype.card I) with hc|hc
    · simpa [hc] using Real.log_nonneg (show (1:ℝ) ≤ (n+1)^e from one_le_pow₀ (by simp))
    exact Real.log_le_log (by positivity) (by exact_mod_cast hd)
  refine (quote_sum (card_le_bits _) h).mono ?_
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hle := mul_le_mul_of_nonneg_left ((bits_le I).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))) P.fee_pos.le
  unfold spread
  apply le_of_mul_le_mul_right _ hl
  field_simp
  <;> linarith only [hle]


namespace Session

variable [Fintype S] [Nonempty S] [Fintype X]

lemma mulL (x y : K) : AddMonoidHom.mulLeft x y = x * y := rfl

lemma ask_many (s : Session P K) {L : Layout S X} {T : X → K}
    (ht : T ≠ 0) {M : Layout V A} {g : A × X → ℕ} {χ β}
    (hg : ((M.map P.inc).prod L).Pure g)
    (hχ : Admits s.v χ β)
    {n e : ℕ} (ha : ∀ x, g x ≤ 2^(e*n))
    {z : K} (hb : ∀ x d, d ≤ g x → s.v (d • z) ≤ 1) :
    P.Quote M (reply g (χ.comp (AddMonoidHom.mulLeft z)) T)
      (s.q L T + s.k * β + P.spread * (e * Fintype.card S : ℕ) * log (n+1)) := by
  classical
  obtain ⟨d,f,hf,eq⟩ := box_digits hg ha
  have hc : Fintype.card (S → Fin (e*n+1)) ≤ (n+1)^(e * Fintype.card S) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    gcongr
    rw [add_comm _ 1, add_comm n 1]
    exact_mod_cast (one_add_mul_le_pow (by omega : (-2:ℤ) ≤ n) e)
  have H i :
      P.Quote M (reply (f i) (χ.comp (AddMonoidHom.mulLeft (d i • z))) T)
        (s.q L T + s.k * β) := by
    by_cases hz : ∀ x, f i x = 0
    · exact fun τ => .inl (fun a => by simpa [reply, hz] using (err_pos τ).le)
    push Not at hz
    obtain ⟨x,hx⟩ := hz

    have hd : d i ≤ g x := by
      rw [eq]
      exact le_trans (by exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx) : d i ≤ d i * f i x)
        (Finset.single_le_sum (fun j _ => Nat.zero_le (d j * f j x)) (Finset.mem_univ i))
    have hb' : s.v (d i • z) ≤ exp 0 := by simpa using hb x _ hd
    exact (s.ask ht (hf i) (hχ.mul hb')).mono (by linarith)
  refine (Market.quote_many hc H).adjust ?_ le_rfl
  intro a
  simp only [reply, AddMonoidHom.comp_apply, mulL, smul_mul_assoc,
    map_nsmul, smul_smul, eq, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Kernel -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Bounded-kernel exchange. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem mask_pow [Fintype S] [Fintype X] {L : Layout S X} {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℕ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, Box (L.pow n) (mask i)) ∧
      (∀ i z, mask i z ≠ 0 → c i = tpow m n z) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℕ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, ?_⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · refine ⟨?_, fun z => by unfold mask; split <;> simp⟩
    let gate (s : S) (z) : ℕ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)).symm

  · intro i z h
    have : i = hit z := by simpa [mask] using h
    subst i
    exact (hpow z).symm

namespace Session

variable (s : Session P K) [Fintype X] [Fintype Y] [Fintype Z]

lemma mult_bound {f : Y → K} (h : ColumnBound s.v s.na 1 f)
    {p : Y → ℕ} (hp : ∀ y, p y ≤ 1)
    {z : K} (hz : ∀ y, p y ≠ 0 → z = f y)
    {d : ℕ} (hd : d ≤ ∑ y, p y) : s.v (d • z) ≤ 1 := by
  rw [nsmul_eq_mul, map_mul]
  unfold ColumnBound at h
  split at h
  · next ha =>
      by_cases h0 : ∀ y, p y = 0
      · have : d = 0 := by simpa [h0] using hd
        simp [this]
      push Not at h0
      obtain ⟨y,hy⟩ := h0
      rw [hz y hy]
      exact (mul_le_of_le_one_left (s.v.nonneg (f y)) (s.nat ha d)).trans (h y)
  · rw [s.arch (by simp_all only [Bool.not_eq_true])]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (s.v.nonneg z)) ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (fun y _ => ?_)) h
    by_cases h : p y = 0
    · simpa [h] using s.v.nonneg (f y)
    rw [hz y h]
    exact mul_le_of_le_one_left (s.v.nonneg (f y)) (by exact_mod_cast hp y)

variable [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
  {L : Layout S X} {N : Layout S Y}


lemma q_mask {T : Z × X → K} {U : Z × Y → K} (ht : T ≠ 0) (hu : U ≠ 0)
    {f : X × Y → K} (h : ∀ x, ColumnBound s.v s.na 1 (fun y => f (x,y)))
    (hu' : ∀ z y, U (z,y) = ∑ x, T (z,x) * f (x,y))
    {I : Type} [Fintype I] (c : I → K) (m : I → X × Y → ℕ)
    (he : ∀ a, f a = ∑ i, c i * m i a)
    (hm : ∀ i, Box (L.prod N) (m i))
    (hc : ∀ i a, m i a ≠ 0 → c i = f a)
    {n e d : ℕ} (hd : Fintype.card I ≤ (n+1)^d)
    (ha : Fintype.card Y ≤ 2^(e*n))
    (R : Layout S Z) :
    s.q (R.prod N) U ≤ s.q (R.prod L) T +
      P.spread * (d + e * Fintype.card S : ℕ) * log (n+1) := by
  refine s.upper hu ?_
  intro A M g hg χ β hχ
  let w i (a : (A × Z × X) × Y) :=
    m i (a.1.2.2, a.2) * g (a.1.1, a.1.2.1, a.2)
  have hw i : Box (((M.map P.inc).prod (R.prod L)).prod N) (w i) :=
    by
      let D := ((M.map P.inc).prod (R.prod L)).prod N
      unfold w
      exact Box.mul ((hm i).pull (M := D) (f := fun a => (a.1.2.2, a.2))
        (fun _ _ _ e => ⟨e.1.2.2,e.2⟩)) (hg.pull (M := D) (f := fun a => (a.1.1, a.1.2.1, a.2))
        (fun _ _ _ e => ⟨e.1.1,e.1.2.1,e.2⟩))
  have ha' i a : (∑ y, w i (a,y)) ≤ 2^(e*n) :=
    (Finset.sum_le_sum (fun y _ => (hw i).2 (a,y))).trans (by simpa)
  have hb i (a : A × Z × X) d' (hd' : d' ≤ ∑ y, w i (a,y)) :
      s.v (d' • c i) ≤ 1 :=
    s.mult_bound (h a.2.2) (fun y => (hw i).2 (a,y))
      (fun y h => hc i _ (left_ne_zero_of_mul h)) hd'
  have H := Market.quote_many hd
    (fun i => s.ask_many ht (hw i).1.contract hχ (ha' i) (hb i))
  refine H.adjust ?_ (by push_cast; linarith)
  intro a
  simp only [reply, Fintype.sum_prod_type, hu', he, Finset.mul_sum, map_sum, Finset.smul_sum,
    Finset.sum_smul, w, AddMonoidHom.comp_apply, mulL]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_comm]

  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
  congr 1
  ring

lemma q_exchange {T : X → K} {U : Y → K} (ht : T ≠ 0) (hu : U ≠ 0)
    {f : X × Y → K} (hf : (L.prod N).Pure f)
    (h : ∀ x, ColumnBound s.v s.na 1 (fun y => f (x,y)))
    (hu' : ∀ y, U y = ∑ x, T x * f (x,y))
    (n : ℕ) (R : Layout S Z) {W : Z → K} (hw : W ≠ 0) :
    s.q (R.prod (N.pow n)) (tmul W (tpow U n)) ≤
      s.q (R.prod (L.pow n)) (tmul W (tpow T n)) +
        P.spread * (Fintype.card (X × Y) + bits Y * Fintype.card S : ℕ) * log (n+1) := by
  obtain ⟨I,_,hd,c,m,he,hm,hc⟩ := mask_pow hf n

  let a (p : (Fin n → X) × (Fin n → Y)) (i : Fin n) := (p.1 i, p.2 i)
  have ha : ((L.pow n).prod (N.pow n)).Local ((L.prod N).pow n) a :=
    fun _ _ _ e i => ⟨e.1 i,e.2 i⟩
  refine s.q_mask (f := fun p => tpow f n (a p)) (tmul_ne_zero hw (tpow_ne_zero ht n))
    (tmul_ne_zero hw (tpow_ne_zero hu n)) ?_ ?_ c _ (fun p => he (a p))
    (fun i => (hm i).pull ha) (fun _ _ => hc _ _) hd ?_ R
  · intro x
    unfold ColumnBound at h ⊢
    simp only [tpow_apply,a,map_prod]
    cases hb : s.na
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [← Fintype.prod_sum (fun i y => s.v (f (x i,y)))]
      exact Finset.prod_le_one₀
        (fun _ _ => Finset.sum_nonneg (fun _ _ => s.v.nonneg _))
        (fun _ _ => h _)
    · simp only [hb, ↓reduceIte] at h ⊢
      exact fun y => Finset.prod_le_one₀ (fun _ _ => s.v.nonneg _) (fun _ _ => h _ _)
  · simp only [tmul_apply,tpow_apply,a,hu', Fintype.prod_sum, Finset.prod_mul_distrib,
      Finset.mul_sum, mul_assoc, implies_true]
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  gcongr
  exact card_le_bits Y

end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Bins -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Tint

open Real Set
variable (T : Tint)

def step := (1+100*T.q)*T.h
def n := ⌊(1-500*T.q)*log 2/T.h⌋₊
abbrev Bin := Fin T.n
def c (i : T.Bin) := exp (32*T.q + i.val*T.step)

lemma c_pos (i) : 0 < T.c i := exp_pos _

namespace Good

variable {T} (g : T.Good)
include g

lemma tiny : 0 < T.h ∧ T.h ≤ T.q ∧ 0 < T.δ ∧ T.δ ≤ T.q ∧ T.q ≤ 1/10^6 :=
  ⟨g.h_pos,g.h_le,g.δ_pos,g.δ_le,g.q_le⟩

lemma q_pos : 0 < T.q := g.h_pos.trans_le g.h_le

omit g in
lemma log2 : 1/2 ≤ log 2 := by
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

lemma count : (1-600*T.q)*log 2 ≤ T.n*T.h := by
  have u := (div_lt_iff₀ g.h_pos).mp (Nat.lt_floor_add_one ((1-500*T.q)*log 2/T.h))
  unfold n
  linarith only [u, g.h_le, g.q_pos, mul_le_mul_of_nonneg_left log2 g.q_pos.le]

lemma left (i : T.Bin) : 1+32*T.q ≤ T.c i :=
  le_trans (by have hh := g.h_pos; have hq := g.q_pos; unfold step; linarith only [show (0:ℝ) ≤ i.val * ((1+100*T.q)*T.h) by positivity]) (add_one_le_exp _)

lemma right (i : T.Bin) : T.c i ≤ 2-32*T.q := by
  have k : 32*T.q + i.val*T.step + 32*T.q ≤ log 2 := by
    have d : i.val*T.h ≤ (1-500*T.q)*log 2 := by
      have j := i.isLt
      change i.val < ⌊(1-500*T.q)*log 2/T.h⌋₊ at j
      have h : 0 ≤ (1-500*T.q)*log 2/T.h := div_nonneg
        (mul_nonneg (by linarith only [g.q_le]) (by linarith only [log2])) g.h_pos.le
      exact (le_div_iff₀ g.h_pos).mp ((Nat.cast_le.mpr j.le).trans (Nat.floor_le h))
    have tiny := g.tiny
    have e : (1+100*T.q)*(1-500*T.q) ≤ 1-400*T.q := by nlinarith only [sq_nonneg T.q]
    have f := mul_le_mul_of_nonneg_left d (show 0 ≤ 1+100*T.q by linarith only [g.q_pos])
    have z := mul_le_mul_of_nonneg_right e (show 0 ≤ log 2 by positivity)
    unfold step
    nlinarith only [f,z,mul_le_mul_of_nonneg_left log2 g.q_pos.le,g.q_pos]
  have e := exp_le_exp.mpr k
  rw [exp_add,exp_log (by norm_num)] at e
  change T.c i * _ ≤ _ at e
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (32*T.q)) (T.c_pos i).le
  have h' : 1 ≤ T.c i := by linarith only [g.left i,g.q_pos]
  nlinarith only [h,e,mul_le_mul_of_nonneg_right h' g.q_pos.le]

lemma gap_aux {i j : T.Bin} (hij : i < j) :
    T.c i * (1+T.step) ≤ T.c j := by
  refine (mul_le_mul_of_nonneg_left
    (by simpa only [add_comm] using add_one_le_exp T.step)
    (T.c_pos i).le).trans ?_
  change T.c i * exp T.step ≤ _
  rw [c,c,← exp_add,exp_le_exp]
  change i.val < j.val at hij
  have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
  have hp : 0 ≤ T.step := by
    have := g.q_pos
    have hk := g.h_pos
    unfold step
    positivity
  linarith only [mul_le_mul_of_nonneg_right hh hp]

lemma gap {i j : T.Bin} (hij : i ≠ j) :
    T.c i * (1+20*T.q)*T.h < |T.c i - T.c j| := by
  have q := g.tiny
  rcases hij.lt_or_gt with w | w
  · have e : (1+20*T.q)*T.h < T.step := by unfold step; linarith only [mul_pos g.q_pos g.h_pos]
    linarith only [g.gap_aux w, mul_lt_mul_of_pos_left e (T.c_pos i),neg_le_abs (T.c i - T.c j)]
  · have f : 0 < 1-(1+20*T.q)*T.h := by nlinarith [g.h_le,g.q_le,g.q_pos,g.h_pos]
    have e : 1 < (1+T.step)*(1-(1+20*T.q)*T.h) := by
      have w : (1+100*T.q)*(1+20*T.q)*T.h ≤ 4*T.q :=
        mul_le_mul (by nlinarith [g.q_le,g.q_pos]) g.h_le g.h_pos.le (by norm_num)
      unfold step
      nlinarith only [mul_pos g.q_pos g.h_pos,
        mul_le_mul_of_nonneg_right w g.h_pos.le]
    have t := (mul_lt_mul_of_pos_left e (T.c_pos j))
    rw [mul_one,← mul_assoc] at t
    have k := t.trans_le (mul_le_mul_of_nonneg_right (g.gap_aux w) f.le)
    nlinarith only [k,le_abs_self (T.c i - T.c j)]

lemma middle (i : T.Bin) {x} (hx : |x-1| ≤ 2*T.q) :
    T.c i*x ∈ Ioo (1+10*T.q) (2-10*T.q) := by
  rw [mem_Ioo]
  have q := g.tiny
  have x0 : 0 ≤ x := by linarith only [(abs_le.mp hx).1,g.q_le]
  rw [abs_le] at hx
  constructor
  · have h := mul_le_mul (g.left i) (show 1-2*T.q ≤ x by linarith only [hx.1])
      (by linarith only [g.q_le]) (T.c_pos i).le
    nlinarith only [h,g.q_pos,mul_le_mul_of_nonneg_left g.q_le g.q_pos.le]
  · have h := mul_le_mul (g.right i) (show x ≤ 1+2*T.q by linarith only [hx.2]) x0 (by linarith only [g.q_le])
    nlinarith only [h,g.q_pos,sq_nonneg T.q]

lemma in_x (i : T.Bin) {x} (hx : |x-1| ≤ 2*T.q) :
    T.c i*x ∈ Ioo 1 2 :=
  Ioo_subset_Ioo (by linarith only [g.q_pos]) (by linarith only [g.q_pos]) (g.middle i hx)

lemma in_y (i : T.Bin) {x} (hx : |x-T.δ| ≤ T.q*T.δ) :
    T.c i*x ∈ Ioo T.δ (2*T.δ) := by
  obtain ⟨l,r⟩ := g.in_x i (x := x/T.δ) (by
    have e : x/T.δ - 1 = (x-T.δ)/T.δ := by rw [sub_div,div_self g.δ_pos.ne']
    rw [e,abs_div,abs_of_pos g.δ_pos,div_le_iff₀ g.δ_pos]
    linarith only [hx, mul_pos g.q_pos g.δ_pos])
  rw [← mul_div_assoc,lt_div_iff₀ g.δ_pos,one_mul] at l
  rw [← mul_div_assoc,div_lt_iff₀ g.δ_pos] at r
  exact ⟨l,r⟩

/-- For `w = 0`, any momentum sum forces X bin to match Z bin. Indeed
the Y vertical is tiny compared with bin spacing and X and Z have tight
vertical localization in their bins. -/
lemma rigid {i j k : T.Bin} {x y z : ℝ} (hx : |x-1| ≤ T.h/2)
    (hy : |y-T.δ| ≤ T.q*T.δ) (hz : |z-(1+T.δ)| ≤ T.h/2)
    (e : T.c i*x + T.c j*y = T.c k*z) (w : T.w = 0) :
    i = k := by
  by_contra ne
  have gi := g.gap ne
  have gk := g.gap (Ne.symm ne)
  rw [abs_sub_comm] at gk
  refine (add_lt_add gi gk).not_ge ?_
  have ⟨yl,yr⟩ := g.in_y j hy
  have a := mul_le_mul_of_nonneg_left hx (T.c_pos i).le
  have b := mul_le_mul_of_nonneg_left hz (T.c_pos k).le
  have aux (i : T.Bin) (u : ℝ) : T.c i * |u| = |T.c i * u| := by
    rw [abs_mul,abs_of_pos (T.c_pos _)]
  rw [aux,abs_le] at a b
  have ck : T.c k*T.δ ≤ 2*T.δ :=
    mul_le_mul_of_nonneg_right ((g.right k).trans (by linarith only [g.q_le,g.q_pos])) g.δ_pos.le
  have qh := mul_nonneg g.q_pos.le g.h_pos.le
  have slack (i : T.Bin) := mul_le_mul_of_nonneg_right
    (show 1 ≤ T.c i by linarith only [g.left i,g.q_pos]) qh
  rcases abs_choice (T.c i - T.c k) with h|h <;> rw [h] <;>
    linarith only [a,b,e,ck,yl,yr,g.δ_pos,mul_pos (T.c_pos k) g.δ_pos,
      qh,g.rig w,slack i,slack k]

end Good
end Tint
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Scale -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Laser

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

variable (i : T.Bin) {p : Space ι} {γ : Type} {X : Spot ι γ}

/-- Undilated coordinates. -/
def u (p : Space ι) := (T.c i)⁻¹ • mom ι p

lemma continuous_u : Continuous (u (ι := ι) i) := by unfold u; fun_prop

lemma c_u (p : Space ι) : T.c i • u i p = mom ι p :=
  smul_inv_smul₀ (T.c_pos i).ne' _

lemma fst_u (p : Space ι) : T.c i * u i p none = p.fst :=
  congrFun (c_u i p) none

lemma u_add (p q : Space ι) : u i (p+q) = u i p + u i q := by simp [u,smul_add]

def zone (X : Spot ι γ) := u i ⁻¹' interior X.D

lemma zone_scale : zone i X = T.c i • (mom ι ⁻¹' interior X.D) := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ (T.c_pos i).ne', mem_preimage,map_smul]
  rfl

lemma home (h : X.Good) : closure (zone i X) ⊆ u i ⁻¹' X.D :=
  closure_minimal (preimage_mono interior_subset)
    (h.compact.isClosed.preimage (continuous_u i))

lemma compact_zone (h : X.Good) : IsCompact (closure (zone i X)) := by
  let e := (mom ι).toHomeomorph.trans
    (Homeomorph.smulOfNeZero _ (inv_ne_zero (T.c_pos i).ne'))
  exact (e.isCompact_preimage.mpr h.compact).of_isClosed_subset isClosed_closure (home i h)

lemma zone_cell (h : X.Good) : IsCell (zone i X) :=
  zone_scale (X := X) i ▸ h.cell.smul (T.c_pos i)

open MeasureTheory Momentum

/-- Rates scale inversely by momentum homogeneity. -/
lemma rate_zone {r : ℝ} (w : (frame a).Window (zone i X))
    (money : X.Offers r) :
    r / T.c i < (frame a).mass (zone i X) := by
  have fin : Λ (Space ι) (zone i X) < ⊤ := by
    obtain ⟨b,hb⟩ := w.bounded
    refine (measure_mono ?_).trans_lt (Λ_tail_lt_top _ b.pos)
    intro p hp
    rw [mem_ofPred_eq,← radius_mom]
    exact (hb hp).1.trans_le ((le_abs_self _).trans (abs_le_radius (mom ι p) none))
  have scale : (fun p : Space ι => T.c i • p) ⁻¹' zone i X = mom ι ⁻¹' interior X.D := by
    ext p
    rw [zone_scale,mem_preimage,smul_mem_smul_set_iff₀ (T.c_pos i).ne']
  have meas : MeasurableSet (zone i X) := w.cell.isOpen.measurableSet
  rw [Spot.Offers,← scale,
    ← Measure.map_apply (by fun_prop) meas,
    map_Λ _ (T.c_pos i),Measure.smul_apply,smul_eq_mul,
    ← ofReal_measureReal fin.ne,← ENNReal.ofReal_mul (T.c_pos i).le] at money
  rw [div_lt_iff₀' (T.c_pos i)]
  exact lt_of_not_ge fun e => money.not_ge (ENNReal.ofReal_le_ofReal e)

end Laser
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Trace -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

namespace Laser

/-- With positive weight this compares bin centers to the target `χ(p)/w`:
closer is better. -/
def ray (i : T.Bin) (w : ℝ) (χ : Face ι) (p : Space ι) :=
  2*T.c i*χ (mom ι p) - (T.c i)^2*w

/-- Prepend a score level to select the bin. -/
def score {γ : Type} (i : T.Bin) (w : ℝ) (χ : Face ι) (X : Spot ι γ)
    (p : Space ι) : Tone :=
  (ray i w χ p, X.s (u i p), X.t (u i p))

lemma score_cont {γ : Type} {X : Spot ι γ} (i : T.Bin) (w : ℝ) (χ : Face ι) (h : X.Good) :
    Continuous (score i w χ X) := by
  exact (show Continuous (ray i w χ) by unfold ray; fun_prop).prodMk
    ((h.cs.comp (continuous_u i)).prodMk (h.ct.comp (continuous_u i)))

variable {i j k : T.Bin} {p q : Space ι} {χ : Face ι}

lemma ray_add (i : T.Bin) (χ : Face ι) (p q) :
    ray i T.w χ p + ray i 1 χ q = ray i (T.w+1) χ (p+q) := by
  simp [ray]
  ring

lemma ray_select (g : T.Good) {w : ℝ} (hw : 0 < w)
    (hx : |χ (u i p) - w| ≤ w*T.h/2) (ne : i ≠ k) :
    ray k w χ p < ray i w χ p := by
  let x := χ (mom ι p)/w
  have repr (j : T.Bin) : ray j w χ p = tangent (T.c j) x * w := by
    unfold ray tangent x
    field_simp
  rw [repr,repr]
  refine mul_lt_mul_of_pos_right (tangent_lt ?_) hw
  refine lt_of_le_of_lt ?_ (g.gap ne)
  have e : |χ (u i p)/w - 1| ≤ T.h/2 := by
    have he : χ (u i p)/w - 1 = (χ (u i p)-w)/w := by rw [sub_div,div_self hw.ne']
    rw [he,abs_div,abs_of_pos hw,div_le_iff₀ hw]
    linarith only [hx]
  have xt : x - T.c i = T.c i * (χ (u i p)/w - 1) := by
    unfold x
    conv_lhs => rw [← c_u i p,map_smul,smul_eq_mul]
    ring
  rw [xt,abs_mul,abs_of_pos (T.c_pos i)]
  calc
    _ ≤ 2 * (T.c i * (T.h/2)) := by have := T.c_pos i; gcongr
    _ ≤ _ := by linarith only [mul_pos (mul_pos (T.c_pos i) g.q_pos) g.h_pos]

variable {G : Grouping A} {X : Spot ι G.X} {Y : Spot ι G.Y}
variable {Z : Spot ι G.Z} {a₁ a₂ : ℝ}

/-- Selection of a common bin by the prepended score. Compare with using
bin `k` everywhere; in the zero-weight case X already has bin `k` by
rigidity, so we don't need a separate comparison on X. -/
lemma trace (g : T.Good)
    (gx : Facet.GoodX G T χ a₁ X) (gy : Facet.GoodY G T χ a₂ Y)
    (gz : Facet.GoodZ G T Z)
    (hx : u i p ∈ X.D) (hy : u j q ∈ Y.D) (hz : u k (p+q) ∈ Z.D)
    (h : ray i T.w χ p + ray j 1 χ q ≤ ray k (T.w+1) χ (p+q)) :
    i = k ∧ j = k := by
  rw [← ray_add] at h
  have y (ne : j ≠ k) := ray_select g zero_lt_one
    (by simpa using gy.aim _ hy : |χ (u j q)-1| ≤ 1*T.h/2) ne
  have y' : ray k 1 χ q ≤ ray j 1 χ q := by
    by_cases e : j = k
    · exact le_of_eq (by rw [e])
    · exact (y e).le
  have x : i = k := by
    rcases g.w_nonneg.eq_or_lt with w | w
    · exact g.rigid (gx.rig w.symm _ hx) (gy.shell _ hy) (gz.rig w.symm _ hz)
        (by rw [fst_u,fst_u,fst_u]; rfl) w.symm
    · by_contra ne
      exact h.not_gt (add_lt_add_of_lt_of_le (ray_select g w (gx.aim w _ hx) ne) y')
  refine ⟨x,?_⟩
  rw [x,add_le_add_iff_left] at h
  by_contra ne
  exact h.not_gt (y ne)

end Laser
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Laser -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

namespace Spot

def tagMap {X Y : Type} (f : X → Y) (x : Spot ι X) : Spot ι Y :=
  ⟨x.D, f x.tag, x.s, x.t⟩

lemma Good.tagMap {X Y : Type} {x : Spot ι X} (f : X → Y) (h : x.Good) :
    (x.tagMap f).Good := ⟨h.compact,h.cell,h.cs,h.ct⟩

end Spot

namespace Prism
open Laser
variable (P : Prism A)

/-- Clone each facet for every bin. -/
def fleet : Fleet where
  I := P.T.Bin × P.K
  finite := Fintype.ofFinite _
  c k := (P.F k.2).c

/-- Spot of a slot in original coordinates. -/
def bulb (s : P.fleet.Slot) : Spot ι P.G.Port :=
  Sum.elim
    (fun x => ((P.F s.1.2).x x.1 x.2).tagMap Sum.inl)
    (fun y => ((P.F s.1.2).y y.1 y.2).tagMap Sum.inr)
    s.2

def screen (j : P.fleet.Entry) := (P.F j.1.2).z j.2.1 j.2.2

def weight (s : P.fleet.Slot) : ℝ :=
  Sum.elim (fun _ => P.T.w) (fun _ => 1) s.2

def D (s : P.fleet.Slot) := zone s.1.1 (P.bulb s)
def Z (j : P.fleet.Entry) := zone j.1.1 (P.screen j)

def slot_score (s : P.fleet.Slot) :=
  score s.1.1 (P.weight s) (P.F s.1.2).χ (P.bulb s)

def out_score (j : P.fleet.Entry) :=
  score j.1.1 (P.T.w + 1) (P.F j.1.2).χ (P.screen j)

/-- Probe threshold, scaling with bin factor; rates scale inversely. -/
def h (k : P.fleet.I) := P.T.c k.1 * (1-2*P.T.q) * beat

def rate (s : P.fleet.Slot) := (P.F s.1.2).r s.2 / P.T.c s.1.1

namespace Valid

variable {P} {r : ℝ} (g : P.Valid r)
include g

lemma bulb_good (s) : (P.bulb s).Good := by
  rcases s with ⟨k,x|y⟩
  · exact ((g.facet k.2).gx ..).toGood.tagMap _
  · exact ((g.facet k.2).gy ..).toGood.tagMap _

lemma bulb_money (s) : (P.bulb s).Offers ((P.F s.1.2).r s.2) := by
  rcases s with ⟨k,x|y⟩
  · exact ((g.facet k.2).gx ..).money
  · exact ((g.facet k.2).gy ..).money

lemma gz (j) : Facet.GoodZ P.G P.T (P.screen j) :=
  (g.facet j.1.2).gz j.2.1 j.2.2

lemma cover (s) (p) (hp : p ∈ closure (P.D s)) :
    ∃ i, (P.bulb s).tag = P.G.mark i ∧
      mom ι p ∈ (A.color i).cone ∧ p.fst ∈ Ioo (P.T.minima i) (2*P.T.minima i) := by
  have hx : u s.1.1 p ∈ (P.bulb s).D := home _ (g.bulb_good s) hp
  rw [← c_u s.1.1 p, ← fst_u s.1.1 p]
  rcases s with ⟨k,x|y⟩
  · have f := (g.facet k.2).gx x.1 x.2
    obtain ⟨i,e,v⟩ := f.cover _ hx
    refine ⟨.inl i, congrArg Sum.inl e.symm, Sector.smul (P.T.c_pos _).le v,?_⟩
    simpa [Tint.minima] using g.tint.in_x k.1 (f.shell _ hx)
  · have f := (g.facet k.2).gy y.1 y.2
    obtain ⟨i,e,v⟩ := f.cover _ hx
    exact ⟨.inr i, congrArg Sum.inr e.symm, Sector.smul (P.T.c_pos _).le v,
      g.tint.in_y k.1 (f.shell _ hx)⟩

lemma z_ext (j) (p) (hp : p ∈ closure (P.Z j)) :
    p.fst ∈ Ioo (1+10*P.T.q) (2-10*P.T.q) := by
  rw [← fst_u j.1.1 p]
  exact g.tint.middle _ ((g.gz j).shell _ (home _ (g.gz j).toGood hp))

variable (a)

/-- Stencil on binned facets. Windows scaled and taken open. -/
def stencil : Stencil (frame a) P.fleet P.G.Port where
  D := P.D
  Z := P.Z
  slot s := by
    refine ⟨zone_cell _ (g.bulb_good s),⟨P.T.δ,2,g.tint.δ_pos,
      by linarith only [g.tint.δ_le, g.tint.q_le, g.tint.q_pos]⟩,fun p hp => ?_⟩
    obtain ⟨i,_,_,w⟩ := g.cover s p (subset_closure hp)
    change p.fst ∈ Ioo P.T.δ 2
    rw [mem_Ioo]
    cases i
    · change _ ∈ Ioo (1:ℝ) (2*1) at w
      exact ⟨lt_trans (by linarith only [g.tint.δ_le, g.tint.q_le, g.tint.q_pos]) w.1, w.2.trans_le (by norm_num)⟩
    · change _ ∈ Ioo P.T.δ (2*P.T.δ) at w
      exact ⟨w.1, lt_trans w.2 (by linarith only [g.tint.δ_le, g.tint.q_le, g.tint.q_pos])⟩
  out j := by
    refine ⟨zone_cell _ (g.gz j).toGood,⟨1,2,zero_lt_one,by norm_num⟩,fun p hp => ?_⟩
    obtain ⟨x,y⟩ := g.z_ext j p (subset_closure hp)
    change 1 < p.fst ∧ p.fst < 2
    exact ⟨lt_trans (by linarith only [g.tint.δ_le, g.tint.q_le, g.tint.q_pos]) x, lt_trans y (by linarith only [g.tint.δ_le, g.tint.q_le, g.tint.q_pos])⟩
  tag s := (P.bulb s).tag
  edge j := P.G.parses (P.screen j).tag
  h := P.h
  R := P.rate
  q := P.T.q

end Valid
end Prism
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Seek -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

namespace Prism.Valid
open Laser

variable {P : Prism A} {r : ℝ} (g : P.Valid r)
include g

lemma edge (j s t) (h : Fleet.kept j s t) : (g.stencil a).has j s t := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact (g.facet j.1.2).edge j.2.1 i j.2.2

lemma sum (j s t) (h : Fleet.kept j s t) :
    P.D s + P.D t ⊆ P.Z j := by
  obtain ⟨i,rfl,rfl⟩ := h
  rintro _ ⟨p,hp,q,hq,rfl⟩
  change u j.1.1 (p+q) ∈ interior (P.screen j).D
  rw [u_add]
  have e := (g.facet j.1.2).exact_match j.2.1 i j.2.2
  have sub : interior ((P.F j.1.2).x i j.2.2).D + interior ((P.F j.1.2).y j.2.1 i).D
      ⊆ (P.screen j).D := Set.add_subset_iff.mpr fun _ hx _ hy =>
        (e _ (interior_subset hx) _ (interior_subset hy)).1
  exact interior_maximal sub isOpen_interior.add_right (Set.add_mem_add hp hq)

lemma agree (j s t) (h : Fleet.kept j s t) (p q)
    (hp : p ∈ P.D s) (hq : q ∈ P.D t) :
    P.slot_score s p + P.slot_score t q = P.out_score j (p+q) := by
  obtain ⟨i,rfl,rfl⟩ := h
  have e := (g.facet j.1.2).exact_match j.2.1 i j.2.2
    (u j.1.1 p) (interior_subset hp) (u j.1.1 q) (interior_subset hq)
  rw [← u_add] at e
  exact Prod.ext (ray_add j.1.1 _ _ _) (Prod.ext e.2.1 e.2.2)

/-- Bin score ties on a sum force a single bin by `Laser.trace`.
Then `select` on the underlying facets. -/
lemma gap (j s t) (h : (g.stencil a).has j s t) (nk : ¬ Fleet.kept j s t)
    (p) (hp : p ∈ closure (P.D s)) (q) (hq : q ∈ closure (P.D t))
    (hz : p+q ∈ closure (P.Z j)) :
    Tone.Up (P.slot_score s p + P.slot_score t q - P.out_score j (p+q)) := by
  have hx : u s.1.1 p ∈ (P.bulb s).D := home _ (g.bulb_good _) hp
  have hy : u t.1.1 q ∈ (P.bulb t).D := home _ (g.bulb_good _) hq
  have hc : u j.1.1 (p+q) ∈ (P.screen j).D := home _ (g.gz _).toGood hz
  rcases s with ⟨⟨i,x⟩,⟨l,b⟩|_⟩
  case inr => exact False.elim h
  rcases t with ⟨⟨i',y⟩,_ | ⟨n,l'⟩⟩
  · exact False.elim h
  rcases j with ⟨⟨k,z⟩,n',b'⟩
  obtain ⟨fx,fy⟩ := g.chi x y z l b n l' n' b' h
  dsimp only [slot_score,out_score,score,Tone.Up,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  rw [fx,fy]
  simp only [sub_nonpos,sub_eq_zero,sub_pos]
  intro e
  have gx := (g.facet x).gx l b
  have gy := (g.facet y).gy n l'
  rw [fx] at gx
  rw [fy] at gy
  obtain ⟨ix,iy⟩ := Laser.trace (i := i) (j := i') (k := k) (p := p) (q := q)
    g.tint gx gy ((g.facet z).gz n' b') hx hy hc e
  subst i
  subst i'
  refine ⟨ray_add k _ _ _,?_⟩
  change u k (p+q) ∈ _ at hc
  rw [u_add] at hc ⊢
  intro hs
  obtain ⟨s0,s1⟩ := g.select x y z l b n l' n' b' h _ hx _ hy hc hs
  refine ⟨s0,lt_of_not_ge fun ht => nk ?_⟩
  obtain ⟨ex,ey,el,en,eb⟩ := s1 ht
  subst x
  subst y
  cases el
  cases en
  cases eb
  exact ⟨_,rfl,rfl⟩

lemma scores : Nonempty (g.stencil a).Scores :=
  Stencil.tunes (fun s => compact_zone _ (g.bulb_good s)) P.slot_score P.out_score
    (fun s => score_cont _ _ _ (g.bulb_good s))
    (fun j => score_cont _ _ _ (g.gz j).toGood) g.agree g.gap

end Prism.Valid
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Shine -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

lemma Chunk.Wet.divide {c : Chunk} {R : c.Slot → ℝ} {q d : ℝ}
    (w : c.Wet R q) (hd : 0 < d) :
    c.Wet (fun s => R s/d) q := by
  refine ⟨w.q_pos,w.q_le,fun s => div_pos (w.rate s) hd,fun h => ?_⟩
  rcases w.service h with ⟨l,m,e⟩ | ⟨x,y,xp,yp,xr,yr,n,le⟩
  · refine Or.inl ⟨l,m,fun i k => ?_⟩
    rw [← Finset.sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (e i k) hd.le
  · refine Or.inr ⟨_,_,div_pos xp hd,div_pos yp hd,by simp [xr],by simp [yr],n,?_⟩
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right le hd.le

lemma Grouping.coverZ_interior_scale (G : Grouping A) (z : G.Z)
    {p} (hp : p ∈ interior {r | G.CoverZ z r}) {c : ℝ} (hc : 0 < c) :
    c • p ∈ interior {r | G.CoverZ z r} := by
  rw [mem_interior_iff_mem_nhds] at *
  refine Filter.mem_of_superset
    ((((continuous_const (y := c⁻¹)).smul continuous_id').tendsto (c • p))
      (by rwa [inv_smul_smul₀ hc.ne'] :
        {r | G.CoverZ z r} ∈ nhds (c⁻¹ • c • p))) ?_
  rintro q ⟨i,e,h⟩
  change c⁻¹ • q ∈ _ at h
  exact ⟨i,e,by simpa [smul_inv_smul₀ hc.ne'] using Sector.smul hc.le h⟩

namespace Prism.Valid
open Laser

variable {P : Prism A} {r : ℝ} (g : P.Valid r)
include g

variable (a)

lemma good : (g.stencil a).Good where
  compact_slot s := compact_zone s.1.1 (g.bulb_good s)
  compact_out j := compact_zone j.1.1 (g.gz j).toGood
  kept_has := g.edge
  kept_sum := g.sum
  scores := g.scores
  high k := mul_pos (mul_pos (P.T.c_pos k.1) (show 0 < 1-2*P.T.q by linarith only [g.tint.δ_le, g.tint.q_le, g.tint.q_pos])) beat_pos
  wet k := (g.facet k.2).wet.divide (P.T.c_pos k.1)
  rate s := rate_zone (a := a) (X := P.bulb s) s.1.1 ((g.stencil a).slot s) (g.bulb_money s)

def beacon : Beacon A a :=
  ⟨P.T,P.G,P.fleet,g.stencil a,fun j => (P.screen j).tag⟩

lemma beacon_good : (g.beacon a).Good where
  tint := g.tint
  range := g.range
  groups := g.grouping
  bank := g.good a
  edge _ := rfl
  cover := g.cover
  low k := by
    change P.T.c k.1 * _ * _ ≤ _
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [g.tint.q_pos,g.tint.q_le,g.tint.left k.1,g.tint.right k.1]) beat_pos.le
  level j p hp := by
    change P.T.c j.1.1 * (1 - 2*P.T.q) * beat ≤ beat * (p : Space ι).fst
    erw [mul_comm _ beat, ← fst_u j.1.1 p]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith only [(abs_le.mp ((g.gz j).shell (u j.1.1 p) (interior_subset hp))).1])
      (P.T.c_pos _).le) beat_pos.le
  margin j p hp := by
    refine ⟨?_,g.z_ext j p hp⟩
    rw [← c_u j.1.1 p]
    exact P.G.coverZ_interior_scale _ ((g.gz j).cover
      (home _ (g.gz j).toGood hp)) (P.T.c_pos _)

lemma credit :
    (g.stencil a).credit =
      (beat * (1-2*P.T.q) * (1-20*P.T.q)) * (P.T.n * ∑ᶠ k, (P.F k).fuel) := by
  change (∑ k : P.fleet.I, P.h k *
    (P.F k.2).c.payoff (fun s => (P.F k.2).r s / P.T.c k.1) P.T.q) = _
  have e (k : P.fleet.I) :
      P.h k * (P.F k.2).c.payoff (fun s => (P.F k.2).r s / P.T.c k.1) P.T.q =
        (beat * (1-2*P.T.q) * (1-20*P.T.q)) * (P.F k.2).fuel := by
    simp only [h,Chunk.payoff,Facet.fuel,← Finset.sum_div]
    have := P.T.c_pos k.1
    field_simp
  simp_rw [e]
  rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype]
  change _ * (∑ᶠ k : P.T.Bin × P.K, (P.F k.2).fuel) = _
  let := Fintype.ofFinite P.K
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Tint.Bin]

lemma high : beat * r ≤ (g.stencil a).credit := by
  rw [g.credit]
  have t := g.tint.tiny
  have s : (1 - 1000*P.T.q) ≤
      (1-2*P.T.q) * (1-20*P.T.q) * (1-600*P.T.q) := by
    have h : 1-22*P.T.q ≤ (1-2*P.T.q)*(1-20*P.T.q) := by nlinarith
    exact le_trans (by nlinarith [g.tint.q_pos])
      (mul_le_mul_of_nonneg_right h (by linarith only [g.tint.q_le]))
  have nf : 0 ≤ ∑ᶠ k, (P.F k).fuel :=
    finsum_nonneg fun k => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      ((g.facet k).wet.rate _).le
  rw [mul_assoc beat, mul_assoc beat]
  refine mul_le_mul_of_nonneg_left ?_ beat_pos.le
  apply le_of_mul_le_mul_right _ g.tint.h_pos
  refine g.payoff.trans ?_
  calc
    _ ≤ ((1-2*P.T.q) * (1-20*P.T.q)) * ((P.T.n*P.T.h) * ∑ᶠ k, (P.F k).fuel) := by
      rw [← mul_assoc _ (P.T.n*P.T.h)]
      gcongr ?_ * _
      refine (mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ Real.log 2)).trans ?_
      rw [mul_assoc _ (1-600*P.T.q)]
      exact mul_le_mul_of_nonneg_left g.tint.count (by exact mul_nonneg (by linarith only [g.tint.q_le]) (by linarith only [g.tint.q_le]))
    _ = _ := by ring

end Prism.Valid

/-- Band expansion from `Light` to Beacon. -/
theorem Light.shine {r} (h : Light A r) (a : Chart S ι) :
    ∃ B : Beacon A a, B.Good ∧ beat * r ≤ B.J.credit := by
  obtain ⟨P,g⟩ := h
  exact ⟨g.beacon a,g.beacon_good a,g.high a⟩

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_ACT_Ink -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace ACT.Ink

/-- Extra label and fine subdivision index; the latter picks close knots
in the X and Z boxes (relative coordinates) by coarse subdivisions. -/
abbrev Color (H U V : ℕ) := Fin H × Fin (U*V)

variable {H U V : ℕ}

def swap (w : Fin (U*V)) : Fin (V*U) := Fin.cast (Nat.mul_comm ..) w

variable (c : Color H U V)

def x := (finProdFinEquiv.symm c.2).1
def z := (finProdFinEquiv.symm (swap c.2)).1

/-- Column batch label. Paired with X knot index recovers color. -/
def left : Fin H × Fin V := (c.1,(finProdFinEquiv.symm c.2).2)

/-- Row batch label. Paired with Z knot index recovers color. Determines
score slope by incorporating X knot index into first component. -/
def right : Fin (H+U) × Fin U :=
  (⟨c.1.val + (x c).val,Nat.add_lt_add c.1.isLt (x c).isLt⟩,
    (finProdFinEquiv.symm (swap c.2)).2)

lemma fine {r : ℝ} (hr : 0 < r) (w : Fin (U*V)) :
    |knot r (finProdFinEquiv.symm w).1 - knot r w| ≤ r/U/2 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective w
  rw [Equiv.symm_apply_apply]
  simp [knot,finProdFinEquiv]
  have hu : 0 < (U:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hv : 0 < (V:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith [show (j.val:ℝ)+1 ≤ V by exact_mod_cast j.isLt, Nat.cast_nonneg (α := ℝ) j.val]

lemma close {r : ℝ} (hr : 0 < r) :
    |knot r (x c) - knot r (z c)| ≤ r/U/2 + r/V/2 := by
  have h := fine hr (swap c.2)
  rw [show knot r (swap c.2) = knot r c.2 by simp [knot,swap,mul_comm]] at h
  exact (abs_sub_le _ (knot r c.2) _).trans (add_le_add (fine hr _) ((abs_sub_comm ..).trans_le h))

variable (r : ℝ)

def slope := 2 * (knot r (x c) + c.1.val * (r/U))
def fee := knot r (x c) ^ 2
def score (p : ℝ) := slope c r * p - fee c r

variable {r c} {d : Color H U V}

lemma slope_eq (e : right c = right d) : slope c r = slope d r := by
  have repr (a : Color H U V) :
      slope a r = 2 * (((right a).1.val + 1/2) * (r/U) - r/2) := by
    simp [slope,knot,right]
    ring
  rw [repr,repr,e]

lemma left_ext (e : left c = left d) (w : x c = x d) : c = d :=
  Prod.ext (by have h := congrArg Prod.fst e; exact h)
    (finProdFinEquiv.symm.injective (Prod.ext w (by have h := congrArg Prod.snd e; exact h)))

lemma right_ext (e : right c = right d) (w : z c = z d) : c = d := by
  have t : swap c.2 = swap d.2 :=
    finProdFinEquiv.symm.injective (Prod.ext w (by have h := congrArg Prod.snd e; exact h))
  have u : c.2 = d.2 := Fin.ext (show (swap c.2).val = (swap d.2).val by rw [t])
  have v := congrArg (fun p => p.1.val) e
  dsimp [right,x] at v
  rw [u] at v
  exact Prod.ext (Fin.ext (Nat.add_right_cancel v)) u

/-- With left label fixed the score detects the color by nearest X knot. -/
lemma select {p : ℝ} (e : left c = left d) (hp : |p - knot r (x c)| < r/U/2) :
    score d r p ≤ score c r p ∧
    (score d r p = score c r p → c = d) := by
  have repr (a : Color H U V) :
      score a r p = tangent (knot r (x a)) p + 2 * (left a).1.val * (r/U) * p := by
    dsimp [score,tangent,fee,slope,left]
    ring
  rw [repr,repr,e,add_le_add_iff_right,add_left_inj]
  exact (tangent_knot hp (x d)).imp_right fun f h => left_ext e (f h)

end ACT.Ink
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Mist_Halo -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

open Filter Topology

namespace Mist
variable (k : Sector ι) (d : ℝ)

def tip := d • dir k.solid.choose

@[simp] lemma tip_none : tip k d none = d := by simp [tip]

@[simp] lemma tip_zero : tip k 0 = 0 := by simp [tip]

lemma tip_continuous : Continuous (tip k) := by unfold tip; fun_prop

/-- Enlarge the cone by translation; use open cells in the spectral arguments. -/
def halo : Set (Space ι) := {p | tip k d + mom ι p ∈ interior k.cone}

variable {d} (hd : 0 < d)
include hd

lemma tip_inside : tip k d ∈ interior k.cone :=
  Sector.smul_interior hd ((Sector.dir_mem_interior_cone _).mpr k.solid.choose_spec)

lemma halo_cover : mom ι ⁻¹' k.cone ⊆ halo k d :=
  fun _ hp => Sector.interior_add (tip_inside _ hd) hp

lemma halo_cell : IsCell (halo k d) := by
  have h := Cell.univ.inside k (-tip k d) (by simp [tip_inside k hd])
  simp only [Cell,univ_inter,sub_neg_eq_add] at h
  convert h using 1
  ext p; simp [halo,add_comm]

omit hd

lemma halo_settles (p) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), p ∈ halo k e ↔ mom ι p ∈ k.cone := by
  by_cases h : mom ι p ∈ k.cone
  · filter_upwards [self_mem_nhdsWithin] with d hd using iff_of_true (halo_cover _ hd h) h
  · have e : ∀ᶠ d in 𝓝 (0:ℝ), tip k d + mom ι p ∉ k.cone :=
      (k.cone_closed.isOpen_compl.preimage
        ((tip_continuous k).add continuous_const)).mem_nhds (by simp [h])
    exact (e.mono fun _ hh => iff_of_false
      (fun hp => hh (interior_subset hp)) h).filter_mono nhdsWithin_le_nhds

variable (d)

/-- Wall displacement, nonpositive on the cone and cutting out a halo face at log 2. -/
def dab (f : Face ι) := (Real.log 2 / -(f (tip k d))) • f

variable {d}
include hd

lemma halo_iff (p) :
    p ∈ halo k d ↔ ∀ f ∈ k.faces, dab k d f (mom ι p) < Real.log 2 := by
  rw [halo,mem_ofPred_eq,Sector.interior_cone_faces]
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  have hp := neg_pos.mpr (Sector.interior_cone_faces.mp (tip_inside k hd) _ hf)
  rw [map_add,dab,smul_apply,smul_eq_mul,div_mul_eq_mul_div,
    div_lt_iff₀ hp,mul_lt_mul_iff_right₀ (by positivity)]
  constructor <;> intro <;> linarith

lemma dab_low {f} (hf : f ∈ k.faces) (x : Slope ι) (hx : x ∈ k) :
    dab k d f (dir x) ≤ 0 := by
  have hp := neg_pos.mpr (Sector.interior_cone_faces.mp (tip_inside k hd) _ hf)
  rw [dab, smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Sector.mem_iff_faces.mp hx _ hf)

end Mist
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Turn -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {I : Type} [Fintype I] {A : I → ℝ}

abbrev State (I : Type) := I → ℕ

/-- Permutation preserving geometric weights. -/
def Stable (A : I → ℝ) (f : State I → State I) :=
  Function.Bijective f ∧ ∀ z, (iid A).w (f z) = (iid A).w z

theorem Stable.id (A : I → ℝ) : Stable A id :=
  ⟨Function.bijective_id,fun _ => rfl⟩

theorem Stable.comp {f g} (hf : Stable A f) (hg : Stable A g) : Stable A (f ∘ g) :=
  ⟨hf.1.comp hg.1,fun _ => (hf.2 _).trans (hg.2 _)⟩

theorem Stable.mean {f} (h : Stable A f) {v : State I → ℝ} {a : ℝ}
    (hv : (iid A).Mean v a) : (iid A).Mean (fun z => v (f z)) a :=
  Die.pull (Equiv.ofBijective f h.1) (fun z => (h.2 z).symm) hv

section
variable {I : Type} (i j k : I)

/-- Exchange common minimum on `i,j` with `k`. -/
def turn (z : State I) (t : I) : ℕ :=
  if t=i ∨ t=j then z t - min (z i) (z j) + z k
  else if t=k then min (z i) (z j) else z t

end

/-- Turn preserves full product law if minimum has distribution
matching that at k. Indeed involution, preserves sums of entries
i+k and j+k, so preserves weights. -/
theorem stable_turn {i j k : I} (h : ratio (A k) = ratio (A i) * ratio (A j))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : Stable A (turn i j k) := by
  constructor
  · apply Function.Involutive.bijective
    intro z
    ext t
    simp only [turn,b.symm,c.symm]
    by_cases e : t=i
    · rw [e]; simp; omega
    by_cases e' : t=j
    · rw [e']; simp; omega
    simp [e,e']
    split <;> subst_vars <;> omega
  intro z
  simp only [iid,Die.pi,Function.comp_apply, geom, prod_mul_distrib]
  congr 1
  let s : Finset I := {i,j,k}
  rw [←prod_mul_prod_compl s, ← prod_mul_prod_compl s (fun t => ratio (A t)^z t)]
  congr 1
  · simp only [s,prod_insert (show i ∉ ({j,k} : Finset I) by simp [a,b]),
      prod_insert (show j ∉ ({k} : Finset I) by simp [c]),prod_singleton,h,mul_pow]
    have ei : turn i j k z i + turn i j k z k = z i + z k := by
      simp [turn,b.symm,c.symm]; omega
    have ej : turn i j k z j + turn i j k z k = z j + z k := by
      simp [turn,b.symm,c.symm]; omega
    calc
      _ = ratio (A i) ^ (turn i j k z i + turn i j k z k) *
          ratio (A j) ^ (turn i j k z j + turn i j k z k) := by ring
      _ = _ := by rw [ei,ej]; ring
  · refine prod_congr rfl fun t ht => ?_
    simp [s] at ht
    simp [turn,ht]

end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Run -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke

variable {I X : Type} {m : ℕ}

/-- Scan: first k transitions. -/
def run (f : Fin m → X → X) (x : X) (k : Fin (m+1)) : X :=
  Fin.induction x f k

@[simp] theorem run_zero (f : Fin m → X → X) (x) : run f x 0 = x := rfl

theorem run_succ (f : Fin m → X → X) (x) (k : Fin m) :
    run f x k.succ = f k (run f x k.castSucc) := by simp [run]

theorem stable_run [Fintype I] {A : I → ℝ} {f : Fin m → State I → State I}
    (h : ∀ k, Stable A (f k)) (i : Fin (m+1)) :
    Stable A (fun z => run f z i) := by
  induction i using Fin.induction with
  | zero => exact Stable.id _
  | succ k ih =>
    simp_rw [run_succ]
    exact (h k).comp ih

variable {f : Fin m → State I → State I} {i : I}

theorem run_same (z) {a b : Fin (m+1)} (le : a ≤ b)
    (keep : ∀ k, a ≤ k.castSucc → k.succ ≤ b → ∀ z, f k z i = z i) :
    run f z b i = run f z a i := by
  induction b using Fin.induction with
  | zero => rw [le.antisymm (Fin.zero_le _)]
  | succ k ih =>
    rcases le.eq_or_lt with rfl | h
    · rfl
    have le' : a ≤ k.castSucc := Nat.lt_succ_iff.mp h
    rw [run_succ, keep k le' le_rfl]
    exact ih le' fun j a b => keep j a (b.trans (Nat.le_succ _))

theorem run_before (z) (k : Fin m)
    (keep : ∀ j, k ≠ j → ∀ z, f j z i = z i) :
    run f z k.castSucc i = z i :=
  run_same z (Fin.zero_le _) (fun j _ h => keep j (show j < k from h).ne')

theorem run_after (z) (k : Fin m)
    (keep : ∀ j, k ≠ j → ∀ z, f j z i = z i) :
    run f z (Fin.last m) i = run f z k.succ i :=
  run_same z (Fin.le_last _) (fun j h _ => keep j (show k < j from h).ne)

theorem run_fixed (z) (keep : ∀ j z, f j z i = z i) (k : Fin (m+1)) :
    run f z k i = z i :=
  run_same z (Fin.zero_le _) (fun j _ _ => keep j)

theorem tel (F : Fin (m+1) → ℤ) (d : Fin m → ℤ)
    (h : ∀ k : Fin m, F k.succ = F k.castSucc + d k) :
    F (Fin.last m) = F 0 + ∑ k, d k := by
  have e := (Fin.sum_univ_castSucc F).symm.trans (Fin.sum_univ_succ F)
  simp_rw [h,Finset.sum_add_distrib] at e
  omega

end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Strip -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke

inductive Side | rain | drain

/-- Locations in a state `I → ℕ` for vertical, horizontal, and bulk variables. -/
structure Strip (I : Type) (l m : ℕ) where
  v : Fin l → I
  h : Fin m → I
  bulk : Fin l → Fin m → I
  iv : Function.Injective v
  ih : Function.Injective h
  ib {i k j f} : bulk i k = bulk j f → i=j ∧ k=f
  vh (i k) : v i ≠ h k
  bv (i k j) : bulk i k ≠ v j
  bh (i k j) : bulk i k ≠ h j

namespace Strip

variable {I : Type} {l m : ℕ}
variable (s : Strip I l m) (d : Side)

/-- Cell update. -/
def step (k : Fin m) (i : Fin l) : State I → State I :=
  match d with
  | .rain => turn (s.v i) (s.bulk i k) (s.h k)
  | .drain => turn (s.v i) (s.h k) (s.bulk i k)

def col (k : Fin m) (z) := run (s.step d k) z (Fin.last l)

/-- Final state. -/
def flow (z) := run (s.col d) z (Fin.last m)

variable (k : Fin m) (i : Fin l)

theorem stable [Fintype I] {A : I → ℝ}
    (cond : ∀ i k, match d with
      | .rain => ratio (A (s.h k)) = ratio (A (s.v i))*ratio (A (s.bulk i k))
      | .drain => ratio (A (s.bulk i k)) = ratio (A (s.v i))*ratio (A (s.h k))) :
    Stable A (s.flow d) := by
  refine stable_run (f := s.col d) (fun k => stable_run ?_ _) _
  intro i
  cases d
  · exact stable_turn (cond i k) (s.bv _ _ _).symm (s.vh _ _) (s.bh _ _ _)
  · exact stable_turn (cond i k) (s.vh _ _) (s.bv _ _ _).symm (s.bh _ _ _).symm

theorem fixed (z : State I) {a : I} (v : a ≠ s.v i) (h : a ≠ s.h k)
    (b : a ≠ s.bulk i k) : s.step d k i z a = z a := by
  cases d <;> simp [step,turn,v,h,b]

theorem outside (z) {a : I} (v : ∀ i, a ≠ s.v i) (h : ∀ k, a ≠ s.h k)
    (b : ∀ i k, a ≠ s.bulk i k) : s.flow d z a = z a :=
  run_fixed _ (fun _ _ => run_fixed _ (fun _ _ => s.fixed d _ _ _ (v _) (h _) (b _ _)) _) _

def grid (z) (k) := run (s.col d) z k
def scan (z) (k : Fin m) := run (s.step d k) (s.grid d z k.castSucc)

theorem top (z) : s.scan d z k 0 (s.h k) = z (s.h k) :=
  run_before _ _ (fun _ e _ => run_fixed _ (fun _ _ =>
    s.fixed d _ _ _ (s.vh _ _).symm (s.ih.ne e) (s.bh _ _ _).symm) _)

theorem cell (z) : s.scan d z k i.castSucc (s.bulk i k) = z (s.bulk i k) := by
  rw [scan,run_before]
  · exact run_before _ _ (fun _ e _ => run_fixed _ (fun _ _ =>
      s.fixed d _ _ _ (s.bv _ _ _) (s.bh _ _ _) (fun p => e (s.ib p).2)) _)
  · exact fun _ e _ => s.fixed d _ _ _ (s.bv _ _ _) (s.bh _ _ _) (fun p => e (s.ib p).1)

theorem left (z) : s.scan d z k i.castSucc (s.v i) = s.grid d z k.castSucc (s.v i) :=
  run_before _ _ (fun _ e _ => s.fixed d _ _ _ (s.iv.ne e) (s.vh _ _) (s.bv _ _ _).symm)

theorem right (z) : s.scan d z k i.succ (s.v i) = s.grid d z k.succ (s.v i) := by
  rw [grid,run_succ]
  symm
  exact run_after _ _ (fun _ e _ => s.fixed d _ _ _ (s.iv.ne e) (s.vh _ _) (s.bv _ _ _).symm)

def δ (x : ℕ) : ℤ := match d with
  | .rain => x
  | .drain => -(x:ℤ)

/-- Consistency of increments around a cell. -/
theorem flux (z) :
    δ d (s.scan d z k i.succ (s.h k)) =
      δ d (s.scan d z k i.castSucc (s.h k)) +
      s.grid d z k.castSucc (s.v i) - s.grid d z k.succ (s.v i) := by
  rw [←left, ←right]
  unfold scan
  rw [run_succ]
  cases d
  · simp [step,turn,δ,(s.vh i k).symm,(s.bh i k k).symm]
    omega
  · simp [step,turn,δ]
    omega

variable (p : ℤ) (z : State I)

/-- Height: integrate on top then down. -/
def level (k : Fin (m+1)) (i : Fin (l+1)) : ℤ :=
  run (fun r a => a - s.grid d z k (s.v r))
    (run (fun j a => a + δ d (z (s.h j))) p k) i

theorem level_succ (j) :
    s.level d p z j i.succ = s.level d p z j i.castSucc - s.grid d z j (s.v i) :=
  run_succ ..

theorem level_top (j : Fin m) :
    s.level d p z j.succ 0 = s.level d p z j.castSucc 0 + δ d (z (s.h j)) :=
  run_succ (fun j a => a + δ d (z (s.h j))) p j

theorem level_next (r) :
    s.level d p z k.succ r = s.level d p z k.castSucc r +
      δ d (s.scan d z k r (s.h k)) := by
  induction r using Fin.induction with
  | zero => rw [level_top,top]
  | succ i ih => rw [level_succ,level_succ,ih,flux]; omega

theorem rain :
    s.level .rain p z k.succ i.succ =
      min (s.level .rain p z k.castSucc i.castSucc)
        (s.level .rain p z k.castSucc i.succ + z (s.bulk i k)) := by
  rw [level_next,level_succ,←left]
  have hit : s.scan .rain z k i.succ (s.h k) =
      min (s.scan .rain z k i.castSucc (s.v i)) (z (s.bulk i k)) := by
    rw [←cell s .rain k i z]
    unfold scan
    rw [run_succ]
    simp [step,turn,(s.vh i k).symm,(s.bh i k k).symm]
  rw [hit]
  simp only [δ]; omega

theorem drain :
    s.level .drain p z k.succ i.succ =
      min (s.level .drain p z k.succ i.castSucc)
        (s.level .drain p z k.castSucc i.succ) - z (s.bulk i k) := by
  have hit : s.scan .drain z k i.succ (s.h k) =
      s.scan .drain z k i.castSucc (s.h k) -
        min (s.scan .drain z k i.castSucc (s.v i))
          (s.scan .drain z k i.castSucc (s.h k)) + z (s.bulk i k) := by
    rw [←cell s .drain k i z]
    unfold scan
    rw [run_succ]; simp [step,turn]
  rw [level_next,level_next,level_succ,←left,hit]
  simp only [δ]; omega

theorem last_top :
    s.level d p z (Fin.last m) 0 = p + ∑ k, δ d (z (s.h k)) :=
  tel (fun k => s.level d p z k 0) _ (s.level_top d p z)

theorem last_base :
    s.level d p z (Fin.last m) (Fin.last l) =
      s.level d p z (Fin.last m) 0 - ∑ i, (s.flow d z (s.v i):ℤ) := by
  rw [sub_eq_add_neg, ←Finset.sum_neg_distrib]
  exact tel _ _ (fun i => (s.level_succ d i p z _).trans (sub_eq_add_neg ..))

end Strip
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Storm -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke

/-- Bulk resources among global slots. -/
structure Patch (I : Type) (l m n : ℕ) where
  x : Fin l → Fin n → I
  y : Fin l → Fin m → I
  ix {i j i' j'} : x i j = x i' j' → i=i' ∧ j=j'
  iy {i k i' k'} : y i k = y i' k' → i=i' ∧ k=k'
  ne (i j r k) : x i j ≠ y r k

namespace Patch

variable {I : Type} {l m n : ℕ} (P : Patch I l m n)

/-- Maximum marks on this patch. -/
def win (z : State I) : ℕ := bonus (fun i j => z (P.x i j)) (fun i k => z (P.y i k))

theorem win_mono : Monotone P.win :=
  fun _ _ h => bonus_mono (fun _ _ => h _) (fun _ _ => h _)

/-- Add boundary data. -/
abbrev World (I : Type) (l m n : ℕ) := I ⊕ (Fin l ⊕ Fin m ⊕ Fin n)

/-- Y strip (rain). -/
def first : Strip (World I l m n) l m where
  v := Sum.inr ∘ Sum.inl
  h := Sum.inr ∘ Sum.inr ∘ Sum.inl
  bulk i := Sum.inl ∘ P.y i
  iv := by simp [Function.Injective]
  ih := by simp [Function.Injective]
  ib e := P.iy (Sum.inl.inj e)
  vh := by simp
  bv := by simp
  bh := by simp

/-- X strip (drain). -/
def last : Strip (World I l m n) l n where
  v := Sum.inr ∘ Sum.inl
  h := Sum.inr ∘ Sum.inr ∘ Sum.inr
  bulk i := Sum.inl ∘ P.x i
  iv := by simp [Function.Injective]
  ih := by simp [Function.Injective]
  ib e := P.ix (Sum.inl.inj e)
  vh := by simp
  bv := by simp
  bh := by simp

variable (z : State (World I l m n))

def middle := P.first.flow .rain z

/-- State after both sweeps. -/
def season := P.last.flow .drain (P.middle z)

theorem middle_h (j) : P.middle z (P.last.h j) = z (P.last.h j) :=
  P.first.outside .rain _ (by simp [last,first]) (by simp [last,first])
    (by simp [last,first])

theorem middle_x (i j) : P.middle z (P.last.bulk i j) = z (P.last.bulk i j) :=
  P.first.outside .rain _ (by simp [last,first]) (by simp [last,first])
    (by simp [last,first,P.ne])

/-- Glue rain and drain heights. -/
def colors : Colors (fun i j => z (P.last.bulk i j)) (fun i k => z (P.first.bulk i k)) where
  before := P.first.level .rain 0 z
  after := P.last.level .drain (P.first.level .rain 0 z (Fin.last m) 0) (P.middle z)
  mid i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [Strip.level_succ,Strip.level_succ,ih]
      rfl
  origin := rfl
  bStep i k := P.first.rain k i 0 z
  aStep i j := by rw [Strip.drain,middle_x]
  bDown k := by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_succ]; omega
  aDown k := by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_succ]; omega
  bNext i := by rw [Fin.monotone_iff_le_succ]; intro; rw [Strip.level_next]; simp [Strip.δ]
  aNext i := by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_next]; simp [Strip.δ]

def drops := ∑ k, (z (P.first.h k) : ℝ)
def drains := ∑ j, (z (P.last.h j) : ℝ)
def exit := ∑ i, (P.season z (P.last.v i) : ℝ)

/-- Loss controlled by bottom-right height deficit: compare total
rain top increments against total drain top decrements and final
vertical decrements. -/
theorem gather :
    (∑ i, ∑ j, (z (P.last.bulk i j) : ℝ)) ≤ P.win (z ∘ Sum.inl) +
      max (P.drains z + P.exit z - P.drops z) 0 * n := by
  have base : -((P.colors z).bot : ℝ) = P.drains z + P.exit z - P.drops z := by
    simp only [Colors.bot,colors]
    rw [Strip.last_base,Strip.last_top,Strip.last_top]
    simp_rw [middle_h]
    simp [Strip.δ,drains,drops,exit,season]
    ring
  have earn := (P.colors z).earned
  rw [←base, ← Int.cast_neg, ←Int.cast_zero (R := ℝ), ←Int.cast_max,
    show max (-(P.colors z).bot) 0 = ((-(P.colors z).bot).toNat:ℤ) by simp]
  exact_mod_cast earn

end Patch
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Sky -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {l m n : ℕ} {I : Type}

/-- Rate-conversion margin. -/
structure Wet (l m n : ℕ) (a b q : ℝ) : Prop where
  q_pos : 0 < q
  q_le : q ≤ 1/10
  n_pos : 0 < n
  plenty : n ≤ q^2 * (l:ℝ)
  high : 1/q ≤ a
  b_pos : 0 < b
  reach : (l:ℝ) * (a+b) ≤ m*b

/-- Parameters: bulk means a on X, b on Y, small q, adequate margin
for the expected bonus. Boundary means: C vertical, D rain
horizontal, U drain horizontal. -/
structure Sky (l m n : ℕ) where
  a : ℝ
  b : ℝ
  q : ℝ
  wet : Wet l m n a b q

namespace Sky
variable (s : Sky l m n)

def C := (1+s.q)*s.a
def D := s.C*s.b/(1+s.C+s.b)
def U := (1+s.C)/s.q

/-- Means chosen for product-law preservation (`Strip.stable`). -/
theorem rates :
    0 < s.C ∧ 0 < s.D ∧ 0 < s.U ∧
    ratio s.D = ratio s.C * ratio s.b ∧
    ratio s.a = ratio s.C * ratio s.U := by
  obtain ⟨qp,ql,_,_,ha,bp,_⟩ := s.wet
  have ap : 0 < s.a := by exact lt_of_lt_of_le (by positivity) ha
  have cp : 0 < s.C := by unfold C; positivity
  have dp : 0 < s.D := by unfold D; positivity
  have up : 0 < s.U := by
    unfold U; positivity
  simp only [ratio,max_eq_left cp.le,max_eq_left dp.le,max_eq_left bp.le,
    max_eq_left ap.le,max_eq_left up.le]
  refine ⟨cp,dp,up,?_,?_⟩
  · field_simp
    unfold D; field_simp; ring
  · field_simp
    unfold U; field_simp; unfold C; ring

def md := m * s.D
def lc := l * s.C
def slopeD := 1 / (s.q * s.md)
def slopeC := 1 / (s.q * s.lc)
def loss := 8 * s.q * l * s.a

include s in
theorem counts : 0 < (l:ℝ) ∧ 0 < (m:ℝ) := by
  obtain ⟨q,_,np,h,ha,bp,reach⟩ := s.wet
  have lp : 0 < (l:ℝ) := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s.q) hn
    exact (show 0 < (n:ℝ) by exact_mod_cast np).not_ge (h.trans this)
  have ap : 0 < s.a := lt_of_lt_of_le (by positivity) ha
  exact ⟨lp, pos_of_mul_pos_left ((mul_pos lp (add_pos ap bp)).trans_le reach) bp.le⟩

/-- Rain increments approximately cover exit vertical decrements
in mean. -/
theorem funding : (1+s.q)*s.lc ≤ (1-s.q)*s.md + s.loss := by
  obtain ⟨q,ql,_,_,ha,bp,pay⟩ := s.wet
  have cp := s.rates.1
  have w : 1+s.C+s.b ≤ (1+2*s.q)*(s.a+s.b) := by unfold C; linarith only [(div_le_iff₀ q).mp ha, mul_pos q bp]
  have h : s.lc ≤ (1+2*s.q)*s.md := by
    unfold lc md D
    rw [←mul_div_assoc,←mul_div_assoc,
      le_div_iff₀ (show 0 < 1+s.C+s.b by positivity)]
    calc
      _ ≤ l*s.C*((1+2*s.q)*(s.a+s.b)) := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left pay (show 0 ≤ (1+2*s.q)*s.C by positivity)]
  have ap : 0 < s.a := lt_of_lt_of_le (by positivity) ha
  have mdp : 0 ≤ s.md := mul_nonneg (Nat.cast_nonneg _) s.rates.2.1.le
  have hlow : (1-4*s.q) * s.lc ≤ (1-s.q) * s.md := by
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-4*s.q by linarith only [ql])
    exact hh.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith only [q,sq_nonneg s.q]) mdp)
  have e : s.lc ≤ (11/10)*l*s.a := by
    unfold lc C
    linarith only [mul_le_mul_of_nonneg_right ql (show 0 ≤ (l:ℝ)*s.a by positivity)]
  unfold loss
  linarith only [hlow,mul_le_mul_of_nonneg_left e q.le, show 0 ≤ s.q*l*s.a by positivity]

private theorem curve (a x : ℝ) (ha : 0 < a) : x ≤ a + 1/a*x^2 := by
  field_simp
  nlinarith [sq_nonneg (x-a)]

/-- Thus charge height deficit to drains and squared fluctuations
plus fixed loss. -/
theorem deficit (d u c : ℝ) (un : 0 ≤ u) :
    max (u+c-d) 0 ≤ u + s.slopeC*(c-s.lc)^2 + s.slopeD*(d-s.md)^2 + s.loss := by
  obtain ⟨cp,dp,_⟩ := s.rates
  obtain ⟨lp,mp⟩ := s.counts
  have qp := s.wet.q_pos
  have ap := lt_of_lt_of_le (by positivity) s.wet.high
  have dpos : 0 < s.md := by unfold md; positivity
  have cpos : 0 < s.lc := by unfold lc; positivity
  unfold slopeC slopeD
  refine max_le ?_ (by unfold loss; positivity)
  linarith only [curve (s.q*s.md) (-(d-s.md)) (by positivity),
    curve (s.q*s.lc) (c-s.lc) (by positivity), s.funding]

/-- Estimate total charge in expectation. -/
theorem mean_fee :
    n*s.U + s.slopeC * (l*(s.C*(s.C+1))) +
      s.slopeD * (m*(s.D*(s.D+1))) + s.loss ≤ 20 * s.q * l * s.a := by
  obtain ⟨q,ql,_,_,_,bp,_⟩ := s.wet
  obtain ⟨cp,dp,_⟩ := s.rates
  obtain ⟨lp,mp⟩ := s.counts
  rw [show s.slopeC * (l*(s.C*(s.C+1))) = (s.C+1)/s.q by
        unfold slopeC lc; field_simp,
      show s.slopeD * (m*(s.D*(s.D+1))) = (s.D+1)/s.q by
        unfold slopeD md; field_simp]
  have d : s.D ≤ s.C := by unfold D; rw [div_le_iff₀ (by positivity)]; nlinarith
  have c : s.C + 1 ≤ 2*s.a := by have ha := (div_le_iff₀ q).mp s.wet.high; have ap : 0 < s.a := lt_of_lt_of_le (by positivity) s.wet.high; unfold C; linarith only [ha,mul_le_mul_of_nonneg_right ql ap.le]
  have u : n * s.U ≤ 2*s.q*l*s.a := by
    rw [U, ← mul_div_assoc,div_le_iff₀ q]
    calc
      _ ≤ (s.q^2*l)*(2*s.a) := by
        rw [add_comm 1 s.C]
        exact mul_le_mul s.wet.plenty c (by positivity) (by positivity)
      _ = _ := by ring
  have ex : (s.C+1)/s.q ≤ 2*s.q*l*s.a := by
    rw [div_le_iff₀ q]
    have ap : 0 < s.a := lt_of_lt_of_le (by positivity) s.wet.high
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast s.wet.n_pos
    linarith only [c, mul_le_mul_of_nonneg_right (h₁.trans s.wet.plenty) ap.le]
  have h' := div_le_div_of_nonneg_right (add_le_add d (le_refl (1:ℝ))) q.le
  have ap : 0 < s.a := lt_of_lt_of_le (by positivity) s.wet.high
  unfold loss
  linarith only [h',u,ex,show 0 ≤ s.q*l*s.a by positivity]

/-- Means including boundary data. -/
def cumulus (A : I → ℝ) : Patch.World I l m n → ℝ :=
  Sum.elim A (Sum.elim (fun _ => s.C) (Sum.elim (fun _ => s.D) (fun _ => s.U)))

end Sky

theorem iid_enlarge {I J : Type} [Fintype I] [Fintype J]
    (A : I → ℝ) (B : J → ℝ) {f : State I → ℝ} {a : ℝ}
    (h : (iid A).Mean f a) :
    (iid (Sum.elim A B)).Mean (fun z => f (z ∘ Sum.inl)) a := by
  apply pull (Equiv.sumArrowEquivProdArrow I J ℕ) _ (h.fst (iid B))
  intro z
  simp only [iid,Die.pi,Die.pair,Fintype.prod_sum_type]
  rfl

namespace Patch

variable [Fintype I] (P : Patch I l m n)

/-- Expected maximum marks nearly full X mean. Integrate `gather`:
deficit controlled by `mean_fee`, using preservation for exit variables. -/
theorem storm {A : I → ℝ} (h : ∀ i, 0 ≤ A i) (s : Sky l m n)
    (hx : ∀ i j, A (P.x i j) = s.a)
    (hy : ∀ i k, A (P.y i k) = s.b)
    {p : ℝ} (hp : (iid A).Mean (fun z => (P.win z:ℝ)) p) :
    (1-20*s.q) * l * n * s.a ≤ p := by
  let B := s.cumulus A
  obtain ⟨cp,dp,up,dr,ur⟩ := s.rates
  have nn : ∀ i, 0 ≤ B i := by
    rintro (_|(_|(_|_)))
    · exact h _
    · exact cp.le
    · exact dp.le
    · exact up.le
  have stable : Stable B P.season := by
    unfold season middle
    change Stable B (P.last.flow .drain ∘ P.first.flow .rain)
    refine Stable.comp (A := B) (f := P.last.flow .drain) (g := P.first.flow .rain)
      (P.last.stable .drain ?_) (P.first.stable .rain ?_)
    · intro i k; change ratio (A (P.x i k)) = _
      rw [hx]; exact ur
    · intro i k; change ratio s.D = _ * ratio (A (P.y i k))
      rw [hy]; exact dr
  have d : (iid B).Mean (fun z => (P.drops z - s.md)^2) (m*(s.D*(s.D+1))) := by
    have t := iid_second nn P.first.ih
    have e (j) : B (P.first.h j) = s.D := rfl
    simpa [e,drops,Sky.md] using t
  have u : (iid B).Mean P.drains (n*s.U) := by
    have e (j) : B (P.last.h j) = s.U := rfl
    unfold drains
    simpa [e] using iid_first nn P.last.h
  have c : (iid B).Mean (fun z => (P.exit z - s.lc)^2) (l*(s.C*(s.C+1))) := by
    have t := stable.mean
      (v := fun z => ((∑ i, (z (P.last.v i):ℝ)) - ∑ i, B (P.last.v i))^2) (iid_second nn P.last.iv)
    have e (j) : B (P.last.v j) = s.C := rfl
    simpa [e,exit,Sky.lc] using t
  have w : (iid B).Mean (fun z => (P.win (z ∘ Sum.inl):ℝ)) p :=
    iid_enlarge (f := fun z => (P.win z:ℝ)) A _ hp
  have x : (iid B).Mean (fun z => ∑ i, ∑ j, (z (P.last.bulk i j):ℝ)) (l*(n*s.a)) := by
    have e i j : B (P.last.bulk i j) = s.a := hx i j
    simpa [e] using Mean.sum (fun i => iid_first nn (P.last.bulk i))
  have fee := ((u.add (c.scale s.slopeC)).add (d.scale s.slopeD)).add
    (mean_const (iid B) s.loss)
  have cmp := x.le (w.add (fee.scale n)) fun z =>
    (P.gather z).trans (by
      apply add_le_add le_rfl
      rw [mul_comm _ (n:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (s.deficit _ _ _ (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  linarith only [cmp,mul_le_mul_of_nonneg_left s.mean_fee (Nat.cast_nonneg n)]

end Patch
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Register -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Finset

variable {σ I : Type}

/-- Weak composition. -/
structure Parts (I : Type) [Fintype I] (n : ℕ) where
  val : I → ℕ
  total : ∑ i, val i = n

theorem Parts.ext {I : Type} [Fintype I] {n : ℕ} {x y : Parts I n}
    (h1 : x.val = y.val) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

variable [Fintype I]

namespace Parts

variable {n : ℕ}

instance : CoeFun (Parts I n) (fun _ => I → ℕ) := ⟨val⟩

def subtypeEquiv : Parts I n ≃ {f : I → ℕ // ∑ i, f i = n} :=
  ⟨fun p => ⟨p.val, p.total⟩, fun f => ⟨f.val, f.property⟩, fun _ => rfl, fun _ => rfl⟩

def symEquiv : Sym I n ≃ Parts I n :=
  (Sym.equivNatSumOfFintype I n).trans subtypeEquiv.symm

instance : Fintype (Parts I n) := Fintype.ofEquiv _ symEquiv

lemma card : Fintype.card (Parts I n) = (Fintype.card I + n - 1).choose n := by
  rw [← Fintype.card_congr symEquiv, Sym.card_sym_eq_choose]

def whole (o : I) (n : ℕ) : Parts I n where
  val i := if o = i then n else 0
  total := by simp

lemma whole_self (o : I) : whole o n o = n := ite_eq_left rfl

lemma whole_ne {o i : I} (h : o ≠ i) : whole o n i = 0 := ite_eq_right h

instance [Nonempty I] : Nonempty (Parts I n) := ⟨whole (Classical.ofNonempty) n⟩

end Parts

/-- Register: assign numbers to slots σ repeated in copies I, with
totals D per slot. -/
abbrev Reg (I : Type) [Fintype I] (D : σ → ℕ) := ∀ s, Parts I (D s)

namespace Reg

variable {D : σ → ℕ}

/-- Multidegree concentrated in one copy. -/
def pure (D : σ → ℕ) (o : I) : Reg I D := fun _ => .whole o _

/-- Row restricted to one copy. -/
def copy (m : Reg I D) (i : I) : σ → ℕ := fun s => m s i

variable [Fintype σ]

/-- Product of multinomial coefficients (valuation will control loss
in averaging). -/
def mult (m : Reg I D) : ℕ := ∏ s, Nat.multinomial univ (m s)

lemma mult_pos (m : Reg I D) : 0 < m.mult := prod_pos fun _ _ => Nat.multinomial_pos ..

/-- Exponents identifying register elements as monomials. -/
def expo (m : Reg I D) : (I × σ) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => m j.2 j.1

@[simp] lemma expo_apply (m : Reg I D) (i : I) (s : σ) : m.expo (i,s) = m s i := by
  simp [expo]

lemma expo_inj : Function.Injective (expo (I := I) (D := D)) := by
  intro a b h
  funext s
  apply Parts.ext
  funext i
  rw [← expo_apply, ← expo_apply, h]

end Reg
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Gaussian -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

/- The explicit standard Gaussian density calculation is analogous
to OAI.NumberTheory.HeckeWeil.Window.Density (there in dimension two). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {ι : Type} [Fintype ι]

/-- Standard Gaussian density as function of radius. -/
def fog (n : ℕ) (r : ℝ) := (rootTau⁻¹)^n * Real.exp (-(r^2/2))

theorem continuous_fog (n) : Continuous (fog n) := by unfold fog; fun_prop

theorem fog_pos (n r) : 0 < fog n r := by have := rootTau_pos; unfold fog; positivity

theorem gaussian_mom :
    Measure.map (mom ι) (stdGaussian (Space ι)) =
      volume.withDensity (fun p => ENNReal.ofReal (fog (dim ι) (radius p))) := by
  have fac (p : Mom ι) : fog (dim ι) (radius p) = ∏ k, gaussianPDFReal 0 1 (p k) := by
    simp [fog, dim, rootTau, gaussianPDFReal, Finset.prod_mul_distrib,
      ← Real.exp_sum, radius_sq, ← Finset.sum_div]
    left; ring
  have step : Measure.map (mom ι) (stdGaussian (Space ι)) =
      Measure.pi (fun _ => gaussianReal 0 1) := by
    let i : Space ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Option ι) :=
      ⟨(mom ι).toLinearEquiv.trans (WithLp.linearEquiv ..).symm, radius_mom⟩
    have : (mom ι : Space ι → Mom ι) = WithLp.ofLp ∘ i := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map,
        ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  rw [step]
  apply Measure.pi_eq
  intro s hs
  have integrable k : Integrable (gaussianPDFReal 0 1) (volume.restrict (s k)) :=
    (integrable_gaussianPDFReal ..).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [fac]
  rw [volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (.fintype_prod integrable)
      (.of_forall fun _ => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg ..),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun _ _ => integral_nonneg (fun _ => gaussianPDFReal_nonneg ..))]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_apply _ one_ne_zero]
  exact ofReal_integral_eq_lintegral_ofReal (integrable i)
    (.of_forall fun _ => gaussianPDFReal_nonneg ..)

end OAI.NumberTheory.EllipticRank.Wind
end
end
end
