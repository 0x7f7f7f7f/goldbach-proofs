import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase01
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Spectrum_Cell
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase02
import Mathlib.NumberTheory.NumberField.Basic
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_GWidth
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_DeskTheory_Clock
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Momentum_Defs

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Scene -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

/-- Flat extended by the horizontal dimension (first coordinate). -/
abbrev FloorSpace (E : Type) := WithLp 2 (ℝ × E)

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

structure Scene where
  Y : Type
  [zero : Zero Y]
  [scale : SMul ℝ Y]
  IsApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : (E → Y) → Prop
  map_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E → Y} : IsApt a → a 0 = 0
  map_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E → Y} : IsApt a → ∀ {t : ℝ}, 0 ≤ t →
      ∀ v, a (t • v) = t • a v
  sub {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {a : E → Y} : IsApt a →
      ∀ f : F →ₗᵢ[ℝ] E, IsApt (a ∘ f)
  cover (y : Y) : ∃ a : ℝ → Y, IsApt a ∧ ∃ x, a x = y

namespace Scene

instance (x : Scene) : Zero x.Y := x.zero
instance (x : Scene) : SMul ℝ x.Y := x.scale

abbrev Site (S : Scene) := ℝ × S.Y

/-- An apartment. -/
structure Apt (S : Scene) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  y : E → S.Y
  property : S.IsApt y

variable {S : Scene}

/-- Core line. -/
def core (S : Scene) (r : ℝ) : S.Site := (r, 0)


/-- Horizontal translation. -/
def shift (r : ℝ) (x : S.Site) : S.Site := (x.1 + r, x.2)

/-- Unit horizontal vector. -/
def up (E : Type) [Zero E] : FloorSpace E := WithLp.toLp 2 (1,0)

/-- Pack coordinates. -/
abbrev xy {E : Type} (r : ℝ) (v : E) : FloorSpace E := WithLp.toLp 2 (r,v)

namespace Apt

def site (a : S.Apt E) (v : FloorSpace E) : S.Site := (v.fst, a.y v.snd)

def sub (a : S.Apt E) (f : F →ₗᵢ[ℝ] E) : S.Apt F :=
  ⟨a.y ∘ f, S.sub a.property f⟩

@[simp] theorem y_zero (a : S.Apt E) : a.y 0 = 0 := S.map_zero a.property

theorem y_smul (a : S.Apt E) {t : ℝ} (ht : 0 ≤ t) (v) :
    a.y (t • v) = t • a.y v :=
  S.map_smul a.property ht _

@[simp] theorem site_zero (a : S.Apt E) : a.site 0 = 0 :=
  Prod.ext rfl a.y_zero

theorem site_smul (a : S.Apt E) {t : ℝ} (ht : 0 ≤ t) (v) :
    a.site (t • v) = t • a.site v :=
  Prod.ext rfl (a.y_smul ht _)

theorem site_xy (a : S.Apt E) (r v) : a.site (xy r v) = (r,a.y v) := rfl

@[simp] theorem site_xy_zero (a : S.Apt E) (r) : a.site (xy r 0) = S.core r :=
  Prod.ext rfl a.y_zero


theorem site_shift (a : S.Apt E) (v r) :
    a.site (v + r • up E) = shift r (a.site v) := by
  simp [site, up, shift]

end Apt

omit [FiniteDimensional ℝ E] in
@[simp] theorem smul_up (r : ℝ) : r • up E = xy r 0 := by
  simp [xy, up, ← WithLp.toLp_smul]

theorem exists_y (y : S.Y) : ∃ (a : S.Apt ℝ) (v : ℝ), a.y v = y := by
  obtain ⟨a, h, v, hv⟩ := S.cover y
  exact ⟨⟨a,h⟩,v,hv⟩

theorem exists_site (x : S.Site) : ∃ (a : S.Apt ℝ), ∃ v, a.site v = x := by
  obtain ⟨a, v, hv⟩ := exists_y x.2
  exact ⟨a, xy x.1 v, Prod.ext rfl hv⟩

instance : Nonempty (S.Apt ℝ) := ⟨(exists_y (0:S.Y)).choose⟩

@[simp] theorem core_zero : S.core 0 = 0 := rfl

@[simp] theorem shift_core (r s : ℝ) : shift r (S.core s) = S.core (s+r) := rfl

@[simp] theorem shift_zero (x : S.Site) : shift 0 x = x := Prod.ext (add_zero _) rfl

theorem shift_shift (r s : ℝ) (x : S.Site) :
    shift s (shift r x) = shift (r+s) x :=
  Prod.ext (add_assoc ..) rfl


theorem smul_core {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    t • S.core s = S.core (t*s) := by
  let a : S.Apt ℝ := Classical.ofNonempty
  rw [← a.site_xy_zero, ← a.site_smul ht, ← a.site_xy_zero]
  simp [xy, ← WithLp.toLp_smul]

theorem smul_shift (t r : ℝ) (x : S.Site) :
    t • shift r x = shift (t*r) (t • x) :=
  Prod.ext (mul_add ..) rfl

@[simp] theorem one_smul_site (x : S.Site) : (1:ℝ) • x = x := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul zero_le_one, one_smul]

@[simp] theorem zero_smul_site (x : S.Site) : (0:ℝ) • x = 0 := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul le_rfl, zero_smul, a.site_zero]

theorem mul_smul_site {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : S.Site) :
    (s*t) • x = s • t • x := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul (mul_nonneg hs ht), mul_smul, a.site_smul hs, a.site_smul ht]


/-- A nominal distance. -/
inductive Step : S.Site → S.Site → ℝ → Prop where
  | apt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : S.Apt E) (p q : FloorSpace E) : Step (a.site p) (a.site q) (dist p q)

theorem Step.nonneg {x y : S.Site} {r} (h : Step x y r) : 0 ≤ r := by
  cases h; exact dist_nonneg

theorem Step.refl (x : S.Site) : Step x x 0 := by
  obtain ⟨a,v,rfl⟩ := exists_site x
  simpa using apt a v v

theorem Step.symm {x y : S.Site} {r} (h : Step x y r) : Step y x r := by
  cases h with
  | apt a p q =>
    rw [dist_comm]
    exact apt a q p

/-- Nominal interpolation: 0,1,t. -/
inductive Mix (t : ℝ) : S.Site → S.Site → S.Site → Prop where
  | apt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : S.Apt E) (p q : FloorSpace E) :
      Mix t (a.site p) (a.site q) (a.site ((1-t) • p + t • q))

theorem Mix.refl (t : ℝ) (x : S.Site) : Mix t x x x := by
  obtain ⟨a,v,rfl⟩ := exists_site x
  simpa [← add_smul] using apt (t:=t) a v v


theorem Step.horiz (y : S.Y) (p q : ℝ) : Step (p,y) (q,y) (dist p q) := by
  obtain ⟨a,v,rfl⟩ := exists_y y
  have := apt a (xy p v) (xy q v)
  rw [WithLp.prod_dist_eq_of_L2] at this
  simpa [Apt.site, xy, Real.sqrt_sq dist_nonneg] using this

theorem Step.core (p q : ℝ) : Step (S.core p) (S.core q) (dist p q) :=
  Step.horiz 0 p q

theorem Mix.horiz (y : S.Y) (t p q : ℝ) : Mix t (p,y) (q,y) ((1-t)*p+t*q,y) := by
  obtain ⟨a,v,rfl⟩ := exists_y y
  simpa [Apt.site, xy, ← add_mul] using apt (t:=t) a (xy p v) (xy q v)

theorem Mix.core (t p q : ℝ) :
    Mix t (S.core p) (S.core q) (S.core ((1-t)*p+t*q)) :=
  Mix.horiz 0 t p q

end Scene

end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_Scene_Ballast -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Adding ballast
-/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Scene

abbrev WeightSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A product-compatible map after adding ballast dimensions. -/
structure Ballast (S T : Scene) (k : ℕ) where
  y : S.Y → WeightSpace k → T.Y
  isApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : S.Apt E) : T.IsApt (fun v : WithLp 2 (E × WeightSpace k) => y (a.y v.fst) v.snd)

namespace Ballast

variable {S T : Scene} {k : ℕ} (b : Ballast S T k)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def apt (a : S.Apt E) : T.Apt (WithLp 2 (E × WeightSpace k)) := ⟨_, b.isApt a⟩

theorem apt_y (a : S.Apt E) (v) : (b.apt a).y v = b.y (a.y v.fst) v.snd := rfl

@[simp] theorem y_zero : b.y 0 0 = 0 := by
  let a : S.Apt ℝ := Classical.ofNonempty
  simpa [apt_y] using (b.apt a).y_zero

theorem y_smul {c : ℝ} (hc : 0 ≤ c) (x z) : b.y (c • x) (c • z) = c • b.y x z := by
  obtain ⟨a,v,rfl⟩ := exists_y x
  rw [← a.y_smul hc]
  exact (b.apt a).y_smul hc (WithLp.toLp 2 (v,z))

end OAI.NumberTheory.RankCircuits.Scene.Ballast
end
end
end

/- OAI_NumberTheory_RankCircuits_Scene_Prices -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

namespace OAI.NumberTheory.RankCircuits.Scene

/-- Every finite site set admits modular distances realizing
all nominal within-apartment distances. -/
def ModularPrices (S : Scene) : Prop :=
  ∀ s : Finset S.Site, ∃ d, Modular.Distances s d ∧
    ∀ (x y : s) (r : ℝ), Step x.val y.val r → d x y = r

end OAI.NumberTheory.RankCircuits.Scene
end
end

/- OAI_NumberTheory_EllipticRank_Star_Hub -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

/-- A star of rays with directions `ρ`. -/
structure Hub (ρ : Type) [Zero ρ] where
  radius : ℝ
  dir : ρ
  radius_nonneg : 0 ≤ radius
  dir_zero : radius = 0 → dir = 0

theorem Hub.ext {ρ : Type} [Zero ρ] {x y : Hub ρ}
    (h1 : x.radius = y.radius) (h2 : x.dir = y.dir) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

namespace Hub

variable {ρ : Type} [Zero ρ]

instance : Zero (Hub ρ) := ⟨⟨0, 0, le_rfl, fun _ => rfl⟩⟩

@[simp] theorem radius_zero : (0 : Hub ρ).radius = 0 := rfl

theorem radius_eq_zero {x : Hub ρ} : x.radius = 0 ↔ x = 0 :=
  ⟨fun h => Hub.ext h (x.dir_zero h), fun h => by rw [h, radius_zero]⟩

theorem radius_pos {x : Hub ρ} (h : x ≠ 0) : 0 < x.radius :=
  x.radius_nonneg.lt_of_ne (Ne.symm (mt radius_eq_zero.mp h))

/-- Clamp nonpositive argument to 0. -/
def ray (r : ρ) (t : ℝ) : Hub ρ :=
  if h : 0 < t then ⟨t, r, h.le, fun g => False.elim (h.ne' g)⟩ else 0

@[simp] theorem ray_zero (r : ρ) : ray r 0 = 0 := by simp [ray]

theorem radius_ray (r : ρ) {t : ℝ} (h : 0 ≤ t) : (ray r t).radius = t := by
  rcases h.eq_or_lt with e|e
  · subst t; simp
  simp [ray, e]

theorem dir_ray (r : ρ) {t : ℝ} (h : 0 < t) : (ray r t).dir = r := by simp [ray, h]

@[simp] theorem ray_radius (x : Hub ρ) : ray x.dir x.radius = x := by
  by_cases h : x = 0
  · simp [h]
  exact Hub.ext (radius_ray _ x.radius_nonneg) (dir_ray _ (radius_pos h))

instance : SMul ℝ (Hub ρ) := ⟨fun t x => ray x.dir (t * x.radius)⟩

@[simp] theorem smul_zero (t : ℝ) : t • (0 : Hub ρ) = 0 :=
  show ray _ (t * 0) = 0 by simp

instance : SMulZeroClass ℝ (Hub ρ) where smul_zero := smul_zero

theorem smul_ray (a : ℝ) (r : ρ) {t : ℝ} (ht : 0 ≤ t) :
    a • ray r t = ray r (a * t) := by
  rcases ht.eq_or_lt with e|e
  · subst t; simp
  show ray (ray r t).dir (a * (ray r t).radius) = _
  rw [dir_ray _ e, radius_ray _ e.le]

open scoped Classical in
instance : Dist (Hub ρ) :=
  ⟨fun x y => if x.dir = y.dir then |x.radius - y.radius| else x.radius + y.radius⟩

open scoped Classical in
theorem dist_eq (x y : Hub ρ) :
    dist x y = if x.dir = y.dir then |x.radius - y.radius| else x.radius + y.radius := rfl

theorem dist_zero (x : Hub ρ) : dist x 0 = x.radius := by
  simp [dist_eq, abs_of_nonneg x.radius_nonneg]

theorem dist_swap (x y : Hub ρ) : dist x y = dist y x := by
  rw [dist_eq, dist_eq]
  split_ifs with h h' h'
  · exact abs_sub_comm _ _
  · exact (h' h.symm).elim
  · exact (h h'.symm).elim
  · exact add_comm _ _

theorem abs_le_dist (x y : Hub ρ) : |x.radius - y.radius| ≤ dist x y := by
  rw [dist_eq]; split
  · exact le_rfl
  · rw [abs_le]
    constructor <;> linarith [x.radius_nonneg, y.radius_nonneg]

instance : MetricSpace (Hub ρ) where
  dist_comm := dist_swap
  dist_self x := by simp [dist_eq]
  dist_triangle x y z := by
    rw [dist_eq x z]; split
    · exact (abs_sub_le _ y.radius _).trans (add_le_add (abs_le_dist ..) (abs_le_dist ..))
    rename_i hz
    by_cases h : x.dir = y.dir
    · have f : y.dir ≠ z.dir := h ▸ hz
      rw [dist_eq y z, ite_eq_right f]
      linarith [(abs_le.mp (abs_le_dist x y)).2]
    · rw [dist_eq x y, ite_eq_right h]
      linarith [(abs_le.mp (abs_le_dist y z)).1]
  eq_of_dist_eq_zero {x y} := by
    rw [dist_eq]; split
    · rename_i h
      exact fun e => Hub.ext (sub_eq_zero.mp (abs_eq_zero.mp e)) h
    · intro e
      obtain ⟨h,g⟩ := (add_eq_zero_iff_of_nonneg x.radius_nonneg y.radius_nonneg).mp e
      rw [radius_eq_zero.mp h, radius_eq_zero.mp g]

theorem dist_ray (r : ρ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (ray r t) (ray r u) = |t - u| := by
  rcases ht.eq_or_lt with e|a
  · subst t; rw [dist_comm]; simp [dist_zero, radius_ray _ hu, abs_of_nonneg hu]
  rcases hu.eq_or_lt with e|b
  · subst u; simp [dist_zero, radius_ray _ ht, abs_of_nonneg ht]
  simp [dist_eq, dir_ray _ a, dir_ray _ b, radius_ray _ ht, radius_ray _ hu]

theorem dist_ray_ne {r s : ρ} (h : r ≠ s) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (ray r t) (ray s u) = t + u := by
  rcases ht.eq_or_lt with e|a
  · subst t; rw [dist_comm]; simp [dist_zero, radius_ray _ hu]
  rcases hu.eq_or_lt with e|b
  · subst u; simp [dist_zero, radius_ray _ ht]
  simp [dist_eq, dir_ray _ a, dir_ray _ b, radius_ray _ ht, radius_ray _ hu, h]

/-- Apartment line positive ray r, negative s. Isometric if r ≠ s. -/
def line (r s : ρ) (t : ℝ) : Hub ρ := if 0 ≤ t then ray r t else ray s (-t)

theorem line_nonneg (r s : ρ) {t : ℝ} (ht : 0 ≤ t) : line r s t = ray r t := ite_eq_left ht

@[simp] theorem line_zero (r s : ρ) : line r s 0 = 0 := by simp [line]

theorem line_nonpos (r s : ρ) {t : ℝ} (ht : t ≤ 0) : line r s t = ray s (-t) := by
  rcases ht.eq_or_lt with e|a
  · simp [e]
  exact ite_eq_right a.not_ge

theorem line_neg (r s : ρ) (t : ℝ) : line r s (-t) = line s r t := by
  rcases le_total 0 t with h|h
  · rw [line_nonpos _ _ (neg_nonpos.mpr h), line_nonneg _ _ h, neg_neg]
  · rw [line_nonneg _ _ (neg_nonneg.mpr h), line_nonpos _ _ h]

theorem smul_line {a : ℝ} (ha : 0 ≤ a) (r s : ρ) (t : ℝ) :
    a • line r s t = line r s (a * t) := by
  rcases le_total 0 t with h|h
  · rw [line_nonneg _ _ h, line_nonneg _ _ (mul_nonneg ha h), smul_ray _ _ h]
  · rw [line_nonpos _ _ h, line_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos ha h),
      smul_ray _ _ (neg_nonneg.mpr h), mul_neg]

theorem isometry_line {r s : ρ} (h : r ≠ s) : Isometry (line r s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Real.dist_eq]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [line_nonneg _ _ hx, line_nonneg _ _ hy, dist_ray _ hx hy]
  · rw [line_nonneg _ _ hx, line_nonpos _ _ hy, dist_ray_ne h hx (by simpa using hy),
      abs_of_nonneg (by linarith)]
    ring
  · rw [line_nonpos _ _ hx, line_nonneg _ _ hy, dist_ray_ne h.symm (by simpa using hx) hy,
      abs_of_nonpos (by linarith)]
    ring
  · rw [line_nonpos _ _ hx, line_nonpos _ _ hy,
      dist_ray _ (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)]
    rw [show -x - -y = -(x-y) by ring, abs_neg]

/-- Any pair lies in one such line. -/
theorem pair_line [Nontrivial ρ] (x y : Hub ρ) :
    ∃ r s : ρ, r ≠ s ∧ (∃ t, line r s t = x) ∧ ∃ t, line r s t = y := by
  have hx (s : ρ) : ∃ t, line x.dir s t = x :=
    ⟨x.radius, by rw [line_nonneg _ _ x.radius_nonneg, ray_radius]⟩
  by_cases h : x.dir = y.dir
  · obtain ⟨s,hs⟩ := exists_ne x.dir
    refine ⟨_,_,hs.symm,hx s,y.radius,?_⟩
    rw [line_nonneg _ _ y.radius_nonneg, h, ray_radius]
  refine ⟨_,_,h,hx _,-y.radius,?_⟩
  rw [line_neg, line_nonneg _ _ y.radius_nonneg, ray_radius]

end Hub

abbrev Ray := Fin 3
abbrev Tripod := Hub Ray

end OAI.NumberTheory.EllipticRank.Star
end
end
end

/- OAI_NumberTheory_EllipticRank_Star_Grove -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

/-- Finite-support product of stars (countably many axes). -/
abbrev Grove := ℕ →₀ Tripod

/-- A region specified by active axes. -/
def On (U : Set ℕ) (x : Grove) : Prop := ∀ i, i ∉ U → x i = 0

theorem On.mono {U V : Set ℕ} {x : Grove} (h : On U x) (hUV : U ⊆ V) : On V x :=
  fun i hi => h i (mt (@hUV i) hi)

theorem on_support (x : Grove) : On (↑x.support) x :=
  fun _ hi => not_not.mp (mt Finsupp.mem_support_iff.mpr hi)

/-- Squared distance. -/
def sqGap (x y : Grove) : ℝ := ∑ᶠ i, dist (x i) (y i) ^ 2

theorem sqGap_eq {x y : Grove} {s : Finset ℕ} (hx : On ↑s x) (hy : On ↑s y) :
    sqGap x y = ∑ i ∈ s, dist (x i) (y i) ^ 2 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  by_contra hn
  apply hi
  simp [hx i hn, hy i hn]

/-! ## Reindex -/

theorem On.reindex {U : Set ℕ} {x : Grove} (h : On U x) (e : ℕ ↪ ℕ) :
    On (e '' U) (x.embDomain e) := by
  intro i hi
  by_cases g : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g
    have hj : j ∉ U := fun q => hi ⟨_,q,rfl⟩
    simpa using h j hj
  · exact Finsupp.embDomain_of_notMem_range _ _ _ g

theorem sqGap_reindex (e : ℕ ↪ ℕ) (x y : Grove) :
    sqGap (x.embDomain e) (y.embDomain e) = sqGap x y := by
  let s := x.support ∪ y.support
  have hx : On (↑s) x := (on_support x).mono fun i hi => Finset.mem_union_left _ hi
  have hy : On (↑s) y := (on_support y).mono fun i hi => Finset.mem_union_right _ hi
  have hx' : On (↑(s.map e)) (x.embDomain e) := by simpa using hx.reindex e
  have hy' : On (↑(s.map e)) (y.embDomain e) := by simpa using hy.reindex e
  rw [sqGap_eq hx' hy', sqGap_eq hx hy, Finset.sum_map]; simp

theorem reindex_smul (e : ℕ ↪ ℕ) (t : ℝ) (x : Grove) :
    (t • x).embDomain e = t • x.embDomain e := by
  apply Finsupp.ext
  intro i
  by_cases g : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g
    simp
  simp [Finsupp.embDomain_of_notMem_range _ _ _ g]

/-! ## Finite charts -/

section
variable {ι : Type} [Fintype ι]

/-- Plant finitely many tripod points on specified axes. -/
def plant (e : ι ↪ ℕ) (f : ι → Tripod) : Grove :=
  (Finsupp.equivFunOnFinite.symm f).embDomain e

@[simp] theorem plant_apply (e : ι ↪ ℕ) (f : ι → Tripod) (i : ι) :
    plant e f (e i) = f i := by simp [plant]

theorem on_plant (e : ι ↪ ℕ) (f : ι → Tripod) :
    On (Set.range e) (plant e f) :=
  fun _ => Finsupp.embDomain_of_notMem_range _ _ _

theorem plant_eq_iff (e : ι ↪ ℕ) (f : ι → Tripod) (x : Grove) :
    plant e f = x ↔ On (Set.range e) x ∧ ∀ i, f i = x (e i) := by
  refine ⟨?_,fun ⟨h,g⟩ => ?_⟩
  · rintro rfl
    exact ⟨on_plant _ _, by simp⟩
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [plant_apply, g]
  rw [h i hi, on_plant _ _ i hi]

theorem sqGap_plant (e : ι ↪ ℕ) (f g : ι → Tripod) :
    sqGap (plant e f) (plant e g) = ∑ i, dist (f i) (g i) ^ 2 := by
  have h (f) : On ↑(Finset.univ.map e) (plant e f) := by simpa using on_plant e f
  rw [sqGap_eq (h _) (h _), Finset.sum_map]
  simp

/-- Product of chosen line charts. -/
def chart (e : ι ↪ ℕ) (r s : ι → Ray) (x : EuclideanSpace ℝ ι) : Grove :=
  plant e fun i => Hub.line (r i) (s i) (x i)

@[simp] theorem chart_apply (e : ι ↪ ℕ) (r s : ι → Ray) (x : EuclideanSpace ℝ ι) (i : ι) :
    chart e r s x (e i) = Hub.line (r i) (s i) (x i) := plant_apply ..

theorem on_chart (e : ι ↪ ℕ) (r s : ι → Ray) (x : EuclideanSpace ℝ ι) :
    On (Set.range e) (chart e r s x) := on_plant _ _

/-- Any pair lies on such a chart, on chosen axes. -/
theorem pair_chart (e : ι ↪ ℕ) {x y : Grove} (hx : On (Set.range e) x)
    (hy : On (Set.range e) y) :
    ∃ r s : ι → Ray, (∀ i, r i ≠ s i) ∧
      (∃ v, chart e r s v = x) ∧ ∃ w, chart e r s w = y := by
  choose r s h g k using fun i => Hub.pair_line (x (e i)) (y (e i))
  choose v hv using g
  choose w hw using k
  exact ⟨r, s, h, ⟨WithLp.toLp _ v, (plant_eq_iff ..).mpr ⟨hx,hv⟩⟩,
    WithLp.toLp _ w, (plant_eq_iff ..).mpr ⟨hy,hw⟩⟩

end

/-! ## Overlay disjoint axes -/

open scoped Classical

/-- Union, first taking priority on overlapping axes. -/
def overlay (x y : Grove) : Grove :=
  Finsupp.zipWith (fun a b => if a = 0 then b else a) (by simp) x y

theorem overlay_left {x y : Grove} {i : ℕ} (h : y i = 0) : overlay x y i = x i := by
  change (if x i = 0 then y i else x i) = _
  split
  · exact h.trans (by symm; assumption)
  · rfl

theorem overlay_right {x y : Grove} {i : ℕ} (h : x i = 0) : overlay x y i = y i := ite_eq_left h

theorem zero_overlay (x : Grove) : overlay 0 x = x := Finsupp.ext fun _ => overlay_right rfl

theorem overlay_zero (x : Grove) : overlay x 0 = x := Finsupp.ext fun _ => overlay_left rfl

theorem on_overlay {x y : Grove} {U V : Set ℕ} (hx : On U x) (hy : On V y) :
    On (U ∪ V) (overlay x y) := by
  intro i hi
  simp only [Set.mem_union, not_or] at hi
  rw [overlay_left (hy i hi.2), hx i hi.1]

theorem smul_overlay {x y : Grove} {U V : Set ℕ}
    (hx : On U x) (hy : On V y) (h : Disjoint U V) (t : ℝ) :
    t • overlay x y = overlay (t • x) (t • y) := by
  apply Finsupp.ext
  intro i
  rw [Finsupp.smul_apply]
  by_cases hi : i ∈ U
  · have g := hy i (Set.disjoint_left.mp h hi)
    rw [overlay_left g, overlay_left (y := t • y) (i := i) (by simp [g]), Finsupp.smul_apply]
  · have g := hx i hi
    rw [overlay_right g, overlay_right (x := t • x) (i := i) (by simp [g]), Finsupp.smul_apply]

theorem sqGap_overlay {x x' y y' : Grove} {U V : Set ℕ}
    (hx : On U x) (hx' : On U x') (hy : On V y) (hy' : On V y') (h : Disjoint U V) :
    sqGap (overlay x y) (overlay x' y') = sqGap x x' + sqGap y y' := by
  let s := x.support ∪ x'.support ∪ (y.support ∪ y'.support)
  have hx₁ : On ↑s x := (on_support x).mono fun _ g =>
    Finset.mem_union_left _ (Finset.mem_union_left _ g)
  have hx₂ : On ↑s x' := (on_support x').mono fun _ g =>
    Finset.mem_union_left _ (Finset.mem_union_right _ g)
  have hy₁ : On ↑s y := (on_support y).mono fun _ g =>
    Finset.mem_union_right _ (Finset.mem_union_left _ g)
  have hy₂ : On ↑s y' := (on_support y').mono fun _ g =>
    Finset.mem_union_right _ (Finset.mem_union_right _ g)
  have h₁ : On ↑s (overlay x y) := by simpa using on_overlay hx₁ hy₁
  have h₂ : On ↑s (overlay x' y') := by simpa using on_overlay hx₂ hy₂
  rw [sqGap_eq h₁ h₂, sqGap_eq hx₁ hx₂, sqGap_eq hy₁ hy₂, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · have g := Set.disjoint_left.mp h hi
    rw [overlay_left (hy i g), overlay_left (hy' i g), hy i g, hy' i g]; simp
  · rw [overlay_right (hx i hi), overlay_right (hx' i hi), hx i hi, hx' i hi]; simp

end OAI.NumberTheory.EllipticRank.Star
end
end
end

/- OAI_NumberTheory_EllipticRank_Star_Scene -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Apartments for our scene. Any positively homogeneous isometry
supported on common finite axes. -/
structure IsFlat (a : E → Grove) : Prop where
  zero : a 0 = 0
  smul {t : ℝ} : 0 ≤ t → ∀ v, a (t • v) = t • a v
  gap (v w) : sqGap (a v) (a w) = dist v w ^ 2
  axes : ∃ U : Set ℕ, U.Finite ∧ ∀ v, On U (a v)

theorem IsFlat.sub {a : E → Grove} (ha : IsFlat a) (f : F →ₗᵢ[ℝ] E) :
    IsFlat (a ∘ f) where
  zero := by simp [ha.zero]
  smul ht v := by rw [Function.comp_apply, map_smul, ha.smul ht]; rfl
  gap v w := by rw [Function.comp_apply, Function.comp_apply, ha.gap, f.dist_map]
  axes := ha.axes.imp fun _ ⟨h,g⟩ => ⟨h,fun _ => g _⟩

theorem IsFlat.reindex {a : E → Grove} (ha : IsFlat a) (e : ℕ ↪ ℕ) :
    IsFlat (fun v => (a v).embDomain e) where
  zero := by simp [ha.zero]
  smul ht v := by rw [ha.smul ht, reindex_smul]
  gap v w := by rw [sqGap_reindex, ha.gap]
  axes := by
    obtain ⟨U,h,g⟩ := ha.axes
    exact ⟨_, h.image e, fun v => (g v).reindex e⟩

theorem IsFlat.prod {a : E → Grove} {b : F → Grove} (ha : IsFlat a) (hb : IsFlat b)
    {U V : Set ℕ} (ha' : ∀ v, On U (a v)) (hb' : ∀ v, On V (b v)) (h : Disjoint U V) :
    IsFlat (fun v : WithLp 2 (E × F) => overlay (a v.fst) (b v.snd)) where
  zero := by simp [ha.zero, hb.zero, zero_overlay]
  smul ht v := by
    rw [smul_overlay (ha' _) (hb' _) h, ← ha.smul ht, ← hb.smul ht]
    rfl
  gap v w := by
    rw [sqGap_overlay (ha' _) (ha' _) (hb' _) (hb' _) h, ha.gap, hb.gap]
    simp only [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  axes := by
    obtain ⟨_,h₁,g₁⟩ := ha.axes
    obtain ⟨_,h₂,g₂⟩ := hb.axes
    exact ⟨_, h₁.union h₂, fun v => on_overlay (g₁ _) (g₂ _)⟩

theorem flat_chart {ι : Type} [Fintype ι] (e : ι ↪ ℕ) {r s : ι → Ray}
    (h : ∀ i, r i ≠ s i) : IsFlat (chart e r s) where
  zero := (plant_eq_iff ..).mpr ⟨fun _ _ => rfl, by simp⟩
  smul ht v := by
    refine (plant_eq_iff ..).mpr ⟨?_, ?_⟩
    · intro i hi
      rw [Finsupp.smul_apply, on_chart _ _ _ _ i hi, Hub.smul_zero]
    · intro i
      rw [Finsupp.smul_apply, chart_apply, Hub.smul_line ht]; rfl
  gap v w := by
    rw [chart, chart, sqGap_plant, PiLp.dist_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    rw [(Hub.isometry_line (h i)).dist_eq]
  axes := ⟨_, Set.finite_range e, fun _ => on_chart _ _ _ _⟩

/-- Line on one axis. -/
def branch (i : ℕ) (r s : Ray) (t : ℝ) : Grove :=
  Finsupp.single i (Hub.line r s t)

theorem on_branch (i : ℕ) (r s : Ray) (t : ℝ) : On {i} (branch i r s t) := by
  intro j hj
  have : i ≠ j := Ne.symm hj
  simp [branch, this]

theorem flat_branch (i : ℕ) {r s : Ray} (h : r ≠ s) : IsFlat (branch i r s) where
  zero := by simp [branch]
  smul ht v := by
    apply Finsupp.ext
    intro j
    by_cases hij : i = j
    · simp [branch, hij, Hub.smul_line ht, smul_eq_mul]
    simp [branch, hij]
  gap v w := by
    have g (v) : On ↑({i} : Finset ℕ) (branch i r s v) := by
      rw [Finset.coe_singleton]
      exact on_branch _ _ _ _
    rw [sqGap_eq (g _) (g _), Finset.sum_singleton]
    simp [branch, (Hub.isometry_line h).dist_eq]
  axes := ⟨_, Set.finite_singleton _, fun _ => on_branch _ _ _ _⟩

theorem flat_cover (x : Grove) :
    ∃ a : ℝ → Grove, IsFlat a ∧ ∃ t, a t = x := by
  let e : x.support ↪ ℕ := Function.Embedding.subtype _
  have hx : On (Set.range e) x := (on_support x).mono (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
  obtain ⟨r,s,h,⟨v,hv⟩,-⟩ := pair_chart e hx hx
  by_cases g : v = 0
  · rw [g, (flat_chart e h).zero] at hv
    have f := flat_branch 0 (show (0 : Ray) ≠ 1 from by decide)
    exact ⟨_, f, 0, f.zero.trans hv⟩
  have p := norm_pos_iff.mpr g
  have q : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  refine ⟨_, (flat_chart e h).sub (LinearIsometry.toSpanSingleton ℝ _ q), ‖v‖, ?_⟩
  rw [Function.comp_apply, LinearIsometry.toSpanSingleton_apply,
    smul_smul, mul_inv_cancel₀ p.ne', one_smul, hv]

/-- The star scene. -/
abbrev scene : Scene where
  Y := Grove
  IsApt := IsFlat
  map_zero := IsFlat.zero
  map_smul ha := ha.smul
  sub := IsFlat.sub
  cover := flat_cover

theorem isFlat_apt [FiniteDimensional ℝ E] (a : scene.Apt E) : IsFlat a.y := a.property

/-- Add ballast in initial axes, shifting existing axes by k. -/
def ballast (k : ℕ) : scene.Ballast scene k :=
  let e : Fin k ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let f : ℕ ↪ ℕ := ⟨(· + k), fun _ _ => Nat.add_right_cancel⟩
  let r : Fin k → Ray := fun _ => 0
  let s : Fin k → Ray := fun _ => 1
  { y := fun x v => overlay (Finsupp.embDomain f x) (chart e r s v)
    isApt := fun a => by
      have h : ∀ i, r i ≠ s i := fun _ => show (0 : Ray) ≠ 1 from by decide
      refine ((isFlat_apt a).reindex f).prod (flat_chart e h)
        (U := Set.range f) (fun _ _ => Finsupp.embDomain_of_notMem_range _ _ _)
        (fun _ => on_chart _ _ _ _) ?_
      rw [Set.disjoint_left]
      rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
      change j.val = i + k at hj
      omega }

end OAI.NumberTheory.EllipticRank.Star
end
end
end

/- OAI_NumberTheory_RankCircuits_Spectrum_Action -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Scene
open scoped RealInnerProductSpace Pointwise

structure Frame (S : Scene) where
  E : Type
  [nag : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [ms : MeasurableSpace E]
  [bs : BorelSpace E]
  apt : S.Apt E

instance {S : Scene} (x : Frame S) : NormedAddCommGroup x.E := x.nag
instance {S : Scene} (x : Frame S) : InnerProductSpace ℝ x.E := x.ips
instance {S : Scene} (x : Frame S) : FiniteDimensional ℝ x.E := x.fd
instance {S : Scene} (x : Frame S) : MeasurableSpace x.E := x.ms
instance {S : Scene} (x : Frame S) : BorelSpace x.E := x.bs

variable {S : Scene}

def Frame.ofApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a : S.Apt E) : Frame S where
  E := E
  apt := a

instance : Nonempty (Frame S) := ⟨Frame.ofApt (Classical.ofNonempty : S.Apt ℝ)⟩

abbrev Frame.M (F : Frame S) := FloorSpace F.E
abbrev Frame.H (F : Frame S) : F.M := Scene.up F.E
abbrev Frame.site (F : Frame S) (x : F.M) := F.apt.site x

/-- Cut regularity witness. -/
structure IsCut {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set E) (x : E) (b : ℝ) : Prop where
  cell : IsCell U
  dir : x ≠ 0
  allowed : 0 ∈ U → b ≠ 0

namespace IsCut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {x : E} {b : ℝ}

lemma left (h : IsCut U x b) : IsCell (U ∩ half x b) :=
  h.cell.cut _ _ h.dir h.allowed

lemma flip (h : IsCut U x b) : IsCut U (-x) (-b) :=
  ⟨h.cell, neg_ne_zero.mpr h.dir, fun h0 => neg_ne_zero.mpr (h.allowed h0)⟩

lemma smul (h : IsCut U x b) {t : ℝ} (ht : 0 < t) : IsCut (t • U) x (t * b) := by
  refine ⟨h.cell.smul ht, h.dir, fun h0 => mul_ne_zero ht.ne' (h.allowed ?_)⟩
  rw [← smul_mem_smul_set_iff₀ ht.ne', smul_zero]
  exact h0

end IsCut

/-- Cells obtained by cutting in tandem, matching one-sided rays,
or both directions when `both` is true. -/
inductive Tandem (both : Bool) (F G : Frame S) :
    Set F.M → Set G.M → Prop
| univ : Tandem both F G univ univ
| cut {U V} (h : Tandem both F G U V) {x y b}
    (lx : IsCut U x b) (ly : IsCut V y b)
    (e : F.site x = G.site y)
    (e' : both = true → F.site (-x) = G.site (-y)) :
    Tandem both F G (U ∩ half x b) (V ∩ half y b)

namespace Tandem

variable {both : Bool} {F G : Frame S} {U : Set F.M} {V : Set G.M}

lemma symm (h : Tandem both F G U V) : Tandem both G F V U := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e e' ih => exact ih.cut hy hx e.symm (fun b => (e' b).symm)

lemma cell (h : Tandem both F G U V) : IsCell U := by
  cases h with
  | univ => exact .univ
  | cut _ hx => exact hx.left

lemma oneSided (h : Tandem both F G U V) : Tandem false F G U V := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e _ ih => exact ih.cut hx hy e (by simp)

lemma smul (h : Tandem both F G U V) {t : ℝ} (ht : 0 < t) :
    Tandem both F G (t • U) (t • V) := by
  induction h with
  | univ => rw [smul_set_univ₀ ht.ne', smul_set_univ₀ ht.ne']; exact .univ
  | cut _ hx hy e e' ih =>
    rw [smul_set_inter₀ ht.ne', smul_set_inter₀ ht.ne',
        half_smul _ _ ht, half_smul _ _ ht]
    exact ih.cut (hx.smul ht) (hy.smul ht) e e'

end Tandem

/-- Algebraic projection laws on regular cells. -/
structure Action (S : Scene) (K : Type*) (A : Type*) [CommRing K] [CommRing A] [Algebra K A] where
  /-- Projection to irregular cells can be set to zero; not constrained. -/
  e (F : Frame S) (U : Set F.M) : A →ₗ[K] A
  univ (F : Frame S) (a) : e F univ a = a
  empty (F : Frame S) (a) : e F ∅ a = 0
  cut (F : Frame S) {U : Set F.M} {x b} (h : IsCut U x b) (a) :
    e F (U ∩ half x b) a + e F (U ∩ half (-x) (-b)) a = e F U a
  inter (F : Frame S) {U V : Set F.M} (hU : IsCell U) (hV : IsCell V) (a) :
    e F U (e F V a) = e F (U ∩ V) a
  one (F : Frame S) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∈ U) : e F U 1 = 1
  one_zero (F : Frame S) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∉ U) : e F U 1 = 0
  mul (F : Frame S) {U V W : Set F.M} (hU : IsCell U) (hV : IsCell V)
      (hW : IsCell W) (h : U + V ⊆ W)
      {a b} (ha : e F U a = a) (hb : e F V b = b) :
    e F W (a*b) = a*b
  cross {F G : Frame S} {U : Set F.M} {V : Set G.M} (h : Tandem false F G U V)
      {a} (ha : e F U a = a) : e G V a = a

namespace Action

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (p : Action S K A) (F : Frame S) {U V : Set F.M}

lemma idempotent (h : IsCell U) (a) : p.e F U (p.e F U a) = p.e F U a := by
  rw [p.inter F h h, inter_self]

lemma disjoint_range (hU : IsCell U) (hV : IsCell V)
    (h : Disjoint U V) {a : A} (ha : p.e F V a = a) :
    p.e F U a = 0 := by
  rw [← ha, p.inter F hU hV, disjoint_iff_inter_eq_empty.mp h, p.empty]

lemma cross_eq {F G : Frame S} {U : Set F.M} {V : Set G.M}
    (h : Tandem true F G U V) (a) : p.e F U a = p.e G V a := by
  induction h with
  | univ => rw [p.univ, p.univ]
  | @cut U V h x y b hx hy e e' ih =>
    have h1 := (h.cut hx hy e e').oneSided
    have h2 := h.oneSided.cut hx.flip hy.flip (e' rfl) (by simp)
    have aux : p.e F (U ∩ half x b) a = p.e F (U ∩ half x b) (p.e F U a) := by
      rw [p.inter F hx.left hx.cell, inter_eq_left.mpr inter_subset_left]
    rw [aux, ih, ← p.cut G hy, map_add, p.cross h1.symm (p.idempotent G hy.left a)]
    have hd : Disjoint (U ∩ half x b) (U ∩ half (-x) (-b)) :=
      disjoint_left.mpr (by simp; exact fun _ _ h _ => h.le)
    rw [p.disjoint_range F hx.left hx.flip.left hd (p.cross h2.symm (p.idempotent G hy.flip.left a)), add_zero]

end Action
end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end

/- OAI_NumberTheory_RankCircuits_Spectrum_Model -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum

/-- A complete nonarchimedean normed model of the projection laws. -/
structure Model (S : Scene) (K : Type) [NormedField K] where
  A : Type*
  [normed : NormedCommRing A]
  [complete : CompleteSpace A]
  [ultra : IsUltrametricDist A]
  [algebra : NormedAlgebra K A]
  unit : ‖(1 : A)‖ ≤ 1
  power (a : A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n
  act : Action S K A
  contraction (F : Frame S) {U : Set F.M} (h : IsCell U) (a : A) :
    ‖act.e F U a‖ ≤ ‖a‖

instance {S : Scene} {K : Type} [NormedField K] (x : Model S K) : NormedCommRing x.A := x.normed
instance {S : Scene} {K : Type} [NormedField K] (x : Model S K) : CompleteSpace x.A := x.complete
instance {S : Scene} {K : Type} [NormedField K] (x : Model S K) : IsUltrametricDist x.A := x.ultra
instance {S : Scene} {K : Type} [NormedField K] (x : Model S K) : NormedAlgebra K x.A := x.algebra

/-- A word on alphabet α. -/
inductive Word (S : Scene) (K : Type) (α : Type)
| leaf (f : α → K)
| add : Word S K α → Word S K α → Word S K α
| mul : Word S K α → Word S K α → Word S K α
| cut (F : Frame S) (U : Set F.M) (h : IsCell U) : Word S K α → Word S K α

universe u

variable {S : Scene} {K α β γ : Type}
namespace Word

def map (x : α → β) : Word S K β → Word S K α
| .leaf f => .leaf (f ∘ x)
| .add v w => .add (v.map x) (w.map x)
| .mul v w => .mul (v.map x) (w.map x)
| .cut F U h w => .cut F U h (w.map x)

lemma map_map (x : α → β) (y : β → γ) (w : Word S K γ) :
    (w.map y).map x = w.map (y ∘ x) := by
  induction w <;> simp [map, *, Function.comp_assoc]

@[simp] lemma map_id (w : Word S K α) : w.map id = w := by
  induction w <;> simp [map, *]

/-- Leaf-wise condition. -/
def All (p : (α → K) → Prop) : Word S K α → Prop
| .leaf f => p f
| .add v w => v.All p ∧ w.All p
| .mul v w => v.All p ∧ w.All p
| .cut _ _ _ w => w.All p

lemma all_map (p) (x : α → β) (w : Word S K β) :
    (w.map x).All p ↔ w.All (fun f => p (f ∘ x)) := by
  induction w <;> simp [map, All, *]

lemma all_of_forall {p} (h : ∀ f, p f) (w : Word S K α) : w.All p := by
  induction w <;> simp [All, *]

end Word

variable [NormedField K]

/-- Realization of a symbol x : α, by idempotents in A. -/
structure Model.Symbol (M : Model S K) (α : Type) where
  val : (α → K) →ₐ[K] M.A
  bound (f) {c} (hc : 0 ≤ c) (hf : ∀ a, ‖f a‖ ≤ c) : ‖val f‖ ≤ c

namespace Model.Symbol
variable {M : Model S K} (x : M.Symbol α)

def eval (x : M.Symbol α) : Word S K α → M.A
| .leaf f => x.val f
| .add v w => x.eval v + x.eval w
| .mul v w => x.eval v * x.eval w
| .cut F U _ w => M.act.e F U (x.eval w)

def map (f : α → β) : M.Symbol β where
  val := x.val.comp (AlgHom.pi fun a => Pi.evalAlgHom _ _ (f a))
  bound g _ hc h := x.bound (g ∘ f) hc fun _ => h _

lemma val_map (f : α → β) (g) : (x.map f).val g = x.val (g ∘ f) := rfl

lemma eval_map (f : α → β) (w) : (x.map f).eval w = x.eval (w.map f) := by
  induction w <;> simp only [eval, *, Word.map, val_map]

end Model.Symbol

/-- A realizable word norm profile, the interface between physical
and algebraic tests. Models in `Type u`. -/
def Realizable (N : Word S K α → ℝ) : Prop :=
  ∃ (M : Model.{u} S K) (x : M.Symbol α), ∀ w, ‖x.eval w‖ = N w

lemma Realizable.map {N : Word S K α → ℝ} (h : Realizable.{u} N) (f : α → β) :
    Realizable.{u} (N ∘ Word.map f) := by
  obtain ⟨M,x,h⟩ := h
  exact ⟨M,x.map f,fun w => by rw [Model.Symbol.eval_map, h, Function.comp_apply]⟩

/-- Word compactness property used for taking outer limits. -/
def ModelCompact (S : Scene) (K : Type) [NormedField K] : Prop :=
  ∀ (α : Type) [Finite α],
    IsCompact {N : Word S K α → ℝ | Realizable.{1} N}

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end

/- OAI_NumberTheory_RankCircuits_WAction -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes}

instance (M : Model S (Cp p)) : WBase M.A where
  one_le := M.unit
  norm_pow x n h := M.power x n (Nat.pos_of_ne_zero h)

lemma Action.pow_support {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (e : Action S K A) (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x} (hx : e.e F U x = x) (n : ℕ) (hn : n ≠ 0) :
    e.e F ((n : ℝ) • U) (x ^ n) = x ^ n := by
  replace hn : 1 ≤ n := Nat.pos_of_ne_zero hn
  induction n, hn using Nat.le_induction with
  | base => simpa using hx
  | succ n hn ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply e.mul F (h.smul hn') h (h.smul (by positivity)) _ ih hx
    rw [h.convex.add_smul hn'.le zero_le_one, one_smul]

namespace Model

variable (M : Model S (Cp p))

lemma scale_pos (p : Nat.Primes) (j : ℤ) : 0 < (p.val : ℝ)^j :=
  zpow_pos (by exact_mod_cast p.property.pos) _

private def seqAct : Action S (Cp p) (ℤ → M.A) where
  e F U :=
    { toFun := fun x j => M.act.e F (((p.val : ℝ)^j) • U) (x j)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  univ F x := by ext j; simp [smul_set_univ₀ (scale_pos p j).ne', M.act.univ]
  empty F x := by ext j; simp [M.act.empty]
  cut F _ _ _ h x := by
    ext j
    have t := scale_pos p j
    simpa [smul_set_inter₀ t.ne', half_smul _ _ t] using M.act.cut F (h.smul t) (x j)
  inter F _ _ h g x := by
    ext j
    have t := scale_pos p j
    simpa [smul_set_inter₀ t.ne'] using M.act.inter F (h.smul t) (g.smul t) (x j)
  one F _ h h₀ := by
    ext j
    have t := scale_pos p j
    apply M.act.one F (h.smul t)
    rwa [zero_mem_smul_set_iff t.ne']
  one_zero F _ h h₀ := by
    ext j
    have t := scale_pos p j
    apply M.act.one_zero F (h.smul t)
    rwa [zero_mem_smul_set_iff t.ne']
  mul F _ _ _ h₁ h₂ h₃ h a b ha hb := by
    ext j
    have t := scale_pos p j
    apply M.act.mul F (h₁.smul t) (h₂.smul t) (h₃.smul t)
      _ (congrFun ha j) (congrFun hb j)
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x+y,h ⟨_,hx,_,hy,rfl⟩,smul_add _ _ _⟩
  cross h _ ha := by
    ext j
    exact M.act.cross (h.smul (scale_pos p j)) (congrFun ha j)


open W

private lemma delta_support (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x} (hx : M.seqAct.e F U x = x) :
    M.seqAct.e F U (delta p x) = delta p x := by
  rw [delta, map_smul, map_sub, hx]
  congr 2
  ext j
  have t := scale_pos p (j + -1)
  have g := M.act.pow_support F (h.smul t)
    (show M.act.e F _ (x (j + -1)) = _ from congrFun hx (j + -1)) p.val p.property.ne_zero
  have pp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have eq : (p.val : ℝ) * (p.val : ℝ)^(j + -1) = (p.val : ℝ)^j := by
    rw [mul_comm, ← zpow_add_one₀ pp]
    simp
  rw [smul_smul, eq] at g
  exact g

private lemma seq_valid (F : Frame S) {n} {U : Set F.M} (h : IsCell U)
    {x} (hx : Valid p n x) : Valid p n (M.seqAct.e F U x) := by
  induction n generalizing U x with
  | zero => simp [Valid]
  | succ n ih =>
    have old : Valid p n x := fun i hi => hx i (Nat.lt_succ_of_lt hi)
    induction h with
    | univ => rwa [M.seqAct.univ]
    | empty =>
      rw [M.seqAct.empty]
      exact (mem_finiteRing p).mp (finiteRing p _).zero_mem
    | @cut U h u b hu hb cutIH =>
      have H : IsCut U u b := ⟨h,hu,hb⟩
      rw [valid_succ]
      refine ⟨fun j => (M.contraction F (H.left.smul (scale_pos p j)) (x j)).trans
        (((valid_succ p).mp hx).1 j), ?_⟩
      let y := M.seqAct.e F (U ∩ half u b) x
      let z := M.seqAct.e F (U ∩ half (-u) (-b)) x
      have hv : Valid p n (delta p (y + z)) := by
        rw [show y + z = M.seqAct.e F U x from M.seqAct.cut F H x]
        exact ((valid_succ p).mp cutIH).2
      let R : Subring (ℤ → M.A) := finiteRing p n
      have hy : y ∈ R := (mem_finiteRing p).mpr (ih H.left old)
      have hz : z ∈ R := (mem_finiteRing p).mpr (ih H.flip.left old)
      have v : Valid p n (delta p y + delta p z) := by
        rw [← mem_finiteRing]
        rw [← mem_finiteRing, delta_add] at hv
        have c {x y} (h : x - y ∈ R) (h' : y ∈ R) : x ∈ R := by
          simpa using R.add_mem h h'
        exact c hv <| (mem_finiteRing p).mpr <| Valid.shift p _ <| (mem_finiteRing p).mp <|
          R.sum_mem fun _ _ => R.mul_mem (R.mul_mem (R.pow_mem hy _) (R.pow_mem hz _))
            (natCast_mem _ _)
      have dy := M.delta_support F H.left (M.seqAct.idempotent F H.left x)
      have dz := M.delta_support F H.flip.left (M.seqAct.idempotent F H.flip.left x)
      have disj : Disjoint (U ∩ half u b) (U ∩ half (-u) (-b)) :=
        disjoint_left.mpr (by simp; exact fun _ _ ht _ => ht.le)
      have g := ih H.left v
      rw [map_add, dy, M.seqAct.disjoint_range F H.left H.flip.left disj dz, add_zero] at g
      exact g

instance instWA : Algebra (Ainf p) (W p M.A) := (scalar M.A).toAlgebra

lemma algebraMap_apply (r : Ainf p) : algebraMap (Ainf p) (W p M.A) r = scalar M.A r := rfl

open Classical in
private def lift (F : Frame S) (U : Set F.M) :
    W p M.A →ₗ[Ainf p] W p M.A :=
  if h : IsCell U then
  { toFun := fun x => W.mk _ fun n => M.seq_valid F h (valid x n)
    map_add' := by intros; apply seq_inj; simp
    map_smul' := by
      intro r x
      apply seq_inj
      simp only [RingHom.id_apply, Algebra.smul_def, M.algebraMap_apply, seq_mk, map_mul]
      ext j
      change M.act.e F _ (seq (scalar M.A r) j * seq x j) = seq (scalar M.A r) j * _
      rw [← ghost_eq,ghost_scalar, ← Algebra.smul_def, ← Algebra.smul_def]
      exact map_smul _ _ _ }
  else 0

private lemma seq_lift (F : Frame S) {U : Set F.M} (h : IsCell U) (x) :
    seq (M.lift F U x) = M.seqAct.e F U (seq x) := by
  simp [lift,h]

/-- Lifted action. -/
def wact : Action S (Ainf p) (W p M.A) where
  e := M.lift
  univ F x := seq_inj (by rw [M.seq_lift F .univ, M.seqAct.univ])
  empty F x := seq_inj (by rw [M.seq_lift F .empty, M.seqAct.empty, map_zero])
  cut F _ _ _ h x := seq_inj (by
    rw [map_add,M.seq_lift F h.left,M.seq_lift F h.flip.left,M.seq_lift F h.cell]
    exact M.seqAct.cut F h _)

  inter F _ _ h g x := seq_inj (by
    rw [M.seq_lift F h,M.seq_lift F g,M.seq_lift F (h.inter g),M.seqAct.inter F h g])
  one F _ h g := seq_inj (by rw [M.seq_lift F h,map_one,M.seqAct.one F h g])
  one_zero F _ h g := seq_inj (by rw [M.seq_lift F h,map_one,map_zero,M.seqAct.one_zero F h g])
  mul F _ _ _ h₁ h₂ h₃ h a b ha hb := seq_inj (by
    rw [M.seq_lift F h₃,map_mul]
    apply M.seqAct.mul F h₁ h₂ h₃ h
    · rw [← M.seq_lift F h₁,ha]
    · rw [← M.seq_lift F h₂,hb])
  cross h _ hx := seq_inj (by
    rw [M.seq_lift _ h.symm.cell]
    apply M.seqAct.cross h
    rw [← M.seq_lift _ h.cell,hx])

lemma ghost_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (j : ℤ) :
    ghost j (M.wact.e F U x) = M.act.e F (((p.val : ℝ)^j) • U) (ghost j x) := by
  rw [ghost_eq,ghost_eq]
  exact congrFun (M.seq_lift F h x) j


lemma D_support (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x : W p M.A} (hx : M.wact.e F U x = x) :
    M.wact.e F U (D x) = D x := by
  change M.lift F U x = x at hx
  apply seq_inj
  change seq (M.lift _ _ _) = _
  rw [M.seq_lift F h,seq_D]
  apply M.delta_support F h
  rw [← M.seq_lift F h,hx]

lemma phi_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (i : ℤ) :
    phi i (M.wact.e F U x) = M.wact.e F (((p.val : ℝ)^i) • U) (phi i x) := by
  apply W.ext
  intro j
  rw [ghost_phi,M.ghost_e F h,M.ghost_e F (h.smul (scale_pos p i)),ghost_phi,
    smul_smul,zpow_add₀ (by exact_mod_cast p.property.ne_zero)]

namespace Symbol

variable {M} {α β : Type} (x : M.Symbol α)

def wval : (α → Ainf p) →ₐ[Ainf p] W p M.A where
  __ := W.eval x.val.toRingHom (fun _ h => x.bound _ zero_le_one h)
  commutes' r := by
    apply W.ext
    intro i
    change ghost i (W.eval _ _ _) = _
    rw [ghost_eval,algebraMap_apply,ghost_scalar]
    exact x.val.commutes (ghost i r)

lemma ghost_wval (f) (j : ℤ) :
    ghost j (x.wval f) = x.val (fun a => ghost j (f a)) := by
  simp [wval]

lemma wval_map (f : α → β) (g) :
    (x.map f).wval g = x.wval (g ∘ f) := by
  apply W.ext
  intro i
  rw [ghost_wval,ghost_wval,val_map]
  rfl


lemma phi_wval (f) (i : ℤ) :
    phi i (x.wval f) = x.wval (fun a => phi i (f a)) := by
  apply W.ext
  intro j
  rw [ghost_phi,ghost_wval,ghost_wval]
  simp

end Symbol
end Model

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end

/- OAI_NumberTheory_RankCircuits_Config_Syntax -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField

/-- Open positive band. -/
structure Band where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

theorem Band.ext {x y : Band}
    (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

theorem Band.pos' (b : Band) : 0 < b.b := b.pos.trans b.lt

/-- Installation slope per sensor. -/
def Band.rate (b : Band) : ℝ := Real.log ((b.a+b.b)^2 / (4*b.a*b.b))

variable {S : Scene} {K α β γ : Type} [Field K]

/-- A reading placed at a site. We retain only its partition. -/
structure Record (S : Scene) (α : Type) where
  site : S.Site
  eqv : Setoid α

theorem Record.ext {x y : Record S α}
    (h1 : x.site = y.site) (h2 : x.eqv = y.eqv) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

/-- An algebraic-integer sensor centered on the core.
Convention: endpoints center ± size, slopes a (right / plus), b (left / minus). -/
structure Sensor (K α : Type) [Field K] where
  band : Band
  read : α → 𝓞 K
  center : ℝ
  size : ℝ

theorem Sensor.ext {x y : Sensor K α}
    (h1 : x.band = y.band) (h2 : x.read = y.read) (h3 : x.center = y.center) (h4 : x.size = y.size) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

def Sensor.plus (x : Sensor K α) := x.center + x.size
def Sensor.minus (x : Sensor K α) := x.center - x.size

/-- Configuration. -/
structure Config (S : Scene) (K α : Type) [Field K] where
  records : Multiset (Record S α)
  sensors : Multiset (Sensor K α)

theorem Config.ext {x y : Config S K α}
    (h1 : x.records = y.records) (h2 : x.sensors = y.sensors) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

namespace Config

instance : Zero (Config S K α) := ⟨⟨0,0⟩⟩
instance : Add (Config S K α) :=
  ⟨fun x y => ⟨x.records+y.records, x.sensors+y.sensors⟩⟩

@[simp] theorem records_zero : (0 : Config S K α).records = 0 := rfl
@[simp] theorem sensors_zero : (0 : Config S K α).sensors = 0 := rfl
@[simp] theorem records_add (x y : Config S K α) :
    (x+y).records = x.records + y.records := rfl
@[simp] theorem sensors_add (x y : Config S K α) :
    (x+y).sensors = x.sensors + y.sensors := rfl

instance : AddCommMonoid (Config S K α) := {
  zero_add _ := by apply Config.ext <;> simp
  , add_zero _ := by apply Config.ext <;> simp
  , add_assoc _ _ _ := by apply Config.ext <;> simp [add_assoc]
  , add_comm _ _ := by apply Config.ext <;> simp [add_comm]
  nsmul := nsmulRec
}

/-- Records alone separate labels. -/
def Sep (x : Config S K α) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.eqv.r a b) → a = b

def Good (x : Config S K α) : Prop :=
  ∀ z ∈ x.sensors, 0 ≤ z.size

structure Valid (x : Config S K α) : Prop where
  sep : x.Sep
  good : x.Good

/-- Records at the site determine this reading. -/
def Holds (x : Config S K α) (p : S.Site) {B : Type*} (f : α → B) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.site = p → r.eqv.r a b) → f a = f b

def record (p : S.Site) {B : Type*} (f : α → B) : Config S K α :=
  ⟨{⟨p,Setoid.ker f⟩},0⟩

def sensor (z : Sensor K α) : Config S K α :=
  ⟨0,{z}⟩

/-- Same as sensor. -/
abbrev mask (b : Band) (f : α → 𝓞 K) (c s : ℝ) : Config S K α :=
  sensor ⟨b,f,c,s⟩

/-- Transform records and sensors. -/
def map (r : Record S α → Record S β) (z : Sensor K α → Sensor K β) :
    Config S K α →+ Config S K β where
  toFun x := ⟨x.records.map r, x.sensors.map z⟩
  map_zero' := by simp; rfl
  map_add' _ _ := by apply Config.ext <;> simp

/-- Pullback along label map. -/
def pull (f : α → β) : Config S K β →+ Config S K α :=
  map (fun r => ⟨r.site,r.eqv.comap f⟩)
    (fun z => ⟨z.band,z.read ∘ f,z.center,z.size⟩)

/-- Independent product. -/
def prod (x : Config S K α) (y : Config S K β) : Config S K (α × β) :=
  pull Prod.fst x + pull Prod.snd y

def shift (c : ℝ) : Config S K α →+ Config S K α :=
  map (fun r => {r with site := Scene.shift c r.site})
    (fun z => {z with center := z.center + c})

def scale (t : ℝ) : Config S K α →+ Config S K α :=
  map (fun r => {r with site := t • r.site})
    (fun z => {z with center := t * z.center, size := t * z.size})


/-- Interpolation of configurations. Same payload readings; record
locations nominal apartment interpolation; centers and sizes affine. -/
inductive Mix (t : ℝ) : Config S K α → Config S K α → Config S K α → Prop where
  | refl (x) : Mix t x x x
  | add {x y z x' y' z'} : Mix t x y z → Mix t x' y' z' →
      Mix t (x+x') (y+y') (z+z')
  | record {p q m} {B : Type} (f : α → B) : Scene.Mix t p q m →
      Mix t (Config.record p f) (Config.record q f) (Config.record m f)
  | mask {b f c s c' s'} :
      Mix t (Config.mask b f c s) (Config.mask b f c' s')
        (Config.mask b f ((1-t)*c+t*c') ((1-t)*s+t*s'))

end Config

end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_Config_Basic -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Config

open NumberField

variable {S : Scene} {K α β γ : Type} [Field K]
variable {x y : Config S K α} {B C : Type*} {f : α → B} {p : S.Site}
variable {I : Type*}

@[simp] theorem records_record :
    (record (K := K) p f).records = {⟨p, Setoid.ker f⟩} := rfl
@[simp] theorem sensors_record : (record (K := K) p f).sensors = 0 := rfl
@[simp] theorem records_sensor (z : Sensor K α) : (sensor (S := S) z).records = 0 := rfl
@[simp] theorem sensors_sensor (z : Sensor K α) : (sensor (S := S) z).sensors = {z} := rfl

@[simp] theorem records_map (r z) :
    (map (β := β) r z x).records = x.records.map r := rfl
@[simp] theorem sensors_map (r z) :
    (map (β := β) r z x).sensors = x.sensors.map z := rfl

@[simp] theorem records_sum (s : Finset I) (w : I → Config S K α) :
    (∑ i ∈ s, w i).records = ∑ i ∈ s, (w i).records :=
  map_sum (⟨⟨records,rfl⟩,fun _ _ => rfl⟩ : Config S K α →+ _) _ _

@[simp] theorem sensors_sum (s : Finset I) (w : I → Config S K α) :
    (∑ i ∈ s, w i).sensors = ∑ i ∈ s, (w i).sensors :=
  map_sum (⟨⟨sensors,rfl⟩,fun _ _ => rfl⟩ : Config S K α →+ _) _ _

theorem record_congr (g : α → C) (h : ∀ a b, f a = f b ↔ g a = g b) :
    record (K := K) p f = record p g := by
  simpa [record] using (Setoid.ext h : Setoid.ker f = Setoid.ker g)

theorem induction_on {P : Config S K α → Prop}
    (x : Config S K α) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (record : ∀ p {B : Type} (f : α → B), P (record p f))
    (mask : ∀ b f c s, P (mask b f c s)) : P x := by
  obtain ⟨rs,ss⟩ := x
  induction rs using Multiset.induction_on with
  | empty =>
    induction ss using Multiset.induction_on with
    | empty => exact zero
    | cons z ss ih =>
      convert add _ _ (mask z.band z.read z.center z.size) ih using 2
      all_goals simp [Config.mask]
  | cons r rs ih =>
    convert add _ _ (record r.site (Quotient.mk r.eqv)) ih using 2
    all_goals simp


@[simp] theorem good_zero : (0 : Config S K α).Good := by simp [Good]

@[simp] theorem good_add : (x+y).Good ↔ x.Good ∧ y.Good := by
  simp [Good, or_imp, forall_and]

theorem Good.add (hx : x.Good) (hy : y.Good) : (x+y).Good :=
  good_add.mpr ⟨hx,hy⟩

@[simp] theorem good_record : (record (K := K) p f).Good := by simp [Good]

@[simp] theorem good_sensor {z : Sensor K α} :
    (sensor (S := S) z).Good ↔ 0 ≤ z.size := by simp [Good]

@[simp] theorem good_mask {b} {f : α → 𝓞 K} {c s} :
    (mask (S := S) b f c s).Good ↔ 0 ≤ s := good_sensor

@[simp] theorem good_sum (s : Finset I) (w : I → Config S K α) :
    (∑ i ∈ s, w i).Good ↔ ∀ i ∈ s, (w i).Good := by
  classical
  induction s using Finset.induction_on <;> simp [*]

/-- All records agree. -/
def Same (x : Config S K α) (a b : α) : Prop :=
  ∀ r ∈ x.records, r.eqv.r a b

variable {a b : α}

@[simp] theorem same_add : (x+y).Same a b ↔ x.Same a b ∧ y.Same a b := by
  simp [Same, or_imp, forall_and]

@[simp] theorem same_record : (record (K := K) p f).Same a b ↔ f a = f b := by
  simp [Same]

@[simp] theorem same_sensor {z : Sensor K α} :
    (sensor (S := S) z).Same a b := by simp [Same]

theorem sep_iff : x.Sep ↔ ∀ a b, x.Same a b → a = b := .rfl

theorem Sep.add (hx : x.Sep) : (x+y).Sep :=
  fun _ _ h => hx (same_add.mp h).1

theorem valid_zero [Subsingleton α] : (0 : Config S K α).Valid :=
  ⟨fun _ _ _ => Subsingleton.elim .., good_zero⟩

theorem Valid.add (hx : x.Valid) (hy : y.Good) : (x+y).Valid :=
  ⟨hx.sep.add,hx.good.add hy⟩

theorem Valid.record (hx : x.Valid) : (x + record p f).Valid :=
  hx.add good_record

@[simp] theorem valid_record_iff :
    (record (K := K) p f).Valid ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    exact h.sep (same_record.mpr hab)
  · exact fun h => ⟨fun _ _ hab => h (same_record.mp hab), good_record⟩

theorem valid_id : (record (K := K) p (@id α)).Valid :=
  valid_record_iff.mpr Function.injective_id


theorem valid_iff : x.Valid ↔ x.Sep ∧ x.Good :=
  ⟨fun h => ⟨h.sep,h.good⟩,fun h => ⟨h.1,h.2⟩⟩

theorem valid_move_record (q : S.Site) :
    (x + record p f).Valid ↔ (x + record q f).Valid := by
  simp [valid_iff, sep_iff]

@[simp] theorem holds_record : (record (K := K) p f).Holds p f :=
  fun _ _ h => h ⟨p, Setoid.ker f⟩ (by simp) rfl

theorem Holds.mono (h : x.Holds p f) {g : α → C}
    (hg : ∀ ⦃a b⦄, f a = f b → g a = g b) : x.Holds p g :=
  fun _ _ hab => hg (h hab)

theorem Holds.comp (h : x.Holds p f) (g : B → C) : x.Holds p (g ∘ f) :=
  h.mono fun _ _ => congrArg g

theorem Holds.add (h : x.Holds p f) : (x+y).Holds p f :=
  fun _ _ hab => h fun r hr => hab r (by simp [hr])

theorem Holds.add_left (h : y.Holds p f) : (x+y).Holds p f := add_comm y x ▸ h.add

theorem holds_sum {s : Finset I} {w : I → Config S K α} {i : I} (hi : i ∈ s)
    (h : (w i).Holds p f) : (∑ j ∈ s, w j).Holds p f :=
  fun _ _ hab => h fun r hr => hab r (by rw [records_sum]; exact Multiset.mem_sum.mpr ⟨_,hi,hr⟩)


section pull

@[simp] theorem pull_record (g : β → α) :
    pull g (record (K := K) p f) = record p (f ∘ g) := by
  apply Config.ext <;> simp [pull]
  rfl

@[simp] theorem pull_mask (g : β → α) (b : Band) (f : α → 𝓞 K) (c s) :
    pull g (mask (S := S) b f c s) = mask b (f ∘ g) c s := by
  apply Config.ext <;> simp [pull, mask]

@[simp] theorem pull_id : pull id x = x := by
  induction x using Config.induction_on <;> simp [*]

theorem pull_pull (g : β → α) (h : γ → β) : pull h (pull g x) = pull (g ∘ h) x := by
  induction x using Config.induction_on <;> simp [*, Function.comp_assoc]

@[simp] theorem good_pull (g : β → α) : (pull g x).Good ↔ x.Good := by
  simp [Good, pull]

@[simp] theorem same_pull (g : β → α) {a b : β} :
    (pull g x).Same a b ↔ x.Same (g a) (g b) := by
  simp [Same, pull]
  rfl

theorem Valid.pull (hx : x.Valid) {g : β → α} (hg : Function.Injective g) :
    (pull g x).Valid :=
  ⟨fun _ _ hab => hg (hx.sep ((same_pull g).mp hab)), (good_pull g).mpr hx.good⟩


theorem Holds.pull (h : x.Holds p f) (g : β → α) :
    (pull g x).Holds p (f ∘ g) :=
  fun _ _ hab => h fun r hr => hab ⟨_, r.eqv.comap g⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩)

theorem Valid.prod {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    (x.prod y).Valid := by
  simp [Config.prod, valid_iff, sep_iff, hx.good, hy.good]
  exact fun _ _ _ _ h1 h2 => ⟨hx.sep h1, hy.sep h2⟩

end pull

@[simp] theorem shift_record (d : ℝ) :
    shift d (record (K := K) p f) = record (Scene.shift d p) f := by
  apply Config.ext <;> simp [shift]

@[simp] theorem shift_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    shift d (mask (S := S) b f c s) = mask b f (c+d) s := by
  apply Config.ext <;> simp [shift, mask]

@[simp] theorem scale_record (d : ℝ) :
    scale d (record (K := K) p f) = record (d • p) f := by
  apply Config.ext <;> simp [scale]

@[simp] theorem scale_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    scale d (mask (S := S) b f c s) = mask b f (d*c) (d*s) := by
  apply Config.ext <;> simp [scale, mask]


@[simp] theorem shift_zero : shift 0 x = x := by
  induction x using Config.induction_on <;> simp [*]

@[simp] theorem scale_one : scale 1 x = x := by
  induction x using Config.induction_on <;> simp [*]

theorem shift_shift (a b) : shift b (shift a x) = shift (a+b) x := by
  induction x using Config.induction_on <;> simp [*,Scene.shift_shift,add_assoc]

theorem scale_scale {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scale a (scale b x) = scale (a*b) x := by
  induction x using Config.induction_on <;> simp [*,Scene.mul_smul_site ha hb,mul_assoc]

theorem scale_shift (a b) : scale a (shift b x) = shift (a*b) (scale a x) := by
  induction x using Config.induction_on <;> simp [*,Scene.smul_shift,mul_add]

theorem pull_shift (g : β → α) (d) : pull g (shift d x) = shift d (pull g x) := by
  induction x using Config.induction_on <;> simp [*]

theorem pull_scale (g : β → α) (d) : pull g (scale d x) = scale d (pull g x) := by
  induction x using Config.induction_on <;> simp [*]


@[simp] theorem same_shift (d) : (shift d x).Same a b ↔ x.Same a b := by
  simp [Same, shift]

@[simp] theorem same_scale (d) : (scale d x).Same a b ↔ x.Same a b := by
  simp [Same, scale]

@[simp] theorem good_shift (d) : (shift d x).Good ↔ x.Good := by simp [Good,shift]

theorem Good.scale (hx : x.Good) {d} (hd : 0 ≤ d) : (scale d x).Good := by
  simp [Good,Config.scale]
  exact fun z hz => mul_nonneg hd (hx _ hz)

@[simp] theorem valid_shift (d) : (shift d x).Valid ↔ x.Valid := by
  simp [valid_iff, sep_iff]

theorem Valid.scale (hx : x.Valid) {d} (hd : 0 ≤ d) : (scale d x).Valid :=
  ⟨fun _ _ hab => hx.sep ((same_scale d).mp hab), hx.good.scale hd⟩

theorem Holds.shift (h : x.Holds p f) (d) : (shift d x).Holds (Scene.shift d p) f :=
  fun _ _ hab => h fun r hr he =>
    hab ⟨Scene.shift d r.site, r.eqv⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩) (congrArg (Scene.shift d) he)

theorem Holds.scale (h : x.Holds p f) (d) : (scale d x).Holds (d • p) f :=
  fun _ _ hab => h fun r hr he =>
    hab ⟨d • r.site,r.eqv⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩) (congrArg (d • ·) he)


variable {t : ℝ} {z : Config S K α}

theorem Mix.sum {s : Finset I} {x y z : I → Config S K α}
    (h : ∀ i ∈ s, Mix t (x i) (y i) (z i)) :
    Mix t (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mix.refl _
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem Mix.pull (h : Mix t x y z) (g : β → α) :
    Mix t (pull g x) (pull g y) (pull g z) := by
  induction h with
  | refl => exact refl _
  | add _ _ hx hy => simpa using add hx hy
  | record f h => simp only [pull_record]; exact record _ h
  | mask => simp only [pull_mask]; exact mask

theorem Mix.same (h : Mix t x y z) :
    (x.Same a b ↔ y.Same a b) ∧ (x.Same a b ↔ z.Same a b) := by
  induction h with
  | add _ _ hx hy =>
    simp only [same_add]
    exact ⟨and_congr hx.1 hy.1, and_congr hx.2 hy.2⟩
  | _ => simp [Config.mask]

theorem Mix.good (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Good) (hy : y.Good) : z.Good := by
  induction h with
  | refl => exact hx
  | record => simp
  | mask =>
    simp only [good_mask] at *
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  | add _ _ ix iy =>
    rw [good_add] at hx hy ⊢
    exact ⟨ix hx.1 hy.1, iy hx.2 hy.2⟩

theorem Mix.valid (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Valid) (hy : y.Valid) : z.Valid :=
  ⟨fun _ _ hab => hx.sep (h.same.2.mpr hab), h.good ht hx.good hy.good⟩

end OAI.NumberTheory.RankCircuits.Config
end
end
end

/- OAI_NumberTheory_RankCircuits_Config_Cost -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Config

open NumberField

/-- Which cost. -/
inductive Flavor (K : Type) [Field K] where
  | cold
  | fin (v : FinPlace K)
  | arch (σ : Arch K)

variable {K : Type} [Field K]

/-- Nonarchimedean (cold or finite). -/
inductive Flavor.NA : Flavor K → Prop where
  | cold : NA .cold
  | fin {v} : NA (.fin v)

/-- A bound for arch excesses, additive in sensors.
`fee` depends only on band and read function. -/
structure Fees (K : Type) [Field K] where
  fee {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : 0 ≤ fee b x

def Fees.total {S : Scene} {α : Type} [Finite α] [Nonempty α] (f : Fees K)
    (x : Config S K α) : ℝ :=
  (x.sensors.map (fun z => f.fee z.band z.read)).sum

/-- Exponential-law expectation with rate a. -/
def expAvg (a : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), a * Real.exp (-a*x) * g x


open Filter

section Cluster
variable {α B I : Type} [Fintype I]

/-- Sensor cluster (and behind record at −s). -/
def cluster (S : Scene) (b : I → Band) (z : I → α → 𝓞 K) (s : ℝ) : Config S K α :=
  record 0 id + record (S.core (-s)) id + ∑ i, mask (b i) (z i) 0 s

def Gauge (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ici 0) ∧ ∃ C : ℝ, ∀ x ≥ 0, |g x| ≤ C*(1+x)

/-- Arch cluster certificate. -/
structure Cert (b : I → Band) (z : I → α → 𝓞 K)
    (u : α → B) (σ : Arch K) (d : ℝ) where
  reach : ℝ
  theta : ℝ
  g : I → ℝ → ℝ
  h : I → ℝ → ℝ
  gauge_g (i) : Gauge (g i)
  gauge_h (i) : Gauge (h i)
  factor (M : ℝ) (ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (C : I → α → ℕ → ℕ → ℂ)
      (L : I → B → ℕ → ℕ → ℂ) (R : I → α → ℕ → ℕ → ℂ),
      (∀ i x (j k : ℕ),
        (j.choose k : ℂ) * σ (z i x) ^ (j - k) =
        ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
          C i x p q * L i (u x) j p * R i x k q) ∧

      (∀ x (p q : I → ℕ), (∀ i, p i ≤ M*t) → (∀ i, q i ≤ M*t) →
        ‖∏ i, C i x (p i) (q i)‖ ≤ Real.exp (t*(theta + ε))) ∧
      (∀ i x (j p : ℕ), p ≤ j → j ≤ M*t →
        ‖L i (u x) j p‖ ≤ Real.exp (d*(b i).a*(j-p) + t*(g i (j/t) + ε))) ∧
      (∀ i x (k q : ℕ), q ≤ k → k ≤ M*t →
        ‖R i x k q‖ ≤ Real.exp (reach*(k-q) + t*(h i (k/t) + ε)))

def Cert.bound {b : I → Band} {z : I → α → 𝓞 K} {u : α → B}
    {σ : Arch K} {d : ℝ} (c : Cert b z u σ d) : ℝ :=
  c.theta + ∑ i, (expAvg (b i).a (c.g i) + expAvg (b i).b (c.h i))

end Cluster

/-- Log cardinality of readings. -/
def rangeLog {α : Type} {B : Type*} (f : α → B) : ℝ := Real.log (Nat.card (Set.range f))

/-- Configuration costs. -/
structure Costs (S : Scene) (K : Type) [Field K] [NumberField K] where
  cost {α : Type} [Finite α] [Nonempty α] (v : Flavor K) (x : Config S K α) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid) :
    0 ≤ cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config S K α} {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    cost v (x.prod y) = cost v x + cost v y
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config S K α} (hx : x.Valid) (e : β ≃ α) :
    cost v (Config.pull e x) = cost v x
  mono {α : Type} [Finite α] [Nonempty α] (v) {x y : Config S K α}
    (hx : x.Valid) (hy : y.Good) :
    cost v x ≤ cost v (x + y)
  free {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid)
    {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    cost v (x + record p f) = cost v x

  shift {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid) (c : ℝ) :
    cost v (Config.shift c x) = cost v x
  convex {α : Type} [Finite α] [Nonempty α] (v) {x y z : Config S K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    cost v z ≤ (1-t)*cost v x + t*cost v y
  move {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α}
    {p q : S.Site} {d} (h : Scene.Step p q d) {B : Type} {f : α → B}
    (hx : (x + record p f).Valid) :
    cost v (x + record q f) ≤ cost v (x + record p f) + d * rangeLog f
  diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v) (α : Type) [Finite α] [Nonempty α] (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α)
  pair (v) (α : Type) [Finite α] [Nonempty α] {p q : S.Site} {d} (h : Scene.Step p q d) :
    cost v (record p (@id α) + record q id) = d * Real.log (Nat.card α)

  copy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} [Finite α] [Nonempty α]
    {v : Flavor K} (hv : v.NA) {x : Config S K α} (hx : x.Valid) (a : S.Apt E)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    cost v (x + ∑ p ∈ r, record (a.site p) f)
      ≤ cost v x + (gwidth r - gwidth s) * rangeLog f
  held_sensor {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config S K α} (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) :
    cost v (x + sensor z) = cost v x
  mask_zero {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config S K α} (hx : x.Valid) (b f c) :
    cost v (x + mask b f c 0) = cost v (x + record (S.core c) f)
  scale {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    {t : ℝ} (ht : 0 ≤ t) : cost .cold (Config.scale t x) = t * cost .cold x
  arch_held {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    {z : Sensor K α} (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read)
    {σ : Arch K} {β : ℝ} (hβ : 1 ≤ β)
    (hb : ∀ i, β + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    cost (.arch σ) (x + sensor z) ≤ cost (.arch σ) x + 100 * Real.exp (-β) / z.band.a
  fees : Fees K
  fin_le {α : Type} [Finite α] [Nonempty α] {x : Config S K α}
    (hx : x.Valid) (v : FinPlace K) : cost (.fin v) x ≤ cost .cold x
  arch_le {α : Type} [Finite α] [Nonempty α] {x : Config S K α}
    (hx : x.Valid) (σ : Arch K) : cost (.arch σ) x ≤ cost .cold x + fees.total x
  pf {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (cost .cold x - cost (.fin v) x) ≤ ∑ σ, (cost (.arch σ) x - cost .cold x)
  cert {α B I : Type} [Finite α] [Nonempty α] [Fintype I]
    {b : I → Band} {z : I → α → 𝓞 K} {u : α → B} {σ : Arch K} {d : ℝ}
    (hd : 0 < d) (c : Cert b z u σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      cost (.arch σ) (cluster S b z s + record (S.core d) u)
        ≤ s * (Real.log (Nat.card α) + ∑ i, (b i).rate) + d * rangeLog u + c.bound + ε

end OAI.NumberTheory.RankCircuits.Config
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Push -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Config Filter
open scoped Topology NumberField

variable {S : Scene} {K α β : Type} [Field K]
variable {x y z : Config S K α} {s t : ℝ}

lemma mix_site_shift {p q r : S.Site} (h : Scene.Mix t p q r) (a b : ℝ) :
    Scene.Mix t (Scene.shift a p) (Scene.shift b q) (Scene.shift ((1-t)*a+t*b) r) := by
  cases h with
  | apt A p q =>
    simp only [← Scene.Apt.site_shift]
    rw [show ((1-t) • p + t • q) + ((1-t)*a+t*b) • Scene.up _ =
      (1-t) • (p+a • Scene.up _) + t • (q+b • Scene.up _) by module]
    exact .apt ..

lemma mix_shift_same (x : Config S K α) (t a b : ℝ) :
    Mix t (shift a x) (shift b x) (shift ((1-t)*a+t*b) x) := by
  induction x using Config.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [shift_record]
    exact .record _ (mix_site_shift (.refl ..) a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2 <;> ring

lemma mix_shift (h : Mix t x y z) (a b : ℝ) :
    Mix t (shift a x) (shift b y) (shift ((1-t)*a+t*b) z) := by
  induction h with
  | refl x => exact mix_shift_same ..
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record _ h =>
    simp only [shift_record]
    exact .record _ (mix_site_shift h a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2
    ring

lemma mix_scale (x : Config S K α) (ht : t ∈ Set.Icc 0 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Mix t (scale a x) (scale b x) (scale ((1-t)*a+t*b) x) := by
  induction x using Config.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [scale_record]
    apply Mix.record
    obtain ⟨A,q,rfl⟩ := Scene.exists_site p
    rw [← A.site_smul ha, ← A.site_smul hb,
      ← A.site_smul (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)), add_smul, mul_smul, mul_smul]
    exact .apt ..
  | mask =>
    simp only [scale_mask]
    convert Mix.mask using 2 <;> ring

/-- Compatibility of `x` with a recession direction `y` and endpoint `z`.
Typically these are matching lists of records and sensors, with sites of
corresponding records in `x` and `y` adding in some apartment to give
the site in `z`. -/
def Push (x y z : Config S K α) : Prop :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, Mix t (scale (1-t)⁻¹ x) (scale t⁻¹ y) z

namespace Push

lemma mix (ht : t ∈ Set.Ioo 0 1) (h : Push (scale (1-t) x) (scale t y) z) :
    Mix t x y z := by
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  have m := h t ht
  simpa only [scale_scale (inv_pos.mpr hp).le hp.le,
    scale_scale (inv_pos.mpr hq).le hq.le, inv_mul_cancel₀ hp.ne', inv_mul_cancel₀ hq.ne',
    scale_one] using m

lemma add (h : Push x y z) {x' y' z' : Config S K α} (g : Push x' y' z') :
    Push (x+x') (y+y') (z+z') :=
  fun t ht => by simpa only [map_add] using (h t ht).add (g t ht)

private lemma mean {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (u v : ℝ) :
    (1-t) * ((1-t)⁻¹ * u) + t * (t⁻¹ * v) = u + v := by
  rw [mul_inv_cancel_left₀ (sub_pos.mpr ht.2).ne', mul_inv_cancel_left₀ ht.1.ne']

lemma along (x : Config S K α) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Push (scale s x) (scale t x) (scale (s+t) x) := by
  intro r hr
  have hp := (inv_pos.mpr hr.1).le
  have hq := (inv_pos.mpr (sub_pos.mpr hr.2)).le
  rw [scale_scale hq hs, scale_scale hp ht, ← mean hr s t]
  exact mix_scale _ ⟨hr.1.le,hr.2.le⟩ (mul_nonneg hq hs) (mul_nonneg hp ht)

lemma stationary (x : Config S K α) : Push x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : Push (0 : Config S K α) 0 0 := by
  simpa using stationary (0 : Config S K α)

lemma pull (h : Push x y z) (f : β → α) : Push (pull f x) (pull f y) (pull f z) :=
  fun r hr => by simpa only [pull_scale] using (h r hr).pull f

lemma prod (h : Push x y z) {x' y' z' : Config S K β} (g : Push x' y' z') :
    Push (x.prod x') (y.prod y') (z.prod z') :=
  (h.pull _).add (g.pull _)

lemma shift (h : Push x y z) (s t : ℝ) :
    Push (shift s x) (shift t y) (shift (s+t) z) := by
  intro r hr
  rw [scale_shift, scale_shift, ← mean hr s t]
  exact mix_shift (h r hr) ..

lemma shift_left (h : Push x y z) (s : ℝ) : Push (Config.shift s x) y (Config.shift s z) := by
  simpa using h.shift s 0

lemma core (f : α → β) (s t : ℝ) :
    Push (record (K := K) (S.core s) f) (record (S.core t) f) (record (S.core (s+t)) f) := by
  intro r hr
  rw [scale_record, scale_record, Scene.smul_core (inv_pos.mpr (sub_pos.mpr hr.2)).le,
    Scene.smul_core (inv_pos.mpr hr.1).le, ← mean hr s t]
  exact .record _ (.core ..)

lemma mask (b : Band) (f : α → 𝓞 K) (s t u v : ℝ) :
    Push (mask (S := S) b f s t) (mask b f u v) (mask b f (s+u) (t+v)) := by
  intro r hr
  rw [scale_mask, scale_mask, ← mean hr s u, ← mean hr t v]
  exact .mask

end Push

variable [Finite α] [Nonempty α]

lemma fees_add (f : Fees K) (x y : Config S K α) : f.total (x+y) = f.total x + f.total y := by
  simp [Fees.total]

lemma fees_scale (f : Fees K) (x : Config S K α) (t : ℝ) : f.total (scale t x) = f.total x := by
  simp [Fees.total,Config.scale]

lemma fees_nonneg (f : Fees K) (x : Config S K α) : 0 ≤ f.total x := by
  apply Multiset.sum_nonneg
  intro r hr
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hr
  exact f.nonneg ..

lemma mix_fees (f : Fees K) (h : Mix t x y z) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | add _ _ a b =>
    simp only [fees_add]
    exact ⟨congrArg₂ _ a.1 b.1,congrArg₂ _ a.2 b.2⟩
  | record => exact ⟨rfl,rfl⟩
  | mask => simp [Fees.total,mask]

lemma Push.fees (h : Push x y z) (f : Fees K) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  simpa only [fees_scale] using mix_fees f (h (1/2) ⟨by norm_num, by norm_num⟩)

variable [NumberField K] (C : Costs S K)

lemma cost_upper (v : Flavor K) (hx : x.Valid) :
    C.cost v x ≤ C.cost .cold x + C.fees.total x := by
  have h := le_add_of_nonneg_right (a := C.cost .cold x) (fees_nonneg C.fees x)
  cases v with
  | cold => exact h
  | fin v => exact (C.fin_le hx v).trans h
  | arch σ => exact C.arch_le hx σ

lemma cost_lower (v : Flavor K) (hx : x.Valid) :
    C.cost .cold x ≤ C.cost v x + Fintype.card (Arch K) * C.fees.total x := by
  let f (σ : Arch K) := C.cost (.arch σ) x - C.cost .cold x
  have nn := fees_nonneg C.fees x
  have h (σ) : f σ ≤ C.fees.total x := sub_le_iff_le_add'.mpr (C.arch_le hx σ)
  cases v with
  | cold => exact le_add_of_nonneg_right (by positivity)
  | fin v =>
    have p : C.cost .cold x - C.cost (.fin v) x ≤ ∑ σ, f σ := by simpa [f] using C.pf hx {v}
    refine sub_le_iff_le_add'.mp (p.trans ?_)
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => h σ))
  | arch σ =>
    have p : 0 ≤ ∑ i, f i := by simpa [f] using C.pf hx ∅
    have e := Finset.single_le_sum (f := fun i => C.fees.total x - f i)
      (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ σ)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    unfold f at e p
    linarith only [p,e,nn]

private lemma cost_ramp (v : Flavor K) (hx : x.Valid)
    (ht : 0 < t) (hh : t < 1/2) :
    (1-t) * C.cost v (scale (1-t)⁻¹ x) ≤
      (1-2*t) * C.cost v x + t * C.cost v (scale 2 x) := by
  have hp : 0 < 1-t := by linarith only [hh]
  have hq : t/(1-t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos ht hp).le, (div_le_one hp).mpr (by linarith only [hh])⟩
  have two : (0:ℝ) ≤ 2 := by norm_num
  have m := mix_scale x hq zero_le_one two
  rw [scale_one,
    show (1 - t/(1-t))*1+t/(1-t)*2 = (1-t)⁻¹ by field_simp; ring] at m
  refine (mul_le_mul_of_nonneg_left (C.convex v hx (hx.scale two) hq m) hp.le).trans_eq ?_
  field_simp
  ring

lemma cost_push (v : Flavor K) (hx : x.Valid) (hy : y.Valid)
    (h : Push x y z) :
    C.cost v z ≤ C.cost v x + C.cost .cold y := by
  let f (t : ℝ) :=
    ((1-2*t) * C.cost v x + t * C.cost v (scale 2 x)) +
    (C.cost .cold y + t * C.fees.total y)
  have cont : Continuous f := by unfold f; fun_prop
  have tends : Tendsto f (𝓝[>] 0) (𝓝 (C.cost v x + C.cost .cold y)) := by
    rw [← show f 0 = C.cost v x + C.cost .cold y by simp [f]]
    exact (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto tends
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
  have hp : t < 1 := ht.2.trans (by norm_num)
  have hq := (inv_pos.mpr ht.1).le
  have xi := hx.scale (inv_pos.mpr (sub_pos.mpr hp)).le
  have yi := hy.scale hq
  refine (C.convex v xi yi ⟨ht.1.le,hp.le⟩ (h t ⟨ht.1,hp⟩)).trans ?_
  refine add_le_add (cost_ramp C v hx ht.1 ht.2) ?_
  refine (mul_le_mul_of_nonneg_left (cost_upper C v yi) ht.1.le).trans_eq ?_
  rw [C.scale hy hq, fees_scale, mul_add, mul_inv_cancel_left₀ ht.1.ne']

omit [Finite α] [Nonempty α] [NumberField K] in
lemma good_collapse (T : Config S K α) : (scale 0 T).Good := by
  induction T using Config.induction_on <;> simp [*]

lemma cost_collapse (hx : x.Valid) {f : α → β} (hh : x.Holds 0 f)
    (T : Config S K β) :
    C.cost .cold (x + pull f (scale 0 T)) = C.cost .cold x := by
  induction T using Config.induction_on generalizing x with
  | zero => simp
  | add u g ih ik =>
    rw [map_add, map_add, ← add_assoc]
    exact (ik (hx.add ((good_pull _).mpr (good_collapse u))) hh.add).trans (ih hx hh)
  | record p g =>
    rw [scale_record, Scene.zero_smul_site, pull_record]
    exact C.free _ hx (hh.comp g)
  | mask b g =>
    rw [scale_mask, zero_mul, zero_mul, pull_mask, C.mask_zero .cold hx]
    exact C.free _ hx (hh.comp g)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Recover -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config

variable {S : Scene} {K Ω Ω' α β : Type} [Field K]
variable {x y z : Config S K Ω} {p : S.Site} {f : Ω → α}

/-- Appending records by chords. -/
inductive Amend : Config S K Ω → Config S K Ω → Prop where
  | chord {x : Config S K Ω} {p q m : S.Site} {A : Type} {g : Ω → A} {t : ℝ}
      (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
      (hp : x.Holds p g) (hq : x.Holds q g) :
      Amend x (x + record m g)
  | refl (x : Config S K Ω) : Amend x x
  | trans {x y z : Config S K Ω} : Amend x y → Amend y z → Amend x z

namespace Amend

lemma add_right (h : Amend x y) (z : Config S K Ω) : Amend (x+z) (y+z) := by
  induction h with
  | chord ht hm hp hq =>
    rw [add_right_comm _ _ z]
    exact chord ht hm hp.add hq.add
  | refl => exact refl _
  | trans _ _ a b => exact a.trans b

lemma extra (h : Amend x y) : ∃ z : Config S K Ω, z.Good ∧ y = x + z := by
  induction h with
  | chord => exact ⟨_,good_record,rfl⟩
  | refl => exact ⟨_,good_zero,(add_zero _).symm⟩
  | trans _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,h.add k,add_assoc ..⟩

lemma join (h : Amend x y) (k : Amend x z) : ∃ w, Amend y w ∧ Amend z w := by
  obtain ⟨u,_,rfl⟩ := h.extra
  obtain ⟨v,_,rfl⟩ := k.extra
  exact ⟨_,k.add_right u,(add_right_comm x u v) ▸ h.add_right v⟩

lemma pull (h : Amend x y) (a : Ω' → Ω) : Amend (pull a x) (pull a y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,pull_record]
    exact chord ht hm (hp.pull _) (hq.pull _)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

lemma shift (h : Amend x y) (d : ℝ) : Amend (shift d x) (shift d y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,shift_record]
    exact chord ht (by simpa [← add_mul] using mix_site_shift hm d d) (hp.shift d) (hq.shift d)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

end Amend

/-- Conditions sufficient to show free recovery. -/
structure ChordCompatible (P : Config S K Ω → Prop) (c : Config S K Ω → ℝ) : Prop where
  valid {x y : Config S K Ω} : P x → y.Good → P (x+y)
  mono {x y : Config S K Ω} : P x → y.Good → c x ≤ c (x+y)
  free {x : Config S K Ω} {p : S.Site} {A : Type} {g : Ω → A} :
    P x → x.Holds p g → c (x + record p g) = c x
  convex {x y z : Config S K Ω} {t : ℝ} :
    P x → P y → P z → t ∈ Set.Icc 0 1 → Mix t x y z → c z ≤ (1-t)*c x + t*c y

namespace ChordCompatible

variable {P : Config S K Ω → Prop} {c : Config S K Ω → ℝ}

lemma config [NumberField K] [Finite Ω] [Nonempty Ω] (C : Costs S K) (v : Flavor K) :
    ChordCompatible (@Valid S K Ω _) (C.cost v) :=
  ⟨.add,C.mono v,fun a h => C.free v a h,fun a b _ => C.convex v a b⟩

lemma step (a : ChordCompatible P c) (hx : P x) (h : Amend x y) : P y := by
  obtain ⟨_,k,rfl⟩ := h.extra
  exact a.valid hx k

lemma amend (a : ChordCompatible P c) (hx : P x) (h : Amend x y) :
    c x = c y := by
  induction h with
  | @chord x p q m A g t ht hm hp hq =>
    refine le_antisymm (a.mono hx good_record) ?_
    have k := a.convex (a.valid hx good_record) (a.valid hx good_record)
      (a.valid hx good_record) ht ((Mix.refl x).add (.record g hm))
    rwa [a.free hx hp, a.free hx hq, ← add_mul, sub_add_cancel, one_mul] at k
  | refl => rfl
  | trans h _ i j => exact (i hx).trans (j (a.step hx h))

end ChordCompatible

/-- Equivalent up to recovery. -/
def Match (x y : Config S K Ω) : Prop := ∃ z, Amend x z ∧ Amend y z

namespace Match

lemma refl (x : Config S K Ω) : Match x x := ⟨_,.refl _,.refl _⟩
lemma symm (h : Match x y) : Match y x := h.imp fun _ => And.symm

lemma trans (h : Match x y) (k : Match y z) : Match x z := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := k
  obtain ⟨_,i,j⟩ := b.join c
  exact ⟨_,a.trans i,d.trans j⟩

lemma add_right (h : Match x y) (z : Config S K Ω) : Match (x+z) (y+z) := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a.add_right z,b.add_right z⟩

lemma add_left (h : Match x y) (z : Config S K Ω) : Match (z+x) (z+y) := by
  simpa [add_comm _ z] using h.add_right z

lemma add (h : Match x y) {x' y' : Config S K Ω} (k : Match x' y') :
    Match (x+x') (y+y') :=
  (h.add_right x').trans (k.add_left y)

lemma pull (h : Match x y) (a : Ω' → Ω) : Match (pull a x) (pull a y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.pull a,j.pull a⟩

lemma shift (h : Match x y) (d : ℝ) : Match (shift d x) (shift d y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.shift d,j.shift d⟩

lemma prod (h : Match x y) {u v : Config S K Ω'} (k : Match u v) :
    Match (x.prod u) (y.prod v) :=
  (h.pull _).add (k.pull _)

lemma eq_of (h : Match x y) {P : Config S K Ω → Prop} {c : Config S K Ω → ℝ}
    (a : ChordCompatible P c) (hx : P x) (hy : P y) :
    c x = c y := by
  obtain ⟨_,i,j⟩ := h
  exact (a.amend hx i).trans (a.amend hy j).symm

lemma cost [NumberField K] [Finite Ω] [Nonempty Ω] (h : Match x y)
    (C : Costs S K) (v : Flavor K) (hx : x.Valid) (hy : y.Valid) :
    C.cost v x = C.cost v y :=
  h.eq_of (.config C v) hx hy
end Match

/-- Recoverable reading. -/
def RD (x : Config S K Ω) (p : S.Site) (f : Ω → α) : Prop :=
  Match x (x + record p f)

namespace RD

lemma cert (h : RD x p f) : Match x (x + record p f) := h

lemma holds (h : x.Holds p f) : RD x p f :=
  ⟨_,.chord (t := 0) ⟨le_rfl,zero_le_one⟩ (.refl ..) h h,.refl _⟩

lemma record_self : RD (record (K := K) p f) p f := holds holds_record

lemma change_base (h : RD x p f) (k : Match x y) : RD y p f :=
  k.symm.trans (h.cert.trans (k.add_right _))

lemma mono (h : RD x p f) {g : Ω → β}
    (a : ∀ ⦃i j⦄, f i = f j → g i = g j) : RD x p g :=
  (holds (holds_record.add_left.mono a)).change_base h.cert.symm

lemma comp (h : RD x p f) (g : α → β) : RD x p (g ∘ f) :=
  h.mono fun _ _ => congrArg g

lemma add (h : RD x p f) : RD (x+y) p f := by
  unfold RD
  rw [add_right_comm]
  exact h.cert.add_right _

lemma add_left (h : RD y p f) : RD (x+y) p f := add_comm y x ▸ h.add

lemma cert_two (h : RD x p f) {g : Ω → β} {q} (k : RD x q g) :
    Match x (x + record p f + record q g) :=
  h.cert.trans k.add.cert

lemma pair (h : RD x p f) {g : Ω → β} (k : RD x p g) :
    RD x p (fun i => (f i,g i)) :=
  change_base
    (holds (fun i j a => Prod.ext
      (show f i = f j from holds_record.add_left.add a)
      (show g i = g j from holds_record.add_left a)))
    (h.cert_two k).symm

lemma pull (h : RD x p f) (g : Ω' → Ω) : RD (pull g x) p (f ∘ g) := by
  simpa [RD] using h.cert.pull g

lemma shift (h : RD x p f) (d : ℝ) :
    RD (shift d x) (Scene.shift d p) f := by
  simpa [RD] using h.cert.shift d

lemma chord {t : ℝ} {q m} (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
    (hp : RD x p f) (hq : RD x q f) :
    RD x m f :=
  change_base
    ⟨_,.chord ht hm holds_record.add_left.add holds_record.add_left,.refl _⟩
    (hp.cert_two hq).symm

lemma between {a b d : ℝ} (ha : RD x (S.core a) f) (hb : RD x (S.core b) f)
    (hl : a ≤ d) (hr : d ≤ b) :
    RD x (S.core d) f := by
  rcases (hl.trans hr).eq_or_lt with e|h
  · rw [← le_antisymm hl (hr.trans e.ge)]
    exact ha
  have hp := sub_pos.mpr h
  have ht : (d-a)/(b-a) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hp.le, (div_le_one hp).mpr (sub_le_sub_right hr _)⟩
  rw [show d = (1-(d-a)/(b-a))*a+(d-a)/(b-a)*b by field_simp; ring]
  exact chord ht (.core ..) ha hb

lemma separated [Finite Ω]
    (h : ∀ i j, f i ≠ f j →
      ∃ (B : Type) (g : Ω → B), RD x p g ∧ g i ≠ g j) :
    RD x p f := by
  classical
  have key (s : Finset (Ω × Ω)) :
      ∃ (B : Type) (g : Ω → B), RD x p g ∧
        ∀ i j, (i,j) ∈ s → g i = g j → f i = f j := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Unit,fun _ => (),holds (fun _ _ _ => rfl), by simp⟩
    | @insert k s _ ih =>
      obtain ⟨i,j⟩ := k
      obtain ⟨_,g,hg,d⟩ := ih
      by_cases a : f i = f j
      · refine ⟨_,g,hg,?_⟩
        simp only [Finset.mem_insert,Prod.mk.injEq]
        rintro r t (⟨rfl,rfl⟩|h')
        · exact fun _ => a
        · exact d r t h'
      · obtain ⟨_,b,hb,c⟩ := h i j a
        refine ⟨_,_,hg.pair hb,?_⟩
        simp only [Finset.mem_insert,Prod.mk.injEq]
        rintro r t (⟨rfl,rfl⟩|h') e
        · exact (c e.2).elim
        · exact d r t h' e.1
  let := Fintype.ofFinite Ω
  obtain ⟨_,_,hg,d⟩ := key Finset.univ
  exact hg.mono fun i j => d i j (Finset.mem_univ _)

end RD

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Shot -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- Configuration with a charge to be deducted. -/
structure Shot (C : Costs S K) (Ω : Type) where
  cfg : Config S K Ω
  q : ℝ

theorem Shot.ext {x y : Shot C Ω}
    (h1 : x.cfg = y.cfg) (h2 : x.q = y.q) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

namespace Shot

variable {x y z : Shot C Ω} {s t : ℝ}

instance : Zero (Shot C Ω) := ⟨⟨0,0⟩⟩
instance : Add (Shot C Ω) := ⟨fun x y => ⟨x.cfg+y.cfg,x.q+y.q⟩⟩

@[simp] lemma cfg_zero : (0 : Shot C Ω).cfg = 0 := rfl
@[simp] lemma q_zero : (0 : Shot C Ω).q = 0 := rfl
@[simp] lemma cfg_add : (x+y).cfg = x.cfg + y.cfg := rfl
@[simp] lemma q_add : (x+y).q = x.q + y.q := rfl

instance : AddCommMonoid (Shot C Ω) := {
  zero_add _ := by apply Shot.ext <;> simp
  , add_assoc _ _ _ := by apply Shot.ext <;> simp [add_assoc]
  , add_zero _ := by apply Shot.ext <;> simp
  , add_comm _ _ := by apply Shot.ext <;> simp [add_comm]
  nsmul := nsmulRec
}

def pull (f : Ω' → Ω) : Shot C Ω →+ Shot C Ω' where
  toFun x := ⟨Config.pull f x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by apply Shot.ext <;> simp

def prod (x : Shot C Ω) (y : Shot C Ω') : Shot C (Ω × Ω') :=
  pull Prod.fst x + pull Prod.snd y

def shift (s : ℝ) : Shot C Ω →+ Shot C Ω where
  toFun x := ⟨Config.shift s x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by apply Shot.ext <;> simp

def scale (s : ℝ) : Shot C Ω →+ Shot C Ω where
  toFun x := ⟨Config.scale s x.cfg,s*x.q⟩
  map_zero' := by apply Shot.ext <;> simp
  map_add' _ _ := by apply Shot.ext <;> simp [mul_add]

variable {f : Ω' → Ω}

@[simp] lemma cfg_pull : (pull f x).cfg = Config.pull f x.cfg := rfl
@[simp] lemma q_pull : (pull f x).q = x.q := rfl

@[simp] lemma cfg_shift : (shift s x).cfg = Config.shift s x.cfg := rfl
@[simp] lemma q_shift : (shift s x).q = x.q := rfl

@[simp] lemma cfg_scale : (scale s x).cfg = Config.scale s x.cfg := rfl
@[simp] lemma q_scale : (scale s x).q = s * x.q := rfl

@[simp] lemma cfg_prod {y : Shot C Ω'} : (x.prod y).cfg = x.cfg.prod y.cfg := rfl
@[simp] lemma q_prod {y : Shot C Ω'} : (x.prod y).q = x.q + y.q := rfl

@[simp] lemma pull_id : pull id x = x := by apply Shot.ext <;> simp
@[simp] lemma shift_zero : shift 0 x = x := by apply Shot.ext <;> simp
@[simp] lemma scale_one : scale 1 x = x := by apply Shot.ext <;> simp

lemma pull_pull {g : β → Ω'} : pull g (pull f x) = pull (f ∘ g) x := by
  apply Shot.ext <;> simp [Config.pull_pull]

lemma pull_shift : pull f (shift s x) = shift s (pull f x) := by
  apply Shot.ext <;> simp [Config.pull_shift]

lemma pull_scale : pull f (scale s x) = scale s (pull f x) := by
  apply Shot.ext <;> simp [Config.pull_scale]

lemma scale_shift : scale s (shift t x) = shift (s*t) (scale s x) := by
  apply Shot.ext <;> simp [Config.scale_shift]

lemma shift_shift : shift t (shift s x) = shift (s+t) x := by
  apply Shot.ext <;> simp [Config.shift_shift]

lemma scale_scale (hs : 0 ≤ s) (ht : 0 ≤ t) : scale s (scale t x) = scale (s*t) x := by
  apply Shot.ext <;> simp [Config.scale_scale hs ht, mul_assoc]

lemma scale_prod {y : Shot C Ω'} : scale s (x.prod y) = (scale s x).prod (scale s y) := by
  simp [prod,pull_scale]

lemma shift_prod {y : Shot C Ω'} : shift s (x.prod y) = (shift s x).prod (shift s y) := by
  simp [prod,pull_shift]

/-- Lift push to charged configurations. -/
structure Adv (x y z : Shot C Ω) : Prop where
  push : Push x.cfg y.cfg z.cfg
  q : z.q = x.q + y.q

namespace Adv

lemma add (h : Adv x y z) {a b c : Shot C Ω} (h' : Adv a b c) :
    Adv (x+a) (y+b) (z+c) :=
  ⟨h.push.add h'.push, by simp only [q_add, h.q, h'.q]; abel⟩

lemma along (x : Shot C Ω) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Adv (scale s x) (scale t x) (scale (s+t) x) :=
  ⟨Push.along _ hs ht,add_mul ..⟩

lemma stationary (x : Shot C Ω) : Adv x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : Adv (0 : Shot C Ω) 0 0 := ⟨Push.zero, (add_zero _).symm⟩

lemma shift (h : Adv x y z) (s t : ℝ) : Adv (shift s x) (shift t y) (shift (s+t) z) :=
  ⟨h.push.shift s t,h.q⟩

lemma shift_left (h : Adv x y z) (s : ℝ) : Adv (Shot.shift s x) y (Shot.shift s z) :=
  ⟨h.push.shift_left _,h.q⟩

lemma pull (h : Adv x y z) (f : Ω' → Ω) : Adv (pull f x) (pull f y) (pull f z) :=
  ⟨h.push.pull _,h.q⟩

lemma prod (h : Adv x y z) {a b c : Shot C Ω'} (h' : Adv a b c) :
    Adv (x.prod a) (y.prod b) (z.prod c) :=
  (h.pull _).add (h'.pull _)

end Adv

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

def bill (x : Shot C Ω) (v : Flavor K) : ℝ :=
  C.cost v x.cfg - x.q

variable (v : Flavor K)

lemma pull_bill (hx : x.cfg.Valid) (e : Ω' ≃ Ω) :
    (pull e x).bill v = x.bill v := by
  simp [bill, C.pull _ hx]

lemma shift_bill (hx : x.cfg.Valid) (s : ℝ) :
    (shift s x).bill v = x.bill v := by
  simp [bill, C.shift _ hx]

lemma scale_bill (hx : x.cfg.Valid) (hs : 0 ≤ s) :
    (scale s x).bill .cold = s * x.bill .cold := by
  simp [bill, C.scale hx hs, mul_sub]

lemma prod_bill (hx : x.cfg.Valid) {y : Shot C Ω'} (hy : y.cfg.Valid) :
    (x.prod y).bill v = x.bill v + y.bill v := by
  simp [bill, C.prod _ hx hy]
  abel

lemma Adv.bill (h : Adv x y z) (hx : x.cfg.Valid) (hy : y.cfg.Valid) :
    z.bill v ≤ x.bill v + y.bill .cold := by
  rw [Shot.bill, Shot.bill, Shot.bill, h.q, sub_add_sub_comm]
  exact sub_le_sub_right (cost_push C v hx hy h.push) _

lemma upper (hx : x.cfg.Valid) :
    x.bill v ≤ x.bill .cold + C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_upper C v hx) _

lemma lower (hx : x.cfg.Valid) :
    x.bill .cold ≤ x.bill v + Fintype.card (Arch K) * C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_lower C v hx) _

end Shot

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Band -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Band


variable (I J : Band)

/-- Open radial interval. -/
def region (I : Band) : Set ℝ := Set.Ioo I.a I.b

instance : Membership ℝ Band := ⟨fun I x => x ∈ I.region⟩

theorem mem {x : ℝ} : x ∈ I ↔ I.a < x ∧ x < I.b := Iff.rfl

theorem mem_region {x : ℝ} : x ∈ I.region ↔ x ∈ I := Iff.rfl

theorem positive {I : Band} {x : ℝ} (h : x ∈ I) : 0 < x :=
  I.pos.trans ((I.mem).mp h).1

/-- Strictly interior band. -/
def Inside : Prop := J.a < I.a ∧ I.b < J.b

/-- Bandwidth. -/
def ell := Real.log (I.b/I.a)

/-- Radial mass. -/
def mu := I.a⁻¹ - I.b⁻¹

theorem ell_pos : 0 < I.ell :=
  Real.log_pos ((one_lt_div I.pos).mpr I.lt)

theorem mu_pos : 0 < I.mu :=
  sub_pos.mpr ((inv_lt_inv₀ I.pos' I.pos).mpr I.lt)

theorem ell_eq : I.ell = Real.log I.b - Real.log I.a :=
  Real.log_div I.pos'.ne' I.pos.ne'

/-- Multiplicative dilation; for nonpositive factor returns the input unchanged. -/
def scale (t : ℝ) : Band :=
  if h : 0 < t then
    ⟨t*I.a,t*I.b,mul_pos h I.pos,mul_lt_mul_of_pos_left I.lt h⟩
  else I

variable {s t : ℝ}

theorem a_scale (h : 0 < t) : (I.scale t).a = t*I.a := by
  rw [scale, dite_eq_left h]

theorem b_scale (h : 0 < t) : (I.scale t).b = t*I.b := by
  rw [scale, dite_eq_left h]

theorem ell_scale (h : 0 < t) : (I.scale t).ell = I.ell := by
  rw [ell, ell, b_scale _ h, a_scale _ h,
    mul_div_mul_left _ _ h.ne']

theorem mu_scale (h : 0 < t) : (I.scale t).mu = I.mu / t := by
  rw [mu, mu, b_scale _ h, a_scale _ h, mul_inv_rev, mul_inv_rev, ← sub_mul,
    ← div_eq_mul_inv]

theorem scale_mul (h : 0 < t) (h' : 0 < s) :
    I.scale (t*s) = (I.scale s).scale t := by
  apply Band.ext
  · rw [a_scale _ (mul_pos h h'), a_scale _ h, a_scale _ h', mul_assoc]
  · rw [b_scale _ (mul_pos h h'), b_scale _ h, b_scale _ h', mul_assoc]

theorem mul_mem_scale (h : 0 < t) (x : ℝ) :
    t*x ∈ I.scale t ↔ x ∈ I := by
  rw [mem, mem, a_scale _ h, b_scale _ h,
    mul_lt_mul_iff_right₀ h, mul_lt_mul_iff_right₀ h]

@[simp] theorem scale_one : I.scale 1 = I := by
  apply Band.ext
  · rw [a_scale _ zero_lt_one, one_mul]
  · rw [b_scale _ zero_lt_one, one_mul]

open scoped Pointwise in
theorem region_scale (h : 0 < t) : (I.scale t).region = t • I.region := by
  ext x
  obtain ⟨x,rfl⟩ : ∃ y, x = t • y :=
    ⟨_,(smul_inv_smul₀ h.ne' x).symm⟩
  rw [Set.smul_mem_smul_set_iff₀ h.ne']
  exact I.mul_mem_scale h x

instance : HasSubset Band := ⟨fun I J => ∀ ⦃x : ℝ⦄, x ∈ I → x ∈ J⟩

variable {I J} {K : Band}

theorem subset_region : I ⊆ J ↔ I.region ⊆ J.region := Iff.rfl

theorem subset_iff : I ⊆ J ↔ J.a ≤ I.a ∧ I.b ≤ J.b :=
  Set.Ioo_subset_Ioo_iff I.lt

theorem Inside.subset (h : I.Inside J) : I ⊆ J :=
  subset_iff.mpr ⟨h.1.le,h.2.le⟩

theorem Inside.trans_superset (h : I.Inside J) (h' : J ⊆ K) : I.Inside K :=
  ⟨(subset_iff.mp h').1.trans_lt h.1,h.2.trans_le (subset_iff.mp h').2⟩

theorem Inside.trans_subset (h : I.Inside J) (h' : K ⊆ I) : K.Inside J :=
  ⟨h.1.trans_le (subset_iff.mp h').1,(subset_iff.mp h').2.trans_lt h.2⟩

theorem Inside.trans (h : I.Inside J) (h' : J.Inside K) : I.Inside K :=
  h.trans_superset h'.subset

theorem scale_inside_scale (h : 0 < t) :
    (I.scale t).Inside (J.scale t) ↔ I.Inside J := by
  simp [Inside, a_scale _ h, b_scale _ h, mul_lt_mul_iff_right₀ h]

private theorem between_real {a b : ℝ} (h : a < b) : ∃ c, a < c ∧ c < b :=
  exists_between h

theorem Inside.exists_between (h : I.Inside J) :
    ∃ K, I.Inside K ∧ K.Inside J := by
  obtain ⟨c,hc,hci⟩ := between_real h.1
  obtain ⟨d,hid,hd⟩ := between_real h.2
  exact ⟨⟨c,d,J.pos.trans hc,hci.trans (I.lt.trans hid)⟩,⟨hci,hid⟩,⟨hc,hd⟩⟩

theorem exists_inside {x : ℝ} (h : x ∈ I) :
    ∃ K : Band, K.Inside I ∧ x ∈ K := by
  obtain ⟨c,hc,hcx⟩ := between_real h.1
  obtain ⟨d,hxd,hd⟩ := between_real h.2
  exact ⟨⟨c,d,I.pos.trans hc,hcx.trans hxd⟩,⟨hc,hd⟩,hcx,hxd⟩

end OAI.NumberTheory.RankCircuits.Band
end
end
end

/- OAI_NumberTheory_RankCircuits_Spectrum_Test -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NumberField Set
open scoped RealInnerProductSpace

variable {S : Scene} {K α : Type} [Field K]

namespace Sensor

/-- Tent profile relative to reference at h. -/
def tent (z : Sensor K α) (h r : ℝ) : ℝ :=
  min ((z.plus - h)*r - z.band.a*z.size)
      ((z.minus - h)*r + z.band.b*z.size)

def lo (z : Sensor K α) (h : ℝ) := z.band.a*z.size / (z.plus - h)

def hi (z : Sensor K α) (h : ℝ) := z.band.b*z.size / (h - z.minus)

end Sensor

namespace Spectrum

namespace Frame

variable (F : Frame S)

/-- Horizontal slab. -/
def slab (b : Band) : Set F.M := {k | k.fst ∈ Ioo b.a b.b}

@[simp] lemma mem_slab (b : Band) (k : F.M) :
    k ∈ F.slab b ↔ k.fst ∈ Ioo b.a b.b := Iff.rfl

@[simp] lemma inner_H (x : F.M) : ⟪F.H, x⟫ = x.fst := by
  simp [WithLp.prod_inner_apply, H, Scene.up]

lemma slab_eq (b : Band) : F.slab b = half (-F.H) (-b.a) ∩ half F.H b.b := by
  ext k; rw [mem_slab, mem_Ioo, mem_inter_iff, mem_half, mem_half,
    inner_neg_left, inner_H, neg_lt_neg_iff]

lemma H_ne_zero : F.H ≠ 0 :=
  fun h => (show (1 : ℝ) ≠ 0 from one_ne_zero) (congr_arg WithLp.fst h)

lemma site_H : F.site F.H = S.core 1 := F.apt.site_xy_zero 1
lemma site_neg_H : F.site (-F.H) = S.core (-1) := by
  convert F.apt.site_xy_zero (-1) using 2
  simp [H, Scene.up, Scene.xy, ← WithLp.toLp_neg]

lemma slab_tandem (G : Frame S) (b : Band) : Tandem true F G (F.slab b) (G.slab b) := by
  have c (F : Frame S) : IsCut univ (-F.H) (-b.a) :=
    ⟨.univ, neg_ne_zero.mpr F.H_ne_zero, fun _ => neg_ne_zero.mpr b.pos.ne'⟩
  have d (F : Frame S) : IsCut (univ ∩ half (-F.H) (-b.a)) F.H b.b :=
    ⟨(c F).left, F.H_ne_zero, fun _ => b.pos'.ne'⟩
  simpa only [slab_eq, univ_inter] using
    ((Tandem.univ (both := true)).cut (c F) (c G) (by rw [site_neg_H, site_neg_H])
      (by intro; rw [neg_neg, neg_neg, site_H, site_H])).cut (d F) (d G)
        (by rw [site_H, site_H]) (by intro; rw [site_neg_H, site_neg_H])

lemma slab_cell (b : Band) : IsCell (F.slab b) :=
  (slab_tandem F F b).cell

/-- A regular cell in a bounded positive horizontal slab. -/
structure Window (U : Set F.M) : Prop where
  cell : IsCell U
  bounded : ∃ b, U ⊆ F.slab b

lemma slab_window (b : Band) : F.Window (F.slab b) :=
  ⟨F.slab_cell b, b, subset_rfl⟩

open Momentum MeasureTheory

def mass (U : Set F.M) := (Λ F.M).real U
def moment (U : Set F.M) := ∫ k in U, k.fst ∂(Λ F.M)

end Frame

variable {L : Type}

/-- A test reads a word at the center requesting a valuation on U. -/
structure ATest (S : Scene) (L : Type) (α : Type) where
  F : Frame S
  U : Set F.M
  window : F.Window U
  center : ℝ
  word : Word S L α
  /-- Target is h + d * r. -/
  h : ℝ
  d : ℝ

/-- Valuation lower bound on U by g(vertical momentum). -/
def Meets
    (N : Word S L α → ℝ) (w : Word S L α) (F : Frame S)
    (U : Set F.M) (g : ℝ → ℝ) : Prop :=
  ∀ (V : Set F.M), V ⊆ U → ∀ (h : IsCell V) (b : ℝ), (∀ k ∈ V, b ≤ g k.fst) →
    N (w.cut F V h) ≤ Real.exp (-b)

namespace ATest

def Held (t : ATest S L α) (c : Config S K α) :=
  t.word.All (c.Holds (S.core t.center))

def shift (a : ℝ) (t : ATest S L α) : ATest S L α :=
  { t with center := t.center + a }

def pull {β : Type} (f : β → α) (t : ATest S L α) : ATest S L β :=
  { t with word := t.word.map f }

/-- Interpolation: all test data fixed except the two depths. -/
inductive Mix (t : ℝ) : Multiset (ATest S L α) → Multiset (ATest S L α) →
    Multiset (ATest S L α) → Prop where
  | refl (x) : Mix t x x x
  | add {x y z x' y' z'} : Mix t x y z → Mix t x' y' z' →
      Mix t (x+x') (y+y') (z+z')
  | test {F U W c w h₀ h₁ d₀ d₁} :
      Mix t {⟨F,U,W,c,w,h₀,d₀⟩} {⟨F,U,W,c,w,h₁,d₁⟩}
        {⟨F,U,W,c,w,(1-t)*h₀+t*h₁,(1-t)*d₀+t*d₁⟩}

end ATest

/-- Valid test context. -/
structure Valid (c : Config S K α) (ts : Multiset (ATest S L α)) : Prop where
  config : c.Valid
  held : ∀ t ∈ ts, t.Held c

end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
end
