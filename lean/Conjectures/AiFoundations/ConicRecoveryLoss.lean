import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Function

noncomputable section
namespace ContrastSeparation

open Set
open scoped Pointwise

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : ℝ}

private def upper (L : ℝ) : Set (Y × ℝ) := {p | L * ‖p.1‖ < p.2}

private theorem upper_convex (hL : 0 ≤ L) : Convex ℝ (upper (Y := Y) L) := by
  intro x hx y hy a b ha hb hab
  change L * ‖x.1‖ < x.2 at hx
  change L * ‖y.1‖ < y.2 at hy
  change L * ‖a • x.1 + b • y.1‖ < a*x.2 + b*y.2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le _ _) hL) ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.eq_or_lt with ha | ha
  · subst a
    have e : b = 1 := by simpa using hab
    simpa [e] using hy
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha) (mul_le_mul_of_nonneg_left hy.le hb)
  linarith only [h]

private theorem safe_hull {D : Set (Y × ℝ)} (hd : Convex ℝ D) (hn : D.Nonempty)
    (h : ∀ p ∈ D, p.2 ≤ L * ‖p.1‖) :
    Disjoint (upper L) (convexHull ℝ (insert (0 : Y × ℝ) D)) := by
  rw [convexHull_insert hn, hd.convexHull_eq, convexJoin_singleton_left]
  refine disjoint_left.mpr ?_
  intro x hx he
  obtain ⟨p, ep⟩ := mem_iUnion.mp he
  obtain ⟨hp, a, b, _, hb, _, rfl⟩ := mem_iUnion.mp ep
  rw [smul_zero, zero_add] at hx
  change L * ‖b • p.1‖ < b * p.2 at hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at hx
  linarith only [hx, mul_le_mul_of_nonneg_left (h p hp) hb]

theorem dominate {D : Set (Y × ℝ)} (hd : Convex ℝ D) (hn : D.Nonempty)
    (hL : 0 ≤ L) (h : ∀ p ∈ D, p.2 ≤ L * ‖p.1‖) :
    ∃ q : Y →ₗ[ℝ] ℝ, (∀ y, |q y| ≤ L * ‖y‖) ∧ ∀ p ∈ D, p.2 ≤ q p.1 := by
  have hop : IsOpen (upper (Y := Y) L) :=
    isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_open (upper_convex hL) hop
    (convex_convexHull ℝ _) (safe_hull hd hn h)
  have hu0 : u ≤ 0 := by
    have e := hu 0 (subset_convexHull ℝ _ (mem_insert _ _))
    simpa using e
  let c := -f (0, 1)
  have hc : 0 < c := neg_pos.mpr ((hf (0, 1) (by simp [upper])).trans_le hu0)
  have rep (y : Y) (t : ℝ) : f (y, t) = f (y, 0) - c*t := by
    have e : (y, t) = (y, 0) + t • ((0, 1) : Y × ℝ) := by simp
    conv => lhs; rw [e, map_add, map_smul]
    simp only [c, smul_eq_mul]
    ring
  have huz : 0 ≤ u := by
    by_contra! he
    have ht : 0 < (-u)/c := div_pos (neg_pos.mpr he) hc
    have hs := hf (0, (-u)/c) (by simpa [upper] using ht)
    rw [rep, show f (0, 0) = 0 from map_zero f, mul_div_cancel₀ _ hc.ne'] at hs
    linarith only [hs]
  let q : Y →ₗ[ℝ] ℝ := c⁻¹ • (f.toLinearMap.comp (LinearMap.inl ℝ Y ℝ))
  have hq (y : Y) : c*q y = f (y, 0) := by
    change c*(c⁻¹*f (y, 0)) = _
    exact mul_inv_cancel_left₀ hc.ne' _
  have bound (y : Y) : q y ≤ L * ‖y‖ := by
    by_contra! he
    have hs := (hf (y, q y) he).trans_le hu0
    rw [rep, hq, sub_self] at hs
    exact lt_irrefl _ hs
  refine ⟨q, fun y => abs_le.mpr ⟨?_, bound y⟩, ?_⟩
  · have e := bound (-y)
    rw [map_neg, norm_neg] at e
    exact neg_le.mp e
  rintro ⟨y,t⟩ ht
  have e := huz.trans (hu (y,t) (subset_convexHull ℝ _ (mem_insert_of_mem _ ht)))
  rw [rep] at e
  apply le_of_mul_le_mul_left _ hc
  rw [hq]
  exact sub_nonneg.mp e

theorem affine_pair {A B : Set (Y × ℝ)} (ha : Convex ℝ A) (hb : Convex ℝ B)
    (na : A.Nonempty) (nb : B.Nonempty) (hL : 0 ≤ L)
    (h : ∀ x ∈ A, ∀ z ∈ B, x.2-z.2 ≤ L * ‖x.1-z.1‖) :
    ∃ (q : Y →ₗ[ℝ] ℝ) (d : ℝ), (∀ y, |q y| ≤ L * ‖y‖) ∧
       (∀ x ∈ A, x.2 ≤ q x.1+d) ∧ ∀ z ∈ B, q z.1+d ≤ z.2 := by
  obtain ⟨q, hq, bound⟩ := dominate (ha.sub hb) (na.sub nb) hL (by
    intro p hp
    obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_sub.mp hp
    exact h x hx z hz)
  let S := (fun x : Y × ℝ => x.2-q x.1) '' A
  have upperBound (z) (hz : z ∈ B) : ∀ t ∈ S, t ≤ z.2-q z.1 := by
    rintro _ ⟨x, hx, rfl⟩
    have e := bound (x-z) (Set.mem_sub.mpr ⟨x, hx, z, hz, rfl⟩)
    change x.2-z.2 ≤ q (x.1-z.1) at e
    rw [map_sub] at e
    linarith only [e]
  have bdd : BddAbove S := ⟨_, upperBound _ nb.choose_spec⟩
  refine ⟨q, sSup S, hq, ?_, ?_⟩
  · intro x hx
    have e : x.2-q x.1 ≤ sSup S := le_csSup bdd ⟨x, hx, rfl⟩
    linarith only [e]
  intro z hz
  have e : sSup S ≤ z.2-q z.1 := csSup_le (na.image _) (upperBound z hz)
  linarith only [e]

end ContrastSeparation
end

noncomputable section
namespace ContrastInterpolation

open Finset ContrastSeparation

variable {Y A B : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def peak (q : A → B → Y →ₗ[ℝ] ℝ) (d : A → B → ℝ) (b : B) (y : Y) :=
  univ.sup' univ_nonempty (fun a => q a b y + d a b)

def value (q : A → B → Y →ₗ[ℝ] ℝ) (d : A → B → ℝ) (y : Y) :=
  univ.inf' univ_nonempty (fun b => peak q d b y)

def controls (L : ℝ) (f : Y → ℝ) := ∀ y z, |f y - f z| ≤ L * ‖y-z‖

def satisfies (lo : A → Set (Y × ℝ)) (hi : B → Set (Y × ℝ)) (f : Y → ℝ) :=
  (∀ a, ∀ x ∈ lo a, x.2 ≤ f x.1) ∧ (∀ b, ∀ z ∈ hi b, f z.1 ≤ z.2)

variable {q : A → B → Y →ₗ[ℝ] ℝ} {d : A → B → ℝ} {L : ℝ}

omit [Fintype B] [Nonempty B] in
theorem linear_le (q : A → B → Y →ₗ[ℝ] ℝ) (d : A → B → ℝ) (a b y) :
    q a b y + d a b ≤ peak q d b y :=
  le_sup' (fun a => q a b y + d a b) (mem_univ a)

theorem value_le (q : A → B → Y →ₗ[ℝ] ℝ) (d : A → B → ℝ) (b y) :
    value q d y ≤ peak q d b y :=
  inf'_le (fun b => peak q d b y) (mem_univ b)

theorem bounds (lo : A → Set (Y × ℝ)) (hi : B → Set (Y × ℝ))
    (hl : ∀ a b, ∀ x ∈ lo a, x.2 ≤ q a b x.1 + d a b)
    (hh : ∀ a b, ∀ z ∈ hi b, q a b z.1 + d a b ≤ z.2) :
    satisfies lo hi (value q d) := by
  constructor
  · intro a x hx
    exact le_inf' _ _ (fun b _ => (hl a b x hx).trans (linear_le q d a b x.1))
  intro b z hz
  exact (value_le q d b z.1).trans (sup'_le _ _ fun a _ => hh a b z hz)

theorem stable (d : A → B → ℝ) (h : ∀ a b y, |q a b y| ≤ L * ‖y‖) :
    controls L (value q d) := by
  have half (y z : Y) : value q d y - value q d z ≤ L * ‖y-z‖ := by
    obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' univ_nonempty (fun b => peak q d b z)
    obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (fun a => q a b y + d a b)
    have low := linear_le q d a b z
    have high := value_le q d b y
    change peak q d b y = _ at ha
    change value q d z = _ at hb
    have step := (abs_le.mp (h a b (y-z))).2
    rw [map_sub] at step
    linarith only [low, high, ha, hb, step]
  intro y z
  refine abs_le.mpr ⟨?_, half y z⟩
  have rev := half z y
  rw [norm_sub_rev] at rev
  linarith only [rev]

variable {lo : A → Set (Y × ℝ)} {hi : B → Set (Y × ℝ)}

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [NormedSpace ℝ Y] in
theorem necessary {f : Y → ℝ} (hf : controls L f) (hs : satisfies lo hi f) :
    ∀ a b, ∀ x ∈ lo a, ∀ z ∈ hi b, x.2-z.2 ≤ L * ‖x.1-z.1‖ := by
  intro a b x hx z hz
  exact (sub_le_sub (hs.1 a x hx) (hs.2 b z hz)).trans (abs_le.mp (hf x.1 z.1)).2

theorem interpolate (hL : 0 ≤ L)
    (ha : ∀ a, Convex ℝ (lo a)) (hb : ∀ b, Convex ℝ (hi b))
    (na : ∀ a, (lo a).Nonempty) (nb : ∀ b, (hi b).Nonempty)
    (h : ∀ a b, ∀ x ∈ lo a, ∀ z ∈ hi b, x.2-z.2 ≤ L * ‖x.1-z.1‖) :
    ∃ (q : A → B → Y →ₗ[ℝ] ℝ) (d : A → B → ℝ),
      (∀ a b y, |q a b y| ≤ L * ‖y‖) ∧
      controls L (value q d) ∧ satisfies lo hi (value q d) := by
  choose q d hq using fun a b => affine_pair (ha a) (hb b) (na a) (nb b) hL (h a b)
  have slope := fun a b => (hq a b).1
  exact ⟨q, d, slope, stable d slope, bounds lo hi (fun a b => (hq a b).2.1)
    (fun a b => (hq a b).2.2)⟩

theorem finite_formula (hL : 0 ≤ L)
    (ha : ∀ a, Convex ℝ (lo a)) (hb : ∀ b, Convex ℝ (hi b))
    (na : ∀ a, (lo a).Nonempty) (nb : ∀ b, (hi b).Nonempty) :
    (∃ f, controls L f ∧ satisfies lo hi f) ↔
      ∃ (q : A → B → Y →ₗ[ℝ] ℝ) (d : A → B → ℝ),
        (∀ a b y, |q a b y| ≤ L * ‖y‖) ∧
        controls L (value q d) ∧ satisfies lo hi (value q d) := by
  constructor
  · rintro ⟨f, hf, hs⟩
    exact interpolate hL ha hb na nb (necessary hf hs)
  rintro ⟨q, d, _, hf, hs⟩
  exact ⟨value q d, hf, hs⟩

theorem midpoint_barrier (f : Y → ℝ) (y z : Y) (u v : ℝ) :
    |u-v| ≤ 2 * max |f ((2 : ℝ)⁻¹ • (y+z)) - u| |f ((2 : ℝ)⁻¹ • (y+z)) - v| := by
  set t := f ((2 : ℝ)⁻¹ • (y+z))
  have h := abs_sub_le u t v
  rw [abs_sub_comm u t] at h
  exact h.trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))

end ContrastInterpolation
end

noncomputable section
namespace ContrastRadius

open ContrastInterpolation

variable {Y A B : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {ε δ L : ℝ}

theorem closest (x z : Y) (he : 0 ≤ ε) :
    ∃ u v : Y, ‖u-x‖ ≤ ε ∧ ‖v-z‖ ≤ ε ∧ ‖u-v‖ = max 0 (‖x-z‖ - 2*ε) := by
  by_cases h : ‖x-z‖ ≤ 2*ε
  · let m := (2 : ℝ)⁻¹ • (x+z)
    refine ⟨m, m, ?_, ?_, by rw [sub_self, norm_zero, max_eq_left (sub_nonpos.mpr h)]⟩
    · have e : m-x = (2 : ℝ)⁻¹ • (z-x) := by unfold m; module
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_sub_rev z x]
      linarith
    have e : m-z = (2 : ℝ)⁻¹ • (x-z) := by unfold m; module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  have hp : 0 < ‖x-z‖ := by linarith
  let t := ε/‖x-z‖
  have ht : 0 ≤ t := div_nonneg he hp.le
  have prod : t*‖x-z‖ = ε := div_mul_cancel₀ _ hp.ne'
  have h2 : 0 ≤ 1-2*t := by
    apply nonneg_of_mul_nonneg_left _ hp
    linarith only [h, prod]
  let d := t • (x-z)
  have hd : ‖d‖ = ε := by
    unfold d
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, prod]
  refine ⟨x-d, z+d, by simp [hd], by simp [hd], ?_⟩
  have e : x-d-(z+d) = (1-2*t) • (x-z) := by unfold d; module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg h2, max_eq_right (by linarith)]
  linarith only [prod]

omit [NormedSpace ℝ Y] in
theorem radius_lower {x z u v : Y} (hu : ‖u-x‖ ≤ ε) (hv : ‖v-z‖ ≤ ε) :
    max 0 (‖x-z‖ - 2*ε) ≤ ‖u-v‖ := by
  refine max_le (norm_nonneg _) ?_
  rw [norm_sub_rev] at hu
  have h1 := dist_triangle x u z
  have h2 := dist_triangle u v z
  simp only [dist_eq_norm] at h1 h2
  linarith only [hu, hv, h1, h2]

def tube (P : Set (Y × ℝ)) (ε c : ℝ) : Set (Y × ℝ) :=
  {x | ∃ p ∈ P, ‖x.1-p.1‖ ≤ ε ∧ x.2 = p.2+c}

omit [NormedSpace ℝ Y] in
theorem tube_nonempty {P : Set (Y × ℝ)} (hp : P.Nonempty) (he : 0 ≤ ε) (c : ℝ) :
    (tube P ε c).Nonempty := by
  obtain ⟨p, h⟩ := hp
  exact ⟨(p.1,p.2+c), p, h, by simpa using he, rfl⟩

theorem tube_convex {P : Set (Y × ℝ)} (hp : Convex ℝ P) (ε c : ℝ) :
    Convex ℝ (tube P ε c) := by
  rintro x ⟨p, hp', hx, hx'⟩ y ⟨q, hq, hy, hy'⟩ a b ha hb hab
  refine ⟨a • p+b • q, hp hp' hq ha hb hab, ?_, ?_⟩
  · change ‖a • x.1+b • y.1-(a • p.1+b • q.1)‖ ≤ ε
    rw [show a • x.1+b • y.1-(a • p.1+b • q.1) = a • (x.1-p.1)+b • (y.1-q.1) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun t => t*ε) hab]
  change a*x.2+b*y.2 = a*p.2+b*q.2+c
  rw [hx', hy']
  linarith only [congrArg (fun t => t*c) hab]

variable (lo : A → Set (Y × ℝ)) (hi : B → Set (Y × ℝ))

def robust (ε δ : ℝ) (f : Y → ℝ) :=
  (∀ a, ∀ x ∈ lo a, ∀ u, ‖u-x.1‖ ≤ ε → x.2-δ ≤ f u) ∧
  (∀ b, ∀ z ∈ hi b, ∀ v, ‖v-z.1‖ ≤ ε → f v ≤ z.2+δ)

theorem obstruction (he : 0 ≤ ε) {f : Y → ℝ} (hf : controls L f)
    (hr : robust lo hi ε δ f) (a b) (x) (hx : x ∈ lo a) (z) (hz : z ∈ hi b) :
    x.2-z.2 ≤ 2*δ + L * max 0 (‖x.1-z.1‖-2*ε) := by
  obtain ⟨u, v, hu, hv, eq⟩ := closest x.1 z.1 he
  have step := (abs_le.mp (hf u v)).2
  rw [eq] at step
  linarith only [hr.1 a x hx u hu, hr.2 b z hz v hv, step]

variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

theorem radius_iff (he : 0 ≤ ε) (hL : 0 ≤ L)
    (ha : ∀ a, Convex ℝ (lo a)) (hb : ∀ b, Convex ℝ (hi b))
    (na : ∀ a, (lo a).Nonempty) (nb : ∀ b, (hi b).Nonempty) :
    (∃ (q : A → B → Y →ₗ[ℝ] ℝ) (d : A → B → ℝ),
      controls L (value q d) ∧ robust lo hi ε δ (value q d)) ↔
    (∀ a b, ∀ x ∈ lo a, ∀ z ∈ hi b, x.2-z.2 ≤ 2*δ + L * max 0 (‖x.1-z.1‖-2*ε)) := by
  constructor
  · rintro ⟨_, _, hf, hr⟩
    exact obstruction lo hi he hf hr
  intro h
  obtain ⟨q, d, _, hf, hl, hh⟩ := interpolate (lo := fun a => tube (lo a) ε (-δ))
    (hi := fun b => tube (hi b) ε δ) hL (fun a => tube_convex (ha a) _ _)
    (fun b => tube_convex (hb b) _ _) (fun a => tube_nonempty (na a) he _)
    (fun b => tube_nonempty (nb b) he _) (by
      rintro a b u ⟨x, hx, hu, eu⟩ v ⟨z, hz, hv, ev⟩
      rw [eu, ev]
      linarith only [h a b x hx z hz, mul_le_mul_of_nonneg_left (radius_lower hu hv) hL])
  refine ⟨q, d, hf, ?_, ?_⟩
  · intro a x hx u hu
    exact hl a (u, x.2-δ) ⟨x, hx, hu, sub_eq_add_neg _ _⟩
  intro b z hz v hv
  exact hh b (v, z.2+δ) ⟨z, hz, hv, rfl⟩

end ContrastRadius
end

noncomputable section
namespace ContrastConvexLoss

open Finset ContrastInterpolation
open scoped Classical

variable {Y A B : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem max_convex [Fintype A] [Nonempty A] (f : A → Y → ℝ)
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun y => univ.sup' univ_nonempty (fun i => f i y)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  apply sup'_le
  intro i hi
  exact ((hf i).2 hx hy ha hb hab).trans (add_le_add
    (smul_le_smul_of_nonneg_left (le_sup' (fun i => f i x) hi) ha)
    (smul_le_smul_of_nonneg_left (le_sup' (fun i => f i y) hi) hb))

private theorem sum_convex (f : B → Y → ℝ) (s : Finset B)
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun y => ∑ i ∈ s, f i y) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => (hf i).2 hx hy ha hb hab

variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable (q : A → B → Y →ₗ[ℝ] ℝ) (d : A → B → ℝ)

def total (y : Y) := ∑ b, peak q d b y

def other (y : Y) := univ.sup' univ_nonempty (fun c => ∑ b ∈ univ.erase c, peak q d b y)

omit [Fintype B] [Nonempty B] in
theorem peak_convex (b : B) : ConvexOn ℝ Set.univ (peak q d b) := by
  refine max_convex (fun a y => q a b y+d a b) ?_
  intro a
  exact ((q a b).convexOn convex_univ).add (convexOn_const (d a b) convex_univ)

omit [Nonempty B] in
theorem total_convex : ConvexOn ℝ Set.univ (total q d) :=
  sum_convex (peak q d) univ (peak_convex q d)

theorem other_convex : ConvexOn ℝ Set.univ (other q d) :=
  max_convex (fun c y => ∑ b ∈ univ.erase c, peak q d b y)
    (fun c => sum_convex (peak q d) (univ.erase c) (peak_convex q d))

theorem difference (y : Y) : total q d y - other q d y = value q d y := by
  have e (c : B) := sum_erase_add univ (fun b => peak q d b y) (mem_univ c)
  apply le_antisymm
  · obtain ⟨c, hc, hv⟩ := exists_mem_eq_inf' univ_nonempty (fun b => peak q d b y)
    have ho := le_sup' (fun c => ∑ b ∈ univ.erase c, peak q d b y) hc
    unfold total other value
    linarith only [hv, ho, e c]
  obtain ⟨c, _, ho⟩ := exists_mem_eq_sup' univ_nonempty
    (fun c => ∑ b ∈ univ.erase c, peak q d b y)
  unfold total other
  linarith only [ho, e c, value_le q d c y]

def joint (u v : Y → ℝ) (p : Y × ℝ) :=
  max (p.2 + 2*v p.1) (-p.2 + 2*u p.1)

theorem joint_convex {u v : Y → ℝ} (hu : ConvexOn ℝ Set.univ u) (hv : ConvexOn ℝ Set.univ v) :
    ConvexOn ℝ Set.univ (joint u v) := by
  let fst := LinearMap.fst ℝ Y ℝ
  let snd := LinearMap.snd ℝ Y ℝ
  have a := (snd.convexOn convex_univ).add
    ((hv.comp_linearMap fst).smul (show (0 : ℝ) ≤ 2 by norm_num))
  have b := ((-snd).convexOn convex_univ).add
    ((hu.comp_linearMap fst).smul (show (0 : ℝ) ≤ 2 by norm_num))
  exact a.sup b

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem joint_value (u v : Y → ℝ) (y : Y) (t : ℝ) :
    joint u v (y, t) = u y + v y + |t-(u y-v y)| := by
  unfold joint
  simp only
  rcases le_total (u y-v y) t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (by linarith)]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (by linarith)]
  ring

theorem convex_loss : ConvexOn ℝ Set.univ (joint (total q d) (other q d)) :=
  joint_convex (total_convex q d) (other_convex q d)

theorem exact_gap (y : Y) (t : ℝ) :
    joint (total q d) (other q d) (y,t) -
      joint (total q d) (other q d) (y,value q d y) = |t-value q d y| := by
  rw [joint_value, joint_value, difference, sub_self, abs_zero]
  ring

theorem unique (y : Y) (t : ℝ) (ht : t ≠ value q d y) :
    joint (total q d) (other q d) (y,value q d y) <
      joint (total q d) (other q d) (y,t) := by
  rw [← sub_pos, exact_gap]
  exact abs_pos.mpr (sub_ne_zero.mpr ht)

end ContrastConvexLoss
end

noncomputable section
namespace ContrastConic

open ContrastSeparation ContrastInterpolation ContrastRadius ContrastConvexLoss
open scoped Pointwise

variable {Y A : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : A → Set (Y × ℝ)} {L ε : ℝ}

def pairBound (P : A → Set (Y × ℝ)) (L : ℝ) :=
  ∀ a b, ∀ x ∈ P a, ∀ z ∈ P b, x.2-z.2 ≤ L * ‖x.1-z.1‖

def allRadii (P : A → Set (Y × ℝ)) (L : ℝ) (f : Y → ℝ) :=
  ∀ a, ∀ x ∈ P a, ∀ u, |f u - x.2| ≤ L * ‖u-x.1‖

omit [NormedSpace ℝ Y] in
theorem required {f : Y → ℝ} (hf : allRadii P L f) : pairBound P L := by
  intro a b x hx z hz
  have e := abs_le.mp (hf a x hx x.1)
  rw [sub_self, norm_zero, mul_zero] at e
  linarith only [e.1, (abs_le.mp (hf b z hz x.1)).2]

theorem one_radius (he : 0 < ε) (hL : 0 ≤ L)
    (hs : ∀ a, ∀ x ∈ P a, ∀ t : ℝ, 0 < t → t • x ∈ P a)
    {f : Y → ℝ} (hf : robust P P ε (L*ε) f) : pairBound P L := by
  intro a b x hx z hz
  have test (t : ℝ) (ht : 0 < t) (small : t*‖x.1-z.1‖ ≤ 2*ε) :
      t*(x.2-z.2) ≤ 2*(L*ε) := by
    obtain ⟨u,v,hu,hv,eq⟩ := closest (t • x.1) (t • z.1) he.le
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      max_eq_left (sub_nonpos.mpr small), norm_eq_zero, sub_eq_zero] at eq
    subst v
    have h1 : t*x.2-L*ε ≤ f u := hf.1 a _ (hs a x hx t ht) u hu
    have h2 : f u ≤ t*z.2+L*ε := hf.2 b _ (hs b z hz t ht) u hv
    linarith only [h1, h2]
  rcases (norm_nonneg (x.1-z.1)).eq_or_lt with hn | hn
  · rw [← hn, mul_zero]
    by_contra! h
    have hp : 0 < (2*(L*ε)+1)/(x.2-z.2) :=
      div_pos (by nlinarith only [mul_nonneg hL he.le]) h
    have bad := test _ hp (by rw [← hn, mul_zero]; linarith)
    rw [div_mul_cancel₀ _ h.ne'] at bad
    linarith only [bad]
  have hp : 0 < (2*ε)/‖x.1-z.1‖ := div_pos (by linarith) hn
  have prod := div_mul_cancel₀ (2*ε) hn.ne'
  have e := test _ hp prod.le
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm, prod]
  linarith only [e]

variable [Fintype A] [Nonempty A]

theorem homogeneous (hL : 0 ≤ L) (ha : ∀ a, Convex ℝ (P a)) (h0 : ∀ a, 0 ∈ P a)
    (h : pairBound P L) :
    ∃ q : A → A → Y →ₗ[ℝ] ℝ, (∀ a b y, |q a b y| ≤ L * ‖y‖) ∧
      controls L (value q 0) ∧ allRadii P L (value q 0) := by
  have existsQ (a b : A) := dominate ((ha a).sub (ha b))
    ((Set.nonempty_of_mem (h0 a)).sub (Set.nonempty_of_mem (h0 b))) hL (by
      intro p hp
      obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_sub.mp hp
      exact h a b x hx z hz)
  choose q bound using existsQ
  have slope := fun a b => (bound a b).1
  have ok : satisfies P P (value q 0) := by
    apply bounds
    · intro a b x hx
      have e := (bound a b).2 (x-0) (Set.mem_sub.mpr ⟨x, hx, 0, h0 b, rfl⟩)
      simpa using e
    intro a b z hz
    have e := (bound a b).2 (0-z) (Set.mem_sub.mpr ⟨0, h0 a, z, hz, rfl⟩)
    simpa using e
  refine ⟨q, slope, stable 0 slope, ?_⟩
  intro a x hx u
  have eq := le_antisymm (ok.2 a x hx) (ok.1 a x hx)
  simpa only [eq] using stable 0 slope u x.1

theorem transfer (he : 0 < ε) (hL : 0 ≤ L) (ha : ∀ a, Convex ℝ (P a))
    (h0 : ∀ a, 0 ∈ P a) (hs : ∀ a, ∀ x ∈ P a, ∀ t : ℝ, 0 < t → t • x ∈ P a)
    {f : Y → ℝ} (hf : robust P P ε (L*ε) f) :
    ∃ (g : Y → ℝ) (loss : Y × ℝ → ℝ), controls L g ∧ allRadii P L g ∧
      ConvexOn ℝ Set.univ loss ∧ (∀ y t, loss (y,t)-loss (y,g y) = |t-g y|) := by
  obtain ⟨q, _, slope, valid⟩ := homogeneous hL ha h0 (one_radius he hL hs hf)
  exact ⟨value q 0, joint (total q 0) (other q 0), slope, valid, convex_loss q 0, exact_gap q 0⟩

end ContrastConic
end

theorem Conjectures.AiFoundations.ConicRecoveryLoss :
  (by
  classical
  exact ∀ (Y A : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype A] [Nonempty A]
    (P : A → Set (Y × ℝ)) (L ε : ℝ) (f : Y → ℝ), 0 < ε → 0 ≤ L →
    (∀ a, Convex ℝ (P a)) → (∀ a, 0 ∈ P a) →
    (∀ a, ∀ x ∈ P a, ∀ t : ℝ, 0 < t → t • x ∈ P a) →
    (∀ a, ∀ x ∈ P a, ∀ u, ‖u-x.1‖ ≤ ε → x.2-L*ε ≤ f u) →
    (∀ a, ∀ x ∈ P a, ∀ u, ‖u-x.1‖ ≤ ε → f u ≤ x.2+L*ε) →
    ∃ (g : Y → ℝ) (loss : Y × ℝ → ℝ),
      (∀ y z, |g y - g z| ≤ L * ‖y-z‖) ∧
      (∀ a, ∀ x ∈ P a, ∀ u, |g u - x.2| ≤ L * ‖u-x.1‖) ∧
      ConvexOn ℝ Set.univ loss ∧ (∀ y t, loss (y,t)-loss (y,g y) = |t-g y|)) := by
  intro Y A _ _ _ _ P L ε f he hL ha h0 hs hlo hhi
  exact ContrastConic.transfer (P:=P) (f:=f) he hL ha h0 hs ⟨hlo,hhi⟩
