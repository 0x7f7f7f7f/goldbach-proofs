import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Basic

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

theorem Conjectures.AiFoundations.ConvexEnvelopeDecoder :
  (by
  classical
  exact ∀ (Y A B : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
      (lo : A → Set (Y × ℝ)) (hi : B → Set (Y × ℝ)) (L : ℝ),
    0 ≤ L → (∀ a, Convex ℝ (lo a)) → (∀ b, Convex ℝ (hi b)) →
    (∀ a, (lo a).Nonempty) → (∀ b, (hi b).Nonempty) →
    ((∀ a b, ∀ x ∈ lo a, ∀ z ∈ hi b, x.2 - z.2 ≤ L * ‖x.1 - z.1‖) ↔
      ∃ (q : A → B → Y →ₗ[ℝ] ℝ) (d : A → B → ℝ),
        (∀ a b y, |q a b y| ≤ L * ‖y‖) ∧
        let f := fun y => Finset.univ.inf' Finset.univ_nonempty (fun b =>
          Finset.univ.sup' Finset.univ_nonempty (fun a => q a b y + d a b))
        (∀ y z, |f y - f z| ≤ L * ‖y - z‖) ∧
        ((∀ a, ∀ x ∈ lo a, x.2 ≤ f x.1) ∧ (∀ b, ∀ z ∈ hi b, f z.1 ≤ z.2)))) := by
  intro Y A B _ _ _ _ _ _ lo hi L hL ha hb na nb
  constructor
  · exact ContrastInterpolation.interpolate hL ha hb na nb
  · rintro ⟨q, d, _, h, k⟩
    exact ContrastInterpolation.necessary (f := ContrastInterpolation.value q d) h k
