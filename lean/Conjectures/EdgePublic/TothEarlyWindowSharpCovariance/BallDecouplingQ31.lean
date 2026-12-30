import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3

/-!
# Ball-Local Effective-Edge Decoupling and Poisson Binomial Thinning

Establishes the finite-range spatial localization of `isEffEdge`, exact `h`-fold independence of
disjoint ball-local effective-edge indicators under `seqAvg`, and exact Poisson binomial thinning:

1. `edgeBall d l R x` geometry: translation equivariance, coordinate-swap equivariance,
   disjointness when `2 * R < torusDist x y`, and volume bound `(2 * R + 1)^d`.
2. `hopCount`: exact exponential moment `seqAvg (2 ^ hopCount) ≤ exp(2 d a)`, giving
   exponentially small probability that `isEffEdge` differs from its `edgeBall`-local version
   `isEffBallList`.
3. `lambda_ball`: independent of edge `(x, dir)`, close to `lambda_L` within
   `(2 R + 1)^d * exp(2 d a) / 2^K`.
4. `seqAvg_fin_disjoint_prod` and `seqAvg_ball_count_eq_binom`: for `h` pairwise separated edges,
   the ball-local effective count is exact `Binomial(h, lambda_ball)`.
5. `poisson_binom_thinning`: Poisson(`u`) thinned by `Binomial(h, lam)` equals Poisson(`lam * u`).
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3

section BallGeometry

lemma torusDist_symm (d l : ℕ) (x y : X d l) :
    torusDist d (l + 3) x y = torusDist d (l + 3) y x := by
  unfold torusDist zmodDist
  apply Finset.sup_congr rfl; intro i _
  have h1 : y i - x i = -(x i - y i) := by ring
  rw [h1, neg_neg, min_comm]

lemma torusDist_add_right (d l : ℕ) (x y z : X d l) :
    torusDist d (l + 3) (x + z) (y + z) = torusDist d (l + 3) x y := by
  unfold torusDist zmodDist
  apply Finset.sup_congr rfl; intro i _
  have h1 : (x + z) i - (y + z) i = x i - y i := by simp
  rw [h1]

lemma torusDist_eVecT_le_one (d l : ℕ) (x : X d l) (dir : Fin d) :
    torusDist d (l + 3) x (x + NearestArcPrep.eVecT d (l + 3) dir) ≤ 1 := by
  unfold torusDist; rw [Finset.sup_le_iff]; intro i _
  unfold zmodDist
  have hdiff : x i - (x + NearestArcPrep.eVecT d (l + 3) dir) i = -(NearestArcPrep.eVecT d (l + 3) dir i) := by simp
  rw [hdiff, neg_neg]
  apply min_le_of_right_le
  unfold NearestArcPrep.eVecT; split_ifs
  · haveI : Fact (1 < l + 3) := ⟨by omega⟩
    simp [ZMod.val_one]
  · simp

/-- Edges with both endpoints within `ℓ_∞` torus distance `≤ R` of `x`. -/
def edgeBall (d l R : ℕ) (x : X d l) : Finset (E d l) :=
  Finset.univ.filter fun e : E d l =>
    torusDist d (l + 3) x e.1 ≤ R ∧ torusDist d (l + 3) x (e.1 + NearestArcPrep.eVecT d (l + 3) e.2) ≤ R

lemma edgeBall_disjoint_of_dist_gt {d l R : ℕ} {x y : X d l}
    (hgt : 2 * R < torusDist d (l + 3) x y) :
    Disjoint (edgeBall d l R x) (edgeBall d l R y) := by
  rw [Finset.disjoint_left]; intro e hx hy
  simp only [edgeBall, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have htri : torusDist d (l + 3) x y ≤ torusDist d (l + 3) x e.1 + torusDist d (l + 3) e.1 y :=
    torusDist_triangle d (l + 3) x e.1 y
  rw [torusDist_symm d l e.1 y] at htri
  omega

lemma card_dist_le (d l R : ℕ) (x : X d l) :
    (Finset.univ.filter fun y : X d l => torusDist d (l + 3) x y ≤ R).card ≤ (2 * R + 1) ^ d := by
  let S (i : Fin d) : Finset (ZMod (l + 3)) :=
    (Finset.range (2 * R + 1)).image fun k : ℕ => x i + (k : ZMod (l + 3)) - (R : ZMod (l + 3))
  have hsub : (Finset.univ.filter fun y : X d l => torusDist d (l + 3) x y ≤ R) ⊆
      Fintype.piFinset S := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Fintype.mem_piFinset]; intro i
    have hi : zmodDist (l + 3) (x i - y i) ≤ R :=
      (Finset.le_sup (f := fun c : Fin d => zmodDist (l + 3) (x c - y c)) (Finset.mem_univ i)).trans hy
    unfold zmodDist at hi
    rw [Finset.mem_image]
    rcases le_total (x i - y i).val (-(x i - y i)).val with hle | hle
    · rw [min_eq_left hle] at hi
      refine ⟨R - (x i - y i).val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_sub hi, ZMod.natCast_zmod_val]; ring
    · rw [min_eq_right hle] at hi
      refine ⟨R + (-(x i - y i)).val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
  calc (Finset.univ.filter fun y : X d l => torusDist d (l + 3) x y ≤ R).card
      ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ i : Fin d, (S i).card := Fintype.card_piFinset S
    _ ≤ ∏ _i : Fin d, (2 * R + 1) :=
        Finset.prod_le_prod' fun i _ => Finset.card_image_le.trans (by simp)
    _ = (2 * R + 1) ^ d := by simp

lemma edgeBall_translate (d l R : ℕ) (x z : X d l) :
    edgeBall d l R (x + z) = (edgeBall d l R x).image (transEdge z) := by
  ext e
  simp only [edgeBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, transEdge]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(e.1 - z, e.2), ⟨?_, ?_⟩, ?_⟩
    · dsimp only
      have h3 : torusDist d (l + 3) (x + z) ((e.1 - z) + z) = torusDist d (l + 3) x (e.1 - z) :=
        torusDist_add_right d l x (e.1 - z) z
      rw [sub_add_cancel] at h3; omega
    · dsimp only
      have h3 : torusDist d (l + 3) (x + z) (((e.1 - z) + NearestArcPrep.eVecT d (l + 3) e.2) + z) =
          torusDist d (l + 3) x ((e.1 - z) + NearestArcPrep.eVecT d (l + 3) e.2) :=
        torusDist_add_right d l x ((e.1 - z) + NearestArcPrep.eVecT d (l + 3) e.2) z
      have h4 : (e.1 - z) + NearestArcPrep.eVecT d (l + 3) e.2 + z = e.1 + NearestArcPrep.eVecT d (l + 3) e.2 := by
        ext i; simp; ring
      rw [h4] at h3; omega
    · exact Prod.ext (by simp) rfl
  · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [torusDist_add_right d l x e'.1 z]; exact h1
    · have h4 : (e'.1 + z) + NearestArcPrep.eVecT d (l + 3) e'.2 = (e'.1 + NearestArcPrep.eVecT d (l + 3) e'.2) + z := by
        ext i; simp; ring
      rw [h4, torusDist_add_right d l x (e'.1 + NearestArcPrep.eVecT d (l + 3) e'.2) z]; exact h2

/-- Coordinate permutation on vertices `X d l`. -/
def coordSwapX {d l : ℕ} (π : Equiv.Perm (Fin d)) : X d l ≃ X d l where
  toFun x i := x (π i)
  invFun x i := x (π⁻¹ i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Coordinate permutation on edges `E d l`. -/
def coordSwapE {d l : ℕ} (π : Equiv.Perm (Fin d)) : E d l ≃ E d l where
  toFun e := (coordSwapX π e.1, π⁻¹ e.2)
  invFun e := (coordSwapX π⁻¹ e.1, π e.2)
  left_inv e := Prod.ext (by funext i; simp [coordSwapX]) (by simp)
  right_inv e := Prod.ext (by funext i; simp [coordSwapX]) (by simp)

lemma coordSwapX_zero {d l : ℕ} (π : Equiv.Perm (Fin d)) :
    coordSwapX (l := l) π 0 = 0 := by
  funext i; rfl

lemma coordSwapX_add {d l : ℕ} (π : Equiv.Perm (Fin d)) (x y : X d l) :
    coordSwapX π (x + y) = coordSwapX π x + coordSwapX π y := by
  funext i; rfl

lemma coordSwapX_eVecT {d l : ℕ} (π : Equiv.Perm (Fin d)) (dir : Fin d) :
    coordSwapX (l := l) π (NearestArcPrep.eVecT d (l + 3) dir) = NearestArcPrep.eVecT d (l + 3) (π⁻¹ dir) := by
  funext i; simp only [coordSwapX, Equiv.coe_fn_mk, NearestArcPrep.eVecT]
  by_cases h : π i = dir
  · have h' : i = π⁻¹ dir := by rw [← h]; exact (Equiv.symm_apply_apply π i).symm
    rw [if_pos h, if_pos h']
  · have h' : i ≠ π⁻¹ dir := fun heq => h (by rw [heq]; exact Equiv.apply_symm_apply π dir)
    rw [if_neg h, if_neg h']

lemma torusDist_coordSwapX {d l : ℕ} (π : Equiv.Perm (Fin d)) (x y : X d l) :
    torusDist d (l + 3) (coordSwapX π x) (coordSwapX π y) = torusDist d (l + 3) x y := by
  unfold torusDist
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro i _
    exact Finset.le_sup (f := fun c : Fin d => zmodDist (l + 3) (x c - y c)) (Finset.mem_univ (π i))
  · rw [Finset.sup_le_iff]; intro i _
    have h1 := Finset.le_sup (f := fun c : Fin d => zmodDist (l + 3) (coordSwapX π x c - coordSwapX π y c))
      (Finset.mem_univ (π⁻¹ i))
    simpa [coordSwapX] using h1

lemma edgeBall_coordSwapX {d l R : ℕ} (π : Equiv.Perm (Fin d)) (x : X d l) :
    edgeBall d l R (coordSwapX π x) = (edgeBall d l R x).image (coordSwapE π) := by
  ext e
  simp only [edgeBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(coordSwapE π).symm e, ⟨?_, ?_⟩, (coordSwapE π).apply_symm_apply e⟩
    · have h3 := torusDist_coordSwapX π x ((coordSwapE π).symm e).1
      have h4 : coordSwapX π ((coordSwapE π).symm e).1 = e.1 := by
        funext i; simp [coordSwapE, coordSwapX]
      rw [h4] at h3; omega
    · have h3 := torusDist_coordSwapX π x
        (((coordSwapE π).symm e).1 + NearestArcPrep.eVecT d (l + 3) ((coordSwapE π).symm e).2)
      have h4 : coordSwapX π (((coordSwapE π).symm e).1 + NearestArcPrep.eVecT d (l + 3) ((coordSwapE π).symm e).2) =
          e.1 + NearestArcPrep.eVecT d (l + 3) e.2 := by
        rw [coordSwapX_add, coordSwapX_eVecT]
        funext i; simp [coordSwapE, coordSwapX]
      rw [h4] at h3; omega
  · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change torusDist d (l + 3) (coordSwapX π x) (coordSwapX π e'.1) ≤ R
      rw [torusDist_coordSwapX]; exact h1
    · change torusDist d (l + 3) (coordSwapX π x) (coordSwapX π e'.1 + NearestArcPrep.eVecT d (l + 3) (π⁻¹ e'.2)) ≤ R
      rw [← coordSwapX_eVecT, ← coordSwapX_add, torusDist_coordSwapX]; exact h2

lemma step_coordSwapE {d l : ℕ} (π : Equiv.Perm (Fin d)) (e : E d l) :
    step d l (coordSwapE π e) = coordSwapX π * step d l e * (coordSwapX π)⁻¹ := by
  have h1 : (fun i => coordSwapX π e.1 i + if i = π⁻¹ e.2 then (1 : ZMod (l + 3)) else 0) =
      coordSwapX π (fun i => e.1 i + if i = e.2 then 1 else 0) := by
    have h2 : (fun i => e.1 i + if i = e.2 then (1 : ZMod (l + 3)) else 0) =
        e.1 + NearestArcPrep.eVecT d (l + 3) e.2 := by funext i; simp [NearestArcPrep.eVecT]
    have h3 : (fun i => coordSwapX π e.1 i + if i = π⁻¹ e.2 then (1 : ZMod (l + 3)) else 0) =
        coordSwapX π e.1 + NearestArcPrep.eVecT d (l + 3) (π⁻¹ e.2) := by funext i; simp [NearestArcPrep.eVecT]
    rw [h2, h3, coordSwapX_add, coordSwapX_eVecT]
  have hstep : step d l (coordSwapE π e) =
      Equiv.swap (coordSwapX π e.1) (coordSwapX π (fun i => e.1 i + if i = e.2 then 1 else 0)) := by
    unfold step
    change Equiv.swap (coordSwapX π e.1)
      (fun i => coordSwapX π e.1 i + if i = π⁻¹ e.2 then 1 else 0) = _
    rw [h1]
  rw [hstep]
  apply Equiv.ext; intro x
  simp only [step, Equiv.Perm.mul_apply]
  set y := (coordSwapX π)⁻¹ x
  have hx : x = coordSwapX π y := ((coordSwapX π).apply_symm_apply x).symm
  rw [hx]
  by_cases hA : y = e.1
  · rw [hA, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hB : y = (fun i => e.1 i + if i = e.2 then (1 : ZMod (l + 3)) else 0)
    · rw [hB, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hA hB,
        Equiv.swap_apply_of_ne_of_ne (fun h => hA ((coordSwapX π).injective h))
          (fun h => hB ((coordSwapX π).injective h))]

lemma list_prod_coordSwapE {d l : ℕ} (π : Equiv.Perm (Fin d)) (L : List (E d l)) :
    ((L.map (coordSwapE π)).map (step d l)).prod =
      coordSwapX π * (L.map (step d l)).prod * (coordSwapX π)⁻¹ := by
  induction L with
  | nil => simp
  | cons e tl ih =>
    simp only [List.map_cons, List.prod_cons, ih, step_coordSwapE]
    group

lemma isEffEdge_conj_iff {d l a_h : ℕ} (σ ρ : Equiv.Perm (X d l)) (e e' : E d l)
    (h1 : ρ e.1 = e'.1) (h2 : ρ (e.1 + NearestArcPrep.eVecT d (l + 3) e.2) = e'.1 + NearestArcPrep.eVecT d (l + 3) e'.2) :
    isEffEdge d l a_h (ρ * σ * ρ⁻¹) e' ↔ isEffEdge d l a_h σ e := by
  have hiter : ∀ (j : ℕ) (x : X d l),
      ((ρ * σ * ρ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[j] (ρ x) =
      ρ ((σ : X d l → X d l)^[j] x) := by
    intro j x; induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [Equiv.Perm.mul_apply]
  unfold isEffEdge; dsimp only
  rw [← h2, ← h1, len_conj d l σ ρ e.1, len_conj d l σ ρ (e.1 + NearestArcPrep.eVecT d (l + 3) e.2)]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, fun j hj1 hja => ?_⟩
    obtain ⟨hxy, hyx⟩ := hc j hj1 hja
    simp_rw [hiter] at hxy hyx
    exact ⟨fun h => hxy (congrArg ρ h), fun h => hyx (congrArg ρ h)⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, fun j hj1 hja => ?_⟩
    obtain ⟨hxy, hyx⟩ := hc j hj1 hja
    simp_rw [hiter]
    exact ⟨fun h => hxy (ρ.injective h), fun h => hyx (ρ.injective h)⟩

end BallGeometry

section HopCountLocalization

/-- Computable test for whether edge `e` touches vertex `z`. -/
def edgeTouches {d l : ℕ} (z : X d l) (e : E d l) : Bool :=
  decide (z = e.1 ∨ z = e.1 + NearestArcPrep.eVecT d (l + 3) e.2)

lemma step_apply_of_not_touches {d l : ℕ} {z : X d l} {e : E d l} (h : edgeTouches z e = false) :
    step d l e z = z := by
  unfold edgeTouches at h
  rw [decide_eq_false_iff_not, not_or] at h
  unfold step
  have h2 : (fun i => e.1 i + if i = e.2 then (1 : ZMod (l + 3)) else 0) =
      e.1 + NearestArcPrep.eVecT d (l + 3) e.2 := by funext i; simp [NearestArcPrep.eVecT]
  rw [h2]
  exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

lemma torusDist_step_le_one {d l : ℕ} (e : E d l) (z : X d l) :
    torusDist d (l + 3) z (step d l e z) ≤ 1 := by
  unfold step
  have h2 : (fun i => e.1 i + if i = e.2 then (1 : ZMod (l + 3)) else 0) =
      e.1 + NearestArcPrep.eVecT d (l + 3) e.2 := by funext i; simp [NearestArcPrep.eVecT]
  rw [h2]
  by_cases h1 : z = e.1
  · subst h1; rw [Equiv.swap_apply_left]; exact torusDist_eVecT_le_one d l e.1 e.2
  · by_cases h3 : z = e.1 + NearestArcPrep.eVecT d (l + 3) e.2
    · subst h3; rw [Equiv.swap_apply_right, torusDist_symm]
      exact torusDist_eVecT_le_one d l e.1 e.2
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h3]
      unfold torusDist zmodDist
      simp

lemma card_edgeTouches_le {d l : ℕ} (z : X d l) :
    (Finset.univ.filter fun e : E d l => edgeTouches z e = true).card ≤ 2 * d := by
  let S₁ : Finset (E d l) := Finset.univ.image fun j : Fin d => (z, j)
  let S₂ : Finset (E d l) := Finset.univ.image fun j : Fin d => (z - NearestArcPrep.eVecT d (l + 3) j, j)
  have hsub : (Finset.univ.filter fun e : E d l => edgeTouches z e = true) ⊆ S₁ ∪ S₂ := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeTouches, decide_eq_true_eq] at he
    rw [Finset.mem_union]
    rcases he with h1 | h2
    · left; exact Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, by cases e; simp [h1]⟩
    · right; exact Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, by
        cases e with
        | mk x j =>
          dsimp only at h2 ⊢
          ext c; · simp [h2]
          · rfl⟩
  calc (Finset.univ.filter fun e : E d l => edgeTouches z e = true).card
      ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ d + d := Nat.add_le_add
        (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))
    _ = 2 * d := by omega

/-- Number of edges in `L` that actually touch the trajectory of `z` under `(L.map step).prod`. -/
def hopCount {d l : ℕ} : List (E d l) → X d l → ℕ
  | [], _ => 0
  | e :: tl, z =>
      hopCount tl z + if edgeTouches ((tl.map (step d l)).prod z) e then 1 else 0

lemma torusDist_prod_le_hopCount {d l : ℕ} (L : List (E d l)) (z : X d l) :
    torusDist d (l + 3) z ((L.map (step d l)).prod z) ≤ hopCount L z := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Equiv.Perm.one_apply, hopCount]
    unfold torusDist zmodDist; simp
  | cons e tl ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hopCount]
    set y := (tl.map (step d l)).prod z
    cases ht : edgeTouches y e
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [step_apply_of_not_touches ht]; exact ih
    · simp only [↓reduceIte]
      have htri := torusDist_triangle d (l + 3) z y (step d l e y)
      have h1 := torusDist_step_le_one e y
      omega

/-- Core localization lemma: if `torusDist e₀.1 z + hopCount L z < R`, then `z` is mapped
identically by the full edge list `L` and by its restriction to `edgeBall d l R e₀.1`. -/
lemma prod_eq_filter_edgeBall_of_hopCount {d l R : ℕ} (e₀ : E d l) (L : List (E d l)) (z : X d l)
    (hfit : torusDist d (l + 3) e₀.1 z + hopCount L z < R) :
    ((L.map (step d l)).prod) z =
      (((L.filter fun e => decide (e ∈ edgeBall d l R e₀.1)).map (step d l)).prod) z := by
  induction L with
  | nil => rfl
  | cons e tl ih =>
    have hhop_le : hopCount tl z ≤ hopCount (e :: tl) z := by
      simp only [hopCount]; omega
    have htl_eq := ih (by omega)
    let y := (tl.map (step d l)).prod z
    have hy_dist : torusDist d (l + 3) e₀.1 y < R := by
      have htri := torusDist_triangle d (l + 3) e₀.1 z y
      have hhop := torusDist_prod_le_hopCount tl z
      dsimp only [y] at htri ⊢; omega
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, List.filter_cons]
    by_cases hmem : e ∈ edgeBall d l R e₀.1
    · simp only [hmem, decide_true, ↓reduceIte, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, htl_eq]
    · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← htl_eq]
      have hnt : edgeTouches y e = false := by
        cases hval : edgeTouches y e
        · rfl
        · exfalso; apply hmem
          simp only [edgeTouches, decide_eq_true_eq] at hval
          simp only [edgeBall, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hval with hye | hye
          · rw [← hye]
            refine ⟨by omega, ?_⟩
            have htri := torusDist_triangle d (l + 3) e₀.1 y (y + NearestArcPrep.eVecT d (l + 3) e.2)
            have h1 := torusDist_eVecT_le_one d l y e.2
            omega
          · refine ⟨?_, by rw [← hye]; omega⟩
            have htri := torusDist_triangle d (l + 3) e₀.1 y e.1
            have h1 : torusDist d (l + 3) y e.1 ≤ 1 := by
              rw [hye, torusDist_symm]; exact torusDist_eVecT_le_one d l e.1 e.2
            omega
      exact step_apply_of_not_touches hnt

/-- Exact exponential-moment upper bound on `2 ^ hopCount` for fixed sequence length `n`. -/
lemma sum_two_pow_hopCount_le (d l n : ℕ) (z : X d l) :
    ∑ w : Fin n → E d l, (2 : ℝ) ^ (hopCount ((List.finRange n).map w) z) ≤
      ((d * V d l + 2 * d : ℕ) : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [hopCount]
  | succ m ih =>
    let eqv : (E d l × (Fin m → E d l)) ≃ (Fin (m + 1) → E d l) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun i => w i.succ)
        left_inv := fun p => Prod.ext rfl (by funext i; simp)
        right_inv := fun w => by
          funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type_right]
    have hstep_sum : ∀ tl : Fin m → E d l,
        ∑ e : E d l, (2 : ℝ) ^ (hopCount ((List.finRange (m + 1)).map (Fin.cons e tl)) z) ≤
        ((d * V d l + 2 * d : ℕ) : ℝ) * (2 : ℝ) ^ (hopCount ((List.finRange m).map tl) z) := by
      intro tl
      have hlist : ∀ e : E d l,
          (List.finRange (m + 1)).map (Fin.cons e tl) = e :: (List.finRange m).map tl := fun e => by
        rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
      set y := (((List.finRange m).map tl).map (step d l)).prod z
      have hrew : ∀ e : E d l,
          (2 : ℝ) ^ (hopCount ((List.finRange (m + 1)).map (Fin.cons e tl)) z) =
          (2 : ℝ) ^ (hopCount ((List.finRange m).map tl) z) *
            (if edgeTouches y e then (2 : ℝ) else 1) := by
        intro e
        rw [hlist e, hopCount]
        cases edgeTouches y e <;> simp [pow_succ]
      simp_rw [hrew, ← Finset.mul_sum]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hsplit : ∑ e : E d l, (if edgeTouches y e then (2 : ℝ) else 1) =
          (Fintype.card (E d l) : ℝ) +
            ((Finset.univ.filter fun e : E d l => edgeTouches y e = true).card : ℝ) := by
        have hpt : ∀ e : E d l, (if edgeTouches y e then (2 : ℝ) else 1) =
            (1 : ℝ) + if edgeTouches y e = true then (1 : ℝ) else 0 := by
          intro e; cases edgeTouches y e <;> norm_num
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsplit, card_E]
      have hcard : ((Finset.univ.filter fun e : E d l => edgeTouches y e = true).card : ℝ) ≤
          (2 * d : ℕ) := by exact_mod_cast card_edgeTouches_le y
      push_cast at hcard ⊢
      linarith
    calc ∑ tl : Fin m → E d l, ∑ e : E d l,
            (2 : ℝ) ^ (hopCount ((List.finRange (m + 1)).map (Fin.cons e tl)) z)
        ≤ ∑ tl : Fin m → E d l,
            ((d * V d l + 2 * d : ℕ) : ℝ) * (2 : ℝ) ^ (hopCount ((List.finRange m).map tl) z) :=
          Finset.sum_le_sum fun tl _ => hstep_sum tl
      _ = ((d * V d l + 2 * d : ℕ) : ℝ) *
            ∑ tl : Fin m → E d l, (2 : ℝ) ^ (hopCount ((List.finRange m).map tl) z) := by
          rw [← Finset.mul_sum]
      _ ≤ ((d * V d l + 2 * d : ℕ) : ℝ) * ((d * V d l + 2 * d : ℕ) : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ = ((d * V d l + 2 * d : ℕ) : ℝ) ^ (m + 1) := by rw [pow_succ']

/-- Markov tail bound: `P_{seqAvg}(hopCount L z ≥ K) ≤ exp(2 d a) / 2^K`. -/
lemma prob_hopCount_ge_le {d l : ℕ} {a : ℝ} (ha : 0 ≤ a) (z : X d l) (K : ℕ) :
    seqAvg d l a (fun n w => if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) ≤
      Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K := by
  unfold seqAvg
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  let M : ℝ := ((d * V d l + 2 * d : ℕ) : ℝ)
  have hterm : ∀ n : ℕ,
      a ^ n / (n.factorial : ℝ) *
        (∑ w : Fin n → E d l, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) ≤
      (1 / (2 : ℝ) ^ K) * ((a * M) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hsum : ∑ w : Fin n → E d l, (if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) ≤
        (1 / (2 : ℝ) ^ K) * M ^ n := by
      have h1 : ∑ w : Fin n → E d l, (if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) ≤
          ∑ w : Fin n → E d l, (1 / (2 : ℝ) ^ K) * (2 : ℝ) ^ (hopCount ((List.finRange n).map w) z) := by
        apply Finset.sum_le_sum; intro w _
        split_ifs with hK
        · rw [one_div_mul_eq_div, one_le_div h2K_pos]
          exact pow_le_pow_right₀ (by norm_num) hK
        · positivity
      rw [← Finset.mul_sum] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (sum_two_pow_hopCount_le d l n z) (by positivity))
    calc a ^ n / (n.factorial : ℝ) *
          (∑ w : Fin n → E d l, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0)
        ≤ a ^ n / (n.factorial : ℝ) * ((1 / (2 : ℝ) ^ K) * M ^ n) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 / (2 : ℝ) ^ K) * ((a * M) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
  have hs1 : Summable (fun n : ℕ => a ^ n / (n.factorial : ℝ) *
      ∑ w : Fin n → E d l, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) :=
    summable_seqAvg_of_bounded d l a _ (B := 1) (by norm_num) (fun _ _ => by split_ifs <;> norm_num)
  have hs2 : Summable (fun n : ℕ => (1 / (2 : ℝ) ^ K) * ((a * M) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (a * M)).mul_left _
  have htsum := hs1.tsum_le_tsum hterm hs2
  have hexp_sum : ∑' n : ℕ, (a * M) ^ n / (n.factorial : ℝ) = Real.exp (a * M) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, hexp_sum] at htsum
  calc Real.exp (-(d : ℝ) * (V d l : ℝ) * a) *
        (∑' n : ℕ, a ^ n / (n.factorial : ℝ) *
          ∑ w : Fin n → E d l, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0)
      ≤ Real.exp (-(d : ℝ) * (V d l : ℝ) * a) * ((1 / (2 : ℝ) ^ K) * Real.exp (a * M)) :=
        mul_le_mul_of_nonneg_left htsum (Real.exp_pos _).le
    _ = (Real.exp (-(d : ℝ) * (V d l : ℝ) * a) * Real.exp (a * M)) / (2 : ℝ) ^ K := by ring
    _ = Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K := by
        rw [← Real.exp_add]; congr 2; dsimp only [M]; push_cast; ring

/-- Local ball effective-edge predicate evaluated on a restricted list `L`. -/
def isEffBallList (d l a_h : ℕ) (e : E d l) (L : List (E d l)) : Prop :=
  isEffEdge d l a_h ((L.map (step d l)).prod) e

lemma lt_len_iff_iter_ne {d l a_h : ℕ} (σ : Equiv.Perm (X d l)) (x : X d l) :
    a_h < len d l σ x ↔ ∀ j : ℕ, 1 ≤ j → j ≤ a_h → (σ : X d l → X d l)^[j] x ≠ x := by
  obtain ⟨hpos, _, hper, hmin⟩ := len_spec d l σ x
  constructor
  · intro hlt j hj1 hja heq
    exact hmin j (by omega) (by omega) heq
  · intro hne
    by_contra hle; push Not at hle
    exact hne (len d l σ x) hpos hle hper

/-- Deterministic localization: if every vertex in the `R`-ball around `e₀.1` has `hopCount < K`
and `1 + (a_h + 1) * K < R`, then `isEffEdge` agrees with `isEffBallList`. -/
lemma isEffEdge_iff_isEffBallList_of_hopCount {d l R a_h K : ℕ} (e₀ : E d l) (L : List (E d l))
    (hfit : 1 + (a_h + 1) * K < R)
    (hK : ∀ z : X d l, torusDist d (l + 3) e₀.1 z < R → hopCount L z < K) :
    isEffEdge d l a_h ((L.map (step d l)).prod) e₀ ↔
      isEffBallList d l a_h e₀ (L.filter fun e => decide (e ∈ edgeBall d l R e₀.1)) := by
  set σ : Equiv.Perm (X d l) := (L.map (step d l)).prod
  set σB : Equiv.Perm (X d l) := ((L.filter fun e => decide (e ∈ edgeBall d l R e₀.1)).map (step d l)).prod
  have hwalk : ∀ (v : X d l) (dv : ℕ), torusDist d (l + 3) e₀.1 v ≤ dv →
      dv + (a_h + 1) * K < R →
      ∀ j : ℕ, j ≤ a_h →
        (σ : X d l → X d l)^[j] v = (σB : X d l → X d l)^[j] v ∧
        torusDist d (l + 3) e₀.1 ((σ : X d l → X d l)^[j] v) ≤ dv + j * K := by
    intro v dv hdv hdvfit j hj
    induction j with
    | zero => exact ⟨rfl, by simpa using hdv⟩
    | succ j ih =>
      obtain ⟨heq, hdist⟩ := ih (by omega)
      let z := (σ : X d l → X d l)^[j] v
      have hdist_z : torusDist d (l + 3) e₀.1 z ≤ dv + j * K := hdist
      have hjk_le : (j + 1) * K ≤ (a_h + 1) * K := Nat.mul_le_mul_right K (by omega)
      have hmul : (j + 1) * K = j * K + K := by ring
      have hz_lt : torusDist d (l + 3) e₀.1 z < R := by omega
      have hz_hop : hopCount L z < K := hK z hz_lt
      have hfit_z : torusDist d (l + 3) e₀.1 z + hopCount L z < R := by omega
      have hstep_eq : σ z = σB z := prod_eq_filter_edgeBall_of_hopCount e₀ L z hfit_z
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← heq]; exact hstep_eq
      · rw [Function.iterate_succ_apply']
        change torusDist d (l + 3) e₀.1 (σ z) ≤ dv + (j + 1) * K
        have htri := torusDist_triangle d (l + 3) e₀.1 z (σ z)
        have hhop : torusDist d (l + 3) z (σ z) ≤ hopCount L z := torusDist_prod_le_hopCount L z
        omega
  have hu := hwalk e₀.1 0 (by unfold torusDist zmodDist; simp) (by omega)
  have hv := hwalk (e₀.1 + NearestArcPrep.eVecT d (l + 3) e₀.2) 1 (torusDist_eVecT_le_one d l e₀.1 e₀.2) hfit
  unfold isEffBallList isEffEdge; dsimp only
  rw [lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σB, lt_len_iff_iter_ne σB]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j hj1 hja => ?_, fun j hj1 hja => ?_, fun j hj1 hja => ?_⟩
    · rw [← (hu j hja).1]; exact h1 j hj1 hja
    · rw [← (hv j hja).1]; exact h2 j hj1 hja
    · rw [← (hu j hja).1, ← (hv j hja).1]; exact h3 j hj1 hja
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j hj1 hja => ?_, fun j hj1 hja => ?_, fun j hj1 hja => ?_⟩
    · rw [(hu j hja).1]; exact h1 j hj1 hja
    · rw [(hv j hja).1]; exact h2 j hj1 hja
    · rw [(hu j hja).1, (hv j hja).1]; exact h3 j hj1 hja

open Classical in
/-- Probability that `isEffEdge` differs from `isEffBallList` at edge `e₀`. -/
theorem prob_isEffEdge_ne_ball_le {d l R a_h K : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hfit : 1 + (a_h + 1) * K < R) (e₀ : E d l) :
    seqAvg d l a (fun n w =>
      if (isEffEdge d l a_h (net d l n w) e₀ ↔
          isEffBallList d l a_h e₀ (subseqIn (edgeBall d l R e₀.1) n w))
      then (0 : ℝ) else 1) ≤
      ((2 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K := by
  let B : Finset (X d l) := Finset.univ.filter fun z : X d l => torusDist d (l + 3) e₀.1 z ≤ R
  have hpt : ∀ (n : ℕ) (w : Fin n → E d l),
      (if (isEffEdge d l a_h (net d l n w) e₀ ↔
          isEffBallList d l a_h e₀ (subseqIn (edgeBall d l R e₀.1) n w))
       then (0 : ℝ) else 1) ≤
      ∑ z ∈ B, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0 := by
    intro n w
    by_cases hiff : isEffEdge d l a_h (net d l n w) e₀ ↔
        isEffBallList d l a_h e₀ (subseqIn (edgeBall d l R e₀.1) n w)
    · rw [if_pos hiff]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [if_neg hiff]
      have hfail : ¬ ∀ z : X d l, torusDist d (l + 3) e₀.1 z < R →
          hopCount ((List.finRange n).map w) z < K := by
        intro hall
        have heq := isEffEdge_iff_isEffBallList_of_hopCount (R := R) (a_h := a_h) (K := K)
          e₀ ((List.finRange n).map w) hfit hall
        have hnet : (((List.finRange n).map w).map (step d l)).prod = net d l n w := by
          unfold net; rw [List.map_map]; rfl
        rw [hnet] at heq
        exact hiff heq
      push Not at hfail
      obtain ⟨z, hzR, hzK⟩ := hfail
      have hzB : z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hzR⟩
      calc (1 : ℝ) = (if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) := by
            rw [if_pos hzK]
        _ ≤ ∑ y ∈ B, if K ≤ hopCount ((List.finRange n).map w) y then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun y => if K ≤ hopCount ((List.finRange n).map w) y then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hzB
  have hle := seqAvg_le_seqAvg d l ha (B := max 1 (B.card : ℝ)) (le_trans zero_le_one (le_max_left _ _))
    (fun _ _ => by split_ifs <;> simp)
    (fun n w => by
      have hnn : 0 ≤ ∑ z ∈ B, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      rw [abs_of_nonneg hnn]
      calc (∑ z ∈ B, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0)
          ≤ ∑ _z ∈ B, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (B.card : ℝ) := by simp
        _ ≤ max 1 (B.card : ℝ) := le_max_right _ _)
    hpt
  have hsum_eq : seqAvg d l a (fun n w =>
      ∑ z ∈ B, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) =
      ∑ z ∈ B, seqAvg d l a (fun n w =>
        if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) := by
    induction B using Finset.induction with
    | empty => simp [seqAvg_const]
    | @insert z s hzs ih =>
      simp_rw [Finset.sum_insert hzs]
      rw [seqAvg_add d l a (B := max 1 (s.card : ℝ)) (le_trans zero_le_one (le_max_left _ _))
        (fun _ _ => by split_ifs <;> simp)
        (fun n w => by
          have hnn : 0 ≤ ∑ y ∈ s, if K ≤ hopCount ((List.finRange n).map w) y then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          rw [abs_of_nonneg hnn]
          calc (∑ y ∈ s, if K ≤ hopCount ((List.finRange n).map w) y then (1 : ℝ) else 0)
              ≤ ∑ _y ∈ s, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = (s.card : ℝ) := by simp
            _ ≤ max 1 (s.card : ℝ) := le_max_right _ _), ih]
  rw [hsum_eq] at hle
  have hbd : ∑ z ∈ B, seqAvg d l a (fun n w =>
        if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) ≤
      (B.card : ℝ) * (Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K) := by
    calc ∑ z ∈ B, seqAvg d l a (fun n w =>
            if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0)
        ≤ ∑ _z ∈ B, Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K :=
          Finset.sum_le_sum fun z _ => prob_hopCount_ge_le ha z K
      _ = (B.card : ℝ) * (Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hBcard : (B.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d := by
    have h1 : B.card ≤ (2 * R + 1) ^ d := card_dist_le d l R e₀.1
    exact_mod_cast h1
  calc _ ≤ (B.card : ℝ) * (Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K) := hle.trans hbd
    _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d * (Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_right hBcard (by positivity)
    _ = ((2 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K := by ring

end HopCountLocalization

section BallRateAndThinning

open Classical in
open Classical in
/-- Ball-local effective-edge probability at the canonical edge `(0, e_0)`. -/
noncomputable def lambda_ball (d l : ℕ) (hd1 : 1 ≤ d) (R a_h : ℕ) (a : ℝ) : ℝ :=
  seqAvg d l a (fun n w =>
    if isEffBallList d l a_h (0, ⟨0, hd1⟩) (subseqIn (edgeBall d l R 0) n w) then (1 : ℝ) else 0)

open Classical in
lemma lambda_ball_bounds {d l : ℕ} (hd1 : 1 ≤ d) (R a_h : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ lambda_ball d l hd1 R a_h a ∧ lambda_ball d l hd1 R a_h a ≤ 1 := by
  unfold lambda_ball
  constructor
  · conv_lhs => rw [← seqAvg_const d l a 0]
    exact seqAvg_le_seqAvg d l ha (B := 1) (by norm_num) (fun _ _ => by norm_num)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
  · conv_rhs => rw [← seqAvg_const d l a 1]
    exact seqAvg_le_seqAvg d l ha (B := 1) (by norm_num)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by norm_num)
      (fun _ _ => by split_ifs <;> norm_num)

lemma seqAvg_relabel {d l : ℕ} (α : E d l ≃ E d l) (a : ℝ) (φ : ∀ n : ℕ, (Fin n → E d l) → ℝ) :
    seqAvg d l a (fun n w => φ n (fun i => α (w i))) = seqAvg d l a φ := by
  unfold seqAvg
  congr 1; apply tsum_congr; intro n; congr 1
  let eFn : (Fin n → E d l) ≃ (Fin n → E d l) := Equiv.arrowCongr (Equiv.refl _) α
  exact Equiv.sum_comp eFn (φ n)

private lemma list_prod_transEdge {d l : ℕ} (z : X d l) (L : List (E d l)) :
    ((L.map (transEdge z)).map (step d l)).prod =
      Equiv.addRight z * (L.map (step d l)).prod * (Equiv.addRight z)⁻¹ := by
  induction L with
  | nil => apply Equiv.ext; intro x; simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hst : step d l (transEdge z a) =
        Equiv.addRight z * step d l a * (Equiv.addRight z)⁻¹ := by
      apply Equiv.ext; intro x; simp [step_transEdge]
    rw [hst]; simp only [mul_assoc, inv_mul_cancel_left]

open Classical in
/-- Translation + coordinate-swap invariance: every edge `e : E d l` has the exact same
ball-local effective probability `lambda_ball d l hd1 R a_h a`. -/
lemma lambda_ball_eq_any_edge {d l : ℕ} (hd1 : 1 ≤ d) (R a_h : ℕ) (a : ℝ) (e : E d l) :
    seqAvg d l a (fun n w =>
      if isEffBallList d l a_h e (subseqIn (edgeBall d l R e.1) n w) then (1 : ℝ) else 0) =
    lambda_ball d l hd1 R a_h a := by
  let π : Equiv.Perm (Fin d) := Equiv.swap ⟨0, hd1⟩ e.2
  let α : E d l ≃ E d l := (transEdgeEquiv (-e.1)).trans (coordSwapE π)
  have hα_ball : ∀ e' : E d l, e' ∈ edgeBall d l R e.1 ↔ α e' ∈ edgeBall d l R 0 := by
    intro e'
    have h1 : edgeBall d l R 0 = (edgeBall d l R e.1).image (transEdge (-e.1)) := by
      simpa using edgeBall_translate d l R e.1 (-e.1)
    have h2 : edgeBall d l R 0 = (edgeBall d l R 0).image (coordSwapE π) := by
      simpa [coordSwapX_zero] using edgeBall_coordSwapX (R := R) π (0 : X d l)
    constructor
    · intro hmem
      have ht : transEdge (-e.1) e' ∈ edgeBall d l R 0 := by
        rw [h1]; exact Finset.mem_image_of_mem _ hmem
      rw [h2]; exact Finset.mem_image_of_mem _ ht
    · intro hmem
      rw [h2] at hmem; rcases Finset.mem_image.mp hmem with ⟨e1, he1, heq1⟩
      have heq' : e1 = transEdge (-e.1) e' := (coordSwapE π).injective heq1
      rw [heq', h1] at he1
      rcases Finset.mem_image.mp he1 with ⟨e2, he2, heq2⟩
      have heq'' : e2 = e' := (transEdgeEquiv (-e.1)).injective heq2
      rwa [← heq'']
  have hsub : ∀ (n : ℕ) (w : Fin n → E d l),
      subseqIn (edgeBall d l R 0) n (fun i => α (w i)) =
      (subseqIn (edgeBall d l R e.1) n w).map α := by
    intro n w
    unfold subseqIn
    have hmap : (List.finRange n).map (fun i => α (w i)) = ((List.finRange n).map w).map α := by
      rw [List.map_map]; rfl
    rw [hmap, List.filter_map]
    congr 1; apply List.filter_congr; intro e' _
    simp [Function.comp, hα_ball e']
  have hprod : ∀ L : List (E d l),
      ((L.map α).map (step d l)).prod =
      (coordSwapX π * Equiv.addRight (-e.1)) * (L.map (step d l)).prod *
        (coordSwapX π * Equiv.addRight (-e.1))⁻¹ := by
    intro L
    have h1 : L.map α = (L.map (transEdge (-e.1))).map (coordSwapE π) := by
      rw [List.map_map]; rfl
    rw [h1, list_prod_coordSwapE, list_prod_transEdge]
    rw [mul_inv_rev]; simp only [mul_assoc]
  have heff : ∀ (n : ℕ) (w : Fin n → E d l),
      isEffBallList d l a_h (0, ⟨0, hd1⟩) (subseqIn (edgeBall d l R 0) n (fun i => α (w i))) ↔
      isEffBallList d l a_h e (subseqIn (edgeBall d l R e.1) n w) := by
    intro n w
    rw [hsub n w]
    unfold isEffBallList
    rw [hprod]
    let ρ : Equiv.Perm (X d l) := coordSwapX π * Equiv.addRight (-e.1)
    have hρ1 : ρ e.1 = 0 := by
      dsimp only [ρ, Equiv.Perm.mul_apply, Equiv.coe_addRight]
      simp [coordSwapX_zero]
    have hρ2 : ρ (e.1 + NearestArcPrep.eVecT d (l + 3) e.2) = 0 + NearestArcPrep.eVecT d (l + 3) ⟨0, hd1⟩ := by
      dsimp only [ρ, Equiv.Perm.mul_apply, Equiv.coe_addRight]
      have hadd : e.1 + NearestArcPrep.eVecT d (l + 3) e.2 + -e.1 = NearestArcPrep.eVecT d (l + 3) e.2 := by ext i; simp
      rw [hadd, coordSwapX_eVecT, zero_add]
      congr 1; simp [π]
    exact isEffEdge_conj_iff _ ρ e (0, ⟨0, hd1⟩) hρ1 hρ2
  unfold lambda_ball
  conv_rhs => rw [← seqAvg_relabel α a]
  apply congrArg (seqAvg d l a); funext n w
  exact if_congr (heff n w).symm rfl rfl

/-- Difference between `lambda_ball` and global `lambda_L` is exponentially small in `K`. -/
lemma abs_lambda_ball_sub_lambda_L_le {d l R K : ℕ} (hd1 : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a)
    (hfit : 1 + (a_loc l + 1) * K < R) :
    |lambda_ball d l hd1 R (a_loc l) a - lambda_L d l hd1 a| ≤
      ((2 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K := by
  classical
  unfold lambda_ball lambda_L
  rw [avg_eq_seqAvg]
  set e₀ : E d l := (0, ⟨0, hd1⟩)
  rw [← seqAvg_sub d l a (B := 1) (by norm_num)
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)]
  have habs_pt : ∀ (n : ℕ) (w : Fin n → E d l),
      |(if isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w) then (1 : ℝ) else 0) -
       (if isEffEdge d l (a_loc l) (net d l n w) e₀ then (1 : ℝ) else 0)| ≤
      if (isEffEdge d l (a_loc l) (net d l n w) e₀ ↔
          isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w))
      then (0 : ℝ) else 1 := by
    intro n w
    by_cases h1 : isEffEdge d l (a_loc l) (net d l n w) e₀ <;>
    by_cases h2 : isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w) <;>
    simp [h1, h2]
  have hle_pos : seqAvg d l a (fun n w =>
      (if isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w) then (1 : ℝ) else 0) -
      (if isEffEdge d l (a_loc l) (net d l n w) e₀ then (1 : ℝ) else 0)) ≤
      seqAvg d l a (fun n w =>
        if (isEffEdge d l (a_loc l) (net d l n w) e₀ ↔
            isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w))
        then (0 : ℝ) else 1) :=
    seqAvg_le_seqAvg d l ha (B := 2) (by norm_num)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
      (fun n w => (le_abs_self _).trans (habs_pt n w))
  have hle_neg : -seqAvg d l a (fun n w =>
      (if isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w) then (1 : ℝ) else 0) -
      (if isEffEdge d l (a_loc l) (net d l n w) e₀ then (1 : ℝ) else 0)) ≤
      seqAvg d l a (fun n w =>
        if (isEffEdge d l (a_loc l) (net d l n w) e₀ ↔
            isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w))
        then (0 : ℝ) else 1) := by
    have hneg_eq : -seqAvg d l a (fun n w =>
        (if isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w) then (1 : ℝ) else 0) -
        (if isEffEdge d l (a_loc l) (net d l n w) e₀ then (1 : ℝ) else 0)) =
      seqAvg d l a (fun n w =>
        -((if isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w) then (1 : ℝ) else 0) -
          (if isEffEdge d l (a_loc l) (net d l n w) e₀ then (1 : ℝ) else 0))) := by
      have := seqAvg_mul_const d l a (-1) (fun n w =>
        (if isEffBallList d l (a_loc l) e₀ (subseqIn (edgeBall d l R 0) n w) then (1 : ℝ) else 0) -
        (if isEffEdge d l (a_loc l) (net d l n w) e₀ then (1 : ℝ) else 0))
      simpa using this.symm
    rw [hneg_eq]
    exact seqAvg_le_seqAvg d l ha (B := 2) (by norm_num)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
      (fun n w => (neg_le_abs _).trans (habs_pt n w))
  exact (abs_le.mpr ⟨by linarith, hle_pos⟩).trans (prob_isEffEdge_ne_ball_le ha hfit e₀)

/-- `h`-fold independence of `seqAvg` across pairwise disjoint edge subsets `S : Fin h → Finset (E d l)`. -/
theorem seqAvg_fin_disjoint_prod {d l h : ℕ}
    (S : Fin h → Finset (E d l)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (u : ℝ) (ψ : Fin h → List (E d l) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hψ : ∀ i L, |ψ i L| ≤ B) :
    seqAvg d l u (fun n w => ∏ i : Fin h, ψ i (subseqIn (S i) n w)) =
      ∏ i : Fin h, seqAvg d l u (fun n w => ψ i (subseqIn (S i) n w)) := by
  induction h with
  | zero =>
    simp [seqAvg_const]
  | succ m ih =>
    let S_tail : Fin m → Finset (E d l) := fun j => S j.succ
    let S_union : Finset (E d l) := Finset.univ.biUnion S_tail
    have hdisj_head : Disjoint (S 0) S_union := by
      rw [Finset.disjoint_biUnion_right]
      intro j _
      exact hdisj (Fin.succ_ne_zero j).symm
    have hdisj_tail : Pairwise fun i j : Fin m => Disjoint (S_tail i) (S_tail j) :=
      fun i j hij => hdisj (fun h => hij (Fin.succ_injective _ h))
    let ψ_tail (L : List (E d l)) : ℝ :=
      ∏ j : Fin m, ψ j.succ (L.filter fun a => decide (a ∈ S_tail j))
    have htail_eq : ∀ (n : ℕ) (w : Fin n → E d l),
        (∏ j : Fin m, ψ j.succ (subseqIn (S_tail j) n w)) =
        ψ_tail (subseqIn S_union n w) := by
      intro n w
      dsimp only [ψ_tail]
      apply Finset.prod_congr rfl; intro j _
      congr 1; unfold subseqIn
      rw [List.filter_filter]
      congr 1; funext a
      by_cases ha : a ∈ S_tail j
      · have hau : a ∈ S_union := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩
        simp [ha, hau]
      · simp [ha]
    have hprod_split : (fun n w => ∏ i : Fin (m + 1), ψ i (subseqIn (S i) n w)) =
        fun n w => ψ 0 (subseqIn (S 0) n w) * ψ_tail (subseqIn S_union n w) := by
      funext n w
      rw [Fin.prod_univ_succ, htail_eq n w]
    have hB_tail : ∀ L, |ψ_tail L| ≤ B ^ m := fun L => by
      dsimp only [ψ_tail]
      have hgen : ∀ s : Finset (Fin m), |∏ j ∈ s, ψ j.succ (L.filter fun e => decide (e ∈ S_tail j))| ≤ B ^ s.card := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, abs_mul, pow_succ']
          exact mul_le_mul (hψ j.succ _) ih (abs_nonneg _) hB
      simpa using hgen Finset.univ
    let B' : ℝ := max B (B ^ m)
    have hB'_nn : 0 ≤ B' := le_trans hB (le_max_left _ _)
    rw [hprod_split,
      seqAvg_disjoint_indep hdisj_head u (ψ 0) ψ_tail hB'_nn
        (fun L => (hψ 0 L).trans (le_max_left _ _))
        (fun L => (hB_tail L).trans (le_max_right _ _)),
      Fin.prod_univ_succ]
    congr 1
    have htail_eq2 : (fun n w => ψ_tail (subseqIn S_union n w)) =
        fun n w => ∏ j : Fin m, ψ j.succ (subseqIn (S_tail j) n w) := by
      funext n w; exact (htail_eq n w).symm
    rw [htail_eq2]
    exact ih S_tail hdisj_tail (fun j => ψ j.succ) (fun j L => hψ j.succ L)

open Classical in
/-- Exact Binomial(`h`, `lambda_ball`) law for the ball-local effective count on `h` pairwise
`> 2 * R`-separated proposal edges. -/
theorem seqAvg_ball_count_eq_binom {d l h R a_h : ℕ} (hd1 : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a)
    (e : Fin h → E d l)
    (hsep : ∀ i j : Fin h, i ≠ j → 2 * R < torusDist d (l + 3) (e i).1 (e j).1)
    (Φ : ℕ → ℝ) :
    seqAvg d l a (fun n w =>
      Φ ((Finset.univ.filter fun i : Fin h =>
        isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)).card)) =
    ∑ m ∈ Finset.range (h + 1),
      (Nat.choose h m : ℝ) * (lambda_ball d l hd1 R a_h a) ^ m *
        (1 - lambda_ball d l hd1 R a_h a) ^ (h - m) * Φ m := by
  let lam := lambda_ball d l hd1 R a_h a
  let ind (T : Finset (Fin h)) (i : Fin h) (L : List (E d l)) : ℝ :=
    if i ∈ T then (if isEffBallList d l a_h (e i) L then (1 : ℝ) else 0)
    else (if isEffBallList d l a_h (e i) L then (0 : ℝ) else 1)
  have hind_bd : ∀ T i L, |ind T i L| ≤ 1 := fun T i L => by
    dsimp only [ind]; split_ifs <;> norm_num
  have hS_disj : Pairwise fun i j : Fin h =>
      Disjoint (edgeBall d l R (e i).1) (edgeBall d l R (e j).1) :=
    fun i j hij => edgeBall_disjoint_of_dist_gt (hsep i j hij)
  have hexpand : ∀ (n : ℕ) (w : Fin n → E d l),
      Φ ((Finset.univ.filter fun i : Fin h =>
        isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)).card) =
      ∑ T : Finset (Fin h),
        Φ T.card * ∏ i : Fin h, ind T i (subseqIn (edgeBall d l R (e i).1) n w) := by
    intro n w
    let T₀ : Finset (Fin h) := Finset.univ.filter fun i : Fin h =>
      isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)
    have hprod_eq : ∀ T : Finset (Fin h),
        (∏ i : Fin h, ind T i (subseqIn (edgeBall d l R (e i).1) n w)) =
        if T = T₀ then (1 : ℝ) else 0 := by
      intro T
      by_cases hT : T = T₀
      · subst hT; rw [if_pos rfl]
        apply Finset.prod_eq_one; intro i _
        dsimp only [ind, T₀]
        by_cases hi : isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)
        · simp [hi]
        · simp [hi]
      · rw [if_neg hT]
        have hex : ∃ i : Fin h, (i ∈ T) ≠ (i ∈ T₀) := by
          by_contra hall; push Not at hall
          exact hT (Finset.ext fun i => eq_iff_iff.mp (hall i))
        obtain ⟨i, hi⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        dsimp only [ind, T₀] at hi ⊢
        by_cases h1 : i ∈ T <;> by_cases h2 : isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w) <;>
          simp_all
    simp_rw [hprod_eq]
    simp [T₀]
  have hfun_eq : (fun n w => Φ ((Finset.univ.filter fun i : Fin h =>
      isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)).card)) =
      fun n w => ∑ T : Finset (Fin h),
        Φ T.card * ∏ i : Fin h, ind T i (subseqIn (edgeBall d l R (e i).1) n w) := by
    funext n w; exact hexpand n w
  rw [hfun_eq]
  -- Pull `seqAvg` inside the finite sum over `T : Finset (Fin h)`:
  have hsum_pull : ∀ s : Finset (Finset (Fin h)),
      seqAvg d l a (fun n w => ∑ T ∈ s,
        Φ T.card * ∏ i : Fin h, ind T i (subseqIn (edgeBall d l R (e i).1) n w)) =
      ∑ T ∈ s, seqAvg d l a (fun n w =>
        Φ T.card * ∏ i : Fin h, ind T i (subseqIn (edgeBall d l R (e i).1) n w)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [seqAvg_const]
    | @insert T s hTs ih =>
      simp_rw [Finset.sum_insert hTs]
      let B_s : ℝ := ∑ U ∈ insert T s, |Φ U.card|
      have hB_nn : 0 ≤ B_s := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hprod_le1 : ∀ U n w, |∏ i : Fin h, ind U i (subseqIn (edgeBall d l R (e i).1) n w)| ≤ 1 := by
        intro U n w
        have hgen : ∀ r : Finset (Fin h),
            |∏ i ∈ r, ind U i (subseqIn (edgeBall d l R (e i).1) n w)| ≤ 1 := by
          intro r; induction r using Finset.induction_on with
          | empty => simp
          | @insert i r hi ih =>
            rw [Finset.prod_insert hi, abs_mul]
            exact (mul_le_mul (hind_bd U i _) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact hgen Finset.univ
      rw [seqAvg_add d l a (B := B_s) hB_nn
        (fun n w => by
          rw [abs_mul]
          calc |Φ T.card| * |∏ i : Fin h, _| ≤ |Φ T.card| * 1 :=
                mul_le_mul_of_nonneg_left (hprod_le1 T n w) (abs_nonneg _)
            _ = |Φ T.card| := mul_one _
            _ ≤ B_s := Finset.single_le_sum (f := fun U : Finset (Fin h) => |Φ U.card|)
                (fun _ _ => abs_nonneg _) (Finset.mem_insert_self T s))
        (fun n w => by
          calc |∑ U ∈ s, Φ U.card * _| ≤ ∑ U ∈ s, |Φ U.card * _| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ U ∈ s, |Φ U.card| := Finset.sum_le_sum fun U _ => by
                rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hprod_le1 U n w) (abs_nonneg _)).trans_eq (mul_one _)
            _ ≤ B_s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert T s) (fun _ _ _ => abs_nonneg _)), ih]
  rw [hsum_pull Finset.univ]
  -- Evaluate each `T` term via `seqAvg_fin_disjoint_prod`:
  have hT_eval : ∀ T : Finset (Fin h),
      seqAvg d l a (fun n w =>
        Φ T.card * ∏ i : Fin h, ind T i (subseqIn (edgeBall d l R (e i).1) n w)) =
      Φ T.card * (lam ^ T.card * (1 - lam) ^ (h - T.card)) := by
    intro T
    rw [seqAvg_mul_const, seqAvg_fin_disjoint_prod (fun i => edgeBall d l R (e i).1) hS_disj a
      (ind T) (B := 1) (by norm_num) (hind_bd T)]
    congr 1
    have hfac : ∀ i : Fin h,
        seqAvg d l a (fun n w => ind T i (subseqIn (edgeBall d l R (e i).1) n w)) =
        if i ∈ T then lam else 1 - lam := by
      intro i
      by_cases hi : i ∈ T
      · rw [if_pos hi]
        have hEq : (fun n w => ind T i (subseqIn (edgeBall d l R (e i).1) n w)) =
            fun n w => if isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w) then (1 : ℝ) else 0 := by
          funext n w; dsimp only [ind]; rw [if_pos hi]
        rw [hEq]; exact lambda_ball_eq_any_edge hd1 R a_h a (e i)
      · rw [if_neg hi]
        have hcomp : (fun n w => ind T i (subseqIn (edgeBall d l R (e i).1) n w)) =
            fun n w => (1 : ℝ) - (if isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)
            then (1 : ℝ) else 0) := by
          funext n w; dsimp only [ind]; rw [if_neg hi]; split_ifs <;> norm_num
        rw [hcomp, seqAvg_sub d l a (B := 1) (by norm_num) (fun _ _ => by norm_num)
          (fun _ _ => by split_ifs <;> norm_num), seqAvg_const, lambda_ball_eq_any_edge hd1 R a_h a (e i)]
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hc1 : (Finset.univ.filter fun i : Fin h => i ∈ T).card = T.card := by
      congr 1; ext i; simp
    have hc2 : (Finset.univ.filter fun i : Fin h => i ∉ T).card = h - T.card := by
      have h1 : (Finset.univ.filter fun i : Fin h => i ∈ T).card +
          (Finset.univ.filter fun i : Fin h => i ∉ T).card = h := by
        rw [← Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; exact hx2 hx1)]
        have hun : (Finset.univ.filter fun i : Fin h => i ∈ T) ∪
            (Finset.univ.filter fun i : Fin h => i ∉ T) = Finset.univ := by
          ext i; simp [Classical.em]
        rw [hun, Finset.card_univ, Fintype.card_fin]
      omega
    rw [hc1, hc2]
  simp_rw [hT_eval]
  -- Group `∑ T : Finset (Fin h)` by `T.card ∈ range (h + 1)`:
  have hgroup : (∑ T : Finset (Fin h), Φ T.card * (lam ^ T.card * (1 - lam) ^ (h - T.card))) =
      ∑ m ∈ Finset.range (h + 1),
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin h) => T.card = m),
          Φ T.card * (lam ^ T.card * (1 - lam) ^ (h - T.card)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (h + 1))]
    intro T _; rw [Finset.mem_range]
    have : T.card ≤ h := (Finset.card_le_univ T).trans_eq (Fintype.card_fin h)
    omega
  rw [hgroup]
  apply Finset.sum_congr rfl; intro m _
  have hconst : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin h) => T.card = m),
      Φ T.card * (lam ^ T.card * (1 - lam) ^ (h - T.card)) =
      lam ^ m * (1 - lam) ^ (h - m) * Φ m := by
    intro T hT; rw [(Finset.mem_filter.mp hT).2]; ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : (Finset.univ.filter fun T : Finset (Fin h) => T.card = m).card = Nat.choose h m := by
    have heq : (Finset.univ.filter fun T : Finset (Fin h) => T.card = m) =
        Finset.powersetCard m (Finset.univ : Finset (Fin h)) := by
      ext T; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard_eq]; ring

/-- Exact Poisson binomial thinning: `Pois(u)` thinned by `Binomial(h, lam)` equals `Pois(lam * u)`. -/
theorem poisson_binom_thinning {u lam B : ℝ} (hu : 0 ≤ u) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hB : 0 ≤ B) (Φ : ℕ → ℝ) (hΦ : ∀ m, |Φ m| ≤ B) :
    Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) *
      (∑ m ∈ Finset.range (h + 1),
        (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ m) =
    Real.exp (-(lam * u)) * ∑' m : ℕ, ((lam * u) ^ m / (m.factorial : ℝ)) * Φ m := by
  let f (m : ℕ) : ℝ := ((lam * u) ^ m / (m.factorial : ℝ)) * Φ m
  let g (j : ℕ) : ℝ := (((1 - lam) * u) ^ j) / (j.factorial : ℝ)
  have hf_norm : Summable (fun m => ‖f m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((Real.summable_pow_div_factorial (lam * u)).mul_right B)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hΦ m) (by positivity)
  have hg_norm : Summable (fun j => ‖g j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      (Real.summable_pow_div_factorial ((1 - lam) * u))
    have h1l : 0 ≤ 1 - lam := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg (mul_nonneg h1l hu) j) (Nat.cast_nonneg _))]
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  have hg_sum : ∑' j : ℕ, g j = Real.exp ((1 - lam) * u) := by
    dsimp only [g]; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hterm_eq : ∀ h : ℕ,
      (u ^ h / (h.factorial : ℝ)) *
        (∑ m ∈ Finset.range (h + 1),
          (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ m) =
      ∑ p ∈ HasAntidiagonal.antidiagonal h, f p.1 * g p.2 := by
    intro h
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m j => f m * g j) h, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m hm
    have hmh : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hch : (Nat.choose h m : ℝ) * (m.factorial : ℝ) * ((h - m).factorial : ℝ) = (h.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmh
    have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hhmfac : ((h - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (h - m))
    have hhfac : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
    have hpow : u ^ h = u ^ m * u ^ (h - m) := by rw [← pow_add, Nat.add_sub_of_le hmh]
    dsimp only [f, g]
    rw [mul_pow, mul_pow, hpow]
    field_simp [hmfac, hhmfac, hhfac]
    linear_combination (u ^ m * u ^ (h - m) * lam ^ m * (1 - lam) ^ (h - m) * Φ m) * hch
  simp_rw [hterm_eq]
  rw [← hcauchy, hg_sum]
  calc Real.exp (-u) * ((∑' m : ℕ, f m) * Real.exp ((1 - lam) * u))
      = (Real.exp (-u) * Real.exp ((1 - lam) * u)) * ∑' m : ℕ, f m := by ring
    _ = Real.exp (-(lam * u)) * ∑' m : ℕ, f m := by
        rw [← Real.exp_add]; congr 2; ring

end BallRateAndThinning

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
