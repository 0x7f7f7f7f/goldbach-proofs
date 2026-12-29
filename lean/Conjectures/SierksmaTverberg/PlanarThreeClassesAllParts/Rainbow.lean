import Mathlib

/-
Adapted from https://github.com/TEAM-42KR/sierksma-plane
MIT License

Copyright (c) 2026 Sungsoo Na

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
open scoped BigOperators

namespace PlanarTverberg

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev Label (b : ℕ) := Fin (3 * b + 1)
abbrev Configuration (b : ℕ) := Label b → Point
abbrev Word := List Bool
abbrev Partition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

def factorialBound (b : ℕ) : ℕ := b.factorial ^ 2

def hull {n : ℕ} (p : Fin n → Point) (A : Finset (Fin n)) : Set Point :=
  convexHull ℝ (p '' (A : Set (Fin n)))

def hullsMeet {n : ℕ} (p : Fin n → Point) (Q : Partition n) : Prop :=
  (⋂ A ∈ Q.parts, hull p A).Nonempty

abbrev TverbergPartition {n : ℕ} (r : ℕ) (p : Fin n → Point) :=
  {Q : Partition n // Q.parts.card = r ∧ hullsMeet p Q}

noncomputable def tverbergCount {n : ℕ} (r : ℕ) (p : Fin n → Point) : ℕ :=
  Nat.card (TverbergPartition r p)

noncomputable def cross (u v : Point) : ℝ := u 0 * v 1 - u 1 * v 0

noncomputable def dot (u v : Point) : ℝ := u 0 * v 0 + u 1 * v 1

noncomputable def orient (a b c : Point) : ℝ := cross (b - a) (c - a)

noncomputable def lineCoordinates (a b : Point) : Fin 3 → ℝ :=
  ![a 1 - b 1, b 0 - a 0, cross a b]

noncomputable def lineDet (a b c d e f : Point) : ℝ :=
  (Matrix.of ![lineCoordinates a b, lineCoordinates c d, lineCoordinates e f]).det

def Generic {n : ℕ} (p : Fin n → Point) : Prop :=
  (∀ i : Fin 3 → Fin n, Function.Injective i → orient (p (i 0)) (p (i 1)) (p (i 2)) ≠ 0) ∧
  (∀ i : Fin 6 → Fin n, Function.Injective i →
    lineDet (p (i 0)) (p (i 1)) (p (i 2)) (p (i 3)) (p (i 4)) (p (i 5)) ≠ 0)

def openTriangle (a b c : Point) : Set Point :=
  interior (convexHull ℝ ({a, b, c} : Set Point))

structure ThreeClasses (b : ℕ) where
  extra : Label b
  classes : Fin 3 → Finset (Label b)
  size : ∀ i, (classes i).card = b
  disjoint : Pairwise (fun i j => Disjoint (classes i) (classes j))
  cover : Finset.univ.biUnion classes = Finset.univ.erase extra

def OffSiteLines {n : ℕ} (p : Fin n → Point) (q : Point) : Prop :=
  ∀ i j : Fin n, i ≠ j → orient (p i) (p j) q ≠ 0

def RainbowCenter {b : ℕ} (p : Configuration b) (C : ThreeClasses b) (q : Point) : Prop :=
  OffSiteLines p q ∧
    ∀ x ∈ C.classes 0, ∀ y ∈ C.classes 1, ∀ z ∈ C.classes 2,
      q ∈ openTriangle (p x) (p y) (p z)

def RainbowBlock {b : ℕ} (C : ThreeClasses b) (A : Finset (Label b)) : Prop :=
  A.card = 3 ∧ ∀ i : Fin 3, (A ∩ C.classes i).card = 1

abbrev RainbowMatching {b : ℕ} (C : ThreeClasses b) :=
  {M : Finpartition (Finset.univ.erase C.extra) // M.parts.card = b ∧ ∀ A ∈ M.parts, RainbowBlock C A}

def matchingRegion {b : ℕ} {C : ThreeClasses b} (p : Configuration b)
    (M : RainbowMatching C) : Set Point :=
  ⋂ A ∈ M.val.parts, hull p A

noncomputable def matchingCoordinate {b : ℕ} {C : ThreeClasses b} (p : Configuration b)
    (M : RainbowMatching C) (a : Label b) (x : Point) : ℝ :=
  match ((M.val.part a).erase a).sort with
  | [i, j] => orient (p i) (p j) x / orient (p i) (p j) (p a)
  | _ => 0

noncomputable def activeLabels {b : ℕ} {C : ThreeClasses b} (p : Configuration b)
    (M : RainbowMatching C) (x : Point) : Finset (Label b) := by
  classical
  exact (Finset.univ.erase C.extra).filter fun a => matchingCoordinate p M a x = 0

noncomputable def cornerProduct {b : ℕ} {C : ThreeClasses b} (p : Configuration b)
    (M : RainbowMatching C) (a a' : Label b) : ℝ :=
  matchingCoordinate p M a (p a') * matchingCoordinate p M a' (p a)

def RegionCoordinates {b : ℕ} {C : ThreeClasses b} (p : Configuration b) (q : Point)
    (M : RainbowMatching C) : Prop :=
  IsCompact (matchingRegion p M) ∧ q ∈ interior (matchingRegion p M) ∧
    (∀ x, x ∈ matchingRegion p M ↔ ∀ a, a ≠ C.extra → 0 ≤ matchingCoordinate p M a x)

def CornerGeometry {b : ℕ} {C : ThreeClasses b} (p : Configuration b)
    (M : RainbowMatching C) : Prop :=
  ∀ x ∈ matchingRegion p M, (activeLabels p M x).card ≤ 2 ∧
    ∀ a ∈ activeLabels p M x, ∀ a' ∈ activeLabels p M x, a ≠ a' →
      Function.Bijective (fun y : Point => (matchingCoordinate p M a y, matchingCoordinate p M a' y)) ∧
        1 - cornerProduct p M a a' ≠ 0

def NoDefectiveCorner {b : ℕ} {C : ThreeClasses b} (p : Configuration b)
    (M : RainbowMatching C) : Prop :=
  ∀ x ∈ matchingRegion p M, ∀ a ∈ activeLabels p M x, ∀ a' ∈ activeLabels p M x, a ≠ a' →
    ¬ (matchingCoordinate p M a (p a') < 0 ∧ matchingCoordinate p M a' (p a) < 0 ∧
      1 < cornerProduct p M a a')

structure PositiveCoincidence {b : ℕ} {C : ThreeClasses b} (p : Configuration b)
    (M : RainbowMatching C) where
  point : Point
  moved : Finset (Label b)
  in_region : point ∈ matchingRegion p M
  active : moved ⊆ activeLabels p M point
  in_extra_hull : point ∈ hull p (insert C.extra moved)
  positive : moved.card ≤ 1 ∨
    ∃ a a' : Label b, a ≠ a' ∧ moved = {a, a'} ∧ cornerProduct p M a a' < 1

def coincidenceBlocks {b : ℕ} {C : ThreeClasses b} {p : Configuration b}
    {M : RainbowMatching C} (W : PositiveCoincidence p M) : Finset (Finset (Label b)) :=
  insert (insert C.extra W.moved) (M.val.parts.image fun A => A \ W.moved)

def SingletonRainbowPartition {b : ℕ} (C : ThreeClasses b) (Q : Partition (3 * b + 1)) : Prop :=
  {C.extra} ∈ Q.parts ∧ ∀ A ∈ Q.parts, A ≠ {C.extra} → RainbowBlock C A

end PlanarTverberg
end

section
open scoped BigOperators

namespace PlanarTverberg

private noncomputable def edgeCoordinate (b c : Point) (s : ℝ) : Point →ᵃ[ℝ] ℝ where
  toFun y := orient b c y / s
  linear :=
    { toFun := fun u => cross (c - b) u / s
      map_add' := by
        intro u v
        simp only [cross, PiLp.add_apply, div_eq_mul_inv]
        ring
      map_smul' := by
        intro t u
        simp only [cross, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, div_eq_mul_inv]
        ring }
  map_vadd' := by
    intro y v
    change orient b c (v + y) / s = cross (c - b) v / s + orient b c y / s
    simp only [orient, cross, PiLp.add_apply, PiLp.sub_apply, div_eq_mul_inv]
    ring

theorem triangle_hull_iff_signed_coordinates {a b c x : Point} (hne : orient a b c ≠ 0) :
    x ∈ convexHull ℝ ({a, b, c} : Set Point) ↔
      0 ≤ orient b c x / orient b c a ∧ 0 ≤ orient c a x / orient c a b ∧
        0 ≤ orient a b x / orient a b c := by
  have hcyc (a b c : Point) : orient b c a = orient a b c := by
    simp only [orient, cross, PiLp.sub_apply]
    ring
  have hnonneg (u v w : Point) (hx : x ∈ convexHull ℝ ({u, v, w} : Set Point)) :
      0 ≤ orient v w x / orient v w u := by
    let f := edgeCoordinate v w (orient v w u)
    have hc : convexHull ℝ ({u, v, w} : Set Point) ⊆ f ⁻¹' Set.Ici 0 := by
      refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage f)
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      change 0 ≤ orient v w y / orient v w u
      rcases hy with hu | hv | hw <;> subst y
      · by_cases hh : orient v w u = 0 <;> simp [hh]
      · simp [orient, cross]
      · simp [orient, cross, mul_comm]
    exact hc hx
  constructor
  · intro hx
    have hperm (u v w : Point) : ({v, w, u} : Set Point) = {u, v, w} := by
      ext y
      simp [or_comm, or_left_comm]
    exact ⟨hnonneg a b c hx, hnonneg b c a (by rwa [hperm a b c]),
      hnonneg c a b (by rwa [hperm b c a, hperm a b c])⟩
  · rintro ⟨ha, hb, hc⟩
    rw [hcyc a b c] at ha
    rw [hcyc b c a, hcyc a b c] at hb
    let u := orient b c x / orient a b c
    let v := orient c a x / orient a b c
    let w := orient a b x / orient a b c
    have hsum : u + v + w = 1 := by
      dsimp only [u, v, w]
      field_simp [hne]
      simp only [orient, cross, PiLp.sub_apply]
      ring
    have hpoint : u • a + v • b + w • c = x := by
      apply PiLp.ext
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, v, w] <;>
        field_simp [hne] <;> simp only [orient, cross, PiLp.sub_apply] <;> ring
    refine mem_convexHull_of_exists_fintype ![u, v, w] ![a, b, c] ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    · simpa [Fin.sum_univ_three] using hsum
    · intro i
      fin_cases i <;> simp
    · simpa [Fin.sum_univ_three] using hpoint

theorem open_triangle_iff_signed_coordinates {a b c x : Point} (hne : orient a b c ≠ 0) :
    x ∈ openTriangle a b c ↔
      0 < orient b c x / orient b c a ∧ 0 < orient c a x / orient c a b ∧
        0 < orient a b x / orient a b c := by
  have hpre (u v w : Point) (h : orient u v w ≠ 0) :
      interior (edgeCoordinate u v (orient u v w) ⁻¹' Set.Ici 0) =
        edgeCoordinate u v (orient u v w) ⁻¹' Set.Ioi 0 := by
    let f := edgeCoordinate u v (orient u v w)
    have hsurj : Function.Surjective f := by
      intro t
      refine ⟨t • (w - u) + u, ?_⟩
      change orient u v (t • (w - u) + u) / orient u v w = t
      apply (div_eq_iff h).mpr
      simp only [orient, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hopen : IsOpenMap f := AffineMap.isOpenMap_linear_iff.mp
      (f.linear.isOpenMap_of_finiteDimensional (f.linear_surjective_iff.mpr hsurj))
    change interior (f ⁻¹' Set.Ici 0) = f ⁻¹' Set.Ioi 0
    rw [← hopen.preimage_interior_eq_interior_preimage f.continuous_of_finiteDimensional,
      interior_Ici]
  have hcyc (a b c : Point) : orient b c a = orient a b c := by
    simp only [orient, cross, PiLp.sub_apply]
    ring
  have hbc : orient b c a ≠ 0 := by rwa [hcyc a b c]
  have hca : orient c a b ≠ 0 := by rwa [hcyc b c a, hcyc a b c]
  have hhull : convexHull ℝ ({a, b, c} : Set Point) =
      (edgeCoordinate b c (orient b c a) ⁻¹' Set.Ici 0) ∩
        ((edgeCoordinate c a (orient c a b) ⁻¹' Set.Ici 0) ∩
          (edgeCoordinate a b (orient a b c) ⁻¹' Set.Ici 0)) := by
    ext y
    exact triangle_hull_iff_signed_coordinates hne
  unfold openTriangle
  rw [hhull, interior_inter, interior_inter, hpre b c a hbc, hpre c a b hca, hpre a b c hne]
  rfl

end PlanarTverberg
end

section
open scoped BigOperators Topology

namespace PlanarTverberg

theorem generic_dense (n : ℕ) : Dense {p : Fin n → Point | Generic p} := by
  classical
  let coords (p : Fin n → Point) (v : Fin n × Fin 2) : ℝ := p v.1 v.2
  let x (i : Fin n) (j : Fin 2) : MvPolynomial (Fin n × Fin 2) ℝ := MvPolynomial.X (i, j)
  let area (i : Fin 3 ↪ Fin n) :=
    (x (i 1) 0 - x (i 0) 0) * (x (i 2) 1 - x (i 0) 1) -
    (x (i 1) 1 - x (i 0) 1) * (x (i 2) 0 - x (i 0) 0)
  let row (i j : Fin n) : Fin 3 → MvPolynomial (Fin n × Fin 2) ℝ :=
    ![x i 1 - x j 1, x j 0 - x i 0, x i 0 * x j 1 - x i 1 * x j 0]
  let det (i : Fin 6 ↪ Fin n) := (Matrix.of ![row (i 0) (i 1), row (i 2) (i 3), row (i 4) (i 5)]).det
  have eval_area (i : Fin 3 ↪ Fin n) (p : Fin n → Point) :
      MvPolynomial.aeval (coords p) (area i) = orient (p (i 0)) (p (i 1)) (p (i 2)) := by
    simp [area, x, coords, orient, cross, PiLp.sub_apply]
  have eval_det (i : Fin 6 ↪ Fin n) (p : Fin n → Point) :
      MvPolynomial.aeval (coords p) (det i) =
        lineDet (p (i 0)) (p (i 1)) (p (i 2)) (p (i 3)) (p (i 4)) (p (i 5)) := by
    simp [det, row, x, coords, lineDet, lineCoordinates, cross, Matrix.det_fin_three]
  
  have nonzero_locus (P : MvPolynomial (Fin n × Fin 2) ℝ)
      (h : ∃ q : Fin n → Point, MvPolynomial.aeval (coords q) P ≠ 0) :
      IsOpen {p | MvPolynomial.aeval (coords p) P ≠ 0} ∧
      Dense {p | MvPolynomial.aeval (coords p) P ≠ 0} := by
    have ha : AnalyticOnNhd ℝ (fun p => MvPolynomial.aeval (coords p) P) Set.univ := by
      apply AnalyticOnNhd.aeval_mvPolynomial
      intro v p _
      exact ((EuclideanSpace.proj (𝕜 := ℝ) v.2).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Point) v.1)).analyticAt p
    refine ⟨isOpen_ne.preimage (continuousOn_univ.mp ha.continuousOn), dense_iff_inter_open.mpr ?_⟩
    intro U hU hUne
    obtain ⟨z, hz⟩ := hUne
    by_contra hnone
    have hevent : (fun p => MvPolynomial.aeval (coords p) P) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hU.mem_nhds hz] with p hp
      by_contra hne
      exact hnone ⟨p, hp, hne⟩
    obtain ⟨q, hq⟩ := h
    exact hq (congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const hevent) q)
  let point (s t : ℝ) : Point := WithLp.toLp 2 ![s, t]
  have area_nonzero (i : Fin 3 ↪ Fin n) :
      ∃ q : Fin n → Point, MvPolynomial.aeval (coords q) (area i) ≠ 0 := by
    let w : Fin 3 → Point := ![point 0 0, point 1 0, point 0 1]
    let q := Function.extend i w (fun _ => 0)
    have hw (j : Fin 3) : q (i j) = w j := congrFun (Function.extend_comp i.injective w _) j
    refine ⟨q, ?_⟩
    simp only [eval_area, hw]
    norm_num [w, point, orient, cross, PiLp.sub_apply, PiLp.toLp_apply]
  have det_nonzero (i : Fin 6 ↪ Fin n) :
      ∃ q : Fin n → Point, MvPolynomial.aeval (coords q) (det i) ≠ 0 := by
    
    let w : Fin 6 → Point := ![point 0 2, point 0 3, point 2 0, point 3 0, point 2 (-1), point 3 (-2)]
    let q := Function.extend i w (fun _ => 0)
    have hw (j : Fin 6) : q (i j) = w j := congrFun (Function.extend_comp i.injective w _) j
    refine ⟨q, ?_⟩
    simp only [eval_det, hw]
    norm_num [w, point, lineDet, lineCoordinates, cross, Matrix.det_fin_three, PiLp.toLp_apply]
  let O (i : Fin 3 ↪ Fin n) : Set (Fin n → Point) := {p | MvPolynomial.aeval (coords p) (area i) ≠ 0}
  let L (i : Fin 6 ↪ Fin n) : Set (Fin n → Point) := {p | MvPolynomial.aeval (coords p) (det i) ≠ 0}
  have hO (i : Fin 3 ↪ Fin n) : IsOpen (O i) ∧ Dense (O i) := nonzero_locus _ (area_nonzero i)
  have hL (i : Fin 6 ↪ Fin n) : IsOpen (L i) ∧ Dense (L i) := nonzero_locus _ (det_nonzero i)
  have hset : {p : Fin n → Point | Generic p} = (⋂ i, O i) ∩ (⋂ i, L i) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, O, L, Set.mem_ofPred_eq, eval_area, eval_det]
    exact ⟨fun h => ⟨fun i => h.1 i i.injective, fun i => h.2 i i.injective⟩,
      fun h => ⟨fun i hi => h.1 ⟨i, hi⟩, fun i hi => h.2 ⟨i, hi⟩⟩⟩
  rw [hset]
  exact (dense_iInter_of_isOpen (fun i => (hO i).1) (fun i => (hO i).2)).inter_of_isOpen_right
    (dense_iInter_of_isOpen (fun i => (hL i).1) (fun i => (hL i).2))
    (isOpen_iInter_of_finite (fun i => (hL i).1))

theorem partition_locus_closed {n : ℕ} (Q : Partition n) :
    IsClosed {p : Fin n → Point | hullsMeet p Q} := by
  classical
  have hull_simplex (p : Fin n → Point) (A : Finset (Fin n)) (z : Point) :
      z ∈ hull p A ↔ ∃ w : Convexity.StdSimplex ℝ A, (∑ v : A, w.weights v • p v.val) = z := by
    let _ : Convexity.ConvexSpace ℝ Point := Convexity.ConvexSpace.ofModule
    let B := Convexity.StdSimplex.affineMapMk (R := ℝ) (fun v : A => p v.val)
    have himage : hull p A = Set.range B := by
      apply Set.Subset.antisymm
      · rw [hull, Convex.convexHull_subset_iff B.convex_range]
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨.single ⟨i, hi⟩, by simp [B]⟩
      · rintro _ ⟨w, rfl⟩
        simp only [B, Convexity.StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
        rw [← Finset.univ.centerMass_eq_of_sum_1 _ w.total_of_fintype]
        exact Finset.univ.centerMass_mem_convexHull (fun v _ => w.weights_nonneg v)
          (w.total_of_fintype.symm ▸ zero_lt_one) fun v _ => ⟨v.val, v.property, rfl⟩
    rw [himage]
    simp [B, Convexity.StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
  by_cases hQ : Q.parts.Nonempty
  · obtain ⟨A₀, hA₀⟩ := hQ
    let J := {A : Finset (Fin n) // A ∈ Q.parts}
    let K := (A : J) → Convexity.StdSimplex ℝ A.val
    let a₀ : J := ⟨A₀, hA₀⟩
    let b (p : Fin n → Point) (w : K) (A : J) : Point := ∑ v : A.val, (w A).weights v • p v.val
    let C : Set ((Fin n → Point) × K) := {t | ∀ A : J, b t.1 t.2 A = b t.1 t.2 a₀}
    have hb (A : J) : Continuous (fun t : (Fin n → Point) × K => b t.1 t.2 A) := by
      dsimp only [b]
      apply continuous_finsetSum
      intro v _
      have hc : Continuous (fun t : (Fin n → Point) × K => t.2 A) :=
        (continuous_apply A).comp continuous_snd
      have hv : Continuous (fun t : (Fin n → Point) × K => (t.2 A).weights v) :=
        (Convexity.StdSimplex.continuous_weights_apply ℝ v).comp hc
      exact hv.smul ((continuous_apply v.val).comp continuous_fst)
    have hC : IsClosed C := by
      simp only [C, Set.ofPred_forall]
      exact isClosed_iInter (fun A => isClosed_eq (hb A) (hb a₀))
    
    have hlocus : {p : Fin n → Point | hullsMeet p Q} = Prod.fst '' C := by
      ext p
      change hullsMeet p Q ↔ p ∈ Prod.fst '' C
      constructor
      · rintro ⟨z, hz⟩
        simp only [Set.mem_iInter] at hz
        have hcoeff (A : J) : ∃ w : Convexity.StdSimplex ℝ A.val, (∑ v : A.val, w.weights v • p v.val) = z :=
          (hull_simplex p A.val z).mp (hz A.val A.property)
        choose w hw using hcoeff
        exact ⟨(p, w), fun A => (hw A).trans (hw a₀).symm, rfl⟩
      · rintro ⟨⟨q, w⟩, hw, rfl⟩
        refine ⟨b q w a₀, ?_⟩
        simp only [Set.mem_iInter]
        intro A hA
        exact (hull_simplex q A (b q w a₀)).mpr ⟨w ⟨A, hA⟩, hw ⟨A, hA⟩⟩
    rw [hlocus]
    exact isClosedMap_fst_of_compactSpace C hC
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [hullsMeet, hEmpty]

theorem count_lower_of_dense {n r k : ℕ} (G : Set (Fin n → Point))
    (hd : Dense G) (hc : ∀ Q : Partition n, IsClosed {p | hullsMeet p Q})
    (hl : ∀ p ∈ G, k ≤ tverbergCount r p) (p : Fin n → Point) :
    k ≤ tverbergCount r p := by
  classical
  let Bad := {Q : Partition n // ¬ hullsMeet p Q}
  let U : Set (Fin n → Point) := ⋂ Q : Bad, {q | hullsMeet q Q.val}ᶜ
  have ho : IsOpen U := isOpen_iInter_of_finite (fun Q : Bad => (hc Q.val).isOpen_compl)
  have hpU : p ∈ U := Set.mem_iInter.mpr fun Q => Q.property
  obtain ⟨q, hqG, hqU⟩ := hd.exists_mem_open ho ⟨p, hpU⟩
  let f : TverbergPartition r q → TverbergPartition r p := fun Q =>
    ⟨Q.val, Q.property.1, by
      by_contra h
      exact (Set.mem_iInter.mp hqU ⟨Q.val, h⟩) Q.property.2⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun R : TverbergPartition r p => R.val) h)
  exact (hl q hqG).trans (Nat.card_le_card_of_injective f hf)

end PlanarTverberg
end

section
open scoped BigOperators

namespace PlanarTverberg

theorem single_label_count (p : Configuration 0) : tverbergCount 1 p = 1 := by
  classical
  have hparts (Q : TverbergPartition 1 p) :
      Q.val.parts = {Finset.univ} := by
    obtain ⟨A, hA⟩ := Finset.card_eq_one.mp Q.property.1
    have hsup := Q.val.sup_parts
    rw [hA, Finset.sup_singleton] at hsup
    change A = Finset.univ at hsup
    rw [hA, hsup]
  rw [tverbergCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun Q R => Subtype.ext (Finpartition.ext (by rw [hparts Q, hparts R]))⟩, ?_⟩
  have hu : (Finset.univ : Finset (Label 0)) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  refine ⟨⟨Finpartition.indiscrete hu, rfl, ⟨p 0, ?_⟩⟩⟩
  change p 0 ∈ ⋂ A ∈ ({Finset.univ} : Finset (Finset (Label 0))), hull p A
  simp only [Set.mem_iInter, Finset.mem_singleton, forall_eq]
  exact subset_convexHull ℝ _ ⟨0, Finset.mem_univ _, rfl⟩

end PlanarTverberg
end

section
open scoped BigOperators

namespace PlanarTverberg

theorem rainbowMatching_equiv_pair {b : ℕ} (C : ThreeClasses b) :
    Nonempty (RainbowMatching C ≃
      ((↥(C.classes 0) ≃ ↥(C.classes 1)) × (↥(C.classes 0) ≃ ↥(C.classes 2)))) := by
  classical
  let V (i : Fin 3) := ↥(C.classes i)
  let P := (V 0 ≃ V 1) × (V 0 ≃ V 2)
  let S := Finset.univ.erase C.extra
  have memS (a : Label b) : a ∈ S ↔ ∃ i, a ∈ C.classes i := by
    change a ∈ Finset.univ.erase C.extra ↔ _
    rw [← C.cover]
    simp
  have class_eq {i j : Fin 3} {a : Label b} (hi : a ∈ C.classes i)
      (hj : a ∈ C.classes j) : i = j := by
    by_contra h
    exact Finset.disjoint_left.mp (C.disjoint h) hi hj
  let row (f : P) (x : V 0) (i : Fin 3) : Label b :=
    ![x.val, (f.1 x).val, (f.2 x).val] i
  have row_mem (f : P) (x : V 0) (i : Fin 3) : row f x i ∈ C.classes i := by
    fin_cases i
    · exact x.property
    · exact (f.1 x).property
    · exact (f.2 x).property
  have row_bij (f : P) (i : Fin 3) :
      Function.Bijective (fun x : V 0 => (⟨row f x i, row_mem f x i⟩ : V i)) := by
    fin_cases i
    · exact Equiv.bijective (Equiv.refl (V 0))
    · exact f.1.bijective
    · exact f.2.bijective
  let block (f : P) (x : V 0) := Finset.univ.image (row f x)
  have mem_block (f : P) (x : V 0) {a : Label b} {i : Fin 3} (ha : a ∈ C.classes i) :
      a ∈ block f x ↔ row f x i = a := by
    simp only [block, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      rw [class_eq ha (row_mem f x j)]
    · exact fun h => ⟨i, h⟩
  have row_self (f : P) (x : V 0) (i : Fin 3) : row f x i ∈ block f x :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have block_rainbow (f : P) (x : V 0) : RainbowBlock C (block f x) := by
    refine ⟨?_, fun i => ?_⟩
    · have hinj : Function.Injective (row f x) := by
        intro i j h
        exact class_eq (row_mem f x i) (h ▸ row_mem f x j)
      change (Finset.univ.image (row f x)).card = 3
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · have h : block f x ∩ C.classes i = {row f x i} := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hB, hi⟩
          exact ((mem_block f x hi).1 hB).symm
        · rintro rfl
          exact ⟨row_self f x i, row_mem f x i⟩
      rw [h, Finset.card_singleton]
  have block_inj (f : P) : Function.Injective (block f) := by
    intro x y hxy
    have hx : x.val ∈ block f y := hxy ▸ row_self f x 0
    exact (row_bij f 0).1 (Subtype.ext ((mem_block f y x.property).1 hx).symm)
  let parts (f : P) := Finset.univ.image (block f)
  let partition (f : P) : Finpartition S :=
    Finpartition.ofExistsUnique (parts f) (by
      intro A hA a ha
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact (memS _).2 ⟨i, row_mem f x i⟩) (by
      intro a ha
      obtain ⟨i, hi⟩ := (memS _).1 ha
      obtain ⟨x, hx⟩ := (row_bij f i).2 ⟨a, hi⟩
      have hxi : row f x i = a := congrArg Subtype.val hx
      refine ⟨block f x, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (mem_block f x hi).2 hxi⟩, ?_⟩
      rintro A ⟨hA, haA⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hA
      have hyi := (mem_block f y hi).1 haA
      exact congrArg (block f) ((row_bij f i).1 (Subtype.ext (hyi.trans hxi.symm)))) (by
      intro h
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
      exact Finset.notMem_empty _ (hx ▸ row_self f x 0))
  let make (f : P) : RainbowMatching C := ⟨partition f, by
    constructor
    · change (Finset.univ.image (block f)).card = b
      rw [Finset.card_image_of_injective _ (block_inj f), Finset.card_univ]
      exact (Fintype.card_coe (C.classes 0)).trans (C.size 0)
    · intro A hA
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hA
      exact block_rainbow f x⟩
  refine ⟨(Equiv.ofBijective make ⟨?_, ?_⟩).symm⟩
  · intro f g e
    have hparts : parts f = parts g := congrArg (fun M : RainbowMatching C => M.val.parts) e
    have hrow (x : V 0) (i : Fin 3) : row f x i = row g x i := by
      have hf : block f x ∈ (make g).val.parts := by
        change block f x ∈ parts g
        rw [← hparts]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hg : block g x ∈ (make g).val.parts :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have he := (make g).val.eq_of_mem_parts hf hg (row_self f x 0) (row_self g x 0)
      exact (mem_block f x (row_mem g x i)).1 (he.symm ▸ row_self g x i)
    exact Prod.ext (Equiv.ext fun x => Subtype.ext (hrow x 1))
      (Equiv.ext fun x => Subtype.ext (hrow x 2))
  · intro M
    
    have in_base {i : Fin 3} (x : V i) : x.val ∈ S := (memS _).2 ⟨i, x.property⟩
    let blockOf (i : Fin 3) (x : V i) : ↥M.val.parts :=
      ⟨M.val.part x.val, M.val.part_mem.mpr (in_base x)⟩
    have single (i : Fin 3) (A : ↥M.val.parts) : ∃ a, A.val ∩ C.classes i = {a} :=
      Finset.card_eq_one.mp ((M.property.2 A.val A.property).2 i)
    have unique (i : Fin 3) (A : ↥M.val.parts) {x y : Label b}
        (hx : x ∈ A.val ∩ C.classes i) (hy : y ∈ A.val ∩ C.classes i) : x = y := by
      obtain ⟨z, hz⟩ := single i A
      rw [hz, Finset.mem_singleton] at hx hy
      exact hx.trans hy.symm
    have mem_own {i : Fin 3} (x : V i) : x.val ∈ M.val.part x.val :=
      M.val.mem_part_self.mpr (in_base x)
    have blockOf_bij (i : Fin 3) : Function.Bijective (blockOf i) := by
      constructor
      · intro x y h
        exact Subtype.ext (unique i (blockOf i x) (Finset.mem_inter.mpr ⟨mem_own x, x.property⟩)
          (h.symm ▸ Finset.mem_inter.mpr ⟨mem_own y, y.property⟩))
      · intro A
        obtain ⟨z, hz⟩ := single i A
        have h : z ∈ A.val ∩ C.classes i := hz.symm ▸ Finset.mem_singleton_self _
        obtain ⟨hA, hi⟩ := Finset.mem_inter.mp h
        exact ⟨⟨z, hi⟩, Subtype.ext (M.val.part_eq_of_mem A.property hA)⟩
    let e (i : Fin 3) := Equiv.ofBijective (blockOf i) (blockOf_bij i)
    let f : P := ((e 0).trans (e 1).symm, (e 0).trans (e 2).symm)
    have row_part (x : V 0) (i : Fin 3) : M.val.part (row f x i) = M.val.part x.val := by
      fin_cases i
      · rfl
      · exact congrArg Subtype.val ((e 1).apply_symm_apply (e 0 x))
      · exact congrArg Subtype.val ((e 2).apply_symm_apply (e 0 x))
    have row_in_part (x : V 0) (i : Fin 3) : row f x i ∈ M.val.part x.val := by
      rw [← row_part x i]
      exact M.val.mem_part_self.mpr ((memS _).2 ⟨i, row_mem f x i⟩)
    have block_eq (x : V 0) : block f x = M.val.part x.val := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        exact row_in_part x i
      · intro ha
        obtain ⟨i, hi⟩ := (memS _).1 (M.val.part_subset x.val ha)
        exact (mem_block f x hi).2 (unique i (blockOf 0 x)
          (Finset.mem_inter.mpr ⟨row_in_part x i, row_mem f x i⟩) (Finset.mem_inter.mpr ⟨ha, hi⟩))
    refine ⟨f, Subtype.ext (Finpartition.ext ?_)⟩
    ext A
    change A ∈ Finset.univ.image (block f) ↔ A ∈ M.val.parts
    simp only [Finset.mem_image, Finset.mem_univ, true_and, block_eq]
    constructor
    · rintro ⟨x, rfl⟩
      exact (blockOf 0 x).property
    · intro hA
      obtain ⟨x, hx⟩ := (blockOf_bij 0).2 ⟨A, hA⟩
      exact ⟨x, congrArg Subtype.val hx⟩

theorem rainbow_matching_count {b : ℕ} (C : ThreeClasses b) :
    Nat.card (RainbowMatching C) = factorialBound b := by
  classical
  let e (i : Fin 3) : ↥(C.classes i) ≃ Fin b :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe (C.classes i)).trans (C.size i))
  obtain ⟨matching⟩ := rainbowMatching_equiv_pair C
  let permutations := Equiv.prodCongr (Equiv.equivCongr (e 0) (e 1))
    (Equiv.equivCongr (e 0) (e 2))
  rw [Nat.card_congr (matching.trans permutations), Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, factorialBound, pow_two]

end PlanarTverberg
end

section
open scoped BigOperators

namespace PlanarTverberg

private theorem rainbow_generic_orient_ne {n : ℕ} {p : Fin n → Point} (hp : Generic p)
    {a i j : Fin n} (hai : a ≠ i) (haj : a ≠ j) (hij : i ≠ j) :
    orient (p a) (p i) (p j) ≠ 0 := by
  have hv : Function.Injective (![a, i, j] : Fin 3 → Fin n) := by
    apply List.nodup_ofFn.mp
    simp [List.ofFn_succ, List.nodup_cons, hai, haj, hij]
  exact hp.1 _ hv

theorem matching_opposite_edge {b : ℕ} {C : ThreeClasses b} (M : RainbowMatching C)
    {a : Label b} (ha : a ≠ C.extra) :
    ∃ i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧ (M.val.part a).erase a = {i, j} ∧
      M.val.part a = {a, i, j} := by
  have hm : a ∈ Finset.univ.erase C.extra := by simp [ha]
  have hma := M.val.mem_part hm
  have HC := (M.prop.2 _ (M.val.part_mem.mpr hm)).1
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hma, HC])
  have hi : i ∈ (M.val.part a).erase a := by rw [he]; simp
  have hj : j ∈ (M.val.part a).erase a := by rw [he]; simp
  refine ⟨i, j, hij, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hj).1, he, ?_⟩
  rw [← Finset.insert_erase hma, he]

theorem matchingCoordinate_eq_of_edge {b : ℕ} {p : Configuration b} {C : ThreeClasses b}
    {M : RainbowMatching C} {a i j : Label b} (hij : i ≠ j)
    (he : (M.val.part a).erase a = {i, j}) (x : Point) :
    matchingCoordinate p M a x = orient (p i) (p j) x / orient (p i) (p j) (p a) := by
  have hsort (u v : Label b) (huv : u ≠ v) (hle : u ≤ v) :
      ({u, v} : Finset (Label b)).sort (· ≤ ·) = [u, v] := by
    rw [Finset.sort_insert (· ≤ ·) (by simpa) (by simpa using huv), Finset.sort_singleton]
  by_cases hle : i ≤ j
  · simp [matchingCoordinate, he, hsort i j hij hle]
  · have hg : (M.val.part a).erase a = {j, i} := he.trans (Finset.pair_comm i j)
    have hs (y : Point) : orient (p j) (p i) y = -orient (p i) (p j) y := by
      simp only [orient, cross, PiLp.sub_apply]
      ring
    simp [matchingCoordinate, hg, hsort j i hij.symm (le_of_not_ge hle), hs]

theorem matchingCoordinate_isAffine {b : ℕ} (p : Configuration b) {C : ThreeClasses b}
    (M : RainbowMatching C) (a : Label b) :
    ∃ f : Point →ᵃ[ℝ] ℝ, ∀ x, f x = matchingCoordinate p M a x := by
  unfold matchingCoordinate
  generalize ((M.val.part a).erase a).sort (· ≤ ·) = L
  rcases L with _ | ⟨i, _ | ⟨j, _ | ⟨k, L⟩⟩⟩
  · exact ⟨0, fun _ => rfl⟩
  · exact ⟨0, fun _ => rfl⟩
  · let d := orient (p i) (p j) (p a)
    let f : Point →ᵃ[ℝ] ℝ :=
      { toFun := fun y => orient (p i) (p j) y / d
        linear :=
          { toFun := fun u => cross (p j - p i) u / d
            map_add' := by
              intro u v
              simp only [cross, PiLp.add_apply, div_eq_mul_inv]
              ring
            map_smul' := by
              intro c u
              simp only [cross, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, div_eq_mul_inv]
              ring }
        map_vadd' := by
          intro y v
          change orient (p i) (p j) (v + y) / d = cross (p j - p i) v / d + orient (p i) (p j) y / d
          simp only [orient, cross, PiLp.add_apply, PiLp.sub_apply, div_eq_mul_inv]
          ring }
    exact ⟨f, fun _ => rfl⟩
  · exact ⟨0, fun _ => rfl⟩

theorem continuous_matchingCoordinate {b : ℕ} (p : Configuration b) {C : ThreeClasses b}
    (M : RainbowMatching C) (a : Label b) : Continuous (matchingCoordinate p M a) := by
  obtain ⟨f, hf⟩ := matchingCoordinate_isAffine p M a
  rw [← funext hf]
  exact f.continuous_of_finiteDimensional

theorem matchingCoordinate_label_values {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} (M : RainbowMatching C) {a : Label b} (ha : a ≠ C.extra) :
    matchingCoordinate p M a (p a) = 1 ∧
      ∀ t : Label b, matchingCoordinate p M a (p t) = 0 ↔ t ∈ (M.val.part a).erase a := by
  obtain ⟨i, j, hij, hia, hja, he, -⟩ := matching_opposite_edge M ha
  have hd := rainbow_generic_orient_ne hp hij hia hja
  refine ⟨?_, ?_⟩
  · rw [matchingCoordinate_eq_of_edge hij he, div_self hd]
  intro t
  rw [matchingCoordinate_eq_of_edge hij he, he, div_eq_zero_iff]
  simp only [hd, or_false, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_contra! hn
    exact rainbow_generic_orient_ne hp hij hn.1.symm hn.2.symm hz
  · rintro (rfl | rfl) <;> simp [orient, cross, PiLp.sub_apply]; ring

private theorem rainbow_center_permuted {b : ℕ} {p : Configuration b} {C : ThreeClasses b}
    {q : Point} (hq : RainbowCenter p C q) {a i j : Label b} {r s t : Fin 3}
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (ha : a ∈ C.classes r) (hi : i ∈ C.classes s) (hj : j ∈ C.classes t) :
    q ∈ openTriangle (p a) (p i) (p j) := by
  have perm {u v w : Label b} (h : q ∈ openTriangle (p u) (p v) (p w))
      (he : ({p a, p i, p j} : Set Point) = {p u, p v, p w}) :
      q ∈ openTriangle (p a) (p i) (p j) := by
    simpa only [openTriangle, he] using h
  fin_cases r <;> fin_cases s <;> fin_cases t <;> try contradiction
  all_goals
    apply perm
    · first
      | exact hq.2 a ha i hi j hj
      | exact hq.2 a ha j hj i hi
      | exact hq.2 i hi a ha j hj
      | exact hq.2 i hi j hj a ha
      | exact hq.2 j hj a ha i hi
      | exact hq.2 j hj i hi a ha
    · ext z
      simp [or_comm, or_left_comm]

theorem matchingCoordinate_pos_of_same_class {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} {q : Point} (hq : RainbowCenter p C q) (M : RainbowMatching C)
    {a c : Label b} (ha : a ≠ C.extra) {k : Fin 3}
    (hak : a ∈ C.classes k) (hck : c ∈ C.classes k) :
    0 < matchingCoordinate p M a (p c) := by
  obtain ⟨i, j, hij, hia, hja, he, hpart⟩ := matching_opposite_edge M ha
  have haA : a ∈ M.val.part a := by rw [hpart]; simp
  have hiA : i ∈ M.val.part a := by rw [hpart]; simp
  have hjA : j ∈ M.val.part a := by rw [hpart]; simp
  have hA : M.val.part a ∈ M.val.parts := M.val.part_mem.mpr (by simp [ha])
  have hcolor {u : Label b} (hu : u ∈ M.val.part a) : ∃ r, u ∈ C.classes r := by
    have hu' : u ∈ Finset.univ.erase C.extra := (M.val.le hA) hu
    rw [← C.cover, Finset.mem_biUnion] at hu'
    obtain ⟨r, -, hr⟩ := hu'
    exact ⟨r, hr⟩
  have huniq {u v : Label b} {r : Fin 3} (hu : u ∈ M.val.part a) (hv : v ∈ M.val.part a)
      (hur : u ∈ C.classes r) (hvr : v ∈ C.classes r) : u = v := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp ((M.prop.2 _ hA).2 r)
    have hu' := Finset.mem_inter.mpr ⟨hu, hur⟩
    have hv' := Finset.mem_inter.mpr ⟨hv, hvr⟩
    rw [hz, Finset.mem_singleton] at hu' hv'
    exact hu'.trans hv'.symm
  obtain ⟨r, hi⟩ := hcolor hiA
  obtain ⟨s, hj⟩ := hcolor hjA
  have hkr : k ≠ r := fun h => hia (huniq hiA haA hi (h ▸ hak))
  have hks : k ≠ s := fun h => hja (huniq hjA haA hj (h ▸ hak))
  have hrs : r ≠ s := fun h => hij (huniq hiA hjA (h ▸ hi) hj)
  have hac := rainbow_center_permuted hq hkr hks hrs hak hi hj
  have hcc := rainbow_center_permuted hq hkr hks hrs hck hi hj
  have hci : c ≠ i := (Finset.disjoint_iff_ne.mp (C.disjoint hkr)) _ hck _ hi
  have hcj : c ≠ j := (Finset.disjoint_iff_ne.mp (C.disjoint hks)) _ hck _ hj
  have hpa := ((open_triangle_iff_signed_coordinates (rainbow_generic_orient_ne hp hia.symm hja.symm hij)).mp hac).1
  have hpc := ((open_triangle_iff_signed_coordinates (rainbow_generic_orient_ne hp hci hcj hij)).mp hcc).1
  rw [matchingCoordinate_eq_of_edge hij he]
  rcases div_pos_iff.mp hpa with ⟨hq', ha'⟩ | ⟨hq', ha'⟩ <;>
    rcases div_pos_iff.mp hpc with ⟨hq'', hc'⟩ | ⟨hq'', hc'⟩
  · exact div_pos hc' ha'
  · linarith
  · linarith
  · exact div_pos_of_neg_of_neg hc' ha'

theorem mem_matching_edge_hull_of_zero {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} (M : RainbowMatching C) {a : Label b} (ha : a ≠ C.extra)
    {x : Point} (hx : x ∈ hull p (M.val.part a)) (hzero : matchingCoordinate p M a x = 0) :
    x ∈ hull p ((M.val.part a).erase a) := by
  obtain ⟨i, j, hij, hia, hja, he, hpart⟩ := matching_opposite_edge M ha
  have hx' : x ∈ convexHull ℝ ({p a, p i, p j} : Set Point) := by simpa [hull, hpart] using hx
  rw [convexHull_insert (Set.insert_nonempty _ _), mem_convexJoin] at hx'
  obtain ⟨u, hu, y, hy, hxy⟩ := hx'
  have hUa : u = p a := Set.mem_singleton_iff.mp hu
  subst u
  obtain ⟨f, hf⟩ := matchingCoordinate_isAffine p M a
  have hva := matchingCoordinate_label_values hp M ha
  have hfa : f (p a) = 1 := (hf _).trans hva.1
  have hfx : f x = 0 := (hf _).trans hzero
  have hy0 : f y = 0 := by
    refine Set.mem_singleton_iff.mp ((convexHull_min (t := f ⁻¹' ({0} : Set ℝ)) ?_
      ((convex_singleton (0 : ℝ)).affine_preimage f)) hy)
    intro z hz
    rcases (show z = p i ∨ z = p j from by simpa using hz) with rfl | rfl
    · exact Set.mem_singleton_iff.mpr ((hf _).trans ((hva.2 i).2 (by rw [he]; simp)))
    · exact Set.mem_singleton_iff.mpr ((hf _).trans ((hva.2 j).2 (by rw [he]; simp)))
  obtain ⟨r, s, hr, hs, hrs, hxrs⟩ := hxy
  have hxline : AffineMap.lineMap (p a) y s = x := by
    rw [AffineMap.lineMap_apply_module, show 1 - s = r by linarith]
    exact hxrs
  have heval := f.apply_lineMap (p a) y s
  rw [hxline, AffineMap.lineMap_apply_ring, hfa, hy0, hfx] at heval
  have hs1 : s = 1 := by linarith
  have hxy' : x = y := by rw [← hxline, hs1]; simp
  simpa [he, hull, hxy'] using hy

private theorem matching_part_hull_iff {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} (M : RainbowMatching C) {A : Finset (Label b)} (hA : A ∈ M.val.parts)
    (x : Point) : x ∈ hull p A ↔ ∀ a ∈ A, 0 ≤ matchingCoordinate p M a x := by
  have hcard := (M.prop.2 A hA).1
  obtain ⟨a, haA⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have ha : a ≠ C.extra := (Finset.mem_erase.mp ((M.val.le hA) haA)).1
  have ha' := M.val.part_eq_of_mem hA haA
  obtain ⟨i, j, hij, hia, hja, he, hpart⟩ := matching_opposite_edge M ha
  have hAeq : A = {a, i, j} := ha'.symm.trans hpart
  have hi := M.val.part_eq_of_mem hA (show i ∈ A by rw [hAeq]; simp)
  have hj := M.val.part_eq_of_mem hA (show j ∈ A by rw [hAeq]; simp)
  have hei : (M.val.part i).erase i = {j, a} := by
    rw [hi, hAeq]
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hej : (M.val.part j).erase j = {a, i} := by
    rw [hj, hAeq]
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hhull : hull p A = convexHull ℝ ({p a, p i, p j} : Set Point) := by simp [hull, hAeq]
  rw [hhull, triangle_hull_iff_signed_coordinates (rainbow_generic_orient_ne hp hia.symm hja.symm hij)]
  rw [hAeq]
  have hca := matchingCoordinate_eq_of_edge (p := p) hij he x
  have hci := matchingCoordinate_eq_of_edge (p := p) hja hei x
  have hcj := matchingCoordinate_eq_of_edge (p := p) hia.symm hej x
  simp only [← hca, ← hci, ← hcj, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

theorem matchingCoordinate_pos_at_center {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} {q : Point} (hq : RainbowCenter p C q) (M : RainbowMatching C)
    {a : Label b} (ha : a ≠ C.extra) : 0 < matchingCoordinate p M a q := by
  obtain ⟨i, j, hij, hia, hja, he, -⟩ := matching_opposite_edge M ha
  have hm : a ∈ Finset.univ.erase C.extra := by simp [ha]
  have hA : M.val.part a ∈ M.val.parts := M.val.part_mem.mpr hm
  have hB := M.prop.2 _ hA
  have hselect (r : Fin 3) : ∃ u, u ∈ M.val.part a ∧ u ∈ C.classes r := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (M.val.part a ∩ C.classes r).card by rw [hB.2 r]; decide)
    exact ⟨u, Finset.mem_inter.mp hu⟩
  obtain ⟨u, huA, hu⟩ := hselect 0
  obtain ⟨v, hvA, hv⟩ := hselect 1
  obtain ⟨w, hwA, hw⟩ := hselect 2
  have huv : u ≠ v := Finset.disjoint_iff_ne.mp (C.disjoint (show (0 : Fin 3) ≠ 1 by decide)) _ hu _ hv
  have huw : u ≠ w := Finset.disjoint_iff_ne.mp (C.disjoint (show (0 : Fin 3) ≠ 2 by decide)) _ hu _ hw
  have hvw : v ≠ w := Finset.disjoint_iff_ne.mp (C.disjoint (show (1 : Fin 3) ≠ 2 by decide)) _ hv _ hw
  have hparts : M.val.part a = {u, v, w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases (show z = u ∨ z = v ∨ z = w from by simpa using hz) with rfl | rfl | rfl <;> assumption
    · rw [hB.1]
      simp [Finset.card_insert_of_notMem, huv, huw, hvw]
  have hqopen := hq.2 u hu v hv w hw
  have hqA : q ∈ hull p (M.val.part a) := by
    simpa [hull, hparts] using interior_subset hqopen
  have hnonneg := (matching_part_hull_iff hp M hA q).1 hqA a (M.val.mem_part hm)
  have hne := div_ne_zero (hq.1 i j hij) (rainbow_generic_orient_ne hp hij hia hja)
  exact lt_of_le_of_ne hnonneg (by rw [matchingCoordinate_eq_of_edge hij he]; exact Ne.symm hne)

private theorem rainbow_affine_chart_linear_bijective (F : Point →ᵃ[ℝ] (ℝ × ℝ))
    {x a z : Point} {s t : ℝ} (hx : F x = (0, 0)) (ha : F a = (1, t))
    (hz : F z = (0, s)) (hs : s ≠ 0) : Function.Bijective F.linear := by
  have hlin (y : Point) : F.linear (y - x) = F y := by
    have h' := F.map_vadd x (y - x)
    change F (y - x + x) = F.linear (y - x) + F x at h'
    rw [sub_add_cancel, hx, show ((0, 0) : ℝ × ℝ) = 0 from rfl, add_zero] at h'
    exact h'.symm
  have hFa := (hlin a).trans ha
  have hFz := (hlin z).trans hz
  have hsF : Function.Surjective F.linear := by
    rintro ⟨u, v⟩
    refine ⟨u • (a - x) + ((v - u * t) / s) • (z - x), ?_⟩
    rw [map_add, map_smul, map_smul, hFa, hFz]
    apply Prod.ext
    · simp [smul_eq_mul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp [hs]
      ring
  have hd : Module.finrank ℝ Point = Module.finrank ℝ (ℝ × ℝ) := by
    simp [finrank_euclideanSpace, Module.finrank_prod]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hsF, hsF⟩

private theorem rainbow_generic_no_concurrence {n : ℕ} {p : Fin n → Point} (hp : Generic p)
    {a b c d e f : Fin n} (h : [a, b, c, d, e, f].Nodup) {x : Point}
    (hab : orient (p a) (p b) x = 0) (hcd : orient (p c) (p d) x = 0)
    (hef : orient (p e) (p f) x = 0) : False := by
  have hv : Function.Injective (![a, b, c, d, e, f] : Fin 6 → Fin n) := by
    apply List.nodup_ofFn.mp
    simpa [List.ofFn_succ] using h
  apply hp.2 _ hv
  simp [lineDet, Matrix.det_fin_three, lineCoordinates, cross]
  simp only [orient, cross, PiLp.sub_apply] at hab hcd hef
  linear_combination
    ((p c 1 - p d 1) * (p f 0 - p e 0) - (p e 1 - p f 1) * (p d 0 - p c 0)) * hab +
    ((p e 1 - p f 1) * (p b 0 - p a 0) - (p a 1 - p b 1) * (p f 0 - p e 0)) * hcd +
    ((p a 1 - p b 1) * (p d 0 - p c 0) - (p c 1 - p d 1) * (p b 0 - p a 0)) * hef

theorem rainbow_region_coordinates {b : ℕ} (hb : 1 ≤ b) {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} {q : Point} (hq : RainbowCenter p C q) (M : RainbowMatching C) :
    RegionCoordinates p q M := by
  have hcompact (A : Finset (Label b)) : IsCompact (hull p A) :=
    ((A.finite_toSet).image p).isCompact_convexHull ℝ
  have hclosed : IsClosed (matchingRegion p M) :=
    isClosed_iInter (fun A => isClosed_iInter (fun _ => (hcompact A).isClosed))
  obtain ⟨A, hA⟩ := Finset.card_pos.mp (show 0 < M.val.parts.card by rw [M.prop.1]; omega)
  have hsub : matchingRegion p M ⊆ hull p A := by
    intro x hx
    simp only [matchingRegion, Set.mem_iInter] at hx
    exact hx A hA
  have hR (x : Point) : x ∈ matchingRegion p M ↔ ∀ a, a ≠ C.extra → 0 ≤ matchingCoordinate p M a x := by
    simp only [matchingRegion, Set.mem_iInter]
    constructor
    · intro hx a ha
      have hm : a ∈ Finset.univ.erase C.extra := by simp [ha]
      have hB := M.val.part_mem.mpr hm
      exact (matching_part_hull_iff hp M hB x).1 (hx _ hB) a (M.val.mem_part hm)
    · intro hx B hB
      exact (matching_part_hull_iff hp M hB x).2 fun a ha =>
        hx a (Finset.mem_erase.mp ((M.val.le hB) ha)).1
  refine ⟨(hcompact A).of_isClosed_subset hclosed hsub, ?_, hR⟩
  let U : Set Point := ⋂ a ∈ Finset.univ.erase C.extra, {x | 0 < matchingCoordinate p M a x}
  have hUopen : IsOpen U := isOpen_biInter_finset (fun a _ => isOpen_lt continuous_const
    (continuous_matchingCoordinate p M a))
  have hqU : q ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun a ha => matchingCoordinate_pos_at_center hp hq M ha
  have hUR : U ⊆ matchingRegion p M := by
    intro x hx
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true] at hx
    exact (hR x).2 fun a ha => (hx a ha).le
  exact interior_maximal hUR hUopen hqU

theorem rainbow_corner_geometry {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} (M : RainbowMatching C) : CornerGeometry p M := by
  intro x _
  let L := Label b
  have hact {a : L} (h : a ∈ activeLabels p M x) :
      a ≠ C.extra ∧ matchingCoordinate p M a x = 0 := by simpa [activeLabels] using h
  have hm {a : L} (h : a ∈ activeLabels p M x) : a ∈ Finset.univ.erase C.extra := by
    simp [(hact h).1]
  have hpartMem {a : L} (h : a ∈ activeLabels p M x) := M.val.part_mem.mpr (hm h)
  have hvals {a : L} (h : a ∈ activeLabels p M x) :=
    matchingCoordinate_label_values hp M (hact h).1
  have hdisj {a b : L} (ha : a ∈ activeLabels p M x) (hb : b ∈ activeLabels p M x)
      (h : M.val.part a ≠ M.val.part b) : Disjoint (M.val.part a) (M.val.part b) :=
    M.val.disjoint (hpartMem ha) (hpartMem hb) h
  have hedgezero {a i j : L} (ha : a ∈ activeLabels p M x)
      (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) (h : (M.val.part a).erase a = {i, j}) :
      orient (p i) (p j) x = 0 := by
    have he := (hact ha).2
    rw [matchingCoordinate_eq_of_edge hij h, div_eq_zero_iff] at he
    exact he.resolve_right (rainbow_generic_orient_ne hp hij hia hja)
  have hchart {a b : L} (ha : a ∈ activeLabels p M x) (hb : b ∈ activeLabels p M x)
      (hab : a ≠ b) :
      Function.Bijective (fun y : Point => (matchingCoordinate p M a y, matchingCoordinate p M b y)) := by
    obtain ⟨f, hf⟩ := matchingCoordinate_isAffine p M a
    obtain ⟨g, hg⟩ := matchingCoordinate_isAffine p M b
    let F := f.prod g
    have hF (y : Point) : F y = (matchingCoordinate p M a y, matchingCoordinate p M b y) := by
      simp [F, hf, hg]
    have hxF : F x = (0, 0) := by rw [hF, (hact ha).2, (hact hb).2]
    have haF : F (p a) = (1, matchingCoordinate p M b (p a)) := by rw [hF, (hvals ha).1]
    have hw : ∃ z : L, matchingCoordinate p M a (p z) = 0 ∧ matchingCoordinate p M b (p z) ≠ 0 := by
      by_cases h : M.val.part a = M.val.part b
      · refine ⟨b, (hvals ha).2 b |>.2 (Finset.mem_erase.mpr ⟨hab.symm, ?_⟩), ?_⟩
        · rw [h]; exact M.val.mem_part (hm hb)
        · simp [(hvals hb).1]
      · obtain ⟨i, j, hij, hia, hja, he, htri⟩ := matching_opposite_edge M (hact ha).1
        refine ⟨i, (hvals ha).2 i |>.2 (by rw [he]; simp), ?_⟩
        intro hz
        exact (Finset.disjoint_left.mp (hdisj ha hb h))
          (show i ∈ M.val.part a by rw [htri]; simp) (Finset.mem_erase.mp ((hvals hb).2 i |>.1 hz)).2
    obtain ⟨z, hza, hzb⟩ := hw
    have hzF : F (p z) = (0, matchingCoordinate p M b (p z)) := by rw [hF, hza]
    have hbF := rainbow_affine_chart_linear_bijective F hxF haF hzF hzb
    have hbF' : Function.Bijective F := ⟨F.linear_injective_iff.mp hbF.1, F.linear_surjective_iff.mp hbF.2⟩
    simpa only [funext hF] using hbF'
  have hsame {a b c : L} (ha : a ∈ activeLabels p M x) (hb : b ∈ activeLabels p M x)
      (hc : c ∈ activeLabels p M x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (h : M.val.part a = M.val.part b) : False := by
    obtain ⟨i, j, hij, hia, hja, -, htri⟩ := matching_opposite_edge M (hact ha).1
    have hba : b ∈ M.val.part a := by rw [h]; exact M.val.mem_part (hm hb)
    have hbij : b = i ∨ b = j := by
      rw [htri] at hba
      simpa [hab.symm] using hba
    obtain ⟨u, huA, hua, hub, huniq⟩ : ∃ u : L, u ∈ M.val.part a ∧ u ≠ a ∧ u ≠ b ∧
        ∀ v ∈ M.val.part a, v ≠ a → v ≠ b → v = u := by
      rcases hbij with rfl | rfl
      · refine ⟨j, by rw [htri]; simp, hja, hij.symm, ?_⟩
        intro v hv hva hvi
        simpa [htri, hva, hvi] using hv
      · refine ⟨i, by rw [htri]; simp, hia, hij, ?_⟩
        intro v hv hva hvj
        simpa [htri, hva, hvj] using hv
    have hza := (hvals ha).2 u |>.2 (Finset.mem_erase.mpr ⟨hua, huA⟩)
    have hzb := (hvals hb).2 u |>.2 (Finset.mem_erase.mpr ⟨hub, h ▸ huA⟩)
    have hxu : x = p u := (hchart ha hb hab).1 (Prod.ext ((hact ha).2.trans hza.symm) ((hact hb).2.trans hzb.symm))
    have huc : u ∈ (M.val.part c).erase c := (hvals hc).2 u |>.1 (by rw [← hxu, (hact hc).2])
    have hAc : M.val.part c = M.val.part a :=
      (M.val.part_eq_of_mem (hpartMem hc) (Finset.mem_erase.mp huc).2).symm.trans
        (M.val.part_eq_of_mem (hpartMem ha) huA)
    have hcA : c ∈ M.val.part a := hAc ▸ M.val.mem_part (hm hc)
    exact (Finset.mem_erase.mp huc).1 (huniq c hcA hac.symm hbc.symm).symm
  refine ⟨?_, ?_⟩
  · by_contra! hcard
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard
    by_cases hAB : M.val.part a = M.val.part b
    · exact hsame ha hb hc hab hac hbc hAB
    by_cases hAC : M.val.part a = M.val.part c
    · exact hsame ha hc hb hac hab hbc.symm hAC
    by_cases hBC : M.val.part b = M.val.part c
    · exact hsame hb hc ha hbc hab.symm hac.symm hBC
    obtain ⟨i, j, hij, hia, hja, heA, htA⟩ := matching_opposite_edge M (hact ha).1
    obtain ⟨k, l, hkl, hkb, hlb, heB, htB⟩ := matching_opposite_edge M (hact hb).1
    obtain ⟨r, s, hrs, hrc, hsc, heC, htC⟩ := matching_opposite_edge M (hact hc).1
    have hs (u v w : L) (h : M.val.part u = {u, v, w}) :
        ∀ z ∈ [v, w], z ∈ M.val.part u := by
      intro z hz
      rw [h]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      exact Finset.mem_insert_of_mem (by simpa using hz)
    have ha' := hs a i j htA
    have hb' := hs b k l htB
    have hc' := hs c r s htC
    have hdAB := Finset.disjoint_iff_ne.mp (hdisj ha hb hAB)
    have hdAC := Finset.disjoint_iff_ne.mp (hdisj ha hc hAC)
    have hdBC := Finset.disjoint_iff_ne.mp (hdisj hb hc hBC)
    have hnAB : ([i, j] ++ [k, l]).Nodup := List.nodup_append.mpr
      ⟨by simp [hij], by simp [hkl], fun u hu v hv => hdAB _ (ha' _ hu) _ (hb' _ hv)⟩
    have hn : (([i, j] ++ [k, l]) ++ [r, s]).Nodup := List.nodup_append.mpr
      ⟨hnAB, by simp [hrs], fun u hu v hv => (List.mem_append.mp hu).elim
        (fun hu => hdAC _ (ha' _ hu) _ (hc' _ hv)) (fun hu => hdBC _ (hb' _ hu) _ (hc' _ hv))⟩
    exact rainbow_generic_no_concurrence hp hn
      (hedgezero ha hij hia hja heA) (hedgezero hb hkl hkb hlb heB) (hedgezero hc hrs hrc hsc heC)
  · intro a ha b hb hab
    have hB := hchart ha hb hab
    refine ⟨hB, ?_⟩
    by_cases hpart : M.val.part a = M.val.part b
    · have hz : matchingCoordinate p M a (p b) = 0 := (hvals ha).2 b |>.2 (Finset.mem_erase.mpr
        ⟨hab.symm, by rw [hpart]; exact M.val.mem_part (hm hb)⟩)
      simp [cornerProduct, hz]
    · intro hdet
      obtain ⟨f, hf⟩ := matchingCoordinate_isAffine p M a
      obtain ⟨g, hg⟩ := matchingCoordinate_isAffine p M b
      let ξ := matchingCoordinate p M a (p b)
      let η := matchingCoordinate p M b (p a)
      have hprod : ξ * η = 1 := by change 1 - ξ * η = 0 at hdet; linarith
      let y := AffineMap.lineMap x (p a) ξ
      have hfY : matchingCoordinate p M a y = ξ := by
        simpa only [y, hf, AffineMap.lineMap_apply_ring, (hact ha).2, (hvals ha).1,
          mul_zero, mul_one, zero_add] using f.apply_lineMap x (p a) ξ
      have hgY : matchingCoordinate p M b y = ξ * η := by
        simpa only [y, hg, AffineMap.lineMap_apply_ring, (hact hb).2,
          mul_zero, zero_add] using g.apply_lineMap x (p a) ξ
      have hy : y = p b := hB.1 (Prod.ext hfY (hgY.trans (hprod.trans (hvals hb).1.symm)))
      have habx : orient (p a) (p b) x = 0 := by
        rw [← hy]
        simp only [y, AffineMap.lineMap_apply_module, orient, cross, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      obtain ⟨i, j, hij, hia, hja, heA, htA⟩ := matching_opposite_edge M (hact ha).1
      obtain ⟨k, l, hkl, hkb, hlb, heB, htB⟩ := matching_opposite_edge M (hact hb).1
      have hd := hdisj ha hb hpart
      rw [htA, htB] at hd
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hd
      have hn : [i, j, k, l, a, b].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        grind
      exact rainbow_generic_no_concurrence hp hn
        (hedgezero ha hij hia hja heA) (hedgezero hb hkl hkb hlb heB) habx

theorem rainbow_no_defect {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} {q : Point} (hq : RainbowCenter p C q) (M : RainbowMatching C)
    (hc : CornerGeometry p M) : NoDefectiveCorner p M := by
  clear hc
  intro x hx a ha a' ha' haa' ⟨hξ, hη, hprod⟩
  have hact {u : Label b} (hu : u ∈ activeLabels p M x) :
      u ≠ C.extra ∧ matchingCoordinate p M u x = 0 := by simpa [activeLabels] using hu
  have hm {u : Label b} (hu : u ≠ C.extra) : u ∈ Finset.univ.erase C.extra := by simp [hu]
  have ha0 := (hact ha).1
  have ha'0 := (hact ha').1
  have hvals := matchingCoordinate_label_values hp M ha0
  have hvals' := matchingCoordinate_label_values hp M ha'0
  by_cases hs : M.val.part a = M.val.part a'
  · have hz : matchingCoordinate p M a (p a') = 0 := (hvals.2 a').2 (Finset.mem_erase.mpr
      ⟨haa'.symm, by rw [hs]; exact M.val.mem_part (hm ha'0)⟩)
    linarith
  have hclass {u : Label b} (hu : u ≠ C.extra) : ∃ k, u ∈ C.classes k := by
    have hu' := hm hu
    rw [← C.cover, Finset.mem_biUnion] at hu'
    obtain ⟨k, -, hk⟩ := hu'
    exact ⟨k, hk⟩
  obtain ⟨k, hak⟩ := hclass ha0
  obtain ⟨l, ha'l⟩ := hclass ha'0
  by_cases hkl : k = l
  · exact (not_lt_of_ge (matchingCoordinate_pos_of_same_class hp hq M ha0 hak (hkl.symm ▸ ha'l)).le) hξ
  obtain ⟨r, hrk, hrl⟩ : ∃ r : Fin 3, r ≠ k ∧ r ≠ l := by fin_cases k <;> fin_cases l <;> decide
  have hA := M.val.part_mem.mpr (hm ha0)
  have hB := M.prop.2 _ hA
  have hsel (s : Fin 3) : ∃ v, v ∈ M.val.part a ∧ v ∈ C.classes s := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (M.val.part a ∩ C.classes s).card by rw [hB.2 s]; decide)
    exact ⟨v, Finset.mem_inter.mp hv⟩
  obtain ⟨u, huA, hur⟩ := hsel r
  obtain ⟨v, hvA, hvl⟩ := hsel l
  have hau : a ≠ u := Finset.disjoint_iff_ne.mp (C.disjoint hrk.symm) _ hak _ hur
  have hav : a ≠ v := Finset.disjoint_iff_ne.mp (C.disjoint hkl) _ hak _ hvl
  have huv : u ≠ v := Finset.disjoint_iff_ne.mp (C.disjoint hrl) _ hur _ hvl
  have hAeq : M.val.part a = {a, u, v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases (show z = a ∨ z = u ∨ z = v from by simpa using hz) with rfl | rfl | rfl
      · exact M.val.mem_part (hm ha0)
      · exact huA
      · exact hvA
    · rw [hB.1]
      simp [Finset.card_insert_of_notMem, hau, hav, huv]
  have he : (M.val.part a).erase a = {u, v} := by
    rw [hAeq, Finset.erase_insert (by simp [hau, hav])]
  have hxA : x ∈ hull p (M.val.part a) := by
    simp only [matchingRegion, Set.mem_iInter] at hx
    exact hx _ hA
  have hxedge : x ∈ convexHull ℝ ({p u, p v} : Set Point) := by
    simpa [hull, he] using mem_matching_edge_hull_of_zero hp M ha0 hxA (hact ha).2
  obtain ⟨f, hf⟩ := matchingCoordinate_isAffine p M a
  obtain ⟨g, hg⟩ := matchingCoordinate_isAffine p M a'
  have hvpos : 0 < g (p v) := by rw [hg]; exact matchingCoordinate_pos_of_same_class hp hq M ha'0 ha'l hvl
  have hunonpos : g (p u) ≤ 0 := by
    by_contra! h
    have hsub : convexHull ℝ ({p u, p v} : Set Point) ⊆ g ⁻¹' Set.Ioi 0 := by
      refine convexHull_min ?_ ((convex_Ioi (0 : ℝ)).affine_preimage g)
      intro z hz
      rcases (show z = p u ∨ z = p v from by simpa using hz) with rfl | rfl
      · exact h
      · exact hvpos
    have hpX : 0 < g x := hsub hxedge
    rw [hg, (hact ha').2] at hpX
    exact (lt_irrefl 0) hpX
  let ξ := matchingCoordinate p M a (p a')
  let η := matchingCoordinate p M a' (p a)
  change ξ < 0 at hξ
  change η < 0 at hη
  change 1 < ξ * η at hprod
  have hnξ : 0 < -ξ := neg_pos.mpr hξ
  have hsep : 1 / (-ξ) < -η := (div_lt_iff₀ hnξ).2 (by nlinarith)
  obtain ⟨μ, hμlo, hμhi⟩ := exists_between hsep
  have hμ : 0 < μ := lt_trans (div_pos one_pos hnξ) hμlo
  have hAneg : μ + η < 0 := by linarith
  have hBneg : μ * ξ + 1 < 0 := by
    have hμlo' := (div_lt_iff₀ hnξ).mp hμlo
    nlinarith
  let F : Point →ᵃ[ℝ] ℝ := μ • f + g
  have hF (z : Point) : F z = μ * matchingCoordinate p M a z + matchingCoordinate p M a' z := by
    change μ * f z + g z = _
    rw [hf, hg]
  have hFa : F (p a) ≤ 0 := by rw [hF, hvals.1, mul_one]; exact hAneg.le
  have hFa' : F (p a') ≤ 0 := by rw [hF, hvals'.1]; exact hBneg.le
  have hFu : F (p u) ≤ 0 := by
    rw [hF, (hvals.2 u).2 (by rw [he]; simp), mul_zero, zero_add, ← hg]
    exact hunonpos
  have hqtri : q ∈ convexHull ℝ ({p u, p a, p a'} : Set Point) :=
    interior_subset (rainbow_center_permuted hq hrk hrl hkl hur hak ha'l)
  have hsub : convexHull ℝ ({p u, p a, p a'} : Set Point) ⊆ F ⁻¹' Set.Iic 0 := by
    refine convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage F)
    intro z hz
    rcases (show z = p u ∨ z = p a ∨ z = p a' from by simpa using hz) with rfl | rfl | rfl
    · exact hFu
    · exact hFa
    · exact hFa'
  have hFq : 0 < F q := by
    rw [hF]
    exact add_pos (mul_pos hμ (matchingCoordinate_pos_at_center hp hq M ha0))
      (matchingCoordinate_pos_at_center hp hq M ha'0)
  exact (not_lt_of_ge (show F q ≤ 0 from hsub hqtri)) hFq

end PlanarTverberg
end

section
open Set Filter
open scoped Topology BigOperators

namespace PlanarTverberg

private noncomputable def rayCrossForm (d : Point) : Point →L[ℝ] ℝ :=
  d 0 • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 - d 1 • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0

theorem rayFirstEntry {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hn : ∃ i, a i < 0) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      (∀ i, 0 ≤ a i + t * (b i - a i)) ∧
      (∃ i, a i < 0 ∧ a i + t * (b i - a i) = 0) ∧
      (∀ r < t, ∃ i, a i + r * (b i - a i) < 0) ∧
      ∀ i, a i < 0 → (a i + t * (b i - a i) = 0 ↔
        ∀ j, a j < 0 → (-a j) * (b i - a i) ≤ (-a i) * (b j - a j)) := by
  classical
  let N := Finset.univ.filter (fun i => a i < 0)
  let τ := fun i => -a i / (b i - a i)
  have hmem (i : ι) : i ∈ N ↔ a i < 0 := by simp [N]
  have hN : N.Nonempty := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, (hmem i).2 hi⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image N τ hN
  have hden (i : ι) (hi : a i < 0) : 0 < b i - a i := sub_pos.mpr (hi.trans_le (hb i))
  have hkneg := (hmem k).1 hk
  have ht₀ : 0 < τ k := div_pos (neg_pos.mpr hkneg) (hden k hkneg)
  have ht₁ : τ k ≤ 1 := (div_le_iff₀ (hden k hkneg)).2 (by linarith [hb k])
  have htight (i : ι) (hi : a i < 0) :
      a i + τ k * (b i - a i) = 0 ↔ τ i = τ k := by
    rw [show τ i = -a i / (b i - a i) from rfl, div_eq_iff (hden i hi).ne']
    constructor <;> intro h <;> linarith
  refine ⟨τ k, ⟨ht₀, ht₁⟩, ?_, ⟨k, hkneg, (htight k hkneg).2 rfl⟩, ?_, ?_⟩
  · intro i
    by_cases hi : a i < 0
    · have hh := (div_le_iff₀ (hden i hi)).1 (hmax i ((hmem i).2 hi))
      linarith
    · have hh₁ := mul_nonneg (sub_nonneg.mpr ht₁) (le_of_not_gt hi)
      have hh₂ := mul_nonneg ht₀.le (hb i)
      linarith
  · intro r hr
    refine ⟨k, ?_⟩
    have hh := mul_lt_mul_of_pos_right hr (hden k hkneg)
    linarith [(htight k hkneg).2 rfl]
  · intro i hi
    rw [htight i hi]
    have compare (j : ι) (hj : a j < 0) :
        τ j ≤ τ i ↔ (-a j) * (b i - a i) ≤ (-a i) * (b j - a j) :=
      div_le_div_iff₀ (hden j hj) (hden i hi)
    constructor
    · intro he j hj
      exact (compare j hj).1 (he ▸ hmax j ((hmem j).2 hj))
    · intro hh
      exact le_antisymm (hmax i ((hmem i).2 hi)) ((compare k hkneg).2 (hh k hkneg))

theorem halfplane_local_step {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E →L[ℝ] ℝ) (c : ι → ℝ) {x d : E}
    (hx : ∀ i, 0 ≤ f i x + c i)
    (hd : ∀ i, f i x + c i = 0 → 0 ≤ f i d) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, 0 ≤ f i (x + e • d) + c i := by
  have hev : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ f i (x + e • d) + c i := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : f i x + c i = 0
    · filter_upwards [self_mem_nhdsWithin] with e he
      change 0 < e at he
      rw [map_add, map_smul, smul_eq_mul, add_right_comm, h, zero_add]
      exact mul_nonneg he.le (hd i h)
    · have hpos : 0 < f i x + c i := lt_of_le_of_ne (hx i) (Ne.symm h)
      have hcont : Continuous (fun e : ℝ => f i (x + e • d) + c i) := by fun_prop
      have he : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), 0 < f i (x + e • d) + c i :=
        (isOpen_lt continuous_const hcont).mem_nhds (by simpa using hpos)
      exact (he.filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le)
  have he : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  exact (he.and hev).exists

theorem extreme_direction_sweep {K : Set Point} {v : Point}
    (hK : IsCompact K) (hi : (interior K).Nonempty) (A : Point →L[ℝ] ℝ)
    (hA : ∀ y ∈ K, 0 < A (y - v)) :
    ∃ y₀ ∈ K, ∃ y₁ ∈ K,
      (∀ y ∈ K, cross (y₀ - v) (y - v) ≤ 0) ∧
      (∀ y ∈ K, 0 ≤ cross (y₁ - v) (y - v)) ∧
      ∀ s t : ℝ, s < t →
        cross ((1 - s) • y₀ + s • y₁ - v) ((1 - t) • y₀ + t • y₁ - v) < 0 := by
  obtain ⟨q, hq⟩ := hi
  have hqK := interior_subset hq
  let B := rayCrossForm (q - v)
  have hB (u : Point) : B u = cross (q - v) u := by
    simp only [B, rayCrossForm, sub_apply, smul_apply, smul_eq_mul]
    rfl
  let e₀ : Point := PiLp.single 2 0 1
  let e₁ : Point := PiLp.single 2 1 1
  have hcoord (u : Point) : A u = u 0 * A e₀ + u 1 * A e₁ := by
    have hu : u 0 • e₀ + u 1 • e₁ = u := by
      apply PiLp.ext
      intro i
      change (u 0 • e₀ + u 1 • e₁) i = u i
      fin_cases i <;> simp [e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      A u = A (u 0 • e₀ + u 1 • e₁) := congrArg A hu.symm
      _ = _ := by simp [smul_eq_mul]
  have hdet (u z : Point) :
      B z * A u - B u * A z = A (q - v) * cross u z := by
    rw [hB u, hB z, hcoord u, hcoord z, hcoord (q - v)]
    unfold cross
    ring
  let g := fun y : Point => B (y - v) / A (y - v)
  have hg : ContinuousOn g K := by
    have hA' : Continuous (fun y : Point => A (y - v)) := by fun_prop
    have hB' : Continuous (fun y : Point => B (y - v)) := by fun_prop
    exact hB'.continuousOn.div hA'.continuousOn (fun y hy => (hA y hy).ne')
  obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn ⟨q, hqK⟩ hg
  obtain ⟨y₁, hy₁, hmin⟩ := hK.exists_isMinOn ⟨q, hqK⟩ hg
  have hsign {y z : Point} (hy : y ∈ K) (hz : z ∈ K) (hle : g z ≤ g y) :
      cross (y - v) (z - v) ≤ 0 := by
    have h := (div_le_div_iff₀ (hA z hz) (hA y hy)).1 hle
    have hprod : A (q - v) * cross (y - v) (z - v) ≤ 0 := by
      rw [← hdet]
      exact sub_nonpos.mpr h
    by_contra! hp
    exact (not_lt_of_ge hprod) (mul_pos (hA q hqK) hp)
  
  let e : Point := WithLp.toLp 2 ![-(q - v) 1, (q - v) 0]
  have heB : 0 < cross (q - v) e := by
    change 0 < (q - v) 0 * (q - v) 0 - (q - v) 1 * (-(q - v) 1)
    by_cases h₀ : (q - v) 0 = 0
    · have h₁ : (q - v) 1 ≠ 0 := by
        intro hh
        have heq := hcoord (q - v)
        rw [h₀, hh, zero_mul, zero_mul, add_zero] at heq
        exact (hA q hqK).ne' heq
      nlinarith [sq_pos_of_ne_zero h₁, sq_nonneg ((q - v) 0)]
    · nlinarith [sq_pos_of_ne_zero h₀, sq_nonneg ((q - v) 1)]
  have hcont : Continuous (fun t : ℝ => q + t • e) := by fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), q + t • e ∈ interior K :=
    (isOpen_interior.preimage hcont).mem_nhds (by simpa using hq)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨ε, hε, hqε⟩ := (ht.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  have hqεK := interior_subset hqε
  have hBq : B (q - v) = 0 := by rw [hB, cross]; ring
  have hBqε : 0 < B (q + ε • e - v) := by
    rw [show q + ε • e - v = (q - v) + ε • e by abel, map_add, map_smul,
      smul_eq_mul, hBq, zero_add, hB]
    exact mul_pos hε heB
  have hglt : g q < g (q + ε • e) := by
    dsimp only [g]
    rw [hBq, zero_div]
    exact div_pos hBqε (hA _ hqεK)
  have hlt : g y₁ < g y₀ := (hmin hqK).trans_lt (hglt.trans_le (hmax hqεK))
  have hneg : cross (y₀ - v) (y₁ - v) < 0 := by
    have h := (div_lt_div_iff₀ (hA _ hy₁) (hA _ hy₀)).1 hlt
    have hp : A (q - v) * cross (y₀ - v) (y₁ - v) < 0 := by
      rw [← hdet]
      exact sub_neg.mpr h
    by_contra! he
    exact hp.not_ge (mul_nonneg (hA q hqK).le he)
  refine ⟨y₀, hy₀, y₁, hy₁, fun y hy => hsign hy₀ hy (hmax hy), ?_, ?_⟩
  · intro y hy
    have h := hsign hy hy₁ (hmin hy)
    unfold cross at h ⊢
    linarith only [h]
  · intro s t hst
    have hidentity :
        cross ((1 - s) • y₀ + s • y₁ - v) ((1 - t) • y₀ + t • y₁ - v) =
          (t - s) * cross (y₀ - v) (y₁ - v) := by
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hidentity]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hst) hneg

set_option maxHeartbeats 400000 in

theorem positive_coincidence_of_halfplanes {ι : Type*} [Fintype ι]
    (f : ι → Point →L[ℝ] ℝ) (c : ι → ℝ) (w : ι → Point) (v : Point) (K : Set Point) :
    let β := fun i x => f i x + c i
    (∀ x, x ∈ K ↔ ∀ i, 0 ≤ β i x) →
    IsCompact K → (interior K).Nonempty → (∀ i, β i v ≠ 0) → (∀ i, β i (w i) = 1) →
    (∀ x ∈ K, ∀ i j, i ≠ j → β i x = 0 → β j x = 0 →
      (∀ k, β k x = 0 → k = i ∨ k = j) ∧
        Function.Bijective (fun y => (β i y, β j y)) ∧
        1 - β i (w j) * β j (w i) ≠ 0) →
    (∀ x ∈ K, ∀ i j, i ≠ j → β i x = 0 → β j x = 0 →
      ¬ (β i (w j) < 0 ∧ β j (w i) < 0 ∧ 1 < β i (w j) * β j (w i))) →
    v ∈ K ∨
      (∃ i x, x ∈ K ∧ β i x = 0 ∧ x ∈ segment ℝ v (w i)) ∨
      ∃ i j x, x ∈ K ∧ i ≠ j ∧ β i x = 0 ∧ β j x = 0 ∧
        β i (w j) * β j (w i) < 1 ∧ x ∈ convexHull ℝ ({v, w i, w j} : Set Point) := by
  intro β hK hcompact hint hnv hw hcorner hndefect
  classical
  by_cases hvK : v ∈ K
  · exact Or.inl hvK
  right
  let Good : Prop :=
    (∃ i x, x ∈ K ∧ β i x = 0 ∧ x ∈ segment ℝ v (w i)) ∨
    ∃ i j x, x ∈ K ∧ i ≠ j ∧ β i x = 0 ∧ β j x = 0 ∧
      β i (w j) * β j (w i) < 1 ∧ x ∈ convexHull ℝ ({v, w i, w j} : Set Point)
  change Good
  have hneg : ∃ i, β i v < 0 := by
    simpa only [not_forall, not_le] using mt (hK v).2 hvK
  have hdiff (i : ι) (x y : Point) : f i (x - y) = β i x - β i y := by
    simp only [β, map_sub]
    ring
  have hstep (i : ι) (x y : Point) (t : ℝ) :
      β i (x + t • (y - x)) = β i x + t * (β i y - β i x) := by
    simp only [β, map_add, map_smul, map_sub, smul_eq_mul]
    ring
  have hstep₂ (i : ι) (x d e : Point) (a b : ℝ) :
      β i (x + a • d + b • e) = β i x + a * f i d + b * f i e := by
    simp only [β, map_add, map_smul, smul_eq_mul]
    ring
  have hform (d z : Point) : rayCrossForm d z = cross d z := by
    simp only [rayCrossForm, sub_apply, smul_apply, smul_eq_mul]
    rfl
  have hside {x y : Point} {t : ℝ} (h : x = v + t • (y - v)) (z : Point) :
      rayCrossForm (x - v) (z - x) = t * cross (y - v) (z - v) := by
    rw [hform, h]
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hvanish (x : Point) : rayCrossForm (x - v) (v - x) = 0 := by
    simp only [hform, cross, PiLp.sub_apply]
    ring
  
  have localSupport {x : Point} {D : Point →L[ℝ] ℝ} (hx : x ∈ K)
      (hsupp : ∀ y ∈ K, D (y - x) ≤ 0) {z : Point}
      (hz : ∀ i, β i x = 0 → 0 ≤ β i z) : D (z - x) ≤ 0 := by
    obtain ⟨t, ht, he⟩ := halfplane_local_step f c ((hK x).1 hx) (d := z - x) (by
      intro i hi
      change β i x = 0 at hi
      rw [hdiff, hi, sub_zero]
      exact hz i hi)
    have h := hsupp (x + t • (z - x)) ((hK _).2 he)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
    by_contra! hv
    exact h.not_gt (mul_pos ht hv)
  
  have cornerChart {x : Point} {i j : ι} (hi : β i x = 0) (hj : β j x = 0)
      (hbij : Function.Bijective (fun y => (β i y, β j y))) :
      ∃ u z : Point, β i u = 1 ∧ β j u = 0 ∧ β i z = 0 ∧ β j z = 1 ∧
        ∀ (D : Point →L[ℝ] ℝ) y, D (y - x) = D (u - x) * β i y + D (z - x) * β j y := by
    obtain ⟨u, hu⟩ := hbij.2 (1, 0)
    obtain ⟨z, hz⟩ := hbij.2 (0, 1)
    have hui : β i u = 1 := congrArg Prod.fst hu
    have huj : β j u = 0 := congrArg Prod.snd hu
    have hzi : β i z = 0 := congrArg Prod.fst hz
    have hzj : β j z = 1 := congrArg Prod.snd hz
    refine ⟨u, z, hui, huj, hzi, hzj, ?_⟩
    intro D y
    have heq : x + β i y • (u - x) + β j y • (z - x) = y := by
      apply hbij.1
      apply Prod.ext
      · change β i (x + β i y • (u - x) + β j y • (z - x)) = β i y
        rw [hstep₂, hdiff, hdiff, hi, hui, hzi]
        ring
      · change β j (x + β i y • (u - x) + β j y • (z - x)) = β j y
        rw [hstep₂, hdiff, hdiff, hj, huj, hzj]
        ring
    have hh : y - x = β i y • (u - x) + β j y • (z - x) := by
      calc
        y - x = x + β i y • (u - x) + β j y • (z - x) - x := by rw [heq]
        _ = _ := by abel
    rw [hh, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (β i y), mul_comm (β j y)]
  have singleWitness {x : Point} {i : ι} (hx : x ∈ K) (hi : β i x = 0)
      (hiv : β i v < 0) (hline : rayCrossForm (x - v) (w i - x) = 0) : Good := by
    left
    refine ⟨i, x, hx, hi, ?_⟩
    let d := x - v
    let e := w i - v
    have he : f i e = 1 - β i v := by rw [hdiff, hw]
    have hd : f i d = -β i v := by rw [hdiff, hi, zero_sub]
    have hepos : 0 < f i e := by linarith
    have hde : cross d e = 0 := by
      rw [hform] at hline
      calc
        cross d e = cross (x - v) (w i - x) := by
          dsimp only [d, e, cross, PiLp.sub_apply]
          ring
        _ = 0 := hline
    let t := f i d / f i e
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hepos.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hepos).2 (by linarith)
    have hvect : d = t • e := by
      apply PiLp.ext
      intro k
      have hscale : e k • d = d k • e := by
        apply PiLp.ext
        intro l
        change e k * d l = d k * e l
        unfold cross at hde
        fin_cases k <;> fin_cases l
        · exact mul_comm _ _
        · change e 0 * d 1 = d 0 * e 1
          linarith only [hde]
        · change e 1 * d 0 = d 1 * e 0
          linarith only [hde]
        · exact mul_comm _ _
      have hh := congrArg (f i) hscale
      simp only [map_smul, smul_eq_mul] at hh
      change d k = (f i d / f i e) * e k
      calc
        d k = (e k * f i d) / f i e := (eq_div_iff hepos.ne').2 (by linarith only [hh])
        _ = (f i d / f i e) * e k := by ring
    refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, ?_⟩
    have h₀ : x = v + t • (w i - v) := by
      calc x = v + d := by dsimp only [d]; abel
           _ = _ := by rw [hvect]
    rw [h₀, sub_smul, one_smul, smul_sub]
    abel
  have solveWeights (X Y ξ η : ℝ) (hD : 1 - ξ * η ≠ 0) :
      let a := (-X + Y * ξ) / (1 - ξ * η)
      let b := (-Y + X * η) / (1 - ξ * η)
      X + a + b * ξ = 0 ∧ Y + a * η + b = 0 := by
    dsimp only
    constructor <;> field_simp <;> ring
  have pairWitness {x : Point} {i j : ι} (hx : x ∈ K) (hij : i ≠ j)
      (hi : β i x = 0) (hj : β j x = 0) (hprod : β i (w j) * β j (w i) < 1)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hX : β i v + a + b * β i (w j) = 0)
      (hY : β j v + a * β j (w i) + b = 0) : Good := by
    right
    refine ⟨i, j, x, hx, hij, hi, hj, hprod, ?_⟩
    let r := (1 + a + b)⁻¹
    have hpos : 0 < 1 + a + b := by linarith
    have hr : 0 < r := inv_pos.mpr hpos
    have hsum : r + r * a + r * b = 1 := by
      calc
        _ = r * (1 + a + b) := by ring
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    let z := r • v + (r * a) • w i + (r * b) • w j
    have hz (k : ι) : β k z = r * (β k v + a * β k (w i) + b * β k (w j)) := by
      simp only [β, z, map_add, map_smul, smul_eq_mul]
      linear_combination -(c k) * hsum
    have hbij := (hcorner x hx i j hij hi hj).2.1
    have hzx : z = x := hbij.1 (Prod.ext (by
      change β i z = β i x
      rw [hz, hi, hw, mul_one, hX, mul_zero]) (by
      change β j z = β j x
      rw [hz, hj, hw, mul_one, hY, mul_zero]))
    rw [← hzx]
    refine mem_convexHull_of_exists_fintype ![r, r * a, r * b] ![v, w i, w j] ?_ ?_ ?_ ?_
    · intro k
      fin_cases k
      · exact hr.le
      · exact mul_nonneg hr.le ha
      · exact mul_nonneg hr.le hb
    · simpa [Fin.sum_univ_three] using hsum
    · intro k
      fin_cases k <;> simp
    · simp [Fin.sum_univ_three, z]
  
  have endpoint {x : Point} {i : ι} (hx : x ∈ K) (hi : β i x = 0) (hiv : β i v < 0)
      (D : Point →L[ℝ] ℝ) (hDv : D (v - x) = 0) (hsupp : ∀ y ∈ K, D (y - x) ≤ 0)
      (hpos : 0 < D (w i - x)) : Good := by
    by_cases hother : ∃ j, i ≠ j ∧ β j x = 0
    · obtain ⟨j, hij, hj⟩ := hother
      obtain ⟨honly, hbij, hdne⟩ := hcorner x hx i j hij hi hj
      obtain ⟨u, z, hui, huj, hzi, hzj, hD⟩ := cornerChart hi hj hbij
      let A := D (u - x)
      let B := D (z - x)
      let X := β i v
      let Y := β j v
      let ξ := β i (w j)
      let η := β j (w i)
      have hA : A ≤ 0 := localSupport hx hsupp (z := u) (by
        intro k hk
        rcases honly k hk with rfl | rfl
        · rw [hui]; norm_num
        · rw [huj])
      have hB : B ≤ 0 := localSupport hx hsupp (z := z) (by
        intro k hk
        rcases honly k hk with rfl | rfl
        · rw [hzi]
        · rw [hzj]; norm_num)
      have hAXBY : A * X + B * Y = 0 := (hD D v).symm.trans hDv
      have hAη : 0 < A + B * η := by
        have h := hD D (w i)
        rw [hw i, mul_one] at h
        rw [← show D (w i - x) = A + B * η from h]
        exact hpos
      have hB' : B < 0 := by
        by_contra! h
        have h0 : B = 0 := le_antisymm hB h
        rw [h0, zero_mul, add_zero] at hAη
        exact hA.not_gt hAη
      have hη : η < 0 := by
        by_contra! h
        have hBη := mul_nonpos_of_nonpos_of_nonneg hB h
        linarith only [hAη, hA, hBη]
      have hY : 0 < Y := by
        by_contra! h
        have hY' : Y < 0 := lt_of_le_of_ne h (hnv j)
        have hAX := mul_nonneg_of_nonpos_of_nonpos hA hiv.le
        have hBY := mul_pos_of_neg_of_neg hB' hY'
        linarith only [hAXBY, hAX, hBY]
      have hnum : 0 < -Y + X * η := by
        have heq : X * (A + B * η) = B * (-Y + X * η) := by
          linear_combination hAXBY
        have hp : B * (-Y + X * η) < 0 := heq ▸ mul_neg_of_neg_of_pos hiv hAη
        by_contra! h
        exact hp.not_ge (mul_nonneg_of_nonpos_of_nonpos hB h)
      have hden : 0 < 1 - ξ * η := by
        by_contra! h
        have hgt : 1 < ξ * η := lt_of_le_of_ne (by linarith) (by
          intro he
          exact hdne (by change 1 - ξ * η = 0; linarith only [he]))
        have hξ : ξ < 0 := by
          by_contra! hξ'
          have hle := mul_nonpos_of_nonneg_of_nonpos hξ' hη.le
          linarith only [hgt, hle]
        exact hndefect x hx i j hij hi hj ⟨hξ, hη, hgt⟩
      let a := (-X + Y * ξ) / (1 - ξ * η)
      let b := (-Y + X * η) / (1 - ξ * η)
      have hsolve : X + a + b * ξ = 0 ∧ Y + a * η + b = 0 := solveWeights X Y ξ η hden.ne'
      have hb : 0 < b := div_pos hnum hden
      have ha : 0 ≤ a := by
        by_cases hξ : 0 ≤ ξ
        · exact div_nonneg (add_nonneg (neg_nonneg.mpr hiv.le) (mul_nonneg hY.le hξ)) hden.le
        · have hle := mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_ge hξ)
          linarith only [hsolve.1, hiv, hle]
      exact pairWitness hx hij hi hj (by linarith only [hden]) ha hb.le hsolve.1 hsolve.2
    · let z := x + (1 : ℝ) • (w i - x) + (-(1 / β i v)) • (v - x)
      have hzi : β i z = 0 := by
        dsimp only [z]
        rw [hstep₂, hdiff, hdiff, hi, hw]
        simp only [sub_zero, mul_one, zero_add, neg_mul, div_mul_cancel₀ _ hiv.ne]
        ring
      have hz : D (z - x) = D (w i - x) := by
        rw [show z - x = (w i - x) + (-(1 / β i v)) • (v - x) by dsimp only [z]; simp only [one_smul]; abel,
          map_add, map_smul, hDv, smul_zero, add_zero]
      have hle := localSupport hx hsupp (z := z) (by
        intro k hk
        have heq : k = i := by
          by_contra hne
          exact hother ⟨k, Ne.symm hne, hk⟩
        rw [heq, hzi])
      exact False.elim (hle.not_gt (hz ▸ hpos))
  
  
  have transition {x : Point} {i j : ι} (hx : x ∈ K) (hi : β i x = 0) (hj : β j x = 0)
      (hiv : β i v < 0) (hjv : β j v < 0)
      (hwi : rayCrossForm (x - v) (w i - x) ≤ 0) (hwj : 0 ≤ rayCrossForm (x - v) (w j - x))
      (hway : (∃ z ∈ K, β j z = 0 ∧ rayCrossForm (x - v) (z - x) < 0) ∨
        (∀ z ∈ K, 0 ≤ rayCrossForm (x - v) (z - x)) ∧
          (∃ z : Point, rayCrossForm (x - v) (z - x) ≠ 0)) : Good := by
    by_cases he : i = j
    · subst j
      exact singleWitness hx hi hiv (le_antisymm hwi hwj)
    obtain ⟨honly, hbij, hdne⟩ := hcorner x hx i j he hi hj
    obtain ⟨u, z, hui, huj, hzi, hzj, hchart⟩ := cornerChart hi hj hbij
    let D := rayCrossForm (x - v)
    let A := D (u - x)
    let B := D (z - x)
    let X := β i v
    let Y := β j v
    let ξ := β i (w j)
    let η := β j (w i)
    have hAXBY : A * X + B * Y = 0 := (hchart D v).symm.trans (hvanish x)
    have hA : A < 0 := by
      rcases hway with ⟨t, ht, htj, hneg⟩ | ⟨hsupp, hnonzero⟩
      · have hc := hchart D t
        rw [htj, mul_zero, add_zero] at hc
        by_contra! ha
        have hle := mul_nonneg ha ((hK t).1 ht i)
        have hh : 0 ≤ D (t - x) := hc ▸ hle
        exact hneg.not_ge hh
      · have haxis (y : Point) (h : ∀ k, β k x = 0 → 0 ≤ β k y) : 0 ≤ D (y - x) := by
          have hh := localSupport (D := -D) hx (by
            intro t ht
            simpa only [neg_apply, neg_nonpos] using hsupp t ht) h
          simpa only [neg_apply, neg_nonpos] using hh
        have ha : 0 ≤ A := haxis u (by
          intro k hk
          rcases honly k hk with rfl | rfl
          · rw [hui]; norm_num
          · rw [huj])
        have hb : 0 ≤ B := haxis z (by
          intro k hk
          rcases honly k hk with rfl | rfl
          · rw [hzi]
          · rw [hzj]; norm_num)
        have ha0 : A = 0 := by
          by_contra h
          have hAX := mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (Ne.symm h)) hiv
          have hBY := mul_nonpos_of_nonneg_of_nonpos hb hjv.le
          linarith only [hAXBY, hAX, hBY]
        have hb0 : B = 0 := by
          rw [ha0, zero_mul, zero_add] at hAXBY
          exact (mul_eq_zero.mp hAXBY).resolve_right hjv.ne
        obtain ⟨t, ht⟩ := hnonzero
        have ht' : D (t - x) = 0 := by
          have hh : D (t - x) = A * β i t + B * β j t := hchart D t
          rw [hh, ha0, hb0, zero_mul, zero_mul, zero_add]
        exact False.elim (ht ht')
    have hB : 0 < B := by
      by_contra! hb
      have hAX := mul_pos_of_neg_of_neg hA hiv
      have hBY := mul_nonneg_of_nonpos_of_nonpos hb hjv.le
      linarith only [hAXBY, hAX, hBY]
    have hAη : A + B * η ≤ 0 := by
      have hh := hchart D (w i)
      rw [hw i, mul_one] at hh
      exact hh ▸ hwi
    have hBξ : 0 ≤ A * ξ + B := by
      have hh := hchart D (w j)
      rw [hw j, mul_one] at hh
      exact hh ▸ hwj
    have hnum_b : 0 ≤ -Y + X * η := by
      have heq : X * (A + B * η) = B * (-Y + X * η) := by linear_combination hAXBY
      have hp := heq ▸ mul_nonneg_of_nonpos_of_nonpos hiv.le hAη
      by_contra! h
      exact (mul_neg_of_pos_of_neg hB h).not_ge hp
    have hnum_a : 0 ≤ -X + Y * ξ := by
      have heq : Y * (A * ξ + B) = A * (-X + Y * ξ) := by linear_combination hAXBY
      have hp := heq ▸ mul_nonpos_of_nonpos_of_nonneg hjv.le hBξ
      by_contra! h
      exact hp.not_gt (mul_pos_of_neg_of_neg hA h)
    have hden : 0 < 1 - ξ * η := by
      by_contra! h
      have hgt : 1 < ξ * η := lt_of_le_of_ne (by linarith) (by
        intro hh
        exact hdne (by change 1 - ξ * η = 0; linarith only [hh]))
      rcases lt_trichotomy 0 ξ with hξ | hξ | hξ
      · have hmul := mul_lt_mul_of_neg_left hgt hiv
        have hbound : Y * ξ ≤ X * (ξ * η) := by
          have h := mul_le_mul_of_nonneg_right (show Y ≤ X * η by linarith only [hnum_b]) hξ.le
          convert h using 1; ring
        linarith only [hmul, hbound, hnum_a]
      · rw [← hξ, zero_mul] at hgt
        norm_num at hgt
      · have hη : η < 0 := by
          by_contra! hh
          have hle := mul_nonpos_of_nonpos_of_nonneg hξ.le hh
          linarith only [hgt, hle]
        exact hndefect x hx i j he hi hj ⟨hξ, hη, hgt⟩
    have hsolve := solveWeights X Y ξ η hden.ne'
    exact pairWitness hx he hi hj (by linarith only [hden])
      (div_nonneg hnum_a hden.le) (div_nonneg hnum_b hden.le) hsolve.1 hsolve.2
  obtain ⟨k, hk⟩ := hneg
  have hApos (y : Point) (hy : y ∈ K) : 0 < f k (y - v) := by
    rw [hdiff]
    exact sub_pos.mpr (hk.trans_le ((hK y).1 hy k))
  obtain ⟨y₀, hy₀, y₁, hy₁, hsupp₀, hsupp₁, hrotate⟩ :=
    extreme_direction_sweep hcompact hint (f k) hApos
  let y := fun s : ℝ => (1 - s) • y₀ + s • y₁
  have hycont : Continuous y := by dsimp only [y]; fun_prop
  have hy0 : y 0 = y₀ := by simp [y]
  have hy1 : y 1 = y₁ := by simp [y]
  have hyK {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : y s ∈ K := by
    apply (hK _).2
    intro i
    have heq : β i (y s) = (1 - s) * β i y₀ + s * β i y₁ := by
      simp only [β, y, map_add, map_smul, smul_eq_mul]
      ring
    rw [heq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ((hK _).1 hy₀ i))
      (mul_nonneg hs.1 ((hK _).1 hy₁ i))
  let N := {i : ι // β i v < 0}
  let score := fun (i j : ι) (s : ℝ) => (-β j v) * (β i (y s) - β i v)
  let Active := fun (i : ι) (s : ℝ) => β i v < 0 ∧ ∀ j : N, score i j s ≤ score j i s
  have entry {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ τ : ℝ, 0 < τ ∧ ∃ x : Point, x = v + τ • (y s - v) ∧ x ∈ K ∧
        (∃ i, Active i s) ∧ ∀ i, Active i s ↔ β i v < 0 ∧ β i x = 0 := by
    obtain ⟨τ, hτ, hfeas, ⟨i, hi, hzero⟩, _, hact⟩ :=
      rayFirstEntry (fun j => β j v) (fun j => β j (y s)) ((hK _).1 (hyK hs)) ⟨k, hk⟩
    let x := v + τ • (y s - v)
    have heq (j : ι) : β j x = β j v + τ * (β j (y s) - β j v) := hstep j v (y s) τ
    have hchar (j : ι) : Active j s ↔ β j v < 0 ∧ β j x = 0 := by
      constructor
      · intro ⟨hj, h⟩
        refine ⟨hj, (heq j).trans ((hact j hj).2 ?_)⟩
        exact fun l hl => h ⟨l, hl⟩
      · intro ⟨hj, hzero⟩
        exact ⟨hj, fun l => (hact j hj).1 ((heq j).symm.trans hzero) l l.property⟩
    exact ⟨τ, hτ.1, x, rfl, (hK _).2 (fun j => (heq j).trans_ge (hfeas j)),
      ⟨i, (hchar i).2 ⟨hi, (heq i).trans hzero⟩⟩, hchar⟩
  let L (i : ι) := {s : ℝ | Active i s ∧ cross (y s - v) (w i - v) ≤ 0}
  let R (i : ι) := {s : ℝ | Active i s ∧ 0 ≤ cross (y s - v) (w i - v)}
  have hscore (i j : ι) : Continuous (score i j) := by
    dsimp only [score, β]
    fun_prop
  have hActiveClosed (i : ι) : IsClosed {s : ℝ | Active i s} := by
    by_cases hi : β i v < 0
    · have hlevels : IsClosed (⋂ j : N, {s : ℝ | score i j s ≤ score j i s}) :=
        isClosed_iInter (fun j => isClosed_le (hscore i j) (hscore j i))
      convert hlevels using 1
      ext s
      simp [Active, hi]
    · have heq : {s : ℝ | Active i s} = ∅ := by ext s; simp [Active, hi]
      rw [heq]
      exact isClosed_empty
  have hdir (i : ι) : Continuous (fun s : ℝ => cross (y s - v) (w i - v)) := by
    have h (a : Fin 2) : Continuous (fun s : ℝ => (y s - v) a) := by
      have he : Continuous (fun u : Point => u a) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) a
      exact he.comp (hycont.sub continuous_const)
    unfold cross
    exact ((h 0).mul continuous_const).sub ((h 1).mul continuous_const)
  have hLc (i : ι) : IsClosed (L i) := (hActiveClosed i).inter (isClosed_le (hdir i) continuous_const)
  have hRc (i : ι) : IsClosed (R i) := (hActiveClosed i).inter (isClosed_le continuous_const (hdir i))
  have hin0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hin1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hL : ∃ i, 0 ∈ L i
  swap
  · obtain ⟨τ, hτ, x, hxf, hx, ⟨i, hi⟩, ha⟩ := entry hin0
    obtain ⟨hiv, hix⟩ := (ha i).1 hi
    apply endpoint hx hix hiv (rayCrossForm (x - v)) (hvanish x)
    · intro z hz
      rw [hside hxf, hy0]
      exact mul_nonpos_of_nonneg_of_nonpos hτ.le (hsupp₀ z hz)
    · rw [hside hxf]
      exact mul_pos hτ (lt_of_not_ge (fun h => hL ⟨i, hi, h⟩))
  by_cases hR : ∃ i, 1 ∈ R i
  swap
  · obtain ⟨τ, hτ, x, hxf, hx, ⟨i, hi⟩, ha⟩ := entry hin1
    obtain ⟨hiv, hix⟩ := (ha i).1 hi
    apply endpoint hx hix hiv (-(rayCrossForm (x - v)))
    · rw [neg_apply, hvanish, neg_zero]
    · intro z hz
      rw [neg_apply, hside hxf, hy1, neg_nonpos]
      exact mul_nonneg hτ.le (hsupp₁ z hz)
    · rw [neg_apply, hside hxf, neg_pos]
      exact mul_neg_of_pos_of_neg hτ (lt_of_not_ge (fun h => hR ⟨i, hi, h⟩))
  let Lset := Icc (0 : ℝ) 1 ∩ ⋃ i, L i
  have hLcpt : IsCompact Lset := isCompact_Icc.inter_right (isClosed_iUnion_of_finite hLc)
  have hLne : Lset.Nonempty := ⟨0, hin0, mem_iUnion.2 hL⟩
  obtain ⟨s, hs, hlast⟩ := hLcpt.exists_isMaxOn hLne continuousOn_id
  obtain ⟨i, hi⟩ := mem_iUnion.1 hs.2
  obtain ⟨τ, hτ, x, hxf, hx, _, ha⟩ := entry hs.1
  obtain ⟨hiv, hix⟩ := (ha i).1 hi.1
  have hwi : rayCrossForm (x - v) (w i - x) ≤ 0 := by
    rw [hside hxf]
    exact mul_nonpos_of_nonneg_of_nonpos hτ.le hi.2
  by_cases hs1 : s < 1
  · let T (j : ι) := R j ∩ Ioc s 1
    have hcover : Ioc s 1 ⊆ ⋃ j, T j := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hs.1.1.trans ht.1.le, ht.2⟩
      obtain ⟨_, _, _, _, _, ⟨j, hj⟩, _⟩ := entry ht'
      have hright : 0 ≤ cross (y t - v) (w j - v) := by
        by_contra! h
        have hmem : t ∈ Lset := ⟨ht', mem_iUnion.2 ⟨j, hj, h.le⟩⟩
        exact ht.1.not_ge (hlast hmem)
      exact mem_iUnion.2 ⟨j, ⟨hj, hright⟩, ht⟩
    
    have hscl : s ∈ closure (Ioc s 1) := by rw [closure_Ioc hs1.ne]; exact ⟨le_rfl, hs1.le⟩
    have hcl := closure_mono hcover hscl
    rw [closure_iUnion_of_finite] at hcl
    obtain ⟨j, hj⟩ := mem_iUnion.1 hcl
    have hjhere : s ∈ R j := closure_minimal inter_subset_left (hRc j) hj
    obtain ⟨hjv, hjx⟩ := (ha j).1 hjhere.1
    have hwj : 0 ≤ rayCrossForm (x - v) (w j - x) := by
      rw [hside hxf]
      exact mul_nonneg hτ.le hjhere.2
    obtain ⟨t, htj, ht⟩ := (show (closure (T j)).Nonempty from ⟨s, hj⟩).of_closure
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hs.1.1.trans ht.1.le, ht.2⟩
    obtain ⟨ρ, hρ, z, hzf, hz, _, hb⟩ := entry ht'
    have hrot : rayCrossForm (x - v) (z - x) < 0 := by
      rw [hside hxf]
      have heq : cross (y s - v) (z - v) = ρ * cross (y s - v) (y t - v) := by
        rw [hzf]
        simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact mul_neg_of_pos_of_neg hτ (mul_neg_of_pos_of_neg hρ (hrotate s t ht.1))
    exact transition hx hix hjx hiv hjv hwi hwj (Or.inl ⟨z, hz, ((hb j).1 htj.1).2, hrot⟩)
  · have hsone : s = 1 := le_antisymm hs.1.2 (le_of_not_gt hs1)
    obtain ⟨j, hj⟩ := hR
    rw [← hsone] at hj
    obtain ⟨hjv, hjx⟩ := (ha j).1 hj.1
    have hwj : 0 ≤ rayCrossForm (x - v) (w j - x) := by
      rw [hside hxf]
      exact mul_nonneg hτ.le hj.2
    apply transition hx hix hjx hiv hjv hwi hwj
    right
    constructor
    · intro t ht
      rw [hside hxf, hsone, hy1]
      exact mul_nonneg hτ.le (hsupp₁ t ht)
    · refine ⟨y₀, ne_of_gt ?_⟩
      rw [hside hxf, hsone, hy1]
      apply mul_pos hτ
      have hh : cross (y₀ - v) (y₁ - v) < 0 := by
        simpa [y, hy0, hy1] using hrotate (0 : ℝ) 1 zero_lt_one
      unfold cross at hh ⊢
      linarith only [hh]

theorem matchingCoordinate_affine_data {b : ℕ} {p : Configuration b}
    (hp : Generic p) {C : ThreeClasses b} (M : RainbowMatching C)
    {a : Label b} (ha : a ≠ C.extra) :
    ∃ (f : Point →L[ℝ] ℝ) (c : ℝ),
      (∀ x, matchingCoordinate p M a x = f x + c) ∧
      matchingCoordinate p M a (p a) = 1 ∧
      matchingCoordinate p M a (p C.extra) ≠ 0 := by
  classical
  have hnotExtra : a ∈ Finset.univ.erase C.extra := by simp [ha]
  let E := (M.val.part a).erase a
  have hcard : E.card = 2 := by
    have hm := (M.property.2 _ (M.val.part_mem.2 hnotExtra)).1
    rw [Finset.card_erase_of_mem (M.val.mem_part hnotExtra), hm]
  obtain ⟨i, j, hij⟩ := List.length_eq_two.1 (show E.sort.length = 2 by rw [Finset.length_sort, hcard])
  have hne : i ≠ j := by
    have hh := E.sort_nodup (· ≤ ·)
    rw [hij] at hh
    simpa using hh
  have hei : i ∈ E := (Finset.mem_sort (· ≤ ·)).1 (by rw [hij]; simp)
  have hej : j ∈ E := (Finset.mem_sort (· ≤ ·)).1 (by rw [hij]; simp)
  obtain ⟨hia, hiPart⟩ := Finset.mem_erase.1 hei
  obtain ⟨hja, hjPart⟩ := Finset.mem_erase.1 hej
  have hie := (Finset.mem_erase.mp (M.val.part_subset a hiPart)).1
  have hje := (Finset.mem_erase.mp (M.val.part_subset a hjPart)).1
  have hOrient (k : Label b) (hik : i ≠ k) (hjk : j ≠ k) : orient (p i) (p j) (p k) ≠ 0 := by
    let u : Fin 3 → Label b := ![i, j, k]
    have hu : Function.Injective u := by
      intro x y h
      fin_cases x <;> fin_cases y <;>
        simp [u, hne, Ne.symm hne, hik, Ne.symm hik, hjk, Ne.symm hjk] at h ⊢
    exact hp.1 u hu
  let d := orient (p i) (p j) (p a)
  have hd : d ≠ 0 := hOrient a hia hja
  have he : orient (p i) (p j) (p C.extra) ≠ 0 := hOrient C.extra hie hje
  have hβ (x : Point) : matchingCoordinate p M a x = orient (p i) (p j) x / d := by
    unfold matchingCoordinate
    change (match E.sort with | [l, m] => _ | _ => _) = _
    rw [hij]
  let D := rayCrossForm (p j - p i)
  have hD (x : Point) : D (x - p i) = orient (p i) (p j) x := by
    simp only [D, rayCrossForm, sub_apply, smul_apply, smul_eq_mul]
    rfl
  refine ⟨(1 / d) • D, -(D (p i) / d), ?_, ?_, ?_⟩
  · intro x
    rw [hβ, ← hD, map_sub, smul_apply, smul_eq_mul]
    ring
  · rw [hβ, div_self hd]
  · rw [hβ]
    exact div_ne_zero he hd

theorem rainbow_positive_coincidence {b : ℕ} (hb : 1 ≤ b) {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} {q : Point} (hq : RainbowCenter p C q) (M : RainbowMatching C)
    (hr : RegionCoordinates p q M) (hc : CornerGeometry p M) (hn : NoDefectiveCorner p M) :
    Nonempty (PositiveCoincidence p M) := by
  classical
  let I := {a : Label b // a ≠ C.extra}
  choose f c hcoord hself hextra using
    (fun i : I => matchingCoordinate_affine_data hp M i.property)
  have hmap (i : I) (x : Point) : f i x + c i = matchingCoordinate p M i.val x := (hcoord i x).symm
  have hRegion (x : Point) : x ∈ matchingRegion p M ↔ ∀ i : I, 0 ≤ f i x + c i := by
    rw [hr.2.2 x]
    constructor
    · intro hh i
      rw [hmap]
      exact hh i.val i.property
    · intro hh i hi
      exact (hmap ⟨i, hi⟩ x) ▸ hh ⟨i, hi⟩
  have hActive {x : Point} {i : I} (hi : f i x + c i = 0) : i.val ∈ activeLabels p M x := by
    rw [hmap] at hi
    simp [activeLabels, i.property, hi]
  have hCorner (x : Point) (hx : x ∈ matchingRegion p M) (i j : I) (hne : i ≠ j)
      (hi : f i x + c i = 0) (hj : f j x + c j = 0) :
      (∀ k : I, f k x + c k = 0 → k = i ∨ k = j) ∧
        Function.Bijective (fun y => (f i y + c i, f j y + c j)) ∧
        1 - (f i (p j.val) + c i) * (f j (p i.val) + c j) ≠ 0 := by
    have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    obtain ⟨hcard, hcorner⟩ := hc x hx
    obtain ⟨hbij, hden⟩ := hcorner i.val (hActive hi) j.val (hActive hj) hne'
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hs : ({i.val, j.val} : Finset (Label b)) ⊆ activeLabels p M x := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hActive hi
        · exact hActive hj
      have heq : ({i.val, j.val} : Finset (Label b)) = activeLabels p M x :=
        Finset.eq_of_subset_of_card_le hs (by simpa [hne'] using hcard)
      have hm : k.val ∈ ({i.val, j.val} : Finset (Label b)) := heq ▸ hActive hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.imp Subtype.ext Subtype.ext
    · simpa only [hmap] using hbij
    · simpa only [hmap, cornerProduct] using hden
  have hNoDefect (x : Point) (hx : x ∈ matchingRegion p M) (i j : I) (hne : i ≠ j)
      (hi : f i x + c i = 0) (hj : f j x + c j = 0) :
      ¬ (f i (p j.val) + c i < 0 ∧ f j (p i.val) + c j < 0 ∧
        1 < (f i (p j.val) + c i) * (f j (p i.val) + c j)) := by
    simpa only [hmap, cornerProduct] using
      hn x hx i.val (hActive hi) j.val (hActive hj) (fun h => hne (Subtype.ext h))
  have hResult := positive_coincidence_of_halfplanes f c (fun i => p i.val) (p C.extra)
    (matchingRegion p M) hRegion hr.1 ⟨q, hr.2.1⟩
    (fun i => by change f i (p C.extra) + c i ≠ 0; rw [hmap]; exact hextra i)
    (fun i => by change f i (p i.val) + c i = 1; rw [hmap]; exact hself i) hCorner hNoDefect
  rcases hResult with hx | ⟨i, x, hx, hi, hseg⟩ | ⟨i, j, x, hx, hne, hi, hj, hprod, hmem⟩
  · refine ⟨⟨p C.extra, ∅, hx, by simp, ?_, Or.inl (by simp)⟩⟩
    exact subset_convexHull ℝ _ ⟨C.extra, by simp, rfl⟩
  · refine ⟨⟨x, {i.val}, hx, ?_, ?_, Or.inl (by simp)⟩⟩
    · exact Finset.singleton_subset_iff.2 (hActive hi)
    · rw [← convexHull_pair] at hseg
      simpa only [hull, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton] using hseg
  · have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    refine ⟨⟨x, {i.val, j.val}, hx, ?_, ?_, Or.inr ⟨i.val, j.val, hne', rfl, ?_⟩⟩⟩
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hActive hi
      · exact hActive hj
    · simpa only [hull, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton] using hmem
    · simpa only [hmap, cornerProduct] using hprod

end PlanarTverberg
end

section
open scoped BigOperators

namespace PlanarTverberg

theorem recovery_orient_ne {n : ℕ} {p : Fin n → Point} (hp : Generic p)
    {i j a : Fin n} (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    orient (p i) (p j) (p a) ≠ 0 := by
  let v : Fin 3 → Fin n := ![i, j, a]
  have hv : Function.Injective v := by
    intro k l h
    fin_cases k <;> fin_cases l <;> simp_all [v, Ne.symm hij, Ne.symm hia, Ne.symm hja]
  simpa [v] using hp.1 v hv

theorem recovery_opposite_edge {b : ℕ} {C : ThreeClasses b} {M : RainbowMatching C}
    {A : Finset (Label b)} (hA : A ∈ M.val.parts) {a : Label b} (ha : a ∈ A) :
    ∃ i j : Label b, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧ (A.erase a).sort = [i, j] ∧ A = {i, j, a} := by
  have hlen : (A.erase a).sort.length = 2 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem ha, (M.property.2 A hA).1]
  obtain ⟨i, j, hs⟩ := List.length_eq_two.mp hlen
  have hij : i ≠ j := by simpa [hs] using Finset.sort_nodup (A.erase a) (· ≤ ·)
  have he : A.erase a = {i, j} := by simpa using congrArg List.toFinset hs
  have hi : i ∈ A.erase a := he ▸ Finset.mem_insert_self _ _
  have hj : j ∈ A.erase a := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨i, j, hij, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hj).1, hs, ?_⟩
  rw [← Finset.insert_erase ha, he]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem recovery_matching_weight {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} {M : RainbowMatching C} {A : Finset (Label b)} (hA : A ∈ M.val.parts)
    {a : Label b} (ha : a ∈ A) {x : Point} {w : Point → ℝ}
    (hw : ∑ y ∈ A.image p, w y = 1) (hx : ∑ y ∈ A.image p, w y • y = x) :
    matchingCoordinate p M a x = w (p a) := by
  classical
  obtain ⟨i, j, hij, hia, hja, hs, hAeq⟩ := recovery_opposite_edge hA ha
  have hd := recovery_orient_ne hp hij hia hja
  have hwk (k : Fin 2) : ∑ y ∈ A.image p, w y * y k = x k := by
    let L : Point →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) k
    change (∑ y ∈ A.image p, w y * L y) = L x
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L hx
  have hor : ∑ y ∈ A.image p, w y * orient (p i) (p j) y = orient (p i) (p j) x := by
    calc
      _ = (p j 0 - p i 0) * ((∑ y ∈ A.image p, w y * y 1) - (∑ y ∈ A.image p, w y) * p i 1) -
          (p j 1 - p i 1) * ((∑ y ∈ A.image p, w y * y 0) - (∑ y ∈ A.image p, w y) * p i 0) := by
        rw [mul_sub, mul_sub, Finset.sum_mul, Finset.sum_mul]
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by
          simp only [orient, cross, PiLp.sub_apply]
          ring
      _ = _ := by rw [hwk, hwk, hw]; simp [orient, cross, PiLp.sub_apply]
  have hsum : ∑ y ∈ A.image p, w y * orient (p i) (p j) y = w (p a) * orient (p i) (p j) (p a) := by
    apply Finset.sum_eq_single (p a)
    · intro y hy hya
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      rw [hAeq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simp [orient, cross, PiLp.sub_apply]
      · simp [orient, cross, PiLp.sub_apply, mul_comm]
      · exact (hya rfl).elim
    · exact fun h => (h (Finset.mem_image_of_mem p ha)).elim
  rw [matchingCoordinate, M.val.part_eq_of_mem hA ha, hs]
  change orient (p i) (p j) x / orient (p i) (p j) (p a) = w (p a)
  exact (div_eq_iff hd).2 (hor.symm.trans hsum)

theorem recovery_center_mem_hull {b : ℕ} {p : Configuration b} {C : ThreeClasses b} {q : Point}
    (hq : RainbowCenter p C q) {A : Finset (Label b)} (hA : RainbowBlock C A) :
    q ∈ hull p A := by
  have pick (i : Fin 3) : ∃ y ∈ A, y ∈ C.classes i := by
    have hpos : 0 < (A ∩ C.classes i).card := by rw [hA.2 i]; decide
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩
  obtain ⟨i, hiA, hi⟩ := pick 0
  obtain ⟨j, hjA, hj⟩ := pick 1
  obtain ⟨k, hkA, hk⟩ := pick 2
  have hsub : ({p i, p j, p k} : Set Point) ⊆ p '' (A : Set (Label b)) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Set.mem_image_of_mem p hiA
    · exact Set.mem_image_of_mem p hjA
    · exact Set.mem_image_of_mem p hkA
  exact convexHull_mono hsub (interior_subset (hq.2 i hi j hj k hk))

theorem recovery_corner_products {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} {q : Point} (hq : RainbowCenter p C q) {M M' : RainbowMatching C}
    {a a' : Label b} (ha : a ≠ C.extra) (ha' : a' ≠ C.extra)
    (he : (M.val.part a).erase a = (M'.val.part a').erase a')
    (he' : (M.val.part a').erase a' = (M'.val.part a).erase a) :
    0 < cornerProduct p M a a' ∧ 0 < cornerProduct p M' a a' ∧
      cornerProduct p M' a a' = 1 / cornerProduct p M a a' := by
  classical
  have hcoord_pos (N : RainbowMatching C) {z : Label b} (hz : z ≠ C.extra) :
      0 < matchingCoordinate p N z q := by
    have hzU : z ∈ Finset.univ.erase C.extra := by simp [hz]
    have hA := N.val.part_mem.mpr hzU
    have hzA := N.val.mem_part_self.mpr hzU
    have hqA := recovery_center_mem_hull hq (N.property.2 _ hA)
    rw [hull, ← Finset.coe_image, Finset.mem_convexHull'] at hqA
    obtain ⟨w, hw₀, hw₁, hw⟩ := hqA
    have hnonneg : 0 ≤ matchingCoordinate p N z q := by
      rw [recovery_matching_weight hp hA hzA hw₁ hw]
      exact hw₀ _ (Finset.mem_image_of_mem _ hzA)
    obtain ⟨i, j, hij, hiz, hjz, hs, -⟩ := recovery_opposite_edge hA hzA
    have hne : matchingCoordinate p N z q ≠ 0 := by
      rw [matchingCoordinate, hs]
      exact div_ne_zero (hq.1 i j hij) (recovery_orient_ne hp hij hiz hjz)
    exact lt_of_le_of_ne hnonneg hne.symm
  have hswap {z z' : Label b} (hz : z ≠ C.extra) (hz' : z' ≠ C.extra)
      (hedge : (M.val.part z).erase z = (M'.val.part z').erase z') :
      0 < matchingCoordinate p M z (p z') ∧ 0 < matchingCoordinate p M' z' (p z) ∧
        matchingCoordinate p M z (p z') * matchingCoordinate p M' z' (p z) = 1 := by
    have hzU : z ∈ Finset.univ.erase C.extra := by simp [hz]
    obtain ⟨i, j, hij, hiz, hjz, hs, -⟩ :=
      recovery_opposite_edge (M.val.part_mem.mpr hzU) (M.val.mem_part_self.mpr hzU)
    have hs' : ((M'.val.part z').erase z').sort = [i, j] := hedge ▸ hs
    have hiz' : i ≠ z' :=
      (Finset.mem_erase.mp ((Finset.mem_sort _).mp (by rw [hs']; simp : i ∈ ((M'.val.part z').erase z').sort))).1
    have hjz' : j ≠ z' :=
      (Finset.mem_erase.mp ((Finset.mem_sort _).mp (by rw [hs']; simp : j ∈ ((M'.val.part z').erase z').sort))).1
    have hden := recovery_orient_ne hp hij hiz hjz
    have hden' := recovery_orient_ne hp hij hiz' hjz'
    have hqz := hcoord_pos M hz
    have hqz' := hcoord_pos M' hz'
    rw [matchingCoordinate, hs] at hqz
    rw [matchingCoordinate, hs'] at hqz'
    rw [matchingCoordinate, hs, matchingCoordinate, hs']
    change 0 < orient (p i) (p j) (p z') / orient (p i) (p j) (p z) ∧
      0 < orient (p i) (p j) (p z) / orient (p i) (p j) (p z') ∧
      (orient (p i) (p j) (p z') / orient (p i) (p j) (p z)) *
        (orient (p i) (p j) (p z) / orient (p i) (p j) (p z')) = 1
    change 0 < orient (p i) (p j) q / orient (p i) (p j) (p z) at hqz
    change 0 < orient (p i) (p j) q / orient (p i) (p j) (p z') at hqz'
    refine ⟨?_, ?_, by field_simp⟩
    · apply pos_of_mul_pos_left _ hqz'.le
      rwa [show (orient (p i) (p j) (p z') / orient (p i) (p j) (p z)) *
          (orient (p i) (p j) q / orient (p i) (p j) (p z')) =
          orient (p i) (p j) q / orient (p i) (p j) (p z) by field_simp]
    · apply pos_of_mul_pos_left _ hqz.le
      rwa [show (orient (p i) (p j) (p z) / orient (p i) (p j) (p z')) *
          (orient (p i) (p j) q / orient (p i) (p j) (p z)) =
          orient (p i) (p j) q / orient (p i) (p j) (p z') by field_simp]
  obtain ⟨h₁, h₁', he₁⟩ := hswap ha ha' he
  obtain ⟨h₂, h₂', he₂⟩ := hswap ha' ha he'
  have hpos : 0 < cornerProduct p M a a' := mul_pos h₁ h₂
  refine ⟨hpos, mul_pos h₂' h₁', (eq_div_iff hpos.ne').2 ?_⟩
  unfold cornerProduct
  rw [mul_comm (matchingCoordinate p M' a (p a')), mul_comm (_ * _) (_ * _), mul_mul_mul_comm, he₁, he₂, one_mul]

theorem coincidence_partition {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} {M : RainbowMatching C} (W : PositiveCoincidence p M) :
    ∃ Q : TverbergPartition (b + 1) p, Q.val.parts = coincidenceBlocks W := by
  classical
  have hcap : W.moved.card ≤ 2 := by
    rcases W.positive with h | ⟨a, a', hne, h, -⟩
    · omega
    · rw [h, Finset.card_pair hne]
  have hrem (A : Finset (Label b)) (hA : A ∈ M.val.parts) : (A \ W.moved).Nonempty := by
    have hcard := (M.property.2 A hA).1
    have hsub : ¬ A ⊆ W.moved := fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨a, ha, ham⟩ := Finset.not_subset.mp hsub
    exact ⟨a, Finset.mem_sdiff.mpr ⟨ha, ham⟩⟩
  have hx (A : Finset (Label b)) (hA : A ∈ M.val.parts) : C.extra ∉ A := by
    intro h
    have hm := M.val.subset hA h
    simp at hm
  let E := insert C.extra W.moved
  have hE : C.extra ∈ E := Finset.mem_insert_self _ _
  have hEdisj (A : Finset (Label b)) (hA : A ∈ M.val.parts) : Disjoint E (A \ W.moved) := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨haA, ham⟩ := Finset.mem_sdiff.mp ha'
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hx A hA haA
    · exact ham ha
  let Q : Partition (3 * b + 1) := {
    parts := coincidenceBlocks W
    supIndep := by
      apply Set.PairwiseDisjoint.supIndep
      intro A hA B hB hne
      change A ∈ insert E (M.val.parts.image fun D => D \ W.moved) at hA
      change B ∈ insert E (M.val.parts.image fun D => D \ W.moved) at hB
      rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
      · exact (hne rfl).elim
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
        exact hEdisj D hD
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hA
        exact (hEdisj D hD).symm
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hB
        exact (M.val.disjoint hD hF (fun h => hne (congrArg (· \ W.moved) h))).mono
          Finset.sdiff_subset Finset.sdiff_subset
    sup_parts := by
      ext a
      simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
      by_cases h : a ∈ E
      · exact ⟨E, Finset.mem_insert_self _ _, h⟩
      · have hnot : a ≠ C.extra := fun e => h (e.symm ▸ hE)
        have ham : a ∉ W.moved := fun hm => h (Finset.mem_insert_of_mem hm)
        obtain ⟨A, hA, ha⟩ := M.val.exists_mem (by simp [hnot] : a ∈ Finset.univ.erase C.extra)
        exact ⟨A \ W.moved, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA),
          Finset.mem_sdiff.mpr ⟨ha, ham⟩⟩
    bot_notMem := by
      intro h
      change (∅ : Finset (Label b)) ∈ insert E (M.val.parts.image fun A => A \ W.moved) at h
      rcases Finset.mem_insert.mp h with he | h
      · simp [← he] at hE
      · obtain ⟨A, hA, he⟩ := Finset.mem_image.mp h
        simpa [he] using hrem A hA }
  have hcard : Q.parts.card = b + 1 := by
    have hnot : E ∉ M.val.parts.image (fun A => A \ W.moved) := by
      intro h
      obtain ⟨A, hA, he⟩ := Finset.mem_image.mp h
      exact hx A hA (Finset.mem_sdiff.mp (he ▸ hE : C.extra ∈ A \ W.moved)).1
    have hinj : Set.InjOn (fun A => A \ W.moved) (M.val.parts : Set (Finset (Label b))) := by
      intro A hA D hD he
      change A ∈ M.val.parts at hA
      change D ∈ M.val.parts at hD
      change A \ W.moved = D \ W.moved at he
      obtain ⟨a, ha⟩ := hrem A hA
      exact M.val.eq_of_mem_parts hA hD (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp (he ▸ ha)).1
    change (insert E (M.val.parts.image fun A => A \ W.moved)).card = _
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, M.property.1]
  have hmeet : hullsMeet p Q := by
    refine ⟨W.point, ?_⟩
    simp only [Set.mem_iInter]
    intro B hB
    change B ∈ insert E (M.val.parts.image fun A => A \ W.moved) at hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact W.in_extra_hull
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      have hApoint : W.point ∈ hull p A := by
        have hr := W.in_region
        simp only [matchingRegion, Set.mem_iInter] at hr
        exact hr A hA
      rw [hull, ← Finset.coe_image, Finset.mem_convexHull'] at hApoint ⊢
      obtain ⟨w, hw₀, hw₁, hwx⟩ := hApoint
      have hsub : (A \ W.moved).image p ⊆ A.image p := Finset.image_subset_image Finset.sdiff_subset
      have hz : ∀ y ∈ A.image p, y ∉ (A \ W.moved).image p → w y = 0 := by
        intro y hy hy'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        have ham : a ∈ W.moved := by
          by_contra hn
          exact hy' (Finset.mem_image_of_mem p (Finset.mem_sdiff.mpr ⟨ha, hn⟩))
        rw [← recovery_matching_weight hp hA ha hw₁ hwx]
        exact (Finset.mem_filter.mp (W.active ham)).2
      exact ⟨w, fun y hy => hw₀ y (hsub hy), (Finset.sum_subset hsub hz).trans hw₁,
        (Finset.sum_subset hsub fun y hy hy' => by rw [hz y hy hy', zero_smul]).trans hwx⟩
  exact ⟨⟨Q, hcard, hmeet⟩, rfl⟩

theorem coincidence_recovers_matching {b : ℕ} {p : Configuration b} (hp : Generic p)
    {C : ThreeClasses b} {q : Point} (hq : RainbowCenter p C q) {M M' : RainbowMatching C}
    (W : PositiveCoincidence p M) (W' : PositiveCoincidence p M')
    (h : coincidenceBlocks W = coincidenceBlocks W') : M = M' := by
  classical
  let P := W.moved
  have offExtra {N : RainbowMatching C} (U : PositiveCoincidence p N) {a : Label b}
      (ha : a ∈ U.moved) : a ≠ C.extra := by
    simpa using (Finset.mem_filter.mp (U.active ha)).1
  have noExtra {N : RainbowMatching C} {A : Finset (Label b)} (hA : A ∈ N.val.parts) :
      C.extra ∉ A := by
    intro ha
    have hm := N.val.subset hA ha
    simp at hm
  
  have hP : W'.moved = P := by
    have hm : insert C.extra P ∈ coincidenceBlocks W' := h ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with he | hm
    · apply Finset.Subset.antisymm
      · intro a ha
        have hmem : a ∈ insert C.extra P := he ▸ Finset.mem_insert_of_mem ha
        exact (Finset.mem_insert.mp hmem).resolve_left (offExtra W' ha)
      · intro a ha
        have hmem : a ∈ insert C.extra W'.moved := he ▸ Finset.mem_insert_of_mem ha
        exact (Finset.mem_insert.mp hmem).resolve_left (offExtra W ha)
    · obtain ⟨A, hA, he⟩ := Finset.mem_image.mp hm
      exact (noExtra hA (Finset.mem_sdiff.mp (he ▸ Finset.mem_insert_self C.extra P :
        C.extra ∈ A \ W'.moved)).1).elim
  have hcap : P.card ≤ 2 := by
    rcases W.positive with hc | ⟨a, a', haa', hP₂, -⟩
    · exact hc.trans (by decide)
    · change W.moved.card ≤ 2
      rw [hP₂, Finset.card_pair haa']
  have correspond {A : Finset (Label b)} (hA : A ∈ M.val.parts) :
      ∃ B ∈ M'.val.parts, B \ P = A \ P := by
    have hm : A \ P ∈ coincidenceBlocks W' := h ▸ Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun D => D \ P) hA)
    rw [coincidenceBlocks, hP] at hm
    rcases Finset.mem_insert.mp hm with he | hr
    · exact (noExtra hA (Finset.mem_sdiff.mp (he ▸ Finset.mem_insert_self C.extra P :
        C.extra ∈ A \ P)).1).elim
    · exact Finset.mem_image.mp hr
  apply Subtype.ext
  apply Finpartition.ext
  apply Finset.eq_of_subset_of_card_le ?_ (by rw [M.property.1, M'.property.1])
  intro A hA
  obtain ⟨B, hB, hR⟩ := correspond hA
  by_cases hAB : A = B
  · exact hAB ▸ hB
  exfalso
  
  have hAcard := (M.property.2 A hA).1
  have hBcard := (M'.property.2 B hB).1
  obtain ⟨a, haA, hanB⟩ := Finset.not_subset.mp (fun hs =>
    hAB (Finset.eq_of_subset_of_card_le hs (by rw [hAcard, hBcard])))
  obtain ⟨a', ha'B, ha'nA⟩ := Finset.not_subset.mp (fun hs =>
    hAB (Finset.eq_of_subset_of_card_le hs (by rw [hAcard, hBcard])).symm)
  have haa' : a ≠ a' := fun he => ha'nA (he ▸ haA)
  have haP : a ∈ P := by
    by_contra hn
    have hr : a ∈ B \ P := hR ▸ Finset.mem_sdiff.mpr ⟨haA, hn⟩
    exact hanB (Finset.mem_sdiff.mp hr).1
  have ha'P : a' ∈ P := by
    by_contra hn
    have hr : a' ∈ A \ P := hR ▸ Finset.mem_sdiff.mpr ⟨ha'B, hn⟩
    exact ha'nA (Finset.mem_sdiff.mp hr).1
  have hpair : P = {a, a'} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨haP, Finset.singleton_subset_iff.mpr ha'P⟩)
    (by rw [Finset.card_pair haa']; exact hcap)).symm
  have trim {S : Finset (Label b)} {x y : Label b} (hxy : P = {x, y}) (hy : y ∉ S) :
      S.erase x = S \ P := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_sdiff, hxy, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun ⟨hzx, hzS⟩ => ⟨hzS, hzx, fun he => hy (he ▸ hzS)⟩,
      fun ⟨hzS, hzx, _⟩ => ⟨hzx, hzS⟩⟩
  have hpair' : P = {a', a} := hpair.trans (Finset.pair_comm _ _)
  let D := M.val.part a'
  have hU' : a' ∈ Finset.univ.erase C.extra := by simp [offExtra W ha'P]
  have hD : D ∈ M.val.parts := M.val.part_mem.mpr hU'
  have ha'D : a' ∈ D := M.val.mem_part_self.mpr hU'
  have hanD : a ∉ D := fun haD => ha'nA ((M.val.eq_of_mem_parts hA hD haA haD) ▸ ha'D)
  
  obtain ⟨F, hF, hFR⟩ := correspond hD
  have hFnB : F ≠ B := by
    intro he
    have hh : D \ P = A \ P := hFR.symm.trans (he ▸ hR)
    have hns : ¬ D ⊆ P := fun hDP => by
      have hc := Finset.card_le_card hDP
      have hDc := (M.property.2 D hD).1
      omega
    obtain ⟨z, hzD, hznP⟩ := Finset.not_subset.mp hns
    have hzA := (Finset.mem_sdiff.mp (hh ▸ Finset.mem_sdiff.mpr ⟨hzD, hznP⟩ : z ∈ A \ P)).1
    exact ha'nA ((M.val.eq_of_mem_parts hD hA hzD hzA) ▸ ha'D)
  have ha'nF : a' ∉ F := fun ha'F => hFnB (M'.val.eq_of_mem_parts hF hB ha'F ha'B)
  have haF : a ∈ F := by
    by_contra hn
    have hsub : F ⊆ D := by
      intro z hz
      have hnot : z ∉ P := by
        rw [hpair]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun hz' => hn (hz' ▸ hz), fun hz' => ha'nF (hz' ▸ hz)⟩
      exact (Finset.mem_sdiff.mp (hFR ▸ Finset.mem_sdiff.mpr ⟨hz, hnot⟩ : z ∈ D \ P)).1
    have hEq := Finset.eq_of_subset_of_card_le hsub (by
      rw [(M.property.2 D hD).1, (M'.property.2 F hF).1])
    exact ha'nF (hEq ▸ ha'D)
  have hedge : (M.val.part a).erase a = (M'.val.part a').erase a' := by
    rw [M.val.part_eq_of_mem hA haA, M'.val.part_eq_of_mem hB ha'B,
      trim hpair ha'nA, trim hpair' hanB, hR]
  have hedge' : (M.val.part a').erase a' = (M'.val.part a).erase a := by
    change D.erase a' = _
    rw [M'.val.part_eq_of_mem hF haF, trim hpair' hanD, trim hpair ha'nF, hFR]
  have positive_pair {N : RainbowMatching C} (U : PositiveCoincidence p N)
      (he : U.moved = {a, a'}) : cornerProduct p N a a' < 1 := by
    rcases U.positive with hc | ⟨x, y, hxy, hP₂, hprod⟩
    · rw [he, Finset.card_pair haa'] at hc
      omega
    · have hx : x = a ∨ x = a' := by
        have hm : x ∈ U.moved := hP₂ ▸ Finset.mem_insert_self _ _
        simpa [he] using hm
      have hy : y = a ∨ y = a' := by
        have hm : y ∈ U.moved := hP₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simpa [he] using hm
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hprod
      · simpa only [cornerProduct, mul_comm] using hprod
      · exact (hxy rfl).elim
  obtain ⟨hpos, hpos', hrecip⟩ := recovery_corner_products hp hq
    (offExtra W haP) (offExtra W ha'P) hedge hedge'
  have hlt := positive_pair W hpair
  have hlt' := positive_pair W' (hP.trans hpair)
  have hm := (eq_div_iff hpos.ne').mp hrecip
  have hltmul : cornerProduct p M' a a' * cornerProduct p M a a' < cornerProduct p M' a a' := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hpos'
  rw [hm] at hltmul
  exact lt_asymm hlt' hltmul

end PlanarTverberg
end

section
namespace PlanarTverberg
theorem rainbow_count_lower {b : ℕ} (hb : 1 ≤ b) {p : Configuration b} (hp : Generic p)
    (C : ThreeClasses b) (q : Point) (hq : RainbowCenter p C q) :
    factorialBound b ≤ tverbergCount (b + 1) p := by
  classical
  let W (M : RainbowMatching C) : PositiveCoincidence p M := Classical.choice <|
    rainbow_positive_coincidence hb hp hq M (rainbow_region_coordinates hb hp hq M)
      (rainbow_corner_geometry hp M) (rainbow_no_defect hp hq M (rainbow_corner_geometry hp M))
  let Q (M : RainbowMatching C) : TverbergPartition (b + 1) p :=
    Classical.choose (coincidence_partition hp (W M))
  have hQ (M : RainbowMatching C) : (Q M).val.parts = coincidenceBlocks (W M) :=
    Classical.choose_spec (coincidence_partition hp (W M))
  have hi : Function.Injective Q := by
    intro M M' h
    apply coincidence_recovers_matching hp hq (W M) (W M')
    rw [← hQ M, ← hQ M', h]
  rw [← rainbow_matching_count C]
  exact Nat.card_le_card_of_injective Q hi

end PlanarTverberg
end

section
namespace PlanarTverberg

private theorem continuous_orient {X : Type*} [TopologicalSpace X] {a b c : X → Point}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x => orient (a x) (b x) (c x) := by
  simp only [orient, cross, PiLp.sub_apply]
  have ha' (i : Fin 2) := (PiLp.continuous_apply 2 _ i).comp ha
  have hb' (i : Fin 2) := (PiLp.continuous_apply 2 _ i).comp hb
  have hc' (i : Fin 2) := (PiLp.continuous_apply 2 _ i).comp hc
  exact (((hb' 0).sub (ha' 0)).mul ((hc' 1).sub (ha' 1))).sub
    (((hb' 1).sub (ha' 1)).mul ((hc' 0).sub (ha' 0)))

private noncomputable def signedEdge (a b : Point) : Point →ᵃ[ℝ] ℝ where
  toFun x := orient a b x
  linear :=
    { toFun := fun u => cross (b - a) u
      map_add' := by intro u v; simp only [cross, PiLp.add_apply]; ring
      map_smul' := by
        intro t u
        simp only [cross, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  map_vadd' := by
    intro x u
    change orient a b (u + x) = cross (b - a) u + orient a b x
    simp only [orient, cross, PiLp.sub_apply, PiLp.add_apply]
    ring

private theorem off_line_open_dense {a b : Point} (hab : a ≠ b) :
    IsOpen {x | orient a b x ≠ 0} ∧ Dense {x | orient a b x ≠ 0} := by
  let f := signedEdge a b
  have hw : ∃ w : Point, cross (b - a) w ≠ 0 := by
    by_cases h₀ : (b - a) 0 = 0
    · have h₁ : (b - a) 1 ≠ 0 := by
        intro h₁
        exact (sub_ne_zero.mpr hab.symm) (PiLp.ext (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩))
      refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
      simp [cross, sub_ne_zero] at h₁ ⊢
      exact fun h => h₁ h.symm
    · exact ⟨WithLp.toLp 2 ![0, 1], by simpa [cross] using h₀⟩
  obtain ⟨w, hw⟩ := hw
  have hsurj : Function.Surjective f := by
    intro t
    refine ⟨a + (t / cross (b - a) w) • w, ?_⟩
    change orient a b _ = t
    calc
      _ = (t / cross (b - a) w) * cross (b - a) w := by
        simp only [orient, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      _ = t := div_mul_cancel₀ _ hw
  have hcont := f.continuous_of_finiteDimensional
  have hopen : IsOpenMap f := AffineMap.isOpenMap_linear_iff.mp
    (f.linear.isOpenMap_of_finiteDimensional (f.linear_surjective_iff.mpr hsurj))
  change IsOpen (f ⁻¹' ({0} : Set ℝ))ᶜ ∧ Dense (f ⁻¹' ({0} : Set ℝ))ᶜ
  refine ⟨(isClosed_singleton.preimage hcont).isOpen_compl, interior_eq_empty_iff_dense_compl.mp ?_⟩
  rw [← hopen.preimage_interior_eq_interior_preimage hcont, interior_singleton, Set.preimage_empty]

private theorem orient_ne_of_openTriangle {a b c x : Point} (hx : x ∈ openTriangle a b c) :
    orient a b c ≠ 0 := by
  have impossible (u v : Point) (huv : u ≠ v) (ha : orient u v a = 0) (hb : orient u v b = 0)
      (hc : orient u v c = 0) : False := by
    have hHull : convexHull ℝ ({a, b, c} : Set Point) ⊆ (signedEdge u v) ⁻¹' ({0} : Set ℝ) := by
      refine convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage (signedEdge u v))
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    obtain ⟨y, hy₁, hy₂⟩ := (off_line_open_dense huv).2.exists_mem_open isOpen_interior ⟨x, hx⟩
    exact hy₁ (hHull (interior_subset hy₂))
  intro hd
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      simp [openTriangle, convexHull_singleton, interior_singleton] at hx
    · exact impossible a c hac (by simp [orient, cross]) (by simp [orient, cross])
        (by simp [orient, cross, mul_comm])
  · exact impossible a b hab (by simp [orient, cross]) (by simp [orient, cross, mul_comm]) hd

private theorem isOpen_fixed_triangle {X : Type*} [TopologicalSpace X] {a b c : X → Point}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (z : Point) :
    IsOpen {x | z ∈ openTriangle (a x) (b x) (c x)} := by
  let f (u v w : X → Point) (x : X) := orient (u x) (v x) z * orient (u x) (v x) (w x)
  have ho (u v w : X → Point) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
      IsOpen {x | 0 < f u v w x} :=
    isOpen_lt continuous_const ((continuous_orient hu hv continuous_const).mul
      (continuous_orient hu hv hw))
  have he : {x | z ∈ openTriangle (a x) (b x) (c x)} =
      {x | 0 < f b c a x} ∩ ({x | 0 < f c a b x} ∩ {x | 0 < f a b c x}) := by
    ext x
    change z ∈ openTriangle (a x) (b x) (c x) ↔
      0 < f b c a x ∧ 0 < f c a b x ∧ 0 < f a b c x
    have h (hne : orient (a x) (b x) (c x) ≠ 0) :=
      open_triangle_iff_signed_coordinates (x := z) hne
    simp only [div_pos_iff, ← mul_pos_iff] at h
    exact ⟨fun hx => (h (orient_ne_of_openTriangle hx)).mp hx,
      fun hx => (h (fun hz => (lt_irrefl (0 : ℝ)) (by simpa [f, hz] using hx.2.2))).mpr hx⟩
  rw [he]
  exact (ho b c a hb hc ha).inter ((ho c a b hc ha hb).inter (ho a b c ha hb hc))

private theorem range_three {α : Type*} (f : Fin 3 → α) :
    Set.range f = {f 0, f 1, f 2} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem classes_cover {b : ℕ} {v : Label b} {S : Fin 3 → Finset (Label b)}
    (hcard : ∀ i, (S i).card = b) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hv : ∀ i, v ∉ S i) : Finset.univ.biUnion S = Finset.univ.erase v := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => hv i (h ▸ hxi), Finset.mem_univ _⟩
  · rw [Finset.card_biUnion (fun i _ j _ hij => hdisj hij),
      Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp [hcard]

private theorem distinct_sites {b : ℕ} (hb : 1 ≤ b) {p : Configuration b} (hp : Generic p) :
    Function.Injective p := by
  intro i j he
  by_contra hij
  have hcard : ({i, j} : Finset (Label b)).card < (Finset.univ : Finset (Label b)).card := by
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hil : i ≠ l := fun h => hl (by simp [← h])
  have hjl : j ≠ l := fun h => hl (by simp [← h])
  have hInj : Function.Injective (![i, j, l] : Fin 3 → Label b) := by
    apply List.nodup_ofFn.mp
    simp [List.ofFn_succ, List.nodup_cons, hij, hil, hjl]
  exact hp.1 _ hInj (by simp [he, orient, cross])

private abbrev Transversal {n : ℕ} (S : Fin 3 → Finset (Fin n)) :=
  {s : Fin 3 → Fin n // ∀ i, s i ∈ S i}

private theorem exists_rainbow_center {b : ℕ} {p : Configuration b} {C : ThreeClasses b}
    {z : Point} (hp : Function.Injective p)
    (hz : ∀ s : Transversal C.classes, z ∈ openTriangle (p (s.val 0)) (p (s.val 1)) (p (s.val 2))) :
    ∃ q : Point, RainbowCenter p C q := by
  let U : Set Point := ⋂ s : Transversal C.classes,
    openTriangle (p (s.val 0)) (p (s.val 1)) (p (s.val 2))
  let I := {ij : Label b × Label b // ij.1 ≠ ij.2}
  let L (ij : I) : Set Point := {q | orient (p ij.val.1) (p ij.val.2) q ≠ 0}
  have hL (ij : I) : IsOpen (L ij) ∧ Dense (L ij) := off_line_open_dense (hp.ne ij.property)
  obtain ⟨q, hqL, hqU⟩ := (dense_iInter_of_isOpen (fun ij => (hL ij).1) (fun ij => (hL ij).2)).exists_mem_open
    (show IsOpen U from isOpen_iInter_of_finite fun _ => isOpen_interior) ⟨z, Set.mem_iInter.mpr hz⟩
  refine ⟨q, fun i j hij => Set.mem_iInter.mp hqL ⟨(i, j), hij⟩, ?_⟩
  intro a ha b hb c hc
  let s : Transversal C.classes := ⟨![a, b, c], by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc⟩
  exact Set.mem_iInter.mp hqU s

private theorem count_lower_of_dense_on_open {n r m : ℕ} {G U : Set (Fin n → Point)}
    (hd : Dense G) (ho : IsOpen U) {p : Fin n → Point} (hp : p ∈ U)
    (hl : ∀ q ∈ G, q ∈ U → m ≤ tverbergCount r q) : m ≤ tverbergCount r p := by
  classical
  let Bad := {Q : Partition n // ¬ hullsMeet p Q}
  let W : Set (Fin n → Point) := ⋂ Q : Bad, {q | hullsMeet q Q.val}ᶜ
  have hW : IsOpen W := isOpen_iInter_of_finite (fun Q : Bad => (partition_locus_closed Q.val).isOpen_compl)
  have hpW : p ∈ W := Set.mem_iInter.mpr fun Q => Q.property
  obtain ⟨q, hqG, hqU, hqW⟩ := hd.exists_mem_open (ho.inter hW) ⟨p, hp, hpW⟩
  let f : TverbergPartition r q → TverbergPartition r p := fun Q =>
    ⟨Q.val, Q.property.1, by
      by_contra h
      exact (Set.mem_iInter.mp hqW ⟨Q.val, h⟩) Q.property.2⟩
  exact (hl q hqG hqU).trans (Nat.card_le_card_of_injective f
    (fun _ _ h => Subtype.ext (congrArg (fun R : TverbergPartition r p => R.val) h)))

end PlanarTverberg

open PlanarTverberg

theorem sierksma_three_classes (k : ℕ)
    (p : Fin (3 * k + 1) → EuclideanSpace ℝ (Fin 2)) (v : Fin (3 * k + 1))
    (S : Fin 3 → Finset (Fin (3 * k + 1)))
    (hcard : ∀ i, (S i).card = k) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hv : ∀ i, v ∉ S i) (z : EuclideanSpace ℝ (Fin 2))
    (hz : ∀ s : Fin 3 → Fin (3 * k + 1), (∀ i, s i ∈ S i) →
      z ∈ interior (convexHull ℝ (Set.range (p ∘ s)))) :
    (k.factorial) ^ 2 ≤
      Nat.card {Q : Finpartition (Finset.univ : Finset (Fin (3 * k + 1))) //
        Q.parts.card = k + 1 ∧
          (⋂ A ∈ Q.parts, convexHull ℝ (p '' (A : Set (Fin (3 * k + 1))))).Nonempty} := by
  classical
  change factorialBound k ≤ tverbergCount (k + 1) p
  by_cases hk : k = 0
  · subst k
    simp [single_label_count p, factorialBound]
  let C : ThreeClasses k := ⟨v, S, hcard, hdisj, classes_cover hcard hdisj hv⟩
  let U : Set (Configuration k) := ⋂ s : Transversal S,
    {q | z ∈ openTriangle (q (s.val 0)) (q (s.val 1)) (q (s.val 2))}
  have hU : IsOpen U := isOpen_iInter_of_finite fun s =>
    isOpen_fixed_triangle (continuous_apply (s.val 0)) (continuous_apply (s.val 1))
      (continuous_apply (s.val 2)) z
  have hpU : p ∈ U := Set.mem_iInter.mpr fun s => by
    change z ∈ openTriangle (p (s.val 0)) (p (s.val 1)) (p (s.val 2))
    simpa only [range_three, Function.comp_apply, openTriangle] using hz s.val s.property
  refine count_lower_of_dense_on_open (generic_dense _) hU hpU ?_
  intro q hq hqU
  obtain ⟨x, hx⟩ := exists_rainbow_center (C := C) (z := z)
    (distinct_sites (by omega) hq) (fun s => Set.mem_iInter.mp hqU s)
  exact rainbow_count_lower (by omega) hq C x hx
end

