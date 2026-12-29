import Mathlib
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M46

/-!
Ported from stanley-tree-m3 v3.0.0 (2026-12-26) by Shuhao Yan (Nankai University).
DOI: 10.5281/zenodo.25651282
Repo: https://github.com/top-ace/stanley-tree-m3
License: MIT License. Copyright (c) 2026 Shuhao Yan.
Adapted to satisfy repository guard rules and bridged to the frozen target below.
-/

namespace ThreeMaxSplitEdgesBridge

private lemma map_chromSymPoly_eq {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ)
    {_ : ∀ c : Fin n → Fin k, Decidable (∀ u v : Fin n, T.Adj u v → c u ≠ c v)} :
    MvPolynomial.map (Int.castRingHom ℚ)
      (∑ c : (Fin n → Fin k),
        if (∀ u v : Fin n, T.Adj u v → c u ≠ c v)
        then ∏ v : Fin n, MvPolynomial.X (c v) else (0 : MvPolynomial (Fin k) ℤ)) =
      StanleyM3.NW.X T k := by
  classical
  rw [StanleyM3.NW.X_apply, map_sum]
  have hmap : ∀ c : Fin n → Fin k,
      MvPolynomial.map (Int.castRingHom ℚ)
        (if (∀ u v : Fin n, T.Adj u v → c u ≠ c v)
          then ∏ v : Fin n, MvPolynomial.X (c v) else (0 : MvPolynomial (Fin k) ℤ)) =
        if (∀ u v : Fin n, T.Adj u v → c u ≠ c v)
          then ∏ v : Fin n, (MvPolynomial.X (c v) : MvPolynomial (Fin k) ℚ) else 0 := by
    intro c
    by_cases hc : ∀ u v : Fin n, T.Adj u v → c u ≠ c v
    · rw [ite_eq_left hc, ite_eq_left hc, map_prod]
      simp [MvPolynomial.map_X]
    · rw [ite_eq_right hc, ite_eq_right hc, map_zero]
  simp_rw [hmap]
  rw [← Finset.sum_filter]
  let e : {c : Fin n → Fin k // ∀ u v : Fin n, T.Adj u v → c u ≠ c v} ≃ T.Coloring (Fin k) :=
    { toFun := fun c => SimpleGraph.Coloring.mk c.1 (fun {u v} h => c.2 u v h)
      invFun := fun c => ⟨c, fun _ _ h => c.valid h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.sum_subtype (Finset.univ.filter fun c : Fin n → Fin k =>
    ∀ u v : Fin n, T.Adj u v → c u ≠ c v)
    (p := fun c => ∀ u v : Fin n, T.Adj u v → c u ≠ c v) (by simp)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end ThreeMaxSplitEdgesBridge

theorem Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let side {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (Finset.univ.filter fun z : Fin n => (T.deleteEdges {s(u, v)}).Reachable v z).card
  let splitSize {n : ℕ} (T : SimpleGraph (Fin n)) : Sym2 (Fin n) → ℕ :=
    Sym2.lift ⟨fun u v => min (side T u v) (side T v u), fun _ _ => min_comm _ _⟩
  let maxSplitEdgeCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (T.edgeFinset.filter fun e => ∀ f ∈ T.edgeFinset, splitSize T f ≤ splitSize T e).card
  exact
    ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → 3 ≤ maxSplitEdgeCount T →
      OrdinaryCSFEq T T' → Nonempty (T ≃g T')) := by
  classical
  intro chromSymPoly OrdinaryCSFEq side splitSize maxSplitEdgeCount n m T T' hT hT' hm hCSF
  have hX : StanleyM3.NW.X T = StanleyM3.NW.X T' := by
    funext k
    calc
      StanleyM3.NW.X T k = MvPolynomial.map (Int.castRingHom ℚ) (chromSymPoly T k) :=
        (ThreeMaxSplitEdgesBridge.map_chromSymPoly_eq T k).symm
      _ = MvPolynomial.map (Int.castRingHom ℚ) (chromSymPoly T' k) :=
        congrArg (MvPolynomial.map (Int.castRingHom ℚ)) (hCSF k)
      _ = StanleyM3.NW.X T' k :=
        ThreeMaxSplitEdgesBridge.map_chromSymPoly_eq T' k
  have hside : ∀ u v : Fin n,
      side T u v = (StanleyM3.Centroid.branch T u v).card := by
    intro u v
    refine congrArg Finset.card ?_
    ext z
    simp [StanleyM3.Centroid.branch, StanleyM3.Cuts.block]
  have hsplit : splitSize T = StanleyM3.Centroid.split T := by
    funext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      change min (side T u v) (side T v u) =
        min (StanleyM3.Centroid.branch T u v).card (StanleyM3.Centroid.branch T v u).card
      rw [hside u v, hside v u]
  have hcard : maxSplitEdgeCount T = (StanleyM3.maximizingEdges T).card := by
    refine congrArg Finset.card ?_
    ext e
    simp [StanleyM3.maximizingEdges, hsplit]
  have hm' : 3 ≤ (StanleyM3.maximizingEdges T).card := by
    rwa [← hcard]
  exact StanleyM3.reconstruct_of_three_maximizers hT hT' hm'
    (StanleyM3.NW.ordinaryX_eq_iff_X_eq.mpr hX)
