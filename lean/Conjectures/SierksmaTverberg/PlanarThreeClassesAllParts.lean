import Mathlib
import Conjectures.SierksmaTverberg.PlanarThreeClassesAllParts.Rainbow

theorem stLower (n k : ℕ) (hn : n = 3 * k + 1)
    (P : Fin n → (Fin 2 → ℝ)) (v : Fin n) (S : Fin 3 → Finset (Fin n))
    (hc : ∀ i, (S i).card = k) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hv : ∀ i, v ∉ S i) (z : Fin 2 → ℝ)
    (hz : ∀ s : Fin 3 → Fin n, (∀ i, s i ∈ S i) →
      z ∈ interior (convexHull ℝ (Set.range (P ∘ s)))) :
    k.factorial ^ 2 ≤ Nat.card {F : Finset (Finset (Fin n)) //
      F.card = k + 1 ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin n, ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin 2 → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin n)))} := by
  classical
  subst n
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  let p := E ∘ P
  have hsep (s : Fin 3 → Fin (3 * k + 1)) (hs : ∀ i, s i ∈ S i) :
      E z ∈ interior (convexHull ℝ (Set.range (p ∘ s))) := by
    have ht := Set.mem_image_of_mem E.toHomeomorph (hz s hs)
    rw [E.toHomeomorph.image_interior] at ht
    change E z ∈ interior (E.toLinearEquiv.toLinearMap '' convexHull ℝ (Set.range (P ∘ s))) at ht
    rw [LinearMap.image_convexHull, ← Set.range_comp] at ht
    exact ht
  have hb := sierksma_three_classes k p v S hc hd hv (E z) hsep
  refine hb.trans (Nat.card_le_card_of_injective (fun Q => ⟨Q.val.parts, Q.property.1,
    fun _ hB => Q.val.nonempty_of_mem_parts hB, fun i => Q.val.existsUnique_mem (Finset.mem_univ i),
    ?_⟩) ?_)
  · obtain ⟨y, hy⟩ := Q.property.2
    refine ⟨E.symm y, fun B hB => ?_⟩
    have ht := Set.mem_image_of_mem E.symm.toLinearEquiv.toLinearMap
      (Set.mem_iInter₂.mp hy B hB)
    rw [LinearMap.image_convexHull, Set.image_image] at ht
    simpa [p, Function.comp_def] using ht
  · intro Q Q' h
    exact Subtype.ext (Finpartition.ext (congrArg Subtype.val h))

theorem Conjectures.SierksmaTverberg.PlanarThreeClassesAllParts : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  exact
    ∀ (k : ℕ)
      (P : Fin (((k + 1) - 1) * (2 + 1) + 1) → (Fin 2 → ℝ))
      (v : Fin (((k + 1) - 1) * (2 + 1) + 1))
      (S : Fin 3 → Finset (Fin (((k + 1) - 1) * (2 + 1) + 1))),
      (∀ i : Fin 3, (S i).card = k) →
      Pairwise (fun i j : Fin 3 => Disjoint (S i) (S j)) →
      (∀ i : Fin 3, v ∉ S i) →
      (∃ z : Fin 2 → ℝ,
        ∀ s : Fin 3 → Fin (((k + 1) - 1) * (2 + 1) + 1),
          (∀ i : Fin 3, s i ∈ S i) →
          z ∈ interior (convexHull ℝ (Set.range (P ∘ s)))) →
      (k.factorial) ^ 2 ≤ TverbergCount 2 (k + 1) P) := by
  intro _ _ k P v S hc hd hv hz
  obtain ⟨z, hz⟩ := hz
  exact stLower _ k (by simp [Nat.mul_comm]) P v S hc hd hv z hz
