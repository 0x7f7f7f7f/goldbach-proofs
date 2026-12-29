import Mathlib

theorem Conjectures.LanglandsBridges.DoublePureAndBoundaryRanks : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      let E := AlgebraicClosure (Padic p)
      let V := fun n : ℕ => Fin n → E
      ∀ (h a c d t l s b u : ℤ → ℕ) (j : ℤ),
        let m := j + 1
        let G := V (a m) × V (a j)
        ∀ (insertH : V (h m) →ₗ[E] V (a m))
          (retractH : V (a m) →ₗ[E] V (h m))
          (first : V (a j) →ₗ[E] V (h j))
          (proj : V (h j) →ₗ[E] V (b j))
          (line : V (c m) →ₗ[E] V (l m))
          (pure : V (l m) →ₗ[E] V (d m))
          (closedStar : V (l m) →ₗ[E] G)
          (pureStar : V (d m) →ₗ[E] V (s m))
          (openPure : G →ₗ[E] V (s m))
          (openRet : V (s m) →ₗ[E] G)
          (hecke : V (a m) →ₗ[E] V (l m))
          (boundary : V (c m) →ₗ[E] V (t (j+2))),
          (∀ x, retractH (insertH x) = x) →
          (∀ x, openRet (openPure x) = x) →
          (∀ x, pureStar (pure x) = openPure (closedStar x)) →
          (∀ x, closedStar (hecke x) = (x, 0)) →
          let residue : V (c m) →ₗ[E] V (b j) :=
            proj.comp (first.comp ((LinearMap.snd E (V (a m)) (V (a j))).comp
              (closedStar.comp line)))
          Function.Surjective residue →
          Module.finrank E ((LinearMap.ker boundary).map residue) ≤ u (j-2) →
          h m + b j ≤ d m ∧ b j ≤ t (j+2) + u (j-2)) := by
  classical
  intro p _ hp E V h a c d t l s b u j m G I R f π L P C S U T H B hi ht hs hh ρ hr hb
  constructor
  · let A := T.comp S
    let D := f.comp (LinearMap.snd E (V (a m)) (V (a j)))
    let F := ((R.comp (LinearMap.fst E (V (a m)) (V (a j)))).prod (π.comp D)).comp A
    have hA (v : V (l m)) : A (P v) = C v := by
      change T (S (P v)) = C v
      rw [hs, ht]
    have hF : Function.Surjective F := by
      rintro ⟨x,y⟩
      obtain ⟨z,hz⟩ := hr y
      refine ⟨P (H (I (x - R (C (L z)).1)) + L z), ?_⟩
      unfold F
      rw [LinearMap.comp_apply, hA, map_add, hh]
      change (R (I (x - R (C (L z)).1) + (C (L z)).1), π (f (0 + (C (L z)).2))) = (x,y)
      rw [map_add, hi, sub_add_cancel, zero_add]
      exact Prod.ext rfl hz
    simpa [V, Module.finrank_prod] using LinearMap.finrank_le_finrank_of_surjective hF
  · let W := LinearMap.ker B
    let Z := ρ.comp W.subtype
    have hz : Module.finrank E (LinearMap.range Z) ≤ u (j-2) := by
      unfold Z; rw [LinearMap.range_comp, Submodule.range_subtype];exact hb
    have hk : Module.finrank E (LinearMap.ker Z) ≤ Module.finrank E (LinearMap.ker ρ) := by
      let q : LinearMap.ker Z →ₗ[E] LinearMap.ker ρ :=
        (W.subtype.comp (LinearMap.ker Z).subtype).codRestrict _ (fun x => x.property)
      exact LinearMap.finrank_le_finrank_of_injective (f := q)
        (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker ρ => z.val) he)))
    have hB : Module.finrank E (LinearMap.range B) ≤ t (j+2) := by
      simpa [V] using (LinearMap.range B).finrank_le
    have h1 := Z.finrank_range_add_finrank_ker
    have h2 := B.finrank_range_add_finrank_ker
    have h3 := ρ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hr, finrank_top] at h3
    simp only [V, Module.finrank_pi, Fintype.card_fin] at h2 h3
    unfold W at h1
    linarith! only [hz,hk,hB,h1,h2,h3]
