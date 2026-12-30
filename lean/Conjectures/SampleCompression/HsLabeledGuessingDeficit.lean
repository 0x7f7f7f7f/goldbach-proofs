import Mathlib

theorem Conjectures.SampleCompression.HsLabeledGuessingDeficit : (by
  classical
  exact ∀ (X : Type) [Fintype X] (F : Finset (Finset (X × Bool)))
    (k : ℕ) (w : Finset (X × Bool) → ℕ),
    let fits := fun (g : X → Bool) (S : Finset (X × Bool)) => ∀ p ∈ S, g p.1 = p.2
    let msg := fun (S : Finset (X × Bool)) => S.powerset.filter (fun T => T.card ≤ k)
    let M := F.biUnion msg
    let loadT := fun (T : Finset (X × Bool)) (g : X → Bool) =>
      ∑ S ∈ F, if T ⊆ S ∧ fits g S then w S else 0
    let hits := fun (dec : Finset (X × Bool) → X → Bool) (S : Finset (X × Bool)) =>
      ((msg S).filter (fun T => fits (dec T) S)).card
    (∃ bound : Finset (X × Bool) → ℕ, (∀ T ∈ M, ∀ g, loadT T g ≤ bound T) ∧
      (∑ T ∈ M, bound T) < ∑ S ∈ F, w S) ↔
    (∀ dec, (∑ S ∈ F, w S * hits dec S) < ∑ S ∈ F, w S)) := by
  classical
  intro X _ F k w
  dsimp only
  let fits := fun (g : X → Bool) (S : Finset (X × Bool)) => ∀ p ∈ S, g p.1 = p.2
  let msg := fun (S : Finset (X × Bool)) => S.powerset.filter (fun T => T.card ≤ k)
  let M := F.biUnion msg
  let loadT := fun (T : Finset (X × Bool)) (g : X → Bool) =>
    ∑ S ∈ F, if T ⊆ S ∧ fits g S then w S else 0
  have hswap : ∀ dec : Finset (X × Bool) → X → Bool,
      ∑ S ∈ F, w S * ((msg S).filter (fun T => fits (dec T) S)).card =
        ∑ T ∈ M, loadT T (dec T) := by
    intro dec
    have hrow : ∀ S ∈ F, w S * ((msg S).filter (fun T => fits (dec T) S)).card =
        ∑ T ∈ M, if T ⊆ S ∧ T.card ≤ k ∧ fits (dec T) S then w S else 0 := by
      intro S hS
      have hcard : w S * ((msg S).filter (fun T => fits (dec T) S)).card =
          ∑ T ∈ msg S, if fits (dec T) S then w S else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hcard]
      have hsub : msg S ⊆ M := Finset.subset_biUnion_of_mem msg hS
      symm
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun T hT => by
          have hm := Finset.mem_filter.mp hT
          have hs := Finset.mem_powerset.mp hm.1
          simp [hs, hm.2]
      · intro T _ hTnot
        simp only [msg, Finset.mem_filter, Finset.mem_powerset, not_and] at hTnot
        by_cases h1 : T ⊆ S
        · by_cases h2 : T.card ≤ k
          · exact absurd h2 (hTnot h1)
          · simp [h1, h2]
        · simp [h1]
    have hTk : ∀ T ∈ M, T.card ≤ k := by
      intro T hT
      obtain ⟨S₀, _, hTS₀⟩ := Finset.mem_biUnion.mp hT
      exact (Finset.mem_filter.mp hTS₀).2
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    dsimp only [loadT]
    exact Finset.sum_congr rfl fun S _ => by simp [hTk T hT]
  constructor
  · rintro ⟨bound, hbd, hlt⟩ dec
    rw [hswap dec]
    exact (Finset.sum_le_sum fun T hT => hbd T hT (dec T)).trans_lt hlt
  · intro hdec
    have hmax : ∀ T : Finset (X × Bool), ∃ g : X → Bool, ∀ g' : X → Bool, loadT T g' ≤ loadT T g := by
      intro T
      obtain ⟨g, _, hg⟩ := Finset.exists_max_image (Finset.univ : Finset (X → Bool)) (loadT T) Finset.univ_nonempty
      exact ⟨g, fun g' => hg g' (Finset.mem_univ g')⟩
    choose g hg using hmax
    refine ⟨fun T => loadT T (g T), fun T _ g' => hg T g', ?_⟩
    rw [← hswap g]
    exact hdec g
