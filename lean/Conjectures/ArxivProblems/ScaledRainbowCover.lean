import Mathlib
import Conjectures.ArxivProblems.ScaledRainbowCover.Count

open Finset PartitionCuts.Cover

theorem Conjectures.ArxivProblems.ScaledRainbowCover : (by
  classical
  exact ∀ (n d z : ℕ), z^2 ≤ d+1 → 13220 * 2^d < z*n →
    (∀ (V : Type) [Fintype V] [LinearOrder V] (F : Fin n → Finset (Finset V)),
      (∀ i, ∃ T ⊆ F i, d + T.card ≤ (T.biUnion id).card) →
      ∃ (L : Finset (Fin n)) (p : Fin n → Finset V),
        (∀ i ∈ L, p i ∈ F i) ∧ d + L.card ≤ (L.biUnion p).card) ∧
    (∀ v : Fin n → Finset (Fin (n+d)) → ℝ, (∀ i, Antitone (v i)) →
      let B := fun (p : Fin (n+d) → Fin n) i => Finset.univ.filter (fun x => p x = i)
      ∃ σ : Fin (n+d) → Fin n, ∀ i,
        (⨆ p : Fin (n+d) → Fin n, ⨅ j : Fin n, v i (B p j)) ≤ v i (B σ i))) := by
  classical
  intro n d z hz hn
  have hsize : 13220*2^d < z*Fintype.card (Fin n) := by simpa using hn
  constructor
  · intro V _ _ F h
    choose T hs hc using h
    choose U hu hr using fun i => trim_row (T i) d (hc i)
    exact (Scaled.rows hz hsize hu).expand (fun i => (hr i).mono (hs i))
  · intro v hv B
    have hn' : 0 < n := by
      by_contra! h
      rw [show n = 0 by omega,mul_zero] at hn
      omega
    choose p onto opt using fun i => optimal_onto (v i) (hv i) hn' (Nat.le_add_right n d)
    have hp := fun i => division_of_onto (p i) (onto i)
    have hm : Fintype.card (Fin (n+d)) = Fintype.card (Fin n) + d := by simp
    have hg := Scaled.rows hz hsize (fun i => large_row (hp i) hm)
    obtain ⟨f,hf,hfull⟩ := extend_gain hp (by simpa using hn') hm hg
    choose σ hσ using hfull
    refine ⟨σ,?_⟩
    intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp (hf i)
    refine (opt i j).trans (hv i ?_)
    rw [hj]
    intro x hx
    have hxi := (mem_bundle σ i x).mp hx
    exact hxi ▸ hσ x
