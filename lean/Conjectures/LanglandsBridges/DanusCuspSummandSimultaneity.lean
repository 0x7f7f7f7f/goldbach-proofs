import Mathlib

set_option maxHeartbeats 1500000 in
theorem Conjectures.LanglandsBridges.DanusCuspSummandSimultaneity : (by
  classical
  exact
    ∀ (G V I J : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ G V) (K : Subgroup G)
      (U : J → Submodule ℂ V) (v : V)
      (n : I → ℕ) (a : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      iSupIndep U → (∀ j g x, x ∈ U j → ρ g x ∈ U j) →
      (∀ j x, x ∈ U j → x ≠ 0 →
        Submodule.span ℂ (Set.range (fun g => ρ g x)) = U j) →
      v ∈ ⨆ j, U j → v ≠ 0 → (∀ k ∈ K, ρ k v = v) →
      (∀ i, ∑ l, w i l • ρ (a i l) v = c i • v) →
      ∃ j, ∃ x ∈ U j, x ≠ 0 ∧ Submodule.span ℂ (Set.range (fun g => ρ g x)) = U j ∧
        (∀ k ∈ K, ρ k x = x) ∧
        (∀ i, ∑ l, w i l • ρ (a i l) x = c i • x) ∧
        v - x ∈ ⨆ l : {l // l ≠ j}, U l.val) := by
  classical
  intro G V I J _ _ _ ρ K U v n a w c hi hu hgen hv hne hfix heig
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hv
  obtain ⟨f,rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum U v).mp hs
  obtain ⟨j,hj,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have he := (iSupIndep_iff_finsetSum_eq_imp_eq U).mp hi s
  refine ⟨j,(f j).val,(f j).property,hx,hgen j _ (f j).property hx,?_,?_,?_⟩
  · intro k hk
    apply he (fun t => ρ k (f t)) (fun t => (f t).val) (fun t _ => ⟨hu _ _ _ (f t).property,(f t).property⟩) _ j hj
    rw [← map_sum,hfix k hk]
  · intro i
    apply he (fun t => ∑ l, w i l • ρ (a i l) (f t)) (fun t => c i • (f t).val) _ _ j hj
    · intro t _
      exact ⟨(U t).sum_mem fun l _ => (U t).smul_mem _ (hu _ _ _ (f t).property),(U t).smul_mem _ (f t).property⟩
    · rw [Finset.sum_comm,← Finset.smul_sum,← heig i]
      simp only [map_sum,Finset.smul_sum]
  · rw [← Finset.sum_erase_eq_sub hj]
    apply Submodule.sum_mem
    intro l hl
    exact (le_iSup (fun k : {l // l ≠ j} => U k.val) ⟨l,(Finset.mem_erase.mp hl).1⟩) (f l).property
