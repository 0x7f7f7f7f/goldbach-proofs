import Mathlib

namespace SFR

theorem normal {Γ : Type} [Group Γ] (H : Subgroup Γ) (s : Γ)
    (hs : s ∉ H) (hc : ∀ g : Γ, g ∈ H ∨ g * s⁻¹ ∈ H) : H.Normal :=
  Subgroup.normal_of_index_eq_two
    (Subgroup.index_eq_two_iff_exists_notMem_and.mpr
      ⟨s⁻¹, fun h => hs (H.inv_mem_iff.mp h), fun g => (hc g).symm⟩)

/-- A discrepancy would persist on a full coset of an open normal subgroup.
The two labelled tests account for the two possible cosets of the conjugator. -/
theorem byDensity {Γ ν k : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
    [TopologicalSpace k] [T2Space k]
    (H : Subgroup Γ) (s : Γ) (Φ : ν → H)
    (ho : IsOpen (H : Set Γ)) (hs : s ∉ H)
    (hc : ∀ g : Γ, g ∈ H ∨ g * s⁻¹ ∈ H)
    (hd : ∀ N : Subgroup Γ, N.Normal → IsOpen (N : Set Γ) → N ≤ H →
      ∀ (h : H) (S : Finset ν), ∃ i : ν, i ∉ S ∧
        ∃ g : Γ, g * (Φ i : Γ) * g⁻¹ * (h : Γ)⁻¹ ∈ N)
    (f q : Γ → k) (hf : Continuous f) (hq : Continuous q)
    (cf : ∀ a b : H, f ((a : Γ) * (b : Γ) * (a : Γ)⁻¹) = f b)
    (cq : ∀ a b : H, q ((a : Γ) * (b : Γ) * (a : Γ)⁻¹) = q b)
    (he : Set.Finite {i : ν | f (Φ i) ≠ q (Φ i) ∨
      f (s * (Φ i : Γ) * s⁻¹) ≠ q (s * (Φ i : Γ) * s⁻¹)}) :
    ∀ h : H, f h = q h := by
  classical
  intro h
  by_contra hne
  let U : Set Γ := (H : Set Γ) ∩ {x : Γ | f (x * (h : Γ)) ≠ q (x * (h : Γ))}
  have o : IsOpen U :=
    ho.inter (isOpen_ne_fun (hf.comp (continuous_id.mul continuous_const))
      (hq.comp (continuous_id.mul continuous_const)))
  have e : (1 : Γ) ∈ U := ⟨H.one_mem, by simpa using hne⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o e
  obtain ⟨i, hi, g, hg⟩ := hd N.toSubgroup N.isNormal' N.isOpen
    (fun _ hx => (hN hx).1) h he.toFinset
  have hi' := mt he.mem_toFinset.mpr hi
  have h₁ : f (Φ i) = q (Φ i) := by
    by_contra bad
    exact hi' (Or.inl bad)
  have h₂ : f (s * (Φ i : Γ) * s⁻¹) = q (s * (Φ i : Γ) * s⁻¹) := by
    by_contra bad
    exact hi' (Or.inr bad)
  have hbad : f (g * (Φ i : Γ) * g⁻¹) ≠ q (g * (Φ i : Γ) * g⁻¹) := by
    have hx := (hN hg).2
    change f (_ * (h : Γ)) ≠ q (_ * (h : Γ)) at hx
    simpa only [inv_mul_cancel_right] using hx
  apply hbad
  rcases hc g with h0 | h0
  · exact (cf ⟨g, h0⟩ (Φ i)).trans (h₁.trans (cq ⟨g, h0⟩ (Φ i)).symm)
  · let b : H := ⟨s * (Φ i : Γ) * s⁻¹, (normal H s hs hc).conj_mem _ (Φ i).property s⟩
    have E : g * (Φ i : Γ) * g⁻¹ =
        g * s⁻¹ * (b : Γ) * (g * s⁻¹)⁻¹ := by
      dsimp [b]
      group
    rw [E]
    exact (cf ⟨_, h0⟩ b).trans (h₂.trans (cq ⟨_, h0⟩ b).symm)

end SFR
