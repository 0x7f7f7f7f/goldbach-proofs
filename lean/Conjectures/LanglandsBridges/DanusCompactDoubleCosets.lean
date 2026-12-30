import Mathlib

theorem Conjectures.LanglandsBridges.DanusCompactDoubleCosets : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (P K : Subgroup G) (C : Set G),
      IsCompact C → IsOpen (K : Set G) →
      (∀ g : G, ∃ p : ↥P, ∃ x ∈ C, g = p.val * x) →
      ∃ S : Finset G, (S : Set G) ⊆ C ∧
        (∀ g : G, ∃ x ∈ S, ∃ p : ↥P, ∃ k : ↥K, g = p.val * x * k.val) ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ p : ↥P, ∀ k : ↥K, p.val * x * k.val = y → x = y) := by
  intro G _ _ _ P K C hC hK hcov
  classical
  let O : G → Set G := fun x => (fun y => x⁻¹ * y) ⁻¹' (K : Set G)
  have hO : ∀ x, IsOpen (O x) := fun x => hK.preimage (continuous_const.mul continuous_id)
  have hsub : C ⊆ ⋃ x : C, O x.val := fun c hc => Set.mem_iUnion.2 ⟨⟨c, hc⟩, by simp [O]⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => O x.val) (fun x => hO x.val) hsub
  let r : G → G → Prop := fun x y => ∃ p : ↥P, ∃ k : ↥K, p.val * x * k.val = y
  have rrefl : ∀ x, r x x := fun x => ⟨1, 1, by simp⟩
  have rsymm : ∀ x y, r x y → r y x := by
    rintro x y ⟨p, k, rfl⟩
    exact ⟨p⁻¹, k⁻¹, by simp [mul_assoc]⟩
  have rtrans : ∀ x y z, r x y → r y z → r x z := by
    rintro x y z ⟨p, k, rfl⟩ ⟨q, l, rfl⟩
    exact ⟨q * p, k * l, by simp [mul_assoc]⟩
  let st : Setoid G := ⟨r, ⟨rrefl, fun h => rsymm _ _ h, fun h1 h2 => rtrans _ _ _ h1 h2⟩⟩
  let T : Finset G := t.image Subtype.val
  let Q : Finset (Quotient st) := T.image (Quotient.mk st)
  have hrep : ∀ q ∈ Q, ∃ x ∈ T, Quotient.mk st x = q := fun q hq => Finset.mem_image.1 hq
  let rep : Quotient st → G := fun q => if h : q ∈ Q then (hrep q h).choose else 1
  have hrepspec : ∀ q (h : q ∈ Q), rep q ∈ T ∧ Quotient.mk st (rep q) = q := by
    intro q h
    simp only [rep, dif_pos h]
    exact (hrep q h).choose_spec
  refine ⟨Q.image rep, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨c, _, hc⟩ := Finset.mem_image.1 (hrepspec q hq).1
    exact hc ▸ c.2
  · intro g
    obtain ⟨p, c, hc, rfl⟩ := hcov g
    obtain ⟨x, hx, hcx⟩ := Set.mem_iUnion₂.1 (ht hc)
    have hxT : x.val ∈ T := Finset.mem_image_of_mem _ hx
    let q := Quotient.mk st x.val
    have hq : q ∈ Q := Finset.mem_image_of_mem _ hxT
    have hr : r (rep q) x.val := Quotient.exact (hrepspec q hq).2
    have hxc : r x.val c := ⟨1, ⟨x.val⁻¹ * c, hcx⟩, by simp⟩
    have hcg : r c (p.val * c) := ⟨p, 1, by simp⟩
    obtain ⟨p', k', e⟩ := rtrans _ _ _ hr (rtrans _ _ _ hxc hcg)
    exact ⟨rep q, Finset.mem_image_of_mem _ hq, p', k', e.symm⟩
  · intro x hx y hy p k e
    obtain ⟨q1, h1, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q2, h2, rfl⟩ := Finset.mem_image.1 hy
    have : q1 = q2 := by
      rw [← (hrepspec q1 h1).2, ← (hrepspec q2 h2).2]
      exact Quotient.sound (s := st) ⟨p, k, e⟩
    rw [this]
