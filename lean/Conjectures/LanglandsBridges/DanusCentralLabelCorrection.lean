import Mathlib

theorem Conjectures.LanglandsBridges.DanusCentralLabelCorrection : (by
  classical
  exact
    ∀ (Γ E D Q A : Type) [Group Γ] [Group E] [Group D] [CommGroup Q] [Group A]
      [TopologicalSpace Γ] [TopologicalSpace E] [TopologicalSpace Q] [IsTopologicalGroup E]
      (α : Γ →* MulAut E) (β : Γ →* MulAut Q)
      (j : Q →* E) (p : E →* D) (a : E →* A) (s t : Γ → E),
      Topology.IsEmbedding j → j.range = p.ker →
      (∀ q x, Commute (j q) x) → (∀ g q, j (β g q) = α g (j q)) →
      Set.Finite ((a.comp j).ker : Set Q) →
      Continuous s → Continuous t →
      (∀ g h, s (g*h) = s g * α g (s h)) →
      (∀ g h, t (g*h) = t g * α g (t h)) →
      (∀ g, p (s g) = p (t g)) →
      (Set.range (a ∘ s)).Finite → (Set.range (a ∘ t)).Finite →
      ∃! z : Γ → Q, Continuous z ∧ (Set.range z).Finite ∧
        (∀ g h, z (g*h) = z g * β g (z h)) ∧ ∀ g, s g = j (z g) * t g) := by
  intro Γ E D Q A _ _ _ _ _ _ _ _ _ α β j p a s t hj hker hcomm hαβ hfin hs ht hsc htc hp has hat
  have hex : ∀ g, ∃ q, j q = s g * (t g)⁻¹ := fun g => by
    change s g * (t g)⁻¹ ∈ j.range
    rw [hker, MonoidHom.mem_ker, map_mul, map_inv, hp, mul_inv_cancel]
  choose z hz using hex
  have hjz : ∀ g, s g = j (z g) * t g := fun g => by rw [hz, inv_mul_cancel_right]
  refine ⟨z, ⟨?_, ?_, fun g h => hj.injective ?_, hjz⟩, fun z' hz' => funext fun g =>
    hj.injective (mul_right_cancel ((hz'.2.2.2 g).symm.trans (hjz g)))⟩
  · rw [hj.continuous_iff]
    have : j ∘ z = fun g => s g * (t g)⁻¹ := funext hz
    rw [this]; exact hs.mul ht.inv
  · let φ := a.comp j
    have himg : (φ '' Set.range z).Finite := by
      refine ((has.prod hat).image fun xy : A × A => xy.1 * xy.2⁻¹).subset ?_
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨(a (s g), a (t g)), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩, by simp [φ, hz]⟩
    have hfib : ∀ y : A, (φ ⁻¹' {y}).Finite := by
      intro y
      rcases (φ ⁻¹' {y}).eq_empty_or_nonempty with h0 | ⟨q0, hq0⟩
      · rw [h0]; exact Set.finite_empty
      refine (hfin.image fun k => q0 * k).subset fun q hq => ⟨q0⁻¹ * q, ?_, by simp⟩
      change φ q = y at hq
      change φ q0 = y at hq0
      change φ (q0⁻¹ * q) = 1
      rw [map_mul, map_inv, hq, hq0, inv_mul_cancel]
    exact (Set.Finite.biUnion himg fun y _ => hfib y).subset fun q hq =>
      Set.mem_biUnion (Set.mem_image_of_mem φ hq) rfl
  · apply mul_right_cancel (b := t (g * h))
    rw [← hjz, hsc, htc, hjz g, hjz h, map_mul j, hαβ, map_mul]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← hαβ, (hcomm (β g (z h)) (t g)).eq]
