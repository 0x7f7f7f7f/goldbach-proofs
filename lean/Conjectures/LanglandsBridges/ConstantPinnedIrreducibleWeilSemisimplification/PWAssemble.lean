import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWExtension
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWTriangular
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWNorm

/-! The extension and its coefficients, with the purely algebraic
reductivity implication supplied separately. -/

noncomputable section
namespace PW

theorem assemble
    (k Γ G C : Type) [NontriviallyNormedField k] [IsAlgClosed k] [CharZero k]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] [T2Space Γ]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group C] [Finite C] (W N : Subgroup Γ) (z : W)
    (pr : G →* C) (δ : Γ →* C) (σ : W →* G)
    (n : ℕ) (A : G →* Matrix (Fin n) (Fin n) k) (F : ℕ → Subfield k)
    (v : k → ℚ)
    (hna : ∀ a b : k, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hv : ∀ a b : k, a ≠ 0 → b ≠ 0 →
      v (a*b) = v a + v b ∧ (v a = v b ↔ ‖a‖ = ‖b‖))
    (hmono : Monotone F) (hexhaust : ∀ a : k, ∃ i, a ∈ F i)
    (hclosed : ∀ i, IsClosed (F i : Set k) ∧
      ∀ r : ℝ, IsCompact {a : k | a ∈ F i ∧ ‖a‖ ≤ r})
    (hW : Dense (W : Set Γ)) (hle : N ≤ W) (hn : N.Normal) (hN : IsClosed (N : Set Γ))
    (hdec : ∀ w : W, ∃ g : N, ∃ t : ℤ, (w : Γ) = (g : Γ) * (z : Γ) ^ t)
    (hmod : ∀ d : ℕ, (0 < d → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
      ∀ g : N, ∀ t : ℤ, ((g : Γ) * (z : Γ) ^ t ∈ U → (d : ℤ) ∣ t)))
    (hopen : ∀ c, IsOpen {x | δ x = c} ∧ IsOpen {x | pr x = c})
    (hproj : ∀ w : W, pr (σ w) = δ w)
    (hc : ContinuousOn σ {w : W | (w : Γ) ∈ N})
    (hA : Topology.IsClosedEmbedding A)
    (hK : ∀ x : Matrix (Fin n) (Fin n) k,
      (∀ p, van A (pr.ker : Set G) p → ev p x = 0) → ∃ g ∈ pr.ker, A g = x)
    (_hprime : ∀ p q, van A (pr.ker : Set G) (p*q) →
      van A (pr.ker : Set G) p ∨ van A (pr.ker : Set G) q)
    (_hred : red A (pr.ker : Set G))
    (hfin : Set.Finite {x : G | x ∈ pr.ker ∧ ∀ g ∈ pr.ker, Commute x g})
    (hpar : ∀ P w, co A pr.ker P w → (∀ g : W, par A P w (σ g)) → ∀ h : G, par A P w h)
    (hreductive : ∀ Y : Subgroup G, (∀ P w, co A pr.ker P w →
      (∀ g ∈ Y, par A P w g) → ∀ g : G, par A P w g) → red A (Y : Set G)) :
    (∃! f : Γ →* G, Continuous f ∧ ∀ g : W, f g = σ g) ∧
      ∀ f : Γ →* G, Continuous f → (∀ g : W, f g = σ g) →
        red A (Set.range f) ∧ (∀ g, pr (f g) = δ g) ∧
        (∃ i, ∀ g a b, A (f g) a b ∈ F i) := by
  obtain ⟨P, hP, ht⟩ := triangular (A (σ z))
  have hdiag := frob_norm_one W N z pr σ A v P hP hv hle hn hdec
    (WE.geom_compact W N σ hle hN hc) hA hK hfin hpar ht
  refine ⟨extend W N z σ A F P hP hna hmono hexhaust hclosed hW hle hn hN hdec hmod
    hc hA ht hdiag, ?_⟩
  intro f hf hext
  refine ⟨hreductive f.range ?_, projection W pr δ σ f hW hopen hproj hf hext,
    coefficients (A.comp f) F hmono hexhaust (fun i => (hclosed i).1)
      (hA.continuous.comp hf)⟩
  intro Q w hco hY
  exact hpar Q w hco fun g => hY _ ⟨g, hext g⟩

end PW
