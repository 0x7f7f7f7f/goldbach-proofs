import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.BoundedDifferential
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
variable {W : Type} [Group W] {G : Subgroup (Module.End ℂ V)ˣ}

/-- Volume II V1, used in IV C2–C3. A compact Weil factor forces full
rank of the orbit differential in the twisted matrix tangent space. -/
theorem compactDifferential [TopologicalSpace G]
    (J : Subgroup (Module.End ℂ V)ˣ) (hnorm : ∀ u ∈ G, ∀ g ∈ J, u*g*u⁻¹ ∈ J)
    (r : W →* G) (z : W →* ℂˣ) (w : W) (hw : ‖(z w : ℂ)‖ < 1)
    (ψ : W × SL →* G) (N : Module.End ℂ V) (hp : RealizesWD r z N ψ)
    (ht : Tangent J N) (hs : ∀ a, conjMap (r a).val N = (z a : ℂ)^2 • N)
    (hcont : ∀ (x : Module.End ℂ V) (l : Module.End ℂ V →ₗ[ℂ] ℂ),
      Continuous (fun g : G => l (conjMap g.val x)))
    (hk : IsCompact (closure (Set.range fun a : W => ψ (a,1))))
    (B : Module.End ℂ V) (hB : Tangent J B)
    (hb : ∀ a, conjMap (r a).val B = (z a : ℂ)^2 • B) :
    ∃ Y, Tangent J Y ∧ (∀ a, Commute (r a).val.val Y) ∧ Y*N-N*Y = B := by
  obtain ⟨hd,n,hn,he,hu⟩ := hp
  obtain ⟨p⟩ := recoverTriple J hnorm r z ψ hd N ht n hn he hu
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  have hl : ∀ a ∈ L, ∀ b ∈ L, weightOp a b ∈ L := fun a ha b h =>
    (hL _).mpr (Conjectures.GeneralizedRamanujan.TangentCommutator _ J a b
      ((hL _).mp ha) ((hL _).mp h))
  have hg : ∀ u ∈ G, ∀ a ∈ L, conjMap u a ∈ L := fun u h a ha =>
    (hL _).mpr (Conjectures.GeneralizedRamanujan.TangentConjugation _ J u (hnorm u h)
      a ((hL _).mp ha))
  have hbd : BoundedAdjoint (weilUnits ψ) :=
    boundedFromCompact _ _ hk (fun x l => ⟨_,hcont x l,fun _ => rfl⟩)
  obtain ⟨Y,hY,hy⟩ := boundedDifferential (r := r) (z := z) L hl hg
    ⟨N,(hL _).mpr ht,hs⟩ p hbd w hw ⟨B,(hL _).mpr hB,hb⟩
  exact ⟨Y,(hL _).mp hY,hy⟩

end
end ResearchSupport.Defs.Ramanujan.Integration
