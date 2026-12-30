import Mathlib

theorem Conjectures.LanglandsBridges.TorusLiftContinuousCocycleTorsor : (by
  classical
  exact
    ∀ (G A H Q D : Type) [Group G] [TopologicalSpace G]
      [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group Q] [Group D] (p : G →* D) (α : D →* MulAut A)
      (ι : A →* H) (q : H →* Q) (r : G →* H),
      Topology.IsEmbedding ι → ι.range = q.ker → Continuous r →
      (∀ g a, r g * ι a * (r g)⁻¹ = ι (α (p g) a)) →
      let Z := {z : G → A // Continuous z ∧ ∀ g h, z (g*h) = z g * α (p g) (z h)}
      let R := {s : G →* H // Continuous s ∧ q.comp s = q.comp r}
      ∃ e : Z ≃ R, (∀ z g, (e z).val g = ι (z.val g) * r g) ∧
        ∀ (z w : Z), Iff (∃ a, ∀ g, (e z).val g = ι a * (e w).val g * (ι a)⁻¹)
          (∃ a : A, ∀ g, z.val g = a * w.val g * α (p g) a⁻¹)) := by
  classical
  intro G A H Q D _ _ _ _ _ _ _ _ _ _ p α ι q r hi hker hr hc Z R
  have mul (z : G → A) (g h : G) :
      ι (z g * α (p g) (z h)) * r (g*h) = ι (z g) * r g * (ι (z h) * r h) := by
    rw [map_mul, ← hc, map_mul]
    group
  let F : Z → R := fun z =>
    ⟨MonoidHom.mk' (fun g => ι (z.val g) * r g) (by
      intro g h
      rw [z.property.2, mul]),
      (hi.continuous.comp z.property.1).mul hr, by
      ext1 g
      change q (ι (z.val g) * r g) = q (r g)
      have hm : ι (z.val g) ∈ q.ker := hker ▸ (show ι (z.val g) ∈ ι.range from ⟨_,rfl⟩)
      rw [map_mul, MonoidHom.mem_ker.mp hm,one_mul]⟩
  have inj : Function.Injective F := by
    intro z w h
    exact Subtype.ext (funext fun g => hi.injective (mul_right_cancel
      (show ι (z.val g) * r g = ι (w.val g) * r g from congrArg (fun s : R => s.val g) h)))
  have sur : Function.Surjective F := by
    intro s
    have ex (g : G) : ∃ a, ι a = s.val g * (r g)⁻¹ := by
      change s.val g * (r g)⁻¹ ∈ ι.range
      have h : q (s.val g) = q (r g) := DFunLike.congr_fun s.property.2 g
      rw [hker,MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
    choose z hz using ex
    have eq (g) : ι (z g) * r g = s.val g := by rw [hz,inv_mul_cancel_right]
    have cont : Continuous z := by
      apply hi.isInducing.continuous_iff.mpr
      rw [show ι ∘ z = fun g => s.val g * (r g)⁻¹ from funext hz]
      exact s.property.1.mul hr.inv
    have coc (g h) : z (g*h) = z g * α (p g) (z h) := by
      apply hi.injective
      suffices e : ι (z (g*h)) * r (g*h) = ι (z g * α (p g) (z h)) * r (g*h) from mul_right_cancel e
      rw [mul,eq,eq,eq,map_mul]
    exact ⟨⟨z,cont,coc⟩,Subtype.ext (MonoidHom.ext eq)⟩
  refine ⟨Equiv.ofBijective F ⟨inj,sur⟩, fun z g => rfl, ?_⟩
  intro z w
  apply exists_congr
  intro a
  apply forall_congr'
  intro g
  change ι (z.val g) * r g = ι a * (ι (w.val g) * r g) * (ι a)⁻¹ ↔ _
  have h : ι a * (ι (w.val g) * r g) * (ι a)⁻¹ = ι (a * w.val g * α (p g) a⁻¹) * r g := by
    rw [map_mul,map_mul,← hc,map_inv]
    group
  rw [h, mul_left_inj, hi.injective.eq_iff]
