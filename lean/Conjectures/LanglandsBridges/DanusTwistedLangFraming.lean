import Mathlib

theorem Conjectures.LanglandsBridges.DanusTwistedLangFraming : (by
  classical
  exact
    ∀ (G X : Type) [Group G] [TopologicalSpace G] [ConnectedSpace G]
      [MulAction G X] [Nonempty X] (F : G →* G) (φ : X → X),
      (∀ a : G, IsOpen (Set.range (fun h : G => h⁻¹ * a * F h))) →
      (∀ x y : X, ∃! g : G, g • x = y) →
      (∀ g x, φ (g • x) = F g • φ x) →
      (∀ a b : G, ∃ h : G, h⁻¹ * a * F h = b) ∧
      (∃ x, φ x = x) ∧
      ∀ x y, φ x = x → φ y = y → ∃! g : G, F g = g ∧ g • x = y) := by
  intro G X _ _ _ _ _ F φ ho hr he
  have trans (a b : G) : ∃ h : G, h⁻¹ * a * F h = b := by
    let S (a : G) := Set.range fun h : G => h⁻¹ * a * F h
    have hs (x : G) : x ∈ S x := ⟨1,by simp⟩
    have hcl : IsClopen (S a) := by
      refine ⟨isOpen_compl_iff.mp ?_, ho a⟩
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      refine ⟨S x, ?_, ho x, hs x⟩
      rintro _ ⟨h,rfl⟩ ⟨j,hj⟩
      apply hx
      refine ⟨j*h⁻¹,?_⟩
      change j⁻¹ * a * F j = h⁻¹ * x * F h at hj
      change (j*h⁻¹)⁻¹ * a * F (j*h⁻¹) = x
      rw [map_mul,map_inv,mul_inv_rev,inv_inv]
      calc
        _ = h * (j⁻¹ * a * F j) * (F h)⁻¹ := by group
        _ = x := by rw [hj]; group
    exact (show b ∈ S a by rw [hcl.eq_univ ⟨a,hs a⟩]; trivial)
  refine ⟨trans,?_,?_⟩
  · obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨a,ha,_⟩ := hr x (φ x)
    obtain ⟨g,hg⟩ := trans 1 a⁻¹
    rw [mul_one] at hg
    have eq : F g * a = g := by
      apply mul_left_cancel (a := g⁻¹)
      rw [← mul_assoc,hg,inv_mul_cancel,inv_mul_cancel]
    exact ⟨g • x,by rw [he,← ha,← mul_smul,eq]⟩
  · intro x y hx hy
    obtain ⟨g,hg,hu⟩ := hr x y
    refine ⟨g,⟨hu _ ?_,hg⟩,fun b hb => hu b hb.2⟩
    simpa [he,hx,hy] using congrArg φ hg
