import Mathlib

/-! Uniform separation and stability of compatible data over a compact set. -/
namespace TJ.Ext

open Filter Topology

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X]

omit [IsTopologicalGroup G] in
private theorem uniform_near_one {T : Type} [TopologicalSpace T] [CompactSpace T]
    (good : T × G → Prop) (h : ∀ t, ∀ᶠ z in 𝓝 (t, (1 : G)), good z) :
    ∀ᶠ j in 𝓝 (1 : G), ∀ t, good (t, j) := by
  let U := {z : T × G | good z}
  have hsub : Set.univ ×ˢ ({1} : Set G) ⊆ interior U := by
    rintro ⟨t, j⟩ ⟨_, hj⟩
    change j = 1 at hj
    subst j
    exact mem_interior_iff_mem_nhds.mpr (h t)
  obtain ⟨A, B, _, hB, hA, h1, hab⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton isOpen_interior hsub
  filter_upwards [hB.eventually_mem (h1 (Set.mem_singleton _))] with j hj
  intro t
  exact interior_subset (hab ⟨hA (Set.mem_univ t), hj⟩)

/-- The compact image still avoids the prescribed closed set after every
sufficiently small right translation. -/
theorem uniform_separation {C : Set X} {f : X → G} {Z : Set G}
    (hC : IsCompact C) (hf : ContinuousOn f C) (hZ : IsClosed Z)
    (hdis : ∀ x ∈ C, f x ∉ Z) :
    ∀ᶠ j in 𝓝 (1 : G), ∀ x ∈ C, f x * j ∉ Z := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let r := fun z : C × G => f z.1 * z.2
  have hr : Continuous r := (hf.domRestrict.comp continuous_fst).mul continuous_snd
  have he : ∀ᶠ j in 𝓝 (1 : G), ∀ x : C, r (x,j) ∉ Z := by
    apply uniform_near_one (fun z => r z ∉ Z)
    intro x
    have h : r (x, 1) ∈ Zᶜ := by
      change f x * 1 ∉ Z
      rw [mul_one]
      exact hdis x x.property
    exact (hr.tendsto (x,1)).eventually (hZ.isOpen_compl.eventually_mem h)
  exact he.mono fun _ hj x hx => hj ⟨x, hx⟩

theorem character_local {P : Subgroup G} {χ : G → ℂ}
    (hmul : ∀ p ∈ P, ∀ q ∈ P, χ (p*q) = χ p * χ q)
    (hχ : ∀ᶠ p in 𝓝 (1 : G), p ∈ P → χ p = 1)
    {p : G} (hp : p ∈ P) :
    ∀ᶠ q in 𝓝 p, q ∈ P → χ q = χ p := by
  have hcont : Continuous (fun q : G => p⁻¹ * q) := continuous_const.mul continuous_id
  have ht : Tendsto (fun q : G => p⁻¹ * q) (𝓝 p) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont.tendsto p
  filter_upwards [ht.eventually hχ] with q hq
  intro h
  have hmem := P.mul_mem (P.inv_mem hp) h
  have e := hmul p hp _ hmem
  rw [mul_inv_cancel_left, hq hmem, mul_one] at e
  exact e

private theorem local_on_subtype {C : Set X} {v : X → ℂ}
    (hv : ∀ x ∈ C, ∀ᶠ y in 𝓝[C] x, v y = v x) (x : C) :
    ∀ᶠ y in (𝓝 x : Filter C), v y.val = v x.val := by
  have ht : Tendsto (Subtype.val : C → X) (𝓝 x) (𝓝[C] x.val) := by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact tendsto_comap
  exact ht.eventually (hv _ x.property)

/-- The compatibility test survives a common neighborhood of the identity
on the right, simultaneously for every pair of points of the compact set. -/
theorem uniform_compatible {P : Subgroup G} {χ : G → ℂ} {C : Set X}
    {f : X → G} {v : X → ℂ}
    (hP : IsClosed (P : Set G))
    (hmul : ∀ p ∈ P, ∀ q ∈ P, χ (p*q) = χ p * χ q)
    (hχ : ∀ᶠ p in 𝓝 (1 : G), p ∈ P → χ p = 1)
    (hC : IsCompact C) (hf : ContinuousOn f C)
    (hv : ∀ x ∈ C, ∀ᶠ y in 𝓝[C] x, v y = v x)
    (hcompat : ∀ x ∈ C, ∀ y ∈ C, ∀ p ∈ P, f x = p*f y → v x = χ p * v y) :
    ∀ᶠ j in 𝓝 (1 : G), ∀ x ∈ C, ∀ y ∈ C, f x * j * (f y)⁻¹ ∈ P →
      v x = χ (f x * j * (f y)⁻¹) * v y := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let r := fun z : (C × C) × G => f z.1.1 * z.2 * (f z.1.2)⁻¹
  have hx : Continuous (fun z : (C × C) × G => z.1.1) := continuous_fst.comp continuous_fst
  have hy : Continuous (fun z : (C × C) × G => z.1.2) := continuous_snd.comp continuous_fst
  have hr : Continuous r :=
    ((hf.domRestrict.comp hx).mul continuous_snd).mul (hf.domRestrict.comp hy).inv
  let good := fun z : (C × C) × G => r z ∈ P → v z.1.1 = χ (r z) * v z.1.2
  have hgood (t : C × C) : ∀ᶠ z in 𝓝 (t, (1 : G)), good z := by
    let z₀ := (t, (1 : G))
    by_cases hp : r z₀ ∈ P
    · have he := hcompat t.1 t.1.property t.2 t.2.property (r z₀) hp
        (by simp [r, z₀, mul_assoc])
      filter_upwards [(hx.tendsto z₀).eventually (local_on_subtype hv t.1),
        (hy.tendsto z₀).eventually (local_on_subtype hv t.2),
        (hr.tendsto z₀).eventually (character_local hmul hχ hp)] with z hx' hy' hz
      intro h
      rw [hx', hy', hz h]
      exact he
    · have ho : r z₀ ∈ (P : Set G)ᶜ := hp
      filter_upwards [(hr.tendsto z₀).eventually (hP.isOpen_compl.eventually_mem ho)] with z hz
      exact fun h => (hz h).elim
  exact (uniform_near_one good hgood).mono fun _ hj x hx' y hy' =>
    hj (⟨x, hx'⟩, ⟨y, hy'⟩)

end TJ.Ext
