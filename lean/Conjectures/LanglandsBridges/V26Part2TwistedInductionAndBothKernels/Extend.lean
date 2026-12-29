import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ExtendTube

/-! Extension of compatible data over compact sets by one common open subgroup. -/
namespace TJ.Ext

open Filter Topology

variable {G X : Type} [Group G]

private theorem glue (P J : Subgroup G) (χ : G → ℂ) (C : Set X) (f : X → G) (v : X → ℂ)
    (h1 : χ 1 = 1)
    (hmul : ∀ p ∈ P, ∀ q ∈ P, χ (p*q) = χ p * χ q)
    (hgood : ∀ j ∈ J, ∀ x ∈ C, ∀ y ∈ C, f x * j * (f y)⁻¹ ∈ P →
      v x = χ (f x * j * (f y)⁻¹) * v y) :
    ∃ u : G → ℂ, (∀ p ∈ P, ∀ a, u (p*a) = χ p * u a) ∧
      (∀ j ∈ J, ∀ a, u (a*j) = u a) ∧
      (∀ a, u a ≠ 0 → ∃ p ∈ P, ∃ x ∈ C, ∃ j ∈ J, a = p*f x*j) ∧
      ∀ x ∈ C, u (f x) = v x := by
  classical
  let onPatch := fun a => ∃ p ∈ P, ∃ x ∈ C, ∃ j ∈ J, a = p*f x*j
  have consistent (p : G) (hp : p ∈ P) (x : X) (hx : x ∈ C) (j : G) (hj : j ∈ J)
      (q : G) (hq : q ∈ P) (y : X) (hy : y ∈ C) (k : G) (hk : k ∈ J)
      (e : p*f x*j = q*f y*k) : χ p * v x = χ q * v y := by
    have eq : f x * (j*k⁻¹) * (f y)⁻¹ = p⁻¹*q := by
      calc
        _ = p⁻¹ * (p*f x*j) * k⁻¹ * (f y)⁻¹ := by group
        _ = _ := by rw [e]; group
    have ht := hgood _ (J.mul_mem hj (J.inv_mem hk)) x hx y hy
    rw [eq] at ht
    have hm := P.mul_mem (P.inv_mem hp) hq
    rw [ht hm, ← mul_assoc, ← hmul _ hp _ hm, mul_inv_cancel_left]
  have point (a : G) : ∃ c : ℂ,
      (∀ p ∈ P, ∀ x ∈ C, ∀ j ∈ J, a = p*f x*j → c = χ p * v x) ∧
      (c ≠ 0 → onPatch a) := by
    by_cases ha : onPatch a
    · obtain ⟨p, hp, x, hx, j, hj, rfl⟩ := ha
      exact ⟨χ p * v x, consistent p hp x hx j hj, fun _ => ⟨p,hp,x,hx,j,hj,rfl⟩⟩
    · exact ⟨0, fun p hp x hx j hj e => (ha ⟨p,hp,x,hx,j,hj,e⟩).elim,
        fun h => (h rfl).elim⟩
  choose u hu using point
  have he (p : G) (hp : p ∈ P) (x : X) (hx : x ∈ C) (j : G) (hj : j ∈ J) :
      u (p*f x*j) = χ p * v x := (hu _).1 p hp x hx j hj rfl
  have trans (p : G) (hp : p ∈ P) (j : G) (hj : j ∈ J) (a : G) :
      u (p*a*j) = χ p * u a := by
    by_cases ha : onPatch a
    · obtain ⟨q, hq, x, hx, k, hk, rfl⟩ := ha
      rw [show p * (q*f x*k) * j = (p*q)*f x*(k*j) by group,
        he _ (P.mul_mem hp hq) _ hx _ (J.mul_mem hk hj), he _ hq _ hx _ hk,
        hmul _ hp _ hq, mul_assoc]
    · have hz : u a = 0 := by_contra fun hn => ha ((hu a).2 hn)
      rw [hz, mul_zero]
      by_contra hn
      obtain ⟨q, hq, x, hx, k, hk, h⟩ := (hu _).2 hn
      apply ha
      refine ⟨p⁻¹*q, P.mul_mem (P.inv_mem hp) hq, x, hx, k*j⁻¹, J.mul_mem hk (J.inv_mem hj), ?_⟩
      calc
        a = p⁻¹ * (p*a*j) * j⁻¹ := by group
        _ = _ := by rw [h]; group
  refine ⟨u, ?_, ?_, fun a => (hu a).2, ?_⟩
  · intro p hp a
    simpa only [mul_one] using trans p hp 1 J.one_mem a
  · intro j hj a
    simpa only [one_mul, h1] using trans 1 P.one_mem j hj a
  · intro x hx
    simpa only [one_mul, mul_one, h1] using he 1 P.one_mem x hx 1 J.one_mem

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]

/-- Extend the compact data to a smooth, left-equivariant function whose
nonzero set lies in one right thickening of the given left translates. -/
theorem extend (P : Subgroup G) (χ : G → ℂ) (C : Set X) (f : X → G) (v : X → ℂ) (Z : Set G)
    (hb : ∀ U ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧
      IsCompact (J : Set G) ∧ (J : Set G) ⊆ U)
    (hP : IsClosed (P : Set G))
    (hmul : ∀ p ∈ P, ∀ q ∈ P, χ (p*q) = χ p * χ q)
    (hχ : ∀ᶠ p in 𝓝 (1 : G), p ∈ P → χ p = 1)
    (hC : IsCompact C) (hf : ContinuousOn f C)
    (hv : ∀ x ∈ C, ∀ᶠ y in 𝓝[C] x, v y = v x)
    (hcompat : ∀ x ∈ C, ∀ y ∈ C, ∀ p ∈ P, f x = p*f y → v x = χ p * v y)
    (hZ : IsClosed Z) (hst : ∀ p ∈ P, ∀ a ∈ Z, p*a ∈ Z) (hdis : ∀ x ∈ C, f x ∉ Z) :
    ∃ u : G → ℂ, (∀ p ∈ P, ∀ a, u (p*a) = χ p * u a) ∧
      (∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧
        (∀ j ∈ J, ∀ a, u (a*j) = u a) ∧
        ∀ a, u a ≠ 0 → ∃ p ∈ P, ∃ x ∈ C, ∃ j ∈ J, a = p*f x*j) ∧
      (∀ x ∈ C, u (f x) = v x) ∧ ∀ a ∈ Z, u a = 0 := by
  have hgood := uniform_compatible hP hmul hχ hC hf hv hcompat
  have hsep := uniform_separation hC hf hZ hdis
  obtain ⟨J, ho, hk, hs⟩ := hb _ (hgood.and hsep)
  have h1 : χ 1 = 1 := hχ.self_of_nhds P.one_mem
  obtain ⟨u, hleft, hright, hsupport, hu⟩ := glue P J χ C f v h1 hmul
    (fun _ hj => (hs hj).1)
  refine ⟨u, hleft, ⟨J, ho, hk, hright, hsupport⟩, hu, ?_⟩
  intro a ha
  by_contra hn
  obtain ⟨p, hp, x, hx, j, hj, rfl⟩ := hsupport a hn
  apply (hs hj).2 x hx
  simpa only [mul_assoc, inv_mul_cancel_left] using hst _ (P.inv_mem hp) _ ha

end TJ.Ext
