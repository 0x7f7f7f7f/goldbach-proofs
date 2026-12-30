import Mathlib.Topology.Connected.Basic
import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Group.Equiv.Basic

theorem Conjectures.LanglandsBridges.DanusTransportComponentExhaustion : (by
  classical
  exact
    ∀ (J C : Type) [Group J] [Group C] [Finite C] [TopologicalSpace J]
      (p : J →* C) (F : J ≃* J) (D : C ≃* C),
      Function.Surjective p → (∀ x, p (F x) = D (p x)) →
      (∀ c, D c = c → c = 1) →
      (∀ c, IsPreconnected {x | p x = c}) →
      IsClopen (Set.range fun x => x * (F x)⁻¹) →
      Function.Surjective (fun x => x * (F x)⁻¹)) := by
  classical
  intro J C _ _ _ _ p F D hpsurj hcomm hDfix hconn hclopen y
  let gC : C → C := fun c => c * (D c)⁻¹
  have hgC_inj : Function.Injective gC := by
    intro c1 c2 heq
    dsimp only [gC] at heq
    have h1 : c2⁻¹ * c1 = (D c2)⁻¹ * D c1 := by
      have h := congrArg (fun z => c2⁻¹ * z * D c1) heq
      simpa [mul_assoc] using h
    have hfix : D (c2⁻¹ * c1) = c2⁻¹ * c1 := by
      rw [map_mul, map_inv, ← h1]
    have hone : c2⁻¹ * c1 = 1 := hDfix _ hfix
    have h2 := congrArg (c2 * ·) hone
    simpa using h2
  have hgC_surj : Function.Surjective gC := Finite.surjective_of_injective hgC_inj
  obtain ⟨c, hc⟩ := hgC_surj (p y)
  obtain ⟨x, hx⟩ := hpsurj c
  let R : Set J := Set.range (fun z => z * (F z)⁻¹)
  let S : Set J := {z | p z = p y}
  have hxS : x * (F x)⁻¹ ∈ S := by
    show p (x * (F x)⁻¹) = p y
    rw [map_mul, map_inv, hcomm x, hx]
    exact hc
  have hyS : y ∈ S := rfl
  have hSR : (S ∩ R).Nonempty := ⟨x * (F x)⁻¹, hxS, ⟨x, rfl⟩⟩
  by_contra hyR
  have hSRc : (S ∩ Rᶜ).Nonempty := ⟨y, hyS, hyR⟩
  have hsub : S ⊆ R ∪ Rᶜ := fun z _ => em (z ∈ R)
  have hinter := hconn (p y) R Rᶜ hclopen.2 hclopen.1.isOpen_compl hsub hSR hSRc
  obtain ⟨z, _, hzR, hzRc⟩ := hinter
  exact hzRc hzR
