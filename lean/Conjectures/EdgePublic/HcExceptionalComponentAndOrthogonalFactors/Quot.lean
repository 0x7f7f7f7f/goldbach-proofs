import Mathlib

namespace ExFactor

theorem points {B Z K : Type} [CommRing B] [CommRing Z] [Field K] [Algebra K Z]
    (res : B →+* Z) (I : Ideal B) (T : Type) [CommRing T] [Algebra K T] :
    let J := Ideal.map res I
    ∃ e : ((Z ⧸ J) →ₐ[K] T) ≃ {u : Z →ₐ[K] T // ∀ x ∈ I, u (res x) = 0},
      ∀ a t, (e a).val t = a (Ideal.Quotient.mk J t) := by
  let J := Ideal.map res I
  let P := {u : Z →ₐ[K] T // ∀ x ∈ I, u (res x) = 0}
  let fw : ((Z ⧸ J) →ₐ[K] T) → P := fun a =>
    ⟨a.comp (Ideal.Quotient.mkₐ K J), by
      intro x hx
      change a (Ideal.Quotient.mk J (res x)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem res hx), map_zero]⟩
  have hk (u : P) : J ≤ RingHom.ker u.val.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact u.property x hx
  let bw : P → ((Z ⧸ J) →ₐ[K] T) :=
    fun u => Ideal.Quotient.liftₐ J u.val (fun x hx => (hk u) hx)
  exact ⟨⟨fw, bw, fun _ => Ideal.Quotient.algHom_ext K rfl, fun _ => Subtype.ext rfl⟩,
    fun _ _ => rfl⟩

theorem kernelCenter {G : Type} [Group G] (H J : Subgroup G) (f : H × J →* G)
    (hf : ∀ x, f x = x.1.val * x.2.val)
    (hk : ∀ x ∈ f.ker, x.1.val = x.2.val⁻¹ ∧ x.1.val ∈ H ⊓ J ∧
      ∀ h : H, x.1 * h = h * x.1) :
    ∃ e : f.ker ≃ {z : Subgroup.center H // z.val.val ∈ J},
      ∀ x, (e x).val.val.val = x.val.1.val := by
  let fw : f.ker → {z : Subgroup.center H // z.val.val ∈ J} := fun x =>
    ⟨⟨x.val.1, Subgroup.mem_center_iff.mpr (fun h => ((hk _ x.property).2.2 h).symm)⟩,
      (hk _ x.property).2.1.2⟩
  let bw : {z : Subgroup.center H // z.val.val ∈ J} → f.ker := fun z =>
    ⟨(z.val.val, ⟨z.val.val.val⁻¹, J.inv_mem z.property⟩), by
      rw [MonoidHom.mem_ker, hf]
      exact mul_inv_cancel _⟩
  have hl : Function.LeftInverse bw fw := by
    intro x
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext ?_)
    change x.val.1.val⁻¹ = x.val.2.val
    rw [(hk _ x.property).1, inv_inv]
  exact ⟨⟨fw, bw, hl, fun _ => rfl⟩, fun _ => rfl⟩
end ExFactor
