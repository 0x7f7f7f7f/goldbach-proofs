import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Detect
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Casimir

noncomputable section
open scoped Classical
namespace UPEC
namespace FixedLift

variable {k H V Z : Type} [Field k] [Group H] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]

private theorem trivial_zero [FiniteDimensional k V] (X : Tangent k H) (v : V) :
    X.act (Representation.trivial k H V) v = 0 := by
  let τ := Representation.trivial k H k
  have he : X.act τ 1 = X.act τ 1 + X.act τ 1 := by
    simpa only [LinearMap.mul_apply', one_mul, mul_one] using
      X.leib τ τ τ (LinearMap.mul k k) (fun _ _ _ => rfl) 1 1
  have h : X.act τ 1 = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  simpa only [LinearMap.toSpanSingleton_apply, one_smul, h, zero_smul] using
    X.nat τ (Representation.trivial k H V) (LinearMap.toSpanSingleton k V v)
      (fun _ _ => rfl) 1

variable [CharZero k]

private theorem average (σ : Representation k H V) (hf : (Set.range σ).Finite)
    (q : V →ₗ[k] Z) (hq : ∀ g x, q (σ g x) = q x) (v : V) :
    ∃ y : V, q y = q v ∧ ∀ g, σ g y = y := by
  let s := hf.toFinset
  have hs (g : H) (A : Module.End k V) (hA : A ∈ s) : σ g * A ∈ s := by
    obtain ⟨h, rfl⟩ := hf.mem_toFinset.mp hA
    exact hf.mem_toFinset.mpr ⟨g * h, map_mul σ g h⟩
  have hs₀ : (s.card : k) ≠ 0 := Nat.cast_ne_zero.mpr <|
    Finset.card_ne_zero.mpr ⟨σ 1, hf.mem_toFinset.mpr ⟨1, rfl⟩⟩
  refine ⟨(s.card : k)⁻¹ • ∑ A ∈ s, A v, ?_, ?_⟩
  · have he : ∑ A ∈ s, q (A v) = ∑ _A ∈ s, q v := by
      apply Finset.sum_congr rfl
      intro A hA
      obtain ⟨g, rfl⟩ := hf.mem_toFinset.mp hA
      exact hq g v
    rw [map_smul, map_sum, he, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k,
      inv_smul_smul₀ hs₀]
  · intro g
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_bij' (fun A _ => σ g * A) (fun A _ => σ g⁻¹ * A)
      (hs g) (hs g⁻¹) ?_ ?_ (fun _ _ => rfl)
    · intro A _
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    · intro A _
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

private theorem minimal_zero [FiniteDimensional k V] [FiniteDimensional k Z]
    (σ : Representation k H V)
    (hn : ∀ A ∈ tangSpace σ, (∀ B ∈ tangSpace σ, LinearMap.trace k V (A * B) = 0) → A = 0)
    (q : V →ₗ[k] Z) (hq : ∀ g x, q (σ g x) = q x) (v : V)
    (hm : ∀ P : Submodule k V, (∀ g, P ≤ P.comap (σ g)) →
      (∃ x ∈ P, q x = q v) → P = ⊤) : ∀ X : Tangent k H, X.act σ = 0 := by
  suffices ht : tangSpace σ = ⊥ by
    intro X
    have hy : X.act σ ∈ tangSpace σ := mem_tangSpace.mpr ⟨X, rfl⟩
    rwa [ht, Submodule.mem_bot] at hy
  by_contra hL
  obtain ⟨T, hc, ht, hp⟩ := exists_casimir σ (tangSpace σ) hL
    (fun g _ ha => tangSpace_conj σ g ha) hn
  have hzero (x : V) : q (T x) = 0 := by
    apply LinearMap.mem_ker.mp
    refine hp (LinearMap.ker q) ?_ x
    intro A ha y
    obtain ⟨X, rfl⟩ := mem_tangSpace.mp ha
    rw [LinearMap.mem_ker, ← X.nat σ (Representation.trivial k H Z) q hq y]
    exact trivial_zero X (q y)
  obtain ⟨n, hfit, hn⟩ := (LinearMap.eventually_isCompl_ker_pow_range_pow T |>.and
    (Filter.eventually_ge_atTop 1)).exists
  have hk : (T ^ n).ker = ⊤ := by
    apply hm
    · intro g x hx
      have hcomm : Commute T (σ g) := hc g
      change (T ^ n) (σ g x) = 0
      rw [← mul_apply_eq_comp, (hcomm.pow_left n).eq, mul_apply_eq_comp,
        LinearMap.mem_ker.mp hx, map_zero]
    · have hv : v ∈ (T ^ n).ker ⊔ (T ^ n).range := by rw [hfit.sup_eq_top]; trivial
      obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hv
      refine ⟨x, hx, ?_⟩
      obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [← he, map_add, pow_succ', mul_apply_eq_comp, hzero, add_zero]
  exact ht (LinearMap.isNilpotent_trace_of_isNilpotent
    (show IsNilpotent T from ⟨n, LinearMap.ker_eq_top.mp hk⟩)).eq_zero

end FixedLift

theorem fixed_lift {k H V : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k H V)
    (hn : ∀ (E : Submodule k V) (he : ∀ g, E ≤ E.comap (ρ g)),
      let L := tangSpace (ρ.subrepresentation E he)
      ∀ A ∈ L, (∀ B ∈ L, LinearMap.trace k E (A * B) = 0) → A = 0)
    (W : Submodule k V) (hw : ∀ g x, x ∈ W → ρ g x ∈ W) (v : V)
    (hv : ∀ g, ρ g v - v ∈ W) :
    ∃ y : V, y - v ∈ W ∧ ∀ g, ρ g y = y := by
  let S := W ⊔ Submodule.span k {v}
  have hvS : v ∈ S := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))
  have hS (g : H) : S ≤ S.comap (ρ g) := by
    refine sup_le (fun x hx => Submodule.mem_sup_left (hw g x hx)) (Submodule.span_le.mpr ?_)
    intro z hz
    have hz' : z = v := hz
    subst z
    exact Submodule.mem_sup.mpr ⟨ρ g v - v, hv g, v, Submodule.subset_span
      (Set.mem_singleton v), sub_add_cancel _ _⟩
  have hQ (g : H) (x : V) (hx : x ∈ S) : W.mkQ (ρ g x) = W.mkQ x := by
    obtain ⟨w, hw', u, hu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    apply (Submodule.Quotient.eq W).mpr
    rw [map_add, map_smul, add_sub_add_comm, ← smul_sub]
    exact W.add_mem (W.sub_mem (hw g w hw') hw') (W.smul_mem c (hv g))
  let P : Submodule k V → Prop := fun E =>
    (∀ g, E ≤ E.comap (ρ g)) ∧ ∃ x ∈ E, W.mkQ x = W.mkQ v
  obtain ⟨E, hES, hmin⟩ := exists_minimal_le_of_wellFoundedLT P S ⟨hS, v, hvS, rfl⟩
  obtain ⟨he, x, hx, hqx⟩ := hmin.1
  let σ := ρ.subrepresentation E he
  let q := W.mkQ.comp E.subtype
  have hq (g : H) (y : E) : q (σ g y) = q y := hQ g y (hES y.property)
  have hzero : ∀ X : Tangent k H, X.act σ = 0 := by
    apply FixedLift.minimal_zero σ (hn E he) q hq ⟨x, hx⟩
    intro F hF hf
    have hp : P (F.map E.subtype) := by
      constructor
      · intro g y hy
        obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
        exact Submodule.mem_map.mpr ⟨σ g z, hF g hz, rfl⟩
      · obtain ⟨z, hz, hzq⟩ := hf
        exact ⟨z, Submodule.mem_map.mpr ⟨z, hz, rfl⟩, hzq.trans hqx⟩
    have hE := hmin.le_of_le hp (E.map_subtype_le F)
    rw [← Submodule.comap_map_eq_of_injective E.subtype_injective F]
    exact Submodule.comap_subtype_eq_top.mpr hE
  obtain ⟨y, hy, hyfix⟩ := FixedLift.average σ (finite_of_tangent_zero σ hzero) q hq ⟨x, hx⟩
  exact ⟨y, (Submodule.Quotient.eq W).mp (hy.trans hqx),
    fun g => congrArg E.subtype (hyfix g)⟩

end UPEC
