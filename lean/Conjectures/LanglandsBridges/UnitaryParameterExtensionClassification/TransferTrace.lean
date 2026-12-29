import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.NilSub
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.TraceTest

noncomputable section
open scoped Classical
namespace UPEC

variable {k H V E : Type} [Field k] [Group H] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup E] [Module k E] [FiniteDimensional k E]

omit [FiniteDimensional k V] in
private theorem trace_conj_swap (ρ : Representation k H V) (g : H) (A B : Module.End k V) :
    LinearMap.trace k V (ρ g * A * ρ g⁻¹ * B) =
      LinearMap.trace k V (A * (ρ g⁻¹ * B * ρ (g⁻¹)⁻¹)) := by
  rw [inv_inv, mul_assoc, mul_assoc, LinearMap.trace_mul_comm k (ρ g)]
  simp only [mul_assoc]

-- The kernel of the second action and its trace-orthogonal complement
-- are considered inside the tangent image of the first representation.
private def vanishingSpace (ρ : Representation k H V) (σ : Representation k H E) :
    Submodule k (Module.End k V) := by
  refine closedSubspace k {A | ∃ X : Tangent k H, X.act ρ = A ∧ X.act σ = 0} ?_ ?_ ?_
  · exact ⟨Tangent.zero, rfl, rfl⟩
  · rintro _ _ ⟨X, rfl, hx⟩ ⟨Y, rfl, hy⟩
    refine ⟨X.add Y, rfl, ?_⟩
    change X.act σ + Y.act σ = 0
    rw [hx, hy, add_zero]
  · rintro a _ ⟨X, rfl, hx⟩
    refine ⟨Tangent.smul a X, rfl, ?_⟩
    change a • X.act σ = 0
    rw [hx, smul_zero]

private def orthRad (ρ : Representation k H V) (σ : Representation k H E) :
    Submodule k (Module.End k V) := by
  refine closedSubspace k {A | ∃ X : Tangent k H, X.act ρ = A ∧
    (∀ Y : Tangent k H, LinearMap.trace k E (X.act σ * Y.act σ) = 0) ∧
    (∀ Y : Tangent k H, Y.act σ = 0 → LinearMap.trace k V (A * Y.act ρ) = 0)} ?_ ?_ ?_
  · refine ⟨Tangent.zero, rfl, ?_, ?_⟩
    · intro Y
      change LinearMap.trace k E (0 * Y.act σ) = 0
      simp
    · intros; simp
  · rintro _ _ ⟨X, rfl, hx, hx'⟩ ⟨Y, rfl, hy, hy'⟩
    refine ⟨X.add Y, rfl, ?_, ?_⟩
    · intro Z
      change LinearMap.trace k E ((X.act σ + Y.act σ) * Z.act σ) = 0
      rw [add_mul, map_add, hx, hy, add_zero]
    · intro Z hz
      rw [add_mul, map_add, hx' Z hz, hy' Z hz, add_zero]
  · rintro a _ ⟨X, rfl, hx, hx'⟩
    refine ⟨Tangent.smul a X, rfl, ?_, ?_⟩
    · intro Z
      change LinearMap.trace k E ((a • X.act σ) * Z.act σ) = 0
      rw [smul_mul_assoc, map_smul, hx, smul_zero]
    · intro Z hz
      rw [smul_mul_assoc, map_smul, hx' Z hz, smul_zero]

private theorem orthRad_conj (ρ : Representation k H V) (σ : Representation k H E)
    (g : H) (A : Module.End k V) (ha : A ∈ orthRad ρ σ) :
    ρ g * A * ρ g⁻¹ ∈ orthRad ρ σ := by
  obtain ⟨X, rfl, hx, hx'⟩ := ha
  refine ⟨X.conj g, rfl, ?_, ?_⟩
  · intro Y
    change LinearMap.trace k E (σ g * X.act σ * σ g⁻¹ * Y.act σ) = 0
    rw [trace_conj_swap]
    exact hx (Y.conj g⁻¹)
  · intro Y hy
    rw [trace_conj_swap]
    apply hx' (Y.conj g⁻¹)
    change σ g⁻¹ * Y.act σ * σ (g⁻¹)⁻¹ = 0
    rw [hy, mul_zero, zero_mul]

-- Each element of this subspace is nilpotent. First test in E,
-- then lift each spectral projection back to the kernel.
private theorem orthRad_nil [CharZero k] [IsAlgClosed k]
    (ρ : Representation k H V) (σ : Representation k H E)
    (A : Module.End k V) (ha : A ∈ orthRad ρ σ) : IsNilpotent A := by
  obtain ⟨X, rfl, hx, hx'⟩ := ha
  have hs : IsNilpotent (X.act σ) := X.nilpotent_of_trace_replica σ (fun f => hx (X.replica f))
  exact X.nilpotent_of_trace_replica ρ fun f =>
    hx' (X.replica f) (X.replica_zero_of_nilpotent σ hs f)

set_option maxHeartbeats 1200000 in
private theorem trace_project (K : Submodule k (Module.End k V))
    (hk : ∀ A ∈ K, (∀ B ∈ K, LinearMap.trace k V (A * B) = 0) → A = 0)
    (A : Module.End k V) :
    ∃ C ∈ K, ∀ B ∈ K, LinearMap.trace k V (A * B) = LinearMap.trace k V (C * B) := by
  let f : Module.End k V →ₗ[k] Module.Dual k K :=
    LinearMap.mk₂ k (fun (X : Module.End k V) (Y : K) => LinearMap.trace k V (X * (Y : Module.End k V)))
      (fun _ _ _ => by rw [add_mul, map_add])
      (fun _ _ _ => by rw [smul_mul_assoc, map_smul])
      (fun _ _ _ => by simp only [Submodule.coe_add, mul_add, map_add])
      (fun _ _ _ => by simp only [Submodule.coe_smul, mul_smul_comm, map_smul])
  have hi : Function.Injective (f.comp K.subtype) := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hk _ (K.sub_mem x.property y.property)
    intro B hb
    rw [sub_mul, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun h ⟨B,hb⟩
  have hs : Function.Surjective (f.comp K.subtype) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
    exact Subspace.dual_finrank_eq.symm
  obtain ⟨C, hC⟩ := hs (f A)
  exact ⟨C, C.property, fun B hb => LinearMap.congr_fun hC.symm ⟨B, hb⟩⟩

-- Nondegeneracy descends to every action on which the kernel acts trivially.
set_option maxHeartbeats 1000000 in
theorem transfer_trace [CharZero k] [IsAlgClosed k] {n : ℕ} (r : H →* Mat k n) (hr : Red r)
    (σ : Representation k H E)
    (hker : ∀ X : Tangent k H, X.act (matRep r) = 0 → X.act σ = 0) :
    ∀ A ∈ tangSpace σ,
      (∀ B ∈ tangSpace σ, LinearMap.trace k E (A * B) = 0) → A = 0 := by
  let ρ := matRep r
  let K := vanishingSpace ρ σ
  have hle : orthRad ρ σ ≤ tangSpace ρ := by
    rintro A ⟨X, h, -⟩
    exact ⟨X, h⟩
  have hzero := nilsub_zero r hr (orthRad ρ σ) hle (orthRad_conj ρ σ) (orthRad_nil ρ σ)
  have hk : ∀ A ∈ K, (∀ B ∈ K, LinearMap.trace k (Vec k n) (A * B) = 0) → A = 0 := by
    rintro _ ⟨X, rfl, hx⟩ ho
    have hm : X.act ρ ∈ orthRad ρ σ := by
      refine ⟨X, rfl, ?_, fun Y hy => ho _ ⟨Y, rfl, hy⟩⟩
      intro Y
      rw [hx, zero_mul, map_zero]
    rwa [hzero, Submodule.mem_bot] at hm
  rintro _ ⟨X, rfl⟩ hx
  obtain ⟨_, ⟨Y, rfl, hy⟩, ho⟩ := trace_project K hk (X.act ρ)
  let Z := X.add (Tangent.smul (-1 : k) Y)
  have hz (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (π : Representation k H W) : Z.act π = X.act π - Y.act π := by
    change X.act π + (-1 : k) • Y.act π = _
    rw [neg_one_smul, sub_eq_add_neg]
  have he : Z.act σ = X.act σ := by rw [hz, hy, sub_zero]
  have hm : Z.act ρ ∈ orthRad ρ σ := by
    refine ⟨Z, rfl, ?_, ?_⟩
    · intro U
      rw [he]
      exact hx _ ⟨U, rfl⟩
    · intro U hu
      rw [hz, sub_mul, map_sub, sub_eq_zero]
      exact ho _ ⟨U, rfl, hu⟩
  rw [hzero, Submodule.mem_bot] at hm
  exact he.symm.trans (hker Z hm)

theorem transfer_conjugation [CharZero k] [IsAlgClosed k] {n : ℕ}
    (r : H →* Mat k n) (hr : Red r) (E : Submodule k (Module.End k (Vec k n)))
    (he : ∀ g, E ≤ E.comap (((matRep r).linHom (matRep r)) g)) :
    let L : Submodule k (Module.End k E) :=
      tangSpace (k := k) (V := ↥E) (((matRep r).linHom (matRep r)).subrepresentation E he)
    ∀ A : Module.End k E, A ∈ L → (∀ B : Module.End k E, B ∈ L → LinearMap.trace k E (A * B) = 0) → A = 0 := by
  let ρ := matRep r
  let σ := ρ.linHom ρ
  refine transfer_trace (E := ↥E) r hr (σ.subrepresentation E he) ?_
  intro X hX
  have hρ : ∀ g A v, σ g A (ρ g v) = ρ g (A v) := by
    intro g A v
    change ρ g (A (ρ g⁻¹ (ρ g v))) = _
    rw [← mul_apply_eq_comp (ρ g⁻¹) (ρ g), ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hσ : X.act σ = 0 := by
    apply LinearMap.ext
    intro A
    apply LinearMap.ext
    intro v
    have hx := X.leib σ ρ ρ LinearMap.id hρ A v
    change X.act ρ (A v) = X.act σ A v + A (X.act ρ v) at hx
    change X.act ρ = 0 at hX
    rw [hX, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero] at hx
    exact hx.symm
  apply LinearMap.ext
  intro A
  apply E.subtype_injective
  rw [← X.nat (σ.subrepresentation E he) σ E.subtype (fun _ _ => rfl) A, hσ]
  simp

end UPEC
