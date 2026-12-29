import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWReduction
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Detect
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.TraceTest

noncomputable section
namespace PW

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
  [FiniteDimensional k V]

-- Left multiplication on endomorphisms, with an extra trivial summand,
-- linearizes the affine relations imposed by unipotence.
private theorem tangent_trace (π : Representation k G V)
    (X : UPEC.Tangent k G) (T : Module.End k V) (c : k)
    (ht : ∀ g, LinearMap.trace k V (π g * T) = c * LinearMap.trace k V 1) (g : G) :
    LinearMap.trace k V (π g * (X.act π * T)) = 0 := by
  let τ := Representation.trivial k G k
  let σ := ((Representation.trivial k G V).linHom π).prod τ
  let D : Submodule k (Module.End k V × k) :=
    UPEC.closedSubspace k
      {z | ∀ h, LinearMap.trace k V (π h * z.1) = z.2 * LinearMap.trace k V 1}
      (by intro h; simp)
      (by
        rintro ⟨s, a⟩ ⟨t, b⟩ h₁ h₂ u
        rw [Prod.fst_add, Prod.snd_add, mul_add, map_add, h₁ u, h₂ u, add_mul])
      (by
        rintro a ⟨s, b⟩ hs u
        rw [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, map_smul, hs u, smul_mul_assoc])
  have hd (u : G) (z : Module.End k V × k) (hz : z ∈ D) : σ u z ∈ D := by
    intro h
    change LinearMap.trace k V (π h * (π u * z.1)) = z.2 * LinearMap.trace k V 1
    rw [← mul_assoc, ← map_mul]
    exact hz _
  have h := X.stable σ D hd (v := (T,c)) ht
  have hf : (X.act σ (T, c)).1 = X.act π * T := by
    apply LinearMap.ext
    intro v
    let e : Module.End k V × k →ₗ[k] V :=
      { toFun := fun z => z.1 v, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    exact (X.nat σ π e (fun _ _ => rfl) (T,c)).symm
  have hs : (X.act σ (T,c)).2 = 0 := by
    -- Scalar case of the trivial representation argument in UPEC.FixedLift.
    have e : X.act τ 1 = X.act τ 1 + X.act τ 1 := by
      simpa only [LinearMap.mul_apply', one_mul, mul_one] using
        X.leib τ τ τ (LinearMap.mul k k) (fun _ _ _ => rfl) 1 1
    have he : X.act τ 1 = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    have hs := X.nat σ τ (LinearMap.snd k (Module.End k V) k) (fun _ _ => rfl) (T,c)
    change X.act τ c = (X.act σ (T,c)).2 at hs
    rw [← hs, ← mul_one c, ← smul_eq_mul, map_smul, he, smul_zero]
  have h' := h g
  rw [hf, hs, zero_mul] at h'
  exact h'

theorem tangent_unipotent [CharZero k] [IsAlgClosed k] (π : Representation k G V)
    (hu : ∀ g, IsNilpotent (π g - 1)) : NilSpace (UPEC.tangSpace π) := by
  rintro _ ⟨X, rfl⟩
  have ht (g : G) : LinearMap.trace k V (π g * 1) = 1 * LinearMap.trace k V 1 := by
    have h := (LinearMap.isNilpotent_trace_of_isNilpotent (hu g)).eq_zero
    rwa [mul_one, one_mul, ← sub_eq_zero, ← map_sub]
  apply X.nilpotent_of_trace_replica π
  intro f
  have h (g : G) := tangent_trace π (X.replica f) 1 1 ht g
  simp only [mul_one] at h
  have he := tangent_trace π X ((X.replica f).act π) 0
    (by intro g; rw [h, zero_mul]) 1
  rwa [map_one, one_mul] at he

variable [CharZero k] {n : ℕ}

theorem tangent_nonzero (A : G →* UPEC.Mat k n) (H : Subgroup G) (hi : Function.Injective A)
    (hne : H ≠ ⊥) (hu : ∀ g ∈ H, (A g - 1) ^ n = 0) :
    tangent (UPEC.matRep A) H ≠ ⊥ := by
  let π := (UPEC.matRep A).comp H.subtype
  intro hz
  have hf := UPEC.finite_of_tangent_zero π (fun X =>
    (Submodule.eq_bot_iff _).mp hz _ ⟨X, rfl⟩)
  have hip : Function.Injective π := by
    intro a b he
    exact Subtype.ext (hi (Matrix.toLin'.injective he))
  have : Finite (Set.range π) := hf
  have : Finite H := Finite.of_injective (Set.rangeFactorization π)
    (fun _ _ h => hip (congrArg Subtype.val h))
  apply hne
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨m, hm, hp⟩ := (isOfFinOrder_of_finite (⟨g,hg⟩ : H)).exists_pow_eq_one
  have gp : g ^ m = 1 := congrArg (fun x : H => (x : G)) hp
  exact hi ((unipotent_torsion (A g) m hm (by rw [← map_pow, gp, map_one]) n (hu g hg)).trans
    (map_one A).symm)

theorem tangent_nil [IsAlgClosed k] (A : G →* UPEC.Mat k n) (H : Subgroup G)
    (hu : ∀ g ∈ H, (A g - 1) ^ n = 0) : NilSpace (tangent (UPEC.matRep A) H) := by
  apply tangent_unipotent
  intro g
  have h : IsNilpotent (A g.val - 1) := ⟨n, hu _ g.property⟩
  have e := h.map (Matrix.toLinAlgEquiv' (R := k) (n := Fin n))
  rw [map_sub, map_one] at e
  exact e

end PW
