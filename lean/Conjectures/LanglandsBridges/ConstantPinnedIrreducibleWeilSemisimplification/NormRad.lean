import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormEngel
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.TraceTest

noncomputable section
namespace PW

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {L U P : Submodule k (Module.End k V)} {ρ : Representation k G V} {Y : Subgroup G}

theorem trace_bracket (x y z : Module.End k V) :
    LinearMap.trace k V ((x * y - y * x) * z) = LinearMap.trace k V (x * (y * z - z * y)) :=
  LinearMap.trace_lie_mul_eq x y z

theorem orth_lie (h : LieClosed P) : LieClosed (orth P P) := by
  intro x y hx hy
  refine ⟨h hx.1 hy.1, ?_⟩
  intro z hz
  rw [trace_bracket]
  exact hx.2 _ (h hy.1 hz)

theorem stable_orth (hl : Stable ρ Y L) (hu : Stable ρ Y U) : Stable ρ Y (orth L U) := by
  intro g hg x hx
  refine ⟨hl g hg x hx.1, ?_⟩
  intro u h
  have hm := hx.2 _ (hu g⁻¹ (Y.inv_mem hg) u h)
  rw [inv_inv] at hm
  rw [mul_assoc, mul_assoc, LinearMap.trace_mul_comm k (ρ g)]
  simpa only [mul_assoc] using hm

theorem orth_nrm_lie_mem (hl : LieClosed L) {x y : Module.End k V}
    (hx : x ∈ orth L U) (hy : y ∈ nrm L U) : x * y - y * x ∈ orth L U := by
  refine ⟨hl hx.1 hy.1, ?_⟩
  intro u h
  rw [trace_bracket]
  exact hx.2 _ (hy.2 u h)

variable [FiniteDimensional k V]

-- If the radical of the normalizer is exactly U, the Engel flag for the
-- adjoint representation forces the normalizer to be all of U's orthogonal.
theorem nrm_eq_orth (hl : LieClosed L) (hle : U ≤ L) (hu : LieClosed U) (hn : NilSpace U)
    (hr : orth (nrm L U) (nrm L U) ≤ U) : nrm L U = orth L U := by
  refine le_antisymm (nrm_le_orth L hu hn) ?_
  obtain ⟨F, m, h0, hm, step⟩ := nil_ad_flag hu hn
  have lift (i : ℕ) (x : Module.End k V) (hx : x ∈ orth L U) (hf : x ∈ F i) :
      x ∈ nrm L U := by
    induction i generalizing x with
    | zero =>
      rw [h0, Submodule.mem_bot] at hf
      rw [hf]
      exact Submodule.zero_mem _
    | succ i ih =>
      refine ⟨hx.1, ?_⟩
      intro u ha
      have hb := (step i x).mp hf u ha
      have hc : x * u - u * x ∈ F i := by
        simpa only [neg_sub] using (F i).neg_mem hb
      refine hr ⟨ih _ (orth_nrm_lie_mem hl hx (le_nrm hle hu ha)) hc, ?_⟩
      intro y hy
      rw [trace_bracket]
      exact hx.2 _ (by simpa only [neg_sub] using U.neg_mem (hy.2 u ha))
  exact fun x hx => lift m x hx (by rw [hm]; exact Submodule.mem_top)

variable [CharZero k] [IsAlgClosed k]

-- A rational replica acts by scalars on generalized weight spaces. Restrict
-- to the invariant subspace first, then map its weight spaces into V.
theorem replica_preserves (X : UPEC.Tangent k G) (π : Representation k G V)
    (W : Submodule k V) (hW : ∀ v ∈ W, X.act π v ∈ W) (f : k →ₗ[ℚ] ℚ) :
    ∀ v ∈ W, (X.replica f).act π v ∈ W := by
  let T : Module.End k W := (X.act π).restrict (fun v hv => hW v hv)
  have he : (X.act π).comp W.subtype = W.subtype.comp T := rfl
  have hs (v : W) : (X.replica f).act π (W.subtype v) ∈ W := by
    refine Submodule.iSup_induction T.maxGenEigenspace
      (motive := fun v => (X.replica f).act π (W.subtype v) ∈ W) (x := v)
      (by rw [T.iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top) ?_ ?_ ?_
    · intro a u hu
      have h := Module.End.mapsTo_genEigenspace_of_comp W.subtype he a ⊤ hu
      rw [X.replica_apply f π h]
      exact W.smul_mem _ u.property
    · simp
    · intro u w h₁ h₂
      rw [map_add, map_add]
      exact W.add_mem h₁ h₂
  exact fun v hv => hs ⟨v,hv⟩

theorem replica_nrm (X : UPEC.Tangent k G) (π : Representation k G V)
    (hx : X.act π ∈ nrm (UPEC.tangSpace π) U) (f : k →ₗ[ℚ] ℚ) :
    (X.replica f).act π ∈ nrm (UPEC.tangSpace π) U := by
  refine ⟨⟨X.replica f, rfl⟩, ?_⟩
  intro u hu
  rw [← tangent_ad]
  apply replica_preserves X (π.linHom π) U _ f u hu
  intro v hv
  rw [tangent_ad]
  exact hx.2 v hv

theorem nrm_rad_nil (π : Representation k G V) (U : Submodule k (Module.End k V)) :
    NilSpace (orth (nrm (UPEC.tangSpace π) U) (nrm (UPEC.tangSpace π) U)) := by
  intro x hx
  obtain ⟨X, rfl⟩ := UPEC.mem_tangSpace.mp hx.1.1
  exact X.nilpotent_of_trace_replica π (fun f => hx.2 _ (replica_nrm X π hx.1 f))

end PW
