import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace NilOrb

private theorem nil_closed (F : Type) [NontriviallyNormedField F] (a : ℕ) :
    IsClosed {X : Matrix (Fin a) (Fin a) F | IsNilpotent X} := by
  have he : ∀ X : Matrix (Fin a) (Fin a) F, IsNilpotent X ↔ X ^ a = 0 := by
    intro X
    refine ⟨fun hx => ?_, fun h => ⟨a, h⟩⟩
    have hp := sub_eq_zero.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hx).eq_zero
    have hc := Matrix.aeval_self_charpoly X
    rw [hp, Fintype.card_fin, map_pow, Polynomial.aeval_X] at hc
    exact hc
  simp only [he]
  exact isClosed_eq (continuous_id.pow a) continuous_const

theorem proper : ∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      (p a : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ a → p ∣ a →
    let M := Matrix (Fin a) (Fin a) F
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace F E]
      (j : M →L[F] E), Function.Surjective j →
      j.ker = Submodule.span F ({(1 : M)} : Set M) →
    (∃ s : E →L[F] M, j.comp s = ContinuousLinearMap.id F E ∧
      ∀ K : Set E, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
        ∀ X : M, IsNilpotent X → j X ∈ K →
          ∃ z : F, X = s (j X) + z • (1 : M) ∧ ‖z‖ ≤ C ∧
            Matrix.det (s (j X) + z • (1 : M)) = 0) →
    (let nj := fun X : {X : M // IsNilpotent X} => j X.val;
      Function.Injective nj ∧ Topology.IsClosedEmbedding nj ∧ IsProperMap nj ∧
      IsClosed (Set.range nj)) := by
  intro F _ _ _ p a _ _ ha _ M E _ _ j _ hk hs nj
  have : NeZero a := ⟨by omega⟩
  have hj : Function.Injective nj := by
    intro X Y h
    change j X.val = j Y.val at h
    have hd : X.val - Y.val ∈ j.ker := by
      change j (X.val - Y.val) = 0
      rw [map_sub, h, sub_self]
    rw [hk, Submodule.mem_span_singleton] at hd
    obtain ⟨z, hz⟩ := hd
    have hc : Commute X.val Y.val := by
      rw [show X.val = z • (1 : M) + Y.val from (sub_eq_iff_eq_add.mp hz.symm)]
      exact ((Commute.one_left Y.val).smul_left z).add_left (Commute.refl _)
    have hn := hc.isNilpotent_sub X.property Y.property
    rw [← hz] at hn
    obtain ⟨n, hn⟩ := hn
    rw [smul_pow, one_pow] at hn
    have hz0 : z = 0 := IsNilpotent.eq_zero ⟨n, (smul_eq_zero.mp hn).resolve_right one_ne_zero⟩
    apply Subtype.ext
    exact sub_eq_zero.mp (by rw [← hz, hz0, zero_smul])
  have hcont : Continuous nj := j.continuous.comp continuous_subtype_val
  obtain ⟨s, _, hb⟩ := hs
  have hproper : IsProperMap nj := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, ?_⟩
    intro K hK
    obtain ⟨C, _, hC⟩ := hb K hK
    let f : E × F → M := fun t => s t.1 + t.2 • (1 : M)
    have hf : Continuous f :=
      (s.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
    rw [Subtype.isCompact_iff]
    apply ((hK.prod (isCompact_closedBall (0 : F) C)).image hf).of_isClosed_subset
    · have hv : IsClosedMap (Subtype.val : {X : M // IsNilpotent X} → M) :=
        (nil_closed F a).isClosedMap_subtype_val
      exact hv _ (hK.isClosed.preimage hcont)
    · rintro _ ⟨X, hx, rfl⟩
      obtain ⟨z, hz, hzc, _⟩ := hC X.val X.property hx
      exact ⟨(j X.val, z), ⟨hx, by simpa [Metric.mem_closedBall] using hzc⟩, hz.symm⟩
  exact ⟨hj, .of_continuous_injective_isClosedMap hcont hj hproper.isClosedMap,
    hproper, hproper.isClosedMap.isClosed_range⟩

end NilOrb
