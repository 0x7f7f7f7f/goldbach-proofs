import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormDefs

noncomputable section
namespace PW

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {L U : Submodule k (Module.End k V)}

-- Engel's theorem applied first to the given representation, then to the
-- action by commutators. The two flags need no choices of bases.
theorem nil_flag (hu : LieClosed U) (hn : NilSpace U) :
    ∃ (F : ℕ → Submodule k V) (m : ℕ), F 0 = ⊥ ∧ F m = ⊤ ∧
      ∀ i v, v ∈ F (i+1) ↔ ∀ u ∈ U, u v ∈ F i := by
  let _ : LieRing (Module.End k V) := LieRing.ofAssociativeRing
  let B : LieSubalgebra k (Module.End k V) := ⟨U, fun ha hb => hu ha hb⟩
  have ht : LieModule.IsNilpotent B V :=
    (LieModule.isNilpotent_iff_forall' (R := k)).mpr (fun u => hn _ u.property)
  obtain ⟨m, hm⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top k).mp ht
  refine ⟨fun i => ((⊥ : LieSubmodule k B V).ucs i).toSubmodule, m, rfl, ?_, ?_⟩
  · exact congrArg LieSubmodule.toSubmodule hm
  · intro i v
    change v ∈ (⊥ : LieSubmodule k B V).ucs (i+1) ↔ _
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
    exact ⟨fun h u h' => h ⟨u,h'⟩, fun h u => h u.val u.property⟩

theorem nil_ad_flag (hu : LieClosed U) (hn : NilSpace U) :
    ∃ (F : ℕ → Submodule k (Module.End k V)) (m : ℕ), F 0 = ⊥ ∧ F m = ⊤ ∧
      ∀ i x, x ∈ F (i+1) ↔ ∀ u ∈ U, u * x - x * u ∈ F i := by
  let _ : LieRing (Module.End k V) := LieRing.ofAssociativeRing
  let B : LieSubalgebra k (Module.End k V) := ⟨U, fun ha hb => hu ha hb⟩
  have ht : LieModule.IsNilpotent B (Module.End k V) := by
    apply (LieModule.isNilpotent_iff_forall' (R := k)).mpr
    intro u
    exact LieAlgebra.ad_nilpotent_of_nilpotent (hn u.val u.property)
  obtain ⟨m, hm⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top k).mp ht
  refine ⟨fun i => ((⊥ : LieSubmodule k B (Module.End k V)).ucs i).toSubmodule, m, rfl, ?_, ?_⟩
  · exact congrArg LieSubmodule.toSubmodule hm
  · intro i v
    change v ∈ (⊥ : LieSubmodule k B (Module.End k V)).ucs (i+1) ↔ _
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
    exact ⟨fun h u h' => h ⟨u,h'⟩, fun h u => h u.val u.property⟩

theorem nrm_mul_nil (hu : LieClosed U) (hn : NilSpace U) {x u : Module.End k V}
    (hx : x ∈ nrm L U) (ha : u ∈ U) : IsNilpotent (x * u) := by
  obtain ⟨F, m, h0, hm, step⟩ := nil_flag hu hn
  have keep (i : ℕ) (v : V) (hv : v ∈ F i) : x v ∈ F i := by
    induction i generalizing v with
    | zero => simp only [h0, Submodule.mem_bot] at *; rw [hv, map_zero]
    | succ i ih =>
      rw [step] at hv ⊢
      intro y hy
      have h := (F i).sub_mem (ih (y v) (hv y hy)) (hv _ (hx.2 y hy))
      rwa [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        sub_sub_cancel] at h
  have kill (i : ℕ) (v : V) (hv : v ∈ F i) : ((x * u) ^ i) v = 0 := by
    induction i generalizing v with
    | zero => simpa [h0] using hv
    | succ i ih =>
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      exact ih _ (keep _ _ ((step i v).mp hv u ha))
  refine ⟨m, LinearMap.ext fun v => kill m v ?_⟩
  rw [hm]
  exact Submodule.mem_top

theorem nrm_le_orth (L : Submodule k (Module.End k V)) (hu : LieClosed U) (hn : NilSpace U) :
    nrm L U ≤ orth L U := fun _ hx => ⟨hx.1, fun _ ha =>
  (LinearMap.isNilpotent_trace_of_isNilpotent (nrm_mul_nil hu hn hx ha)).eq_zero⟩

end PW
