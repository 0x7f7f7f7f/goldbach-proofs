import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.ExcursionJointFitting : (∀ (K V : Type) [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Subalgebra K (Module.End K V)),
  (∀ a b : A, Commute a b) →
  let d := Module.finrank K V
  let W := fun χ : A →ₐ[K] K =>
    ⨅ a : A, LinearMap.ker ((a.val - χ a • (1 : Module.End K V)) ^ d)
  (⨆ χ, W χ) = ⊤ ∧ iSupIndep W ∧
  Set.Finite {χ | W χ ≠ ⊥} ∧
  ∀ χ : A →ₐ[K] K, W χ ≠ ⊥ ↔
    ∃ v : V, v ≠ 0 ∧ ∀ a : A, a.val v = χ a • v) := by
  classical
  intro K V _ _ _ _ _ A h d W
  let F := fun a : A => a.val
  let J := fun χ : A → K => ⨅ a : A, (F a).maxGenEigenspace (χ a)
  have hc (a b : A) : Commute (F a) (F b) := congrArg Subtype.val (h a b).eq
  have hm (i j : A) (u : K) :
      Set.MapsTo (F i) ((F j).maxGenEigenspace u) ((F j).maxGenEigenspace u) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) u
  have hW (χ : A →ₐ[K] K) : W χ = J χ := by
    simp only [J, W, F, d, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.genEigenspace_nat]
  have existsVec (χ : A → K) (hn : J χ ≠ ⊥) :
      ∃ v : V, v ≠ 0 ∧ ∀ a : A, a.val v = χ a • v := by
    let S := {P : Submodule K V | P ≠ ⊥ ∧ P ≤ J χ ∧ ∀ a : A, Set.MapsTo (F a) P P}
    have hs : S.Nonempty := by
      refine ⟨J χ, hn, le_rfl, ?_⟩
      intro a v hv
      simp only [SetLike.mem_coe, J, Submodule.mem_iInf] at hv ⊢
      exact fun b => hm a b (χ b) (hv b)
    obtain ⟨P, ⟨hP,hPJ,hinv⟩, hmin⟩ := IsArtinian.set_has_minimal S hs
    obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff P).mp hP
    refine ⟨v, hv0, fun a => ?_⟩
    let D := F a - χ a • (1 : Module.End K V)
    let L := P ⊓ LinearMap.ker D
    have hnL : L ≠ ⊥ := by
      intro he
      have back (x : V) (hx : x ∈ P) (hD : D x = 0) : x = 0 := by
        have hL : x ∈ L := ⟨hx, hD⟩
        simpa [he] using hL
      obtain ⟨m, hm⟩ := (Module.End.mem_iInf_maxGenEigenspace_iff F χ v).mp (hPJ hv) a
      change (D^m) v = 0 at hm
      have keep (n : ℕ) : (D^n) v ∈ P := by
        induction n with
        | zero => simpa
        | succ n ih =>
          rw [pow_succ', Module.End.mul_apply]
          exact P.sub_mem (hinv a ih) (P.smul_mem _ ih)
      apply hv0
      induction m with
      | zero => simpa using hm
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply] at hm
        exact ih (back _ (keep m) hm)
    have hL : L ∈ S := by
      refine ⟨hnL, inf_le_left.trans hPJ, ?_⟩
      intro b x hx
      refine ⟨hinv b hx.1, ?_⟩
      have hd : Commute D (F b) := (hc a b).sub_left (Algebra.commute_algebraMap_left (χ a) _)
      change D (F b x) = 0
      rw [← Module.End.mul_apply, hd.eq, Module.End.mul_apply, show D x = 0 from hx.2, map_zero]
    have le : P ≤ L := (eq_of_le_of_not_lt (show L ≤ P from inf_le_left) (hmin L hL)).ge
    exact sub_eq_zero.mp (show a.val v - χ a • v = 0 from (le hv).2)
  refine ⟨?_, ?_, Set.toFinite _, ?_⟩
  · have hh := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo F hm
      (fun a => (F a).iSup_maxGenEigenspace_eq_top)
    change iSup J = ⊤ at hh
    apply top_unique
    rw [← hh]
    refine iSup_le fun χ => ?_
    by_cases hz : J χ = ⊥
    · rw [hz]; exact bot_le
    obtain ⟨v,hv,he⟩ := existsVec χ hz
    have inj {a b : K} (e : a • v = b • v) : a = b := smul_left_injective K hv e
    let ψ : A →ₐ[K] K := {
      toFun := χ
      map_one' := by apply inj; rw [← he, one_smul]; rfl
      map_zero' := by apply inj; rw [← he, zero_smul]; rfl
      map_add' := by intros; apply inj; rw [add_smul, ← he, ← he, ← he]; rfl
      map_mul' := by
        intro a b
        apply inj
        rw [← he, mul_comm, mul_smul, ← he]
        change a.val (b.val v) = _
        rw [he b, map_smul]
      commutes' := by intro c; apply inj; rw [← he, Algebra.algebraMap_self_apply]; rfl }
    exact le_iSup_of_le ψ (hW ψ).ge
  · have ind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo F hm
    have e : W = J ∘ (fun χ : A →ₐ[K] K => (χ : A → K)) := funext hW
    rw [e]
    exact ind.comp (fun _ _ he => DFunLike.coe_injective he)
  · intro χ
    rw [hW]
    refine ⟨existsVec _, ?_⟩
    rintro ⟨v,hv,hχ⟩
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨v, (Submodule.mem_iInf _).mpr fun a => ?_, hv⟩
    exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (hχ a))
