import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusTranslatedSphericalRecovery : (by
  classical
  exact
    ∀ (k V W I : Type) [Field k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] [AddCommGroup W] [Module k W]
      (T : I → V →ₗ[k] W) (l : V →ₗ[k] k),
      (∀ v, (∀ i, T i v = 0) → v = 0) →
      ∃ S : Finset I, S.card ≤ Module.finrank k V ∧
        ∃ f : I → W →ₗ[k] k, (∀ v, l v = ∑ i ∈ S, f i (T i v)) ∧
          ∀ v, l v ≠ 0 → ∃ i ∈ S, f i (T i v) ≠ 0) := by
  classical
  intro k V W I _ _ _ _ _ _ T l hT
  have aux (n : ℕ) (U : Submodule k V) (hn : Module.finrank k U ≤ n) :
      ∃ S : Finset I, S.card ≤ n ∧ ∀ v ∈ U, (∀ i ∈ S, T i v = 0) → v = 0 := by
    induction n using Nat.strong_induction_on generalizing U with
    | ind n ih =>
      by_cases h : ∀ v ∈ U, v = 0
      · exact ⟨∅, Nat.zero_le _, fun v hv _ => h v hv⟩
      obtain ⟨v, hv⟩ := not_forall.mp h
      obtain ⟨hu, hne⟩ := not_imp.mp hv
      obtain ⟨i, hi⟩ := not_forall.mp (mt (hT v) hne)
      let U' := U ⊓ LinearMap.ker (T i)
      have hlt : U' < U :=
        lt_of_le_not_ge inf_le_left (fun hu' => hi (LinearMap.mem_ker.mp (hu' hu).2))
      have hlt' := (Submodule.finrank_lt_finrank_of_lt hlt).trans_le hn
      obtain ⟨S, hs, he⟩ := ih _ hlt' U' le_rfl
      refine ⟨insert i S, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      intro x hx hh
      exact he x ⟨hx, LinearMap.mem_ker.mpr (hh i (Finset.mem_insert_self _ _))⟩
        (fun j hj => hh j (Finset.mem_insert_of_mem hj))
  obtain ⟨S, hs, he⟩ := aux (Module.finrank k V) ⊤ (by simp)
  let A : V →ₗ[k] (↥S → W) := LinearMap.pi (fun i : ↥S => T i.val)
  have ha : LinearMap.ker A = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    exact he v (by simp) (fun i hi => congrFun (LinearMap.mem_ker.mp hv) ⟨i, hi⟩)
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective ha
  let L := l.comp B
  let g (i : ↥S) := L.comp (LinearMap.single k (fun _ : ↥S => W) i)
  let f (i : I) : W →ₗ[k] k := if h : i ∈ S then g ⟨i, h⟩ else 0
  have hsum (v : V) : l v = ∑ i ∈ S, f i (T i v) := by
    calc
      l v = L (A v) := congrArg l (LinearMap.congr_fun hB v).symm
      _ = L (∑ i : ↥S, Pi.single i (A v i)) := by rw [LinearMap.sum_single_apply]
      _ = ∑ i : ↥S, L (Pi.single i (A v i)) := map_sum _ _ _
      _ = ∑ i : ↥S, f i.val (T i.val v) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simp only [f, dif_pos i.property] <;> rfl
      _ = ∑ i ∈ S, f i (T i v) := Finset.sum_coe_sort S (fun i => f i (T i v))
  refine ⟨S, hs, f, hsum, ?_⟩
  intro v hv
  by_contra h
  apply hv
  rw [hsum]
  exact Finset.sum_eq_zero fun i hi => Classical.byContradiction fun hn => h ⟨i, hi, hn⟩
