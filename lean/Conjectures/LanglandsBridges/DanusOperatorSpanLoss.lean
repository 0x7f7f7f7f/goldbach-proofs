import Mathlib

theorem Conjectures.LanglandsBridges.DanusOperatorSpanLoss : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (T : I → Module.End k V) (W : Submodule k V),
      let S := Submodule.span k (Set.range T)
      let B := ⨅ i, W.comap (T i)
      Module.finrank k (V ⧸ B) ≤ Module.finrank k S * Module.finrank k (V ⧸ W) ∧
        ∃ J : Finset I, J.card ≤ Module.finrank k S ∧
          (∀ v : V, v ∈ B ↔ (∀ i ∈ J, T i v ∈ W))) := by
  classical
  intro k V I _ _ _ _ T W
  dsimp only
  set S : Submodule k (Module.End k V) := Submodule.span k (Set.range T)
  set B : Submodule k V := ⨅ i, W.comap (T i)
  have hbuild : ∀ (m : ℕ) (J : Finset I),
      J.card ≤ Module.finrank k (Submodule.span k (T '' (J : Set I))) →
      Module.finrank k S - Module.finrank k (Submodule.span k (T '' (J : Set I))) = m →
      ∃ J' : Finset I, J'.card ≤ Module.finrank k S ∧
        Submodule.span k (T '' (J' : Set I)) = S := by
    intro m
    induction m with
    | zero =>
      intro J hJcard hdiff
      have hle : Submodule.span k (T '' (J : Set I)) ≤ S :=
        Submodule.span_mono (Set.image_subset_range T (J : Set I))
      have hfin_le : Module.finrank k (Submodule.span k (T '' (J : Set I))) ≤ Module.finrank k S :=
        Submodule.finrank_mono hle
      have hfin_eq : Module.finrank k (Submodule.span k (T '' (J : Set I))) = Module.finrank k S := by
        omega
      have heq : Submodule.span k (T '' (J : Set I)) = S :=
        Submodule.eq_of_le_of_finrank_eq hle hfin_eq
      exact ⟨J, by omega, heq⟩
    | succ m ih =>
      intro J hJcard hdiff
      have hle : Submodule.span k (T '' (J : Set I)) ≤ S :=
        Submodule.span_mono (Set.image_subset_range T (J : Set I))
      have hlt : Submodule.span k (T '' (J : Set I)) < S := by
        apply lt_of_le_of_ne hle
        intro heq
        rw [heq] at hdiff
        omega
      have hex : ∃ i : I, T i ∉ Submodule.span k (T '' (J : Set I)) := by
        by_contra h
        have hsub : Set.range T ⊆ (Submodule.span k (T '' (J : Set I)) : Set (Module.End k V)) := by
          rintro _ ⟨i, rfl⟩
          by_contra hni
          exact h ⟨i, hni⟩
        exact not_le_of_gt hlt (Submodule.span_le.mpr hsub)
      obtain ⟨i, hi_not⟩ := hex
      have hiJ : i ∉ J := fun hi => hi_not (Submodule.subset_span ⟨i, hi, rfl⟩)
      let J₁ : Finset I := insert i J
      have hstrict : Submodule.span k (T '' (J : Set I)) < Submodule.span k (T '' (J₁ : Set I)) := by
        refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert i J)))) ?_
        intro heq
        apply hi_not
        rw [heq]
        exact Submodule.subset_span ⟨i, Finset.mem_insert_self i J, rfl⟩
      have hfin_lt : Module.finrank k (Submodule.span k (T '' (J : Set I))) <
          Module.finrank k (Submodule.span k (T '' (J₁ : Set I))) :=
        Submodule.finrank_lt_finrank_of_lt hstrict
      have hfin_le₁ : Module.finrank k (Submodule.span k (T '' (J₁ : Set I))) ≤ Module.finrank k S :=
        Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range T (J₁ : Set I)))
      have hJ₁_card : J₁.card ≤ Module.finrank k (Submodule.span k (T '' (J₁ : Set I))) := by
        rw [Finset.card_insert_of_notMem hiJ]
        omega
      have hstep_m : Module.finrank k S - Module.finrank k (Submodule.span k (T '' (J₁ : Set I))) ≤ m := by
        omega
      -- Use strong induction via recursive call? Wait: hstep_m might be < m! Better handle with exact rank jump = 1 or ≤ m!
      -- Wait: adding one vector increases finrank by AT MOST 1, so finrank jumps by EXACTLY 1!
      have hspan_sup : Submodule.span k (T '' (J₁ : Set I)) =
          Submodule.span k (T '' (J : Set I)) ⊔ Submodule.span k {T i} := by
        simp only [J₁, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      have hjump : Module.finrank k (Submodule.span k (T '' (J₁ : Set I))) ≤
          Module.finrank k (Submodule.span k (T '' (J : Set I))) + 1 := by
        rw [hspan_sup]
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span k (T '' (J : Set I))) (Submodule.span k {T i})
        have h2 : Module.finrank k (Submodule.span k {T i}) ≤ 1 := by
          by_cases h0 : T i = 0
          · rw [h0, Submodule.span_zero_singleton, finrank_bot]; omega
          · rw [finrank_span_singleton h0]
        omega
      have hdiff₁ : Module.finrank k S - Module.finrank k (Submodule.span k (T '' (J₁ : Set I))) = m := by
        omega
      exact ih J₁ hJ₁_card hdiff₁
  have h0_rank : Module.finrank k (Submodule.span k (T '' ((∅ : Finset I) : Set I))) = 0 := by
    rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot]
  obtain ⟨J, hJcard, hJspan⟩ := hbuild (Module.finrank k S) ∅ (by simp) (by rw [h0_rank]; omega)
  have hB_iff : ∀ v : V, v ∈ B ↔ ∀ i ∈ J, T i v ∈ W := by
    intro v
    constructor
    · intro hv i _
      exact (Submodule.mem_iInf (p := fun i => W.comap (T i))).mp hv i
    · intro hv
      rw [Submodule.mem_iInf]
      intro i
      change T i v ∈ W
      have hTi : T i ∈ Submodule.span k (T '' (J : Set I)) := by
        rw [hJspan]
        exact Submodule.subset_span ⟨i, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hTi
      · rintro _ ⟨j, hj, rfl⟩
        exact hv j hj
      · exact W.zero_mem
      · intro a b _ _ ha hb
        have hsub : (a + b) v = a v - -(b v) := by simp [sub_neg_eq_add]
        rw [hsub]
        exact W.sub_mem ha (W.neg_mem hb)
      · intro c a _ ha
        exact W.smul_mem c ha
  let φ : V →ₗ[k] (J → (V ⧸ W)) :=
    { toFun := fun v i => W.mkQ (T i.val v)
      map_add' := fun u v => by funext i; simp [map_add]
      map_smul' := fun c u => by funext i; simp [map_smul] }
  have hkerφ : LinearMap.ker φ = B := by
    ext v
    rw [LinearMap.mem_ker, hB_iff v]
    constructor
    · intro h i hi
      have h1 : W.mkQ (T i v) = 0 := congrFun h ⟨i, hi⟩
      exact (Submodule.Quotient.mk_eq_zero W).mp h1
    · intro h
      funext i
      exact (Submodule.Quotient.mk_eq_zero W).mpr (h i.val i.property)
  have hrank : Module.finrank k (V ⧸ B) ≤ Module.finrank k S * Module.finrank k (V ⧸ W) := by
    have hq1 := Submodule.finrank_quotient_add_finrank B
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hkerφ] at hrn
    have hrange_le : Module.finrank k (LinearMap.range φ) ≤ Module.finrank k (J → (V ⧸ W)) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hrange_le
    calc
      Module.finrank k (V ⧸ B) = Module.finrank k (LinearMap.range φ) := by omega
      _ ≤ J.card * Module.finrank k (V ⧸ W) := hrange_le
      _ ≤ Module.finrank k S * Module.finrank k (V ⧸ W) := Nat.mul_le_mul_right _ hJcard
  exact ⟨hrank, J, hJcard, hB_iff⟩
