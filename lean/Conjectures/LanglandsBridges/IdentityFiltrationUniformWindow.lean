import Mathlib

set_option maxHeartbeats 900000 in
theorem Conjectures.LanglandsBridges.IdentityFiltrationUniformWindow : (by
  classical
  exact
    ∀ (k X S : Type) [Field k] (d : ℕ) (site : X → S)
      (v : X → Fin d → k) (T : Finset X → ℤ → ℕ),
      let E := Fin d → k
      let eval := fun (x : X) (a : E) => ∑ j, v x j * a j
      let detect := fun J : Finset X => ∀ a : E, ((∀ x ∈ J, eval x a = 0) → a = 0)
      (∀ (B : Finset S) (L : Finset E), (0 ∉ L →
        ∃ x : X, site x ∉ B ∧ ∀ a ∈ L, eval x a ≠ 0)) →
      (∀ J, (detect J → ∀ i, T J i = 0)) →
      (∀ n : ℕ, ∃ C : ℕ, ∀ J : Finset X, (J.card = n →
        ∀ i : ℤ, ((C : ℤ) < |i| → T J i = 0))) →
      let good := fun (l : ℕ) (x : Fin l → X) =>
        Function.Injective (site ∘ x) ∧
        ∀ J : Finset (Fin l), (J.card = d → detect (J.image x))
      (∀ (l : ℕ) (B : Finset S), ∃ x : Fin l → X,
        good l x ∧ ∀ j, site (x j) ∉ B) ∧
      ∃ C₀ : ℕ, ∀ (l : ℕ) (x : Fin l → X), (good l x →
        (∀ J : Finset (Fin l), (d ≤ J.card → ∀ i, T (J.image x) i = 0)) ∧
        ∀ (N : ℕ) (ord : Fin N ≃ Finset (Fin l)) (H : ℕ → ℤ → ℕ),
          (∀ i, H 0 i = 0) →
          (∀ (j : Fin N) (i : ℤ), H (j.val + 1) i ≤ H j.val i +
            T ((ord j).image x) (i + 4 * (l : ℤ) - ((l - (ord j).card : ℕ) : ℤ))) →
          ∀ i : ℤ, ((d = 0 ∨ (C₀ : ℤ) < |i + 3 * (l : ℤ)|) → H N i = 0))) := by
  classical
  intro k X S _ d site v T E eval detect avoid kill small good
  constructor
  · let coord : X → ((Fin d → k) →ₗ[k] k) := fun y =>
      ∑ j, v y j • LinearMap.proj j
    let K : Finset X → Submodule k (Fin d → k) := fun J =>
      ⨅ y ∈ J, LinearMap.ker (coord y)
    have memK (J : Finset X) (a : Fin d → k) : a ∈ K J ↔ ∀ y ∈ J, eval y a = 0 := by
      simp [K, Submodule.mem_iInf, LinearMap.mem_ker, coord, LinearMap.sum_apply, eval]
    have chooseVec : ∀ J : Finset X, ∃ a : E, K J ≠ ⊥ → a ∈ K J ∧ a ≠ 0 := by
      intro J
      by_cases hJ : K J = ⊥
      · exact ⟨0, fun h => (h hJ).elim⟩
      have ex : ∃ a : E, a ∈ K J ∧ a ≠ 0 := by
        by_contra! h
        exact hJ (bot_unique (fun a ha => (Submodule.mem_bot k).mpr (h a ha)))
      obtain ⟨a, ha, hne⟩ := ex
      exact ⟨a, fun _ => ⟨ha, hne⟩⟩
    choose w hw using chooseVec
    intro l B
    have build : ∀ n : ℕ, ∃ A : Finset X, A.card = n ∧ Set.InjOn site A ∧
        (∀ x ∈ A, site x ∉ B) ∧
        ∀ J ⊆ A, J.card ≤ d → Module.finrank k (K J) + J.card ≤ d := by
      intro n
      induction n with
      | zero =>
        refine ⟨∅, rfl, by simp, by simp, ?_⟩
        intro J hJ _
        have he := Finset.subset_empty.mp hJ
        subst J
        simpa [Module.finrank_pi] using (K ∅).finrank_le
      | succ n ih =>
        obtain ⟨A, hc, hi, hf, hd⟩ := ih
        obtain ⟨z, hz, hn⟩ := avoid (B ∪ A.image site) ((A.powerset.image w).erase 0)
          (Finset.notMem_erase _ _)
        have hzB : site z ∉ B := fun h => hz (Finset.mem_union_left _ h)
        have hzA : site z ∉ A.image site := fun h => hz (Finset.mem_union_right _ h)
        have hz' : z ∉ A := fun h => hzA (Finset.mem_image_of_mem site h)
        refine ⟨insert z A, by rw [Finset.card_insert_of_notMem hz', hc], ?_, ?_, ?_⟩
        · rw [Finset.coe_insert, Set.injOn_insert hz']
          exact ⟨hi, fun ⟨a, ha, he⟩ => hzA (Finset.mem_image.mpr ⟨a, ha, he⟩)⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hzB
          · exact hf a ha
        · intro J hJ hcard
          have sub := Finset.subset_insert_iff.mp hJ
          by_cases h : z ∈ J
          · have le : K J ≤ K (J.erase z) := by
              intro a ha
              apply (memK _ _).mpr
              intro y hy
              exact (memK J a).mp ha y (Finset.mem_of_mem_erase hy)
            by_cases hb : K (J.erase z) = ⊥
            · have he : K J = ⊥ := bot_unique (le.trans hb.le)
              rw [Submodule.finrank_eq_zero.mpr he, zero_add]
              exact hcard
            obtain ⟨hv, hne⟩ := hw (J.erase z) hb
            have hval := hn (w (J.erase z)) (Finset.mem_erase.mpr
              ⟨hne, Finset.mem_image_of_mem w (Finset.mem_powerset.mpr sub)⟩)
            have lt : K J < K (J.erase z) := lt_of_le_not_ge le (by
              intro ge
              exact hval ((memK J _).mp (ge hv) z h))
            have rank := Submodule.finrank_lt_finrank_of_lt lt
            have old := hd (J.erase z) sub ((Finset.card_le_card (Finset.erase_subset z J)).trans hcard)
            have er := Finset.card_erase_of_mem h
            omega
          · rw [Finset.erase_eq_of_notMem h] at sub
            exact hd J sub hcard
    obtain ⟨A, hc, hi, hf, hd⟩ := build l
    let e : Fin l ≃ ↥A := (Finset.equivFinOfCardEq hc).symm
    let x : Fin l → X := fun j => (e j).val
    have xi : Function.Injective x := fun _ _ h => e.injective (Subtype.ext h)
    refine ⟨x, ⟨?_, ?_⟩, fun j => hf _ (e j).property⟩
    · intro i j hij
      exact xi (hi (e i).property (e j).property hij)
    · intro J hJ a ha
      have sub : J.image x ⊆ A := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact (e j).property
      have he := (Finset.card_image_of_injective J xi).trans hJ
      have bound := hd _ sub he.le
      have bot : K (J.image x) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have mem : a ∈ K (J.image x) := (memK _ _).mpr ha
      rw [bot] at mem
      exact (Submodule.mem_bot k).mp mem
  · choose c hc using small
    refine ⟨(Finset.range d).sup c + d, ?_⟩
    intro l x hx
    have van : ∀ J : Finset (Fin l), d ≤ J.card → ∀ i, T (J.image x) i = 0 := by
      intro J hJ
      obtain ⟨I, sub, hI⟩ := Finset.exists_subset_card_eq hJ
      apply kill
      intro a ha
      exact hx.2 I hI a (fun y hy => ha y (Finset.image_subset_image sub hy))
    refine ⟨van, ?_⟩
    intro N ord H h0 step i hi
    have aux : ∀ m : ℕ, m ≤ N → H m i = 0 := by
      intro m
      induction m with
      | zero => exact fun _ => h0 i
      | succ m ih =>
        intro hm
        let j : Fin N := ⟨m, hm⟩
        have he : ∀ J : Finset (Fin l),
            T (J.image x) (i + 4 * (l : ℤ) - ((l - J.card : ℕ) : ℤ)) = 0 := by
          intro J
          by_cases hJ : d ≤ J.card
          · exact van J hJ _
          have cm : c J.card ≤ (Finset.range d).sup c :=
            Finset.le_sup (Finset.mem_range.mpr (lt_of_not_ge hJ))
          have size : J.card ≤ l := by simpa using J.card_le_univ
          apply hc J.card (J.image x) (Finset.card_image_of_injective J hx.1.of_comp)
          by_contra! habs
          have bounds := abs_le.mp habs
          rcases hi with hzero | far
          · omega
          · exact (not_le.mpr far) (abs_le.mpr (by omega))
        have s := step j i
        change H (m + 1) i ≤ H m i + _ at s
        rw [he, ih (by omega), add_zero] at s
        exact Nat.eq_zero_of_le_zero s
    exact aux N le_rfl
