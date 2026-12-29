import Mathlib

private lemma exists_zsf_card_le {ι Q : Type} [AddCommGroup Q] {d : ℕ}
    (hcapQ : ∀ (I : Type) (s : Finset I) (u : I → Q),
      (s.Nonempty ∧ (∑ i ∈ s, u i) = 0 ∧
        ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, u i) = 0 → t = s) → s.card ≤ d)
    (u : ι → Q) (R : Finset ι)
    (hzsf : ∀ v ⊆ R, v.Nonempty → (∑ i ∈ v, u i) ≠ 0) :
    R.card + 1 ≤ d := by
  classical
  let s : Finset (Option ι) := insert none (R.image some)
  let v : Option ι → Q := fun o =>
    match o with
    | none => -(∑ i ∈ R, u i)
    | some i => u i
  have hsum_img : ∀ R' : Finset ι, ∑ x ∈ R'.image some, v x = ∑ i ∈ R', u i := by
    intro R'
    rw [Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
  have hnone_notin : none ∉ R.image some := by simp
  have hs_ne : s.Nonempty := Finset.insert_nonempty _ _
  have hs_sum : ∑ x ∈ s, v x = 0 := by
    change ∑ x ∈ insert none (R.image some), v x = 0
    rw [Finset.sum_insert hnone_notin, hsum_img]
    exact neg_add_cancel _
  have hs_min : ∀ t ⊆ s, t.Nonempty → (∑ x ∈ t, v x) = 0 → t = s := by
    intro t ht htne htsum
    let R' : Finset ι := R.filter (fun i => some i ∈ t)
    have hR'_sub : R' ⊆ R := Finset.filter_subset _ _
    have ht_erase : t.erase none = R'.image some := by
      ext o
      cases o with
      | none => simp
      | some i =>
        simp only [Finset.mem_erase, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
          Finset.mem_image, Option.some.injEq, exists_eq_right, R', Finset.mem_filter]
        constructor
        · intro hi
          have := ht hi
          simp [s] at this
          exact ⟨this, hi⟩
        · exact And.right
    by_cases hn : none ∈ t
    · have hsum_split : v none + ∑ i ∈ R', u i = 0 := by
        rw [← hsum_img R', ← ht_erase]
        rw [Finset.add_sum_erase t v hn]
        exact htsum
      have hdiff_zero : ∑ i ∈ R \ R', u i = 0 := by
        have hpart : ∑ i ∈ R \ R', u i + ∑ i ∈ R', u i = ∑ i ∈ R, u i :=
          Finset.sum_sdiff hR'_sub
        have hv : -(∑ i ∈ R, u i) + ∑ i ∈ R', u i = 0 := hsum_split
        have h1 : ∑ i ∈ R, u i = ∑ i ∈ R', u i := neg_add_eq_zero.mp hv
        rw [h1] at hpart
        have := add_right_cancel (hpart.trans (zero_add _).symm)
        exact this
      have hdiff_empty : R \ R' = ∅ := by
        by_contra hne
        exact hzsf (R \ R') Finset.sdiff_subset (Finset.nonempty_iff_ne_empty.mpr hne) hdiff_zero
      have hR'_eq : R' = R := Finset.Subset.antisymm hR'_sub (Finset.sdiff_eq_empty_iff_subset.mp hdiff_empty)
      rw [← Finset.insert_erase hn, ht_erase, hR'_eq]
    · have ht_eq : t = R'.image some := by
        rw [← Finset.erase_eq_of_notMem hn, ht_erase]
      have hR'_sum : ∑ i ∈ R', u i = 0 := by
        rw [← hsum_img R', ← ht_eq, htsum]
      have hR'_ne : R'.Nonempty := by
        rcases htne with ⟨o, ho⟩
        rw [ht_eq] at ho
        rcases Finset.mem_image.mp ho with ⟨i, hi, _⟩
        exact ⟨i, hi⟩
      exact absurd hR'_sum (hzsf R' hR'_sub hR'_ne)
  have hcard : s.card ≤ d := hcapQ (Option ι) s v ⟨hs_ne, hs_sum, hs_min⟩
  have hscard : s.card = R.card + 1 := by
    change (insert none (R.image some)).card = R.card + 1
    rw [Finset.card_insert_of_notMem hnone_notin,
      Finset.card_image_of_injective _ (fun a b h => Option.some.inj h)]
  omega

private lemma exists_minimal_subset {ι H : Type} [AddCommGroup H]
    (u : ι → H) (s : Finset ι) (hne : s.Nonempty) (hsum : (∑ i ∈ s, u i) = 0) :
    ∃ t ⊆ s, t.Nonempty ∧ (∑ i ∈ t, u i) = 0 ∧
      ∀ v ⊆ t, v.Nonempty → (∑ i ∈ v, u i) = 0 → v = t := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hmin : ∀ v ⊆ s, v.Nonempty → (∑ i ∈ v, u i) = 0 → v = s
    · exact ⟨s, Finset.Subset.rfl, hne, hsum, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨v, hvs, hvne, hvsum, hvneq⟩
      have hlt : v.card < n := hcard ▸ Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hvs, hvneq⟩)
      rcases ih v.card hlt v hvne hvsum rfl with ⟨t, htv, htne, htsum, htmin⟩
      exact ⟨t, htv.trans hvs, htne, htsum, htmin⟩

theorem Conjectures.Goldbach.HeavyTailQuotientRigidity : (by
  classical
  exact ∀ (ι G Q : Type) [AddCommGroup G] [AddCommGroup Q] (w : G →+ ℤ)
    (f : ι → G) (A B : Finset ι) (g : G) (π : G →+ Q) (p r P : ℤ) (d : ℕ),
    let minimal := fun (H : Type) [AddCommGroup H] (I : Type) (u : I → H) (s : Finset I) =>
      s.Nonempty ∧ (∑ i ∈ s, u i) = 0 ∧ ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, u i) = 0 → t = s
    let cap := fun (H : Type) [AddCommGroup H] =>
      ∀ (I : Type) (s : Finset I) (u : I → H), minimal H I u s → s.card ≤ d
    0 < w g → (∀ z, π z = 0 ↔ ∃ j : ℤ, z = j • g) →
    Disjoint A B → B.Nonempty → 0 < p → 0 < r →
    (∀ i ∈ A, 0 < w (f i) ∧ w (f i) ≤ p) → (∀ i ∈ B, -r ≤ w (f i) ∧ w (f i) < 0) →
    P = -(∑ i ∈ B, w (f i)) → (∑ i ∈ A ∪ B, f i) = 0 →
    ((∀ i ∈ A, f i = g) → (minimal G ι f (A ∪ B) ↔ minimal Q ι (fun i => π (f i)) B)) ∧
    (minimal G ι f (A ∪ B) → cap Q →
      (∀ E ⊆ A, E.card ≤ 1 → (∀ i ∈ E, π (f i) ≠ 0) →
        ∃ t ⊆ A \ E, ∃ c : ℤ, 0 ≤ c ∧ (∑ i ∈ t, f i) = c • g ∧
          (∀ j : ℤ, 0 ≤ j → j ≤ c → ∃ v ⊆ t, (∑ i ∈ v, f i) = j • g) ∧
          ∀ v ⊆ (A \ E) \ t, v.Nonempty → (∑ i ∈ v, π (f i)) ≠ 0) →
      p*max ((B.card:ℤ)+d-2) (3*d-2:ℤ) < P →
      B.card ≤ d ∧
      ((∀ y : G, 0 < w y → w y ≤ p → ∃ (H : Type) (_ : AddCommGroup H) (φ : G →+ H),
          (∀ z, φ z = 0 ↔ ∃ j : ℤ, z = j • y) ∧ cap H) →
        ((d:ℤ)-1)*r+p-1 < P →
        B.card = d ∧ p < 2*w g ∧ (∀ i ∈ A, f i = g) ∧ minimal Q ι (fun i => π (f i)) B))) := by
  classical
  intro ι G Q _ _ w f A B g π p r P d minimal cap hwg hker hdisj hBne hp hr hA hB hP hsum
  have hAB_split : (∑ i ∈ A, f i) + (∑ i ∈ B, f i) = 0 := by
    rw [← Finset.sum_union hdisj, hsum]
  have hsumA_eq : ∑ i ∈ A, f i = -(∑ i ∈ B, f i) := eq_neg_of_add_eq_zero_left hAB_split
  have hsumB_eq : ∑ i ∈ B, f i = -(∑ i ∈ A, f i) := eq_neg_of_add_eq_zero_right hAB_split
  have hsumAw : ∑ i ∈ A, w (f i) = P := by
    rw [← map_sum, hsumA_eq, map_neg, map_sum, hP]
  have hsumBw : ∑ i ∈ B, w (f i) = -P := by
    rw [hP, neg_neg]
  have hP_pos : 0 < P := by
    rw [hP]
    have hlt : ∑ i ∈ B, w (f i) < 0 :=
      Finset.sum_neg (fun i hi => (hB i hi).2) hBne
    linarith
  have hπg : π g = 0 := (hker g).mpr ⟨1, by simp⟩
  have hzsmul_inj : ∀ a b : ℤ, a • g = b • g → a = b := by
    intro a b hab
    have := congrArg w hab
    simp only [map_zsmul, zsmul_eq_mul] at this
    exact mul_right_cancel₀ (ne_of_gt hwg) this
  constructor
  -- Part 1
  · intro hAg
    have hsumA_g : ∑ i ∈ A, f i = (A.card : ℤ) • g := by
      calc ∑ i ∈ A, f i = ∑ _i ∈ A, g := Finset.sum_congr rfl hAg
        _ = A.card • g := by simp
        _ = (A.card : ℤ) • g := by simp
    have hP_eq : P = (A.card : ℤ) * w g := by
      rw [← hsumAw, ← map_sum, hsumA_g, map_zsmul, zsmul_eq_mul, Int.cast_natCast]
    have hsumB_π : ∑ i ∈ B, π (f i) = 0 := by
      rw [← map_sum, hsumB_eq, map_neg, hsumA_g, map_zsmul, hπg, smul_zero, neg_zero]
    constructor
    · intro hmin
      refine ⟨hBne, hsumB_π, ?_⟩
      intro B' hB'sub hB'ne hB'π
      rw [← map_sum] at hB'π
      rcases (hker _).mp hB'π with ⟨j, hj⟩
      have hB'w : j * w g = ∑ i ∈ B', w (f i) := by
        have := congrArg w hj
        simpa [map_sum, map_zsmul, zsmul_eq_mul] using this.symm
      have hj_neg : j < 0 := by
        have hlt : ∑ i ∈ B', w (f i) < 0 :=
          Finset.sum_neg (fun i hi => (hB i (hB'sub hi)).2) hB'ne
        nlinarith only [hwg, hB'w, hlt]
      have hle_B : ∑ i ∈ B, w (f i) ≤ ∑ i ∈ B', w (f i) := by
        have hdiff : ∑ i ∈ B \ B', w (f i) ≤ 0 :=
          Finset.sum_nonpos (fun i hi => le_of_lt (hB i (Finset.mem_sdiff.mp hi).1).2)
        have hpart := Finset.sum_sdiff (f := fun i => w (f i)) hB'sub
        linarith
      have hnegj_le : -j ≤ (A.card : ℤ) := by
        nlinarith only [hwg, hB'w, hle_B, hsumBw, hP_eq]
      let k : ℕ := (-j).toNat
      have hk_int : (k : ℤ) = -j := Int.toNat_of_nonneg (by omega)
      have hk_le : k ≤ A.card := by omega
      rcases Finset.exists_subset_card_eq hk_le with ⟨A', hA'sub, hA'card⟩
      have hdisj' : Disjoint A' B' := hdisj.mono hA'sub hB'sub
      have hsum' : ∑ i ∈ A' ∪ B', f i = 0 := by
        rw [Finset.sum_union hdisj']
        have hA'sum : ∑ i ∈ A', f i = (k : ℤ) • g := by
          calc ∑ i ∈ A', f i = ∑ _i ∈ A', g := Finset.sum_congr rfl (fun i hi => hAg i (hA'sub hi))
            _ = A'.card • g := by simp
            _ = (k : ℤ) • g := by rw [hA'card]; simp
        rw [hA'sum, hj, hk_int, neg_zsmul, neg_add_cancel]
      have hEq : A' ∪ B' = A ∪ B :=
        hmin.2.2 (A' ∪ B') (Finset.union_subset_union hA'sub hB'sub)
          (hB'ne.mono Finset.subset_union_right) hsum'
      ext i
      constructor
      · intro hi; exact hB'sub hi
      · intro hi
        have hmem : i ∈ A' ∪ B' := hEq ▸ Finset.mem_union_right A hi
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact absurd (Finset.disjoint_left.mp hdisj (hA'sub h1) hi) id
        · exact h2
    · intro hminQ
      refine ⟨hBne.mono Finset.subset_union_right, hsum, ?_⟩
      intro S hSsub hSne hSsum
      let A' : Finset ι := S ∩ A
      let B' : Finset ι := S ∩ B
      have hA'sub : A' ⊆ A := Finset.inter_subset_right
      have hB'sub : B' ⊆ B := Finset.inter_subset_right
      have hS_eq : S = A' ∪ B' := by
        ext i
        simp only [A', B', Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hi
          rcases Finset.mem_union.mp (hSsub hi) with h1 | h2
          · exact Or.inl ⟨hi, h1⟩
          · exact Or.inr ⟨hi, h2⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      have hdisj' : Disjoint A' B' := hdisj.mono hA'sub hB'sub
      have hsplit' : (∑ i ∈ A', f i) + (∑ i ∈ B', f i) = 0 := by
        rw [← Finset.sum_union hdisj', ← hS_eq, hSsum]
      have hB'ne : B'.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hA'eq : S = A' := by rw [hS_eq, hempty, Finset.union_empty]
        have hA'ne : A'.Nonempty := hA'eq ▸ hSne
        have hpos : 0 < ∑ i ∈ A', w (f i) :=
          Finset.sum_pos (fun i hi => (hA i (hA'sub hi)).1) hA'ne
        have hzero : ∑ i ∈ A', w (f i) = 0 := by
          rw [← map_sum, ← hA'eq, hSsum, map_zero]
        linarith
      have hA'sum_g : ∑ i ∈ A', f i = (A'.card : ℤ) • g := by
        calc ∑ i ∈ A', f i = ∑ _i ∈ A', g := Finset.sum_congr rfl (fun i hi => hAg i (hA'sub hi))
          _ = A'.card • g := by simp
          _ = (A'.card : ℤ) • g := by simp
      have hB'π : ∑ i ∈ B', π (f i) = 0 := by
        rw [← map_sum, eq_neg_of_add_eq_zero_right hsplit', map_neg, hA'sum_g, map_zsmul, hπg,
          smul_zero, neg_zero]
      have hB'eq : B' = B := hminQ.2.2 B' hB'sub hB'ne hB'π
      have hA'w_eq : ∑ i ∈ A', w (f i) = P := by
        have hw := congrArg w hsplit'
        simp only [map_add, map_sum, map_zero] at hw
        rw [hB'eq, hsumBw] at hw
        linarith
      have hdiff_zero : ∑ i ∈ A \ A', w (f i) = 0 := by
        have hpart := Finset.sum_sdiff (f := fun i => w (f i)) hA'sub
        linarith [hsumAw, hA'w_eq]
      have hA'eq : A' = A := by
        apply Finset.Subset.antisymm hA'sub
        rw [← Finset.sdiff_eq_empty_iff_subset]
        by_contra hne
        have hpos : 0 < ∑ i ∈ A \ A', w (f i) :=
          Finset.sum_pos (fun i hi => (hA i (Finset.mem_sdiff.mp hi).1).1)
            (Finset.nonempty_iff_ne_empty.mpr hne)
        linarith
      rw [hS_eq, hA'eq, hB'eq]
  -- Part 2
  · intro hmin hcapQ hcont hbound1
    -- Helper: given t ⊆ A, R = A \ t, and assignment of R into B with nonpos sums, B.card ≤ d and B is minimal
    have hassign_rigidity : ∀ (t : Finset ι) (c : ℤ), t ⊆ A → 0 ≤ c →
        (∑ i ∈ t, f i) = c • g →
        (∀ j : ℤ, 0 ≤ j → j ≤ c → ∃ v ⊆ t, (∑ i ∈ v, f i) = j • g) →
        ∀ (assign : ι → ι),
          (∀ i ∈ A \ t, assign i ∈ B) →
          (∀ b ∈ B, w (f b) + ∑ i ∈ (A \ t).filter (fun i => assign i = b), w (f i) ≤ 0) →
          B.card ≤ d := by
      intro t c htsub hc htsum htreal assign hass_mem hass_le
      let R : Finset ι := A \ t
      let S_of : ι → Finset ι := fun b => insert b (R.filter (fun i => assign i = b))
      let u : ι → Q := fun b => ∑ x ∈ S_of b, π (f x)
      have hS_disj : Set.PairwiseDisjoint (B : Set ι) S_of := by
        intro b₁ hb₁ b₂ hb₂ hne
        change Disjoint (S_of b₁) (S_of b₂)
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [S_of, Finset.mem_insert, Finset.mem_filter] at hx₁ hx₂
        rcases hx₁ with rfl | ⟨hxR, ha₁⟩ <;> rcases hx₂ with rfl | ⟨hxR', ha₂⟩
        · exact hne rfl
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hxR').1 hb₁
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hxR).1 hb₂
        · exact hne (ha₁.symm.trans ha₂)
      have hS_union : B.biUnion S_of = R ∪ B := by
        ext x
        simp only [Finset.mem_biUnion, S_of, Finset.mem_insert, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨b, hb, rfl | ⟨hxR, _⟩⟩
          · exact Or.inr hb
          · exact Or.inl hxR
        · rintro (hxR | hxB)
          · exact ⟨assign x, hass_mem x hxR, Or.inr ⟨hxR, rfl⟩⟩
          · exact ⟨x, hxB, Or.inl rfl⟩
      have hsum_RB_f : ∑ x ∈ R ∪ B, f x = (-c) • g := by
        have hdisj_tR : Disjoint t R := Finset.disjoint_sdiff
        have hdisj_tRB : Disjoint t (R ∪ B) := Finset.disjoint_union_right.mpr ⟨hdisj_tR, hdisj.mono_left htsub⟩
        have hpart : t ∪ (R ∪ B) = A ∪ B := by
          rw [← Finset.union_assoc, Finset.union_sdiff_of_subset htsub]
        have h1 : (∑ x ∈ t, f x) + (∑ x ∈ R ∪ B, f x) = 0 := by
          rw [← Finset.sum_union hdisj_tRB, hpart, hsum]
        rw [htsum] at h1
        rw [neg_zsmul]
        exact eq_neg_of_add_eq_zero_right h1
      have hsum_Bu : ∑ b ∈ B, u b = 0 := by
        calc ∑ b ∈ B, u b
            = ∑ x ∈ B.biUnion S_of, π (f x) := (Finset.sum_biUnion hS_disj).symm
          _ = ∑ x ∈ R ∪ B, π (f x) := by rw [hS_union]
          _ = π (∑ x ∈ R ∪ B, f x) := (map_sum _ _ _).symm
          _ = π ((-c) • g) := by rw [hsum_RB_f]
          _ = 0 := by rw [map_zsmul, hπg, smul_zero]
      rcases exists_minimal_subset u B hBne hsum_Bu with ⟨B', hB'sub, hB'ne, hB'sum, hB'min⟩
      have hB'card : B'.card ≤ d := hcapQ ι B' u ⟨hB'ne, hB'sum, hB'min⟩
      let S : Finset ι := B'.biUnion S_of
      have hS_sub_RB : S ⊆ R ∪ B := by
        rw [← hS_union]
        exact Finset.biUnion_subset_biUnion_of_subset_left _ hB'sub
      have hS_ne : S.Nonempty := by
        rcases hB'ne with ⟨b, hb⟩
        exact ⟨b, Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_insert_self _ _⟩⟩
      have hS_π : π (∑ x ∈ S, f x) = 0 := by
        rw [map_sum]
        calc ∑ x ∈ S, π (f x)
            = ∑ b ∈ B', u b := Finset.sum_biUnion (hS_disj.subset hB'sub)
          _ = 0 := hB'sum
      rcases (hker _).mp hS_π with ⟨j, hj⟩
      have hSw_le : ∀ b ∈ B, ∑ x ∈ S_of b, w (f x) ≤ 0 := by
        intro b hb
        have hnot : b ∉ R.filter (fun i => assign i = b) := by
          intro hmem
          exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).1 hb
        change ∑ x ∈ insert b (R.filter (fun i => assign i = b)), w (f x) ≤ 0
        rw [Finset.sum_insert hnot]
        exact hass_le b hb
      have hS_w_nonpos : ∑ x ∈ S, w (f x) ≤ 0 := by
        calc ∑ x ∈ S, w (f x)
            = ∑ b ∈ B', ∑ x ∈ S_of b, w (f x) := Finset.sum_biUnion (hS_disj.subset hB'sub)
          _ ≤ 0 := Finset.sum_nonpos (fun b hb => hSw_le b (hB'sub hb))
      have hcompl_eq : (R ∪ B) \ S = (B \ B').biUnion S_of := by
        ext x
        simp only [Finset.mem_sdiff, S, Finset.mem_biUnion]
        constructor
        · rintro ⟨hx, hnot⟩
          rw [← hS_union, Finset.mem_biUnion] at hx
          rcases hx with ⟨b, hb, hxb⟩
          exact ⟨b, ⟨hb, fun hb' => hnot ⟨b, hb', hxb⟩⟩, hxb⟩
        · rintro ⟨b, ⟨hb, hb'⟩, hxb⟩
          refine ⟨?_, ?_⟩
          · rw [← hS_union, Finset.mem_biUnion]; exact ⟨b, hb, hxb⟩
          · rintro ⟨b₂, hb₂, hxb₂⟩
            have hbeq : b = b₂ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj hb (hB'sub hb₂) hne) hxb hxb₂
            exact hb' (hbeq ▸ hb₂)
      have hcompl_w_nonpos : ∑ x ∈ (R ∪ B) \ S, w (f x) ≤ 0 := by
        rw [hcompl_eq]
        calc ∑ x ∈ (B \ B').biUnion S_of, w (f x)
            = ∑ b ∈ B \ B', ∑ x ∈ S_of b, w (f x) :=
              Finset.sum_biUnion (hS_disj.subset Finset.sdiff_subset)
          _ ≤ 0 := Finset.sum_nonpos (fun b hb => hSw_le b (Finset.mem_sdiff.mp hb).1)
      have hRB_w : ∑ x ∈ R ∪ B, w (f x) = -c * w g := by
        rw [← map_sum, hsum_RB_f, map_zsmul, zsmul_eq_mul]
        exact rfl
      have hj_w : ∑ x ∈ S, w (f x) = j * w g := by
        rw [← map_sum, hj, map_zsmul, zsmul_eq_mul]
        exact rfl
      have hpart_w : ∑ x ∈ (R ∪ B) \ S, w (f x) + ∑ x ∈ S, w (f x) = ∑ x ∈ R ∪ B, w (f x) :=
        Finset.sum_sdiff hS_sub_RB
      have hj_le0 : j ≤ 0 := by nlinarith only [hwg, hj_w, hS_w_nonpos]
      have hnegj_le : -j ≤ c := by nlinarith only [hwg, hj_w, hRB_w, hpart_w, hcompl_w_nonpos]
      rcases htreal (-j) (by omega) hnegj_le with ⟨v, hvsub, hvsum⟩
      have hdisj_vS : Disjoint v S :=
        (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdisj.mono_left htsub⟩).mono hvsub hS_sub_RB
      have hvS_sub : v ∪ S ⊆ A ∪ B :=
        Finset.union_subset (hvsub.trans (htsub.trans Finset.subset_union_left))
          (hS_sub_RB.trans (Finset.union_subset_union Finset.sdiff_subset Finset.Subset.rfl))
      have hvS_sum : ∑ x ∈ v ∪ S, f x = 0 := by
        rw [Finset.sum_union hdisj_vS, hvsum, hj, neg_zsmul, neg_add_cancel]
      have hvS_eq : v ∪ S = A ∪ B :=
        hmin.2.2 (v ∪ S) hvS_sub (hS_ne.mono Finset.subset_union_right) hvS_sum
      have hB_eq : B' = B := by
        apply Finset.Subset.antisymm hB'sub
        intro b hb
        have hmem : b ∈ v ∪ S := hvS_eq ▸ Finset.mem_union_right A hb
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact absurd (Finset.disjoint_left.mp hdisj (htsub (hvsub h1)) hb) id
        · rcases Finset.mem_biUnion.mp h2 with ⟨b₂, hb₂, hxb₂⟩
          simp only [S_of, Finset.mem_insert, Finset.mem_filter] at hxb₂
          rcases hxb₂ with rfl | ⟨hxR, _⟩
          · exact hb₂
          · exact absurd (Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hxR).1 hb) id
      rw [← hB_eq]
      exact hB'card
    -- Prove B.card ≤ d using hcont at E = ∅ and greedy assignment
    have hBle : B.card ≤ d := by
      rcases hcont ∅ (Finset.empty_subset A) (by simp) (by simp) with
        ⟨t, ht, c, hc, htsum, htreal, hRzsf⟩
      have htsub : t ⊆ A := by simpa using ht
      have hRzsf' : ∀ v ⊆ A \ t, v.Nonempty → (∑ i ∈ v, π (f i)) ≠ 0 := by simpa using hRzsf
      have hRcard : (A \ t).card + 1 ≤ d := exists_zsf_card_le hcapQ (fun i => π (f i)) (A \ t) hRzsf'
      -- Greedy assignment of R = A \ t to B
      have hgreedy : ∀ (R' : Finset ι), R' ⊆ A \ t →
          ∃ assign : ι → ι, (∀ i ∈ R', assign i ∈ B) ∧
            ∀ b ∈ B, w (f b) + ∑ i ∈ R'.filter (fun i => assign i = b), w (f i) ≤ 0 := by
        intro R' hR'sub
        induction R' using Finset.induction_on with
        | empty =>
          exact ⟨id, by simp, fun b hb => by simp [le_of_lt (hB b hb).2]⟩
        | insert x R'' hx ih =>
          have hR''sub : R'' ⊆ A \ t := (Finset.subset_insert x R'').trans hR'sub
          rcases ih hR''sub with ⟨assign, hmem, hle⟩
          have hfit : ∃ b ∈ B, w (f b) + ∑ i ∈ R''.filter (fun i => assign i = b), w (f i) + w (f x) ≤ 0 := by
            by_contra hno
            push Not at hno
            have hrem : ∀ b ∈ B, -(w (f b) + ∑ i ∈ R''.filter (fun i => assign i = b), w (f i)) ≤ p - 1 := by
              intro b hb
              have h1 := hno b hb
              have h2 := (hA x (Finset.mem_sdiff.mp (hR'sub (Finset.mem_insert_self x R''))).1).2
              linarith
            have hsum_rem : ∑ b ∈ B, -(w (f b) + ∑ i ∈ R''.filter (fun i => assign i = b), w (f i)) ≤
                (B.card : ℤ) * (p - 1) := by
              calc ∑ b ∈ B, -(w (f b) + ∑ i ∈ R''.filter (fun i => assign i = b), w (f i))
                  ≤ ∑ _b ∈ B, (p - 1) := Finset.sum_le_sum hrem
                _ = (B.card : ℤ) * (p - 1) := by simp; ring
            have hsum_ass : ∑ b ∈ B, ∑ i ∈ R''.filter (fun i => assign i = b), w (f i) =
                ∑ i ∈ R'', w (f i) := Finset.sum_fiberwise_of_maps_to (fun i hi => hmem i hi) _
            have hR''_w : ∑ i ∈ R'', w (f i) ≤ (R''.card : ℤ) * p := by
              calc ∑ i ∈ R'', w (f i)
                  ≤ ∑ _i ∈ R'', p := Finset.sum_le_sum (fun i hi =>
                    (hA i (Finset.mem_sdiff.mp (hR''sub hi)).1).2)
                _ = (R''.card : ℤ) * p := by simp
            have hR''_card : R''.card + 1 ≤ (A \ t).card := by
              have := Finset.card_le_card hR'sub
              rw [Finset.card_insert_of_notMem hx] at this
              exact this
            have hBcard_ge1 : (1 : ℤ) ≤ (B.card : ℤ) := by
              exact_mod_cast Finset.card_pos.mpr hBne
            have hlhs : P - ∑ i ∈ R'', w (f i) ≤ (B.card : ℤ) * (p - 1) := by
              calc P - ∑ i ∈ R'', w (f i)
                  = -(∑ b ∈ B, w (f b)) - ∑ b ∈ B, ∑ i ∈ R''.filter (fun i => assign i = b), w (f i) := by
                    rw [hP, hsum_ass]
                _ = ∑ b ∈ B, -(w (f b) + ∑ i ∈ R''.filter (fun i => assign i = b), w (f i)) := by
                    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]; ring
                _ ≤ (B.card : ℤ) * (p - 1) := hsum_rem
            have hmax_le : p * ((B.card : ℤ) + (d : ℤ) - 2) < P :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hp)) hbound1
            have hR''_int : (R''.card : ℤ) ≤ (d : ℤ) - 2 := by omega
            nlinarith only [hlhs, hR''_w, hR''_int, hmax_le, hBcard_ge1, hp]
          rcases hfit with ⟨b₀, hb₀, hfit_le⟩
          refine ⟨Function.update assign x b₀, ?_, ?_⟩
          · intro i hi
            by_cases hix : i = x
            · subst hix; simp [hb₀]
            · simp only [Function.update_of_ne hix]
              exact hmem i (Finset.mem_of_mem_insert_of_ne hi hix)
          · intro b hb
            have hf_eq : (insert x R'').filter (fun i => Function.update assign x b₀ i = b) =
                if b = b₀ then insert x (R''.filter (fun i => assign i = b))
                else R''.filter (fun i => assign i = b) := by
              split_ifs with hbb₀
              · subst hbb₀
                ext i
                simp only [Finset.mem_filter, Finset.mem_insert, Function.update_apply]
                constructor
                · rintro ⟨rfl | hi, hup⟩
                  · exact Or.inl rfl
                  · right
                    have hne : i ≠ x := fun h => hx (h ▸ hi)
                    simp only [hne, ↓reduceIte] at hup
                    exact ⟨hi, hup⟩
                · rintro (rfl | ⟨hi, ha⟩)
                  · exact ⟨Or.inl rfl, by simp⟩
                  · have hne : i ≠ x := fun h => hx (h ▸ hi)
                    exact ⟨Or.inr hi, by simp [hne, ha]⟩
              · ext i
                simp only [Finset.mem_filter, Finset.mem_insert, Function.update_apply]
                constructor
                · rintro ⟨rfl | hi, hup⟩
                  · simp at hup; exact absurd hup.symm hbb₀
                  · have hne : i ≠ x := fun h => hx (h ▸ hi)
                    simp only [hne, ↓reduceIte] at hup
                    exact ⟨hi, hup⟩
                · rintro ⟨hi, ha⟩
                  have hne : i ≠ x := fun h => hx (h ▸ hi)
                  exact ⟨Or.inr hi, by simp [hne, ha]⟩
            rw [hf_eq]
            split_ifs with hbb₀
            · subst hbb₀
              have hnot : x ∉ R''.filter (fun i => assign i = b) :=
                fun h => hx (Finset.mem_filter.mp h).1
              rw [Finset.sum_insert hnot]
              linarith
            · exact hle b hb
      rcases hgreedy (A \ t) Finset.Subset.rfl with ⟨assign, hmem, hle⟩
      exact hassign_rigidity t c htsub hc htsum htreal assign hmem hle
    refine ⟨hBle, ?_⟩
    -- Part 2b
    intro hcapAll hbound2
    have hP_le_Br : P ≤ (B.card : ℤ) * r := by
      calc P = ∑ i ∈ B, -w (f i) := by rw [hP, Finset.sum_neg_distrib]
        _ ≤ ∑ _i ∈ B, r := Finset.sum_le_sum (fun i hi => by linarith [(hB i hi).1])
        _ = (B.card : ℤ) * r := by simp
    have hBcard_eq : B.card = d := by
      have : (d : ℤ) - 1 < (B.card : ℤ) := by nlinarith only [hbound2, hP_le_Br, hp, hr]
      omega
    have hB_heavy : ∀ b ∈ B, p ≤ -w (f b) := by
      intro b hb
      have hrest : ∑ i ∈ B.erase b, -w (f i) ≤ ((B.card - 1 : ℕ) : ℤ) * r := by
        calc ∑ i ∈ B.erase b, -w (f i)
            ≤ ∑ _i ∈ B.erase b, r := Finset.sum_le_sum (fun i hi =>
              by linarith [(hB i (Finset.mem_of_mem_erase hi)).1])
          _ = ((B.erase b).card : ℤ) * r := by simp
          _ = ((B.card - 1 : ℕ) : ℤ) * r := by rw [Finset.card_erase_of_mem hb]
      have hsplit : -w (f b) + ∑ i ∈ B.erase b, -w (f i) = P := by
        rw [Finset.add_sum_erase B (fun i => -w (f i)) hb, hP, Finset.sum_neg_distrib]
      have hd_pos : 1 ≤ d := by
        have := Finset.card_pos.mpr hBne
        omega
      have hcast : ((B.card - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      rw [hcast] at hrest
      linarith
    -- Show ∀ i ∈ A, π (f i) = 0
    have hall_ker : ∀ i ∈ A, π (f i) = 0 := by
      intro e he
      by_contra hπe
      -- d ≥ 2 since cap Q with d = 1 forces Q to be trivial
      have hd_ge2 : 2 ≤ d := by
        have hd_ge1 : 1 ≤ d := by have := Finset.card_pos.mpr hBne; omega
        by_contra hlt
        have hd1 : d = 1 := by omega
        let s2 : Finset Bool := {false, true}
        let u2 : Bool → Q := fun b => if b then -π (f e) else π (f e)
        have hmin2 : minimal Q Bool u2 s2 := by
          refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
          · simp [s2, u2]
          · intro v hv hvne hvsum
            by_cases hf : false ∈ v <;> by_cases ht : true ∈ v
            · ext b; cases b <;> simp [s2, hf, ht]
            · have hv_eq : v = {false} := by ext b; cases b <;> simp [hf, ht]
              rw [hv_eq] at hvsum; simp [u2] at hvsum; exact absurd hvsum hπe
            · have hv_eq : v = {true} := by ext b; cases b <;> simp [hf, ht]
              rw [hv_eq] at hvsum; simp [u2] at hvsum; exact absurd hvsum hπe
            · rcases hvne with ⟨b, hb⟩; cases b <;> contradiction
        have hle := hcapQ Bool s2 u2 hmin2
        have hcard2 : s2.card = 2 := by simp [s2]
        omega
      -- At most one element of B has -w (f b) < 2 * p
      have huniq_light : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
          -w (f b₁) < 2 * p → 2 * p ≤ -w (f b₂) := by
        intro b₁ hb₁ b₂ hb₂ hne hb₁_lt
        by_contra hb₂_lt
        push Not at hb₂_lt
        let Brest : Finset ι := (B.erase b₁).erase b₂
        have hb₂_in : b₂ ∈ B.erase b₁ := Finset.mem_erase.mpr ⟨hne.symm, hb₂⟩
        have hrest_le : ∑ b ∈ Brest, -w (f b) ≤ ((d : ℤ) - 2) * r := by
          have hcard : Brest.card = d - 2 := by
            rw [Finset.card_erase_of_mem hb₂_in, Finset.card_erase_of_mem hb₁, hBcard_eq]; omega
          calc ∑ b ∈ Brest, -w (f b)
              ≤ ∑ _b ∈ Brest, r := Finset.sum_le_sum (fun b hb => by
                have hbB : b ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
                linarith [(hB b hbB).1])
            _ = (Brest.card : ℤ) * r := by simp
            _ = ((d : ℤ) - 2) * r := by rw [hcard]; congr 1; omega
        have hP_split : P = -w (f b₁) + (-w (f b₂) + ∑ b ∈ Brest, -w (f b)) := by
          rw [hP, ← Finset.sum_neg_distrib]
          rw [← Finset.add_sum_erase B (fun b => -w (f b)) hb₁,
            ← Finset.add_sum_erase (B.erase b₁) (fun b => -w (f b)) hb₂_in]
        have hmax_r : p * (3 * (d : ℤ) - 2) < P :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hp)) hbound1
        have hP_ub : P ≤ 4 * p - 2 + ((d : ℤ) - 2) * r := by linarith
        have hr_ub : r ≤ 3 * p - 2 := by nlinarith only [hbound2, hP_ub]
        have hd_ge2z : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_ge2
        nlinarith only [hP_ub, hr_ub, hmax_r, hd_ge2z]
      -- Choose b_light ∈ B minimizing -w (f b)
      rcases Finset.exists_min_image B (fun b => -w (f b)) hBne with ⟨b_light, hb_light, hmin_bl⟩
      have hother_2p : ∀ b ∈ B.erase b_light, 2 * p ≤ -w (f b) := by
        intro b hb
        have hb_mem : b ∈ B := Finset.mem_of_mem_erase hb
        have hne : b_light ≠ b := (Finset.mem_erase.mp hb).1.symm
        by_cases hbl : -w (f b_light) < 2 * p
        · exact huniq_light b_light hb_light b hb_mem hne hbl
        · push Not at hbl
          exact le_trans hbl (hmin_bl b hb_mem)
      -- Apply hcont to E = {e}
      rcases hcont {e} (Finset.singleton_subset_iff.mpr he) (by simp)
          (by intro i hi; rw [Finset.mem_singleton.mp hi]; exact hπe) with
        ⟨t, ht, c, hc, htsum, htreal, hRzsf⟩
      let R : Finset ι := (A \ {e}) \ t
      have hRcard : R.card + 1 ≤ d := exists_zsf_card_le hcapQ (fun i => π (f i)) R hRzsf
      have hB_er_card : (B.erase b_light).card = d - 1 := by
        rw [Finset.card_erase_of_mem hb_light, hBcard_eq]
      have hR_le_Ber : R.card ≤ (B.erase b_light).card := by omega
      -- Assign R injectively into B.erase b_light
      have hexists_inj : ∀ (R' : Finset ι), R'.card ≤ (B.erase b_light).card →
          ∃ assign : ι → ι, (∀ i ∈ R', assign i ∈ B.erase b_light) ∧
            Set.InjOn assign (R' : Set ι) := by
        intro R'
        induction R' using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨id, by simp, by simp [Set.InjOn]⟩
        | insert x R'' hx ih =>
          intro hcard
          rw [Finset.card_insert_of_notMem hx] at hcard
          rcases ih (by omega) with ⟨assign, hmem, hinj⟩
          have himg_card : (R''.image assign).card < (B.erase b_light).card := by
            rw [Finset.card_image_of_injOn hinj]; omega
          have hne_sdiff : ((B.erase b_light) \ R''.image assign).Nonempty := by
            apply Finset.nonempty_iff_ne_empty.mpr
            intro hempty
            have hsub := Finset.sdiff_eq_empty_iff_subset.mp hempty
            have := Finset.card_le_card hsub
            omega
          rcases hne_sdiff with ⟨b₀, hb₀⟩
          have hb₀_mem : b₀ ∈ B.erase b_light := (Finset.mem_sdiff.mp hb₀).1
          have hb₀_not : b₀ ∉ R''.image assign := (Finset.mem_sdiff.mp hb₀).2
          refine ⟨Function.update assign x b₀, ?_, ?_⟩
          · intro i hi
            by_cases hix : i = x
            · subst hix; simp [hb₀_mem]
            · simp only [Function.update_of_ne hix]
              exact hmem i (Finset.mem_of_mem_insert_of_ne hi hix)
          · intro i₁ hi₁ i₂ hi₂ heq
            by_cases h1 : i₁ = x <;> by_cases h2 : i₂ = x
            · exact h1.trans h2.symm
            · subst h1
              simp only [Function.update_self, Function.update_of_ne h2] at heq
              have hi₂' : i₂ ∈ R'' := Finset.mem_of_mem_insert_of_ne hi₂ h2
              exact absurd (Finset.mem_image.mpr ⟨i₂, hi₂', heq.symm⟩) hb₀_not
            · subst h2
              simp only [Function.update_self, Function.update_of_ne h1] at heq
              have hi₁' : i₁ ∈ R'' := Finset.mem_of_mem_insert_of_ne hi₁ h1
              exact absurd (Finset.mem_image.mpr ⟨i₁, hi₁', heq⟩) hb₀_not
            · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at heq
              exact hinj (Finset.mem_of_mem_insert_of_ne hi₁ h1)
                (Finset.mem_of_mem_insert_of_ne hi₂ h2) heq
      rcases hexists_inj R hR_le_Ber with ⟨assign, hass_mem, hass_inj⟩
      let S_of : ι → Finset ι := fun b => insert b (R.filter (fun i => assign i = b))
      have htsub : t ⊆ A := ht.trans Finset.sdiff_subset
      have he_not_t : e ∉ t := fun hmem => by
        have := ht hmem; simp at this
      have hR_sub_A : R ⊆ A := Finset.sdiff_subset.trans Finset.sdiff_subset
      have he_not_R : e ∉ R := fun hmem => by
        have := (Finset.mem_sdiff.mp hmem).1; simp at this
      have hdisj_tR : Disjoint t R :=
        Finset.disjoint_left.mpr (fun i hit hiR => (Finset.mem_sdiff.mp hiR).2 hit)
      have hA_eq : A = t ∪ (insert e R) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_insert, R, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro hi
          by_cases hit : i ∈ t
          · exact Or.inl hit
          · by_cases hie : i = e
            · exact Or.inr (Or.inl hie)
            · exact Or.inr (Or.inr ⟨⟨hi, hie⟩, hit⟩)
        · rintro (hit | rfl | ⟨⟨hi, _⟩, _⟩)
          · exact htsub hit
          · exact he
          · exact hi
      have hS_disj : Set.PairwiseDisjoint (B : Set ι) S_of := by
        intro b₁ hb₁ b₂ hb₂ hne
        change Disjoint (S_of b₁) (S_of b₂)
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [S_of, Finset.mem_insert, Finset.mem_filter] at hx₁ hx₂
        rcases hx₁ with rfl | ⟨hxR, ha₁⟩ <;> rcases hx₂ with rfl | ⟨hxR', ha₂⟩
        · exact hne rfl
        · exact Finset.disjoint_left.mp hdisj (hR_sub_A hxR') hb₁
        · exact Finset.disjoint_left.mp hdisj (hR_sub_A hxR) hb₂
        · exact hne (ha₁.symm.trans ha₂)
      have hS_union : B.biUnion S_of = R ∪ B := by
        ext x
        simp only [Finset.mem_biUnion, S_of, Finset.mem_insert, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨b, hb, rfl | ⟨hxR, _⟩⟩
          · exact Or.inr hb
          · exact Or.inl hxR
        · rintro (hxR | hxB)
          · exact ⟨assign x, Finset.mem_of_mem_erase (hass_mem x hxR), Or.inr ⟨hxR, rfl⟩⟩
          · exact ⟨x, hxB, Or.inl rfl⟩
      have hS_w_le : ∀ b ∈ B, ∑ x ∈ S_of b, w (f x) ≤ -p := by
        intro b hb
        have hnot : b ∉ R.filter (fun i => assign i = b) := fun hmem =>
          Finset.disjoint_left.mp hdisj (hR_sub_A (Finset.mem_filter.mp hmem).1) hb
        change ∑ x ∈ insert b (R.filter (fun i => assign i = b)), w (f x) ≤ -p
        rw [Finset.sum_insert hnot]
        by_cases hbl : b = b_light
        · subst hbl
          have hfilt_empty : R.filter (fun i => assign i = b) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i hi heq
            exact (Finset.mem_erase.mp (hass_mem i hi)).1 heq
          rw [hfilt_empty, Finset.sum_empty, add_zero]
          linarith [hB_heavy b hb]
        · have h2p : 2 * p ≤ -w (f b) := hother_2p b (Finset.mem_erase.mpr ⟨hbl, hb⟩)
          have hcard_le1 : (R.filter (fun i => assign i = b)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro i₁ hi₁ i₂ hi₂
            have h1 := Finset.mem_filter.mp hi₁
            have h2 := Finset.mem_filter.mp hi₂
            exact hass_inj h1.1 h2.1 (h1.2.trans h2.2.symm)
          have hfilt_w : ∑ x ∈ R.filter (fun i => assign i = b), w (f x) ≤ p := by
            calc ∑ x ∈ R.filter (fun i => assign i = b), w (f x)
                ≤ ∑ _x ∈ R.filter (fun i => assign i = b), p := Finset.sum_le_sum (fun x hx =>
                  (hA x (hR_sub_A (Finset.mem_filter.mp hx).1)).2)
              _ = ((R.filter (fun i => assign i = b)).card : ℤ) * p := by simp
              _ ≤ 1 * p := by nlinarith only [hp, hcard_le1]
              _ = p := one_mul p
          linarith
      -- Build the (d + 1)-element zero-sum sequence in Q: none ↦ π(f e), some b ↦ π(∑ S_of b, f)
      let all_opt : Finset (Option ι) := insert none (B.image some)
      let setOf : Option ι → Finset ι := fun o =>
        match o with
        | none => {e}
        | some b => S_of b
      let u : Option ι → Q := fun o => ∑ x ∈ setOf o, π (f x)
      have hnone_notin : none ∉ B.image some := by simp
      have hset_disj : Set.PairwiseDisjoint (all_opt : Set (Option ι)) setOf := by
        intro o₁ ho₁ o₂ ho₂ hne
        change Disjoint (setOf o₁) (setOf o₂)
        cases o₁ with
        | none =>
          cases o₂ with
          | none => exact absurd rfl hne
          | some b =>
            have hbB : b ∈ B := by simpa [all_opt] using ho₂
            change Disjoint {e} (S_of b)
            rw [Finset.disjoint_singleton_left]
            simp only [S_of, Finset.mem_insert, Finset.mem_filter]
            rintro (rfl | ⟨heR, _⟩)
            · exact Finset.disjoint_left.mp hdisj he hbB
            · exact he_not_R heR
        | some b₁ =>
          cases o₂ with
          | none =>
            have hb₁B : b₁ ∈ B := by simpa [all_opt] using ho₁
            change Disjoint (S_of b₁) {e}
            rw [Finset.disjoint_singleton_right]
            simp only [S_of, Finset.mem_insert, Finset.mem_filter]
            rintro (rfl | ⟨heR, _⟩)
            · exact Finset.disjoint_left.mp hdisj he hb₁B
            · exact he_not_R heR
          | some b₂ =>
            have hb₁B : b₁ ∈ B := by simpa [all_opt] using ho₁
            have hb₂B : b₂ ∈ B := by simpa [all_opt] using ho₂
            have hbne : b₁ ≠ b₂ := fun h => hne (congrArg some h)
            exact hS_disj hb₁B hb₂B hbne
      have hall_union : all_opt.biUnion setOf = insert e (R ∪ B) := by
        ext x
        simp only [Finset.mem_biUnion, all_opt, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨o, rfl | ⟨b, hb, rfl⟩, hx⟩
          · left; simpa [setOf] using hx
          · right
            rw [← hS_union]
            exact Finset.mem_biUnion.mpr ⟨b, hb, hx⟩
        · rintro (rfl | hxRB)
          · exact ⟨none, Or.inl rfl, by simp [setOf]⟩
          · rw [← hS_union] at hxRB
            rcases Finset.mem_biUnion.mp hxRB with ⟨b, hb, hxb⟩
            exact ⟨some b, Or.inr ⟨b, hb, rfl⟩, hxb⟩
      have hdisj_t_rest : Disjoint t (insert e (R ∪ B)) := by
        rw [Finset.disjoint_insert_right, Finset.disjoint_union_right]
        exact ⟨he_not_t, hdisj_tR, hdisj.mono_left htsub⟩
      have hpart_all : t ∪ insert e (R ∪ B) = A ∪ B := by
        rw [hA_eq]; ext x; simp [or_left_comm]
      have hsum_rest_f : ∑ x ∈ insert e (R ∪ B), f x = (-c) • g := by
        have h1 : (∑ x ∈ t, f x) + (∑ x ∈ insert e (R ∪ B), f x) = 0 := by
          rw [← Finset.sum_union hdisj_t_rest, hpart_all, hsum]
        rw [htsum] at h1
        rw [neg_zsmul]
        exact eq_neg_of_add_eq_zero_right h1
      have hsum_all_u : ∑ o ∈ all_opt, u o = 0 := by
        calc ∑ o ∈ all_opt, u o
            = ∑ x ∈ all_opt.biUnion setOf, π (f x) := (Finset.sum_biUnion hset_disj).symm
          _ = ∑ x ∈ insert e (R ∪ B), π (f x) := by rw [hall_union]
          _ = π (∑ x ∈ insert e (R ∪ B), f x) := (map_sum _ _ _).symm
          _ = π ((-c) • g) := by rw [hsum_rest_f]
          _ = 0 := by rw [map_zsmul, hπg, smul_zero]
      have hcard_all : all_opt.card = d + 1 := by
        change (insert none (B.image some)).card = d + 1
        rw [Finset.card_insert_of_notMem hnone_notin,
          Finset.card_image_of_injective _ (fun a b h => Option.some.inj h), hBcard_eq]
      -- Since all_opt.card = d + 1 > d, by hcapQ it is not minimal
      have hnot_min : ¬ (∀ v ⊆ all_opt, v.Nonempty → (∑ o ∈ v, u o) = 0 → v = all_opt) := by
        intro hmin_all
        have := hcapQ (Option ι) all_opt u ⟨Finset.insert_nonempty _ _, hsum_all_u, hmin_all⟩
        omega
      push Not at hnot_min
      rcases hnot_min with ⟨v₀, hv₀sub, hv₀ne, hv₀sum, hv₀neq⟩
      have hcompl_ne : (all_opt \ v₀).Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro hempty
        exact hv₀neq (Finset.Subset.antisymm hv₀sub (Finset.sdiff_eq_empty_iff_subset.mp hempty))
      have hcompl_sum : ∑ o ∈ all_opt \ v₀, u o = 0 := by
        have hpart := Finset.sum_sdiff (f := u) hv₀sub
        rw [hv₀sum, add_zero, hsum_all_u] at hpart
        exact hpart
      -- Pick M to be the side containing none, M' the other side
      have hsplit_pair : ∃ M ⊆ all_opt, none ∈ M ∧ M.Nonempty ∧ (all_opt \ M).Nonempty ∧
          (∑ o ∈ M, u o) = 0 ∧ (∑ o ∈ all_opt \ M, u o) = 0 := by
        by_cases hn : none ∈ v₀
        · exact ⟨v₀, hv₀sub, hn, hv₀ne, hcompl_ne, hv₀sum, hcompl_sum⟩
        · refine ⟨all_opt \ v₀, Finset.sdiff_subset, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hn⟩,
            hcompl_ne, ?_, hcompl_sum, ?_⟩
          · rw [Finset.sdiff_sdiff_eq_self hv₀sub]; exact hv₀ne
          · rw [Finset.sdiff_sdiff_eq_self hv₀sub]; exact hv₀sum
      rcases hsplit_pair with ⟨M, hMsub, hMnone, hMne, hM'ne, hMsum, hM'sum⟩
      let M' : Finset (Option ι) := all_opt \ M
      have hM_has_some : (M.erase none).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hMeq : M = {none} := by rw [← Finset.insert_erase hMnone, hempty]; simp
        rw [hMeq, Finset.sum_singleton] at hMsum
        simp [u, setOf] at hMsum
        exact hπe hMsum
      have hMw_le : ∑ o ∈ M, ∑ x ∈ setOf o, w (f x) ≤ 0 := by
        rw [← Finset.add_sum_erase M (fun o => ∑ x ∈ setOf o, w (f x)) hMnone]
        rcases hM_has_some with ⟨o₀, ho₀⟩
        have hfirst : ∑ x ∈ setOf none, w (f x) ≤ p := by
          simp [setOf]; exact (hA e he).2
        have htail : ∑ o ∈ M.erase none, ∑ x ∈ setOf o, w (f x) ≤ -p := by
          rw [← Finset.add_sum_erase (M.erase none) (fun o => ∑ x ∈ setOf o, w (f x)) ho₀]
          have ho₀_le : ∑ x ∈ setOf o₀, w (f x) ≤ -p := by
            have ho₀_all : o₀ ∈ all_opt := hMsub (Finset.mem_of_mem_erase ho₀)
            have ho₀_ne : o₀ ≠ none := (Finset.mem_erase.mp ho₀).1
            cases o₀ with
            | none => exact absurd rfl ho₀_ne
            | some b =>
              have hbB : b ∈ B := by simpa [all_opt] using ho₀_all
              exact hS_w_le b hbB
          have hrest_le : ∑ o ∈ (M.erase none).erase o₀, ∑ x ∈ setOf o, w (f x) ≤ 0 :=
            Finset.sum_nonpos (fun o ho => by
              have ho_all : o ∈ all_opt := hMsub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ho))
              have ho_ne : o ≠ none := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ho)).1
              cases o with
              | none => exact absurd rfl ho_ne
              | some b =>
                have hbB : b ∈ B := by simpa [all_opt] using ho_all
                linarith [hS_w_le b hbB])
          linarith
        linarith
      have hM'w_le : ∑ o ∈ M', ∑ x ∈ setOf o, w (f x) ≤ 0 :=
        Finset.sum_nonpos (fun o ho => by
          have ho_all : o ∈ all_opt := (Finset.mem_sdiff.mp ho).1
          have ho_ne : o ≠ none := fun h => (Finset.mem_sdiff.mp ho).2 (h ▸ hMnone)
          cases o with
          | none => exact absurd rfl ho_ne
          | some b =>
            have hbB : b ∈ B := by simpa [all_opt] using ho_all
            linarith [hS_w_le b hbB])
      let S : Finset ι := M.biUnion setOf
      have hS_sub_rest : S ⊆ insert e (R ∪ B) := by
        rw [← hall_union]
        exact Finset.biUnion_subset_biUnion_of_subset_left _ hMsub
      have hS_ne : S.Nonempty := ⟨e, Finset.mem_biUnion.mpr ⟨none, hMnone, by simp [setOf]⟩⟩
      have hS_π : π (∑ x ∈ S, f x) = 0 := by
        rw [map_sum]
        calc ∑ x ∈ S, π (f x)
            = ∑ o ∈ M, u o := Finset.sum_biUnion (hset_disj.subset hMsub)
          _ = 0 := hMsum
      rcases (hker _).mp hS_π with ⟨j, hj⟩
      have hj_w : ∑ x ∈ S, w (f x) = j * w g := by
        rw [← map_sum, hj, map_zsmul, zsmul_eq_mul]
        exact rfl
      have hS_w : ∑ x ∈ S, w (f x) ≤ 0 := by
        rw [Finset.sum_biUnion (hset_disj.subset hMsub)]
        exact hMw_le
      have hrest_w : ∑ x ∈ insert e (R ∪ B), w (f x) = -c * w g := by
        rw [← map_sum, hsum_rest_f, map_zsmul, zsmul_eq_mul]
        exact rfl
      have hcompl_S_eq : insert e (R ∪ B) \ S = M'.biUnion setOf := by
        ext x
        simp only [Finset.mem_sdiff, S, Finset.mem_biUnion, M']
        constructor
        · rintro ⟨hx, hnot⟩
          rw [← hall_union, Finset.mem_biUnion] at hx
          rcases hx with ⟨o, ho, hxo⟩
          exact ⟨o, ⟨ho, fun hoM => hnot ⟨o, hoM, hxo⟩⟩, hxo⟩
        · rintro ⟨o, ⟨ho, hoM⟩, hxo⟩
          refine ⟨?_, ?_⟩
          · rw [← hall_union, Finset.mem_biUnion]; exact ⟨o, ho, hxo⟩
          · rintro ⟨o₂, ho₂, hxo₂⟩
            have hoeq : o = o₂ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hset_disj ho (hMsub ho₂) hne) hxo hxo₂
            exact hoM (hoeq ▸ ho₂)
      have hcompl_w : ∑ x ∈ insert e (R ∪ B) \ S, w (f x) ≤ 0 := by
        rw [hcompl_S_eq, Finset.sum_biUnion (hset_disj.subset Finset.sdiff_subset)]
        exact hM'w_le
      have hpart_w : ∑ x ∈ insert e (R ∪ B) \ S, w (f x) + ∑ x ∈ S, w (f x) =
          ∑ x ∈ insert e (R ∪ B), w (f x) := Finset.sum_sdiff hS_sub_rest
      have hj_le0 : j ≤ 0 := by nlinarith only [hwg, hj_w, hS_w]
      have hnegj_le : -j ≤ c := by nlinarith only [hwg, hj_w, hrest_w, hpart_w, hcompl_w]
      rcases htreal (-j) (by omega) hnegj_le with ⟨v, hvsub, hvsum⟩
      have hdisj_vS : Disjoint v S := hdisj_t_rest.mono hvsub hS_sub_rest
      have hvS_sub : v ∪ S ⊆ A ∪ B := by
        rw [← hpart_all]
        exact Finset.union_subset_union hvsub hS_sub_rest
      have hvS_sum : ∑ x ∈ v ∪ S, f x = 0 := by
        rw [Finset.sum_union hdisj_vS, hvsum, hj, neg_zsmul, neg_add_cancel]
      have hvS_eq : v ∪ S = A ∪ B :=
        hmin.2.2 (v ∪ S) hvS_sub (hS_ne.mono Finset.subset_union_right) hvS_sum
      -- Contradiction: pick o' ∈ M' and x' ∈ setOf o', then x' ∈ insert e (R ∪ B) \ S, not in v ∪ S
      rcases hM'ne with ⟨o', ho'⟩
      have ho'_ne : o' ≠ none := fun h => (Finset.mem_sdiff.mp ho').2 (h ▸ hMnone)
      have hset_ne : (setOf o').Nonempty := by
        cases o' with
        | none => exact absurd rfl ho'_ne
        | some b => exact ⟨b, Finset.mem_insert_self _ _⟩
      rcases hset_ne with ⟨x', hx'⟩
      have hx'_in_AB : x' ∈ A ∪ B := by
        rw [← hpart_all]
        exact Finset.mem_union_right t (hall_union ▸ Finset.mem_biUnion.mpr ⟨o', (Finset.mem_sdiff.mp ho').1, hx'⟩)
      have hx'_in_vS : x' ∈ v ∪ S := hvS_eq ▸ hx'_in_AB
      rcases Finset.mem_union.mp hx'_in_vS with hv | hS
      · exact Finset.disjoint_left.mp hdisj_t_rest (hvsub hv)
          (hall_union ▸ Finset.mem_biUnion.mpr ⟨o', (Finset.mem_sdiff.mp ho').1, hx'⟩)
      · rcases Finset.mem_biUnion.mp hS with ⟨o₂, ho₂, hx₂⟩
        have hoeq : o' = o₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hset_disj (Finset.mem_sdiff.mp ho').1 (hMsub ho₂) hne) hx' hx₂
        exact (Finset.mem_sdiff.mp ho').2 (hoeq ▸ ho₂)
    -- From hall_ker, prove minimal Q ι (π ∘ f) B, p < 2 * w g, and ∀ i ∈ A, f i = g
    rcases hcont ∅ (Finset.empty_subset A) (by simp) (by simp) with
      ⟨t, ht, c, hc, htsum, htreal, hRzsf⟩
    have htsub : t ⊆ A := by simpa using ht
    have hRzsf' : ∀ v ⊆ A \ t, v.Nonempty → (∑ i ∈ v, π (f i)) ≠ 0 := by simpa using hRzsf
    have ht_eq_A : t = A := by
      apply Finset.Subset.antisymm htsub
      rw [← Finset.sdiff_eq_empty_iff_subset]
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
      have hzero : ∑ i ∈ ({x} : Finset ι), π (f i) = 0 := by
        simp [hall_ker x (Finset.mem_sdiff.mp hx).1]
      exact hRzsf' {x} (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x) hzero
    rw [ht_eq_A] at htsum htreal
    have hc_wg : c * w g = P := by
      rw [← hsumAw, ← map_sum, htsum, map_zsmul, zsmul_eq_mul]
      exact rfl
    have hc_pos : 0 < c := by nlinarith only [hc_wg, hP_pos, hwg]
    have hminQ : minimal Q ι (fun i => π (f i)) B := by
      have hsumB_π : ∑ i ∈ B, π (f i) = 0 := by
        rw [← map_sum, hsumB_eq, map_neg, htsum, map_zsmul, hπg, smul_zero, neg_zero]
      refine ⟨hBne, hsumB_π, ?_⟩
      intro B' hB'sub hB'ne hB'π
      rw [← map_sum] at hB'π
      rcases (hker _).mp hB'π with ⟨j, hj⟩
      have hj_w : j * w g = ∑ i ∈ B', w (f i) := by
        have := congrArg w hj
        simpa [map_sum, map_zsmul, zsmul_eq_mul] using this.symm
      have hj_neg : j < 0 := by
        have hlt : ∑ i ∈ B', w (f i) < 0 :=
          Finset.sum_neg (fun i hi => (hB i (hB'sub hi)).2) hB'ne
        nlinarith only [hwg, hj_w, hlt]
      have hle_B : ∑ i ∈ B, w (f i) ≤ ∑ i ∈ B', w (f i) := by
        have hdiff : ∑ i ∈ B \ B', w (f i) ≤ 0 :=
          Finset.sum_nonpos (fun i hi => le_of_lt (hB i (Finset.mem_sdiff.mp hi).1).2)
        have hpart := Finset.sum_sdiff (f := fun i => w (f i)) hB'sub
        linarith
      have hnegj_le : -j ≤ c := by nlinarith only [hwg, hj_w, hle_B, hsumBw, hc_wg]
      rcases htreal (-j) (by omega) hnegj_le with ⟨v, hvsub, hvsum⟩
      have hdisj' : Disjoint v B' := hdisj.mono hvsub hB'sub
      have hvB'_sum : ∑ i ∈ v ∪ B', f i = 0 := by
        rw [Finset.sum_union hdisj', hvsum, hj, neg_zsmul, neg_add_cancel]
      have hEq : v ∪ B' = A ∪ B :=
        hmin.2.2 (v ∪ B') (Finset.union_subset_union hvsub hB'sub)
          (hB'ne.mono Finset.subset_union_right) hvB'_sum
      apply Finset.Subset.antisymm hB'sub
      intro i hi
      have hmem : i ∈ v ∪ B' := hEq ▸ Finset.mem_union_right A hi
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact absurd (Finset.disjoint_left.mp hdisj (hvsub h1) hi) id
      · exact h2
    -- Prove p < 2 * w g using y = 2 • g and Option ι
    have hp_lt : p < 2 * w g := by
      by_contra hge
      push Not at hge
      have h2g_pos : 0 < w ((2 : ℤ) • g) := by
        rw [map_zsmul, zsmul_eq_mul]
        norm_num
        exact hwg
      have h2g_le : w ((2 : ℤ) • g) ≤ p := by
        rw [map_zsmul, zsmul_eq_mul]; exact hge
      rcases hcapAll ((2 : ℤ) • g) h2g_pos h2g_le with ⟨H, hHgrp, φ, hφker, hcapH⟩
      let := hHgrp
      have hsumB_f : ∑ i ∈ B, f i = (-c) • g := by rw [hsumB_eq, htsum, neg_zsmul]
      have hφ2g : φ ((2 : ℤ) • g) = 0 := (hφker _).mpr ⟨1, by simp⟩
      have hφg_ne : φ g ≠ 0 := by
        intro h0
        rcases (hφker g).mp h0 with ⟨j, hj⟩
        have hwj := congrArg w hj
        rw [smul_smul, map_zsmul, zsmul_eq_mul] at hwj
        have hwj' : w g = (j * 2) * w g := by simpa using hwj
        have h1 : 1 = j * 2 := by nlinarith only [hwg, hwj']
        omega
      rcases hBne with ⟨b₁, hb₁⟩
      let s : Finset (Option ι) := insert none (B.image some)
      let shift : ℤ := if Even c then 1 else 0
      let u : Option ι → H := fun o =>
        match o with
        | none => φ g
        | some b => if b = b₁ then φ (f b + shift • g) else φ (f b)
      have hnone_notin : none ∉ B.image some := by simp
      have hsum_img : ∀ B' : Finset ι, ∑ x ∈ B'.image some, u x =
          φ ((∑ b ∈ B', f b) + (if b₁ ∈ B' then shift else 0) • g) := by
        intro B'
        rw [Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
        change ∑ b ∈ B', (if b = b₁ then φ (f b + shift • g) else φ (f b)) = _
        have heq : (fun b => if b = b₁ then φ (f b + shift • g) else φ (f b)) =
            (fun b => φ (f b) + if b = b₁ then φ (shift • g) else 0) := by
          ext b; split_ifs <;> simp [map_add]
        rw [heq, Finset.sum_add_distrib, ← map_sum, map_add]
        congr 1
        split_ifs with hmem
        · rw [Finset.sum_ite_eq' B' b₁ (fun _ => φ (shift • g)), ite_eq_left hmem]
        · rw [Finset.sum_ite_eq' B' b₁ (fun _ => φ (shift • g)), ite_eq_right hmem, zero_zsmul, map_zero]
      have hs_sum : ∑ x ∈ s, u x = 0 := by
        change ∑ x ∈ insert none (B.image some), u x = 0
        rw [Finset.sum_insert hnone_notin, hsum_img B, ite_eq_left hb₁, hsumB_f]
        change φ g + φ ((-c) • g + shift • g) = 0
        rw [← map_add]
        have hce : Even (1 - c + shift) := by
          by_cases hc_ev : Even c
          · simp only [shift, hc_ev, ↓reduceIte]
            rcases hc_ev with ⟨m, rfl⟩
            exact ⟨1 - m, by ring⟩
          · simp only [shift, hc_ev, ↓reduceIte]
            rw [Int.not_even_iff_odd] at hc_ev
            rcases hc_ev with ⟨m, rfl⟩
            exact ⟨-m, by ring⟩
        rcases hce with ⟨q, hq⟩
        apply (hφker _).mpr
        refine ⟨q, ?_⟩
        rw [smul_smul]
        have h1 : g + ((-c) • g + shift • g) = (1 - c + shift) • g := by
          rw [add_zsmul, sub_zsmul, one_zsmul, neg_zsmul]
          abel
        rw [h1, hq]
        congr 1; omega
      have hs_min : ∀ v ⊆ s, v.Nonempty → (∑ x ∈ v, u x) = 0 → v = s := by
        intro v hv hvne hvsum
        let B' : Finset ι := B.filter (fun b => some b ∈ v)
        have hB'sub : B' ⊆ B := Finset.filter_subset _ _
        have hv_erase : v.erase none = B'.image some := by
          ext o
          cases o with
          | none => simp
          | some b =>
            simp only [Finset.mem_erase, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
              Finset.mem_image, Option.some.injEq, exists_eq_right, B', Finset.mem_filter]
            constructor
            · intro hb
              have := hv hb; simp [s] at this; exact ⟨this, hb⟩
            · exact And.right
        let k : ℤ := (if none ∈ v then 1 else 0) + (if b₁ ∈ B' then shift else 0)
        have hv_eval : ∑ x ∈ v, u x = φ ((∑ b ∈ B', f b) + k • g) := by
          by_cases hn : none ∈ v
          · rw [← Finset.insert_erase hn, Finset.sum_insert (Finset.notMem_erase _ _),
              hv_erase, hsum_img B']
            change φ g + φ ((∑ b ∈ B', f b) + (if b₁ ∈ B' then shift else 0) • g) = _
            rw [← map_add]
            congr 1
            simp only [k, hn, ↓reduceIte, add_zsmul, one_zsmul]
            abel
          · rw [← Finset.erase_eq_of_notMem hn, hv_erase, hsum_img B']
            simp only [k, hn, ↓reduceIte, zero_add]
        rw [hv_eval] at hvsum
        rcases (hφker _).mp hvsum with ⟨j, hj⟩
        have hB'_f : ∑ b ∈ B', f b = (j * 2 - k) • g := by
          rw [smul_smul] at hj
          have := eq_sub_of_add_eq hj
          rw [this, sub_zsmul, sub_eq_add_neg]
        have hB'_π : ∑ b ∈ B', π (f b) = 0 := by
          rw [← map_sum, hB'_f, map_zsmul, hπg, smul_zero]
        by_cases hB'ne : B'.Nonempty
        · have hB'_eq : B' = B := hminQ.2.2 B' hB'sub hB'ne hB'_π
          by_cases hn : none ∈ v
          · rw [← Finset.insert_erase hn, hv_erase, hB'_eq]
          · exfalso
            rw [hB'_eq, hsumB_f] at hB'_f
            have heq : -c = j * 2 - k := hzsmul_inj _ _ hB'_f
            simp only [k, hn, ↓reduceIte, zero_add, hB'_eq, hb₁, ↓reduceIte] at heq
            by_cases hc_ev : Even c
            · simp only [shift, hc_ev, ↓reduceIte] at heq
              rcases hc_ev with ⟨m, rfl⟩
              omega
            · simp only [shift, hc_ev, ↓reduceIte] at heq
              rw [Int.not_even_iff_odd] at hc_ev
              rcases hc_ev with ⟨m, rfl⟩
              omega
        · exfalso
          rw [Finset.not_nonempty_iff_eq_empty] at hB'ne
          have hveq : v = {none} := by
            have hn : none ∈ v := by
              rcases hvne with ⟨o, ho⟩
              cases o with
              | none => exact ho
              | some b =>
                have : b ∈ B' := by
                  have h1 := hv ho; simp [s] at h1
                  exact Finset.mem_filter.mpr ⟨h1, ho⟩
                simp [hB'ne] at this
            rw [← Finset.insert_erase hn, hv_erase, hB'ne]
            simp
          rw [← hv_eval, hveq, Finset.sum_singleton] at hvsum
          exact hφg_ne hvsum
      have hscard_le : s.card ≤ d := hcapH (Option ι) s u ⟨Finset.insert_nonempty _ _, hs_sum, hs_min⟩
      have hscard : s.card = B.card + 1 := by
        change (insert none (B.image some)).card = B.card + 1
        rw [Finset.card_insert_of_notMem hnone_notin,
          Finset.card_image_of_injective _ (fun a b h => Option.some.inj h)]
      omega
    have hAg : ∀ i ∈ A, f i = g := by
      intro i hi
      rcases (hker (f i)).mp (hall_ker i hi) with ⟨j, hj⟩
      have hjw : j * w g = w (f i) := by
        have := congrArg w hj
        simpa [map_zsmul, zsmul_eq_mul] using this.symm
      have hj_pos : 0 < j := by nlinarith only [hwg, hjw, (hA i hi).1]
      have hj_lt2 : j < 2 := by nlinarith only [hwg, hjw, (hA i hi).2, hp_lt]
      have hj1 : j = 1 := by omega
      rw [hj, hj1, one_zsmul]
    exact ⟨hBcard_eq, hp_lt, hAg, hminQ⟩
