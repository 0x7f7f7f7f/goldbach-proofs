import Mathlib

open Finset

theorem Conjectures.SteinerFourFiveTwentyOne.EighteenLiftColour : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 18 → ∀ L : Finset (Finset (Fin 21)), L ⊆ Y.powersetCard 4 →
      (∀ T ∈ Y.powersetCard 3, (L.filter (fun Q => T ⊆ Q)).card ∈ ({1, 3} : Finset ℕ)) →
      ∀ c : Finset (Fin 21) → Fin 3, (∀ Q ∈ L, ∀ W ∈ L, (Q ∩ W).card = 3 → c Q ≠ c W) →
      (∀ e ∈ Y.powersetCard 2, ∀ i : Fin 3,
        ((Y.powersetCard 3).filter (fun T => e ⊆ T ∧
          (L.filter (fun Q => T ⊆ Q)).card = 1 ∧ ∃ Q ∈ L, T ⊆ Q ∧ c Q = i)).card ≤ 1) →
      ∀ x : Fin 21, x ∉ Y →
      let A := L.filter (fun Q => c Q = 0)
      let W := (Y.powersetCard 3).filter (fun T => ∀ Q ∈ A, ¬ T ⊆ Q)
      let M := (L \ A) ∪ W.image (fun T => insert x T)
      ∃ b : Finset (Fin 21) → Bool, ∀ Q ∈ M, ∀ W ∈ M, (Q ∩ W).card = 3 → b Q ≠ b W) := by
  classical
  intro Y _ L hL ht c hc he x hx A W M
  have hQ (Q) (h : Q ∈ L) := mem_powersetCard.mp (hL h)
  have hT (T) (h : T ∈ W) := mem_powersetCard.mp (mem_filter.mp h).1
  have hn (T) (h : T ∈ W) : x ∉ T := fun h' => hx ((hT _ h).1 h')
  have hs (T) (h : T ∈ W) : (L.filter (fun Q => T ⊆ Q)).card = 1 := by
    let F := L.filter (fun Q => T ⊆ Q)
    have hmap : Set.MapsTo c F ({1, 2} : Finset (Fin 3)) := by
      intro Q hq
      obtain ⟨hl, hsub⟩ := mem_filter.mp hq
      have hne : c Q ≠ 0 := fun e => (mem_filter.mp h).2 Q (mem_filter.mpr ⟨hl,e⟩) hsub
      change c Q ∈ ({1, 2} : Finset (Fin 3))
      simp only [mem_insert, mem_singleton]
      omega
    have hinj : Set.InjOn c F := by
      intro Q hq R hr eq
      obtain ⟨hl, hsub⟩ := mem_filter.mp hq
      obtain ⟨hl', hsub'⟩ := mem_filter.mp hr
      have lo := card_le_card (subset_inter hsub hsub')
      have ne : (Q ∩ R).card ≠ 3 := fun h3 => hc Q hl R hl' h3 eq
      have h4 := (hQ _ hl).2
      have h4' := (hQ _ hl').2
      have h3 := (hT _ h).2
      exact (eq_of_subset_of_card_le inter_subset_left (by omega) :
        Q ∩ R = Q).symm.trans (eq_of_subset_of_card_le inter_subset_right (by omega))
    have hu : F.card ≤ 2 := (card_le_card_of_injOn c hmap hinj).trans (by decide)
    have hv := ht T (mem_filter.mp h).1
    simp only [mem_insert, mem_singleton] at hv
    change F.card = 1 ∨ F.card = 3 at hv
    exact hv.resolve_right (by omega)
  have hsel : ∀ T ∈ W, ∃ Q, L.filter (fun Q => T ⊆ Q) = {Q} :=
    fun T h => card_eq_one.mp (hs T h)
  choose! q hq using hsel
  have hmem (T) (h : T ∈ W) : q T ∈ L ∧ T ⊆ q T := by
    apply mem_filter.mp
    rw [hq T h]
    exact mem_singleton_self _
  have hne (T) (h : T ∈ W) : c (q T) ≠ 0 := fun e =>
    (mem_filter.mp h).2 _ (mem_filter.mpr ⟨(hmem _ h).1, e⟩) (hmem _ h).2
  let b := fun Q : Finset (Fin 21) =>
    if x ∈ Q then decide (c (q (Q.erase x)) = 2) else decide (c Q = 1)
  have old (Q) (h : Q ∈ L \ A) : Q ∈ L ∧ x ∉ Q ∧ c Q ≠ 0 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    exact ⟨h1, fun e => hx ((hQ _ h1).1 e), fun e => h2 (mem_filter.mpr ⟨h1,e⟩)⟩
  have hmix (Q) (T) (ho : Q ∈ L \ A) (hw : T ∈ W) (hi : (Q ∩ insert x T).card = 3) :
      b Q ≠ b (insert x T) := by
    obtain ⟨hl,hxq,_⟩ := old Q ho
    have hsub : Q ∩ insert x T ⊆ T := by
      intro y hy
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      exact (mem_insert.mp hy').resolve_left (fun e => hxq (e ▸ hy))
    have eq := eq_of_subset_of_card_le hsub (by rw [hi,(hT _ hw).2])
    have hm : Q ∈ L.filter (fun Q => T ⊆ Q) :=
      mem_filter.mpr ⟨hl, by rw [← eq]; exact inter_subset_left⟩
    rw [hq T hw, mem_singleton] at hm
    subst Q
    simp only [b, ite_eq_right hxq, mem_insert_self, ite_true, erase_insert (hn _ hw)]
    have h0 := hne T hw
    simp only [ne_eq, decide_eq_decide]
    omega
  refine ⟨b, ?_⟩
  intro Q hQ' R hR hi
  rcases mem_union.mp hQ' with ho | hw <;> rcases mem_union.mp hR with ho' | hw'
  · obtain ⟨h1,h2,h3⟩ := old _ ho
    obtain ⟨g1,g2,g3⟩ := old _ ho'
    have ne := hc Q h1 R g1 hi
    simp only [b, ite_eq_right h2, ite_eq_right g2, ne_eq, decide_eq_decide]
    omega
  · obtain ⟨T,h,rfl⟩ := mem_image.mp hw'
    exact hmix Q T ho h hi
  · obtain ⟨T,h,rfl⟩ := mem_image.mp hw
    rw [inter_comm] at hi
    exact (hmix R T ho' h hi).symm
  · obtain ⟨T,h,rfl⟩ := mem_image.mp hw
    obtain ⟨U,g,rfl⟩ := mem_image.mp hw'
    have hn' : x ∉ T ∩ U := fun e => hn _ h (mem_inter.mp e).1
    rw [← insert_inter_distrib, card_insert_of_notMem hn'] at hi
    have h2 : (T ∩ U).card = 2 := by omega
    have hd : c (q T) ≠ c (q U) := by
      intro eq
      have hh := he (T ∩ U) (mem_powersetCard.mpr
        ⟨Subset.trans inter_subset_left (hT _ h).1, h2⟩) (c (q U))
      have et : T = U := card_le_one.mp hh T
        (mem_filter.mpr ⟨(mem_filter.mp h).1, inter_subset_left, hs T h, q T,
          (hmem _ h).1, (hmem _ h).2, eq⟩) U
        (mem_filter.mpr ⟨(mem_filter.mp g).1, inter_subset_right, hs U g, q U,
          (hmem _ g).1, (hmem _ g).2, rfl⟩)
      rw [et, inter_self] at h2
      exact (by omega : (3 : ℕ) ≠ 2) ((hT _ g).2.symm.trans h2)
    have ht0 := hne T h
    have hu0 := hne U g
    simp only [b, mem_insert_self, ite_true, erase_insert (hn _ h), erase_insert (hn _ g),
      ne_eq, decide_eq_decide]
    omega

