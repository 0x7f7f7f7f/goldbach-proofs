import Conjectures.TriangleLogSaving.Jr11.Transport

/- SPDX-License-Identifier: Apache-2.0
Adapted from cyrofan's Jr11.Transport in goldbach-proofs, revision
894fb94fd6fb793737fa43d6aa43ad0fc0ea8688 (prime count based on Jx10).
We reuse the enumeration and sign transport. The injectivity proof
below allows up to 85 points on the smaller side of a cut. All
masks are restricted to the first 166 columns. -/

noncomputable section
open Finset PhaseRows JR11Code
namespace OEFrame

variable {R : ℕ → Finset ℕ} {sw : ℕ} {cols : List (ℕ × ℕ)}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
lemma smallCount : ((List.range 991).filter (fun p => 2 ≤ p && sieve p)).length = 166 := by
  decide +kernel

lemma countBound : Nat.count Nat.Prime 991 ≤ 166 := by
  rw [←smallCount,Nat.count_eq_card_filter_range]
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card
  intro p hp
  obtain ⟨ha,h⟩ := mem_filter.mp hp
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_range.mpr (mem_range.mp ha),by simp [sift h,h.two_le]⟩)


lemma fitsMask (hc : Correct cols) (small : ∀ m ∈ cols, m.1 < 991)
    (i : ℕ) : mask i cols ⊆ range 166 := by
  intro j hj
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  have h := (List.mem_filter.mp hm).1
  exact mem_range.mpr ((Nat.count_strict_mono (primeInfo hc m h).1 (small m h)).trans_le countBound)

lemma embed166 (I : Finset ℕ) (hI : I.card = 175) (S : Finset ℕ) (f : ℕ → ℕ)
    (V : ℕ → Finset ℕ) (g : Finset ℕ → (ℕ → ℝ) → ℝ)
    (hf : D.image f = S)
    (fit : ∀ i, V i ⊆ range 166)
    (inj : Set.InjOn V (↑I : Set ℕ))
    (pull : ∀ w, good S w → good D (w ∘ f))
    (sim : ∀ j ∈ I, ∀ w, g (V j) w = reading (R j) (w ∘ f))
    (recover : ∀ e ∈ I, ∀ w v : ℕ → ℝ, good D w → good D v →
      (∀ i ∈ I, i ≠ e → reading (R i) w = reading (R i) v) →
      ∀ x ∈ D, w x = v x) :
    ∃ H : Finset (Finset ℕ), H ⊆ (range 166).powerset ∧ H.card = 175 ∧
    ∀ E ∈ H, ∀ w v : ℕ → ℝ, good S w → good S v →
      (∀ U ∈ H.erase E, g U w = g U v) → ∀ i ∈ S, w i = v i := by
  refine ⟨I.image V, image_subset_iff.mpr (fun j _ => mem_powerset.mpr (fit j)), ?_, ?_⟩
  · rw [card_image_of_injOn inj, hI]
  intro E hE w v hw hv h i him
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have same (j) (hj : j ∈ I) (hne : j ≠ e) :
      reading (R j) (w ∘ f) = reading (R j) (v ∘ f) := by
    rw [← sim j hj, ← sim j hj]
    have hne' : V j ≠ V e := fun t => hne (inj hj he t)
    exact h (V j) (mem_erase.mpr ⟨hne', mem_image_of_mem V hj⟩)
  have step := recover e he (w ∘ f) (v ∘ f) (pull w hw) (pull v hv) same
  rw [← hf] at him
  obtain ⟨x,hx,rfl⟩ := mem_image.mp him
  exact step x hx

lemma different85 (hc : Correct cols) (ht : Coded R sw cols)
    (sub : ∀ i, R i ⊆ D) (smallRow : ∀ j, j < 175 → (R j).card ≤ 85)
    (hinj : Set.InjOn R (↑(range 175) : Set ℕ)) :
    Set.InjOn (fun j => mask j cols) (↑(range 175) : Set ℕ) := by
  intro i hi j hj he
  change mask i cols = mask j cols at he
  have hh (x : ℕ) (hx : x ∈ D) :=
    (faithful hc ht i (mem_range.mp hi) x hx).symm.trans
      ((show q x ∈ cut (mask i cols) ↔ q x ∈ cut (mask j cols) by rw [he]).trans (faithful hc ht j (mem_range.mp hj) x hx))
  have miss : ¬ D ⊆ R i ∪ R j := by
    intro inc
    have le := (card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add (smallRow i (mem_range.mp hi)) (smallRow j (mem_range.mp hj))))
    rw [D,card_range] at le
    omega
  obtain ⟨x,hx,hout⟩ := not_subset.mp miss
  rw [mem_union,not_or] at hout
  have same : sw.testBit i = sw.testBit j := by
    have := hh x hx
    simpa [hout.1,hout.2] using this
  apply hinj hi hj
  ext y
  by_cases hy : y ∈ D
  · have ho := hh y hy
    rw [same] at ho
    cases h : sw.testBit j
    · simpa [h] using ho
    · exact not_iff_not.mp (by simpa [h] using ho)
  exact iff_of_false (fun t => hy (sub _ t)) (fun t => hy (sub _ t))

theorem realize166 (hc : Correct cols) (small : ∀ m ∈ cols, m.1 < 991) (ht : Coded R sw cols)
    (sub : ∀ i, R i ⊆ D) (sm : ∀ j, j < 175 → (R j).card ≤ 85)
    (hinj : Set.InjOn R (↑(range 175) : Set ℕ))
    (recover : ∀ e ∈ range 175, ∀ w v : ℕ → ℝ, good D w → good D v →
      (∀ i ∈ range 175, i ≠ e → reading (R i) w = reading (R i) v) →
      ∀ x ∈ D, w x = v x) :
    ∃ H : Finset (Finset ℕ), H ⊆ (range 166).powerset ∧ H.card = 175 ∧
    ∀ E ∈ H, ∀ w v : ℕ → ℝ, good rowset w → good rowset v →
      (∀ U ∈ H.erase E, sq U w = sq U v) → ∀ i ∈ rowset, w i = v i := by
  exact embed166 (R := R) (range 175) (card_range _) rowset q (fun j => mask j cols) sq imageQ (fitsMask hc small)
    (different85 hc ht sub sm hinj) transferred (fun j hj => reads hc ht j (mem_range.mp hj)) recover

end OEFrame
end
