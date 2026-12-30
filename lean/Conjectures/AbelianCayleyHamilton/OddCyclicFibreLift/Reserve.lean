import Mathlib

namespace Fibre
theorem reserve {A Q : Type} [Fintype A] [Nonempty A] [DecidableEq Q] {m : ℕ}
    (π : A → Q) (z : A → ℕ) (ℓ : Q → A → ℕ)
    (H : Finset Q) (R : Q → Q → Prop) [DecidableRel R] (sym : ∀ ⦃x y⦄, R x y → R y x) (irr : ∀ q, ¬R q q)
    (hc : H.card + 12 ≤ m)
    (hr : ∀ q ∈ H, (H.filter (R q)).card ≤ 12)
    (hf : ∀ q, (Finset.univ.filter (fun x => π x = q)).card = m)
    (hz : ∀ q ∈ H, Set.InjOn z {x | π x = q})
    (hl : ∀ q ∈ H, Set.InjOn (ℓ q) {x | π x = q}) :
    ∃ v : Q → A, (∀ q ∈ H, π (v q) = q) ∧ Set.InjOn (fun q => z (v q)) (H : Set Q) ∧
      ∀ q ∈ H, ∀ r ∈ H, R q r → ℓ q (v q) ≠ ℓ r (v r)
    := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty A›
    exact ⟨fun _ => x, by simp⟩
  | @insert q H hq ih =>
    have sub : H ⊆ insert q H := Finset.subset_insert _ _
    have hdeg (r) (h : r ∈ insert q H) : (H.filter (R r)).card ≤ 12 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (hr r h)
    have hq' := Finset.mem_insert_self q H
    rw [Finset.card_insert_of_notMem hq] at hc
    obtain ⟨v, hv, hvz, hvl⟩ := ih (by omega) (fun r h => hdeg r (sub h))
      (fun r h => hz r (sub h)) (fun r h => hl r (sub h))
    let B := Finset.univ.filter (fun x => π x = q)
    let Z := H.image (fun r => z (v r))
    let D := (H.filter (R q)).image (fun r => ℓ r (v r))
    have hZ : (B.filter (fun x => z x ∈ Z)).card ≤ H.card := by
      refine le_trans (Finset.card_le_card_of_injOn (t := Z) z ?_ ?_) Finset.card_image_le
      · exact fun _ hx => (Finset.mem_filter.mp hx).2
      · exact (hz q hq').mono fun _ hx =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hx : ∃ x ∈ B, z x ∉ Z ∧ ℓ q x ∉ D := by
      by_contra! h
      have hD : (B.filter (fun x => z x ∉ Z)).card ≤ 12 := by
        refine le_trans (Finset.card_le_card_of_injOn (t := D) (ℓ q) ?_ ?_)
          (Finset.card_image_le.trans (hdeg q hq'))
        · intro x hmem
          obtain ⟨hx, hn⟩ := Finset.mem_filter.mp hmem
          exact h x hx hn
        · exact (hl q hq').mono fun _ hx =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have he := B.card_filter_add_card_filter_not (fun x => z x ∈ Z)
      have hb : B.card = m := hf q
      omega
    obtain ⟨x, hbx, hxz, hxl⟩ := hx
    let u := Function.update v q x
    have hu : u q = x := Function.update_self _ _ _
    have he (r) (hr : r ∈ H) : u r = v r :=
      Function.update_of_ne (show r ≠ q from fun h => hq (h ▸ hr)) _ _
    have hnew (r) (hr : r ∈ H) (hrq : R q r) : ℓ q (u q) ≠ ℓ r (u r) := by
      rw [hu, he r hr]
      intro h
      exact hxl (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hrq⟩, h.symm⟩)
    refine ⟨u, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rw [hu]
        exact (Finset.mem_filter.mp hbx).2
      · rw [he r hr, hv r hr]
    · rw [Finset.coe_insert, Set.injOn_insert (show q ∉ (H : Set Q) from hq)]
      constructor
      · intro r hr s hs h
        apply hvz hr hs
        simpa only [he r hr, he s hs] using h
      · rintro ⟨r, hr, h⟩
        apply hxz
        exact Finset.mem_image.mpr ⟨r, hr, by simpa only [he r hr, hu] using h⟩
    · intro r hr s hs h
      rcases Finset.mem_insert.mp hr with rfl | h₁ <;>
        rcases Finset.mem_insert.mp hs with rfl | h₂
      · exact (irr _ h).elim
      · exact hnew _ h₂ h
      · exact (hnew _ h₁ (sym h)).symm
      · rw [he r h₁, he s h₂]
        exact hvl _ h₁ _ h₂ h

end Fibre
