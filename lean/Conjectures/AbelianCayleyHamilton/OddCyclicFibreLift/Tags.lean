import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Match

open Equiv
open scoped Classical
namespace Fibre
def meets {Q : Type} (b c : Perm Q) (q x : Q) : Prop :=
  ∃ r, touches b q r ∧ touches c x r

theorem tags {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {t : ℕ} (b : Fin t → Perm Q) (a : Fin t)
    (R : Fin t → Finset Q) (he : R a = ∅)
    (hr : ∀ i, (R i).card ≤ 4)
    (hm : ∀ i j x y q, x ∈ R i → y ∈ R j → touches (b i) x q → touches (b j) y q →
      i=j ∧ x=y)
    (hs : ∀ i j x y q, x ∈ R i → y ∈ R j → touches (b i) x q → ¬ touches (b j) y (b a q))
    (B : Finset Q) :
    ∃ (H : Finset Q) (c : Q → Fin t) (r : Q → Q),
      H ⊆ B ∧ H.card ≤ 16*(t-1) ∧
      (∀ q ∈ H, r q ∈ R (c q) ∧ meets (b a) (b (c q)) q (r q)) ∧
      (∀ q ∈ B, ∀ i, ∀ x ∈ R i, meets (b a) (b i) q x → q ∈ H ∧ c q=i ∧ r q=x) ∧
      (∀ q ∈ H, (H.filter (fun s => c q = c s ∧ r q ≠ r s)).card ≤ 12)
    := by
  let H := B.filter (fun q => ∃ i, ∃ x ∈ R i, meets (b a) (b i) q x)
  have sel (q : Q) : ∃ i x, q ∈ H → x ∈ R i ∧ meets (b a) (b i) q x := by
    by_cases h : q ∈ H
    · obtain ⟨i, x, hx, hxq⟩ := (Finset.mem_filter.mp h).2
      exact ⟨i, x, fun _ => ⟨hx, hxq⟩⟩
    · exact ⟨a, q, fun hq => (h hq).elim⟩
  choose c r good using sel
  let U (i : Fin t) (x : Q) : Finset Q :=
    {x, b i x, (b a).symm x, (b a).symm (b i x)}
  have hu (i : Fin t) (x : Q) : (U i x).card ≤ 4 := by
    have aux (z y v w : Q) : ({z, y, v, w} : Finset Q).card ≤ 4 := by
      have h1 := Finset.card_insert_le z ({y, v, w} : Finset Q)
      have h2 := Finset.card_insert_le y ({v, w} : Finset Q)
      have h3 := Finset.card_insert_le v ({w} : Finset Q)
      rw [Finset.card_singleton] at h3
      omega
    exact aux _ _ _ _
  have incl (q : Q) (hq : q ∈ H) : q ∈ U (c q) (r q) := by
    obtain ⟨z, hz, hrz⟩ := (good q hq).2
    simp only [U, Finset.mem_insert, Finset.mem_singleton]
    rcases hz with rfl | rfl <;> rcases hrz with h | h
    · exact .inl h.symm
    · exact .inr (.inl h.symm)
    · exact .inr (.inr (.inl (by rw [h, Equiv.symm_apply_apply])))
    · exact .inr (.inr (.inr (by rw [h, Equiv.symm_apply_apply])))
  have bound (i : Fin t) (s : Finset Q) : (s.biUnion (U i)).card ≤ s.card * 4 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => hu i x)
  refine ⟨H, c, r, Finset.filter_subset _ _, ?_, good, ?_, ?_⟩
  · let J := Finset.univ.erase a
    let T (i) := (R i).biUnion (U i)
    have hsub : H ⊆ J.biUnion T := by
      intro q hq
      have hx := (good q hq).1
      have hne : c q ≠ a := by
        intro e
        simp [e, he] at hx
      exact Finset.mem_biUnion.mpr ⟨c q, by simp [J, hne],
        Finset.mem_biUnion.mpr ⟨r q, hx, incl q hq⟩⟩
    have hJ : J.card = t-1 := by simp [J]
    calc
      _ ≤ (J.biUnion T).card := Finset.card_le_card hsub
      _ ≤ J.card * 16 := Finset.card_biUnion_le_card_mul _ _ _ (by
        intro i _
        exact (bound i (R i)).trans (Nat.mul_le_mul_right 4 (hr i)))
      _ = _ := by rw [hJ, Nat.mul_comm]
  · intro q hq i x hx hm'
    have h : q ∈ H := Finset.mem_filter.mpr ⟨hq, i, x, hx, hm'⟩
    refine ⟨h, ?_⟩
    obtain ⟨hy, z, hz, hzy⟩ := good q h
    obtain ⟨u, huq, hux⟩ := hm'
    rcases hz with rfl | rfl <;> rcases huq with rfl | rfl
    · exact hm _ _ _ _ _ hy hx hzy hux
    · exact (hs _ _ _ _ _ hy hx hzy hux).elim
    · exact (hs _ _ _ _ _ hx hy hux hzy).elim
    · exact hm _ _ _ _ _ hy hx hzy hux
  · intro q hq
    let S := (R (c q)).erase (r q)
    have hS : S.card ≤ 3 := by
      unfold S
      rw [Finset.card_erase_of_mem (good q hq).1]
      have := hr (c q)
      omega
    apply le_trans _ ((bound (c q) S).trans (Nat.mul_le_mul_right 4 hS))
    apply Finset.card_le_card
    intro s hs'
    obtain ⟨hsH, heq, hne⟩ := Finset.mem_filter.mp hs'
    refine Finset.mem_biUnion.mpr ⟨r s, Finset.mem_erase.mpr ⟨hne.symm, ?_⟩, ?_⟩
    · rw [heq]
      exact (good s hsH).1
    · rw [heq]
      exact incl s hsH

end Fibre
