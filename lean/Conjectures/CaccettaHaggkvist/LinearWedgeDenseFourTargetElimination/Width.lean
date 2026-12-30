import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Defs

noncomputable section
open Finset
open scoped Classical
namespace FourD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r T H K : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

private theorem layer_mono {Z : Finset V} {i j : ℕ} (hij : i ≤ j) :
    J D i Z ⊆ J D j Z := by
  intro v hv
  obtain ⟨t, ht, hw⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _, t, lt_of_lt_of_le ht hij, hw⟩

private theorem count_layers (hv : validWit D M w) (hne : ∀ F ∈ M, F.Nonempty)
    (Z Y : Finset V) (b : ℕ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, 2 ≤ j ∧ (w Z j).isSome = true)
    (hl : ∀ j ∈ s, L D (j - 1) Z ⊆ J D (b - 1) Y) :
    s.card ≤ P D M b Y := by
  let f (j : ℕ) := (w Z j).getD ∅
  have hf (j : ℕ) (hj : j ∈ s) : f j ∈ M ∧ f j ⊆ L D (j - 1) Z := by
    obtain ⟨k, hk⟩ := hs j hj
    have hw : w Z j = some (f j) := by
      unfold f
      cases he : w Z j with
      | none => simp [he] at hk
      | some x => rfl
    exact ⟨(hv.1 Z j _ k hw).1, (hv.1 Z j _ k hw).2.1⟩
  have diff (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hlt : i < j) : f i ≠ f j := by
    intro heq
    obtain ⟨x, hx⟩ := hne _ (hf i hi).1
    have hx₁ := (mem_sdiff.mp ((hf i hi).2 hx)).1
    rw [heq] at hx
    exact (mem_sdiff.mp ((hf j hj).2 hx)).2 (layer_mono (by omega) hx₁)
  unfold P
  refine card_le_card_of_injOn f ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨(hf i hi).1, (hf i hi).2.trans (hl i hi)⟩
  · intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (diff i j hi hj h he).elim
    · exact h
    · exact (diff j i hj hi h he.symm).elim

theorem width (hr : 1 ≤ r) {F : Finset V} {a : ℕ}
    (ha : 1 ≤ a) (ht : a ≤ T) (h : B4 D M w r T H F) :
    (r-1)*a ≤ (S D F a).card ∧ (S D F a).card ≤ r*a + H := by
  obtain ⟨lo, up⟩ := h a ha ht
  have hc : A w a (extOut D F) ≤ a - 1 := by
    unfold A
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  have hmul := Nat.mul_le_mul_left a hr
  unfold S
  rw [Nat.sub_mul, one_mul, Nat.mul_comm r a]
  omega

private theorem split_count (hv : validWit D M w) (hne : ∀ F ∈ M, F.Nonempty)
    {F E : Finset V} {a d : ℕ} (hd : 1 ≤ d)
    (hj : ∀ n, S D F (a+n) = S D F a ∪ S D E n) :
    A w (a+d) (extOut D F) ≤ P D M a (extOut D F) + 1 + P D M d (extOut D E) := by
  let Z := extOut D F
  let s := (Icc 2 (a+d)).filter (fun j => (w Z j).isSome = true)
  let u := s.filter (fun j => j ≤ a)
  let v := s.filter (fun j => a+1 < j)
  have hs (j : ℕ) (hj : j ∈ s) : 2 ≤ j ∧ (w Z j).isSome = true :=
    ⟨(mem_Icc.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩
  have hu : u.card ≤ P D M a Z := by
    refine count_layers hv hne Z Z a u (fun j h => hs j (mem_filter.mp h).1) ?_
    intro j h x hx
    exact layer_mono (Nat.sub_le_sub_right (mem_filter.mp h).2 1) (mem_sdiff.mp hx).1
  have hv' : v.card ≤ P D M d (extOut D E) := by
    refine count_layers hv hne Z _ d v (fun j h => hs j (mem_filter.mp h).1) ?_
    intro j h x hx
    obtain ⟨hjs, hjl⟩ := mem_filter.mp h
    have hju := (mem_Icc.mp (mem_filter.mp hjs).1).2
    obtain ⟨hx₁, hx₂⟩ := mem_sdiff.mp hx
    have hx' : x ∈ S D F (a + (d - 1)) := layer_mono (by omega) hx₁
    rw [hj] at hx'
    exact (mem_union.mp hx').resolve_left fun he => hx₂ (layer_mono (by omega) he)
  have cover : s ⊆ insert (a+1) (u ∪ v) := by
    intro j h
    simp only [mem_insert, mem_union, u, v, mem_filter, h, true_and]
    omega
  change s.card ≤ P D M a Z + 1 + P D M d (extOut D E)
  have hc := (card_le_card cover).trans (card_insert_le _ _)
  have hi := card_union_le u v
  omega

theorem overlap (hv : validWit D M w) (hne : ∀ F ∈ M, F.Nonempty)
    (hr : 1 ≤ r) {F E : Finset V} {a d : ℕ}
    (ha : presc D w T F E a) (hd : 1 ≤ d) (ht : a+d ≤ T)
    (hF : B4 D M w r T H F) (hE : B4 D M w r T H E)
    (hj : ∀ n, S D F (a+n) = S D F a ∪ S D E n) :
    (S D F a ∩ S D E d).card ≤ 2*H := by
  have hp := ha.1
  have hu := (hF a hp (by omega)).2
  have hv' := (hE d hd (by omega)).2
  have hl := (hF (a+d) (by omega) ht).1
  have hc := split_count hv hne hd hj
  have hi := card_union_add_card_inter (S D F a) (S D E d)
  rw [← hj] at hi
  unfold S at hi ⊢
  have hm := Nat.mul_le_mul_left a hr
  have hn := Nat.mul_le_mul_left d hr
  rw [Nat.add_mul] at hl
  omega

end FourD
