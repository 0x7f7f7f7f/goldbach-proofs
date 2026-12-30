import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Defs

noncomputable section
open Finset
open scoped Classical
namespace SparseD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r s T H C i : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

private theorem reach_mono {Z : Finset V} {a b : ℕ} (h : a ≤ b) :
    J D a Z ⊆ J D b Z := by
  intro x hx
  obtain ⟨hu, t, ht, hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu, t, lt_of_lt_of_le ht h, hw⟩

private theorem layer_unique {Z : Finset V} {a b : ℕ} {x : V}
    (ha : x ∈ L D a Z) (hb : x ∈ L D b Z) : a = b := by
  obtain ⟨ha₁, ha₂⟩ := mem_sdiff.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_sdiff.mp hb
  rcases lt_trichotomy a b with h | h | h
  · exact (hb₂ (reach_mono (by omega : a ≤ b - 1) ha₁)).elim
  · exact h
  · exact (ha₂ (reach_mono (by omega : b ≤ a - 1) hb₁)).elim

theorem charge (hw : validWit D M w) (hm : ∀ F ∈ M, F.Nonempty) (Z : Finset V) (n : ℕ) :
    A w n Z ≤ P D M n Z := by
  let S := (Icc 2 n).filter (fun j => (w Z j).isSome = true)
  let f : ℕ → Finset V := fun j => (w Z j).getD ∅
  have good (j : ℕ) (hj : j ∈ S) :
      2 ≤ j ∧ j ≤ n ∧ f j ∈ M ∧ f j ⊆ L D (j - 1) Z := by
    obtain ⟨hj', hwj⟩ := mem_filter.mp hj
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hj'
    have hs : w Z j = some (f j) := by
      unfold f
      cases hjw : w Z j with
      | none => simp [hjw] at hwj
      | some F => rfl
    obtain ⟨hm', hl, _⟩ := hw.1 Z j (f j) hlo hs
    exact ⟨hlo, hhi, hm', hl⟩
  unfold A P
  refine card_le_card_of_injOn f ?_ ?_
  · intro j hj
    obtain ⟨_, hhi, hm', hl⟩ := good j hj
    refine mem_filter.mpr ⟨hm', ?_⟩
    intro x hx
    exact reach_mono (Nat.sub_le_sub_right hhi 1) (mem_sdiff.mp (hl hx)).1
  · intro j hj k hk hjk
    obtain ⟨hj', _, hm', hl⟩ := good j hj
    obtain ⟨hk', _, _, hl'⟩ := good k hk
    obtain ⟨x, hx⟩ := hm _ hm'
    have he := layer_unique (hl hx) (hl' (hjk ▸ hx))
    omega

private theorem first_layer (Z : Finset V) : (L D 1 Z).card ≤ Z.card := by
  apply card_le_card
  intro x hx
  obtain ⟨_, t, ht, z, hz, f, hf, hg, _⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  have h : t = 0 := by omega
  subst t
  exact (hf.symm.trans hg) ▸ hz

private theorem layer_bound {Z : Finset V} {j : ℕ} (hj : 2 ≤ j)
    (hl : 0 ≤ u D w r (j - 1) Z) (hu : u D w r j Z < (H : ℤ)) :
    (L D j Z).card ≤ r + H := by
  have ha : A w (j - 1) Z ≤ A w j Z := by
    apply card_le_card
    intro k hk
    obtain ⟨hk', hwk⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨Icc_subset_Icc_right (Nat.sub_le j 1) hk', hwk⟩
  have hstep : (j - 1) * r = (j - 1 - 1) * r + r := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ j - 1)]
  unfold u at hl hu
  unfold L
  rw [card_sdiff_of_subset (reach_mono (Nat.sub_le j 1))]
  omega

private theorem layer_cost {Z : Finset V} {i : ℕ}
    (heq : u D w r (i + 1) Z =
      ∑ k ∈ Icc 2 (i + 1), max (0 : ℤ) (((L D k Z).card : ℤ) - (r : ℤ)))
    (hu : u D w r (i + 1) Z < H) :
    (∑ j ∈ Icc 1 i, ((L D (j + 1) Z).card - r)) ≤ H := by
  have lift_cost (k : ℕ) : max (0 : ℤ) (((L D k Z).card : ℤ) - (r : ℤ)) =
      (((L D k Z).card - r : ℕ) : ℤ) := by omega
  rw [heq] at hu
  simp_rw [lift_cost] at hu
  rw [← Nat.cast_sum] at hu
  have he : (∑ j ∈ Icc 1 i, ((L D (j + 1) Z).card - r)) =
      ∑ k ∈ Icc 2 (i + 1), ((L D k Z).card - r) := by
    refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_Icc] at hj ⊢
      omega
    · intro a _ b _ h
      omega
    · intro b hb
      rw [mem_Icc] at hb
      exact ⟨b - 1, mem_Icc.mpr (by omega), by omega⟩
    · intro j _
      rfl
  rw [he]
  omega

private theorem find_small {Z : Finset V} (hq : 10^9 ≤ q) (hH : 2500 * H ≤ q)
    (hcost : (∑ j ∈ Icc 1 (q / 50), ((L D (j + 1) Z).card - r)) ≤ H) :
    ∃ i, q/100 ≤ i ∧ i ≤ q/50 ∧ (L D (i + 1) Z).card ≤ r := by
  by_contra! h
  have hsum : (∑ _j ∈ Icc (q/100) (q/50), (1 : ℕ)) ≤ H := by
    refine le_trans (sum_le_sum (g := fun j => (L D (j + 1) Z).card - r) ?_) ?_
    · intro j hj
      obtain ⟨a,b⟩ := mem_Icc.mp hj
      have := h j a b
      omega
    · exact le_trans (sum_le_sum_of_subset (Icc_subset_Icc_left (by omega : 1 ≤ q / 100))) hcost
  rw [sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at hsum
  omega

theorem prefixLayers (hq : 10^9 ≤ q) (hr : q ≤ r) (hrs : 20000*r ≤ 20001*q) (hH : 2500*H ≤ q)
    (ht : q/2 ≤ T) (hw : validWit D M w) (hm : ∀ F ∈ M, F.Nonempty)
    (hs : surplus D w r T H) (he : early D w q r H) {F : Finset V}
    (hb : (extOut D F).card = r-1) (hf : retained D M r T H F) :
    ∃ i, q/100 ≤ i ∧ i ≤ q/50 ∧ checkLayers D r H (extOut D F) i ∧
      (L D (i+1) (extOut D F)).card ≤ r := by
  let Z := extOut D F
  change Z.card = r - 1 at hb
  have hwin : q / 50 + 1 ≤ q / 20 := by
    calc
      q / 50 + 1 ≤ r / 50 + 1 := by omega
      _ ≤ q / 20 := by omega
  have hT : u D w r T Z < H := by
    have hcharge := charge hw hm Z T
    have hbase : T * r = (T - 1) * r + r := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ T)]
    change (J D T Z).card + P D M T Z < T * r - 1 + H at hf
    unfold u
    omega
  have hsur := hs Z (by omega) (by omega)
  have hsmall (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ q / 20 + 1) : u D w r j Z < H := by
    have h := (hsur j T hj (by omega) (by omega)).2
    omega
  have hall : ∀ j ∈ Icc 1 (q / 20 + 1), (L D j Z).card ≤ r + H := by
    intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    by_cases hj1 : j = 1
    · subst j
      exact le_trans (first_layer Z) (by omega)
    · exact layer_bound (by omega) (hsur (j - 1) T (by omega) (by omega) (by omega)).1
        (hsmall j a b)
  obtain ⟨hg, heq⟩ := he Z hb hall
  have hcost (i : ℕ) (hi : i ≤ q / 50) :
      (∑ j ∈ Icc 1 i, ((L D (j + 1) Z).card - r)) ≤ H :=
    layer_cost (heq (i + 1) (mem_Icc.mpr (by omega))) (hsmall (i + 1) (by omega) (by omega))
  obtain ⟨i, hi, hi', hl⟩ := find_small hq hH (hcost (q / 50) le_rfl)
  refine ⟨i, hi, hi', ⟨?_, ?_, hcost i hi'⟩, hl⟩
  · intro j hj
    exact hall j (Icc_subset_Icc_right (by omega : i + 1 ≤ q / 20 + 1) hj)
  · intro j hj
    exact (hg j (Icc_subset_Icc_right (by omega : i ≤ q / 20) hj)).2

end SparseD
