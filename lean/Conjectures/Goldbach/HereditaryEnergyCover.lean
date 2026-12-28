import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

open Finset
namespace RoughParity.BridgeSet

def uniquePairs (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
    a ≠ b → c ≠ d → a+b = c+d → a = c ∨ a = d

def generated (B : Finset ℕ) (x : ℕ) : Prop :=
  ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ x+w = u+v

theorem extend {B : Finset ℕ} {x : ℕ} (hp : uniquePairs B)
    (hf : ¬uniquePairs (insert x B)) : generated B x := by
  unfold uniquePairs at hf
  push Not at hf
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,he,hac,had⟩ := hf
  have hbc : b ≠ c := by omega
  have hbd : b ≠ d := by omega
  simp only [mem_insert] at ha hb hc hd
  rcases ha with rfl | ha
  · exact ⟨c, hc.resolve_left (Ne.symm hac), d, hd.resolve_left (Ne.symm had),
      b, hb.resolve_left (Ne.symm hab), hcd, Ne.symm hbc, Ne.symm hbd, he⟩
  rcases hb with rfl | hb
  · exact ⟨c, hc.resolve_left (Ne.symm hbc), d, hd.resolve_left (Ne.symm hbd),
      a, ha, hcd, Ne.symm hac, Ne.symm had, by omega⟩
  rcases hc with rfl | hc
  · exact ⟨a, ha, b, hb, d, hd.resolve_left (Ne.symm hcd),
      hab, had, hbd, by omega⟩
  rcases hd with rfl | hd
  · exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc, by omega⟩
  exact False.elim ((hp a ha b hb c hc d hd hab hcd he).elim hac had)

theorem covering (A : Finset ℕ) :
    ∃ B ⊆ A, uniquePairs B ∧ ∀ x ∈ A, x ∉ B → generated B x := by
  classical
  let family := A.powerset.filter uniquePairs
  have he : (∅ : Finset ℕ) ∈ family := by simp [family, uniquePairs]
  obtain ⟨B,hB,hmax⟩ := exists_max_image family card ⟨∅, he⟩
  obtain ⟨hb, hp⟩ := mem_filter.mp hB
  have hsub := mem_powerset.mp hb
  refine ⟨B, hsub, hp, ?_⟩
  intro x hx hn
  apply extend hp
  intro ht
  have hi : insert x B ∈ family := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx hsub), ht⟩
  have h := hmax _ hi
  rw [card_insert_of_notMem hn] at h
  omega

def energy (B : Finset ℕ) :=
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun p => p.1.1+p.1.2 = p.2.1+p.2.2

def tag (a b : ℕ) : ℕ := if a = b then 0 else if a < b then 1 else 2

theorem energy_upper {B : Finset ℕ} (h : uniquePairs B) :
    (energy B).card ≤ B.card^2 * 3 := by
  have hc : (energy B).card ≤ ((B ×ˢ B) ×ˢ range 3).card := by
    apply card_le_card_of_injOn (fun p => (p.1, tag p.2.1 p.2.2))
    · rintro ⟨⟨a,b⟩,c,d⟩ hp
      simp only [energy, mem_coe, mem_filter, mem_product] at hp
      exact mem_product.mpr ⟨mem_product.mpr hp.1.1, mem_range.mpr (by
        simp only [tag]
        split_ifs <;> decide)⟩
    · rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨u,v⟩,w,z⟩ hq he
      simp only [energy, mem_coe, mem_filter, mem_product] at hp hq
      simp only [Prod.mk.injEq] at he ⊢
      obtain ⟨⟨rfl,rfl⟩,ht⟩ := he
      have hw := h c hp.1.2.1 d hp.1.2.2 w hq.1.2.1 z hq.1.2.2
      have heq : c+d = w+z := hp.2.symm.trans hq.2
      unfold tag at ht
      split_ifs at ht <;> omega
  simpa only [card_product,card_range,pow_two] using hc

theorem small_cover (A : Finset ℕ) (m : ℕ)
    (hh : ∀ B ⊆ A, B.card^4 ≤ (energy B).card * m) :
    ∃ B ⊆ A, B.card^2 ≤ 3*m ∧ ∀ x ∈ A, x ∉ B → generated B x := by
  obtain ⟨B,hb,hp,hr⟩ := covering A
  refine ⟨B,hb,?_,hr⟩
  by_cases h0 : B.card = 0
  · simp [h0]
  have ht := (hh B hb).trans (Nat.mul_le_mul_right m (energy_upper hp))
  rw [show 4 = 2+2 from rfl, pow_add, mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_left ht (Nat.pow_pos (Nat.pos_of_ne_zero h0))

end RoughParity.BridgeSet

theorem Conjectures.Goldbach.HereditaryEnergyCover :
  (by
  classical
  exact ∀ (A : Finset ℕ) (m : ℕ),
    let energy := fun B : Finset ℕ =>
      (((B.product B).product (B.product B)).filter fun p =>
        p.1.1 + p.1.2 = p.2.1 + p.2.2).card
    (∀ B ⊆ A, B.card ^ 4 ≤ energy B * m) →
    ∃ B ⊆ A, B.card ^ 2 ≤ 3*m ∧ ∀ x ∈ A, x ∉ B →
      ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ x+w = u+v) := by
  intro A m
  exact RoughParity.BridgeSet.small_cover A m
