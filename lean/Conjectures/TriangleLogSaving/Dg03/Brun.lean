import Conjectures.TriangleLogSaving.Dg03.Brun.Parameters

namespace Dg03
namespace Brun
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ}

def shifts (N : ℕ) (B : Finset ℤ) : Finset ℤ :=
  (B.image fun b => -b) ∪ (B.image fun b => (N:ℤ) - b)

lemma shifts_card {B : Finset ℤ} (hB : ∀ b ∈ B, ∀ c ∈ B, b - c ≠ (N:ℤ)) :
    (shifts N B).card = 2 * B.card := by
  have hd : Disjoint (B.image fun b => -b) (B.image fun b => (N:ℤ) - b) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,e⟩ := mem_image.mp hx
    obtain ⟨c,hc,e'⟩ := mem_image.mp hy
    exact hB c hc b hb (by omega)
  rw [shifts, card_union_of_disjoint hd, card_image_of_injOn, card_image_of_injOn, two_mul]
  · intro b _ c _ e
    dsimp at e
    omega
  · intro b _ c _ e
    dsimp at e
    omega

lemma shifts_size {B : Finset ℤ} (hB : ∀ b ∈ B, |b| ≤ 4 * (N:ℤ)) :
    ∀ c ∈ shifts N B, |c| ≤ 5 * (N:ℤ) := by
  intro c hc
  rcases mem_union.mp hc with h | h
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have := abs_le.mp (hB b hb)
    exact abs_le.mpr (by omega)
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have := abs_le.mp (hB b hb)
    exact abs_le.mpr (by omega)

def clearAt (P : Finset ℕ) (N : ℕ) (x : ℤ) : Prop :=
  ∀ p ∈ P, (x : ZMod p) ≠ 0 ∧ (x : ZMod p) ≠ (N : ZMod p)

def weight (s : Setup N) (x : ℤ) : ℝ :=
  if clearAt s.P N x then W s.P ^ 2 else 0

lemma local_iff (B : Finset ℤ) (x : ℤ) (p : ℕ) :
    (x : ZMod p) ∈ roots (shifts N B) p ↔
      ∃ b ∈ B, ((x + b : ℤ) : ZMod p) = 0 ∨ ((x + b : ℤ) : ZMod p) = (N : ZMod p) := by
  constructor
  · intro h
    obtain ⟨c,hc,e⟩ := mem_image.mp h
    rcases mem_union.mp hc with h | h
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact ⟨b,hb,Or.inl (by rw [Int.cast_add, ← e, Int.cast_neg, neg_add_cancel])⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact ⟨b,hb,Or.inr (by rw [Int.cast_add, ← e, Int.cast_sub, Int.cast_natCast, sub_add_cancel])⟩
  · rintro ⟨b,hb,h | h⟩
    · rw [Int.cast_add] at h
      refine mem_image.mpr ⟨-b, mem_union_left _ (mem_image_of_mem _ hb), ?_⟩
      rw [Int.cast_neg]
      exact (eq_neg_of_add_eq_zero_left h).symm
    · rw [Int.cast_add] at h
      refine mem_image.mpr ⟨(N:ℤ) - b, mem_union_right _ (mem_image_of_mem _ hb), ?_⟩
      rw [Int.cast_sub, Int.cast_natCast]
      exact (eq_sub_of_add_eq h).symm

lemma weight_prod (s : Setup N) (B : Finset ℤ)
    (hB : ∀ b ∈ B, ∀ c ∈ B, b - c ≠ (N:ℤ)) (x : ℤ) :
    (∏ b ∈ B, weight s (x + b)) =
      W s.P ^ (shifts N B).card * sift s.P (shifts N B) x := by
  by_cases h : ∀ b ∈ B, clearAt s.P N (x + b)
  · have he : sift s.P (shifts N B) x = 1 := by
      apply prod_eq_one
      intro p hp
      have hn : (x : ZMod p) ∉ roots (shifts N B) p := by
        intro H
        obtain ⟨b,hb,e⟩ := (local_iff B x p).mp H
        exact e.elim (h b hb p hp).1 (h b hb p hp).2
      simp [hit,hn]
    rw [he, mul_one, shifts_card hB, pow_mul, ← prod_const]
    exact prod_congr rfl fun b hb => by simp [weight, h b hb]
  · obtain ⟨b,hb⟩ := not_forall.mp h
    obtain ⟨hb,hfail⟩ := not_imp.mp hb
    have hz : (∏ c ∈ B, weight s (x + c)) = 0 :=
      prod_eq_zero hb (by simp [weight, hfail])
    unfold clearAt at hfail
    obtain ⟨p,hp⟩ := not_forall.mp hfail
    obtain ⟨hp,hbad⟩ := not_imp.mp hp
    have hm : (x : ZMod p) ∈ roots (shifts N B) p := by
      apply (local_iff B x p).mpr
      exact ⟨b,hb,of_not_not (fun he => hbad ⟨fun h => he (.inl h), fun h => he (.inr h)⟩)⟩
    have hs : sift s.P (shifts N B) x = 0 := prod_eq_zero hp (by simp [hit,hm])
    rw [hz, hs, mul_zero]

lemma weight_flat (s : Setup N) : Flat N (weight s) := by
  constructor
  · intro x
    have hL : (1:ℝ) ≤ L N := by exact_mod_cast (by have := s.small.2; omega : 1 ≤ L N)
    have hu : W s.P ^ 2 ≤ (L N:ℝ)^3 :=
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_W s.primes)) s.hW₁ _).trans
        (pow_le_pow_right₀ hL (by decide : 2 ≤ 3))
    unfold weight
    split
    · exact ⟨sq_nonneg _,hu⟩
    · exact ⟨le_rfl,by positivity⟩
  · intro B hcard hsize hsep a n hn
    have hc : (shifts N B).card ≤ R N ^ 5 := by
      rw [shifts_card hsep, pow_succ, mul_comm 2]
      exact Nat.mul_le_mul hcard (by have := s.hR; omega)
    simp_rw [weight_prod s B hsep]
    rw [← mul_sum]
    exact s.normalized _ hc (shifts_size hsize) a n hn

lemma weight_rough (s : Setup N) (x : ℕ) (hx : x ∈ Icc 1 (N-1))
    (hx₁ : rough N x) (hx₂ : rough N (N-x)) :
    (L N:ℝ)^2 / (R N:ℝ)^100 ≤ weight s (x:ℤ) := by
  have hxN : x ≤ N := by have := (mem_Icc.mp hx).2; omega
  have h : clearAt s.P N (x:ℤ) := by
    intro p hp
    obtain ⟨hpr,_,hpu⟩ := s.hP p hp
    have h₃ : p^3 ≤ N := (Nat.pow_le_pow_left hpu 3).trans s.hrough
    have hmem : p ∈ Icc 2 N :=
      mem_Icc.mpr ⟨hpr.two_le,(Nat.le_self_pow (by decide) _).trans h₃⟩
    constructor
    · intro he
      exact hx₁ p hmem hpr h₃
        (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he))
    · intro he
      apply hx₂ p hmem hpr h₃
      rw [← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.natCast_sub hxN, Int.cast_sub, Int.cast_natCast, he, sub_self]
  rw [weight, ite_eq_left h, show (100:ℕ) = 50 * 2 by rfl, pow_mul, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) s.hW₀ 2

end
end Brun

theorem brun :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ ν : ℤ → ℝ, Flat N ν ∧
    ∀ x ∈ Finset.Icc 1 (N-1), rough N x → rough N (N-x) →
      (L N : ℝ)^2 / (R N : ℝ)^100 ≤ ν (x : ℤ) := by
  obtain ⟨N₀,h⟩ := Brun.parameters
  refine ⟨N₀,fun N hN => ?_⟩
  obtain ⟨s⟩ := h N hN
  exact ⟨Brun.weight s, Brun.weight_flat s, Brun.weight_rough s⟩

end Dg03
