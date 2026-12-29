import Conjectures.TriangleLogSaving.Ek04.QBase

open Finset ArithmeticFunction Filter
noncomputable section
namespace EK04.Q

def layer (P : Parts) (k : ℕ) : ℝ := ∑ T ∈ P.powersetCard k, wt T

theorem layer_nonneg (P : Parts) (k : ℕ) : 0 ≤ layer P k :=
  sum_nonneg fun S _ => wt_nonneg S

theorem sum_erase (P : Parts) (k : ℕ) (f : Parts → ℕ → ℝ) :
    (∑ T ∈ P.powersetCard (k+1), wt T * ∑ p ∈ T, f (T.erase p) p) =
      ∑ S ∈ P.powersetCard k, wt S * ∑ p ∈ P \ S, (p:ℝ)⁻¹ * f S p := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩)
    (fun y _ => ⟨insert y.2 y.1, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T,p⟩ hx
    obtain ⟨hT,hp⟩ := mem_sigma.mp hx
    obtain ⟨hT,hk⟩ := mem_powersetCard.mp hT
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hT, ?_⟩,
      mem_sdiff.mpr ⟨hT hp,notMem_erase _ _⟩⟩
    rw [card_erase_of_mem hp,hk,Nat.add_sub_cancel]
  · rintro ⟨S,p⟩ hy
    obtain ⟨hS,hp⟩ := mem_sigma.mp hy
    obtain ⟨hS,hk⟩ := mem_powersetCard.mp hS
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp hS, ?_⟩,mem_insert_self _ _⟩
    rw [card_insert_of_notMem hp',hk]
  · rintro ⟨T,p⟩ hx
    have hp : p ∈ T := (mem_sigma.mp hx).2
    simp only [insert_erase hp]
  · rintro ⟨S,p⟩ hy
    have hp : p ∉ S := (mem_sdiff.mp (mem_sigma.mp hy).2).2
    simp only [erase_insert hp]
  · rintro ⟨T,p⟩ hx
    have hp : p ∈ T := (mem_sigma.mp hx).2
    change wt T * f (T.erase p) p = wt (T.erase p) * ((p:ℝ)⁻¹ * f (T.erase p) p)
    have he := wt_insert (notMem_erase p T)
    rw [insert_erase hp] at he
    rw [he]
    ring

theorem layer_step (P : Parts) (k : ℕ) :
    ((k:ℝ)+1) * layer P (k+1) =
      ∑ S ∈ P.powersetCard k, wt S * mass (P \ S) := by
  rw [layer, Finset.mul_sum]
  refine Eq.trans ?_ ((sum_erase P k (fun _ _ => 1)).trans ?_)
  · refine sum_congr rfl fun T hT => ?_
    simp only [sum_const, nsmul_eq_mul, mul_one, (mem_powersetCard.mp hT).2,
      Nat.cast_add, Nat.cast_one]
    ring
  · simp only [mass,mul_one]

theorem layer_lower (P : Parts) (k : ℕ)
    (h : ∀ T ⊆ P, T.card < k → 1381 ≤ mass (P \ T)) :
    (1381:ℝ)^k ≤ (k.factorial:ℝ) * layer P k := by
  induction k with
  | zero => simp [layer,powersetCard_zero,wt,num]
  | succ k ih =>
    have hs : 1381 * layer P k ≤ ((k:ℝ)+1) * layer P (k+1) := by
      rw [layer_step,layer,Finset.mul_sum]
      refine sum_le_sum fun T ht => ?_
      obtain ⟨ht,hk⟩ := mem_powersetCard.mp ht
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (h _ ht (by omega)) (wt_nonneg _)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    calc
      _ ≤ ((k.factorial:ℝ) * layer P k) * 1381 :=
        mul_le_mul_of_nonneg_right (ih fun T ht hk => h T ht (by omega)) (by norm_num)
      _ = (k.factorial:ℝ) * (1381 * layer P k) := by ring
      _ ≤ (k.factorial:ℝ) * (((k:ℝ)+1) * layer P (k+1)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem numerical : 2^3808 * Nat.factorial 1999 ≤ 2762^1999 := by decide +kernel

end EK04.Q
