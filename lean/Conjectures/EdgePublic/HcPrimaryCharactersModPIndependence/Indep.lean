import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace Pim
theorem indep : (∀ (r s p:ℕ) [Fact p.Prime]
 (Λ:Submodule ℤ (Fin r → ℤ)) (χ:Fin s → Fin r → ℤ)
 (a v m:Fin s → ℕ) (res:(i:Fin s) → (Fin r → ℤ) →+ ZMod (p^(v i))),
 (∀ i,0<v i ∧ a i=p^(v i)*m i ∧ ¬p∣m i) →
 (∀ i,a i • χ i∈Λ) →
 (∀ i j,res i (χ j)=if i=j then 1 else 0) →
 (∀ i x,x∈Λ → res i x=0) →
 (∀ (b:Fin s → ℤ),
   (∃ x∈Λ,∑ i,b i • (a i • χ i)=(p:ℤ) • x) →
   (∑ i,b i • ((a i/p) • χ i)∈Λ) ∧ ∀ i,(p:ℤ)∣b i) ∧
 ∀ (c:Fin s → ZMod p) (b:Fin s → ℤ),
 (∀ i,(b i:ZMod p)=c i) →
 (∃ x∈Λ,∑ i,b i • (a i • χ i)=(p:ℤ) • x) → c=0) := by
  intro r s p hp Λ χ a v m res ha _ hr hz
  have first : ∀ b : Fin s → ℤ,
      (∃ x∈Λ,∑ i,b i • (a i • χ i)=(p:ℤ) • x) →
      (∑ i,b i • ((a i/p) • χ i)∈Λ) ∧ ∀ i,(p:ℤ)∣b i := by
    intro b hb
    obtain ⟨x,hx,he⟩ := hb
    have ha' (i : Fin s) : p ∣ a i := by
      rw [(ha i).2.1]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (ha i).1.ne') _
    have ht : ∑ i,b i • ((a i/p) • χ i) ∈ Λ := by
      have eq : ∑ i,b i • ((a i/p) • χ i) = x := by
        apply (smul_right_injective (Fin r → ℤ) (show (p:ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero))
        dsimp only
        rw [← he, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_comm, natCast_zsmul, ← mul_smul, Nat.mul_div_cancel' (ha' i)]
      exact eq.symm ▸ hx
    refine ⟨ht, fun i => ?_⟩
    have hh := hz i _ ht
    rw [map_sum, Finset.sum_eq_single i] at hh
    · rw [map_zsmul, map_nsmul, hr, ite_eq_left rfl, nsmul_eq_mul, mul_one, zsmul_eq_mul] at hh
      rw [← Int.cast_natCast (R := ZMod (p ^ v i)), ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
      obtain ⟨d,hd⟩ := hh
      have hh' : b i * (m i : ℤ) = (p:ℤ) * d := by
        apply mul_left_cancel₀ (show ((p ^ v i : ℕ) : ℤ) ≠ 0 by exact_mod_cast pow_ne_zero _ hp.out.ne_zero)
        calc
          _ = (p:ℤ) * (b i * ((a i / p : ℕ) : ℤ)) := by
            have eq : (p:ℤ) * ((a i / p : ℕ) : ℤ) = (p ^ v i : ℕ) * (m i : ℤ) := by
              exact_mod_cast ((Nat.mul_div_cancel' (ha' i)).trans (ha i).2.1)
            linear_combination -b i * eq
          _ = _ := by rw [hd]; ring
      have hdiv := (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd (show (p:ℤ) ∣ b i * m i from ⟨d,hh'⟩)
      exact hdiv.resolve_right (by exact_mod_cast (ha i).2.2)
    · intro j _ hj
      rw [map_zsmul, map_nsmul, hr, ite_eq_right (Ne.symm hj), smul_zero, smul_zero]
    · simp
  refine ⟨first, ?_⟩
  intro c b hc hb
  funext i
  rw [Pi.zero_apply, ← hc, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (first b hb).2 i
