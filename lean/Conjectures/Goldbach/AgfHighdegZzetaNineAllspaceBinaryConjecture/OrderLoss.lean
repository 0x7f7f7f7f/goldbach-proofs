import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.UnitOrders

/- The real subring detects short orders, with bounded multiplicity above it. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace NineCM.Orders
open NineCM.Field

lemma prime_of_norm_prime {I : Ideal O} (hp : I.absNorm.Prime) : I.IsPrime :=
  Ideal.isPrime_of_irreducible_absNorm (Nat.irreducible_iff_prime.mpr (Nat.prime_iff.mp hp))

lemma below_loss_sum {s : Finset (Ideal O)} (hs : ∀ I ∈ s, I.absNorm.Prime) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 6 * ∑ J ∈ s.image below, 1 / (J.absNorm : ℝ) := by
  have he : (∑ I ∈ s, 1 / (I.absNorm : ℝ)) =
      ∑ I ∈ s, 1 / ((below I).absNorm : ℝ) := by
    exact sum_congr rfl fun I hI => by rw [below_degreeOne (hs I hI)]
  rw [he, ← sum_fiberwise_of_maps_to' (g:=below) (f:=fun J : Ideal Cubic81.Field.O => 1 / (J.absNorm:ℝ)) (t:=s.image below)
    (fun I h => mem_image_of_mem _ h), mul_sum]
  refine sum_le_sum fun J hJ => ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp : J.absNorm.Prime := by
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hJ
    rw [below_degreeOne (hs I hi)]
    exact hs I hi
  have hl : (s.filter (fun I => below I = J)).card ≤ 6 := by
    refine (card_le_card (t:=primesAbove J.absNorm) ?_).trans
      (primesAbove_card_le_six hp)
    intro I h
    obtain ⟨hi,rfl⟩ := mem_filter.mp h
    rw [below_degreeOne (hs I hi),mem_primesAbove (hs I hi).pos]
    exact ⟨prime_of_norm_prime (hs I hi), Ideal.absNorm_mem I⟩
  exact_mod_cast hl

theorem mainModulus_order_loss {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 4, ∀ᶠ R : ℕ in atTop, ∀ s : Finset (Ideal O),
      (∀ I ∈ s, I.absNorm.Prime ∧ I ∉ primesAbove (mainModulus R) ∧
        (poweredOrder (exponent R) I : ℝ) < (I.absNorm : ℝ) ^ ζ) →
      (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ ε := by
  obtain ⟨ζ,hζ,h⟩ := Cubic81.Orders.mainModulus_order_loss (ε:= ε/6) (by positivity)
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [h] with R hR
  intro s hs
  apply (below_loss_sum fun I hi => (hs I hi).1).trans
  have hl := hR (s.image below) (fun J hJ => by
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hJ
    obtain ⟨hp,hM,ho⟩ := hs I hi
    rw [below_degreeOne hp, ← poweredOrder_below]
    refine ⟨hp, ?_, ho⟩
    rw [mem_primesAbove (mainModulus_pos R)] at hM
    rw [Cubic81.Orders.mem_primesAbove (mainModulus_pos R),below,Ideal.mem_comap,map_natCast]
    exact fun hj => hM ⟨prime_of_norm_prime hp,hj.2⟩)
  linarith

end NineCM.Orders
end
