import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BasisNine

namespace CycloNine
noncomputable section

def blue : Fin 3 → O := ![r, r^7, r^4]
def red : Fin 3 → O := ![-r^8, -r^2, -r^5]
def side : Fin 3 → O := ![t, 2-t^2, t^2-t-2]

theorem blue_unit (i : Fin 3) : IsUnit (blue i) := by
  fin_cases i
  · exact ru
  · exact ru.pow 7
  · exact ru.pow 4

theorem red_unit (i : Fin 3) : IsUnit (red i) := by
  fin_cases i
  · exact (ru.pow 8).neg
  · exact (ru.pow 2).neg
  · exact (ru.pow 5).neg

theorem side_prod : side 0 * side 1 * side 2 = 1 := by
  change t * (2-t^2) * (t^2-t-2) = 1
  linear_combination (-t^2 + t + 1) * rel

theorem side_unit (i : Fin 3) : IsUnit (side i) := by
  have h : IsUnit (side 0 * side 1 * side 2) := side_prod.symm ▸ isUnit_one
  rw [IsUnit.mul_iff, IsUnit.mul_iff] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem straight (i : Fin 3) : red i - blue i = side i := by
  fin_cases i
  · change -r^8 - r = t
    unfold t
    ring
  · change -r^2 - r^7 = 2 - t^2
    linear_combination sqt - r * cycl
  · change -r^5 - r^4 = t^2-t-2
    linear_combination -sqt + tdef

theorem slanted (i : Fin 3) : blue (i+1) - red i = -w * side (i+2) := by
  rw [← straight]
  fin_cases i
  · change r^7 - -r^8 = -r^3 * (-r^5 - r^4)
    ring
  · change r^4 - -r^2 = -r^3 * (-r^8 - r)
    linear_combination -r^2 * r9
  · change r - -r^5 = -r^3 * (-r^2 - r^7)
    linear_combination -r * r9

/-- One unit edge in each of two independent cubic directions per site.
The same six sites have a valid translate at all finite residue levels. -/
theorem centers (z : O) (L : Ideal O) (hL : L ≠ ⊥) :
    ∃ b : O, ∀ i : Fin 3, IsUnit (Ideal.Quotient.mk L (b + z * blue i)) ∧
                             IsUnit (Ideal.Quotient.mk L (b + z * red i)) := by
  let _ := Ring.HasFiniteQuotients.finiteQuotient hL
  obtain ⟨b,hb⟩ := regular_translate (Ideal.Quotient.mk L z)
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective b
  have h (y : O) (hy : IsUnit y) : IsUnit (Ideal.Quotient.mk L (c + z * y)) := by
    rw [map_add,map_mul,hc]
    exact hb _ (hy.map _)
  exact ⟨c, fun i => ⟨h _ (blue_unit i),h _ (red_unit i)⟩⟩

end
end CycloNine
