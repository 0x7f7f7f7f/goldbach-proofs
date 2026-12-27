import Conjectures.GeneralizedRamanujan.InertiaCompatibleTriple.RaisingExpansion

namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]

/-- From a double bracket to a triple, without a semisimple grading hypothesis. -/
theorem liftDoubleBracket (e x : L) (he : e ≠ 0)
    (hn : IsNilpotent (LieAlgebra.ad ℂ L e))
    (hx : ⁅e, ⁅e, x⁆⁆ = (-2 : ℂ) • e) :
    ∃ f, IsSl2Triple ⁅e,x⁆ e f := by
  let h := ⁅e,x⁆
  let E := LieAlgebra.ad ℂ L e
  let H := LieAlgebra.ad ℂ L h
  let X := LieAlgebra.ad ℂ L x
  have hh : ⁅h,e⁆ = (2 : ℂ) • e := by
    rw [← lie_skew, show ⁅e,h⁆ = _ from hx, neg_smul, neg_neg]
  have ex (v : L) : E (X v) = X (E v) + H v := by
    change ⁅e, ⁅x,v⁆⁆ = ⁅x, ⁅e,v⁆⁆ + ⁅⁅e,x⁆,v⁆
    rw [leibniz_lie, add_comm]
  have eh (v : L) : E (H v) = H (E v) - (2 : ℂ) • E v := by
    change ⁅e, ⁅h,v⁆⁆ = ⁅h, ⁅e,v⁆⁆ - (2 : ℂ) • ⁅e,v⁆
    rw [leibniz_lie h e v, hh, smul_lie, add_sub_cancel_left]
  let T : Module.End ℂ L := H + (2 : ℂ) • LinearMap.id
  have et (v : L) : E (T v) = H (E v) := by
    change E (H v + (2 : ℂ) • v) = _
    rw [map_add, map_smul, eh, sub_add_cancel]
  have ht : ∀ v ∈ LinearMap.ker E, T v ∈ LinearMap.ker E := by
    intro v hv
    rw [LinearMap.mem_ker, et, LinearMap.mem_ker.mp hv, map_zero]
  let R := T.restrict ht
  have hi : Function.Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    intro v hv
    apply Subtype.ext
    have hu : H v + (2 : ℂ) • (v : L) = 0 := congrArg Subtype.val hv
    exact noNegativeTwo E H X ex eh hn v v.property (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hu)
  have hk : T x ∈ LinearMap.ker E := by
    rw [LinearMap.mem_ker, et]
    exact lie_self h
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hi ⟨T x,hk⟩
  have tv : T v = T x := congrArg Subtype.val hv
  have tz : T (x - v) = 0 := by rw [map_sub, tv, sub_self]
  refine ⟨x - v, ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [show h = 0 from h0, zero_lie] at hh
    exact (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) he) hh.symm
  · exact (map_sub E x v).trans (by rw [LinearMap.mem_ker.mp v.property, sub_zero]; rfl)
  · simpa only [two_smul] using hh
  · change H (x - v) = _
    simpa only [two_smul] using eq_neg_of_add_eq_zero_left (show H (x - v) + (2 : ℂ) • (x - (v : L)) = 0 from tz)

end
end ResearchSupport.Defs.Ramanujan
