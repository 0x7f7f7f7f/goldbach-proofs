import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCounting
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCongruences
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPFirstOrder
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCorrections

/-! Assembly of the chamber criterion, the box estimate and the three
exceptional lists. -/

namespace IP

private theorem small_empty (n : ℕ) (d : V) : small n ∅ d := by
  intro s hs
  have hz (i : N) : s i = 0 := Moves.subset_zero hs.1 hs.2.1 i (Finset.notMem_empty _)
  simp [grade,hz]

private theorem list_criterion {k : Type} [Field k] [CharP k 2] {n : ℕ} {adj : Bool}
    (h6 : 6 ≤ n) (h8 : n ≤ 8) {I : Finset N} {A : Rows k} (ha : Start n I A)
    (d : V) (hv : valid n d) (hl : lat n adj (cast d))
    (hI : if n = 6 then I = J0 else if n = 7 then I = F0 else I = L0)
    (hs : adj = true → slice n A) :
    feasible n A d ↔ ∃ r ∈ targets n, grade d (vec r) ≤ 1 := by
  interval_cases n
  · have he : I = J0 := hI
    subst I
    refine ⟨targets6_necessary ha d,fun h => ?_⟩
    rcases (targets6 d).mp h with h|h
    · exact small_feasible ha d ((small_six d).mpr h)
    · exact feasible_six ha d h
  · have he : I = F0 := hI
    subst I
    refine ⟨targets7_necessary ha d,fun h => ?_⟩
    rcases (targets7 adj d hv hl).mp h with h|h|⟨he,h⟩
    · exact small_feasible ha d ((small_seven d).mpr h)
    · exact feasible_seven_five ha d h
    · exact feasible_seven_four (hs he) d h
  · have he : I = L0 := hI
    subst I
    refine ⟨targets8_necessary ha d,fun h => ?_⟩
    rcases (targets8 d).mp h with h|h
    · exact small_feasible ha d ((small_eight d).mpr h)
    · exact feasible_eight ha d h

theorem conclude {k : Type} [Field k] [CharP k 2]
    (n : ℕ) (adj : Bool) (h6 : 6 ≤ n) (h8 : n ≤ 8) (I : Finset N)
    (hI : I ⊆ rootsys n) (A : Rows k) (ha : Start n I A)
    (hbig : ∀ d, valid n d → (∀ j ∈ J n I, H n < d j) → feasible n A d → small n I d)
    (hb : ∀ d, valid n d → feasible n A d → ∀ i ∈ I, d i ≤ H n) :
    (∀ d, valid n d → (small n I d → feasible n A d) ∧
      ((∀ j ∈ J n I, H n < d j) → (feasible n A d ↔ small n I d))) ∧
    (0 < (J n I).card → ∃ K : ℕ, ∀ m : ℕ,
      |(idx n adj I : ℤ) * (box n adj (feasible n A) m : ℤ) -
        (num n adj I : ℤ) * ((m : ℤ) + 1) ^ (J n I).card| ≤
        (K : ℤ) * ((m : ℤ) + 1) ^ ((J n I).card - 1)) ∧
    (∀ d, valid n d → lat n adj (cast d) →
      (I = ∅ → feasible n A d) ∧
      ((if n = 6 then I = J0 else if n = 7 then I = F0 else I = L0) →
        (adj = true → slice n A) →
        (feasible n A d ↔ ∃ r ∈ targets n, grade d (vec r) ≤ 1))) := by
  have hbox : ∀ d, valid n d → (small n I d → feasible n A d) ∧
      ((∀ j ∈ J n I, H n < d j) → (feasible n A d ↔ small n I d)) :=
    fun d hv => ⟨small_feasible ha d, fun hj => ⟨hbig d hv hj,small_feasible ha d⟩⟩
  refine ⟨hbox,?_,?_⟩
  · obtain ⟨p,hp,f,hf,hidx⟩ := lattice_index n adj h6 h8
    exact count_estimate n adj I hI (feasible n A) hbox ⟨H n,hb⟩
      (fun d _ => small_bound n I hI d) (small_congr n I) f hf (hidx I)
  · intro d hv hl
    refine ⟨?_,list_criterion h6 h8 ha d hv hl⟩
    intro he
    exact small_feasible ha d (he.symm ▸ small_empty n d)

end IP
