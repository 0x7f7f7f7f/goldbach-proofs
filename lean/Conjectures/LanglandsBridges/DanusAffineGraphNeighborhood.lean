import Mathlib

theorem Conjectures.LanglandsBridges.DanusAffineGraphNeighborhood : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (I J : Ideal R),
      Disjoint (PrimeSpectrum.zeroLocus (I : Set R)) (PrimeSpectrum.zeroLocus (J : Set R)) →
      ∃ f ∈ J, f - 1 ∈ I ∧
        PrimeSpectrum.zeroLocus (I : Set R) ⊆ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ∧
        Disjoint (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))
          (PrimeSpectrum.zeroLocus (J : Set R))) := by
  intro R _ I J hIJ
  have hzero : PrimeSpectrum.zeroLocus ((I ⊔ J : Ideal R) : Set R) = ∅ := by
    rw [PrimeSpectrum.zeroLocus_sup]
    exact Set.disjoint_iff_inter_eq_empty.mp hIJ
  have htop : I ⊔ J = ⊤ := PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp hzero
  have h1 : (1 : R) ∈ (I ⊔ J : Ideal R) := by
    simp [htop]
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp h1
  have hsub : j - 1 ∈ I := by
    rw [← hij]
    have hji : j - (i + j) = -i := by ring
    rw [hji]
    exact I.neg_mem hi
  have hopen : PrimeSpectrum.zeroLocus (I : Set R) ⊆
      (PrimeSpectrum.basicOpen j : Set (PrimeSpectrum R)) := by
    intro p hp
    change p ∈ PrimeSpectrum.basicOpen j
    rw [PrimeSpectrum.mem_basicOpen]
    intro hjmem
    have himem : i ∈ p.asIdeal := hp hi
    have h1mem : (1 : R) ∈ p.asIdeal := by
      rw [← hij]
      exact p.asIdeal.add_mem himem hjmem
    exact p.2.one_notMem h1mem
  have hdisj : Disjoint (PrimeSpectrum.basicOpen j : Set (PrimeSpectrum R))
      (PrimeSpectrum.zeroLocus (J : Set R)) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp hq
    change p ∈ PrimeSpectrum.basicOpen j at hp
    rw [PrimeSpectrum.mem_basicOpen] at hp
    exact hp (hq hj)
  exact ⟨j, hj, hsub, hopen, hdisj⟩
