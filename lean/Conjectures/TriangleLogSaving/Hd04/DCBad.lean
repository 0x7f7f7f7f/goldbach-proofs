import Conjectures.TriangleLogSaving.Hd04.DCMultiples

open Finset

noncomputable section

namespace HD04.DC

def same (X : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  D.biUnion fun t => multiples X t ×ˢ multiples X t

def high (X H : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Ico H X).biUnion fun i => cluster X D (i+1) ×ˢ cluster X D (i+1)

def forbidden (X R : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (band_primes R).biUnion fun p =>
    (cluster X D p ×ˢ cluster X D 1) ∪ (cluster X D 1 ×ˢ cluster X D p)

def bad (X H R : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (same X D ∪ high X H D) ∪ forbidden X R D

private theorem together {X u v : ℕ} {D : Finset ℕ}
    (hu : 0 < u) (hu' : u ≤ X) (hv : 0 < v) (hv' : v ≤ X)
    (hn : (u,v) ∉ same X D) {t : ℕ} (ht : t ∈ D) (hp : t.Prime) :
    ¬ t ∣ Nat.gcd u v := by
  intro h
  have h1 := h.trans (Nat.gcd_dvd_left u v)
  have h2 := h.trans (Nat.gcd_dvd_right u v)
  apply hn
  exact mem_biUnion.mpr ⟨t,ht,mem_product.mpr
    ⟨mem_multiples hp.pos hu hu' h1,mem_multiples hp.pos hv hv' h2⟩⟩

theorem outside_bad {X H R u v : ℕ} {D : Finset ℕ}
    (hD : ∀ t ∈ D, t.Prime ∧ 4*R < t)
    (hu : 0 < u) (hu' : u ≤ X) (hv : 0 < v) (hv' : v ≤ X)
    (huD : ∃ t ∈ D, t ∣ u) (hvD : ∃ s ∈ D, s ∣ v)
    (hn : (u,v) ∉ bad X H R D) :
    Nat.gcd u v ≤ H ∧ ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ u ∧ ¬p ∣ v := by
  obtain ⟨t,ht,htu⟩ := huD
  obtain ⟨s,hs,hsv⟩ := hvD
  obtain ⟨pt,lt⟩ := hD t ht
  obtain ⟨ps,ls⟩ := hD s hs
  simp only [bad,mem_union,not_or] at hn
  constructor
  · by_contra! h
    have hg : 0 < Nat.gcd u v := lt_of_le_of_lt (Nat.zero_le H) h
    have hl := Nat.gcd_dvd_left u v
    have hr := Nat.gcd_dvd_right u v
    have hx := (Nat.le_of_dvd hu hl).trans hu'
    have ht' := together hu hu' hv hv' hn.1.1 ht pt
    have hs' := together hu hu' hv hv' hn.1.1 hs ps
    have mu := mem_cluster ht pt hu hu' htu hg hl ht'
    have mv := mem_cluster hs ps hv hv' hsv hg hr hs'
    let i := Nat.gcd u v - 1
    apply hn.1.2
    refine mem_biUnion.mpr ⟨i, mem_Ico.mpr (by unfold i; omega), ?_⟩
    rw [show i+1 = Nat.gcd u v by unfold i; omega]
    exact mem_product.mpr ⟨mu,mv⟩
  · intro p hp hpR hR
    have hpb : p ∈ band_primes R := mem_filter.mpr ⟨mem_Icc.mpr ⟨hpR,hR⟩,hp⟩
    have mu := mem_cluster ht pt hu hu' htu one_pos (one_dvd _) pt.not_dvd_one
    have mv := mem_cluster hs ps hv hv' hsv one_pos (one_dvd _) ps.not_dvd_one
    constructor
    · intro h
      have h' := mem_cluster ht pt hu hu' htu hp.pos h
        (Nat.not_dvd_of_pos_of_lt hp.pos (hR.trans_lt lt))
      exact hn.2 (mem_biUnion.mpr ⟨p,hpb,mem_union.mpr (Or.inl (mem_product.mpr ⟨h',mv⟩))⟩)
    · intro h
      have h' := mem_cluster hs ps hv hv' hsv hp.pos h
        (Nat.not_dvd_of_pos_of_lt hp.pos (hR.trans_lt ls))
      exact hn.2 (mem_biUnion.mpr ⟨p,hpb,mem_union.mpr (Or.inr (mem_product.mpr ⟨mu,h'⟩))⟩)

end HD04.DC
