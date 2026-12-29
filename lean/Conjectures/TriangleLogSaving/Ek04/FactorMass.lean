import Conjectures.TriangleLogSaving.Ek04.PrimeWindow

open Finset Filter Real
noncomputable section
namespace EK04


/-- Each cofactor in the second slot is a larger prime. -/
def appendPrimes (S : Finset ℕ) (T : ℕ → Finset ℕ) : Finset ℕ :=
  S.biUnion fun i => (T i).image (i * ·)

theorem mem_appendPrimes {S : Finset ℕ} {T : ℕ → Finset ℕ} {t : ℕ} :
    t ∈ appendPrimes S T ↔ ∃ i ∈ S, ∃ j ∈ T i, i * j = t := by
  simp [appendPrimes]

theorem pair_unique {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p.Prime) (hq : q.Prime) (ha' : a < p) (hb' : b < q)
    (he : a * p = b * q) : a = b := by
  have : p = q := by
    rcases lt_trichotomy p q with h|h|h
    · have hd : q ∣ a * p := he.symm ▸ dvd_mul_left q b
      rcases hq.dvd_mul.mp hd with hd|hd
      · exact False.elim ((ha'.trans h).not_ge (Nat.le_of_dvd ha hd))
      · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
    · exact h
    · have hd : p ∣ b * q := he ▸ dvd_mul_left p a
      rcases hp.dvd_mul.mp hd with hd|hd
      · exact False.elim ((hb'.trans h).not_ge (Nat.le_of_dvd hb hd))
      · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
  subst q
  exact Nat.eq_of_mul_eq_mul_right hp.pos he

theorem mass_appendPrimes (S : Finset ℕ) (T : ℕ → Finset ℕ)
    (hs : ∀ i ∈ S, 0 < i) (ht : ∀ i ∈ S, ∀ j ∈ T i, j.Prime ∧ i < j) :
    mass (appendPrimes S T) = ∑ i ∈ S, (i : ℝ)⁻¹ * mass (T i) := by
  have dis : (↑S : Set ℕ).PairwiseDisjoint (fun i => (T i).image (i * ·)) := by
    intro a ha b hb hab
    refine disjoint_left.mpr ?_
    intro t h1 h2
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
    obtain ⟨q,hq,he⟩ := mem_image.mp h2
    exact hab (pair_unique (hs a ha) (hs b hb) (ht a ha p hp).1 (ht b hb q hq).1
      (ht a ha p hp).2 (ht b hb q hq).2 he.symm)
  rw [mass, appendPrimes, sum_biUnion dis]
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (hs i hi) h), mass, mul_sum]
  simp only [Nat.cast_mul, mul_inv]

def addBand (S : Finset ℕ) (Y a b : ℕ) :=
  appendPrimes S (fun _ => band Y a b)

theorem mem_addBand {S : Finset ℕ} {Y a b x : ℕ} :
    x ∈ addBand S Y a b ↔ ∃ i ∈ S, ∃ j ∈ band Y a b, i * j = x :=
  mem_appendPrimes

theorem mass_addBand {S : Finset ℕ} {Y a b : ℕ}
    (h : ∀ i ∈ S, 0 < i ∧ i ≤ Y^a) :
    mass (addBand S Y a b) = mass S * mass (band Y a b) := by
  unfold addBand
  rw [mass_appendPrimes _ _ (fun i hi => (h i hi).1) (by
    intro i hi j hj
    obtain ⟨p,q,_⟩ := mem_band.mp hj
    exact ⟨p, (h i hi).2.trans_lt q⟩)]
  unfold mass
  rw [sum_mul]

end EK04
