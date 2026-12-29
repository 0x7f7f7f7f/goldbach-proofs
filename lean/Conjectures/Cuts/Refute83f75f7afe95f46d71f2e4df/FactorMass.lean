import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.PrimeWindow

open Finset Filter Real
noncomputable section
namespace EG02


/-- Each cofactor in the second slot is a larger prime. -/
def appendPrimes (S : Finset ℕ) (T : ℕ → Finset ℕ) : Finset ℕ :=
  S.biUnion fun i => (T i).image (i * ·)

theorem mem_appendPrimes {S : Finset ℕ} {T : ℕ → Finset ℕ} {t : ℕ} :
    t ∈ appendPrimes S T ↔ ∃ i ∈ S, ∃ j ∈ T i, i * j = t := by
  simp [appendPrimes]

private theorem pair_unique {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b)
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

theorem mass_cut {S : Finset ℕ} {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1/2) (hs : c ≤ mass S) (hh : ∀ t ∈ S, 2 ≤ t) :
    ∃ D : Finset ℕ, D ⊆ S ∧ c ≤ mass D ∧ mass D ≤ 1 := by
  classical
  let W := S.powerset.filter fun D => c ≤ mass D
  have hn : W.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image W Finset.card hn
  obtain ⟨sub,hlo⟩ := mem_filter.mp hD
  have hd := mem_powerset.mp sub
  refine ⟨D,hd,hlo,?_⟩
  have hne : D.Nonempty := by
    by_contra hm
    have hd0 := not_nonempty_iff_eq_empty.mp hm
    simp [mass,hd0] at hlo
    exact hc.not_ge hlo
  obtain ⟨t,ht⟩ := hne
  have hsmall : mass (D.erase t) < c := by
    by_contra! hx
    exact (card_erase_lt_of_mem ht).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset t D).trans hd), hx⟩))
  have hw : (t : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh t (hd ht))
  have he : mass (D.erase t) + (t : ℝ)⁻¹ = mass D :=
    sum_erase_add D (fun x => (x:ℝ)⁻¹) ht
  linarith

end EG02
