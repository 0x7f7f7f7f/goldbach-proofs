import Conjectures.TriangleLogSaving.Er04.Core
import Mathlib.Tactic.Ring

namespace ER4
open Finset

/-- If the cutoff changes, the least new divisor either is prime or factors
into two nontrivial members of the old signature. -/
private theorem first_crossing {n a : ℕ} {α : ℝ} (ht : 2 ≤ cut n)
    (h : ¬ Stable n α a) :
    ∃ d : ℕ, cut n < d ∧ (d : ℝ) ≤ (cut n : ℝ) ^ (1 + α) ∧ d ∣ a ∧
      (d.Prime ∨ ∃ p q : ℕ, d = p * q ∧ 2 ≤ p ∧ 2 ≤ q ∧
        p ∈ small n a ∧ q ∈ small n a) := by
  classical
  have hex : ∃ d : ℕ, cut n < d ∧ (d : ℝ) ≤ (cut n : ℝ) ^ (1 + α) ∧ d ∣ a := by
    by_contra hn
    apply h
    intro d hd hu hv
    exact mem_small.mpr ⟨hd,le_of_not_gt (fun hh => hn ⟨d,hh,hu,hv⟩),hv⟩
  let d := Nat.find hex
  obtain ⟨hd,hu,hv⟩ := Nat.find_spec hex
  refine ⟨d,hd,hu,hv,?_⟩
  by_cases hp : d.Prime
  · exact Or.inl hp
  right
  change cut n < d at hd
  have old (t : ℕ) (ht' : 2 ≤ t) (hl : t < d) (hdv : t ∣ d) : t ∈ small n a := by
    have hv' := hdv.trans hv
    refine mem_small.mpr ⟨by omega,?_,hv'⟩
    by_contra! hgt
    exact Nat.find_min hex hl ⟨hgt, (show (t : ℝ) ≤ d by exact_mod_cast hl.le).trans hu, hv'⟩
  obtain ⟨p,hpd,hp2,hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ d)).mp hp
  obtain ⟨q,hq⟩ := hpd
  have hq2 : 2 ≤ q := by
    by_contra! hq1
    have hl := Nat.mul_le_mul_left p (show q ≤ 1 by omega)
    rw [← hq, mul_one] at hl
    omega
  have hqlt : q < d := by
    rw [hq]
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) (show 0 < q by omega)
  exact ⟨p,q,hq,hp2,hq2,old p hp2 hlt ⟨q,hq⟩,
    old q hq2 hqlt (by rw [hq]; exact dvd_mul_left _ _)⟩

private theorem large_prime_extra {n a p : ℕ} {x : Tag} {α : ℝ}
    (ht : 2 ≤ cut n) (hα : α < 1) (hx : x ∈ tags (cut n))
    (hs : small n a = label x) (hp : p.Prime) (hl : cut n < p)
    (hu : (p : ℝ) ≤ (cut n : ℝ) ^ (1 + α)) (hd : p ∣ a) :
    (x,p) ∈ events (cut n) α ∧ den x * p ∣ a := by
  have hm : p ≤ (cut n)^2 := by
    have ht' : (1 : ℝ) ≤ cut n := by exact_mod_cast (show 1 ≤ cut n by omega)
    have he := hu.trans (Real.rpow_le_rpow_of_exponent_le ht' (by linarith : 1 + α ≤ 2))
    rw [Real.rpow_two] at he
    exact_mod_cast he
  have hcop : Nat.Coprime p (den x) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hv
    rcases mem_insert.mp hx with rfl | hr
    · exact hp.not_dvd_one hv
    obtain ⟨hu',hv',_⟩ := (mem_filter.mp hr).2
    have hmem : p ∈ small n a := by
      rw [hs]
      rcases hp.dvd_mul.mp hv with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hp hu').mp h]; simp [label]
      · rw [(Nat.prime_dvd_prime_iff_eq hp hv').mp h]; simp [label]
    exact hl.not_ge (mem_small.mp hmem).2.1
  exact ⟨mem_union.mpr (Or.inr (mem_product.mpr ⟨hx,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.two_le,hm⟩,hp,Or.inl ⟨hl,hu⟩⟩⟩)),
    hcop.symm.mul_dvd_of_dvd_of_dvd (den_divides hx hs) hd⟩

private theorem square_extra {n a p q : ℕ} {x : Tag} {α : ℝ}
    (hx : x ∈ tags (cut n)) (hden : den x = p * q)
    (hp : p.Prime) (hc : Nat.Coprime p q) (hq : q ∣ a)
    (hl : cut n < p * p) (hu : (↑(p * p) : ℝ) ≤ (cut n : ℝ) ^ (1 + α))
    (hd : p * p ∣ a) (ht : p ≤ cut n) :
    (x,p) ∈ events (cut n) α ∧ den x * p ∣ a := by
  have he : p ∈ extras (cut n) α := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,ht.trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)⟩,hp,Or.inr ⟨?_,?_⟩⟩
    · rwa [pow_two]
    · simpa only [Nat.cast_mul,pow_two] using hu
  refine ⟨mem_union.mpr (Or.inr (mem_product.mpr ⟨hx,he⟩)),?_⟩
  rw [hden,show p*q*p = p^2*q by ring]
  exact (hc.pow_left 2).mul_dvd_of_dvd_of_dvd (by rwa [pow_two]) hq

theorem event_of_unstable {n a : ℕ} {x : Tag} {α : ℝ}
    (ht : 2 ≤ cut n) (hα : α < 1) (hx : x ∈ tags (cut n))
    (hs : small n a = label x) (h : ¬ Stable n α a) :
    ∃ k : ℕ, (x,k) ∈ events (cut n) α ∧ den x * k ∣ a := by
  obtain ⟨d,hl,hu,hd,hp | ⟨p,q,rfl,hp2,hq2,hpm,hqm⟩⟩ := first_crossing ht h
  · exact ⟨d,large_prime_extra ht hα hx hs hp hl hu hd⟩
  have hsplit (z : ℕ) (hz : 2 ≤ z) (hm : z ∈ small n a) : z = x.1 ∨ z = x.2 := by
    rw [hs] at hm
    simp only [label,mem_insert,mem_singleton] at hm
    exact hm.resolve_left (by omega)
  have hp := hsplit p hp2 hpm
  have hq := hsplit q hq2 hqm
  have hpair : x ∈ pairs (cut n) := by
    rcases mem_insert.mp hx with he | hr
    · rw [he] at hp
      simp at hp
      omega
    · exact hr
  obtain ⟨h1,h2,hlt,_⟩ := (mem_filter.mp hpair).2
  have hc := (Nat.coprime_primes h1 h2).mpr hlt.ne
  have narrow (hn : (x.1 : ℝ) * x.2 ≤ (cut n : ℝ) ^ (1 + α)) :
      (x,1) ∈ events (cut n) α ∧ den x * 1 ∣ a :=
    ⟨mem_union.mpr (Or.inl (mem_product.mpr
      ⟨mem_filter.mpr ⟨hpair,hn⟩,mem_singleton_self _⟩)), by
          rw [mul_one]; exact den_divides hx hs⟩
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact ⟨x.1,square_extra hx rfl h1 hc
      (mem_small.mp (show x.2 ∈ small n a by rw [hs]; simp [label])).2.2 hl hu hd
      (mem_small.mp hpm).2.1⟩
  · exact ⟨1,narrow (by simpa only [Nat.cast_mul] using hu)⟩
  · exact ⟨1,narrow (by simpa only [Nat.cast_mul,mul_comm] using hu)⟩
  · exact ⟨x.2,square_extra hx (Nat.mul_comm _ _) h2 hc.symm
      (mem_small.mp (show x.1 ∈ small n a by rw [hs]; simp [label])).2.2 hl hu hd
      (mem_small.mp hpm).2.1⟩

end ER4
