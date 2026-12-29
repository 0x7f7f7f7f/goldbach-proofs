import Conjectures.TriangleLogSaving.Hd04.FourSieve

/-! Pull back four forbidden residues along an invertible affine map. -/

open Finset

namespace HD04.FP

lemma pullback {p a r : ℕ} {F : ℕ → Finset ℕ} (hp : p.Prime)
    (hr : ¬ p ∣ r) (hf : FourSieve.Sieve.Valid F p) :
    ((range p).filter (fun j => (a+r*j) % p ∈ F p)).card = 4 := by
  have h := FourSieve.Sieve.sum_affine p a r hp.pos (hp.coprime_iff_not_dvd.mpr hr)
    (fun j => if j ∈ F p then (1 : ℝ) else 0)
  have he : ((range p).filter (fun j => j ∈ F p)) = F p := by
    ext j
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hf.1 h,h⟩⟩
  rw [← sum_filter, ← sum_filter, he, sum_const, sum_const, hf.2,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h
  exact_mod_cast h

theorem affine_sieve (Y N M a r : ℕ) (hY : 2 ≤ Y) (hN : 0 < N)
    (S : Finset ℕ) (hS : S ⊆ range M) (F : ℕ → Finset ℕ)
    (hs : ∀ p : ℕ, 9 ≤ p → p ≤ Y → p.Prime → ¬ p ∣ N →
      ¬ p ∣ r ∧ FourSieve.Sieve.Valid F p ∧ ∀ x ∈ S, (a+r*x) % p ∉ F p) :
    (S.card : ℝ) ≤ FourSieve.C * FourSieve.W N * M / (Real.log Y)^4 + FourSieve.C * (Y : ℝ)^16 := by
  apply FourSieve.sieve_card Y N M hY hN S hS
  intro p hp hy hpr hn
  obtain ⟨hr,hf,hx⟩ := hs p hp hy hpr hn
  refine ⟨_, filter_subset _ _, pullback (a := a) hpr hr hf, ?_⟩
  intro i hi hm
  apply hx i hi
  have he : (a + r*(i % p)) % p = (a+r*i) % p := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  exact he ▸ (mem_filter.mp hm).2

end HD04.FP
