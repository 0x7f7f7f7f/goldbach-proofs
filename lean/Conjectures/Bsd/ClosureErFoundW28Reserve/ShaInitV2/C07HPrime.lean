import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/Square/{HPrime,Roof,WC/Clip}.lean.
   Transfer is made explicit using the common germ representation. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2
open Filter Conjectures.Bsd.ShaAvArenaV2.NSA Conjectures.Bsd.ShaAvArenaV2.ShelfModel

namespace HPrime

variable (p : HPrime)

theorem nat_two_le : 2 ≤ p.nat := by
  obtain ⟨j, q, hq⟩ := hy_single_germ (α := Nat.Primes) p
  change hyPred₂ (· ≤ ·) (std (2 : ℕ)) (hyMap (fun q : Nat.Primes => q.val) p)
  rw [← hq, ← germ_const j (2 : ℕ), hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i => (q i).property.two_le)

theorem num_two_le : 2 ≤ p.num := by
  obtain ⟨j, q, hq⟩ := hy_single_germ (α := Nat.Primes) p
  change hyPred₂ (· ≤ ·) (std (2 : ℝ))
    (hyMap (fun n : ℕ => (n : ℝ)) (hyMap (fun q : Nat.Primes => q.val) p))
  rw [← hq, ← germ_const j (2 : ℝ), hyMap_germ, hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i => by
    exact_mod_cast (q i).property.two_le)

theorem nat_pos : 0 < p.nat := by
  have h : (0 : Hy ℕ) < 2 := by
    change hyPred₂ (· < ·) (std (0 : ℕ)) (std (2 : ℕ))
    rw [← germ_const Stage.first (0 : ℕ), ← germ_const Stage.first (2 : ℕ)]
    exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun _ => by decide)
  exact h.trans_le p.nat_two_le

theorem num_pos : 0 < p.num := lt_of_lt_of_le (by norm_num) p.num_two_le

theorem log_bounds : 1/2 ≤ p.log ∧ p.log ≤ p.num := by
  have h := p.num_two_le
  obtain ⟨j, f, hf⟩ := hy_single_germ p.num
  change hyPred₂ (· ≤ ·) (std (2 : ℝ)) p.num at h
  rw [← hf, ← germ_const j (2 : ℝ), hyPred₂_iff] at h
  have hh : (1 / 2 : Hy ℝ) = std (1 / 2 : ℝ) :=
    hyMap₂_std (· / ·) (1 : ℝ) (2 : ℝ)
  unfold log hlog
  rw [hh, ← hf, hyMap_germ, ← germ_const j (1 / 2 : ℝ)]
  constructor
  · apply (hyPred₂_iff (· ≤ ·)).mpr
    apply h.mono
    intro i hi
    have ht : 1 / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ht.trans (Real.log_le_log (by norm_num) hi)
  · exact (hyPred₂_iff (· ≤ ·)).mpr (h.mono fun i hi =>
      Real.log_le_self (by linarith : (0 : ℝ) ≤ f i))

theorem log_pos : 0 < p.log := lt_of_lt_of_le (by norm_num) p.log_bounds.1

end HPrime

namespace Roof

variable {G : W1.Scale} (t : Roof G)

theorem pays_subset : ∀ ⦃p : HPrime⦄, p ∈ t.pays → p ∈ t.primes :=
  fun _ => t.only

theorem primes_light : Light G t.primes := by
  constructor
  obtain ⟨n, hn⟩ := ScaleExt.mod_iff.mp t.small.bound
  obtain ⟨m, hm⟩ := ScaleExt.mod_iff.mp t.r_le_G
  apply ScaleExt.mod_iff.mpr
  refine ⟨m * n, ?_⟩
  rw [pow_mul]
  exact hn.trans (pow_le_pow_left₀ (ScaleExt.v_pos t.r).le ((le_abs_self _).trans hm) n)

@[simp] theorem rate_fast {t : Roof G} : t.fast.rate = ScaleExt.res G t.h.v := rfl

end Roof
end Conjectures.Bsd.ShaInitialV2.W2
