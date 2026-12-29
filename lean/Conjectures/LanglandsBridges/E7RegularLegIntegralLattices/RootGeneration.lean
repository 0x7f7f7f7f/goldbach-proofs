import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RankOne
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Simple
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Valuation

noncomputable section
open scoped Classical
namespace ERL

variable {k : Type} [Field k] [CharP k 3]

private theorem mem_of_reflection (V : Submonoid (Op (F k))) {a b : L}
    (ha : Rt a) (hb : Rt b) {t : F k} (ht : t ≠ 0)
    (hp : rep a t ∈ V) (hn : rep a (-t) ∈ V) (z : F k)
    (h : ∀ s : F k, s = 1 ∨ s = -1 →
      x (ERL.refl a b) (z * (s * t ^ (-ip a b))) ∈ V) : x b z ∈ V := by
  obtain ⟨s, hs, he⟩ := rep_x ha ht hb z
  have hi := rep_inverse ha (-t)
  rw [neg_neg] at hi
  have hm := V.mul_mem hn (V.mul_mem (h s hs) hp)
  rw [← he, ← mul_assoc, hi, one_mul] at hm
  exact hm

private theorem upper_root_mem (V : Submonoid (Op (F k))) (hu : Upper (F k) ≤ V)
    (hr : ∀ (i : I) (z : F k), Exact 0 z → rep (e i) z ∈ V)
    (m : ℕ) (b : L) (hb : Rt b) (hh : -(m : ℤ) < ht b) (z : F k) : x b z ∈ V := by
  induction m using Nat.strong_induction_on generalizing b z with
  | ind m ih =>
    by_cases h : 0 < ht b
    · apply hu
      apply Submonoid.subset_closure
      exact ⟨b, ⟨hb, h⟩, z, rfl⟩
    have hn := root_ht_ne hb
    obtain ⟨i, hi⟩ := simple_up hb (by omega)
    refine mem_of_reflection V (rt_e i) hb one_ne_zero (hr i 1 exact_one)
      (hr i (-1) exact_one.neg) z ?_
    intro s _
    exact ih (m - 1) (by omega) _ (rt_refl (rt_e i) hb)
      (by rw [simple_refl_ht]; omega) _

theorem generate_upper (V : Submonoid (Op (F k))) (hu : Upper (F k) ≤ V)
    (hr : ∀ (i : I) (z : F k), Exact 0 z → rep (e i) z ∈ V) :
    words (F k) Rt ≤ V := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨b, hb, z, rfl⟩
  exact upper_root_mem V hu hr ((-ht b).toNat + 1) b hb (by omega) z

private theorem affine_reflection_height {a : L} {d : ℤ} (ha : iwStep a d) (b : L) (n : ℤ) :
    12 * (n - d * ip a b) - ht (ERL.refl a b) = 12 * n - ht b - ip a b := by
  rw [ERL.refl, sub_eq_add_neg b, ht_add, ht_neg, ht_smul]
  linear_combination -ip a b * ha.basic.2.1

private theorem iw_root_mem (V : Submonoid (Op (F k))) (hu : iw k ≤ V)
    (hr : ∀ (a : L) (d : ℤ), iwStep a d → ∀ z : F k, Exact d z → rep a z ∈ V)
    (m : ℕ) (b : L) (hb : levi b) (n : ℤ) (hh : -(m : ℤ) < 12 * n - ht b)
    (z : F k) (hz : Exact n z) : x b z ∈ V := by
  induction m using Nat.strong_induction_on generalizing b n z with
  | ind m ih =>
    by_cases h : 0 < 12 * n - ht b
    · apply hu
      apply Submonoid.subset_closure
      exact Or.inl ⟨b, hb, z, hz.mono ((deg_iff hb n).mpr h), rfl⟩
    obtain ⟨a, d, ha, hi⟩ := iw_up hb
    have ht : Exact d (tau k ^ d) := by simpa using (exact_tau k).zpow d
    refine mem_of_reflection V ha.basic.1.1 hb.1 ht.ne (hr a d ha _ ht)
      (hr a d ha _ ht.neg) z ?_
    intro s hs
    have hs' : Exact 0 s := by
      rcases hs with rfl | rfl
      · exact exact_one
      · exact exact_one.neg
    refine ih (m - 1) (by omega) _ (levi_refl ha.basic.1 hb) (n - d * ip a b) ?_ _ ?_
    · rw [affine_reflection_height ha]
      omega
    · simpa only [mul_neg, zero_add, sub_eq_add_neg] using
        hz.mul (hs'.mul (ht.zpow (-ip a b)))

theorem generate_iw (V : Submonoid (Op (F k))) (hu : iw k ≤ V)
    (hr : ∀ (a : L) (d : ℤ), iwStep a d → ∀ z : F k, Exact d z → rep a z ∈ V) :
    Levi (F k) ≤ V := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨b, hb, z, rfl⟩
  by_cases hz : z = 0
  · rw [hz, x_zero]
    exact V.one_mem
  obtain ⟨n, hn⟩ := exists_exact hz
  exact iw_root_mem V hu hr ((ht b - 12 * n).toNat + 1) b hb n (by omega) z hn

end ERL
