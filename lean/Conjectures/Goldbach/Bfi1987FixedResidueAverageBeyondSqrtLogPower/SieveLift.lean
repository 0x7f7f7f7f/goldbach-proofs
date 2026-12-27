import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveOutput
-- SPDX-License-Identifier: Apache-2.0

/- An integer interval in the additive group, normalized at the outset
so both tests apply without any boundedness convention on the weights. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High Sampling.Cubes
open scoped BigOperators Classical

def liftSlice (N L U : ℕ) (M : ℝ) (f : ℕ → ℂ) (x : ZMod N) :=
  clip L U f x.val / (M:ℂ)

variable {N L U T : ℕ} [NeZero N] {M C R E δ : ℝ} {f : ℕ → ℂ}

lemma liftSlice_apply {n : ℕ} (hu : U < N) (hn : n ∈ Icc L U) :
    liftSlice N L U M f n = f n / (M:ℂ) := by
  rw [liftSlice,ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt hu),clip,ite_eq_left hn]

lemma liftSlice_one (hm : 0 < M) (hf : ∀ n ∈ Icc L U, ‖f n‖ ≤ M)
    (x : ZMod N) : ‖liftSlice N L U M f x‖ ≤ 1 := by
  rw [liftSlice,norm_div,Complex.norm_of_nonneg hm.le,div_le_one hm,clip]
  split
  · exact hf _ ‹_›
  · exact norm_zero.trans_le hm.le

lemma liftSlice_sum (hu : U < N) (M : ℝ) (f : ℕ → ℂ) (w : ZMod N → ℂ) :
    (𝔼 x, liftSlice N L U M f x * w x) =
      (∑ n ∈ Icc L U, f n * w n) / (M:ℂ) / N := by
  rw [expect_eq_sum_div_card,card_univ,ZMod.card]
  congr 1
  simp only [liftSlice,clip,ite_div,zero_div,ite_mul,zero_mul,← sum_filter,
    div_mul_eq_mul_div,← sum_div]
  congr 1
  refine sum_nbij' ZMod.val (fun n => (n:ZMod N)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hx => (mem_filter.mp hx).2
  · intro n hn
    rw [mem_filter,ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt hu)]
    exact ⟨mem_univ _,hn⟩
  · exact fun x _ => ZMod.natCast_zmod_val _
  · exact fun n hn => ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt hu)
  · intro x hx
    rw [ZMod.natCast_zmod_val]

lemma liftSlice_coeff (hu : U < N) (hm : 0 < M) (f : ℕ → ℂ) (k : ZMod N) :
    ‖coeff (liftSlice N L U M f) k‖ =
      ‖∑ n ∈ Icc L U, f n * character k n‖ / M / N := by
  rw [coeff,liftSlice_sum hu,norm_div,norm_div,Complex.norm_natCast,Complex.norm_of_nonneg hm.le]

lemma liftSlice_cube (hu : U < N) (hm : 0 < M)
    (hs : Tested L U T C f)
    (hg : StripTest U T (fun n => dual 3 (liftSlice N L U M f) n) (1/R)) :
    gowersNorm 3 (liftSlice N L U M f)^8 ≤ C * (1/R*U) / M / N := by
  rw [show 8=2^(2+1) from rfl,show 3=2+1 from rfl,norm_eq_cube,cube_dual,
    liftSlice_sum hu,norm_div,norm_div,Complex.norm_natCast,Complex.norm_of_nonneg hm.le]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hs.bound hg L le_rfl) hm.le)
    (Nat.cast_nonneg _)

lemma liftSlice_small [Fact N.Prime] {K : ℕ}
    (hr : 2 ≤ R) (hRE : (8*(8*R^2)^2)^100 ≤ E) (hT : E^200 ≤ T) (ht : T^2 < N)
    (hN : 8*U ≤ N) (hN' : (N:ℝ) ≤ E*U)
    (hK : ∀ n : ℕ, 0 < n → n ≤ N → n.divisors.card ≤ K) (hK' : (K:ℝ) ≤ E)
    (hm : 0 < M) (hf : ∀ n ∈ Icc L U, ‖f n‖ ≤ M) (hs : Tested L U T C f)
    (hc : ∀ k, ‖coeff (liftSlice N L U M f) k‖ ≤ δ)
    (hδ : δ ≤ 1/E^165) (hd : Sampling.Arc.fee N * (N * δ) ≤ (1/R)*U/T^2) :
    gowersNorm 3 (liftSlice N L U M f)^8 ≤ C * (1/R*U) / M / N := by
  have hn : 0 < N := NeZero.pos _
  exact liftSlice_cube (by omega) hm hs
    (dual_strip hr hRE hT ht hN hN' hK hK' (liftSlice_one hm hf) hc hδ hd)

end Conjectures.Goldbach.Maynard11over21.Single
