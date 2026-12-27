import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FactorLambda
-- SPDX-License-Identifier: Apache-2.0

/- The two strip tests. The minor arc is described by approximation of
q times the frequency, and the dual test uses only the Fourier bound. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High OGPLongProof.Arc Sampling.Arc
open scoped BigOperators Classical

lemma geometric_linear (θ : ℝ) (l h : ℕ) :
    ‖∑ b ∈ Icc l h, addPhase (θ*b)‖ * ‖addPhase θ - 1‖ ≤ 2 := by
  have he : (∑ b ∈ Icc l h, addPhase (θ*b)) =
      addPhase (θ*l)*∑ i ∈ range (h+1-l), addPhase θ ^ i := by
    rw [mul_sum]
    symm
    refine sum_nbij' (l+·) (·-l) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro b hb
      have := mem_Icc.mp hb
      exact mem_range.mpr (by omega)
    · intro i _;omega
    · intro b hb;have := mem_Icc.mp hb;omega
    · intro i _
      rw [Nat.cast_add,mul_add,phase_add,phase_nat_pow θ i]
  rw [he,norm_mul,phase_norm,one_mul,← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow,phase_norm]; norm_num)

lemma linear_return_large {θ V : ℝ} (hv : 0 < V) {l h : ℕ}
    (hs : V ≤ ‖∑ b ∈ Icc l h, addPhase (θ*b)‖) :
    near θ (1/V) := by
  refine ⟨round θ,?_⟩
  have hh := (mul_le_mul hs (round_phase θ) (by positivity) (norm_nonneg _)).trans
    (geometric_linear θ l h)
  rw [le_div_iff₀ hv]
  linarith

variable {N U T : ℕ} [NeZero N] {R E : ℝ}

def Minor (U T : ℕ) (R : ℝ) (θ : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ T^2 → ¬ near (q*θ) (4*R*T^2/U)

lemma linear_strip (hu : 0 < U) (hr : 2 ≤ R) (hT : 16*(8*R^2)^9 ≤ T)
    (k : ZMod N) (hk : Minor U T R (fraction k)) :
    StripTest U T (fun n => character k n) (1/R) := by
  have hR : 0 < R := by linarith
  have hT0 : (0:ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have ht : 0 < T := by exact_mod_cast hT0
  have hd : 1 ≤ 8*R^2 := by nlinarith
  have h1 : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have h2 : (8*R^2)^9 ≤ (T:ℝ) :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans hT
  have h3 : (8*R^2)^4 ≤ (T:ℝ) := (pow_le_pow_right₀ hd (by decide : 4 ≤ 9)).trans h2
  have h4 : (T:ℝ) ≤ (T:ℝ)^2 := le_self_pow₀ h1 (by norm_num)
  refine ⟨by positivity,?_,?_⟩
  · intro a ha haT l h _
    simp only [character_rep,Nat.cast_mul (α:=ℝ)]
    simp_rw [show ∀ b : ℕ, fraction k * (a*b:ℝ) = (a*fraction k)*b from fun _ => by ring]
    by_contra! hg
    apply hk a ha haT
    refine (linear_return_large (by positivity) hg.le).mono ?_
    rw [show 1 / (1/R*U/T^2) = R*T^2/U by field_simp]
    gcongr
    exact le_mul_of_one_le_left hR.le (by norm_num)
  · intro A hA hAU
    have ha := ht.trans_le hA
    have hAr := Nat.cast_le (α:=ℝ) |>.mpr hA
    have hx := size_box ha hAU
    have hb : (A:ℝ) ≤ (↑(U/A+1:ℕ):ℝ) := by exact_mod_cast hx.1
    apply product_minor hr (h3.trans hAr) (hT.trans (hAr.trans hb))
    intro q hq hq' hnear
    have hqT : q ≤ T^2 := by exact_mod_cast hq'.trans (h3.trans h4)
    apply hk q hq hqT
    refine hnear.mono ?_
    have hu' : (U:ℝ) ≤ (A:ℝ)*(↑(U/A+1:ℕ):ℝ) := by exact_mod_cast hx.2.1
    rw [show 4*(8*R^2)^8*(8*R^2/(↑(U/A+1:ℕ):ℝ))/A =
      4*(8*R^2)^9/(A*(↑(U/A+1:ℕ):ℝ)) by ring]
    apply div_le_div₀ (by positivity) _ (by positivity) hu'
    linarith only [h2,h4,le_mul_of_one_le_left (sq_nonneg (T:ℝ)) (by linarith : 1 ≤ R)]

lemma dual_strip [Fact N.Prime] {K : ℕ} {δ : ℝ}
    (hr : 2 ≤ R) (hRE : (8*(8*R^2)^2)^100 ≤ E) (hT : E^200 ≤ T) (ht : T^2 < N)
    (hN : 8*U ≤ N) (hN' : (N:ℝ) ≤ E*U)
    (hK : ∀ n : ℕ, 0 < n → n ≤ N → n.divisors.card ≤ K) (hK' : (K:ℝ) ≤ E)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hc : ∀ k, ‖coeff f k‖ ≤ δ)
    (hδ : δ ≤ 1/E^165) (hd : fee N * (N * δ) ≤ (1/R)*U/T^2) :
    StripTest U T (fun n => dual 3 f n) (1/R) := by
  have hr0 : 0 < R := by linarith
  have hE : 0 < E := lt_of_lt_of_le (by positivity) hRE
  have ht0 : 0 < T := by exact_mod_cast (show (0:ℝ) < T from lt_of_lt_of_le (by positivity) hT)
  refine ⟨by positivity,?_,?_⟩
  · intro a ha hat l h hh
    have ha' : (a:ZMod N) ≠ 0 := by
      intro he
      have hz := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (hat.trans_lt ht),ZMod.val_zero] at hz
      omega
    have hn : 0 < N := NeZero.pos _
    simp only [Nat.cast_mul]
    exact (progressions (dual_small hf hc) (isUnit_iff_ne_zero.mpr ha') l h (by omega)).trans hd
  · intro A hA hAU
    obtain ⟨hab,hu,hb⟩ := size_box (ht0.trans_le hA) hAU
    have hcN : 4*A*(U/A+1) ≤ N := by rw [mul_assoc];omega
    have hcN' : (N:ℝ) ≤ E*((A:ℝ)*(↑(U/A+1:ℕ):ℝ)) :=
      hN'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hE.le)
    apply product_dual hr hRE (hT.trans (Nat.cast_le.mpr hA)) hab hcN hcN' _ hK' hf
      (fun k => (hc k).trans hδ)
    intro n hn hn'
    exact hK n hn (hn'.le.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))).trans hcN))

end Conjectures.Goldbach.Maynard11over21.Single
