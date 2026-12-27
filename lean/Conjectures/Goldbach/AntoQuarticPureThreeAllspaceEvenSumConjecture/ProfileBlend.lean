import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LiftRows
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LogBucket

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.LocalProfile, revision 2e79e8c715 (Apache-2.0).

section

/-!
Condition on both unit lifts. With the first lift fixed, multiplication
by it sends the second lift set bijectively onto the output lift set.
Average over the first lift by convexity.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.LogGrid
open Semi Supply Edge

variable {D M : Level} {N T : ℕ} [NeZero N] [Fintype (Residue.Ring D)]
  {x y : Residue.Ring M} {h : D ≤ M}

omit [NeZero N] in
theorem profile_blend {ι : Type*} {I : Finset ι} {p : ι → ℝ} {f : ι → Grid N → ℂ}
    (hp : ∀ i ∈ I, 0 ≤ p i) (hu : ∑ i ∈ I, p i = 1)
    (hf : ∀ i ∈ I, Profile T h x (f i)) : Profile T h x (blend I p f) := by
  constructor
  · intro v hv
    obtain ⟨i,hi,hn⟩ := blend_support hv
    exact (hf i hi).support v hn
  · intro w hw
    simp only [blend,Complex.re_sum,Complex.re_ofReal_mul]
    rw [sum_comm]
    simp only [← mul_sum]
    have hh := sum_le_sum (s:=I) fun i hi =>
      mul_le_mul_of_nonneg_left ((hf i hi).mass w hw) (hp i hi)
    rw [← sum_mul,hu,one_mul] at hh
    exact hh
  intro w hw
  refine (sum_le_sum fun z _ => blend_jensen hp hu f (reduce N z)).trans ?_
  rw [sum_comm]
  simp only [← mul_sum]
  have hh := sum_le_sum (s:=I) fun i hi =>
    mul_le_mul_of_nonneg_left ((hf i hi).moment w hw) (hp i hi)
  rw [← sum_mul,hu,one_mul] at hh
  exact hh

private lemma weight_moment {p H V : ℝ} (hp : 0 ≤ p) (hh : 0 < H) (hv : 0 < V)
    (hb : p*H ≤ 1.00001) : p^2 * (1.61/V) ≤ 1.65/(V*H^2) := by
  have hs := pow_le_pow_left₀ (mul_nonneg hp hh.le) hb 2
  rw [mul_pow] at hs
  field_simp
  linarith only [hs]

private lemma blend_fixed {a : Residue.Ring D} (hd : 0 < D) (hN : 32*T<N)
    (hx : IsUnit x) (hy : IsUnit y) (ha : a ∈ lifts h x) {p : Residue.Ring D → ℝ}
    (hp : ∀ b ∈ lifts h y, 0 ≤ p b)
    (hw : ∀ b ∈ lifts h y, p b * (lifts h (x*y)).card ∈ Set.Icc (0.99999:ℝ) 1.00001)
    {f : Residue.Ring D → Grid N → ℂ} (hf : ∀ b ∈ lifts h y, Single T (a*b) (f b)) :
    Profile T h (x*y) (blend (lifts h y) p f) := by
  have hh : 0 < ((lifts h (x*y)).card:ℝ) := by
    exact_mod_cast card_pos.mpr (lifts_nonempty hd h (hx.mul hy))
  have he (b) (hb : b ∈ lifts h y) (u : Quad) (hu : u ∈ bulk D T (a*b)) :
      blend (lifts h y) p f (reduce N u) = (p b:ℂ) * f b (reduce N u) := by
    apply blend_one hb
    intro c hc hne
    exact (mem_lifts.mp ha).2.mul_right_injective ((hf c hc).only hN hu hne)
  constructor
  · intro z hz
    obtain ⟨b,hb,hb'⟩ := blend_support hz
    obtain ⟨v,hv,hr,hv'⟩ := (hf b hb).support _ hb'
    exact ⟨v,hv,hr,hv' ▸ mul_mem_lifts ha hb⟩
  · intro w hw'
    obtain ⟨b,hb,rfl⟩ := (mul_lifts_bijective ha y).surjOn hw'
    have hv := (hf b hb).bulk_mass hN
    calc
      _ ≤ p b := (div_le_iff₀ hh).mpr (le_trans (by norm_num) (hw b hb).1)
      _ = p b * (∑ u ∈ bulk D T (a*b), (f b (reduce N u)).re) := by rw [hv,mul_one]
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun u hu => by rw [he b hb u hu,Complex.re_ofReal_mul]
  intro w hw'
  obtain ⟨b,hb,rfl⟩ := (mul_lifts_bijective ha y).surjOn hw'
  refine le_trans ?_ (weight_moment (hp b hb) hh (share_pos hd T) (hw b hb).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hf b hb).bulk_moment hN) (sq_nonneg _))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun u hu => ?_)
  rw [he b hb u hu,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]


private lemma parts_wave {ι : Type*} {I : Finset ι} {P : ι → Finset Quad}
    {S : Finset Quad} (hp : Parts I P S) (L : Finset Quad) (ξ : Freq N) :
    Fejer.wave (measure N L S) ξ =
      ∑ i ∈ I, (weight S (P i):ℂ) * Fejer.wave (measure N L (P i)) ξ := by
  simp only [wave_measure]
  rw [expect_comm,hp.avg]
  exact sum_congr rfl fun i _ => congrArg (_ * ·) (expect_comm _ _ _)

theorem lift_profile {L R : Finset Quad} {P Q : Residue.Ring D → Finset Quad}
    (hd : 0 < D) (h : D ≤ M) (hN : 32*T<N) (hx : IsUnit x) (hy : IsUnit y)
    (hL : L.Nonempty) (hR : R.Nonempty)
    (hp : Parts (lifts h x) P L) (hq : Parts (lifts h y) Q R)
    (hw : ∀ b ∈ lifts h y, weight R (Q b) * (lifts h (x*y)).card ∈ Set.Icc (0.99999:ℝ) 1.00001)
    {U : Freq N → Prop} {ε : ℝ}
    (hf : ∀ a ∈ lifts h x, ∀ b ∈ lifts h y,
      ∃ f : Grid N → ℂ, Single T (a*b) f ∧
        ∀ ξ, U ξ → ‖Fejer.wave f ξ - Fejer.wave (measure N (P a) (Q b)) ξ‖ ≤ ε) :
    ∃ S, Profile T h (x*y) S ∧
      ∀ ξ, U ξ → ‖Fejer.wave S ξ - Fejer.wave (measure N L R) ξ‖ ≤ ε := by
  choose! F hF herror using hf
  let p := fun a => weight L (P a)
  let q := fun b => weight R (Q b)
  let G := fun a => blend (lifts h y) q (F a)
  have hp' (i) (_ : i ∈ lifts h x) : 0 ≤ p i := weight_nn _ _
  have hq' (i) (_ : i ∈ lifts h y) : 0 ≤ q i := weight_nn _ _
  refine ⟨blend (lifts h x) p G,profile_blend hp' (hp.unit hL) ?_,?_⟩
  · intro a ha
    exact blend_fixed hd hN hx hy ha hq' hw (hF a ha)
  intro ξ hξ
  have he : Fejer.wave (measure N L R) ξ =
      ∑ a ∈ lifts h x, (p a:ℂ) * Fejer.wave (measure N (P a) R) ξ := by
    simp only [wave_measure]
    exact hp.avg _
  rw [he]
  apply blend_close hp' (hp.unit hL)
  intro a ha
  rw [parts_wave hq (P a) ξ]
  exact blend_close hq' (hq.unit hR) ξ _ (fun b hb => herror a ha b hb ξ hξ)

end Quartic3.LogGrid

end
end

