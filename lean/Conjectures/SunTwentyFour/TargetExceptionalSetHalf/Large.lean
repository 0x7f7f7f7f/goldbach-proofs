import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Base

-- Based on the Fourier conventions, Parseval argument and arc summation of
-- allezgavin in S24, with the sharp additive large sieve by stardustlc666.
open Finset S24
open scoped Classical ComplexConjugate
noncomputable section
namespace HalfSun

private def waveSum (q : ℕ) [NeZero q] (s : Finset ℕ) (B : ℕ → ℂ) (x : ZMod q) : ℂ :=
  (∑ k ∈ s, B k * back q k x.val) / (q : ℂ)

private lemma wave_full (q : ℕ) [NeZero q] (b : ℕ → ℂ) (N : ℕ) (x : ZMod q) :
    classSum q b N x = waveSum q (Icc 1 q) (signal (Icc 1 N) b q) x := by
  have hq : 1 ≤ q := NeZero.pos q
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  simp only [classSum, waveSum, signal, sum_mul, mul_assoc]
  rw [sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, wav_orthogonal hq, Nat.mod_eq_of_lt x.val_lt, ← ZMod.val_natCast]
  have he (a b : ZMod q) : a.val = b.val ↔ a = b := by
    refine ⟨fun h => ?_, fun h => congrArg ZMod.val h⟩
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod q)) h
  simp only [he]
  split <;> simp [hq']

private lemma wave_orth {q : ℕ} [NeZero q] {k t : ℕ} (hk : k ∈ Icc 1 q)
    (ht : t ∈ Icc 1 q) :
    (∑ x : ZMod q, back q t x.val * wav q k x.val) = if t = k then (q : ℂ) else 0 := by
  have hh (x : ZMod q) : back q t x.val * wav q k x.val =
      ZMod.stdAddChar (x * ((k : ZMod q) - (t : ZMod q))) := by
    rw [mul_comm, show wav q k x.val = wav q x.val k by unfold wav; rw [mul_comm (k:ℂ)],
      show back q t x.val = back q x.val t by
        unfold back SunFourier.e
        push_cast
        rw [mul_comm (t:ℂ)],
      wav_product, ZMod.natCast_zmod_val]
  simp_rw [hh]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  have he : (k : ZMod q) = (t : ZMod q) ↔ t = k := by
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
    constructor
    · intro h
      have hv := congrArg ZMod.val (show ((k-1 : ℕ) : ZMod q) = ((t-1 : ℕ) : ZMod q) by
        rw [Nat.cast_sub hk₁, Nat.cast_sub ht₁, h])
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show k-1 < q by omega),
        Nat.mod_eq_of_lt (show t-1 < q by omega)] at hv
      omega
    · rintro rfl
      rfl
  simp only [sub_eq_zero, he]
  split <;> simp

private lemma wave_coeff {q : ℕ} [NeZero q] {s : Finset ℕ} (hs : s ⊆ Icc 1 q)
    (B : ℕ → ℂ) {k : ℕ} (hk : k ∈ s) :
    (∑ x : ZMod q, waveSum q s B x * wav q k x.val) = B k := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  simp only [waveSum, div_mul_eq_mul_div, sum_mul, mul_assoc]
  rw [← Finset.sum_div, sum_comm]
  simp_rw [← mul_sum]
  rw [sum_congr (s₂ := s) (g := fun t => B t * (if t = k then (q : ℂ) else 0))
    rfl (fun t ht => by rw [wave_orth (hs hk) (hs ht)])]
  simp [mul_ite, hk, hq]

private lemma wave_mass {q : ℕ} [NeZero q] {s : Finset ℕ} (hs : s ⊆ Icc 1 q)
    (B : ℕ → ℂ) : mass (waveSum q s B) = ∑ k ∈ s, ‖B k‖^2 / q := by
  have hh (x : ZMod q) : conj (waveSum q s B x) =
      (∑ k ∈ s, wav q k x.val * conj (B k)) / (q : ℂ) := by
    simp only [waveSum, map_div₀, map_sum, map_mul, back_conj, map_natCast]
    simp_rw [mul_comm (conj (B _))]
  apply Complex.ofReal_injective
  simp only [mass,Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj, hh, ← mul_div_assoc, mul_sum, ← mul_assoc]
  rw [← Finset.sum_div, ← Finset.sum_div, sum_comm]
  congr 1
  exact sum_congr rfl fun k hk => by rw [← sum_mul, wave_coeff hs B hk]

private lemma low_size {q : ℕ} [NeZero q] (K : ℕ) :
    ((Icc 1 q).filter fun k => q / k.gcd q ≤ K).card ≤ K^2 := by
  let F (x : ℕ × ℕ) := q / x.1 * x.2
  have hq : 1 ≤ q := NeZero.pos q
  have hsub : ((Icc 1 q).filter fun k => q / k.gcd q ≤ K) ⊆
      ((Icc 1 K) ×ˢ (Icc 1 K)).image F := by
    intro k hk
    obtain ⟨hk,hK⟩ := mem_filter.mp hk
    obtain ⟨hk,hkq⟩ := mem_Icc.mp hk
    have hg := Nat.gcd_pos_of_pos_right k (show 0 < q from hq)
    refine mem_image.mpr ⟨(q / k.gcd q, k / k.gcd q), mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_right k hq) hg, hK⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left q hk) hg,
        (Nat.div_le_div_right hkq).trans hK⟩⟩, ?_⟩
    dsimp only [F]
    rw [Nat.div_div_self (Nat.gcd_dvd_right k q) (NeZero.ne q),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left k q)]
  exact (card_le_card hsub).trans (card_image_le.trans (by simp [Nat.card_Icc, sq]))

private lemma low_est (q : ℕ) [NeZero q] (b : ℕ → ℂ) (N K : ℕ) (x : ZMod q) :
    ‖waveSum q ((Icc 1 q).filter fun k => q / k.gcd q ≤ K) (signal (Icc 1 N) b q) x‖ ≤
      (K:ℝ)^2 * (∑ i ∈ Icc 1 N, ‖b i‖) / q := by
  rw [waveSum, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul, back_norm, mul_one]
  calc
    _ ≤ ∑ _k ∈ (Icc 1 q).filter (fun k => q / k.gcd q ≤ K), ∑ i ∈ Icc 1 N, ‖b i‖ := by
      apply sum_le_sum
      intro k _
      unfold signal
      refine (norm_sum_le ..).trans_eq ?_
      simp only [norm_mul, wav_norm, mul_one]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast low_size (q := q) K) (by positivity)

private lemma reduced_energy {Q N : ℕ} (hQ : 1 ≤ Q) (hN : Q^2 ≤ N) (b : ℕ → ℂ) :
    (∑ p ∈ red Q, ‖signal (Icc 1 N) b p.1 p.2‖^2) ≤
      4 * (N : ℝ) * ∑ i ∈ Icc 1 N, ‖b i‖^2 := by
  have hn : 1 ≤ N := (Nat.one_le_pow 2 Q hQ).trans hN
  rw [red, sum_sigma]
  simp_rw [signal, wav_compat]
  refine le_trans (le_of_eq ?_)
    ((Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp N Q hn hQ b).trans ?_)
  · apply sum_congr rfl
    intro q _
    apply sum_congr (by ext; simp)
    exact fun _ _ => rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show N - 1 + Q^2 ≤ 4 * N by omega)

private lemma large_arc {K N : ℕ} (hK : 1 ≤ K) (b : ℕ → ℂ)
    (m q k : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (if ¬ (m*q) / (m*k).gcd (m*q) ≤ K then
      ‖signal (Icc 1 N) b (m*q) (m*k)‖^2 / ((m*q : ℕ) : ℝ) else 0) ≤
      (m:ℝ)⁻¹ * (‖signal (Icc 1 N) b q k‖^2 / K) := by
  split
  · rename_i h
    have hd : m ≤ (m*k).gcd (m*q) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hm hq))
        (Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _))
    have hle : K ≤ q :=
      (lt_of_not_ge h).le.trans ((Nat.div_le_div_left hd hm).trans_eq (Nat.mul_div_cancel_left _ hm))
    rw [signal_drop hm, Nat.cast_mul, mul_comm (m : ℝ), div_mul_eq_div_div,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg _) (by exact_mod_cast (show 0 < K from hK)) (by exact_mod_cast hle)) (by positivity)
  · positivity

private lemma high_est {Q K N : ℕ} (hQ : 1 ≤ Q) (hK : 1 ≤ K) (hN : Q^2 ≤ N) (b : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ∑ k ∈ Icc 1 q, if ¬ q / k.gcd q ≤ K then
      ‖signal (Icc 1 N) b q k‖^2 / q else 0) ≤
      4 * (N:ℝ) * (1 + Real.log Q) * (∑ i ∈ Icc 1 N, ‖b i‖^2) / K := by
  refine (arc_sum (g := fun q k => ‖signal (Icc 1 N) b q k‖^2 / K)
    (fun _ _ => by positivity) (fun m q k hm hq _ _ _ => large_arc hK b m q k hm hq)).trans ?_
  rw [← Finset.sum_div]
  have hl : 0 ≤ Real.log (Q:ℝ) := Real.log_natCast_nonneg Q
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (reduced_energy hQ hN b) (show (0:ℝ) ≤ K by positivity))
    (show 0 ≤ 1 + Real.log (Q:ℝ) by positivity)).trans_eq ?_
  ring

theorem large (Q K N : ℕ) (hQ : 1 ≤ Q) (hK : 1 ≤ K) (hN : Q^2 ≤ N)
    (b : ℕ → ℂ) :
    ∃ l e : (q : ℕ) → [NeZero q] → ZMod q → ℂ,
      (∀ (q : ℕ) [NeZero q], ∀ x, classSum q b N x = l q x + e q x) ∧
      (∀ (q : ℕ) [NeZero q], ∀ x, ‖l q x‖ ≤ (K:ℝ)^2 * (∑ i ∈ Icc 1 N, ‖b i‖) / q) ∧
      (∑ q ∈ Icc 1 Q, (if h : 0 < q then
        letI : NeZero q := ⟨h.ne'⟩
        mass (e q) else 0)) ≤
        4 * (N:ℝ) * (1 + Real.log Q) * (∑ i ∈ Icc 1 N, ‖b i‖^2) / K := by
  refine ⟨fun q [_] => waveSum q ((Icc 1 q).filter fun k => q / k.gcd q ≤ K)
      (signal (Icc 1 N) b q),
    fun q [_] => waveSum q ((Icc 1 q).filter fun k => ¬ q / k.gcd q ≤ K)
      (signal (Icc 1 N) b q), ?_, ?_, ?_⟩
  · intro q _ x
    rw [wave_full]
    simp only [waveSum, ← add_div, sum_filter_add_sum_filter_not]
  · intro q _ x
    exact low_est q b N K x
  · refine le_trans (le_of_eq ?_) (high_est hQ hK hN b)
    apply sum_congr rfl
    intro q hq
    have hp : 0 < q := (mem_Icc.mp hq).1
    let : NeZero q := ⟨hp.ne'⟩
    rw [dite_eq_left hp]
    exact (wave_mass (filter_subset _ _) _).trans (sum_filter ..)

end HalfSun
end
