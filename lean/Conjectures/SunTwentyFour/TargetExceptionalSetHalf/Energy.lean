import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Base

-- We use the Fourier identities, hit counts and divisor bound of allezgavin
-- from S24 and S24Cone, and the Jacobi two-square formula by konano.
open Finset S24
open scoped Classical ComplexConjugate
noncomputable section
namespace HalfSun

private def collision {α : Type} (s : Finset α) (f : α → ℕ) (q : ℕ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, if f x % q = f y % q then (1 : ℝ) else 0

private lemma off_diag {N x y : ℕ} (Q : ℕ) {D : ℝ}
    (hD : ∀ n : ℕ, n ≤ N → n ≠ 0 → (n.divisors.card : ℝ) ≤ D)
    (hx : x ≤ N) (hy : y ≤ N) (hne : x ≠ y) :
    (∑ q ∈ Icc 1 Q, if x % q = y % q then (1 : ℝ) else 0) ≤ D := by
  have ha (u v : ℕ) (huv : u < v) (hv : v ≤ N) :
      (((Icc 1 Q).filter fun q => u % q = v % q).card : ℝ) ≤ D := by
    have hp : v-u ≠ 0 := by omega
    refine le_trans ?_ (hD (v-u) (by omega) hp)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' huv.le).mp (mem_filter.mp hq).2, hp⟩
  rw [sum_boole]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ha x y h hy
  · simpa only [show ∀ q, y % q = x % q ↔ x % q = y % q from fun _ => eq_comm] using ha y x h hx

private lemma collision_sum {α : Type} {N : ℕ} (Q : ℕ) (s : Finset α) (f : α → ℕ)
    {D L : ℝ} (h₀ : 0 ≤ D)
    (hD : ∀ n : ℕ, n ≤ N → n ≠ 0 → (n.divisors.card : ℝ) ≤ D)
    (hf : ∀ x ∈ s, f x ≤ N)
    (hL : ∀ x ∈ s, ((s.filter fun y => f x = f y).card : ℝ) ≤ L) :
    (∑ q ∈ Icc 1 Q, collision s f q) ≤
      (Q:ℝ)*s.card*L + D*(s.card:ℝ)^2 := by
  unfold collision
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ s, ((Q:ℝ)*L + D*s.card) := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      calc
        _ ≤ ∑ y ∈ s, ((Q:ℝ) * (if f x = f y then (1:ℝ) else 0) + D) := by
          apply sum_le_sum
          intro y hy
          by_cases he : f x = f y
          · simpa [he, Nat.card_Icc] using h₀
          · simpa only [ite_eq_right he, mul_zero, zero_add] using
              off_diag Q hD (hf x hx) (hf y hy) he
        _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_comm _ D]
          exact add_le_add_left (mul_le_mul_of_nonneg_left (hL x hx) (by positivity)) _
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

private lemma signal_pair {q : ℕ} (hq : 1 ≤ q) (E : Finset ℕ) (a : ℕ → ℂ) :
    (↑((q:ℝ)⁻¹ * ∑ k ∈ Icc 1 q, ‖signal E a q k‖^2) : ℂ) =
      ∑ i ∈ E, ∑ j ∈ E, if i % q = j % q then a i * conj (a j) else 0 := by
  have hp : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have he (k : ℕ) : signal E a q k * conj (signal E a q k) =
      ∑ i ∈ E, ∑ j ∈ E, (a i * conj (a j)) * (wav q k i * back q k j) := by
    unfold signal
    rw [map_sum, sum_mul]
    simp only [map_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show conj (wav q k j) = back q k j by rw [← back_conj, starRingEnd_self_apply]]
    ring
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.sq_norm, ← Complex.mul_conj, he]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, wav_orthogonal hq]
  split
  · field_simp
  · simp

private lemma signal_collision {q : ℕ} (hq : 1 ≤ q) {E : Finset ℕ} {a : ℕ → ℂ} (ha : unitOn E a) :
    (q:ℝ)⁻¹ * (∑ k ∈ Icc 1 q, ‖signal E a q k‖^2) ≤ collision E id q := by
  have h := congrArg norm (signal_pair hq E a)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  rw [h]
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
  refine (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
  simp only [id_eq]
  split
  · rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ha j hj)).trans (ha i hi)
  · simp

theorem signal_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q : ℕ) (E : Finset ℕ) (a : ℕ → ℂ), 1 ≤ N →
      E ⊆ Icc 1 N → unitOn E a →
      (∑ q ∈ Icc 1 Q, (q:ℝ)⁻¹ * ∑ k ∈ Icc 1 q, ‖signal E a q k‖^2) ≤
        (Q:ℝ)*E.card + C*(N:ℝ)^ε*(E.card:ℝ)^2 := by
  obtain ⟨C,hC,hτ⟩ := S24Cone.bxDivisorBound hε
  refine ⟨C,hC,?_⟩
  intro N Q E a _hN hE ha
  have hd (n : ℕ) (hn : n ≤ N) (hne : n ≠ 0) :
      (n.divisors.card : ℝ) ≤ C*(N:ℝ)^ε :=
    (hτ n hne).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hε.le) hC.le)
  have hf (i : ℕ) (hi : i ∈ E) : id i ≤ N := (mem_Icc.mp (hE hi)).2
  have hl (i : ℕ) (hi : i ∈ E) : ((E.filter fun j => id i = id j).card : ℝ) ≤ 1 := by
    rw [show (E.filter fun j => id i = id j) = {i} by ext; simp [eq_comm (a := i)]; aesop]
    simp
  refine (sum_le_sum (fun q hq => signal_collision (mem_Icc.mp hq).1 ha)).trans ?_
  simpa only [mul_one] using collision_sum Q E id (by positivity) hd hf hl

private def toRep (z : ℕ × ℕ) : ℤ × ℤ :=
  ((z.1^2 : ℕ), (z.2 * (z.1 + 6*z.2) : ℕ))

private lemma toRep_injective : Function.Injective toRep := by
  rintro ⟨a,t⟩ ⟨b,u⟩ h
  simp only [toRep, Prod.mk.injEq, Nat.cast_inj] at h
  obtain ⟨hab,htu⟩ := h
  have he : a = b := Nat.pow_left_injective (by decide : 2 ≠ 0) hab
  subst b
  have mono : StrictMono (fun t : ℕ => t * (a + 6*t)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    nlinarith
  rw [mono.injective htu]

private def representations (m : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(m:ℤ)) m ×ˢ Icc (-(m:ℤ)) m).filter fun q => q.1^2+q.2^2 = (m:ℤ)

private lemma reps_card (m : ℕ) : (representations m).card ≤ 1 + 4*m.divisors.card := by
  by_cases hm : m = 0
  · subst m
    unfold representations
    exact (card_filter_le ..).trans (by simp)
  have hJ : ((representations m).card : ℤ) =
      4 * (((m.divisors.filter (fun d => d % 4=1)).card : ℤ) -
        ((m.divisors.filter (fun d => d % 4=3)).card : ℤ)) := by
    unfold representations
    convert Conjectures.Goldbach.Jacobi1829TwoSquareRepresentationFormula m
      (Nat.pos_of_ne_zero hm) using 1 <;> congr! 10
  have hle := card_filter_le m.divisors (fun d => d % 4 = 1)
  omega

private lemma diag_card (B : Finset (ℕ × ℕ)) (m : ℕ) :
    (B.filter fun y => m = F0 y.1 y.2).card ≤ 1 + 4*m.divisors.card := by
  refine (card_le_card_of_injOn toRep ?_ toRep_injective.injOn).trans (reps_card m)
  rintro ⟨a,t⟩ h
  have hm : m = (a^2)^2 + (t * (a + 6*t))^2 := by
    rw [← pow_mul]
    exact (mem_filter.mp h).2
  have hx : a^2 ≤ m :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) (a^2)).trans ((Nat.le_add_right _ _).trans_eq hm.symm)
  have hy : t * (a + 6*t) ≤ m :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ((Nat.le_add_left _ _).trans_eq hm.symm)
  apply mem_filter.mpr
  dsimp only [toRep]
  refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
    mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
  exact_mod_cast hm.symm

private lemma box_collision {q : ℕ} (hq : 1 ≤ q) (B : Finset (ℕ × ℕ)) :
    (∑ n ∈ range q,
        ‖∑ z ∈ B, if F0 z.1 z.2 % q = n then (1:ℂ) else 0‖^2) =
      collision B (fun z => F0 z.1 z.2) q := by
  have hh : collision B (fun z => F0 z.1 z.2) q = ((hits B q).card : ℝ) := by
    unfold hits collision
    rw [← sum_boole, sum_product]
  rw [hh, ← energy_count B hq]
  unfold energy occur
  apply sum_congr rfl
  intro n hn
  rw [Nat.mod_eq_of_lt (mem_range.mp hn), sum_boole, Complex.norm_natCast]

private lemma box_factor (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y n : ℕ, n ≤ 50 * Y^4 → n ≠ 0 →
      (n.divisors.card : ℝ) ≤ C*(Y:ℝ)^ε := by
  have he : 0 < ε/4 := by positivity
  obtain ⟨C,hC,hτ⟩ := S24Cone.bxDivisorBound he
  refine ⟨1 + C * (50:ℝ)^(ε/4), le_add_of_nonneg_right (by positivity), ?_⟩
  intro Y n hn hne
  calc
    _ ≤ C * (n:ℝ)^(ε/4) := hτ n hne
    _ ≤ C * (50*(Y:ℝ)^4)^(ε/4) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) he.le) hC.le
    _ = (C * (50:ℝ)^(ε/4)) * (Y:ℝ)^ε := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
        show (↑(4:ℕ):ℝ)*(ε/4) = ε by norm_num; ring, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem box_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q Y : ℕ) (B : Finset (ℕ × ℕ)), 1 ≤ Y →
      B ⊆ range (Y+1) ×ˢ range (Y+1) →
      (∑ q ∈ Icc 1 Q, ∑ n ∈ range q,
        ‖∑ z ∈ B, if F0 z.1 z.2 % q = n then (1:ℂ) else 0‖^2) ≤
        C*(Y:ℝ)^ε*((Q:ℝ)*Y^2+(Y:ℝ)^4) := by
  obtain ⟨C,hC,hτ⟩ := box_factor ε hε
  refine ⟨20*C, by positivity, ?_⟩
  intro Q Y B hY hB
  let f (z : ℕ × ℕ) := F0 z.1 z.2
  let D := C*(Y:ℝ)^ε
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow (by exact_mod_cast hY) hε.le)
  have h₀ : 0 ≤ D := zero_le_one.trans hD
  have hf (z : ℕ × ℕ) (hz : z ∈ B) : f z ≤ 50 * Y^4 := by
    obtain ⟨ha,ht⟩ := mem_product.mp (hB hz)
    exact (Fmono (Nat.le_of_lt_succ (mem_range.mp ha))
      (Nat.le_of_lt_succ (mem_range.mp ht))).trans_eq (Fmax Y)
  have hl (z : ℕ × ℕ) (hz : z ∈ B) :
      ((B.filter fun w => f z = f w).card : ℝ) ≤ 5*D := by
    have ht : ((f z).divisors.card : ℝ) ≤ D := by
      by_cases h : f z = 0
      · simpa [h] using h₀
      exact hτ Y (f z) (hf z hz) h
    calc
      _ ≤ (1:ℝ) + 4*((f z).divisors.card:ℝ) := by exact_mod_cast diag_card B (f z)
      _ ≤ _ := by linarith
  have hcard : (B.card : ℝ) ≤ 4*(Y:ℝ)^2 := by
    have hb := card_le_card hB
    rw [card_product,card_range] at hb
    exact_mod_cast (hb.trans (show (Y+1)*(Y+1) ≤ 4*Y^2 by nlinarith))
  refine le_trans (le_of_eq (sum_congr rfl (fun q hq =>
    box_collision (mem_Icc.mp hq).1 B))) ?_
  refine (collision_sum Q B f h₀ (hτ Y) hf hl).trans ?_
  calc
    _ ≤ (Q:ℝ)*(4*(Y:ℝ)^2)*(5*D) + D*(4*(Y:ℝ)^2)^2 := by gcongr
    _ ≤ 20*D*((Q:ℝ)*Y^2+(Y:ℝ)^4) := by
      nlinarith only [show 0 ≤ D*(Y:ℝ)^4 by positivity]
    _ = _ := by dsimp only [D]; ring

end HalfSun
end
