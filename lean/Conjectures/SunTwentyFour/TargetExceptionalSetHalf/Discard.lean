import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Push

-- Uses the divisor bound, slab and discrepancy of allezgavin in S24Cone
-- and S24, and the radical sum of roadtoagi in Sun24TargetFourierDropAndRadical.
open Finset S24
open scoped Classical
noncomputable section
namespace HalfSun

private def actualTerm (x d : ℕ) : ℝ := if d ∣ x then 1 else 0
private def avgTerm (A : ℝ) (d : ℕ) : ℝ := A * (1 / (xvRad d:ℝ))

private lemma actual_nn (x d : ℕ) : 0 ≤ actualTerm x d := by
  unfold actualTerm
  split <;> simp

private lemma avg_nn {A : ℝ} (hA : 0 ≤ A) (d : ℕ) : 0 ≤ avgTerm A d := by
  unfold avgTerm
  positivity

private lemma count_dvd {x : ℕ} (hx : x ≠ 0) (S : Finset ℕ) :
    ((S.filter fun u => u ∣ x).card : ℝ) ≤ x.divisors.card := by
  exact Nat.cast_le.mpr (card_le_card fun u hu =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hu).2,hx⟩)

private lemma actual_sum {x : ℕ} (hx : x ≠ 0) (Q : ℕ) :
    (∑ d ∈ Icc 1 Q, actualTerm x d) ≤ (x.divisors.card:ℝ) := by
  unfold actualTerm
  rw [sum_boole]
  exact count_dvd hx _

private lemma disc_le {n a t d : ℕ} {A : ℝ} (hd : 0 < d) (hle : F0 a t ≤ n)
    (hr : (rho d n:ℝ) ≤ A * d^2 / xvRad d) :
    ‖discrepancy d n a t‖ ≤ actualTerm (n - F0 a t) d + avgTerm A d := by
  have hi : F0 a t % d = n % d ↔ d ∣ n - F0 a t := Nat.modEq_iff_dvd' hle
  unfold discrepancy
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · simp only [hi, actualTerm]
    split <;> simp
  · rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr
    exact hr.trans_eq (by unfold avgTerm; ring)

private lemma disc_bad {n u i j d L : ℕ} {A : ℝ} (hA : 0 ≤ A) (hu : u.Prime)
    (hd : 0 < d) (hle : F0 (u*i) (u*j) ≤ n)
    (hr : d.Coprime L → (rho d n:ℝ) ≤ A * d^2 / xvRad d) :
    (if d.Coprime L ∧ ¬u.Coprime d then ‖discrepancy d n (u*i) (u*j)‖ else 0) ≤
      (if u ∣ n then actualTerm (n - F0 (u*i) (u*j)) d else 0) +
      (if u ∣ d then avgTerm A d else 0) := by
  split
  · rename_i h
    have hud := hu.dvd_iff_not_coprime.mpr h.2
    rw [ite_eq_left hud]
    refine (disc_le hd hle (hr h.1)).trans (add_le_add ?_ le_rfl)
    split
    · exact le_rfl
    · rename_i hn
      have hf : u ∣ F0 (u*i) (u*j) := by
        unfold F0
        exact dvd_add (dvd_pow (dvd_mul_right _ _) (by decide))
          (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide))
      have hne : ¬ d ∣ n - F0 (u*i) (u*j) := fun hdiv =>
        hn (by simpa only [Nat.sub_add_cancel hle] using dvd_add (hud.trans hdiv) hf)
      simp [actualTerm,hne]
  · exact add_nonneg (by split; exact actual_nn ..; exact le_rfl)
      (by split; exact avg_nn hA _; exact le_rfl)

private lemma avg_sum {Q : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hs : (∑ d ∈ Icc 1 Q, 1 / (xvRad d:ℝ)) ≤ A) :
    (∑ d ∈ Icc 1 Q, avgTerm A d) ≤ A*A := by
  unfold avgTerm
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hs hA

private lemma avg_bad_sum {Q : ℕ} {A : ℝ} (hA : 0 ≤ A) (S : Finset ℕ)
    (hs : (∑ d ∈ Icc 1 Q, 1 / (xvRad d:ℝ)) ≤ A)
    (ht : ∀ d ∈ Icc 1 Q, (d.divisors.card:ℝ) ≤ A) :
    (∑ u ∈ S, ∑ d ∈ Icc 1 Q, if u ∣ d then avgTerm A d else 0) ≤ A*(A*A) := by
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_sum hA hs) hA)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((count_dvd (show d ≠ 0 by have := (mem_Icc.mp hd).1; omega) S).trans (ht d hd))
    (avg_nn hA d)

private lemma actual_bad_sum {Q n : ℕ} {A : ℝ} (hA : 0 ≤ A) (S : Finset ℕ)
    (f : ℕ → ℕ) (hn : n ≠ 0) (hτ : (n.divisors.card:ℝ) ≤ A)
    (hf : ∀ u ∈ S, (∑ d ∈ Icc 1 Q, actualTerm (f u) d) ≤ A) :
    (∑ u ∈ S, ∑ d ∈ Icc 1 Q, if u ∣ n then actualTerm (f u) d else 0) ≤ A*A := by
  calc
    _ ≤ ∑ u ∈ S, (if u ∣ n then A else 0) := by
      apply sum_le_sum
      intro u hu
      by_cases h : u ∣ n
      · simpa only [ite_eq_left h] using hf u hu
      · simp [h]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((count_dvd hn S).trans hτ) hA

private lemma q_le_top {P : ℕ} (hP : 1 ≤ P) : Qmax P ≤ top P := by
  exact Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_right hP (by decide : 2 ≤ 4))

private lemma discard_inputs (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℕ, 1 ≤ P →
      let A := K * (P:ℝ)^(ε/3)
      1 ≤ A ∧
      (∀ n : ℕ, 0 < n → n ≤ top P → (n.divisors.card:ℝ) ≤ A) ∧
      (∀ d ∈ Icc 1 (Qmax P), d.Coprime (6*577) → ∀ n : ℕ,
        (rho d n:ℝ) ≤ A * d^2 / xvRad d) ∧
      (∑ d ∈ Icc 1 (Qmax P), 1 / (xvRad d:ℝ)) ≤ A := by
  let δ := ε/12
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨D,hD,ht⟩ := S24Cone.bxDivisorBound hd
  obtain ⟨C,hC,hr⟩ := push δ hd
  obtain ⟨R,hR,hs⟩ := Conjectures.Oeis.Sun24TargetFourierDropAndRadical.2.2 δ hd
  let M := 1 + D + C + R
  have hM : 1 ≤ M := by unfold M; linarith
  refine ⟨M * (1024:ℝ)^δ,by positivity,?_⟩
  intro P hP
  dsimp only
  have hb {x : ℕ} (hx : x ≤ top P) {B : ℝ} (hb : B ≤ M) :
      B * (x:ℝ)^δ ≤ M * (1024:ℝ)^δ * (P:ℝ)^(ε/3) := by
    calc
      _ ≤ M * (1024*(P:ℝ)^4)^δ := by
        refine mul_le_mul hb (Real.rpow_le_rpow (by positivity) ?_ hd.le)
          (by positivity) (by positivity)
        exact_mod_cast hx
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul (by positivity),
          show (↑(4:ℕ):ℝ)*δ = ε/3 by unfold δ; push_cast; ring, mul_assoc]
  refine ⟨one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow (by norm_num) hd.le))
    (Real.one_le_rpow (by exact_mod_cast hP) (by positivity)), ?_, ?_, ?_⟩
  · intro n hn hn'
    exact (ht n hn.ne').trans (hb hn' (by unfold M; linarith))
  · intro d hd' hc n
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd'
    let : NeZero d := ⟨by omega⟩
    refine ((hr d hc).1 n).trans ?_
    have hh := hb (hu.trans (q_le_top hP)) (show C ≤ M by unfold M; linarith)
    gcongr
  · have hQ : 1 ≤ Qmax P := Nat.mul_pos (by decide) (pow_pos hP _)
    have hh := hs (Qmax P) hQ
    change (∑ d ∈ Icc 1 (Qmax P), 1 / (xvRad d:ℝ)) ≤ R * (Qmax P:ℝ)^δ at hh
    exact hh.trans (hb (q_le_top hP) (by unfold M; linarith))

private lemma discard_total {A : ℝ} (hA : 1 ≤ A) :
    A + A*A ≤ 2*A^3 ∧ A*A + A*(A*A) ≤ 2*A^3 := by
  have h₁ := le_mul_of_one_le_left (zero_le_one.trans hA) hA
  have h₂ := le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hA)) hA
  constructor <;> linarith only [h₁,h₂]

theorem discard (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P L n i j : ℕ) (S : Finset ℕ), 1 ≤ P → 6*577 ∣ L →
    slab P n → (∀ u ∈ S, Nat.Prime u) → (∀ u ∈ S, F0 (u*i) (u*j) ≤ 50*P^4) →
      (∀ u ∈ S, (∑ d ∈ Icc 1 (Qmax P), if d.Coprime L then
        ‖discrepancy d n (u*i) (u*j)‖ else 0) ≤ C * (P:ℝ)^ε) ∧
      (∑ u ∈ S, ∑ d ∈ Icc 1 (Qmax P), if d.Coprime L ∧ ¬u.Coprime d then
        ‖discrepancy d n (u*i) (u*j)‖ else 0) ≤ C * (P:ℝ)^ε := by
  obtain ⟨K,hK,hin⟩ := discard_inputs ε hε
  refine ⟨2*K^3,by positivity,?_⟩
  intro P L n i j S hP hL hn hp hf
  let A := K * (P:ℝ)^(ε/3)
  obtain ⟨hA,hτ,hr,hs⟩ := hin P hP
  have h₀ : 0 ≤ A := zero_le_one.trans hA
  have hpack : 2*K^3 * (P:ℝ)^ε = 2*A^3 := by
    unfold A
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show ε/3 * (↑(3:ℕ):ℝ) = ε by push_cast; ring, mul_assoc]
  rw [hpack]
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn.1
  have ht (u : ℕ) (hu : u ∈ S) : F0 (u*i) (u*j) < n :=
    lt_of_lt_of_le (lt_of_le_of_lt (hf u hu)
      (Nat.mul_lt_mul_of_pos_right (by decide : 50 < 128) (pow_pos hP _))) hn.1
  have hx (u : ℕ) (hu : u ∈ S) :
      (∑ d ∈ Icc 1 (Qmax P), actualTerm (n - F0 (u*i) (u*j)) d) ≤ A := by
    have hz := Nat.sub_pos_of_lt (ht u hu)
    exact (actual_sum hz.ne' _).trans (hτ _ hz ((Nat.sub_le _ _).trans hn.2))
  have hρ (d : ℕ) (hd : d ∈ Icc 1 (Qmax P)) (hc : d.Coprime L) :
      (rho d n:ℝ) ≤ A * d^2 / xvRad d := hr d hd (hc.of_dvd_right hL) n
  constructor
  · intro u hu
    refine le_trans ?_ ((add_le_add (hx u hu) (avg_sum h₀ hs)).trans (discard_total hA).1)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    split
    · rename_i hc
      exact disc_le (mem_Icc.mp hd).1 (ht u hu).le (hρ d hd hc)
    · exact add_nonneg (actual_nn ..) (avg_nn h₀ _)
  · have hact := actual_bad_sum h₀ S (fun u => n - F0 (u*i) (u*j)) hn₀.ne'
      (hτ n hn₀ hn.2) hx
    have hav := avg_bad_sum h₀ S hs fun d hd => hτ d (mem_Icc.mp hd).1
      ((mem_Icc.mp hd).2.trans (q_le_top hP))
    refine le_trans ?_ ((add_le_add hact hav).trans (discard_total hA).2)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro u hu
    rw [← sum_add_distrib]
    exact sum_le_sum fun d hd =>
      disc_bad h₀ (hp u hu) (mem_Icc.mp hd).1 (ht u hu).le (hρ d hd)

end HalfSun
end
