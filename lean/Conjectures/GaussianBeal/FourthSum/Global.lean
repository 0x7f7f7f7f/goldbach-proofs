import Conjectures.GaussianBeal.FourthSum.Local
import Conjectures.GaussianBeal.FourthSum.High
import Conjectures.GaussianBeal.FourthSum.Small

noncomputable section

namespace FourthSumHeight
open GaussCross (cross_two cross_three cross_away two w2 j2 f2 r2)
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def rA : ℝ := 0.051875
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def xTargetG (a : GaussianInt) (l : ℕ) (p : Nat.Primes) : ℝ :=
  rA * ((gN (a ^ l)).factorization p.val : ℝ) -
    (if p.val = 2 then (0.45) else 0) -
    (if p.val = 3 then 9 / 110 else 0)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma sum_xTargetG (a : GaussianInt) (l : ℕ) :
    HasPrimeSum (xTargetG a l)
      (rA * log (gN (a ^ l) : ℝ) - (0.45) * log 2 - (9 / 110) * log 3) := by
  have h := (((HasPrimeSum.factorization (gN (a ^ l))).const_mul rA).sub
    (HasPrimeSum.two.const_mul ((0.45)))).sub
    (HasPrimeSum.three.const_mul (9 / 110))
  refine h.congr fun p => ?_
  simp [xTargetG, mul_ite]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_X_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {l j : ℕ} (hl : l = 4) (hj : 1 ≤ j)
    (hx : JExact (x ^ 4) 0 0)
    (hdiff : JExact (x ^ 4 - y ^ 4) ((l * j : ℕ) / 2 : ℝ)
      ((l * j : ℕ) / 2 - (if Even j then (1:ℝ) else 3/2))) :
    orbitPN (p := p) w i (y / x) (4 * (rA * (l * j : ℕ) - 0.45)) := by
  have h : JExact ((y/x) ^ 4 - 1) ((l*j : ℕ)/2:ℝ) ((l*j : ℕ)/2 - 3/2) := by
    rw [div_pow, show y ^ 4 / x ^ 4 - 1 = -(x ^ 4 - y ^ 4)/x ^ 4 by
      rw [neg_sub, sub_div, div_self hx.val.ne]]
    have h1 : JExact (-(x^4-y^4)) ((l*j:ℕ)/2:ℝ) (((l*j:ℕ):ℝ)/2-3/2) := by
      exact hdiff.neg.mono (by split <;> linarith)
    have t := h1.div_loss (hx.mono (show (0:ℝ)-3/2 ≤ 0 by norm_num))
    rwa [sub_zero] at t
  by_cases hb : 8 ≤ l * j
  · exact orbitHigh hp hw hi hb h
  · have he : l * j = 4 := by subst l; omega
    rw [he, Nat.cast_ofNat] at h ⊢
    rw [show (4:ℝ) / 2 = 2 by norm_num] at h
    exact orbitFour hp hw hi h

open FiveN

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma two_div_a_or_b {a b c : GaussianInt} {l m n : ℕ} (hl : 4 ≤ l) (hm : 4 ≤ m)
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ l + b ^ m = c ^ n) :
    (2 ∣ gN a ∧ ¬ 2 ∣ gN b) ∨ (2 ∣ gN b ∧ ¬ 2 ∣ gN a) := by
  have h1i_not_c : ¬ (⟨1, 1⟩ : GaussianInt) ∣ c := mt one_add_i_dvd_iff.mp hc2
  have hodd_pow (z : GaussianInt) (m : ℕ) (h : ¬ 2 ∣ gN z) : ¬ 2 ∣ gN (z ^ m) := by
    rw [gN_pow]
    exact fun hd => h (Nat.prime_two.dvd_of_dvd_pow hd)
  have hc_odd : ¬ 2 ∣ gN (c ^ n) := hodd_pow c n hc2
  by_cases ha2 : 2 ∣ gN a
  · left; refine ⟨ha2, ?_⟩
    intro hb2
    apply hc_odd
    rw [← heqn]
    have h1 := one_add_i_dvd_iff.mpr ha2
    have h2 := one_add_i_dvd_iff.mpr hb2
    exact one_add_i_dvd_iff.mp (dvd_add (dvd_pow h1 (by omega)) (dvd_pow h2 (by omega)))
  · right; refine ⟨?_, ha2⟩
    by_contra hb2
    have hpar (z : GaussianInt) (h : ¬ 2 ∣ gN z) : (z.re - z.im) % 2 = 1 := by
      have hnd : ¬ (2 : ℤ) ∣ (z.re - z.im) := mt two_dvd_gN_iff.mpr h
      omega
    have h1 := hpar (a ^ l) (hodd_pow a l ha2)
    have h2 := hpar (b ^ m) (hodd_pow b m hb2)
    have h3 := hpar (c ^ n) hc_odd
    have hre : (c ^ n).re = (a ^ l).re + (b ^ m).re := by rw [← heqn]; rfl
    have him : (c ^ n).im = (a ^ l).im + (b ^ m).im := by rw [← heqn]; rfl
    omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma b5_even_im_of_a_even {a b c : GaussianInt} {l m n : ℕ} (hl : 4 ≤ l)
    (ha2 : 2 ∣ gN a) (hc_re : ¬ (2 : ℤ) ∣ (c ^ n).re) (hc_im : (2 : ℤ) ∣ (c ^ n).im)
    (heqn : a ^ l + b ^ m = c ^ n) :
    ¬ (2 : ℤ) ∣ (b ^ m).re ∧ (2 : ℤ) ∣ (b ^ m).im := by
  obtain ⟨q, hq⟩ := one_add_i_dvd_iff.mpr ha2
  have ha3 : (2 : ℤ) ∣ (a ^ l).re ∧ (2 : ℤ) ∣ (a ^ l).im := by
    have hs : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 2⟩ := by decide
    let w := (⟨1, 1⟩ : GaussianInt) ^ (l-2) * q ^ l
    have h1 : a ^ l = ⟨0, 2⟩ * w := by
      rw [hq, mul_pow, ← hs]; unfold w
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ l)]
    rw [h1]
    constructor
    · refine ⟨-w.im, ?_⟩; simp <;> ring
    · refine ⟨w.re, ?_⟩; simp <;> ring
  have hre : (b ^ m).re = (c ^ n).re - (a ^ l).re := by
    have := congrArg Zsqrtd.re heqn; simp at this; linarith
  have him : (b ^ m).im = (c ^ n).im - (a ^ l).im := by
    have := congrArg Zsqrtd.im heqn; simp at this; linarith
  refine ⟨?_, ?_⟩
  · intro hb; apply hc_re; rw [show (c ^ n).re = (b ^ m).re + (a ^ l).re by linarith]
    exact dvd_add hb ha3.1
  · rw [him]; exact dvd_sub hc_im ha3.2


set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma ineq_X {a b c : GaussianInt} {l m n : ℕ} (hl : l = 4) (hm : 4 ≤ m) (hn : 4 ≤ n)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hreg : Regular c n)
    (heqn : a ^ l + b ^ m = c ^ n) :
    rA * log (gN (a ^ l) : ℝ) - (0.45) * log 2 - 9 / 110 * log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) +
        Real.sqrt (Real.sqrt (gN (b ^ m) : ℝ))) / 6 + log 3 / 4 - 0.3028927 := by
  obtain ⟨i, hi⟩ := Shape.square.exists_root Qbar
  have hi2 : i ^ 2 = -1 := by
    change i ^ 2 + ((0 : ℕ) : Qbar) * i + 1 = 0 at hi
    simp only [Nat.cast_zero, zero_mul, add_zero] at hi
    linear_combination hi
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  let iB : Bool → Qbar := fun e => if e then i else -i
  have hiB (e : Bool) : iB e ^ 2 = -1 := by cases e <;> simp [iB, hi2]
  choose x hx using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (c ^ n)) (show 0 < 4 by decide)
  choose y hy using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (b ^ m)) (show 0 < 4 by decide)
  let A : Bool × Fin 4 → Qbar := fun p => iB p.1 * (x p.1 + rot4 (iB p.1) (y p.1) p.2)
  let B : Bool × Fin 4 → Qbar := fun p => x p.1 - rot4 (iB p.1) (y p.1) p.2
  have hXY_ne : c ^ n ≠ b ^ m := by
    intro h; apply pow_ne_zero l ha0; linear_combination heqn + h
  have hne : ∀ q : Bool × Fin 4, A q ≠ 0 ∧ B q ≠ 0 := by
    rintro ⟨e, k⟩
    have hy4 : rot4 (iB e) (y e) k ^ 4 = embG (iB e) (hiB e) (b ^ m) :=
      (rot4_pow (iB e) (y e) (hiB e) k).trans (hy e)
    have hdiff : x e ^ 4 - rot4 (iB e) (y e) k ^ 4 ≠ 0 := by
      rw [hx e, hy4, ← map_sub]; exact embG_ne_zero _ _ (sub_ne_zero.mpr hXY_ne)
    have hi_ne : iB e ≠ 0 := fun h0 => by have := hiB e; rw [h0] at this; norm_num at this
    have hsum_ne : x e + rot4 (iB e) (y e) k ≠ 0 := by
      intro h0; apply hdiff
      have : x e = -rot4 (iB e) (y e) k := eq_neg_of_add_eq_zero_left h0
      rw [this, neg_pow, show (-1 : Qbar) ^ 4 = 1 by norm_num, one_mul, sub_self]
    have hsub_ne : x e - rot4 (iB e) (y e) k ≠ 0 := by
      intro h0; apply hdiff; rw [sub_eq_zero.mp h0, sub_self]
    exact ⟨mul_ne_zero hi_ne hsum_ne, hsub_ne⟩
  let H : ℝ := log 2 / 2 + log (Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) +
    Real.sqrt (Real.sqrt (gN (b ^ m) : ℝ))) / 6
  have hcomp := comparison_PN (ι := Bool × Fin 4) i w A B H (xTargetG a l) hi2 hw hne ?_
    (sum_xTargetG a l).fin ?_ ?_
  · rwa [(sum_xTargetG a l).eq] at hcomp
  · rintro ⟨e, k⟩ u hu
    have hy4 : rot4 (iB e) (y e) k ^ 4 = embG (iB e) (hiB e) (b ^ m) :=
      (rot4_pow (iB e) (y e) (hiB e) k).trans (hy e)
    have hv : u ^ 3 * (x e - rot4 (iB e) (y e) k) = iB e * (x e + rot4 (iB e) (y e) k) :=
      (eq_div_iff (hne (e, k)).2).mp hu
    have hu0 : u ^ 3 ≠ 0 := hu.symm ▸ div_ne_zero (hne (e, k)).1 (hne (e, k)).2
    have hsp := x_split_gauss hw (hiB e) hXY_ne (hx e) hy4 hv hu0
    refine ⟨hsp.1, ?_⟩
    rcases hsp.2 with hI | hW | hF
    · left
      intro σ τ hst
      have h1 := hI σ τ hst
      cases e
      · simp only [iB, Bool.false_eq_true, ↓reduceIte, map_neg] at h1
        exact neg_inj.mp h1
      · simpa [iB] using h1
    · exact Or.inr (Or.inl hW)
    · exact Or.inr (Or.inr hF)
  · intro σ
    have hcard : (Fintype.card (Bool × Fin 4) : ℝ) = 8 := by simp
    rw [hcard]
    have hpt : ∀ q : Bool × Fin 4, termInfinity (σ (A q)) (σ (B q)) ≤ H := by
      rintro ⟨e, k⟩
      have hσi : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
      have hnx : ‖σ (x e)‖ ^ 2 = Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) := by
        have h4 : (‖σ (x e)‖ ^ 2) ^ 2 = Real.sqrt (gN (c ^ n) : ℝ) := by
          rw [← pow_mul, show 2 * 2 = 4 by decide, ← norm_pow, ← map_pow, hx e, embG_map,
              embG_complex_norm]
        rw [← Real.sqrt_sq (sq_nonneg ‖σ (x e)‖), h4]
      have hny : ‖σ (rot4 (iB e) (y e) k)‖ ^ 2 = Real.sqrt (Real.sqrt (gN (b ^ m) : ℝ)) := by
        have h4 : (‖σ (rot4 (iB e) (y e) k)‖ ^ 2) ^ 2 = Real.sqrt (gN (b ^ m) : ℝ) := by
          rw [← pow_mul, show 2 * 2 = 4 by decide, ← norm_pow, ← map_pow,
              rot4_pow (iB e) (y e) (hiB e) k, hy e, embG_map, embG_complex_norm]
        rw [← Real.sqrt_sq (sq_nonneg _), h4]
      have hpos : 0 < ‖σ (x e)‖ ^ 2 + ‖σ (rot4 (iB e) (y e) k)‖ ^ 2 := by
        rw [hnx, hny]
        have hcp : (0 : ℝ) < gN (c ^ n) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0)
        positivity
      have hle := termInfinity_parall_i hσi (σ (x e)) (σ (rot4 (iB e) (y e) k)) hpos
      simp only [A, B, map_mul, map_add, map_sub]
      rw [hnx, hny] at hle
      exact hle
    calc ∑ q : Bool × Fin 4, termInfinity (σ (A q)) (σ (B q))
        ≤ ∑ _q : Bool × Fin 4, H := Finset.sum_le_sum fun q _ => hpt q
      _ = 8 * H := by simp [Finset.sum_const, Finset.card_univ]
  · intro p σ
    have hσw : Shape.hex.Root (σ w) := hw.map σ
    have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    have hσiB (e : Bool) : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
    have hcard : (Fintype.card (Bool × Fin 4) : ℝ) = 8 := by simp
    rw [hcard]
    have hsplit_pair : (∃ dT dF : Fin 4 → ℝ,
        (∀ k, LocalPN p (σ w) (σ (A (true, k))) (σ (B (true, k))) (dT k)) ∧
        (∀ k, LocalPN p (σ w) (σ (A (false, k))) (σ (B (false, k))) (dF k)) ∧
        8 * xTargetG a l p ≤ (∑ k, dT k) + (∑ k, dF k)) →
        ∃ d : Bool × Fin 4 → ℝ, (∀ q, LocalPN p (σ w) (σ (A q)) (σ (B q)) (d q)) ∧
          8 * xTargetG a l p ≤ ∑ q, d q := by
      rintro ⟨dT, dF, hT, hF, hsum⟩
      refine ⟨fun q => if q.1 then dT q.2 else dF q.2, ?_, ?_⟩
      · rintro ⟨e, k⟩; cases e <;> simp [hT, hF]
      · rw [Fintype.sum_prod_type]; simp; linarith
    apply hsplit_pair
    have hx_emb (e : Bool) : (σ (x e)) ^ 4 = embG (σ (iB e)) (hσiB e) (c ^ n) := by
      rw [← map_pow, hx e, embG_map]
    have hy_emb (e : Bool) : (σ (y e)) ^ 4 = embG (σ (iB e)) (hσiB e) (b ^ m) := by
      rw [← map_pow, hy e, embG_map]
    have hAB_eq (e : Bool) (k : Fin 4) :
        σ (A (e, k)) = σ (iB e) * (σ (x e) + rot4 (σ (iB e)) (σ (y e)) k) ∧
        σ (B (e, k)) = σ (x e) - rot4 (σ (iB e)) (σ (y e)) k := by
      simp [A, B, rot4_map]
    rcases OrderTriple.prime_cases p.val with hp2 | hp3 | hp5
    ·
      have hconj : ∀ e : Bool, ∃ d : Fin 4 → ℝ,
          (∀ k, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (d k)) ∧
          4 * xTargetG a l p ≤ ∑ k, d k := by
        intro e
        rcases hreg with ⟨hc2, hc_re, hc_im⟩ | hc2
        · have hcnJ : JExact ((σ (x e)) ^ 4) 0 0 := by
            rw [hx_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hc_re hc_im
          rcases FourthSumHeight.two_div_a_or_b (by omega) hm hc2 heqn with ⟨ha2, hb_nd⟩ | ⟨hb2, ha_nd⟩
          · obtain ⟨hbre, hbim⟩ := FourthSumHeight.b5_even_im_of_a_even (by omega) ha2 hc_re hc_im heqn
            have hb5J : JExact ((σ (y e)) ^ 4) 0 0 := by
              rw [hy_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hbre hbim
            have hdiffJ : JExact ((σ (x e)) ^ 4 - (σ (y e)) ^ 4)
                ((l * (gN a).factorization 2 : ℕ) / 2 : ℝ)
                ((l * (gN a).factorization 2 : ℕ) / 2 -
                  (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ l by linear_combination -heqn]
              exact embG_two_pow_jet hp2 (hσiB e) a ha0 (by omega) ha2
            have hk_pos : 1 ≤ (gN a).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
            have horb := localPN_X_two_a hp2 hσw (hσiB e) hl hk_pos hcnJ hdiffJ
            have hvx : VExact p.val (σ (x e)) 0 := by simpa using hcnJ.val.of_pow (by decide)
            obtain ⟨d, hd, hsum⟩ := orbitPN_to_fin4 hvx horb
            refine ⟨d, fun k => by rw [(hAB_eq e k).1, (hAB_eq e k).2]; exact hd k, ?_⟩
            have hfac_a3 : (gN (a ^ l)).factorization 2 = l * (gN a).factorization 2 := by
              rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have hxT : xTargetG a l p = rA * (l * (gN a).factorization 2 : ℕ) -
                0.45 := by
              unfold xTargetG; simp only [hp2, ↓reduceIte, show (2 : ℕ) ≠ 3 by decide, sub_zero, hfac_a3]
            rw [hxT]; exact hsum
          · have hb5J : JExact ((σ (y e)) ^ 4) ((m * (gN b).factorization 2 : ℕ) / 2 : ℝ)
                ((m * (gN b).factorization 2 : ℕ) / 2 -
                  (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hy_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by omega) hb2
            have hk_pos : 1 ≤ (gN b).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
            have hloc (k : Fin 4) : LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k)))
                (-(17/44)) := by
              rw [(hAB_eq e k).1, (hAB_eq e k).2]
              have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
                rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
              exact localPN_X_two_b hp2 hσw (hσiB e) (j := (gN b).factorization 2) (k := m * (gN b).factorization 2) (by nlinarith) hcnJ (hyk.symm ▸ hb5J)
            refine ⟨fun _ => -(17/44), hloc, ?_⟩
            have hfac_a3 : (gN (a ^ l)).factorization 2 = 0 := by
              rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.factorization_eq_zero_of_not_dvd ha_nd, mul_zero]
            have hxT : xTargetG a l p = -(0.45) := by
              unfold xTargetG
              simp only [hp2, ↓reduceIte, show (2 : ℕ) ≠ 3 by decide, hfac_a3, Nat.cast_zero, mul_zero, zero_sub, sub_zero]
            rw [hxT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
        · have ha_nd := not_two_dvd_both hac.symm hc2
          have hb_nd := not_two_dvd_both hbc.symm hc2
          have hb5nd : ¬2 ∣ gN (b^m) := by
            rw [gN_pow]
            exact fun hd => hb_nd (Nat.prime_two.dvd_of_dvd_pow hd)
          have hcnJ : JExact ((σ (x e)) ^ 4) ((n * (gN c).factorization 2 : ℕ) / 2 : ℝ)
              ((n * (gN c).factorization 2 : ℕ) / 2 - (3:ℝ)/2) := by
            rw [hx_emb e]
            refine (embG_two_pow_jet hp2 (hσiB e) c hc0 (m:=n) (by omega) hc2).mono ?_
            split <;> linarith
          have hb5J : JExact ((σ (y e)) ^ 4) 0 (-1) := by
            rw [hy_emb e]
            exact embG_two_unit_rough hp2 (hσiB e) hb5nd
          have hk : 1 ≤ (gN c).factorization 2 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hc0).ne' hc2
          have hprod : 4 ≤ n * (gN c).factorization 2 := by nlinarith
          have hloc : ∀ k : Fin 4, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (-(17/44)) := by
            intro k
            rw [(hAB_eq e k).1, (hAB_eq e k).2]
            have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
              rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
            exact localPN_X_two_c hp2 hσw (hσiB e) hprod hcnJ (hyk.symm ▸ hb5J)
          refine ⟨fun _ => -(17/44), hloc, ?_⟩
          have hfac_a3 : (gN (a ^ l)).factorization 2 = 0 := by
            rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.factorization_eq_zero_of_not_dvd ha_nd, mul_zero]
          have hxT : xTargetG a l p = -(0.45) := by
            simp [xTargetG, hp2, hfac_a3]
          rw [hxT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      obtain ⟨dT, hT, hsT⟩ := hconj true
      obtain ⟨dF, hF, hsF⟩ := hconj false
      exact ⟨dT, dF, hT, hF, by linarith⟩
    ·
      have hconj : ∀ e : Bool, ∃ d : Fin 4 → ℝ,
          (∀ k, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (d k)) ∧
          4 * xTargetG a l p ≤ ∑ k, d k := by
        intro e
        obtain ⟨ka, hka_eq, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha3J := embG_pow_jet (m := l) hkaJ
        have hb5J := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hcnJ
        rw [← hy_emb e] at hb5J
        have hfac_a3 : (gN (a ^ l)).factorization 3 = 2 * (l * ka) := by
          rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hka_eq]; ring
        have hxT : xTargetG a l p = rA * (2 * (l * ka) : ℕ) - 9 / 110 := by
          unfold xTargetG; simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hfac_a3]; ring
        by_cases hka0 : ka = 0
        · rw [hka0] at hxT
          have hval_diff : VExact p.val ((σ (x e)) ^ 4 - (σ (y e)) ^ 4) 0 := by
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ l by linear_combination -heqn]
            simpa [hka0] using ha3J.val
          have hloc (k : Fin 4) : LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (-9 / 110) := by
            rw [(hAB_eq e k).1, (hAB_eq e k).2]
            have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
              rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
            by_cases hkb0 : kb = 0
            · by_cases hkc0 : kc = 0
              · have h := localPN_X_unit (by omega) hσw (hσiB e)
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                  (by rw [hyk]; exact hval_diff)
                simpa [hp3] using h
              · have h := localPN_X_off_odd_swap (by omega) hσw (hσiB e) (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                simpa [hp3] using h
            · have hkc0 : kc = 0 := by
                by_contra hne
                exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
                  ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
              have h := localPN_X_off_odd (by omega) hσw (hσiB e) (m := m * kb) (by nlinarith [show 1 ≤ kb by omega])
                (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
              simpa [hp3] using h
          refine ⟨fun _ => -9 / 110, hloc, ?_⟩
          rw [hxT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
        · have hka1 : 1 ≤ ka := by omega
          have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hab hkaJ.val hkbJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kb by omega)⟩
          have hkc0 : kc = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hac hkaJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hx0 : JExact ((σ (x e)) ^ 4) 0 0 := by simpa [hkc0] using hcnJ
          have hvx : VExact p.val (σ (x e)) 0 := by simpa using hx0.val.of_pow (by decide)
          have hr4 : JExact ((σ (y e) / σ (x e)) ^ 4 - 1) (l * ka : ℕ) (((l * ka : ℕ) : ℝ) - 1) := by
            rw [div_pow, show (σ (y e)) ^ 4 / (σ (x e)) ^ 4 - 1 =
                -(((σ (x e)) ^ 4 - (σ (y e)) ^ 4) / (σ (x e)) ^ 4) by
              field_simp [hvx.ne]; ring]
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ l by linear_combination -heqn,
                ← hx_emb e]
            simp only [hka0, ↓reduceIte] at ha3J
            simpa only [sub_zero] using (ha3J.div_loss (hx0.mono (by norm_num))).neg
          have horb := orbitPN_on_odd (by omega) hσw (hσiB e) (k := l * ka) (by nlinarith [show 4 ≤ l by omega]) hr4
          simp only [hp3, ↓reduceIte] at horb
          obtain ⟨d, hd, hsum⟩ := orbitPN_to_fin4 hvx horb
          refine ⟨d, fun k => by rw [(hAB_eq e k).1, (hAB_eq e k).2]; exact hd k, ?_⟩
          rw [hxT]
          push_cast at hsum ⊢
          unfold rA
          linarith only [hsum]
      obtain ⟨dT, hT, hsT⟩ := hconj true
      obtain ⟨dF, hF, hsF⟩ := hconj false
      exact ⟨dT, dF, hT, hF, by linarith⟩
    ·
      have hp2 : p.val ≠ 2 := by omega
      have hp3 : p.val ≠ 3 := by omega
      obtain ⟨ka1, ka2, hka_sum, hka1, hka2⟩ := odd_p_embG_jets hp2 hσi a ha0
      obtain ⟨kb1, kb2, _, hkb1, hkb2⟩ := odd_p_embG_jets hp2 hσi b hb0
      obtain ⟨kc1, kc2, _, hkc1, hkc2⟩ := odd_p_embG_jets hp2 hσi c hc0
      have hconj : ∀ (e : Bool) (ka kb kc : ℕ),
          JExact (embG (σ (iB e)) (hσiB e) a) ka (if ka = 0 then 0 else (ka : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) b) kb (if kb = 0 then 0 else (kb : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) c) kc (if kc = 0 then 0 else (kc : ℝ) - 1) →
          ∃ d : Fin 4 → ℝ, (∀ k, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (d k)) ∧
            0.415 * (l * ka : ℕ) ≤ ∑ k, d k := by
        intro e ka kb kc hkaJ hkbJ hkcJ
        have ha3J := embG_pow_jet (m := l) hkaJ
        have hb5J := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hcnJ
        rw [← hy_emb e] at hb5J
        by_cases hka0 : ka = 0
        · subst hka0
          have hval_diff : VExact p.val ((σ (x e)) ^ 4 - (σ (y e)) ^ 4) 0 := by
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ l by linear_combination -heqn]
            simpa using ha3J.val
          have hloc (k : Fin 4) : LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) 0 := by
            rw [(hAB_eq e k).1, (hAB_eq e k).2]
            have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
              rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
            by_cases hkb0 : kb = 0
            · by_cases hkc0 : kc = 0
              · have h := localPN_X_unit hp2 hσw (hσiB e)
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                  (by rw [hyk]; exact hval_diff)
                simpa [hp3] using h
              · have h := localPN_X_off_odd_swap hp2 hσw (hσiB e) (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                simpa [hp3] using h
            · have hkc0 : kc = 0 := by
                by_contra hne
                exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
                  ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
              have h := localPN_X_off_odd hp2 hσw (hσiB e) (m := m * kb) (by nlinarith [show 1 ≤ kb by omega])
                (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
              simpa [hp3] using h
          refine ⟨fun _ => 0, hloc, by simp⟩
        · have hka1 : 1 ≤ ka := by omega
          have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hab hkaJ.val hkbJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kb by omega)⟩
          have hkc0 : kc = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hac hkaJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hx0 : JExact ((σ (x e)) ^ 4) 0 0 := by simpa [hkc0] using hcnJ
          have hvx : VExact p.val (σ (x e)) 0 := by simpa using hx0.val.of_pow (by decide)
          have hr4 : JExact ((σ (y e) / σ (x e)) ^ 4 - 1) (l * ka : ℕ) (((l * ka : ℕ) : ℝ) - 1) := by
            rw [div_pow, show (σ (y e)) ^ 4 / (σ (x e)) ^ 4 - 1 =
                -(((σ (x e)) ^ 4 - (σ (y e)) ^ 4) / (σ (x e)) ^ 4) by
              field_simp [hvx.ne]; ring]
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ l by linear_combination -heqn,
                ← hx_emb e]
            simp only [hka0, ↓reduceIte] at ha3J
            simpa only [sub_zero] using (ha3J.div_loss (hx0.mono (by norm_num))).neg
          have horb := orbitPN_on_odd hp2 hσw (hσiB e) (k := l * ka) (by nlinarith [show 4 ≤ l by omega]) hr4
          simp only [hp3, ↓reduceIte, sub_zero] at horb
          obtain ⟨d, hd, hsum⟩ := orbitPN_to_fin4 hvx horb
          exact ⟨d, fun k => by rw [(hAB_eq e k).1, (hAB_eq e k).2]; exact hd k, hsum⟩
      obtain ⟨dT, hT, hsT⟩ := hconj true ka1 kb1 kc1 (by simpa [iB] using hka1)
        (by simpa [iB] using hkb1) (by simpa [iB] using hkc1)
      obtain ⟨dF, hF, hsF⟩ := hconj false ka2 kb2 kc2 (by simpa [iB] using hka2)
        (by simpa [iB] using hkb2) (by simpa [iB] using hkc2)
      refine ⟨dT, dF, hT, hF, ?_⟩
      have hxT : xTargetG a l p = rA * (l * (ka1 + ka2) : ℕ) := by
        unfold xTargetG
        simp only [hp2, hp3, ↓reduceIte, sub_zero, gN_pow, Nat.factorization_pow,
            Finsupp.smul_apply, smul_eq_mul, ← hka_sum]
      rw [hxT]
      push_cast at hsT hsF ⊢
      unfold rA
      linarith only [hsT, hsF]

end FourthSumHeight
end
