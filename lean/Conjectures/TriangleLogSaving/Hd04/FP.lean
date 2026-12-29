import Conjectures.TriangleLogSaving.Hd04.FPProgression

/-! Counting points of one fibre with four prescribed divisors. -/

open Finset

namespace HD04.FP

def cap (Z : ℕ) : ℕ := (2*Z+2)^3
def volume (Z H : ℕ) : ℕ := 30 * ((2*Z+2)*H)^6 + 1

noncomputable def mainConstant (Z H : ℕ) : ℝ :=
  FourSieve.C * (FourSieve.C * (cap Z : ℝ)) * (volume Z H : ℝ)

lemma mainConstant_ge (Z H : ℕ) (hZ : 4 ≤ Z) (hH : 1 ≤ H) : FourSieve.C ≤ mainConstant Z H := by
  have h₁ : 1 ≤ cap Z := Nat.one_le_pow _ _ (by omega)
  have h₂ : 1 ≤ ((2*Z+2)*H)^6 :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hH)
  have h₃ : 1 ≤ volume Z H := by unfold volume; omega
  unfold mainConstant
  rw [mul_assoc]
  exact le_mul_of_one_le_right (zero_le_one.trans FourSieve.one_le_C)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le FourSieve.one_le_C (by exact_mod_cast h₁))
      (by exact_mod_cast h₃))

lemma single_weight {n : ℕ} (hn : 0 < n) : FourSieve.W n ≤ FourSieve.C * n := by
  have h : n ∈ Icc 1 n := mem_Icc.mpr ⟨hn, le_rfl⟩
  exact (single_le_sum (f := FourSieve.W) (fun i _ => zero_le_one.trans (FourSieve.one_le_W i)) h).trans
    (FourSieve.sum_W n)

lemma exceptional_weight {z Z m D : ℕ} (hz : 4 ≤ z) (hz' : z ≤ 2*Z)
    (hm : 0 < m) (hd : 0 < D) :
    FourSieve.W (exceptional z m D) ≤ FourSieve.W m * FourSieve.W D * (FourSieve.C * cap Z) := by
  have h₁ : 0 < z*(z-1)*(z+2) := Nat.mul_pos
    (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h₂ : z*(z-1)*(z+2) ≤ cap Z := by
    unfold cap
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  refine (FourSieve.W_mul (Nat.mul_pos hm hd) h₁).trans ?_
  exact mul_le_mul (FourSieve.W_mul hm hd)
    ((single_weight h₁).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₂)
      (zero_le_one.trans FourSieve.one_le_C))) (zero_le_one.trans (FourSieve.one_le_W _))
    (mul_nonneg (zero_le_one.trans (FourSieve.one_le_W _)) (zero_le_one.trans (FourSieve.one_le_W _)))

lemma length_bound {X D L Z H : ℕ} (hD : D ≤ X) (hl : D ≤ L * ((2*Z+2)*H)^6) :
    (30*X/L + 1)*D ≤ volume Z H * X := by
  calc
    _ = 30*X/L * D + D := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 30*X/L * (L * ((2*Z+2)*H)^6) + X :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hl) hD
    _ ≤ 30*X * ((2*Z+2)*H)^6 + X := by
      rw [← Nat.mul_assoc (30*X/L)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) _
    _ = _ := by unfold volume; ring

lemma main_bound {M X D Z H Y z m : ℕ} (hz : 4 ≤ z) (hz' : z ≤ 2*Z)
    (hm : 0 < m) (hd : 0 < D) (hlen : M*D ≤ volume Z H * X) :
    FourSieve.C * FourSieve.W (exceptional z m D) * M / (Real.log Y)^4 ≤
      mainConstant Z H * FourSieve.W m * FourSieve.W D * X / ((D : ℝ) * (Real.log Y)^4) := by
  have hc := zero_le_one.trans FourSieve.one_le_C
  have hw := zero_le_one.trans (FourSieve.one_le_W m)
  have hdw := zero_le_one.trans (FourSieve.one_le_W D)
  have hl : (M : ℝ) * D ≤ (volume Z H : ℝ) * X := by exact_mod_cast hlen
  rw [div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < D)).mpr
  rw [mul_assoc (FourSieve.C * _)]
  calc
    _ ≤ FourSieve.C * (FourSieve.W m * FourSieve.W D * (FourSieve.C * cap Z)) * (↑(volume Z H) * X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (exceptional_weight hz hz' hm hd) hc)
        hl (by positivity) (by positivity)
    _ = _ := by unfold mainConstant; ring

lemma points_X {Z H X Y z m a b c e : ℕ} {S : Finset (ℕ × ℕ)}
    (hZ : 4 ≤ Z) (hH : 1 ≤ H) (hY : 2 ≤ Y) (hz : 4 ≤ z) (hz' : z ≤ 2*Z)
    (hm : 0 < m) (hD : 0 < a*b*c*e) (hX : a*b*c*e ≤ X)
    (hS : ∀ x ∈ S, Fits H X Y z m a b c e x) :
    (S.card : ℝ) ≤ mainConstant Z H * FourSieve.W m * FourSieve.W (a*b*c*e) * X /
      (((a*b*c*e : ℕ) : ℝ) * (Real.log Y)^4) + mainConstant Z H * (Y : ℝ)^16 := by
  have hk := mainConstant_ge Z H hZ hH
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.cast_zero]
    have h₁ := zero_le_one.trans (FourSieve.one_le_C.trans hk)
    have h₂ := zero_le_one.trans (FourSieve.one_le_W m)
    have h₃ := zero_le_one.trans (FourSieve.one_le_W (a*b*c*e))
    positivity
  obtain ⟨x,hx⟩ := hne
  have hl := length_bound hX (modulus_bound hz hz' hm hD (hS x hx))
  exact (point_sieve hY hz hm hD ⟨x,hx⟩ hS).trans (add_le_add
    (main_bound hz hz' hm hD hl) (mul_le_mul_of_nonneg_right hk (by positivity)))

theorem points (Z H : ℕ) (hZ : 4 ≤ Z) (hH : 1 ≤ H) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y z m a b c e : ℕ) (S : Finset (ℕ × ℕ)),
      2 ≤ Y → 4 ≤ z → z ≤ 2*Z → 0 < m → 0 < a*b*c*e → a*b*c*e ≤ Y^2000 →
      (∀ x ∈ S, x.1 ≤ 10*Y^2000 ∧ m = 3*x.1+z*x.2 ∧ Nat.gcd x.1 x.2 ≤ H ∧
        a ∣ x.1 ∧ b ∣ x.2 ∧ c ∣ 3*x.1+(z-1)*x.2 ∧ e ∣ 2*x.1+z*x.2 ∧
        ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ a*b*c*e →
          ¬ p ∣ x.1 ∧ ¬ p ∣ x.2 ∧ ¬ p ∣ 3*x.1+(z-1)*x.2 ∧ ¬ p ∣ 2*x.1+z*x.2) →
      (S.card : ℝ) ≤ K * FourSieve.W m * FourSieve.W (a*b*c*e) * (Y : ℝ)^2000 /
        (((a*b*c*e : ℕ) : ℝ) * (Real.log Y)^4) + K * (Y : ℝ)^16 := by
  refine ⟨mainConstant Z H, FourSieve.one_le_C.trans (mainConstant_ge Z H hZ hH), ?_⟩
  intro Y z m a b c e S hY hz hz' hm hD hX hS
  simpa only [Nat.cast_pow] using
    points_X (S := S) (a := a) (b := b) (c := c) (e := e) hZ hH hY hz hz' hm hD hX hS

end HD04.FP
