import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Defs

noncomputable section
namespace ConeGF
variable {r p q K : ℕ} {H : E r → ℝ}

private theorem ray (hH : piece p K H) (k : ℕ) (x : N r) :
    H (X (fun i => k * x i)) = k * H (X x) := by
  have hx : X x ∈ Q r := fun i => Nat.cast_nonneg _
  obtain ⟨v,hv⟩ := hH (X x) hx
  have he (j : Fin r × Fin K) :
      B p K (X (fun i => k * x i)) j = k * B p K (X x) j := by
    simp [B,X,mul_div_assoc]
  rw [hv (X x) hx (fun _ _ h => h), hv (X (fun i => k * x i)) (fun i => Nat.cast_nonneg _)
    (fun i j h => by rw [he,he]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [X,Nat.cast_mul]
  ring

theorem compareT (hq : 2 ≤ q) (hH : piece p K H) (μ : N r → ℝ) (m : N r → ℤ)
    (hn : ∀ n, 0 ≤ μ n) (hs : HasSum μ 1)
    (hv : ∀ n, tail μ n = (q:ℝ)^(-V p K m n))
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |(V p K m n:ℝ)-H (X n)| ≤ C) :
    Monotone (fun n : N r => H (X n)) ∧
    (∃ B : ℝ, 1 ≤ B ∧ ∀ n, (q:ℝ)^(-H (X n)) ≤ B * tail μ n ∧
      tail μ n ≤ B * (q:ℝ)^(-H (X n))) := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans hq'
  have ht (n) : tail μ n = (q:ℝ)^(-(V p K m n:ℝ)) := by
    rw [hv, ← Int.cast_neg, Real.rpow_intCast]
  obtain ⟨C,hC,h⟩ := he
  constructor
  · have sm (x : N r) : Summable (fun y => if x ≤ y then μ y else 0) := by
      exact hs.summable.of_nonneg_of_le (by intro y; split <;> simp [hn])
        (by intro y; split <;> simp [hn])
    have hm {x y : N r} (hh : x ≤ y) : (V p K m x:ℝ) ≤ (V p K m y:ℝ) := by
      have hd : tail μ y ≤ tail μ x := by
        refine (sm y).tsum_le_tsum ?_ (sm x)
        intro z
        by_cases hz : y ≤ z
        · simp [hz,hh.trans hz]
        · simp only [hz, ↓reduceIte]; split <;> simp [hn]
      rw [ht,ht] at hd
      by_contra! hh'
      exact (Real.rpow_lt_rpow_of_exponent_lt hq' (neg_lt_neg hh')).not_ge hd
    intro x y hxy
    change H (X x) ≤ H (X y)
    by_contra! hgt
    obtain ⟨k,hk⟩ := exists_nat_gt (2*C/(H (X x)-H (X y)))
    have hk' := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hk
    have hv' := hm (x:=fun i => k * x i) (y:=fun i => k * y i)
      (fun i => Nat.mul_le_mul_left k (hxy i))
    have h1 := (abs_le.mp (h (fun i => k * x i))).1
    have h2 := (abs_le.mp (h (fun i => k * y i))).2
    rw [ray hH] at h1 h2
    linarith only [hk',hv',h1,h2]
  · refine ⟨(q:ℝ)^C,Real.one_le_rpow hq'.le hC, fun n => ?_⟩
    rw [ht, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h n)
    constructor <;> apply Real.rpow_le_rpow_of_exponent_le hq'.le <;> linarith

end ConeGF
