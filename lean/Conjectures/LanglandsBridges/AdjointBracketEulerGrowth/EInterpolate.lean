import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.AnalysisConvolution

/-! Interpolating two estimates with integer powers. If every bracket
multiplicity through degree n were small, the coefficient at n would have
an exponential bound strictly below the tilted growth rate. -/
noncomputable section
open Filter Topology
namespace ABEG.Passage

private theorem interval {S ρ c q : ℝ} (hS : 0 < S) (hs : S < ρ)
    (_hc : 1 < c) (hq : c * q < ρ) :
    ∃ (m : ℕ) (T U : ℝ), ρ < T ∧ S < U ∧ U < ρ ∧
      S^(m+1) * c ≤ U^(m+1) ∧ T^m * c * q ≤ U^(m+1) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt c ((one_lt_div hS).mpr hs)
  have hp := hS.trans hs
  have h1 : S^(m+1) * c < ρ^(m+1) := by
    have h := hm.trans_le (pow_le_pow_right₀ ((one_lt_div hS).mpr hs).le (Nat.le_succ m))
    rw [div_pow,lt_div_iff₀ (by positivity)] at h
    rwa [mul_comm]
  have h2 : ρ^m * c * q < ρ^(m+1) := by
    rw [pow_succ,mul_assoc]
    exact mul_lt_mul_of_pos_left hq (pow_pos hp _)
  have h3 : ∀ᶠ e : ℝ in 𝓝 0, S < ρ-e ∧ S^(m+1) * c < (ρ-e)^(m+1) ∧
      (ρ+e)^m * c * q < (ρ-e)^(m+1) := by
    have he : Tendsto (fun e : ℝ => ρ-e) (𝓝 0) (𝓝 ρ) := by
      simpa using (tendsto_const_nhds (x := ρ)).sub (tendsto_id : Tendsto (fun e : ℝ => e) (𝓝 0) (𝓝 0))
    have he' : Tendsto (fun e : ℝ => ρ+e) (𝓝 0) (𝓝 ρ) := by
      simpa using (tendsto_const_nhds (x := ρ)).add (tendsto_id : Tendsto (fun e : ℝ => e) (𝓝 0) (𝓝 0))
    exact (he.eventually (lt_mem_nhds hs)).and
      (((he.pow (m+1)).eventually (lt_mem_nhds h1)).and
        (Filter.Tendsto.eventually_lt (((he'.pow m).mul_const c).mul_const q)
          (he.pow (m+1)) h2))
  obtain ⟨e,h,e0⟩ := ((h3.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  change 0 < e at e0
  exact ⟨m,ρ+e,ρ-e,by linarith,h.1,by linarith,h.2.1.le,h.2.2.le⟩

private theorem interpolate {S U T c q x : ℝ} {m n k : ℕ}
    (hS : 0 < S) (hT : 0 < T) (hU : 0 < U) (hc : 0 < c) (hq : 0 < q)
    (hm : S^(m+1) * c ≤ U^(m+1)) (hm' : T^m * c * q ≤ U^(m+1))
    (hk : k ≤ n) (hx : 0 ≤ x) (hx₁ : x ≤ c^n * q^k) (hx₂ : x ≤ T^k) :
    S^(n-k) * x ≤ U^n := by
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (by positivity)
  calc
    _ = (S^(n-k))^(m+1) * (x^m * x) := by rw [mul_pow,pow_succ x]
    _ ≤ (S^(n-k))^(m+1) * ((T^k)^m * (c^n * q^k)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ hx hx₂ _) hx₁ hx (by positivity)) (by positivity)
    _ = (S^(m+1) * c)^(n-k) * (T^m * c * q)^k := by
      rw [show c^n = c^(n-k)*c^k by rw [← pow_add,Nat.sub_add_cancel hk],
        pow_right_comm S,pow_right_comm T,mul_pow,mul_pow,mul_pow]
      ring
    _ ≤ (U^(m+1))^(n-k) * (U^(m+1))^k :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hm _) (pow_le_pow_left₀ (by positivity) hm' _)
        (by positivity) (by positivity)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk,pow_right_comm]

theorem convolution {S ρ c q : ℝ} {a b : ℕ → ℕ} {mass l : ℕ → ℝ}
    (hS : 0 < S) (hs : S < ρ) (hc : 1 < c) (hq : 0 < q) (hcq : c*q < ρ)
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ n, (a n : ℝ) ≤ C * S ^ n)
    (hm : ∀ T > ρ, ∃ D : ℝ, 0 < D ∧ ∀ n, mass n ≤ D * T ^ n)
    (hm0 : ∀ n, 0 ≤ mass n)
    (hl : ∀ n, l (n+1) ≤ ∑ j ∈ Finset.range (n+1),
      (a (n-j) : ℝ) * min ((b (j+1) : ℝ) * q ^ (j+1)) (mass (j+1))) :
    ∃ U F : ℝ, S < U ∧ U < ρ ∧ 0 < F ∧
      ∀ n : ℕ, (∀ k : ℕ, k ≤ n+1 → (b k : ℝ) ≤ c^(n+1)) →
        l (n+1) ≤ ((n+1 : ℕ) : ℝ) * (F * U^(n+1)) := by
  obtain ⟨m,T,U,hT,hU,hu,h₁,h₂⟩ := interval hS hs hc hcq
  obtain ⟨C,hC,hA⟩ := ha
  obtain ⟨D,hD,hM⟩ := hm T hT
  let E := max D 1
  have he : 1 ≤ E := le_max_right _ _
  have hE := zero_lt_one.trans_le he
  refine ⟨U,C*E,hU,hu,mul_pos hC hE,?_⟩
  intro n hn
  refine (hl n).trans ?_
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    (show ∑ j ∈ Finset.range (n+1), (a (n-j) : ℝ) *
        min ((b (j+1) : ℝ) * q ^ (j+1)) (mass (j+1)) ≤
        ∑ _j ∈ Finset.range (n+1), C*E * U^(n+1) from by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j+1 ≤ n+1 := Finset.mem_range.mp hj
      let x := min ((b (j+1) : ℝ) * q ^ (j+1)) (mass (j+1))
      have hx : 0 ≤ x := le_min (by positivity) (hm0 _)
      have hx₁ : x/E ≤ c^(n+1) * q^(j+1) := by
        refine (div_le_self hx he).trans ((min_le_left _ _).trans ?_)
        exact mul_le_mul_of_nonneg_right (hn _ hj') (by positivity)
      have hx₂ : x/E ≤ T^(j+1) := by
        rw [div_le_iff₀ hE,mul_comm]
        exact (min_le_right _ _).trans ((hM _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ((hS.trans hs).trans hT).le _)))
      have hi := interpolate hS ((hS.trans hs).trans hT) (hS.trans hU)
        (zero_lt_one.trans hc) hq h₁ h₂ hj' (div_nonneg hx hE.le) hx₁ hx₂
      rw [Nat.add_sub_add_right,← mul_div_assoc, div_le_iff₀ hE] at hi
      refine (mul_le_mul_of_nonneg_right (hA _) hx).trans ?_
      rw [mul_assoc,mul_assoc,mul_comm E]
      exact mul_le_mul_of_nonneg_left hi hC.le)

end ABEG.Passage
