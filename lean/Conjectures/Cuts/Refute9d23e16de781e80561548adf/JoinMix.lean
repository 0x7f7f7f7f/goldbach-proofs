import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Join

open Finset

namespace P61

def GoodMixtures (obs : (ℕ → Bool) → ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ δ : ℝ, 0 < δ →
    ∃ (Q : ℕ) (I : Type) (_ : Fintype I) (u : I → ℕ → Bool) (p : I → ℝ) (z : I → ℤ → ℂ),
      0 < Q ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ‖∑ i, p i • z i k‖ ≤ δ * Q) ∧
      ∀ i, 0 < p i → ∀ (w : ℕ → Bool) (a : ℕ), (∀ t < Q, w (a + t) = u i t) →
        ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N →
          ‖(∑ t ∈ range Q, e (k * obs w (a + t))) - z i k‖ ≤ δ * Q

namespace Join

private theorem round_weights {I : Type} [Fintype I] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : I → ℕ, 0 < ∑ i, f i ∧ (∀ i, 0 < f i → 0 < p i) ∧
      ∑ i, |(f i : ℝ) - ((∑ t, f t : ℕ) : ℝ) * p i| ≤ δ * ((∑ t, f t : ℕ) : ℝ) := by
  let A := (Fintype.card I : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  obtain ⟨M, hM⟩ := exists_nat_gt (A + 2 * A / δ)
  let f := fun i => ⌊(M : ℝ) * p i⌋₊
  let T := ((∑ t, f t : ℕ) : ℝ)
  have hT : T = ∑ i, (f i : ℝ) := Nat.cast_sum _ _
  have h₁ (i : I) : (f i : ℝ) ≤ (M : ℝ) * p i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hp i))
  have h₂ (i : I) : (M : ℝ) * p i ≤ (f i : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hlow : T ≤ M := by
    rw [hT]
    simpa [← mul_sum, hs] using (sum_le_sum (s := univ) fun i _ => h₁ i)
  have hhigh : (M : ℝ) ≤ T + A := by
    rw [hT]
    simpa [← mul_sum, hs, sum_add_distrib, A] using (sum_le_sum (s := univ) fun i _ => h₂ i)
  have hbig : 2 * A / δ < T := by linarith
  have hpos : 0 < T := lt_of_le_of_lt (by positivity) hbig
  refine ⟨f, (Nat.cast_pos (α := ℝ)).mp hpos, ?_, ?_⟩
  · intro i hi
    have hfi : 0 < (f i : ℝ) := by exact_mod_cast hi
    exact pos_of_mul_pos_right (hfi.trans_le (h₁ i)) (Nat.cast_nonneg M)
  · calc
      _ ≤ ∑ i, (((M : ℝ) * p i - f i) + ((M : ℝ) * p i - T * p i)) := by
        apply sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_right hlow (hp i)
        exact abs_sub_le_iff.mpr ⟨by linarith [h₁ i], by linarith [h₁ i]⟩
      _ = 2 * ((M : ℝ) - T) := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hs, ← hT]
        ring
      _ ≤ δ * T := by linarith [(div_lt_iff₀ hδ).mp hbig]

variable {obs : (ℕ → Bool) → ℕ → ℝ} {N Q R : ℕ} {δ : ℝ} {x y : ℤ → ℂ}

private def Realize (obs : (ℕ → Bool) → ℕ → ℝ) (N : ℕ) (δ : ℝ) (Q : ℕ) (x : ℤ → ℂ) : Prop :=
  ∃ u : ℕ → Bool, ∀ (w : ℕ → Bool) (a : ℕ), (∀ t < Q, w (a + t) = u t) →
    ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N →
      ‖(∑ t ∈ range Q, e (k * obs w (a + t))) - x k‖ ≤ δ * Q

private theorem realize_zero : Realize obs N δ 0 (fun _ => 0) := by
  exact ⟨fun _ => false, by simp⟩

private theorem realize_add (hx : Realize obs N δ Q x) (hy : Realize obs N δ R y) :
    Realize obs N δ (Q + R) (fun k => x k + y k) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨fun t => if t < Q then u t else v (t - Q), ?_⟩
  intro w a hw k hk hkn
  have h₁ : ∀ t < Q, w (a + t) = u t := by
    intro t ht
    simpa [ht] using hw t (by omega)
  have h₂ : ∀ t < R, w (a + Q + t) = v t := by
    intro t ht
    simpa [Nat.add_assoc] using hw (Q + t) (by omega)
  rw [sum_range_add, ← sub_add_sub_comm, Nat.cast_add, mul_add]
  simp_rw [← Nat.add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (hu w a h₁ k hk hkn) (hv w (a + Q) h₂ k hk hkn))

private theorem realize_copies (m : ℕ) (hx : 0 < m → Realize obs N δ Q x) :
    Realize obs N δ (m * Q) (fun k => m • x k) := by
  induction m with
  | zero => simpa using (realize_zero (obs := obs) (N := N) (δ := δ))
  | succ m ih =>
    have h := hx (Nat.succ_pos _)
    simp only [Nat.succ_mul, succ_nsmul]
    exact realize_add (ih (fun _ => h)) h

private theorem realize_sum {I : Type} (s : Finset I) (f : I → ℕ) (z : I → ℤ → ℂ)
    (h : ∀ i, 0 < f i → Realize obs N δ Q (z i)) :
    Realize obs N δ ((∑ i ∈ s, f i) * Q) (fun k => ∑ i ∈ s, f i • z i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (realize_zero (obs := obs) (N := N) (δ := δ))
  | @insert i s hi ih =>
    simp only [sum_insert hi, add_mul]
    exact realize_add (realize_copies (f i) (h i)) ih

private theorem round_error {I : Type} [Fintype I] {p : I → ℝ} {f : I → ℕ} {T : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 < f i → 0 < p i)
    (hr : ∑ i, |(f i : ℝ) - T * p i| ≤ δ * T)
    (z : I → ℂ) (hz : ∀ i, 0 < p i → ‖z i‖ ≤ 2 * Q) :
    ‖(∑ i, f i • z i) - T • ∑ i, p i • z i‖ ≤ δ * T * (2 * Q) := by
  have he : (∑ i, f i • z i) - T • ∑ i, p i • z i =
      ∑ i, ((f i : ℝ) - T * p i) • z i := by
    simp only [sub_smul, mul_smul, smul_sum, sum_sub_distrib, Nat.cast_smul_eq_nsmul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 2 * Q))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  by_cases h : 0 < p i
  · exact mul_le_mul_of_nonneg_left (hz i h) (abs_nonneg _)
  · have h₀ : p i = 0 := le_antisymm (le_of_not_gt h) (hp i)
    have h₁ : f i = 0 := Nat.eq_zero_of_not_pos (mt (hf i) h)
    simp [h₀, h₁]

private theorem realize_bound (hx : Realize obs N δ Q x) (hδ : δ ≤ 1)
    {k : ℤ} (hk : k ≠ 0) (hkn : k.natAbs ≤ N) : ‖x k‖ ≤ 2 * Q := by
  obtain ⟨u, hu⟩ := hx
  have h := hu u 0 (by simp) k hk hkn
  have hb : ‖∑ t ∈ range Q, e (k * obs u (0 + t))‖ ≤ Q := by
    simpa [norm_e] using norm_sum_le (range Q) (fun t => e (k * obs u (0 + t)))
  refine (norm_le_norm_add_norm_sub _ _).trans ((add_le_add hb h).trans ?_)
  linarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) Q)]

end Join

open Join in

theorem GoodMixtures.goodWords {obs : (ℕ → Bool) → ℕ → ℝ} (h : GoodMixtures obs) :
    GoodWords obs := by
  intro N hN ε hε
  let δ := min 1 (ε / 4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1 := min_le_left _ _
  have hε' : 4 * δ ≤ ε := by linarith [show δ ≤ ε / 4 from min_le_right _ _]
  obtain ⟨Q, I, inst, u, p, z, hQ, hp, hs, hz, hu⟩ := h N hN δ hδ
  obtain ⟨f, hT, hf, hr⟩ := round_weights hp hs hδ
  let T := ∑ i, f i
  have hreal (i : I) (hi : 0 < p i) : Realize obs N δ Q (z i) := ⟨u i, hu i hi⟩
  obtain ⟨v, hv⟩ := realize_sum univ f z (fun i hi => hreal i (hf i hi))
  refine ⟨T * Q, v, Nat.mul_pos hT hQ, ?_⟩
  intro w a hw k hk hkn
  have h₁ := hv w a hw k hk hkn
  have h₂ := round_error hp hf hr (fun i => z i k)
    (fun i hi => realize_bound (hreal i hi) hd hk hkn)
  have h₃ : ‖(T : ℝ) • ∑ i, p i • z i k‖ ≤ T * (δ * Q) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hz k hk hkn) (Nat.cast_nonneg _)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁
    ((norm_le_norm_sub_add _ _).trans (add_le_add h₂ h₃))).trans ?_)
  rw [Nat.cast_mul]
  exact le_trans (by unfold T; ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_right hε' (by positivity : (0 : ℝ) ≤ T * (Q : ℝ)))

end P61
