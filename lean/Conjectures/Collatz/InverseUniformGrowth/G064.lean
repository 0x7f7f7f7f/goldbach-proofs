import Conjectures.Collatz.InverseUniformGrowth.G044
import Conjectures.Collatz.InverseUniformGrowth.G051
section
 



noncomputable section

namespace Ternary.Critical

open Finset Filter
open scoped Topology

 
def cycleLen (n : ℕ) := 2 * 3^n

theorem cycleLen_pos (n : ℕ) : 0 < cycleLen n := by
  unfold cycleLen
  positivity

theorem double_returns {n : ℕ} {f : Weight} (hf : AtDepth (n+1) f) (t : Target) :
    f (double^[cycleLen n] t) = f t := by
  have h : (2:ℤ) ^ cycleLen n ≡ 1 [ZMOD (3:ℤ)^(n+1)] := by
    simpa [cycleLen] using Int.natCast_modEq_iff.mpr (Clock.same_multiplier n 0)
  apply hf
  rw [double_iterate]
  simpa only [one_mul] using h.mul_right t.val

 
def prefixReturn (h : Weight) (m : ℕ) (t : Target) : ℝ :=
  ∑ i ∈ range m, q^(i+1) * V h (double^[i] t)

 
theorem expand_level {f h : Weight}
    (he : ∀ t, f t = q * D f t + q * V h t) (m : ℕ) (t : Target) :
    f t = prefixReturn h m t + q^m * f (double^[m] t) := by
  induction m with
  | zero => simp [prefixReturn]
  | succ m ih =>
    unfold prefixReturn at *
    rw [sum_range_succ, Function.iterate_succ_apply', pow_succ]
    have step := he (double^[m] t)
    unfold D at step
    rw [step] at ih
    rw [ih]
    ring

 
theorem finite_level {n : ℕ} {f h : Weight}
    (hf : AtDepth (n+1) f) (he : ∀ t, f t = q * D f t + q * V h t)
    (t : Target) :
    f t = prefixReturn h (cycleLen n) t / (1-q^cycleLen n) := by
  have he' := expand_level he (cycleLen n) t
  rw [double_returns hf] at he'
  have hp := pow_lt_one₀ q_pos.le q_lt (cycleLen_pos n).ne'
  rw [eq_div_iff (sub_pos.mpr hp).ne']
  linarith

theorem W_finite (n : ℕ) (t : Target) :
    W (n+1) t = prefixReturn (W n) (cycleLen (n+1)) t / (1-q^cycleLen (n+1)) :=
  finite_level (W_periodic (n+1)) (W_recurrence n) t


 
theorem W_unique_periodic (F : ℕ → Weight)
    (h0 : ∀ t, F 0 t = if t.val % 3 = 1 then 6/7 else 8/7)
    (hper : ∀ n, AtDepth (n+1) (F n))
    (he : ∀ n t, F (n+1) t = q * D (F (n+1)) t + q * V (F n) t) :
    F = W := by
  funext n
  induction n with
  | zero => exact funext fun t => (h0 t).trans (W_zero t).symm
  | succ n ih =>
    funext t
    rw [finite_level (hper (n+1)) (he n), W_finite n, ih]

 
theorem prefixReturn_tendsto {f h : Weight} {A : ℝ}
    (hf : ∀ t, |f t| ≤ A) (he : ∀ t, f t = q * D f t + q * V h t)
    (t : Target) : Tendsto (fun m => prefixReturn h m t) atTop (𝓝 (f t)) := by
  have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt).mul_const A
  rw [zero_mul] at hq
  have htail : Tendsto (fun m : ℕ => q^m * f (double^[m] t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) hq
    dsimp
    rw [abs_mul, abs_of_nonneg (pow_nonneg q_pos.le _)]
    exact mul_le_mul_of_nonneg_left (hf _) (pow_nonneg q_pos.le _)
  have lim := (tendsto_const_nhds (x := f t)).sub htail
  rw [sub_zero] at lim
  refine lim.congr' (Eventually.of_forall fun m => ?_)
  exact sub_eq_of_eq_add (expand_level he m t)


 
theorem W_unique_bounded (F : ℕ → Weight)
    (h0 : ∀ t, F 0 t = if t.val % 3 = 1 then 6/7 else 8/7)
    (hb : ∀ n, ∃ A : ℝ, ∀ t, |F n t| ≤ A)
    (he : ∀ n t, F (n+1) t = q * D (F (n+1)) t + q * V (F n) t) :
    F = W := by
  funext n
  induction n with
  | zero => exact funext fun t => (h0 t).trans (W_zero t).symm
  | succ n ih =>
    funext t
    obtain ⟨A,hA⟩ := hb (n+1)
    have hW (s : Target) : |W (n+1) s| ≤ 3^(n+1)*(8/7) := by
      rw [abs_of_pos (W_pos _ _)]
      exact (W_nonneg _ _).2
    have hF := prefixReturn_tendsto hA (he n) t
    rw [ih] at hF
    exact tendsto_nhds_unique hF (prefixReturn_tendsto hW (W_recurrence n) t)

end Ternary.Critical
end
end

section
 



noncomputable section

namespace Ternary.Critical

open Filter

private theorem double_to_one (p : ℕ) (t : Target) :
    ∃ e ≤ cycleLen p, (2:ℤ)^e * t.val ≡ 1 [ZMOD (3:ℤ)^(p+1)] := by
  have ht := t.property
  obtain ⟨i,hi,hi'⟩ : ∃ i ≤ 1, ((2:ℤ)^i*t.val) % 3 = 1 := by
    by_cases h : t.val % 3 = 1
    · exact ⟨0,by decide,by simpa using h⟩
    · exact ⟨1,by decide,by rw [pow_one]; omega⟩
  let z := ((2:ℤ)^i*t.val) / 3
  have he : (2:ℤ)^i*t.val = 1+3*z := by unfold z; omega
  let v := z % (3:ℤ)^p
  have hv : 0 ≤ v := Int.emod_nonneg _ (by positivity)
  have hv' : v.toNat < 3^p := by
    have h : (v.toNat : ℤ) < (3:ℤ)^p := by
      rw [Int.toNat_of_nonneg hv]
      exact Int.emod_lt_of_pos _ (by positivity)
    exact_mod_cast h
  obtain ⟨a,ha⟩ := (Clock.delta_bijective p).surjective ⟨v.toNat,hv'⟩
  have hd : z ≡ (↑(Clock.delta p a).val : ℤ) [ZMOD (3:ℤ)^p] := by
    rw [ha]
    change z ≡ (v.toNat : ℤ) [ZMOD (3:ℤ)^p]
    rw [Int.toNat_of_nonneg hv]
    exact (Int.mod_modEq _ _).symm
  have hu : (4:ℤ)^a.val * (1+3*(Clock.delta p a).val) ≡ 1 [ZMOD (3:ℤ)^(p+1)] := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      Int.natCast_modEq_iff.mpr (Clock.delta_spec p a)
  have hz := (hd.mul_left' (c := 3)).add_left 1
  rw [← pow_succ'] at hz
  refine ⟨2*a.val+i,by unfold cycleLen; omega,?_⟩
  rw [pow_add (2:ℤ),mul_assoc,he,pow_mul (2:ℤ),show (2:ℤ)^2 = 4 by decide]
  exact (hz.mul_left _).trans hu


 
theorem bounded_doubling (p : ℕ) (t u : Target) :
    ∃ e ≤ 4*3^p, (double^[e] t).val ≡ u.val [ZMOD (3:ℤ)^p] := by
  obtain ⟨i,hi,ht⟩ := double_to_one p t
  obtain ⟨j,hj,hu⟩ := double_to_one p u
  have hc : (2:ℤ)^cycleLen p ≡ 1 [ZMOD (3:ℤ)^(p+1)] := by
    simpa [cycleLen] using Int.natCast_modEq_iff.mpr (Clock.same_multiplier p 0)
  have hx := hu.mul_left (2^(cycleLen p-j))
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hj] at hx
  have hr := ((ht.mul_left (2^(cycleLen p-j))).trans hx.symm).trans (hc.mul_right _)
  rw [one_mul,← mul_assoc,← pow_add] at hr
  refine ⟨cycleLen p-j+i,by unfold cycleLen at *; omega,?_⟩
  rw [double_iterate]
  exact hr.of_dvd (pow_dvd_pow _ (by omega))


 
theorem lifted_doubling (p n : ℕ) (t u : Target) :
    ∃ (x : Target) (e : ℕ), e ≤ 4*3^p ∧ x.val ≡ u.val [ZMOD (3:ℤ)^p] ∧
      (double^[e] x).val ≡ t.val [ZMOD (3:ℤ)^(n+1)] := by
  obtain ⟨e,he,h⟩ := bounded_doubling p u t
  rw [double_iterate] at h
  let L := 4*3^(p+n)
  have hL : e ≤ L :=
    he.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) (by omega)))
  have hc : (2:ℤ)^L ≡ 1 [ZMOD (3:ℤ)^(p+n+1)] := by
    have hc' : (2:ℤ)^cycleLen (p+n) ≡ 1 [ZMOD (3:ℤ)^(p+n+1)] := by
      simpa [cycleLen] using Int.natCast_modEq_iff.mpr (Clock.same_multiplier (p+n) 0)
    rw [show L = cycleLen (p+n)*2 by unfold L cycleLen; ring,pow_mul (2:ℤ)]
    simpa only [one_pow] using hc'.pow 2
  refine ⟨double^[L-e] t,e,he,?_,?_⟩
  · rw [double_iterate]
    have hz := h.symm.mul_left (2^(L-e))
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hL] at hz
    have hu := (hc.mul_right u.val).of_dvd (pow_dvd_pow (3:ℤ) (show p ≤ p+n+1 by omega))
    rw [one_mul] at hu
    exact hz.trans hu
  · rw [double_iterate,double_iterate,← mul_assoc,← pow_add,Nat.add_sub_of_le hL]
    have ht := hc.mul_right t.val
    rw [one_mul] at ht
    exact ht.of_dvd (pow_dvd_pow _ (by omega))

private theorem W_even_bound (n : ℕ) (t : Target) :
    q * W n (double t) ≤ W n t := by
  cases n with
  | zero =>
    unfold q
    linarith only [(W_zero_between t).1,(W_zero_between (double t)).2]
  | succ n =>
    have hn := mul_nonneg q_pos.le (V_bounds (W_nonneg n) t).1
    exact (le_add_of_nonneg_right hn).trans_eq (W_recurrence n t).symm

 
theorem W_doubling_bound (n e : ℕ) (t : Target) :
    q^e * W n (double^[e] t) ≤ W n t := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (W_even_bound _ _) (pow_nonneg q_pos.le _)).trans ih

variable {p n : ℕ} {u : Target} {a b : ℝ}


 
theorem W_lower_at_depth (ha : 0 < a)
    (hh : ∀ t : Target, t.val ≡ u.val [ZMOD (3:ℤ)^p] → a ≤ W n t)
    (t : Target) : q^(4*3^p) * a ≤ W n t := by
  obtain ⟨e,he,h⟩ := bounded_doubling p t u
  exact (mul_le_mul (pow_le_pow_of_le_one q_pos.le q_lt.le he) (hh _ h)
    ha.le (pow_nonneg q_pos.le _)).trans (W_doubling_bound n e t)


 
theorem W_upper_at_depth
    (hh : ∀ t : Target, t.val ≡ u.val [ZMOD (3:ℤ)^p] → W n t ≤ b)
    (t : Target) : W n t ≤ b / q^(4*3^p) := by
  obtain ⟨x,e,he,hx,ht⟩ := lifted_doubling p n t u
  have hz := W_doubling_bound n e x
  rw [W_periodic n _ t ht] at hz
  rw [le_div_iff₀ (pow_pos q_pos _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q_pos.le q_lt.le he)
    (W_pos n t).le).trans (hz.trans (hh x hx))

 
theorem W_upper_of_cylinder
    (hh : ∀ᶠ n : ℕ in atTop, ∀ t : Target,
      t.val ≡ u.val [ZMOD (3:ℤ)^p] → W n t ≤ b) :
    ∃ H : ℝ, 0 < H ∧ ∀ n t, W n t ≤ H := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨max (3^N*(8/7)) (b / q^(4*3^p)),lt_max_of_lt_left (by positivity),?_⟩
  intro n t
  rcases le_total N n with hn|hn
  · exact (W_upper_at_depth (hN n hn) t).trans (le_max_right _ _)
  · refine le_max_of_le_left ((W_between n t).2.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by norm_num)

 
theorem W_lower_of_cylinder (ha : 0 < a)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ t : Target,
      t.val ≡ u.val [ZMOD (3:ℤ)^p] → a ≤ W n t) :
    ∃ A : ℝ, 0 < A ∧ ∀ n t, A ≤ W n t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  have hq := q_pos
  refine ⟨min ((q^4)^N*(6/7)) (q^(4*3^p)*a),by positivity,?_⟩
  intro n t
  rcases le_total N n with hn|hn
  · exact (min_le_right _ _).trans (W_lower_at_depth ha (hN n hn) t)
  · refine (min_le_left _ _).trans (le_trans ?_ (W_between n t).1)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (pow_nonneg hq.le 4)
      (pow_le_one₀ hq.le q_lt.le) hn) (by norm_num)


 
theorem meanBounds_of_cylinders {r : ℕ} {v : Target} (ha : 0 < a)
    (hl : ∀ᶠ n : ℕ in atTop, ∀ t : Target,
      t.val ≡ u.val [ZMOD (3:ℤ)^p] → a ≤ W n t)
    (hu : ∀ᶠ n : ℕ in atTop, ∀ t : Target,
      t.val ≡ v.val [ZMOD (3:ℤ)^r] → W n t ≤ b) : MeanBounds := by
  obtain ⟨A,hA,hL⟩ := W_lower_of_cylinder ha hl
  obtain ⟨H,_,hU⟩ := W_upper_of_cylinder hu
  exact ⟨A,H,hA,fun n t => ⟨hL n t,hU n t⟩⟩

end Ternary.Critical
end
end
