import Mathlib

section
namespace RectLoss
open Finset

-- The weight (q+1)^x / x! is maximal at q.
private theorem weight (q x : ℕ) :
    q.factorial * (q+1)^x ≤ x.factorial * (q+1)^q := by
  rcases Nat.le_total q x with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.factorial_mul_ascFactorial]
    calc
      _ = q.factorial * (q+1)^k * (q+1)^q := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.factorial_mul_ascFactorial]
    calc
      _ ≤ x.factorial * (x+k+1)^k * (x+k+1)^x := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add x k).trans
          (Nat.pow_le_pow_left (Nat.le_succ _) _)))
      _ = _ := by ac_rfl

-- Retaining the weight allows the binomial recurrence at every intermediate degree.
private theorem weighted (q d r : ℕ) :
    d^r * q.factorial^d * (q+1)^r ≤ (r+1)^d * r.factorial * (q+1)^(d*q) := by
  induction d generalizing r with
  | zero => cases r <;> simp
  | succ d ih =>
    rw [add_pow, Finset.sum_mul, Finset.sum_mul]
    calc
      _ ≤ ∑ _i ∈ range (r+1), (r+1)^d * r.factorial * (q+1)^((d+1)*q) := by
        apply Finset.sum_le_sum
        intro i hi
        have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
        have h : d^i * q.factorial^d * (q+1)^i ≤ (r+1)^d * i.factorial * (q+1)^(d*q) :=
          (ih i).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (Nat.succ_le_succ hir) _)))
        rw [one_pow, mul_one, Nat.cast_id, pow_succ]
        calc
          _ = d^i * q.factorial^d * (q+1)^i *
              (q.factorial * (q+1)^(r-i)) * r.choose i := by
                rw [show (q+1)^r = (q+1)^i * (q+1)^(r-i) by
                  rw [← pow_add, Nat.add_sub_of_le hir]]
                simp only [mul_assoc, mul_left_comm, mul_comm]
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h (weight q (r-i)))
          _ = (r+1)^d * r.factorial * (q+1)^((d+1)*q) := by
            rw [Nat.succ_mul, pow_add, ← Nat.choose_mul_factorial_mul_factorial hir]
            ac_rfl
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, pow_succ]; ac_rfl


private theorem natural (b u : ℕ) (hb : 2 ≤ b) :
    b^(b*u) * (∏ a ∈ range b, Nat.factorial (u+a)) ≤
      (b*u+b)^(b+b*(b-1)/2) * (Nat.factorial (b*u) * ∏ a ∈ range b, Nat.factorial a) := by
  have hb' : 1 ≤ b := by omega
  have hu : u ≤ b*u := by simpa using Nat.mul_le_mul_right u hb'
  have h : b^(b*u) * u.factorial^b ≤ (b*u+b)^b * (b*u).factorial :=
    (Nat.le_of_mul_le_mul_right (weighted u b (b*u)) (Nat.pow_pos (Nat.succ_pos u))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_left hb' _) _))
  have hz : (∏ a ∈ range b, Nat.factorial (u+a)) ≤
      u.factorial^b * (b*u+b)^(b*(b-1)/2) := by
    calc
      _ ≤ ∏ a ∈ range b, u.factorial * (b*u+b)^a := by
        apply Finset.prod_le_prod
        intro a ha
        rw [← Nat.factorial_mul_ascFactorial]
        exact Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add u a).trans
          (Nat.pow_le_pow_left (Nat.add_le_add hu (Nat.le_of_lt (mem_range.mp ha))) _))
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, sum_range_id]
  have hf : 1 ≤ ∏ a ∈ range b, a.factorial :=
    Finset.one_le_prod (fun a _ => Nat.factorial_pos a)
  calc
    _ ≤ _ := Nat.mul_le_mul_left (b^(b*u)) hz
    _ = b^(b*u) * u.factorial^b * (b*u+b)^(b*(b-1)/2) := by rw [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = (b*u+b)^(b+b*(b-1)/2) * ((b*u).factorial * 1) := by rw [mul_one, pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)

theorem lower (b u : ℕ) (hb : 2 ≤ b) :
    (b : ℝ)^(b*u) / ((↑(b*u) : ℝ) + b)^(b + b*(b-1)/2) ≤
      (Nat.factorial (b*u) : ℝ) * (∏ a ∈ Finset.range b,
        (Nat.factorial a : ℝ) / (Nat.factorial (u+a) : ℝ)) := by
  have hb' : 0 < b := by omega
  have hz : 0 < ∏ a ∈ range b, (Nat.factorial (u+a) : ℝ) := by
    apply Finset.prod_pos
    intro a _
    exact_mod_cast Nat.factorial_pos (u+a)
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hz,
    mul_comm ((Nat.factorial (b*u) : ℝ) * _)]
  exact_mod_cast natural b u hb

end RectLoss
end

section
namespace RectGrowth

theorem growth (b e : ℕ) (hb : 2 ≤ b) :
    ∃ k M : ℕ, ∀ q : ℕ, M ≤ q → 0 < q →
      (1 ≤ ((b : ℝ)^q / (q:ℝ)^k)) ∧
      ((b : ℝ)^q / (q:ℝ)^k ≤
        ((b:ℝ)^q / ((q:ℝ) + b)^e - (q:ℝ) * Real.sqrt ((b:ℝ)^q)) / (q:ℝ)) := by
  let k := e + 2
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (k * 2) hb'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨k, max N (max b (2 * 2 ^ e)), ?_⟩
  intro q hq hpos
  obtain ⟨hn, hbq, heq⟩ := (show N ≤ q ∧ b ≤ q ∧ 2 * 2 ^ e ≤ q by simpa using hq)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hpos
  have hbq' : (b : ℝ) ≤ q := by exact_mod_cast hbq
  have heq' : (2 : ℝ) * 2 ^ e ≤ q := by exact_mod_cast heq
  have hpow : 0 < (q : ℝ)^k := by positivity
  have hbp : 0 < (b : ℝ)^q := by positivity
  have hs : (q : ℝ)^k ≤ Real.sqrt ((b : ℝ)^q) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    simpa using ((div_lt_iff₀ hbp).mp (hN q hn)).le
  let A := (b : ℝ)^q / (q : ℝ)^k
  have hA : Real.sqrt ((b : ℝ)^q) ≤ A := by
    apply (le_div_iff₀ hpow).mpr
    calc
      _ ≤ Real.sqrt ((b : ℝ)^q) * Real.sqrt ((b : ℝ)^q) :=
        mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hbp.le
  have hApos : 1 ≤ A :=
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega)) : 1 ≤ (q : ℝ)^k).trans (hs.trans hA)
  refine ⟨hApos, (le_div_iff₀ hq').mpr (le_sub_iff_add_le.mpr ?_)⟩
  have hden : 2 * (q : ℝ) * (q + (b : ℝ)) ^ e ≤ (q : ℝ)^k := by
    calc
      _ ≤ 2 * (q : ℝ) * (2 * (q : ℝ)) ^ e := by
        gcongr
        linarith
      _ = ((2 : ℝ) * 2 ^ e) * (q : ℝ) ^ (e + 1) := by rw [mul_pow]; ring
      _ ≤ (q : ℝ) * (q : ℝ) ^ (e + 1) := mul_le_mul_of_nonneg_right heq' (by positivity)
      _ = _ := (pow_succ' (q : ℝ) (e+1)).symm
  calc
    _ ≤ A * q + q * A := add_le_add le_rfl (mul_le_mul_of_nonneg_left hA hq'.le)
    _ = A * (2 * q) := by ring
    _ ≤ (b : ℝ)^q / ((q : ℝ) + b)^e := by
      apply (le_div_iff₀ (by positivity : 0 < ((q : ℝ) + b)^e)).mpr
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hden (zero_le_one.trans hApos)).trans_eq
        (div_mul_cancel₀ _ hpow.ne')

end RectGrowth
end

section
namespace RectScale

open Filter

theorem scale (b M : ℕ) (hb : 2 ≤ b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧ M ≤ n ∧ 0 < Real.log n ∧
      ∃ v : ℕ, 2 ≤ v ∧ v^2 ≤ n / b ∧ M ≤ b*v ∧ Real.log n ≤ ((b*v:ℕ):ℝ) ∧
        ((b*(v+1):ℕ):ℝ) ≤ 3 * (b:ℝ) * Real.log n := by
  have hb0 : 0 < b := by omega
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hbound : ∀ᶠ n : ℕ in atTop, Real.log n ^ 2 ≤ (4 * (b:ℝ))⁻¹ * n := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).bound
      (show (0:ℝ) < (4 * (b:ℝ))⁻¹ by positivity)
    filter_upwards [hcast.eventually h] with n hn
    simpa only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log n)),
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] using hn
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop M, hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop M, hbound] with n hn hnM h2 hM hsq
  have hl : 0 < Real.log n := by linarith
  let v := ⌈Real.log n⌉₊
  have hv : Real.log n ≤ (v:ℝ) := Nat.le_ceil _
  have hu : (v:ℝ) < Real.log n + 1 := Nat.ceil_lt_add_one hl.le
  have hvb : v ≤ b * v := Nat.le_mul_of_pos_left v hb0
  refine ⟨hn, hnM, hl, v, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (h2.trans hv)
  · apply (Nat.le_div_iff_mul_le hb0).2
    have hs : (4 * (b:ℝ)) * (Real.log n)^2 ≤ n :=
      (le_inv_mul_iff₀ (by positivity : (0:ℝ) < 4 * (b:ℝ))).mp hsq
    have hvs : (v:ℝ)^2 ≤ (2 * Real.log n)^2 := by
      gcongr
      linarith
    have hvn : (v:ℝ)^2 * (b:ℝ) ≤ n := calc
      _ ≤ (2 * Real.log n)^2 * (b:ℝ) := mul_le_mul_of_nonneg_right hvs (by positivity)
      _ = (4 * (b:ℝ)) * (Real.log n)^2 := by ring
      _ ≤ n := hs
    exact_mod_cast hvn
  · exact le_trans (by exact_mod_cast hM.trans hv) hvb
  · exact hv.trans (by exact_mod_cast hvb)
  · push_cast
    calc
      _ ≤ (b:ℝ) * (3 * Real.log n) := by gcongr; linarith
      _ = _ := by ring

end RectScale
end

section
namespace RectBlocks

theorem blocks (b n v : ℕ) (hb : 2 ≤ b) (hbn : b ∣ n) (hv : 2 ≤ v) (hs : v^2 ≤ n / b) :
    ∃ r : ℕ, r < n ∧ ∃ m : Fin n → Fin (n+1),
      (∑ i : Fin n, (i.val + 1) * (m i).val) = n ∧
      (∑ i : Fin n, (m i).val) = n - r ∧
      ∀ i : Fin n, 0 < (m i).val → (i.val+1 = b*v ∨ i.val+1 = b*(v+1)) := by
  let U := n / b
  let Q := U / v
  let R := U % v
  have hU : b * U = n := Nat.mul_div_cancel' hbn
  have hv0 : 0 < v := by omega
  have hQ : v ≤ Q := (Nat.le_div_iff_mul_le hv0).mpr (by simpa [U, sq] using hs)
  have hR : R < v := Nat.mod_lt U hv0
  have hRQ : R ≤ Q := by omega
  have hQn : Q ≤ n := (Nat.div_le_self U v).trans (Nat.div_le_self n b)
  have hvU : v + 1 ≤ U := by
    apply le_trans _ (show v^2 ≤ U from hs)
    nlinarith
  have hy : b * (v+1) ≤ n := (Nat.mul_le_mul_left b hvU).trans_eq hU
  have hx : b * v ≤ n := (Nat.mul_le_mul_left b (Nat.le_succ v)).trans hy
  have hx0 : 0 < b * v := by positivity
  have hy0 : 0 < b * (v+1) := by positivity
  let x : Fin n := ⟨b*v - 1, by omega⟩
  let y : Fin n := ⟨b*(v+1) - 1, by omega⟩
  have hxe : x.val + 1 = b*v := Nat.sub_add_cancel hx0
  have hye : y.val + 1 = b*(v+1) := Nat.sub_add_cancel hy0
  let m : Fin n → Fin (n+1) := fun i =>
    ⟨(if i = x then Q-R else 0) + (if i = y then R else 0), by split_ifs <;> omega⟩
  refine ⟨n - Q, by omega, m, ?_, ?_, ?_⟩
  · simp only [m, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hxe, hye]
    calc
      b*v*(Q-R) + b*(v+1)*R = b * (R + v * ((Q-R) + R)) := by ring
      _ = b * (R + v * Q) := by rw [Nat.sub_add_cancel hRQ]
      _ = n := by rw [show R + v * Q = U from Nat.mod_add_div U v, hU]
  · simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega
  · intro i hi
    by_cases hi' : i = x
    · exact Or.inl (hi' ▸ hxe)
    by_cases hi'' : i = y
    · exact Or.inr (hi'' ▸ hye)
    simp [m, hi', hi''] at hi

end RectBlocks
end

section
namespace RectVolume

theorem volume (n : ℕ) (L : ℕ → ℕ) (m : Fin n → Fin (n+1)) (A : ℝ)
    (hA : 0 < A) (hn : 0 < n)
    (hs : (∑ i : Fin n, (i.val+1)*(m i).val) = n)
    (hm : ∀ i : Fin n, 0 < (m i).val →
      1 ≤ L (i.val+1) ∧ Real.log n ≤ ((i.val+1 : ℕ) : ℝ) ∧ ((i.val+1 : ℕ) : ℝ) ≤ A) :
    1 / (Real.exp 1 * A)^n ≤ ∏ i : Fin n, (L (i.val + 1) : ℝ) ^ (m i).val /
      ((Nat.factorial (i.val + 1) : ℝ) ^ (m i).val * (Nat.factorial (m i).val : ℝ)) := by
  have hfac (j : ℕ) : (j.factorial : ℝ) ≤ (j : ℝ)^j := by
    exact_mod_cast Nat.factorial_le_pow j
  calc
    _ = ∏ i : Fin n, 1 / (Real.exp 1 * A)^((i.val+1)*(m i).val) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, hs]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) ?_
      intro i _
      by_cases hz : (m i).val = 0
      · simp [hz]
      obtain ⟨hL,hlog,hmax⟩ := hm i (Nat.pos_of_ne_zero hz)
      have hmle : ((m i).val : ℝ) ≤ Real.exp 1 ^ (i.val+1) := by
        calc
          _ ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (m i).isLt
          _ = Real.exp (Real.log n) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((i.val+1 : ℕ) : ℝ) := Real.exp_le_exp.mpr hlog
          _ = _ := by rw [← Real.exp_nat_mul, mul_one]
      have hleft : ((i.val+1).factorial : ℝ) ≤ A ^ (i.val+1) :=
        (hfac _).trans (pow_le_pow_left₀ (by positivity) hmax _)
      have hright : ((m i).val.factorial : ℝ) ≤
          (Real.exp 1 ^ (i.val+1)) ^ (m i).val :=
        (hfac _).trans (pow_le_pow_left₀ (by positivity) hmle _)
      have hden : ((i.val+1).factorial : ℝ) ^ (m i).val * ((m i).val.factorial : ℝ) ≤
          (Real.exp 1 * A)^((i.val+1)*(m i).val) := by
        rw [mul_pow, mul_comm (Real.exp 1 ^ _), pow_mul, pow_mul]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hleft _) hright
          (by positivity) (by positivity)
      have hnum : (1 : ℝ) ≤ (L (i.val+1) : ℝ) ^ (m i).val :=
        one_le_pow₀ (by exact_mod_cast hL)
      exact (one_div_le_one_div_of_le (by positivity) hden).trans
        (div_le_div_of_nonneg_right hnum (by positivity))

end RectVolume
end

theorem Conjectures.LanglandsBridges.CollisionFactorialDegree : (by
  classical
  exact
    ∀ b : ℕ, 2 ≤ b →
      ∃ C : ℝ, 0 < C ∧ ∃ k N : ℕ, ∀ n : ℕ, N ≤ n → b ∣ n →
        ∀ (L : ℕ → ℕ) (t : ℕ) (D : ℕ → ℕ) (S : ℕ),
        (∀ u : ℕ, 0 < u → b * u ≤ n →
          let q := b * u
          ((Nat.factorial q : ℝ) *
            (∏ a ∈ Finset.range b, (Nat.factorial a : ℝ) / (Nat.factorial (u + a) : ℝ)) -
            (q : ℝ) * Real.sqrt ((b : ℝ) ^ q)) / (q : ℝ) ≤ (L q : ℝ)) →
        let P := fun r : ℕ =>
          (Finset.univ : Finset (Fin n → Fin (n + 1))).filter (fun m =>
            (∑ i : Fin n, (i.val + 1) * (m i).val) = n ∧
            (∑ i : Fin n, (m i).val) = n - r)
        (∀ r : ℕ, r < n →
          (t : ℝ) * (∑ m ∈ P r, (Nat.factorial n : ℝ) *
            ∏ i : Fin n,
              (L (i.val + 1) : ℝ) ^ (m i).val /
                ((Nat.factorial (i.val + 1) : ℝ) ^ (m i).val *
                 (Nat.factorial (m i).val : ℝ))) ≤ (D r : ℝ)) →
        t * L n ≤ S →
        (t : ℝ) * (b : ℝ) ^ n / (n : ℝ) ^ k ≤ (S : ℝ) ∧
        ∃ r : ℕ, r < n ∧
          (t : ℝ) * (Nat.factorial n : ℝ) / (C * Real.log n) ^ n ≤ (D r : ℝ)) := by
  classical
  intro b hb
  obtain ⟨k, M, hg⟩ := RectGrowth.growth b (b + b * (b - 1) / 2) hb
  obtain ⟨N, hN⟩ := RectScale.scale b M hb
  have hb0 : 0 < b := by omega
  refine ⟨Real.exp 1 * (3 * b), by positivity, k, N, ?_⟩
  intro n hn hbn L t D S hL P hD hS
  obtain ⟨hn0, hMn, hlog, v, hv, hvs, hMv, hvl, hvu⟩ := hN n hn
  -- The same uniform estimate controls the large block and every occupied length.
  have main (q : ℕ) (hM : M ≤ q) (hq : 0 < q) (hd : b ∣ q) (hqn : q ≤ n) :
      1 ≤ L q ∧ (b : ℝ)^q / (q : ℝ)^k ≤ (L q : ℝ) := by
    obtain ⟨u, rfl⟩ := hd
    have hu : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at hq
    have hh := hL u hu hqn
    dsimp only at hh
    obtain ⟨h1, h2⟩ := hg _ hM hq
    have h3 := h2.trans ((div_le_div_of_nonneg_right
      (sub_le_sub (RectLoss.lower b u hb) le_rfl) (Nat.cast_nonneg _)).trans hh)
    exact ⟨by exact_mod_cast h1.trans h3, h3⟩
  constructor
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (main n hMn hn0 hbn le_rfl).2
      (Nat.cast_nonneg t)).trans (by exact_mod_cast hS)
  -- Use just one multiplicity vector at one degree. All the other summands are nonnegative.
  obtain ⟨r, hr, m, hms, hmc, hm⟩ := RectBlocks.blocks b n v hb hbn hv hvs
  have hmem : m ∈ P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hms, hmc⟩
  have hvol := RectVolume.volume n L m (3 * (b : ℝ) * Real.log n)
    (by positivity) hn0 hms (by
      intro i hi
      obtain ⟨hl, hu, hd⟩ : b * v ≤ i.val + 1 ∧ i.val + 1 ≤ b * (v + 1) ∧
          b ∣ (i.val + 1) := by
        have h := Nat.mul_le_mul_left b (Nat.le_succ v)
        rcases hm i hi with he | he <;> rw [he] <;>
          exact ⟨by omega, by omega, dvd_mul_right _ _⟩
      exact ⟨(main _ (hMv.trans hl) (by omega) hd i.isLt).1,
        hvl.trans (by exact_mod_cast hl), le_trans (by exact_mod_cast hu) hvu⟩)
  refine ⟨r, hr, le_trans ?_ (hD r hr)⟩
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun m : Fin n → Fin (n + 1) =>
    (Nat.factorial n : ℝ) * ∏ i : Fin n,
    (L (i.val + 1) : ℝ) ^ (m i).val /
      ((Nat.factorial (i.val + 1) : ℝ) ^ (m i).val * (Nat.factorial (m i).val : ℝ)))
    (fun _ _ => by positivity) hmem)
  rw [mul_assoc (Real.exp 1), div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg _)
