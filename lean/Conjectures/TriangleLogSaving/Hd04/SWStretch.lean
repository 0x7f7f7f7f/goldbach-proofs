import Conjectures.TriangleLogSaving.Hd04.SWPrimes

namespace HD04.SW

def Aligned (b d N : ℕ) : Prop :=
  (b*d)^16 ≤ 20^16*N ∧ 20^16*N ≤ ((b+1)*d)^16

def Adjust (R b d n L : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ (4*R)^2 →
    ∃ m : ℕ, m.Prime ∧ 4*R < m ∧ m*r ≤ L ∧ Aligned b d (m*r*n)

private theorem step_bound {b K d : ℕ} (hb : b ≤ K) (hk : 0 < K) :
    (1+1/(K:ℝ))*((b*d:ℕ):ℝ)^16 ≤ (((b+1)*d:ℕ):ℝ)^16 := by
  have hk' : 0 < (K:ℝ) := by positivity
  have hh : 1/(K:ℝ)*b ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hk', mul_one]
    exact_mod_cast hb
  have hl : (1+1/(K:ℝ))*b ≤ (b:ℝ)+1 := by linarith
  push_cast
  calc
    _ = ((1+1/(K:ℝ))*b*d) * ((b:ℝ)*d)^15 := by ring
    _ ≤ (((b:ℝ)+1)*d) * (((b:ℝ)+1)*d)^15 := mul_le_mul
      (mul_le_mul_of_nonneg_right hl (by positivity))
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith : (b:ℝ) ≤ b+1) (by positivity)) _)
      (by positivity) (by positivity)
    _ = _ := by ring

private theorem obtain_prime {K N b d W : ℕ} (hk : 0 < K) (hb : b ≤ K)
    (hW : 0 < W) (hz : N*W ≤ (b*d)^16)
    (hN : ∀ x : ℝ, N ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p:ℝ) ≤ (1+1/(K:ℝ))*x) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (b*d)^16 ≤ p*W ∧ p*W ≤ ((b+1)*d)^16 := by
  let x := ((b*d:ℕ):ℝ)^16/W
  have hw : 0 < (W:ℝ) := by positivity
  have hx : (N:ℝ) ≤ x := by
    unfold x
    rw [le_div_iff₀ hw]
    exact_mod_cast hz
  obtain ⟨p,hp,pl,pu⟩ := hN x hx
  refine ⟨p,hp,by exact_mod_cast hx.trans_lt pl,?_,?_⟩
  · have h := (div_lt_iff₀ hw).mp pl
    exact_mod_cast h.le
  · have h := mul_le_mul_of_nonneg_right pu hw.le
    unfold x at h
    rw [mul_assoc,div_mul_cancel₀ _ hw.ne'] at h
    exact_mod_cast h.trans (step_bound hb hk)

theorem adjust_exists {R : ℕ} (hr : 5 ≤ R) :
    ∃ A : ℕ, ∀ B : ℕ, ∃ L : ℕ, ∀ b d n : ℕ, 24*R ≤ b → b+1 ≤ 25*R →
      1 ≤ n → A*n ≤ d^16 → d^16 ≤ B*n → Adjust R b d n L := by
  have hR : 0 < R := by omega
  let K := 25*R
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨M,hM⟩ := prime_window (1/(K:ℝ)) (by positivity)
  let N := M+4*R
  let A := N*(20^16*(4*R)^2)
  refine ⟨A,fun B => ⟨K^16*B,fun b d n hb hu hn hl hh r hr' hr'' => ?_⟩⟩
  have hN (x : ℝ) (hx : N ≤ x) := hM x (le_trans
    (show (M:ℝ) ≤ N by exact_mod_cast (show M ≤ N by unfold N; omega)) hx)
  have hb' : 1 ≤ b := by omega
  let W := 20^16*r*n
  have hw : 0 < W := by unfold W; positivity
  have hz : N*W ≤ (b*d)^16 := by
    calc
      N*W = N*(20^16*r)*n := by unfold W; ac_rfl
      _ ≤ A*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr''))
      _ ≤ d^16 := hl
      _ ≤ (b*d)^16 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hb') _
  have hbk : b+1 ≤ K := hu
  obtain ⟨m,hm,hmN,ml,mu⟩ := obtain_prime hk (Nat.le_of_succ_le hbk) hw hz hN
  have hmR : 4*R < m := by unfold N at hmN; omega
  have eq : m*W = 20^16*(m*r*n) := by
    unfold W
    ac_rfl
  rw [eq] at ml mu
  refine ⟨m,hm,hmR,?_,ml,mu⟩
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 20^16*(m*r*n) := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ ((b+1)*d)^16 := mu
    _ = (b+1)^16*d^16 := mul_pow _ _ _
    _ ≤ K^16*(B*n) := Nat.mul_le_mul (Nat.pow_le_pow_left hbk 16) hh
    _ = K^16*B*n := (mul_assoc _ _ _).symm

end HD04.SW
