import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace RootPair

theorem poleSum (m:ℕ) (c:ℝ) (H:ℝ → ℝ → ℝ)
    (he : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 2*x → H x y = c*(m*(x+y)))
    (q h:ℝ) (hq:1 < q) (hh:0 < h) (hu:h < 1) :
    ENNReal.ofReal (q ^ (-(14:ℝ)*m) / h^2) ≤
      ∑' n : ℕ × ℕ, ENNReal.ofReal
        (q ^ ((c-h) * m * ((n.1 : ℝ) + n.2) - H n.1 n.2)) := by
  let k : ℕ := ⌈1/h⌉₊
  let R := Ico (2*k) (3*k) ×ˢ Ico (3*k) (4*k)
  have lo : 1/h ≤ (k:ℝ) := Nat.le_ceil _
  have hi : (k:ℝ) < 1/h + 1 := Nat.ceil_lt_add_one (by positivity)
  have kp : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) from lt_of_lt_of_le (by positivity) lo)
  have hk : h*(k:ℝ) ≤ 2 := by
    have u := mul_lt_mul_of_pos_left hi hh
    rw [mul_add,mul_one,mul_one_div_cancel hh.ne'] at u
    linarith
  have card : R.card = k^2 := by
    simp only [R,card_product,Nat.card_Ico,show 3*k-2*k=k by omega,show 4*k-3*k=k by omega,pow_two]
  refine le_trans ?_ (sum_le_tsum R)
  let b := q ^ (-(14:ℝ)*m)
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  calc
    ENNReal.ofReal (b / h^2) ≤ ENNReal.ofReal ((k:ℝ)^2 * b) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm,div_eq_mul_inv,← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by simpa only [one_div] using lo) _) hb.le
    _ = ∑ _ ∈ R, ENNReal.ofReal b := by
      rw [sum_const,card,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity)]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨h1,h2⟩ := mem_product.mp hn
      rw [mem_Ico] at h1 h2
      have hpos : 0 < (n.1:ℝ) := by exact_mod_cast (show 0 < n.1 by omega)
      have hle : (n.1:ℝ) ≤ n.2 := by exact_mod_cast (show n.1 ≤ n.2 by omega)
      have hub : (n.2:ℝ) ≤ 2*n.1 := by exact_mod_cast (show n.2 ≤ 2*n.1 by omega)
      have hsum : (n.1:ℝ)+n.2 ≤ 7*k := by exact_mod_cast (show n.1+n.2 ≤ 7*k by omega)
      have hcost : h*((n.1:ℝ)+n.2) ≤ 14 := by nlinarith [mul_le_mul_of_nonneg_left hsum hh.le]
      apply ENNReal.ofReal_le_ofReal
      refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
      rw [he _ _ hpos hle hub]
      nlinarith [mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α:=ℝ) m)]

theorem chamber {c:ℝ} {m:ℕ} {s x y:ℝ} (hs : 1 ≤ s)
    (h : 0 < c * m) (hx:0 ≤ x) (hy:0 ≤ y) :
    c*(m*(x+y)) ≤ c*m * (max x y + max x (y/s)) ∧
    ((0 ≤ x ∧ 0 ≤ y ∧ 0 < x+y ∧ c*m * (max x y + max x (y/s)) = c*(m*(x+y))) ↔
      0 < x ∧ x ≤ y ∧ y ≤ s*x) := by
  have sp : 0 < s := by linarith
  have a := le_max_right x y
  have b := le_max_left x (y/s)
  rw [← mul_assoc]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) h.le
  constructor
  · rintro ⟨_,_,hxy,he⟩
    have := mul_left_cancel₀ h.ne' he
    have u : y/s ≤ x := by linarith [le_max_right x (y/s)]
    have v : y ≤ s*x := by rw [mul_comm]; exact (div_le_iff₀ sp).mp u
    exact ⟨by by_contra! e; have := le_antisymm e hx; subst x; simp at v; linarith,
      by linarith [le_max_left x y],v⟩
  · rintro ⟨hpos,hl,hu⟩
    rw [max_eq_right hl,max_eq_left ((div_le_iff₀ sp).mpr (by rwa [mul_comm]))]
    exact ⟨hx,hy,by linarith,by ring⟩
