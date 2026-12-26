import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- SPDX-License-Identifier: Apache-2.0
   Scale estimates from the inventory proofs in A32, A33 and A39 through A48,
   adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- A32 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem l_lower : 1000000 ≤ s.l := s.large.trans s.J_le

theorem L_lower : 1000000 ≤ s.L := by
  have h : (1000000 : ℝ) ≤ s.l := by exact_mod_cast s.l_lower
  exact h.trans ((le_self_pow₀ (by linarith : (1:ℝ) ≤ s.l) (by decide : (32 : ℕ) ≠ 0)).trans s.l_le)

theorem G_lower : 1000000 ≤ s.G := by
  have h := s.L_lower
  have k : (1000000 : ℝ) ≤ s.G :=
    h.trans ((le_self_pow₀ (by linarith : 1 ≤ s.L) (by decide : (32 : ℕ) ≠ 0)).trans s.L_le)
  exact_mod_cast k

theorem M_lower : 1000000 ≤ s.M := by
  have h : (1000000 : ℝ) ≤ s.G := by exact_mod_cast s.G_lower
  have k : (1000000 : ℝ) ≤ s.M :=
    h.trans ((le_self_pow₀ (by linarith : (1:ℝ) ≤ s.G) (by decide : (64 : ℕ) ≠ 0)).trans s.G_le)
  exact_mod_cast k

theorem two_le_M : 2 ≤ s.M := le_trans (by decide) s.M_lower

theorem double_sq : s.M + s.M ≤ s.M^2 := by
  rw [← two_mul,sq]
  exact Nat.mul_le_mul_right _ s.two_le_M

theorem fork_bound {n a : ℕ} (h : n ≤ s.M) (ha : 1 ≤ a) : n*a+2 ≤ a*s.M^2 := by
  calc
    _ ≤ s.M*a+s.M*a := Nat.add_le_add (Nat.mul_le_mul_right _ h)
      (s.two_le_M.trans (Nat.le_mul_of_pos_right _ ha))
    _ = a*(s.M+s.M) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ s.double_sq

theorem menu_bound {n : ℕ} (h : n ≤ s.M) : n ≤ s.M^5 :=
  h.trans (le_self_pow₀ s.M_pos (by decide))

theorem pair_bound {n a b : ℕ} (h : n ≤ a+b) (ha : a ≤ s.M) (hb : b ≤ s.M) :
    n ≤ s.M^5 :=
  h.trans ((Nat.add_le_add ha hb).trans (s.double_sq.trans
    (Nat.pow_le_pow_right s.M_pos (by decide))))

theorem small_union {n : ℕ} (h : n ≤ s.M) : n*s.M^5 ≤ s.T := by
  have j : 6 ≤ s.J := le_trans (by decide) s.large
  exact (Nat.mul_le_mul_right _ h).trans (by
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right s.M_pos j)

theorem extra_trade {n a : ℕ} (h : n ≤ a*1) (ha : a ≤ s.M) :
    n + 1 ≤ s.M^2 := by
  rw [mul_one] at h
  exact (Nat.add_le_add (h.trans ha) s.M_pos).trans s.double_sq
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A33 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem l_one : (1 : ℝ) ≤ s.l := by
  exact_mod_cast (le_trans (by decide : 1 ≤ 1000000) s.l_lower)

theorem l_L : (s.l : ℝ) ≤ s.L :=
  (le_self_pow₀ s.l_one (by decide)).trans s.l_le

theorem L_G : s.L ≤ s.G :=
  (le_self_pow₀ (s.l_one.trans s.l_L) (by decide)).trans s.L_le

theorem G_two : (2 : ℝ) ≤ s.G := by
  exact_mod_cast (le_trans (by decide : 2 ≤ 1000000) s.G_lower)

theorem G_one : (1 : ℝ) ≤ s.G := le_trans (by norm_num) s.G_two

theorem G_M : (s.G : ℝ) ≤ s.M :=
  (le_self_pow₀ s.G_one (by decide)).trans s.G_le

theorem L_M : s.L ≤ s.M := s.L_G.trans s.G_M

theorem l_M : (s.l : ℝ) ≤ s.M := s.l_L.trans s.L_M

theorem M_big : (1000000 : ℝ) ≤ s.M := by exact_mod_cast s.M_lower

theorem M_one : (1 : ℝ) ≤ s.M := s.l_one.trans s.l_M

theorem M_real : (0 : ℝ) < s.M := zero_lt_one.trans_le s.M_one

theorem G_real : (0 : ℝ) < s.G := zero_lt_one.trans_le s.G_one

theorem M_pow_T {i : ℕ} (hi : i ≤ 1000000) : (s.M : ℝ)^i ≤ s.T := by
  rw [T, Nat.cast_pow]
  exact pow_le_pow_right₀ s.M_one (hi.trans s.large)

theorem M_T : (s.M : ℝ) ≤ s.T := by simpa using s.M_pow_T (by decide : 1 ≤ 1000000)

theorem small_pow {i j : ℕ} (h : i ≤ j) : (s.M : ℝ)^i ≤ (s.M : ℝ)^j :=
  pow_le_pow_right₀ s.M_one h

theorem mul_small_pow {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) :
    c * (s.M : ℝ)^i ≤ (s.M : ℝ)^j := by
  exact (mul_le_mul_of_nonneg_right (hc.trans s.M_big) (by positivity)).trans
    (by rw [mul_comm,← pow_succ]; exact s.small_pow h)

theorem inv_M : (s.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ s.M_one

theorem disc_le : s.disc ≤ 1 := inv_le_one_of_one_le₀ s.l_one

theorem disc_nn : 0 ≤ s.disc := by unfold disc; positivity

theorem count_bulk {n z : ℝ} (hv : z ≤ n * (s.M : ℝ)^2) (hc : n ≤ 2 * s.T)
    (hn : 0 ≤ n) : z + n / s.M ≤ (s.T : ℝ)^2 := by
  have h : n / (s.M : ℝ) ≤ n := div_le_self hn s.M_one
  have a : (1:ℝ) ≤ (s.M : ℝ)^2 := one_le_pow₀ s.M_one
  have b : 4 * (s.M : ℝ)^2 ≤ s.T :=
    (s.mul_small_pow (by decide : 2 < 3) (by norm_num : (4:ℝ) ≤ 1000000)).trans
      (s.M_pow_T (by decide))
  calc
    _ ≤ (2 * s.T) * (s.M : ℝ)^2 + 2 * s.T := add_le_add
      (hv.trans (mul_le_mul_of_nonneg_right hc (by positivity))) (h.trans hc)
    _ ≤ (s.T : ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) s.T),
        mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) s.T)]

theorem absorb_error {n v : ℝ} (hn : (s.T : ℝ) ≤ n) (hv : 0 ≤ v) :
    (v + n/s.M) / (s.G : ℝ)^2 + (s.M : ℝ)^32 ≤ n * (s.M : ℝ)⁻¹ + v/s.G := by
  have mp := s.M_real
  have gp := s.G_real
  have m : 2 * (s.M : ℝ)^32 ≤ n / s.M := by
    apply (le_div_iff₀ mp).mpr
    rw [mul_assoc,← pow_succ]
    exact (s.mul_small_pow (by decide : 33 < 34) (by norm_num : (2:ℝ) ≤ 1000000)).trans
      ((s.M_pow_T (by decide)).trans hn)
  have v1 := div_le_div_of_nonneg_left hv gp (le_self_pow₀ s.G_one (by decide : (2:ℕ) ≠ 0))
  have n1 : n / (s.M:ℝ) / (s.G:ℝ)^2 ≤ n / (s.M:ℝ) / 2 :=
    div_le_div_of_nonneg_left (le_trans (by positivity) m) (by norm_num)
      (s.G_two.trans (le_self_pow₀ s.G_one (by decide)))
  rw [add_div,← div_eq_mul_inv]
  linarith only [m,v1,n1]
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A39 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem J_big : 1000000 ≤ s.J := le_trans (by norm_num) s.large

theorem M_le_T : s.M ≤ s.T := Nat.le_self_pow (by have := s.J_big; omega) _

theorem T_le_F : s.T ≤ s.F := Nat.le_self_pow (by have := s.J_big; omega) _

theorem F_le_R : s.F ≤ s.R := Nat.le_self_pow (by have := s.J_big; omega) _

theorem T_big : (1000000 : ℝ) ≤ s.T := s.M_big.trans s.M_T

theorem T_one : (1 : ℝ) ≤ s.T := le_trans (by norm_num) s.T_big

theorem T_pos : (0 : ℝ) < s.T := zero_lt_one.trans_le s.T_one

theorem T_pow_pos (k : ℕ) : (0 : ℝ) < (s.T : ℝ)^k := pow_pos s.T_pos k

theorem T_pow_one (k : ℕ) : (1 : ℝ) ≤ (s.T : ℝ)^k := one_le_pow₀ s.T_one

theorem T_le_pow {k : ℕ} (hk : k ≠ 0) : (s.T : ℝ) ≤ (s.T : ℝ)^k := le_self_pow₀ s.T_one hk

theorem M_pow_one (k : ℕ) : (1 : ℝ) ≤ (s.M : ℝ)^k := one_le_pow₀ s.M_one

theorem F_real : (s.T : ℝ) ≤ s.F := by exact_mod_cast s.T_le_F

theorem R_real : (s.F : ℝ) ≤ s.R := by exact_mod_cast s.F_le_R

theorem F_pos : (0 : ℝ) < s.F := s.T_pos.trans_le s.F_real

theorem R_one : (1 : ℝ) ≤ s.R := s.T_one.trans (s.F_real.trans s.R_real)

theorem T_pow_le_F {k : ℕ} (hk : k ≤ 1000000) : (s.T : ℝ)^k ≤ s.F := by
  rw [F, Nat.cast_pow]
  exact pow_le_pow_right₀ s.T_one (hk.trans s.J_big)

theorem T_pow_le_H {k : ℕ} (hk : k ≤ 1000000) : (s.T : ℝ)^k ≤ s.H := by
  rw [H_eq]
  exact (s.T_pow_le_F hk).trans (s.R_real.trans (le_self_pow₀ s.R_one (by have := s.J_big; omega)))

theorem RT_le_H : 2 * ((s.R : ℝ)^100 * (s.T : ℝ)^300) ≤ s.H := by
  have tr : (s.T : ℝ) ≤ s.R := s.F_real.trans s.R_real
  have r2 : (2 : ℝ) ≤ s.R := le_trans (by norm_num) (s.T_big.trans tr)
  have a : (s.R : ℝ)^100 * (s.T : ℝ)^300 ≤ (s.R : ℝ)^400 := by
    rw [show (400 : ℕ) = 100 + 300 by norm_num, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) tr _) (by positivity)
  have b : 2 * (s.R : ℝ)^400 ≤ (s.R : ℝ)^401 := by
    rw [pow_succ]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) s.R) 400]
  rw [H_eq]
  have c : (s.R : ℝ)^401 ≤ (s.R : ℝ)^s.J := pow_le_pow_right₀ s.R_one (by have := s.J_big; omega)
  linarith

theorem dust_nn : 0 ≤ s.dust := inv_nonneg.mpr s.H_pos.le

theorem dust_le_T {k : ℕ} (hk : k ≤ 1000000) : s.dust ≤ 1 / (s.T : ℝ)^k := by
  unfold dust; rw [one_div]; exact inv_anti₀ (s.T_pow_pos k) (s.T_pow_le_H hk)

theorem inv_T_le_one (k : ℕ) : 1 / (s.T : ℝ)^k ≤ 1 := by
  rw [div_le_one (s.T_pow_pos k)]; exact s.T_pow_one k

theorem dust_le_one : s.dust ≤ 1 := by simpa using s.dust_le_T (k := 0) (by norm_num)

theorem M4_add_one : (s.M : ℝ)^4 + 1 ≤ (s.M : ℝ)^5 := by
  have a := s.mul_small_pow (i := 4) (j := 5) (by norm_num) (c := 2) (by norm_num)
  have b := s.M_pow_one 4
  linarith

theorem M_add_two : (s.M : ℝ) + 2 ≤ (s.M : ℝ)^5 := by
  have a := s.mul_small_pow (i := 1) (j := 5) (by norm_num) (c := 3) (by norm_num)
  rw [pow_one] at a
  linarith [s.M_one]

theorem G_T_small : (s.G : ℝ) * (1 / (s.T : ℝ)^500) * 2 ≤ 1 / (s.T : ℝ)^400 := by
  have g : (s.G : ℝ) ≤ s.T := s.G_M.trans s.M_T
  have b : 2 * (s.T : ℝ) ≤ (s.T : ℝ)^2 := by nlinarith [s.T_big]
  have c : (s.T : ℝ)^2 ≤ (s.T : ℝ)^100 := pow_le_pow_right₀ s.T_one (by norm_num)
  have a : 2 * (s.G : ℝ) ≤ (s.T : ℝ)^100 := by linarith
  rw [show (s.G : ℝ) * (1 / (s.T : ℝ)^500) * 2 = (2 * s.G) / (s.T : ℝ)^500 by ring,
    div_le_div_iff₀ (s.T_pow_pos _) (s.T_pow_pos _)]
  calc 2 * (s.G : ℝ) * (s.T : ℝ)^400 ≤ (s.T : ℝ)^100 * (s.T : ℝ)^400 :=
        mul_le_mul_of_nonneg_right a (s.T_pow_pos _).le
    _ = 1 * (s.T : ℝ)^500 := by ring

theorem G_vol_small {v : ℝ} (hv : 0 ≤ v) :
    (s.G : ℝ) * (v / (s.G : ℝ)^64) ≤ v / (s.G : ℝ)^60 := by
  have hG := s.G_real
  have e : (s.G : ℝ) * (v / (s.G : ℝ)^64) = v / (s.G : ℝ)^63 := by
    rw [show (64 : ℕ) = 63 + 1 by norm_num, pow_succ]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left hv (pow_pos hG _) (pow_le_pow_right₀ s.G_one (by norm_num))
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A40 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem F_one : (1 : ℝ) ≤ s.F := s.T_one.trans s.F_real

theorem F_four : (4 : ℝ) ≤ s.F := le_trans (by norm_num) (s.T_big.trans s.F_real)

theorem M5_le_T300 : (s.M : ℝ)^5 ≤ (s.T : ℝ)^300 :=
  (s.M_pow_T (by norm_num)).trans (s.T_le_pow (by norm_num))

theorem two_M5_le_T300 : 2 * (s.M : ℝ)^5 ≤ (s.T : ℝ)^300 := by
  have a : (s.M : ℝ)^5 ≤ s.T := s.M_pow_T (by norm_num)
  have b : 2 * (s.T : ℝ) ≤ (s.T : ℝ)^2 := by nlinarith [s.T_big]
  have c : (s.T : ℝ)^2 ≤ (s.T : ℝ)^300 := pow_le_pow_right₀ s.T_one (by norm_num)
  linarith

theorem two_T20_lt_F : 2 * (s.T : ℝ)^20 < s.F := by
  have k : (s.T : ℝ)^21 ≤ s.F := s.T_pow_le_F (by norm_num)
  have p := s.T_pow_pos 20
  have k2 : 2 * (s.T : ℝ)^20 < (s.T : ℝ)^21 := by
    rw [pow_succ]; nlinarith [s.T_big]
  linarith

theorem div_F3_le {d : ℝ} (hd : 0 ≤ d) : d / (s.F : ℝ)^3 ≤ d / 4 := by
  refine div_le_div_of_nonneg_left hd (by norm_num) ?_
  have := s.F_four
  have h1 : (s.F : ℝ) ≤ (s.F : ℝ)^3 := le_self_pow₀ s.F_one (by norm_num)
  linarith

theorem nat_mul_div_F3 {n : ℕ} (hn : n ≤ s.F^2) {d : ℝ} (hd : 0 ≤ d) :
    (n : ℝ) * d / (s.F : ℝ)^3 ≤ d / 4 := by
  have hn' : (n : ℝ) ≤ (s.F : ℝ)^2 := by exact_mod_cast hn
  rw [div_le_div_iff₀ (pow_pos s.F_pos 3) (by norm_num)]
  calc (n : ℝ) * d * 4 ≤ (s.F : ℝ)^2 * d * 4 := by
        have := mul_le_mul_of_nonneg_right hn' hd
        linarith
    _ ≤ (s.F : ℝ)^2 * d * s.F :=
        mul_le_mul_of_nonneg_left s.F_four (mul_nonneg (by positivity) hd)
    _ = d * (s.F : ℝ)^3 := by ring

theorem F2_mul_div_F3 {d : ℝ} (hd : 0 ≤ d) :
    ((s.F^2 : ℕ) : ℝ) * d / (s.F : ℝ)^3 ≤ d := by
  rw [div_le_iff₀ (pow_pos s.F_pos 3), Nat.cast_pow]
  calc (s.F : ℝ)^2 * d ≤ (s.F : ℝ)^2 * d * s.F :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) hd) s.F_one
    _ = d * (s.F : ℝ)^3 := by ring

theorem F2_div_F : ((s.F^2 : ℕ) : ℝ) / (s.F : ℝ) = s.F := by
  rw [Nat.cast_pow, pow_two, mul_div_assoc, div_self s.F_pos.ne', mul_one]

theorem card_M12_le {c : ℕ} (hc : c ≤ s.T^10) : (c : ℝ) * (s.M : ℝ)^12 ≤ (s.T : ℝ)^20 := by
  have a : (c : ℝ) ≤ (s.T : ℝ)^10 := by exact_mod_cast hc
  have b : (s.M : ℝ)^12 ≤ s.T := s.M_pow_T (by norm_num)
  have c1 : (s.T : ℝ)^11 ≤ (s.T : ℝ)^20 := pow_le_pow_right₀ s.T_one (by norm_num)
  calc (c : ℝ) * (s.M : ℝ)^12 ≤ (s.T : ℝ)^10 * s.T :=
        mul_le_mul a b (by positivity) (by positivity)
    _ = (s.T : ℝ)^11 := by ring
    _ ≤ _ := c1

theorem M_bound12 {n : ℕ} (hn : n ≤ s.M^5) {a : ℝ} (ha : a ≤ (n : ℝ) * (s.M : ℝ)^5) :
    (s.M : ℝ) * a ≤ (s.M : ℝ)^12 := by
  have m := s.M_one
  have hn' : (n : ℝ) ≤ (s.M : ℝ)^5 := by exact_mod_cast hn
  calc (s.M : ℝ) * a ≤ (s.M : ℝ) * ((s.M : ℝ)^5 * (s.M : ℝ)^5) := by
        refine mul_le_mul_of_nonneg_left (ha.trans ?_) (by linarith)
        exact mul_le_mul_of_nonneg_right hn' (by positivity)
    _ = (s.M : ℝ)^11 := by ring
    _ ≤ (s.M : ℝ)^12 := pow_le_pow_right₀ m (by norm_num)
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A41 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem two_le_M5 : (2 : ℝ) ≤ (s.M : ℝ)^5 :=
  le_trans (by norm_num) (s.M_big.trans (le_self_pow₀ s.M_one (by norm_num)))

theorem M_add_M_le_M5 : s.M + s.M ≤ s.M^5 := by
  have h2 : 2 ≤ s.M^4 := le_trans s.two_le_M (Nat.le_self_pow (by norm_num) _)
  calc s.M + s.M = s.M * 2 := by ring
    _ ≤ s.M * s.M^4 := Nat.mul_le_mul_left _ h2
    _ = s.M^5 := by ring

theorem M2_add_le_M3 {j : ℕ} (hj : j ≤ s.M) : s.M^2 + j * s.M ≤ s.M^3 := by
  have a := Nat.mul_le_mul_right s.M hj
  have b := Nat.mul_le_mul_right (s.M^2) s.two_le_M
  calc s.M^2 + j * s.M ≤ s.M^2 + s.M * s.M := by omega
    _ = 2 * s.M^2 := by ring
    _ ≤ s.M * s.M^2 := b
    _ = s.M^3 := by ring
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A42 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem T_pow_mono {i j : ℕ} (h : i ≤ j) : (s.T : ℝ)^i ≤ (s.T : ℝ)^j :=
  pow_le_pow_right₀ s.T_one h

theorem R30_T200 : (s.R : ℝ)^30 + (s.T : ℝ)^200 ≤ (s.R : ℝ)^100 := by
  have a : (s.T : ℝ)^200 ≤ s.R := (s.T_pow_le_F (by norm_num)).trans s.R_real
  have b : (s.R : ℝ) ≤ (s.R : ℝ)^30 := le_self_pow₀ s.R_one (by norm_num)
  have r2 : (2 : ℝ) ≤ s.R := le_trans (by norm_num) (s.T_big.trans (s.F_real.trans s.R_real))
  have p := pow_nonneg (le_trans zero_le_two r2) 30
  have c : 2 * (s.R : ℝ)^30 ≤ (s.R : ℝ)^31 := by rw [pow_succ]; nlinarith
  have d : (s.R : ℝ)^31 ≤ (s.R : ℝ)^100 := pow_le_pow_right₀ s.R_one (by norm_num)
  linarith

theorem T170_M5 : (s.T : ℝ)^170 * (s.M : ℝ)^5 ≤ (s.T : ℝ)^180 := by
  have a : (s.M : ℝ)^5 ≤ (s.T : ℝ)^10 := (s.M_pow_T (by norm_num)).trans (s.T_le_pow (by norm_num))
  calc (s.T : ℝ)^170 * (s.M : ℝ)^5 ≤ (s.T : ℝ)^170 * (s.T : ℝ)^10 :=
        mul_le_mul_of_nonneg_left a (by positivity)
    _ = (s.T : ℝ)^180 := by ring

theorem M5_le_T_nat : s.M^5 ≤ s.T := by
  unfold Scale.T; exact Nat.pow_le_pow_right s.M_pos (by have := s.J_big; omega)

theorem T_pos_nat : 0 < s.T := by
  unfold Scale.T; exact pow_pos s.M_pos _

theorem card_M5_nat {c : ℕ} (h : c ≤ s.T^150) : c * s.M^5 ≤ s.T^170 := by
  calc c * s.M^5 ≤ s.T^150 * s.T := Nat.mul_le_mul h s.M5_le_T_nat
    _ = s.T^151 := by ring
    _ ≤ s.T^170 := Nat.pow_le_pow_right s.T_pos_nat (by norm_num)

set_option maxRecDepth 4096 in
theorem T150_div_F : (s.T : ℝ)^150 * (s.F : ℝ)⁻¹ ≤ 1 / (s.T : ℝ)^400 := by
  have a : (s.T : ℝ)^550 ≤ s.F := s.T_pow_le_F (by norm_num)
  rw [← div_eq_mul_inv, div_le_div_iff₀ s.F_pos (s.T_pow_pos _)]
  calc (s.T : ℝ)^150 * (s.T : ℝ)^400 = (s.T : ℝ)^550 := (pow_add _ 150 400).symm
    _ ≤ s.F := a
    _ = 1 * s.F := (one_mul _).symm
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A43 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem F_le_H : (s.F : ℝ) ≤ s.H :=
  s.R_real.trans (by rw [H_eq]; exact le_self_pow₀ s.R_one (by have := s.J_big; omega))

theorem dust_le_inv_F : s.dust ≤ (s.F : ℝ)⁻¹ := inv_anti₀ s.F_pos s.F_le_H

theorem M_add_one_le_T : (s.M : ℝ) + 1 ≤ s.T := by
  have m := s.M_big
  have a : 2 * (s.M : ℝ) ≤ (s.M : ℝ)^2 := by nlinarith
  have b : (s.M : ℝ)^2 ≤ s.T := s.M_pow_T (by norm_num)
  linarith

set_option maxRecDepth 4096 in
theorem inv_F_le_T400 : (s.F : ℝ)⁻¹ ≤ 1 / (s.T : ℝ)^400 := by
  rw [one_div]; exact inv_anti₀ (s.T_pow_pos _) (s.T_pow_le_F (by norm_num))

theorem G_mul_le_M4 {p a : ℝ} (p0 : 0 ≤ p) (h : a ≤ ((s.M : ℝ) + 3) * p) :
    (s.G : ℝ) * a ≤ p * (s.M : ℝ)^4 := by
  have G0 : (0 : ℝ) ≤ s.G := Nat.cast_nonneg _
  have m := s.M_big
  have a0 : 2 * (s.M : ℝ) ≤ (s.M : ℝ)^2 := by nlinarith
  have a1' : (s.M : ℝ)^2 ≤ (s.M : ℝ)^3 := pow_le_pow_right₀ s.M_one (by norm_num)
  have a1 : (s.M : ℝ) + 3 ≤ (s.M : ℝ)^3 := by linarith
  have k : (s.M : ℝ) * ((s.M : ℝ) + 3) ≤ (s.M : ℝ)^4 := by
    calc (s.M : ℝ) * ((s.M : ℝ) + 3) ≤ (s.M : ℝ) * (s.M : ℝ)^3 :=
          mul_le_mul_of_nonneg_left a1 (by linarith)
      _ = (s.M : ℝ)^4 := by ring
  calc (s.G : ℝ) * a ≤ (s.G : ℝ) * (((s.M : ℝ) + 3) * p) := mul_le_mul_of_nonneg_left h G0
    _ ≤ (s.M : ℝ) * (((s.M : ℝ) + 3) * p) :=
        mul_le_mul_of_nonneg_right s.G_M (mul_nonneg (by linarith) p0)
    _ = ((s.M : ℝ) * ((s.M : ℝ) + 3)) * p := by ring
    _ ≤ (s.M : ℝ)^4 * p := mul_le_mul_of_nonneg_right k p0
    _ = p * (s.M : ℝ)^4 := by ring

set_option maxRecDepth 4096 in
theorem fee_small {v a : ℝ} (hv : 0 ≤ v) (ha : a ≤ 1 / (s.T : ℝ)^500) :
    a + (s.G : ℝ) * s.fee v ≤ v / (s.G : ℝ)^60 + 1 / (s.T : ℝ)^400 := by
  have g1 := s.G_one
  have d := s.dust_le_T (k := 500) (by norm_num)
  have t0 : 0 ≤ 1 / (s.T : ℝ)^500 := by have := s.T_pow_pos 500; positivity
  have k1 := s.G_T_small
  have k2 := s.G_vol_small hv
  have k3 : (s.G : ℝ) * s.dust ≤ (s.G : ℝ) * (1 / (s.T : ℝ)^500) :=
    mul_le_mul_of_nonneg_left d (by linarith)
  have k4 : 1 / (s.T : ℝ)^500 ≤ (s.G : ℝ) * (1 / (s.T : ℝ)^500) := le_mul_of_one_le_left t0 g1
  unfold Scale.fee
  rw [mul_add]
  linarith

theorem uM2_le_uT (u : ℕ) : (u : ℝ) * (s.M : ℝ)^2 ≤ u * s.T :=
  mul_le_mul_of_nonneg_left (s.M_pow_T (by norm_num)) (Nat.cast_nonneg _)

theorem two_u_add (u : ℕ) : 2 * (u : ℝ) + u * (s.M : ℝ)^2 ≤ u * s.T := by
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have m := s.M_big
  have m2 : (2 : ℝ) ≤ (s.M : ℝ)^2 := by nlinarith
  have m3 : 2 * (s.M : ℝ)^2 ≤ s.T := by
    have a : 2 * (s.M : ℝ)^2 ≤ (s.M : ℝ)^3 := by rw [pow_succ]; nlinarith
    exact a.trans (s.M_pow_T (by norm_num))
  have a := mul_le_mul_of_nonneg_left m2 u0
  have b := mul_le_mul_of_nonneg_left m3 u0
  nlinarith

theorem two_uM2 (u : ℕ) : 2 * ((u : ℝ) * (s.M : ℝ)^2) ≤ u * s.T := by
  have := s.two_u_add u
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have m := s.M_big
  have m2 : (2 : ℝ) ≤ (s.M : ℝ)^2 := by nlinarith
  have a := mul_le_mul_of_nonneg_left m2 u0
  have m3 : 2 * (s.M : ℝ)^2 ≤ s.T := by
    have a : 2 * (s.M : ℝ)^2 ≤ (s.M : ℝ)^3 := by rw [pow_succ]; nlinarith
    exact a.trans (s.M_pow_T (by norm_num))
  have b := mul_le_mul_of_nonneg_left m3 u0
  linarith

theorem uM7 (u : ℕ) : (u : ℝ) * (s.M : ℝ)^2 * (s.M : ℝ)^5 ≤ u * s.T := by
  have a : (s.M : ℝ)^7 ≤ s.T := s.M_pow_T (by norm_num)
  calc (u : ℝ) * (s.M : ℝ)^2 * (s.M : ℝ)^5 = (u : ℝ) * (s.M : ℝ)^7 := by ring
    _ ≤ (u : ℝ) * (s.T : ℝ) := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)

theorem uM2M5 (u : ℕ) : (u : ℝ) * (s.M : ℝ)^2 * (s.M : ℝ)^5 ≤ u * s.T := s.uM7 u

theorem copies_size {m u a : ℕ} (hm : m ≤ 2*u+2) (ha : a ≤ s.M) (hu : 1 ≤ u) :
    (m : ℝ) * a ≤ u * (s.M : ℝ)^2 := by
  have hs : (a : ℝ) ≤ s.M := by exact_mod_cast ha
  have hm' : (m : ℝ) ≤ 2*u+2 := by exact_mod_cast hm
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have m4 : (4 : ℝ) ≤ s.M := le_trans (by norm_num) s.M_big
  have k1 : (m : ℝ) * a ≤ (2*u+2) * s.M :=
    mul_le_mul hm' hs (Nat.cast_nonneg _) (by linarith)
  have uM : 0 ≤ (u : ℝ) * s.M := by positivity
  have a1 : (u : ℝ) * s.M * 4 ≤ u * s.M * s.M := mul_le_mul_of_nonneg_left m4 uM
  have a2 : (2*(u : ℝ)+2) * s.M ≤ u * s.M * 4 := by nlinarith
  have e : (u : ℝ) * (s.M : ℝ)^2 = u * s.M * s.M := by ring
  linarith
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A44 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem R100_le_H : (s.R : ℝ)^100 ≤ s.H := by
  rw [H_eq]; exact pow_le_pow_right₀ s.R_one (by have := s.J_big; omega)

theorem two_T5_le_F : 2 * (s.T : ℝ)^5 ≤ s.F := by
  have a : (s.T : ℝ)^6 ≤ s.F := s.T_pow_le_F (by norm_num)
  have p := s.T_pow_pos 5
  have b : 2 * (s.T : ℝ)^5 ≤ (s.T : ℝ)^6 := by rw [pow_succ]; nlinarith [s.T_big]
  linarith

theorem cost_kit {n u : ℕ} {d : ℝ} (hn : n ≤ s.T^4) (room : (u : ℝ) * (s.F : ℝ)^5 ≤ d) :
    (n : ℝ) * ((u : ℝ) * s.T) ≤ d / (s.F : ℝ)^3 / 2 := by
  have hn' : (n : ℝ) ≤ (s.T : ℝ)^4 := by exact_mod_cast hn
  have U0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hF := s.F_pos
  have k := s.two_T5_le_F
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (pow_pos hF 3)]
  have T0 : (0 : ℝ) ≤ s.T := s.T_pos.le
  calc (n : ℝ) * ((u : ℝ) * s.T) * 2 * (s.F : ℝ)^3
        ≤ (s.T : ℝ)^4 * ((u : ℝ) * s.T) * 2 * (s.F : ℝ)^3 := by
          have := mul_le_mul_of_nonneg_right hn' (mul_nonneg U0 T0)
          have F3 : (0 : ℝ) ≤ 2 * (s.F : ℝ)^3 := by positivity
          nlinarith
    _ = (u : ℝ) * (2 * (s.T : ℝ)^5) * (s.F : ℝ)^3 := by ring
    _ ≤ (u : ℝ) * s.F * (s.F : ℝ)^3 := by
          have := mul_le_mul_of_nonneg_left k U0
          exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = (u : ℝ) * (s.F : ℝ)^4 := by ring
    _ ≤ (u : ℝ) * (s.F : ℝ)^5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.F_one (by norm_num)) U0
    _ ≤ d := room

theorem F3_div {d : ℝ} (hd : 0 ≤ d) : d / (s.F : ℝ)^3 ≤ d / 8 := by
  refine div_le_div_of_nonneg_left hd (by norm_num) ?_
  have := s.F_four
  have h1 : (s.F : ℝ) ≤ (s.F : ℝ)^3 := le_self_pow₀ s.F_one (by norm_num)
  have h2 : (8 : ℝ) ≤ s.F := le_trans (by norm_num) (s.T_big.trans s.F_real)
  linarith
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A45 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem F_pos_nat : 0 < s.F := by unfold Scale.F; exact pow_pos s.T_pos_nat _

theorem R_pos_nat : 0 < s.R := by unfold Scale.R; exact pow_pos s.F_pos_nat _

theorem F_le_R_nat : s.F ≤ s.R := by
  unfold Scale.R; exact Nat.le_self_pow (by have := s.J_big; omega) _

theorem u_two_le {u : ℕ} {d : ℝ} (room : (u : ℝ) * (s.F : ℝ)^5 ≤ d) : 2 * (u : ℝ) ≤ d := by
  have U0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have f : (2 : ℝ) ≤ (s.F : ℝ)^5 :=
    le_trans (by norm_num) (s.F_four.trans (le_self_pow₀ s.F_one (by norm_num)))
  have := mul_le_mul_of_nonneg_left f U0
  linarith

theorem T300_le_F5_nat : s.T^300 ≤ s.F^5 := by
  have a : s.T^300 ≤ s.F := by
    unfold Scale.F; exact Nat.pow_le_pow_right s.T_pos_nat (by have := s.J_big; omega)
  exact a.trans (Nat.le_self_pow (by norm_num) _)

theorem F5R5_nat : s.F^5 * s.R^5 ≤ s.R^20 := by
  have a : s.F^5 ≤ s.R^5 := Nat.pow_le_pow_left s.F_le_R_nat _
  calc s.F^5 * s.R^5 ≤ s.R^5 * s.R^5 := Nat.mul_le_mul_right _ a
    _ = s.R^10 := by ring
    _ ≤ s.R^20 := Nat.pow_le_pow_right s.R_pos_nat (by norm_num)

theorem M3_le_T10_nat : s.M^3 ≤ s.T^10 := by
  have a : s.M^3 ≤ s.T := by
    unfold Scale.T; exact Nat.pow_le_pow_right s.M_pos (by have := s.J_big; omega)
  exact a.trans (Nat.le_self_pow (by norm_num) _)

theorem two_F_le_F5 : 2 * (s.F : ℝ) ≤ (s.F : ℝ)^5 := by
  have f4 : (s.F : ℝ) ≤ (s.F : ℝ)^4 := le_self_pow₀ s.F_one (by norm_num)
  have := s.F_four
  rw [pow_succ]; nlinarith

theorem T300_le_F5 : (s.T : ℝ)^300 ≤ (s.F : ℝ)^5 :=
  (s.T_pow_le_F (by norm_num)).trans (le_self_pow₀ s.F_one (by norm_num))

theorem F5_room : (s.F : ℝ)^5 / 4 + 0 + (s.T : ℝ)^300 ≤ (s.F : ℝ)^5 := by
  have a : (s.T : ℝ)^300 ≤ s.F := s.T_pow_le_F (by norm_num)
  have b := s.two_F_le_F5
  have c := s.F_pos
  linarith

theorem R20_F5 : (s.R : ℝ)^20 + (s.F : ℝ)^5 / 4 ≤ (s.R : ℝ)^30 := by
  have fr : (s.F : ℝ)^5 ≤ (s.R : ℝ)^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) s.R_real _
  have r5 : (s.R : ℝ)^5 ≤ (s.R : ℝ)^20 := pow_le_pow_right₀ s.R_one (by norm_num)
  have r2 : (2 : ℝ) ≤ s.R := le_trans (by norm_num) (s.T_big.trans (s.F_real.trans s.R_real))
  have p := pow_nonneg (le_trans zero_le_two r2) 20
  have c : 2 * (s.R : ℝ)^20 ≤ (s.R : ℝ)^21 := by rw [pow_succ]; nlinarith
  have d : (s.R : ℝ)^21 ≤ (s.R : ℝ)^30 := pow_le_pow_right₀ s.R_one (by norm_num)
  have f0 : (0 : ℝ) ≤ (s.F : ℝ)^5 := by have := s.F_pos; positivity
  linarith

theorem T300_le_F5_div_F3 : 0 + (s.T : ℝ)^300 ≤ (s.F : ℝ)^5 / (s.F : ℝ)^3 := by
  have hF := s.F_pos
  have e : (s.F : ℝ)^5 / (s.F : ℝ)^3 = (s.F : ℝ)^2 := by
    rw [div_eq_iff (pow_pos hF 3).ne']; ring
  rw [e, zero_add]
  exact (s.T_pow_le_F (by norm_num)).trans (le_self_pow₀ s.F_one (by norm_num))
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A46 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem two_M_le_T_nat : 2 * s.M ≤ s.T := by
  have a : s.M^2 ≤ s.T := by
    unfold Scale.T; exact Nat.pow_le_pow_right s.M_pos (by have := s.J_big; omega)
  have b : 2 * s.M ≤ s.M^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ s.two_le_M
  omega

theorem three_T2_le_T3_nat : 3 * s.T^2 ≤ s.T^3 := by
  have t3 : 3 ≤ s.T := le_trans (by have := s.two_le_M; omega) s.two_M_le_T_nat
  calc 3 * s.T^2 ≤ s.T * s.T^2 := Nat.mul_le_mul_right _ t3
    _ = s.T^3 := by ring

theorem size_T500 {n : ℕ} (h : n ≤ s.T^40) :
    (n : ℝ) * (1 / (s.T : ℝ)^500) ≤ 1 / (s.T : ℝ)^400 := by
  have a : (n : ℝ) ≤ (s.T : ℝ)^100 :=
    (by exact_mod_cast h : (n : ℝ) ≤ (s.T : ℝ)^40).trans (s.T_pow_mono (by norm_num))
  rw [mul_one_div, div_le_div_iff₀ (s.T_pow_pos _) (s.T_pow_pos _), one_mul]
  calc (n : ℝ) * (s.T : ℝ)^400 ≤ (s.T : ℝ)^100 * (s.T : ℝ)^400 :=
        mul_le_mul_of_nonneg_right a (s.T_pow_pos _).le
    _ = (s.T : ℝ)^500 := (pow_add _ 100 400).symm
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A47 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

set_option maxRecDepth 4096 in
theorem T500_le_T400 : 1 / (s.T : ℝ)^500 ≤ 1 / (s.T : ℝ)^400 :=
  one_div_le_one_div_of_le (s.T_pow_pos _) (s.T_pow_mono (by norm_num))

theorem ten_M_le_T400 : 10 * (s.M : ℝ) ≤ (s.T : ℝ)^400 := by
  have m := s.M_big
  have a : 10 * (s.M : ℝ) ≤ (s.M : ℝ)^2 := by nlinarith
  exact a.trans ((s.M_pow_T (by norm_num)).trans (s.T_le_pow (by norm_num)))

set_option maxRecDepth 4096 in
theorem ten_T400_le_inv_M : 10 * (1 / (s.T : ℝ)^400) ≤ (s.M : ℝ)⁻¹ := by
  rw [mul_one_div, ← one_div, div_le_div_iff₀ (s.T_pow_pos 400) s.M_real, one_mul]
  exact s.ten_M_le_T400

set_option maxRecDepth 4096 in
theorem two_T500_le_T400 : 2 * (1 / (s.T : ℝ)^500) ≤ 1 / (s.T : ℝ)^400 := by
  rw [mul_one_div, div_le_div_iff₀ (s.T_pow_pos 500) (s.T_pow_pos 400), one_mul]
  have b : 2 * (s.T : ℝ)^400 ≤ (s.T : ℝ)^401 := by
    rw [pow_succ]; nlinarith [s.T_big, s.T_pow_pos 400]
  exact b.trans (s.T_pow_mono (by norm_num))

set_option maxRecDepth 4096 in
theorem T400_le_inv_M : 1 / (s.T : ℝ)^400 ≤ (s.M : ℝ)⁻¹ := by
  have := s.ten_T400_le_inv_M
  have : 0 ≤ 1 / (s.T : ℝ)^400 := by have := s.T_pow_pos 400; positivity
  linarith

theorem T500_le_inv_M : 1 / (s.T : ℝ)^500 ≤ (s.M : ℝ)⁻¹ :=
  s.T500_le_T400.trans s.T400_le_inv_M

theorem M5_T500 {n : ℕ} (h : n ≤ s.M^5) : (n : ℝ) * (1 / (s.T : ℝ)^500) ≤ 1 / (s.T : ℝ)^400 :=
  s.size_T500 (h.trans (s.M5_le_T_nat.trans (Nat.le_self_pow (by norm_num) _)))

set_option maxRecDepth 4096 in
theorem M5_T400_le_inv_M {n : ℕ} (h : n ≤ s.M^5) :
    (n : ℝ) * (1 / (s.T : ℝ)^400) ≤ (s.M : ℝ)⁻¹ := by
  have hn : (n : ℝ) ≤ (s.M : ℝ)^5 := by exact_mod_cast h
  rw [mul_one_div, ← one_div, div_le_div_iff₀ (s.T_pow_pos 400) s.M_real, one_mul]
  calc (n : ℝ) * s.M ≤ (s.M : ℝ)^5 * s.M := mul_le_mul_of_nonneg_right hn s.M_real.le
    _ = (s.M : ℝ)^6 := by ring
    _ ≤ s.T := s.M_pow_T (by norm_num)
    _ ≤ (s.T : ℝ)^400 := s.T_le_pow (by norm_num)

theorem vol_G60_le {v : ℝ} (hv : 0 ≤ v) : v / (s.G : ℝ)^60 ≤ v / s.G := by
  refine div_le_div_of_nonneg_left hv s.G_real ?_
  exact le_self_pow₀ s.G_one (by norm_num)

set_option maxRecDepth 4096 in
theorem slack_kit {v a b : ℝ} (hv : 0 ≤ v) (h : |a - b| ≤ 1 / (s.T : ℝ)^500) :
    b + v / (s.G : ℝ)^60 + 1 / (s.T : ℝ)^400 ≤ a + s.slack v := by
  unfold Scale.slack
  rw [abs_le] at h
  have k1 := s.vol_G60_le hv
  have k2 := s.T500_le_T400
  have k3 := s.ten_T400_le_inv_M
  have k4 : 0 ≤ 1 / (s.T : ℝ)^400 := by have := s.T_pow_pos 400; positivity
  linarith [h.1]

theorem M_add_one_le_M5_nat : s.M + 1 ≤ s.M^5 := by
  have := s.M_add_M_le_M5; have := s.two_le_M; omega

set_option maxRecDepth 4096 in
theorem T100_M5 {a b : ℕ} (ha : a ≤ s.T^100) (hb : b ≤ s.M^5) :
    ((a + b : ℕ) : ℝ) ≤ (s.T : ℝ)^300 := by
  have a1 : (a : ℝ) ≤ (s.T : ℝ)^100 := by exact_mod_cast ha
  have b1 : (b : ℝ) ≤ (s.M : ℝ)^5 := by exact_mod_cast hb
  have b2 : (s.M : ℝ)^5 ≤ (s.T : ℝ)^100 := (s.M_pow_T (by norm_num)).trans (s.T_le_pow (by norm_num))
  have c : 2 * (s.T : ℝ)^100 ≤ (s.T : ℝ)^101 := by
    rw [pow_succ]; nlinarith [s.T_big, s.T_pow_pos 100]
  have d : (s.T : ℝ)^101 ≤ (s.T : ℝ)^300 := s.T_pow_mono (by norm_num)
  push_cast
  linarith

theorem size_M5_M20 {n : ℕ} (h : n ≤ s.M^5) : (n : ℝ) * (s.M : ℝ)^5 ≤ (s.M : ℝ)^20 := by
  have hn : (n : ℝ) ≤ (s.M : ℝ)^5 := by exact_mod_cast h
  calc (n : ℝ) * (s.M : ℝ)^5 ≤ (s.M : ℝ)^5 * (s.M : ℝ)^5 :=
        mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (s.M : ℝ)^10 := by ring
    _ ≤ (s.M : ℝ)^20 := pow_le_pow_right₀ s.M_one (by norm_num)
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- A48 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale

variable (s : Scale)

theorem two_le_T_nat : 2 ≤ s.T := by have := s.two_M_le_T_nat; have := s.two_le_M; omega

theorem two_pow_le_nat {a b : ℕ} (h : a < b) : 2 * s.T^a ≤ s.T^b :=
  calc 2 * s.T^a ≤ s.T * s.T^a := Nat.mul_le_mul_right _ s.two_le_T_nat
    _ = s.T^(a+1) := (pow_succ' s.T a).symm
    _ ≤ s.T^b := Nat.pow_le_pow_right s.T_pos_nat h

theorem pow_mono_nat {a b : ℕ} (h : a ≤ b) : s.T^a ≤ s.T^b := Nat.pow_le_pow_right s.T_pos_nat h

theorem M3_le_T_nat : s.M^3 ≤ s.T := by
  unfold Scale.T; exact Nat.pow_le_pow_right s.M_pos (by have := s.J_big; omega)

theorem avg_kit {W X a b : ℝ} (hW : (s.T : ℝ)^7 ≤ W) (hs : W * X = a - b)
    (ha : |a| ≤ (s.M : ℝ)^24) (hb : |b| ≤ (s.M : ℝ)^24) : |X| ≤ 1 / (s.T : ℝ)^6 := by
  have W0 : 0 < W := lt_of_lt_of_le (s.T_pow_pos 7) hW
  have k : 2 * (s.M : ℝ)^24 ≤ s.T := by
    have m := s.M_big
    have a1 : 2 * (s.M : ℝ)^24 ≤ (s.M : ℝ)^25 := by rw [pow_succ]; nlinarith [pow_pos s.M_real 24]
    exact a1.trans (s.M_pow_T (by norm_num))
  have d : |a - b| ≤ 2 * (s.M : ℝ)^24 := by
    rw [abs_le] at ha hb ⊢; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have h1 : W * |X| ≤ 2 * (s.M : ℝ)^24 := by
    have e : |W * X| = W * |X| := by rw [abs_mul, abs_of_pos W0]
    rw [← e, hs]; exact d
  have h2 : (s.T : ℝ)^7 * |X| ≤ s.T :=
    le_trans (mul_le_mul_of_nonneg_right hW (abs_nonneg _)) (h1.trans k)
  have T0 := s.T_pos
  rw [le_div_iff₀ (s.T_pow_pos 6)]
  have h3 : (s.T : ℝ) * (|X| * (s.T : ℝ)^6) ≤ s.T * 1 := by
    rw [mul_one]
    calc (s.T : ℝ) * (|X| * (s.T : ℝ)^6) = (s.T : ℝ)^7 * |X| := by ring
      _ ≤ (s.T : ℝ) := h2
  exact le_of_mul_le_mul_left h3 T0

theorem card_T6_le_T4 {n : ℕ} (h : n ≤ 2 * s.T) : (n : ℝ) / (s.T : ℝ)^6 ≤ 1 / (s.T : ℝ)^4 := by
  have hn : (n : ℝ) ≤ 2 * s.T := by exact_mod_cast h
  rw [div_le_div_iff₀ (s.T_pow_pos 6) (s.T_pow_pos 4), one_mul]
  have T0 := s.T_pos
  have b : 2 * (s.T : ℝ) ≤ (s.T : ℝ)^2 := by nlinarith [s.T_big]
  calc (n : ℝ) * (s.T : ℝ)^4 ≤ (s.T : ℝ)^2 * (s.T : ℝ)^4 :=
        mul_le_mul_of_nonneg_right (hn.trans b) (s.T_pow_pos 4).le
    _ = (s.T : ℝ)^6 := by ring

theorem card_T4_le {n : ℕ} (h : n ≤ 2 * s.T) : (n : ℝ) / (s.T : ℝ)^4 ≤ 2 / (s.T : ℝ)^3 := by
  have hn : (n : ℝ) ≤ 2 * s.T := by exact_mod_cast h
  rw [div_le_div_iff₀ (s.T_pow_pos 4) (s.T_pow_pos 3)]
  calc (n : ℝ) * (s.T : ℝ)^3 ≤ 2 * s.T * (s.T : ℝ)^3 :=
        mul_le_mul_of_nonneg_right hn (s.T_pow_pos 3).le
    _ = 2 * (s.T : ℝ)^4 := by ring

theorem T8_M24 {n : ℕ} (h : n ≤ s.T^8) : (n : ℝ) * (s.M : ℝ)^24 ≤ (s.T : ℝ)^9 := by
  have hn : (n : ℝ) ≤ (s.T : ℝ)^8 := by exact_mod_cast h
  have m : (s.M : ℝ)^24 ≤ s.T := s.M_pow_T (by norm_num)
  calc (n : ℝ) * (s.M : ℝ)^24 ≤ (s.T : ℝ)^8 * s.T :=
        mul_le_mul hn m (by positivity) (s.T_pow_pos 8).le
    _ = (s.T : ℝ)^9 := by ring

theorem batch_kit {k : ℕ} {S m c : ℝ} (hk : (s.T : ℝ)^12 ≤ k)
    (a : |(k : ℝ) * m - c| ≤ 2 * (s.T : ℝ)^9) (b : |m - S| ≤ 2 / (s.T : ℝ)^3) :
    |(k : ℝ) * S - c| ≤ k / (s.T : ℝ)^2 := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have kb : |(k : ℝ) * S - k * m| ≤ k * (2 / (s.T : ℝ)^3) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg k0, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left b k0
  have T0 := s.T_pos
  have t4 : (4 : ℝ) ≤ s.T := le_trans (by norm_num) s.T_big
  have e1 : (k : ℝ) * (2 / (s.T : ℝ)^3) ≤ k / (s.T : ℝ)^2 / 2 := by
    rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have kt : 0 ≤ (k : ℝ) * (s.T : ℝ)^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left t4 kt]
  have e2 : 2 * (s.T : ℝ)^9 ≤ k / (s.T : ℝ)^2 / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have f : 4 * (s.T : ℝ)^11 ≤ (s.T : ℝ)^12 := by
      rw [pow_succ]; nlinarith [s.T_pow_pos 11]
    calc 2 * (s.T : ℝ)^9 * ((s.T : ℝ)^2 * 2) = 4 * (s.T : ℝ)^11 := by ring
      _ ≤ (s.T : ℝ)^12 := f
      _ ≤ k := hk
  rw [abs_le] at a kb ⊢
  constructor <;> linarith [a.1, a.2, kb.1, kb.2]

theorem card_M5_T100 {c : ℕ} (h : c ≤ s.T^60) : c * s.M^5 ≤ s.T^100 :=
  calc c * s.M^5 ≤ s.T^60 * s.T := Nat.mul_le_mul h s.M5_le_T_nat
    _ = s.T^61 := (pow_succ s.T 60).symm
    _ ≤ s.T^100 := s.pow_mono_nat (by norm_num)

theorem M_mul_M20 : (s.M : ℝ) * (s.M : ℝ)^20 ≤ (s.M : ℝ)^24 := by
  rw [← pow_succ']; exact pow_le_pow_right₀ s.M_one (by norm_num)

theorem two_T3_le_inv_M : 2 / (s.T : ℝ)^3 ≤ (s.M : ℝ)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ (s.T_pow_pos 3) s.M_real, one_mul]
  have m := s.M_big
  have a : 2 * (s.M : ℝ) ≤ (s.M : ℝ)^2 := by nlinarith
  exact a.trans ((s.M_pow_T (by norm_num)).trans (s.T_le_pow (by norm_num)))

theorem T400_le_k {k : ℕ} (hk : s.T^12 ≤ k) : 1 / (s.T : ℝ)^400 ≤ k / (s.T : ℝ)^2 := by
  have k1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := le_trans (Nat.one_le_pow _ _ s.T_pos_nat) hk
    exact_mod_cast this
  calc 1 / (s.T : ℝ)^400 ≤ 1 / (s.T : ℝ)^2 :=
        one_div_le_one_div_of_le (s.T_pow_pos _) (s.T_pow_mono (by norm_num))
    _ ≤ k / (s.T : ℝ)^2 := div_le_div_of_nonneg_right k1 (s.T_pow_pos _).le
end OAI.NumberTheory.EllipticRank.Inv.Scale
end
