import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.CommonDefs
import Conjectures.Goldbach.DivisorCountSubpower

namespace SunHessianInflection

open Finset

/-!
# Inflection-lattice root counting, 0-Minkowski ball counts, and Conjunct 3

Proves:
- Projective root count `(rootsB2 g).card ≤ g.divisors.card ^ 2` for `g` coprime to
  `6 * 11 * 59 * 577`, via degree-4 polynomial root count mod `p`, Hensel uniqueness
  from `not_dvd_B1u_of_dvd_B1`, and CRT multiplicativity.
- Elementary 0-Minkowski lattice ball count on `Λ(g, α) = {v : g ∣ v.1 - α * v.2}`
  using `B2_ne_zero` (`linf v ≥ g^(1/4) / 140`).
- Dyadic shell summation with Schwartz decay and `DivisorCountSubpower`, giving
  `conjunct3_of_Kd_bound` (and `conjunct3` once wired to `StationaryPhaseA2.Kd_global_bound`).
-/

def linf (v : ℤ × ℤ) : ℕ := max v.1.natAbs v.2.natAbs

def rootsB2 (g : ℕ) : Finset ℕ :=
  (Finset.range g).filter (fun α => (g : ℤ) ∣ B2 (α : ℤ) 1)

/-! ### Part 1: Schwartz fourth-order decay -/

private lemma schwartz_fourth_decay (W : SchwartzMap (ℝ × ℝ) ℂ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (H : ℝ) (h : ℤ × ℤ), 0 < H →
        ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H)‖ ≤ M / (1 + (linf h : ℝ) / H) ^ 4 := by
  let s0 : ℝ := (SchwartzMap.seminorm ℝ 0 0) W
  let s4 : ℝ := (SchwartzMap.seminorm ℝ 4 0) W
  let M : ℝ := 16 * (max 1 (s0 + s4))
  have hs0_nn : 0 ≤ s0 := apply_nonneg _ _
  have hs4_nn : 0 ≤ s4 := apply_nonneg _ _
  have hM_pos : 0 < M := by
    have : (1 : ℝ) ≤ max 1 (s0 + s4) := le_max_left _ _
    linarith
  refine ⟨M, hM_pos, fun H h hH => ?_⟩
  let x : ℝ × ℝ := ((h.1 : ℝ) / H, (h.2 : ℝ) / H)
  have hx_norm : ‖x‖ = (linf h : ℝ) / H := by
    have habs_cast : ∀ k : ℤ, ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := fun k => by
      rcases Int.natAbs_eq k with hk | hk
      · conv_rhs => rw [hk]
        simp
      · conv_rhs => rw [hk]
        simp
    simp only [x, Prod.norm_def, Real.norm_eq_abs, abs_div, abs_of_pos hH, linf]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hH.le)]
    congr 1
    rw [Nat.cast_max, habs_cast, habs_cast]
  have h0 : ‖W x‖ ≤ s0 := by
    simpa [s0] using SchwartzMap.norm_pow_mul_le_seminorm ℝ W 0 x
  have h4 : ‖x‖ ^ 4 * ‖W x‖ ≤ s4 := by
    simpa [s4] using SchwartzMap.norm_pow_mul_le_seminorm ℝ W 4 x
  have hpoly : (1 + ‖x‖) ^ 4 ≤ 16 * (1 + ‖x‖ ^ 4) := by
    have ht : 0 ≤ ‖x‖ := norm_nonneg x
    by_cases h1 : ‖x‖ ≤ 1
    · have : (1 + ‖x‖) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have : 0 ≤ ‖x‖ ^ 4 := pow_nonneg ht 4
      linarith
    · push Not at h1
      have : (1 + ‖x‖) ^ 4 ≤ (2 * ‖x‖) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have : (2 * ‖x‖) ^ 4 = 16 * ‖x‖ ^ 4 := by ring
      linarith
  have hden_pos : 0 < (1 + (linf h : ℝ) / H) ^ 4 := by
    have : 0 ≤ (linf h : ℝ) / H := div_nonneg (Nat.cast_nonneg _) hH.le
    positivity
  rw [le_div_iff₀ hden_pos, ← hx_norm]
  calc
    ‖W x‖ * (1 + ‖x‖) ^ 4
        ≤ ‖W x‖ * (16 * (1 + ‖x‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left hpoly (norm_nonneg _)
    _ = 16 * (‖W x‖ + ‖x‖ ^ 4 * ‖W x‖) := by ring
    _ ≤ 16 * (s0 + s4) := by linarith
    _ ≤ M := by
          have : s0 + s4 ≤ max 1 (s0 + s4) := le_max_right _ _
          linarith

/-! ### Part 2: Roots of `B2(x, 1) ≡ 0 (mod g)` and projective reduction -/

private lemma B2_scale (x y c : ℤ) : B2 (c * x) (c * y) = c ^ 4 * B2 x y := by
  simp only [B2]; ring

private lemma B2_sub_dvd {x1 x2 y1 y2 m : ℤ} (hx : m ∣ x1 - x2) (hy : m ∣ y1 - y2) :
    m ∣ B2 x1 y1 - B2 x2 y2 := by
  obtain ⟨qx, hqx⟩ := hx
  obtain ⟨qy, hqy⟩ := hy
  have hx1 : x1 = x2 + m * qx := by linarith
  have hy1 : y1 = y2 + m * qy := by linarith
  rw [hx1, hy1]
  let u2 := 12 * x2 - y2
  let du := 12 * qx - qy
  exact ⟨(4 * u2 ^ 3 * du + 6 * m * u2 ^ 2 * du ^ 2 + 4 * m ^ 2 * u2 * du ^ 3 +
          m ^ 3 * du ^ 4) -
      2244674 * (2 * u2 * du * y2 ^ 2 + 2 * u2 ^ 2 * y2 * qy +
          m * (du ^ 2 * y2 ^ 2 + 4 * u2 * du * y2 * qy + u2 ^ 2 * qy ^ 2) +
          m ^ 2 * (2 * du ^ 2 * y2 * qy + 2 * u2 * du * qy ^ 2) +
          m ^ 3 * du ^ 2 * qy ^ 2) +
      577 * (4 * y2 ^ 3 * qy + 6 * m * y2 ^ 2 * qy ^ 2 + 4 * m ^ 2 * y2 * qy ^ 3 +
          m ^ 3 * qy ^ 4), by simp only [B2, u2, du]; ring⟩

private lemma B2_sub_dvd_one {x1 x2 m : ℤ} (hx : m ∣ x1 - x2) :
    m ∣ B2 x1 1 - B2 x2 1 :=
  B2_sub_dvd hx (by simp)

private lemma prime_dvd_x_of_dvd_B2_of_dvd_y {p : ℕ} {x y : ℤ} (hp : p.Prime)
    (hbad : ¬ p ∣ 6 * 11 * 59 * 577) (hB : (p : ℤ) ∣ B2 x y) (hy : (p : ℤ) ∣ y) :
    (p : ℤ) ∣ x := by
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : ¬ p ∣ 2 := fun h => hbad (dvd_trans h ⟨3 * 11 * 59 * 577, by ring⟩)
  have hp3 : ¬ p ∣ 3 := fun h => hbad (dvd_trans h ⟨2 * 11 * 59 * 577, by ring⟩)
  have h12pow : (p : ℤ) ∣ (12 * x - y) ^ 4 := by
    have hdiff : (p : ℤ) ∣ B2 x y - (12 * x - y) ^ 4 := by
      have : B2 x y - (12 * x - y) ^ 4 =
          y * (-2244674 * (12 * x - y) ^ 2 * y + 577 * y ^ 3) := by
        simp only [B2]; ring
      rw [this]
      exact dvd_mul_of_dvd_left hy _
    simpa using dvd_sub hB hdiff
  have h12y : (p : ℤ) ∣ 12 * x - y := hpint.dvd_of_dvd_pow h12pow
  have h12x : (p : ℤ) ∣ 12 * x := by simpa using dvd_add h12y hy
  rcases hpint.dvd_or_dvd h12x with h12 | hx
  · have hnat : p ∣ 2 * 2 * 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h12)
    rcases hp.dvd_mul.mp hnat with h4 | h3
    · rcases hp.dvd_mul.mp h4 with h | h <;> exact (hp2 h).elim
    · exact (hp3 h3).elim
  · exact hx

private lemma exists_rootB2_of_coprime {g : ℕ} {x y : ℤ} (hg : 1 ≤ g)
    (hbad : Nat.Coprime g (6 * 11 * 59 * 577))
    (hprim : Nat.Coprime g (x.natAbs.gcd y.natAbs))
    (hB : (g : ℤ) ∣ B2 x y) :
    ∃ α ∈ rootsB2 g, (g : ℤ) ∣ x - (α : ℤ) * y := by
  have hcopy : Nat.Coprime g y.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (g.gcd y.natAbs).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpg : p ∣ g := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left g y.natAbs)
    have hpy_nat : p ∣ y.natAbs := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right g y.natAbs)
    have hpy : (p : ℤ) ∣ y := Int.natCast_dvd.mpr hpy_nat
    have hpbad : ¬ p ∣ 6 * 11 * 59 * 577 := fun hd =>
      hp.not_dvd_one (hbad.gcd_eq_one ▸ Nat.dvd_gcd hpg hd)
    have hpB : (p : ℤ) ∣ B2 x y := dvd_trans (Int.natCast_dvd_natCast.mpr hpg) hB
    have hpx : (p : ℤ) ∣ x := prime_dvd_x_of_dvd_B2_of_dvd_y hp hpbad hpB hpy
    have hpx_nat : p ∣ x.natAbs := Int.natCast_dvd.mp hpx
    have hpgcd : p ∣ x.natAbs.gcd y.natAbs := Nat.dvd_gcd hpx_nat hpy_nat
    exact hp.not_dvd_one (hprim.gcd_eq_one ▸ Nat.dvd_gcd hpg hpgcd)
  have hcopy_int : IsCoprime (g : ℤ) y := by
    have hnat : IsCoprime (g : ℤ) (y.natAbs : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcopy
    rcases Int.natAbs_eq y with hy | hy
    · simpa [← hy] using hnat
    · have : y = -(y.natAbs : ℤ) := by omega
      rw [this]
      exact hnat.neg_right
  obtain ⟨u, invY, hbez⟩ := hcopy_int
  let α : ℕ := Int.toNat ((x * invY) % (g : ℤ))
  have hα_lt : α < g := by
    have hnn : 0 ≤ (x * invY) % (g : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (x * invY) % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos _ (by omega)
    dsimp only [α]
    omega
  have hα_cast : (α : ℤ) = (x * invY) % (g : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hdvd_lin : (g : ℤ) ∣ x - (α : ℤ) * y := by
    rw [hα_cast]
    have hmod : (g : ℤ) ∣ (x * invY) % (g : ℤ) - x * invY := by
      have heq := Int.mul_ediv_add_emod (x * invY) (g : ℤ)
      exact ⟨-((x * invY) / (g : ℤ)), by linarith⟩
    obtain ⟨q, hq⟩ := hmod
    refine ⟨x * u - y * q, ?_⟩
    linear_combination -x * hbez - y * hq
  have hdvd_B2 : (g : ℤ) ∣ B2 (α : ℤ) 1 := by
    have hcong : (g : ℤ) ∣ B2 x y - B2 ((α : ℤ) * y) y :=
      B2_sub_dvd hdvd_lin (by simp)
    have hy4 : (g : ℤ) ∣ y ^ 4 * B2 (α : ℤ) 1 := by
      have hsc : B2 ((α : ℤ) * y) y = y ^ 4 * B2 (α : ℤ) 1 := by
        simpa [mul_comm] using B2_scale (α : ℤ) 1 y
      rw [← hsc]
      simpa using dvd_sub hB hcong
    have hcop4 : IsCoprime (g : ℤ) (y ^ 4) := by
      refine ⟨u * (1 + invY * y + (invY * y) ^ 2 + (invY * y) ^ 3), invY ^ 4, ?_⟩
      linear_combination (1 + invY * y + (invY * y) ^ 2 + (invY * y) ^ 3) * hbez
    exact hcop4.dvd_of_dvd_mul_left hy4
  refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hα_lt, hdvd_B2⟩, hdvd_lin⟩

private lemma card_rootsB2_prime {p : ℕ} (hp : p.Prime) (hbad : ¬ p ∣ 6 * 11 * 59 * 577) :
    (rootsB2 p).card ≤ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : ¬ p ∣ 2 := fun h => hbad (dvd_trans h ⟨3 * 11 * 59 * 577, by ring⟩)
  have hp3 : ¬ p ∣ 3 := fun h => hbad (dvd_trans h ⟨2 * 11 * 59 * 577, by ring⟩)
  let c12 : ZMod p := (12 : ZMod p)
  have hc12 : c12 ≠ 0 := by
    intro h0
    have hd : p ∣ 12 := (ZMod.natCast_eq_zero_iff 12 p).mp (by simpa [c12] using h0)
    have hfac : p ∣ 2 * 2 * 3 := by simpa using hd
    rcases hp.dvd_mul.mp hfac with h4 | h3
    · rcases hp.dvd_mul.mp h4 with h | h <;> exact hp2 h
    · exact hp3 h3
  let P : Polynomial (ZMod p) :=
    (Polynomial.C c12 * Polynomial.X - 1) ^ 4 -
      Polynomial.C (2244674 : ZMod p) * (Polynomial.C c12 * Polynomial.X - 1) ^ 2 +
      Polynomial.C (577 : ZMod p)
  have hdeg1 : (Polynomial.C c12 * Polynomial.X - 1 : Polynomial (ZMod p)).natDegree = 1 := by
    have hCX : (Polynomial.C c12 * Polynomial.X : Polynomial (ZMod p)).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X c12 hc12
    have h1 : (1 : Polynomial (ZMod p)).natDegree = 0 := Polynomial.natDegree_one
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
    exact hCX
  have hdeg_p4 : ((Polynomial.C c12 * Polynomial.X - 1 : Polynomial (ZMod p)) ^ 4).natDegree = 4 := by
    rw [Polynomial.natDegree_pow, hdeg1]
  have hdeg_p2 :
      (Polynomial.C (2244674 : ZMod p) * (Polynomial.C c12 * Polynomial.X - 1) ^ 2).natDegree ≤ 2 := by
    calc
      (Polynomial.C (2244674 : ZMod p) * (Polynomial.C c12 * Polynomial.X - 1) ^ 2).natDegree
          ≤ (Polynomial.C (2244674 : ZMod p)).natDegree +
              ((Polynomial.C c12 * Polynomial.X - 1) ^ 2).natDegree :=
            Polynomial.natDegree_mul_le
      _ = 0 + 2 * 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_pow, hdeg1]
      _ = 2 := by norm_num
  have hdeg_sub :
      ((Polynomial.C c12 * Polynomial.X - 1) ^ 4 -
        Polynomial.C (2244674 : ZMod p) * (Polynomial.C c12 * Polynomial.X - 1) ^ 2).natDegree = 4 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
    exact hdeg_p4
  have hdeg_P : P.natDegree = 4 := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg_sub
    · rw [Polynomial.natDegree_C, hdeg_sub]; omega
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_P
    omega
  have hcard_roots : P.roots.toFinset.card ≤ 4 := by
    calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = 4 := hdeg_P
  refine le_trans ?_ hcard_roots
  refine Finset.card_le_card_of_injOn (fun α : ℕ => (α : ZMod p)) ?_ ?_
  · intro α hα
    simp only [Finset.mem_coe, rootsB2, Finset.mem_filter, Finset.mem_range] at hα ⊢
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    have hval : P.eval (α : ZMod p) = ((B2 (α : ℤ) 1 : ℤ) : ZMod p) := by
      simp only [P, B2, c12, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      push_cast
      ring
    rw [hval]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hα.2
  · intro a ha b hb heq
    simp only [Finset.mem_coe, rootsB2, Finset.mem_filter, Finset.mem_range] at ha hb
    have hmod : a % p = b % p := by
      have := (ZMod.natCast_eq_natCast_iff a b p).mp heq
      exact this
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmod

private lemma card_rootsB2_prime_pow_step {p j : ℕ} (hp : p.Prime)
    (hbad : ¬ p ∣ 6 * 11 * 59 * 577) (hj : 1 ≤ j) :
    (rootsB2 (p ^ (j + 1))).card ≤ (rootsB2 (p ^ j)).card := by
  have hp2 : ¬ p ∣ 2 := fun h => hbad (dvd_trans h ⟨3 * 11 * 59 * 577, by ring⟩)
  have hp3 : ¬ p ∣ 3 := fun h => hbad (dvd_trans h ⟨2 * 11 * 59 * 577, by ring⟩)
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine Finset.card_le_card_of_injOn (fun α : ℕ => α % p ^ j) ?_ ?_
  · intro α hα
    simp only [Finset.mem_coe, rootsB2, Finset.mem_filter, Finset.mem_range] at hα ⊢
    refine ⟨Nat.mod_lt _ (pow_pos hp.pos j), ?_⟩
    have hmod_dvd : ((p ^ j : ℕ) : ℤ) ∣ (α : ℤ) - ((α % p ^ j : ℕ) : ℤ) := by
      refine ⟨((α / p ^ j : ℕ) : ℤ), ?_⟩
      have := Nat.mod_add_div α (p ^ j)
      omega
    have hB_pj : ((p ^ j : ℕ) : ℤ) ∣ B2 (α : ℤ) 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (Nat.le_succ j))) hα.2
    have hdiff := B2_sub_dvd_one hmod_dvd
    simpa using dvd_sub hB_pj hdiff
  · intro a ha b hb heq
    simp only [Finset.mem_coe, rootsB2, Finset.mem_filter, Finset.mem_range] at ha hb
    have hdiff_pj : ((p ^ j : ℕ) : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
      have h1Z : (a : ℤ) = ((a % p ^ j : ℕ) : ℤ) + ((p ^ j : ℕ) : ℤ) * ((a / p ^ j : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mod_add_div a (p ^ j)).symm
      have h2Z : (b : ℤ) = ((b % p ^ j : ℕ) : ℤ) + ((p ^ j : ℕ) : ℤ) * ((b / p ^ j : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mod_add_div b (p ^ j)).symm
      have hme : ((a % p ^ j : ℕ) : ℤ) = ((b % p ^ j : ℕ) : ℤ) := by exact_mod_cast heq
      refine ⟨((b / p ^ j : ℕ) : ℤ) - ((a / p ^ j : ℕ) : ℤ), ?_⟩
      linear_combination h2Z - h1Z - hme
    obtain ⟨t, ht⟩ := hdiff_pj
    let u : ℤ := 12 * (a : ℤ) - 1
    let δ : ℤ := 12 * ((p ^ j : ℕ) : ℤ) * t
    have hB_diff : ((p ^ (j + 1) : ℕ) : ℤ) ∣ B2 (b : ℤ) 1 - B2 (a : ℤ) 1 :=
      dvd_sub hb.2 ha.2
    have hexp :
        B2 (b : ℤ) 1 - B2 (a : ℤ) 1 =
          δ * B1u u 1 +
            δ ^ 2 * (6 * u ^ 2 + 4 * u * δ + δ ^ 2 - 2244674) := by
      have h12b : 12 * (b : ℤ) - 1 = u + δ := by
        dsimp only [u, δ]; linarith
      rw [B2_eq_B1, B2_eq_B1, h12b]
      simp only [B1, B1u]; ring
    have hδsq : ((p ^ (j + 1) : ℕ) : ℤ) ∣ δ ^ 2 := by
      have hpow : p ^ (j + 1) ∣ p ^ (2 * j) := pow_dvd_pow p (by omega)
      have hpowZ : ((p ^ (j + 1) : ℕ) : ℤ) ∣ ((p ^ j : ℕ) : ℤ) ^ 2 := by
        have : ((p ^ j : ℕ) : ℤ) ^ 2 = ((p ^ (2 * j) : ℕ) : ℤ) := by
          push_cast; rw [← pow_mul]; ring
        rw [this]
        exact Int.natCast_dvd_natCast.mpr hpow
      have hδeq : δ ^ 2 = ((p ^ j : ℕ) : ℤ) ^ 2 * (144 * t ^ 2) := by
        dsimp only [δ]; ring
      rw [hδeq]
      exact dvd_mul_of_dvd_left hpowZ _
    have hlin : ((p ^ (j + 1) : ℕ) : ℤ) ∣ δ * B1u u 1 := by
      rw [hexp] at hB_diff
      exact (dvd_add_left (dvd_mul_of_dvd_left hδsq _)).mp hB_diff
    have hp_dvd : (p : ℤ) ∣ 12 * t * B1u u 1 := by
      have hrew : δ * B1u u 1 = ((p ^ j : ℕ) : ℤ) * (12 * t * B1u u 1) := by
        dsimp only [δ]; ring
      have hpj0 : ((p ^ j : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero j hp.ne_zero)
      rw [hrew, pow_succ, Nat.cast_mul, mul_dvd_mul_iff_left hpj0] at hlin
      exact hlin
    have hB1u_not : ¬ (p : ℤ) ∣ B1u u 1 := by
      have hBp : (p : ℤ) ∣ B1 u 1 := by
        rw [← B2_eq_B1]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) ha.2
      exact not_dvd_B1u_of_dvd_B1 hp hbad hBp (by
        intro h1; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1))
    have h12_not : ¬ (p : ℤ) ∣ 12 := by
      intro hd
      have hnat : p ∣ 2 * 2 * 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hd)
      rcases hp.dvd_mul.mp hnat with h4 | h3
      · rcases hp.dvd_mul.mp h4 with h | h <;> exact hp2 h
      · exact hp3 h3
    have hpt : (p : ℤ) ∣ t := by
      rcases hpint.dvd_or_dvd hp_dvd with h12t | hBu
      · rcases hpint.dvd_or_dvd h12t with h12 | ht'
        · exact (h12_not h12).elim
        · exact ht'
      · exact (hB1u_not hBu).elim
    obtain ⟨q, hq⟩ := hpt
    have hba : (b : ℤ) - (a : ℤ) = ((p ^ (j + 1) : ℕ) : ℤ) * q := by
      rw [ht, hq, pow_succ]; push_cast; ring
    have ha' : (a : ℤ) < ((p ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast ha.1
    have hb' : (b : ℤ) < ((p ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast hb.1
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hba
    omega

private lemma card_rootsB2_prime_pow {p j : ℕ} (hp : p.Prime)
    (hbad : ¬ p ∣ 6 * 11 * 59 * 577) (hj : 1 ≤ j) :
    (rootsB2 (p ^ j)).card ≤ 4 := by
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using card_rootsB2_prime hp hbad
    | succ m =>
      exact le_trans (card_rootsB2_prime_pow_step hp hbad (by omega)) (ih (by omega))

private lemma card_rootsB2_mul_coprime {g1 g2 : ℕ} (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    (hcop : Nat.Coprime g1 g2) :
    (rootsB2 (g1 * g2)).card = (rootsB2 g1).card * (rootsB2 g2).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun α _ => (α % g1, α % g2)) ?_ ?_ ?_
  · intro α hα
    simp only [rootsB2, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hα ⊢
    refine ⟨⟨Nat.mod_lt _ (by omega), ?_⟩, ⟨Nat.mod_lt _ (by omega), ?_⟩⟩
    · have hd1 : (g1 : ℤ) ∣ B2 (α : ℤ) 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right g1 g2)) hα.2
      have hmod1 : (g1 : ℤ) ∣ (α : ℤ) - ((α % g1 : ℕ) : ℤ) := by
        refine ⟨((α / g1 : ℕ) : ℤ), ?_⟩; have := Nat.mod_add_div α g1; omega
      simpa using dvd_sub hd1 (B2_sub_dvd_one hmod1)
    · have hd2 : (g2 : ℤ) ∣ B2 (α : ℤ) 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left g2 g1)) hα.2
      have hmod2 : (g2 : ℤ) ∣ (α : ℤ) - ((α % g2 : ℕ) : ℤ) := by
        refine ⟨((α / g2 : ℕ) : ℤ), ?_⟩; have := Nat.mod_add_div α g2; omega
      simpa using dvd_sub hd2 (B2_sub_dvd_one hmod2)
  · intro a ha b hb heq
    simp only [rootsB2, Finset.mem_filter, Finset.mem_range] at ha hb
    have hm1 : a ≡ b [MOD g1] := congrArg Prod.fst heq
    have hm2 : a ≡ b [MOD g2] := congrArg Prod.snd heq
    have hmul : a ≡ b [MOD g1 * g2] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmul
  · intro w hw
    simp only [rootsB2, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hw
    let c := Nat.chineseRemainder hcop w.1 w.2
    let α := c.1 % (g1 * g2)
    have hα_lt : α < g1 * g2 := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
    have hα1 : α % g1 = w.1 := by
      dsimp only [α]
      rw [Nat.mod_mul_right_mod]
      have := c.2.1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.1.1] at this
    have hα2 : α % g2 = w.2 := by
      dsimp only [α]
      rw [Nat.mod_mul_left_mod]
      have := c.2.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.2.1] at this
    refine ⟨α, ?_, Prod.ext hα1 hα2⟩
    simp only [rootsB2, Finset.mem_filter, Finset.mem_range]
    refine ⟨hα_lt, ?_⟩
    have hd1 : (g1 : ℤ) ∣ B2 (α : ℤ) 1 := by
      have hmod1 : (g1 : ℤ) ∣ (α : ℤ) - (w.1 : ℤ) := by
        refine ⟨((α / g1 : ℕ) : ℤ), ?_⟩; have := Nat.mod_add_div α g1; omega
      simpa using dvd_add (B2_sub_dvd_one hmod1) hw.1.2
    have hd2 : (g2 : ℤ) ∣ B2 (α : ℤ) 1 := by
      have hmod2 : (g2 : ℤ) ∣ (α : ℤ) - (w.2 : ℤ) := by
        refine ⟨((α / g2 : ℕ) : ℤ), ?_⟩; have := Nat.mod_add_div α g2; omega
      simpa using dvd_add (B2_sub_dvd_one hmod2) hw.2.2
    have hcopZ : IsCoprime (g1 : ℤ) (g2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    simpa [Nat.cast_mul] using hcopZ.mul_dvd hd1 hd2

private lemma card_rootsB2_le_divisors_sq {g : ℕ} (hg : 1 ≤ g)
    (hbad : Nat.Coprime g (6 * 11 * 59 * 577)) :
    (rootsB2 g).card ≤ g.divisors.card ^ 2 := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases hg1 : g = 1
    · subst hg1
      simp [rootsB2]
    · let p := g.minFac
      have hp : p.Prime := Nat.minFac_prime hg1
      have hpg : p ∣ g := Nat.minFac_dvd g
      let b := g.factorization p
      have hb : 1 ≤ b := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpg
      obtain ⟨g', hg'eq⟩ := Nat.ordProj_dvd g p
      have hg'pos : 1 ≤ g' := by
        rcases Nat.eq_zero_or_pos g' with rfl | hpos
        · simp at hg'eq; omega
        · exact hpos
      have hg'lt : g' < g := by
        have hp2 : 2 ≤ p ^ b := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos hb
        nlinarith
      have hpg' : ¬ p ∣ g' := by
        intro hd
        have hpow : p ^ (b + 1) ∣ g := by
          rw [hg'eq, pow_succ]
          obtain ⟨q, rfl⟩ := hd
          exact ⟨q, by ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      have hcop_pb_g' : Nat.Coprime (p ^ b) g' :=
        Nat.Coprime.pow_left b (hp.coprime_iff_not_dvd.mpr hpg')
      have hpbad : ¬ p ∣ 6 * 11 * 59 * 577 := fun hd =>
        hp.not_dvd_one (hbad.gcd_eq_one ▸ Nat.dvd_gcd hpg hd)
      have hbad' : Nat.Coprime g' (6 * 11 * 59 * 577) :=
        hbad.coprime_dvd_left ⟨p ^ b, by rw [hg'eq]; ring⟩
      have hpb_div : (p ^ b).divisors.card = b + 1 := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have h4_le : 4 ≤ (p ^ b).divisors.card ^ 2 := by
        rw [hpb_div]; nlinarith
      rw [hg'eq, card_rootsB2_mul_coprime (Nat.one_le_pow _ _ hp.pos) hg'pos hcop_pb_g',
        hcop_pb_g'.card_divisors_mul, mul_pow]
      exact Nat.mul_le_mul ((card_rootsB2_prime_pow hp hpbad hb).trans h4_le)
        (ih g' hg'lt hg'pos hbad')

/-! ### Part 3: Short-vector lower bound and 0-Minkowski lattice ball count -/

private lemma natAbs_B2_le (v : ℤ × ℤ) :
    (B2 v.1 v.2).natAbs ≤ 140 ^ 4 * (linf v) ^ 4 := by
  let L : ℤ := (linf v : ℤ)
  have hL1 : |v.1| ≤ L := by
    have : v.1.natAbs ≤ linf v := le_max_left _ _
    have hnat : (v.1.natAbs : ℤ) ≤ (linf v : ℤ) := Int.ofNat_le.mpr this
    simpa [L, Int.natCast_natAbs] using hnat
  have hL2 : |v.2| ≤ L := by
    have : v.2.natAbs ≤ linf v := le_max_right _ _
    have hnat : (v.2.natAbs : ℤ) ≤ (linf v : ℤ) := Int.ofNat_le.mpr this
    simpa [L, Int.natCast_natAbs] using hnat
  have hLnn : 0 ≤ L := Nat.cast_nonneg _
  have hu : |12 * v.1 - v.2| ≤ 13 * L := by
    calc |12 * v.1 - v.2|
        = |12 * v.1 + (-v.2)| := by ring_nf
      _ ≤ |12 * v.1| + |-v.2| := abs_add_le _ _
      _ = 12 * |v.1| + |v.2| := by rw [abs_mul, abs_neg]; norm_num
      _ ≤ 13 * L := by linarith
  have hu2 : (12 * v.1 - v.2) ^ 2 ≤ (13 * L) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hu4 : (12 * v.1 - v.2) ^ 4 ≤ (13 * L) ^ 4 := by
    have : (12 * v.1 - v.2) ^ 4 = |12 * v.1 - v.2| ^ 4 := by
      have hsq : |12 * v.1 - v.2| ^ 2 = (12 * v.1 - v.2) ^ 2 := sq_abs _
      calc (12 * v.1 - v.2) ^ 4 = ((12 * v.1 - v.2) ^ 2) ^ 2 := by ring
        _ = (|12 * v.1 - v.2| ^ 2) ^ 2 := by rw [hsq]
        _ = |12 * v.1 - v.2| ^ 4 := by ring
    rw [this]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 4
  have hv2 : v.2 ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hL2 2
  have hv4 : v.2 ^ 4 ≤ L ^ 4 := by
    have : v.2 ^ 4 = |v.2| ^ 4 := by
      have hsq : |v.2| ^ 2 = v.2 ^ 2 := sq_abs _
      calc v.2 ^ 4 = (v.2 ^ 2) ^ 2 := by ring
        _ = (|v.2| ^ 2) ^ 2 := by rw [hsq]
        _ = |v.2| ^ 4 := by ring
    rw [this]
    exact pow_le_pow_left₀ (abs_nonneg _) hL2 4
  have hmid : (12 * v.1 - v.2) ^ 2 * v.2 ^ 2 ≤ (13 * L) ^ 2 * L ^ 2 :=
    mul_le_mul hu2 hv2 (sq_nonneg _) (sq_nonneg _)
  have hB_abs : |B2 v.1 v.2| ≤ 140 ^ 4 * L ^ 4 := by
    unfold B2
    have htri1 :
        |(12 * v.1 - v.2) ^ 4 - 2244674 * (12 * v.1 - v.2) ^ 2 * v.2 ^ 2 + 577 * v.2 ^ 4| ≤
          |(12 * v.1 - v.2) ^ 4 - 2244674 * (12 * v.1 - v.2) ^ 2 * v.2 ^ 2| + |577 * v.2 ^ 4| :=
      abs_add_le _ _
    have htri2 :
        |(12 * v.1 - v.2) ^ 4 - 2244674 * (12 * v.1 - v.2) ^ 2 * v.2 ^ 2| ≤
          |(12 * v.1 - v.2) ^ 4| + |2244674 * (12 * v.1 - v.2) ^ 2 * v.2 ^ 2| := by
      have := abs_add_le ((12 * v.1 - v.2) ^ 4) (-(2244674 * (12 * v.1 - v.2) ^ 2 * v.2 ^ 2))
      simpa [sub_eq_add_neg, abs_neg] using this
    have hnn1 : 0 ≤ (12 * v.1 - v.2) ^ 4 := by positivity
    have hnn2 : 0 ≤ 2244674 * (12 * v.1 - v.2) ^ 2 * v.2 ^ 2 := by positivity
    have hnn3 : 0 ≤ 577 * v.2 ^ 4 := by positivity
    rw [abs_of_nonneg hnn3] at htri1
    rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2] at htri2
    have hL4nn : 0 ≤ L ^ 4 := pow_nonneg hLnn 4
    have h13 : (13 * L) ^ 4 = 28561 * L ^ 4 := by ring
    have h132 : (13 * L) ^ 2 * L ^ 2 = 169 * L ^ 4 := by ring
    linarith
  have hcast : ((B2 v.1 v.2).natAbs : ℤ) ≤ ((140 ^ 4 * (linf v) ^ 4 : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    simpa [L] using hB_abs
  exact_mod_cast hcast

private lemma g_rpow_quarter_le_linf {g α : ℕ} (_hg : 1 ≤ g) (hα : α ∈ rootsB2 g)
    {v : ℤ × ℤ} (hv : v ≠ (0, 0)) (hmem : (g : ℤ) ∣ v.1 - (α : ℤ) * v.2) :
    (g : ℝ) ^ ((1 : ℝ) / 4) ≤ 140 * (linf v : ℝ) := by
  have hBα : (g : ℤ) ∣ B2 (α : ℤ) 1 := (Finset.mem_filter.mp hα).2
  have hBv : (g : ℤ) ∣ B2 v.1 v.2 := by
    have hcong := B2_sub_dvd hmem (show (g : ℤ) ∣ v.2 - v.2 by simp)
    have hsc : B2 ((α : ℤ) * v.2) v.2 = v.2 ^ 4 * B2 (α : ℤ) 1 := by
      simpa [mul_comm] using B2_scale (α : ℤ) 1 v.2
    have hdv2 : (g : ℤ) ∣ B2 ((α : ℤ) * v.2) v.2 := by
      rw [hsc]; exact dvd_mul_of_dvd_right hBα _
    simpa using dvd_add hcong hdv2
  have hBne : B2 v.1 v.2 ≠ 0 := by
    apply B2_ne_zero
    by_contra h
    push Not at h
    exact hv (Prod.ext h.1 h.2)
  have hg_le : g ≤ (B2 v.1 v.2).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hBne) (Int.natCast_dvd.mp hBv)
  have hpow : (g : ℝ) ≤ (140 * (linf v : ℝ)) ^ (4 : ℕ) := by
    have hnat : g ≤ 140 ^ 4 * (linf v) ^ 4 := hg_le.trans (natAbs_B2_le v)
    have hR : (g : ℝ) ≤ (140 : ℝ) ^ 4 * (linf v : ℝ) ^ 4 := by exact_mod_cast hnat
    have heq : (140 : ℝ) ^ 4 * (linf v : ℝ) ^ 4 = (140 * (linf v : ℝ)) ^ (4 : ℕ) := by ring
    linarith
  have hnn : 0 ≤ 140 * (linf v : ℝ) := by positivity
  calc
    (g : ℝ) ^ ((1 : ℝ) / 4)
        ≤ ((140 * (linf v : ℝ)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (Nat.cast_nonneg g) hpow (by norm_num)
    _ = ((140 * (linf v : ℝ)) ^ ((4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [Real.rpow_natCast]
    _ = 140 * (linf v : ℝ) := by
          rw [← Real.rpow_mul hnn]
          norm_num

private lemma linf_pos_iff (v : ℤ × ℤ) : 0 < linf v ↔ v ≠ (0, 0) := by
  unfold linf
  constructor
  · intro h h0; subst h0; simp at h
  · intro hne
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
      exact lt_of_lt_of_le (Int.natAbs_pos.mpr h2) (le_max_right _ _)
    · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h1) (le_max_left _ _)

private lemma lattice_sub_mem {g α : ℕ} {u v : ℤ × ℤ}
    (hu : (g : ℤ) ∣ u.1 - (α : ℤ) * u.2) (hv : (g : ℤ) ∣ v.1 - (α : ℤ) * v.2) :
    (g : ℤ) ∣ (u.1 - v.1) - (α : ℤ) * (u.2 - v.2) := by
  have heq : (u.1 - v.1) - (α : ℤ) * (u.2 - v.2) =
      (u.1 - (α : ℤ) * u.2) - (v.1 - (α : ℤ) * v.2) := by ring
  rw [heq]
  exact dvd_sub hu hv

private lemma lattice_smul_mem {g α : ℕ} {v : ℤ × ℤ} (q : ℤ)
    (hv : (g : ℤ) ∣ v.1 - (α : ℤ) * v.2) :
    (g : ℤ) ∣ (q * v.1) - (α : ℤ) * (q * v.2) := by
  have heq : q * v.1 - (α : ℤ) * (q * v.2) = q * (v.1 - (α : ℤ) * v.2) := by ring
  rw [heq]
  exact dvd_mul_of_dvd_right hv q

private lemma natAbs_emod_lt_self (a : ℤ) {b : ℤ} (hb : b ≠ 0) : (a % b).natAbs < b.natAbs := by
  have h1 : 0 ≤ a % b := Int.emod_nonneg a hb
  have h2 : a % b < (b.natAbs : ℤ) := Int.emod_lt a hb
  omega

private lemma card_Icc_erase_zero (K : ℕ) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0).card = 2 * K := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.card_erase_of_mem h0, Int.card_Icc]
  have h1 : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, Int.toNat_natCast]
  omega

private lemma exists_smul_of_det_zero {g α : ℕ} {v1 w : ℤ × ℤ}
    (hv1_mem : (g : ℤ) ∣ v1.1 - (α : ℤ) * v1.2)
    (hv1_nz : v1 ≠ (0, 0))
    (hv1_min : ∀ u : ℤ × ℤ, (g : ℤ) ∣ u.1 - (α : ℤ) * u.2 → u ≠ (0, 0) → linf v1 ≤ linf u)
    (hw_mem : (g : ℤ) ∣ w.1 - (α : ℤ) * w.2)
    (hdet : v1.1 * w.2 - v1.2 * w.1 = 0) :
    ∃ q : ℤ, w.1 = q * v1.1 ∧ w.2 = q * v1.2 := by
  have hL1_pos : 0 < linf v1 := (linf_pos_iff v1).mpr hv1_nz
  by_cases hcoord : v1.2.natAbs ≤ v1.1.natAbs
  · have hL1 : linf v1 = v1.1.natAbs := max_eq_left hcoord
    have hv11_ne : v1.1 ≠ 0 := by intro h0; rw [h0] at hL1; simp at hL1; omega
    let q : ℤ := w.1 / v1.1
    let r : ℤ × ℤ := (w.1 - q * v1.1, w.2 - q * v1.2)
    have hr_mem : (g : ℤ) ∣ r.1 - (α : ℤ) * r.2 :=
      lattice_sub_mem (u := w) (v := (q * v1.1, q * v1.2)) hw_mem (lattice_smul_mem q hv1_mem)
    have hr_det : v1.1 * r.2 = v1.2 * r.1 := by
      dsimp only [r]; linear_combination hdet
    have hr1_lt : r.1.natAbs < v1.1.natAbs := by
      have hrem : r.1 = w.1 % v1.1 := by
        dsimp only [r, q]
        have := Int.mul_ediv_add_emod w.1 v1.1
        linarith
      rw [hrem]
      exact natAbs_emod_lt_self w.1 hv11_ne
    have hr2_le : r.2.natAbs ≤ r.1.natAbs := by
      have habs : v1.1.natAbs * r.2.natAbs = v1.2.natAbs * r.1.natAbs := by
        have := congrArg Int.natAbs hr_det
        simpa [Int.natAbs_mul] using this
      have hle : v1.1.natAbs * r.2.natAbs ≤ v1.1.natAbs * r.1.natAbs := by
        rw [habs]
        exact Nat.mul_le_mul_right _ hcoord
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    have hr_linf : linf r < linf v1 := by
      rw [hL1]
      exact max_lt hr1_lt (lt_of_le_of_lt hr2_le hr1_lt)
    have hr_zero : r = (0, 0) := by
      by_contra hnz
      have := hv1_min r hr_mem hnz
      omega
    have h1 : w.1 - q * v1.1 = 0 := congrArg Prod.fst hr_zero
    have h2 : w.2 - q * v1.2 = 0 := congrArg Prod.snd hr_zero
    exact ⟨q, by linarith, by linarith⟩
  · push Not at hcoord
    have hL1 : linf v1 = v1.2.natAbs := max_eq_right hcoord.le
    have hv12_ne : v1.2 ≠ 0 := by intro h0; rw [h0] at hL1; simp at hL1; omega
    let q : ℤ := w.2 / v1.2
    let r : ℤ × ℤ := (w.1 - q * v1.1, w.2 - q * v1.2)
    have hr_mem : (g : ℤ) ∣ r.1 - (α : ℤ) * r.2 :=
      lattice_sub_mem (u := w) (v := (q * v1.1, q * v1.2)) hw_mem (lattice_smul_mem q hv1_mem)
    have hr_det : v1.1 * r.2 = v1.2 * r.1 := by
      dsimp only [r]; linear_combination hdet
    have hr2_lt : r.2.natAbs < v1.2.natAbs := by
      have hrem : r.2 = w.2 % v1.2 := by
        dsimp only [r, q]
        have := Int.mul_ediv_add_emod w.2 v1.2
        linarith
      rw [hrem]
      exact natAbs_emod_lt_self w.2 hv12_ne
    have hr1_le : r.1.natAbs ≤ r.2.natAbs := by
      have habs : v1.2.natAbs * r.1.natAbs = v1.1.natAbs * r.2.natAbs := by
        have := congrArg Int.natAbs hr_det.symm
        simpa [Int.natAbs_mul] using this
      have hle : v1.2.natAbs * r.1.natAbs ≤ v1.2.natAbs * r.2.natAbs := by
        rw [habs]
        exact Nat.mul_le_mul_right _ hcoord.le
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    have hr_linf : linf r < linf v1 := by
      rw [hL1]
      exact max_lt (lt_of_le_of_lt hr1_le hr2_lt) hr2_lt
    have hr_zero : r = (0, 0) := by
      by_contra hnz
      have := hv1_min r hr_mem hnz
      omega
    have h1 : w.1 - q * v1.1 = 0 := congrArg Prod.fst hr_zero
    have h2 : w.2 - q * v1.2 = 0 := congrArg Prod.snd hr_zero
    exact ⟨q, by linarith, by linarith⟩

private lemma card_lattice_ball_le {g α R : ℕ} (hg : 1 ≤ g) (hα : α ∈ rootsB2 g) :
    let box : Finset (ℤ × ℤ) :=
      (Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ))
    let S : Finset (ℤ × ℤ) :=
      box.filter (fun v => v ≠ (0, 0) ∧ (g : ℤ) ∣ v.1 - (α : ℤ) * v.2)
    (S.card : ℝ) ≤
      12 * (R : ℝ) ^ 2 / (g : ℝ) + 280 * (R : ℝ) / (g : ℝ) ^ ((1 : ℝ) / 4) := by
  classical
  intro box S
  have hRHS_nn : 0 ≤ 12 * (R : ℝ) ^ 2 / (g : ℝ) + 280 * (R : ℝ) / (g : ℝ) ^ ((1 : ℝ) / 4) := by
    positivity
  -- Global shortest nonzero lattice vector `v1`
  have hex1 : ∃ m : ℕ, ∃ v : ℤ × ℤ,
      (g : ℤ) ∣ v.1 - (α : ℤ) * v.2 ∧ v ≠ (0, 0) ∧ linf v = m :=
    ⟨linf ((g : ℤ), 0), ((g : ℤ), 0), by simp,
      by intro h; have := congrArg Prod.fst h; simp at this; omega, rfl⟩
  let L1 : ℕ := Nat.find hex1
  obtain ⟨v1, hv1_mem, hv1_nz, hv1_linf⟩ := Nat.find_spec hex1
  change linf v1 = L1 at hv1_linf
  have hv1_min : ∀ u : ℤ × ℤ, (g : ℤ) ∣ u.1 - (α : ℤ) * u.2 → u ≠ (0, 0) → L1 ≤ linf u := by
    intro u hum hunz
    exact Nat.find_min' hex1 ⟨u, hum, hunz, rfl⟩
  have hL1_pos : 0 < L1 := by
    rw [← hv1_linf]; exact (linf_pos_iff v1).mpr hv1_nz
  have hL1_ge : (g : ℝ) ^ ((1 : ℝ) / 4) ≤ 140 * (L1 : ℝ) := by
    rw [← hv1_linf]; exact g_rpow_quarter_le_linf hg hα hv1_nz hv1_mem
  by_cases hL1_gt : R < L1
  · have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [S, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
      have hlv : linf v ≤ R := by
        unfold linf
        exact max_le (by omega) (by omega)
      have hmin := hv1_min v hv.2.2 hv.2.1
      omega
    rw [hS_empty, Finset.card_empty, Nat.cast_zero]
    exact hRHS_nn
  · push Not at hL1_gt
    -- Global minimal positive determinant `D`
    have hex2 : ∃ m : ℕ, ∃ v : ℤ × ℤ,
        (g : ℤ) ∣ v.1 - (α : ℤ) * v.2 ∧ 0 < (v1.1 * v.2 - v1.2 * v.1).natAbs ∧
        (v1.1 * v.2 - v1.2 * v.1).natAbs = m := by
      by_cases hv12 : v1.2 = 0
      · have hv11 : v1.1 ≠ 0 := fun h1 => hv1_nz (Prod.ext h1 hv12)
        refine ⟨v1.1.natAbs, ((α : ℤ), 1), by simp, ?_, ?_⟩
        · simp [hv12, Int.natAbs_pos.mpr hv11]
        · simp [hv12]
      · refine ⟨(v1.2 * (g : ℤ)).natAbs, ((g : ℤ), 0), by simp, ?_, ?_⟩
        · simp only [mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_pos (Int.natAbs_pos.mpr hv12) (by omega)
        · simp
    let D : ℕ := Nat.find hex2
    obtain ⟨v2, hv2_mem, hD_pos_v2, hv2_det_abs⟩ := Nat.find_spec hex2
    change (v1.1 * v2.2 - v1.2 * v2.1).natAbs = D at hv2_det_abs
    let Δ : ℤ := v1.1 * v2.2 - v1.2 * v2.1
    have hΔ_abs : Δ.natAbs = D := hv2_det_abs
    have hD_pos : 0 < D := by rw [← hΔ_abs]; exact hD_pos_v2
    have hΔ_ne : Δ ≠ 0 := Int.natAbs_pos.mp (by rw [hΔ_abs]; exact hD_pos)
    -- `g ∣ D`, hence `g ≤ D`
    have hg_le_D : g ≤ D := by
      have hg_dvd_Δ : (g : ℤ) ∣ Δ := by
        have heq : Δ = (v1.1 - (α : ℤ) * v1.2) * v2.2 - (v2.1 - (α : ℤ) * v2.2) * v1.2 := by
          dsimp only [Δ]; ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_left hv1_mem _) (dvd_mul_of_dvd_left hv2_mem _)
      exact Nat.le_of_dvd hD_pos (hΔ_abs ▸ Int.natCast_dvd.mp hg_dvd_Δ)
    -- Every `v ∈ Λ` satisfies `Δ ∣ det(v1, v)`
    have hΔ_dvd : ∀ v : ℤ × ℤ, (g : ℤ) ∣ v.1 - (α : ℤ) * v.2 →
        Δ ∣ v1.1 * v.2 - v1.2 * v.1 := by
      intro v hv_mem
      let q : ℤ := (v1.1 * v.2 - v1.2 * v.1) / Δ
      let w : ℤ × ℤ := (v.1 - q * v2.1, v.2 - q * v2.2)
      have hw_mem : (g : ℤ) ∣ w.1 - (α : ℤ) * w.2 :=
        lattice_sub_mem (u := v) (v := (q * v2.1, q * v2.2)) hv_mem (lattice_smul_mem q hv2_mem)
      have hdet_w : v1.1 * w.2 - v1.2 * w.1 = (v1.1 * v.2 - v1.2 * v.1) % Δ := by
        have h1 : v1.1 * w.2 - v1.2 * w.1 = (v1.1 * v.2 - v1.2 * v.1) - q * Δ := by
          dsimp only [w, Δ]; ring
        have h2 := Int.mul_ediv_add_emod (v1.1 * v.2 - v1.2 * v.1) Δ
        dsimp only [q] at h1 ⊢
        linarith
      have hrem_lt : (v1.1 * w.2 - v1.2 * w.1).natAbs < D := by
        rw [hdet_w, ← hΔ_abs]
        exact natAbs_emod_lt_self _ hΔ_ne
      have hrem_zero : (v1.1 * w.2 - v1.2 * w.1).natAbs = 0 := by
        by_contra hnz
        have hmin := Nat.find_min' hex2 ⟨w, hw_mem, Nat.pos_of_ne_zero hnz, rfl⟩
        omega
      rw [hdet_w, Int.natAbs_eq_zero] at hrem_zero
      exact Int.dvd_of_emod_eq_zero hrem_zero
    -- Split `S` into `S0` (collinear: `det = 0`) and `S1` (non-collinear: `det ≠ 0`)
    let S0 := S.filter (fun v => v1.1 * v.2 - v1.2 * v.1 = 0)
    let S1 := S.filter (fun v => v1.1 * v.2 - v1.2 * v.1 ≠ 0)
    have hcard_split : S.card = S0.card + S1.card := by
      have hsum := Finset.sum_filter_add_sum_filter_not S
        (fun v => v1.1 * v.2 - v1.2 * v.1 = 0) (fun _ => (1 : ℕ))
      simpa [S0, S1] using hsum.symm
    -- Helper: bound `S0.card ≤ 2 * (R / L1)`
    have hS0_card : S0.card ≤ 2 * (R / L1) := by
      let Q : ℕ := R / L1
      let tgt : Finset ℤ := (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).erase 0
      have htgt_card : tgt.card = 2 * Q := card_Icc_erase_zero Q
      rw [← htgt_card]
      have hq_of : ∀ v ∈ S0, ∃ q : ℤ, v.1 = q * v1.1 ∧ v.2 = q * v1.2 := by
        intro v hv
        simp only [S0, S, Finset.mem_filter] at hv
        exact exists_smul_of_det_zero hv1_mem hv1_nz
          (fun u hum hunz => hv1_linf.symm ▸ hv1_min u hum hunz) hv.1.2.2 hv.2
      let qFun (v : ℤ × ℤ) : ℤ :=
        if v1.2.natAbs ≤ v1.1.natAbs then v.1 / v1.1 else v.2 / v1.2
      have hqFun_eq : ∀ v ∈ S0, v.1 = qFun v * v1.1 ∧ v.2 = qFun v * v1.2 := by
        intro v hv
        obtain ⟨q, hq1, hq2⟩ := hq_of v hv
        have hqeq : qFun v = q := by
          dsimp only [qFun]
          split_ifs with hc
          · have hv11_ne : v1.1 ≠ 0 := by
              have : linf v1 = v1.1.natAbs := max_eq_left hc
              intro h0; rw [h0] at this; simp at this; omega
            rw [hq1, Int.mul_ediv_cancel _ hv11_ne]
          · push Not at hc
            have hv12_ne : v1.2 ≠ 0 := by
              have : linf v1 = v1.2.natAbs := max_eq_right hc.le
              intro h0; rw [h0] at this; simp at this; omega
            rw [hq2, Int.mul_ediv_cancel _ hv12_ne]
        rw [hqeq]
        exact ⟨hq1, hq2⟩
      refine Finset.card_le_card_of_injOn qFun ?_ ?_
      · intro v hv
        rw [Finset.mem_coe] at hv ⊢
        obtain ⟨hq1, hq2⟩ := hqFun_eq v hv
        simp only [S0, S, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
        have hq_ne : qFun v ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hq1 hq2
          exact hv.1.2.1 (Prod.ext hq1 hq2)
        have hlv : linf v ≤ R := max_le (by omega) (by omega)
        have hq_mul : (qFun v).natAbs * L1 ≤ R := by
          have : linf v = (qFun v).natAbs * linf v1 := by
            simp only [linf, hq1, hq2, Int.natAbs_mul, Nat.mul_max_mul_left]
          rw [← hv1_linf, ← this]; exact hlv
        have hq_le : (qFun v).natAbs ≤ Q := Nat.le_div_iff_mul_le hL1_pos |>.mpr hq_mul
        simp only [tgt, Finset.mem_erase, Finset.mem_Icc]
        exact ⟨hq_ne, by omega, by omega⟩
      · intro a ha b hb heq
        rw [Finset.mem_coe] at ha hb
        obtain ⟨ha1, ha2⟩ := hqFun_eq a ha
        obtain ⟨hb1, hb2⟩ := hqFun_eq b hb
        rw [heq] at ha1 ha2
        exact Prod.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
    -- Helper: fiber size bound for any fixed `k : ℤ`
    have hfiber_card : ∀ k : ℤ,
        (S1.filter (fun v => v1.1 * v.2 - v1.2 * v.1 = k * Δ)).card ≤ 2 * R / L1 + 1 := by
      intro k
      let F := S1.filter (fun v => v1.1 * v.2 - v1.2 * v.1 = k * Δ)
      change F.card ≤ 2 * R / L1 + 1
      by_cases hF : F.Nonempty
      · let cFun (v : ℤ × ℤ) : ℤ :=
          if v1.2.natAbs ≤ v1.1.natAbs then
            if 0 < v1.1 then v.1 else -v.1
          else
            if 0 < v1.2 then v.2 else -v.2
        obtain ⟨v0, hv0_mem, hv0_min⟩ := F.exists_min_image cFun hF
        have hF_sub : ∀ v ∈ F, ∃ q : ℤ,
            v.1 - v0.1 = q * v1.1 ∧ v.2 - v0.2 = q * v1.2 := by
          intro v hv
          have hv_S : v ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
          have hv0_S : v0 ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hv0_mem).1).1
          have hw_mem : (g : ℤ) ∣ (v.1 - v0.1) - (α : ℤ) * (v.2 - v0.2) :=
            lattice_sub_mem (Finset.mem_filter.mp hv_S).2.2 (Finset.mem_filter.mp hv0_S).2.2
          have hdet_v : v1.1 * v.2 - v1.2 * v.1 = k * Δ := (Finset.mem_filter.mp hv).2
          have hdet_v0 : v1.1 * v0.2 - v1.2 * v0.1 = k * Δ := (Finset.mem_filter.mp hv0_mem).2
          have hw_det : v1.1 * (v.2 - v0.2) - v1.2 * (v.1 - v0.1) = 0 := by
            linear_combination hdet_v - hdet_v0
          exact exists_smul_of_det_zero (w := (v.1 - v0.1, v.2 - v0.2)) hv1_mem hv1_nz
            (fun u hum hunz => hv1_linf.symm ▸ hv1_min u hum hunz) hw_mem hw_det
        let qFun (v : ℤ × ℤ) : ℤ :=
          if v1.2.natAbs ≤ v1.1.natAbs then (v.1 - v0.1) / v1.1 else (v.2 - v0.2) / v1.2
        have hqFun_spec : ∀ v ∈ F,
            v.1 - v0.1 = qFun v * v1.1 ∧ v.2 - v0.2 = qFun v * v1.2 := by
          intro v hv
          obtain ⟨q, hq1, hq2⟩ := hF_sub v hv
          have hqeq : qFun v = q := by
            dsimp only [qFun]
            split_ifs with hc
            · have hv11_ne : v1.1 ≠ 0 := by
                have : linf v1 = v1.1.natAbs := max_eq_left hc
                intro h0; rw [h0] at this; simp at this; omega
              rw [hq1, Int.mul_ediv_cancel _ hv11_ne]
            · push Not at hc
              have hv12_ne : v1.2 ≠ 0 := by
                have : linf v1 = v1.2.natAbs := max_eq_right hc.le
                intro h0; rw [h0] at this; simp at this; omega
              rw [hq2, Int.mul_ediv_cancel _ hv12_ne]
          rw [hqeq]; exact ⟨hq1, hq2⟩
        have hqFun_nn : ∀ v ∈ F, 0 ≤ qFun v ∧ (qFun v).toNat < 2 * R / L1 + 1 := by
          intro v hv
          obtain ⟨hq1, hq2⟩ := hqFun_spec v hv
          have hc_le : cFun v0 ≤ cFun v := hv0_min v hv
          have hv_box : v ∈ box :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1
          have hv0_box : v0 ∈ box :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv0_mem).1).1).1
          simp only [box, Finset.mem_product, Finset.mem_Icc] at hv_box hv0_box
          have hq_nn : 0 ≤ qFun v := by
            dsimp only [cFun] at hc_le
            split_ifs at hc_le with hc hpos hpos2
            · nlinarith
            · have hv11_ne : v1.1 ≠ 0 := by
                have : linf v1 = v1.1.natAbs := max_eq_left hc
                intro h0; rw [h0] at this; simp at this; omega
              have hv11_neg : v1.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv11_ne
              nlinarith
            · nlinarith
            · have hv12_ne : v1.2 ≠ 0 := by
                have : linf v1 = v1.2.natAbs := max_eq_right (not_le.mp hc).le
                intro h0; rw [h0] at this; simp at this; omega
              have hv12_neg : v1.2 < 0 := lt_of_le_of_ne (not_lt.mp hpos2) hv12_ne
              nlinarith
          have hq_mul : (qFun v).toNat * L1 ≤ 2 * R := by
            have hq_abs : (qFun v).natAbs = (qFun v).toNat := by omega
            have hL_diff : linf (v.1 - v0.1, v.2 - v0.2) ≤ 2 * R := by
              unfold linf
              exact max_le (by omega) (by omega)
            have hL_eq : linf (v.1 - v0.1, v.2 - v0.2) = (qFun v).natAbs * linf v1 := by
              simp only [linf, hq1, hq2, Int.natAbs_mul, Nat.mul_max_mul_left]
            rw [← hq_abs, ← hv1_linf, ← hL_eq]
            exact hL_diff
          have hq_lt : (qFun v).toNat < 2 * R / L1 + 1 := by
            have := (Nat.le_div_iff_mul_le hL1_pos).mpr hq_mul
            omega
          exact ⟨hq_nn, hq_lt⟩
        trans (Finset.range (2 * R / L1 + 1)).card
        · refine Finset.card_le_card_of_injOn (fun v => (qFun v).toNat) ?_ ?_
          · intro v hv
            rw [Finset.mem_coe] at hv ⊢
            exact Finset.mem_range.mpr (hqFun_nn v hv).2
          · intro a ha b hb heq
            rw [Finset.mem_coe] at ha hb
            obtain ⟨ha1, ha2⟩ := hqFun_spec a ha
            obtain ⟨hb1, hb2⟩ := hqFun_spec b hb
            have hqa : 0 ≤ qFun a := (hqFun_nn a ha).1
            have hqb : 0 ≤ qFun b := (hqFun_nn b hb).1
            have hqeq : qFun a = qFun b := by
              have hZ := congrArg Int.ofNat heq
              simpa [Int.toNat_of_nonneg hqa, Int.toNat_of_nonneg hqb] using hZ
            rw [hqeq] at ha1 ha2
            exact Prod.ext (by linarith) (by linarith)
        · exact (Finset.card_range _).le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
        exact Nat.zero_le _
    -- Bound `S1.card` by summing fibers over nonzero `k ∈ [-Kmax, Kmax] \ {0}`
    let Kmax : ℕ := (2 * L1 * R) / D
    let Kset : Finset ℤ := (Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).erase 0
    have hKset_card : Kset.card = 2 * Kmax := card_Icc_erase_zero Kmax
    have hS1_maps : ∀ v ∈ S1, (v1.1 * v.2 - v1.2 * v.1) / Δ ∈ Kset := by
      intro v hv
      simp only [S1, S, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
      have hdvd := hΔ_dvd v hv.1.2.2
      have hmul : Δ * ((v1.1 * v.2 - v1.2 * v.1) / Δ) = v1.1 * v.2 - v1.2 * v.1 :=
        Int.mul_ediv_cancel' hdvd
      have hq_ne : (v1.1 * v.2 - v1.2 * v.1) / Δ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; exact hv.2 hmul.symm
      have hdet_le : (v1.1 * v.2 - v1.2 * v.1).natAbs ≤ 2 * L1 * R := by
        have h1 : v1.1.natAbs ≤ L1 := hv1_linf ▸ le_max_left _ _
        have h2 : v1.2.natAbs ≤ L1 := hv1_linf ▸ le_max_right _ _
        have hv1_b : v.1.natAbs ≤ R := by omega
        have hv2_b : v.2.natAbs ≤ R := by omega
        calc (v1.1 * v.2 - v1.2 * v.1).natAbs
            ≤ (v1.1 * v.2).natAbs + (v1.2 * v.1).natAbs := Int.natAbs_sub_le _ _
          _ = v1.1.natAbs * v.2.natAbs + v1.2.natAbs * v.1.natAbs := by simp [Int.natAbs_mul]
          _ ≤ L1 * R + L1 * R := Nat.add_le_add (Nat.mul_le_mul h1 hv2_b) (Nat.mul_le_mul h2 hv1_b)
          _ = 2 * L1 * R := by ring
      have hq_mul : ((v1.1 * v.2 - v1.2 * v.1) / Δ).natAbs * D ≤ 2 * L1 * R := by
        have habs := congrArg Int.natAbs hmul
        rw [Int.natAbs_mul, hΔ_abs, mul_comm] at habs
        rw [habs]; exact hdet_le
      have hq_le : ((v1.1 * v.2 - v1.2 * v.1) / Δ).natAbs ≤ Kmax :=
        (Nat.le_div_iff_mul_le hD_pos).mpr hq_mul
      simp only [Kset, Finset.mem_erase, Finset.mem_Icc]
      exact ⟨hq_ne, by omega, by omega⟩
    have hS1_card : S1.card ≤ (2 * Kmax) * (2 * R / L1 + 1) := by
      have hfib := Finset.card_eq_sum_card_fiberwise hS1_maps
      rw [hfib]
      calc ∑ k ∈ Kset, (S1.filter (fun v => (v1.1 * v.2 - v1.2 * v.1) / Δ = k)).card
          ≤ ∑ k ∈ Kset, (2 * R / L1 + 1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine le_trans (Finset.card_le_card ?_) (hfiber_card k)
            intro v hv
            simp only [Finset.mem_filter] at hv ⊢
            refine ⟨hv.1, ?_⟩
            have hv_S : v ∈ S := (Finset.mem_filter.mp hv.1).1
            have hmul := Int.mul_ediv_cancel' (hΔ_dvd v (Finset.mem_filter.mp hv_S).2.2)
            rw [hv.2] at hmul
            linarith
        _ = Kset.card * (2 * R / L1 + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (2 * Kmax) * (2 * R / L1 + 1) := by rw [hKset_card]
    -- Combine `S0` and `S1` bounds over `ℝ`
    have hL1R_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1_pos
    have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hKmax_le : (Kmax : ℝ) ≤ 2 * (L1 : ℝ) * (R : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hDR_pos]
      have : Kmax * D ≤ 2 * L1 * R := Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hfib_le : ((2 * R / L1 + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) / (L1 : ℝ) := by
      have h1 : ((2 * R / L1 : ℕ) : ℝ) ≤ 2 * (R : ℝ) / (L1 : ℝ) := by
        rw [le_div_iff₀ hL1R_pos]
        have : 2 * R / L1 * L1 ≤ 2 * R := Nat.div_mul_le_self _ _
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ (R : ℝ) / (L1 : ℝ) := by
        rw [one_le_div hL1R_pos]
        exact_mod_cast hL1_gt
      have h3 : 2 * (R : ℝ) / (L1 : ℝ) + (R : ℝ) / (L1 : ℝ) = 3 * (R : ℝ) / (L1 : ℝ) := by ring
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hS1_real : (S1.card : ℝ) ≤ 12 * (R : ℝ) ^ 2 / (g : ℝ) := by
      have hcast : (S1.card : ℝ) ≤ (2 * (Kmax : ℝ)) * ((2 * R / L1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast hS1_card
      have hD_ge_g : (g : ℝ) ≤ (D : ℝ) := by exact_mod_cast hg_le_D
      calc (S1.card : ℝ)
          ≤ (2 * (2 * (L1 : ℝ) * (R : ℝ) / (D : ℝ))) * (3 * (R : ℝ) / (L1 : ℝ)) := by
            refine hcast.trans (mul_le_mul (by linarith) hfib_le (by positivity) (by positivity))
        _ = 12 * (R : ℝ) ^ 2 / (D : ℝ) := by
            field_simp [hL1R_pos.ne', hDR_pos.ne']
            ring
        _ ≤ 12 * (R : ℝ) ^ 2 / (g : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hgR_pos hD_ge_g
    have hS0_real : (S0.card : ℝ) ≤ 280 * (R : ℝ) / (g : ℝ) ^ ((1 : ℝ) / 4) := by
      have hcast : (S0.card : ℝ) ≤ 2 * ((R / L1 : ℕ) : ℝ) := by exact_mod_cast hS0_card
      have hdiv : ((R / L1 : ℕ) : ℝ) ≤ (R : ℝ) / (L1 : ℝ) := by
        rw [le_div_iff₀ hL1R_pos]
        exact_mod_cast Nat.div_mul_le_self R L1
      have hg4_pos : 0 < (g : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hgR_pos _
      calc (S0.card : ℝ)
          ≤ 2 * ((R : ℝ) / (L1 : ℝ)) := by linarith
        _ ≤ 280 * (R : ℝ) / (g : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [le_div_iff₀ hg4_pos]
            have : 2 * ((R : ℝ) / (L1 : ℝ)) * (g : ℝ) ^ ((1 : ℝ) / 4) ≤
                2 * ((R : ℝ) / (L1 : ℝ)) * (140 * (L1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hL1_ge (by positivity)
            have hsimp : 2 * ((R : ℝ) / (L1 : ℝ)) * (140 * (L1 : ℝ)) = 280 * (R : ℝ) := by
              field_simp [hL1R_pos.ne']
              ring
            linarith
    have hsplitR : (S.card : ℝ) = (S0.card : ℝ) + (S1.card : ℝ) := by exact_mod_cast hcard_split
    linarith

/-! ### Part 4: Finite dyadic shell sums (uniform for all `x > 0`) -/

private lemma geom_sum_four_inv (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have hnn : 0 ≤ (1 / 4 : ℝ) ^ K := by positivity
  have heq : ((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) := by ring
  linarith

private lemma geom_sum_eight_inv (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 8 : ℝ) ^ k ≤ 8 / 7 := by
  rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
  have hnn : 0 ≤ (1 / 8 : ℝ) ^ K := by positivity
  have heq : ((1 / 8 : ℝ) ^ K - 1) / (1 / 8 - 1) = (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ K) := by ring
  linarith

private lemma two_pow_four_eq_four_sq (n : ℕ) :
    ((2 : ℝ) ^ n) ^ 4 = (4 : ℝ) ^ n * (4 : ℝ) ^ n := by
  rw [← mul_pow]
  have h16 : (4 : ℝ) * 4 = (2 : ℝ) ^ 4 := by norm_num
  rw [h16, ← pow_mul, mul_comm n 4, pow_mul]

private lemma two_pow_four_eq_two_mul_eight (n : ℕ) :
    ((2 : ℝ) ^ n) ^ 4 = (2 : ℝ) ^ n * (8 : ℝ) ^ n := by
  rw [← mul_pow]
  have h16 : (2 : ℝ) * 8 = (2 : ℝ) ^ 4 := by norm_num
  rw [h16, ← pow_mul, mul_comm n 4, pow_mul]

private lemma dyadic_sum_four_le (M : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.range M, (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤ 4 * x ^ 2 := by
  have hterm : ∀ n, (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤ x ^ 4 * (1 / 4 : ℝ) ^ n := by
    intro n
    have h2p : (0 : ℝ) < (2 : ℝ) ^ n / x := by positivity
    have hden : ((2 : ℝ) ^ n / x) ^ 4 ≤ (1 + (2 : ℝ) ^ n / x) ^ 4 :=
      pow_le_pow_left₀ h2p.le (by linarith) 4
    have hstep : (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤
        (4 : ℝ) ^ n / ((2 : ℝ) ^ n / x) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have heq : (4 : ℝ) ^ n / ((2 : ℝ) ^ n / x) ^ 4 = x ^ 4 * (1 / 4 : ℝ) ^ n := by
      rw [div_pow, div_div_eq_mul_div, two_pow_four_eq_four_sq]
      have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
      rw [one_div, inv_pow]
      field_simp [h4n]
    linarith
  by_cases hx1 : x < 1
  · calc ∑ n ∈ Finset.range M, (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4
        ≤ ∑ n ∈ Finset.range M, x ^ 4 * (1 / 4 : ℝ) ^ n := Finset.sum_le_sum fun n _ => hterm n
      _ = x ^ 4 * ∑ n ∈ Finset.range M, (1 / 4 : ℝ) ^ n := (Finset.mul_sum ..).symm
      _ ≤ x ^ 4 * (4 / 3) := mul_le_mul_of_nonneg_left (geom_sum_four_inv M) (by positivity)
      _ ≤ 4 * x ^ 2 := by
          have hsq1 : x ^ 2 ≤ 1 := by nlinarith
          have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
          linarith [sq_nonneg x]
  · push Not at hx1
    let m : ℕ := Nat.log 2 (Nat.floor x)
    have hfl_pos : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx1)
    have h2m_le : (2 : ℝ) ^ m ≤ x := by
      have hnat : 2 ^ m ≤ Nat.floor x := Nat.pow_log_le_self 2 (by omega)
      have hR : (2 : ℝ) ^ m ≤ (Nat.floor x : ℝ) := by exact_mod_cast hnat
      exact hR.trans (Nat.floor_le hx.le)
    have hx_lt_2m1 : x < (2 : ℝ) ^ (m + 1) := by
      have hnat : Nat.floor x < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hR : (Nat.floor x : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hnat
      exact (Nat.lt_floor_add_one x).trans_le hR
    have hsplit :
        ∑ n ∈ Finset.range M, (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 =
          (∑ n ∈ (Finset.range M).filter (· ≤ m), (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) +
          (∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m),
            (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hlow :
        ∑ n ∈ (Finset.range M).filter (· ≤ m), (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤
          (4 / 3 : ℝ) * x ^ 2 := by
      calc ∑ n ∈ (Finset.range M).filter (· ≤ m), (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4
          ≤ ∑ n ∈ (Finset.range M).filter (· ≤ m), (4 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun n _ => ?_
            have h1le : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ n / x) ^ 4 :=
              one_le_pow₀ (le_add_of_nonneg_right (by positivity))
            exact div_le_self (by positivity) h1le
        _ ≤ ∑ n ∈ Finset.range (m + 1), (4 : ℝ) ^ n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro n hn
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hn).2)
        _ = ((4 : ℝ) ^ (m + 1) - 1) / (4 - 1) := geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) (m + 1)
        _ ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ m := by
            have : ((4 : ℝ) ^ (m + 1) - 1) / (4 - 1) = (4 / 3 : ℝ) * (4 : ℝ) ^ m - 1 / 3 := by
              rw [pow_succ]; ring
            linarith
        _ = (4 / 3 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
            have : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [this]
        _ ≤ (4 / 3 : ℝ) * x ^ 2 := by
            have : ((2 : ℝ) ^ m) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) h2m_le 2
            linarith
    have hhigh :
        ∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m),
          (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤ (4 / 3 : ℝ) * x ^ 2 := by
      calc ∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m),
              (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4
          ≤ ∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m), x ^ 4 * (1 / 4 : ℝ) ^ n :=
            Finset.sum_le_sum fun n _ => hterm n
        _ ≤ ∑ k ∈ Finset.range M, x ^ 4 * (1 / 4 : ℝ) ^ (m + 1 + k) := by
            have hsub :
                (Finset.range M).filter (fun n => ¬ n ≤ m) ⊆
                  (Finset.range M).image (fun k => m + 1 + k) := by
              intro n hn
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hn ⊢
              exact ⟨n - (m + 1), by omega, by omega⟩
            calc ∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m), x ^ 4 * (1 / 4 : ℝ) ^ n
                ≤ ∑ n ∈ (Finset.range M).image (fun k => m + 1 + k), x ^ 4 * (1 / 4 : ℝ) ^ n :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ = ∑ k ∈ Finset.range M, x ^ 4 * (1 / 4 : ℝ) ^ (m + 1 + k) :=
                  Finset.sum_image (fun a _ b _ hab => by omega)
        _ = x ^ 4 * (1 / 4 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range M, (1 / 4 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_add]; ring
        _ ≤ x ^ 4 * (1 / 4 : ℝ) ^ (m + 1) * (4 / 3) :=
            mul_le_mul_of_nonneg_left (geom_sum_four_inv M) (by positivity)
        _ ≤ (4 / 3 : ℝ) * x ^ 2 := by
            have hsq : x ^ 2 ≤ (4 : ℝ) ^ (m + 1) := by
              have : x ^ 2 ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 := pow_le_pow_left₀ hx.le hx_lt_2m1.le 2
              have heq : ((2 : ℝ) ^ (m + 1)) ^ 2 = (4 : ℝ) ^ (m + 1) := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              linarith
            have h4pos : (0 : ℝ) < (4 : ℝ) ^ (m + 1) := by positivity
            have hdiv1 : x ^ 4 * (1 / 4 : ℝ) ^ (m + 1) ≤ x ^ 2 := by
              rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h4pos]
              have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_left hsq (sq_nonneg x)
            linarith
    linarith [sq_nonneg x]

private lemma dyadic_sum_two_le (M : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.range M, (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤ 4 * x := by
  have hterm : ∀ n, (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤ x ^ 4 * (1 / 8 : ℝ) ^ n := by
    intro n
    have h2p : (0 : ℝ) < (2 : ℝ) ^ n / x := by positivity
    have hden : ((2 : ℝ) ^ n / x) ^ 4 ≤ (1 + (2 : ℝ) ^ n / x) ^ 4 :=
      pow_le_pow_left₀ h2p.le (by linarith) 4
    have hstep : (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤
        (2 : ℝ) ^ n / ((2 : ℝ) ^ n / x) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have heq : (2 : ℝ) ^ n / ((2 : ℝ) ^ n / x) ^ 4 = x ^ 4 * (1 / 8 : ℝ) ^ n := by
      rw [div_pow, div_div_eq_mul_div, two_pow_four_eq_two_mul_eight]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h8n : (8 : ℝ) ^ n ≠ 0 := by positivity
      rw [one_div, inv_pow]
      field_simp [h2n, h8n]
    linarith
  by_cases hx1 : x < 1
  · calc ∑ n ∈ Finset.range M, (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4
        ≤ ∑ n ∈ Finset.range M, x ^ 4 * (1 / 8 : ℝ) ^ n := Finset.sum_le_sum fun n _ => hterm n
      _ = x ^ 4 * ∑ n ∈ Finset.range M, (1 / 8 : ℝ) ^ n := (Finset.mul_sum ..).symm
      _ ≤ x ^ 4 * (8 / 7) := mul_le_mul_of_nonneg_left (geom_sum_eight_inv M) (by positivity)
      _ ≤ 4 * x := by
          have hsq1 : x ^ 2 ≤ 1 := by nlinarith
          have hcube1 : x ^ 3 ≤ 1 := by nlinarith
          have : x ^ 4 ≤ x := by nlinarith
          linarith
  · push Not at hx1
    let m : ℕ := Nat.log 2 (Nat.floor x)
    have hfl_pos : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx1)
    have h2m_le : (2 : ℝ) ^ m ≤ x := by
      have hnat : 2 ^ m ≤ Nat.floor x := Nat.pow_log_le_self 2 (by omega)
      have hR : (2 : ℝ) ^ m ≤ (Nat.floor x : ℝ) := by exact_mod_cast hnat
      exact hR.trans (Nat.floor_le hx.le)
    have hx_lt_2m1 : x < (2 : ℝ) ^ (m + 1) := by
      have hnat : Nat.floor x < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hR : (Nat.floor x : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hnat
      exact (Nat.lt_floor_add_one x).trans_le hR
    have hsplit :
        ∑ n ∈ Finset.range M, (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 =
          (∑ n ∈ (Finset.range M).filter (· ≤ m), (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) +
          (∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m),
            (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hlow :
        ∑ n ∈ (Finset.range M).filter (· ≤ m), (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤ 2 * x := by
      calc ∑ n ∈ (Finset.range M).filter (· ≤ m), (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4
          ≤ ∑ n ∈ (Finset.range M).filter (· ≤ m), (2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun n _ => ?_
            have h1le : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ n / x) ^ 4 :=
              one_le_pow₀ (le_add_of_nonneg_right (by positivity))
            exact div_le_self (by positivity) h1le
        _ ≤ ∑ n ∈ Finset.range (m + 1), (2 : ℝ) ^ n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro n hn
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hn).2)
        _ = ((2 : ℝ) ^ (m + 1) - 1) / (2 - 1) := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (m + 1)
        _ ≤ 2 * (2 : ℝ) ^ m := by
            have : ((2 : ℝ) ^ (m + 1) - 1) / (2 - 1) = 2 * (2 : ℝ) ^ m - 1 := by
              rw [pow_succ]; ring
            linarith
        _ ≤ 2 * x := by linarith
    have hhigh :
        ∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m),
          (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4 ≤ (8 / 7 : ℝ) * x := by
      calc ∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m),
              (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4
          ≤ ∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m), x ^ 4 * (1 / 8 : ℝ) ^ n :=
            Finset.sum_le_sum fun n _ => hterm n
        _ ≤ ∑ k ∈ Finset.range M, x ^ 4 * (1 / 8 : ℝ) ^ (m + 1 + k) := by
            have hsub :
                (Finset.range M).filter (fun n => ¬ n ≤ m) ⊆
                  (Finset.range M).image (fun k => m + 1 + k) := by
              intro n hn
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hn ⊢
              exact ⟨n - (m + 1), by omega, by omega⟩
            calc ∑ n ∈ (Finset.range M).filter (fun n => ¬ n ≤ m), x ^ 4 * (1 / 8 : ℝ) ^ n
                ≤ ∑ n ∈ (Finset.range M).image (fun k => m + 1 + k), x ^ 4 * (1 / 8 : ℝ) ^ n :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ = ∑ k ∈ Finset.range M, x ^ 4 * (1 / 8 : ℝ) ^ (m + 1 + k) :=
                  Finset.sum_image (fun a _ b _ hab => by omega)
        _ = x ^ 4 * (1 / 8 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range M, (1 / 8 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_add]; ring
        _ ≤ x ^ 4 * (1 / 8 : ℝ) ^ (m + 1) * (8 / 7) :=
            mul_le_mul_of_nonneg_left (geom_sum_eight_inv M) (by positivity)
        _ ≤ (8 / 7 : ℝ) * x := by
            have hcube : x ^ 3 ≤ (8 : ℝ) ^ (m + 1) := by
              have : x ^ 3 ≤ ((2 : ℝ) ^ (m + 1)) ^ 3 := pow_le_pow_left₀ hx.le hx_lt_2m1.le 3
              have heq : ((2 : ℝ) ^ (m + 1)) ^ 3 = (8 : ℝ) ^ (m + 1) := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              linarith
            have h8pos : (0 : ℝ) < (8 : ℝ) ^ (m + 1) := by positivity
            have hdiv1 : x ^ 4 * (1 / 8 : ℝ) ^ (m + 1) ≤ x := by
              rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h8pos]
              have : x ^ 4 = x * x ^ 3 := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_left hcube hx.le
            linarith
    linarith [sq_nonneg x]

private lemma lattice_finset_sum_le {g α : ℕ} (hg : 1 ≤ g) (hα : α ∈ rootsB2 g)
    {x : ℝ} (hx : 0 < x) (s : Finset (ℤ × ℤ))
    (hs : ∀ v ∈ s, v ≠ (0, 0) ∧ (g : ℤ) ∣ v.1 - (α : ℤ) * v.2) :
    ∑ v ∈ s, (1 : ℝ) / (1 + (linf v : ℝ) / x) ^ 4 ≤
      192 * x ^ 2 / (g : ℝ) + 2240 * x / (g : ℝ) ^ ((1 : ℝ) / 4) := by
  classical
  let M : ℕ := s.sup linf + 1
  have hmaps : ∀ v ∈ s, Nat.log 2 (linf v) ∈ Finset.range M := by
    intro v hv
    rw [Finset.mem_range]
    have hlv : linf v ≤ s.sup linf := Finset.le_sup (f := linf) hv
    have hlog : Nat.log 2 (linf v) ≤ linf v := Nat.log_le_self 2 (linf v)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell : ∀ n ∈ Finset.range M,
      ∑ v ∈ s.filter (fun v => Nat.log 2 (linf v) = n),
          (1 : ℝ) / (1 + (linf v : ℝ) / x) ^ 4 ≤
        (48 / (g : ℝ)) * ((4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) +
        (560 / (g : ℝ) ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) := by
    intro n _
    let sh := s.filter (fun v => Nat.log 2 (linf v) = n)
    have hterm_le : ∀ v ∈ sh,
        (1 : ℝ) / (1 + (linf v : ℝ) / x) ^ 4 ≤ (1 : ℝ) / (1 + (2 : ℝ) ^ n / x) ^ 4 := by
      intro v hv
      have hv_s : v ∈ s := (Finset.mem_filter.mp hv).1
      have hlog : Nat.log 2 (linf v) = n := (Finset.mem_filter.mp hv).2
      have hpos : 0 < linf v := (linf_pos_iff v).mpr (hs v hv_s).1
      have h2n : 2 ^ n ≤ linf v := hlog ▸ Nat.pow_log_le_self 2 hpos.ne'
      have h2nR : (2 : ℝ) ^ n ≤ (linf v : ℝ) := by exact_mod_cast h2n
      have hden_pos : 0 < (1 + (2 : ℝ) ^ n / x) ^ 4 := by positivity
      have hden_le : (1 + (2 : ℝ) ^ n / x) ^ 4 ≤ (1 + (linf v : ℝ) / x) ^ 4 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 4
        have : (2 : ℝ) ^ n / x ≤ (linf v : ℝ) / x := div_le_div_of_nonneg_right h2nR hx.le
        linarith
      exact one_div_le_one_div_of_le hden_pos hden_le
    let R : ℕ := 2 ^ (n + 1)
    let box : Finset (ℤ × ℤ) :=
      (Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ))
    let Sball : Finset (ℤ × ℤ) :=
      box.filter (fun v => v ≠ (0, 0) ∧ (g : ℤ) ∣ v.1 - (α : ℤ) * v.2)
    have hsh_sub : sh ⊆ Sball := by
      intro v hv
      have hv_s : v ∈ s := (Finset.mem_filter.mp hv).1
      have hlog : Nat.log 2 (linf v) = n := (Finset.mem_filter.mp hv).2
      have hlt : linf v < R := by
        dsimp only [R]; rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have h1 : v.1.natAbs ≤ R := le_trans (le_max_left _ _) hlt.le
      have h2 : v.2.natAbs ≤ R := le_trans (le_max_right _ _) hlt.le
      simp only [Sball, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hs v hv_s⟩
    have hcard_le : (sh.card : ℝ) ≤
        48 * (4 : ℝ) ^ n / (g : ℝ) + 560 * (2 : ℝ) ^ n / (g : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (sh.card : ℝ) ≤ (Sball.card : ℝ) := by exact_mod_cast Finset.card_le_card hsh_sub
      have h2 := card_lattice_ball_le (R := R) hg hα
      dsimp only at h2
      have hR_eq : (R : ℝ) = 2 * (2 : ℝ) ^ n := by
        dsimp only [R]; rw [pow_succ]; push_cast; ring
      have hR2_eq : (R : ℝ) ^ 2 = 4 * (4 : ℝ) ^ n := by
        rw [hR_eq]
        have : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith [show (2 * (2 : ℝ) ^ n) ^ 2 = 4 * ((2 : ℝ) ^ n) ^ 2 by ring]
      rw [hR2_eq, hR_eq] at h2
      have hsimp :
          12 * (4 * (4 : ℝ) ^ n) / (g : ℝ) + 280 * (2 * (2 : ℝ) ^ n) / (g : ℝ) ^ ((1 : ℝ) / 4) =
            48 * (4 : ℝ) ^ n / (g : ℝ) + 560 * (2 : ℝ) ^ n / (g : ℝ) ^ ((1 : ℝ) / 4) := by ring
      linarith
    have hsum_le :
        ∑ v ∈ sh, (1 : ℝ) / (1 + (linf v : ℝ) / x) ^ 4 ≤
          (sh.card : ℝ) * ((1 : ℝ) / (1 + (2 : ℝ) ^ n / x) ^ 4) := by
      calc ∑ v ∈ sh, (1 : ℝ) / (1 + (linf v : ℝ) / x) ^ 4
          ≤ ∑ _v ∈ sh, (1 : ℝ) / (1 + (2 : ℝ) ^ n / x) ^ 4 := Finset.sum_le_sum hterm_le
        _ = (sh.card : ℝ) * ((1 : ℝ) / (1 + (2 : ℝ) ^ n / x) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hden_nn : 0 ≤ (1 : ℝ) / (1 + (2 : ℝ) ^ n / x) ^ 4 := by positivity
    calc ∑ v ∈ sh, (1 : ℝ) / (1 + (linf v : ℝ) / x) ^ 4
        ≤ (48 * (4 : ℝ) ^ n / (g : ℝ) + 560 * (2 : ℝ) ^ n / (g : ℝ) ^ ((1 : ℝ) / 4)) *
            ((1 : ℝ) / (1 + (2 : ℝ) ^ n / x) ^ 4) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le hden_nn)
      _ = (48 / (g : ℝ)) * ((4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) +
          (560 / (g : ℝ) ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) := by
          ring
  calc ∑ n ∈ Finset.range M,
          ∑ v ∈ s.filter (fun v => Nat.log 2 (linf v) = n),
            (1 : ℝ) / (1 + (linf v : ℝ) / x) ^ 4
      ≤ ∑ n ∈ Finset.range M,
          ((48 / (g : ℝ)) * ((4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) +
           (560 / (g : ℝ) ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4)) :=
        Finset.sum_le_sum hshell
    _ = (48 / (g : ℝ)) * (∑ n ∈ Finset.range M, (4 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) +
        (560 / (g : ℝ) ^ ((1 : ℝ) / 4)) *
          (∑ n ∈ Finset.range M, (2 : ℝ) ^ n / (1 + (2 : ℝ) ^ n / x) ^ 4) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (48 / (g : ℝ)) * (4 * x ^ 2) + (560 / (g : ℝ) ^ ((1 : ℝ) / 4)) * (4 * x) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (dyadic_sum_four_le M hx) (by positivity))
          (mul_le_mul_of_nonneg_left (dyadic_sum_two_le M hx) (by positivity))
    _ = 192 * x ^ 2 / (g : ℝ) + 2240 * x / (g : ℝ) ^ ((1 : ℝ) / 4) := by ring

/-! ### Part 5: Conjunct 3 parameterized by `Kd_global_bound` -/

theorem conjunct3_of_Kd_bound
    (hKd : ∃ K : ℕ, ∀ (N d : ℕ) (h : ℤ × ℤ),
      1 ≤ N → 1 ≤ d → Nat.Coprime d (Lbad N) → h ≠ (0, 0) →
      let g0 : ℕ := d.gcd (h.1.natAbs.gcd h.2.natAbs)
      let g2 : ℕ := (d / g0).gcd (B2 (h.1 / (g0 : ℤ)) (h.2 / (g0 : ℤ))).natAbs
      ‖Kd d N h‖ ≤
        ((d.divisors.card : ℝ) ^ K) * Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4)) :
    ∀ (W : SchwartzMap (ℝ × ℝ) ℂ) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (N d : ℕ) (H : ℝ),
          1 ≤ N → 1 ≤ d → Nat.Coprime d (Lbad N) → 1 ≤ H →
          (∑' h : ℤ × ℤ, if h = (0, 0) then (0 : ℝ) else
            ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h‖) ≤
            C * (d : ℝ) ^ ε * (H ^ 2 + H) := by
  classical
  obtain ⟨K, hKd_bound⟩ := hKd
  intro W ε hε
  obtain ⟨MW, hMW_pos, hMW⟩ := schwartz_fourth_decay W
  let ε' : ℝ := ε / ((K + 4 : ℕ) : ℝ)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨Cτ, hCτ_pos, hCτ⟩ := Conjectures.Goldbach.DivisorCountSubpower ε' hε'
  let C : ℝ := 2240 * MW * Cτ ^ (K + 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N d H hN hd hcop hH => ?_⟩
  have hH_pos : 0 < H := by linarith
  have hd_pos : 0 < d := by omega
  have hcop6 : Nat.Coprime d (6 * 11 * 59 * 577) :=
    hcop.coprime_dvd_right ⟨N, by unfold Lbad; ring⟩
  have hfn_nn : (0 : ℤ × ℤ → ℝ) ≤
      fun h : ℤ × ℤ =>
        if h = (0, 0) then (0 : ℝ) else ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h‖ := by
    intro h
    dsimp only
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  refine Real.tsum_le_of_sum_le hfn_nn fun u => ?_
  let term (g0 g2 α : ℕ) (h : ℤ × ℤ) : ℝ :=
    if h ≠ (0, 0) ∧ (g0 : ℤ) ∣ h.1 ∧ (g0 : ℤ) ∣ h.2 ∧
        (g2 : ℤ) ∣ (h.1 / (g0 : ℤ)) - (α : ℤ) * (h.2 / (g0 : ℤ)) then
      (1 : ℝ) / (1 + (linf h : ℝ) / H) ^ 4
    else 0
  have hpt : ∀ h ∈ u,
      (if h = (0, 0) then (0 : ℝ) else ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h‖) ≤
        ((d.divisors.card : ℝ) ^ K * MW) *
          ∑ g0 ∈ d.divisors, ∑ g2 ∈ (d / g0).divisors, ∑ α ∈ rootsB2 g2,
            Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2 α h := by
    intro h _
    by_cases hh0 : h = (0, 0)
    · simp only [hh0, ↓reduceIte]
      refine mul_nonneg (by positivity) ?_
      refine Finset.sum_nonneg fun g0 _ => Finset.sum_nonneg fun g2 _ =>
        Finset.sum_nonneg fun α _ => mul_nonneg (by positivity) ?_
      dsimp only [term]
      split_ifs <;> positivity
    · simp only [hh0, ↓reduceIte, norm_mul]
      let g0 : ℕ := d.gcd (h.1.natAbs.gcd h.2.natAbs)
      have hg0_dvd_d : g0 ∣ d := Nat.gcd_dvd_left _ _
      have hg0_pos : 1 ≤ g0 := Nat.pos_of_dvd_of_pos hg0_dvd_d hd_pos
      have hg0_mem : g0 ∈ d.divisors := Nat.mem_divisors.mpr ⟨hg0_dvd_d, hd_pos.ne'⟩
      have hg0_dvd1 : (g0 : ℤ) ∣ h.1 :=
        Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      have hg0_dvd2 : (g0 : ℤ) ∣ h.2 :=
        Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      let h1' : ℤ := h.1 / (g0 : ℤ)
      let h2' : ℤ := h.2 / (g0 : ℤ)
      let g2 : ℕ := (d / g0).gcd (B2 h1' h2').natAbs
      have hd_g0_pos : 0 < d / g0 := Nat.div_pos (Nat.le_of_dvd hd_pos hg0_dvd_d) hg0_pos
      have hg2_dvd_dg0 : g2 ∣ d / g0 := Nat.gcd_dvd_left _ _
      have hg2_pos : 1 ≤ g2 := Nat.pos_of_dvd_of_pos hg2_dvd_dg0 hd_g0_pos
      have hg2_mem : g2 ∈ (d / g0).divisors := Nat.mem_divisors.mpr ⟨hg2_dvd_dg0, hd_g0_pos.ne'⟩
      have hg2_dvd_d : g2 ∣ d := dvd_trans hg2_dvd_dg0 (Nat.div_dvd_of_dvd hg0_dvd_d)
      have hg2_bad : Nat.Coprime g2 (6 * 11 * 59 * 577) := hcop6.coprime_dvd_left hg2_dvd_d
      have hprim_g2 : Nat.Coprime g2 (h1'.natAbs.gcd h2'.natAbs) := by
        have h1eq : h.1.natAbs = g0 * h1'.natAbs := by
          have := Int.mul_ediv_cancel' hg0_dvd1
          have habs := congrArg Int.natAbs this
          simpa [Int.natAbs_mul] using habs.symm
        have h2eq : h.2.natAbs = g0 * h2'.natAbs := by
          have := Int.mul_ediv_cancel' hg0_dvd2
          have habs := congrArg Int.natAbs this
          simpa [Int.natAbs_mul] using habs.symm
        have hcop_dg0 : Nat.Coprime (d / g0) (h1'.natAbs.gcd h2'.natAbs) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hmul_g0 :
              g0 * ((d / g0).gcd (h1'.natAbs.gcd h2'.natAbs)) =
                (g0 * (d / g0)).gcd (g0 * (h1'.natAbs.gcd h2'.natAbs)) :=
            (Nat.gcd_mul_left g0 _ _).symm
          have hd_eq : g0 * (d / g0) = d := Nat.mul_div_cancel' hg0_dvd_d
          have hgcd_eq : g0 * (h1'.natAbs.gcd h2'.natAbs) = h.1.natAbs.gcd h.2.natAbs := by
            rw [← Nat.gcd_mul_left, ← h1eq, ← h2eq]
          rw [hd_eq, hgcd_eq] at hmul_g0
          have h1 : g0 * ((d / g0).gcd (h1'.natAbs.gcd h2'.natAbs)) = g0 * 1 := by
            rw [hmul_g0, mul_one]
          exact Nat.eq_of_mul_eq_mul_left hg0_pos h1
        exact hcop_dg0.coprime_dvd_left hg2_dvd_dg0
      have hg2_dvd_B2 : (g2 : ℤ) ∣ B2 h1' h2' :=
        Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      obtain ⟨α, hα_mem, hα_lin⟩ := exists_rootB2_of_coprime hg2_pos hg2_bad hprim_g2 hg2_dvd_B2
      have hterm_eq : term g0 g2 α h = (1 : ℝ) / (1 + (linf h : ℝ) / H) ^ 4 := by
        change (g2 : ℤ) ∣ h.1 / (g0 : ℤ) - (α : ℤ) * (h.2 / (g0 : ℤ)) at hα_lin
        dsimp only [term]
        simp [hh0, hg0_dvd1, hg0_dvd2, hα_lin]
      have hsingle :
          Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2 α h ≤
            ∑ g0' ∈ d.divisors, ∑ g2' ∈ (d / g0').divisors, ∑ α' ∈ rootsB2 g2',
              Real.sqrt (g0' : ℝ) * (g2' : ℝ) ^ ((1 : ℝ) / 4) * term g0' g2' α' h := by
        have hnn_term : ∀ (g0' g2' α' : ℕ),
            0 ≤ Real.sqrt (g0' : ℝ) * (g2' : ℝ) ^ ((1 : ℝ) / 4) * term g0' g2' α' h := by
          intro g0' g2' α'
          refine mul_nonneg (by positivity) ?_
          dsimp only [term]; split_ifs <;> positivity
        have h1 :
            Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2 α h ≤
              ∑ α' ∈ rootsB2 g2,
                Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2 α' h :=
          Finset.single_le_sum (fun α' _ => hnn_term g0 g2 α') hα_mem
        have h2 :
            (∑ α' ∈ rootsB2 g2,
                Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2 α' h) ≤
              ∑ g2' ∈ (d / g0).divisors, ∑ α' ∈ rootsB2 g2',
                Real.sqrt (g0 : ℝ) * (g2' : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2' α' h :=
          Finset.single_le_sum
            (fun g2' _ => Finset.sum_nonneg fun α' _ => hnn_term g0 g2' α') hg2_mem
        have h3 :
            (∑ g2' ∈ (d / g0).divisors, ∑ α' ∈ rootsB2 g2',
                Real.sqrt (g0 : ℝ) * (g2' : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2' α' h) ≤
              ∑ g0' ∈ d.divisors, ∑ g2' ∈ (d / g0').divisors, ∑ α' ∈ rootsB2 g2',
                Real.sqrt (g0' : ℝ) * (g2' : ℝ) ^ ((1 : ℝ) / 4) * term g0' g2' α' h :=
          Finset.single_le_sum
            (fun g0' _ => Finset.sum_nonneg fun g2' _ =>
              Finset.sum_nonneg fun α' _ => hnn_term g0' g2' α') hg0_mem
        exact h1.trans (h2.trans h3)
      have hW_bd := hMW H h hH_pos
      have hKd_bd := hKd_bound N d h hN hd hcop hh0
      dsimp only at hKd_bd
      calc ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H)‖ * ‖Kd d N h‖
          ≤ (MW / (1 + (linf h : ℝ) / H) ^ 4) *
              (((d.divisors.card : ℝ) ^ K) * Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul hW_bd hKd_bd (norm_nonneg _) (by positivity)
        _ = ((d.divisors.card : ℝ) ^ K * MW) *
              (Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2 α h) := by
            rw [hterm_eq]; ring
        _ ≤ ((d.divisors.card : ℝ) ^ K * MW) *
              ∑ g0' ∈ d.divisors, ∑ g2' ∈ (d / g0').divisors, ∑ α' ∈ rootsB2 g2',
                Real.sqrt (g0' : ℝ) * (g2' : ℝ) ^ ((1 : ℝ) / 4) * term g0' g2' α' h :=
            mul_le_mul_of_nonneg_left hsingle (by positivity)
  -- Bound the sum over `u` for each fixed triple `(g0, g2, α)`
  have htriple_bound : ∀ g0 ∈ d.divisors, ∀ g2 ∈ (d / g0).divisors, ∀ α ∈ rootsB2 g2,
      ∑ h ∈ u, Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2 α h ≤
        2240 * (H ^ 2 + H) := by
    intro g0 hg0 g2 hg2 α hα
    have hg0_dvd : g0 ∣ d := (Nat.mem_divisors.mp hg0).1
    have hg0_pos : 1 ≤ g0 := Nat.pos_of_dvd_of_pos hg0_dvd hd_pos
    have hd_g0_pos : 0 < d / g0 := Nat.div_pos (Nat.le_of_dvd hd_pos hg0_dvd) hg0_pos
    have hg2_dvd : g2 ∣ d / g0 := (Nat.mem_divisors.mp hg2).1
    have hg2_pos : 1 ≤ g2 := Nat.pos_of_dvd_of_pos hg2_dvd hd_g0_pos
    rw [← Finset.mul_sum]
    let u_good := u.filter (fun h => h ≠ (0, 0) ∧ (g0 : ℤ) ∣ h.1 ∧ (g0 : ℤ) ∣ h.2 ∧
      (g2 : ℤ) ∣ (h.1 / (g0 : ℤ)) - (α : ℤ) * (h.2 / (g0 : ℤ)))
    have hsum_filt :
        ∑ h ∈ u, term g0 g2 α h =
          ∑ h ∈ u_good, (1 : ℝ) / (1 + (linf h : ℝ) / H) ^ 4 := by
      dsimp only [term, u_good]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hsum_filt]
    let s_v : Finset (ℤ × ℤ) := u_good.image (fun h => (h.1 / (g0 : ℤ), h.2 / (g0 : ℤ)))
    have hg0R_pos : (0 : ℝ) < (g0 : ℝ) := by exact_mod_cast (by omega : 0 < g0)
    have hreindex :
        ∑ h ∈ u_good, (1 : ℝ) / (1 + (linf h : ℝ) / H) ^ 4 =
          ∑ v ∈ s_v, (1 : ℝ) / (1 + (linf v : ℝ) / (H / (g0 : ℝ))) ^ 4 := by
      symm
      dsimp only [s_v]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun h hh => ?_
        have hh_f := (Finset.mem_filter.mp hh).2
        have h1 : (g0 : ℤ) * (h.1 / (g0 : ℤ)) = h.1 := Int.mul_ediv_cancel' hh_f.2.1
        have h2 : (g0 : ℤ) * (h.2 / (g0 : ℤ)) = h.2 := Int.mul_ediv_cancel' hh_f.2.2.1
        have hlinf_eq : linf h = g0 * linf (h.1 / (g0 : ℤ), h.2 / (g0 : ℤ)) := by
          unfold linf
          conv_lhs => rw [← h1, ← h2]
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
        rw [hlinf_eq, Nat.cast_mul]
        congr 2
        field_simp [hH_pos.ne', hg0R_pos.ne']
      · intro a ha b hb heq
        have ha_f := (Finset.mem_filter.mp ha).2
        have hb_f := (Finset.mem_filter.mp hb).2
        have ha1 : (g0 : ℤ) * (a.1 / (g0 : ℤ)) = a.1 := Int.mul_ediv_cancel' ha_f.2.1
        have ha2 : (g0 : ℤ) * (a.2 / (g0 : ℤ)) = a.2 := Int.mul_ediv_cancel' ha_f.2.2.1
        have hb1 : (g0 : ℤ) * (b.1 / (g0 : ℤ)) = b.1 := Int.mul_ediv_cancel' hb_f.2.1
        have hb2 : (g0 : ℤ) * (b.2 / (g0 : ℤ)) = b.2 := Int.mul_ediv_cancel' hb_f.2.2.1
        have heq1 : a.1 / (g0 : ℤ) = b.1 / (g0 : ℤ) := congrArg Prod.fst heq
        have heq2 : a.2 / (g0 : ℤ) = b.2 / (g0 : ℤ) := congrArg Prod.snd heq
        exact Prod.ext (by rw [← ha1, heq1, hb1]) (by rw [← ha2, heq2, hb2])
    rw [hreindex]
    have hs_v : ∀ v ∈ s_v, v ≠ (0, 0) ∧ (g2 : ℤ) ∣ v.1 - (α : ℤ) * v.2 := by
      intro v hv
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hv
      have hh_f := (Finset.mem_filter.mp hh).2
      refine ⟨?_, hh_f.2.2.2⟩
      intro h0
      have h1 : h.1 / (g0 : ℤ) = 0 := congrArg Prod.fst h0
      have h2 : h.2 / (g0 : ℤ) = 0 := congrArg Prod.snd h0
      have hh1 : h.1 = 0 := by rw [← Int.mul_ediv_cancel' hh_f.2.1, h1, mul_zero]
      have hh2 : h.2 = 0 := by rw [← Int.mul_ediv_cancel' hh_f.2.2.1, h2, mul_zero]
      exact hh_f.1 (Prod.ext hh1 hh2)
    have hlat := lattice_finset_sum_le hg2_pos hα (div_pos hH_pos hg0R_pos) s_v hs_v
    have hg0_ge1 : (1 : ℝ) ≤ (g0 : ℝ) := by exact_mod_cast hg0_pos
    have hg2_ge1 : (1 : ℝ) ≤ (g2 : ℝ) := by exact_mod_cast hg2_pos
    have hg2R_pos : (0 : ℝ) < (g2 : ℝ) := by linarith
    have hsqrt_le : Real.sqrt (g0 : ℝ) ≤ (g0 : ℝ) := by
      have : Real.sqrt (g0 : ℝ) ≤ (g0 : ℝ) := by
        rw [Real.sqrt_le_iff]
        exact ⟨hg0R_pos.le, by nlinarith⟩
      exact this
    have hg2q_le : (g2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (g2 : ℝ) := by
      calc (g2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (g2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hg2_ge1 (by norm_num)
        _ = (g2 : ℝ) := Real.rpow_one _
    have hg2q_pos : 0 < (g2 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hg2R_pos _
    have hterm1 :
        Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) *
            (192 * (H / (g0 : ℝ)) ^ 2 / (g2 : ℝ)) ≤ 192 * H ^ 2 := by
      have hrew :
          Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) *
              (192 * (H / (g0 : ℝ)) ^ 2 / (g2 : ℝ)) =
            (192 * H ^ 2) * (Real.sqrt (g0 : ℝ) / (g0 : ℝ) ^ 2) *
              ((g2 : ℝ) ^ ((1 : ℝ) / 4) / (g2 : ℝ)) := by
        field_simp [hg0R_pos.ne', hg2R_pos.ne']
      rw [hrew]
      have hf1 : Real.sqrt (g0 : ℝ) / (g0 : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have hf2 : (g2 : ℝ) ^ ((1 : ℝ) / 4) / (g2 : ℝ) ≤ 1 :=
        (div_le_one hg2R_pos).mpr hg2q_le
      have hprod :
          (Real.sqrt (g0 : ℝ) / (g0 : ℝ) ^ 2) * ((g2 : ℝ) ^ ((1 : ℝ) / 4) / (g2 : ℝ)) ≤ 1 := by
        calc (Real.sqrt (g0 : ℝ) / (g0 : ℝ) ^ 2) * ((g2 : ℝ) ^ ((1 : ℝ) / 4) / (g2 : ℝ))
            ≤ 1 * 1 := mul_le_mul hf1 hf2 (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 192 * H ^ 2 by positivity)
      linarith
    have hterm2 :
        Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) *
            (2240 * (H / (g0 : ℝ)) / (g2 : ℝ) ^ ((1 : ℝ) / 4)) ≤ 2240 * H := by
      have hrew :
          Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) *
              (2240 * (H / (g0 : ℝ)) / (g2 : ℝ) ^ ((1 : ℝ) / 4)) =
            (2240 * H) * (Real.sqrt (g0 : ℝ) / (g0 : ℝ)) := by
        field_simp [hg0R_pos.ne', hg2q_pos.ne']
      rw [hrew]
      have hf1 : Real.sqrt (g0 : ℝ) / (g0 : ℝ) ≤ 1 := (div_le_one hg0R_pos).mpr hsqrt_le
      have := mul_le_mul_of_nonneg_left hf1 (show 0 ≤ 2240 * H by positivity)
      linarith
    calc Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) *
            ∑ v ∈ s_v, (1 : ℝ) / (1 + (linf v : ℝ) / (H / (g0 : ℝ))) ^ 4
        ≤ Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) *
            (192 * (H / (g0 : ℝ)) ^ 2 / (g2 : ℝ) +
             2240 * (H / (g0 : ℝ)) / (g2 : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hlat (by positivity)
      _ = Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) *
              (192 * (H / (g0 : ℝ)) ^ 2 / (g2 : ℝ)) +
          Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) *
              (2240 * (H / (g0 : ℝ)) / (g2 : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ 192 * H ^ 2 + 2240 * H := add_le_add hterm1 hterm2
      _ ≤ 2240 * (H ^ 2 + H) := by nlinarith [sq_nonneg H]
  -- Count triples `(g0, g2, α)` ≤ `d.divisors.card ^ 4`
  have htriple_count :
      (∑ g0 ∈ d.divisors, ∑ g2 ∈ (d / g0).divisors, ((rootsB2 g2).card : ℝ)) ≤
        (d.divisors.card : ℝ) ^ 4 := by
    have hnat :
        ∑ g0 ∈ d.divisors, ∑ g2 ∈ (d / g0).divisors, (rootsB2 g2).card ≤
          d.divisors.card ^ 4 := by
      calc ∑ g0 ∈ d.divisors, ∑ g2 ∈ (d / g0).divisors, (rootsB2 g2).card
          ≤ ∑ g0 ∈ d.divisors, ∑ _g2 ∈ (d / g0).divisors, d.divisors.card ^ 2 := by
            refine Finset.sum_le_sum fun g0 hg0 => Finset.sum_le_sum fun g2 hg2 => ?_
            have hg0_dvd : g0 ∣ d := (Nat.mem_divisors.mp hg0).1
            have hg0_pos : 1 ≤ g0 := Nat.pos_of_dvd_of_pos hg0_dvd hd_pos
            have hd_g0_pos : 0 < d / g0 := Nat.div_pos (Nat.le_of_dvd hd_pos hg0_dvd) hg0_pos
            have hg2_dvd_dg0 : g2 ∣ d / g0 := (Nat.mem_divisors.mp hg2).1
            have hg2_pos : 1 ≤ g2 := Nat.pos_of_dvd_of_pos hg2_dvd_dg0 hd_g0_pos
            have hg2_dvd_d : g2 ∣ d := dvd_trans hg2_dvd_dg0 (Nat.div_dvd_of_dvd hg0_dvd)
            have hg2_bad : Nat.Coprime g2 (6 * 11 * 59 * 577) := hcop6.coprime_dvd_left hg2_dvd_d
            have hdiv_le : g2.divisors.card ≤ d.divisors.card :=
              Finset.card_le_card (Nat.divisors_subset_of_dvd hd_pos.ne' hg2_dvd_d)
            exact (card_rootsB2_le_divisors_sq hg2_pos hg2_bad).trans (Nat.pow_le_pow_left hdiv_le 2)
        _ = ∑ g0 ∈ d.divisors, (d / g0).divisors.card * d.divisors.card ^ 2 := by
            refine Finset.sum_congr rfl fun g0 _ => by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ _g0 ∈ d.divisors, d.divisors.card * d.divisors.card ^ 2 := by
            refine Finset.sum_le_sum fun g0 hg0 => ?_
            have hg0_dvd : g0 ∣ d := (Nat.mem_divisors.mp hg0).1
            have hsub : (d / g0).divisors ⊆ d.divisors :=
              Nat.divisors_subset_of_dvd hd_pos.ne' (Nat.div_dvd_of_dvd hg0_dvd)
            exact Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ = d.divisors.card * (d.divisors.card * d.divisors.card ^ 2) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = d.divisors.card ^ 4 := by ring
    exact_mod_cast hnat
  -- Divisor bound `(d.divisors.card : ℝ) ^ (K + 4) ≤ Cτ ^ (K + 4) * d ^ ε`
  have hdiv_pow : (d.divisors.card : ℝ) ^ (K + 4) ≤ Cτ ^ (K + 4) * (d : ℝ) ^ ε := by
    have h1 := hCτ d hd_pos
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (K + 4)
    rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ε') (K + 4),
      ← Real.rpow_mul (Nat.cast_nonneg d)] at h2
    have hexp : ε' * ((K + 4 : ℕ) : ℝ) = ε := by
      dsimp only [ε']
      exact div_mul_cancel₀ ε (by positivity)
    rwa [hexp] at h2
  -- Final finite sum assembly
  calc ∑ h ∈ u,
          (if h = (0, 0) then (0 : ℝ) else ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h‖)
      ≤ ∑ h ∈ u, ((d.divisors.card : ℝ) ^ K * MW) *
          ∑ g0 ∈ d.divisors, ∑ g2 ∈ (d / g0).divisors, ∑ α ∈ rootsB2 g2,
            Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2 α h :=
        Finset.sum_le_sum hpt
    _ = ((d.divisors.card : ℝ) ^ K * MW) *
          ∑ g0 ∈ d.divisors, ∑ g2 ∈ (d / g0).divisors, ∑ α ∈ rootsB2 g2,
            ∑ h ∈ u, Real.sqrt (g0 : ℝ) * (g2 : ℝ) ^ ((1 : ℝ) / 4) * term g0 g2 α h := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g0 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g2 _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ((d.divisors.card : ℝ) ^ K * MW) *
          ∑ g0 ∈ d.divisors, ∑ g2 ∈ (d / g0).divisors, ∑ _α ∈ rootsB2 g2,
            (2240 * (H ^ 2 + H)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun g0 hg0 => Finset.sum_le_sum fun g2 hg2 =>
          Finset.sum_le_sum fun α hα => htriple_bound g0 hg0 g2 hg2 α hα
    _ = ((d.divisors.card : ℝ) ^ K * MW) *
          ((∑ g0 ∈ d.divisors, ∑ g2 ∈ (d / g0).divisors, ((rootsB2 g2).card : ℝ)) *
            (2240 * (H ^ 2 + H))) := by
        congr 1
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g0 _ => by rw [Finset.sum_mul]
    _ ≤ ((d.divisors.card : ℝ) ^ K * MW) *
          ((d.divisors.card : ℝ) ^ 4 * (2240 * (H ^ 2 + H))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right htriple_count (by positivity)) (by positivity)
    _ = (2240 * MW) * (d.divisors.card : ℝ) ^ (K + 4) * (H ^ 2 + H) := by
        rw [pow_add]; ring
    _ ≤ (2240 * MW) * (Cτ ^ (K + 4) * (d : ℝ) ^ ε) * (H ^ 2 + H) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv_pow (by positivity)) (by positivity)
    _ = C * (d : ℝ) ^ ε * (H ^ 2 + H) := by
        dsimp only [C]; ring

end SunHessianInflection
