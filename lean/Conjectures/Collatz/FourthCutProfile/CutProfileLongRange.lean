import Mathlib
import Conjectures.Collatz.FourthFibreDecay
import Conjectures.Collatz.FourthShortFibre
import Conjectures.Collatz.InverseSublinearBias


namespace CutProfile
open Finset

noncomputable def om : ℝ := (Real.sqrt 3 - 1) / 2
noncomputable def ga : ℝ := (2 + Real.sqrt 3) / 6
noncomputable def pb (k i : ℕ) : ℝ := (k.choose i : ℝ) * om ^ i * (1 - om) ^ (k - i)

theorem sqrt3_facts : Real.sqrt 3 ^ 2 = 3 ∧ 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨h3, ?_, ?_⟩ <;> nlinarith

theorem om_pos : 0 < om ∧ om < 1 := by
  obtain ⟨h3, h1, h2⟩ := sqrt3_facts
  unfold om; constructor <;> linarith

theorem om_var : om * (1 - om) ≤ 1 / 4 := by nlinarith [sq_nonneg (om - 1/2)]

theorem ga_om : ga * om ^ 2 = 1 / 12 ∧ ga * (1 - om) ^ 2 = 1 / 4 := by
  obtain ⟨h3, h1, h2⟩ := sqrt3_facts
  unfold ga om; constructor <;> nlinarith

theorem pb_sum (k : ℕ) : ∑ i ∈ range (k + 1), pb k i = 1 := by
  have h := add_pow om (1 - om) k
  rw [show om + (1 - om) = 1 by ring, one_pow] at h
  rw [h]; apply sum_congr rfl; intro i _; unfold pb; ring

theorem pb_nonneg (k i : ℕ) : 0 ≤ pb k i := by
  have h := om_pos; unfold pb
  have h1 : 0 ≤ 1 - om := by linarith
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.1.le _)) (pow_nonneg h1 _)

theorem pb_variance (k : ℕ) :
    ∑ i ∈ range (k + 1), ((i : ℝ) - k * om) ^ 2 * pb k i = k * om * (1 - om) := by
  have h := congrArg (Polynomial.eval om) (bernsteinPolynomial.variance ℝ k)
  simp [bernsteinPolynomial, Polynomial.eval_finsetSum] at h
  rw [← h]; apply sum_congr rfl; intro i _
  unfold pb
  ring

theorem window_card (k : ℕ) :
    (((range (k + 1)).filter (fun i : ℕ => ((i : ℝ) - k * om) ^ 2 ≤ k)).card : ℝ)
      ≤ 2 * Real.sqrt k + 1 := by
  set L := ⌈(k : ℝ) * om - Real.sqrt k⌉₊
  set m := ⌊2 * Real.sqrt k⌋₊
  have hsub : (range (k + 1)).filter (fun i : ℕ => ((i : ℝ) - k * om) ^ 2 ≤ k) ⊆ Icc L (L + m) := by
    intro i hi
    simp only [mem_filter] at hi
    have ha : |(i : ℝ) - k * om| ≤ Real.sqrt k := Real.abs_le_sqrt hi.2
    rw [abs_le] at ha
    have hL : L ≤ i := Nat.ceil_le.mpr (by linarith)
    have hL2 : (k : ℝ) * om - Real.sqrt k ≤ L := Nat.le_ceil _
    have hm : i - L ≤ m := by
      apply Nat.le_floor
      rw [Nat.cast_sub hL]; linarith
    simp only [mem_Icc]; omega
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hm : (m : ℝ) ≤ 2 * Real.sqrt k := Nat.floor_le (by positivity)
  have : ((L + m + 1 - L : ℕ) : ℝ) = m + 1 := by
    rw [show L + m + 1 - L = m + 1 by omega]; push_cast; ring
  calc _ ≤ ((L + m + 1 - L : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ _ := by rw [this]; linarith

theorem pb_sq_lower (k : ℕ) (hk : 1 ≤ k) :
    3 / (16 * Real.sqrt k) ≤ ∑ i ∈ range (k + 1), (pb k i) ^ 2 := by
  set W := (range (k + 1)).filter (fun i : ℕ => ((i : ℝ) - k * om) ^ 2 ≤ k)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 1 ≤ Real.sqrt k := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  -- mass outside the window
  have hout : (k : ℝ) * ∑ i ∈ (range (k + 1)).filter (fun i : ℕ => ¬ (((i : ℝ) - k * om) ^ 2 ≤ k)), pb k i
      ≤ k * om * (1 - om) := by
    rw [← pb_variance k, mul_sum]
    calc ∑ i ∈ (range (k + 1)).filter (fun i : ℕ => ¬ (((i : ℝ) - k * om) ^ 2 ≤ k)), (k : ℝ) * pb k i
        ≤ ∑ i ∈ (range (k + 1)).filter (fun i : ℕ => ¬ (((i : ℝ) - k * om) ^ 2 ≤ k)),
            ((i : ℝ) - k * om) ^ 2 * pb k i := by
          apply sum_le_sum; intro i hi
          simp only [mem_filter, not_le] at hi
          exact mul_le_mul_of_nonneg_right hi.2.le (pb_nonneg k i)
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro i _ _; exact mul_nonneg (sq_nonneg _) (pb_nonneg k i)
  have hsplit := sum_filter_add_sum_filter_not (range (k + 1))
    (fun i : ℕ => ((i : ℝ) - k * om) ^ 2 ≤ k) (pb k)
  rw [pb_sum] at hsplit
  have hout2 : ∑ i ∈ (range (k + 1)).filter (fun i : ℕ => ¬ (((i : ℝ) - k * om) ^ 2 ≤ k)), pb k i
      ≤ 1 / 4 := by
    have := om_var
    have h2 : (k : ℝ) * ∑ i ∈ (range (k + 1)).filter (fun i : ℕ => ¬ (((i : ℝ) - k * om) ^ 2 ≤ k)), pb k i
        ≤ k * (1 / 4) := by nlinarith
    exact le_of_mul_le_mul_left h2 hkpos
  have hin : 3 / 4 ≤ ∑ i ∈ W, pb k i := by linarith
  have hcs := sum_mul_sq_le_sq_mul_sq W (fun _ => (1 : ℝ)) (pb k)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard := window_card k
  have hW : ∑ i ∈ W, (pb k i) ^ 2 ≤ ∑ i ∈ range (k + 1), (pb k i) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)
  have hsq : (3 / 4 : ℝ) ^ 2 ≤ (∑ i ∈ W, pb k i) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num) hin
  have hpos : 0 < 16 * Real.sqrt k := by positivity
  rw [div_le_iff₀ hpos]
  have hcard3 : (W.card : ℝ) ≤ 3 * Real.sqrt k := by linarith
  have hS0 : 0 ≤ ∑ i ∈ W, (pb k i) ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith

theorem ga_pb_sq (k i : ℕ) (hi : i ≤ k) :
    ga ^ k * (pb k i) ^ 2 = ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i := by
  obtain ⟨h1, h2⟩ := ga_om
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold pb
  rw [Nat.add_sub_cancel_left]
  have e : ga ^ (i + j) * (((i + j).choose i : ℝ) * om ^ i * (1 - om) ^ j) ^ 2
      = ((i + j).choose i : ℝ) ^ 2 * (ga * om ^ 2) ^ i * (ga * (1 - om) ^ 2) ^ j := by
    generalize 1 - om = b
    rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  rw [e, h1, h2]
  field_simp
  have hA : (1 / 12 : ℝ) ^ i * 4 ^ i * 3 ^ i = 1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have hB : (1 / 4 : ℝ) ^ j * 4 ^ j = 1 := by
    rw [← mul_pow]; norm_num
  set C := (((i + j).choose i : ℕ) : ℝ)
  have h4 : ((2 : ℝ) ^ (i + j)) ^ 2 = 4 ^ i * 4 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, pow_add]; norm_num
  calc C ^ 2 * (1 / 12) ^ i * (1 / 4) ^ j * ((2 : ℝ) ^ (i + j)) ^ 2 * 3 ^ i
      = C ^ 2 * ((1 / 12 : ℝ) ^ i * 4 ^ i * 3 ^ i) * ((1 / 4 : ℝ) ^ j * 4 ^ j) := by rw [h4]; ring
    _ = C ^ 2 := by rw [hA, hB]; ring

/-- sum_i bin(k,i)^2 / 3^i ≥ (3/16) γ^k / √k -/
theorem bin_sq_lower (k : ℕ) (hk : 1 ≤ k) :
    ga ^ k * (3 / (16 * Real.sqrt k)) ≤ ∑ i ∈ range (k + 1), ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i := by
  have hg : 0 ≤ ga ^ k := by unfold ga; positivity
  calc ga ^ k * (3 / (16 * Real.sqrt k)) ≤ ga ^ k * ∑ i ∈ range (k + 1), (pb k i) ^ 2 :=
        mul_le_mul_of_nonneg_left (pb_sq_lower k hk) hg
    _ = _ := by
        rw [mul_sum]; apply sum_congr rfl; intro i hi
        exact ga_pb_sq k i (by simp at hi; omega)

end CutProfile


namespace CutProfileUpper
open Finset

noncomputable def pb (p : ℝ) (k i : ℕ) : ℝ := (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i)

noncomputable def w (p : ℝ) (k i : ℕ) : ℝ :=
  ((2 * k).choose (2 * i) : ℝ) * p ^ (2 * i) * (1 - p) ^ (2 * k - 2 * i)

theorem centralBinom_sq_upper (k : ℕ) : (3 * k + 1) * (Nat.centralBinom k) ^ 2 ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := Nat.succ_mul_centralBinom_succ k
    have hpos : 0 < (k + 1) ^ 2 := by positivity
    have key : (k + 1) ^ 2 * ((3 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2)
        ≤ (k + 1) ^ 2 * 16 ^ (k + 1) := by
      have e1 : (k + 1) ^ 2 * ((3 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2)
          = (3 * k + 4) * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by ring
      rw [e1, hs]
      have e2 : (3 * k + 4) * (2 * (2 * k + 1) * Nat.centralBinom k) ^ 2
          = (4 * (3 * k + 4) * (2 * k + 1) ^ 2) * (Nat.centralBinom k) ^ 2 := by ring
      rw [e2]
      have poly : 4 * (3 * k + 4) * (2 * k + 1) ^ 2 ≤ 16 * (k + 1) ^ 2 * (3 * k + 1) := by
        nlinarith
      calc 4 * (3 * k + 4) * (2 * k + 1) ^ 2 * Nat.centralBinom k ^ 2
          ≤ 16 * (k + 1) ^ 2 * (3 * k + 1) * Nat.centralBinom k ^ 2 :=
            Nat.mul_le_mul_right _ poly
        _ = 16 * (k + 1) ^ 2 * ((3 * k + 1) * Nat.centralBinom k ^ 2) := by ring
        _ ≤ 16 * (k + 1) ^ 2 * 16 ^ k := Nat.mul_le_mul_left _ ih
        _ = (k + 1) ^ 2 * 16 ^ (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key hpos

theorem centralBinom_sq_lower (k : ℕ) (hk : 1 ≤ k) : 16 ^ k ≤ 4 * k * (Nat.centralBinom k) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.centralBinom, Nat.choose]
  | succ k hk ih =>
    have hs := Nat.succ_mul_centralBinom_succ k
    have hpos : 0 < (k + 1) ^ 2 := by positivity
    have key : (k + 1) ^ 2 * 16 ^ (k + 1) ≤ (k + 1) ^ 2 * (4 * (k + 1) * (Nat.centralBinom (k + 1)) ^ 2) := by
      have e1 : (k + 1) ^ 2 * (4 * (k + 1) * (Nat.centralBinom (k + 1)) ^ 2)
          = 4 * (k + 1) * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by ring
      rw [e1, hs]
      have e2 : 4 * (k + 1) * (2 * (2 * k + 1) * Nat.centralBinom k) ^ 2
          = (16 * (k + 1) * (2 * k + 1) ^ 2) * (Nat.centralBinom k) ^ 2 := by ring
      rw [e2]
      have poly : 4 * k * (k + 1) ^ 2 * 16 ≤ 16 * (k + 1) * (2 * k + 1) ^ 2 := by nlinarith
      calc (k + 1) ^ 2 * 16 ^ (k + 1) = 16 * (k + 1) ^ 2 * 16 ^ k := by ring
        _ ≤ 16 * (k + 1) ^ 2 * (4 * k * Nat.centralBinom k ^ 2) := Nat.mul_le_mul_left _ ih
        _ = (4 * k * (k + 1) ^ 2 * 16) * Nat.centralBinom k ^ 2 := by ring
        _ ≤ 16 * (k + 1) * (2 * k + 1) ^ 2 * Nat.centralBinom k ^ 2 := Nat.mul_le_mul_right _ poly
    exact Nat.le_of_mul_le_mul_left key hpos

/-- C(i+j,i)^2 C(2(i+j),i+j) = C(2(i+j),2i) C(2i,i) C(2j,j) -/
theorem square_split (i j : ℕ) :
    ((i + j).choose i : ℝ) ^ 2 * ((2 * (i + j)).choose (i + j) : ℝ)
      = ((2 * (i + j)).choose (2 * i) : ℝ) * ((2 * i).choose i : ℝ) * ((2 * j).choose j : ℝ) := by
  rw [Nat.cast_choose ℝ (by omega : i ≤ i + j), Nat.cast_choose ℝ (by omega : i + j ≤ 2 * (i + j)),
    Nat.cast_choose ℝ (by omega : 2 * i ≤ 2 * (i + j)), Nat.cast_choose ℝ (by omega : i ≤ 2 * i),
    Nat.cast_choose ℝ (by omega : j ≤ 2 * j)]
  rw [show i + j - i = j by omega, show 2 * (i + j) - (i + j) = i + j by omega,
    show 2 * (i + j) - 2 * i = 2 * j by omega, show 2 * i - i = i by omega,
    show 2 * j - j = j by omega]
  field_simp

/-- ρ^2 (3i+1)(3j+1) ≤ 4(i+j) for ρ = C(2i,i)C(2j,j)/C(2(i+j),i+j) -/
theorem ratio_sq (i j : ℕ) (hk : 1 ≤ i + j) :
    (((2 * i).choose i : ℝ) * ((2 * j).choose j : ℝ) / ((2 * (i + j)).choose (i + j) : ℝ)) ^ 2
      * ((3 * i + 1) * (3 * j + 1)) ≤ 4 * (i + j) := by
  have h1 := centralBinom_sq_upper i
  have h2 := centralBinom_sq_upper j
  have h3 := centralBinom_sq_lower (i + j) hk
  rw [Nat.centralBinom_eq_two_mul_choose] at h1 h2 h3
  have r1 : ((3 * i + 1 : ℕ) : ℝ) * (((2 * i).choose i : ℕ) : ℝ) ^ 2 ≤ (16 : ℝ) ^ i := by
    exact_mod_cast h1
  have r2 : ((3 * j + 1 : ℕ) : ℝ) * (((2 * j).choose j : ℕ) : ℝ) ^ 2 ≤ (16 : ℝ) ^ j := by
    exact_mod_cast h2
  have r3 : (16 : ℝ) ^ (i + j) ≤ 4 * ((i + j : ℕ) : ℝ) * (((2 * (i + j)).choose (i + j) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h3
  push_cast at r1 r2 r3
  set a : ℝ := ((2 * i).choose i : ℝ)
  set b : ℝ := ((2 * j).choose j : ℝ)
  set c : ℝ := ((2 * (i + j)).choose (i + j) : ℝ)
  have hc : 0 < c := by
    have : 0 < (2 * (i + j)).choose (i + j) := Nat.choose_pos (by omega)
    simp only [c]; exact_mod_cast this
  have e16 : (16 : ℝ) ^ (i + j) = 16 ^ i * 16 ^ j := pow_add _ _ _
  have hp1 : (0 : ℝ) ≤ (3 * i + 1) * a ^ 2 := by positivity
  have hp2 : (0 : ℝ) ≤ (3 * j + 1) * b ^ 2 := by positivity
  have prod : ((3 * i + 1) * a ^ 2) * ((3 * j + 1) * b ^ 2) ≤ 16 ^ i * 16 ^ j :=
    mul_le_mul r1 r2 hp2 (by positivity)
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem pb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k i : ℕ) : 0 ≤ pb p k i := by
  unfold pb
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

theorem w_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k i : ℕ) : 0 ≤ w p k i := by
  unfold w
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

theorem pb_sum (p : ℝ) (k : ℕ) : ∑ i ∈ range (k + 1), pb p k i = 1 := by
  have h := add_pow p (1 - p) k
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]; apply sum_congr rfl; intro i _; unfold pb; ring

theorem w_sum_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : ∑ i ∈ range (k + 1), w p k i ≤ 1 := by
  have hinj : Set.InjOn (fun i : ℕ => 2 * i) (range (k + 1) : Set ℕ) := by
    intro a _ b _ h; simp only at h; omega
  have himg := sum_image (f := fun m : ℕ => pb p (2 * k) m) hinj
  have hsub : (range (k + 1)).image (fun i : ℕ => 2 * i) ⊆ range (2 * k + 1) := by
    intro m hm
    simp only [mem_image, mem_range] at hm ⊢
    obtain ⟨a, ha, rfl⟩ := hm; omega
  have hle := sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => pb_nonneg hp0 hp1 (2 * k) m)
  rw [himg, pb_sum] at hle
  calc ∑ i ∈ range (k + 1), w p k i = ∑ i ∈ range (k + 1), pb p (2 * k) (2 * i) := by
        apply sum_congr rfl; intro i _; rfl
    _ ≤ 1 := hle

theorem pb_variance (p : ℝ) (k : ℕ) :
    ∑ i ∈ range (k + 1), ((i : ℝ) - k * p) ^ 2 * pb p k i = k * p * (1 - p) := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ k)
  simp [bernsteinPolynomial, Polynomial.eval_finsetSum] at h
  rw [← h]; apply sum_congr rfl; intro i _
  unfold pb
  ring

/-- pb_i^2 = ρ_i * w_i -/
theorem pb_sq_eq (p : ℝ) (i j : ℕ) :
    (pb p (i + j) i) ^ 2 = (((2 * i).choose i : ℝ) * ((2 * j).choose j : ℝ)
        / ((2 * (i + j)).choose (i + j) : ℝ)) * w p (i + j) i := by
  have hc : (0 : ℝ) < ((2 * (i + j)).choose (i + j) : ℝ) := by
    have : 0 < (2 * (i + j)).choose (i + j) := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hs := square_split i j
  unfold pb w
  rw [show i + j - i = j by omega, show 2 * (i + j) - 2 * i = 2 * j by omega]
  generalize 1 - p = q
  rw [div_mul_eq_mul_div, eq_div_iff hc.ne', pow_mul, pow_mul]
  linear_combination (p ^ i) ^ 2 * (q ^ j) ^ 2 * hs

theorem sum_sq_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    ∑ i ∈ range (k + 1), (pb p k i) ^ 2 ≤ 1 := by
  have hle : ∀ i ∈ range (k + 1), (pb p k i) ^ 2 ≤ pb p k i := by
    intro i _
    have h0 := pb_nonneg hp0 hp1 k i
    have h1 : pb p k i ≤ 1 := by
      have := single_le_sum (fun j _ => pb_nonneg hp0 hp1 k j) (by simpa using (show i ≤ k from by
        simp at *; omega) : i ∈ range (k + 1))
      rw [pb_sum] at this
      · exact this
    nlinarith
  calc _ ≤ ∑ i ∈ range (k + 1), pb p k i := sum_le_sum hle
    _ = 1 := pb_sum p k

/-- a term in the middle window: pb_i^2 sqrt(kpq) ≤ (4/3) w_i -/
theorem middle_term {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i j : ℕ) (hk : 1 ≤ i + j)
    (hdev : ((i : ℝ) - ((i + j : ℕ) : ℝ) * p) ^ 2 ≤ (((i + j : ℕ) : ℝ) * p * (1 - p) / 2) ^ 2) :
    (pb p (i + j) i) ^ 2 * Real.sqrt (((i + j : ℕ) : ℝ) * p * (1 - p)) ≤ 4 / 3 * w p (i + j) i := by
  rw [pb_sq_eq p i j]
  have hρ := ratio_sq i j hk
  have hw0 := w_nonneg hp0.le hp1.le (i + j) i
  have hρ0 : (0 : ℝ) ≤ ((2 * i).choose i : ℝ) * ((2 * j).choose j : ℝ) / ((2 * (i + j)).choose (i + j) : ℝ) := by
    positivity
  generalize ((2 * i).choose i : ℝ) * ((2 * j).choose j : ℝ) / ((2 * (i + j)).choose (i + j) : ℝ) = ρ at hρ hρ0 ⊢
  generalize w p (i + j) i = W at hw0 ⊢
  push_cast at hdev ⊢
  have hkk : (0 : ℝ) < (i : ℝ) + j := by exact_mod_cast (show 0 < i + j by omega)
  have hq0 : 0 < 1 - p := by linarith
  have hd0 : 0 ≤ ((i : ℝ) + j) * p * (1 - p) / 2 := by positivity
  obtain ⟨hl, hr⟩ := abs_le_of_sq_le_sq' hdev hd0
  have hKp2 : 0 ≤ ((i : ℝ) + j) * p * p := by positivity
  have hKq2 : 0 ≤ ((i : ℝ) + j) * (1 - p) * (1 - p) := by positivity
  have hi_low : ((i : ℝ) + j) * p / 2 ≤ (i : ℝ) := by nlinarith
  have hj_low : ((i : ℝ) + j) * (1 - p) / 2 ≤ (j : ℝ) := by nlinarith
  have hi0 : 0 ≤ ((i : ℝ) + j) * p / 2 := by positivity
  have hj0 : 0 ≤ ((i : ℝ) + j) * (1 - p) / 2 := by positivity
  have hm := mul_le_mul hi_low hj_low hj0 (by positivity)
  have hprod : 9 / 4 * (((i : ℝ) + j) * ((i : ℝ) + j) * (p * (1 - p)))
      ≤ (3 * (i : ℝ) + 1) * (3 * (j : ℝ) + 1) := by
    have hij : (0 : ℝ) ≤ (i : ℝ) * j := by positivity
    nlinarith
  have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg _
  have e1 : ρ ^ 2 * (9 / 4 * (((i : ℝ) + j) * ((i : ℝ) + j) * (p * (1 - p)))) ≤ 4 * ((i : ℝ) + j) :=
    le_trans (mul_le_mul_of_nonneg_left hprod hρ2) hρ
  have e2 : ((i : ℝ) + j) * (ρ ^ 2 * (((i : ℝ) + j) * p * (1 - p)) * (9 / 4)) ≤ ((i : ℝ) + j) * 4 := by
    linarith
  have hρx : ρ ^ 2 * (((i : ℝ) + j) * p * (1 - p)) ≤ 16 / 9 := by
    have := le_of_mul_le_mul_left e2 hkk
    linarith
  have hx0 : 0 ≤ ((i : ℝ) + j) * p * (1 - p) := by positivity
  generalize ((i : ℝ) + j) * p * (1 - p) = x at hρx hx0 ⊢
  have hss : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  generalize Real.sqrt x = s at hss hs0 ⊢
  rw [← hss] at hρx
  have hρs0 : 0 ≤ ρ * s := mul_nonneg hρ0 hs0
  have hρs : ρ * s ≤ 4 / 3 := by nlinarith
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 / 3 - ρ * s by linarith) hw0]
theorem pb_sq_upper {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), (pb p k i) ^ 2) * Real.sqrt (k * p * (1 - p)) ≤ 6 := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set x : ℝ := k * p * q with hx
  have hx0 : 0 < x := by positivity
  set s := Real.sqrt x with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = x := Real.sq_sqrt hx0.le
  have htot := sum_sq_le_one hp0.le hp1.le k
  by_cases hsmall : s < 1
  · have hS0 : 0 ≤ ∑ i ∈ range (k + 1), (pb p k i) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith
  rw [not_lt] at hsmall
  set d : ℝ := x / 2 with hd
  let M := (range (k + 1)).filter (fun i : ℕ => ((i : ℝ) - k * p) ^ 2 ≤ d ^ 2)
  let N := (range (k + 1)).filter (fun i : ℕ => ¬ (((i : ℝ) - k * p) ^ 2 ≤ d ^ 2))
  have hsplit := sum_filter_add_sum_filter_not (range (k + 1))
    (fun i : ℕ => ((i : ℝ) - k * p) ^ 2 ≤ d ^ 2) (fun i => (pb p k i) ^ 2)
  -- edge part
  have hedge : (∑ i ∈ N, (pb p k i) ^ 2) * x ≤ 4 := by
    have hvar := pb_variance p k
    have h1 : d ^ 2 * ∑ i ∈ N, pb p k i ≤ x := by
      have hxv : x = ∑ i ∈ range (k + 1), ((i : ℝ) - k * p) ^ 2 * pb p k i := by
        rw [hvar, hx, hq]
      rw [hxv, mul_sum]
      calc ∑ i ∈ N, d ^ 2 * pb p k i ≤ ∑ i ∈ N, ((i : ℝ) - k * p) ^ 2 * pb p k i := by
            apply sum_le_sum; intro i hi
            simp only [N, mem_filter, not_le] at hi
            exact mul_le_mul_of_nonneg_right hi.2.le (pb_nonneg hp0.le hp1.le k i)
        _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro i _ _; exact mul_nonneg (sq_nonneg _) (pb_nonneg hp0.le hp1.le k i)
    have h2 : ∑ i ∈ N, (pb p k i) ^ 2 ≤ ∑ i ∈ N, pb p k i := by
      apply sum_le_sum; intro i hi
      have h0 := pb_nonneg hp0.le hp1.le k i
      have hle1 : pb p k i ≤ 1 := by
        have hm : i ∈ range (k + 1) := (mem_filter.mp hi).1
        have := single_le_sum (fun j _ => pb_nonneg hp0.le hp1.le k j) hm
        rw [pb_sum] at this; exact this
      nlinarith
    have h3 : 0 ≤ ∑ i ∈ N, (pb p k i) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have hd2 : d ^ 2 * 4 = x * x := by rw [hd]; ring
    nlinarith
  -- middle part
  have hmid : (∑ i ∈ M, (pb p k i) ^ 2) * s ≤ 4 / 3 := by
    have hw := w_sum_le hp0.le hp1.le k
    have hterm : ∀ i ∈ M, (pb p k i) ^ 2 * s ≤ 4 / 3 * w p k i := by
      intro i hi
      simp only [M, mem_filter, mem_range] at hi
      obtain ⟨hik, hdev⟩ := hi
      obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
      exact middle_term hp0 hp1 i j hk hdev
    calc (∑ i ∈ M, (pb p k i) ^ 2) * s = ∑ i ∈ M, (pb p k i) ^ 2 * s := by rw [sum_mul]
      _ ≤ ∑ i ∈ M, 4 / 3 * w p k i := sum_le_sum hterm
      _ = 4 / 3 * ∑ i ∈ M, w p k i := by rw [mul_sum]
      _ ≤ 4 / 3 * ∑ i ∈ range (k + 1), w p k i := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro i _ _; exact w_nonneg hp0.le hp1.le k i
      _ ≤ 4 / 3 := by linarith
  have hN0 : 0 ≤ ∑ i ∈ N, (pb p k i) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hedge2 : (∑ i ∈ N, (pb p k i) ^ 2) * s ≤ 4 := by
    have : (∑ i ∈ N, (pb p k i) ^ 2) * s ≤ (∑ i ∈ N, (pb p k i) ^ 2) * x := by
      apply mul_le_mul_of_nonneg_left _ hN0
      nlinarith
    linarith
  rw [← hsplit, add_mul]
  linarith

noncomputable def om : ℝ := (Real.sqrt 3 - 1) / 2
noncomputable def ga : ℝ := (2 + Real.sqrt 3) / 6

theorem sqrt3_facts : Real.sqrt 3 ^ 2 = 3 ∧ 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨h3, ?_, ?_⟩ <;> nlinarith

theorem om_bounds : 0 < om ∧ om < 1 ∧ 1 / 5 ≤ om * (1 - om) := by
  obtain ⟨h3, h1, h2⟩ := sqrt3_facts
  have h17 : (17 : ℝ) / 10 < Real.sqrt 3 := by nlinarith
  unfold om; refine ⟨by linarith, by linarith, by nlinarith⟩

theorem ga_om : ga * om ^ 2 = 1 / 12 ∧ ga * (1 - om) ^ 2 = 1 / 4 := by
  obtain ⟨h3, h1, h2⟩ := sqrt3_facts
  unfold ga om; constructor <;> nlinarith

theorem ga_pos : 0 < ga := by unfold ga; positivity

/-- (C(k,i)/2^k)^2/3^i = ga^k * pb(om)^2 -/
theorem bin_sq_eq (k i : ℕ) (hi : i ≤ k) :
    ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i = ga ^ k * (pb om k i) ^ 2 := by
  obtain ⟨h1, h2⟩ := ga_om
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold pb
  rw [Nat.add_sub_cancel_left]
  have e : ga ^ (i + j) * (((i + j).choose i : ℝ) * om ^ i * (1 - om) ^ j) ^ 2
      = ((i + j).choose i : ℝ) ^ 2 * (ga * om ^ 2) ^ i * (ga * (1 - om) ^ 2) ^ j := by
    rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  rw [e, h1, h2]
  have h4 : ((2 : ℝ) ^ (i + j)) ^ 2 = 4 ^ i * 4 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, pow_add]; norm_num
  rw [div_pow, h4, div_div, div_eq_iff (by positivity)]
  have hA : (1 / 12 : ℝ) ^ i * (4 ^ i * 3 ^ i) = 1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have hB : (1 / 4 : ℝ) ^ j * 4 ^ j = 1 := by
    rw [← mul_pow]; norm_num
  calc ((i + j).choose i : ℝ) ^ 2
      = ((i + j).choose i : ℝ) ^ 2 * ((1 / 12 : ℝ) ^ i * (4 ^ i * 3 ^ i)) * ((1 / 4 : ℝ) ^ j * 4 ^ j) := by
        rw [hA, hB]; ring
    _ = _ := by ring

/-- sqrt k * ∑ (C(k,i)/2^k)^2/3^i ≤ 15 ga^k -/
theorem bin_sq_upper (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i) * Real.sqrt k ≤ 15 * ga ^ k := by
  obtain ⟨h0, h1, hv⟩ := om_bounds
  have hpk := pb_sq_upper h0 h1 k hk
  have hsum : ∑ i ∈ range (k + 1), ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i
      = ga ^ k * ∑ i ∈ range (k + 1), (pb om k i) ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i hi
    exact bin_sq_eq k i (by simp at hi; omega)
  rw [hsum]
  have hkpos : (0 : ℝ) ≤ k := by positivity
  have hsq : Real.sqrt k ≤ 5 / 2 * Real.sqrt (k * om * (1 - om)) := by
    have h5 : Real.sqrt k ^ 2 ≤ (5 / 2 * Real.sqrt (k * om * (1 - om))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hkpos, Real.sq_sqrt (by nlinarith)]
      nlinarith
    exact (abs_le_of_sq_le_sq' h5 (by positivity)).2
  have hS0 : 0 ≤ ∑ i ∈ range (k + 1), (pb om k i) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hg := ga_pos
  have hgk : 0 < ga ^ k := pow_pos hg k
  have : (∑ i ∈ range (k + 1), (pb om k i) ^ 2) * Real.sqrt k ≤ 15 := by
    calc (∑ i ∈ range (k + 1), (pb om k i) ^ 2) * Real.sqrt k
        ≤ (∑ i ∈ range (k + 1), (pb om k i) ^ 2) * (5 / 2 * Real.sqrt (k * om * (1 - om))) :=
          mul_le_mul_of_nonneg_left hsq hS0
      _ = 5 / 2 * ((∑ i ∈ range (k + 1), (pb om k i) ^ 2) * Real.sqrt (k * om * (1 - om))) := by ring
      _ ≤ 5 / 2 * 6 := by linarith
      _ = 15 := by norm_num
  calc ga ^ k * (∑ i ∈ range (k + 1), (pb om k i) ^ 2) * Real.sqrt k
      = ga ^ k * ((∑ i ∈ range (k + 1), (pb om k i) ^ 2) * Real.sqrt k) := by ring
    _ ≤ ga ^ k * 15 := mul_le_mul_of_nonneg_left this hgk.le
    _ = 15 * ga ^ k := by ring

end CutProfileUpper



namespace CutProfileLong
open FourthLift Finset

example (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) : size P k n z = (fiber P k n z).card := rfl

theorem long_layers (n k y : ℕ) (hk : 0 < k) (hn : 100 * k ^ 2 ≤ n) (hl : 3 ^ k < y)
    (hu : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0) :
    0 < (subjects n y).card ∧
    ∀ i ∈ range (k + 1),
      (bin k i / 2) ^ 2 / 3 ^ i ≤ energy n y i / ((subjects n y).card : ℝ) ^ 2 ∧
      energy n y i / ((subjects n y).card : ℝ) ^ 2 ≤
        (bin k i) ^ 2 * (6 / (3 : ℝ) ^ i + 12 * ((k : ℝ) / n)) +
          (if i = k then 4 * (bin k k) ^ 2 else 0) := by
  have hband := bandEq n k y hl hu
  have hord := ordinary (2 * n) k y hy
  have hsz : size (fun _ => True) k (2 * n) y = (subjects n y).card := by
    rw [hband]; rfl
  rw [hsz] at hord
  obtain ⟨hlow, -⟩ := compareBin hk hn
  have hs0 : 0 < (subjects n y).card := by
    rcases Nat.eq_zero_or_pos (subjects n y).card with h | h
    · rw [h, mul_zero] at hord; omega
    · exact h
  refine ⟨hs0, ?_⟩
  intro i hi
  have hik : i ≤ k := by simp at hi; omega
  obtain ⟨j, hj⟩ : ∃ j, i + j = k := ⟨k - i, by omega⟩
  have hf : subjects n y = fiber (fun _ => True) (i + j) (2 * n) y := by rw [hj]; exact hband
  have hrows := rows n i j y hy hf
  rw [hj] at hrows
  have hfr := fractions hk hn i j hj (subjects n y).card (row n y i).card hord hrows
  have hsR : (0 : ℝ) < (subjects n y).card := by exact_mod_cast hs0
  apply normRow hik _ hsR hfr.1 hfr.2
  intro hi0 hik' u
  have hj0 : 0 < j := by omega
  have hlift := lift n i j y u hi0 hj0 hf
  rw [hj] at hlift
  exact maxEntry hk hn i j hj hi0 hj0 _ _ hord.1 hlift

theorem long_energy (n k y : ℕ) (hl : 3 ^ k < y) (hu : y < 2 * 3 ^ k) :
    ((((subjects n y) ×ˢ (subjects n y)).filter (fun w => tag n w.1 = tag n w.2)).card : ℝ)
      = ∑ i ∈ range (k + 1), energy n y i := by
  apply splitEnergy
  intro x hx
  rw [bandEq n k y hl hu] at hx
  exact (mem.mp hx).2.2.1

end CutProfileLong


namespace CutProfileNonempty
open FourthLift Finset

theorem R_zero (x : ℕ) : R 0 x = x := rfl

theorem K_zero (x : ℕ) : K 0 x = 0 := by
  have h : K 0 x = ((Finset.range 0).filter (fun t => R t x % 2 = 1)).card := by
    unfold FourthLift.K; rfl
  rw [h]; simp

theorem T_val (x : ℕ) : T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := by
  unfold FourthLift.T; rfl

theorem even_run (a y : ℕ) : R a (2 ^ a * y) = y ∧ K a (2 ^ a * y) = 0 := by
  induction a with
  | zero => simp [R_zero, K_zero]
  | succ a ih =>
    have hb := block 1 a (2 ^ (a + 1) * y)
    have h1 : R 1 (2 ^ (a + 1) * y) = 2 ^ a * y := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, next, R_zero, T_val]
      have : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by ring
      rw [this]; simp
    have hk1 : K 1 (2 ^ (a + 1) * y) = 0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, visits, K_zero, R_zero]
      have : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by ring
      rw [this]; simp
    rw [show 1 + a = a + 1 by ring] at hb
    rw [hb.1, hb.2, h1, hk1, ih.1, ih.2]; simp

theorem unit_gap (y : ℕ) (hy : y % 3 ≠ 0) : ∃ b, 1 ≤ b ∧ b ≤ 6 ∧ (2 ^ b * y) % 9 = 4 := by
  have h9 : y % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have hy9 : y % 9 % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd y (by norm_num : 3 ∣ 9)]; exact hy
  interval_cases hr : y % 9
  · simp at hy9
  · exact ⟨2, by norm_num, by norm_num, by rw [Nat.mul_mod, hr]; norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by rw [Nat.mul_mod, hr]; norm_num⟩
  · simp at hy9
  · exact ⟨6, by norm_num, by norm_num, by rw [Nat.mul_mod, hr]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by rw [Nat.mul_mod, hr]; norm_num⟩
  · simp at hy9
  · exact ⟨4, by norm_num, by norm_num, by rw [Nat.mul_mod, hr]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by rw [Nat.mul_mod, hr]; norm_num⟩

theorem one_odd_step (b y : ℕ) (hb : 1 ≤ b) (h9 : (2 ^ b * y) % 9 = 4) :
    let z := (2 ^ b * y - 1) / 3
    0 < z ∧ z % 3 ≠ 0 ∧ R b z = y ∧ K b z = 1 := by
  intro z
  have h3 : 3 * z + 1 = 2 ^ b * y := by
    have : (2 ^ b * y) % 3 = 1 := by omega
    omega
  have hz3 : z % 3 = 1 := by omega
  have hzodd : z % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ b * y := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) y
    omega
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hTz : T z = 2 ^ c * y := by
    rw [T_val, if_neg (by omega)]
    rw [h3, pow_add]; simp; ring_nf; omega
  have hb2 := block 1 c z
  have hR1 : R 1 z = 2 ^ c * y := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, next, R_zero, hTz]
  have hK1 : K 1 z = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, visits, K_zero, R_zero, if_pos hzodd]
  have he := even_run c y
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hb2.1, hR1, he.1]
  · rw [hb2.2, hK1, hR1, he.2]

theorem chain_exists (k : ℕ) : ∀ y : ℕ, 0 < y → y % 3 ≠ 0 →
    ∃ x m : ℕ, m ≤ 6 * k ∧ 0 < x ∧ K m x = k ∧ R m x = y := by
  induction k with
  | zero => intro y hy _; exact ⟨y, 0, le_refl _, hy, K_zero y, R_zero y⟩
  | succ k ih =>
    intro y hy hy3
    obtain ⟨b, hb1, hb6, h9⟩ := unit_gap y hy3
    obtain ⟨hz0, hz3, hRz, hKz⟩ := one_odd_step b y hb1 h9
    obtain ⟨x, m, hm, hx, hK, hR⟩ := ih _ hz0 hz3
    refine ⟨x, m + b, by omega, hx, ?_, ?_⟩
    · rw [(block m b x).2, hK, hR, hKz]
    · rw [(block m b x).1, hR, hRz]

theorem subjects_nonempty (n k y : ℕ) (hn : 3 * k ≤ n) (hl : 3 ^ k < y) (hu : y < 2 * 3 ^ k)
    (hy : y % 3 ≠ 0) : 0 < (subjects n y).card := by
  obtain ⟨x, m, hm, hx, hK, hR⟩ := chain_exists k y (by omega) hy
  obtain ⟨a, ha⟩ : ∃ a, a + m = 2 * n := ⟨2 * n - m, by omega⟩
  have he := even_run a x
  have hmem : 2 ^ a * x ∈ subjects n y := by
    rw [bandEq n k y hl hu, mem]
    have hb := block a m (2 ^ a * x)
    rw [ha] at hb
    refine ⟨by positivity, trivial, ?_, ?_⟩
    · rw [hb.2, he.2, he.1, hK]; simp
    · rw [hb.1, he.1, hR]
  exact Finset.card_pos.mpr ⟨_, hmem⟩

end CutProfileNonempty

namespace CutProfileMain
open FourthLift Finset

noncomputable def Pc (n y : ℕ) : ℝ :=
  ((((subjects n y) ×ˢ (subjects n y)).filter (fun w => tag n w.1 = tag n w.2)).card : ℝ) /
    ((subjects n y).card : ℝ) ^ 2

theorem Pc_nonneg (n y : ℕ) : 0 ≤ Pc n y := by unfold Pc; positivity

theorem Pc_le_one (n y : ℕ) : Pc n y ≤ 1 := by
  unfold Pc
  rcases Nat.eq_zero_or_pos (subjects n y).card with h | h
  · rw [h]; simp
  · have hs : (0 : ℝ) < ((subjects n y).card : ℝ) ^ 2 := by positivity
    rw [div_le_one hs]
    have h1 := card_filter_le ((subjects n y) ×ˢ (subjects n y)) (fun w => tag n w.1 = tag n w.2)
    rw [card_product] at h1
    have h2 : ((((subjects n y) ×ˢ (subjects n y)).filter (fun w => tag n w.1 = tag n w.2)).card : ℝ)
        ≤ ((subjects n y).card * (subjects n y).card : ℕ) := by exact_mod_cast h1
    push_cast at h2; nlinarith

theorem bin_eq (k i : ℕ) : bin k i = (k.choose i : ℝ) / 2 ^ k := by unfold FourthLift.bin; rfl

theorem ga_same : CutProfile.ga = CutProfileUpper.ga := rfl

theorem Pc_sum (n k y : ℕ) (hl : 3 ^ k < y) (hu : y < 2 * 3 ^ k) :
    Pc n y = ∑ i ∈ range (k + 1), energy n y i / ((subjects n y).card : ℝ) ^ 2 := by
  unfold Pc; rw [CutProfileLong.long_energy n k y hl hu, sum_div]

theorem long_lower (n k y : ℕ) (hk : 0 < k) (hn : 100 * k ^ 2 ≤ n) (hl : 3 ^ k < y)
    (hu : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0) :
    (3 / 64) * CutProfile.ga ^ k ≤ Pc n y * Real.sqrt k := by
  obtain ⟨-, hlay⟩ := CutProfileLong.long_layers n k y hk hn hl hu hy
  have hsum : (1 / 4) * ∑ i ∈ range (k + 1), ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i ≤ Pc n y := by
    rw [Pc_sum n k y hl hu, mul_sum]
    apply sum_le_sum; intro i hi
    have := (hlay i hi).1
    rw [bin_eq] at this
    calc 1 / 4 * (((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i)
        = ((k.choose i : ℝ) / 2 ^ k / 2) ^ 2 / 3 ^ i := by ring
      _ ≤ _ := this
  have hlow := CutProfile.bin_sq_lower k hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hP : (1 / 4) * (CutProfile.ga ^ k * (3 / (16 * Real.sqrt k))) ≤ Pc n y := by
    linarith [mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have e : (1 / 4) * (CutProfile.ga ^ k * (3 / (16 * Real.sqrt k))) * Real.sqrt k
      = (3 / 64) * CutProfile.ga ^ k := by field_simp; ring
  rw [← e]
  exact mul_le_mul_of_nonneg_right hP hsk.le

theorem half_bin_sq (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), (bin k i) ^ 2) * Real.sqrt k ≤ 12 := by
  have h := CutProfileUpper.pb_sq_upper (p := 1 / 2) (by norm_num) (by norm_num) k hk
  have e1 : ∑ i ∈ range (k + 1), (CutProfileUpper.pb (1 / 2) k i) ^ 2
      = ∑ i ∈ range (k + 1), (bin k i) ^ 2 := by
    apply sum_congr rfl; intro i hi
    have hik : i ≤ k := by simp at hi; omega
    rw [bin_eq]; unfold CutProfileUpper.pb
    congr 1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
    rw [Nat.add_sub_cancel_left, pow_add]
    norm_num; field_simp
    have hi2 : ((1 : ℝ) / 2) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
    have hj2 : ((1 : ℝ) / 2) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination (((i + j).choose i : ℕ) : ℝ) * ((1 / 2) ^ j * 2 ^ j) * hi2
      + (((i + j).choose i : ℕ) : ℝ) * hj2
  have e2 : Real.sqrt (k * (1 / 2) * (1 - 1 / 2)) = Real.sqrt k / 2 := by
    rw [show (k : ℝ) * (1 / 2) * (1 - 1 / 2) = k / 4 by ring, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e1, e2] at h
  linarith

theorem sqrt_le_four_ga (k : ℕ) : Real.sqrt k ≤ (4 * CutProfile.ga) ^ k := by
  obtain ⟨h3, h1, h2⟩ := CutProfile.sqrt3_facts
  have hg : (2 : ℝ) ≤ 4 * CutProfile.ga := by unfold CutProfile.ga; linarith
  have hk1 : Real.sqrt k ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc Real.sqrt k ≤ k := hk1
    _ ≤ 2 ^ k := hk2
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hg k

theorem long_upper (n k y : ℕ) (hk : 0 < k) (hn : 100 * k ^ 2 ≤ n) (hl : 3 ^ k < y)
    (hu : y < 2 * 3 ^ k) (hy : y % 3 ≠ 0) :
    Pc n y * Real.sqrt k ≤ 94 * CutProfile.ga ^ k + 144 * ((k : ℝ) / n) := by
  obtain ⟨-, hlay⟩ := CutProfileLong.long_layers n k y hk hn hl hu hy
  have hsk : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hkn : 0 ≤ (k : ℝ) / n := by positivity
  have hP : Pc n y ≤ 6 * ∑ i ∈ range (k + 1), ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i
      + 12 * ((k : ℝ) / n) * ∑ i ∈ range (k + 1), (bin k i) ^ 2 + 4 * (bin k k) ^ 2 := by
    rw [Pc_sum n k y hl hu]
    calc ∑ i ∈ range (k + 1), energy n y i / ((subjects n y).card : ℝ) ^ 2
        ≤ ∑ i ∈ range (k + 1), ((bin k i) ^ 2 * (6 / (3 : ℝ) ^ i + 12 * ((k : ℝ) / n)) +
            (if i = k then 4 * (bin k k) ^ 2 else 0)) := sum_le_sum (fun i hi => (hlay i hi).2)
      _ = _ := by
          rw [sum_add_distrib, sum_ite_eq' (range (k + 1)) k (fun _ => 4 * (bin k k) ^ 2),
            if_pos (by simp)]
          congr 1
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl; intro i _
          rw [bin_eq]; ring
  have hA := CutProfileUpper.bin_sq_upper k hk
  rw [← ga_same] at hA
  have hB := half_bin_sq k hk
  have hC : 4 * (bin k k) ^ 2 * Real.sqrt k ≤ 4 * CutProfile.ga ^ k := by
    rw [bin_eq, Nat.choose_self]
    have := sqrt_le_four_ga k
    have e : (4 * CutProfile.ga) ^ k = 4 ^ k * CutProfile.ga ^ k := mul_pow _ _ _
    have h4 : (0 : ℝ) < 4 ^ k := by positivity
    have e2 : ((1 : ℕ) / (2 : ℝ) ^ k) ^ 2 = 1 / 4 ^ k := by
      rw [div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e2]
    rw [e] at this
    have : Real.sqrt k / 4 ^ k ≤ CutProfile.ga ^ k := by
      rw [div_le_iff₀ h4]; linarith
    calc 4 * (1 / 4 ^ k) * Real.sqrt k = 4 * (Real.sqrt k / 4 ^ k) := by ring
      _ ≤ _ := by linarith
  calc Pc n y * Real.sqrt k
      ≤ (6 * ∑ i ∈ range (k + 1), ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i
        + 12 * ((k : ℝ) / n) * ∑ i ∈ range (k + 1), (bin k i) ^ 2 + 4 * (bin k k) ^ 2) * Real.sqrt k :=
          mul_le_mul_of_nonneg_right hP hsk
    _ = 6 * ((∑ i ∈ range (k + 1), ((k.choose i : ℝ) / 2 ^ k) ^ 2 / 3 ^ i) * Real.sqrt k)
        + 12 * ((k : ℝ) / n) * ((∑ i ∈ range (k + 1), (bin k i) ^ 2) * Real.sqrt k)
        + 4 * (bin k k) ^ 2 * Real.sqrt k := by ring
    _ ≤ 6 * (15 * CutProfile.ga ^ k) + 12 * ((k : ℝ) / n) * 12 + 4 * CutProfile.ga ^ k := by
        gcongr
    _ = _ := by ring

end CutProfileMain


/-! Rows at an arbitrary cut m: count subjects with K m x = d through the value at time m. -/

namespace CutProfileRows
open FourthLift Finset
open scoped Classical

theorem fibre_sum_le {s : Finset ℕ} {t : Finset ℕ} (f : ℕ → ℕ) (hst : ∀ x ∈ s, f x ∈ t)
    (Mx : ℝ) (hfib : ∀ v ∈ t, ((s.filter (fun x => f x = v)).card : ℝ) ≤ Mx) :
    (s.card : ℝ) ≤ t.card * Mx := by
  have h := card_eq_sum_card_fiberwise hst
  have : (s.card : ℝ) = ∑ v ∈ t, ((s.filter (fun x => f x = v)).card : ℝ) := by
    rw [h]; push_cast; rfl
  rw [this]
  calc _ ≤ ∑ v ∈ t, Mx := sum_le_sum hfib
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- subjects with d odd inputs before time m -/
theorem cut_row {n k y m d : ℕ} (hm : m ≤ 2 * n) (hd : 0 < d)
    (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k) (Mx : ℝ) (hM0 : 0 ≤ Mx)
    (hM : ∀ v : ℕ, v % 3 ≠ 0 → (size (fun _ => True) d m v : ℝ) ≤ Mx) :
    (((subjects n y).filter (fun x => K m x = d)).card : ℝ)
      ≤ size (fun _ => True) (k - d) (2 * n - m) y * Mx := by
  have hband := bandEq n k y hlo hup
  have split : ∀ x, R (2 * n) x = R (2 * n - m) (R m x) ∧
      K (2 * n) x = K m x + K (2 * n - m) (R m x) := by
    intro x
    have := block m (2 * n - m) x
    rw [show m + (2 * n - m) = 2 * n by omega] at this
    exact this
  apply fibre_sum_le (fun x => R m x)
  · intro x hx
    rw [mem_filter, hband, mem] at hx
    obtain ⟨⟨hx0, -, hK, hR⟩, hKd⟩ := hx
    have s := split x
    rw [mem]
    refine ⟨pos hx0, trivial, ?_, ?_⟩
    · omega
    · rw [← s.1, hR]
  · intro v hv
    rw [mem] at hv
    obtain ⟨hv0, -, hvK, hvR⟩ := hv
    have hsub : ((subjects n y).filter (fun x => K m x = d)).filter (fun x => R m x = v)
        ⊆ fiber (fun _ => True) d m v := by
      intro x hx
      simp only [mem_filter] at hx
      obtain ⟨⟨hxs, hKd⟩, hRv⟩ := hx
      rw [hband, mem] at hxs
      rw [mem]; exact ⟨hxs.1, trivial, hKd, hRv⟩
    rcases (((subjects n y).filter (fun x => K m x = d)).filter (fun x => R m x = v)).eq_empty_or_nonempty
      with he | ⟨x, hx⟩
    · rw [he]; simpa using hM0
    · have hx' := hx
      simp only [mem_filter] at hx'
      have hv3 : v % 3 ≠ 0 := by
        rw [← hx'.2]; exact indiv m x (by omega)
      calc _ ≤ (size (fun _ => True) d m v : ℝ) := by exact_mod_cast card_le_card hsub
        _ ≤ Mx := hM v hv3

end CutProfileRows


/-! General-n tag grouping (guide part A): cut at n + l with 2^l ≤ 3^i and l ≤ n.
Own proof; uses only statements of FourthLift lemmas. -/

namespace CutProfileTagged
open FourthLift Finset
open scoped Classical

/-- inside one group (v, d) the midpoint is unique -/
theorem mid_unique {l i u w1 w2 : ℕ} (h2 : 2 ^ l ≤ 3 ^ i)
    (hv : R l w1 = R l w2) (hk : K l w1 = K l w2)
    (hu1 : w1 % 3 ^ i = u) (hu2 : w2 % 3 ^ i = u) : w1 = w2 := by
  have q1 := quotient l w1
  have q2 := quotient l w2
  rw [hv, hk] at q1
  have ha : w1 / 2 ^ l = w2 / 2 ^ l := by rw [← q1, q2]
  have e1 := Nat.div_add_mod w1 (2 ^ l)
  have e2 := Nat.div_add_mod w2 (2 ^ l)
  have r1 : w1 % 2 ^ l < 3 ^ i := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) h2
  have r2 : w2 % 2 ^ l < 3 ^ i := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) h2
  have hm : (2 ^ l * (w1 / 2 ^ l) + w1 % 2 ^ l) % 3 ^ i
      = (2 ^ l * (w1 / 2 ^ l) + w2 % 2 ^ l) % 3 ^ i := by
    rw [e1, ha, e2, hu1, hu2]
  have hc : w1 % 2 ^ l % 3 ^ i = w2 % 2 ^ l % 3 ^ i :=
    Nat.ModEq.add_left_cancel' (2 ^ l * (w1 / 2 ^ l)) hm
  rw [Nat.mod_eq_of_lt r1, Nat.mod_eq_of_lt r2] at hc
  rw [← e1, ← e2, ha, hc]

theorem fibre_le {s : Finset ℕ} {t : Finset ℕ} (f : ℕ → ℕ) (hst : ∀ x ∈ s, f x ∈ t)
    (Mx : ℝ) (hfib : ∀ v ∈ t, ((s.filter (fun x => f x = v)).card : ℝ) ≤ Mx) :
    (s.card : ℝ) ≤ t.card * Mx := by
  have h := card_eq_sum_card_fiberwise hst
  have : (s.card : ℝ) = ∑ v ∈ t, ((s.filter (fun x => f x = v)).card : ℝ) := by
    rw [h]; push_cast; rfl
  rw [this]
  calc _ ≤ ∑ v ∈ t, Mx := sum_le_sum hfib
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- general-n version of the tagged bound -/
theorem tagged_general {n k i l y u : ℕ} (hi : 0 < i) (hl : l ≤ n) (h2 : 2 ^ l ≤ 3 ^ i)
    (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k) (C : ℝ) (hc : 0 ≤ C)
    (H : ∀ w j z : ℕ, w % 3 ≠ 0 → i ≤ j → j ≤ k → z % 3 ≠ 0 →
      (size (fun _ => True) i n w : ℝ) ≤ C * size (fun _ => True) j (n + l) z) :
    (entries n y i u : ℝ) ≤ C * (subjects n y).card := by
  have hband := bandEq n k y hlo hup
  set E := (row n y i).filter (fun x => R n (x % 2 ^ n) = u) with hE
  have hEc : entries n y i u = E.card := rfl
  let φ : ℕ → ℕ × ℕ := fun x => (R (n + l) x, K (n + l) x)
  set G := E.image φ with hG
  -- facts on an entry
  have entry_facts : ∀ x ∈ E, 0 < x ∧ K n x = i ∧ R (2 * n) x = y ∧ K (2 * n) x = k ∧
      R n x % 3 ^ i = u := by
    intro x hx
    simp only [hE, row, mem_filter] at hx
    obtain ⟨⟨hxs, hKi⟩, hxu⟩ := hx
    have hxs' := hxs
    rw [hband, mem] at hxs'
    obtain ⟨hx0, -, hK, hR⟩ := hxs'
    refine ⟨hx0, hKi, hR, hK, ?_⟩
    have := label n x
    rw [hKi] at this
    rw [← this, hxu]
  have split2n : ∀ x, R (2 * n) x = R (n - l) (R (n + l) x) ∧
      K (2 * n) x = K (n + l) x + K (n - l) (R (n + l) x) := by
    intro x
    have := block (n + l) (n - l) x
    rw [show n + l + (n - l) = 2 * n by omega] at this
    exact this
  -- per group
  have group : ∀ g ∈ G, ((E.filter (fun x => φ x = g)).card : ℝ)
      ≤ C * ((subjects n y).filter (fun x => φ x = g)).card := by
    intro g hg
    obtain ⟨x0, hx0E, rfl⟩ := mem_image.mp hg
    obtain ⟨hp0, hK0, hR0, hKk0, hu0⟩ := entry_facts x0 hx0E
    have hb0 := block n l x0
    have s0 := split2n x0
    set w0 := R n x0
    set v := R (n + l) x0
    set d := K (n + l) x0
    -- E-group inside the fibre of w0
    have sub1 : E.filter (fun x => φ x = φ x0) ⊆ fiber (fun _ => True) i n w0 := by
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨hxE, hφ⟩ := hx
      obtain ⟨hp, hKx, -, -, hux⟩ := entry_facts x hxE
      simp only [φ, Prod.mk.injEq] at hφ
      have hbx := block n l x
      have hw : R n x = w0 := by
        apply mid_unique h2 _ _ hux hu0
        · rw [← hbx.1, ← hb0.1]; exact hφ.1
        · have h1 := hbx.2; have h2' := hb0.2; have h3 := hφ.2
          rw [hKx] at h1; rw [hK0] at h2'
          omega
      rw [mem]; exact ⟨hp, trivial, hKx, hw⟩
    -- fibre of v inside the subjects-group
    have sub2 : fiber (fun _ => True) d (n + l) v ⊆ (subjects n y).filter (fun x => φ x = φ x0) := by
      intro x hx
      rw [mem] at hx
      obtain ⟨hp, -, hKx, hRx⟩ := hx
      rw [mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hband, mem]
        have s1 := split2n x
        rw [hKx, hRx] at s1
        refine ⟨hp, trivial, ?_, ?_⟩
        · rw [s1.2, ← hKk0, s0.2]
        · rw [s1.1, ← hR0, s0.1]
      · simp only [φ, Prod.mk.injEq]; exact ⟨hRx, hKx⟩
    have hw3 : w0 % 3 ≠ 0 := indiv n x0 (by omega)
    have hd : i ≤ d := by
      have := hb0.2; rw [hK0] at this; omega
    have hdk : d ≤ k := by
      have := s0.2; rw [hKk0] at this; omega
    have hv3 : v % 3 ≠ 0 := indiv (n + l) x0 (by omega)
    have c1 : ((E.filter (fun x => φ x = φ x0)).card : ℝ) ≤ size (fun _ => True) i n w0 := by
      exact_mod_cast card_le_card sub1
    have c2 : (size (fun _ => True) d (n + l) v : ℝ)
        ≤ ((subjects n y).filter (fun x => φ x = φ x0)).card := by
      exact_mod_cast card_le_card sub2
    calc _ ≤ (size (fun _ => True) i n w0 : ℝ) := c1
      _ ≤ C * size (fun _ => True) d (n + l) v := H w0 d v hw3 hd hdk hv3
      _ ≤ _ := mul_le_mul_of_nonneg_left c2 hc
  -- sum over groups
  have hsumE : E.card = ∑ g ∈ G, (E.filter (fun x => φ x = g)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem φ hx)
  have hsumS : ∑ g ∈ G, ((subjects n y).filter (fun x => φ x = g)).card ≤ (subjects n y).card := by
    have := card_eq_sum_card_fiberwise (s := (subjects n y).filter (fun x => φ x ∈ G)) (t := G)
      (f := φ) (fun x hx => (mem_filter.mp hx).2)
    have e : ∀ g ∈ G, ((subjects n y).filter (fun x => φ x ∈ G)).filter (fun x => φ x = g)
        = (subjects n y).filter (fun x => φ x = g) := by
      intro g hg; ext x; simp only [mem_filter]
      constructor
      · rintro ⟨⟨a, -⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, c ▸ hg⟩, c⟩
    have e2 : ∑ g ∈ G, (((subjects n y).filter (fun x => φ x ∈ G)).filter (fun x => φ x = g)).card
        = ∑ g ∈ G, ((subjects n y).filter (fun x => φ x = g)).card :=
      sum_congr rfl (fun g hg => by rw [e g hg])
    rw [← e2, ← this]; exact card_filter_le _ _
  rw [hEc, hsumE]
  push_cast
  calc ∑ g ∈ G, ((E.filter (fun x => φ x = g)).card : ℝ)
      ≤ ∑ g ∈ G, C * (((subjects n y).filter (fun x => φ x = g)).card : ℝ) := sum_le_sum group
    _ = C * ((∑ g ∈ G, ((subjects n y).filter (fun x => φ x = g)).card : ℕ) : ℝ) := by
        rw [← mul_sum]; push_cast; rfl
    _ ≤ C * (subjects n y).card := by
        apply mul_le_mul_of_nonneg_left _ hc; exact_mod_cast hsumS

/-- the entry set of label (i,u) at the shifted cut -/
def entrySet (n y i u : ℕ) : Finset ℕ := (row n y i).filter (fun x => R n (x % 2 ^ n) = u)

theorem entries_eq (n y i u : ℕ) : entries n y i u = (entrySet n y i u).card := rfl

theorem entry_facts {n k y i u : ℕ} (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k) :
    ∀ x ∈ entrySet n y i u, 0 < x ∧ K n x = i ∧ R (2 * n) x = y ∧ K (2 * n) x = k ∧
      R n x % 3 ^ i = u := by
  have hband := bandEq n k y hlo hup
  intro x hx
  simp only [entrySet, row, mem_filter] at hx
  obtain ⟨⟨hxs, hKi⟩, hxu⟩ := hx
  have hxs' := hxs
  rw [hband, mem] at hxs'
  obtain ⟨hx0, -, hK, hR⟩ := hxs'
  refine ⟨hx0, hKi, hR, hK, ?_⟩
  have := label n x
  rw [hKi] at this
  rw [← this, hxu]

theorem split_at {n l : ℕ} (hl : l ≤ n) (x : ℕ) : R (2 * n) x = R (n - l) (R (n + l) x) ∧
    K (2 * n) x = K (n + l) x + K (n - l) (R (n + l) x) := by
  have := block (n + l) (n - l) x
  rw [show n + l + (n - l) = 2 * n by omega] at this
  exact this

/-- one layer d of the shifted cut: entries with K (n+l) = d against all subjects there -/
theorem tagged_layer {n k i l y u d : ℕ} (hi : 0 < i) (hl : l ≤ n) (h2 : 2 ^ l ≤ 3 ^ i)
    (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k) (C : ℝ) (hc : 0 ≤ C)
    (H : ∀ w z : ℕ, w % 3 ≠ 0 → i ≤ d → d ≤ k → z % 3 ≠ 0 →
      (size (fun _ => True) i n w : ℝ) ≤ C * size (fun _ => True) d (n + l) z) :
    (((entrySet n y i u).filter (fun x => K (n + l) x = d)).card : ℝ)
      ≤ C * ((subjects n y).filter (fun x => K (n + l) x = d)).card := by
  have hband := bandEq n k y hlo hup
  set E := (entrySet n y i u).filter (fun x => K (n + l) x = d) with hE
  set Sd := (subjects n y).filter (fun x => K (n + l) x = d) with hSd
  have efacts : ∀ x ∈ E, (0 < x ∧ K n x = i ∧ R (2 * n) x = y ∧ K (2 * n) x = k ∧
      R n x % 3 ^ i = u) ∧ K (n + l) x = d := by
    intro x hx
    rw [hE, mem_filter] at hx
    exact ⟨entry_facts hlo hup x hx.1, hx.2⟩
  let φ : ℕ → ℕ := fun x => R (n + l) x
  set G := E.image φ with hG
  have group : ∀ g ∈ G, ((E.filter (fun x => φ x = g)).card : ℝ)
      ≤ C * (Sd.filter (fun x => φ x = g)).card := by
    intro g hg
    obtain ⟨x0, hx0E, rfl⟩ := mem_image.mp hg
    obtain ⟨⟨hp0, hK0, hR0, hKk0, hu0⟩, hd0⟩ := efacts x0 hx0E
    have hb0 := block n l x0
    have s0 := split_at hl x0
    set w0 := R n x0
    set v := R (n + l) x0
    have sub1 : E.filter (fun x => φ x = φ x0) ⊆ fiber (fun _ => True) i n w0 := by
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨hxE, hφ⟩ := hx
      obtain ⟨⟨hp, hKx, -, -, hux⟩, hdx⟩ := efacts x hxE
      simp only [φ] at hφ
      have hbx := block n l x
      have hw : R n x = w0 := by
        apply mid_unique h2 _ _ hux hu0
        · rw [← hbx.1, ← hb0.1]; exact hφ
        · have h1 := hbx.2; have h2' := hb0.2
          rw [hKx] at h1; rw [hK0] at h2'
          omega
      rw [mem]; exact ⟨hp, trivial, hKx, hw⟩
    have sub2 : fiber (fun _ => True) d (n + l) v ⊆ Sd.filter (fun x => φ x = φ x0) := by
      intro x hx
      rw [mem] at hx
      obtain ⟨hp, -, hKx, hRx⟩ := hx
      rw [mem_filter, hSd, mem_filter]
      refine ⟨⟨?_, hKx⟩, hRx⟩
      rw [hband, mem]
      have s1 := split_at hl x
      rw [hKx, hRx] at s1
      refine ⟨hp, trivial, ?_, ?_⟩
      · rw [s1.2, ← hKk0, s0.2, hd0]
      · rw [s1.1, ← hR0, s0.1]
    have hw3 : w0 % 3 ≠ 0 := indiv n x0 (by omega)
    have hd : i ≤ d := by
      have := hb0.2; rw [hK0, hd0] at this; omega
    have hdk : d ≤ k := by
      have := s0.2; rw [hKk0, hd0] at this; omega
    have hv3 : v % 3 ≠ 0 := indiv (n + l) x0 (by rw [hd0]; omega)
    have c1 : ((E.filter (fun x => φ x = φ x0)).card : ℝ) ≤ size (fun _ => True) i n w0 := by
      exact_mod_cast card_le_card sub1
    have c2 : (size (fun _ => True) d (n + l) v : ℝ) ≤ (Sd.filter (fun x => φ x = φ x0)).card := by
      exact_mod_cast card_le_card sub2
    calc _ ≤ (size (fun _ => True) i n w0 : ℝ) := c1
      _ ≤ C * size (fun _ => True) d (n + l) v := H w0 v hw3 hd hdk hv3
      _ ≤ _ := mul_le_mul_of_nonneg_left c2 hc
  have hsumE : E.card = ∑ g ∈ G, (E.filter (fun x => φ x = g)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem φ hx)
  have hsumS : ∑ g ∈ G, (Sd.filter (fun x => φ x = g)).card ≤ Sd.card := by
    have := card_eq_sum_card_fiberwise (s := Sd.filter (fun x => φ x ∈ G)) (t := G)
      (f := φ) (fun x hx => (mem_filter.mp hx).2)
    have e2 : ∑ g ∈ G, ((Sd.filter (fun x => φ x ∈ G)).filter (fun x => φ x = g)).card
        = ∑ g ∈ G, (Sd.filter (fun x => φ x = g)).card := by
      apply sum_congr rfl; intro g hg
      congr 1; ext x; simp only [mem_filter]
      constructor
      · rintro ⟨⟨a, -⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, c ▸ hg⟩, c⟩
    rw [← e2, ← this]; exact card_filter_le _ _
  rw [hsumE]
  push_cast
  calc ∑ g ∈ G, ((E.filter (fun x => φ x = g)).card : ℝ)
      ≤ ∑ g ∈ G, C * ((Sd.filter (fun x => φ x = g)).card : ℝ) := sum_le_sum group
    _ = C * ((∑ g ∈ G, (Sd.filter (fun x => φ x = g)).card : ℕ) : ℝ) := by
        rw [← mul_sum]; push_cast; rfl
    _ ≤ C * Sd.card := by
        apply mul_le_mul_of_nonneg_left _ hc; exact_mod_cast hsumS

/-- no odd input in the shifted segment: midpoints are 2^l v with v in one residue class -/
theorem tagged_flat {n k i l y u : ℕ} (hi : 0 < i) (hl : l ≤ n)
    (hlo : 3 ^ k < y) (hup : y < 2 * 3 ^ k) (Mx : ℝ) (hM0 : 0 ≤ Mx)
    (hM : ∀ w : ℕ, w % 3 ≠ 0 → (size (fun _ => True) i n w : ℝ) ≤ Mx) :
    ∃ c : ℕ, (((entrySet n y i u).filter (fun x => K (n + l) x = i)).card : ℝ)
      ≤ size (S i c) (k - i) (n - l) y * Mx := by
  set E := (entrySet n y i u).filter (fun x => K (n + l) x = i) with hE
  rcases E.eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · refine ⟨0, ?_⟩; rw [he]; simp only [card_empty, Nat.cast_zero]; positivity
  have efacts : ∀ x ∈ E, (0 < x ∧ K n x = i ∧ R (2 * n) x = y ∧ K (2 * n) x = k ∧
      R n x % 3 ^ i = u) ∧ K (n + l) x = i := by
    intro x hx
    rw [hE, mem_filter] at hx
    exact ⟨entry_facts hlo hup x hx.1, hx.2⟩
  -- the midpoint is 2^l times the value at the shifted cut
  have flat : ∀ x ∈ E, R n x = 2 ^ l * R (n + l) x := by
    intro x hx
    obtain ⟨⟨hp, hKx, -, -, -⟩, hdx⟩ := efacts x hx
    have hb := block n l x
    have hK0 : K l (R n x) = 0 := by rw [hKx] at hb; omega
    have hq := quotient l (R n x)
    have hlab := label l (R n x)
    rw [hK0, pow_zero, Nat.div_one] at hq
    rw [hK0, pow_zero, Nat.mod_one] at hlab
    have hm : R n x % 2 ^ l = 0 := by
      by_contra hne
      have := pos (n := l) (Nat.pos_of_ne_zero hne)
      omega
    rw [hb.1, hq]
    have := Nat.div_add_mod (R n x) (2 ^ l)
    omega
  have cop : Nat.Coprime (2 ^ l) (3 ^ i) := Nat.Coprime.pow _ _ (by norm_num)
  refine ⟨R (n + l) x0 % 3 ^ i, ?_⟩
  apply CutProfileTagged.fibre_le (fun x => R (n + l) x)
  · intro x hx
    obtain ⟨⟨hp, hKx, hRx, hKkx, hux⟩, hdx⟩ := efacts x hx
    obtain ⟨⟨-, -, -, -, hu0⟩, -⟩ := efacts x0 hx0
    have s := split_at hl x
    rw [mem]
    refine ⟨pos hp, ?_, ?_, ?_⟩
    · show R (n + l) x % 3 ^ i = R (n + l) x0 % 3 ^ i
      have e1 := flat x hx
      have e0 := flat x0 hx0
      rw [e1] at hux; rw [e0] at hu0
      have : 2 ^ l * R (n + l) x ≡ 2 ^ l * R (n + l) x0 [MOD 3 ^ i] := by
        unfold Nat.ModEq; rw [hux, hu0]
      exact Nat.ModEq.cancel_left_of_coprime (by
        rw [Nat.gcd_comm]; exact cop) this
    · omega
    · rw [← s.1, hRx]
  · intro v _
    rcases (E.filter (fun x => R (n + l) x = v)).eq_empty_or_nonempty with he | ⟨x1, hx1⟩
    · rw [he]; simpa using hM0
    rw [mem_filter] at hx1
    have hw : R n x1 % 3 ≠ 0 := indiv n x1 (by rw [(efacts x1 hx1.1).1.2.1]; exact hi)
    have hsub : E.filter (fun x => R (n + l) x = v) ⊆ fiber (fun _ => True) i n (R n x1) := by
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨⟨hp, hKx, -, -, -⟩, -⟩ := efacts x hx.1
      rw [mem]
      refine ⟨hp, trivial, hKx, ?_⟩
      rw [flat x hx.1, flat x1 hx1.1, hx.2, hx1.2]
    calc _ ≤ (size (fun _ => True) i n (R n x1) : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ Mx := hM _ hw

end CutProfileTagged



/-! Interface: InverseSublinearBias in terms of FourthLift.size. Own proof. -/

namespace CutProfileSublinear
open FourthLift Finset
open scoped Classical

theorem size_eq_F (n k z : ℕ) :
    size (fun _ => True) k n z
      = ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => R n x = z ∧
          ((Finset.range n).filter (fun j => R j x % 2 = 1)).card = k)).card := by
  unfold size fiber K
  congr 1
  ext x
  simp only [mem_filter, true_and]
  tauto

theorem gbound (z : ℕ) :
    |(7 - (((Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))).sum
      (fun b => (b : ℝ)))) / 2| ≤ 7 := by
  set A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))
  have h0 : 0 ≤ A.sum (fun b => (b : ℝ)) := sum_nonneg (fun _ _ => by positivity)
  have h1 : A.sum (fun b => (b : ℝ)) ≤ (Finset.Icc (1 : ℕ) 6).sum (fun b => (b : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have h2 : (Finset.Icc (1 : ℕ) 6).sum (fun b => (b : ℝ)) = 21 := by
    rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]
    norm_num
  rw [abs_le]; constructor <;> linarith

/-- InverseSublinearBias with the first-order term absorbed -/
theorem isb : ∃ M : ℕ, ∃ C : ℝ, 1 ≤ M ∧ 0 < C ∧ ∀ n k z : ℕ, 2 ≤ k → M * k ≤ n → z % 3 ≠ 0 →
    |((2 * 3 ^ (k - 1) * size (fun _ => True) k n z : ℕ) : ℝ) / (n.choose k : ℝ) - 1|
      ≤ C * ((k : ℝ) / n) := by
  obtain ⟨M, C, hM, hC, hb⟩ := Conjectures.Collatz.InverseSublinearBias
  refine ⟨M, C + 7, hM, by linarith, ?_⟩
  intro n k z hk hn hz
  have h := hb n k z hk hn hz
  simp only at h
  rw [size_eq_F]
  have hx0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  have hx1 : (k : ℝ) / n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · rw [div_le_one (by exact_mod_cast h0)]
      have : k ≤ n := le_trans (Nat.le_mul_of_pos_left k (by omega)) hn
      exact_mod_cast this
  have hg := gbound z
  have hx2 : ((k : ℝ) / n) ^ 2 ≤ (k : ℝ) / n := by nlinarith
  have hgx : |(7 - (((Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))).sum
      (fun b => (b : ℝ)))) / 2 * ((k : ℝ) / n)| ≤ 7 * ((k : ℝ) / n) := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_right hg hx0
  calc _ ≤ |((2 * 3 ^ (k - 1) * ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => R n x = z ∧
          ((Finset.range n).filter (fun j => R j x % 2 = 1)).card = k)).card : ℕ) : ℝ)
            / (n.choose k : ℝ) - 1
          - (7 - (((Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))).sum
            (fun b => (b : ℝ)))) / 2 * ((k : ℝ) / n)|
        + |(7 - (((Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))).sum
            (fun b => (b : ℝ)))) / 2 * ((k : ℝ) / n)| := by
          have := abs_add_le (((2 * 3 ^ (k - 1) * ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => R n x = z ∧
            ((Finset.range n).filter (fun j => R j x % 2 = 1)).card = k)).card : ℕ) : ℝ)
              / (n.choose k : ℝ) - 1
            - (7 - (((Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))).sum
              (fun b => (b : ℝ)))) / 2 * ((k : ℝ) / n))
            ((7 - (((Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))).sum
              (fun b => (b : ℝ)))) / 2 * ((k : ℝ) / n))
          simpa using this
    _ ≤ C * ((k : ℝ) / n) ^ 2 + 7 * ((k : ℝ) / n) := by
          gcongr
          exact h
    _ ≤ (C + 7) * ((k : ℝ) / n) := by nlinarith

/-- two-sided form for every layer k (k = 0, 1 from `ordinary`) -/
theorem isb_all : ∃ M : ℕ, ∃ C : ℝ, 1 ≤ M ∧ 3 ≤ C ∧ ∀ n k z : ℕ, M * k ≤ n → z % 3 ≠ 0 →
    |((wt k * size (fun _ => True) k n z : ℕ) : ℝ) - (n.choose k : ℝ)|
      ≤ C * ((k : ℝ) / n) * (n.choose k : ℝ) := by
  obtain ⟨M, C, hM, hC, hb⟩ := isb
  refine ⟨M, C + 3, hM, by linarith, ?_⟩
  intro n k z hn hz
  have hord := ordinary n k z hz
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp only [low, top, Nat.choose_zero_right] at hord
      have : wt 0 * size (fun _ => True) 0 n z = 1 := le_antisymm hord.2 hord.1
      rw [this]; simp
    · simp only [low, top, Nat.choose_one_right] at hord
      have h1 : (n : ℝ) - 3 ≤ ((wt 1 * size (fun _ => True) 1 n z : ℕ) : ℝ) := by
        have := hord.1
        have h' : ((n - 3 : ℕ) : ℝ) ≤ ((wt 1 * size (fun _ => True) 1 n z : ℕ) : ℝ) := by exact_mod_cast this
        have h'' : (n : ℝ) - 3 ≤ ((n - 3 : ℕ) : ℝ) := by
          rcases le_or_gt 3 n with h3 | h3
          · rw [Nat.cast_sub h3]; norm_num
          · rw [Nat.sub_eq_zero_of_le h3.le]; push_cast
            have : (n : ℝ) < 3 := by exact_mod_cast h3
            linarith
        linarith
      have h2 : ((wt 1 * size (fun _ => True) 1 n z : ℕ) : ℝ) ≤ (n : ℝ) + 3 := by
        have := hord.2
        have h' : ((wt 1 * size (fun _ => True) 1 n z : ℕ) : ℝ) ≤ ((n + 3 * 1 : ℕ) : ℝ) := by
          exact_mod_cast this
        have e3 : ((n + 3 * 1 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; ring
        linarith
      rw [Nat.choose_one_right]
      have hn1 : 1 ≤ n := le_trans (by omega) hn
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
      have e : (C + 3) * (((1 : ℕ) : ℝ) / n) * (n : ℝ) = C + 3 := by
        push_cast; field_simp
      rw [e, abs_le]; constructor <;> linarith
  · have h := hb n k z hk hn hz
    have hpos : (0 : ℝ) < (n.choose k : ℝ) := by
      have : k ≤ n := le_trans (Nat.le_mul_of_pos_left k (by omega)) hn
      exact_mod_cast Nat.choose_pos this
    have hwt : wt k = 2 * 3 ^ (k - 1) := by
      unfold wt q; rw [if_neg (by omega)]
    rw [hwt]
    have e : ((2 * 3 ^ (k - 1) * size (fun _ => True) k n z : ℕ) : ℝ) - (n.choose k : ℝ)
        = (((2 * 3 ^ (k - 1) * size (fun _ => True) k n z : ℕ) : ℝ) / (n.choose k : ℝ) - 1)
          * (n.choose k : ℝ) := by
      field_simp
    rw [e, abs_mul, abs_of_pos hpos]
    have hx : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
    calc _ ≤ C * ((k : ℝ) / n) * (n.choose k : ℝ) := mul_le_mul_of_nonneg_right h hpos.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        nlinarith

end CutProfileSublinear



/-! Residue count of the final gap (guide part C, case r = 0). -/

namespace CutProfileResidue
open FourthLift Finset
open scoped Classical

theorem unit_D {h z b : ℕ} (hh : 0 < h) (hok : ok h z b) : D z b % 3 ≠ 0 := by
  obtain ⟨-, h3, h9⟩ := hok
  rcases h9 with h0 | h9
  · omega
  unfold D
  intro hc
  have e : 2 ^ b * z = 3 * ((2 ^ b * z - 1) / 3) + 1 := by omega
  apply h9
  obtain ⟨t, ht⟩ : 3 ∣ (2 ^ b * z - 1) / 3 := Nat.dvd_of_mod_eq_zero hc
  rw [e, ht]; omega

theorem ok_mono {j z b : ℕ} (h : ok (j + 1) z b) : ok j z b := by
  obtain ⟨h0, h3, h9⟩ := h
  refine ⟨h0, h3, ?_⟩
  rcases h9 with h9 | h9
  · omega
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · left; exact hj
    · right; exact h9

/-- q(i+1) * #(residue class) ≤ 2 * #(all) + 2 q(i+1) * #(one fewer odd step) -/
theorem residue_count {i c : ℕ} (hi : 0 < i) :
    ∀ j m z : ℕ, z % 3 ≠ 0 →
      (q (i + 1) : ℝ) * size (S i c) (j + 1) m z
        ≤ 2 * size (fun _ => True) (j + 1) m z + 2 * q (i + 1) * size (fun _ => True) j m z := by
  intro j
  induction j with
  | zero =>
    intro m z hz
    have hl := last_bound i c m z hi
    have hord1 := ordinary m 1 z hz
    have hord0 := ordinary m 0 z hz
    simp only [low, top, Nat.choose_zero_right, Nat.choose_one_right] at hord0 hord1
    have h0 : wt 0 * size (fun _ => True) 0 m z = 1 := le_antisymm hord0.2 hord0.1
    have hw0 : wt 0 = 1 := by unfold wt; simp
    have hw1 : wt 1 = 2 := by unfold wt q; simp
    rw [hw0, one_mul] at h0
    rw [hw1] at hord1
    have hq : 6 ≤ q (i + 1) := by
      unfold q
      have : 3 ≤ 3 ^ i := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      simp only [Nat.add_sub_cancel]; omega
    have key : q (i + 1) * size (S i c) 1 m z
        ≤ 2 * size (fun _ => True) 1 m z + 2 * q (i + 1) * size (fun _ => True) 0 m z := by
      rw [h0]; omega
    exact_mod_cast key
  | succ j ih =>
    intro m z hz
    have tP := tails (S i c) (j + 1) m z
    have tT := tails (fun _ => True) (j + 1) m z
    have tT' := tails (fun _ => True) j m z
    rw [tP, tT, tT']
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro b _
    by_cases hok : ok (j + 1) z b
    · have hok' := ok_mono hok
      simp only [if_pos hok, if_pos hok']
      exact ih (m - b) (D z b) (unit_D (by omega) hok)
    · simp only [if_neg hok]
      have : (0 : ℝ) ≤ 2 * q (i + 1) * ((if ok j z b then size (fun _ => True) j (m - b) (D z b) else 0 : ℕ) : ℝ) := by
        positivity
      push_cast at this ⊢
      linarith

end CutProfileResidue



/-! Binomial ratio bounds for the cut profile. Own proofs, Mathlib only. -/

namespace CutProfileRatios
open Finset

/-- C(n-l,j) n^j ≤ C(n,j) (n-l)^j -/
theorem choose_shift_nat (n l : ℕ) (hl : l ≤ n) :
    ∀ j : ℕ, (n - l).choose j * n ^ j ≤ n.choose j * (n - l) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 := Nat.choose_succ_right_eq (n - l) j
    have e2 := Nat.choose_succ_right_eq n j
    have key : (n - l).choose (j + 1) * n ^ (j + 1) * (j + 1)
        ≤ n.choose (j + 1) * (n - l) ^ (j + 1) * (j + 1) := by
      have h1 : (n - l).choose (j + 1) * n ^ (j + 1) * (j + 1)
          = ((n - l).choose j * n ^ j) * ((n - l - j) * n) := by
        rw [show (n - l).choose (j + 1) * n ^ (j + 1) * (j + 1)
          = ((n - l).choose (j + 1) * (j + 1)) * n ^ (j + 1) by ring, e1]; ring
      have h2 : n.choose (j + 1) * (n - l) ^ (j + 1) * (j + 1)
          = (n.choose j * (n - l) ^ j) * ((n - j) * (n - l)) := by
        rw [show n.choose (j + 1) * (n - l) ^ (j + 1) * (j + 1)
          = (n.choose (j + 1) * (j + 1)) * (n - l) ^ (j + 1) by ring, e2]; ring
      rw [h1, h2]
      have hp : (n - l - j) * n ≤ (n - j) * (n - l) := by
        rcases le_or_gt j (n - l) with hj | hj
        · obtain ⟨a, ha⟩ : ∃ a, n - l = j + a := ⟨n - l - j, by omega⟩
          obtain ⟨b, hb⟩ : ∃ b, n = n - l + b := ⟨l, by omega⟩
          have e3 : n - l - j = a := by omega
          have e4 : n - j = a + b := by omega
          rw [e3, e4, ha, hb, ha]; nlinarith
        · rw [show n - l - j = 0 by omega]; simp
      exact Nat.mul_le_mul ih hp
    exact Nat.le_of_mul_le_mul_right key (by omega)

/-- C(n-l,j) ≤ C(n,j) exp(-l j / n) -/
theorem choose_shift_exp (n l j : ℕ) (hl : l ≤ n) (hn : 0 < n) :
    ((n - l).choose j : ℝ) ≤ (n.choose j : ℝ) * Real.exp (-(l : ℝ) * j / n) := by
  have h := choose_shift_nat n l hl j
  have hr : ((n - l).choose j : ℝ) * (n : ℝ) ^ j ≤ (n.choose j : ℝ) * ((n - l : ℕ) : ℝ) ^ j := by
    exact_mod_cast h
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (0 : ℝ) < (n : ℝ) ^ j := by positivity
  have hb : ((n - l : ℕ) : ℝ) / n ≤ Real.exp (-(l : ℝ) / n) := by
    rw [Nat.cast_sub hl]
    have := Real.add_one_le_exp (-(l : ℝ) / n)
    have e : ((n : ℝ) - l) / n = -(l : ℝ) / n + 1 := by field_simp; ring
    linarith
  have hb0 : (0 : ℝ) ≤ ((n - l : ℕ) : ℝ) / n := by positivity
  have hbj : (((n - l : ℕ) : ℝ) / n) ^ j ≤ Real.exp (-(l : ℝ) / n) ^ j := pow_le_pow_left₀ hb0 hb j
  rw [← Real.exp_nat_mul] at hbj
  have e2 : (j : ℝ) * (-(l : ℝ) / n) = -(l : ℝ) * j / n := by ring
  rw [e2] at hbj
  have hc : (0 : ℝ) ≤ (n.choose j : ℝ) := by positivity
  calc ((n - l).choose j : ℝ) = ((n - l).choose j : ℝ) * (n : ℝ) ^ j / (n : ℝ) ^ j := by
        field_simp
    _ ≤ (n.choose j : ℝ) * ((n - l : ℕ) : ℝ) ^ j / (n : ℝ) ^ j := by
        apply div_le_div_of_nonneg_right hr hpow.le
    _ = (n.choose j : ℝ) * (((n - l : ℕ) : ℝ) / n) ^ j := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbj hc

/-- C(m, j-r) (m-j+1)^r ≤ C(m,j) j^r -/
theorem choose_down (m j : ℕ) (hj : j ≤ m) :
    ∀ r : ℕ, r ≤ j → (m.choose (j - r) : ℝ) * ((m : ℝ) - j + 1) ^ r ≤ (m.choose j : ℝ) * (j : ℝ) ^ r := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have ih' := ih (by omega)
    set a := j - (r + 1) with ha
    have hja : j - r = a + 1 := by omega
    have e := Nat.choose_succ_right_eq m a
    rw [← hja] at e
    have er : ((m.choose (j - r) : ℕ) : ℝ) * ((j - r : ℕ) : ℝ) = (m.choose a : ℝ) * ((m - a : ℕ) : ℝ) := by
      rw [hja]; push_cast; exact_mod_cast (by rw [hja] at e; exact e)
    have hma : ((m - a : ℕ) : ℝ) = (m : ℝ) - a := by rw [Nat.cast_sub (by omega)]
    have hjr : ((j - r : ℕ) : ℝ) = (j : ℝ) - r := by rw [Nat.cast_sub (by omega)]
    have haj : (a : ℝ) = (j : ℝ) - r - 1 := by
      have : a + r + 1 = j := by omega
      have : (a : ℝ) + r + 1 = j := by exact_mod_cast this
      linarith
    rw [hma, hjr] at er
    have hpos : (0 : ℝ) < (m : ℝ) - a := by
      have : (j : ℝ) ≤ m := by exact_mod_cast hj
      have : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
      push_cast at this; linarith
    have hq : (0 : ℝ) ≤ (m : ℝ) - j + 1 := by
      have : (j : ℝ) ≤ m := by exact_mod_cast hj
      linarith
    have hca : (m.choose a : ℝ) = (m.choose (j - r) : ℝ) * ((j : ℝ) - r) / ((m : ℝ) - a) := by
      rw [eq_div_iff hpos.ne']; linarith
    rw [hca]
    have hjr0 : (0 : ℝ) ≤ (j : ℝ) - r := by
      have : (r : ℝ) + 1 ≤ j := by exact_mod_cast hr
      linarith
    have step : ((j : ℝ) - r) * ((m : ℝ) - j + 1) ≤ (j : ℝ) * ((m : ℝ) - a) := by
      rw [haj]; nlinarith
    have hC0 : (0 : ℝ) ≤ (m.choose (j - r) : ℝ) := by positivity
    have hqr : (0 : ℝ) ≤ ((m : ℝ) - j + 1) ^ r := pow_nonneg hq r
    calc (m.choose (j - r) : ℝ) * ((j : ℝ) - r) / ((m : ℝ) - a) * ((m : ℝ) - j + 1) ^ (r + 1)
        = (m.choose (j - r) : ℝ) * ((m : ℝ) - j + 1) ^ r
            * (((j : ℝ) - r) * ((m : ℝ) - j + 1) / ((m : ℝ) - a)) := by
          rw [pow_succ]; field_simp
      _ ≤ (m.choose j : ℝ) * (j : ℝ) ^ r * (j : ℝ) := by
          apply mul_le_mul ih' _ (by positivity) (by positivity)
          rw [div_le_iff₀ hpos]; linarith
      _ = (m.choose j : ℝ) * (j : ℝ) ^ (r + 1) := by ring

end CutProfileRatios



/-! The split-sample law p_i = C(n,i)C(n,j)/C(2n,k) against b_i = C(k,i)/2^k:
(C(n,i) C(n,j) 2^k)^2 ≤ 2 (C(k,i) C(2n,k))^2 when i + j = k ≤ n. Own proof. -/

namespace CutProfileHyper

noncomputable def X (n i j : ℕ) : ℝ := (n.choose i : ℝ) * (n.choose j : ℝ) * 2 ^ (i + j)
noncomputable def Y (n i j : ℕ) : ℝ := ((i + j).choose i : ℝ) * ((2 * n).choose (i + j) : ℝ)

theorem Y_pos {n i j : ℕ} (h : i + j ≤ 2 * n) : 0 < Y n i j := by
  unfold Y
  have h1 : 0 < (i + j).choose i := Nat.choose_pos (by omega)
  have h2 : 0 < (2 * n).choose (i + j) := Nat.choose_pos h
  positivity

theorem X_nonneg (n i j : ℕ) : 0 ≤ X n i j := by unfold X; positivity

/-- step in j: X(i,j+1) Y(i,j) ≤ X(i,j) Y(i,j+1) for i ≤ j -/
theorem step_j {n i j : ℕ} (hij : i ≤ j) (hjn : j + 1 ≤ n) :
    X n i (j + 1) * Y n i j ≤ X n i j * Y n i (j + 1) := by
  have e1 := Nat.choose_succ_right_eq n j
  have e2 := Nat.add_one_mul_choose_eq (i + j) j
  have e3 := Nat.choose_succ_right_eq (2 * n) (i + j)
  have s1 : (i + j).choose i = (i + j).choose j := by
    rw [Nat.choose_symm_add]
  have s2 : (i + (j + 1)).choose i = (i + j + 1).choose (j + 1) := by
    rw [show i + (j + 1) = i + j + 1 by omega]
    have := Nat.choose_symm_add (a := i) (b := j + 1)
    rw [show i + (j + 1) = i + j + 1 by omega] at this
    exact this
  have r1 : ((n.choose (j + 1) : ℕ) : ℝ) * (j + 1) = (n.choose j : ℝ) * ((n : ℝ) - j) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) e1
    push_cast at this; rw [Nat.cast_sub (by omega)] at this; exact this
  have r2 : (((i + j + 1).choose (j + 1) : ℕ) : ℝ) * (j + 1) = ((i + j).choose j : ℝ) * ((i : ℝ) + j + 1) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) e2
    push_cast at this; linarith
  have r3 : (((2 * n).choose (i + j + 1) : ℕ) : ℝ) * ((i : ℝ) + j + 1)
      = ((2 * n).choose (i + j) : ℝ) * (2 * (n : ℝ) - i - j) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) e3
    push_cast at this; rw [Nat.cast_sub (by omega)] at this; push_cast at this
    rw [show i + j + 1 = i + (j + 1) by omega] at this ⊢
    linarith
  unfold X Y
  rw [s2, s1]
  rw [show i + (j + 1) = i + j + 1 by omega]
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hs : (0 : ℝ) < (i : ℝ) + j + 1 := by positivity
  set A := (n.choose i : ℝ)
  set B := (n.choose j : ℝ)
  set B' := ((n.choose (j + 1) : ℕ) : ℝ)
  set Cc := ((i + j).choose j : ℝ)
  set C' := (((i + j + 1).choose (j + 1) : ℕ) : ℝ)
  set D := ((2 * n).choose (i + j) : ℝ)
  set D' := (((2 * n).choose (i + j + 1) : ℕ) : ℝ)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ Cc := by positivity
  have hD : 0 ≤ D := by positivity
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  -- multiply out by (j+1)^2 (i+j+1)
  have key : (A * B' * 2 ^ (i + j + 1) * (Cc * D)) * (((j : ℝ) + 1) * ((j : ℝ) + 1) * ((i : ℝ) + j + 1))
      ≤ (A * B * 2 ^ (i + j) * (C' * D')) * (((j : ℝ) + 1) * ((j : ℝ) + 1) * ((i : ℝ) + j + 1)) := by
    have L : (A * B' * 2 ^ (i + j + 1) * (Cc * D)) * (((j : ℝ) + 1) * ((j : ℝ) + 1) * ((i : ℝ) + j + 1))
        = (A * B * 2 ^ (i + j) * Cc * D) * (2 * ((n : ℝ) - j) * ((j : ℝ) + 1) * ((i : ℝ) + j + 1)) := by
      rw [pow_succ]
      have : B' * ((j : ℝ) + 1) = B * ((n : ℝ) - j) := r1
      linear_combination (A * 2 ^ (i + j) * 2 * Cc * D * ((j : ℝ) + 1) * ((i : ℝ) + j + 1)) * this
    have R : (A * B * 2 ^ (i + j) * (C' * D')) * (((j : ℝ) + 1) * ((j : ℝ) + 1) * ((i : ℝ) + j + 1))
        = (A * B * 2 ^ (i + j) * Cc * D) * ((2 * (n : ℝ) - i - j) * ((j : ℝ) + 1) * ((i : ℝ) + j + 1)) := by
      have h2 : C' * ((j : ℝ) + 1) = Cc * ((i : ℝ) + j + 1) := r2
      have h3 : D' * ((i : ℝ) + j + 1) = D * (2 * (n : ℝ) - i - j) := r3
      linear_combination (A * B * 2 ^ (i + j) * ((j : ℝ) + 1) * D' * ((i : ℝ) + j + 1)) * h2
        + (A * B * 2 ^ (i + j) * ((j : ℝ) + 1) * Cc * ((i : ℝ) + j + 1)) * h3
    rw [L, R]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hs.le
    apply mul_le_mul_of_nonneg_right _ hj1.le
    linarith
  exact le_of_mul_le_mul_right key (by positivity)

/-- the ratio X/Y decreases in j for j ≥ i -/
theorem ratio_j {n i : ℕ} : ∀ t : ℕ, i + t ≤ n →
    X n i (i + t) * Y n i i ≤ X n i i * Y n i (i + t) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have ih' := ih (by omega)
    have hs := step_j (n := n) (i := i) (j := i + t) (by omega) (by omega)
    rw [show i + (t + 1) = i + t + 1 by omega]
    have hY0 : 0 < Y n i (i + t) := Y_pos (by omega)
    have hYi : 0 < Y n i i := Y_pos (by omega)
    have hY1 : 0 < Y n i (i + t + 1) := Y_pos (by omega)
    have hXi := X_nonneg n i i
    -- X(t+1)/Y(t+1) ≤ X(t)/Y(t) ≤ X(i)/Y(i)
    have a1 : X n i (i + t + 1) / Y n i (i + t + 1) ≤ X n i (i + t) / Y n i (i + t) := by
      rw [div_le_div_iff₀ hY1 hY0]; linarith
    have a2 : X n i (i + t) / Y n i (i + t) ≤ X n i i / Y n i i := by
      rw [div_le_div_iff₀ hY0 hYi]; linarith
    have := le_trans a1 a2
    rw [div_le_div_iff₀ hY1 hYi] at this
    linarith

/-- diagonal: (X(i,i)/Y(i,i))^2 (4(n-i)+1) ≤ 4n+1 -/
theorem diag : ∀ i n : ℕ, i ≤ n →
    (X n i i) ^ 2 * (4 * ((n : ℝ) - i) + 1) ≤ (Y n i i) ^ 2 * (4 * n + 1) := by
  intro i
  induction i with
  | zero =>
    intro n _
    unfold X Y; simp
  | succ i ih =>
    intro n h
    have ih' := ih n (by omega)
    -- identities
    have e1 := Nat.choose_succ_right_eq n i
    have e2 := Nat.succ_mul_centralBinom_succ i
    have e3 := Nat.choose_succ_right_eq (2 * n) (2 * i)
    have e4 := Nat.choose_succ_right_eq (2 * n) (2 * i + 1)
    have r1 : ((n.choose (i + 1) : ℕ) : ℝ) * (i + 1) = (n.choose i : ℝ) * ((n : ℝ) - i) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) e1
      push_cast at this; rw [Nat.cast_sub (by omega)] at this; exact this
    have r2 : ((i + 1 : ℕ) : ℝ) * (((i + 1) + (i + 1)).choose (i + 1) : ℝ)
        = 2 * (2 * (i : ℝ) + 1) * ((i + i).choose i : ℝ) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) e2
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
      rw [show (i + 1) + (i + 1) = 2 * (i + 1) by ring, show i + i = 2 * i by ring]
      push_cast at this ⊢; linarith
    have r3 : (((2 * n).choose (2 * i + 1) : ℕ) : ℝ) * (2 * (i : ℝ) + 1)
        = ((2 * n).choose (2 * i) : ℝ) * (2 * (n : ℝ) - 2 * i) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) e3
      push_cast at this; rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
    have r4 : (((2 * n).choose (2 * i + 2) : ℕ) : ℝ) * (2 * (i : ℝ) + 2)
        = (((2 * n).choose (2 * i + 1) : ℕ) : ℝ) * (2 * (n : ℝ) - 2 * i - 1) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) e4
      push_cast at this; rw [Nat.cast_sub (by omega)] at this; push_cast at this
      rw [show 2 * i + 1 + 1 = 2 * i + 2 by ring] at this; linarith
    unfold X Y at ih' ⊢
    rw [show i + 1 + (i + 1) = 2 * i + 2 by ring] at *
    rw [show i + i = 2 * i by ring] at ih'
    have hcb : (((i + 1) + (i + 1)).choose (i + 1) : ℝ) = ((2 * i + 2).choose (i + 1) : ℝ) := by
      rw [show (i + 1) + (i + 1) = 2 * i + 2 by ring]
    rw [show i + i = 2 * i by ring] at r2
    set a := (n.choose i : ℝ)
    set a' := ((n.choose (i + 1) : ℕ) : ℝ)
    set c := ((2 * i).choose i : ℝ)
    set c' := ((2 * i + 2).choose (i + 1) : ℝ)
    set d := ((2 * n).choose (2 * i) : ℝ)
    set d1 := (((2 * n).choose (2 * i + 1) : ℕ) : ℝ)
    set d' := (((2 * n).choose (2 * i + 2) : ℕ) : ℝ)
    set m : ℝ := (n : ℝ) - i with hm
    have hm1 : 1 ≤ m := by
      have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
      push_cast at this; rw [hm]; linarith
    have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    -- X' (i+1)^2 = 4 m^2 X ; Y' (i+1)^2 = 2m(2m-1) Y
    have hX : a' * a' * 2 ^ (2 * i + 2) * (((i : ℝ) + 1) * ((i : ℝ) + 1))
        = (a * a * 2 ^ (2 * i)) * (4 * m * m) := by
      have : a' * ((i : ℝ) + 1) = a * m := r1
      rw [show (2 : ℝ) ^ (2 * i + 2) = 2 ^ (2 * i) * 4 by rw [pow_add]; norm_num]
      linear_combination (a' * ((i : ℝ) + 1) + a * m) * 2 ^ (2 * i) * 4 * this
    have hY : c' * d' * (((i : ℝ) + 1) * ((i : ℝ) + 1)) = (c * d) * (2 * m * (2 * m - 1)) := by
      have h2 : ((i + 1 : ℕ) : ℝ) * c' = 2 * (2 * (i : ℝ) + 1) * c := r2
      push_cast at h2
      -- d' (2i+2)(2i+1) = d (2m)(2m-1)
      have h34 : d' * ((2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 1)) = d * (2 * m) * (2 * m - 1) := by
        have e : d' * ((2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 1))
            = (d1 * (2 * (n : ℝ) - 2 * i - 1)) * (2 * (i : ℝ) + 1) := by rw [← r4]; ring
        rw [e, hm]
        linear_combination (2 * (n : ℝ) - 2 * i - 1) * r3
      have hi2 : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
      have : c' * d' * (((i : ℝ) + 1) * ((i : ℝ) + 1)) * (2 * (2 * (i : ℝ) + 1))
          = (c * d) * (2 * m * (2 * m - 1)) * (2 * (2 * (i : ℝ) + 1)) := by
        linear_combination (c' * ((i : ℝ) + 1)) * h34 + (d * (2 * m) * (2 * m - 1)) * h2
      exact mul_right_cancel₀ (by positivity) this
    have hpoly : 4 * m ^ 2 * (4 * m - 3) ≤ (2 * m - 1) ^ 2 * (4 * m + 1) := by nlinarith
    have hgoal : (4 * ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) + 1) = 4 * m - 3 := by
      rw [hm]; push_cast; ring
    rw [hgoal]
    have hX0 : 0 ≤ (a * a * 2 ^ (2 * i)) ^ 2 := sq_nonneg _
    have hm3 : 0 ≤ 4 * m - 3 := by linarith
    have hn1 : (0 : ℝ) ≤ 4 * n + 1 := by positivity
    have hih : (a * a * 2 ^ (2 * i)) ^ 2 * (4 * m + 1) ≤ (c * d) ^ 2 * (4 * n + 1) := by
      rw [hm]; exact ih'
    have hq : 0 < (((i : ℝ) + 1) * ((i : ℝ) + 1)) ^ 2 := by positivity
    have big : (a' * a' * 2 ^ (2 * i + 2)) ^ 2 * (4 * m - 3) * (((i : ℝ) + 1) * ((i : ℝ) + 1)) ^ 2
        ≤ (c' * d') ^ 2 * (4 * n + 1) * (((i : ℝ) + 1) * ((i : ℝ) + 1)) ^ 2 := by
      have L : (a' * a' * 2 ^ (2 * i + 2)) ^ 2 * (4 * m - 3) * (((i : ℝ) + 1) * ((i : ℝ) + 1)) ^ 2
          = (a * a * 2 ^ (2 * i)) ^ 2 * (4 * m ^ 2) * (4 * m ^ 2 * (4 * m - 3)) := by
        have : (a' * a' * 2 ^ (2 * i + 2) * (((i : ℝ) + 1) * ((i : ℝ) + 1))) ^ 2
            = ((a * a * 2 ^ (2 * i)) * (4 * m * m)) ^ 2 := by rw [hX]
        linear_combination (4 * m - 3) * this
      have R : (c' * d') ^ 2 * (4 * n + 1) * (((i : ℝ) + 1) * ((i : ℝ) + 1)) ^ 2
          = (c * d) ^ 2 * (4 * n + 1) * (2 * m * (2 * m - 1)) ^ 2 := by
        have : (c' * d' * (((i : ℝ) + 1) * ((i : ℝ) + 1))) ^ 2 = ((c * d) * (2 * m * (2 * m - 1))) ^ 2 := by
          rw [hY]
        linear_combination (4 * (n : ℝ) + 1) * this
      rw [L, R]
      calc (a * a * 2 ^ (2 * i)) ^ 2 * (4 * m ^ 2) * (4 * m ^ 2 * (4 * m - 3))
          ≤ (a * a * 2 ^ (2 * i)) ^ 2 * (4 * m ^ 2) * ((2 * m - 1) ^ 2 * (4 * m + 1)) := by
            apply mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = ((a * a * 2 ^ (2 * i)) ^ 2 * (4 * m + 1)) * (4 * m ^ 2 * (2 * m - 1) ^ 2) := by ring
        _ ≤ ((c * d) ^ 2 * (4 * n + 1)) * (4 * m ^ 2 * (2 * m - 1) ^ 2) := by
            apply mul_le_mul_of_nonneg_right hih (by positivity)
        _ = (c * d) ^ 2 * (4 * n + 1) * (2 * m * (2 * m - 1)) ^ 2 := by ring
    have := le_of_mul_le_mul_right big hq
    convert this using 2

/-- (C(n,i) C(n,j) 2^(i+j))^2 ≤ 2 (C(i+j,i) C(2n,i+j))^2 for i + j ≤ n -/
theorem split_le_binom (n i j : ℕ) (h : i + j ≤ n) : (X n i j) ^ 2 ≤ 2 * (Y n i j) ^ 2 := by
  -- symmetric in i, j
  have symm : ∀ a b : ℕ, X n a b = X n b a ∧ Y n a b = Y n b a := by
    intro a b
    unfold X Y
    refine ⟨by rw [add_comm a b]; ring, ?_⟩
    rw [add_comm a b, Nat.choose_symm_add]
  wlog hij : i ≤ j generalizing i j
  · have := this j i (by omega) (by omega)
    rw [(symm i j).1, (symm i j).2]; exact this
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hr := ratio_j (n := n) (i := i) t (by omega)
  have hd := diag i n (by omega)
  have hYi : 0 < Y n i i := Y_pos (by omega)
  have hYt : 0 < Y n i (i + t) := Y_pos (by omega)
  have hX0 := X_nonneg n i (i + t)
  have hXi := X_nonneg n i i
  have hni : (2 : ℝ) * n + 1 ≤ 4 * ((n : ℝ) - i) + 1 := by
    have : ((i + (i + t) : ℕ) : ℝ) ≤ n := by exact_mod_cast h
    push_cast at this; linarith
  have hdiag : (X n i i) ^ 2 ≤ 2 * (Y n i i) ^ 2 := by
    have hpos : (0 : ℝ) < 4 * ((n : ℝ) - i) + 1 := by
      have : (0 : ℝ) ≤ n := by positivity
      linarith
    have h2 : (Y n i i) ^ 2 * (4 * n + 1) ≤ 2 * (Y n i i) ^ 2 * (4 * ((n : ℝ) - i) + 1) := by
      have : (4 * (n : ℝ) + 1) ≤ 2 * (4 * ((n : ℝ) - i) + 1) := by linarith
      nlinarith [sq_nonneg (Y n i i)]
    have := le_trans hd h2
    exact le_of_mul_le_mul_right (by linarith) hpos
  -- X(i,i+t)/Y(i,i+t) ≤ X(i,i)/Y(i,i)
  have q1 : X n i (i + t) / Y n i (i + t) ≤ X n i i / Y n i i := by
    rw [div_le_div_iff₀ hYt hYi]; linarith
  have q2 : (X n i i / Y n i i) ^ 2 ≤ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]; linarith
  have q3 : (X n i (i + t) / Y n i (i + t)) ^ 2 ≤ 2 :=
    le_trans (pow_le_pow_left₀ (by positivity) q1 2) q2
  rw [div_pow, div_le_iff₀ (by positivity)] at q3
  linarith

end CutProfileHyper


