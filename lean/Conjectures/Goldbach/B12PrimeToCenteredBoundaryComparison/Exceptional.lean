import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Transfer
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Growth

noncomputable section
namespace B12P.Core
open Finset
open scoped Classical

lemma Green.ready {n : ℕ} (hg : Green n) : Ready n := by
  have hl : 0 ≤ L n := log_nn _
  have ht : L n ≤ T n := (log_J (le_refl n)).trans (J_T n)
  exact ⟨hg.1,hg.2.1,(pow_le_pow_left₀ hl ht 250).trans
    ((hg.power (by decide)).trans (Z_P hg.one))⟩

def squareIdx (n : ℕ) := (Icc 1 n).filter (fun t => P₀ n < t ^ 3)
def squareSet (n t : ℕ) := (Icc 1 (n / t ^ 2)).image (t ^ 2 * ·)
def bad (n : ℕ) := (range (n+1)).filter (fun m => ¬ Good n m)

lemma bad_subset (n : ℕ) :
    bad n ⊆ range (B₂ n * U n + 1) ∪ (squareIdx n).biUnion (squareSet n) := by
  intro m hm
  obtain ⟨hm,hbad⟩ := mem_filter.mp hm
  have hmn := Nat.le_of_lt_succ (mem_range.mp hm)
  by_cases hs : m ≤ B₂ n * U n
  · exact mem_union.mpr (.inl (mem_range.mpr (Nat.lt_succ_of_le hs)))
  have hm0 : 0 < m := by omega
  have hh : ¬ ∀ t : ℕ, P₀ n < t ^ 3 → ¬ t ^ 2 ∣ m :=
    fun h => hbad ⟨lt_of_not_ge hs,h⟩
  push Not at hh
  obtain ⟨t,hp,ht⟩ := hh
  have ht0 : 0 < t := by
    by_contra! h
    have h' : t = 0 := by omega
    simp [h'] at hp
  have htm := Nat.le_of_dvd hm0 ht
  have htn : t ≤ n := (Nat.le_self_pow (by decide) t).trans (htm.trans hmn)
  have hidx : t ∈ squareIdx n := mem_filter.mpr ⟨mem_Icc.mpr ⟨ht0,htn⟩,hp⟩
  refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨t,hidx,?_⟩))
  exact mem_image.mpr ⟨m / t ^ 2,mem_Icc.mpr ⟨Nat.div_pos htm (by positivity),
    Nat.div_le_div_right hmn⟩,Nat.mul_div_cancel' ht⟩

lemma bad_card (n : ℕ) :
    (bad n).card ≤ B₂ n * U n + 1 + ∑ t ∈ squareIdx n, n / t ^ 2 := by
  refine (card_le_card (bad_subset n)).trans ((card_union_le ..).trans ?_)
  rw [card_range]
  apply Nat.add_le_add_left
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro t _
  unfold squareSet
  exact card_image_le.trans (by simp)

lemma cutoff_le {n t : ℕ} (ht : P₀ n < t ^ 3) : Z n ≤ t := by
  apply (pow_le_pow_iff_left₀ (by unfold Z; positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  unfold Z
  rw [← Real.rpow_mul_natCast (by positivity),show (1 / 192 : ℝ) * ↑(3:ℕ) = 1 / 64 by norm_num]
  refine (Nat.lt_floor_add_one _).le.trans ?_
  exact_mod_cast (show P₀ n + 1 ≤ t ^ 3 from ht)

lemma bad_cost {n : ℕ} (hn : 1 ≤ n) : Z n * (bad n).card ≤ 3 * (n : ℝ) * J n := by
  have hz := Z_pos hn
  have hj := J_one n
  have h1 : Z n * (∑ t ∈ squareIdx n, (↑(n / t ^ 2 : ℕ) : ℝ)) ≤ (n : ℝ) * J n := by
    have hh : ∑ t ∈ squareIdx n, 1 / (t : ℝ) ≤ J n :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => by positivity)).trans (harmonic (le_refl n))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro t ht
    obtain ⟨hti,ht⟩ := mem_filter.mp ht
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (mem_Icc.mp hti).1
    rw [← mul_div_assoc,mul_one,le_div_iff₀ ht0]
    calc
      _ ≤ (t : ℝ) * (↑(n / t ^ 2 : ℕ) : ℝ) * t := by
        have := cutoff_le ht
        gcongr
      _ = (t : ℝ) ^ 2 * (↑(n / t ^ 2 : ℕ) : ℝ) := by ring
      _ ≤ _ := by exact_mod_cast Nat.mul_div_le n (t ^ 2)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (bad_card n)) hz.le).trans ?_
  push_cast
  rw [mul_add,mul_add,mul_one]
  have h2 : (n : ℝ) ≤ (n : ℝ) * J n := le_mul_of_one_le_right (Nat.cast_nonneg _) hj
  linarith only [h1,h2,Z_BU hn,Z_n hn]

def energy (n : ℕ) (f : ℕ → ℝ) := ∑ m ∈ range (n+1), f m ^ 2

def errConst (a : ℝ) : ℝ := (12 * a * 2 ^ 250) ^ 2 + 3 * (12 * a + 6) ^ 2

lemma errConst_nn (a : ℝ) : 0 ≤ errConst a := by unfold errConst; positivity

lemma energy_good {A₀ : ℝ} (hw : WaveBound A₀) {n B : ℕ} (hg : Green n)
    (hB : U n ≤ B) (hBn : B ≤ B₂ n) :
    (∑ m ∈ (range (n+1)).filter (Good n), err n B m ^ 2) * J n ^ 200 ≤
    (12 * A₀ * 2 ^ 250) ^ 2 * (n : ℝ) := by
  let c : ℝ := 12 * A₀ * 2 ^ 250
  let s := (range (n+1)).filter (Good n)
  have hj := J_one n
  have hj0 := J_pos n
  have hstep (m : ℕ) (hm : m ∈ s) :
      err n B m ^ 2 * J n ^ 200 ≤ c ^ 2 / J n ^ 256 * tau m ^ 8 := by
    obtain ⟨hmi,hgood⟩ := mem_filter.mp hm
    have he := err_good hw hg.ready hB hBn (Nat.le_of_lt_succ (mem_range.mp hmi)) hgood
    rw [← sq_abs]
    calc
      _ ≤ (c * tau m ^ 4 / J n ^ 248) ^ 2 * J n ^ 200 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he 2) (by positivity)
      _ = (c ^ 2 * tau m ^ 8) / J n ^ 296 := by field_simp
      _ ≤ (c ^ 2 * tau m ^ 8) / J n ^ 256 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hj (by decide))
      _ = _ := by ring
  have hs : (∑ m ∈ s, tau m ^ 8) ≤ (n : ℝ) * J n ^ 256 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (moment n 8 (by decide))
  rw [sum_mul]
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ c ^ 2 / J n ^ 256)).trans_eq ?_
  change _ = c ^ 2 * (n : ℝ)
  field_simp

lemma energy_bad {A₀ : ℝ} (hw : WaveBound A₀) {n B : ℕ} (hg : Green n)
    (hB : U n ≤ B) (hBn : B ≤ B₂ n) :
    (∑ m ∈ bad n, err n B m ^ 2) * J n ^ 200 ≤ 3 * (12 * A₀ + 6) ^ 2 * (n : ℝ) := by
  have hj := J_pos n
  have ht := T_pos n
  have ha := hw.1
  have hsum : (∑ m ∈ bad n, err n B m ^ 2) ≤
      (bad n).card * ((12 * A₀ + 6) * T n ^ 6) ^ 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro m hm
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (err_all hw hg.ready hB hBn
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1))) 2
  have hs : T n ^ 12 * J n ^ 201 ≤ Z n := by
    calc
      _ ≤ T n ^ 12 * T n ^ 201 := by have := J_T n; gcongr
      _ = T n ^ 213 := by ring
      _ ≤ Z n := hg.power (by decide)
  have hm : (bad n).card * T n ^ 12 * J n ^ 200 ≤ 3 * (n : ℝ) := by
    apply le_of_mul_le_mul_right _ hj
    calc
      _ = (bad n).card * (T n ^ 12 * J n ^ 201) := by ring
      _ ≤ (bad n).card * Z n := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ 3 * (n : ℝ) * J n := by rw [mul_comm]; exact bad_cost hg.one
  refine (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ J n ^ 200)).trans ?_
  calc
    _ = (12 * A₀ + 6) ^ 2 * ((bad n).card * T n ^ 12 * J n ^ 200) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (by ring)

lemma energy_err {A₀ : ℝ} (hw : WaveBound A₀) {n B : ℕ} (hg : Green n)
    (hB : U n ≤ B) (hBn : B ≤ B₂ n) :
    energy n (err n B) * J n ^ 200 ≤ errConst A₀ * (n : ℝ) := by
  unfold energy
  rw [← sum_filter_add_sum_filter_not _ (Good n),add_mul,errConst,add_mul]
  exact add_le_add (energy_good hw hg hB hBn) (energy_bad hw hg hB hBn)

lemma energy_core {n : ℕ} (f : ℕ → ℝ)
    (h : ∀ m ≤ n, |f m| ≤ 3 * tau m ^ 2 * J n ^ 2) :
    energy n f ≤ 9 * (n : ℝ) * J n ^ 20 := by
  have hstep (m : ℕ) (hm : m ∈ range (n+1)) :
      f m ^ 2 ≤ (9 * J n ^ 4) * tau m ^ 4 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (h m (Nat.le_of_lt_succ (mem_range.mp hm))) 2).trans_eq ?_
    ring
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (moment n 4 (by decide))
    (by positivity : 0 ≤ 9 * J n ^ 4)).trans_eq (by ring)

lemma energy_V (n B : ℕ) : energy n (V n (U n) B) ≤ 9 * (n : ℝ) * J n ^ 20 := by
  apply energy_core
  intro m hm
  have hj := J_one n
  refine (V_tau hm _ _).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hj (by decide : 2 ≠ 0)) (sq_nonneg _)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma energy_R (n B : ℕ) : energy n (R n B) ≤ 9 * (n : ℝ) * J n ^ 20 :=
  energy_core _ (fun _ hm => R_tau hm B)

end B12P.Core
