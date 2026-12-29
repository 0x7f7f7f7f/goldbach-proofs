import Conjectures.TriangleLogSaving.Eu06.Common
import Conjectures.TriangleLogSaving.Eu06.AMask

/- Centering on the entire cyclic group is provided by EK04.coeff_center_mults.
   To remove the zeroth mode after restriction we use the actual color sizes. -/
noncomputable section
open Finset EK04 EK04.Freq
open scoped Classical BigOperators
namespace EU6.Mix

variable {P Y Q T d : ℕ} [Fact P.Prime]

private lemma coeff_prod (f g : ZMod P → ℝ) (i : ZMod P) :
    coeff (fun x => f x * g x) i = ∑ j, coeff f j * coeff g (i-j) := by
  have he (x j : ZMod P) :
      coeff f j * ZMod.stdAddChar (j*x) * (g x : ℂ) * ZMod.stdAddChar (-(x*i)) =
      coeff f j * ((g x : ℂ) * ZMod.stdAddChar (-(x*(i-j)))) := by
    rw [show -(x*(i-j)) = j*x + -(x*i) by ring, AddChar.map_add_eq_mul]
    ring
  conv_lhs =>
    unfold coeff
    simp only [Complex.ofReal_mul, inversion f, Finset.sum_mul, he]
  rw [expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_expect]
  rfl

private lemma coeff_sub (f g : ZMod P → ℝ) (i : ZMod P) :
    coeff (fun x => f x - g x) i = coeff f i - coeff g i := by
  simp only [coeff, Complex.ofReal_sub, sub_mul, expect_sub_distrib]

private lemma coeff_scale (f : ZMod P → ℝ) (a : ℝ) (i : ZMod P) :
    coeff (fun x => a * f x) i = (a:ℂ) * coeff f i := by
  simp only [coeff, Complex.ofReal_mul, mul_assoc, mul_expect]

lemma supp_iff (D : Finset ℕ) (x : ZMod P) :
    x ∈ supp Y Q P D ↔ gate Y Q P x ∧ ∃ m ∈ D, m ∣ x.val := by
  have h : x ∈ (range P).image (fun n : ℕ => (n:ZMod P)) :=
    mem_image.mpr ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val _⟩
  rw [supp, mem_filter, and_iff_right h]

private lemma exact_mult (hY : 2 ≤ Y) (A : Side Y Q P d T) (i : Color d)
    (x : ZMod P) :
    ind (supp Y Q P (A.D i)) x = ind (block P (Y^2000) Q) x * mults (A.D i) x := by
  have hgate : x ∈ block P (Y^2000) Q ↔ gate Y Q P x := by
    rw [block,mem_filter,and_iff_right (mem_univ _)]
    rfl
  simp only [ind, hgate, supp_iff, mults]
  by_cases hx : gate Y Q P x
  · simp only [hx,true_and,ite_true,one_mul]
    have hy : 0 < Y := by omega
    have hx0 : 0 < x.val := (pow_pos hy _).trans_le hx.1
    have hdiv (m : ℕ) (hm : m ∈ A.D i) (hdm : m ∣ x.val)
        (n : ℕ) (hn : n ∈ A.D i) (hdn : n ∣ x.val) : m ∣ n := by
      obtain ⟨r,hr⟩ := hdn
      have hn' := (A.shape i n hn).1
      have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn')
      have hr' : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp [hr] at hx0)
      have hsmall : r ≤ 2*Y^6 := by
        apply Nat.le_of_mul_le_mul_left _ hp
        rw [← hr, mul_left_comm n]
        exact hx.2.1.trans (Nat.mul_le_mul_left _ hn'.le)
      have hlt : r ≤ Y^20 := calc
        _ ≤ Y*Y^6 := hsmall.trans (Nat.mul_le_mul_right _ hY)
        _ = Y^7 := (pow_succ' Y 6).symm
        _ ≤ _ := Nat.pow_le_pow_right hy (by decide)
      have hco : m.Coprime r := by
        refine Nat.coprime_of_dvd fun p hp hpm hpr => ?_
        exact ((A.shape i m hm).2.2 p hp hpm).not_ge ((Nat.le_of_dvd hr' hpr).trans hlt)
      exact hco.dvd_of_dvd_mul_right (hr ▸ hdm)
    split
    · rename_i he
      obtain ⟨m,hm,hdm⟩ := he
      rw [sum_eq_single_of_mem m hm]
      · simp [hdm,hx0.ne']
      · intro n hn hne
        exact ite_eq_right fun h => hne (Nat.dvd_antisymm
          (hdiv n hn h.2 m hm hdm) (hdiv m hm hdm n hn h.2))
    · rename_i he
      exact (sum_eq_zero fun m hm => ite_eq_right fun h => he ⟨m,hm,h.2⟩).symm
  · simp [hx]

private def avgMass (A : Side Y Q P d T) (i : Color d) : ℝ :=
  𝔼 x : ZMod P, mults (A.D i) x

private lemma approx (hY : 2 ≤ Y) (hQ : 1 ≤ Q) (hq : Q ≤ Y^2000)
    (hp : 100*Y^2000 < P) (hp' : P ≤ 200*Y^2000) (A : Side Y Q P d T) (i : Color d)
    (k : ZMod P) :
    ‖coeff (ind (supp Y Q P (A.D i))) k -
      (avgMass A i : ℂ) * coeff (ind (block P (Y^2000) Q)) k‖ ≤
      2*(Q:ℝ)*(2 + Real.log P) * (37/(Y:ℝ)^2) := by
  let G := ind (block P (Y^2000) Q)
  let H (x : ZMod P) := mults (A.D i) x - avgMass A i
  have hy : 0 < Y := by omega
  have hm : ∀ j : ZMod P, ‖coeff H j‖ ≤ 37/(Y:ℝ)^2 := by
    intro j
    refine coeff_center_mults (A.D i) hY (pow_dvd_pow Y (by decide : 8 ≤ 2000)) hp hp'
      (pow_pos hy _) ?_ j
    intro m hm
    obtain ⟨h₁,h₂,h₃⟩ := A.shape i m hm
    exact ⟨h₁,h₂,fun p hp hpm => (Nat.pow_le_pow_right hy (by decide : 3 ≤ 20)).trans
      (h₃ p hp hpm).le⟩
  have he : (fun x => ind (supp Y Q P (A.D i)) x - avgMass A i * G x) =
      (fun x => G x * H x) := by
    funext x
    rw [exact_mult hY A i]
    change G x * mults (A.D i) x - _ = G x * (mults (A.D i) x - _)
    ring
  change ‖_ - _ * coeff G k‖ ≤ _
  rw [← coeff_scale, ← coeff_sub, he, coeff_prod]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ j : ZMod P, ‖coeff G j‖ * (37/(Y:ℝ)^2)) ?_ ?_)
  · exact sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (block_l1 (by omega) hQ) (by positivity)

def diff (A : Side Y Q P d T) (i j : Color d) (x : ZMod P) : ℝ :=
  ind (supp Y Q P (A.D i)) x - ind (supp Y Q P (A.D j)) x

lemma diff_bound (A : Side Y Q P d T) (i j : Color d) (x : ZMod P) :
    |diff A i j x| ≤ 1 := by
  unfold diff ind
  split <;> split <;> norm_num

private lemma ind_zero (S : Finset (ZMod P)) : coeff (ind S) 0 = (S.card:ℂ) / P := by
  rw [ind_coeff]
  simp

private lemma diff_zero (A : Side Y Q P d T) (i j : Color d) :
    ‖coeff (diff A i j) 0‖ ≤ (Y:ℝ)^7 / P := by
  unfold diff
  rw [coeff_sub, ind_zero, ind_zero, ← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨hi,hi'⟩ := A.size i
  obtain ⟨hj,hj'⟩ := A.size j
  rw [abs_le, neg_le_sub_iff_le_add,sub_le_iff_le_add]
  constructor <;> exact_mod_cast (by omega)

theorem diff_raw (hY : 2 ≤ Y) (hQ : 1 ≤ Q) (hq : Q ≤ Y^2000)
    (hp : 100*Y^2000 < P) (hp' : P ≤ 200*Y^2000) (A : Side Y Q P d T)
    (i j : Color d) (k : ZMod P) :
    ‖coeff (diff A i j) k‖ ≤
      (Y:ℝ)^7/P + 4 * (2*(Q:ℝ)*(2 + Real.log P) * (37/(Y:ℝ)^2)) := by
  let B := block P (Y^2000) Q
  let a := (avgMass A i : ℂ) - (avgMass A j : ℂ)
  let f (k : ZMod P) := coeff (diff A i j) k
  let g (k : ZMod P) := a * coeff (ind B) k
  let L := 2*(Q:ℝ)*(2 + Real.log P) * (37/(Y:ℝ)^2)
  have he (u : ZMod P) : ‖f u - g u‖ ≤ L+L := by
    unfold f g a B diff
    rw [coeff_sub, sub_mul, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (approx hY hQ hq hp hp' A i u)
      (approx hY hQ hq hp hp' A j u))
  have hg : ‖g k‖ ≤ ‖g 0‖ := by
    unfold g
    rw [norm_mul, norm_mul, ind_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (ind_bound _ _) (norm_nonneg _)
  have hz : ‖f 0‖ ≤ (Y:ℝ)^7/P := diff_zero A i j
  change ‖f k‖ ≤ (Y:ℝ)^7/P + 4*L
  have hr := he 0
  rw [norm_sub_rev] at hr
  linarith only [norm_le_norm_sub_add (f k) (g k), norm_le_norm_sub_add (g 0) (f 0),
    he k, hr, hg, hz]

end EU6.Mix
