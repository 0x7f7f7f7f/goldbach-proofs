import Conjectures.TriangleLogSaving.Rv02.Rows
import Conjectures.TriangleLogSaving.Rv03.Package

noncomputable section
namespace TriangleRv02
open PrimeRows Finset TriangleRv03 MeasureTheory Function
variable {K p j : ℕ} {d : ℕ → ℝ} {a b c : Ph K}
  {t E L A B C J : ℝ} {θ R : ℂ → ℂ}

lemma Member.valid (ha : Member p d a) (h : Pivot K p) : Valid d a := by
  obtain ⟨⟨q,e,hq,rfl⟩,ho⟩ := ha
  apply valid_of_single
  intro n hn
  have hs := single_angle h.large hq e hn
  refine ⟨hs.cont,?_,hs.fixed⟩
  intro hu x
  have hd : ¬p ∣ n := by
    intro hd
    have hnp : p = n := by
      have hpr := (mem_filter.mp hu).2
      exact (Nat.dvd_prime hpr).mp hd |>.resolve_left h.prime.ne_one
    exact sq_not_high h.large h.low (hnp.symm ▸ hu)
  rw [ho x n hn hd]
  exact (single_angle h.large h.low d hn).top hu x

def block (K p : ℕ) := (Icc 1 K).filter fun n => p ∣ n
def part (p : ℕ) (a : Ph K) (φ z : ℂ) (x : X K) :=
  ∑ n ∈ block K p, sigAtom n (a x n) φ z

lemma part_cont (ha : Member p d a) (φ z : ℂ) : Continuous (part p a φ z) := by
  obtain ⟨q,e,hq,rfl⟩ := ha.1
  exact group_cont q (block K p) e φ z

lemma part_bound (h : Pivot K p) (ha : Member p d a) (φ z : ℂ)
    (hz : ∀ n ∈ Icc 1 K, |(φ-z*(Real.log n:ℂ)).im| ≤ 17) :
    (p:ℝ) * (∫ x, ‖part p a φ z x‖^2 ∂μ K) ≤ 4 * charge * (1+Real.log K) := by
  obtain ⟨q,e,hq,rfl⟩ := ha.1
  exact group_bound (s:=block K p) h.prime.pos (sq_le hq)
    (filter_subset _ _) (fun n hn => (mem_filter.mp hn).2) e φ z hz

lemma part_diff (ha : Member p d a) (hb : Member p d b) (x : X K)
    (θ R : ℂ → ℂ) (z : ℂ) :
    draw θ R a x z - draw θ R b x z = part p a (θ z) z x - part p b (θ z) z x := by
  rw [sample_draw,sample_draw,add_sub_add_left_eq_sub]
  unfold sig part block
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact (sum_filter_of_ne (fun n hn hv => by
    by_contra hd
    exact hv (sub_eq_zero.mpr (congrArg (fun u => sigAtom n u (θ z) z)
      ((ha.2 x n hn hd).trans (hb.2 x n hn hd).symm))))).symm

lemma draw_energy (h : Pivot K p) (ha : Member p d a) (hb : Member p d b)
    (θ R : ℂ → ℂ) (z : ℂ)
    (hz : ∀ n ∈ Icc 1 K, |(θ z-z*(Real.log n:ℂ)).im| ≤ 17) :
    (p:ℝ) * (∫ x, ‖draw θ R a x z - draw θ R b x z‖^2 ∂μ K) ≤
      16 * charge * (1+Real.log K) := by
  have hi := sq_pair _ _ (fun x => draw θ R a x z - draw θ R b x z)
    (part_cont ha (θ z) z) (part_cont hb (θ z) z)
    ((Valid.draw_cont (ha.valid h) θ R z).sub (Valid.draw_cont (hb.valid h) θ R z))
    (fun x => by rw [part_diff ha hb]; exact norm_sub_le _ _)
  apply (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg p)).trans
  linarith only [part_bound h ha (θ z) z hz,part_bound h hb (θ z) z hz]

def unitCost : ℝ := 1+64*charge

lemma unitCost_ge : 1 ≤ unitCost := by unfold unitCost; linarith [charge_pos]

lemma energy (h : Pivot K p) (ha : Member p d a) (hb : Member p d b)
    (hc : Member p d c) (θ R : ℂ → ℂ) (z : ℂ)
    (hz : ∀ n ∈ Icc 1 K, |(θ z-z*(Real.log n:ℂ)).im| ≤ 17)
    (hl : 1 ≤ Real.log K) :
    Mean (μ K)
      (fun x => ticket (Real.sqrt p) (draw θ R a x) (draw θ R b x) (draw θ R c x) z)
      (unitCost * Real.log K) := by
  letI := probability K
  have ha' := Valid.draw_cont (ha.valid h) θ R z
  have hb' := Valid.draw_cont (hb.valid h) θ R z
  have hc' := Valid.draw_cont (hc.valid h) θ R z
  have h₁ := on_cube ((hb'.sub ha').norm.pow 2)
  have h₂ := on_cube ((hc'.sub ha').norm.pow 2)
  have h₃ : Integrable (fun x => Real.sqrt p * ‖draw θ R b x z - draw θ R a x z‖^2) (μ K) :=
    h₁.const_mul (Real.sqrt p)
  have h₄ : Integrable (fun x => Real.sqrt p ^ 2 * ‖draw θ R c x z - draw θ R a x z‖^2) (μ K) :=
    h₂.const_mul (Real.sqrt p ^ 2)
  have h₅ : Integrable (fun x => 1 + Real.sqrt p * ‖draw θ R b x z - draw θ R a x z‖^2) (μ K) :=
    (integrable_const (μ:=μ K) (1:ℝ)).add h₃
  refine ⟨h₅.add h₄,?_⟩
  unfold ticket budget
  rw [integral_add h₅ h₄, integral_add (integrable_const _) h₃,
    integral_const,probReal_univ,one_smul, integral_const_mul,integral_const_mul,
    Real.sq_sqrt (Nat.cast_nonneg p)]
  have hp : (1:ℝ) ≤ p := by exact_mod_cast h.prime.pos
  have hs : Real.sqrt p ≤ (p:ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by nlinarith⟩
  have h₆ := (mul_le_mul_of_nonneg_right hs
    (integral_nonneg (μ:=μ K) (fun x => sq_nonneg ‖draw θ R b x z - draw θ R a x z‖))).trans
      (draw_energy h hb ha θ R z hz)
  unfold unitCost
  linarith only [hl,h₆,draw_energy h hc ha θ R z hz,
    mul_le_mul_of_nonneg_left hl charge_pos.le]

end TriangleRv02
end
