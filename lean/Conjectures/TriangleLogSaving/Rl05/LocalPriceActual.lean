import Conjectures.TriangleLogSaving.Rl05.LocalPriceRidge
import Conjectures.TriangleLogSaving.Rl05.Deterministic
import Conjectures.TriangleLogSaving.Rl05.RealReader
import Conjectures.TriangleLogSaving.Rl05.Sound

noncomputable section
namespace Twist.RL.LocalPrice
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
open scoped Classical ComplexConjugate

variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l : ℝ} {j : ℤ}

def sampleReal (S : Many.Spec K) (T : ℝ) (j : ℤ) (R : Ruler b) (p : X K × Trio) :=
  expect R j T (train S R j p)

def risk (R : Ruler b) (J : ℤ → Trio) := ∑ n ∈ R.nodes, danger R (J n)

def sampleRisk (S : Many.Spec K) (j : ℤ) (R : Ruler b) (p : X K × Trio) :=
  b.w (-179975) + risk R (train S R j p) + risk R (train S R j p)

lemma risk_nn (R : Ruler b) (J : ℤ → Trio) : 0 ≤ risk R J :=
  sum_nonneg fun _ _ => (danger_low R).nn _

lemma risk_loss (h : Many.Hall S b T l) (hj : j ∈ indices T) (hs : Pointwise S b j)
    (R : Ruler b) :
    Nearly (skyLaw K) b (-500000)
      (fun p => |RL.act R j T (tickets S j p.1) - sampleReal S T j R p| ≤
        sampleRisk S j R p) := by
  have hu := (crowd_often h hj).pull (measurePreserving_fst (μ := law K) (ν := noise))
  have he := sound (h.bench hj) hs R
  apply (hu.both he (k := -500000) (by decide) (by decide)).imply
  rintro p ⟨hc,ht⟩
  have hw := (cash h hj p.1).trans (pow_le_pow_left₀ (crowd_nn ..) hc 2)
  rw [b.pow] at hw
  apply (deterministic (scope (h.bench hj) hs p.1) ht hj
    ((b.le (by decide)).trans h.low) hw).trans
  exact add_le_add (add_le_add le_rfl (sum_le_sum fun n _ => peril_le_danger R _)) le_rfl

lemma gather_real (S : Many.Spec K) (T : ℝ) (j : ℤ) (R : Ruler b) :
    Mom (skyLaw K) 2 (sampleReal S T j R) (b.w 59002) := by
  refine Mom.from_const (by decide) (b.nn _) ?_ (Filter.Eventually.of_forall fun p => ?_)
  · unfold sampleReal expect
    apply Finset.aestronglyMeasurable_fun_sum
    intro n _
    exact ((localJet_int (pred_test R) S b j (R.point j n) R.s).const_mul
      (Ruler.frozen j T (R.point j n))).aestronglyMeasurable
  rw [Real.norm_eq_abs]
  unfold sampleReal expect
  apply (abs_sum_le_sum_abs ..).trans
  refine b.sum_bound R.nodes_num (j := 1) (fun n hn => ?_) (by decide)
  rw [abs_mul,abs_of_nonneg (Ruler.frozen_nn ..)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (Ruler.frozen_le ..)).trans
  exact (pred_dom R _).trans ((R.pred_le _).trans b.w2)

lemma node_price (hs : Pointwise S b j) (R : Ruler b) (c : ℝ) :
    (∫ p, danger R (localJet S b j c R.s p) ∂skyLaw K) ≤ b.w (-233069) := by
  have hf := danger_low R
  have hp := (trio_law hs.ready hs.pos c).upper R.weather R.blur hf.toTest
  simp_rw [abs_of_nonneg (hf.nn _)] at hp
  exact (le_abs_self _).trans (hp.trans (b.mul_le (hs.rich.num (by norm_num)) hf.mass
    (integral_nonneg hf.nn) (by decide)))

lemma risk_mean (hs : Pointwise S b j) (R : Ruler b) :
    Integrable (sampleRisk S j R) (skyLaw K) ∧
    (∫ p, sampleRisk S j R p ∂skyLaw K) ≤ b.w (-174066) := by
  let F (n : ℤ) (p : X K × Trio) := danger R (train S R j p n)
  have hi (n : ℤ) : Integrable (F n) (skyLaw K) :=
    localJet_int (danger_low R).toTest S b j (R.point j n) R.s
  have hh : Integrable (fun p => risk R (train S R j p)) (skyLaw K) :=
    integrable_finsetSum _ (fun n _ => hi n)
  have hd : (∫ p, risk R (train S R j p) ∂skyLaw K) ≤ b.w (-174068) := by
    change (∫ p, ∑ n ∈ R.nodes, F n p ∂skyLaw K) ≤ _
    rw [integral_finsetSum _ (fun n _ => hi n)]
    exact b.sum_bound R.nodes_num (j := -233069)
      (fun n _ => node_price hs R (R.point j n)) (by decide)
  have hj : Integrable (fun p => b.w (-179975)+risk R (train S R j p)) (skyLaw K) :=
    (integrable_const (b.w (-179975))).add hh
  refine ⟨hj.add hh,?_⟩
  unfold sampleRisk
  rw [integral_add hj hh,integral_add (integrable_const (b.w (-179975))) hh,
    integral_const,probReal_univ,one_smul]
  exact b.add_le (b.add_le le_rfl hd (k := -174067) (by decide) (by decide))
    hd (by decide) (by decide)

lemma real_price (h : Many.Hall S b T l) (hj : j ∈ indices T) (hs : Pointwise S b j)
    (R : Ruler b) :
    |avgRow S T R.L j - (∫ p, sampleReal S T j R p ∂skyLaw K)| ≤ b.w (-174064) := by
  have hm := (act_mom h hj R).pull (measurePreserving_fst (μ := law K) (ν := noise))
  have hu := gather_real S T j R
  have hd := (hm.sub hu).weak (b.add (k := 59003) (by decide) (by decide))
  have hh := risk_mean hs R
  have hn (p : X K × Trio) : 0 ≤ sampleRisk S j R p := by
    unfold sampleRisk
    linarith only [b.nn (-179975), risk_nn R (train S R j p)]
  have hx := (risk_loss h hj hs R).extract hd hh.1 hn (fun _ hx => hx)
  have hi : Integrable (fun p : X K × Trio => RL.act R j T (tickets S j p.1)) (skyLaw K) := hm.int
  simp only [Function.comp_apply] at hx
  rw [integral_sub hi hu.int,skyLaw,integral_fun_fst (fun x => RL.act R j T (tickets S j x)),
    probReal_univ,one_smul] at hx
  exact (abs_sub_le ..).trans (b.add_le (act_mean h hj R)
    (hx.trans (b.add_le hh.2 le_rfl (k := -174065) (by decide) (by decide))) (by decide) (by decide))

end Twist.RL.LocalPrice
end
