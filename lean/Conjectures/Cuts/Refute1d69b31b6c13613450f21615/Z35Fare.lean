import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z34SearchTime

section PartFare
noncomputable section
namespace Twist.Arena
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {v : ℝ} {i : ℕ} {g : Many.Grid K} {d : Tune}

include hg in
lemma balance_bound (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |A.balance G v| ≤ K*A.b.w 2399602 := by
  have hu : |A.swingAvg G 3 v| ≤ K*A.b.w 2399601 := by
    exact (show |A.swingAvg G A.u.Q v| ≤ K*A.b.w 2399601 from
      (Many.window_law (A.pane hv) A.right hg (A.probe_cap hv)).total A.right _ _) |>
      (fun h => by rw [A.sync.three] at h;exact h)
  have ht : |A.swingAvg G 2 v| ≤ K*A.b.w 2399601 := by
    have h : |A.swingAvg G A.g.Q v| ≤ K*A.b.w 2399601 :=
      (Many.window_law (A.pane hv) A.left hg (A.probe_cap hv)).total A.left _ _
    rwa [A.sync.two] at h
  apply (abs_sub ..).trans
  apply (add_le_add hu ht).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (A.b.add le_rfl le_rfl) A.kp.le

def fare (v : ℝ) := (K:ℝ) *
  ((Set.Icc (1:ℝ) 2).indicator (fun _ => (1:ℝ)) v + A.b.w 2399602 * A.block v)
lemma fare_nn (v : ℝ) : 0 ≤ A.fare v :=
  mul_nonneg A.kp.le (add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (mul_nonneg (A.b.nn _) (A.block_nn v)))

lemma fare_ge (h : ∀ v ∈ Set.Icc (1:ℝ) 2, allowed (logAt (epoch K)) (A.probe v) →
    A.balance G v ≤ 0) (v : ℝ) : A.result hg v ≤ A.fare v := by
  by_cases hv : v ∈ Set.Icc (1:ℝ) 2
  · have he := (abs_le.mp (A.result_balance hg hv)).2
    have ht : A.result hg v ≤ (K:ℝ) + bump v * A.balance G v := by
      apply (sub_le_iff_le_add.mp he).trans
      exact add_le_add_left ((A.b.le (by decide)).trans A.big.vast) _
    rw [fare,Set.indicator_of_mem hv,mul_add,mul_one,← mul_assoc]
    apply ht.trans
    apply add_le_add_right
    by_cases hx : allowed (logAt (epoch K)) (A.probe v)
    · exact (mul_nonpos_of_nonneg_of_nonpos bump.nonneg (h v hv hx)).trans
        (mul_nonneg (mul_nonneg A.kp.le (A.b.nn _)) (A.block_nn _))
    exact (le_abs_self _).trans (((multiply v).trans (A.balance_bound hg hv)).trans
      (le_mul_of_one_le_right (mul_nonneg A.kp.le (A.b.nn _)) (A.blocked hv hx)))
  rw [A.result_off hg hv]
  exact A.fare_nn _
end Twist.Arena
end
end PartFare

section PartAdvantage
noncomputable section
namespace Twist.Arena
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {v : ℝ} {i : ℕ} {g : Many.Grid K} {d : Tune}

lemma fare_cost : Integrable A.fare ∧ (∫ v, A.fare v) ≤ K*A.b.w 160000 := by
  let e := (Set.Icc (1:ℝ) 2).indicator (fun _ => (1:ℝ))
  have hi : Integrable e :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have he : (∫ v, e v) = 1 := by
    unfold e;rw [integral_indicator measurableSet_Icc,setIntegral_const];norm_num [Real.volume_real_Icc]
  have hj := A.block_int.const_mul (A.b.w 2399602)
  refine ⟨(hi.add hj).const_mul _,?_⟩
  change (∫ v, (K:ℝ)*(e v+A.b.w 2399602*A.block v)) ≤ _
  rw [integral_const_mul,integral_add hi hj,he,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (A.b.add_le A.b.w0.ge
    (A.b.mul_le le_rfl A.block_size (integral_nonneg A.block_nn) (k := 159605)
      (by decide)) (by decide) (by decide)) A.kp.le

lemma shortfall {c : Base} {i j : ℤ} (h : c.w j ≤ c.w i) (g : c.w i + c.w i ≤ c.w j) : False := by
  linarith only [h,g,c.p i]

include hg in
lemma advantage : ∃ v ∈ Set.Icc (1:ℝ) 2, allowed (logAt (epoch K)) (A.probe v) ∧
    0 < A.balance G v := by
  by_contra! hn
  have he := (A.result_lower hg).trans
    ((integral_mono (A.result_int hg) A.fare_cost.1 (A.fare_ge hg hn)).trans A.fare_cost.2)
  have ht : A.b.w 1678300 ≤ A.b.w 160000 := (mul_le_mul_iff_right₀ A.kp).mp he
  have hu : A.b.w 160000 + A.b.w 160000 ≤ A.b.w 1678300 :=
    A.b.add (by decide) (by decide)
  exact shortfall ht hu
end Twist.Arena
end
end PartAdvantage

section PartCounter
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

variable {G : ℂ → ℂ} {Q : ℕ}
def observed (G : ℂ → ℂ) (K Q : ℕ) (t L : ℝ) (d : Tune) :=
  ∫ x, Many.rawObs G K Q {2} t (2*Real.sqrt t) L d x ∂PrimeRows.μ K

def beta (G : ℂ → ℂ) (K : ℕ) (t L : ℝ) (d : Tune) :=
  observed G K 3 t L d - observed G K 2 t L d

lemma include_two (hq : 2 ≤ Q) : ({2} : Finset ℕ) ⊆ PrimeRows.P Q :=
  singleton_subset_iff.mpr (PrimeRows.mem.mpr ⟨Nat.prime_two,hq⟩)

lemma adjust_zero : Many.modify {2} 0 = 0 := by ext i n;simp [Many.modify]

lemma Arena.observed_diff (A : Arena K) (G : ℂ → ℂ) (v : ℝ) (hq : 2 ≤ Q) :
    observed G K Q (epoch K) (A.probe v) (A.D.swing A.b) -
    observed G K Q (epoch K) (A.probe v) 0 = A.swingAvg G Q v := by
  have he : Many.modify {2} (A.D.swing A.b) = A.D.swing A.b := A.D.A.ready _ _ _
  have hm : PrimeRows.μ K = law K := cube_eq.symm
  rw [observed,observed,hm,Many.obs_eq (include_two hq),Many.obs_eq (include_two hq),he,adjust_zero]
  rfl

lemma counter (hg : Rsv.IsLogGamma G) :
    ∃ (K : ℕ) (t L : ℝ) (d : Tune), 3^2 ≤ K ∧
      2*Real.pi*K^2 ≤ t ∧ t+2*Real.sqrt t < 2*Real.pi*((K:ℝ)+1)^2 ∧
      Real.log (2*Real.pi)-3/10 ≤ L-2*logAt t ∧ allowed (logAt t) L ∧
      beta G K t L 0 < beta G K t L d := by
  obtain ⟨K,⟨A⟩⟩ := locate
  obtain ⟨v,hv,ha,hh⟩ := A.advantage hg
  refine ⟨K,epoch K,A.probe v,A.D.swing A.b,by have := A.large;omega,le_rfl,
    A.time.high,A.probe_low hv,ha,?_⟩
  rw [← sub_pos,beta,beta,sub_sub_sub_comm,A.observed_diff G v (by decide : 2 ≤ 3),
    A.observed_diff G v (by decide : 2 ≤ 2)]
  exact hh
end Twist
end
end PartCounter
