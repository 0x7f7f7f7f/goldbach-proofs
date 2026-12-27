import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.CombineBeam

/- Scale choices for the family of transverse tests. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace NineCM.Beam
open Fejer Edge

def trials (d : ℝ) : Finset (Fin 3 × ℤ) := univ ×ˢ thresholds d
def cuts (d : ℝ) := ((trials d).card:ℝ)
def focus (κ d : ℝ) := κ/(2*(cuts d+1))

theorem cuts_nonneg (d : ℝ) : 0 ≤ cuts d := Nat.cast_nonneg _
theorem focus_pos {κ : ℝ} (hκ : 0 < κ) (d : ℝ) : 0 < focus κ d := by
  unfold focus
  have := cuts_nonneg d
  positivity

lemma focus_cost {κ H d : ℝ} (hk : 0 < κ) (hH : 0 ≤ H)
    (h : 3*cuts d ≤ κ*H) :
    (3*exp (2*(focus κ d*H)))^(trials d).card ≤ exp (2*(κ*H)) := by
  have h3 : (3:ℝ) ≤ exp 3 := by linarith [Real.add_one_le_exp (3:ℝ)]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right h3 (exp_pos _).le) _).trans ?_
  rw [←exp_add,←exp_nat_mul,exp_le_exp]
  change cuts d * (3 + 2 * (focus κ d * H)) ≤ _
  have h₀ := cuts_nonneg d
  have hv : 2 * (cuts d + 1) * focus κ d = κ := mul_div_cancel₀ κ (by positivity)
  have ha := congrArg (fun x : ℝ => x * H) hv
  linarith only [ha,h,mul_nonneg (focus_pos hk d).le hH]

lemma loss_cost {d V H : ℝ} (hd : 0 < d) (hV : 0 < V)
    (h : 32*V/d^2 ≤ H) :
    2*(4*exp (-((d/2)^2/(2*V))*(H/2))) ≤ 4*exp (-(d^2/(2*(16*V)))*H) := by
  have e : -((d/2)^2/(2*V))*(H/2) =
      -(d^2/(2*(16*V)))*H + -(d^2/(2*(16*V)))*H := by ring
  have hl : 1 ≤ d^2/(2*(16*V))*H := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity : 0 < d^2)).mp h]
  have hu : exp (-(d^2/(2*(16*V)))*H) ≤ 1/2 := by
    rw [neg_mul,exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp (d^2/(2*(16*V))*H)]
  rw [e,exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left hu (exp_pos (-(d^2/(2*(16*V)))*H)).le]

theorem room_late {η : ℝ} (hη : regular η) (L : ℝ) :
    ∀ᶠ T : ℕ in atTop, L*(T:ℝ)^(1-2*η) ≤ (T:ℝ)^(1-η) := by
  have h := (tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop L),eventually_gt_atTop 0] with T hT ht
  change L ≤ (T:ℝ)^η at hT
  apply (mul_le_mul_of_nonneg_right hT (show 0 ≤ (T:ℝ)^(1-2*η) by positivity)).trans_eq
  rw [←Real.rpow_add (by positivity),show η+(1-2*η)=1-η by ring]

theorem capacity {η : ℝ} (hη : regular η) (C d : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, 32*T < N →
      4*(C*(2*(T:ℝ)^(1-2*η))) < (N:ℝ) ∧
      cuts d * (2*(C*(2*(T:ℝ)^(1-2*η))+C*(2*(T:ℝ)^(1-2*η)))) ≤ 2*(T:ℝ)^(1-η) ∧
      C*(2*(T:ℝ)^(1-2*η)) ≤ 2*(T:ℝ)^(1-η) := by
  filter_upwards [room_late hη (8*C),room_late hη (8*C*cuts d),room_late hη C,
    eventually_ge_atTop 1] with T h1 h2 h3 ht N hN
  have h4 : (T:ℝ)^(1-η) ≤ T := by
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht)
      (by linarith [hη.1] : 1-η ≤ 1)).trans_eq (Real.rpow_one _)
  have h5 : (T:ℝ) < N := by exact_mod_cast (show T < N by omega)
  exact ⟨by linarith only [h1,h4,h5],by linarith only [h2,show 0 ≤ (T:ℝ)^(1-η) by positivity],
    by linarith only [h3]⟩

end NineCM.Beam
end
