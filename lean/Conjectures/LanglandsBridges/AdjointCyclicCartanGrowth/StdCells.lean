import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.StdPolynomial
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Lower
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Descend

noncomputable section
open scoped Classical
open EIC
namespace ACG
namespace HeadIndep

variable {K : Type} [Field K] {a r : L} {F : Space K → K} {g : Op K}

/-- Vanishing on all lower translates of a fixed root vector. -/
def Van (F : Space K → K) (a : L) : Prop :=
  ∀ g : Op K, Lower g → F (g (rv K a)) = 0

private theorem linear_act (ha : Rt a) (hr : Rt r) (hs : Rt (a - r)) (z : K) :
    x (-r) z (rv K a) = rv K a + (z * EIC.sign K (-r) a) • rv K (a - r) := by
  have hne : a ≠ r := sub_ne_zero.mp (rt_ne_zero hs)
  rw [x_apply, rootOp_rv K (rt_neg hr) ha, neg_neg, coord_rv K a hr,
    ite_eq_right hne, ite_eq_right (Ne.symm hne), show -r + a = a - r by abel,
    ite_eq_left hs, zero_smul, smul_zero, add_zero, smul_smul]

private theorem quadratic_act (ha : Rt a) (z : K) :
    x (-a) z (rv K a) = rv K a + z • cor K a + z ^ 2 • rv K (-a) := by
  rw [x_apply, rootOp_rv K (rt_neg ha) ha, neg_neg, coord_rv K a ha,
    ite_eq_left rfl, ite_eq_left rfl, cor_neg, neg_neg, one_smul]

variable [CharZero K]

private theorem van_step (hf : Test F) (ha : Rt a) (hr : Rt r) (hp : Positive r)
    (hs : Rt (a - r)) (h : Van F a) : Van F (a - r) := by
  intro g hg
  have hpv := hf.along (g (rv K (a - r))) (g (rv K a)) 0
  suffices F (curve (g (rv K (a - r))) (g (rv K a)) 0 0) = 0 by
    rwa [curve_zero] at this
  apply hpv.at_zero
  intro t ht
  let z := t⁻¹ * (EIC.sign K (-r) a)⁻¹
  have hz : z * EIC.sign K (-r) a = t⁻¹ := by
    unfold z
    rw [mul_assoc, inv_mul_cancel₀ (sign_ne_zero K (-r) a), mul_one]
  have hv := hf.scale _ t (h _ (hg.mul (lower_x hr hp z)))
  rw [mul_apply_eq_comp, linear_act ha hr hs, hz, map_add, map_smul, smul_add, smul_smul,
    mul_inv_cancel₀ ht, one_smul, add_comm] at hv
  rwa [curve, smul_zero, add_zero]

private theorem quadratic_van (hf : Test F) (ha : Rt a) (hp : Positive a)
    (h : Van F a) (hg : Lower g) (t : K) (ht : t ≠ 0) :
    F (curve (g (rv K (-a))) (g (cor K a)) (g (rv K a)) t) = 0 := by
  have hv := hf.scale _ (t ^ 2) (h _ (hg.mul (lower_x ha hp t⁻¹)))
  have h₁ : t ^ 2 * t⁻¹ = t := by rw [sq, mul_assoc, mul_inv_cancel₀ ht, mul_one]
  have h₂ : t ^ 2 * (t⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
  rw [mul_apply_eq_comp, quadratic_act ha, map_add, map_add, map_smul, map_smul,
    smul_add, smul_add, smul_smul, smul_smul, h₁, h₂, one_smul] at hv
  rw [curve, add_comm _ (_ • _ : Space K), add_comm (g (rv K (-a))), ← add_assoc]
  exact hv

private theorem van_opposite (hf : Test F) (ha : Rt a) (hp : Positive a) (h : Van F a) :
    Van F (-a) := by
  intro g hg
  have h0 := (hf.along (g (rv K (-a))) (g (cor K a)) (g (rv K a))).at_zero
    (quadratic_van hf ha hp h hg)
  rwa [curve_zero] at h0

theorem van_descend (hf : Test F) {A B : Letter} (h : Std A B) :
    Van F (bot A) → Van F (top B) :=
  std_descend (Van F) (van_step hf) (van_opposite hf) h

omit [CharZero K] in
private theorem lower_negative (hg : Lower g) (i : I) {B : Letter} (h : 0 ≤ degree B) :
    axis K B (g (rv K (-e i))) = 0 := by
  let A : Letter := .inl ⟨-e i, rt_neg (rt_e i)⟩
  have hlt : degree A < degree B := by
    change ht (-e i) < degree B
    rw [ht_neg, ht_simple]
    omega
  have hne : B ≠ A := fun he => hlt.ne (congrArg degree he.symm)
  have he := lower_axis hg hlt.le
  rw [ite_eq_right hne] at he
  exact he

/-- At a root head the constant curve suffices. At a Cartan head, the
linear term distinguishes its coordinate from all the other possible heads. -/
theorem head_curve (hf : Test F) {A : Letter} (h : Van F (top A)) (hg : Lower g) :
    ∃ (u v : Space K) (r : K → K) (q : Letter → K),
      (∀ t, t ≠ 0 → r t ≠ 0 ∧ F (curve (g (rv K (bot A))) u v t) = 0) ∧
      (∀ B, degree A ≤ degree B → ∀ t,
        axis K B (curve (g (rv K (bot A))) u v t) =
          r t * ((if B = A then 1 else 0) + t * q B)) := by
  rcases A with a | i
  · refine ⟨0, 0, fun _ => 1, fun _ => 0, ?_, ?_⟩
    · intro t _
      rw [curve_const]
      exact ⟨one_ne_zero, h g hg⟩
    · intro B hB t
      rw [curve_const, mul_zero, add_zero, one_mul]
      exact lower_axis hg hB
  · refine ⟨g (cor K (e i)), g (rv K (e i)), id, fun B => axis K B (g (rv K (e i))), ?_, ?_⟩
    · intro t ht
      exact ⟨ht, quadratic_van hf (rt_e i) (pos_simple i) h hg t ht⟩
    · intro B hB t
      have hm : axis K B (g (cor K (e i))) = if B = .inr i then 1 else 0 := lower_axis hg hB
      change axis K B (curve (g (rv K (-e i))) _ _ t) = t * _
      rw [curve, map_add, map_add, map_smul, map_smul, lower_negative hg i hB, hm,
        smul_eq_mul, smul_eq_mul]
      ring

end HeadIndep
end ACG
