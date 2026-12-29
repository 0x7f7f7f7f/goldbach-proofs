import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Coordinates
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Lift

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ

variable {K : Type} [Field K] [CharZero K]

namespace Diagonal

def op (χ : EIC.L → K) : EIC.Op K where
  toFun v := (v.1, fun i => χ i.val * v.2 i)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' c x := by ext <;> simp [mul_left_comm]

omit [CharZero K] in
theorem coord_op (χ : EIC.L → K) (v : Space K) (b : EIC.L) :
    coord (op χ v) b = χ b * coord v b := by
  by_cases hb : Rt b
  · rw [coord_rt _ hb, coord_rt _ hb]
    rfl
  · simp [coord_not _ hb]

omit [CharZero K] in
theorem op_basis {χ : EIC.L → K} (h₀ : χ 0 = 1) (a : Letter) :
    op χ (basisV K a) = χ (wtL a) • basisV K a := by
  rcases a with a | i
  · apply Prod.ext
    · simp [op, basisV, rv]
    funext j
    by_cases h : j.val = a.val <;> simp [op, basisV, rv, wtL, h]
  · simp [op, basisV, cor, cart, wtL, h₀, funext_iff]

omit [CharZero K] in
theorem op_root {χ : EIC.L → K} (h₀ : χ 0 = 1)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (a : EIC.L) (v : Space K) :
    op χ (rootOp K a v) = χ a • rootOp K a (op χ v) := by
  have hinv : χ a * χ (-a) = 1 := by rw [← hχ, add_neg_cancel, h₀]
  apply space_ext
  · intro i
    change -(coord v (-a) * (a i : K)) = χ a * -(coord (op χ v) (-a) * (a i : K))
    rw [coord_op, mul_neg, ← mul_assoc, ← mul_assoc, hinv, one_mul]
  intro b hb
  rw [coord_op, coord_smul, coord_rootOp _ _ hb, coord_rootOp _ _ hb, coord_op]
  have h : χ a * χ (b-a) = χ b := by rw [← hχ, add_sub_cancel]
  change χ b * ((if b = a then -charge a v.1 else 0) + _) =
    χ a * ((if b = a then -charge a v.1 else 0) + _)
  rw [mul_add, mul_add]
  congr 1
  · split <;> simp_all only [mul_zero]
  · conv_lhs => rw [← h]
    ring

omit [CharZero K] in
theorem op_ad {χ : EIC.L → K} (h₀ : χ 0 = 1)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (v w : Space K) :
    op χ (ad v w) = ad (op χ v) (op χ w) := by
  have ht : op χ (torOp v.1 w) = torOp (op χ v).1 (op χ w) := by
    ext <;> simp [op, torOp, mul_left_comm]
  rw [ad, ad, LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    map_add, ht, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, map_smul, op_root h₀ hχ, LinearMap.smul_apply, smul_smul]
  change _ = (χ a.val * v.2 a) • _
  rw [mul_comm]

omit [CharZero K] in
theorem op_bijective {χ : EIC.L → K} (h₀ : χ 0 = 1)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) : Function.Bijective (op χ) := by
  have h (a : EIC.L) : χ a ≠ 0 := by
    intro ha
    have hi : (1 : K) = 0 := by rw [← h₀, ← add_neg_cancel a, hχ, ha, zero_mul]
    exact one_ne_zero hi
  constructor
  · intro v w e
    refine Prod.ext ?_ ?_
    · exact (congrArg Prod.fst e : (op χ v).1 = (op χ w).1)
    funext a
    exact mul_left_cancel₀ (h a.val) (congrArg (fun z => z.2 a) e)
  intro v
  exact ⟨(v.1, fun a => v.2 a / χ a.val), Prod.ext rfl
    (funext fun a => mul_div_cancel₀ _ (h a.val))⟩

omit [CharZero K] in
theorem op_cone {χ : EIC.L → K} (h₀ : χ 0 = 1)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) {v : Space K} (hv : v ∈ Cone K) :
    op χ v ∈ Cone K := by
  have h := op_bijective h₀ hχ
  refine ⟨fun e => hv.1 (h.1 (e.trans (map_zero _).symm)), ?_⟩
  intro z
  obtain ⟨w,rfl⟩ := h.2 z
  obtain ⟨t,ht⟩ := hv.2 w
  exact ⟨t, by rw [← op_ad h₀ hχ, ← op_ad h₀ hχ, ht, map_smul]⟩

end Diagonal

variable {f : V8 K →ₗ[K] Space K}

theorem scale_exists (hf : Model K f) (χ : EIC.L → K)
    (h₀ : χ 0 = 1) (hχ : ∀ a b, χ (a + b) = χ a * χ b) :
    ∃ F : Alg K →ₐ[K] Alg K, ∀ n a z, z ∈ part hf n a → F z = χ a • z := by
  let E := LinearEquiv.ofBijective f (model_bijective hf)
  let T := E.symm.toLinearMap.comp ((Diagonal.op χ).comp f)
  have hT (v : V8 K) : f (T v) = Diagonal.op χ (f v) := E.apply_symm_apply _
  let Y := (letter K).comp T
  have hY : ∀ v ∈ X8 K, Y v * Y v = 0 := by
    intro v hv
    apply letter_sq_zero (v := T v)
    rw [model_cone hf (model_bijective hf), hT]
    exact Diagonal.op_cone h₀ hχ ((model_cone hf (model_bijective hf) v).mp hv)
  refine ⟨lift Y hY, fun n a z hz => scale_part hf _ χ h₀ hχ ?_ hz⟩
  intro i
  rw [lift_letter, LinearMap.comp_apply, ← map_smul]
  apply congrArg (letter K)
  apply (model_bijective hf).1
  rw [hT, map_smul, model_rootVec, Diagonal.op_basis h₀]

theorem separate_weights (hf : Model K f) {a b : EIC.L} (hne : a ≠ b) :
    ∃ (F : Alg K →ₐ[K] Alg K) (c d : K), c ≠ d ∧
      (∀ n z, z ∈ part hf n a → F z = c • z) ∧
      (∀ n z, z ∈ part hf n b → F z = d • z) ∧
      ∀ w, ∃ e : K, ∀ n z, z ∈ part hf n w → F z = e • z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let χ : EIC.L → K := fun v => (↑((2 : ℚ) ^ v i) : K)
  have h₀ : χ 0 = 1 := by simp [χ]
  have hχ (v w : EIC.L) : χ (v+w) = χ v * χ w := by
    rw [show χ (v+w) = (↑((2 : ℚ) ^ (v i + w i)) : K) from rfl,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), Rat.cast_mul]
  obtain ⟨F,hF⟩ := scale_exists hf χ h₀ hχ
  refine ⟨F, χ a, χ b, ?_, fun n => hF n a, fun n => hF n b,
    fun w => ⟨χ w, fun n => hF n w⟩⟩
  intro he
  exact hi ((zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num))
    (Rat.cast_injective (α := K) he))

end ATQ
