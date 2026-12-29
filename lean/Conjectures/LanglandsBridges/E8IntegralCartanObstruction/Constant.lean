import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.GroupComm
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Flag

noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [Field K] [CharP K 3]

theorem word_cut (κ : I → ℕ) (g : Op K) (hg : g ∈ rootWords (x (K:=K)))
    (h0 : cut κ 0 (g (xi K))) (d : ℤ) (hd : 0 ≤ d) (v : Space K)
    (hv : cut κ d (g v)) : cut κ d v := by
  have hs := bruhat bruhatRoots (x (K:=K)) (fun a _ => x_zero K a) x_add x_comm nRep_x g hg
  exact split_cut κ g hs h0 d hd v hv

omit [CharP K 3] in
theorem root_unit (a : L) (ha : Rt a) (z : K) : IsUnit (x a z) := by
  refine isUnit_iff_exists.mpr ⟨x a (-z), ?_, ?_⟩
  · rw [x_add a ha, add_neg_cancel, x_zero]
  · rw [x_add a ha, neg_add_cancel, x_zero]

theorem word_action (g : Op K) (hg : g ∈ rootWords (x (K:=K))) :
    IsUnit g ∧ ∀ u v : Space K, g (ad u v) = ad (g u) (g v) := by
  unfold rootWords at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact ⟨isUnit_one, fun _ _ => rfl⟩
  | mul_left a h b _ ih =>
    obtain ⟨r, hr, t, rfl⟩ := h
    refine ⟨(root_unit r hr t).mul ih.1, ?_⟩
    intro u v
    rw [mul_apply_eq_comp, ih.2 u v, mul_apply_eq_comp, mul_apply_eq_comp]
    exact LinearMap.congr_fun (x_ad hr t (b u)) (b v)

end EIC
