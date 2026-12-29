import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Common
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RadAction
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.WeightedCompact

noncomputable section
open scoped Classical
namespace ERL

variable {k : Type} [Field k] {S : Finset L} {d f : ℕ} {n z : L → F k}

private theorem normal_root_test (hS : table S) (d : ℕ) (n : L → F k)
    {b : L} (hb : out b) (t : F k) :
    Integral (normal S d n (t • rv (F k) b)) ↔ Level (ip (mu d) b) t := by
  rw [normal, mul_apply_eq_comp, radOp_fixed (top_rad hS n) (top_smul t (top_rv _ hb)),
    map_smul, dil, tor_rv _ _ hb.1, smul_smul, integral_rv_iff hb.1, ip_neg_left, mul_comm]
  rfl

private theorem normal_degree (hS : table S) (hs : Same (normal S d n) (normal S f z)) :
    d = f := by
  have hw (b : L) (hb : out b) : ip (mu d) b = ip (mu f) b := by
    have hiff (t : F k) : Level (ip (mu d) b) t ↔ Level (ip (mu f) b) t :=
      (normal_root_test hS d n hb t).symm.trans
        ((hs _).trans (normal_root_test hS f z hb t))
    have hv (m : ℤ) : Exact m (tau k ^ m) := by
      simpa only [one_mul] using (exact_tau k).zpow m
    exact le_antisymm ((hv _).ge ((hiff _).mpr (hv _).level))
      ((hv _).ge ((hiff _).mp (hv _).level))
  have hk : ip (mu d) kappa = ip (mu f) kappa := by
    rw [kappa, ip_add_right, ip_add_right, ip_add_right, ip_add_right,
      hw (e 6) (by unfold out; decide +kernel), hw delta (by unfold out; decide +kernel),
      hw theta (by unfold out; decide +kernel)]
  rw [ip_comm, ip_comm (mu f), ip_mu_kappa, ip_mu_kappa, mu_six, mu_six] at hk
  omega

variable [CharP k 3]

private theorem normal_rad_cor (hS : table S) (n : L → F k) :
    radOp (rad S n) (cor (F k) kappa) = cor (F k) kappa - rad S n := by
  have htwo : -((2 : ℤ) : F k) = 1 := by
    have h := CharP.cast_eq_zero (F k) 3
    norm_num at h ⊢
    linear_combination -h
  have ha : ad (rad S n) (cor (F k) kappa) = rad S n := by
    rw [rad, ad_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro b hb
    have ho := (hS b).mp hb
    rw [ad_smul, LinearMap.smul_apply, ad_rv _ ho.1, rootOp_cor,
      ip_comm, ip_mu_kappa, ho.2, mul_one, htwo, one_smul]
  rw [radOp, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.smul_apply, mul_apply_eq_comp, ha, ad_top (top_rad hS n) (top_rad hS n),
    smul_zero, add_zero]

private theorem normal_difference (hS : table S)
    (hs : Same (normal S d n) (normal S d z)) :
    ∀ b ∈ S, Level (ip (mu d) b) (n b - z b) := by
  have test (u : L → F k) :
      normal S d u (cor (F k) kappa + rad S n) =
        dil k (mu d) (cor (F k) kappa + (rad S n - rad S u)) := by
    rw [normal, mul_apply_eq_comp, map_add, normal_rad_cor hS,
      radOp_fixed (top_rad hS u) (top_rad hS n)]
    congr 1
    abel
  have he := hs (cor (F k) kappa + rad S n)
  rw [test, test, sub_self, add_zero, integral_dil, integral_dil] at he
  have h := he.mp ⟨fun i => intg_intCast (kappa i), fun b _ => by
    rw [cor, coord_cart]
    exact level_zero _⟩
  intro b hb
  have ho := (hS b).mp hb
  have hlev := h.2 b ho.1
  rwa [coord_add, cor, coord_cart, zero_add, coord_sub, coord_rad hS n ho,
    coord_rad hS z ho] at hlev

theorem normal_same (hS : table S) (d f : ℕ) (n z : L → F k) :
    Same (normal S d n) (normal S f z) ↔ d = f ∧ ∀ b ∈ S, Level (ip (mu d) b) (n b - z b) := by
  constructor
  · intro hs
    obtain rfl := normal_degree hS hs
    exact ⟨rfl, normal_difference hS hs⟩
  · rintro ⟨rfl, h⟩
    have hn : InLat (mu d) (n - z) := fun b hb => h b ((hS b).mpr hb)
    obtain ⟨g, hg, he⟩ := outer_absorb hS hn
    have hr : radOp (rad S n) = radOp (rad S (n - z)) * radOp (rad S z) := by
      rw [← radOp_add (top_rad hS _) (top_rad hS _), rad_sub, sub_add_cancel]
    have hnormal : normal S d n = g * normal S d z := by
      rw [normal, normal, hr, ← mul_assoc, he, mul_assoc]
    intro v
    rw [hnormal, mul_apply_eq_comp]
    exact hg _

end ERL
