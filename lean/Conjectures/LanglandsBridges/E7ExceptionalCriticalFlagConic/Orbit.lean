import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Lowest
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Radical

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] [CharP K 3] {a b : L} {g : Op K}

omit [CharP K 3] in
private theorem x_fix_of_ip (ha : Rt a) (hb : Rt b) (hip : 0 ≤ ip a b) (t : K) :
    x a t (rv K b) = rv K b := by
  have hne : b ≠ -a := by
    rintro rfl
    rw [ip_neg_right, ip_self ha] at hip
    omega
  have hs : ¬ Rt (a + b) := by
    rw [rt_add_iff ha hb]
    omega
  rw [x_apply, rootOp_rv K ha hb, ite_eq_right hne, ite_eq_right hs,
    coord_rv K b (rt_neg ha), ite_eq_right hne.symm, zero_smul,
    smul_zero, smul_zero, add_zero, add_zero]

private theorem x_expAct_eq (ha : Rt a) (t : K) (n v : Space K) :
    x a t (expAct n v) = expAct (x a t n) (x a t v) := by
  have h (w : Space K) : x a t (ad n w) = ad (x a t n) (x a t w) :=
    LinearMap.congr_fun (x_ad ha t n) w
  simp only [expAct, map_add, map_smul, h]

theorem lower_orbit (hb : Rt b) (hl : b = -theta ∨ b = -beta ∨ b = e 6)
    (hg : g ∈ lower (x (K := K))) :
    ∃ n : Space K, top n ∧ g (rv K b) = expAct n (rv K b) := by
  unfold lower at hg
  induction hg using Submonoid.closure_induction_left with
  | one =>
    exact ⟨0, top_zero K, (expAct_zero _).symm⟩
  | mul_left y hy p _ ih =>
    obtain ⟨a, ha, hlev, t, rfl⟩ := hy
    obtain ⟨n, hn, hp⟩ := ih
    rw [mul_apply_eq_comp, hp]
    rcases (level_neg_iff ha).mp hlev with ho | ⟨hz, hneg⟩
    · have hm := top_smul t (top_rv K ho)
      refine ⟨_, top_add hm hn, ?_⟩
      rw [expAct_add hm hn, expAct_root ha]
    · have hx : top (x a t n) := by
        have hna : ¬out (-a) := by simp [out, hz]
        rw [x_apply, hn.2 _ hna, zero_smul, smul_zero, add_zero]
        exact top_add hn (top_smul t (top_levi ha hz hn))
      refine ⟨_, hx, ?_⟩
      rw [x_expAct_eq ha, x_fix_of_ip ha hb (lowest_ip hb hl ha hz hneg)]

end EFC
