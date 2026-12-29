import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.TorusRep
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RankOne
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Simple
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Integral
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.UpperSlide
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.IwahoriSlide

noncomputable section
open scoped Classical

namespace ERL

variable {k : Type} [Field k] {a : L} {z u : F k}
  {U : Submonoid (Op (F k))} {p g v : Op (F k)}

private theorem factor_torus (a : L) (hz : z ≠ 0) :
    ∃ (q : Op (F k)) (n : L), Compact q ∧ tor a z = q * dil k n := by
  obtain ⟨d, hd⟩ := exists_exact hz
  obtain ⟨b, hb, he⟩ := exact_iff.mp hd
  refine ⟨tor a (inc k b), -(d • a), compact_tor a (exact_inc hb), ?_⟩
  rw [he, dil, neg_neg, ← tor_zpow a (tau_ne k) d,
    tor_mul a (exact_inc hb).ne (zpow_ne_zero d (tau_ne k)), mul_comm]

private theorem factor_dil_torus (m a : L) (hz : z ≠ 0) :
    ∃ (q : Op (F k)) (n : L), Compact q ∧ dil k m * tor a z = q * dil k n := by
  obtain ⟨q, n, hq, he⟩ := factor_torus a hz
  refine ⟨q, n + m, hq, ?_⟩
  have hc : dil k m * tor a z = tor a z * dil k m := tor_comm (-m) a (tau k) z
  rw [hc, he, dil_add, mul_assoc]

private theorem inverse_level (m : L) (hu : ¬Level (ip m a) u) :
    u ≠ 0 ∧ Level (ip m (-a)) (-u⁻¹) := by
  have hne : u ≠ 0 := by
    intro he
    exact hu (he.symm ▸ level_zero _)
  obtain ⟨d, hd⟩ := exists_exact hne
  rw [hd.level_iff] at hu
  rw [ip_neg_right]
  exact ⟨hne, hd.inv.neg.mono (by omega)⟩

private theorem extend_split (hp : Compact p) (hg : Split k U g) (hv : v ∈ U) :
    Split k U (p * g * v) := by
  obtain ⟨q, n, w, hq, hw, rfl⟩ := hg
  exact ⟨p * q, n, w * v, hp.mul hq, U.mul_mem hw hv, by simp only [mul_assoc]⟩

variable [CharP k 3]

private theorem factor_dil_rep (m : L) (ha : Rt a) (hz : z ≠ 0) :
    ∃ (q : Op (F k)) (n : L), Compact q ∧ dil k m * rep a z = q * dil k n := by
  have hc : dil k m * rep a z = rep a z * dil k (-(ERL.refl a (-m))) := by
    rw [dil, dil, neg_neg, tor_rep _ (tau_ne k) ha hz]
  have hr : rep a z = rep a (1 : F k) * tor a z⁻¹ := by
    have h := rep_mul ha (neg_ne_zero.mpr (one_ne_zero : (1 : F k) ≠ 0)) hz
    rw [neg_neg, one_div] at h
    rw [← h, ← mul_assoc, rep_inverse ha, one_mul]
  obtain ⟨q, n, hq, he⟩ := factor_torus a (inv_ne_zero hz)
  refine ⟨rep a 1 * q, n + -(ERL.refl a (-m)), (compact_rep ha exact_one).mul hq, ?_⟩
  rw [hc, hr, he, dil_add]
  simp only [mul_assoc]

private theorem split_middle (m : L) (ha : Rt a) (hz : z ≠ 0)
    (hU : u ≠ 0 → x a (-(z ^ 2) / u) ∈ U) :
    Split k U (dil k m * (x a u * rep a z)) := by
  by_cases hu : Level (ip m a) u
  · obtain ⟨q, n, hq, he⟩ := factor_dil_rep m ha hz
    have hx : Compact (x a (tau k ^ (-ip m a) * u)) := compact_x ha hu
    rw [← mul_assoc, dil_x m ha, mul_assoc, he, ← mul_assoc]
    exact ⟨_, n, 1, hx.mul hq, U.one_mem, (mul_one _).symm⟩
  · obtain ⟨hne, hi⟩ := inverse_level m hu
    obtain ⟨q, n, hq, he⟩ := factor_dil_torus m a (div_ne_zero (neg_ne_zero.mpr hne) hz)
    have hx : Compact (x (-a) (tau k ^ (-ip m (-a)) * (-u⁻¹))) := compact_x (rt_neg ha) hi
    rw [x_rep ha hne hz, ← mul_assoc, ← mul_assoc, dil_x m (rt_neg ha),
      mul_assoc _ (dil k m), he, ← mul_assoc]
    exact ⟨_, n, _, hx.mul hq, hU hne, rfl⟩

private theorem split_after_slide (m : L) (hp : Compact p) (hv : v ∈ U)
    (ha : Rt a) (hz : z ≠ 0) (hs : g * rep a z = x a u * rep a z * v)
    (hU : u ≠ 0 → x a (-(z ^ 2) / u) ∈ U) :
    Split k U (p * dil k m * g * rep a z) := by
  rw [mul_assoc (p * dil k m), hs, ← mul_assoc, mul_assoc p (dil k m)]
  exact extend_split hp (split_middle m ha hz hU) hv

theorem step_upper {g : Op (F k)} (hg : Split k (Upper (F k)) g)
    (i : I) {z : F k} (hz : Exact 0 z) :
    Split k (Upper (F k)) (g * rep (e i) z) := by
  obtain ⟨p, m, w, hp, hw, rfl⟩ := hg
  obtain ⟨u, v, hv, he⟩ := upper_slide i hz.ne hw
  apply split_after_slide m hp hv (rt_e i) hz.ne he
  intro _
  apply Submonoid.subset_closure
  exact ⟨e i, ⟨rt_e i, by rw [ht_e]; decide⟩, _, rfl⟩

theorem step_iw {g : Op (F k)} (hg : Split k (iw k) g)
    {a : L} {d : ℤ} (ha : iwStep a d) {z : F k} (hz : Exact d z) :
    Split k (iw k) (g * rep a z) := by
  obtain ⟨p, m, w, hp, hw, rfl⟩ := hg
  obtain ⟨u, v, hu, hv, he⟩ := iw_slide ha hz hw
  apply split_after_slide m hp hv ha.basic.1.1 hz.ne he
  intro hne
  have hq : Level (deg a) (-(z ^ 2) / u) := by
    apply ((hz.pow 2).neg.div (hu.resolve_left hne)).mono
    rw [ha.basic.2.2]
    omega
  apply Submonoid.subset_closure
  exact Or.inl ⟨a, ha.basic.1, _, hq, rfl⟩

end ERL
