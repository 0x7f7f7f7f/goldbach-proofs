import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Simple
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Integral

noncomputable section
open scoped Classical
namespace ERL
namespace IwTest

variable {k : Type} [Field k] {v : Space (F k)} {a b : L} {z : F k}

/-- On the Levi summand, the affine height is positive with every simple
affine coefficient nonzero in its first possible degree. -/
private structure Ready (v : Space (F k)) : Prop where
  cartan : ∀ i, Level 1 (v.1 i)
  roots : ∀ b, levi b → Level (deg b) (coord v b)
  lead : ∀ b n, iwStep b n → Exact n (coord v b)

private theorem simple_eq (i j : Fin 6) :
    -e i.castSucc = -e j.castSucc ↔ i = j := by
  rw [neg_inj]
  refine ⟨fun he => ?_, by rintro rfl; rfl⟩
  have h := congrFun he i.castSucc
  by_contra hn
  simp [e, Ne.symm hn] at h

private theorem beta_ne (i : Fin 6) : beta ≠ -e i.castSucc := by
  intro h
  have hβ : ht beta = 11 := by decide +kernel
  rw [h, ht_neg, ht_e] at hβ
  omega

private theorem seed_coord (c : O k) (hv : top v) (hb : levi b) :
    coord (psi c + v) b =
      (∑ i : Fin 6, if b = -e i.castSucc then 1 else 0) +
      inc k c * (if b = beta then 1 else 0) := by
  have hn : ¬ out b := by
    intro h
    exact zero_ne_one (hb.2.symm.trans h.2)
  simp only [psi, f, coord_add, coord_smul, coord_sum, coord_rv _ _ hb.1,
    hv.2 b hn, add_zero]

private theorem seed {c : O k} (hc : PowerSeries.order c = 1) (hv : top v) :
    Ready (psi c + v) := by
  constructor
  · intro i
    have he : (psi c + v).1 = 0 := by
      simp [psi, f, Prod.fst_sum, rv, hv.1]
    rw [he, Pi.zero_apply]
    exact level_zero _
  · intro b hb
    rw [seed_coord c hv hb]
    apply Level.add
    · apply level_sum
      intro i _
      split
      · have hs : iwStep b 0 := Or.inl ⟨i, by assumption, rfl⟩
        rw [hs.basic.2.2]
        exact intg_one.level
      · exact level_zero _
    · split
      · have hs : iwStep b 1 := Or.inr ⟨by assumption, rfl⟩
        rw [hs.basic.2.2, mul_one]
        exact (exact_order_one hc).level
      · rw [mul_zero]
        exact level_zero _
  · intro b n hn
    rw [seed_coord c hv hn.basic.1]
    rcases hn with ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [simple_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ite_eq_right (beta_ne i).symm, mul_zero, add_zero]
      exact exact_one
    · simpa [beta_ne] using exact_order_one hc

private theorem positive (ha : levi a) : 0 < 12 * deg a - ht a :=
  (deg_iff ha _).mp le_rfl

private theorem opposite (ha : levi a) : levi (-a) :=
  ⟨rt_neg ha.1, by simp [ha.2]⟩

private theorem x_cartan (hv : Ready v) (ha : levi a) (hz : Level (deg a) z) (i : I) :
    Level 1 ((x a z v).1 i) := by
  have hp := positive ha
  have hm := positive (opposite ha)
  rw [ht_neg] at hm
  change Level 1 (v.1 i + z * -(coord v (-a) * (a i : F k)) +
    z ^ 2 * (coord v (-a) * 0))
  rw [mul_zero, mul_zero, add_zero]
  exact (hv.cartan i).add
    ((hz.mul ((hv.roots _ (opposite ha)).mul_intg (intg_intCast _)).neg).mono (by omega))

/-- The change has affine height at least two. Every level whose affine
height is at most thirteen is therefore attained, since levels differ by twelve. -/
private theorem x_change (hv : Ready v) (ha : levi a) (hz : Level (deg a) z)
    (hb : levi b) {n : ℤ} (hn : 12 * n - ht b ≤ 13) :
    Level n (coord (x a z v) b - coord v b) := by
  have hp := positive ha
  rw [x_apply, coord_add, coord_add, add_assoc, add_sub_cancel_left, coord_smul,
    coord_smul, coord_smul, coord_rootOp _ _ hb.1, coord_rv _ _ hb.1, mul_add]
  apply Level.add
  · apply Level.add
    · split
      · subst b
        have hq : Level 1 (charge a v.1) :=
          level_sum _ fun i _ => (intg_intCast (ip a (e i))).mul_level (hv.cartan i)
        exact (hz.mul hq.neg).mono (by omega)
      · rw [mul_zero]
        exact level_zero _
    · by_cases h : Rt (b - a)
      · have hm : levi (b - a) := ⟨h, by simp [ha.2, hb.2]⟩
        have hd := positive hm
        have he : ht (b - a) = ht b - ht a := by
          rw [sub_eq_add_neg, ht_add, ht_neg, sub_eq_add_neg]
        have hs : Intg (sign (F k) a (b - a)) := by
          unfold sign
          split
          · exact intg_one
          · exact intg_one.neg
        exact (hz.mul (hs.mul_level (hv.roots _ hm))).mono (by omega)
      · rw [coord_not _ h, mul_zero, mul_zero]
        exact level_zero _
  · split
    · subst b
      rw [mul_one]
      have hm := positive (opposite ha)
      rw [ht_neg] at hm
      exact ((hz.pow 2).mul (hv.roots _ (opposite ha))).mono (by omega)
    · rw [mul_zero, mul_zero]
      exact level_zero _

private theorem ready_x (hv : Ready v) (ha : levi a) (hz : Level (deg a) z) :
    Ready (x a z v) := by
  refine ⟨x_cartan hv ha hz, ?_, ?_⟩
  · intro b hb
    have hh : 12 * deg b - ht b ≤ 13 := by
      have := levi_ht hb
      unfold deg
      split <;> omega
    simpa only [add_sub_cancel] using (hv.roots b hb).add (x_change hv ha hz hb hh)
  · intro b n h
    have hh := h.basic.2.1
    have hc := x_change hv ha hz h.basic.1 (n := n + 1) (by omega)
    simpa only [add_sub_cancel] using (hv.lead b n h).add_high hc

private theorem ready_tor (hv : Ready v) (a : L) (hz : Exact 0 z) :
    Ready (tor a z v) := by
  have hp (b : L) : Exact 0 (z ^ ip a b) := by simpa using hz.zpow (ip a b)
  refine ⟨hv.cartan, ?_, ?_⟩
  · intro b hb
    rw [coord_tor]
    exact ((hp b).intg_iff.mpr le_rfl).mul_level (hv.roots b hb)
  · intro b n h
    rw [coord_tor]
    simpa only [zero_add] using (hp b).mul (hv.lead b n h)

private theorem ready_iw {u : Op (F k)} (hu : u ∈ iw k) :
    ∀ v : Space (F k), Ready v → Ready (u v) := by
  induction hu using Submonoid.closure_induction with
  | mem g hg =>
    intro v hv
    rcases hg with ⟨a, ha, z, hz, rfl⟩ | ⟨a, z, hz, rfl⟩
    · exact ready_x hv ha hz
    · exact ready_tor hv a hz
  | one => exact fun _ hv => hv
  | mul g h _ _ hg hh => exact fun v hv => hg (h v) (hh v hv)

end IwTest

open IwTest

theorem iw_test {k : Type} [Field k] {c : O k} (hc : PowerSeries.order c = 1)
    {v : Space (F k)} (hv : top v) {u : Op (F k)} (hu : u ∈ iw k) {m : L}
    (h : Integral ((dil k m * u) (psi c + v))) : Small m := by
  have hr := ready_iw hu _ (seed hc hv)
  have hd := ((integral_dil m (u (psi c + v))).mp h).2
  have hle (b : L) (n : ℤ) (hn : iwStep b n) : ip m b ≤ n :=
    (hr.lead b n hn).ge (hd b hn.basic.1.1)
  constructor
  · intro i
    have hi := hle (-e i.castSucc) 0 (Or.inl ⟨i, rfl, rfl⟩)
    rw [ip_neg_right] at hi
    omega
  · exact hle beta 1 (Or.inr ⟨rfl, rfl⟩)

end ERL
