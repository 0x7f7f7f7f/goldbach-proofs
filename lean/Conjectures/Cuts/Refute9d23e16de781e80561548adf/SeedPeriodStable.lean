import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedPeriodTriple

namespace P61.Base.Seed
noncomputable section

def tolerance (ψ : ℝ → ℝ) : ℝ := min (floorVal ψ / 20) 0.000001

structure Perturb (B : Base) (ψ u : ℝ → ℝ) : Prop where
  cont : Continuous u
  even : ∀ x, u (-x) = u x
  radius : Radius u (inner B)
  pd : ∀ x, period (d B) u x = 0
  ps : ∀ x, period (s B) u x = 0
  size : ∀ x, |u x| ≤ tolerance ψ

variable {B : Base} {ψ u v : ℝ → ℝ}

theorem tolerance_pos (b : Bump ψ) : 0 < tolerance ψ :=
  lt_min (div_pos b.floor_pos (by norm_num)) (by norm_num)

theorem period_add (hv : Radius v 7) (hu : Radius u 7) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    period h (v + u) x = period h v x + period h u x := by
  have he (y : ℝ) : ray h (v + u) y = ray h v y + ray h u y :=
    (summable_ray hv hh y).tsum_add (summable_ray hu hh y)
  unfold period
  rw [he, he]
  ring

theorem outside_zero {R : ℝ} (hr : Radius v R) {x : ℝ} (hx : R < x) : v x = 0 := by
  by_contra he
  exact hx.not_ge ((le_abs_self _).trans (hr _ he))

theorem beyond (B : Base) {z : ℝ} (hz : 2.51 ≤ z) : outer B < c B + B.q * z := by
  unfold c
  nlinarith [B.hq₁, (d_range B).1, outer_max B]

namespace Perturb

variable (b : Bump ψ) (p : Perturb B ψ u)
include b p

theorem balance : Balance B (seed B ψ + u) := by
  have hv := b.balance B
  have hu : Radius u 7 := p.radius.mono ((inner_le_outer B).trans (by linarith [outer_max B]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp only [Pi.add_apply, hv.even, p.even]
  · intro x hx
    by_contra hn
    exact hx (by simp [show seed B ψ x = 0 by by_contra h; exact hn (hv.support x h),
      show u x = 0 by by_contra h; exact hn (hu x h)])
  · intro x
    rw [period_add hv.support hu (d_pos B), hv.pd, p.pd, add_zero]
  · intro x
    rw [period_add hv.support hu (s_pos B), hv.ps, p.ps, add_zero]

theorem bound : Radius (seed B ψ + u) (outer B) := by
  intro x hx
  by_contra hn
  have ha : seed B ψ x = 0 := by by_contra h; exact hn ((b.three B).radius x h)
  have hu : u x = 0 := by by_contra h; exact hn ((p.radius x h).trans (inner_le_outer B))
  exact hx (by simp [ha, hu])

omit b in
theorem small (x : ℝ) : |u x| ≤ floorVal ψ / 20 ∧ |u x| ≤ 0.000001 :=
  le_min_iff.mp (p.size x)

theorem lower {x : ℝ} (hx : |x| ≤ inner B) :
    floorVal ψ / 2 ≤ (seed B ψ + u) x := by
  rw [Pi.add_apply]
  linarith [b.uniform B hx, (abs_le.mp (p.small x).1).1, b.floor_pos]

theorem nn (x : ℝ) : 0 ≤ (seed B ψ + u) x := by
  by_cases hx : |x| ≤ inner B
  · exact (div_nonneg b.floor_pos.le (by norm_num)).trans (lower b p hx)
  · have hu : u x = 0 := by by_contra he; exact hx (p.radius x he)
    rw [Pi.add_apply, hu, add_zero]
    exact (b.three B).nn _

theorem le_two (x : ℝ) : (seed B ψ + u) x ≤ 2 := by
  have he : seed B ψ x ≤ 1/s B := (b.two B).box_le (s_pos B) _
  have ha : 1/s B ≤ 1 := by rw [div_le_iff₀ (s_pos B)]; linarith [(s_range B).1]
  rw [Pi.add_apply]
  linarith [(abs_le.mp (p.small x).2).2]

theorem mid (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 5/4) :
    0.0001 * (seed B ψ + u) z + (seed B ψ + u) (z + s B) ≤
      B.q * (seed B ψ + u) (c B + B.q * z) := by
  have hx : |c B + B.q * z| ≤ 1.76 := by
    unfold c
    apply abs_le.mpr
    constructor <;> nlinarith [(d_range B).1, (d_range B).2, B.hq₁, B.hq₂]
  have ha : 0.016699 ≤ (seed B ψ + u) (c B + B.q * z) := by
    rw [Pi.add_apply]
    linarith [b.central B hx, (abs_le.mp (p.small (c B + B.q * z)).2).1]
  have hb : (seed B ψ + u) (z + s B) ≤ 0.011101 := by
    rw [Pi.add_apply]
    linarith [b.edge B (show s B ≤ z + s B by linarith), (abs_le.mp (p.small (z + s B)).2).2]
  nlinarith [B.hq₁, le_two b p z]

theorem lo (z : ℝ) (hz : 0 ≤ z) :
    (seed B ψ + u) (z + s B) ≤ B.q * (seed B ψ + u) (c B + B.q * z) := by
  rcases le_total z (5/4) with h|h
  · linarith [mid b p z hz h, nn b p z]
  · rw [outside_zero (bound b p) (by linarith [(s_range B).1, outer_max B] : outer B < z + s B)]
    exact mul_nonneg B.q_pos.le (nn b p _)

theorem hi (z : ℝ) (hz : 0 ≤ z) :
    B.q * (seed B ψ + u) (c B + B.q * z) + 0.0001 * (seed B ψ + u) z ≤
      (seed B ψ + u) z := by
  rcases le_total z 2.51 with h|h
  · have hx : |z| ≤ inner B := by rw [abs_of_nonneg hz]; exact h.trans (inner_min B)
    have hh : z ≤ c B + B.q * z := by unfold c; nlinarith [(d_range B).1, B.hq₁]
    have hu := mul_le_mul_of_nonneg_right B.hq₂ (nn b p (c B + B.q * z))
    have hd := (b.three B).dec _ _ hz hh
    simp only [Pi.add_apply] at hu ⊢
    linarith [b.uniform B hx, b.floor_pos, (abs_le.mp (p.small z).1).1,
      (abs_le.mp (p.small (c B + B.q * z)).1).2]
  · rw [outside_zero (bound b p) (beyond B h), mul_zero, zero_add]
    linarith [nn b p z]

theorem shape : Shape B (seed B ψ + u) 0.0001 :=
  ⟨balance b p, nn b p, by norm_num, lo b p, mid b p, hi b p⟩

theorem initial :
    B.Initial (seed B ψ + u) (kernel B (seed B ψ + u)) (floorVal ψ / 2) 0.0001 :=
  (shape b p).initial_continuous ((b.three B).cont.add p.cont)
    (div_pos b.floor_pos (by norm_num))
    (fun _ hx => lower b p (hx.trans (by linarith [inner_min B])))

end Perturb

theorem Bump.initial (b : Bump ψ) (B : Base) :
    B.Initial (seed B ψ) (kernel B (seed B ψ)) (floorVal ψ / 2) 0.0001 := by
  have hz : Perturb B ψ 0 := by
    refine ⟨continuous_const, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact False.elim (hx rfl)
    · simp [period, ray]
    · simp [period, ray]
    · intro x
      simpa using (tolerance_pos b).le
  simpa using Perturb.initial b hz

end
end P61.Base.Seed
