import Conjectures.TriangleLogSaving.Ek04.CalibrateGrowth

open Filter Real Finset

namespace EK04

namespace Calibrate

private theorem min_power {U Z k : ℕ} (hu : 10000 ≤ U) (hz : Z = U^k)
    (hk : 50 ≤ k) : 4 ≤ Z ∧ U^50 ≤ Z := by
  rw [hz]
  exact ⟨le_trans (by omega : 4 ≤ U) (Nat.le_self_pow (by omega : k ≠ 0) U),
    Nat.pow_le_pow_right (by omega) hk⟩

private theorem prime_powers (Y k : ℕ) (hy : 0 < Y) :
    ∃ P : ℕ, P.Prime ∧ 100*Y^k < P ∧ P ≤ 200*Y^k :=
  scale_prime (Y^k) (Nat.pow_pos hy)

private theorem make {U R Y Z d : ℕ} (hu : 10^20 ≤ U)
    (hr : R = 2^U) (hy : Y = 2^(U^1000)) (hz : Z = U^800)
    (hd : d = U^50 * Y^125)
    (hl : 10000*U^(800*3) ≤ R) (ht : 37*U^10000 ≤ R)
    (hs : PrimeSupply Y)
    (hn : ∀ x : ℝ, (Y:ℝ)^400 ≤ x → x ≤ (Y:ℝ)^1600 →
      1 / (10000*(U:ℝ)^999) ≤
        mass ((Ioc ⌊x/(R:ℝ)^6⌋₊ ⌊x/(R:ℝ)^5⌋₊).filter Nat.Prime)) :
    ∃ P : ℕ, P.Prime ∧ Params U R Y Z d P := by
  have hu' : 10000 ≤ U := le_trans (by decide) hu
  have hp : 0 < U := by omega
  have hr0 : 0 < R := by rw [hr]; positivity
  have hy0 : 0 < Y := by rw [hy]; positivity
  have hbig : 10000*Z^3 ≤ R := by rw [hz,← pow_mul]; exact hl
  have hbound : R^20 ≤ Y ∧ R^8 ∣ Y^2000 := by
    rw [hr,hy]
    exact pow_limits (by omega) (by decide)
  have hry := (Nat.le_self_pow (by decide : 20 ≠ 0) R).trans hbound.1
  obtain ⟨hlo,hhi⟩ := log_limits hy
  have hlg : 2002 + 75*(Z:ℝ) ≤ log Y := by
    rw [hz]
    exact (log_needed hu' (by decide : 1 ≤ 800) (by decide : 800 < 1000)).trans hlo
  obtain ⟨hz4,h1⟩ := min_power hu' hz (by decide)
  have hk : U^50 ≤ Y := by
    exact h1.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) Z).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 10000)).trans (hbig.trans hry)))
  obtain ⟨P,hP,hpl,hpu⟩ := prime_powers Y 2000 hy0
  refine ⟨P,hP,?_,hu,hz,hbig,hbound.1,hbound.2,hlo,hhi,tiny_bound hp hr0 ht,hn⟩
  refine ⟨hbig.trans hry,hz4,hlg,hs,?_,?_,?_,?_,?_⟩
  · rw [hd]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ U by omega).trans (Nat.le_self_pow (by decide) U))
  · rw [hd]
    refine (Nat.mul_le_mul_right _ hk).trans ?_
    rw [mul_comm, ← pow_succ]
  · rw [hd,hz,mul_pow,← pow_mul,← pow_mul]
  · exact hpl
  · exact hpu

end Calibrate

theorem calibrate : ∀ᶠ U : ℕ in atTop,
    ∃ P : ℕ, P.Prime ∧
      Params U (2^U) (2^(U^1000)) (U^800) (U^50*(2^(U^1000))^125) P := by
  obtain ⟨N,hN⟩ := primeSupply_eventually.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (10^20:ℕ),eventually_ge_atTop N,
    Calibrate.polynomial 10000 (800*3) (by decide),
    Calibrate.polynomial 37 10000 (by decide),narrow_supply] with U hu hn hl ht hw
  have hs : PrimeSupply (2^(U^1000)) :=
    hN _ (hn.trans (Mert.scale_base U 1000 (by decide)).2)
  exact Calibrate.make hu rfl rfl rfl rfl hl ht hs hw

end EK04
