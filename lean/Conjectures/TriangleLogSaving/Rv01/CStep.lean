import Conjectures.TriangleLogSaving.Rv01.CImpulse

noncomputable section
namespace TriangleRv01.Case
open Osc Finset MeasureTheory
open PrimeRows (X μ P)
open Many (Tune)

lemma absorb {p K H U V : ℝ} (hp : 0 < p) (hk : 0 ≤ K) (hh : 1 ≤ H)
    (hu : p ≤ H^400) (hl : H^500 ≤ K) (hv : 2*U + 14 ≤ V) :
    K*(2*U/p + 6*(H^500)⁻¹) + 2*(4*H^100) ≤ K*V/p := by
  have h₀ : 0 < H := zero_lt_one.trans_le hh
  have h₁ : p/H^500 ≤ 1 := (div_le_one (by positivity)).mpr
    (hu.trans (pow_le_pow_right₀ hh (by decide)))
  have h₂ : H^100 * p ≤ K :=
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ H^100)).trans
      ((pow_add H 100 400).symm.le.trans hl)
  rw [le_div_iff₀ hp]
  calc
    _ = K*(2*U+6*(p/H^500))+8*(H^100*p) := by
      rw [add_mul,mul_assoc K,add_mul,div_mul_cancel₀ _ hp.ne']
      ring
    _ ≤ K*(2*U+6*1)+8*K := by
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left h₁ (by norm_num))) hk)
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = K*(2*U+14) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hk

variable {c : Case}
lemma Solved.step (h : c.Solved) (hc : c.Legal) (hb : Rich c.b) (d : Tune) :
    |c.effect d c.p - c.effect d (c.p-1)| ≤ c.K*c.b.w 2399740/c.p := by
  have hl : c.H ^ 500 ≤ (c.K:ℝ) := by
    rw [hc.scale,c.b.pow]
    exact (c.b.le (by decide)).trans (hb.maximal hc.time.kp hc.scale)
  have hv : 2*c.b.w 2399730 + 14 ≤ c.b.w 2399740 :=
    c.b.add_le (c.b.mul_le c.b.w2 le_rfl (c.b.nn _) (k:=2399731) le_rfl)
      (hb.num (by norm_num)) (by decide) (by decide)
  have hh : 1 ≤ c.H := (by norm_num : (1:ℝ) ≤ 100).trans hc.time.log
  exact (h.impulses hc d).trans (absorb (Nat.cast_pos.mpr hc.prime.pos) hc.time.kp.le hh
    hc.hi hl hv)

lemma unchanged {q : ℕ} (hp : ¬ (q+1).Prime) : P (q+1) = P q := by
  ext l
  rw [PrimeRows.mem,PrimeRows.mem]
  constructor
  · rintro ⟨hl,hr⟩
    have hh : l ≠ q+1 := fun he => hp (he ▸ hl)
    exact ⟨hl,by omega⟩
  exact fun hh => ⟨hh.1,hh.2.trans (Nat.le_succ _)⟩

lemma fixed (c : Case) {q : ℕ} (hp : ¬ (q+1).Prime) (d : Tune) :
    c.observation (q+1) d = c.observation q d := by
  have he (x : X c.K) : PrimeRows.angle (q+1) x = PrimeRows.angle q x := by
    funext n
    have hr : PrimeRows.rough (q+1) n = PrimeRows.rough q n := by
      rw [PrimeRows.rough,PrimeRows.rough,PrimeRows.smooth,PrimeRows.smooth,unchanged hp]
    rw [PrimeRows.angle,PrimeRows.angle,hr,unchanged hp]
  funext x
  simp only [observation,Many.rawObs,he]

lemma fixed_effect (c : Case) {q : ℕ} (hp : ¬ (q+1).Prime) (d : Tune) :
    c.effect d (q+1) = c.effect d q := by
  simp only [effect,avg,c.fixed hp]

end TriangleRv01.Case
