import Conjectures.TriangleLogSaving.Rv01.CSubject

noncomputable section
namespace TriangleRv01.Low.Setup
open Finset Osc Complex Rising
open PrimeRows (X coord)
open scoped Classical ComplexConjugate
variable {c : Case} (e : Setup c) (x : Point c) (y : X c.K) {z : ℂ}

lemma break_eq (d : Room c) (sv : c.SieveLaw)
    (hz : Zone c.K (chart c.H e.center z)) (k : Bool) :
    see (e.subject x) z k y =
      small c.K c.H (chart c.H e.center z) k +
      responseRow (e.grid d sv) (e.wing x) z k 1 0 +
      ∑ r ∈ Many.axes e.q c.K, responseRow (e.grid d sv) (e.wing x) z k r (coord y r) := by
  let f := responseRow (e.grid d sv) (e.wing x) z k
  have hm : 1 ∈ Many.roughs e.q c.K :=
    Many.roughs_mem.mpr ⟨le_rfl,by have := hz.large; omega,Many.free_one _⟩
  rw [e.see_eq x y hz k,e.scale_sum d (fun n =>
    probe c.G c.H (c.phase e.q e.twist (e.freeze x y)) (chart c.H e.center z) n k),add_assoc]
  refine congrArg (_ + ·) (Eq.trans ?_ (Many.odd_total f y hm))
  refine sum_congr rfl fun r hr => ?_
  change _ = oscillate (e.rise r * e.wing x z r I k) (e.rise r * e.wing x z r (-I) k) _
  simp only [oscillate,wing,mul_sum,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i hi => e.weight_probe x y hr hi z k

lemma see_ct (d : Room c) (sv : c.SieveLaw)
    (hz : Zone c.K (chart c.H e.center z)) (k : Bool) :
    Continuous (see (e.subject x) z k) := by
  simp_rw [funext (fun y => e.break_eq x y d sv hz k)]
  refine continuous_const.add (continuous_finsetSum _ fun r _ => ?_)
  exact (oscillate_cont _ _).comp (coord_ct _ _)

end TriangleRv01.Low.Setup
end

noncomputable section
namespace TriangleRv01.Rising
open Finset Osc Complex
open PrimeRows (X coord)
variable {K : ℕ} {g : Grid K} {b : Base} (hr : Ready g b)
include hr
lemma Ready.slopes :
    ∑ r ∈ Many.axes g.Q K, g.stake (b.w 1) r ^ 2 ≤ b.w 1200003 ^ 2 := by
  have hh := g.total_cost.trans (b.mul_le b.w2 hr.log.le g.logpos.le (k := 2400001) le_rfl)
  have ht := b.mul_le b.w2 le_rfl (b.nn 1) (k := 2) le_rfl
  rw [g.stake_sq,b.pow]
  exact b.mul_le ((pow_le_pow_left₀ (mul_nonneg zero_le_two (b.nn _)) ht 2).trans_eq
    (b.pow _ _)) hh (sum_nonneg fun _ _ => sq_nonneg _) (by decide)

lemma Ready.deriv_bound {z : ℂ} {wing : ℂ → ℕ → ℂ → Bool → ℂ}
    {F : X K → ℂ → ℂ} {u : ℂ} (hu : ‖u‖ ≤ b.w (-5000000000000))
    (hk : kh 32 ≤ b.w 1)
    (hw : ∀ {r : ℕ}, 0 < r → ∀ {s : ℂ}, s = I ∨ s = -I → ‖wing z r s true‖ ≤ g.budget)
    (he : ∀ x, see F z true x =
      u + responseRow g wing z true 1 0 +
        ∑ r ∈ Many.axes g.Q K, responseRow g wing z true r (coord x r)) :
    Mom (law K) 4 (fun x => deriv (F x) z) (g.fieldRate * Real.log K) := by
  let f := responseRow g wing z true
  have hf : ∀ {r : ℕ}, 0 < r → ∀ t, ‖f r t‖ ≤ g.stake (b.w 1) r := by
    intro r h t
    apply (oscillate_le ..).trans
    rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (g.rise_nn _),← mul_add]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add ((hw h (Or.inl rfl)).trans hr.cap) ((hw h (Or.inr rfl)).trans hr.cap))
      (g.rise_nn _)).trans_eq (by unfold Grid.stake;ring)
  have hj : Set.InjOn (ix K) (Many.axes g.Q K:Set ℕ) := ix_inj.mono (by exact Many.axes_odd g.lo)
  have hm := Many.generic_khin (f := f) (b := b) (i := 1200003)
    (A := g.stake (b.w 1)) hj (fun _ _ => oscillate_cont _ _)
    (fun _ _ => oscillate_neg _ _) (fun _ h => hf (Many.axes_mem.mp h).1.le) hr.slopes
  have ht := hm.weak (b.mul_le hk le_rfl (b.nn _) (k := 1200004) le_rfl)
  have hl := hf (r := 1) (by decide) 0
  rw [Grid.stake,g.rise_one,mul_one] at hl
  have hs := b.lift_add hu (hl.trans (b.mul_le b.w2 le_rfl (b.nn _) (k := 2) le_rfl))
    (k := 3) (by decide) le_rfl
  have ha := ((Mom.const (by decide : 1 ≤ 32) hs).add ht).weak
    (b.add (k := 2400000) (by decide) (by decide))
  rw [← hr.log] at ha
  have hb := (ha.smaller (by decide : 1 ≤ 4) (by decide)).weak
    (le_mul_of_one_le_left g.logpos.le g.rate_ge)
  exact hb.eq_ae (Filter.Eventually.of_forall fun x => (he x).symm)

end TriangleRv01.Rising
