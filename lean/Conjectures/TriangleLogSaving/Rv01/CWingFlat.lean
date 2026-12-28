import Conjectures.TriangleLogSaving.Rv01.CWingError

noncomputable section
namespace TriangleRv01.Low.Setup
open Finset Osc Complex
open scoped Classical ComplexConjugate
variable {c : Case} (e : Setup c) (x : Point c) {r : ℕ} {i : Index c}

lemma simple_plus (p : Ray) (hr : 0 < r) (hi : i ∈ held c r) (k : Bool) :
    e.simplePart x p.1 r i I k =
    e.eta r * (e.main.full x).term 0 i * chirp (node 0 p) (freq c.H (r*Many.part i)) *
      flatFac (freq c.H (r*Many.part i)) I k := by
  rw [simplePart,Many.wave_plus c.G c.K c.p e.center (e.theta x) p hr,
    padded_part hr hi,padded_choir hr hi,e.term_choir,add_zero,eta,Case.H]
  ring

lemma simple_minus (p : Ray) (hr : 0 < r) (hi : i ∈ held c r) (k : Bool) :
    e.simplePart x p.1 r i (-I) k =
    conj (e.eta r * (e.main.full x).term 0 i) * chirp (-node 0 p) (freq c.H (r*Many.part i)) *
      flatFac (freq c.H (r*Many.part i)) (-I) k := by
  rw [simplePart,Many.wave_minus c.G c.K c.p e.center (e.theta x) p hr,
    padded_part hr hi,padded_choir hr hi,e.term_choir,add_zero,eta,Case.H]
  simp only [map_mul,conj_ofReal]
  ring

lemma simple_leg (p : Ray) (hr : 0 < r) :
    leg p (e.simple x p.1 r I) (e.simple x p.1 r (-I)) =
      ∑ i ∈ held c r, (e.eta r * (e.main.full x).term 0 i) •
        port 0 p (freq c.H (r*Many.part i)) := by
  unfold simple
  rw [Many.leg_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [funext (e.simple_plus x p hr hi),funext (e.simple_minus x p hr hi),leg_shape]

lemma term_shift (hr : 0 < r) (hi : i ∈ held c r) (j : ℝ) :
    (e.main.full x).term 0 i * cis (j*freq c.H (r*Many.part i)) =
      cis (j*freq c.H r) * (e.main.full x).term (j/c.H) i := by
  have he := Many.mix_move (e.theta x) e.center j (freq c.H r) (padded i)
  rw [Case.H,← Many.freq_shift hr,padded_part hr hi,padded_choir hr hi,
    padded_choir hr hi] at he
  rw [e.term_choir,e.term_choir,add_zero,mul_assoc,Case.H,he]
  ring

variable (d : Room c)
include d

lemma flat_leg (g : Rising.Grid c.K) (p : Ray) (hr : 0 < r)
    {j : ℝ} (hj : |j| ≤ 40*c.H) :
    leg p (e.simple x p.1 r I) (e.simple x p.1 r (-I)) =
      e.spin j r • Rising.translate g (support c) (e.coeff x) j r (port j p) := by
  rw [e.simple_leg x p hr,e.trans_held,spin,Finset.smul_sum,slide_eq d hj]
  refine sum_congr rfl fun i hi => ?_
  rw [port_move p j,← mul_smul,← mul_smul,mul_assoc,
    e.term_shift x hr hi,← mul_assoc]

lemma flat (g : Rising.Grid c.K) (p : Ray) (hp : Site c.K e.center p.1)
    {j : ℝ} (hj : |j| ≤ 40*c.H) (hr : 0 < r) :
    ‖leg p (e.wing x p.1 r I) (e.wing x p.1 r (-I)) -
      e.spin j r • Rising.translate g (support c) (e.coeff x) j r (port j p)‖ ≤
      Rising.loadRow p * c.b.w (-5000000000000) := by
  rw [← e.flat_leg x d g p hr hj]
  exact leg_diff _ (e.wing_error x d hp hr (Or.inl rfl)) (e.wing_error x d hp hr (Or.inr rfl))

end TriangleRv01.Low.Setup
