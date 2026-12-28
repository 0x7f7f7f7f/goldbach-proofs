import Conjectures.TriangleLogSaving.Rv01.CExposure

noncomputable section
namespace TriangleRv01.Low.Setup
open Osc Complex MeasureTheory
open PrimeRows (X)
variable {c : Case} (e : Setup c) (x : Point c) {D : Set ℂ} {z : ℂ}

lemma field_an (y : X c.K) {w : ℂ} (hw : Zone c.K w) :
    AnalyticAt ℂ (c.wave e.q e.twist e.α (e.freeze x y)) w :=
  hw.rem_an.add (Support.analytic e.legal e.q e.twist (c.scaleAt e.α) (e.freeze x y) w hw.thin)

lemma subj_an (y : X c.K) (hz : Zone c.K (chart c.H e.center z)) :
    AnalyticAt ℂ (e.subject x y) z :=
  (e.field_an x y hz).comp (chart_an _ _ _)

lemma read_ct (hz : ∀ z ∈ D, Zone c.K (chart c.H e.center z)) (k : Bool) :
    ContinuousOn (fun u : X c.K × ℂ => Rising.see (e.subject x) u.2 k u.1) (Set.univ ×ˢ D) := by
  let b : X c.K × ℂ → ℂ := fun u => chart c.H e.center u.2
  let a : X c.K × ℂ → ℕ → ℝ := fun u => c.phase e.q e.twist (e.freeze x u.1)
  have hb : Continuous b := (chart_ct _ _).comp continuous_snd
  let J := fun u => small c.K c.H (b u) k + ∑ n ∈ Finset.Icc 1 c.K,
    (c.scaleAt e.α n:ℂ)*probe c.G c.H (a u) (b u) n k
  refine ContinuousOn.congr (f := J) ?_ (fun u hu => e.see_eq x u.1 (hz _ hu.2) k)
  intro u hu
  have hw := hz _ hu.2
  have ha : ContinuousAt (fun u => Rsv.th c.G (b u)) u :=
    (Rsv.theta_analytic c.G e.legal.gamma _ hw.thin).continuousAt.comp'
      (f := b) (x := u) hb.continuousAt
  have ht : ContinuousAt (fun u => deriv (Rsv.th c.G) (b u)) u :=
    (Rsv.theta_analytic c.G e.legal.gamma _ hw.thin).deriv.continuousAt.comp'
      (f := b) (x := u) hb.continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold J
  apply ContinuousAt.add
  · cases k
    · exact hw.rem_an.continuousAt.comp' (f := b) (x := u) hb.continuousAt
    exact (hw.rem_an.deriv.continuousAt.comp' (f := b) (x := u) hb.continuousAt).mul
      continuousAt_const
  apply ct_sum
  intro n hn
  apply continuousAt_const.mul
  have hi : Continuous (fun u => a u n) :=
    (Support.phase_ct c e.q e.twist n).comp ((e.freeze_ct x).comp continuous_fst)
  have hw' := (ha.add (continuous_ofReal.comp hi).continuousAt).sub
    (hb.mul (continuous_const (y := (Real.log n:ℂ)))).continuousAt
  cases k
  · exact (continuousAt_const.mul (Complex.continuous_cos.continuousAt.comp hw')).div_const _
  exact ((continuousAt_const.mul ((Complex.continuous_sin.continuousAt.comp hw').neg.mul
    (ht.sub continuousAt_const))).div_const _).mul continuousAt_const

def lit (y : X c.K) (z : ℂ) := (gain c:ℂ) * e.subject x y z

lemma lit_der (y : X c.K) (z : ℂ) :
    deriv (e.lit x y) z = (gain c:ℂ) * deriv (e.subject x y) z := deriv_const_mul_field _

lemma negative (d : Room c) (sv : c.SieveLaw) (z : ℂ) :
    (∀ᵐ y ∂law c.K, e.lit x y z ≠ 0) ∧
    Integrable (fun y => ‖e.lit x y z‖^(-(1/12):ℝ)) (law c.K) ∧
    (∫ y, ‖e.lit x y z‖^(-(1/12):ℝ) ∂law c.K) ≤ 130 :=
  (e.exposure x d sv z).negative
    (G := fun y => e.lit x y z) (continuous_const.mul (e.subj_ct x z)) (fun _ => rfl)

lemma packed (d : Room c) (sv : c.SieveLaw) {j : ℝ}
    (hj : Cell c.K e.center j) : Pack (tile j 4) (e.lit x) where
  comp := tile_comp _ _
  hol y z hz := analyticAt_const.mul (e.subj_an x y (hj.close _ hz).inner.zone)
  joint := continuousOn_const.mul (e.read_ct x (fun z hz => (hj.close _ hz).inner.zone) false)
  derivs := by
    simp only [e.lit_der]
    exact continuousOn_const.mul (e.read_ct x (fun z hz => (hj.close _ hz).inner.zone) true)
  nz z _ := (e.negative x d sv z).1
  inverse z _ := (e.negative x d sv z).2

end TriangleRv01.Low.Setup
