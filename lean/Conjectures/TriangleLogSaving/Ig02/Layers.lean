import Conjectures.TriangleLogSaving.Ig02.Axis
import Conjectures.TriangleLogSaving.Ig04.Join

/-!
Use the oscillatory construction of the verified IG04 proof. Work on
the logarithmic axis. The signed moment layers have transforms
-M'(s)(-M(s))^j, where M is the seed transform. Summing on a right
half-plane and moving the analytic remainder gives the factor 1+M.
-/

noncomputable section
namespace IGTwo
open Filter Complex MeasureTheory GoldbachR581 Ig04Core Ig04Core.Mell
open scoped Classical

variable {K : ℕ} {a c : ℝ} {z : ℂ} {R : ℕ → Bool}

lemma moment_cont (hK : Weave.Strong K) (j : ℕ) : Continuous (moment K (j+1)) :=
  continuous_id.mul (Shape.density_cont (hK.layer_smooth (show 1 ≤ j+1 by omega)).int)

lemma moment_zero (hK : Weave.Strong K) (j : ℕ) (t : ℝ) (ht : t ≤ 0) :
    moment K (j+1) t = 0 := by
  have hs := hK.layer_smooth (show 1 ≤ j+1 by omega)
  have hl : t < Shape.ledge K (j+1) :=
    lt_of_lt_of_le (lt_of_le_of_lt ht (by positivity)) (hK.ledge_ge (j+1))
  rw [moment,hs.supp.density_out hs.int (fun h => hl.not_ge h.1),mul_zero]

lemma signed_bound (hK : Weave.Strong K)
    (hW : Weave.sizeW K = scaled (Shape.blockL K))
    (hp : Spectrum (Shape.blockL K) a c z) :
    Nonempty (SeriesBound a (signed (fun j => moment K (j+1)))) := by
  have ha := right_pos hp
  have ht := block_pos hK
  refine modelBound (q := ‖seedM (Shape.blockL K) (a:ℂ)‖) (r := rate)
    (V := verticalPoint a) (J := piece (Shape.blockL K) a 1)
    (moment_cont hK) (moment_zero hK) (verticalPoint_re a)
    (slope_int ht ha).norm (norm_nonneg _) hp.small
    (piece_norm _ _ (norm_one : ‖(1:ℂ)‖ = 1)) ?_
  intro j y
  have he (t : ℝ) : laplaceTransform (moment K (j+1)) (-verticalPoint a t) =
      piece (Shape.blockL K) a 1 j t := by
    rw [moment_transform hK hW,piece,one_mul]
  have hk : HasCompactSupport (moment K (j+1)) :=
    (layer_compact hK (show 1 ≤ j+1 by omega)).mul_left
  exact inversion (moment_cont hK j) hk (piece_int ht ha (norm_one : ‖(1:ℂ)‖ = 1) j) he y

lemma diff_coeff (R : ℕ → Bool) (n : ℕ) (hn : 1 ≤ n) :
    BH26.a (Shape.generators R) n = Swing.move R n := by
  rw [BH26.a_eq_logCoeff_sub,powers_eq,powers_eq,
    Swing.L_break R hn,show BH26.primes = Swing.primes from rfl,Swing.prime_eq hn,Swing.move]
  ring

lemma positive (hK : Weave.Strong K)
    (hW : Weave.sizeW K = scaled (Shape.blockL K))
    (hp : Spectrum (Shape.blockL K) a c z) (hd : Approximate K R)
    {D : ℝ} (hR : Shape.Law R D) :
    (∀ x : ℝ, 1/2 < x → x < 1 → 0 < (BH26.F (Shape.generators R) x).re) ∧
      BH26.F (Shape.generators R) z = 0 := by
  obtain ⟨h⟩ := signed_bound hK hW hp
  obtain ⟨B,hB,hh⟩ := hd
  have hr : BH26.Regular (Shape.generators R) Shape.thetaB D := hR.regularity.1
  have hZ : BH26.Z z = 0 → BH26.F (Shape.generators R) z = 0 := by
    intro hz
    have hz' : BH04.Z z = 0 := hz
    change BH04.F (Shape.generators R) z = 0
    rw [hR.identity (show z ∈ Shape.strip by
      change Shape.thetaB < z.re
      linarith only [hp.hs, Shape.thetaB_lt]),Pi.mul_apply,hz',zero_mul]
  refine detected (w := fun n => model K n true) hp Shape.thetaB_lt hr hZ
    (seed_an _) (small_point (M := seedM (Shape.blockL K))
      (amp_pos (Shape.blockL K)) (fun s => seed_small (block_pos hK)))
    h (fun n hn => model_series hK hn true) (moment_transform hK hW) hB ?_
  intro n hn
  rw [Finset.sum_congr rfl (fun i (hi : i ∈ Finset.Icc 1 n) =>
    diff_coeff R i (Finset.mem_Icc.mp hi).1)]
  exact (hh n hn).1

end IGTwo
