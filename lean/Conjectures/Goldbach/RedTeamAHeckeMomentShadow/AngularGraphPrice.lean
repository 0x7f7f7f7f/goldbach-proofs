import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.AngularGraphEdges
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.GraphPrice, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed to keep this proof compatible with other developments. -/
open CurveBSD CurveBSD.BSD CurveBSD.BSD.Common
open CurveBSD.BSD.P7 CurveBSD.BSD.Speed
open CurveBSD.BSD.P7.Graph

namespace DeltaShadowAngles
-- Adapted from OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Revised for v4.36 and integrated with the community CurveBSD development.
-- BSD.P7.Kick
section
noncomputable section
namespace CurveBSD.BSD.P7
def primeTest (v : Nat.Primes → ℂ) (X : ℝ) (ψ : ℝ → ℂ) : ℂ :=
  ∑ᶠ p : Nat.Primes, ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) *
    v p * ψ (Real.log ((p : ℝ) / X))
variable {u : ℕ}
structure TestData (real : Prop) (w s : Fin u → ℝ) (X R C : ℝ)
    (L : (ℝ → ℂ) → ℂ) (P Q : Matrix (Fin u) (Fin u) ℂ)
    (ψ : Fin u → ℝ → ℂ) : Prop where
  mul : P * Q = 1
  inv : Q * P = 1
  norm_P (i j) : ‖P i j‖ ≤ C
  norm_Q (i j) : ‖Q i j‖ ≤ C
  real_P : real → ∀ i j, (P i j).im = 0
  real_Q : real → ∀ i j, (Q i j).im = 0
  real_ψ : real → ∀ i t, (ψ i t).im = 0
  support (i) : Function.support (ψ i) ⊆ Set.Icc (-C) C
  sup (i t) : ‖ψ i t‖ ≤ C * Real.sqrt R
  integral (i) : ∫ t, ‖ψ i t‖ ^ 2 ≤ C
  lip (i x y) : dist (ψ i x) (ψ i y) ≤ C * (Real.sqrt R * R) * dist x y
  response : ∀ i, 0 < w i → ∀ t : ℝ, |t| ≤ 1 →
    ‖X ^ (-s i) • L (fun r => ψ i (r - Real.log (1 + t / R))) -
      ∑ j, P i j * (t : ℂ) ^ j.val‖ ≤ C * X ^ (-(2 : ℝ))
def Kicks (real : Prop) (w s : Fin u → ℝ) (X R C : ℝ)
    (L : (ℝ → ℂ) → ℂ) : Prop :=
  ∃ P Q ψ, TestData real w s X R C L P Q ψ
end CurveBSD.BSD.P7
end
end
-- BSD.P7.Graph.Shear
section
open Filter
open CurveBSD.BSD.Speed
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open NumberField Arch Filter
variable {p : Plan} {c C : ℝ} {n : ℕ}
structure Jet (p : Plan) (C : ℝ) where
  A : Matrix (Fin p.u) (Fin p.u) (Arch p.E)
  D : Matrix (Fin p.u) (Fin p.u) (Arch p.E)
  inv : D * A = 1
  norm_A : ∀ i j, ‖A i j‖ ≤ C
  norm_D : ∀ i j, ‖D i j‖ ≤ C
def Jet.eval (m : Jet p C) (t : ℝ) :=
  m.A.mulVec (fun i => (algebraMap ℝ (Arch p.E)) (t ^ i.val))
lemma Jet.eval_le (m : Jet p C) {t : ℝ} (ht : |t| ≤ 1) (i) :
    ‖m.eval t i‖ ≤ p.u * C := by
  rw [show (p.u : ℝ) * C = ∑ _ : Fin p.u, C by simp]
  unfold eval Matrix.mulVec dotProduct
  refine norm_sum_le_of_le _ fun j _ =>
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (m.norm_A i j))
  rw [norm_algebraMap', norm_pow]
  exact pow_le_one₀ (abs_nonneg t) ht
variable {pal : Palette p n c} (P : Layout pal C)
variable (m : Jet p C)
def source (hb : p.u * C ≤ p.B n) : Source p n P.Y where
  col y := pal.col (P.s.cell y).g
  pick y := pal.pick (P.s.cell y).g
  pick_dot _ := pal.pick_dot _
  wt y := m.eval (P.coord y)
  wt_le y i := (m.eval_le (P.coord_le y) i).trans hb
section Affine
variable {k : ℕ} {R : Type} [CommRing R]
def affine (k : ℕ) (a b : R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => a^j.val * b^(i.val-j.val) * i.val.choose j.val
lemma affine_eval (a b x : R) (i : Fin k) :
    affine k a b i ⬝ᵥ (fun j => x ^ j.val) = (a*x+b) ^ i.val := by
  rw [add_pow]
  calc
    _ = ∑ j : Fin k, (a*x)^j.val * b^(i.val-j.val) * i.val.choose j.val := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [affine, Matrix.of_apply, mul_pow]
      ring
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (a*x)^j * b^(i.val-j) * i.val.choose j)]
      symm
      refine Finset.sum_subset (Finset.range_mono i.isLt) fun j _ hj => ?_
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero]
end Affine
namespace Jet
def shear (a b : ℝ) := (affine p.u a b).map (algebraMap ℝ (Arch p.E)) * m.D
lemma shear_eval (a b t : ℝ) (i) :
    m.shear a b i ⬝ᵥ m.eval t = (algebraMap ℝ (Arch p.E)) ((a*t+b)^i.val) := by
  change (m.shear a b).mulVec (m.eval t) i = _
  rw [shear, eval, Matrix.mulVec_mulVec, mul_assoc, m.inv, mul_one, ← affine_eval]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
lemma shear_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j) :
    ‖m.shear a b i j‖ ≤ (a+b)^i.val * C := by
  have he := affine_eval a b 1 i
  simp only [dotProduct, one_pow, mul_one] at he
  rw [shear, Matrix.mul_apply, ← he, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun t _ => (norm_mul_le ..).trans ?_
  have ht : 0 ≤ affine p.u a b i t := by rw [affine, Matrix.of_apply]; positivity
  rw [Matrix.map_apply, norm_algebraMap', Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (m.norm_D t j) ht
end Jet
private lemma pow_err {x y B d : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hd : |x-y| ≤ d) (i : ℕ) : |x^i - y^i| ≤ d*(B+1)^i := by
  have hB := (abs_nonneg _).trans hx
  have hd' := (abs_nonneg _).trans hd
  induction i with
  | zero => simpa
  | succ i ih =>
    have hy' : |y^i| ≤ (B+1)^i := by
      rw [abs_pow]; gcongr; linarith only [hy]
    calc
      _ = |(x^i-y^i)*x + (x-y)*y^i| := by congr 1; ring
      _ ≤ d*(B+1)^i*B + d*(B+1)^i := by
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
      _ = _ := by ring
structure Gains (p : Plan) (n : ℕ) (C : ℝ) : Prop where
  fact : C ≤ p.B n
  slope : C*p.B n^10 + 1 ≤ p.B n^11
  err : C*p.X n * (1/p.X n^6 + 1/p.X n^6) * (p.B n^11+1+1)^p.u *
    (p.slack * p.X n) ≤ 1
  size : ∀ j, C * (C * nearL p n)^(p.α j) * (p.slack * p.X n ^ (-p.κ j)) ≤ 1
private lemma size_eventually (p : Plan) (hc : 0 < C) (j) :
    ∀ᶠ n in atTop, C * (C * nearL p n)^(p.α j) * (p.slack * p.X n ^ (-p.κ j)) ≤ 1 := by
  obtain ⟨d,hd,h⟩ := p.R_bound
  have hs := zero_lt_one.trans_le p.slack_ge
  have h' : ∀ᶠ n in atTop, C * (C * (d*p.X n ^ p.a * p.B n^10))^(p.α j) *
      (p.slack * p.X n ^ (-p.κ j)) ≤ 1 := by
    unfold Plan.κ
    focus
      with_reducible_and_instances
        first | apply Rate.lt p.scale | apply Rate.le p.scale | apply Rate.tendsto_top p.scale
              | apply Rate.tendsto_zero p.scale | apply Rate.little p.scale | apply Rate.big p.scale
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only [p.θ_pos]
          | right; push_cast; constructor <;> linarith only [p.θ_pos]
          | skip
        | positivity
        | skip
  filter_upwards [h'] with n hn
  have := p.R_pos n
  have := p.B_pos n
  have := p.X_pos n
  have := p.α_nonneg j
  refine le_trans ?_ hn
  unfold nearL
  gcongr
  exact h n
lemma Gains.eventually (p : Plan) (hc : 0 < C) : ∀ᶠ n in atTop, Gains p n C := by
  have h : ∀ᶠ n in atTop, C*p.B n^10 + 1 ≤ p.B n^11 := by
    focus
      with_reducible_and_instances
        first | apply Rate.lt p.scale | apply Rate.le p.scale | apply Rate.tendsto_top p.scale
              | apply Rate.tendsto_zero p.scale | apply Rate.little p.scale | apply Rate.big p.scale
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only []
          | right; push_cast; constructor <;> linarith only []
          | skip
        | positivity
        | skip
  have h' : ∀ᶠ n in atTop, C*p.X n * (1/p.X n^6 + 1/p.X n^6) * (p.B n^11+1+1)^p.u *
      (p.slack * p.X n) ≤ 1 := by
    have := zero_lt_one.trans_le p.slack_ge
    focus
      with_reducible_and_instances
        first | apply Rate.lt p.scale | apply Rate.le p.scale | apply Rate.tendsto_top p.scale
              | apply Rate.tendsto_zero p.scale | apply Rate.little p.scale | apply Rate.big p.scale
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only []
          | right; push_cast; constructor <;> linarith only []
          | skip
        | positivity
        | skip
  filter_upwards [p.B_tendsto.eventually (eventually_ge_atTop C), h, h',
    eventually_all.mpr (size_eventually p hc)] with n hn h₁ h₂ h₃
  exact ⟨hn,h₁,h₂,h₃⟩
lemma embed_val {q : Nat.Primes} (j) {T : ℝ} (hq : size q ≤ T) (hc : c ≤ C) (hC : 0 ≤ C) :
    ‖embed (pal.val q) j‖ ≤ C * T ^ p.α j := by
  rw [embed_norm]
  exact (pal.bound q j).trans (mul_le_mul hc
    (rpow_le_rpow (size_pos q).le hq (p.α_nonneg j))
    (rpow_nonneg (size_pos q).le _) hC)
namespace Layout
def tag (y : Fin p.N × P.Y) := (y.1, (P.src y).choose)
lemma tag_color (y) : pal.src.color ((Layout.tag P) y).1 ((Layout.tag P) y).2 = (P.s.cell y).g :=
  (P.src y).choose_spec
def spread : Spread (p:=p) (n:=n) (fun y => pal.col (P.s.cell y).g) where
  aug y := pal.spread.aug ((Layout.tag P) y)
  D := pal.spread.D
  D_surj := pal.spread.D_surj
  k y := pal.spread.k ((Layout.tag P) y)
  D_aug y := by
    rw [← (Layout.tag_color P) y]
    exact pal.spread.D_aug _
  parity y := pal.spread.parity ((Layout.tag P) y)
def point (z : P.Zn) := exp (P.nside.cell (0,z)).mid
def shear (z) := m.shear ((Layout.point P) z / p.R n) (Int.fract ((Layout.point P) z))
def invχ (g : pal.F.G) := p.red (p.b_le_M n) ((pal.chi g)⁻¹ : (p.W (p.M n))ˣ)
def changeBasis (z : P.Zn) :=
  let u := invχ (pal:=pal) (P.nside.cell (0,z)).g
  (affine p.u u (u * ⌊(Layout.point P) z⌋)).mulVecLin
def shifted (z : P.Zn) (q : Nat.Primes) (i : Fin p.u) : 𝓞 p.E :=
  (q.val - ⌊(Layout.point P) z⌋)^i.val
lemma changeBasis_apply {y z q}
    (he : P.gn.Edge pal.bad y (0,z) q) :
    (Layout.changeBasis P) z (p.wd _ ∘ (Layout.shifted P) z q) = (Layout.spread P).aug y := by
  funext i
  change _ = pal.spread.aug ((Layout.tag P) y) i
  rw [pal.aug, (Layout.tag_color P)]
  dsimp only [changeBasis, Function.comp_def, shifted]
  simp only [map_pow, map_sub, map_natCast, map_intCast]
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, affine_eval, ← mul_add, sub_add_cancel]
  rw [invχ, ← map_natCast (p.red (p.b_le_M n)), ← map_mul,
    ← chi_eq pal he.1 (he.conj (pal.unram q he.1)), map_mul pal.chi, map_inv,
    ← Units.val_mul, mul_left_comm, inv_mul_cancel, mul_one]
private lemma coeff_nonneg (z) : 0 ≤ (Layout.point P) z / p.R n :=
  (div_pos (exp_pos _) (p.R_pos n)).le
variable (h : Gains p n C)
include h
private lemma coeff_shear_le (z : P.Zn) :
    (Layout.point P) z / p.R n + Int.fract ((Layout.point P) z) ≤ p.B n^11 := by
  have hu : (Layout.point P) z ≤ C * nearL p n :=
    le_trans (P.gn.snk (0,z) _ (Slot.mid_box _)).2
      (half_le_self (mul_nonneg P.gn.band.c0.le P.gn.band.l0.le))
  refine le_trans (add_le_add ?_ (Int.fract_lt_one _).le) h.slope
  rw [div_le_iff₀ (p.R_pos n), mul_assoc, mul_comm _ (p.R n)]
  exact hu
lemma shear_le (z : P.Zn) (i j : Fin p.u) :
    ‖(Layout.shear P) m z i j‖ ≤ p.sh n := by
  calc
    _ ≤ _ := m.shear_le ((Layout.coeff_nonneg P) z) (Int.fract_nonneg _) i j
    _ ≤ (p.B n ^ 11)^i.val * p.B n :=
      mul_le_mul (pow_le_pow_left₀ (add_nonneg ((Layout.coeff_nonneg P) z) (Int.fract_nonneg _))
        ((Layout.coeff_shear_le P) h z) _) h.fact P.gn.band.c0.le
        (pow_nonneg (pow_nonneg (p.B_pos n).le _) _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_succ]
      exact pow_le_pow_right₀ (p.one_le_B n) (by omega)
lemma shear_error {y z q} (he : P.gn.Edge pal.bad y (0,z) q) (i : Fin p.u) :
    ‖((Layout.shear P) m z i ⬝ᵥ m.eval (P.coord y) - embed ((Layout.shifted P) z q i)) *
      (p.main n).arch‖ ≤ 1 := by
  let x := (Layout.point P) z / p.R n * P.coord y + Int.fract ((Layout.point P) z)
  let v := size q - ⌊(Layout.point P) z⌋
  have heq : x - v = (Layout.point P) z * exp (-(P.s.cell y).mid) - size q := by
    rw [← P.coord_eq]
    unfold x v Int.fract
    ring
  have hd : |x-v| ≤ C*nearL p n * (1/(p.X n)^6 + 1/(p.X n)^6) := by
    rw [heq]
    exact P.gn.hit_shear he.hit
  have hx : |x| ≤ p.B n^11 := by
    refine (abs_add_le ..).trans (le_trans ?_ ((Layout.coeff_shear_le P) h z))
    rw [abs_mul, abs_of_nonneg ((Layout.coeff_nonneg P) z), abs_of_nonneg (Int.fract_nonneg ((Layout.point P) z))]
    exact add_le_add (mul_le_of_le_one_right ((Layout.coeff_nonneg P) z) (P.coord_le y)) le_rfl
  have hv : |v| ≤ p.B n^11 + 1 :=
    le_trans (show |v| ≤ |x| + |x-v| by simpa using abs_sub_le 0 x v)
      (add_le_add hx (hd.trans P.gn.band.fine_small.le))
  have hem : embed ((Layout.shifted P) z q i) = (algebraMap ℝ (Arch p.E)) (v^i.val) := by
    unfold shifted v size
    rw [map_pow, map_pow, map_sub, map_sub, map_natCast, map_natCast, map_intCast, map_intCast]
  rw [shear, m.shear_eval, hem, ← map_sub]
  refine (norm_mul_le ..).trans (le_trans ?_ h.err)
  have := p.B_pos n
  have := p.X_pos n
  have := P.gn.band.c0
  rw [norm_algebraMap']
  refine mul_le_mul ((pow_err (hx.trans (le_add_of_nonneg_right zero_le_one)) hv hd i.val).trans ?_)
    (p.main_le n) (norm_nonneg _) (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left P.gn.band.upper P.gn.band.c0.le) (by positivity))
    (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) i.isLt.le)
    (by positivity) (by positivity)
lemma near_size (hc : c ≤ C) {y z q} (he : P.gn.Edge pal.bad y z q) :
    ‖embed (pal.val q) * (p.main n).arch / (p.lowGen n).arch‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Pi.div_apply, Pi.mul_apply, mul_div_assoc, norm_mul]
  have := embed_val (pal:=pal) j he.size_le hc P.gn.band.c0.le
  exact (mul_le_mul this (p.main_low n j) (norm_nonneg _) ((norm_nonneg _).trans this)).trans
    (h.size j)
theorem gains (hc : c ≤ C) (hb : p.u * C ≤ p.B n)
    (g : Bip (Fin p.N) (Fin p.r) P.Y P.Zn (p.nearErr n))
    (hf : g.f = P.gn.flow pal.bad) :
    Nonempty (Near (source P m hb) g) := by
  refine ⟨{
    spread := (Layout.spread P)
    row z := pal.row (P.nside.cell z).g
    parity := ?_
    near := ?_
    A := (Layout.shear P) m
    bound := (Layout.shear_le P) m h
    change := (Layout.changeBasis P)
    shear := ?_
  }⟩
  · intro z i
    obtain ⟨w,he⟩ := P.snk z
    rw [← he]
    exact pal.parity z.1 w i
  · intro y z he
    rw [hf] at he
    obtain ⟨q,hq⟩ := P.gn.edge_of_pos he
    exact ⟨pal.val q, (Layout.near_size P) h hc hq,
      pal.dot q hq.1 _ _ (hq.conj (pal.unram q hq.1))⟩
  · intro y z he
    rw [hf] at he
    obtain ⟨q,hq⟩ := P.gn.edge_of_pos he
    exact ⟨(Layout.shifted P) z q, (Layout.changeBasis_apply P) hq, (Layout.shear_error P) m h hq⟩
end Layout
end CurveBSD.BSD.P7.Graph
end
end
-- BSD.P7.Graph.Setup
section
open Filter
open CurveBSD.BSD.Speed
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open NumberField Arch Filter
variable {p : Plan} {c C : ℝ} {n : ℕ}
private lemma modulus (p : Plan) (hc : 0 < C) :
    ∀ᶠ n in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (C*p.X n)^2 →
      (m : p.W (p.M n)) ≠ 0 := by
  have hsl : 0 < p.slack := zero_lt_one.trans_le p.slack_ge
  have h : ∀ᶠ n in atTop, (p.slack * p.X n ^ (-p.K)) * (C*p.X n)^2 < 1 := by
    focus
      with_reducible_and_instances
        first | apply Rate.lt p.scale | apply Rate.le p.scale | apply Rate.tendsto_top p.scale
              | apply Rate.tendsto_zero p.scale | apply Rate.little p.scale | apply Rate.big p.scale
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only [p.K_ge]
          | right; push_cast; constructor <;> linarith only [p.K_ge]
          | skip
        | positivity
        | skip
  filter_upwards [h] with n hlt
  intro m hm hm' hzero
  have hd := p.wd_eq_zero.mp (show p.wd (p.M n) m = 0 by rw [map_natCast,hzero])
  obtain ⟨x,hx⟩ := (p.speed n).assoc.dvd.trans ((pow_dvd_pow _ (p.s_le_M n)).trans hd)
  have hx0 : x ≠ 0 := right_ne_zero_of_mul (by rw [← hx]; exact_mod_cast hm.ne')
  have he : embed x = (p.speed n).arch⁻¹ * embed (m : 𝓞 p.E) := by
    rw [hx,map_mul]
    ext j
    exact (inv_mul_cancel_left₀ ((p.speed n).arch_ne j) _).symm
  refine hlt.not_ge ((one_le_norm_embed hx0).trans ?_)
  rw [he,map_natCast]
  have hu : ‖(m : Arch p.E)‖ ≤ (m : ℝ) := by simp
  exact (norm_mul_le _ _).trans (mul_le_mul (p.speed_inv n)
    (hu.trans hm') (norm_nonneg _) ((norm_nonneg _).trans (p.speed_inv n)))
private def NoArch (p : Plan) (n : ℕ) (c C : ℝ) :=
  ∀ pal : Palette p n c, ∀ q, q ∉ pal.bad → size q ≤ C*p.X n → ∀ g : pal.F.G,
    IsConj (pal.F.res (ratPlace q).arithFrob) g → g^2 ≠ 1
private lemma noArch (p : Plan) (hc : 0 < C) : ∀ᶠ n in atTop, NoArch p n c C := by
  filter_upwards [modulus p hc] with n hm
  intro pal q hq hq' g he hg
  have hp : 1 < q.val^2 := one_lt_pow₀ q.prop.one_lt (by decide)
  refine hm (q.val^2-1) (Nat.sub_pos_of_lt hp) ?_ ?_
  · rw [Nat.cast_sub hp.le,Nat.cast_pow,Nat.cast_one]
    exact (sub_le_self _ zero_le_one).trans (pow_le_pow_left₀ (size_pos q).le hq' _)
  rw [Nat.cast_sub hp.le,Nat.cast_pow,Nat.cast_one, ← chi_eq pal hq he,
    ← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one, sub_self]
private structure Allowance (p : Plan) (n : ℕ) (c C W : ℝ) : Prop where
  log_le : Real.log (C*p.X n) ≤ W
  energy : ∀ pal : Palette p n c, ∀ y : TimeCell,
    y.F = pal.F → y.dur ∈ Set.Icc (1/(p.X n)^C) (1/(p.X n)^6) →
    y.openProfile.energy ≤ W * exp y.b * y.mass
private lemma allowance (p : Plan) (hc : 8 ≤ C) :
    ∃ k, 1 ≤ k ∧ ∀ n, Allowance p n c C (k*p.B n) := by
  obtain ⟨K,hK,h⟩ := TimeCell.energy_cutProfile_le
  obtain ⟨k,hk,hk₁,hk₂⟩ : ∃ k, 1 ≤ k ∧ log C + log p.q ≤ k ∧
      K * (c + log 3 + C * log p.q) ≤ k := by
    simp only [← max_le_iff]
    exact ⟨_,le_rfl⟩
  refine ⟨k,hk,fun n => ?_⟩
  have hc0 : 0 < C := by linarith only [hc]
  constructor
  · rw [log_mul hc0.ne' (p.X_pos n).ne']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk₁ (p.B_pos n).le)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (log_nonneg (by linarith only [hc]))
      (p.one_le_B n)) (Plan.log_le p n)
  · intro pal y hy hd
    have hx := p.X_pos n
    have hy1 : y.dur ≤ 1 :=
      hd.2.trans (div_le_self zero_le_one (one_le_pow₀ (p.one_le_X n)))
    have hy2 : 1 / y.dur ≤ p.X n ^ C := by
      rw [div_le_iff₀' y.dur_pos]
      exact (div_le_iff₀ (by positivity)).mp hd.1
    refine (h y hy1 .open).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) y.mass_pos.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk₂ (p.B_pos n).le)
    rw [mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    change y.F.logRootDisc + _ ≤ _
    rw [hy,add_assoc c,add_mul]
    refine add_le_add pal.disc ?_
    calc
      _ ≤ log (3 * p.X n ^ C) :=
        log_le_log (by have := y.dur_pos; positivity)
          (by linarith only [hy2,one_le_rpow (p.one_le_X n) hc0.le])
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity),log_rpow hx,add_mul,mul_assoc C]
        exact add_le_add (le_mul_of_one_le_right (log_nonneg (by norm_num)) (p.one_le_B n))
          (mul_le_mul_of_nonneg_left (Plan.log_le p n) hc0.le)
private lemma setup {I J Y Z : Type} [Fintype Y] [Fintype Z] {L W H δ : ℝ}
    (h : Allowance p n c C W) (ha : NoArch p n c C)
    (b : Budget (p.R n) L (p.X n) C W H δ) (hbad : c*p.B n ≤ √L)
    (pal : Palette p n c) {S : Sides pal.F I Y} {T : Sides pal.F J Z}
    (g : Geom S T (p.R n) L (p.X n) C) :
    Scene S T pal.bad (p.R n) L (p.X n) C W H δ where
  g := g
  b := b
  energy := h.energy pal
  card := pal.bad_card.trans hbad
  unram := pal.unram
  noArch q hq hq' := ha pal q hq
    (hq'.trans (mul_le_mul_of_nonneg_left b.upper b.c0.le))
private lemma count (p : Plan) (c : ℝ) :
    ∀ᶠ n in atTop, c*p.B n ≤ √(nearL p n) := by
  filter_upwards [p.B_tendsto.eventually (eventually_ge_atTop c)] with n hn
  calc
    _ ≤ p.B n ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hn (p.B_pos n).le
    _ ≤ _ := by
      apply le_sqrt_of_sq_le
      rw [← pow_mul]
      exact (pow_le_pow_right₀ (p.one_le_B n) (by decide : 2*2 ≤ 10)).trans
        (le_mul_of_one_le_left (pow_nonneg (p.B_pos n).le _) (p.R_ge n))
theorem scenes (p : Plan) (c : ℝ) (hc : 8 ≤ C) :
    ∃ k, 1 ≤ k ∧ ∀ᶠ n in atTop, ∀ pal : Palette p n c, ∀ P : Layout pal C,
      Scene P.s P.nside pal.bad (p.R n) (nearL p n) (p.X n) C (k*p.B n)
        (nearH p n) (p.nearErr n) ∧
      Scene P.s P.fside pal.bad (p.R n) (p.X n) (p.X n) C (k*p.B n)
        (farH p n) (p.farErr n) := by
  obtain ⟨k,hk,h⟩ := allowance (c:=c) p hc
  refine ⟨k,hk,?_⟩
  have hc0 : 0 < C := by linarith only [hc]
  filter_upwards [noArch (c:=c) p hc0, budgets p hc hk, count p c]
    with n ha hb hn
  intro pal P
  obtain ⟨bn,bf⟩ := hb (h n).log_le
  exact ⟨setup (h n) ha bn hn pal P.gn,
         setup (h n) ha bf (hn.trans (sqrt_le_sqrt bn.upper)) pal P.gf⟩
end CurveBSD.BSD.P7.Graph
end
end
-- BSD.P7.Graph.Allocation
section
open Filter
open CurveBSD.BSD.Speed
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open NumberField Arch Filter
variable {p : Plan} {c C : ℝ} {n : ℕ}
variable {pal : Palette p n c} (P : Layout pal C)
open scoped Classical
namespace Layout
abbrev Time : Type := Set.range (fun z => (P.fside.cell (0,z) : Slot))
def time (z : P.Zf) : (Layout.Time P) := ⟨_, z, rfl⟩
def Sends (y : Fin p.N × P.Y) (t : (Layout.Time P)) (q : Nat.Primes) : Prop :=
  ∃ z, (Layout.time P) z = t ∧ P.gf.Edge pal.bad y (0,z) q
def signal (t : (Layout.Time P)) (y : Fin p.N × P.Y) : 𝓞 p.E :=
  if h : ∃ q, (Layout.Sends P) y t q then pal.val h.choose else 0
variable {y : Fin p.N × P.Y} {t t' : (Layout.Time P)} {q q' : Nat.Primes}
lemma prime_unique (h : (Layout.Sends P) y t q) (h' : (Layout.Sends P) y t q') : q = q' := by
  obtain ⟨z,rfl,h⟩ := h
  obtain ⟨z',he,h'⟩ := h'
  refine P.gf.hit_unique h.hit ?_
  rw [show (P.fside.cell (0,z) : Slot) = P.fside.cell (0,z') from congrArg Subtype.val he.symm]
  exact h'.hit
lemma time_unique (h : (Layout.Sends P) y t q) (h' : (Layout.Sends P) y t' q) : t = t' := by
  obtain ⟨z,rfl,h⟩ := h
  obtain ⟨z',rfl,h'⟩ := h'
  apply Subtype.ext
  refine (P.tiled z z').resolve_right (fun hd => ?_)
  exact Set.disjoint_left.mp hd (h.hit _ (P.s.cell y).mid_box) (h'.hit _ (P.s.cell y).mid_box)
lemma signal_eq {z} (h : P.gf.Edge pal.bad y (0,z) q) :
    (Layout.signal P) ((Layout.time P) z) y = pal.val q := by
  have hs : (Layout.Sends P) y ((Layout.time P) z) q := ⟨z,rfl,h⟩
  have hex := Exists.intro q hs
  rw [signal, dite_eq_left hex, (Layout.prime_unique P) hex.choose_spec hs]
lemma sent_size (h : (Layout.Sends P) y t q) : size q ≤ C*p.X n := by
  obtain ⟨_,_,h⟩ := h
  exact h.size_le
lemma signal_le (hc : c ≤ C) (t y j) :
    ‖embed ((Layout.signal P) t y) j‖ ≤ C * (C*p.X n) ^ p.α j := by
  have := P.gf.band.c0
  have := p.X_pos n
  unfold signal
  split
  · rename_i h
    exact embed_val _ ((Layout.sent_size P) h.choose_spec) hc P.gf.band.c0.le
  · rw [map_zero, Pi.zero_apply, norm_zero]
    positivity
lemma few (y) :
    (Finset.univ.filter (fun t => ∃ q, (Layout.Sends P) y t q)).card ≤ (primes (C*p.X n)).card := by
  choose! f hf using fun t (h : t ∈ Finset.univ.filter (fun t => ∃ q, (Layout.Sends P) y t q)) =>
    (Finset.mem_filter.mp h).2
  refine Finset.card_le_card_of_injOn f (fun t ht =>
    mem_primes.mpr ((Layout.sent_size P) (hf t ht))) (fun t ht t' ht' he => ?_)
  exact (Layout.time_unique P) (hf t ht) (he.symm ▸ hf t' ht')
abbrev Phase := (Layout.Time P) × Fin (deg p.E)
def per (a : (Layout.Phase P)) (y : Fin p.N × P.Y) : 𝓞 p.E :=
  intBasis p.E a.2 * (Layout.signal P) a.1 y
def usable (z : P.Zf) (a : (Layout.Phase P)) : Prop :=
  ∃ row, ∀ y, 0 < P.gf.flow pal.bad y (0,z) →
    row ⬝ᵥ pal.col (P.s.cell y).g = p.wd _ ((Layout.per P) a y)
lemma usable_time (z i) : (Layout.usable P) z ((Layout.time P) z, i) := by
  refine ⟨p.wd (p.M n) (intBasis p.E i) • pal.row (P.fside.cell (0,z)).g, fun y he => ?_⟩
  obtain ⟨q,hq⟩ := P.gf.edge_of_pos he
  unfold per
  rw [smul_dotProduct, pal.dot q hq.1 _ _ (hq.conj (pal.unram q hq.1)), map_mul]
  simp only [(Layout.signal_eq P) hq, smul_eq_mul]
def direction (z : P.Zf) (x : Arch p.E) :=
  fun y => x * embed ((Layout.signal P) ((Layout.time P) z) y)
lemma direction_mem (z x) :
    (Layout.direction P) z x ∈ Submodule.span ℝ
      ((fun a y => embed ((Layout.per P) a y) / p.unit n) '' {a | (Layout.usable P) z a}) := by
  have he : (Layout.direction P) z x =
      ∑ i, coords p.E (x * p.unit n) i •
        (fun y => embed ((Layout.per P) ((Layout.time P) z,i) y) / p.unit n) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, per, map_mul, div_eq_mul_inv,
      ← smul_mul_assoc, ← Finset.sum_mul, expansion, direction]
    rw [mul_right_comm x, mul_assoc, show p.unit n * (p.unit n)⁻¹ = 1 from
      funext (fun j => mul_inv_cancel₀ (p.unit_ne n j)), mul_one]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, (Layout.usable_time P) z i, rfl⟩))
private lemma sum_per (y) :
    (∑ a, ‖embed ((Layout.per P) a y) / p.unit n‖) ≤
      (∑ i, ‖embed (intBasis p.E i)‖) * ∑ t, ‖embed ((Layout.signal P) t y) / p.unit n‖ := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum (fun t _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [per, map_mul, mul_div_assoc]
  exact norm_mul_le ..
lemma period_bound (p : Plan) (hc : c ≤ C) (hC : 0 < C) :
    ∀ᶠ n in atTop, ∀ pal : Palette p n c, ∀ P : Layout pal C, ∀ y,
      ∑ a, ‖embed ((Layout.per P) a y) / p.unit n‖ ≤ 1 := by
  have h : ∀ᶠ n in atTop, ∀ j, C * (C*p.X n) ^ p.α j *
      (p.slack * p.X n ^ (1-p.K)) ≤ 1/p.X n ^ 2 := by
    have := zero_lt_one.trans_le p.slack_ge
    refine eventually_all.mpr (fun j => ?_)
    focus
      with_reducible_and_instances
        first | apply Rate.lt p.scale | apply Rate.le p.scale | apply Rate.tendsto_top p.scale
              | apply Rate.tendsto_zero p.scale | apply Rate.little p.scale | apply Rate.big p.scale
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only [p.K_bound j]
          | right; push_cast; constructor <;> linarith only [p.K_bound j]
          | skip
        | positivity
        | skip
  let G := ∑ i, ‖embed (intBasis p.E i)‖
  have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have h' : ∀ᶠ n in atTop, (G+1) * (C*p.X n * (1/p.X n ^ 2)) ≤ 1 := by
    focus
      with_reducible_and_instances
        first | apply Rate.lt p.scale | apply Rate.le p.scale | apply Rate.tendsto_top p.scale
              | apply Rate.tendsto_zero p.scale | apply Rate.little p.scale | apply Rate.big p.scale
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only []
          | right; push_cast; constructor <;> linarith only []
          | skip
        | positivity
        | skip
  filter_upwards [h,h'] with n h h'
  intro pal P y
  have hx := p.X_pos n
  have he : 0 ≤ 1/p.X n ^ 2 := by positivity
  refine ((Layout.sum_per P) y).trans (le_trans ?_ h')
  refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  have hf := (Nat.cast_le (α:=ℝ)).mpr ((Layout.few P) y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf.trans (card_primes (by positivity))) he)
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum (fun t _ => ?_)
  split
  · rw [pi_norm_le_iff_of_nonneg he]
    intro j
    rw [div_eq_mul_inv, Pi.mul_apply, norm_mul]
    exact (mul_le_mul ((Layout.signal_le P) hc t y j)
      ((norm_le_pi_norm _ _).trans (p.unit_inv n)) (norm_nonneg _) (by positivity)).trans (h j)
  · rename_i hn
    rw [signal, dite_eq_right hn, map_zero, div_eq_mul_inv, zero_mul, norm_zero]
end Layout
structure Responses (P : Layout pal C) where
  m : Jet p C
  a : Fin p.u → P.Zf → PlaceField p.star
  reaches : ∀ i, 0 < p.e n i → ∀ y,
    ‖(∑ z, P.gf.flow pal.bad y (0,z) • (embed ((Layout.signal P) ((Layout.time P) z) y) p.star * a i z)) -
      m.eval (P.coord y) i p.star‖ ≤ C / ((p.q : ℝ)^p.b n)^2
def overhead (p : Plan) (C : ℝ) := p.slack * C * C ^ p.α p.star
lemma overhead_pos (p : Plan) (hc : 0 < C) : 0 < overhead p C := by
  have := zero_lt_one.trans_le p.slack_ge
  unfold overhead
  positivity
variable {P}
namespace Responses
variable (d : Responses P)
def ratio (p : Plan) (n : ℕ) (i) :=
  (p.main n).arch / (p.rowGen n i).arch
def ω (i z) :=
  (Layout.direction P) z (Pi.single p.star
    (if 0 < p.e n i then d.a i z * ratio p n i p.star else 0))
lemma ω_off (i z y) {j} (hj : j ≠ p.star) : d.ω i z y j = 0 := by
  rw [ω, Layout.direction, Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul]
lemma ω_star {i} (hi : 0 < p.e n i) (z y) :
    d.ω i z y p.star =
      (embed ((Layout.signal P) ((Layout.time P) z) y) p.star * d.a i z) * ratio p n i p.star := by
  rw [ω, Layout.direction, Pi.mul_apply, Pi.single_eq_same, ite_eq_left hi,
    mul_comm, ← mul_assoc]
def Affordable : Prop := ∀ i, 0 < p.e n i → ∀ z,
  overhead p C * (p.X n ^ p.α p.star) * p.fee n i * ‖d.a i z‖ ≤ p.vel n
lemma ω_le (hc : c ≤ C) (h : d.Affordable) (i z y) : ‖d.ω i z y‖ ≤ p.vel n := by
  have hv := (p.vel_pos n).le
  rw [pi_norm_le_iff_of_nonneg hv]
  intro j
  by_cases hj : j = p.star
  · subst j
    by_cases hi : 0 < p.e n i
    · rw [d.ω_star hi, norm_mul, norm_mul]
      have hC := P.gf.band.c0
      have hx := p.X_pos n
      refine (mul_le_mul
        (mul_le_mul_of_nonneg_right ((Layout.signal_le P) hc _ _ _) (norm_nonneg _))
        ((norm_le_pi_norm (ratio p n i) p.star).trans (p.main_row n i))
        (norm_nonneg _) (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (h i hi z)
      rw [mul_rpow hC.le hx.le, overhead]
      ring
    rwa [ω, Layout.direction, Pi.mul_apply, Pi.single_eq_same, ite_eq_right hi, zero_mul, norm_zero]
  rwa [d.ω_off _ _ _ hj, norm_zero]
def shortfall (i y) :=
  (∑ z, P.gf.flow pal.bad y (0,z) • d.ω i z y) -
    d.m.eval (P.coord y) i * (ratio p n i)
lemma kick_star {i} (hi : 0 < p.e n i) (y) :
    ‖d.shortfall i y p.star‖ ≤ (C*p.slack) / (p.q : ℝ) ^ p.b n := by
  simp only [shortfall, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply,
    Pi.smul_apply, d.ω_star hi, ← smul_mul_assoc _ _ (ratio p n i p.star),
    ← Finset.sum_mul, ← sub_mul, norm_mul]
  have hq := pow_pos (zero_lt_one.trans p.one_lt_real) (p.b n)
  have hs := zero_le_one.trans p.slack_ge
  have := P.gf.band.c0
  refine (mul_le_mul (d.reaches i hi y)
    ((norm_le_pi_norm _ _).trans ((p.main_row n i).trans
      (mul_le_mul_of_nonneg_left (p.fee_le n i) hs))) (norm_nonneg _) (by positivity)).trans ?_
  apply le_of_eq
  field_simp
lemma kick {i} (hi : 0 < p.e n i) (y) :
    ‖d.shortfall i y‖ ≤ p.u * C * p.slack := by
  have := P.gf.band.c0
  have hs := zero_le_one.trans p.slack_ge
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  by_cases hj : j = p.star
  · subst j
    refine (d.kick_star hi y).trans ((div_le_self (by positivity)
      (one_le_pow₀ p.one_lt_real.le)).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.u_pos)) hs))
  simp only [shortfall, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply,
    Pi.smul_apply, d.ω_off _ _ _ hj, smul_zero, Finset.sum_const_zero, zero_sub, norm_neg, norm_mul]
  exact mul_le_mul ((norm_le_pi_norm _ _).trans (d.m.eval_le (P.coord_le y) i))
    (p.main_row_off n i hj) (norm_nonneg _) (by positivity)
end Responses
theorem allocation (p : Plan) (hc : c ≤ C) (hC : 8 ≤ C) :
    ∀ᶠ n in atTop, ∀ pal : Palette p n c, ∀ P : Layout pal C, ∀ d : Responses P,
      ∃ i, 0 < p.e n i ∧ ∃ z, p.vel n <
        overhead p C * (p.X n ^ p.α p.star) * p.fee n i * ‖d.a i z‖ := by
  have hpos : 0 < C := by linarith only [hC]
  obtain ⟨A,_,hn⟩ := noGraph
  obtain ⟨k,hk,h⟩ := scenes p c hC
  filter_upwards [hn p, h, Gains.eventually p hpos, Layout.period_bound p hc hpos,
    p.B_tendsto.eventually (eventually_ge_atTop A),
    p.B_tendsto.eventually (eventually_ge_atTop (p.u * C * p.slack))]
    with n hno hs hg hp ha hb
  intro pal P d
  by_contra! hd
  have ha' := ha.trans (le_mul_of_one_le_left (p.B_pos n).le hk)
  have hb' := (le_mul_of_one_le_right (by positivity) p.slack_ge).trans hb
  obtain ⟨sn,sf⟩ := hs pal P
  obtain ⟨gn⟩ := (Layout.gains P) d.m hg hc hb' (Scene.bip sn) rfl
  refine hno gn ?_ (Scene.data sn ha') (Scene.data sf ha') (copies p n) rfl rfl
  refine {
    Phase := (Layout.Phase P)
    per := (Layout.per P)
    per_le := hp pal P
    ω := d.ω
    span := ?_
    ω_le := d.ω_le hc hd
    kick := ?_
  }
  · intro i z
    exact (Layout.direction_mem P) z _
  · intro i hi y
    rw [mul_div_assoc]
    exact (d.kick hi y).trans hb
end CurveBSD.BSD.P7.Graph
end
end

end DeltaShadowAngles
