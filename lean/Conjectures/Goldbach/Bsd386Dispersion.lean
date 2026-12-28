import Mathlib
import Conjectures.Goldbach.Bsd386Dispersion.Wire
import Conjectures.Goldbach.Bsd386Dispersion.Volume107
import Conjectures.Goldbach.Bsd386Dispersion.Volume097
import Conjectures.Goldbach.Bsd386Dispersion.Volume101
import Conjectures.Goldbach.Bsd386Dispersion.Volume028
import Conjectures.Goldbach.Bsd386Dispersion.Volume045
import Conjectures.Goldbach.Bsd386Dispersion.Volume017
import Conjectures.Goldbach.Bsd386Dispersion.Volume030
import Conjectures.Goldbach.Bsd386Dispersion.Volume047
import Conjectures.Goldbach.Bsd386Dispersion.Volume088
import Conjectures.Goldbach.Bsd386Dispersion.Volume024
import Conjectures.Goldbach.Bsd386Dispersion.Volume038
import Conjectures.Goldbach.Bsd386Dispersion.Volume065
import Conjectures.Goldbach.Bsd386Dispersion.Volume033
import Conjectures.Goldbach.Bsd386Dispersion.Volume034
import Conjectures.Goldbach.Bsd386Dispersion.Volume003
import Conjectures.Goldbach.Bsd386Dispersion.Volume048
import Conjectures.Goldbach.Bsd386Dispersion.Volume010
import Conjectures.Goldbach.Bsd386Dispersion.Volume019
import Conjectures.Goldbach.Bsd386Dispersion.Volume122
import Conjectures.Goldbach.Bsd386Dispersion.Volume119
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/

noncomputable section
/- Adapted from BSD/P7/Graph/Shear 7–13, 36–118, 157–301,
OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
See licence in Bsd386Dispersion.lean. The near graph uses the preceding bounds,
the real algebra map is explicit, the local coefficient bound has a distinct name,
and the unused limit is omitted. -/
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open NumberField Arch Filter

variable {p : Plan} {c C : ℝ} {n : ℕ}

variable {pal : Palette p n c} (P : Layout pal C)
variable (m : Jet p C)

/-- Source data for both graphs. -/
def source (hb : p.u * C ≤ p.B n) : Source p n P.Y where
  col y := pal.col (P.s.cell y).g
  pick y := pal.pick (P.s.cell y).g
  pick_dot _ := pal.pick_dot _
  wt y := m.eval (P.coord y)
  wt_le y i := (m.eval_le (P.coord_le y) i).trans hb

section Affine

variable {k : ℕ} {R : Type} [CommRing R]

/-- Matrix substituting an affine function on the vector of powers. -/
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

/-- Numerical gains available on the near graph. -/
structure Gains (p : Plan) (n : ℕ) (C : ℝ) : Prop where
  fact : C ≤ p.B n
  slope : C*p.B n^10 + 1 ≤ p.B n^11
  err : C*p.X n * (1/p.X n^6 + 1/p.X n^6) * (p.B n^11+1+1)^p.u *
    (p.slack * p.X n) ≤ 1
  size : ∀ j, C * (C * nearL p n)^(p.α j) * (p.slack * p.X n ^ (-p.κ j)) ≤ 1
namespace Layout

def tag (y : Fin p.N × P.Y) := (y.1, (P.src y).choose)

lemma tag_color (y) : pal.src.color (P.tag y).1 (P.tag y).2 = (P.s.cell y).g :=
  (P.src y).choose_spec

def spread : Spread (p:=p) (n:=n) (fun y => pal.col (P.s.cell y).g) where
  aug y := pal.spread.aug (P.tag y)
  D := pal.spread.D
  D_surj := pal.spread.D_surj
  k y := pal.spread.k (P.tag y)
  D_aug y := by
    rw [← P.tag_color y]
    exact pal.spread.D_aug _
  parity y := pal.spread.parity (P.tag y)

def point (z : P.Zn) := exp (P.nside.cell (0,z)).mid

def shear (z) := m.shear (P.point z / p.R n) (Int.fract (P.point z))

def invχ (g : pal.F.G) := p.red (p.b_le_M n) ((pal.chi g)⁻¹ : (p.W (p.M n))ˣ)

def changeBasis (z : P.Zn) :=
  let u := invχ (pal:=pal) (P.nside.cell (0,z)).g
  (affine p.u u (u * ⌊P.point z⌋)).mulVecLin

def shifted (z : P.Zn) (q : Nat.Primes) (i : Fin p.u) : 𝓞 p.E :=
  (q.val - ⌊P.point z⌋)^i.val

lemma changeBasis_apply {y z q}
    (he : P.gn.Edge pal.bad y (0,z) q) :
    P.changeBasis z (p.wd _ ∘ P.shifted z q) = P.spread.aug y := by
  funext i
  change _ = pal.spread.aug (P.tag y) i
  rw [pal.aug, P.tag_color]
  dsimp only [changeBasis, Function.comp_def, shifted]
  simp only [map_pow, map_sub, map_natCast, map_intCast]
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, affine_eval, ← mul_add, sub_add_cancel]
  rw [invχ, ← map_natCast (p.red (p.b_le_M n)), ← map_mul,
    ← chi_eq pal he.1 (he.conj (pal.unram q he.1)), map_mul pal.chi, map_inv,
    ← Units.val_mul, mul_left_comm, inv_mul_cancel, mul_one]

private lemma coeff_nonneg (z) : 0 ≤ P.point z / p.R n :=
  (div_pos (exp_pos _) (p.R_pos n)).le

variable (h : Gains p n C)
include h

private lemma nearShear_coeff_le (z : P.Zn) :
    P.point z / p.R n + Int.fract (P.point z) ≤ p.B n^11 := by
  have hu : P.point z ≤ C * nearL p n :=
    le_trans (P.gn.snk (0,z) _ (Slot.mid_box _)).2
      (half_le_self (mul_nonneg P.gn.band.c0.le P.gn.band.l0.le))
  refine le_trans (add_le_add ?_ (Int.fract_lt_one _).le) h.slope
  rw [div_le_iff₀ (p.R_pos n), mul_assoc, mul_comm _ (p.R n)]
  exact hu

lemma shear_le (z : P.Zn) (i j : Fin p.u) :
    ‖P.shear m z i j‖ ≤ p.sh n := by
  calc
    _ ≤ _ := m.shear_le (P.coeff_nonneg z) (Int.fract_nonneg _) i j
    _ ≤ (p.B n ^ 11)^i.val * p.B n :=
      mul_le_mul (pow_le_pow_left₀ (add_nonneg (P.coeff_nonneg z) (Int.fract_nonneg _))
        (P.nearShear_coeff_le h z) _) h.fact P.gn.band.c0.le
        (pow_nonneg (pow_nonneg (p.B_pos n).le _) _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_succ]
      exact pow_le_pow_right₀ (p.one_le_B n) (by omega)

lemma shear_error {y z q} (he : P.gn.Edge pal.bad y (0,z) q) (i : Fin p.u) :
    ‖(P.shear m z i ⬝ᵥ m.eval (P.coord y) - embed (P.shifted z q i)) *
      (p.main n).arch‖ ≤ 1 := by
  let x := P.point z / p.R n * P.coord y + Int.fract (P.point z)
  let v := size q - ⌊P.point z⌋
  have heq : x - v = P.point z * exp (-(P.s.cell y).mid) - size q := by
    rw [← P.coord_eq]
    unfold x v Int.fract
    ring
  have hd : |x-v| ≤ C*nearL p n * (1/(p.X n)^6 + 1/(p.X n)^6) := by
    rw [heq]
    exact P.gn.hit_shear he.hit
  have hx : |x| ≤ p.B n^11 := by
    refine (abs_add_le ..).trans (le_trans ?_ (P.nearShear_coeff_le h z))
    rw [abs_mul, abs_of_nonneg (P.coeff_nonneg z), abs_of_nonneg (Int.fract_nonneg (P.point z))]
    exact add_le_add (mul_le_of_le_one_right (P.coeff_nonneg z) (P.coord_le y)) le_rfl
  have hv : |v| ≤ p.B n^11 + 1 :=
    le_trans (show |v| ≤ |x| + |x-v| by simpa using abs_sub_le 0 x v)
      (add_le_add hx (hd.trans P.gn.band.fine_small.le))
  have hem : embed (P.shifted z q i) = (algebraMap ℝ (Arch p.E)) (v^i.val) := by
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

/-- Preparation for the near energy gap. -/
theorem gains (hc : c ≤ C) (hb : p.u * C ≤ p.B n)
    (g : Bip (Fin p.N) (Fin p.r) P.Y P.Zn (p.nearErr n))
    (hf : g.f = P.gn.flow pal.bad) :
    Nonempty (Near (source P m hb) g) := by
  refine ⟨{
    spread := P.spread
    row z := pal.row (P.nside.cell z).g
    parity := ?_
    near := ?_
    A := P.shear m
    bound := P.shear_le m h
    change := P.changeBasis
    shear := ?_
  }⟩
  · intro z i
    obtain ⟨w,he⟩ := P.snk z
    rw [← he]
    exact pal.parity z.1 w i
  · intro y z he
    rw [hf] at he
    obtain ⟨q,hq⟩ := P.gn.edge_of_pos he
    exact ⟨pal.val q, P.near_size h hc hq,
      pal.dot q hq.1 _ _ (hq.conj (pal.unram q hq.1))⟩
  · intro y z he
    rw [hf] at he
    obtain ⟨q,hq⟩ := P.gn.edge_of_pos he
    exact ⟨P.shifted z q, P.changeBasis_apply hq, P.shear_error m h hq⟩

end Layout
end CurveBSD.BSD.P7.Graph
end

section
/- BXFrobCurve with local scopes grouped. -/
noncomputable section
namespace BX.Frob
open Finset
open scoped ComplexConjugate

/- The affine point count and Frobenius trace use the declarations from
   Conjectures.Goldbach.Bsd386Hasse. -/

def curve (p : ℕ) : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 1⟩

theorem equation_iff (p x y : ℕ) :
    (curve p).toAffine.Equation (x : ZMod p) (y : ZMod p) ↔
      (y^2+x) % p = (x^3+1) % p := by
  refine Iff.trans ?_ (ZMod.natCast_eq_natCast_iff (y^2+x) (x^3+1) p)
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [curve, WeierstrassCurve.toAffine, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    zero_mul, add_zero, neg_one_mul]
  rw [show (x : ZMod p)^3 + -(x : ZMod p) + 1 = (x : ZMod p)^3 + 1 - x by ring,
    eq_sub_iff_add_eq]

theorem A_eq_affine (p : ℕ) [NeZero p] :
    A p = (p : ℤ) - (Nat.card {q : ZMod p × ZMod p //
      (curve p).toAffine.Equation q.1 q.2} : ℤ) := by
  classical
  unfold A
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  apply congrArg (fun n : ℕ => (p : ℤ) - (n : ℤ))
  refine Finset.card_bij'
    (fun v hv => ⟨((v.1 : ZMod p), (v.2 : ZMod p)),
      (equation_iff p v.1 v.2).mpr (mem_filter.mp hv).2⟩)
    (fun q _ => (q.val.1.val, q.val.2.val)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro q _
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      mem_range.mpr (ZMod.val_lt _)⟩, (equation_iff p _ _).mp ?_⟩
    simpa only [ZMod.natCast_zmod_val] using q.property
  · intro v hv
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hv).1
    exact Prod.ext (ZMod.val_natCast_of_lt (mem_range.mp hx))
      (ZMod.val_natCast_of_lt (mem_range.mp hy))
  · intro q _
    exact Subtype.ext (Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _))

theorem curve_delta (p : ℕ) : (curve p).Δ = -((16 : ZMod p) * 23) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem curve_elliptic {p : ℕ} (hp : p.Prime) (h23 : 23 < p) :
    (curve p).IsElliptic := by
  letI : Fact p.Prime := ⟨hp⟩
  have nz {n : ℕ} (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
    intro e
    have he := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at he
    exact hn.ne' he
  constructor
  rw [curve_delta, isUnit_iff_ne_zero, neg_ne_zero]
  exact mul_ne_zero (by simpa using nz (n:=16) (by decide) (by omega))
    (by simpa using nz (n:=23) (by decide) h23)

theorem A_eq_points {p : ℕ} (hp : p.Prime) (h23 : 23 < p) :
    A p = (p : ℤ) + 1 - (Nat.card (curve p).toAffine.Point : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := curve_elliptic hp h23
  rw [A_eq_affine, (curve p).toAffine.natCard_point_eq_natCard_affineSolutions_add_one]
  push_cast
  ring

theorem A_eq_frobeniusTrace (p : ℕ) [hp : Fact p.Prime] (h23 : 23 < p) :
    A p = (curve p).toAffine.frobeniusTrace := by
  rw [A_eq_points hp.out h23, WeierstrassCurve.Affine.frobeniusTrace_eq,
    Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]

end BX.Frob
end
end

section
/- BXModel with local scopes grouped. -/
noncomputable section
namespace BX.Frob

def equation : WeierstrassCurve ℤ := ⟨0,0,0,-1,1⟩
def rational : WeierstrassCurve ℚ := equation.map (algebraMap ℤ ℚ)

lemma equation_mod (p : ℕ) : equation.map (algebraMap ℤ (ZMod p)) = curve p := by
  simp [equation,curve,WeierstrassCurve.map]

lemma rational_values : rational.Δ = -368 ∧ rational.c₄ = 48 := by
  norm_num [rational,equation,WeierstrassCurve.map,WeierstrassCurve.Δ,
    WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

instance rational_nonsingular : rational.IsElliptic := by
  constructor
  rw [rational_values.1,isUnit_iff_ne_zero]
  norm_num

theorem j_value : rational.j = -6912/23 := by
  rw [WeierstrassCurve.j_eq,rational_values.1,rational_values.2]
  norm_num

theorem j_nonintegral : ¬ IsIntegral ℤ rational.j := by
  intro h
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [j_value] at hn
  have hq : (n:ℚ) = -6912/23 := by simpa using hn
  have hm : (n:ℚ)*23 = -6912 := (eq_div_iff (by norm_num : (23:ℚ) ≠ 0)).mp hq
  have hi : n*23 = -6912 := by exact_mod_cast hm
  omega

theorem reduced_trace {p : ℕ} [Fact p.Prime] (h23 : 23 < p) :
    A p = (equation.map (algebraMap ℤ (ZMod p))).toAffine.frobeniusTrace := by
  rw [equation_mod]
  exact A_eq_frobeniusTrace p h23

end BX.Frob
end
end

section
/- BXRealCurve with local scopes grouped. -/
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
noncomputable section
namespace BX.Frob

variable (p : ℕ) [Fact p.Prime]

lemma local_equation :
    (equation.baseChange ℤ_[p]).baseChange ℚ_[p] = rational.baseChange ℚ_[p] := by
  unfold rational WeierstrassCurve.baseChange
  rw [map_map, map_map]
  exact congrArg equation.map (Subsingleton.elim _ _)

private lemma delta_small : ¬(p : ℤ_[p]) ^ 12 ∣ (368 : ℤ_[p]) := by
  intro h
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_ofNat] at h
  have he : ((368 : ℕ) : ZMod (p ^ 12)) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at he
  have hu := Nat.le_of_dvd (by decide : 0 < 368) he
  have hl := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 12
  omega

private lemma scale_integral (c : VariableChange ℚ_[p])
    [h : (c • rational.baseChange ℚ_[p]).IsIntegral ℤ_[p]] :
    ∃ a : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] a = (c.u : ℚ_[p])⁻¹ := by
  by_cases ha : ‖(c.u : ℚ_[p])⁻¹‖ ≤ 1
  · exact ⟨⟨_, ha⟩, rfl⟩
  rw [norm_inv, not_le, one_lt_inv₀ (norm_pos_iff.mpr c.u.ne_zero)] at ha
  let u : ℤ_[p] := ⟨_, ha.le⟩
  have hp : (p : ℤ_[p]) ∣ u := (PadicInt.norm_lt_one_iff_dvd u).mp ha
  obtain ⟨b,hb⟩ := Δ_integral_of_isIntegral ℤ_[p] (c • rational.baseChange ℚ_[p])
  have he : -(368 : ℤ_[p]) = u ^ 12 * b := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_neg, map_ofNat, map_mul, map_pow, hb, variableChange_Δ, ← mul_assoc]
    have hu : algebraMap ℤ_[p] ℚ_[p] u = (c.u : ℚ_[p]) := rfl
    rw [hu, ← mul_pow, Units.mul_inv, one_pow, one_mul, WeierstrassCurve.baseChange,
      map_Δ, rational_values.1, map_neg, map_ofNat]
  exfalso
  apply delta_small p
  rw [← dvd_neg, he]
  exact (pow_dvd_pow_of_dvd hp 12).mul_right b

/-- An integral change of model that improves the discriminant would force
the twelfth power of the residue characteristic to divide 368. -/
theorem local_minimal : (rational.baseChange ℚ_[p]).IsMinimal ℤ_[p] := by
  have h : (rational.baseChange ℚ_[p]).IsIntegral ℤ_[p] :=
    ⟨equation.baseChange ℤ_[p], (local_equation p).symm⟩
  rw [isMinimal_iff, MaximalFor]
  simp only [one_smul]
  refine ⟨h, fun c hc _ => ?_⟩
  obtain ⟨a, ha⟩ := scale_integral p c
  change (valuation_Δ_aux ℤ_[p] (c • rational.baseChange ℚ_[p])).val ≤
    (valuation_Δ_aux ℤ_[p] (rational.baseChange ℚ_[p])).val
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, ← ha]
  exact mul_le_of_le_one_left' (pow_le_one₀ (by exact bot_le) (valuation_le_one _ a))

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.prop⟩

theorem minimal_all : ∀ q : Nat.Primes, (rational.baseChange ℚ_[q]).IsMinimal ℤ_[q] :=
  fun q => local_minimal q.val

theorem reduction_mod [h : (rational.baseChange ℚ_[p]).IsMinimal ℤ_[p]] :
    ((rational.baseChange ℚ_[p]).reduction ℤ_[p]).map
      (PadicInt.residueField (p := p)).toRingHom = curve p := by
  have he : integralModel ℤ_[p] (rational.baseChange ℚ_[p]) = equation.baseChange ℤ_[p] := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
    exact (baseChange_integralModel_eq ℤ_[p] _).trans (local_equation p).symm
  rw [WeierstrassCurve.reduction, he, ← equation_mod]
  unfold WeierstrassCurve.baseChange
  rw [map_map, map_map]
  exact congrArg equation.map (Subsingleton.elim _ _)

theorem good_reduction (hp : 23 < p) :
    (rational.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] := by
  have h := local_minimal p
  rw [hasGoodReduction_iff_isElliptic_reduction]
  have hc := (curve_elliptic (Fact.out : p.Prime) hp).isUnit.ne_zero
  rw [← reduction_mod p, map_Δ] at hc
  exact ⟨isUnit_iff_ne_zero.mpr fun hh => hc (by rw [hh, map_zero])⟩

end BX.Frob
end
end

section
/- BXFiveBaseChange with local scopes grouped. -/
open WeierstrassCurve

namespace BX.Frob

variable (p : ℕ) [Fact p.Prime]

theorem local_elliptic (hp : 23 < p) :
    (equation.baseChange ℤ_[p]).IsElliptic := by
  have he : ((equation.baseChange ℤ_[p]).map (IsLocalRing.residue ℤ_[p])).map
      (PadicInt.residueField (p := p)).toRingHom = curve p := by
    rw [← equation_mod p, WeierstrassCurve.baseChange, map_map, map_map]
    exact congrArg equation.map (Subsingleton.elim _ _)
  have hΔ := (curve_elliptic (Fact.out : p.Prime) hp).isUnit.ne_zero
  rw [← he, map_Δ, map_Δ] at hΔ
  refine ⟨(IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  intro h
  exact hΔ (by rw [h, map_zero])

theorem local_generic :
    (equation.baseChange ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) =
      rational.map (algebraMap ℚ ℚ_[p]) :=
  local_equation p

end BX.Frob
end

section
/- BXFiveDet with local scopes grouped. -/
namespace BX.Five

open Module
open scoped TensorProduct

noncomputable section

section Alternating

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def wedge (b : V →ₗ[K] V →ₗ[K] K) (hb : ∀ x, b x x = 0) :
    AlternatingMap K V K (Fin 2) where
  toFun x := b (x 0) (x 1)
  map_update_add' := by
    intro _ x i a d
    fin_cases i <;> simp
  map_update_smul' := by
    intro _ x i c a
    fin_cases i <;> simp
  map_eq_zero_of_eq' := by
    intro x i j h hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change x 0 = x 1 at h
      rw [h, hb]
    · change x 1 = x 0 at h
      rw [h, hb]
    · exact (hij rfl).elim

/-- A nonzero alternating bilinear form in two variables detects the determinant. -/
theorem det_of_alternating (e : Basis (Fin 2) K V) (b : V →ₗ[K] V →ₗ[K] K)
    (hn : b ≠ 0) (hb : ∀ x, b x x = 0)
    (f : End K V) (c : K) (hf : ∀ x y, b (f x) (f y) = c * b x y) :
    LinearMap.det f = c := by
  let ω := wedge b hb
  have hn' : ω e ≠ 0 := by
    rw [AlternatingMap.map_basis_ne_zero_iff]
    intro hz
    apply hn
    ext x y
    exact DFunLike.congr_fun hz ![x,y]
  apply mul_right_cancel₀ hn'
  calc
    _ = ω e * e.det (f ∘ e) := by rw [e.det_comp, e.det_self, mul_one, mul_comm]
    _ = ω (f ∘ e) := (DFunLike.congr_fun (ω.eq_smul_basis_det e) _).symm
    _ = c * ω e := hf _ _

/-- Specialization for a perfect pairing and a basis with any two labels. -/
theorem det_of_symplectic {ι : Type*} [Fintype ι] (h2 : Fintype.card ι = 2)
    (e : Basis ι K V) (b : V ≃ₗ[K] (V →ₗ[K] K)) (hb : ∀ x, b x x = 0)
    (f : End K V) (c : K) (hf : ∀ x y, b (f x) (f y) = c * b x y) :
    LinearMap.det f = c := by
  let e' := e.reindex (Fintype.equivFinOfCardEq h2)
  refine det_of_alternating e' b.toLinearMap ?_ hb f c hf
  intro h
  apply e'.ne_zero 0
  apply b.injective
  rw [map_zero b]
  exact LinearMap.congr_fun h (e' 0)

end Alternating

section Matrix

variable {ι R T G : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [AddCommGroup T] [Module R T] [Monoid G]

def actMatrix (e : Basis ι R T) (A : G →* End R T) : G →* Matrix ι ι R :=
  (LinearMap.toMatrixAlgEquiv e).toAlgHom.toRingHom.toMonoidHom.comp A

theorem continuous_actMatrix [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace T] [IsModuleTopology R T] [TopologicalSpace G]
    (e : Basis ι R T) (A : G →* End R T)
    (hc : Continuous fun x : G × T => A x.1 x.2) : Continuous (actMatrix e A) := by
  apply continuous_matrix
  intro i j
  change Continuous fun g => LinearMap.toMatrix e e (A g) i j
  simp_rw [LinearMap.toMatrix_apply]
  exact (IsModuleTopology.continuous_of_linearMap (e.coord i)).comp
    (hc.comp (continuous_id.prodMk (continuous_const (y := e j))))

variable {K : Type*} [Field K] [Algebra R K] [Algebra K ℂ]

theorem matrix_data (h2 : Fintype.card ι = 2) (e : Basis ι R T) (A : G →* End R T)
    (χ : G → K)
    (hω : ∃ b : (K ⊗[R] T) ≃ₗ[K] ((K ⊗[R] T) →ₗ[K] K), (∀ x, b x x = 0) ∧
      ∀ g x y, b ((A g).baseChange K x) ((A g).baseChange K y) = χ g * b x y)
    (g : G) :
    LinearMap.trace ℂ _ (((A g).baseChange K).baseChange ℂ) =
        ((algebraMap K ℂ).comp (algebraMap R K)) (actMatrix e A g).trace ∧
      ((algebraMap K ℂ).comp (algebraMap R K)) (actMatrix e A g).det =
        algebraMap K ℂ (χ g) := by
  let : Module.Free R T := Module.Free.of_basis e
  let : Module.Finite R T := Module.Finite.of_basis e
  constructor
  · rw [LinearMap.trace_baseChange, LinearMap.trace_baseChange,
        LinearMap.trace_eq_matrix_trace R e]
    rfl
  · obtain ⟨b, hb, hg⟩ := hω
    change algebraMap K ℂ (algebraMap R K (LinearMap.toMatrix e e (A g)).det) = _
    rw [LinearMap.det_toMatrix, ← LinearMap.det_baseChange]
    exact congrArg (algebraMap K ℂ)
      (det_of_symplectic h2 (e.baseChange K) b hb _ _ (hg g))

end Matrix
end

end BX.Five
end

section
/- BXOAITagFeesShear with local scopes grouped. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Graph

namespace BX.Tag.Probe.Batch.Fees
variable {p : Plan} {n : ℕ} {c D W K A : ℝ} {w : Fin p.u → ℝ}
  (h : Fees p n c D W K A w)
include h

theorem gains : Gains p n D := ⟨h.fact, h.slope, h.err, h.size⟩

theorem near_data {pal : Palette p n c} (P : Layout pal D) (m : Jet p D)
    (g : Bip (Fin p.N) (Fin p.r) P.Y P.Zn (p.nearErr n))
    (hf : g.f = P.gn.flow pal.bad) :
    Nonempty (Near (source P m h.units) g) :=
  P.gains m h.gains ((le_add_of_nonneg_left zero_le_one).trans h.cover) h.units g hf

end BX.Tag.Probe.Batch.Fees
end
end

section
/- BXOAITagAllocFar with local scopes grouped. -/
/- Adapted from P7.Graph.Allocation 265–301 in OpenAI/math,
0364b3e06d1c3b91010358658966a9ae79491f15. Apache-2.0 with original
and licence retained locally. We keep both flows as inputs, using
one Fees witness at their common index and the same source for both. -/

noncomputable section
open CurveBSD.BSD
open P7 P7.Graph
open scoped Classical

namespace BX.Tag.Probe.Batch.Fees
variable {p : Plan} {n : ℕ} {c D W K A : ℝ} {w : Fin p.u → ℝ}
  {pal : Palette p n c} (h : Fees p n c D W K A w) (P : Layout pal D)
include h

theorem far_data (d : Responses P) (hd : d.Affordable)
    (g : Bip (Fin p.N) (Fin 2) P.Y P.Zf (p.farErr n)) (hf : g.f = P.gf.flow pal.bad) :
    Nonempty (Far (source P d.m h.units) g) := by
  have hc : c ≤ D := (le_add_of_nonneg_left zero_le_one).trans h.cover
  refine ⟨{
    Phase := P.Phase
    per := P.per
    per_le := P.period_bound h
    ω := d.ω
    span := ?_
    ω_le := d.ω_le hc hd
    kick := ?_
  }⟩
  · intro i z
    rw [hf]
    exact P.direction_mem z _
  · intro i hi y
    rw [hf, mul_div_assoc]
    exact (d.kick hi y).trans h.kick

theorem overspend
    (gn : Bip (Fin p.N) (Fin p.r) P.Y P.Zn (p.nearErr n))
    (gf : Bip (Fin p.N) (Fin 2) P.Y P.Zf (p.farErr n))
    (hn : gn.f = P.gn.flow pal.bad) (hf : gf.f = P.gf.flow pal.bad)
    (reject : ∀ s : Source p n P.Y, Near s gn → Far s gf → False) (d : Responses P) :
    ∃ i, 0 < p.e n i ∧ ∃ z, p.vel n <
      overhead p D * (p.X n ^ p.α p.star) * p.fee n i * ‖d.a i z‖ := by
  by_contra! hd
  obtain ⟨sn⟩ := h.near_data P d.m gn hn
  obtain ⟨sf⟩ := h.far_data P d hd gf hf
  exact reject _ sn sf

end BX.Tag.Probe.Batch.Fees
end
end

section
/- BXOAITagFeesArch with local scopes grouped. -/
/- Adapted from P7.Graph.Setup 16–51 and 75–96 at OpenAI/math
0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0. Original and
licence retained locally. The multiplier here is the actual batch price. -/

noncomputable section
open CurveBSD.BSD
open P2 P7 P7.Graph NumberField Arch Real

namespace BX.Tag.Probe.Batch.Fees
variable {p : Plan} {n : ℕ} {c D W K A : ℝ} {w : Fin p.u → ℝ}
  (h : Fees p n c D W K A w)
include h

theorem word_ne_zero (m : ℕ) (hm : 0 < m) (hm' : (m:ℝ) ≤ (D*p.X n)^2) :
    (m : p.W (p.M n)) ≠ 0 := by
  intro hz
  have hd := p.wd_eq_zero.mp (show p.wd (p.M n) m = 0 by rw [map_natCast,hz])
  obtain ⟨x,hx⟩ := (p.speed n).assoc.dvd.trans ((pow_dvd_pow _ (p.s_le_M n)).trans hd)
  have hx0 : x ≠ 0 := right_ne_zero_of_mul (by rw [← hx]; exact_mod_cast hm.ne')
  have he : embed x = (p.speed n).arch⁻¹ * embed (m : 𝓞 p.E) := by
    rw [hx,map_mul]
    ext j
    exact (inv_mul_cancel_left₀ ((p.speed n).arch_ne j) _).symm
  refine h.speed_inv.not_ge ((one_le_norm_embed hx0).trans ?_)
  rw [he,map_natCast]
  have hu : ‖(m : Arch p.E)‖ ≤ (m:ℝ) := by simp
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hu.trans hm') (norm_nonneg _))

theorem no_arch (pal : Palette p n c) (q : Nat.Primes) (hq : q ∉ pal.bad)
    (hq' : P7.Graph.size q ≤ D*p.X n) (g : pal.F.G)
    (he : IsConj (pal.F.res (ratPlace q).arithFrob) g) : g^2 ≠ 1 := by
  intro hg
  have hp : 1 < q.val^2 := one_lt_pow₀ q.prop.one_lt (by decide)
  refine h.word_ne_zero (q.val^2-1) (Nat.sub_pos_of_lt hp) ?_ ?_
  · rw [Nat.cast_sub hp.le, Nat.cast_pow, Nat.cast_one]
    exact (sub_le_self _ zero_le_one).trans (pow_le_pow_left₀ (size_pos q).le hq' _)
  rw [Nat.cast_sub hp.le, Nat.cast_pow, Nat.cast_one, ← chi_eq pal hq he,
    ← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one, sub_self]

theorem energy_factor (hK : 0 < K) (pal : Palette p n c) {d : ℝ}
    (hd : 0 < d) (hmin : 1/(p.X n)^D ≤ d) :
    K*(pal.F.logRootDisc + log (2+1/d)) ≤ W := by
  have hx := p.X_pos n
  have hD := h.far.c0
  have h1 : 1/d ≤ p.X n ^ D := by
    rw [div_le_iff₀' hd]
    exact (div_le_iff₀ (by positivity)).mp hmin
  refine le_trans ?_ h.energy
  refine mul_le_mul_of_nonneg_left (add_le_add pal.disc ?_) hK.le
  calc
    _ ≤ log (3*p.X n^D) := log_le_log (by positivity)
      (by linarith only [h1, one_le_rpow (p.one_le_X n) hD.le])
    _ = _ := by rw [log_mul (by norm_num) (by positivity), log_rpow hx]

end BX.Tag.Probe.Batch.Fees
end
end

section
/- BXOAITagAllocFlow with local scopes grouped. -/
/- Adapted from P7.Graph.Scene 22–32, Mix 125–150 and Setup 98–110 at
OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
The original files and licence are retained locally. This version uses
the two prices from one Fees instance and separates the row estimates
from regularity, energy, and local contact. -/

noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real

variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}

structure TagFront (S : Sides F I Y) (T : Sides F J Z) (bad : Finset Nat.Primes)
    (R L X C W H δ : ℝ) : Prop where
  g : Geom S T R L X C
  b : Budget R L X C W H δ
  card : bad.card ≤ √L
  unram : ∀ q, q ∉ bad → F.Unram q
  noArch : ∀ q, q ∉ bad → size q ≤ C*L → ∀ g : F.G,
    IsConj (F.res (ratPlace q).arithFrob) g → g^2 ≠ 1

namespace TagFront

variable (s : TagFront S T bad R L X C W H δ)

def Outgoing : Prop := ∀ i j, ∑ y, S.mass (i,y) *
    |(∑ z, s.g.flow bad (i,y) (j,z)) - 1| ≤ δ

/-- Testing a single fixed sink against positive source subfamilies suffices. -/
theorem outgoing_of_subsets
    (ht : ∀ i j, ∀ E : Finset Y, |∑ y ∈ E, S.mass (i,y) *
      ((∑ z, s.g.flow bad (i,y) (j,z)) - 1)| ≤ δ/2) : s.Outgoing := by
  classical
  intro i j
  let f (y : Y) := S.mass (i,y) * ((∑ z, s.g.flow bad (i,y) (j,z)) - 1)
  let pos (y : Y) := 0 ≤ f y
  have e : ∑ y, |f y| = (∑ y ∈ Finset.univ.filter pos, f y) -
      ∑ y ∈ Finset.univ.filter (fun y => ¬ pos y), f y := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : pos y
    · rw [if_pos h, if_neg (not_not.mpr h), sub_zero, abs_of_nonneg h]
    · rw [if_neg h, if_pos h, zero_sub, abs_of_neg (lt_of_not_ge h)]
  have hp : (∑ y ∈ Finset.univ.filter pos, f y) ≤ δ/2 :=
    (abs_le.mp (ht i j _)).2
  have hn : -(δ/2) ≤ ∑ y ∈ Finset.univ.filter (fun y => ¬ pos y), f y :=
    (abs_le.mp (ht i j _)).1
  have h : ∑ y, |f y| ≤ δ := by rw [e]; linarith only [hp,hn]
  simpa only [f,abs_mul,abs_of_pos (S.mass_pos _)] using h

theorem flow_small (y z) : s.g.flow bad y z ≤ δ := by
  rcases (s.g.flow_nonneg bad y z).eq_or_lt with h | h
  · exact h.symm.trans_le s.b.dpos.le
  obtain ⟨q,hq⟩ := s.g.edge_of_pos h
  rw [hq.flow_eq]
  exact (mul_le_of_le_one_right (mul_pos (T.pos z) (weight_pos q)).le
    (s.g.k_le ..)).trans ((s.g.edge_small s.b hq.hit).trans (by linarith only [s.b.dpos]))

def bip (ht : s.Outgoing) : Bip I J Y Z δ where
  μ := S.mass
  f := s.g.flow bad
  μ_pos := S.mass_pos
  μ_sum := S.mass_sum
  f_nonneg := s.g.flow_nonneg bad
  f_le := s.flow_small
  outgoing := ht

end TagFront
end CurveBSD.BSD.P7.Graph

open CurveBSD.BSD
open P2 P7 P7.Graph
namespace BX.Tag.Probe.Batch.Fees
variable {p : Plan} {n : ℕ} {c D W K A : ℝ} {w : Fin p.u → ℝ}
    {pal : Palette p n c} (h : Fees p n c D W K A w) (P : Layout pal D)
include h

theorem near_front :
    TagFront P.s P.nside pal.bad (p.R n) (nearL p n) (p.X n) D W (nearH p n) (p.nearErr n) :=
  ⟨P.gn,h.near,pal.bad_card.trans h.count,pal.unram,
    fun q hq hq' => h.no_arch pal q hq (hq'.trans (mul_le_mul_of_nonneg_left
      h.near.upper h.near.c0.le))⟩

theorem far_front :
    TagFront P.s P.fside pal.bad (p.R n) (p.X n) (p.X n) D W (farH p n) (p.farErr n) :=
  ⟨P.gf,h.far,pal.bad_card.trans h.count_far,pal.unram,h.no_arch pal⟩

end BX.Tag.Probe.Batch.Fees
end
end

section
/- BXOAITagAllocAtom with local scopes grouped. -/
/- Local displacement calculations for linked edges. Adapted from BSD law
definitions and BSD/P2/{Finite,Arch,DisplacementBasic}, Graph/Contact at
OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
The original files and licence are retained locally. Only the positive
radius and the first unramified atom are needed here. -/

noncomputable section
open MeasureTheory
namespace CurveBSD.BSD.P7.Graph.TagFront
open P2 Real
open Set MeasureTheory Filter
open scoped Classical ENNReal

variable {F : Level}

lemma unram_inertia (v : FPlace F) (h : F.Unram v.p) : v.inertiaOver ℚ = ⊥ := by
  rw [← Subgroup.card_eq_one, FPlace.card_inertiaOver]
  exact (Level.unram_iff_ramificationIdx v).mp h

private lemma first_label (v : FPlace F) (hu : F.Unram v.p) (g : F.G) :
    Displacement.weight v 1 g =
      if g = v.frobOver ℚ then log (size v.p) else 0 := by
  have he : 1 ≤ Real.exp ((1 : ℤ) * Real.log v.p) :=
    one_le_exp_iff.mpr (by simpa using (log_pos (one_lt_size v.p)).le)
  rw [Displacement.weight, ite_eq_right one_ne_zero, min_eq_left he, FPlace.frobDist,
    unram_inertia v hu, Common.Law.coset_apply]
  simp [size, inv_mul_eq_one] <;> simp [eq_comm]

private lemma masses (v : FPlace F) (s : Set F.Time) :
    gamma F (.finite v) s = ∑' j : ℤ, ∑' g : F.G,
      ENNReal.ofReal (Displacement.weight v j g) * s.indicator 1 (Displacement.atom v j g) := by
  simp [gamma, Displacement.atomBand, Measure.sum_apply_of_countable, Measure.dirac_apply]

lemma ae_power (v : FPlace F) :
    ∀ᵐ d ∂gamma F (.finite v), 1 < exp d.t →
      ∃ k : ℕ, k ≠ 0 ∧ exp d.t = size v.p ^ k ∧
        (k = 1 → F.Unram v.p → d.g = v.frobOver ℚ) := by
  rw [ae_iff, masses, tsum_eq_zero_iff]
  intro j
  rw [tsum_eq_zero_iff]
  intro g
  by_cases hw : Displacement.weight v j g = 0
  · simp [hw]
  refine mul_eq_zero_of_right _ (indicator_of_notMem ?_ _)
  intro hn
  apply hn
  intro h
  change 1 < exp ((j:ℝ) * log (size v.p)) at h
  rw [one_lt_exp_iff, mul_pos_iff_of_pos_right (log_pos (one_lt_size v.p))] at h
  have hj : 0 < j := by exact_mod_cast h
  lift j to ℕ using hj.le
  refine ⟨j,by omega,?_,?_⟩
  · change exp (((j:ℤ):ℝ) * log (size v.p)) = _
    rw [Int.cast_natCast, exp_nat_mul, exp_log (size_pos _)]
  · rintro rfl hu
    change g = v.frobOver ℚ
    by_contra hne
    apply hw
    rw [Nat.cast_one, first_label v hu, ite_eq_right hne]

lemma gamma_unram_log (v : FPlace F) (hu : F.Unram v.p) :
    (gamma F (.finite v)).restrict {d : F.Time | d.t = log (size v.p)} =
      ENNReal.ofReal (log (size v.p)) • Measure.dirac (⟨log (size v.p), v.frobOver ℚ⟩ : F.Time) := by
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs, masses, tsum_eq_single (1:ℤ)]
  · rw [tsum_eq_single (v.frobOver ℚ)]
    · rw [first_label _ hu, ite_eq_left rfl, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
      have he : Displacement.atom v 1 (v.frobOver ℚ) = (⟨log (size v.p),v.frobOver ℚ⟩ : F.Time) :=
        TimeType.ext (by simp [Displacement.atom,size]) rfl
      rw [he]
      simp only [indicator_apply, mem_inter_iff, mem_setOf_eq, and_true]
    · intro g hg
      rw [first_label _ hu, ite_eq_right hg, ENNReal.ofReal_zero, zero_mul]
  · intro j hj
    rw [tsum_eq_zero_iff]
    intro g
    refine mul_eq_zero_of_right _ (indicator_of_notMem ?_ _)
    intro he
    have ht : (j:ℝ) * log (size v.p) = log (size v.p) := he.2
    have he' : (j:ℝ) = 1 := (mul_left_inj' (log_pos (one_lt_size v.p)).ne').mp
      (ht.trans (one_mul _).symm)
    exact hj (by exact_mod_cast he')

lemma ae_infinite_sq (v : IPlace F) :
    ∀ᵐ d ∂gamma F (.infinite v), d.g^2 = 1 := by
  have hs (g : F.G) (r : ℝ → ℝ) (hg : g^2 = 1) :
      Displacement.archSlice g r {d : F.Time | ¬ d.g^2 = 1} = 0 := by
    have he : Topology.IsClosedEmbedding (fun t => (⟨t,g⟩ : F.Time)) :=
      Function.LeftInverse.isClosedEmbedding (f := TimeType.t) (fun _ => rfl)
        TimeType.continuous_t
        (TimeType.continuous_mk (f:=fun t : ℝ => t) (h:=fun _ => g) continuous_id continuous_const)
    rw [Displacement.archSlice, he.measurableEmbedding.map_apply]
    simp [Set.preimage, hg]
  rw [ae_iff, gamma, add_apply, hs _ _ (one_pow _), hs _ _ (v.conjOver_sq ℚ), zero_add]

end CurveBSD.BSD.P7.Graph.TagFront

open CurveBSD.BSD.P7.Graph
end
end

section
/- BXOAITagAllocCells with local scopes grouped. -/
/- Adapted from BSD/P7/Graph/Scene 12–300 in OpenAI/math,
0364b3e06d1c3b91010358658966a9ae79491f15. Apache-2.0, original sources
and licence retained locally. We use separate names and work directly
with the two weighted energies. Source cost uses the same profile in
both diagrams. The sink bound is only an aggregate over each row. -/

noncomputable section
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open Set MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}


namespace Cell

def tag_strip (y : Cell F) : Strip F := ⟨y.a,y.b,y.g,y.lt.le⟩
def tag_region (y : Cell F) := {x : F.Time | x.t ∈ y.core ∧ x.g = y.g}

lemma tag_region_subset (y : Cell F) : y.tag_region ⊆ y.tag_strip.set :=
  fun _ hx => ⟨y.sub hx.1,hx.2⟩

lemma Apart.tag_disjoint {y z : Cell F} (h : y.Apart z) : Disjoint y.tag_region z.tag_region :=
  Set.disjoint_left.mpr fun _ hy hz =>
    Set.disjoint_left.mp (h (hy.2.symm.trans hz.2)) hy.1 hz.1

end Cell

/-- Pointwise disjoint profiles. -/
def TagApart (P Q : Profile) : Prop := ∀ x, P x * Q x = 0

namespace TagApart
variable {P Q : Profile} (h : TagApart P Q)
include h

lemma inf_eq (hp : 0 ≤ P) (hq : 0 ≤ Q) : P ⊓ Q = 0 := by
  apply le_antisymm _ (le_inf hp hq)
  intro x
  exact (mul_eq_zero.mp (h x)).elim (fun e => inf_le_left.trans e.le)
    (fun e => inf_le_right.trans e.le)

lemma smul_left (a : ℝ) : TagApart (a • P) Q := by
  intro x
  rw [Profile.smul_apply, mul_assoc, h, mul_zero]

lemma smul_right (a : ℝ) : TagApart P (a • Q) := by
  intro x
  rw [Profile.smul_apply, mul_left_comm, h, mul_zero]


end TagApart

namespace Sides
variable (S)

/-- Source profile. -/
def tagP (y : I × Y) : Profile := S.ρ y • (S.cell y).tc.openProfile

/-- Sink profile for unit vertical thickness. -/
def tagQ (y : I × Y) : Profile := (S.cell y).tc.reflect.openProfile.transpose

/-- Actual sink profile in the diagram. -/
def tagSink (H : ℝ) (y : I × Y) : Profile := (H*S.ρ y) • S.tagQ y

lemma tag_mass_le (y : I × Y) : S.mass y ≤ 1 := by
  obtain ⟨i,y⟩ := y
  rw [← S.mass_sum i]
  exact Finset.single_le_sum (f := fun z => S.mass (i,z)) (fun _ _ => (S.mass_pos _).le)
    (Finset.mem_univ _)

private lemma regular (c : TimeCell) : Profile.Regular c.F c.openProfile :=
  ⟨⟨⟨c.openProfile_nonneg,c.compact_openProfile⟩,c.lowerSemicontinuous_openProfile⟩,
    c.bv_openProfile,c.atLevel_openProfile⟩

lemma tag_regP (y) : Profile.Regular F (S.tagP y) :=
  (regular (S.cell y).tc).smul (S.pos y).le

lemma tag_regQ (y) : Profile.Regular F (S.tagQ y) :=
  (regular (S.cell y).tc.reflect).transpose

lemma tag_muP (y) : (S.tagP y).mu = S.mass y := by
  rw [tagP, Profile.mu_smul, TimeCell.mu_openProfile]; rfl

lemma tag_nuQ (y) : (S.tagQ y).nu = (S.cell y).vol := by
  rw [tagQ, Profile.nu_transpose, TimeCell.mu_openProfile, TimeCell.reflect_mass]; rfl

variable {y : I × Y}

lemma tag_P_eq {x} (hx : F.resTime x ∈ (S.cell y).tag_region) : S.tagP y x = S.ρ y := by
  rw [tagP, Profile.smul_apply, TimeCell.openProfile_apply_of_mem, mul_one]
  rw [TimeCell.interior_set]
  exact hx

lemma tag_memP {x} (hx : S.tagP y x ≠ 0) : F.resTime x ∈ (S.cell y).tag_region := by
  rw [tagP, Profile.smul_apply, TimeCell.openProfile_apply, TimeCell.interior_set] at hx
  have := mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)
  exact this

lemma tag_memQ {x} (hx : S.tagQ y x ≠ 0) : F.resTime x ∈ (S.cell y).tag_region := by
  rw [tagQ, TimeCell.reflect_openProfile_transpose_apply, TimeCell.openProfile_apply,
    TimeCell.interior_set] at hx
  have := mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)
  exact this

lemma tag_apartP (i) : Pairwise fun y y' => TagApart (S.tagP (i,y)) (S.tagP (i,y')) := by
  intro y y' h x
  by_contra hn
  exact Set.disjoint_left.mp (S.apart i _ _ h).tag_disjoint
    (S.tag_memP (left_ne_zero_of_mul hn)) (S.tag_memP (right_ne_zero_of_mul hn))

lemma tag_apartQ (i) : Pairwise fun y y' => TagApart (S.tagQ (i,y)) (S.tagQ (i,y')) := by
  intro y y' h x
  by_contra hn
  exact Set.disjoint_left.mp (S.apart i _ _ h).tag_disjoint
    (S.tag_memQ (left_ne_zero_of_mul hn)) (S.tag_memQ (right_ne_zero_of_mul hn))

lemma tag_downP_mem {x} (hx : (S.tagP y).down F x ≠ 0) : x ∈ (S.cell y).tag_region := by
  simpa only [Level.resTime_liftTime] using S.tag_memP hx

lemma tag_downQ_mem {x} (hx : (S.tagQ y).down F x ≠ 0) : x ∈ (S.cell y).tag_region := by
  simpa only [Level.resTime_liftTime] using S.tag_memQ hx

lemma tag_downP_eq {x} (hx : x ∈ (S.cell y).tag_region) :
    (S.tagP y).down F x = S.ρ y :=
  S.tag_P_eq (by simpa only [Level.resTime_liftTime] using hx)

lemma tag_downQ_eq {x} (hx : x ∈ (S.cell y).tag_region) :
    (S.tagQ y).down F x = x.R⁻¹ := by
  rw [Profile.down, tagQ, TimeCell.reflect_openProfile_transpose_apply,
    TimeCell.openProfile_apply_of_mem, mul_one, Level.liftTime_R]
  rw [TimeCell.interior_set]
  change F.resTime (F.liftTime x) ∈ (S.cell y).tag_region
  simpa only [Level.resTime_liftTime] using hx

end Sides

namespace TagFront
variable (s : TagFront S T bad R L X C W H δ)
include s
lemma apart (y z) : TagApart (S.tagP y) (T.tagQ z) := by
  intro x
  by_contra hx
  obtain ⟨hy,_⟩ := S.tag_memP (left_ne_zero_of_mul hx)
  obtain ⟨hz,_⟩ := T.tag_memQ (right_ne_zero_of_mul hx)
  exact (s.g.lt y z).not_ge (hz.1.trans hy.2).le

lemma P_support (y x) (hx : S.tagP y x ≠ 0) :
    |x.t| ≤ 1/2 ∧ S.tagP y x = S.ρ y :=
  let h := S.tag_memP hx
  ⟨s.g.src_small ((S.cell y).sub h.1), S.tag_P_eq h⟩

lemma nuP (y) : (S.tagP y).nu ≤ 2 * S.mass y := by
  refine (Profile.nu_le_of_support (T:=(S.cell y).b) (S.tag_regP y).nonneg
    (fun _ hx => (S.tag_memP hx).1.2.le)).trans ?_
  rw [S.tag_muP]
  exact mul_le_mul_of_nonneg_right (s.g.src_exp (right_mem_Icc.mpr (S.cell y).lt.le)) (S.mass_pos y).le

lemma muQ (z) : (T.tagQ z).mu ≤ (C/L) * (T.cell z).vol := by
  refine (Profile.mu_le_of_support (T:=(T.cell z).a) (T.tag_regQ z).nonneg
    (fun _ hx => (T.tag_memQ hx).1.1.le)).trans ?_
  rw [T.tag_nuQ]
  exact mul_le_mul_of_nonneg_right
    (s.g.snk_exp (left_mem_Icc.mpr (T.cell z).lt.le)) (T.cell z).vol_pos.le


def SourceEnergy : Prop := ∀ y, (S.tagP y).energy ≤ s.b.S * S.mass y

def SinkEnergy : Prop := ∀ j, ∑ z, (T.tagSink H (j,z)).energy ≤ H^2 * s.b.T

lemma smallP (y) : (S.tagP y).mu ≤ 1/100 := by
  rw [S.tag_muP]; exact s.g.src_mass_ok s.b y

lemma costP (hp : s.SourceEnergy) {A : ℝ} (ha : A ≤ W) (y) :
    (S.tagP y).energy + (2 + A*S.ρ y) * (S.tagP y).nu + (A*S.ρ y) * S.mass y ≤
      δ * H * S.mass y := by
  have h' := mul_le_mul ha (s.g.rho_src y) (S.pos y).le s.b.w0.le
  have h : A*S.ρ y ≤ s.b.S := by linarith only [h', s.b.s2, s.b.s1]
  have hm := (S.mass_pos y).le
  calc
    _ ≤ s.b.S * S.mass y + (2+s.b.S) * (2 * S.mass y) + s.b.S * S.mass y := add_le_add (add_le_add (hp y)

        (mul_le_mul (by gcongr) (s.nuP y) (Profile.nu_nonneg (S.tag_regP y).nonneg)
          (add_nonneg (by norm_num) s.b.s0.le))) (mul_le_mul_of_nonneg_right h hm)
    _ ≤ δ * H * S.mass y := by
      rw [← mul_assoc, ← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [s.b.s1, s.b.s_le]) hm

lemma tag_regQ (z) : Profile.Regular F (T.tagSink H z) :=
  (T.tag_regQ z).smul (mul_pos s.b.h0 (T.pos z)).le

omit s in
lemma sink_nu_sum (j) : ∑ z, (T.tagSink H (j,z)).nu = H := by
  simp only [Sides.tagSink, Profile.nu_smul, T.tag_nuQ, mul_assoc, ← Finset.mul_sum, T.total, mul_one]

lemma sink_mu (z) : (T.tagSink H z).mu ≤ H*s.b.T * T.mass z := by
  rw [Sides.tagSink, Profile.mu_smul]
  calc
    _ ≤ H*T.ρ z * (C/L * (T.cell z).vol) :=
      mul_le_mul_of_nonneg_left (s.muQ z) (mul_pos s.b.h0 (T.pos z)).le
    _ = H*(C/L)* T.mass z := by unfold Sides.mass; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left s.b.cl_le s.b.h0.le) (T.mass_pos z).le

lemma smallQ (z) : (T.tagSink H z).mu ≤ 1/100 :=
  (s.sink_mu z).trans ((mul_le_of_le_one_right
    (mul_pos s.b.h0 s.b.t0).le (T.tag_mass_le z)).trans s.b.ht_small)

lemma sink_mu_sum (j) : ∑ z, (T.tagSink H (j,z)).mu ≤ H*s.b.T := by
  refine (Finset.sum_le_sum (fun z _ => s.sink_mu (j,z))).trans ?_
  rw [← Finset.mul_sum, T.mass_sum, mul_one]

/-- Upper bound with relative error term 2 H T ~ W H/L, which
can be sharper than the δ demanded by ProfileData. -/
lemma sink_cost (hq : s.SinkEnergy) (j) :
    ∑ z, (H * (T.tagSink H (j,z)).mu + (T.tagSink H (j,z)).nu + (T.tagSink H (j,z)).energy) ≤
      H * (1 + 2*(H*s.b.T)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sink_nu_sum]
  linarith only [mul_le_mul_of_nonneg_left (s.sink_mu_sum j) s.b.h0.le, hq j]

lemma costQ (hq : s.SinkEnergy) (j) :
    ∑ z, (H * (T.tagSink H (j,z)).mu + (T.tagSink H (j,z)).nu + (T.tagSink H (j,z)).energy) ≤
      H * (1 + δ) :=
  (s.sink_cost hq j).trans (mul_le_mul_of_nonneg_left
    (by linarith only [s.b.ht_le,s.b.dpos]) s.b.h0.le)

end TagFront
end CurveBSD.BSD.P7.Graph

open CurveBSD.BSD.P7.Graph
end
end

section
/- BXOAITagAllocDeck with local scopes grouped. -/
/- Uses the deck, M and seam definitions at BSD/P2/Guard/Geometry,
P2/RxDefs and P2/Rx/Basic 294–315, OpenAI/math
0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Original files and licence retained locally. The separated time
coordinates make the correction integral vanish directly. -/

noncomputable section
namespace CurveBSD.BSD.P7.Graph.TagFront
open P2 P2.Guard Real
open scoped ENNReal
variable {F : Level} {v : FPlace F} {x y : F.Time}

theorem first_step (ho : SameOrbit v x y) (ht : x.t < y.t)
    (hi : exp (x⁻¹*y).t < size v.p ^ 2) :
    (x⁻¹*y).t = log (size v.p) := by
  obtain ⟨j,hj,_⟩ := ho
  have hl : 0 < (x⁻¹*y).t := by rw [TimeType.mul_t, TimeType.inv_t]; linarith
  have hu : (x⁻¹*y).t < 2*log (size v.p) := by
    rw [← exp_lt_exp]
    rwa [two_mul, exp_add, exp_log (size_pos _), ← sq]
  have hp : 0 < log (size v.p) := log_pos (one_lt_size _)
  change (x⁻¹*y).t = (j:ℝ) * log (size v.p) at hj
  rw [hj] at hl hu ⊢
  have hl' : (0:ℤ) < j := by exact_mod_cast (mul_pos_iff_of_pos_right hp).mp hl
  have hu' : j < 2 := by exact_mod_cast (mul_lt_mul_iff_of_pos_right hp).mp hu
  rw [show j = 1 by omega, Int.cast_one, one_mul]

theorem separated_price (hu : F.Unram v.p) (ht : x.t < y.t) :
    M v (some x) (some y) = ENNReal.ofReal (x.R * log (size v.p)) := by
  have hI : indices v (some x) (some y) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => ht.ne h.2.1
  have hmin : radius (some x) ≤ radius (some y) :=
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ht.le)
  rw [M, hI, min_eq_left hmin, index, unram_inertia v hu,
    ENNReal.ofReal_mul x.R_pos.le, mul_comm (ENNReal.ofReal x.R)]
  simp [period, radius, TimeType.R, size]

theorem scale_seam (k : ℝ) (p : Profile) : Rx.ofSeam (k • p) = k • Rx.ofSeam p := by
  apply Rx.ext <;> simp

end CurveBSD.BSD.P7.Graph.TagFront

open CurveBSD.BSD.P7.Graph
end
end

section
/- BXOAITagAllocContact with local scopes grouped. -/
/- Adapted from BSD/P7/Graph/Contact 14–219, 264–430 in OpenAI/math,
0364b3e06d1c3b91010358658966a9ae79491f15. Apache-2.0, original sources
and licence retained locally. Only positive edges are used. At finite
places the first deck step and direct separation formula for M replace
global measure identities. Names of the cell helpers are kept local
to the tag construction. -/

noncomputable section
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open Set MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}

namespace Cell

def tag_disp (y z : Cell F) := y.tag_strip.set⁻¹ * z.tag_strip.set

def tag_jump (y z : Cell F) (q : Nat.Primes) : F.Time :=
  ⟨log (size q), y.ratio z⟩

variable {y z : Cell F} {q : Nat.Primes} {d x : F.Time}

lemma tag_mem_disp (hx : x ∈ y.tag_region) (hd : x*d ∈ z.tag_region) : d ∈ y.tag_disp z :=
  ⟨x⁻¹, by simpa using y.tag_region_subset hx, x*d, z.tag_region_subset hd, inv_mul_cancel_left ..⟩

lemma tag_disp_spec (h : d ∈ y.tag_disp z) : y.Touch z d.t ∧ d.g = y.ratio z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  change a⁻¹ ∈ y.tag_strip.set at ha
  refine ⟨⟨_,ha.1, ?_⟩, ?_⟩
  · rw [TimeType.inv_t, TimeType.mul_t, neg_add_cancel_left]
    exact hb.1
  · have ha' : a.g = y.g⁻¹ := inv_eq_iff_eq_inv.mp ha.2
    rw [TimeType.mul_g, ha', hb.2]
    rfl

lemma tag_measurable_disp (y z : Cell F) : MeasurableSet (y.tag_disp z) :=
  (y.tag_strip.compact.inv.mul z.tag_strip.compact).measurableSet

lemma tag_jump_mem (h : y.Hit z (log (size q))) (hx : x ∈ y.tag_region) :
    x * y.tag_jump z q ∈ z.tag_region :=
  ⟨h _ (y.sub hx.1),by change x.g * (y.g⁻¹ * z.g) = _; rw [hx.2,mul_inv_cancel_left]⟩

lemma tag_jump_disp (h : y.Hit z (log (size q))) : y.tag_jump z q ∈ y.tag_disp z :=
  have hm : (⟨y.mid,y.g⟩ : F.Time) ∈ y.tag_region := ⟨y.mid_mem,rfl⟩
  tag_mem_disp hm (tag_jump_mem h hm)

end Cell

namespace TagFront
variable (s : TagFront S T bad R L X C W H δ)
include s

variable {y : I × Y} {z : J × Z} {q : Nat.Primes}

lemma radius {d} (hd : d ∈ (S.cell y).tag_disp (T.cell z)) :
    exp d.t ∈ Icc (L/C) (C*L) :=
  s.g.touch_bounds (Cell.tag_disp_spec hd).1

lemma radius_one {d} (hd : d ∈ (S.cell y).tag_disp (T.cell z)) : 1 < exp d.t :=
  ((by norm_num : (1:ℝ) < 2).trans s.b.lower_div).trans_le (s.radius hd).1

private lemma ae_good (v : FPlace F) (hv : v.p ∉ bad) (h : √(C*L) < size v.p) :
    ∀ᵐ d ∂gamma F (.finite v), ∀ y z, d ∈ (S.cell y).tag_disp (T.cell z) →
      d.t = log (size v.p) ∧ d.g = v.frobOver ℚ := by
  filter_upwards [ae_power v] with d hd'
  intro y z hd
  obtain ⟨k,hk,he,hg⟩ := hd' (s.radius_one hd)
  obtain ⟨hl,hr⟩ := s.radius hd
  have hk1 : k = 1 := by
    by_contra hn
    exact ((sqrt_lt' (size_pos _)).mp h).not_ge (calc
      _ ≤ size v.p ^ k := pow_le_pow_right₀ (one_lt_size _).le (by omega)
      _ ≤ _ := he.symm.trans_le hr)
  rw [hk1, pow_one] at he
  exact ⟨by rw [← he,log_exp], hg hk1 (s.unram _ hv)⟩

lemma ae_isolate (h : s.g.Edge bad y z q) (w : Place F) :
    ∀ᵐ d ∂gamma F w, d ∈ (S.cell y).tag_disp (T.cell z) →
      w ∈ (S.cell y).links (T.cell z) q ∧ d = (S.cell y).tag_jump (T.cell z) q := by
  have ht := h.hit
  have hb := s.g.hit_bounds ht
  cases w with
  | infinite w =>
    filter_upwards [ae_infinite_sq w] with d hd hm
    rw [(Cell.tag_disp_spec hm).2] at hd
    exact (s.noArch q h.1 hb.2 _ (h.conj (s.unram q h.1)) hd).elim
  | finite v =>
    by_cases hq : v.p = q
    · subst q
      filter_upwards [s.ae_good v h.1 (s.b.sqrt_lt.trans_le hb.1)] with d hd hm
      obtain ⟨he,hg⟩ := hd y z hm
      have hr := (Cell.tag_disp_spec hm).2
      exact ⟨Cell.mem_links.mpr ⟨ht,v,rfl,rfl,hg.symm.trans hr⟩,TimeType.ext he hr⟩
    filter_upwards [ae_power v] with d hd hm
    exfalso
    obtain ⟨k,hk,he,_⟩ := hd (s.radius_one hm)
    have he' : q.val = v.p.val ^ k :=
      s.g.touch_unique ht.touch (Cell.tag_disp_spec hm).1 (exp_log (size_pos _))
        (by rw [Nat.cast_pow]; exact he)
    exact hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop q.prop).mp
      (he' ▸ dvd_pow_self _ hk)))

open scoped Classical

lemma gamma_disp (h : s.g.Edge bad y z q) (w : Place F) :
    (gamma F w).restrict ((S.cell y).tag_disp (T.cell z)) =
      if w ∈ (S.cell y).links (T.cell z) q then
        ENNReal.ofReal (log (size q)) • Measure.dirac ((S.cell y).tag_jump (T.cell z) q)
      else 0 := by
  split
  next hw =>
    obtain ⟨ht,v,rfl,rfl,hg⟩ := Cell.mem_links.mp hw
    let D := (S.cell y).tag_disp (T.cell z)
    let E := {d : F.Time | d.t = log (size v.p)}
    have he : D =ᵐ[gamma F (.finite v)] (D ∩ E : Set F.Time) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [s.ae_isolate h (.finite v)] with d hd
      exact ⟨fun hm => ⟨hm,by rw [(hd hm).2]; rfl⟩,And.left⟩
    have hm : MeasurableSet D := Cell.tag_measurable_disp ..
    have hu : (gamma F (.finite v)).restrict E =
        ENNReal.ofReal (log (size v.p)) • Measure.dirac ((S.cell y).tag_jump (T.cell z) v.p) := by
      rw [Cell.tag_jump, ← hg]
      exact gamma_unram_log v (s.unram _ h.1)
    rw [Measure.restrict_congr_set he, ← Measure.restrict_restrict hm, hu,
      Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem (s:=D)
        ((ae_dirac_iff hm).mpr (Cell.tag_jump_disp ht))]
  next hw =>
    rw [Measure.restrict_eq_zero, ← compl_compl ((S.cell y).tag_disp (T.cell z))]
    change ∀ᵐ d ∂gamma F w, d ∉ (S.cell y).tag_disp (T.cell z)
    exact (s.ae_isolate h w).mono fun _ hd hm => hw (hd hm).1

/-! ## Contact -/

omit s in
private lemma seam_eq {tagP tagQ : Profile} (h : tagP.Regular F) (w : Place F) (a : ℝ)
    (hp : ∀ x, tagP.down F x ≠ 0 → potential F w tagQ x = a) :
    seamContact F w tagP tagQ = F.mass w * (tagP.mu * a) := by
  rw [seamContact, h.atLevel.mu_eq, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : tagP.down F x = 0
  · simp [hx]
  · simp only [hp x hx]

private lemma edge_seam (h : s.g.Edge bad y z q) (w : Place F) :
    seamContact F w (S.tagP y) (T.tagQ z) =
      F.mass w * ((S.tagP y).mu *
        if w ∈ (S.cell y).links (T.cell z) q then weight q else 0) := by
  refine seam_eq (S.tag_regP y) _ _ (fun x hx => ?_)
  have hm := S.tag_downP_mem hx
  have hv : ∀ d ∉ (S.cell y).tag_disp (T.cell z), (T.tagQ z).down F (x*d) = 0 := by
    intro d hd
    by_contra hn
    exact hd (Cell.tag_mem_disp hm (T.tag_downQ_mem hn))
  rw [potential, ← setIntegral_eq_integral_of_forall_compl_eq_zero hv, s.gamma_disp h]
  split
  · have he : ((S.cell y).tag_jump (T.cell z) q).R = size q := exp_log (size_pos _)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
        (log_pos (one_lt_size q)).le, smul_eq_mul,
        T.tag_downQ_eq (Cell.tag_jump_mem h.hit hm), TimeType.mul_R, he, weight]
    have := x.R_pos
    have := size_pos q
    field_simp
  · simp

end TagFront


open Guard Rank

section Pair

variable {v : FPlace F} {b : F.Time}

private lemma charge_single {tagP tagQ : Rx} {x x' : Point F}
    (hx : finPts v b tagP = {x}) (hx' : finPts v b tagQ = {x'}) :
    finCharge v b tagP tagQ =
      Guard.weight v (b.g • Place.finite v) tagP x * M v x x' := by
  have h : x ∈ finPts v b tagP := by rw [hx]; exact mem_singleton _
  rw [finCharge, tsum_eq_single ⟨x,h.1⟩]
  · simp [peak, hx']
  · rintro ⟨y,hy⟩ hn
    refine mul_eq_zero_of_left (by_contra ?_) _
    intro hw
    have : y ∈ finPts v b tagP := ⟨hy,(Guard.weight_pos ..).mp (pos_iff_ne_zero.mpr hw)⟩
    rw [hx] at this
    exact hn (Subtype.ext this)

private lemma of_active {p : Profile} {y} (h : y ∈ finPts v b (.ofSeam p)) :
    ∃ x, y = some x ∧ SameOrbit v b x ∧ 0 < p.down F x := by
  cases y with
  | none =>
    have : 0 < depth (b.g • Place.finite v) 0 none := h.2
    simp only [depth_zero,lt_self_iff_false] at this
  | some x => exact ⟨x,rfl,(mem_orbit v).mp (some_mem_points.mp h.1),h.2⟩

private lemma charges_pair {p q : Profile} {m n : ℝ≥0∞}
    (d : F.Time)
    (h : ∀ x x', SameOrbit v x x' → 0 < p.down F x → 0 < q.down F x' →
      x⁻¹ * x' = d ∧
      ENNReal.ofReal (p.down F x) * M v (some x) (some x') ≤ m ∧
      ENNReal.ofReal (q.down F x') * M v (some x) (some x') ≤ n) :
    Charges (.finite v) (.ofSeam p) (.ofSeam q) m n := by
  intro b
  by_cases hn : (finPts v b (.ofSeam p)).Nonempty ∧ (finPts v b (.ofSeam q)).Nonempty
  swap
  · exact ⟨(not_lt.mp (mt (finCharge_pos ..).mp hn)).trans bot_le,
      (not_lt.mp (mt (finCharge_pos ..).mp (mt And.symm hn))).trans bot_le⟩
  obtain ⟨⟨_,hx⟩,_,hx'⟩ := hn
  obtain ⟨x,rfl,ho,hp⟩ := of_active hx
  obtain ⟨x',rfl,ho',hp'⟩ := of_active hx'
  obtain ⟨he,h₁,h₂⟩ := h x x' (ho.symm.trans ho') hp hp'
  have eu : finPts v b (.ofSeam p) = {some x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => ?_⟩
    obtain ⟨z,rfl,hz,hz'⟩ := of_active hy
    have e := (h z x' (hz.symm.trans ho') hz' hp').1.trans he.symm
    exact congrArg some (inv_injective (mul_right_cancel e))
  have eu' : finPts v b (.ofSeam q) = {some x'} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx',fun y hy => ?_⟩
    obtain ⟨z,rfl,hz,hz'⟩ := of_active hy
    exact congrArg some (mul_left_cancel ((h x z (ho.symm.trans hz) hp hz').1.trans he.symm))
  rw [charge_single eu eu', charge_single eu' eu, M_comm v (some x')]
  exact ⟨h₁,h₂⟩

end Pair

namespace TagFront
variable (s : TagFront S T bad R L X C W H δ)
include s

variable {y : I × Y} {z : J × Z} {q : Nat.Primes} {v : FPlace F}

open scoped Classical

private lemma mixed (he : s.g.Edge bad y z q)
    (hv : Place.finite v ∈ (S.cell y).links (T.cell z) q)
    {x x'} (ho : SameOrbit v x x')
    (hx : x ∈ (S.cell y).tag_region) (hx' : x' ∈ (T.cell z).tag_region) :
    x⁻¹ * x' = (S.cell y).tag_jump (T.cell z) q ∧
      M v (some x) (some x') = ENNReal.ofReal (x.R * log (size q)) := by
  let d := x⁻¹ * x'
  have hd : d ∈ (S.cell y).tag_disp (T.cell z) :=
    Cell.tag_mem_disp hx (by rwa [mul_inv_cancel_left])

  obtain ⟨_,v',hv',hvp,_⟩ := Cell.mem_links.mp hv
  have ev : v = v' := Place.finite.inj hv'
  subst v'
  subst q
  have hgt := s.b.sqrt_lt.trans_le (s.g.hit_bounds he.hit).1
  have hlt : exp d.t < size v.p ^ 2 :=
    lt_of_le_of_lt (s.radius hd).2 ((sqrt_lt' (size_pos _)).mp hgt)
  have hxy : x.t < x'.t := hx.1.2.trans ((s.g.lt y z).trans hx'.1.1)
  exact ⟨TimeType.ext (first_step ho hxy hlt) (Cell.tag_disp_spec hd).2,
    separated_price (s.unram _ he.1) hxy⟩

private lemma edge_charges (he : s.g.Edge bad y z q)
    (hv : Place.finite v ∈ (S.cell y).links (T.cell z) q) :
    Charges (.finite v) (.ofSeam (S.tagP y)) (.ofSeam (T.tagSink H z))
      (ENNReal.ofReal (S.tip q y)) (ENNReal.ofReal (T.toll H q z)) := by
  refine charges_pair ((S.cell y).tag_jump (T.cell z) q) ?_
  intro x x' ho hp hq
  have hx := S.tag_downP_mem hp.ne'
  rw [Sides.tagSink, Profile.down_smul] at hq ⊢
  have hx' := T.tag_downQ_mem (right_ne_zero_of_mul hq.ne')
  obtain ⟨hd,hm⟩ := s.mixed he hv ho hx hx'
  rw [hm, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hq.le,
    S.tag_downP_eq hx, T.tag_downQ_eq hx']
  refine ⟨hd, ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal (le_of_eq ?_)⟩
  · rw [← mul_assoc, mul_comm (S.ρ y)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx.1.2.le) (S.pos y).le)
      (log_pos (one_lt_size q)).le
  · have hr : x'.R = x.R * size q := by
      nth_rw 1 [show x' = x * (S.cell y).tag_jump (T.cell z) q by rw [← hd, mul_inv_cancel_left]]
      rw [TimeType.mul_R]
      exact congrArg (x.R * ·) (exp_log (size_pos q))
    rw [hr, Sides.toll, Graph.weight]
    have := x.R_pos
    have := size_pos q
    field_simp

private lemma edge_budget (he : s.g.Edge bad y z q)
    {w} (hw : w ∈ (S.cell y).links (T.cell z) q) {h : ℝ} (hh : 0 ≤ h) :
    Guard.Budget w (.ofSeam (h • S.tagP y)) (.ofSeam (T.tagSink H z))
      (ENNReal.ofReal (T.toll H q z + h*S.tip q y)) := by
  obtain ⟨_,v,rfl,_⟩ := Cell.mem_links.mp hw
  have hc := (s.edge_charges he hw).smul hh zero_le_one
  rw [one_smul, ENNReal.ofReal_one, one_mul] at hc
  rw [scale_seam]
  refine hc.budget ?_
  rw [ENNReal.ofReal_add (T.toll_pos s.b.h0 q z).le (mul_nonneg hh (S.tip_pos q y).le),
    ENNReal.ofReal_mul hh, add_comm]

omit s in
private lemma scale_contact (w : Place F) (p q : Profile) (a : ℝ) :
    seamContact F w p (a • q) = a * seamContact F w p q := by
  simp only [seamContact, CurveBSD.BSD.P2.potential, Profile.down_smul, integral_const_mul]
  simp only [mul_left_comm _ a, integral_const_mul]

lemma sink_seam (he : s.g.Edge bad y z q) (w : Place F) :
    seamContact F w (S.tagP y) (T.tagSink H z) =
      if w ∈ (S.cell y).links (T.cell z) q then (S.tagP y).mu * (F.mass w * T.toll H q z)
      else 0 := by
  rw [Sides.tagSink, scale_contact, s.edge_seam he, Sides.toll]
  split <;> ring

lemma guarded (g : Bip I J Y Z δ) (hf : g.f = s.g.flow bad) (y) :
    Guarded g F H y (S.tagP y) (fun z => T.tagSink H z) := by
  unfold Guarded
  rw [hf]
  have hex (z) : ∃ q, 0 < s.g.flow bad y z → s.g.Edge bad y z q := by
    by_cases h : 0 < s.g.flow bad y z
    · obtain ⟨q,hq⟩ := s.g.edge_of_pos h
      exact ⟨q,fun _ => hq⟩
    · exact ⟨⟨2,Nat.prime_two⟩,fun he => (h he).elim⟩
  choose v hv using hex
  refine ⟨fun z => (S.cell y).links (T.cell z) (v z),
    (fun _ _ hn => s.g.disjoint_links hn ..), fun z hz => ?_⟩
  have he := hv z hz
  have ht := (T.toll_pos s.b.h0 (v z) z).le
  have hd := (S.tip_pos (v z) y).le
  refine ⟨_, _, ht, hd, ?_, ?_, fun w hw => ?_, fun w hw => ?_,
    fun w hw h hh => s.edge_budget he hw hh.1.le⟩
  · rw [he.flow_eq, ← mul_assoc]; rfl
  · exact (mul_le_of_le_one_right (add_nonneg ht hd) (s.g.k_le (v z) y z)).trans
      ((s.g.duration_le s.b he.hit).trans
        (mul_le_of_le_one_left s.b.h0.le (by linarith only [s.b.d_le])))
  · rw [s.sink_seam he, ite_eq_left hw]
  · rw [s.sink_seam he, ite_eq_right hw]

end TagFront
end CurveBSD.BSD.P7.Graph

open CurveBSD.BSD.P7.Graph
end
end

section
/- BXOAITagAllocProfile with local scopes grouped. -/
noncomputable section
open CurveBSD.BSD
open P7 P7.Graph Filter

namespace BX.Tag.Probe.Batch

theorem allocation_of_noGraph (hng : NoGraph) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p : Plan, ∀ᶠ n : ℕ in atTop,
      ∀ {c D W K : ℝ} {w : Fin p.u → ℝ} {pal : Palette p n c},
      Fees p n c D W K A w → ∀ P : Layout pal D,
      ∀ gn : Bip (Fin p.N) (Fin p.r) P.Y P.Zn (p.nearErr n),
      ∀ gf : Bip (Fin p.N) (Fin 2) P.Y P.Zf (p.farErr n),
      gn.f = P.gn.flow pal.bad → gf.f = P.gf.flow pal.bad →
      ∀ dn : ProfileData A gn, ∀ df : ProfileData A gf, ∀ copies : ℕ,
      df.H = copies * dn.H → dn.P = df.P → ∀ d : Responses P,
      ∃ i, 0 < p.e n i ∧ ∃ z, p.vel n <
        overhead p D * (p.X n ^ p.α p.star) * p.fee n i * ‖d.a i z‖ := by
  obtain ⟨A,hA,hn⟩ := hng
  refine ⟨A,hA,fun p => ?_⟩
  filter_upwards [hn p] with n reject
  intro c D W K w pal h P gn gf en ef dn df copies hH hP d
  exact h.overspend P gn gf en ef (fun _ a b => reject a b dn df copies hH hP) d

end BX.Tag.Probe.Batch
end
end

section
/- BXOAITagAllocFinal with local scopes grouped. -/
/- Adapted from BSD/P7/Graph/Mix 152–171 and Allocation 290–314 in OpenAI/math,
0364b3e06d1c3b91010358658966a9ae79491f15. Apache-2.0, original sources
and licence retained locally. The two graphs share a single actual
source profile and a single source energy estimate. No assumption
of a preconstructed bipartite object or of guardedness is needed. -/

noncomputable section
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open Set MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}


namespace TagFront

variable (s : TagFront S T bad R L X C W H δ)
def data {A : ℝ} (ha : A ≤ W) (ht : s.Outgoing) (hp : s.SourceEnergy)
    (hq : s.SinkEnergy) : ProfileData A (s.bip ht) where
  F := F
  H := H
  H_pos := s.b.h0
  P := S.tagP
  regular_P := S.tag_regP
  apart_P i _ _ h := (S.tag_apartP i h).inf_eq (S.tag_regP _).nonneg (S.tag_regP _).nonneg
  mu_P := S.tag_muP
  mu_P_lt y := (s.smallP y).trans_lt (by norm_num)
  cost_P y := ⟨S.ρ y, (S.pos _).le, s.P_support y, s.costP hp ha y⟩
  Q := T.tagSink H
  regular_Q := s.tag_regQ
  apart_Q j _ _ h :=
    (((T.tag_apartQ j h).smul_left _).smul_right _).inf_eq (s.tag_regQ _).nonneg (s.tag_regQ _).nonneg
  mu_Q_lt z := (s.smallQ z).trans_lt (by norm_num)
  sum_nu_Q j := (sink_nu_sum j).ge
  cost_Q := s.costQ hq
  apart_edge y z _ := ((s.apart y z).smul_right _).inf_eq (S.tag_regP _).nonneg (s.tag_regQ _).nonneg
  mu_edge y z _ := (add_le_add (s.smallP y) (s.smallQ z)).trans_lt (by norm_num)
  guarded := s.guarded (s.bip ht) rfl


end TagFront
end CurveBSD.BSD.P7.Graph

open CurveBSD.BSD
open P7 P7.Graph Filter

namespace BX.Tag.Probe.Batch

variable {p : Plan} {n : ℕ} {c D W K A : ℝ} {w : Fin p.u → ℝ}
    {pal : Palette p n c}

/-- The two diagrams require only one source bound. -/
structure Fits (h : Fees p n c D W K A w) (P : Layout pal D) : Prop where
  src : (h.near_front P).SourceEnergy
  near : (h.near_front P).SinkEnergy
  far : (h.far_front P).SinkEnergy
  row_near : (h.near_front P).Outgoing
  row_far : (h.far_front P).Outgoing

theorem allocation_of_fits (hng : NoGraph) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p : Plan, ∀ᶠ n : ℕ in atTop,
      ∀ {c D W K : ℝ} {w : Fin p.u → ℝ} {pal : Palette p n c}
        (h : Fees p n c D W K A w) (P : Layout pal D),
      Fits h P → ∀ d : Responses P, ∃ i, 0 < p.e n i ∧ ∃ z, p.vel n <
        overhead p D * (p.X n ^ p.α p.star) * p.fee n i * ‖d.a i z‖ := by
  obtain ⟨A,hA,hn⟩ := allocation_of_noGraph hng
  refine ⟨A,hA,fun p => ?_⟩
  filter_upwards [hn p] with n reject
  intro c D W K w pal h P g
  exact reject h P ((h.near_front P).bip g.row_near) ((h.far_front P).bip g.row_far)
    rfl rfl ((h.near_front P).data h.allowance g.row_near g.src g.near)
    ((h.far_front P).data h.allowance g.row_far g.src g.far) (copies p n) rfl rfl

end BX.Tag.Probe.Batch
end
end

section
/- BXOAITagBan with local scopes grouped. -/
open CurveBSD.BSD
open P2 P7 P7.Graph NumberField Filter
noncomputable section

namespace BX.Tag.Probe

def Cells : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {p : Plan} {n : ℕ} {c D W A : ℝ} {w : Fin p.u → ℝ}
    (h : Batch.Fees p n c D W K A w) {pal : Palette p n c} (P : Layout pal D),
    Batch.Fits h P

theorem ban_of_cells (hng : NoGraph) (hc : Cells) : Ban := by
  obtain ⟨K,hK,fit⟩ := hc
  obtain ⟨A,hA,ha⟩ := Batch.allocation_of_fits hng
  refine ⟨K,A,hK,hA,fun p => ?_⟩
  filter_upwards [ha p] with n reject
  intro c D W w _ h pal P d hd
  obtain ⟨i,hi,z,hz⟩ := reject h P (fit h P) d
  exact (hd i hi z).not_gt hz

theorem via_cells (H : Curve) (hng : NoGraph) (hc : Cells) : BX.target :=
  from_curve H (ban_of_cells hng hc)

end BX.Tag.Probe
end
end

section
/- BXOAITagModel with local scopes grouped. -/
open CurveBSD.BSD
open Common NumberField CategoryTheory
noncomputable section
namespace BX.Tag.Actual
open Frob

abbrev groupModel : GS ℚ := Cubic.grp rational

theorem dimension : groupModel.dim = 1 := Cubic.dim rational

theorem prime_ne {q : Nat.Primes} (h : 23 < q.val) :
    (⟨5,by decide⟩ : Nat.Primes) ≠ (ratPlace q).p := by
  intro e
  have : 5 = q.val := congrArg Subtype.val e
  omega

private theorem grp_congr {K : Type} [Field K] {V W : WeierstrassCurve K}
    [V.IsElliptic] [W.IsElliptic] (h : V = W) : Cubic.grp V = Cubic.grp W := by
  subst W
  rfl


end BX.Tag.Actual
end
end

section
/- BXOAITagTate with local scopes grouped. -/
noncomputable section
open CurveBSD.BSD
open P2 NumberField Module
open scoped TensorProduct
namespace BX.Tag.Probe

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable [Algebra ℚ_[5] ℂ] {T : Type} [AddCommGroup T] [Module ℤ_[5] T] [Module.Free ℤ_[5] T]
  [Module.Finite ℤ_[5] T] [TopologicalSpace T] [IsModuleTopology ℤ_[5] T]

theorem curve_of_tate
    (A : GQ →* Module.End ℤ_[5] T)
    (h2 : Module.finrank ℤ_[5] T = 2)
    (hc : Continuous fun x : GQ × T => A x.1 x.2)
    (hω : ∃ b : (ℚ_[5] ⊗[ℤ_[5]] T) ≃ₗ[ℚ_[5]] ((ℚ_[5] ⊗[ℤ_[5]] T) →ₗ[ℚ_[5]] ℚ_[5]), (∀ x, b x x = 0) ∧
      ∀ g x y, b ((A g).baseChange ℚ_[5] x) ((A g).baseChange ℚ_[5] y) =
        algebraMap ℤ_[5] ℚ_[5] (Common.cyc ℚ (⟨5,by decide⟩ : Nat.Primes) g).val * b x y)
    (ht : ∀ q : Nat.Primes, 23 < q.val →
      LinearMap.trace ℂ _ (((A (ratPlace q).arithFrob).baseChange ℚ_[5]).baseChange ℂ) =
        (BX.A q : ℂ))
    (hi : ∀ q : Nat.Primes, 23 < q.val → (ratPlace q).inertia ≤ A.ker) :
    Curve := by
  let e := finBasisOfFinrankEq ℤ_[5] T h2
  let j := (algebraMap ℚ_[5] ℂ).comp (algebraMap ℤ_[5] ℚ_[5])
  have hj : Function.Injective j :=
    (algebraMap ℚ_[5] ℂ).injective.comp (IsFractionRing.injective ℤ_[5] ℚ_[5])
  have H := BX.Five.matrix_data (Fintype.card_fin 2) e A
    (fun g => algebraMap ℤ_[5] ℚ_[5] (Common.cyc ℚ (⟨5,by decide⟩ : Nat.Primes) g).val) hω
  refine ⟨BX.Five.actMatrix e A, BX.Five.continuous_actMatrix e A hc, ?_, ?_, ?_⟩
  · intro g
    exact hj (H g).2
  · intro q hq
    apply hj
    rw [map_intCast]
    exact (H _).1.symm.trans (ht q hq)
  · intro q hq g hg
    let l := (LinearMap.toMatrixAlgEquiv e).toAlgHom.toRingHom.toMonoidHom
    change l (A g) = 1
    rw [MonoidHom.mem_ker.mp (hi q hq hg), map_one]

end BX.Tag.Probe
end
end

section
/- BXOAITagTateData with local scopes grouped. -/
open CurveBSD
open BSD BSD.Common NumberField
open scoped BSD.ModuleTop TensorProduct
noncomputable section

namespace BX.Tag.Actual
open BX.Frob
def fivePlace : Nat.Primes := ⟨5, by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev modAt (G : GS ℚ) (p : Nat.Primes) : Module ℤ_[p] (G.Tp p) := inferInstance
private theorem freeAt (G : GS ℚ) [G.IsAV] (p : Nat.Primes) :
    Module.Free ℤ_[p] (G.Tp p) := inferInstance
private theorem finiteAt (G : GS ℚ) [G.IsAV] (p : Nat.Primes) :
    Module.Finite ℤ_[p] (G.Tp p) := inferInstance
private theorem topAt (G : GS ℚ) [G.IsAV] (p : Nat.Primes) :
    IsModuleTopology ℤ_[p] (G.Tp p) := inferInstance

local instance : Module ℤ_[fivePlace] (groupModel.Tp fivePlace) := modAt groupModel fivePlace

theorem finrank_five : Module.finrank ℤ_[fivePlace] (groupModel.Tp fivePlace) = 2 := by
  rw [groupModel.finrank_Tp fivePlace,dimension,mul_one]

theorem continuous_five :
    Continuous fun x : GalAbs ℚ × groupModel.Tp fivePlace => groupModel.ρT fivePlace x.1 x.2 :=
  (groupModel.TpRep fivePlace).cont

theorem reduce_to_tate [Algebra ℚ_[fivePlace] ℂ]
    (hω : ∃ b : groupModel.Vp fivePlace ≃ₗ[ℚ_[fivePlace]] (groupModel.Vp fivePlace →ₗ[ℚ_[fivePlace]] ℚ_[fivePlace]),
      (∀ x, b x x = 0) ∧
      ∀ g x y, b (groupModel.ρV fivePlace g x) (groupModel.ρV fivePlace g y) =
        algebraMap ℤ_[fivePlace] ℚ_[fivePlace] (cyc ℚ fivePlace g).val * b x y)
    (ht : ∀ q : Nat.Primes, 23 < q.val →
      LinearMap.trace ℂ _ (groupModel.ρVC fivePlace (ratPlace q).arithFrob) = (BX.A q:ℂ))
    (hi : ∀ q : Nat.Primes, 23 < q.val → (ratPlace q).inertia ≤ (groupModel.ρT fivePlace).ker) :
    Probe.Curve := by
  letI : Module ℤ_[5] (groupModel.Tp fivePlace) :=
    modAt groupModel fivePlace
  letI : Module.Free ℤ_[5] (groupModel.Tp fivePlace) :=
    freeAt groupModel fivePlace
  letI : Module.Finite ℤ_[5] (groupModel.Tp fivePlace) :=
    finiteAt groupModel fivePlace
  letI : IsModuleTopology ℤ_[5] (groupModel.Tp fivePlace) :=
    topAt groupModel fivePlace
  letI : Algebra ℚ_[5] ℂ := inferInstanceAs (Algebra ℚ_[fivePlace] ℂ)
  exact Probe.curve_of_tate (groupModel.ρT fivePlace) finrank_five continuous_five hω ht hi
end BX.Tag.Actual
end
end
section FiniteCurve
section
/- Apache-2.0. The square, finite residue field descent and uniformizer arguments adapt
   Common/Neron/Impl/SpecializationImpl.lean, lines 104–110 and 230–262, at 0364b3e06.
   We lift torsion from smooth fibres and use finite cardinalities. -/

noncomputable section
open CurveBSD
open BSD BSD.Common IsLocalRing Function
open scoped BSD.LocalIntAlgebra BSD.LocalNorm

namespace BX.Tag.Short

theorem tate_map_bijective {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (ℓ : Nat.Primes) (f : U →+ V) (h : ∀ n : ℕ, Bijective (ntors.map (ℓ.val ^ n) f)) :
    Bijective (Tate.map (p := ℓ) f) := by
  have inj (n : ℕ) (x y : U) (hx : ℓ.val^n • x = 0) (hy : ℓ.val^n • y = 0)
      (he : f x = f y) : x = y := by
    have hh : (⟨x,hx⟩ : ntors U (ℓ.val ^ n)) = ⟨y,hy⟩ :=
      (h n).injective (Subtype.ext he)
    exact congrArg Subtype.val hh
  constructor
  · intro x y eq
    exact Tate.ext (fun n => inj n (x n) (y n) (x.pow_smul n) (y.pow_smul n)
      (congrArg (fun z : Tate ℓ V => z n) eq))
  · intro y
    have ex (n : ℕ) : ∃ x : U, ℓ.val ^ n • x = 0 ∧ f x = y n := by
      obtain ⟨x,hx⟩ := (h n).surjective ⟨y n,y.pow_smul n⟩
      exact ⟨x,ntors.smul_val x,congrArg Subtype.val hx⟩
    choose x hx hxy using ex
    have hx0 : x 0 = 0 := by simpa using hx 0
    have hs (n : ℕ) : ℓ.val • x (n+1) = x n := by
      refine inj n _ _ ?_ (hx n) ?_
      · rw [← mul_smul, ← pow_succ, hx]
      · rw [map_nsmul, hxy, hxy, Tate.step]
    exact ⟨⟨x,hx0,hs⟩,Tate.ext hxy⟩

theorem torsion_sandwich {T U V : Type*} [AddCommGroup T] [AddCommGroup U] [AddCommGroup V]
    (i : T →+ U) (s : T →+ V) (n : ℕ) [Finite (ntors U n)]
    (hi : Injective i) (hs : Surjective (ntors.map n s))
    (hc : Nat.card (ntors U n) = Nat.card (ntors V n)) :
    Bijective (ntors.map n i) ∧ Bijective (ntors.map n s) := by
  have hin : Injective (ntors.map n i) :=
    fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  let : Finite (ntors T n) := Finite.of_injective _ hin
  have ce : Nat.card (ntors T n) = Nat.card (ntors U n) :=
    le_antisymm (Nat.card_le_card_of_injective _ hin)
      (hc.le.trans (Nat.card_le_card_of_surjective _ hs))
  exact ⟨(Nat.bijective_iff_injective_and_card _).mpr ⟨hin,ce⟩,
    (Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,ce.trans hc⟩⟩

section Local
local instance specialised_tower {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (E : IntermediateField F (AlgebraicClosure F)) :
    IsScalarTower (LocalInt F) (LocalInt E) (LocalInt (AlgebraicClosure F)) :=
  LocalInt.scalarTower_trans F E (AlgebraicClosure F)

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

variable (X : GS (LocalInt F))

def reduce (E : Type) [NormedField E] [IsUltrametricDist E] [NormedAlgebra F E] :
    X.pts (LocalInt E) →+ (X.bc (residue (LocalInt F))).pts (LocalRes E) :=
  X.map (residue (LocalInt E)) rfl

lemma point_square {R S T U V : Type} [CommRing R] [CommRing S] [CommRing T]
    [CommRing U] [CommRing V] (Y : GS R) {s : R →+* S} {t : R →+* T}
    {u : R →+* U} {v : R →+* V} {i : S →+* T} {j : T →+* V} {k : S →+* U} {l : U →+* V}
    (hi : i.comp s = t) (hj : j.comp t = v) (hk : k.comp s = u) (hl : l.comp u = v)
    (he : j.comp i = l.comp k) (x : Y.pt s) :
    Y.map j hj (Y.map i hi x) = Y.map l hl (Y.map k hk x) := by
  rw [GS.map_map,GS.map_map]
  exact Y.map_congr he x

lemma reduce_extend (E : IntermediateField F (AlgebraicClosure F)) (x : X.pts (LocalInt E)) :
    reduce X (AlgebraicClosure F) (X.extend (LocalInt E) (LocalInt (AlgebraicClosure F)) x) =
      (X.bc (residue (LocalInt F))).extend (LocalRes E) (LocalRes (AlgebraicClosure F)) (reduce X E x) := by
  let j := IsScalarTower.toAlgHom (LocalRes F) (LocalRes E) (LocalRes (AlgebraicClosure F))
  have hj : j.toRingHom.comp ((algebraMap (LocalRes F) _).comp (residue (LocalInt F))) =
      (algebraMap (LocalRes F) (LocalRes (AlgebraicClosure F))).comp (residue (LocalInt F)) := by
    exact RingHom.ext fun z => j.commutes (residue (LocalInt F) z)
  change X.map (residue (LocalInt (AlgebraicClosure F))) rfl _ = X.map j.toRingHom hj (X.map (residue (LocalInt E)) rfl _)
  exact point_square X (IsScalarTower.toAlgHom (LocalInt F) (LocalInt E)
    (LocalInt (AlgebraicClosure F))).comp_algebraMap (j := residue (LocalInt (AlgebraicClosure F))) rfl
    (k := residue (LocalInt E)) rfl hj rfl x

lemma finite_lift [X.IsSmooth] (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (n : ℕ) (hn : (n : LocalRes F) ≠ 0)
    (y : (X.bc (residue (LocalInt F))).pts (LocalRes E)) (hy : n • y = 0) :
    ∃ z, n • z = 0 ∧ reduce X E z = y := by
  let Y := X.bc (algebraMap (LocalInt F) (LocalInt E))
  obtain ⟨π,hπ⟩ := LocalFld.exists_uniformizer E
  have h := (LocalFld.span_eq_maximalIdeal E).mpr hπ
  have := isAdicComplete_principal_localInt π
    (by intro e; rw [e,map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm)
    ((LocalInt.mem_maximalIdeal_iff (x:=π)).mp (by rw [← h]; exact Ideal.mem_span_singleton_self _))
  have hu : IsUnit (n : LocalInt F) := (residue_ne_zero_iff_isUnit _).mp (by simpa)
  have hv : IsUnit (n : LocalInt E) := by simpa using hu.map (algebraMap _ (LocalInt E))
  exact (Neron.Congruence.residue_nsmul_lift Y π h hv 0 y ((map_zero _).trans hy.symm)).exists

theorem torsion_lift [X.IsSmooth] (_hb : (X.bc (residue (LocalInt F))).IsAV)
    (n : ℕ) (hn : (n : LocalRes F) ≠ 0) :
    Surjective (ntors.map n (reduce X (AlgebraicClosure F))) := by
  let B := X.bc (residue (LocalInt F))
  intro x
  let K := B.definitionField x.val
  letI : Algebra (LocalRes F) K := K.algebra'
  obtain ⟨y,hy⟩ := B.exists_definitionField x.val
  have : Finite K := Module.finite_of_finite (LocalRes F)
  obtain ⟨d,hd⟩ := LocalFld.exists_ur_res F (K : Set (LocalRes (AlgebraicClosure F)))
  let E := LocalFld.ur F d
  let g := IsScalarTower.toAlgHom (LocalRes F) (LocalRes E) (LocalRes (AlgebraicClosure F))
  let e := AlgEquiv.ofInjective g g.injective
  let v := K.val.codRestrict g.range (fun z => hd z.prop)
  let i := e.symm.toAlgHom.comp v
  have he : g.comp i = K.val := AlgHom.ext fun z =>
    congrArg Subtype.val (e.apply_symm_apply (v z))
  have hr : B.extend (LocalRes E) (LocalRes (AlgebraicClosure F)) (B.mapPts i y) = x.val := by
    change B.mapPts g _ = _
    rw [GS.mapPts_mapPts,he]
    exact hy
  have ht : n • B.mapPts i y = 0 := by
    apply B.extend_injective (LocalRes E) (LocalRes (AlgebraicClosure F))
    rw [map_nsmul,hr,ntors.smul_val,map_zero]
  obtain ⟨z,hz,hrz⟩ := finite_lift X E n hn (B.mapPts i y) ht
  refine ⟨⟨X.extend (LocalInt E) (LocalInt (AlgebraicClosure F)) z, ntors.mem_iff.mpr ?_⟩, Subtype.ext ?_⟩
  · rw [← map_nsmul,hz,map_zero]
  · rw [ntors.map_val,reduce_extend,hrz]
    exact hr

/- Apache-2.0. Equivariance at the residue field follows the specialization
   comparison in Common/Neron/Impl/SpecializationImpl.lean, 218–228, 290–314
   at 0364b3e06. We work only with the two maps on torsion. -/

lemma ntors_map_surj {T V : Type*} [AddCommGroup T] [AddCommGroup V] (n : ℕ)
    (f : T →+ V) (hf : Bijective f) : Surjective (ntors.map n f) := by
  intro z
  obtain ⟨x,hx⟩ := hf.surjective z.val
  refine ⟨⟨x, ntors.mem_iff.mpr (hf.injective ?_)⟩,Subtype.ext hx⟩
  rw [map_nsmul,hx,ntors.smul_val,map_zero]


def generic : X.pts (LocalInt (AlgebraicClosure F)) →+ (X.bc (algebraMap (LocalInt F) F)).pts (AlgebraicClosure F) :=
  X.map (algebraMap (LocalInt (AlgebraicClosure F)) (AlgebraicClosure F)) rfl

def spec : X.pts (LocalInt (AlgebraicClosure F)) →+ (X.bc (residue (LocalInt F))).pts (AlgebraicClosure (LocalRes F)) :=
  ((X.bc (residue (LocalInt F))).mapPts (IsAlgClosure.equiv (LocalRes F) (LocalRes (AlgebraicClosure F)) (AlgebraicClosure (LocalRes F))).toAlgHom).comp
    (reduce X (AlgebraicClosure F))

def action (σ : GalAbs F) : X.pts (LocalInt (AlgebraicClosure F)) →+ X.pts (LocalInt (AlgebraicClosure F)) :=
  X.mapPts (MulSemiringAction.toAlgHom (LocalInt F) (LocalInt (AlgebraicClosure F)) σ)

lemma generic_action (σ : GalAbs F) (x : X.pts (LocalInt (AlgebraicClosure F))) :
    generic X (action X σ x) = (X.bc (algebraMap (LocalInt F) F)).mapPts σ.toAlgHom (generic X x) := by
  let i := MulSemiringAction.toAlgHom (LocalInt F) (LocalInt (AlgebraicClosure F)) σ
  have h : σ.toAlgHom.toRingHom.comp
      ((algebraMap F (AlgebraicClosure F)).comp (algebraMap (LocalInt F) F)) =
        (algebraMap F (AlgebraicClosure F)).comp (algebraMap (LocalInt F) F) := by
    exact RingHom.ext fun z => σ.commutes (algebraMap (LocalInt F) F z)
  exact point_square X i.comp_algebraMap
    (j := algebraMap (LocalInt (AlgebraicClosure F)) (AlgebraicClosure F)) rfl (k := algebraMap (LocalInt (AlgebraicClosure F)) (AlgebraicClosure F)) rfl h rfl x

lemma reduce_action (σ : GalAbs F) (x : X.pts (LocalInt (AlgebraicClosure F))) :
    reduce X (AlgebraicClosure F) (action X σ x) = (X.bc (residue (LocalInt F))).mapPts (residueGal F σ).toAlgHom (reduce X (AlgebraicClosure F) x) := by
  let i := MulSemiringAction.toAlgHom (LocalInt F) (LocalInt (AlgebraicClosure F)) σ
  let j := (residueGal F σ).toAlgHom
  have h : j.toRingHom.comp ((algebraMap (LocalRes F) (LocalRes (AlgebraicClosure F))).comp (residue (LocalInt F))) =
      (algebraMap (LocalRes F) (LocalRes (AlgebraicClosure F))).comp (residue (LocalInt F)) := by
    exact RingHom.ext fun z => j.commutes (residue (LocalInt F) z)
  exact point_square X i.comp_algebraMap (j := residue (LocalInt (AlgebraicClosure F))) rfl
    (k := residue (LocalInt (AlgebraicClosure F))) rfl h (RingHom.ext (LocalInt.residue_smul σ)) x

lemma spec_inertia (σ : GalAbs F) (hσ : σ ∈ localInertia F) (x : X.pts (LocalInt (AlgebraicClosure F))) :
    spec X (action X σ x) = spec X x := by
  have h : residueGal F σ = 1 := by
    change σ ∈ (residueGal F).ker
    rwa [ker_residueGal]
  rw [spec,AddMonoidHom.comp_apply,reduce_action,h]
  refine congrArg _ ?_
  exact (X.bc (residue (LocalInt F))).mapPts_id (reduce X (AlgebraicClosure F) x)

lemma spec_frob (x : X.pts (LocalInt (AlgebraicClosure F))) :
    spec X (action X (localFrob F) x) =
      (X.bc (residue (LocalInt F))).frob.onPts (AlgebraicClosure (LocalRes F)) (spec X x) := by
  let e := IsAlgClosure.equiv (LocalRes F) (LocalRes (AlgebraicClosure F)) (AlgebraicClosure (LocalRes F))
  let τ := (residueGal F (localFrob F)).toAlgHom
  let f := algebraMap (LocalRes F) (AlgebraicClosure (LocalRes F))
  have h : e.toAlgHom.toRingHom.comp τ.toRingHom = (qfrob f).comp e.toAlgHom.toRingHom := by
    apply RingHom.ext
    intro y
    change e (localFrob F • y) = qfrob f (e y)
    rw [(isLocalArithFrob_iff_residue F _).mp (localFrob_spec F),map_pow,qfrob_apply]
  rw [spec,AddMonoidHom.comp_apply,reduce_action]
  exact point_square (X.bc (residue (LocalInt F))) τ.comp_algebraMap e.toAlgHom.comp_algebraMap e.toAlgHom.comp_algebraMap
    (qfrob_comp f) h (reduce X (AlgebraicClosure F) x)

lemma tate_sides [CharZero F] [X.IsSmooth] [X.Separated] (ℓ : Nat.Primes)
    (hℓ : (ℓ.val : (LocalRes F)) ≠ 0) (ha : (X.bc (algebraMap (LocalInt F) F)).IsAV) (hb : (X.bc (residue (LocalInt F))).IsAV) (hd : (X.bc (algebraMap (LocalInt F) F)).dim = (X.bc (residue (LocalInt F))).dim) :
    Bijective (Tate.map (p := ℓ) (generic X)) ∧ Bijective (Tate.map (p := ℓ) (spec X)) := by
  have hi : Injective (generic X) :=
    X.map_injective_sep Subtype.val_injective _
  have h (r : ℕ) :
      Bijective (ntors.map (ℓ.val ^ r) (generic X)) ∧
      Bijective (ntors.map (ℓ.val ^ r) (spec X)) := by
    let n := ℓ.val ^ r
    have hn : (n : (LocalRes F)) ≠ 0 := by rw [show n = ℓ.val ^ r from rfl, Nat.cast_pow]; exact pow_ne_zero _ hℓ
    have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ ℓ.prop.ne_zero)
    let : NeZero (n : F) := ⟨hnF⟩
    let : NeZero (n : (LocalRes F)) := ⟨hn⟩
    have := NeZero.of_faithfulSMul F (AlgebraicClosure F) n
    have := NeZero.of_faithfulSMul (LocalRes F) (AlgebraicClosure (LocalRes F)) n
    have hc : Nat.card (ntors ((X.bc (algebraMap (LocalInt F) F)).pts (AlgebraicClosure F)) n) =
        Nat.card (ntors ((X.bc (residue (LocalInt F))).pts (AlgebraicClosure (LocalRes F))) n) := by
      exact ((X.bc (algebraMap (LocalInt F) F)).card_ntors (algebraMap F (AlgebraicClosure F)) n).trans
        ((congrArg (fun d : ℕ => n ^ (2*d)) hd).trans
          ((X.bc (residue (LocalInt F))).card_ntors (algebraMap (LocalRes F) (AlgebraicClosure (LocalRes F))) n).symm)
    let : Finite (ntors ((X.bc (algebraMap (LocalInt F) F)).pts (AlgebraicClosure F)) n) := (X.bc (algebraMap (LocalInt F) F)).finite_ntors (algebraMap F (AlgebraicClosure F)) n
    refine torsion_sandwich (generic X) (spec X) n hi ?_ hc
    let e := IsAlgClosure.equiv (LocalRes F) (LocalRes (AlgebraicClosure F)) (AlgebraicClosure (LocalRes F))
    have he : Bijective ((X.bc (residue (LocalInt F))).mapPts e.toAlgHom) := by
      refine bijective_iff_has_inverse.mpr ⟨(X.bc (residue (LocalInt F))).mapPts e.symm.toAlgHom,fun z => ?_,fun z => ?_⟩ <;>
        simp [GS.mapPts_mapPts, GS.mapPts_id]
    exact (ntors_map_surj n _ he).comp (torsion_lift X hb n hn)
  exact ⟨tate_map_bijective ℓ _ fun r => (h r).1,tate_map_bijective ℓ _ fun r => (h r).2⟩

theorem specialize_tp [CharZero F] [X.IsSmooth] [X.Separated] (ℓ : Nat.Primes)
    (hℓ : (ℓ.val : (LocalRes F)) ≠ 0) (ha : (X.bc (algebraMap (LocalInt F) F)).IsAV) (hb : (X.bc (residue (LocalInt F))).IsAV) (hd : (X.bc (algebraMap (LocalInt F) F)).dim = (X.bc (residue (LocalInt F))).dim) :
    (∀ σ ∈ localInertia F, ∀ t, (X.bc (algebraMap (LocalInt F) F)).ρT ℓ σ t = t) ∧
      ∃ e : (X.bc (algebraMap (LocalInt F) F)).Tp ℓ ≃ₗ[ℤ_[ℓ]] (X.bc (residue (LocalInt F))).Tp ℓ, ∀ t,
        e ((X.bc (algebraMap (LocalInt F) F)).ρT ℓ (localFrob F) t) = (X.bc (residue (LocalInt F))).frob.onTp ℓ (e t) := by
  obtain ⟨h₁,h₂⟩ := tate_sides X ℓ hℓ ha hb hd
  let u := LinearEquiv.ofBijective (Tate.map (p := ℓ) (generic X)) h₁
  let v := LinearEquiv.ofBijective (Tate.map (p := ℓ) (spec X)) h₂
  have act (σ : GalAbs F) (x : Tate ℓ (X.pts (LocalInt (AlgebraicClosure F)))) :
      (X.bc (algebraMap (LocalInt F) F)).ρT ℓ σ (u x) = u (Tate.map (action X σ) x) :=
    Tate.ext fun n => (generic_action X σ (x n)).symm
  constructor
  · intro σ hσ t
    obtain ⟨x,rfl⟩ := u.surjective t
    rw [act]
    apply congrArg u
    apply v.injective
    exact Tate.ext fun n => spec_inertia X σ hσ (x n)
  · refine ⟨u.symm.trans v,fun t => ?_⟩
    obtain ⟨x,rfl⟩ := u.surjective t
    rw [act,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact Tate.ext fun n => spec_frob X (x n)

end Local
end BX.Tag.Short
end
end

section
open CurveBSD.BSD.Common
open CategoryTheory

namespace BX.Tag.Short

private theorem det_sub_id {R V : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (b : Module.Basis (Fin 2) R V) (f : V →ₗ[R] V) :
    LinearMap.det (f - LinearMap.id) =
      LinearMap.det f - LinearMap.trace R V f + 1 := by
  rw [← LinearMap.det_toMatrix b (f - LinearMap.id), ← LinearMap.det_toMatrix b f,
    LinearMap.trace_eq_matrix_trace R b, map_sub, LinearMap.toMatrix_id]
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp
  ring

/-- The two degrees of Frobenius and its difference with the identity
determine the integral Tate trace for an elliptic curve over a finite field. -/
theorem finite_det_trace {k : Type} [Field k] [Finite k] (B : GS k) [B.IsAV]
    (hB : B.dim = 1) (ℓ : Nat.Primes) [NeZero (ℓ.val : k)] :
    LinearMap.det (B.frob.onTp ℓ) = (Nat.card k : ℤ_[ℓ]) ∧
      LinearMap.trace ℤ_[ℓ] _ (B.frob.onTp ℓ) =
        (Nat.card k : ℤ_[ℓ]) + 1 - (Nat.card (B.pts k) : ℤ_[ℓ]) := by
  obtain ⟨d⟩ := GS.nonempty_avWeil B
  have hd : LinearMap.det (B.frob.onTp ℓ) = (Nat.card k : ℤ_[ℓ]) := by
    apply IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]
    rw [map_natCast, ← LinearMap.det_baseChange]
    change LinearMap.det (GS.onVpEnd ℓ B.arith) = _
    rw [(d.isRealization_Vp ℓ).det d.toAVDegree, d.deg_arith, hB, pow_one, map_natCast]
  have hl : LinearMap.det (B.lang.onTp ℓ) = (Nat.card (B.pts k) : ℤ_[ℓ]) := by
    apply IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]
    rw [map_natCast, ← LinearMap.det_baseChange]
    change LinearMap.det (GS.onVpEnd ℓ (CategoryTheory.End.of B.lang)) = _
    rw [(d.isRealization_Vp ℓ).det d.toAVDegree, d.deg_lang, map_natCast]
  have h₂ : Module.finrank ℤ_[ℓ] (B.Tp ℓ) = 2 := by
    rw [B.finrank_Tp ℓ, hB, mul_one]
  let b := Module.finBasisOfFinrankEq ℤ_[ℓ] (B.Tp ℓ) h₂
  rw [GS.lang, GS.onTp_sub, GS.onTp_id, det_sub_id b, hd] at hl
  refine ⟨hd, ?_⟩
  rw [← hl]
  ring

end BX.Tag.Short
end

section
/- Apache-2.0. The prolongation argument adapts BSD/Common/GS/Res.lean
   lines 29–55 and the inertia calculation in BSD/Common/AVEuler.lean
   lines 163–171 at 0364b3e06. Here the local input is the smooth model
   itself, and the two invariants are transported over the integral ring. -/

open CurveBSD
open BSD BSD.Common NumberField IsLocalRing
noncomputable section

namespace BX.Tag.Short

private theorem intertwining_invariants
    {R U V : Type} [CommRing R] [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (e : U ≃ₗ[R] V)
    (f : Module.End R U) (g : Module.End R V) (h : ∀ t, e (f t) = g (e t)) :
    LinearMap.det f = LinearMap.det g ∧
    LinearMap.trace R U f = LinearMap.trace R V g := by
  have hc : e.conj f = g := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply, h, e.apply_symm_apply]
  rw [← hc]
  exact ⟨(LinearMap.det_conj f e).symm, (LinearMap.trace_conj' f e).symm⟩

private theorem prolongation (G : GS ℚ) [G.IsAV] (ℓ : Nat.Primes) (v : FPlace ℚ) :
    ∃ j : G.Tp ℓ ≃ₗ[ℤ_[ℓ]] (G.bc (algebraMap ℚ v.Completion)).Tp ℓ,
      ∀ (σ : GalAbs v.Completion) (t : G.Tp ℓ),
        j (G.ρT ℓ (v.loc σ) t) =
          (G.bc (algebraMap ℚ v.Completion)).ρT ℓ σ (j t) := by
  have hb : Function.Bijective (Tate.map (p := ℓ) (G.mapPts v.prolong)) := by
    apply tate_map_bijective
    intro n
    have : NeZero (ℓ.val : AlgebraicClosure ℚ) := ⟨Nat.cast_ne_zero.mpr ℓ.prop.ne_zero⟩
    have : NeZero ((ℓ.val ^ n : ℕ) : AlgebraicClosure ℚ) := by
      rw [Nat.cast_pow]
      infer_instance
    exact G.bijective_ntors_map v.prolong.toRingHom v.prolong.comp_algebraMap (ℓ.val ^ n)
  exact ⟨LinearEquiv.ofBijective _ hb,
    fun σ t => Tate.ext fun n => GS.mapPts_galRestrict v.prolong G σ (t n)⟩

private theorem from_specialization (G : GS ℚ) [G.IsAV] (ℓ : Nat.Primes)
    (v : FPlace ℚ) (A : GS v.Completion) (B : GS (LocalRes v.Completion))
    (hA : A = G.bc (algebraMap ℚ v.Completion))
    (h : (∀ σ ∈ localInertia v.Completion, ∀ t, A.ρT ℓ σ t = t) ∧
      ∃ e : A.Tp ℓ ≃ₗ[ℤ_[ℓ]] B.Tp ℓ,
        ∀ t, e (A.ρT ℓ (localFrob v.Completion) t) = B.frob.onTp ℓ (e t)) :
    v.inertia ≤ (G.ρT ℓ).ker ∧
    LinearMap.det (G.ρT ℓ v.arithFrob) = LinearMap.det (B.frob.onTp ℓ) ∧
    LinearMap.trace ℤ_[ℓ] _ (G.ρT ℓ v.arithFrob) =
      LinearMap.trace ℤ_[ℓ] _ (B.frob.onTp ℓ) := by
  subst A
  obtain ⟨hi,e,he⟩ := h
  obtain ⟨j,hj⟩ := prolongation G ℓ v
  constructor
  · rintro _ ⟨σ,hσ,rfl⟩
    rw [MonoidHom.mem_ker]
    apply LinearMap.ext
    intro t
    apply j.injective
    exact (hj σ t).trans (hi σ hσ (j t))
  · apply intertwining_invariants (j.trans e)
    intro t
    exact (congrArg e (hj (localFrob v.Completion) t)).trans (he (j t))

open AlgebraicGeometry in
theorem cubic_transport (G : GS ℚ) [G.IsAV] (ℓ : Nat.Primes) (v : FPlace ℚ)
    (V : WeierstrassCurve (LocalInt v.Completion)) [V.IsElliptic]
    (hℓ : (ℓ.val : LocalRes v.Completion) ≠ 0)
    (hV : Cubic.grp (V.map (algebraMap _ v.Completion)) =
      G.bc (algebraMap ℚ v.Completion)) :
    let B := Cubic.grp (V.map (residue (LocalInt v.Completion)))
    v.inertia ≤ (G.ρT ℓ).ker ∧
    LinearMap.det (G.ρT ℓ v.arithFrob) = LinearMap.det (B.frob.onTp ℓ) ∧
    LinearMap.trace ℤ_[ℓ] _ (G.ρT ℓ v.arithFrob) =
      LinearMap.trace ℤ_[ℓ] _ (B.frob.onTp ℓ) := by
  let X := Cubic.grp V
  let A := Cubic.grp (V.map (algebraMap _ v.Completion))
  let B := Cubic.grp (V.map (residue (LocalInt v.Completion)))
  have hs := (Cubic.space_good V).1
  letI : X.IsSmooth := ⟨(Cubic.space V).model, SmoothOfRelativeDimension.smooth 1 _⟩
  letI : X.Separated := ⟨(Cubic.space V).model,
    inferInstanceAs (IsSeparated (Cubic.space V).scheme.hom)⟩
  have hd : A.dim = B.dim :=
    (Cubic.dim (V.map (algebraMap _ v.Completion))).trans
      (Cubic.dim (V.map (residue (LocalInt v.Completion)))).symm
  exact from_specialization G ℓ v A B hV
    (specialize_tp (F := v.Completion) X ℓ hℓ
      (Cubic.isAV (V.map (algebraMap _ v.Completion)))
      (Cubic.isAV (V.map (residue (LocalInt v.Completion)))) hd)

end BX.Tag.Short
end
end

section
open CurveBSD.BSD
open P7 P2 NumberField Filter
open scoped Matrix Topology

namespace BX.Tag.Short
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem coincide_on_frob {B : Type} [CommMonoid B] [TopologicalSpace B] [T2Space B]
    (f h : GQ →* B) (hf : Continuous f) (hh : Continuous h)
    (hp : ∀ q : Nat.Primes, 23 < q.val →
      f (ratPlace q).arithFrob = h (ratPlace q).arithFrob) (g : GQ) : f g = h g := by
  by_contra hn
  have hz : {x : GQ | f (g*x) ≠ h (g*x)} ∈ 𝓝 (1 : GQ) := by
    have u : Continuous fun x : GQ => g * x := continuous_const.mul continuous_id
    apply (isClosed_eq (hf.comp u) (hh.comp u)).isOpen_compl.mem_nhds
    change f (g*1) ≠ h (g*1)
    simpa only [mul_one] using hn
  obtain ⟨A,hA⟩ := GalAbs.exists_quotient_ker_subset hz
  letI : NumberField A := NumberField.of_module_finite ℚ _
  letI : IsGalois ℚ A := A.isGalois
  letI := Places.canonical A
  have hbig : ∀ᶠ v : FPlace A in cofinite, 23 < v.p.val := by
    change {v : FPlace A | 23 < v.p.val}ᶜ.Finite
    apply (P1.finite_place_log_le A (Real.log 23)).subset
    intro v hv
    change Real.log (v.p.val:ℝ) ≤ Real.log 23
    apply Real.log_le_log
    · exact_mod_cast v.p.property.pos
    · exact_mod_cast le_of_not_gt (show ¬ 23 < v.p.val from hv)
  obtain ⟨v,hv,hur,hv23⟩ :=
    ((P1.frequently_frobOver_eq (GalAbs.quotient A.val g)).and_eventually
      ((P1.unram_places A).and hbig)).exists
  obtain ⟨i,hi⟩ := FPlace.exists_over _ v.below_rat
  obtain ⟨σ,hσ⟩ := GalAbs.quotient_conj i A.val
  obtain ⟨t,rfl⟩ := GalAbs.quotient_surjective A.val σ
  let a := (ratPlace v.p).arithFrob
  have he : GalAbs.quotient A.val (t * a * t⁻¹) = GalAbs.quotient A.val g := by
    rw [map_mul,map_mul,map_inv,← hσ]
    have hi' : ((ratPlace v.p).over i).ramificationIdx ℚ = 1 := by rw [hi,hur]
    exact ((ratPlace v.p).quotient_arithFrob_of_unramified i hi').trans
      (by rw [hi,hv])
  have hk : g⁻¹ * (t * a * t⁻¹) ∈ (GalAbs.quotient A.val).ker := by
    change GalAbs.quotient A.val (g⁻¹ * (t * a * t⁻¹)) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hc (u : GQ →* B) : u (t * a * t⁻¹) = u a := by
    rw [map_mul, map_mul, mul_comm (u t), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  apply hA hk
  change f (g * (g⁻¹ * (t * a * t⁻¹))) = h (g * (g⁻¹ * (t * a * t⁻¹)))
  rw [mul_inv_cancel_left, hc, hc]
  exact hp v.p hv23

theorem global_det (ρ : GQ →* Design.M ℤ_[5]) (hc : Continuous ρ)
    (hd : ∀ q : Nat.Primes, 23 < q.val →
      (ρ (ratPlace q).arithFrob).det = (q.val:ℤ_[5])) :
    ∀ g, (ρ g).det = (Common.cyc ℚ ⟨5,by decide⟩ g).val := by
  let χ : GQ →* ℤ_[5] := Units.coeHom _ |>.comp (Common.cyc ℚ ⟨5,by decide⟩)
  refine coincide_on_frob (Matrix.detMonoidHom.comp ρ) χ hc.matrix_det
    (Units.continuous_val.comp (Common.cyc_continuous ℚ _)) ?_
  intro q hq
  have neq : (ratPlace q).p ≠ (⟨5, by decide⟩ : Nat.Primes) := by
    intro he
    have : q.val = 5 := congrArg Subtype.val he
    omega
  exact (hd q hq).trans (Common.cyc_arithFrob (ratPlace q) neq).symm

end BX.Tag.Short

open Module
namespace BX.Tag.Short
local instance fiveFactB : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem from_tate_integral {T : Type} [AddCommGroup T] [Module ℤ_[5] T]
    [Module.Free ℤ_[5] T] [Module.Finite ℤ_[5] T] [TopologicalSpace T]
    [IsModuleTopology ℤ_[5] T] (A : GQ →* Module.End ℤ_[5] T)
    (h2 : Module.finrank ℤ_[5] T = 2)
    (hc : Continuous fun x : GQ × T => A x.1 x.2)
    (hm : ∀ q : Nat.Primes, 23 < q.val →
      LinearMap.det (A (ratPlace q).arithFrob) = (q.val:ℤ_[5]) ∧
      LinearMap.trace ℤ_[5] _ (A (ratPlace q).arithFrob) = (BX.A q:ℤ_[5]))
    (hi : ∀ q : Nat.Primes, 23 < q.val → (ratPlace q).inertia ≤ A.ker) :
    Probe.Curve := by
  let e := finBasisOfFinrankEq ℤ_[5] T h2
  have cont := BX.Five.continuous_actMatrix e A hc
  refine ⟨BX.Five.actMatrix e A, cont, global_det _ cont ?_, ?_, ?_⟩
  · intro q hq
    change (LinearMap.toMatrix e e (A (ratPlace q).arithFrob)).det = _
    rw [LinearMap.det_toMatrix]
    exact (hm q hq).1
  · intro q hq
    rw [← (hm q hq).2, LinearMap.trace_eq_matrix_trace ℤ_[5] e]
    rfl
  · intro q hq g hg
    let l := (LinearMap.toMatrixAlgEquiv e).toAlgHom.toRingHom.toMonoidHom
    change l (A g) = 1
    rw [MonoidHom.mem_ker.mp (hi q hq hg), map_one]

noncomputable section
open CurveBSD Common Actual

private abbrev modAt (G : GS ℚ) (p : Nat.Primes) : Module ℤ_[p] (G.Tp p) := inferInstance
private theorem freeAt (G : GS ℚ) [G.IsAV] (p : Nat.Primes) :
    Module.Free ℤ_[p] (G.Tp p) := inferInstance
private theorem finiteAt (G : GS ℚ) [G.IsAV] (p : Nat.Primes) :
    Module.Finite ℤ_[p] (G.Tp p) := inferInstance
private theorem topAt (G : GS ℚ) [G.IsAV] (p : Nat.Primes) :
    IsModuleTopology ℤ_[p] (G.Tp p) := inferInstance

local instance : Module ℤ_[fivePlace] (groupModel.Tp fivePlace) := modAt groupModel fivePlace

theorem from_actual (hm : ∀ q : Nat.Primes, 23 < q.val →
      LinearMap.det (groupModel.ρT fivePlace (ratPlace q).arithFrob) = (q.val:ℤ_[fivePlace]) ∧
      LinearMap.trace ℤ_[fivePlace] _ (groupModel.ρT fivePlace (ratPlace q).arithFrob) =
        (BX.A q:ℤ_[fivePlace]))
    (hi : ∀ q : Nat.Primes, 23 < q.val →
      (ratPlace q).inertia ≤ (groupModel.ρT fivePlace).ker) :
    Probe.Curve := by
  letI : Module ℤ_[5] (groupModel.Tp fivePlace) :=
    modAt groupModel fivePlace
  letI : Module.Free ℤ_[5] (groupModel.Tp fivePlace) :=
    freeAt groupModel fivePlace
  letI : Module.Finite ℤ_[5] (groupModel.Tp fivePlace) :=
    finiteAt groupModel fivePlace
  letI : IsModuleTopology ℤ_[5] (groupModel.Tp fivePlace) :=
    topAt groupModel fivePlace
  exact from_tate_integral (groupModel.ρT fivePlace) finrank_five continuous_five hm hi

end
end BX.Tag.Short
end

section
/- Apache-2.0. The point equivalence below follows the field-change argument in
   BSD/Comparator/Elliptic/Factors.lean, lines 95–106 at 0364b3e06.
   Here we count points directly, without a choice of minimal equation. -/

open CurveBSD
open BSD BSD.Common NumberField IsLocalRing
noncomputable section

namespace BX.Tag.Short

open BX.Frob BX.Tag.Actual

private theorem integral_data (G : GS ℚ) [G.IsAV] (ℓ : Nat.Primes) (v : FPlace ℚ)
    (V : WeierstrassCurve (LocalInt v.Completion)) [V.IsElliptic]
    (hℓ : (ℓ.val : LocalRes v.Completion) ≠ 0)
    (hV : Cubic.grp (V.map (algebraMap _ v.Completion)) =
      G.bc (algebraMap ℚ v.Completion)) :
    let B := Cubic.grp (V.map (residue (LocalInt v.Completion)))
    v.inertia ≤ (G.ρT ℓ).ker ∧
    LinearMap.det (G.ρT ℓ v.arithFrob) = (Nat.card (LocalRes v.Completion) : ℤ_[ℓ]) ∧
    LinearMap.trace ℤ_[ℓ] _ (G.ρT ℓ v.arithFrob) =
      (Nat.card (LocalRes v.Completion) : ℤ_[ℓ]) + 1 -
        (Nat.card (B.pts (LocalRes v.Completion)) : ℤ_[ℓ]) := by
  let : NeZero (ℓ.val : LocalRes v.Completion) := ⟨hℓ⟩
  let W := V.map (residue (LocalInt v.Completion))
  obtain ⟨hi,hd,ht⟩ := cubic_transport G ℓ v V hℓ hV
  have h := finite_det_trace (Cubic.grp W) (Cubic.dim W) ℓ
  exact ⟨hi, hd.trans h.1, ht.trans h.2⟩

private theorem point_count {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic] :
    Nat.card ((Cubic.grp W).pts k) = Nat.card W.toAffine.Point := by
  classical
  refine (Nat.card_congr (Cubic.ofPt W (RingHom.id k)).toEquiv).symm.trans ?_
  rw [WeierstrassCurve.map_id]

private theorem count_iso {F k : Type} [Field F] [Field k] (W : WeierstrassCurve F)
    (e : F ≃+* k) : Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point := by
  let i := (e : F →+* k)
  let P : W.toAffine.Point ≃ (W.map i).toAffine.Point :=
    W.toAffine.nonsingularPointEquiv.trans <|
      Equiv.trans (Equiv.optionCongr
        ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv
          fun _ => (W.toAffine.map_nonsingular i.injective _ _).symm))
        (W.map i).toAffine.nonsingularPointEquiv.symm
  exact Nat.card_congr P

private theorem grp_congr {K : Type} [Field K] {V W : WeierstrassCurve K}
    [V.IsElliptic] [W.IsElliptic] (h : V = W) : Cubic.grp V = Cubic.grp W := by
  subst W
  rfl

private theorem good_prime (q ℓ : Nat.Primes) (hq : 23 < q.val) (hℓ : ℓ.val < q.val) :
    (ratPlace q).inertia ≤ (groupModel.ρT ℓ).ker ∧
    LinearMap.det (groupModel.ρT ℓ (ratPlace q).arithFrob) = (q.val : ℤ_[ℓ]) ∧
    LinearMap.trace ℤ_[ℓ] _ (groupModel.ρT ℓ (ratPlace q).arithFrob) =
      (BX.A q : ℤ_[ℓ]) := by
  let : Fact q.val.Prime := ⟨q.prop⟩
  let v := ratPlace q
  let e : LocalRes v.Completion ≃+* ZMod q.val := PadicInt.residueField (p := q.val)
  let V : WeierstrassCurve (LocalInt v.Completion) := equation.baseChange ℤ_[q]
  have hlocal : (equation.baseChange ℤ_[q]).IsElliptic := local_elliptic q.val hq
  have hW : V.IsElliptic := hlocal
  have hg : Cubic.grp (V.map (algebraMap _ v.Completion)) =
      groupModel.bc (algebraMap ℚ v.Completion) := grp_congr (local_generic q.val)
  have hn : (ℓ.val : LocalRes v.Completion) ≠ 0 := by
    intro z
    have h0 : (ℓ.val : ZMod q.val) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg e z
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hℓ.not_ge (Nat.le_of_dvd ℓ.prop.pos h0)
  let W := V.map (residue (LocalInt v.Completion))
  have hs : W.map e.toRingHom = curve q.val := by
    change ((equation.baseChange ℤ_[q]).map (residue ℤ_[q])).map
      (PadicInt.residueField (p := q.val)).toRingHom = curve q.val
    rw [← equation_mod q.val, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    exact congrArg equation.map (Subsingleton.elim _ _)
  have cc : Nat.card (LocalRes v.Completion) = q.val := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card (α := ZMod q.val), ZMod.card]
  have cp : Nat.card ((Cubic.grp W).pts (LocalRes v.Completion)) =
      Nat.card (curve q.val).toAffine.Point := by
    rw [point_count W, count_iso W e, hs]
  obtain ⟨hi,hd,ht⟩ := integral_data groupModel ℓ v V hn hg
  refine ⟨hi, hd.trans ?_, ht.trans ?_⟩
  · rw [cc]
  · change (Nat.card (LocalRes v.Completion) : ℤ_[ℓ]) + 1 -
      (Nat.card ((Cubic.grp W).pts (LocalRes v.Completion)) : ℤ_[ℓ]) = (BX.A q : ℤ_[ℓ])
    rw [cc, cp, A_eq_points q.prop hq]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast]

private abbrev ratModule (G : GS ℚ) (p : Nat.Primes) : Module ℤ_[p] (G.Tp p) := inferInstance
local instance : Module ℤ_[fivePlace] (groupModel.Tp fivePlace) := ratModule groupModel fivePlace

theorem no_ram (q : Nat.Primes) (hq : 23 < q.val) :
    (ratPlace q).inertia ≤ (groupModel.ρT fivePlace).ker :=
  (good_prime q fivePlace hq ((show fivePlace.val < 23 by decide).trans hq)).1

theorem frobenius_five (q : Nat.Primes) (hq : 23 < q.val) :
    LinearMap.det (groupModel.ρT fivePlace (ratPlace q).arithFrob) = (q.val : ℤ_[fivePlace]) ∧
    LinearMap.trace ℤ_[fivePlace] _ (groupModel.ρT fivePlace (ratPlace q).arithFrob) =
      (BX.A q : ℤ_[fivePlace]) :=
  (good_prime q fivePlace hq ((show fivePlace.val < 23 by decide).trans hq)).2

end BX.Tag.Short
end
end

section
namespace BX.Tag.Short

theorem curve : Probe.Curve := from_actual frobenius_five no_ram

end BX.Tag.Short
end
end FiniteCurve

section CellEstimate
/- Bounds for the two types of cells.
Adapted from BSD/P7/Graph/Setup 51–110 and 125–142 in OpenAI/math
0364b3e06d1c3b91010358658966a9ae79491f15. Apache-2.0, original sources
and licence retained locally. The charge constant is chosen before p,n.
The price D and the allowance W may then vary freely at the fixed index. -/

noncomputable section
open CurveBSD.BSD
open P2 P7 P7.Graph Real

namespace BX.Tag.Probe.Batch

variable {p : Plan} {n : ℕ} {c D W K A : ℝ} {w : Fin p.u → ℝ}
    {pal : Palette p n c}

theorem fits_of_scenes (h : Fees p n c D W K A w) (P : Layout pal D)
    (sn : Scene P.s P.nside pal.bad (p.R n) (nearL p n) (p.X n)
      D W (nearH p n) (p.nearErr n))
    (sf : Scene P.s P.fside pal.bad (p.R n) (p.X n) (p.X n)
      D W (farH p n) (p.farErr n)) : Fits h P :=
  ⟨sn.energyP, sn.sink_energy_sum, sf.sink_energy_sum, sn.outgoing, sf.outgoing⟩

theorem fits_from_cells :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : Plan} {n : ℕ} {c D W A : ℝ} {w : Fin p.u → ℝ}
      (h : Fees p n c D W K A w) {pal : Palette p n c} (P : Layout pal D), Fits h P := by
  obtain ⟨K,hK,he⟩ := TimeCell.energy_cutProfile_le
  refine ⟨K,hK,?_⟩
  intro p n c D W A w h pal P
  have energy : ∀ y : TimeCell, y.F = pal.F →
      y.dur ∈ Set.Icc (1/(p.X n)^D) (1/(p.X n)^6) →
      y.openProfile.energy ≤ W * exp y.b * y.mass := by
    intro y hy hd
    have h1 : y.dur ≤ 1 :=
      hd.2.trans (div_le_self zero_le_one (one_le_pow₀ (p.one_le_X n)))
    refine (he y h1 .open).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) y.mass_pos.le)
    change K * (y.F.logRootDisc + log (2 + 1/y.dur)) ≤ W
    rw [hy]
    exact h.energy_factor hK pal y.dur_pos hd.1
  have sn := h.near_front P
  have sf := h.far_front P
  exact fits_of_scenes h P
    ⟨sn.g,sn.b,energy,sn.card,sn.unram,sn.noArch⟩
    ⟨sf.g,sf.b,energy,sf.card,sf.unram,sf.noArch⟩

end BX.Tag.Probe.Batch
end
end CellEstimate


theorem Conjectures.Goldbach.Bsd386Dispersion : (by
  classical
  exact
    let A := fun p : ℕ => ((p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ))
    let t := fun p : ℕ => (A p:ℝ)/(2*Real.sqrt p)
    let z := fun p : ℕ => (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
    let B := fun p k : ℕ => 2*((z p)^k).re
    let U := fun m : ℕ => if IsPrimePow m ∧ 23 < m.minFac then
      (B m.minFac (m.factorization m.minFac))^2*Real.log m.minFac else 0
    let R := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), U m*U (n-m)
    ∃ M : ℕ, ∀ X : ℕ, M≤X →
     (((Finset.Icc X (2*X)).filter fun n => Even n ∧ R n < (n:ℝ)/8).card)^2 ≤ X) := by
  exact BX.Tag.Probe.via_cells BX.Tag.Short.curve
    CurveBSD.BSD.P7.noGraph BX.Tag.Probe.Batch.fits_from_cells

/- Revised sources: https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer
Licence for the adapted source files. This is the complete text and appendix,
typeset as in Bsd386Hasse, with typographic quotation marks, spacing and emphasis.
Original text at https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/LICENSE

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50 %) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, ANNOTATIONS, ELABORATIONS, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, IMPORT, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment SYNTAX for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
