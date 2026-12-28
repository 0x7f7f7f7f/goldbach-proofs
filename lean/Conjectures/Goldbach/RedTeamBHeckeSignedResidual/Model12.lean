import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Model08
-- SPDX-License-Identifier: Apache-2.0

@[local simp] private theorem modulusCastModel12 (n : ℕ) : (n : ZMod n) = 0 := ZMod.natCast_self n

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup012, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Self
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n q N k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {a : ℕ → ℂ} {C y : ℝ}

lemma main_real [NeZero n] (h : ψ^2 = 1) (ha : Regular n k C a)
    (hb : Regular n k C (twist a ψ)) : conj (main k a (twist a ψ)) = main k a (twist a ψ) := by
  have hl := heat_limit ha hb
  have hc := Complex.continuous_conj.continuousAt.tendsto.comp hl
  exact tendsto_nhds_unique (hc.congr' (f₂ := heat0 k a (twist a ψ)) (Eventually.of_forall
    (real_heat a k h))) hl

lemma self_heat (f : Form N k χ a) (hy : 0 < y) :
    heat0 k a a y = ((y^k * E a y hy : ℝ):ℂ) := by
  unfold heat0 heat
  rw [← (f.wave.parseval y hy).tsum_eq,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_tsum]
  refine congrArg _ (tsum_congr fun m => ?_)
  rw [lterm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  rfl

lemma main_nonzero (f : Form N k χ a) : main k a a ≠ 0 := by
  have : NeZero N := ⟨f.level.ne'⟩
  obtain ⟨C,h⟩ := form_bound f
  have hf := form_regular f h dvd_rfl
  obtain ⟨c,hc,he⟩ := f.wave.lineLower
  have hm : c ≤ (main k a a).re := by
    refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (heat_limit hf hf)) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [Function.comp_apply,self_heat f ht.1,Complex.ofReal_re]
    exact (div_le_iff₀' (pow_pos ht.1 k)).mp (he t ht.1 ht.2)
  intro e
  rw [e,Complex.zero_re] at hm
  exact (not_lt.mpr hm) hc

lemma twist_one (a : ℕ → ℂ) : twist a (1:DirichletCharacter ℂ 1) = a := by
  funext m
  rw [twist,MulChar.one_apply (isUnit_of_subsingleton _),mul_one]

end DM
end

-- Eigen
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n q N k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {a : ℕ → ℂ} {C y : ℝ}

lemma eigen_algebra {A c e X Y l : ℂ}
    (hp : p.Prime) (hk : 2 ≤ k) (ha : A ≠ 0) (hr : conj A = A)
    (h1 : l * A = X + c * (p:ℂ)^(k-1) * Y)
    (h2 : X = (c * (p:ℂ)^k) * Y)
    (h3 : (p:ℂ)^k * Y = e * conj X) :
    l = c * e * conj l := by
  have h : (p:ℂ) * (p:ℂ)^(k-1) = (p:ℂ)^k := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have eq : l * ((p:ℂ)*A) = ((p:ℂ)+1)*X := by
    have h4 : (p:ℂ) * (c * (p:ℂ)^(k-1) * Y) = X := by
      rw [h2,← h]; ring
    linear_combination (p:ℂ)*h1 + h4
  have r : X = c * e * conj X := by
    calc
      _ = (c * (p:ℂ)^k) * Y := h2
      _ = _ := by rw [mul_assoc c,h3,mul_assoc c]
  have eq' := congrArg (conj : ℂ → ℂ) eq
  simp only [map_mul,map_add,map_one,map_natCast,hr] at eq'
  apply mul_right_cancel₀ (mul_ne_zero (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0) ha)
  calc
    _ = ((p:ℂ)+1)*X := eq
    _ = ((p:ℂ)+1)*(c * e * conj X) := congrArg _ r
    _ = c * e * (((p:ℂ)+1)*conj X) := by ring
    _ = _ := by rw [← eq']; ring

lemma prime_eigen [NeZero q] (f : Form N k χ a) (hψ : ψ^2 = 1) (hp : p.Prime)
    (hpc : p.Coprime (N*q^2)) (hne : main k a (twist a ψ) ≠ 0) :
    a p = χ p * ψ p * conj (a p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let m := N*q^2
  let n := p*m
  have : NeZero n := ⟨(mul_pos hp.pos (mul_pos f.level (pow_pos (NeZero.pos q) 2))).ne'⟩
  obtain ⟨C,hC⟩ := form_bound f
  have hd : m ∣ n := dvd_mul_left _ _
  have hd' : p*N ∣ n := Nat.mul_dvd_mul_left p (dvd_mul_right _ _)
  have ha := both f hC hd
  have hb := twist_regular f hC ψ hd
  have h1 := dot_hecke f hp hd' ha hb
  have h2 := dot_bridge f (dvd_mul_right _ _) hpc (n := n) dvd_rfl hb.nice
    (twist_rule f ψ) (by simp [twistNeb,neb])
  have h3 := dot_reflect f hp hd' hψ hb
  rw [dot_main ha hb] at h1
  refine eigen_algebra hp f.weight (mul_ne_zero
    (by exact_mod_cast NeZero.ne n : (n:ℂ) ≠ 0) hne) ?_ h1 h2 h3
  rw [map_mul,map_natCast,main_real hψ ha hb]

lemma self_prime (f : Form N k χ a) (hp : p.Prime) (hc : p.Coprime N) :
    a p = χ p * conj (a p) := by
  have h := prime_eigen f (one_pow 2 : (1:DirichletCharacter ℂ 1)^2 = 1) hp
    (by simpa using hc) (by rw [twist_one]; exact main_nonzero f)
  rw [MulChar.one_apply (isUnit_of_subsingleton _),mul_one] at h
  exact h

end DM
end

-- Cancellation
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def CM (a : ℕ → ℂ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p

variable {N q k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {C r A y : ℝ} {v : ℂ}

theorem main_zero [NeZero q] (f : Form N k χ a) (h : ¬ CM a) (ψ : DirichletCharacter ℂ q)
    (hn : ψ ≠ 1) : main k a (twist a ψ) = 0 := by
  by_cases hψ : ψ^2 = 1
  · by_contra hne
    apply h
    refine ⟨q,NeZero.pos q,ψ,hn,hψ,N*q^2+1,fun p hp hp' => ?_⟩
    have hpc : p.Coprime (N*q^2) := hp'.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_le_of_lt hp (Nat.le_of_dvd (mul_pos f.level (pow_pos (NeZero.pos q) 2)) hd)
    have hc : p.Coprime N := hpc.of_dvd_right (dvd_mul_right _ _)
    calc
      a p * ψ p = χ p * conj (a p) * ψ p := congrArg (· * ψ p) (self_prime f hp' hc)
      _ = a p := by rw [mul_right_comm]; exact (prime_eigen f hψ hp' hpc hne).symm
  · exact diamond_zero f ψ hψ

theorem twist_rate [NeZero q] (f : Form N k χ a) (h : ¬ CM a)
    (hf : Moderate k C (series a)) (ψ : DirichletCharacter ℂ q) (hne : ψ ≠ 1)
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (hA : 2 ≤ A)
    (hc : diskCost k (q*C) r ≤ A)
    (hd : ((N*q^2:ℕ):ℝ)*riseCost k (q*C) r ≤ A) (hn : ((N*q^2:ℕ):ℝ) ≤ A)
    (hy : 0 < y) (hu : y ≤ radius A) :
    ‖heat k a (twist a ψ) (height y v)‖ ≤ expense/A := by
  have : NeZero (N*q^2) := ⟨(mul_pos f.level (pow_pos (NeZero.pos q) 2)).ne'⟩
  have he := heat_rate (both f hf (q := q) dvd_rfl) (twist_regular f hf ψ dvd_rfl)
    hr hv hA hc hd hn hy hu
  rwa [main_zero f h ψ hne,sub_zero] at he

theorem self_rate (f : Form N k χ a) (hf : Moderate k C (series a))
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (hA : 2 ≤ A)
    (hc : diskCost k C r ≤ A) (hd : (N:ℝ)*riseCost k C r ≤ A) (hn : (N:ℝ) ≤ A)
    (hy : 0 < y) (hu : y ≤ radius A) :
    ‖heat k a a (height y v) - main k a a‖ ≤ expense/A := by
  have : NeZero N := ⟨f.level.ne'⟩
  exact heat_rate (form_regular f hf dvd_rfl) (form_regular f hf dvd_rfl)
    hr hv hA hc hd hn hy hu

end DM
end

-- Stirling
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def ratio (z : ℂ) := (dslope Complex.exp 0 (-z))⁻¹

lemma ratio_val : ratio 0 = 1 := by
  simp [ratio,dslope_same,Complex.deriv_exp]

lemma ratio_eq {z : ℂ} (hz : z ≠ 0) :
    ratio z = z/(1-Complex.exp (-z)) := by
  rw [ratio,dslope_of_ne _ (neg_ne_zero.mpr hz),slope_def_field,Complex.exp_zero,
    sub_zero,inv_div,neg_div,← div_neg,neg_sub]

lemma ratio_holo : DifferentiableAt ℂ ratio 0 := by
  have he : AnalyticAt ℂ Complex.exp 0 := by fun_prop
  have hd := (he.dslope 0).differentiableAt
  have h : DifferentiableAt ℂ (fun z => dslope Complex.exp 0 (-z)) 0 := by
    exact DifferentiableAt.comp (f := fun z : ℂ => -z) (g := dslope Complex.exp 0) 0
      (by rw [neg_zero];exact hd) (by fun_prop)
  exact h.inv (by simp [dslope_same,Complex.deriv_exp])

def seriesCoef (l j : ℕ) (z : ℂ) :=
  (l.stirlingSecond j:ℂ) * j.factorial * Complex.exp (-z)^j * (ratio z)^(j+1) * z^(l-j)

def gammaModel (l : ℕ) (z : ℂ) := ∑ j ∈ range (l+1), seriesCoef l j z

lemma gammaModel_zero (l : ℕ) : gammaModel l 0 = (l.factorial:ℂ) := by
  rw [gammaModel,sum_range_succ,sum_eq_zero (fun j hj => ?_),zero_add]
  · simp [seriesCoef,ratio_val,Nat.stirlingSecond_self]
  · rw [seriesCoef,zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hj)),mul_zero]

lemma gammaModel_diff (l : ℕ) : DifferentiableAt ℂ (gammaModel l) 0 := by
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have := ratio_holo
  unfold seriesCoef
  fun_prop

lemma gammaModel_rate (l : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ →
      ‖gammaModel l z - (l.factorial:ℂ)‖ ≤ C * ‖z‖ := by
  obtain ⟨C,hC,h⟩ := (gammaModel_diff l).isBigO_sub.exists_pos
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp h.bound
  refine ⟨C,δ,hC,hδ,fun z hz => ?_⟩
  simpa only [gammaModel_zero,sub_zero] using he (by rwa [dist_zero_right] : dist z 0 < δ)

lemma gammaModel_sum (l : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun m : ℕ => z^(l+1) * ((m:ℂ)^l * Complex.exp (-(m*z))))
      (gammaModel l z) := by
  have hn : z ≠ 0 := fun h => by rw [h,Complex.zero_re] at hz; exact lt_irrefl _ hz
  have h1 : ‖Complex.exp (-z)‖ < 1 := by rw [Complex.norm_exp,Complex.neg_re]; simpa using hz
  have h := (hasSum_pow_mul_geometric_of_norm_lt_one l h1).mul_left (z^(l+1))
  have he : z^(l+1) * (∑ j ∈ range (l+1),
        (l.stirlingSecond j:ℂ) * j.factorial * Complex.exp (-z)^j / (1-Complex.exp (-z))^(j+1)) =
      gammaModel l z := by
    rw [mul_sum,gammaModel]
    refine sum_congr rfl fun j hj => ?_
    have h2 : l+1 = j+1+(l-j) := by rw [mem_range] at hj;omega
    rw [seriesCoef,ratio_eq hn,div_pow,h2,pow_add]
    ring
  rw [he] at h
  exact h.congr_fun fun m => by rw [← Complex.exp_nat_mul,mul_neg]

end DM
end

-- Cone
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def hzeta (t : ℝ) := 1 - (t:ℂ)*Complex.I

def cone (t : ℝ) := (-(t:ℂ)*Complex.I)/hzeta t

def margin (R : ℝ) := (2*(1+R^2))⁻¹

def baseY (X : ℝ) := (4*π*X)⁻¹

def beamQ (X t : ℝ) := hzeta t / (X:ℂ)

variable {t R X : ℝ}

lemma hzeta_re (t : ℝ) : (hzeta t).re = 1 := by simp [hzeta]

lemma hzeta_ge (t : ℝ) : 1 ≤ ‖hzeta t‖ := by
  rw [← hzeta_re t]; exact Complex.re_le_norm _

lemma hzeta_ne (t : ℝ) : hzeta t ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (hzeta_ge t)))

lemma hzeta_sq (t : ℝ) : ‖hzeta t‖^2 = 1 + t^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [hzeta,sq]

lemma hzeta_upper (t : ℝ) : ‖hzeta t‖ ≤ 1 + |t| := by
  refine (norm_sub_le _ _).trans ?_
  simp

lemma margin_pos (R : ℝ) : 0 < margin R := by unfold margin; positivity

lemma cone_low (t : ℝ) : 1 - ‖cone t‖^2 = (1+t^2)⁻¹ := by
  simp only [cone,norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,div_pow,sq_abs,hzeta_sq]
  field_simp
  ring

lemma cone_bound (ht : |t| ≤ R) : ‖cone t‖ ≤ 1 - margin R := by
  have h : (1+R^2)⁻¹ ≤ (1+t^2)⁻¹ := inv_anti₀ (by positivity) (add_le_add le_rfl (sq_le_sq.mpr (ht.trans (le_abs_self _))))
  rw [← cone_low t] at h
  rw [margin,mul_inv]
  nlinarith [sq_nonneg (1-‖cone t‖)]

lemma cone_height (X t : ℝ) :
    (4:ℂ)*π * height (baseY X) (cone t) = beamQ X t := by
  have hz : 1-cone t = (hzeta t)⁻¹ := by
    rw [cone,← div_self (hzeta_ne t),← sub_div]
    rw [show hzeta t - -↑t * Complex.I = 1 by unfold hzeta; ring,one_div]
  rw [height,hz,div_inv_eq_mul,baseY,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,beamQ]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [div_eq_mul_inv,mul_inv]
  rw [show (4:ℂ) * π * ((4⁻¹ * (π:ℂ)⁻¹ * (X:ℂ)⁻¹) * hzeta t) =
    ((4:ℂ) * 4⁻¹) * ((π:ℂ)*(π:ℂ)⁻¹) * (hzeta t * (X:ℂ)⁻¹) by ring,
    mul_inv_cancel₀ hp,mul_inv_cancel₀ (by norm_num : (4:ℂ) ≠ 0),mul_one,one_mul]

lemma beamQ_pos (hx : 0 < X) (t : ℝ) : 0 < (beamQ X t).re := by
  rw [beamQ,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,hzeta_re,mul_zero,sub_zero,one_mul]
  exact inv_pos.mpr hx

lemma beamQ_le (hx : 0 < X) (ht : |t| ≤ R) :
    ‖beamQ X t‖ ≤ (1+R)/X := by
  rw [beamQ,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
  exact div_le_div_of_nonneg_right ((hzeta_upper t).trans (by linarith)) hx.le

end DM
end

-- Pulse
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def ph (x : ℝ) := Complex.exp (x * Complex.I)
def atom (k : ℕ) (X : ℝ) (m : ℕ) := (m:ℝ)^(k-1)/X^k * Real.exp (-(m/X))
def pulse (k : ℕ) (X t : ℝ) (W : ℕ → ℂ) (m : ℕ) :=
  (atom k X m:ℂ) * W m * ph (t*(m/X))
def plain (k : ℕ) (a : ℕ → ℂ) (m : ℕ) := (wt k a m:ℂ)
def twisted {q : ℕ} (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (m : ℕ) :=
  plain k a m * conj (ψ m)
def amp (k : ℕ) (X t : ℝ) (W : ℕ → ℂ) := ∑' m, pulse k X t W m

variable {N q k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {C X : ℝ}

lemma ph_norm (t : ℝ) : ‖ph t‖ = 1 := by simp [ph,Complex.norm_exp]

lemma ph_add (x y : ℝ) : ph (x+y) = ph x * ph y := by
  rw [ph,ph,ph,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma pulse_raw (k : ℕ) (X t : ℝ) (W : ℕ → ℂ) (m : ℕ) :
    (hzeta t)^k * pulse k X t W m =
      (beamQ X t)^k * ((m:ℂ)^(k-1) * W m * Complex.exp (-(m*beamQ X t))) := by
  rw [pulse,atom,ph,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  have h : Complex.exp (-(↑m/↑X)) * Complex.exp (↑t * (↑m/↑X) * Complex.I) =
      Complex.exp (-(m*beamQ X t)) := by
    rw [← Complex.exp_add,beamQ,hzeta]; congr 1; ring
  rw [← h,beamQ,div_pow]
  ring

lemma flat_sum (hk : 1 ≤ k) (hX : 0 < X) (t : ℝ) :
    HasSum (fun m => (hzeta t)^k * pulse k X t 1 m) (gammaModel (k-1) (beamQ X t)) := by
  have h := gammaModel_sum (k-1) (beamQ_pos hX t)
  rw [Nat.sub_add_cancel hk] at h
  exact h.congr_fun fun m => by rw [pulse_raw,Pi.one_apply,mul_one]

lemma flat_amp (hk : 1 ≤ k) (hX : 0 < X) (t : ℝ) :
    (hzeta t)^k * amp k X t 1 = gammaModel (k-1) (beamQ X t) := by
  rw [amp,← tsum_mul_left,(flat_sum hk hX t).tsum_eq]

lemma wt_mul (f : Form N k χ a) (m : ℕ) :
    (m:ℂ)^(k-1)*plain k a m = a m * conj (a m) := by
  rw [plain,Complex.mul_conj,Complex.normSq_eq_norm_sq,wt_eq f.weight]
  rcases m.eq_zero_or_pos with rfl|hm
  · simp [f.zero]
  rw [Complex.ofReal_div,Complex.ofReal_pow (m:ℝ) (k-1),Complex.ofReal_natCast,
    mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast hm.ne'))]

lemma conic_sum {a b : ℕ → ℂ} (ha : Fourier a) (hb : Fourier b)
    (hg : Moderate k C (series b)) (hX : 0 < X) (t : ℝ)
    (W : ℕ → ℂ) (hw : ∀ m : ℕ, (m:ℂ)^(k-1) * W m = a m * conj (b m)) :
    HasSum (fun m => (hzeta t)^k * pulse k X t W m)
      (((4:ℂ)*π)^k * heat k a b (height (baseY X) (cone t))) := by
  have ht : ‖cone t‖ < 1 := (cone_bound (le_refl |t|)).trans_lt
    (sub_lt_self _ (margin_pos _))
  have hy : 0 < baseY X := by unfold baseY; positivity
  have h := (heat_sum ha hb hg hy ht).summable.hasSum
  rw [heat,← mul_assoc,← mul_pow,cone_height]
  refine (h.mul_left ((beamQ X t)^k)).congr_fun fun m => ?_
  rw [pulse_raw,hw,lterm,← cone_height]
  ring

end DM
end

-- Budget
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

structure Poly (f : ℝ → ℝ) : Prop where
  bound : ∃ d : ℕ, ∀ᶠ t : ℝ in atTop, 0 ≤ f t ∧ f t ≤ t^d

variable {f g : ℝ → ℝ}

lemma Poly.id : Poly (fun t => t) := by
  refine ⟨⟨1,?_⟩⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact ⟨ht,by simp⟩

lemma Poly.const {c : ℝ} (hc : 0 ≤ c) : Poly (fun _ => c) := by
  refine ⟨⟨1,?_⟩⟩
  filter_upwards [eventually_ge_atTop c] with t ht
  exact ⟨hc,by simpa using ht⟩

lemma Poly.add (h : Poly f) (k : Poly g) : Poly (fun t => f t + g t) := by
  obtain ⟨a,ha⟩ := h.bound
  obtain ⟨b,hb⟩ := k.bound
  refine ⟨⟨a+b+1,?_⟩⟩
  filter_upwards [ha,hb,eventually_ge_atTop (2:ℝ)] with t ht hu hv
  have h1 : 1 ≤ t := by linarith
  refine ⟨add_nonneg ht.1 hu.1,?_⟩
  rw [pow_succ]
  nlinarith [ht.2.trans (pow_le_pow_right₀ h1 (Nat.le_add_right a b)),
    hu.2.trans (pow_le_pow_right₀ h1 (Nat.le_add_left b a)),
    show 0 ≤ t^(a+b) by positivity]

lemma Poly.mul (h : Poly f) (k : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨a,ha⟩ := h.bound
  obtain ⟨b,hb⟩ := k.bound
  refine ⟨⟨a+b,?_⟩⟩
  filter_upwards [ha,hb] with t ht hu
  rw [pow_add]
  exact ⟨mul_nonneg ht.1 hu.1,mul_le_mul ht.2 hu.2 hu.1 (ht.1.trans ht.2)⟩

lemma Poly.pow (h : Poly f) (k : ℕ) : Poly (fun t => f t ^ k) := by
  obtain ⟨a,ha⟩ := h.bound
  refine ⟨⟨a*k,?_⟩⟩
  filter_upwards [ha] with t ht
  rw [pow_mul]
  exact ⟨pow_nonneg ht.1 _,pow_le_pow_left₀ ht.1 ht.2 _⟩

def budget (k N : ℕ) (C t : ℝ) :=
  diskCost k (t*C) (margin t) + N*t^2 * riseCost k (t*C) (margin t) + N*t^2 + t^3

lemma budget_poly (k N : ℕ) {C : ℝ} (hc : 0 ≤ C) : Poly (budget k N C) := by
  have hi : Poly (fun t => (margin t)⁻¹) := by
    simp only [margin,inv_inv]
    exact (Poly.const (by norm_num)).mul ((Poly.const zero_le_one).add (Poly.id.pow 2))
  have h2 : Poly (fun t => (margin t / 2)⁻¹) := by
    simp only [inv_div,div_eq_mul_inv (2:ℝ)]
    exact (Poly.const (by norm_num)).mul hi
  have h {f : ℝ → ℝ} (hp : Poly (fun t => (f t)⁻¹)) :
      Poly (fun t => cost k (t*C) (f t)) := by
    simp only [cost,div_eq_mul_inv,← inv_pow]
    exact (((Poly.const (by norm_num)).mul (hp.pow 2)).pow k).mul
      ((Poly.id.mul (Poly.const hc)).pow 2)
  have hn := (Poly.const (Nat.cast_nonneg N : 0 ≤ (N:ℝ))).mul (Poly.id.pow 2)
  have hD : Poly (fun t => diskCost k (t*C) (margin t)) := by
    simp only [diskCost,div_eq_mul_inv _ (margin _ / 2)]
    exact ((Poly.const zero_le_one).add (h hi)).add (((h h2).add (h h2)).mul h2)
  have hR : Poly (fun t => riseCost k (t*C) (margin t)) := by
    simp only [riseCost,div_eq_mul_inv _ (_ / (64:ℝ)),inv_div,div_eq_mul_inv (64:ℝ),← inv_pow]
    exact ((h hi).add (h hi)).mul ((Poly.const (by norm_num)).mul (hi.pow 2))
  exact ((hD.add (hn.mul hR)).add hn).add (Poly.id.pow 3)


lemma scale_radius {A X : ℝ} {m : ℕ} (ha : 0 < A) (hh : A^m ≤ X) :
    baseY X ≤ (A^m)⁻¹ :=
  inv_anti₀ (pow_pos ha _) (hh.trans (le_mul_of_one_le_left
    ((pow_pos ha _).le.trans hh) (by linarith [Real.pi_gt_three])))

lemma budget_radius (k N : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ X : ℝ, R^d ≤ X →
      R^4 ≤ X ∧ baseY X ≤ radius (budget k N C R) := by
  obtain ⟨a,h⟩ := (budget_poly k N hc).bound
  refine ⟨a*210+4,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with R hR hr X hx
  have h4 : R^4 ≤ X := (pow_le_pow_right₀ hr (Nat.le_add_left _ _)).trans hx
  have hb : budget k N C R ^ 210 ≤ X := by
    have he := pow_le_pow_left₀ hR.1 hR.2 210
    rw [← pow_mul] at he
    exact he.trans ((pow_le_pow_right₀ hr (Nat.le_add_right _ _)).trans hx)
  have hp : 0 < budget k N C R := by
    have ht : 0 < R := zero_lt_one.trans_le hr
    unfold budget diskCost riseCost cost margin
    positivity
  rw [radius,← pow_mul,← pow_mul,show 7*5*6=(210:ℕ) by decide]
  exact ⟨h4,scale_radius hp hb⟩

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup013, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Light
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {n k N q : ℕ} {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {C R X t : ℝ}

lemma budget_rate [NeZero n] (hn : (n:ℝ) ≤ N*R^2)
    (ha : Regular n k (R*C) a) (hb : Regular n k (R*C) b) (hr : 2 ≤ R) (ht : |t| ≤ R)
    (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R)) :
    ‖heat k a b (height (baseY X) (cone t)) - main k a b‖ ≤ expense/R^3 := by
  have h0 : 0 < R := by linarith
  have hi : 2 ≤ R^3 := hr.trans (le_self_pow₀ (by linarith) (by decide))
  have hd : 0 ≤ diskCost k (R*C) (margin R) := by unfold diskCost cost margin; positivity
  have hl : 0 ≤ riseCost k (R*C) (margin R) := by unfold riseCost cost margin; positivity
  have he : 0 ≤ N*R^2*riseCost k (R*C) (margin R) := by positivity
  have hn' : 0 ≤ N*R^2 := by positivity
  have he' := mul_le_mul_of_nonneg_right hn hl
  refine (heat_rate ha hb (margin_pos R) (cone_bound ht) (A := budget k N C R)
    ?_ ?_ ?_ ?_ (by unfold baseY; positivity) hy).trans
    (div_le_div_of_nonneg_left expense_pos.le (by positivity) ?_) <;> unfold budget <;> linarith

def lead (k : ℕ) (a : ℕ → ℂ) := ((4:ℂ)*π)^k * main k a a
def scaleCost (k : ℕ) := (4*π)^k * expense

lemma pulse_est [NeZero n] (hn : (n:ℝ) ≤ N*R^2)
    (ha : Regular n k (R*C) a) (hb : Regular n k (R*C) b)
    (W : ℕ → ℂ) (hw : ∀ m : ℕ, (m:ℂ)^(k-1) * W m = a m * conj (b m))
    (hr : 2 ≤ R) (ht : |t| ≤ R) (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R)) :
    Summable (pulse k X t W) ∧
    ‖(hzeta t)^k * amp k X t W - ((4:ℂ)*π)^k * main k a b‖ ≤ scaleCost k/R^3 := by
  have h := conic_sum ha.summ hb.summ hb.bound hx t W hw
  refine ⟨(summable_mul_left_iff (pow_ne_zero k (hzeta_ne t))).mp h.summable,?_⟩
  rw [amp,← tsum_mul_left,h.tsum_eq,← mul_sub,norm_mul,norm_pow,
    show ‖(4:ℂ)*π‖ = 4*π by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le];norm_num,
    scaleCost,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (budget_rate hn ha hb hr ht hx hy) (by positivity)

lemma plain_est (f : Form N k χ a) (hC : Moderate k C (series a))
    (hr : 2 ≤ R) (ht : |t| ≤ R) (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R)) :
    Summable (pulse k X t (plain k a)) ∧
    ‖(hzeta t)^k * amp k X t (plain k a) - lead k a‖ ≤ scaleCost k/R^3 := by
  have : NeZero N := ⟨f.level.ne'⟩
  have ha := form_regular f (hC.mono (le_mul_of_one_le_left hC.pos.le
    (by linarith : 1 ≤ R))) dvd_rfl
  exact pulse_est (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀
    (by linarith : 1 ≤ R))) ha ha _ (wt_mul f) hr ht hx hy

lemma twist_est [NeZero q] (f : Form N k χ a) (hC : Moderate k C (series a))
    (h : ¬ CM a) (ψ : DirichletCharacter ℂ q) (hne : ψ ≠ 1) (hq : (q:ℝ) ≤ R)
    (hr : 2 ≤ R) (ht : |t| ≤ R) (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R)) :
    Summable (pulse k X t (twisted k a ψ)) ∧
    ‖amp k X t (twisted k a ψ)‖ ≤ scaleCost k/R^3 := by
  have : NeZero (N*q^2) := ⟨(mul_pos f.level (pow_pos (NeZero.pos q) 2)).ne'⟩
  have hn : ((N*q^2:ℕ):ℝ) ≤ N*R^2 := by push_cast;gcongr
  have hd := mul_le_mul_of_nonneg_right hq hC.pos.le
  obtain ⟨h1,h2⟩ := pulse_est hn ((both f hC (q := q) dvd_rfl).mono hd)
    ((twist_regular f hC ψ dvd_rfl).mono hd) (twisted k a ψ)
    (fun m => by rw [twisted,← mul_assoc,wt_mul f,twist,map_mul,mul_assoc]) hr ht hx hy
  rw [main_zero f h ψ hne,mul_zero,sub_zero,norm_mul,norm_pow] at h2
  exact ⟨h1,(le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hzeta_ge t))).trans h2⟩

end DM
end

-- Lead
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {k N q : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {C R X t : ℝ}

def mass (k : ℕ) (a : ℕ → ℂ) := (lead k a).re / (k-1).factorial

lemma lead_eq (f : Form N k χ a) : lead k a = mass k a * (↑(k-1).factorial:ℂ) := by
  obtain ⟨C,hC⟩ := form_bound f
  have : NeZero N := ⟨f.level.ne'⟩
  have hh := form_regular f hC dvd_rfl
  have he : conj (main k a a) = main k a a := by
    have h := main_real (one_pow 2 : (1:DirichletCharacter ℂ 1)^2 = 1) hh
      (by rw [twist_one];exact hh)
    rwa [twist_one] at h
  have hc : conj (lead k a) = lead k a := by
    rw [lead,map_mul,map_pow,map_mul,Complex.conj_ofReal,map_ofNat,he]
  rw [mass,Complex.ofReal_div,Complex.ofReal_natCast,div_mul_cancel₀ _
    (by exact_mod_cast (Nat.factorial_ne_zero (k-1)))]
  exact (Complex.conj_eq_iff_re.mp hc).symm

lemma mass_pos (f : Form N k χ a) : 0 < mass k a := by
  have : NeZero N := ⟨f.level.ne'⟩
  obtain ⟨C,h⟩ := form_bound f
  have hf := form_regular f h dvd_rfl
  obtain ⟨c,hc,he⟩ := f.wave.lineLower
  have hm : c ≤ (main k a a).re := by
    refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (heat_limit hf hf)) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [Function.comp_apply,self_heat f ht.1,Complex.ofReal_re]
    exact (div_le_iff₀' (pow_pos ht.1 k)).mp (he t ht.1 ht.2)
  rw [mass,lead,show ((4:ℂ)*π)^k = (↑((4*π)^k:ℝ):ℂ) by push_cast;rfl,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact div_pos (mul_pos (by positivity) (hc.trans_le hm)) (by positivity)

lemma shifted_est (f : Form N k χ a) (hC : Moderate k C (series a))
    {B : ℝ}
    (hr : 2 ≤ R) (ht : |t| ≤ R) (hx : 0 < X) (hy : baseY X ≤ radius (budget k N C R))
    (he : ‖gammaModel (k-1) (beamQ X t) - (↑(k-1).factorial:ℂ)‖ ≤ B/R^3) :
    ‖amp k X t (plain k a) - mass k a * amp k X t 1‖ ≤
      (scaleCost k + mass k a * B)/R^3 := by
  have h1 := (plain_est f hC hr ht hx hy).2
  have h2 := flat_amp (show 1 ≤ k by have := f.weight;omega) hx t
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hzeta_ge t) (n := k))) ?_
  rw [← norm_pow,← norm_mul,mul_sub,mul_left_comm _ (mass k a:ℂ),h2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (lead k a) _).trans ?_
  rw [add_div,mul_div_assoc]
  refine add_le_add h1 ?_
  rw [lead_eq f,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_pos f).le,
    norm_sub_rev]
  exact mul_le_mul_of_nonneg_left he (mass_pos f).le

end DM
end

-- Effective
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {N k : ℕ} {χ : DirichletCharacter ℂ N}
  {a : ℕ → ℂ} {C R X : ℝ}

def Accurate (k : ℕ) (R X : ℝ) (W : ℕ → ℂ) (c : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ R → Summable (pulse k X t W) ∧
    ‖amp k X t W - c * amp k X t 1‖ ≤ 1/R

theorem effective (f : Form N k χ a) (h : ¬ CM a) :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ X : ℝ, R^d ≤ X →
      Accurate k R X (plain k a) (mass k a) ∧
      ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → (q:ℝ) ≤ R →
        Accurate k R X (twisted k a ψ) 0 := by
  obtain ⟨C,hC⟩ := form_bound f
  obtain ⟨d,hd⟩ := budget_radius k N hC.pos.le
  obtain ⟨B,δ,hB,hδ,he⟩ := gammaModel_rate (k-1)
  have hm := mass_pos f
  have hs : 0 < scaleCost k := by unfold scaleCost; have := expense_pos; positivity
  refine ⟨d,?_⟩
  filter_upwards [hd,eventually_ge_atTop 2,eventually_ge_atTop
    (scaleCost k + mass k a * (2*B)),eventually_gt_atTop (2/δ)] with R hR hr hu hv X hX
  have hr0 : 0 < R := by linarith
  obtain ⟨h4,hy⟩ := hR X hX
  have hx : 0 < X := lt_of_lt_of_le (by positivity) h4
  have hu' : (scaleCost k + mass k a * (2*B))/R^3 ≤ 1/R := by
    rw [div_le_div_iff₀ (by positivity) hr0]
    nlinarith [mul_le_mul_of_nonneg_right hu hr0.le,
      show R^2 ≤ R^3 from pow_le_pow_right₀ (by linarith) (by decide)]
  constructor
  · intro t ht
    refine ⟨(plain_est f hC hr ht hx hy).1, (shifted_est f hC hr ht hx hy ?_).trans hu'⟩
    have hq : ‖beamQ X t‖ ≤ 2/R^3 := by
      refine (beamQ_le hx ht).trans ?_
      rw [div_le_div_iff₀ hx (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1+R ≤ 2*R)
        (pow_nonneg hr0.le 3)]
    have ht' : ‖beamQ X t‖ < δ := hq.trans_lt (lt_of_le_of_lt
      (div_le_div_of_nonneg_left (by norm_num) hr0 (le_self_pow₀ (by linarith) (by decide)))
      ((div_lt_iff₀' hr0).mpr ((div_lt_iff₀ hδ).mp hv)))
    refine (he _ ht').trans ?_
    rw [mul_comm (2:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq hB.le
  · intro q _ ψ hne hq t ht
    obtain ⟨h1,h2⟩ := twist_est f hC h ψ hne hq hr ht hx hy
    rw [Complex.ofReal_zero,zero_mul,sub_zero]
    exact ⟨h1,h2.trans ((div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (by positivity : 0 ≤ mass k a * (2*B))) (by positivity)).trans hu')⟩

end DM
end

-- Fejer
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def expi (x : ℝ) := ph (2*π*x)
def dirichlet (P : ℕ) (x : ℝ) := ∑ j ∈ range P, expi (j*x)
def fejer (P : ℕ) (x : ℝ) := ‖dirichlet P x‖^2 / (P:ℝ)^2

lemma expi_add (x y : ℝ) : expi (x+y) = expi x * expi y := by
  rw [expi,expi,expi,mul_add,ph_add]

lemma expi_neg (x : ℝ) : expi (-x) = conj (expi x) := by
  simp only [expi,ph,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,Complex.ofReal_neg,neg_mul]

lemma expi_norm (x : ℝ) : ‖expi x‖ = 1 := ph_norm _

lemma expi_zero : expi 0 = 1 := by simp [expi,ph]

lemma expi_nat (x : ℝ) (n : ℕ) : expi (n*x) = expi x ^ n := by
  unfold expi ph
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma expi_one (x : ℝ) : expi (x+1) = expi x := by
  have h : expi 1 = 1 := by
    rw [expi,ph,mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
  rw [expi_add,h,mul_one]

lemma expi_gap_small {x : ℝ} (hx : |x| ≤ 1/2) : 4*|x| ≤ ‖expi x-1‖ := by
  rw [expi,ph,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*π*x/2 = π*x by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.mul_abs_le_abs_sin (x := π*x) (by
    rw [abs_mul,abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at h
  linarith

lemma expi_gap {x δ : ℝ} (hx : |x| ≤ 3/4) (hδ : δ ≤ 1/4) (hd : δ ≤ |x|) :
    4*δ ≤ ‖expi x-1‖ := by
  rcases le_or_gt |x| (1/2) with he|he
  · exact (by linarith : 4*δ ≤ 4*|x|).trans (expi_gap_small he)
  rw [abs_le] at hx
  rcases lt_abs.mp he with he|he
  · have h : |x-1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have e := expi_gap_small h
    rw [show expi (x-1) = expi x by rw [← expi_one (x-1),sub_add_cancel]] at e
    linarith [neg_le_abs (x-1)]
  · have h : |x+1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have e := expi_gap_small h
    rw [expi_one] at e
    linarith [le_abs_self (x+1)]

lemma dirichlet_mul (P : ℕ) (x : ℝ) :
    ‖dirichlet P x‖ * ‖expi x - 1‖ ≤ 2 := by
  simp only [dirichlet,expi_nat,← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow,expi_norm,one_pow,norm_one]; norm_num)

lemma fejer_nn (P : ℕ) (x : ℝ) : 0 ≤ fejer P x := by unfold fejer; positivity

lemma fejer_far {x δ : ℝ} (P : ℕ) (hx : |x| ≤ 3/4) (h0 : 0 < δ)
    (hδ : δ ≤ 1/4) (hd : δ ≤ |x|) :
    fejer P x ≤ (1/δ)^2 / (P:ℝ)^2 := by
  have he : ‖dirichlet P x‖ ≤ 1/δ := by
    rw [le_div_iff₀ h0]
    nlinarith [mul_le_mul_of_nonneg_left (expi_gap hx hδ hd)
      (norm_nonneg (dirichlet P x)),dirichlet_mul P x]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _)

lemma fejer_expand (P : ℕ) (x : ℝ) :
    (fejer P x:ℂ) =
      (∑ i ∈ range P, ∑ j ∈ range P, expi (((i:ℝ)-j)*x)) / (P:ℂ)^2 := by
  rw [fejer,Complex.ofReal_div,Complex.ofReal_pow (P:ℝ),Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,dirichlet]
  rw [map_sum,sum_mul]
  simp only [mul_sum,sub_mul]
  simp only [sub_eq_add_neg,expi_add,expi_neg]


variable {P : ℕ} [NeZero P]

lemma expi_cell (i j : ℕ) (l : ZMod P) :
    expi (((j:ℝ)-i)*(l.val/P)) = ZMod.stdAddChar (l*((j:ZMod P)-(i:ZMod P))) := by
  have h := ZMod.stdAddChar_coe (N := P) ((l.val:ℤ)*((j:ℤ)-i))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h,expi,ph]
  push_cast
  congr 1
  ring

lemma expi_sum {i j : ℕ} (hi : i ∈ range P) (hj : j ∈ range P) (x : ℝ) :
    (∑ l : ZMod P, expi (((i:ℝ)-j)*(x-l.val/P))) = if i = j then (P:ℂ) else 0 := by
  have he (l : ZMod P) : expi (((i:ℝ)-j)*(x-l.val/P)) =
      expi (((i:ℝ)-j)*x) * ZMod.stdAddChar (l*((j:ZMod P)-(i:ZMod P))) := by
    rw [← expi_cell,← expi_add]
    congr 1;ring
  simp_rw [he]
  rw [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar P),ZMod.card]
  have iff' : (j:ZMod P)-(i:ZMod P) = 0 ↔ i = j := by
    rw [sub_eq_zero,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hj),
      Nat.mod_eq_of_lt (mem_range.mp hi),eq_comm]
  simp only [iff']
  split
  next h => simp [h,expi_zero]
  next => simp

lemma fejer_one (P : ℕ) [NeZero P] (x : ℝ) :
    ∑ l : ZMod P, fejer P (x-l.val/P) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp_rw [fejer_expand]
  rw [← sum_div,sum_comm]
  have he (i : ℕ) (hi : i ∈ range P) :
      ∑ l : ZMod P, ∑ j ∈ range P, expi (((i:ℝ)-j)*(x-l.val/P)) = P := by
    rw [sum_comm]
    exact (sum_congr rfl fun j hj => expi_sum hi hj x).trans (by simp [hi])
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,← sq,div_self (by
    exact pow_ne_zero _ (by exact_mod_cast NeZero.ne P))]

end DM
end

-- Blur
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def mesh {P : ℕ} (S : ℝ) (l : ZMod P) := S * ((l.val:ℝ)/P - 1/4)
def corner (S x : ℝ) := x/S+1/4
def blur (P : ℕ) [NeZero P] (S : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  ∑ l : ZMod P, F (mesh S l) * fejer P (corner S x - l.val/P)

structure Test (S : ℝ) (F : ℝ → ℝ) : Prop where
  range : ∀ x, F x ∈ Set.Icc (0:ℝ) 1
  lip : ∀ x y, |F x - F y| ≤ S * |x-y|

variable {P : ℕ} [NeZero P] {S x : ℝ} {F : ℝ → ℝ}

lemma blur_value (P : ℕ) [NeZero P] (S : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    F x - blur P S F x =
    ∑ l : ZMod P, (F x - F (mesh S l)) * fejer P (corner S x - l.val/P) := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,fejer_one,mul_one,blur]

lemma Test.blur_le (h : Test S F) (P : ℕ) [NeZero P] (x : ℝ) :
    |F x - blur P S F x| ≤ 1 := by
  rw [blur_value]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g :=
    fun l : ZMod P => fejer P (corner S x - l.val/P)) (fun l _ => ?_)).trans
      (fejer_one _ _).le)
  rw [abs_mul,abs_of_nonneg (fejer_nn _ _)]
  exact mul_le_of_le_one_left (fejer_nn _ _) (abs_sub_le_iff.mpr
    ⟨by linarith [(h.range x).2,(h.range (mesh S l)).1],
      by linarith [(h.range x).1,(h.range (mesh S l)).2]⟩)

lemma Test.local_error (h : Test S F) (hs : 2 ≤ S) (hx : 0 ≤ x)
    (hu : x ≤ S/2) (l : ZMod P) :
    |F x - F (mesh S l)| * fejer P (corner S x - l.val/P) ≤
      (1/S) * fejer P (corner S x - l.val/P) + (S^3)^2/(P:ℝ)^2 := by
  let u := corner S x - l.val/P
  have h0 : 0 < S := by linarith
  have hp : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
  have hk := fejer_nn P u
  by_cases he : |u| < 1/S^3
  · have h1 : |F x - F (mesh S l)| ≤ 1/S := by
      refine (h.lip _ _).trans ?_
      rw [show x - mesh S l = S*u by unfold u corner mesh;field_simp;ring,
        abs_mul,abs_of_pos h0]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.le h0.le) h0.le).trans ?_
      apply le_of_eq
      field_simp
    exact (mul_le_mul_of_nonneg_right h1 hk).trans (le_add_of_nonneg_right (by positivity))
  · have h2 : |u| ≤ 3/4 := by
      have h1 : x/S ≤ 1/2 := (div_le_iff₀ h0).mpr (by linarith)
      have hl : (l.val:ℝ)/P ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast l.val_lt.le)
      have hl' : 0 ≤ (l.val:ℝ)/P := by positivity
      unfold u corner
      rw [abs_le]
      constructor <;> linarith [div_nonneg hx h0.le]
    have hd : 1/S^3 ≤ 1/4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hs 3])
    have h3 := fejer_far P h2 (by positivity) hd (not_lt.mp he)
    rw [one_div_one_div] at h3
    refine le_trans (mul_le_of_le_one_left hk ?_) (h3.trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) hk)))
    rw [abs_sub_le_iff]
    constructor <;> linarith [(h.range x).1,(h.range x).2,(h.range (mesh S l)).1,
      (h.range (mesh S l)).2]

lemma Test.near (h : Test S F) (hs : 2 ≤ S) (hx : 0 ≤ x) (hu : x ≤ S/2)
    (hp : S^7 ≤ (P:ℝ)) : |F x - blur P S F x| ≤ 2/S := by
  have hS : 0 < S := by linarith
  have hP : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
  rw [blur_value]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun l : ZMod P =>
    (1/S) * fejer P (corner S x - l.val/P) + (S^3)^2/(P:ℝ)^2)
    (fun l _ => by rw [abs_mul,abs_of_nonneg (fejer_nn _ _)]; exact h.local_error hs hx hu l)).trans ?_)
  rw [sum_add_distrib,← mul_sum,fejer_one,mul_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp
  linarith


def ramp (S b x : ℝ) := max 0 (min 1 (1 + S*(b-x)))

lemma ramp_test (hs : 0 ≤ S) (b : ℝ) : Test S (ramp S b) := by
  refine ⟨fun x => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,fun x y => ?_⟩
  unfold ramp
  have hn := mul_nonneg hs (abs_nonneg (x-y))
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using hn)
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using hn) ?_)))
  rw [show 1+S*(b-x)-(1+S*(b-y)) = S*(y-x) by ring,abs_mul,abs_of_nonneg hs,abs_sub_comm]

lemma ramp_one {b : ℝ} (hs : 0 ≤ S) (hx : x ≤ b) : ramp S b x = 1 := by
  rw [ramp,min_eq_left (le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr hx))),
    max_eq_right zero_le_one]

lemma ramp_zero {b : ℝ} (hs : 0 < S) (hx : b+1/S ≤ x) : ramp S b x = 0 := by
  have h := (div_le_iff₀ hs).mp (by linarith : 1/S ≤ x-b)
  rw [ramp,max_eq_left (min_le_of_right_le (by linarith))]

end DM
end

-- Signal
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def Small (a : ℕ → ℂ) (u : ℝ) := Summable a ∧ ‖∑' n, a n‖ ≤ u
def Signal (X R : ℝ) (D : ℕ → ℂ) :=
  ∀ t : ℝ, |t| ≤ R → Small (fun m => D m * ph (t*(m/X))) (1/R)

variable {S R X u v : ℝ} {a D : ℕ → ℂ} {P : ℕ} [NeZero P]

lemma Small.mono (h : Small a u) (he : u ≤ v) : Small a v := ⟨h.1,h.2.trans he⟩

lemma Small.mul (h : Small a u) (c : ℂ) :
    Small (fun m => a m * c) (u * ‖c‖) := by
  refine ⟨h.1.mul_right c,?_⟩
  rw [tsum_mul_right,norm_mul]
  exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg c)

lemma Small.sum {ι : Type*} {f : ι → ℕ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Small (f i) u) :
    Small (fun m => ∑ i ∈ s, f i m) (s.card * u) := by
  have he := hasSum_sum (fun i hi => (h i hi).1.hasSum)
  refine ⟨he.summable,?_⟩
  rw [he.tsum_eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => u)
    (fun i hi => (h i hi).2)).trans ?_)
  simp

omit [NeZero P] in
lemma Signal.phase (h : Signal X R D) (hs : 1 ≤ S)
    (hp : 8*(P:ℝ) ≤ R) {i j : ℕ} (hi : i ∈ range P) (hj : j ∈ range P) (a : ℝ) :
    Small (fun m => D m * expi (((i:ℝ)-j)*(corner S (m/X)-a))) (1/R) := by
  let t := 2*π*((i:ℝ)-j)/S
  have hS : 0 < S := zero_lt_one.trans_le hs
  have ht : |t| ≤ R := by
    have h1 : (i:ℝ) ≤ P := by exact_mod_cast (mem_range.mp hi).le
    have h2 : (j:ℝ) ≤ P := by exact_mod_cast (mem_range.mp hj).le
    have h3 : |(i:ℝ)-j| ≤ P := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
    unfold t
    rw [abs_div,abs_mul,abs_of_pos hS,abs_of_pos (by positivity : 0 < 2*π)]
    exact (div_le_self (by positivity) hs).trans ((mul_le_mul (by linarith [Real.pi_lt_four])
      h3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 8)).trans hp)
  have he := (h t ht).mul (expi (((i:ℝ)-j)*(1/4-a)))
  rw [expi_norm,mul_one] at he
  convert he using 1
  funext m
  simp only [mul_assoc,DM.expi,← ph_add]
  unfold corner t
  congr 2
  ring

lemma Signal.cell (h : Signal X R D) (hs : 1 ≤ S) (hp : 8*(P:ℝ) ≤ R) (a : ℝ) :
    Small (fun m => D m * (fejer P (corner S (m/X)-a):ℂ)) (1/R) := by
  let f (i j m : ℕ) := D m * expi (((i:ℝ)-j)*(corner S (m/X)-a))
  have h1 (i : ℕ) (hi : i ∈ range P) := Small.sum (f := f i)
    (s := range P) (fun j hj => h.phase hs hp hi hj a)
  have h2 := (Small.sum (f := fun i m => ∑ j ∈ range P, f i j m)
    (s := range P) h1).mul (((P:ℂ)^2)⁻¹)
  have hP : (P:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
  rw [card_range,norm_inv,norm_pow,Complex.norm_natCast,
    show (P:ℝ)*(P*(1/R))*((P:ℝ)^2)⁻¹ = 1/R by field_simp] at h2
  simpa only [fejer_expand,div_eq_mul_inv,← mul_assoc,mul_sum,f] using h2

lemma Signal.test (h : Signal X R D) (hs : 1 ≤ S) (hp : 8*(P:ℝ) ≤ R)
    {F : ℝ → ℝ} (hf : Test S F) :
    Small (fun m => D m * (blur P S F (m/X):ℂ)) ((P:ℝ)/R) := by
  have h0 : 0 ≤ R := le_trans (by positivity) hp
  let g (l : ZMod P) (m : ℕ) :=
    D m * (fejer P (corner S (m/X)-l.val/P):ℂ) * F (mesh S l)
  have hg (l : ZMod P) : Small (g l) (1/R) := by
    refine ((h.cell hs hp (l.val/P)).mul _).mono ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (hf.range _).1]
    exact mul_le_of_le_one_right (by positivity) (hf.range _).2
  have h1 := Small.sum (s := univ) (f := g) fun i _ => hg i
  rw [card_univ,ZMod.card,← div_eq_mul_one_div] at h1
  convert h1 using 1
  funext m
  rw [blur,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun i _ => by unfold g;rw [Complex.ofReal_mul];ring

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup014, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Approx
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def Envelope (B X : ℝ) (D : ℕ → ℂ) : Prop :=
  ∃ A : ℕ → ℝ, Summable A ∧ ∑' m, A m ≤ B ∧ ∀ m : ℕ, ‖D m‖ * (1+m/X) ≤ A m

variable {S R X B : ℝ} {D : ℕ → ℂ} {F : ℝ → ℝ}

lemma Envelope.summable (h : Envelope B X D) (hx : 0 < X) : Summable D := by
  obtain ⟨A,ha,_,he⟩ := h
  exact Summable.of_norm_bounded ha (fun m =>
    (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+(m:ℝ)/X)).trans (he m))

lemma Test.error (h : Test S F) (hs : 2 ≤ S) {x : ℝ} (hx : 0 ≤ x) {P : ℕ} [NeZero P]
    (hp : S^7 ≤ (P:ℝ)) :
    |F x - blur P S F x| ≤ 2/S * (1+x) := by
  have hs' : 0 < S := by linarith
  by_cases hu : x ≤ S/2
  · exact (h.near hs hx hu hp).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  · refine (h.blur_le _ _).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hs']
    linarith

lemma Signal.accuracy (h : Signal X R D) (he : Envelope B X D)
    (hx : 0 < X) (hs : 4 ≤ S) (hr : S^10 ≤ R) (hf : Test S F) :
    Small (fun m => D m * F (m/X)) ((2+2*B)/S) := by
  let P := ⌈S^7⌉₊
  have hs' : 0 < S := by linarith
  have hp : S^7 ≤ (P:ℝ) := Nat.le_ceil _
  have hp' : 0 < (P:ℝ) := (by positivity : 0 < S^7).trans_le hp
  have : NeZero P := ⟨by exact_mod_cast hp'.ne'⟩
  have hR : 0 < R := (by positivity : 0 < S^10).trans_le hr
  have hu : (P:ℝ) ≤ 2*S^7 := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ S^7),
      one_le_pow₀ (by linarith : 1 ≤ S) (n := 7)]
  have h8 : (P:ℝ)/R ≤ 2/S := by
    rw [div_le_div_iff₀ hR hs']
    nlinarith [mul_le_mul_of_nonneg_right hu hs'.le,
      show S^8 ≤ S^10 from pow_le_pow_right₀ (by linarith) (by decide)]
  have h16 : 8*(P:ℝ) ≤ R := by
    have h' : 16 ≤ S^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hs 3]
    nlinarith [mul_le_mul_of_nonneg_right h' (pow_nonneg hs'.le 7)]
  obtain ⟨h1,h2⟩ := h.test (by linarith : 1 ≤ S) h16 hf
  obtain ⟨A,ha,hb,ha'⟩ := he
  let e (m : ℕ) := D m * F (m/X) - D m * (blur P S F (m/X):ℂ)
  have hm (m : ℕ) : ‖e m‖ ≤ 2/S * A m := by
    unfold e
    rw [← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hf.error (by linarith) (by positivity) hp) (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha' _) (by positivity)
  have he' := Summable.of_norm_bounded (ha.mul_left _) hm
  have h3 := he'.hasSum.norm_le_of_bounded (ha.hasSum.mul_left _) hm
  have hh := he'.hasSum.add h1.hasSum
  simp only [e,sub_add_cancel] at hh
  refine ⟨hh.summable,?_⟩
  rw [hh.tsum_eq]
  refine (norm_add_le _ _).trans ((add_le_add (h3.trans
    (mul_le_mul_of_nonneg_left hb (by positivity))) (h2.trans h8)).trans ?_)
  right
  ring

end DM
end

-- Boundary
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def Window (S X E : ℝ) (D : ℕ → ℂ) : Prop :=
  ∀ M : ℕ, ‖∑' n : ℕ, D n * ramp S (M/X) (n/X)‖ ≤ E

def overhang (S X : ℝ) (M H : ℕ) (A : ℕ → ℝ) :=
  ∑ n ∈ Ioc M (M+H), A n * ramp S (M/X) (n/X)

def diff (A B : ℕ → ℝ) (n : ℕ) : ℂ := A n - B n

variable {S R X E B : ℝ} {A L : ℕ → ℝ} {H M : ℕ} {D : ℕ → ℂ}

lemma Signal.window (h : Signal X R D) (he : Envelope B X D)
    (hx : 0 < X) (hs : 4 ≤ S) (hr : S^10 ≤ R) :
    Window S X ((2+2*B)/S) D :=
  fun _ => (h.accuracy he hx hs hr (ramp_test (by linarith : 0 ≤ S) _)).2

lemma ioc_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (h : a ≤ b) (g : b ≤ c) :
    ∑ n ∈ Ioc a c, f n = (∑ n ∈ Ioc a b, f n) + ∑ n ∈ Ioc b c, f n := by
  rw [← Ioc_union_Ioc_eq_Ioc h g,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]

lemma Window.split (h : Window S X E D) (h0 : D 0 = 0)
    (hx : 0 < X) (hs : 0 < S) (hh : X/S ≤ H) (M : ℕ) :
    ‖(∑ n ∈ Ioc 0 M, D n) + ∑ n ∈ Ioc M (M+H), D n * ramp S (M/X) (n/X)‖ ≤ E := by
  have hz (n : ℕ) (hn : n ∉ Ioc 0 (M+H)) :
      D n * ramp S (M/X) (n/X) = 0 := by
    rcases n.eq_zero_or_pos with h'|h'
    · rw [h',h0,zero_mul]
    have hm : (M:ℝ)+H ≤ n := by
      rw [mem_Ioc,not_and] at hn
      exact_mod_cast le_of_not_ge (hn h')
    have he : (M:ℝ)/X+1/S ≤ n/X := by
      rw [← show X/S/X = 1/S by field_simp,← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hx.le
    rw [ramp_zero hs he,Complex.ofReal_zero,mul_zero]
  have e := h M
  rw [tsum_eq_sum hz,ioc_split _ (Nat.zero_le M) (Nat.le_add_right M H)] at e
  have he (n : ℕ) (hn : n ∈ Ioc 0 M) : D n * ramp S (M/X) (n/X) = D n := by
    have hm : (n:ℝ) ≤ M := by exact_mod_cast (mem_Ioc.mp hn).2
    rw [ramp_one hs.le (div_le_div_of_nonneg_right hm hx.le),Complex.ofReal_one,mul_one]
  rwa [sum_congr rfl he] at e

lemma Window.padded (h : Window S X E (diff A L)) (ha : A 0 = 0) (hl : L 0 = 0)
    (hx : 0 < X) (hs : 0 < S) (hh : X/S ≤ H) (M : ℕ) :
    |(∑ n ∈ Ioc 0 M, A n) - (∑ n ∈ Ioc 0 M, L n) +
      (overhang S X M H A - overhang S X M H L)| ≤ E := by
  have e := h.split (by simp [diff,ha,hl]) hx hs hh M
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simpa only [diff,sub_mul,sum_sub_distrib,overhang,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_sub,Complex.ofReal_mul] using e

lemma overhang_nn (ha : ∀ n, 0 ≤ A n) (hs : 0 ≤ S) (X : ℝ) (M H : ℕ) :
    0 ≤ overhang S X M H A := sum_nonneg fun n _ =>
  mul_nonneg (ha n) ((ramp_test hs _).range _).1

lemma overhang_le (ha : ∀ n, 0 ≤ A n) (hs : 0 ≤ S) (X : ℝ) (M H : ℕ) :
    overhang S X M H A ≤ ∑ n ∈ Ioc M (M+H), A n := sum_le_sum fun n _ =>
  mul_le_of_le_one_right (ha n) ((ramp_test hs _).range _).2


lemma Window.sharp (h : Window S X E (diff A L)) (ha : A 0 = 0) (hl : L 0 = 0)
    (hx : 0 < X) (hs : 0 < S) (hh : X/S ≤ H)
    (ha' : ∀ n, 0 ≤ A n) (hl' : ∀ n, 0 ≤ L n)
    {u : ℝ} (hu : 0 ≤ u) (he : 0 ≤ E) (M : ℕ) (hc : ∀ n ≤ M+H, L n ≤ u) :
    |(∑ n ∈ Ioc 0 M, A n) - ∑ n ∈ Ioc 0 M, L n| ≤ E + H*u ∧
    overhang S X M H A ≤ 2 * (E + H*u) := by
  have cap (a b : ℕ) (hb : b ≤ M+H) (hab : b ≤ a+H) :
      ∑ n ∈ Ioc a b, L n ≤ H*u := by
    refine (sum_le_card_nsmul _ _ _ (fun n hn => hc n ((mem_Ioc.mp hn).2.trans hb))).trans ?_
    rw [Nat.card_Ioc,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b-a ≤ H by omega)) hu
  have h0 := (abs_le.mp (h.padded ha hl hx hs hh M)).2
  have h1 := (overhang_le hl' hs.le X M H).trans (cap _ _ le_rfl le_rfl)
  have h2 := overhang_nn ha' hs.le X M H
  have h3 : -(E+H*u) ≤ (∑ n ∈ Ioc 0 M, A n) - ∑ n ∈ Ioc 0 M, L n := by
    by_cases hm : H ≤ M
    · have h4 := (abs_le.mp (h.padded ha hl hx hs hh (M-H))).1
      have h5 := overhang_le ha' hs.le X (M-H) H
      rw [Nat.sub_add_cancel hm] at h5
      have h6 := overhang_nn hl' hs.le X (M-H) H
      have h7 := cap (M-H) M (by omega) (by omega)
      rw [ioc_split A (Nat.zero_le (M-H)) (Nat.sub_le M H),
        ioc_split L (Nat.zero_le (M-H)) (Nat.sub_le M H)]
      linarith
    · have h4 := cap 0 M (by omega) (by omega)
      have h5 : 0 ≤ ∑ n ∈ Ioc 0 M, A n := sum_nonneg fun n _ => ha' n
      linarith
  exact ⟨abs_le.mpr ⟨h3,by linarith⟩,by linarith⟩

lemma Window.sharp_signed (h : Window S X E D) (h0 : D 0 = 0)
    (hx : 0 < X) (hs : 0 < S) (hh : X/S ≤ H)
    (hd : ∀ n, ‖D n‖ ≤ A n) (M : ℕ) :
    ‖∑ n ∈ Ioc 0 M, D n‖ ≤ E + overhang S X M H A := by
  have h1 := h.split h0 hx hs hh M
  let T := ∑ n ∈ Ioc M (M+H), D n * ramp S (M/X) (n/X)
  rw [← add_sub_cancel_right (∑ n ∈ Ioc 0 M, D n) T]
  refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
  unfold T
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  have hp := ((ramp_test hs.le ((M:ℝ)/X)).range ((n:ℝ)/X)).1
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (hd n) hp

end DM
end

-- Reserve
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {k N q : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R X t c B : ℝ} {U V : ℕ → ℝ}

lemma atom_ge (k : ℕ) (hx : 0 < X) (n : ℕ) : 0 ≤ atom k X n := by
  unfold atom; positivity

lemma atom_zero (hk : 2 ≤ k) (X : ℝ) : atom k X 0 = 0 := by
  simp [atom,zero_pow (show k-1 ≠ 0 by omega)]

lemma atom_bd (k : ℕ) (hx : 0 < X) (hk : 2 ≤ k) {n : ℕ} (hn : (n:ℝ) ≤ 2*X) :
    atom k X n ≤ 2^(k-1)/X := by
  unfold atom
  have he : Real.exp (-((n:ℝ)/X)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine (mul_le_of_le_one_right (by positivity) he).trans ?_
  rw [show X^k = X^(k-1)*X by rw [← pow_succ,Nat.sub_add_cancel (by omega)],← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by rw [← mul_pow];gcongr)) hx.le

lemma atom_moment (k : ℕ) (hx : 0 < X) (n : ℕ) :
    atom k X n * (1+n/X) ≤ 2^(k+1) * atom k (2*X) n := by
  let t := (n:ℝ)/(2*X)
  have h1 : 1+(n:ℝ)/X ≤ 2 * Real.exp t := by
    have e : (n:ℝ)/X = t+t := by unfold t; ring
    linarith [Real.add_one_le_exp t]
  refine (mul_le_mul_of_nonneg_left h1 (atom_ge k hx n)).trans ?_
  unfold atom
  have he : Real.exp (-((n:ℝ)/X)) * Real.exp t = Real.exp (-((n:ℝ)/(2*X))) := by
    rw [← Real.exp_add];unfold t;congr 1;ring
  rw [← he,mul_pow,pow_succ]
  right
  field_simp

def loadWeight (k : ℕ) (X : ℝ) (U : ℕ → ℝ) (n : ℕ) := atom k X n * U n

def Reserve (k : ℕ) (X B : ℝ) (U : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ U n) ∧ Summable (loadWeight k X U) ∧ ∑' m, loadWeight k X U m ≤ B

lemma reserve_of_amp (hU : ∀ n, 0 ≤ U n)
    (hs : Summable (pulse k X 0 (fun n => (U n:ℂ))))
    (h : ‖amp k X 0 (fun n => (U n:ℂ))‖ ≤ B) : Reserve k X B U := by
  have he : pulse k X 0 (fun n => (U n:ℂ)) = fun n => (loadWeight k X U n:ℂ) := by
    funext n; simp [pulse,ph,loadWeight]
  rw [amp,he,← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs] at h
  rw [he] at hs
  exact ⟨hU,Complex.summable_ofReal.mp hs,(le_abs_self _).trans h⟩

lemma Reserve.envelope (h : Reserve k (2*X) B U) (hx : 0 < X) {D : ℕ → ℂ}
    (hd : ∀ m, ‖D m‖ ≤ loadWeight k X U m) :
    Envelope (2^(k+1)*B) X D := by
  refine ⟨fun m => 2^(k+1)*loadWeight k (2*X) U m,h.2.1.mul_left _,?_,fun m => ?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h.2.2 (by positivity)
  · refine (mul_le_mul_of_nonneg_right (hd m) (by positivity : 0 ≤ 1+(m:ℝ)/X)).trans ?_
    dsimp only [loadWeight]
    rw [mul_right_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (atom_moment k hx m) (h.1 m)

lemma Reserve.add {D : ℝ} (h : Reserve k X B U) (g : Reserve k X D V) :
    Reserve k X (B+D) (U+V) := by
  have he : loadWeight k X (U+V) = fun m => loadWeight k X U m + loadWeight k X V m := by
    ext m; simp [loadWeight,mul_add]
  rw [Reserve,he]
  exact ⟨fun m => add_nonneg (h.1 m) (g.1 m), h.2.1.add g.2.1,
    by rw [h.2.1.tsum_add g.2.1]; exact add_le_add h.2.2 g.2.2⟩

lemma Reserve.const_mul (h : Reserve k X B U) (hc : 0 ≤ c) :
    Reserve k X (c*B) (fun m => c * U m) := by
  have he : loadWeight k X (fun m => c * U m) = fun m => c * loadWeight k X U m := by
    ext m; unfold loadWeight;ring
  rw [Reserve,he]
  exact ⟨fun m => mul_nonneg hc (h.1 m),h.2.1.mul_left _,
    by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left h.2.2 hc⟩


lemma flat_summable (hk : 1 ≤ k) (hx : 0 < X) (t : ℝ) : Summable (pulse k X t 1) :=
  (summable_mul_left_iff (pow_ne_zero k (hzeta_ne t))).mp (flat_sum hk hx t).summable

lemma flat_limit (hk : 1 ≤ k) :
    Tendsto (fun X => amp k X 0 1) atTop (𝓝 ((k-1).factorial:ℂ)) := by
  have h1 : Tendsto (fun X : ℝ => beamQ X 0) atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0))
    simpa [beamQ,hzeta,Function.comp_def] using h
  have h2 := (gammaModel_diff (k-1)).continuousAt.tendsto.comp h1
  rw [gammaModel_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  simpa [hzeta] using (flat_amp hk hx 0).symm

lemma large_flat (hk : 1 ≤ k) :
    ∀ᶠ X : ℝ in atTop, Reserve k X (1+(k-1).factorial) 1 := by
  filter_upwards [(Metric.tendsto_nhds.mp (flat_limit hk)) 1 one_pos,
    eventually_gt_atTop (0:ℝ)] with X h hx
  refine reserve_of_amp (fun _ => zero_le_one) (flat_summable hk hx 0) ?_
  change ‖amp k X 0 1‖ ≤ _
  rw [dist_eq_norm] at h
  simpa only [sub_add_cancel,Complex.norm_natCast] using
    ((norm_add_le (amp k X 0 1 - ((k-1).factorial:ℂ)) ((k-1).factorial:ℂ)).trans
      (add_le_add h.le le_rfl))

end DM
end

-- Remainder
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {N k q : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R X S B c : ℝ} {W : ℕ → ℂ}

def remainder (k : ℕ) (X : ℝ) (W : ℕ → ℂ) (c : ℝ) (n : ℕ) :=
  (atom k X n:ℂ) * (W n - c)
def flatWeight (k : ℕ) (X c : ℝ) := loadWeight k X (fun _ => c)
def formWeight (k : ℕ) (a : ℕ → ℂ) (X : ℝ) := loadWeight k X (wt k a)
def formCost (k : ℕ) (a : ℕ → ℂ) := 1 + mass k a * (1 + (k-1).factorial)
def envelopeCost (k : ℕ) (a : ℕ → ℂ) :=
  2^(k+1) * (formCost k a + mass k a * (1 + (k-1).factorial))

lemma Accurate.sig (g : Accurate k R X W c) (hx : 0 < X) (hk : 1 ≤ k) :
    Signal X R (remainder k X W c) := by
  intro t ht
  obtain ⟨hs,h⟩ := g t ht
  have he : (fun m => remainder k X W c m * ph (t*(m/X))) =
      fun m => pulse k X t W m - (c:ℂ) * pulse k X t 1 m := by
    funext m
    simp only [remainder,pulse,Pi.one_apply]
    ring
  have h1 := (flat_summable hk hx t).mul_left (c:ℂ)
  rw [he]
  refine ⟨hs.sub h1,?_⟩
  rw [hs.tsum_sub h1,tsum_mul_left]
  exact h

lemma reserve_upper (hx : 0 < X) (h : Reserve k X B 1) :
    ‖amp k X 0 1‖ ≤ B := by
  have he : pulse k X 0 1 = fun m => (loadWeight k X 1 m:ℂ) := by
    funext m; simp [pulse,ph,loadWeight]
  rw [amp,he,← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans (le_of_eq (abs_of_nonneg ?_)) h.2.2
  exact tsum_nonneg fun m => by simp [loadWeight]; exact atom_ge k hx m

lemma form_reserve (f : Form N k χ a) (hr : 1 ≤ R) (hx : 0 < X)
    (h1 : Accurate k R X (plain k a) (mass k a))
    (h2 : Reserve k X (1+(k-1).factorial) 1) :
    Reserve k X (formCost k a) (wt k a) := by
  obtain ⟨hs,h⟩ := h1 0 (by rw [abs_zero];linarith)
  have hm := mass_pos f
  refine reserve_of_amp (fun m => wt_nonneg m) hs ?_
  change ‖amp k X 0 (plain k a)‖ ≤ _
  let L := (mass k a:ℂ) * amp k X 0 1
  have hb : ‖L‖ ≤ mass k a * (1+(k-1).factorial) := by
    unfold L
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hm.le]
    exact mul_le_mul_of_nonneg_left (reserve_upper hx h2) hm.le
  simpa only [sub_add_cancel,formCost] using
    ((norm_add_le (amp k X 0 (plain k a)-L) L).trans
      (add_le_add (h.trans (one_div_le_one_div_of_le one_pos hr |>.trans_eq (by simp))) hb))

lemma envelope_pos (f : Form N k χ a) : 0 ≤ envelopeCost k a := by
  have := mass_pos f
  unfold envelopeCost formCost
  positivity

lemma remainder_window (f : Form N k χ a) (hs : 4 ≤ S) (hr : S^10 ≤ R)
    (hx : 0 < X) (hW : ∀ n, ‖W n‖ ≤ wt k a n) (hc : c ∈ Set.Icc 0 (mass k a))
    (he : Accurate k R X W c)
    (h1 : Accurate k R (2*X) (plain k a) (mass k a))
    (h2 : Reserve k (2*X) (1+(k-1).factorial) 1) :
    Window S X ((2+2*envelopeCost k a)/S) (remainder k X W c) := by
  have h := form_reserve f ((one_le_pow₀ (by linarith : 1 ≤ S)).trans hr)
    (by positivity) h1 h2
  refine (he.sig hx (by have := f.weight;omega)).window
    ((h.add (h2.const_mul (mass_pos f).le)).envelope hx ?_) hx hs hr
  intro n
  simp only [remainder,norm_mul,Complex.norm_real,Real.norm_of_nonneg (atom_ge k hx n),
    loadWeight,Pi.add_apply,Pi.one_apply,mul_one]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (atom_ge k hx _)
  rw [Complex.norm_real,Real.norm_of_nonneg hc.1]
  exact add_le_add (hW _) hc.2


lemma plain_bound (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : ‖plain k a n‖ ≤ wt k a n := by
  rw [plain,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]

lemma twisted_bound (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twisted k a ψ n‖ ≤ wt k a n := by
  rw [twisted,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (plain_bound _ _ _)

lemma remainder_plain (k : ℕ) (a : ℕ → ℂ) (X c : ℝ) :
    remainder k X (plain k a) c = diff (formWeight k a X) (flatWeight k X c) := by
  funext m
  simp [remainder,plain,diff,loadWeight,formWeight,flatWeight,mul_sub]

lemma remainder_twist (hx : 0 < X) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖remainder k X (twisted k a ψ) 0 n‖ ≤ formWeight k a X n := by
  rw [remainder,Complex.ofReal_zero,sub_zero,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (atom_ge _ hx _)]
  exact mul_le_mul_of_nonneg_left (twisted_bound _ _ _ _) (atom_ge _ hx _)

end DM
end

-- Cutoff
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {N k q : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R X S : ℝ}

def endCost (k : ℕ) (a : ℕ → ℂ) :=
  3 * (2+2*envelopeCost k a + 2 * (2^(k-1) * mass k a))

lemma end_pos (f : Form N k χ a) : 0 < endCost k a := by
  have := envelope_pos f
  have := mass_pos f
  unfold endCost
  positivity

lemma end_bounds (f : Form N k χ a) (hs : 4 ≤ S) (hr : S^10 ≤ R)
    (hX : S ≤ X) (hp : Accurate k R X (plain k a) (mass k a))
    (h1 : Accurate k R (2*X) (plain k a) (mass k a))
    (h2 : Reserve k (2*X) (1+(k-1).factorial) 1) (M : ℕ) (hm : (M:ℝ) ≤ X) :
    ‖∑ n ∈ Ioc 0 M, remainder k X (plain k a) (mass k a) n‖ ≤ endCost k a/S ∧
    ∀ (q : ℕ) (ψ : DirichletCharacter ℂ q), Accurate k R X (twisted k a ψ) 0 →
      ‖∑ n ∈ Ioc 0 M, remainder k X (twisted k a ψ) 0 n‖ ≤ endCost k a/S := by
  let H := ⌈X/S⌉₊
  have hs0 : 0 < S := by linarith
  have hx : 0 < X := hs0.trans_le hX
  have hH : X/S ≤ H := Nat.le_ceil _
  have hu : (H:ℝ) ≤ 2*X/S := by
    rw [mul_div_assoc]
    have he := Nat.ceil_lt_add_one (show 0 ≤ X/S by positivity)
    unfold H
    linarith [(one_le_div hs0).mpr hX]
  have hv : (H:ℝ) ≤ X := hu.trans ((div_le_iff₀ hs0).mpr (by nlinarith))
  have hma := mass_pos f
  have hen := envelope_pos f
  have he := remainder_window f hs hr hx (plain_bound k a)
    ⟨hma.le,le_rfl⟩ hp h1 h2
  rw [remainder_plain] at he
  have ha : ∀ n, 0 ≤ formWeight k a X n := fun n =>
    mul_nonneg (atom_ge _ hx _) (wt_nonneg n)
  have hl : ∀ n, 0 ≤ flatWeight k X (mass k a) n := fun n =>
    mul_nonneg (atom_ge _ hx _) hma.le
  let B := 2^(k-1) * mass k a
  have hB : 0 < B := by unfold B;positivity
  have hb (n : ℕ) (hn : n ≤ M+H) : flatWeight k X (mass k a) n ≤ B/X := by
    have h' : (n:ℝ) ≤ 2*X := le_trans (by exact_mod_cast hn : (n:ℝ) ≤ (M:ℝ)+H) (by linarith)
    unfold flatWeight loadWeight B
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (atom_bd _ hx f.weight h') hma.le
  obtain ⟨h3,h4⟩ := he.sharp (by simp [formWeight,loadWeight,atom_zero f.weight])
    (by simp [flatWeight,loadWeight,atom_zero f.weight]) hx hs0 hH ha hl (by positivity)
    (by positivity) M hb
  have h5 : (H:ℝ)*(B/X) ≤ 2*B/S := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ B/X)).trans ?_
    apply le_of_eq
    field_simp
  have h6 : endCost k a/S = 3*((2+2*envelopeCost k a)/S+2*B/S) := by
    unfold endCost B; ring
  have h7 : 0 ≤ (2+2*envelopeCost k a)/S := by positivity
  have h8 : 0 ≤ 2*B/S := by positivity
  rw [h6]
  constructor
  · rw [remainder_plain]
    simp only [diff,sum_sub_distrib,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    linarith
  · intro q ψ hh
    have h9 := remainder_window f hs hr hx (twisted_bound k a ψ)
      ⟨le_rfl,hma.le⟩ hh h1 h2
    exact (h9.sharp_signed (by simp [remainder,atom_zero f.weight]) hx hs0 hH
      (remainder_twist hx ψ) M).trans (by linarith)

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup015, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Abel
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {k l n : ℕ} {X B S : ℝ}

lemma partial_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (hf : f 0 = 0) (n : ℕ) :
    ∑ i ∈ range (n+1), f i = ∑ i ∈ Ioc 0 n, f i := by
  rw [show range (n+1) = insert 0 (Ioc 0 n) by
    ext i; simp only [mem_range,mem_insert,mem_Ioc];omega,
    sum_insert (by simp),hf,zero_add]

lemma abel_down (f : ℕ → ℂ) (w : ℕ → ℝ) (h0 : f 0 = 0) (h : l < n)
    (hf : ∀ i ≤ n, ‖∑ j ∈ Ioc 0 i, f j‖ ≤ B)
    (hw : ∀ i ∈ Ioc l n, 0 ≤ w i)
    (hm : ∀ i ∈ Ioc l (n-1), w (i+1) ≤ w i) :
    ‖∑ i ∈ Ioc l n, w i • f i‖ ≤ 2 * w (l+1) * B := by
  have h1 (i : ℕ) (hi : i ≤ n) : ‖∑ j ∈ range (i+1), f j‖ ≤ B := by
    rw [partial_range f h0]; exact hf i hi
  have h2 (a i : ℕ) (ha : a ∈ Ioc l n) (hi : i ≤ n) :
      ‖w a • ∑ j ∈ range (i+1), f j‖ ≤ w a * B := by
    rw [norm_smul,Real.norm_of_nonneg (hw _ ha)]
    exact mul_le_mul_of_nonneg_left (h1 _ hi) (hw _ ha)
  have hd (i : ℕ) (hi : i ∈ Ioc l (n-1)) :
      ‖(w (i+1)-w i) • ∑ j ∈ range (i+1), f j‖ ≤ (w i-w (i+1))*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hm i hi)),neg_sub]
    exact mul_le_mul_of_nonneg_left (h1 _ ((mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)))
      (sub_nonneg.mpr (hm i hi))
  rw [sum_Ioc_by_parts w f h]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h2 n n (mem_Ioc.mpr ⟨h,le_rfl⟩) le_rfl)
      (h2 (l+1) l (mem_Ioc.mpr ⟨by omega,by omega⟩) h.le))) ((norm_sum_le _ _).trans
        (sum_le_sum hd))).trans ?_)
  rw [← sum_mul,show Ioc l (n-1) = Ico (l+1) n by
    ext i;rw [mem_Ioc,mem_Ico];omega,sum_sub_distrib]
  have he := sum_Ico_sub w (show l+1 ≤ n from h)
  rw [sum_sub_distrib] at he
  linear_combination -B*he

def compensation (k : ℕ) (X : ℝ) (m : ℕ) := (X/m)^(k-1) * Real.exp (m/X)

lemma comp_atom (hk : 1 ≤ k) (hx : 0 < X) (hn : 0 < n) :
    compensation k X n * atom k X n = 1/X := by
  unfold compensation atom
  rw [div_pow,Real.exp_neg,show X^k = X^(k-1) * X by rw [← pow_succ,
    Nat.sub_add_cancel hk]]
  field_simp

lemma comp_down (hk : 2 ≤ k) (hx : 0 < X) (hl : 0 < l) (h : l ≤ n) (hn : (n:ℝ) ≤ X) :
    compensation k X n ≤ compensation k X l := by
  have h0 : 0 < (l:ℝ) := by exact_mod_cast hl
  have h1 : (l:ℝ) ≤ n := by exact_mod_cast h
  have h2 := h0.trans_le h1
  have he : (l:ℝ)/n ≤ Real.exp (l/X-n/X) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    nlinarith
  have he' : ((l:ℝ)/n)^(k-1) ≤ (l:ℝ)/n :=
    pow_le_of_le_one (by positivity) ((div_le_one h2).mpr h1) (by omega)
  unfold compensation
  rw [show X/(n:ℝ) = X/l*((l:ℝ)/n) by field_simp,mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.exp_sub] at he
  exact (le_div_iff₀ (Real.exp_pos _)).mp (he'.trans he)


lemma remove_weight (hk : 2 ≤ k) (hx : 0 < X) (hs : 0 < S)
    (W : ℕ → ℂ) (c : ℝ) {E B : ℝ} (he : 0 ≤ E) (hb : 0 ≤ B)
    (h : ∀ m : ℕ, (m:ℝ) ≤ X →
      ‖∑ i ∈ Ioc 0 m, remainder k X W c i‖ ≤ E / S^k)
    (hf : ∀ m : ℕ, ‖∑ i ∈ Ioc 0 m, (W i - c)‖ ≤ B*m)
    (hn : (n:ℝ) ≤ X) :
    ‖∑ i ∈ Ioc 0 n, (W i - c)‖ ≤ (B+6*E)*X/S := by
  let m := ⌊X/S⌋₊
  have hm : (m:ℝ) ≤ X/S := Nat.floor_le (by positivity)
  have hm' : X/S < ((m+1:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using
    (Nat.lt_floor_add_one (X/S))
  have h0 : B*(X/S) + 6*E*(X/S) = (B+6*E)*X/S := by ring
  rw [← h0]
  by_cases hc : n ≤ m
  · refine (hf n).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hc).trans hm) hb
  have hmn : m < n := not_le.mp hc
  have hmn' : ((m+1:ℕ):ℝ) ≤ X := (Nat.cast_le.mpr hmn).trans hn
  have hc1 : compensation k X (m+1) ≤ S^(k-1)*3 := by
    unfold compensation
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) ?_ (by positivity) (by positivity)
    · exact (div_le_iff₀ (by positivity)).mpr ((div_lt_iff₀' hs).mp hm').le
    · exact (Real.exp_le_exp.mpr ((div_le_one hx).mpr hmn')).trans
        (by linarith [Real.exp_one_lt_d9])
  have he1 := abel_down (remainder k X W c) (compensation k X)
    (by simp [remainder,atom_zero hk]) hmn
    (fun i hi => h i ((Nat.cast_le.mpr hi).trans hn))
    (fun i _ => by unfold compensation;positivity) (fun i hi => by
      obtain ⟨hi1,hi2⟩ := mem_Ioc.mp hi
      exact comp_down hk hx (by omega) (by omega)
        ((Nat.cast_le.mpr (show i+1 ≤ n by omega)).trans hn))
  have he2 : ‖∑ i ∈ Ioc m n, (W i - c)‖ ≤ 6*E*(X/S) := by
    have he3 : ∀ i ∈ Ioc m n, compensation k X i • remainder k X W c i =
        (1/X) • (W i - c) := by
      intro i hi
      rw [remainder,Complex.real_smul,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
        comp_atom (by omega) hx (by have := (mem_Ioc.mp hi).1;omega)]
    rw [sum_congr rfl he3,← smul_sum,norm_smul,Real.norm_of_nonneg (by positivity),
      one_div,inv_mul_le_iff₀ hx] at he1
    refine he1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc1 (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) hx.le).trans ?_)
    apply le_of_eq
    rw [show S^k = S^(k-1)*S by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp
    ring
  rw [ioc_split _ (Nat.zero_le m) hmn.le]
  exact (norm_add_le _ _).trans (add_le_add ((hf _).trans (mul_le_mul_of_nonneg_left hm hb)) he2)


lemma absolute_prefix {a : ℕ → ℂ} {W : ℕ → ℂ} {c : ℝ}
    (h : ∀ n : ℕ, ∑ m ∈ Ioc 0 n, wt k a m ≤ B*n)
    (hw : ∀ n, ‖W n‖ ≤ wt k a n) (hc : c ∈ Set.Icc 0 S) (m : ℕ) :
    ‖∑ i ∈ Ioc 0 m, (W i - c)‖ ≤ (B+S)*m := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun i => wt k a i + S)
    (fun i _ => ?_)).trans ?_)
  swap
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,add_mul,mul_comm S]
    exact add_le_add (h m) le_rfl
  · exact (norm_sub_le _ _).trans (add_le_add (hw i) (by
      rw [Complex.norm_real,Real.norm_of_nonneg hc.1]; exact hc.2))

end DM
end

-- Range
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {k N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

def RangeBound (W : ℕ → ℂ) (X c E : ℝ) : Prop :=
  ∀ n : ℕ, (n:ℝ) ≤ X → ‖∑ m ∈ Ioc 0 n, (W m - c)‖ ≤ E

theorem effective_range (f : Form N k χ a) (h : ¬ CM a) :
    ∃ (B : ℝ) (d : ℕ), 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℝ, T^d ≤ X →
      RangeBound (plain k a) X (mass k a) (B*X/T) ∧
      ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → (q:ℝ) ≤ T →
        RangeBound (twisted k a ψ) X 0 (B*X/T) := by
  obtain ⟨b,hb,hb'⟩ := f.wave.mean
  obtain ⟨d,hd⟩ := effective f h
  have hm := mass_pos f
  have he := end_pos f
  let B := b + mass k a + 6*endCost k a
  let D := k*10*(d+1)
  have hk := f.weight
  refine ⟨B,D,by unfold B; positivity,?_⟩
  obtain ⟨x,hx⟩ := eventually_atTop.1 (large_flat (show 1 ≤ k by omega))
  obtain ⟨r,hr⟩ := eventually_atTop.1 hd
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop r,eventually_ge_atTop x]
    with T ht htr htx X hX
  let S := T^k
  let R := S^10
  have ht1 : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have htS : T ≤ S := le_self_pow₀ ht1 (by omega)
  have hS : 4 ≤ S := ht.trans htS
  have hSR : S ≤ R := le_self_pow₀ (by linarith : 1 ≤ S) (by decide)
  have hRX : R^(d+1) ≤ X := by
    unfold D at hX
    rw [pow_mul,pow_mul] at hX
    exact hX
  have hRX' : R ≤ X := (le_self_pow₀ (show 1 ≤ R by linarith) (Nat.succ_ne_zero d)).trans hRX
  have hRXd : R^d ≤ X := (pow_le_pow_right₀ (show 1 ≤ R by linarith) (Nat.le_succ d)).trans hRX
  have hx0 : 0 < X := by linarith
  have hflat := hx (2*X) (by linarith)
  have h1 := hr R (by linarith)
  have h2 := (h1 (2*X) (by linarith)).1
  obtain ⟨h3,h4⟩ := h1 X hRXd
  have h5 := end_bounds f hS (le_refl R) (by linarith : S ≤ X) h3 h2 hflat
  constructor
  · intro n hn
    exact remove_weight hk hx0 ht' _ _ he.le (add_nonneg hb.le hm.le)
      (fun i hi => (h5 i hi).1)
      (absolute_prefix hb' (plain_bound _ _) ⟨hm.le,le_rfl⟩) hn
  · intro q _ ψ hne hq n hn
    have h6 := h4 q ψ hne (by linarith)
    exact remove_weight hk hx0 ht' _ _ he.le (add_nonneg hb.le hm.le)
      (fun i hi => (h5 i hi).2 q ψ h6)
      (absolute_prefix hb' (twisted_bound _ _ ψ) ⟨le_rfl,hm.le⟩) hn


def mean (W : ℕ → ℝ) := limUnder atTop (fun X : ℕ => (∑ n ∈ Icc 1 X, W n)/(X:ℝ))

lemma wt_sum_bound {X : ℕ} {B : ℝ} (h : RangeBound (plain k a) X (mass k a) B) :
    |(∑ n ∈ Icc 1 X, wt k a n) - mass k a * X| ≤ B := by
  have he := h X le_rfl
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at he
  rw [show Icc 1 X = Ioc 0 X by ext;rw [mem_Icc,mem_Ioc];omega,
    ← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_comm (mass k a:ℂ)]
  exact he

theorem mean_tends (f : Form N k χ a) (h : ¬ CM a) :
    Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, wt k a n)/(X:ℝ)) atTop (𝓝 (mass k a)) := by
  obtain ⟨B,d,hB,hd⟩ := effective_range f h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨T,ht,hu,hv⟩ := (hd.and ((eventually_gt_atTop (B/ε)).and
    (eventually_gt_atTop (0:ℝ)))).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T^d)),
    eventually_gt_atTop 0] with X hx hx'
  have hx0 : 0 < (X:ℝ) := by exact_mod_cast hx'
  have h1 := wt_sum_bound (ht X hx).1
  rw [Real.dist_eq,div_sub' hx0.ne',mul_comm (X:ℝ) (mass k a),abs_div,abs_of_pos hx0,div_lt_iff₀ hx0]
  refine h1.trans_lt ?_
  rw [div_lt_iff₀ hv]
  nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hu) hx0]

lemma mean_eq (f : Form N k χ a) (h : ¬ CM a) : mean (wt k a) = mass k a :=
  (mean_tends f h).limUnder_eq

end DM
end
end SignedDelta
