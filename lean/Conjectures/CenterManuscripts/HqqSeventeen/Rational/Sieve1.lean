import Conjectures.CenterManuscripts.HqqDenominatorGuard.Sieve
import Conjectures.CenterManuscripts.HqqDenominatorGuard.SplitProduct
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Selection

-- Rational.Align.Euler
section

/-!
Euler factors for two Gaussian norms and twenty-two further primes.
At an odd prime q, the number of representations of each nonzero norm
is q minus the character of -1. Multiplying by the split-prime factor
of HqqDenominatorGuard.SplitProduct cancels this term after allowing
one ordinary prime factor. This gives a direct comparison with one
split product squared and twenty-two ordinary products.
-/

namespace Hqq17.Align.Sift

open HqqTwin.RowProof HqqTwin.RowProof.Euler GreenTao
open Filter Finset DirichletCharacter ZMod
open scoped Classical Topology
noncomputable section

private theorem gaussian_character :
    ∃ χ : DirichletCharacter ℂ 4, χ ≠ 1 ∧ χ.IsQuadratic ∧
      ∀ q : ℕ, q.Prime → 2 * 1 < q → ¬ IsSquare (-(↑(1 : ℕ) : ZMod q)) → χ q = -1 := by
  let χ : DirichletCharacter ℂ 4 := χ₄.ringHomComp (Int.castRingHom ℂ)
  refine ⟨χ,?_,isQuadratic_χ₄.comp (Int.castRingHom ℂ),?_⟩
  · have h : χ (-1) = -1 := by
      change (χ₄ (-1) : ℂ) = -1
      rw [show χ₄ (-1) = -1 by decide,Int.cast_neg,Int.cast_one]
    intro he
    rw [he,MulChar.one_apply (by simp)] at h
    norm_num at h
  intro q hq hq2 hn
  let _ : Fact q.Prime := ⟨hq⟩
  have he : legendreSym q (-1) = -1 := by
    apply (legendreSym.eq_neg_one_iff q).mpr
    simpa using hn
  rw [legendreSym.at_neg_one (by omega)] at he
  change (χ₄ q : ℂ) = -1
  rw [he,Int.cast_neg,Int.cast_one]

/-- Specialization of the argument proving the verified split_product
to discriminant -4. Its general comparison and pole lemmas allow p=1. -/
theorem split_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℕ in atTop, c * Real.log y ≤ splitProd 1 y := by
  obtain ⟨χ,hnon,hχ,hinert⟩ := gaussian_character
  let L := ‖DirichletCharacter.LFunction χ 1‖
  let Z := ‖riemannZeta 2‖
  have hL : 0 < L := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hnon)
  have hZ : 0 < Z := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hC := small_pos 1
  let d : ℕ → ℝ := fun y => (Real.log y)⁻¹
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hy₁ : ∀ᶠ y : ℕ in atTop, 1 < (y : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))
  have hpos : ∀ᶠ y in atTop, 0 < d y :=
    hy₁.mono fun _ h => inv_pos.mpr (Real.log_pos h)
  have hd₂ : Tendsto (fun y => 2 * d y) atTop (𝓝 0) := by simpa using hd.const_mul 2
  have h₁ := (pole hnon hd hpos).eventually (gt_mem_nhds (show L < 2 * L by linarith))
  have h₂ := (pole hnon hd₂ (hpos.mono fun _ h => mul_pos (by norm_num) h)).eventually
    (lt_mem_nhds (show L / 2 < L by linarith))
  refine ⟨(L / 4) ^ 2 / (2 * L * Z * small 1), by positivity, ?_⟩
  filter_upwards [hy₁, hpos, h₁, h₂] with y hy hdy hupper hlower
  change d y * F χ (1 + d y) < 2 * L at hupper
  change L / 2 < 2 * d y * F χ (1 + 2 * d y) at hlower
  change _ * Real.log y ≤ splitProd 1 y
  rw [← le_div_iff₀ (Real.log_pos hy), div_eq_mul_inv (splitProd 1 y), mul_comm (splitProd 1 y),
    div_le_iff₀ (by positivity : 0 < 2 * L * Z * small 1)]
  calc
    (L / 4) ^ 2 ≤ (d y * F χ (1 + 2 * d y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ d y ^ 2 * (F χ (1 + d y) * Z * (small 1 * splitProd 1 y)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (global_compare χ hχ hinert hy) (sq_nonneg _)
    _ = d y * splitProd 1 y * (d y * F χ (1 + d y) * Z * small 1) := by ring
    _ ≤ d y * splitProd 1 y * (2 * L * Z * small 1) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hupper.le hZ.le) hC.le)
        (mul_pos hdy (splitProd_pos 1 y)).le

section
open Real
variable {P : Finset ℕ} {h : ℕ → ℝ} {Y : ℕ}

/- Adapted from the log moment proof in HqqDenominatorGuard.Sieve.
For the larger local loss the cutoff exponent is doubled. -/
private lemma log_moment (hp : AllPrime P) (hh : ∀ l ∈ P, 0 ≤ h l) :
    (∑ S ∈ P.powerset, (∏ l ∈ S, h l) * log (modulus S : ℝ)) ≤
    full P h * ∑ l ∈ P, h l * log (l : ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp [modulus]
  | @insert a P ha ih =>
    have hp' : AllPrime P := fun l hl => hp l (mem_insert_of_mem hl)
    have hh' : ∀ l ∈ P, 0 ≤ h l := fun l hl => hh l (mem_insert_of_mem hl)
    have hap := (hp a (mem_insert_self a P)).pos
    have han := hh a (mem_insert_self a P)
    have hlog : 0 ≤ log (a : ℝ) := log_nonneg (by exact_mod_cast hap)
    have hF : 0 ≤ full P h := le_trans zero_le_one (full_ge_one hh')
    let L := ∑ S ∈ P.powerset, (∏ l ∈ S, h l) * log (modulus S : ℝ)
    have he : (∑ S ∈ P.powerset, (∏ l ∈ insert a S, h l) * log (modulus (insert a S) : ℝ)) =
        h a * log (a : ℝ) * full P h + h a * L := by
      unfold L full
      rw [prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      have hs := mem_powerset.mp hS
      have haS := notMem_mono hs ha
      have hpos := modulus_pos (S := S) (fun l hl => hp' l (hs hl))
      have hm : modulus (insert a S) = a * modulus S := prod_insert haS
      rw [prod_insert haS, hm, Nat.cast_mul, log_mul (by positivity) (by positivity)]
      ring
    rw [sum_powerset_insert ha, he, sum_insert ha,
      show full (insert a P) h = (1+h a) * full P h from prod_insert ha]
    change L + _ ≤ _
    have hi := mul_le_mul_of_nonneg_left (ih hp' hh') (show 0 ≤ 1+h a by positivity)
    have hu : 0 ≤ (h a)^2 * full P h * log (a : ℝ) := by positivity
    unfold L
    linarith only [hi, hu]

theorem mass_lower_32 (hp : AllPrime P) (hb : ∀ l ∈ P, l ≤ Y) (hy : 1 < Y)
    (hh : ∀ l ∈ P, 0 ≤ h l) (hu : ∀ l ∈ P, h l ≤ 32 / l) :
    full P h ≤ 2 * mass P h (Y^128) := by
  have hs : ∑ l ∈ P, h l * log (l : ℝ) ≤ 64 * log (Y : ℝ) := by
    calc
      _ ≤ ∑ l ∈ P, 32 * (log (l : ℝ) / l) := by
        refine sum_le_sum fun l hl => ?_
        exact (mul_le_mul_of_nonneg_right (hu l hl)
          (log_nonneg (by exact_mod_cast (hp l hl).one_lt.le) : 0 ≤ log (l : ℝ))).trans_eq
            (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [prime_log_upper hp hb (by omega : 0 < Y)]
  have hf : 0 ≤ full P h := le_trans zero_le_one (full_ge_one hh)
  have hm := (log_moment hp hh).trans (mul_le_mul_of_nonneg_left hs hf)
  have hcut : full P h * log ((Y : ℝ)^128) ≤
      mass P h (Y^128) * log ((Y : ℝ)^128) +
        ∑ S ∈ P.powerset, (∏ l ∈ S, h l) * log (modulus S : ℝ) := by
    unfold full mass level
    rw [prod_one_add, sum_mul, sum_mul, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun S hS => ?_
    have hs' := mem_powerset.mp hS
    have hw : 0 ≤ ∏ l ∈ S, h l := prod_nonneg fun l hl => hh l (hs' hl)
    have hd := modulus_pos (S := S) (fun l hl => hp l (hs' hl))
    split
    · exact le_add_of_nonneg_right (mul_nonneg hw (log_nonneg (by exact_mod_cast hd)))
    · rename_i hbig
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left
        (log_le_log (by positivity) (by exact_mod_cast (not_le.mp hbig).le)) hw
  rw [log_pow] at hcut
  norm_num only [Nat.cast_ofNat] at hcut
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hy) : 0 < log (Y : ℝ))
  linarith only [hcut, hm]


end

def primes (x : ℕ) := (Icc 2 x).filter Nat.Prime

theorem mem_primes {p x : ℕ} : p ∈ primes x ↔ p.Prime ∧ p ≤ x := by
  simp only [primes,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩

def rational (q : ℕ) : ℝ := (q : ℝ)/(q-1 : ℝ)

def circle (q : ℕ) : ℕ := if IsSquare (-(1 : ZMod q)) then q-1 else q+1

def corr (q : ℕ) : ℝ := (circle q : ℝ)/q

def bonus (q : ℕ) : ℝ :=
  if 2 < q ∧ IsSquare (-(1 : ZMod q)) then Euler.weight q else 1

def gross (q : ℕ) : ℝ := rational q ^ 22 * bonus q ^ 2

def room (w : ℕ) : ℝ := ∏ q ∈ primes w, corr q ^ 2

theorem rational_pos {q : ℕ} (hq : q.Prime) : 0 < rational q := by
  have h : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  unfold rational
  exact div_pos (by linarith) (sub_pos.mpr h)

theorem bonus_ge {q : ℕ} (hq : q.Prime) : 1 ≤ bonus q := by
  unfold bonus
  split
  · exact Euler.weight_ge_one q hq.one_lt.le
  · exact le_rfl

theorem gross_pos {q : ℕ} (hq : q.Prime) : 0 < gross q :=
  mul_pos (pow_pos (rational_pos hq) _) (pow_pos (lt_of_lt_of_le zero_lt_one (bonus_ge hq)) _)

theorem corr_pos {q : ℕ} (hq : q.Prime) : 0 < corr q := by
  have hh := hq.two_le
  apply div_pos _ (Nat.cast_pos.mpr hq.pos)
  exact Nat.cast_pos.mpr (by unfold circle; split <;> omega)

private theorem bonus_prod (Y : ℕ) : (∏ q ∈ primes Y, bonus q) = splitProd 1 Y := by
  unfold bonus splitProd
  rw [← prod_filter]
  apply prod_congr _ (fun _ _ => rfl)
  ext q
  simp only [mem_filter,mem_primes,mem_Icc,Nat.cast_one,mul_one]
  grind

private theorem corr_bonus {q : ℕ} (hq : q.Prime) : corr q * bonus q ≤ rational q := by
  have h : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hp : 0 < (q : ℝ) - 1 := by linarith
  have hn : 0 < (q : ℝ) := by linarith
  unfold corr circle bonus rational
  by_cases hs : IsSquare (-(1 : ZMod q))
  · rw [ite_eq_left hs,Nat.cast_sub hq.one_lt.le,Nat.cast_one]
    split
    · unfold Euler.weight
      field_simp; nlinarith
    · field_simp; nlinarith
  · rw [ite_eq_right hs,ite_eq_right (fun hh => hs hh.2),Nat.cast_add,Nat.cast_one]
    field_simp; nlinarith

theorem corr_gross {q : ℕ} (hq : q.Prime) :
    corr q ^ 2 * gross q ≤ rational q ^ 24 := by
  have hn := mul_pos (corr_pos hq) (lt_of_lt_of_le zero_lt_one (bonus_ge hq))
  have h := pow_le_pow_left₀ hn.le (corr_bonus hq) 2
  calc
    _ = (corr q * bonus q)^2 * rational q ^ 22 := by unfold gross; ring
    _ ≤ rational q ^ 2 * rational q ^ 22 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem wheel_primes (w : ℕ) : (wheel w).primeFactors = primes w := by
  ext p
  rw [Nat.mem_primeFactors,mem_primes]
  exact ⟨fun h => ⟨h.1,h.1.dvd_factorial.mp h.2.1⟩,fun h =>
    ⟨h.1,dvd_wheel h.1.pos h.2,(wheel_pos _).ne'⟩⟩

theorem rational_prod (w : ℕ) :
    (∏ p ∈ primes w, rational p) = (wheel w : ℝ)/(wheel w).totient := by
  have hw : 0 < (wheel w : ℝ) := Nat.cast_pos.mpr (wheel_pos w)
  have h : ((wheel w).totient : ℝ) = wheel w *
      ∏ p ∈ (wheel w).primeFactors, (1-(p : ℝ)⁻¹) := by
    have ht := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors (wheel w))
    push_cast at ht
    exact ht
  rw [h,wheel_primes,← inv_div, mul_div_cancel_left₀ _ hw.ne',← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have h₁ : 1 < (p : ℝ) := by exact_mod_cast (mem_primes.mp hp).1.one_lt
  have h₂ : 0 < (p : ℝ) := by linarith
  unfold rational
  rw [show 1-(p : ℝ)⁻¹ = (p-1 : ℝ)/p by field_simp,inv_div]

private theorem rational_expand (Y : ℕ) :
    (∏ p ∈ primes Y, rational p) =
      ∑ S ∈ (primes Y).powerset, ∏ p ∈ S, 1 / ((p : ℝ) - 1) := by
  rw [← prod_one_add]
  apply prod_congr rfl
  intro p hp
  have h : 1 < (p : ℝ) := by exact_mod_cast (mem_primes.mp hp).1.one_lt
  have h' : 0 < (p : ℝ) - 1 := by linarith
  unfold rational
  field_simp
  ring

private theorem harmonic_le (Y : ℕ) :
    TZPS.sqfHarmonic 1 Y ≤ ∏ p ∈ primes Y, rational p := by
  let B := (Icc 1 Y).filter fun n => Squarefree n ∧ Nat.Coprime n 1
  let g (S : Finset ℕ) := ∏ p ∈ S, 1 / ((p : ℝ)-1)
  have hi : Set.InjOn Nat.primeFactors (↑B) := by
    intro a ha b hb h
    have h₁ := Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.1
    have h₂ := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2.1
    simpa only [h,h₂] using h₁.symm
  have hs : B.image Nat.primeFactors ⊆ (primes Y).powerset := by
    intro S hS
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hS
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    apply mem_powerset.mpr
    intro p hp
    exact mem_primes.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.le_of_dvd hn₁ (Nat.dvd_of_mem_primeFactors hp)).trans hn₂⟩
  rw [rational_expand]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := g) hs ?_)
  · rw [sum_image hi]
    apply le_of_eq
    apply sum_congr rfl
    intro n hn
    have hn' : Squarefree n := (mem_filter.mp hn).2.1
    rw [TZPS.totient_eq_prod_primeFactors hn' hn'.ne_zero,Nat.cast_prod]
    unfold g
    rw [prod_div_distrib,prod_const_one]
    congr 1
    exact prod_congr rfl fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le
  · intro S hS _
    apply prod_nonneg
    intro p hp
    have hh := (mem_primes.mp ((mem_powerset.mp hS) hp)).1.one_lt
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hh.le))

private theorem rational_lower : ∀ᶠ Y : ℕ in atTop,
    Real.log Y / 2 ≤ ∏ p ∈ primes Y, rational p := by
  obtain ⟨C,_,h⟩ := TZPS.sqfHarmonic_approx (W := 1) le_rfl
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop (2*C),eventually_ge_atTop 1] with Y hY h₁
  have hl := (abs_le.mp (h Y h₁)).1
  simp only [Nat.totient_one,Nat.cast_one,div_one,one_mul] at hl
  apply le_trans _ (harmonic_le Y)
  change 2*C ≤ Real.log (Y : ℝ) at hY
  linarith only [hl,hY]

theorem gross_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
    c * Real.log Y ^ 24 ≤ ∏ p ∈ primes Y, gross p := by
  obtain ⟨a,ha,h⟩ := split_lower
  refine ⟨a^2/2^22,by positivity,?_⟩
  filter_upwards [rational_lower,h,eventually_gt_atTop 1] with Y hr hs hY
  have hl : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hY)
  unfold gross
  rw [prod_mul_distrib,prod_pow,prod_pow,bonus_prod]
  calc
    _ = (Real.log Y/2)^22 * (a*Real.log Y)^2 := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hr 22)
      (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)
      (pow_nonneg ((by positivity : 0 ≤ Real.log Y/2).trans hr) _)

theorem initial_bound (w : ℕ) :
    room w * (∏ q ∈ primes w, gross q) ≤
      ((wheel w : ℝ)/(wheel w).totient)^24 := by
  rw [← rational_prod,room,← prod_mul_distrib,← prod_pow]
  apply prod_le_prod₀
  · exact fun q hq => mul_nonneg (sq_nonneg _) (gross_pos (mem_primes.mp hq).1).le
  exact fun q hq => corr_gross (mem_primes.mp hq).1

/-- Allowed vectors modulo an ordinary sieving prime. -/
def allowed (q : ℕ) := circle q ^ 2 * (q-1) * (q-23)

def density (q : ℕ) := (allowed q : ℝ)/(q : ℝ)^4

def gain (q : ℕ) := (1-density q)/density q

def sievePrimes (w Y : ℕ) := primes Y \ primes w

theorem mem_sieve {q w Y : ℕ} : q ∈ sievePrimes w Y ↔ q.Prime ∧ w < q ∧ q ≤ Y := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hp,hy⟩ := mem_primes.mp h₁
    exact ⟨hp,lt_of_not_ge (fun he => h₂ (mem_primes.mpr ⟨hp,he⟩)),hy⟩
  · rintro ⟨hp,hw,hy⟩
    exact Finset.mem_sdiff.mpr ⟨mem_primes.mpr ⟨hp,hy⟩,fun h =>
      hw.not_ge (mem_primes.mp h).2⟩

private theorem density_form {q : ℕ} (h : 256 ≤ q) :
    density q = corr q ^ 2 * (1-1/(q : ℝ)) * (1-23/(q : ℝ)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  unfold density allowed corr
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_sub (by omega : 23 ≤ q),Nat.cast_one,Nat.cast_ofNat]
  field_simp

private theorem density_low {q : ℕ} (h : 256 ≤ q) :
    1 - 26/(q : ℝ) ≤ density q := by
  have hq : (256 : ℝ) ≤ q := by exact_mod_cast h
  have hq' : 0 < (q : ℝ) := by linarith
  have h₁ : 0 ≤ 1-1/(q : ℝ) := sub_nonneg.mpr ((div_le_one hq').mpr (by linarith))
  have h₂ : 0 ≤ 1-23/(q : ℝ) := sub_nonneg.mpr ((div_le_one hq').mpr (by linarith))
  have he : 1-1/(q : ℝ) ≤ corr q := by
    have hv : q ≤ circle q + 1 := by unfold circle; split <;> omega
    have ht : (q : ℝ) ≤ circle q + 1 := by exact_mod_cast hv
    unfold corr
    field_simp; linarith
  have hb : 1 - 3/(q : ℝ) ≤ (1-1/(q : ℝ))^3 := by
    convert one_add_mul_le_pow (a := -(1/(q : ℝ))) (by linarith) 3 using 1
    push_cast
    ring
  rw [density_form h]
  calc
    _ ≤ (1-3/(q : ℝ))*(1-23/(q : ℝ)) := by field_simp; nlinarith
    _ ≤ (1-1/(q : ℝ))^3*(1-23/(q : ℝ)) := mul_le_mul_of_nonneg_right hb h₂
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ he 2) h₁) h₂

theorem density_pos {q : ℕ} (h : 256 ≤ q) : 0 < density q := by
  have hq : (256 : ℝ) ≤ q := by exact_mod_cast h
  exact lt_of_lt_of_le (sub_pos.mpr ((div_lt_one (by linarith : 0 < (q : ℝ))).mpr
    (by linarith))) (density_low h)

theorem density_gross {q : ℕ} (hq : q.Prime) (h : 256 ≤ q) :
    density q * gross q ≤ 1 := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hn : 0 < (q : ℝ) := by linarith
  have h₁ : 0 ≤ 1-1/(q : ℝ) := sub_nonneg.mpr ((div_le_one hn).mpr hq'.le)
  have hb : 1-23/(q : ℝ) ≤ (1-1/(q : ℝ))^23 := by
    convert one_add_mul_le_pow (a := -(1/(q : ℝ))) (by linarith) 23 using 1
    push_cast
    ring
  rw [density_form h]
  calc
    _ ≤ corr q ^ 2 * (1-1/(q : ℝ)) * (1-1/(q : ℝ))^23 * gross q := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg _) h₁)) (gross_pos hq).le
    _ = corr q ^ 2 * gross q * (1-1/(q : ℝ))^24 := by ring
    _ ≤ rational q ^ 24 * (1-1/(q : ℝ))^24 :=
      mul_le_mul_of_nonneg_right (corr_gross hq) (pow_nonneg h₁ _)
    _ = 1 := by
      rw [← mul_pow,show rational q * (1-1/(q : ℝ)) = 1 by
        unfold rational
        have := sub_pos.mpr hq'
        field_simp,one_pow]

theorem gain_bounds {q : ℕ} (hq : q.Prime) (h : 256 ≤ q) :
    0 ≤ gain q ∧ gain q ≤ 32/(q : ℝ) ∧ gain q ≤ 1 := by
  have hq' : (256 : ℝ) ≤ q := by exact_mod_cast h
  have hn : 0 < (q : ℝ) := by linarith
  have hu : density q ≤ 1 := by
    have hr : 1 ≤ rational q := (one_le_div (by linarith : 0 < (q : ℝ)-1)).mpr (by linarith)
    have hg : 1 ≤ gross q := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hr) (one_le_pow₀ (bonus_ge hq))
    exact le_trans (le_mul_of_one_le_right (density_pos h).le hg) (density_gross hq h)
  have hv := density_pos h
  have hb := density_low h
  have hg : gain q ≤ 32/(q : ℝ) := by
    unfold gain
    rw [div_le_div_iff₀ hv hn]
    have hl : 1-density q ≤ 26/(q : ℝ) := by linarith
    have hc := (le_div_iff₀ hn).mp hl
    have ht : 26/(q : ℝ) ≤ 26/256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq'
    linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hu) hv.le,hg,hg.trans ((div_le_one hn).mpr (by linarith))⟩

theorem allowed_le {q : ℕ} (hq : q.Prime) (h : 256 ≤ q) : allowed q ≤ q^4 := by
  have hn := (gain_bounds hq h).1
  have hd := density_pos h
  have hle := (div_nonneg_iff.mp hn).resolve_right (fun hh => hd.not_ge hh.2)
  have h₁ : density q ≤ 1 := sub_nonneg.mp hle.1
  have hq' : 0 < (q : ℝ)^4 := pow_pos (Nat.cast_pos.mpr hq.pos) _
  exact_mod_cast (div_le_one hq').mp h₁

theorem gain_inv {q : ℕ} (h : 256 ≤ q) : (1+gain q)*density q = 1 := by
  unfold gain
  rw [add_mul,one_mul,div_mul_cancel₀ _ (density_pos h).ne']
  ring

theorem gross_gain {q : ℕ} (hq : q.Prime) (h : 256 ≤ q) : gross q ≤ 1+gain q := by
  apply le_of_mul_le_mul_right _ (density_pos h)
  rw [gain_inv h,mul_comm]
  exact density_gross hq h

theorem tail_product {w Y : ℕ} (hw : 256 ≤ w) (hy : w ≤ Y) :
    room w * (∏ p ∈ primes Y, gross p) ≤
      ((wheel w : ℝ)/(wheel w).totient)^24 * full (sievePrimes w Y) gain := by
  have hs : primes w ⊆ primes Y := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_primes.mp hp
    exact mem_primes.mpr ⟨hp,h.trans hy⟩
  have he := prod_sdiff hs (f := gross)
  rw [← he,mul_comm (∏ p ∈ primes Y \ primes w, gross p),← mul_assoc]
  refine mul_le_mul (initial_bound w) ?_ ?_ (by positivity)
  · refine prod_le_prod₀ (fun p hp => (gross_pos (mem_sieve.mp hp).1).le) ?_
    intro p hp
    exact gross_gain (mem_sieve.mp hp).1 (hw.trans (mem_sieve.mp hp).2.1.le)
  · exact prod_nonneg fun p hp => (gross_pos (mem_sieve.mp hp).1).le

/-- A single prime may be removed for the event being counted. The
test at each remaining prime need only give an upper bound on the
number of surviving vectors. Fill out its allowed set to that size. -/
def Sifted (A : Finset Vec) (q : ℕ) : Prop :=
  ∃ B ⊆ box q, B.card ≤ allowed q ∧ ∀ v ∈ A, residue q v ∈ B

private theorem padded {A : Finset Vec} {q : ℕ} (hq : q.Prime) (hw : 256 ≤ q)
    (h : Sifted A q) :
    ∃ B ⊆ box q, B.card = allowed q ∧ ∀ v ∈ A, residue q v ∈ B := by
  obtain ⟨B,hb,hc,hr⟩ := h
  have h0 := card_le_card hb
  have h1 := allowed_le hq hw
  rw [← card_box] at h1
  have he : allowed q - B.card ≤ (box q \ B).card := by rw [card_sdiff_of_subset hb]; omega
  obtain ⟨C,hC,he'⟩ := exists_subset_card_eq he
  have hd : Disjoint B C := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hC hy)).2 hx
  refine ⟨B ∪ C,union_subset hb (hC.trans sdiff_subset),?_,fun v hv =>
    mem_union_left _ (hr v hv)⟩
  rw [card_union_of_disjoint hd]
  omega

private def localTest (B : ℕ → Finset Vec) (q : ℕ) (z : Vec) : ℝ :=
  if residue q z ∈ B q then gain q else -1

private theorem centered {q : ℕ} (hw : 256 ≤ q) {B : ℕ → Finset Vec}
    (hb : B q ⊆ box q) (hc : (B q).card = allowed q) :
    ∑ x ∈ box q, localTest B q x = 0 := by
  have he (x) (hx : x ∈ box q) :
      localTest B q x = (if x ∈ B q then 1+gain q else 0) - 1 := by
    rw [localTest,residue_eq hx]
    split <;> ring
  have hf : (box q).filter (fun z => z ∈ B q) = B q := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨hb h,h⟩⟩
  rw [sum_congr rfl he,sum_sub_distrib,← sum_filter,hf,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,hc,card_box,Nat.cast_pow,mul_one,sub_eq_zero,mul_comm]
  have h := gain_inv hw
  rw [density,← mul_div_assoc,div_eq_iff (by positivity : (q : ℝ)^4 ≠ 0),one_mul] at h
  exact h

private theorem system_of_sifted {A : Finset Vec} {P : Finset ℕ}
    (hp : AllPrime P) (hw : ∀ q ∈ P, 256 ≤ q) (hs : ∀ q ∈ P, Sifted A q) :
    ∃ f, LocalSystem P f gain ∧ ∀ x ∈ A, ∀ q ∈ P, f q x = gain q := by
  choose! B hb hc hr using fun q hq => padded (hp q hq) (hw q hq) (hs q hq)
  have he (q) (hq : q ∈ P) := centered (B := B) (hw q hq) (hb q hq) (hc q hq)
  refine ⟨localTest B,⟨hp,?_,?_,fun q hq => (gain_bounds (hp q hq) (hw q hq)).1,he,?_⟩,?_⟩
  · intro q _ x y hxy
    rw [localTest,localTest,show residue q x = residue q y from funext hxy]
  · intro q hq x
    obtain ⟨hl,_,hu⟩ := gain_bounds (hp q hq) (hw q hq)
    unfold localTest
    split
    · rwa [abs_of_nonneg hl]
    · norm_num
  · intro q hq
    have hsq (v) : localTest B q v ^ 2 = (gain q - 1)*localTest B q v + gain q := by
      unfold localTest
      split <;> ring
    simp_rw [hsq]
    rw [sum_add_distrib,← mul_sum,he q hq,mul_zero,zero_add,sum_const,nsmul_eq_mul,
      card_box,Nat.cast_pow]
  · intro x hx q hq
    exact ite_eq_left (hr q hq x hx)

private theorem discard_one {w Y : ℕ} (hw : 256 ≤ w) (b : ℕ) :
    full (sievePrimes w Y) gain ≤ 2 * full ((sievePrimes w Y).erase b) gain := by
  by_cases hb : b ∈ sievePrimes w Y
  · have hg := gain_bounds (mem_sieve.mp hb).1 (hw.trans (mem_sieve.mp hb).2.1.le)
    have hf := full_ge_one (P := (sievePrimes w Y).erase b) (h := gain) (by
      intro q hq
      have h := mem_sieve.mp (mem_erase.mp hq).2
      exact (gain_bounds h.1 (hw.trans h.2.1.le)).1)
    rw [full,← prod_erase_mul _ _ hb,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hg.2.2]) (zero_le_one.trans hf)
  · rw [erase_eq_of_notMem hb]
    have hf := full_ge_one (P := sievePrimes w Y) (h := gain) (by
      intro q hq
      have h := mem_sieve.mp hq
      exact (gain_bounds h.1 (hw.trans h.2.1.le)).1)
    linarith

private theorem box_bound {w Y n : ℕ} (hw : 256 ≤ w) (hy : w ≤ Y)
    (hn : (Y^128)^4 ≤ n) (b : ℕ) (A : Finset Vec) (ha : A ⊆ box n)
    (hs : ∀ q ∈ (sievePrimes w Y).erase b, Sifted A q) :
    (A.card : ℝ)*full (sievePrimes w Y) gain ≤ 36*(n : ℝ)^4 := by
  let P := (sievePrimes w Y).erase b
  have hp : AllPrime P := fun q hq => (mem_sieve.mp (mem_erase.mp hq).2).1
  have hl (q) (hq : q ∈ P) := hw.trans (mem_sieve.mp (mem_erase.mp hq).2).2.1.le
  have hh (q) (hq : q ∈ P) := gain_bounds (hp q hq) (hl q hq)
  obtain ⟨f,hf,hgood⟩ := system_of_sifted hp hl hs
  have hu := orthogonal_upper hf n (Y^128) A ha hgood
  have hm := mass_lower_32 hp (Y := Y)
    (fun q hq => (mem_sieve.mp (mem_erase.mp hq).2).2.2) (by omega)
    (fun q hq => (hh q hq).1) (fun q hq => (hh q hq).2.1)
  have h1 := (full_ge_one hf.nonneg).trans hm
  let m := mass P gain (Y^128)
  have hpos : 0 < m := by unfold m; linarith only [h1]
  have hn' : ((↑(Y^128) : ℝ))^4 ≤ n := by exact_mod_cast hn
  have he : (A.card : ℝ) * m ≤ 9*(n : ℝ)^4 := by
    apply le_of_mul_le_mul_right _ hpos
    have hm' : 1 ≤ 2*m := h1
    linarith only [hu,mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ (n : ℝ)^3),
      mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (n : ℝ)^4)]
  have hb : full (sievePrimes w Y) gain ≤ 4*m := by
    have := discard_one (Y := Y) hw b
    change _ ≤ 2 * full P gain at this
    unfold m
    linarith
  linarith only [he,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg A.card)]

/-- An absolute upper bound, uniform in all local residue restrictions,
the span, and the discarded event prime. -/
theorem sieve_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      ∀ w n b : ℕ, 256 ≤ w → w ≤ Y → (Y^128)^4 ≤ n →
      ∀ A : Finset Vec, A ⊆ box n → (∀ q ∈ (sievePrimes w Y).erase b, Sifted A q) →
      (A.card : ℝ) * room w ≤ C*(n : ℝ)^4 *
        ((wheel w : ℝ)/(wheel w).totient/Real.log Y)^24 := by
  obtain ⟨c,hc,hg⟩ := gross_lower
  refine ⟨36/c,by positivity,?_⟩
  filter_upwards [hg,eventually_gt_atTop 1] with Y hY hy
  intro w n b hw hwy hn A ha hs
  have hlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hy)
  have hroom : 0 ≤ room w := prod_nonneg (fun _ _ => sq_nonneg _)
  have hh := (mul_le_mul_of_nonneg_left hY hroom).trans (tail_product hw hwy)
  have hbox := box_bound hw hwy hn b A ha hs
  apply le_of_mul_le_mul_right _ (mul_pos hc (pow_pos hlog 24))
  calc
    _ = A.card * (room w * (c*Real.log Y^24)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg A.card)
    _ = ((wheel w : ℝ)/(wheel w).totient)^24 * (A.card * full (sievePrimes w Y) gain) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbox (by positivity : 0 ≤
      ((wheel w : ℝ)/(wheel w).totient)^24)
    _ = _ := by rw [div_pow _ (Real.log Y)]; field_simp

end
end Hqq17.Align.Sift

end

-- Rational.Align.Circle
section

/-!
Finite circle counts for the Gaussian lift of two primes.
The substitution (a,b) = (x+y,x-y) counts x²-y²=t for t nonzero.
A unit coordinate of a circle has a unique lift once the other coordinate
and the residue modulo the odd prime have been specified.
-/

namespace Hqq17.Align.Sift

open Finset
open scoped Classical
noncomputable section

section Field

variable {p : ℕ} [Fact p.Prime]

def pairs (f : ZMod p → ZMod p) : Finset (ZMod p × ZMod p) :=
  univ.filter fun z => z.2^2 = f z.1

private theorem pairs_card (h₂ : (2 : ZMod p) ≠ 0) (f : ZMod p → ZMod p) :
    ((pairs f).card : ℤ) = p + ∑ x, quadraticChar (ZMod p) (f x) := by
  calc
    _ = ∑ z : ZMod p × ZMod p, if z.2^2 = f z.1 then (1 : ℤ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    _ = ∑ x : ZMod p, (1 + quadraticChar (ZMod p) (f x)) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact square_fiber h₂ (f x)
    _ = _ := by rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]

private theorem hyperbola (h₂ : (2 : ZMod p) ≠ 0) {t : ZMod p} (ht : t ≠ 0) :
    (pairs (fun x => x^2-t)).card = p-1 := by
  let S := pairs (fun x => x^2-t)
  let B := (univ : Finset (ZMod p)).erase 0
  let f (z : ZMod p × ZMod p) := z.1+z.2
  let g (a : ZMod p) := ((a+t/a)/2,(a-t/a)/2)
  have hs (z) (hz : z ∈ S) : (z.1-z.2)*f z = t := by
    have he : z.2^2 = z.1^2-t := (mem_filter.mp hz).2
    unfold f
    linear_combination -he
  have hn (z) (hz : z ∈ S) : f z ≠ 0 := by
    intro he
    exact ht (by rw [← hs z hz,he,mul_zero])
  have h : S.card = B.card := by
    refine card_nbij' f g (fun z hz => mem_erase.mpr ⟨hn z hz,mem_univ _⟩) ?_ ?_ ?_
    · intro a ha
      have ha' := (mem_erase.mp ha).1
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change ((a-t/a)/2)^2 = ((a+t/a)/2)^2-t
      field_simp
      <;> ring
    · intro z hz
      have he : t/f z = z.1-z.2 := (div_eq_iff (hn z hz)).mpr (hs z hz).symm
      unfold g
      rw [he]
      apply Prod.ext <;> simp only [f] <;> field_simp <;> ring
    · intro a _
      change (a+t/a)/2+(a-t/a)/2 = a
      rw [← add_div,show a+t/a+(a-t/a) = 2*a by ring,mul_div_cancel_left₀ _ h₂]
  rw [show pairs (fun x : ZMod p => x^2-t) = S from rfl,h]
  simp [B,card_erase_of_mem]

theorem circle_card (h₂ : (2 : ZMod p) ≠ 0) {t : ZMod p} (ht : t ≠ 0) :
    (pairs (fun x => t-x^2)).card = circle p := by
  have hp : p.Prime := Fact.out
  have h := pairs_card h₂ (fun x => x^2-t)
  rw [hyperbola h₂ ht,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at h
  have hs : (∑ x : ZMod p, quadraticChar (ZMod p) (x^2-t)) = -1 := by omega
  have hd := pairs_card h₂ (fun x => t-x^2)
  have he (x : ZMod p) : t - x^2 = -1 * (x^2-t) := by ring
  conv_rhs at hd => simp only [he,map_mul,← mul_sum,hs]
  unfold circle
  split
  next hh =>
    rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hh] at hd
    omega
  next hh =>
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr hh] at hd
    omega

end Field

abbrev Coord := ℕ × ℕ

def norm (z : Coord) := z.1^2+z.2^2

def reduce (m : ℕ) (z : Coord) : Coord := (z.1 % m,z.2 % m)

def fiber (m t : ℕ) : Finset Coord :=
  (range m ×ˢ range m).filter fun z => norm z ≡ t [MOD m]

theorem mem_fiber {m t : ℕ} {z : Coord} :
    z ∈ fiber m t ↔ z.1 < m ∧ z.2 < m ∧ norm z ≡ t [MOD m] := by
  simp only [fiber,mem_filter,mem_product,mem_range,and_assoc]

theorem norm_reduce (m : ℕ) (z : Coord) : norm (reduce m z) ≡ norm z [MOD m] := by
  unfold norm reduce
  exact ((Nat.mod_modEq _ _).pow 2).add ((Nat.mod_modEq _ _).pow 2)

theorem reduce_mem {m n t : ℕ} {z : Coord} (hm : 0 < m) (hd : m ∣ n)
    (h : norm z ≡ t [MOD n]) : reduce m z ∈ fiber m t :=
  mem_fiber.mpr ⟨Nat.mod_lt _ hm,Nat.mod_lt _ hm,(norm_reduce _ _).trans (h.of_dvd hd)⟩

theorem prime_fiber {p : ℕ} [Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    {t : ℕ} (ht : ¬ p ∣ t) : (fiber p t).card = circle p := by
  let f (z : Coord) : ZMod p × ZMod p := (z.1,z.2)
  let g (z : ZMod p × ZMod p) : Coord := (z.1.val,z.2.val)
  have ht' : (t : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp ht
  rw [← circle_card h₂ ht']
  refine card_nbij' f g ?_ ?_ ?_ ?_
  · intro z hz
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_fiber.mp hz).2.2
    simp only [norm,Nat.cast_pow,Nat.cast_add] at h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (z.2 : ZMod p)^2 = (t : ZMod p) - (z.1 : ZMod p)^2
    linear_combination h
  · intro z hz
    have he : z.2^2 = (t : ZMod p)-z.1^2 := (mem_filter.mp hz).2
    refine mem_fiber.mpr ⟨ZMod.val_lt _,ZMod.val_lt _,?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [norm,g,Nat.cast_pow,Nat.cast_add,ZMod.natCast_zmod_val,he]
    ring
  · intro z hz
    obtain ⟨hx,hy,_⟩ := mem_fiber.mp hz
    simp [f,g,ZMod.val_cast_of_lt hx,ZMod.val_cast_of_lt hy]
  · intro z _
    simp [f,g]

theorem crt_bound {m n t : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    (fiber (m*n) t).card ≤ (fiber m t).card * (fiber n t).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => (reduce m z,reduce n z))
  · intro z hz
    have h := (mem_fiber.mp hz).2.2
    exact mem_product.mpr ⟨reduce_mem hm (dvd_mul_right _ _) h,
      reduce_mem hn (dvd_mul_left _ _) h⟩
  intro z hz v hv he
  obtain ⟨hz₁,hz₂,_⟩ := mem_fiber.mp hz
  obtain ⟨hv₁,hv₂,_⟩ := mem_fiber.mp hv
  simp only [reduce,Prod.mk.injEq] at he
  exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨he.1.1,he.2.1⟩).eq_of_lt_of_lt hz₁ hv₁)
    (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨he.1.2,he.2.2⟩).eq_of_lt_of_lt hz₂ hv₂)

private theorem square_congr {m t : ℕ} {x y z : ℕ}
    (h : x^2+z^2 ≡ t [MOD m]) (h' : y^2+z^2 ≡ t [MOD m]) :
    x^2 ≡ y^2 [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.trans h'.symm)
  rw [Nat.cast_add,Nat.cast_add] at he
  exact add_right_cancel he

private theorem cancel_square {d m x y : ℕ} (hd : 0 < d)
    (h : x^2 ≡ y^2 [MOD d*m]) (hdv : d ∣ x+y) (hu : ((x+y)/d).Coprime m) :
    x ≡ y [MOD m] := by
  have he : (m : ℤ) ∣ ((↑((x+y)/d) : ℤ) * ((y : ℤ)-x)) := by
    apply (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hd.ne' : (d : ℤ) ≠ 0)).mp
    rw [← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,Nat.mul_div_cancel' hdv,
      Nat.cast_add,show ((x : ℤ)+y)*(y-x) = (↑(y^2) : ℤ)-↑(x^2) by push_cast; ring]
    exact Nat.modEq_iff_dvd.mp h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr he
  rw [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hz
  have hzero := (ZMod.isUnit_iff_coprime _ _).mpr hu
  rw [← ZMod.natCast_eq_natCast_iff]
  symm
  apply sub_eq_zero.mp
  exact hzero.mul_left_cancel (by rwa [mul_zero])

private theorem odd_unique {p x y h : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : ¬ p ∣ x) (hxy : x % p = y % p)
    (hs : x^2 ≡ y^2 [MOD p^h]) (h₁ : x < p^h) (h₂ : y < p^h) : x = y := by
  have hu : ¬ p ∣ x+y := by
    intro h
    have hmod : x+x ≡ x+y [MOD p] := (Nat.ModEq.refl x).add hxy
    have hh := Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hmod (Nat.dvd_iff_mod_eq_zero.mp h))
    rw [← two_mul] at hh
    exact hx ((hp.dvd_mul.mp hh).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hp2))
  have hc : ((x+y)/1).Coprime (p^h) := by
    rw [Nat.div_one]
    exact (hp.coprime_iff_not_dvd.mpr hu).symm.pow_right _
  exact (cancel_square (by decide : 0 < 1) (by simpa using hs) (one_dvd _) hc).eq_of_lt_of_lt h₁ h₂

private theorem unit_right {p t : ℕ} (ht : ¬ p ∣ t) {z : Coord}
    (h : norm z ≡ t [MOD p]) (hx : p ∣ z.1) : ¬ p ∣ z.2 := by
  intro hy
  have hd : p ∣ norm z := dvd_add (dvd_pow hx (by decide)) (dvd_pow hy (by decide))
  exact ht (Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans h.symm (Nat.dvd_iff_mod_eq_zero.mp hd)))

private theorem by_digits {a b p : ℕ} (hr : a % p = b % p) (hd : a/p = b/p) : a = b := by
  calc
    a = a % p+p*(a/p) := (Nat.mod_add_div _ _).symm
    _ = b % p+p*(b/p) := by rw [hr,hd]
    _ = b := Nat.mod_add_div _ _

/-- The digit retained above the first level is the coordinate opposite
a unit. Equality of the retained digits leaves a unique lift. -/
theorem lift_bound {p t : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ht : ¬ p ∣ t) (h r : ℕ) (hr : 0 < r)
    (B : Finset Coord) (hB : B ⊆ fiber (p^(h+r)) t) :
    B.card ≤ (B.image (reduce (p^r))).card * p^h := by
  let keep (z : Coord) := if p ∣ z.1 then z.1 / p^r else z.2 / p^r
  have hm := pow_add p h r
  have hd : p ∣ p^(h+r) := dvd_pow_self _ (by omega)
  rw [← card_range (p^h),← card_product]
  apply card_le_card_of_injOn (fun z => (reduce (p^r) z, keep z))
  · intro z hz
    obtain ⟨hx,hy,_⟩ := mem_fiber.mp (hB hz)
    rw [hm] at hx hy
    refine mem_product.mpr ⟨mem_image_of_mem _ hz,mem_range.mpr ?_⟩
    change keep z < p^h
    unfold keep
    split <;> exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos r)).mpr (by assumption)
  intro z hz v hv he
  obtain ⟨hx,hy,hn⟩ := mem_fiber.mp (hB hz)
  obtain ⟨hx',hy',hn'⟩ := mem_fiber.mp (hB hv)
  simp only [reduce,keep,Prod.mk.injEq] at he
  have hp₁ : z.1 ≡ v.1 [MOD p] :=
    (show z.1 ≡ v.1 [MOD p^r] from he.1.1).of_dvd (dvd_pow_self _ hr.ne')
  have hp₂ : z.2 ≡ v.2 [MOD p] :=
    (show z.2 ≡ v.2 [MOD p^r] from he.1.2).of_dvd (dvd_pow_self _ hr.ne')
  have hh : p ∣ z.1 ↔ p ∣ v.1 := by
    rw [Nat.dvd_iff_mod_eq_zero,show z.1 % p = v.1 % p from hp₁,Nat.dvd_iff_mod_eq_zero]
  unfold norm at hn hn'
  by_cases ha : p ∣ z.1
  · have hb := hh.mp ha
    have heq := by_digits he.1.1 (by simpa [ha,hb] using he.2)
    have hunit := unit_right ht (z := z) (hn.of_dvd hd) ha
    rw [← heq,add_comm (z.1^2)] at hn'
    rw [add_comm (z.1^2)] at hn
    exact Prod.ext heq (odd_unique hp hp2 hunit hp₂ (square_congr hn hn') hy hy')
  · have hb := mt hh.mpr ha
    have heq := by_digits he.1.2 (by simpa [ha,hb] using he.2)
    rw [← heq] at hn'
    exact Prod.ext (odd_unique hp hp2 ha hp₁ (square_congr hn hn') hx hx') heq

theorem odd_power {p t : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ht : ¬ p ∣ t) (h : ℕ) :
    (fiber (p^(h+1)) t).card ≤ circle p * p^h := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h₂ : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp2))
  have hd : p ∣ p^(h+1) := dvd_pow_self _ (by omega)
  have hsub : (fiber (p^(h+1)) t).image (reduce p) ⊆ fiber p t := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact reduce_mem hp.pos hd (mem_fiber.mp hz).2.2
  rw [← prime_fiber h₂ ht]
  have hb := lift_bound hp hp2 ht h 1 (by decide) _ (Subset.refl (fiber (p^(h+1)) t))
  rw [pow_one] at hb
  exact hb.trans (Nat.mul_le_mul_right _ (card_le_card hsub))

private theorem two_unique {x y h : ℕ} (hx : ¬ 2 ∣ x) (hxy : x % 4 = y % 4)
    (hs : x^2 ≡ y^2 [MOD 2^(h+1)]) (he : x/2^h = y/2^h) : x = y := by
  have hunit : ((x+y)/2).Coprime (2^h) := by
    apply Nat.Coprime.pow_right
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  rw [pow_succ'] at hs
  exact by_digits (cancel_square (by decide : 0 < 2) hs (by omega) hunit) he

private def rotate (z : Coord) := if 2 ∣ z.1 then z.swap else z

private theorem rotated {m t : ℕ} (ht : ¬ 2 ∣ t) (hm : 2 ∣ m) {z : Coord}
    (hz : z ∈ fiber m t) : rotate z ∈ fiber m t ∧ ¬ 2 ∣ (rotate z).1 := by
  unfold rotate
  split
  next ha =>
    obtain ⟨hx,hy,h⟩ := mem_fiber.mp hz
    refine ⟨mem_fiber.mpr ⟨hy,hx,?_⟩,unit_right ht (h.of_dvd hm) ha⟩
    simpa [norm,add_comm] using h
  next ha => exact ⟨hz,ha⟩

theorem two_power {t : ℕ} (ht : ¬ 2 ∣ t) (h : ℕ) :
    (fiber (2^(h+1)) t).card ≤ 16 * 2^(h+1) := by
  let m := 2^(h+1)
  have hm : 2 ∣ m := dvd_pow_self _ (by omega)
  let b (z : Coord) := if 2 ∣ z.1 then (0 : ℕ) else 1
  let F (z : Coord) := (b z,(rotate z).1 % 4,(rotate z).1/2^h,(rotate z).2)
  let S := range 2 ×ˢ range 4 ×ˢ range 2 ×ˢ range m
  have he : S.card = 16*m := by
    simp only [S,card_product,card_range]
    ring
  rw [← he]
  apply card_le_card_of_injOn F
  · intro z hz
    obtain ⟨hx,hy,_⟩ := mem_fiber.mp (rotated ht hm hz).1
    have hv : (rotate z).1/2^h < 2 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rwa [← pow_succ']
    change F z ∈ S
    simp only [F,S,mem_product,mem_range]
    exact ⟨by unfold b; split <;> decide,Nat.mod_lt _ (by decide),hv,hy⟩
  intro z hz v hv heq
  obtain ⟨hz',hu⟩ := rotated ht hm hz
  obtain ⟨hv',_⟩ := rotated ht hm hv
  simp only [F,Prod.mk.injEq] at heq
  have ha := (mem_fiber.mp hz').2.2
  have hb := (mem_fiber.mp hv').2.2
  unfold norm at ha hb
  rw [← heq.2.2.2] at hb
  have he₁ := two_unique hu heq.2.1 (square_congr ha hb) heq.2.2.1
  have he' : rotate z = rotate v := Prod.ext he₁ heq.2.2.2
  have htag := heq.1
  by_cases h₁ : 2 ∣ z.1 <;> by_cases h₂ : 2 ∣ v.1 <;>
    simp [b,rotate,h₁,h₂] at htag he' <;> exact he'

def charge (p : ℕ) : ℝ := if p = 2 then 16 else corr p

def loss (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, charge p

theorem charge_pos {p : ℕ} (hp : p.Prime) : 0 < charge p := by
  unfold charge
  split
  · norm_num
  · exact corr_pos hp

theorem loss_pos (n : ℕ) : 0 < loss n :=
  prod_pos (fun _ hp => charge_pos (Nat.prime_of_mem_primeFactors hp))

theorem prime_power_bound {p t : ℕ} (hp : p.Prime) (ht : ¬ p ∣ t) (h : ℕ) :
    ((fiber (p^(h+1)) t).card : ℝ) ≤ (p : ℝ)^(h+1) * charge p := by
  by_cases he : p = 2
  · subst p
    rw [charge,ite_eq_left rfl,mul_comm]
    exact_mod_cast two_power ht h
  have hp2 := lt_of_le_of_ne hp.two_le (Ne.symm he)
  have h₁ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hs := odd_power hp hp2 ht h
  apply le_trans (show ((fiber (p^(h+1)) t).card : ℝ) ≤ ((circle p * p^h : ℕ) : ℝ) by exact_mod_cast hs)
  rw [charge,ite_eq_right he,corr,Nat.cast_mul,Nat.cast_pow,pow_succ]
  exact le_of_eq (by field_simp)

theorem split_power {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    ∃ h l : ℕ, n = p^(h+1)*l ∧ ¬ p ∣ l ∧ 0 < l ∧ l < n := by
  have he : 1 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using hd)
  obtain ⟨h,hh⟩ : ∃ h, n.factorization p = h+1 := ⟨n.factorization p - 1,by omega⟩
  have hpow : p^(h+1) ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr hh.ge
  obtain ⟨l,hl⟩ := hpow
  have hpos : 0 < l := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hl; omega)
  refine ⟨h,l,hl,?_,hpos,?_⟩
  · intro hpl
    have hdiv : p^(h+1+1) ∣ n := by
      rw [pow_succ p (h+1),hl]
      exact mul_dvd_mul_left _ hpl
    have := (hp.pow_dvd_iff_le_factorization hn.ne').mp hdiv
    omega
  · rw [hl]
    exact lt_mul_of_one_lt_left hpos (one_lt_pow₀ hp.one_lt (by omega))

theorem loss_mul {p l h : ℕ} (hp : p.Prime) (hl : 0 < l) (hn : ¬ p ∣ l) :
    loss (p^(h+1)*l) = charge p * loss l := by
  have hne : p ∉ l.primeFactors := fun he => hn (Nat.dvd_of_mem_primeFactors he)
  unfold loss
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hl.ne',
    Nat.primeFactors_pow p (by omega),hp.primeFactors,singleton_union,prod_insert hne]

theorem fiber_bound {m t : ℕ} (hm : 0 < m) (hc : m.Coprime t) :
    ((fiber m t).card : ℝ) ≤ m * loss m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h₁ : m = 1
    · subst m
      have hs : (fiber 1 t).card ≤ 1 := by
        exact (card_le_card (filter_subset (fun z : Coord => norm z ≡ t [MOD 1])
          (range 1 ×ˢ range 1))).trans
          (by rw [card_product,card_range])
      simpa [loss] using (Nat.cast_le.mpr hs : ((fiber 1 t).card : ℝ) ≤ ↑(1 : ℕ))
    let p := m.minFac
    have hp := Nat.minFac_prime h₁
    obtain ⟨h,l,he,hn,hl,hlt⟩ := split_power hm hp (Nat.minFac_dvd m)
    have ht := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.minFac_dvd m))
    have hd : l ∣ m := ⟨p^(h+1),by rw [mul_comm]; exact he⟩
    have hsmall := ih l hlt hl (hc.of_dvd_left hd)
    have hcrt := crt_bound (pow_pos hp.pos (h+1)) hl
      ((hp.coprime_iff_not_dvd.mpr hn).pow_left _) (t := t)
    rw [he,loss_mul hp hl hn,Nat.cast_mul,Nat.cast_pow]
    apply le_trans (show ((fiber (p^(h+1)*l) t).card : ℝ) ≤
        ((fiber (p^(h+1)) t).card : ℝ) * (fiber l t).card by exact_mod_cast hcrt)
    apply le_trans (mul_le_mul (prime_power_bound hp ht h) hsmall
      (Nat.cast_nonneg _) (mul_nonneg (by positivity) (charge_pos hp).le))
    exact le_of_eq (by ring)

private theorem split_factors {q : ℤ} (hq : Prime q) {x y : ℤ} {e : ℕ}
    (he : q^e ∣ x*y) :
    ∃ i j : ℕ, i+j=e ∧ q^i ∣ x ∧ q^j ∣ y := by
  induction e generalizing x y with
  | zero => exact ⟨0,0,rfl,by simp⟩
  | succ e ih =>
    rw [pow_succ'] at he
    rcases hq.dvd_or_dvd ((dvd_mul_right _ _).trans he) with hx | hy
    · obtain ⟨z,rfl⟩ := hx
      rw [mul_assoc] at he
      obtain ⟨i,j,hij,hi,hj⟩ := ih ((mul_dvd_mul_iff_left hq.ne_zero).mp he)
      exact ⟨i+1,j,by omega,by rw [pow_succ']; exact mul_dvd_mul_left _ hi,hj⟩
    · obtain ⟨z,rfl⟩ := hy
      rw [mul_left_comm x q] at he
      obtain ⟨i,j,hij,hi,hj⟩ := ih ((mul_dvd_mul_iff_left hq.ne_zero).mp he)
      exact ⟨i,j+1,by omega,hi,by rw [pow_succ']; exact mul_dvd_mul_left _ hj⟩

private theorem root_pair {p e r x y : ℕ} (hp : p.Prime) (hr : 2*r ≤ e+1)
    (he : x^2 ≡ y^2 [MOD p^e]) :
    (x : ZMod (p^r)) = y ∨ (x : ZMod (p^r)) = -y := by
  have hd := Nat.modEq_iff_dvd.mp he
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    show (y : ℤ)^2-(x : ℤ)^2 = (y-x)*(y+x) by ring] at hd
  obtain ⟨i,j,hij,hi,hj⟩ := split_factors (Nat.prime_iff_prime_int.mp hp) hd
  by_cases h : r ≤ i
  · have ht : (↑(p^r) : ℤ) ∣ (y : ℤ) - x := by
      rw [Nat.cast_pow]
      exact (pow_dvd_pow _ h).trans hi
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_eq_zero] at hz
    exact Or.inl hz.symm
  · have ht : (↑(p^r) : ℤ) ∣ (y : ℤ) + x := by
      rw [Nat.cast_pow]
      exact (pow_dvd_pow _ (by omega : r ≤ j)).trans hj
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
    rw [Int.cast_add,Int.cast_natCast,Int.cast_natCast] at hz
    exact Or.inr (by rw [eq_neg_iff_add_eq_zero,add_comm,hz])

/-- Restrict twice the first coordinate to one residue, with the
norm still specified at full precision. Both signs are used separately. -/
def slit (n t d : ℕ) (a : ℤ) : Finset Coord :=
  (fiber n t).filter fun z => 2*(z.1 : ℤ) ≡ a [ZMOD (d : ℤ)]

private theorem slit_pair {p t n e r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : 2*r ≤ e+1) (hd : p^e ∣ n) {a : ℤ} {x y : Coord}
    (hx : x ∈ slit n t (p^e) a) (hy : y ∈ slit n t (p^e) a) :
    x.1 ≡ y.1 [MOD p^r] ∧
    ((x.2 : ZMod (p^r)) = y.2 ∨ (x.2 : ZMod (p^r)) = -y.2) := by
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := mem_filter.mp hy
  have he : 2*x.1 ≡ 2*y.1 [MOD p^e] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact h₁.trans h₂.symm
  have hc : (2 : ℕ).Coprime (p^e) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp2)).symm.pow_right _
  have hv : (x.1 : ZMod (p^e)) = y.1 := by
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
    rw [Nat.cast_mul,Nat.cast_mul] at hz
    exact ((ZMod.isUnit_iff_coprime _ _).mpr hc).mul_left_cancel hz
  have he' := ((mem_fiber.mp hx).2.2.trans (mem_fiber.mp hy).2.2.symm).of_dvd hd
  have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he'
  simp only [norm,Nat.cast_add,Nat.cast_pow,hv] at hn
  refine ⟨((ZMod.natCast_eq_natCast_iff _ _ _).mp hv).of_dvd
    (pow_dvd_pow p (by omega)),root_pair hp hr ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]
  exact add_left_cancel hn

theorem slit_image {p t n e r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : 2*r ≤ e+1) (hd : p^e ∣ n) (a : ℤ) :
    ((slit n t (p^e) a).image (reduce (p^r))).card ≤ 2 := by
  let _ : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases (slit n t (p^e) a).eq_empty_or_nonempty with h | ⟨y,hy⟩
  · simp [h]
  let z : Coord := (y.1 % (p^r),(-(y.2 : ZMod (p^r))).val)
  have hs : (slit n t (p^e) a).image (reduce (p^r)) ⊆ {reduce (p^r) y,z} := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨hx₁,hx₂⟩ := slit_pair hp hp2 hr hd hx hy
    rw [mem_insert,mem_singleton]
    rcases hx₂ with he | he
    · exact Or.inl (Prod.ext hx₁ ((ZMod.natCast_eq_natCast_iff _ _ _).mp he))
    · exact Or.inr (Prod.ext hx₁ (by
        change x.2 % (p^r) = (-(y.2 : ZMod (p^r))).val
        rw [← he,ZMod.val_natCast]))
  exact (card_le_card hs).trans (by
    apply le_trans (card_insert_le _ _)
    rw [card_singleton])

private theorem slit_power {p t h e r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ht : ¬ p ∣ t) (hr : 2*r ≤ e+1) (hpos : 0 < r) (he : e ≤ h) (a : ℤ) :
    (slit (p^h) t (p^e) a).card * p^r ≤ 2*p^h := by
  have hrh : r ≤ h := by omega
  have hl := lift_bound hp hp2 ht (h-r) r hpos (slit (p^h) t (p^e) a)
    (by rw [Nat.sub_add_cancel hrh]; exact filter_subset _ _)
  calc
    _ ≤ 2*p^(h-r)*p^r := Nat.mul_le_mul_right _
      (hl.trans (Nat.mul_le_mul_right _ (slit_image hp hp2 hr (pow_dvd_pow p he) a)))
    _ = _ := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel hrh]

theorem reduce_hit {n d : ℕ} (a : ℤ) {z : Coord} (hd : d ∣ n)
    (h : 2*(z.1 : ℤ) ≡ a [ZMOD (d : ℤ)]) :
    2*((reduce n z).1 : ℤ) ≡ a [ZMOD (d : ℤ)] := by
  have he : (reduce n z).1 ≡ z.1 [MOD d] := (Nat.mod_modEq z.1 n).of_dvd hd
  exact ((Int.natCast_modEq_iff.mpr he).mul_left 2).trans h

private theorem crt_slit {m n d t : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (hd : d ∣ m) (a : ℤ) :
    (slit (m*n) t d a).card ≤ (slit m t d a).card * (fiber n t).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => (reduce m z,reduce n z))
  · intro z hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    have h := (mem_fiber.mp hz).2.2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨reduce_mem hm (dvd_mul_right _ _) h,
      reduce_hit a hd hs⟩,reduce_mem hn (dvd_mul_left _ _) h⟩
  intro z hz v hv he
  obtain ⟨hz₁,hz₂,_⟩ := mem_fiber.mp (mem_filter.mp hz).1
  obtain ⟨hv₁,hv₂,_⟩ := mem_fiber.mp (mem_filter.mp hv).1
  simp only [reduce,Prod.mk.injEq] at he
  exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨he.1.1,he.2.1⟩).eq_of_lt_of_lt hz₁ hv₁)
    (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨he.1.2,he.2.2⟩).eq_of_lt_of_lt hz₂ hv₂)

private theorem charge_half {p : ℕ} (hp : p.Prime) : (1 : ℝ) ≤ 2*charge p := by
  have h := hp.two_le
  have hc : p ≤ 2*circle p := by unfold circle; split <;> omega
  unfold charge
  split
  · norm_num
  · unfold corr
    rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hp.pos),one_mul]
    exact_mod_cast hc

/-- The bound works even when the specified norm is 1 modulo the
event prime. The modulus of the event may contain a repeated prime. -/
theorem slit_bound {p n t e r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 0 < n) (ht : n.Coprime t) (hr : 2*r ≤ e+1) (hpos : 0 < r)
    (hd : p^e ∣ n) (a : ℤ) :
    ((slit n t (p^e) a).card : ℝ) * (p : ℝ)^r ≤ 4*n*loss n := by
  have he : 0 < e := by omega
  have hpn : p ∣ n := (dvd_pow_self p he.ne').trans hd
  have hpt := hp.coprime_iff_not_dvd.mp (ht.of_dvd_left hpn)
  obtain ⟨h,l,hdecomp,hpl,hl,_⟩ := split_power hn hp hpn
  have hle : e ≤ h+1 := by
    by_contra! hh
    have hv := (pow_dvd_pow p (by omega : h+1+1 ≤ e)).trans hd
    rw [pow_succ p (h+1),hdecomp] at hv
    exact hpl ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (h+1))).mp hv)
  have hct := ht.of_dvd_left (show l ∣ n from hdecomp.symm ▸ dvd_mul_left _ _)
  have hcr := crt_slit (pow_pos hp.pos (h+1)) hl
    ((hp.coprime_iff_not_dvd.mpr hpl).pow_left _) (pow_dvd_pow p hle) a (t := t)
  have hv := slit_power hp hp2 hpt hr hpos hle a
  have hb : (slit n t (p^e) a).card * p^r ≤ 2*p^(h+1)*(fiber l t).card := by
    rw [hdecomp]
    calc
      _ ≤ _ := Nat.mul_le_mul_right (p^r) hcr
      _ = _ := mul_right_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ hv
  have hl' : ((slit n t (p^e) a).card : ℝ)*(p : ℝ)^r ≤
      2*(p : ℝ)^(h+1)*(fiber l t).card := by exact_mod_cast hb
  apply hl'.trans
  rw [hdecomp,loss_mul hp hl hpl,Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ 2*(p : ℝ)^(h+1)*(l*loss l) :=
      mul_le_mul_of_nonneg_left (fiber_bound hl hct) (by positivity)
    _ ≤ 2*(p : ℝ)^(h+1)*(l*loss l)*(2*charge p) :=
      le_mul_of_one_le_right (by have := loss_pos l; positivity) (charge_half hp)
    _ = _ := by ring

theorem loss_fixed {w d : ℕ} (hw : 2 ≤ w) (hd : d ∣ wheel w) :
    loss (wheel w*d)^2 ≤ 1024*room w := by
  have hw' := wheel_pos w
  have hprime : (wheel w*d).primeFactors = primes w := by
    rw [Nat.primeFactors_mul hw'.ne' (Nat.pos_of_dvd_of_pos hd hw').ne',wheel_primes]
    apply union_eq_left.mpr
    intro p hp
    rw [← wheel_primes]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hd,hw'.ne'⟩
  have h₂ := mem_primes.mpr ⟨Nat.prime_two,hw⟩
  have he : (∏ p ∈ primes w, charge p) ≤ 32*∏ p ∈ primes w, corr p := by
    rw [← prod_erase_mul _ _ h₂,← prod_erase_mul _ corr h₂]
    have hh : ∏ p ∈ (primes w).erase 2, charge p = ∏ p ∈ (primes w).erase 2, corr p := by
      apply prod_congr rfl
      intro p hp
      rw [charge,ite_eq_right (mem_erase.mp hp).1]
    rw [hh,mul_left_comm]
    apply mul_le_mul_of_nonneg_left
    · have hlow : 1 ≤ circle 2 := by unfold circle; split <;> decide
      have hr : (1 : ℝ) ≤ circle 2 := by exact_mod_cast hlow
      rw [charge,ite_eq_left rfl,corr,Nat.cast_ofNat]
      linarith
    exact prod_nonneg fun p hp => (corr_pos (mem_primes.mp (mem_erase.mp hp).2).1).le
  have hp := loss_pos (wheel w*d)
  unfold loss at hp ⊢
  rw [hprime] at hp ⊢
  have hs := pow_le_pow_left₀ hp.le he 2
  rw [room,prod_pow]
  rw [mul_pow] at hs
  norm_num only [show (32 : ℝ)^2 = 1024 by norm_num] at hs
  exact hs

end
end Hqq17.Align.Sift

end

-- Rational.Align.LocalCount
section

/-!
Ordinary sieve primes and exceptional event primes. At ordinary primes
an affine row is determined by two parameters. A nonzero step excludes
24 distinct origins. For each remaining origin we lift the two selected
values to two circles. All these estimates count residue classes.
-/

namespace Hqq17.Align.Sift

open HqqTwin.RowProof Probe Finset
open scoped Classical
noncomputable section

abbrev Quad := Coord × Coord

def unpack (v : Vec) : Quad := ((v 0,v 1),(v 2,v 3))

def pack (z : Quad) : Vec := ![z.1.1,z.1.2,z.2.1,z.2.2]

theorem unpack_pack (z : Quad) : unpack (pack z) = z := rfl

theorem pack_unpack (v : Vec) : pack (unpack v) = v := by
  funext i
  fin_cases i <;> rfl

theorem unpack_inj : Function.Injective unpack := Function.LeftInverse.injective pack_unpack

def affine (u : Vec) (m : ℕ) (v : Vec) : Vec := fun i => u i + m*v i

section Finite

variable {q : ℕ} [Fact q.Prime]

private def origins (s : Layout) (r : ZMod q) :=
  univ \ univ.image (fun i : Index => -((s.site i : ZMod q)*r))

private theorem mem_origins (s : Layout) (r x : ZMod q) :
    x ∈ origins s r ↔ ∀ i, x + (s.site i : ZMod q)*r ≠ 0 := by
  rw [origins,Finset.mem_sdiff]
  simp only [mem_univ,true_and,mem_image,not_exists]
  exact forall_congr' fun i => not_congr (by rw [eq_comm,eq_neg_iff_add_eq_zero])

private theorem origin_count (s : Layout) (hq : s.span < q) (r : ZMod q) :
    (origins s r).card = if r = 0 then q-1 else q-24 := by
  unfold origins
  rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
  by_cases h : r = 0
  · have hz : (univ : Finset Index).image (fun _ => (0 : ZMod q)) = {0} := by
      ext z
      rw [mem_image,mem_singleton]
      exact ⟨fun ⟨_,_,he⟩ => he.symm, fun he => ⟨(0,0),mem_univ _,he.symm⟩⟩
    simp [h,hz]
  have hinj : Function.Injective (fun i : Index => -((s.site i : ZMod q)*r)) := by
    intro i j he
    have hh := congrArg ZMod.val (mul_right_cancel₀ h (neg_injective he))
    rw [ZMod.val_cast_of_lt ((s.le_span i).trans_lt hq),
      ZMod.val_cast_of_lt ((s.le_span j).trans_lt hq)] at hh
    exact s.inj hh
  rw [card_image_of_injective _ hinj,card_univ,ite_eq_right h]
  simp [Index]

private def lifts (s : Layout) (i j : Index) (r x : ZMod q) :=
  (pairs (p := q) (fun z => x + (s.site i : ZMod q)*r - z^2)) ×ˢ
  (pairs (p := q) (fun z => x + (s.site j : ZMod q)*r - z^2))

private def accepted (s : Layout) (i j : Index) (q : ℕ) [Fact q.Prime] :=
  (univ : Finset (ZMod q)).biUnion fun r =>
    (origins s r).biUnion fun x => lifts s i j r x

theorem accepted_card (s : Layout) (i j : Index) (hq : s.span < q) (hl : 256 ≤ q) :
    (accepted s i j q).card ≤ allowed q := by
  have h₂ : (2 : ZMod q) ≠ 0 := by
    simpa using (show ((2 : ℕ) : ZMod q) ≠ 0 from mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have hc (r : ZMod q) : ((origins s r).biUnion (lifts s i j r)).card ≤
      (if r = 0 then q-1 else q-24) * circle q ^ 2 := by
    apply card_biUnion_le.trans
    have he (x) (hx : x ∈ origins s r) : (lifts s i j r x).card = circle q ^ 2 := by
      have h := (mem_origins s r x).mp hx
      rw [lifts,card_product,circle_card h₂ (h i),circle_card h₂ (h j),sq]
    rw [sum_congr rfl he,sum_const,smul_eq_mul,origin_count s hq]
  unfold accepted
  refine card_biUnion_le.trans ((sum_le_sum (fun r _ => hc r)).trans ?_)
  rw [← sum_mul,← add_sum_erase _ _ (mem_univ (0 : ZMod q))]
  have he : (∑ r ∈ (univ : Finset (ZMod q)).erase 0, if r = 0 then q-1 else q-24) =
      (q-1)*(q-24) := by
    have hz (r : ZMod q) (hr : r ∈ (univ : Finset (ZMod q)).erase 0) :
        (if r = 0 then q-1 else q-24) = q-24 := ite_eq_right (mem_erase.mp hr).1
    rw [sum_congr rfl hz,sum_const,
      card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul]
  rw [he,ite_eq_left rfl,allowed,show q-23 = 1+(q-24) by omega]
  exact le_of_eq (by ring)

private def point (q : ℕ) (v : Vec) : (ZMod q × ZMod q) × (ZMod q × ZMod q) :=
  (((v 0 : ZMod q),(v 1 : ZMod q)),((v 2 : ZMod q),(v 3 : ZMod q)))

private theorem inject_box {m : ℕ} (hm : ¬ q ∣ m) (u : Vec) :
    Set.InjOn (fun v => point q (affine u m v)) ↑(box q) := by
  intro x hx y hy he
  have hn : (m : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hm
  have hcoord (i : Fin 4) : ((affine u m x i : ℕ) : ZMod q) = (affine u m y i : ℕ) := by
    simp only [point,Prod.mk.injEq] at he
    fin_cases i
    · exact he.1.1
    · exact he.1.2
    · exact he.2.1
    · exact he.2.2
  funext i
  have h := hcoord i
  simp only [affine,Nat.cast_add,Nat.cast_mul] at h
  have ha := congrArg ZMod.val (mul_left_cancel₀ hn (add_left_cancel h))
  rw [ZMod.val_cast_of_lt (mem_box.mp hx i),ZMod.val_cast_of_lt (mem_box.mp hy i)] at ha
  exact ha

theorem sieve_local (s : Layout) (i j : Index) (hq : s.span < q) (hl : 256 ≤ q)
    {m : ℕ} (hm : ¬ q ∣ m) (u : Vec) (A : Finset Vec)
    (ha : ∀ v ∈ A, ∃ x d : ℕ,
      norm (unpack (affine u m v)).1 = s.row x d i ∧
      norm (unpack (affine u m v)).2 = s.row x d j ∧ ∀ k, ¬ q ∣ s.row x d k) :
    Sifted A q := by
  let B := (box q).filter (fun v => point q (affine u m v) ∈ accepted s i j q)
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · exact (card_le_card_of_injOn (fun v => point q (affine u m v))
      (fun v hv => (mem_filter.mp hv).2)
      ((inject_box hm u).mono (filter_subset _ _))).trans (accepted_card s i j hq hl)
  intro v hv
  obtain ⟨x,d,hx,hy,hd⟩ := ha v hv
  have hq0 := (show q.Prime from Fact.out).pos
  refine mem_filter.mpr ⟨mem_box.mpr (fun t => Nat.mod_lt _ hq0),?_⟩
  have he : point q (affine u m (residue q v)) = point q (affine u m v) := by
    simp only [point,affine,residue,Nat.cast_mul,Nat.cast_add,ZMod.natCast_mod]
  rw [he]
  refine mem_biUnion.mpr ⟨(d : ZMod q),mem_univ _,mem_biUnion.mpr ⟨(x : ZMod q),?_,?_⟩⟩
  · rw [mem_origins]
    intro k
    have hn : ((s.row x d k : ℕ) : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (hd k)
    simpa only [Layout.row,Nat.cast_add,Nat.cast_mul] using hn
  have h₁ := congrArg (Nat.cast : ℕ → ZMod q) hx
  have h₂ := congrArg (Nat.cast : ℕ → ZMod q) hy
  simp only [norm,unpack,Layout.row,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at h₁ h₂
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  · simp only [point]
    linear_combination h₁
  · simp only [point]
    linear_combination h₂

end Finite

/-- Real cardinality bounds for unions with a uniform bound per fibre. -/
theorem union_bound {ι α : Type} [DecidableEq α] {S : Finset ι} (f : ι → Finset α)
    {a : ℝ} (h : ∀ i ∈ S, ((f i).card : ℝ) ≤ a) :
    ((S.biUnion f).card : ℝ) ≤ S.card*a := by
  calc
    _ ≤ ↑(∑ i ∈ S, (f i).card) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ i ∈ S, ((f i).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _i ∈ S, a := sum_le_sum h
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- At the fixed modulus the two norms agree, so there are only d
possible common residues modulo W*d. -/
def classes (w c d : ℕ) (f g : ℕ → Finset Coord) : Finset Quad :=
  (range d).biUnion fun k =>
    let t := c % wheel w + wheel w*k
    f t ×ˢ g t

def Budget (n : ℕ) (f : ℕ → Finset Coord) (a : ℝ) : Prop :=
  ∀ t, n.Coprime t → ((f t).card : ℝ) ≤ a * n * loss n

theorem fiber_budget (n : ℕ) (hn : 0 < n) : Budget n (fiber n) 1 := by
  intro t ht
  rw [one_mul]
  exact fiber_bound hn ht

def markedFiber (n m t : ℕ) :=
  slit n t m (t+1) ∪ slit n t m (-(t+1 : ℤ))

theorem marked_budget {n p r e : ℕ} (hn : 0 < n) (hp : p.Prime) (hp2 : 2 < p)
    (hr : 2*r ≤ e+1) (hpos : 0 < r) (hd : p^e ∣ n) :
    Budget n (markedFiber n (p^e)) (8/(p : ℝ)^r) := by
  intro t ht
  have hpr : 0 < (p : ℝ)^r := pow_pos (Nat.cast_pos.mpr hp.pos) _
  have hb := slit_bound hp hp2 hn ht hr hpos hd
  unfold markedFiber
  have hu (u v : Finset Coord) :
      ((u ∪ v).card : ℝ) ≤ (u.card : ℝ) + v.card := by exact_mod_cast card_union_le u v
  apply le_trans (hu _ _)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hpr]
  linarith only [hb (t+1),hb (-(t+1 : ℤ))]

theorem residue_cop {w c d : ℕ} (hc : Class w c) (hd : d ∣ wheel w)
    {t : ℕ} (ht : t ≡ c [MOD wheel w]) : (wheel w*d).Coprime t := by
  have he : t.Coprime (wheel w) := by
    rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff _ _ _).mpr ht,
      ZMod.isUnit_iff_coprime]
    exact hc.cop.of_dvd_right (dvd_mul_left _ _)
  exact (he.mul_right (he.of_dvd_right hd)).symm

theorem classes_bound {w c d : ℕ} (hw : 2 ≤ w) (hc : Class w c) (hd : d ∣ wheel w)
    {f g : ℕ → Finset Coord} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Budget (wheel w*d) f a) (hg : Budget (wheel w*d) g b) :
    ((classes w c d f g).card : ℝ) ≤
      d * (a*b*((wheel w : ℝ)*d)^2*(1024*room w)) := by
  unfold classes
  conv_rhs => lhs; rw [← card_range d]
  apply union_bound
  intro k _
  let t := c % wheel w + wheel w*k
  have ht : t ≡ c [MOD wheel w] := by
    unfold t Nat.ModEq
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have h := residue_cop hc hd ht
  have hp := loss_pos (wheel w*d)
  rw [card_product,Nat.cast_mul]
  apply le_trans (mul_le_mul (hf t h) (hg t h) (Nat.cast_nonneg _) (by positivity))
  rw [Nat.cast_mul]
  calc
    _ = a*b*((wheel w : ℝ)*d)^2 * loss (wheel w*d)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (loss_fixed hw hd) (by positivity)

theorem common_lift {w c d u v : ℕ} (hu : u ≡ c [MOD wheel w])
    (hv : u ≡ v [MOD wheel w*d]) (hd : 0 < d) :
    ∃ k ∈ range d, u ≡ c % wheel w + wheel w*k [MOD wheel w*d] ∧
      v ≡ c % wheel w + wheel w*k [MOD wheel w*d] := by
  let n := wheel w*d
  let k := (u % n)/wheel w
  have hl : k < d := by
    apply (Nat.div_lt_iff_lt_mul (wheel_pos w)).mpr
    rw [mul_comm]
    exact Nat.mod_lt u (Nat.mul_pos (wheel_pos w) hd)
  have he : u % n = c % wheel w + wheel w*k := by
    have he' : (u % n) % wheel w = c % wheel w :=
      ((Nat.mod_modEq u n).of_dvd (dvd_mul_right _ _)).trans hu
    rw [← he']
    exact (Nat.mod_add_div _ _).symm
  refine ⟨k,mem_range.mpr hl,?_,?_⟩
  · rw [← he]
    exact (Nat.mod_modEq _ _).symm
  · rw [← he]
    exact hv.symm.trans (Nat.mod_modEq _ _).symm

theorem marked_mem {m n t : ℕ} (hn : 0 < n) (hm : m ∣ n) {z : Coord}
    (ht : norm z ≡ t [MOD n])
    (he : 2*(z.1 : ℤ) ≡ (norm z : ℤ)+1 [ZMOD (m : ℤ)] ∨
      2*(z.1 : ℤ) ≡ -((norm z : ℤ)+1) [ZMOD (m : ℤ)]) :
    reduce n z ∈ markedFiber n m t := by
  have h := (Int.natCast_modEq_iff.mpr (ht.of_dvd hm)).add_right 1
  have hr := reduce_mem hn (dvd_refl n) ht
  rcases he with he | he
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,reduce_hit _ hm (he.trans h)⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,reduce_hit _ hm (he.trans h.neg)⟩)

/-- One of the two translated norms vanishes modulo m. -/
def strike (m : ℕ) (z : Coord) : Prop :=
  2*(z.1 : ℤ) ≡ (norm z : ℤ)+1 [ZMOD (m : ℤ)] ∨
    2*(z.1 : ℤ) ≡ -((norm z : ℤ)+1) [ZMOD (m : ℤ)]

def strikeBoth (q : ℕ) (z : Coord) : Prop := strike q z ∧ q ∣ norm z+1

def markClasses (q : ℕ) := (range q).biUnion (markedFiber q q)

theorem markClasses_mem {q : ℕ} (hq : 0 < q) {z : Coord} (he : strike q z) :
    reduce q z ∈ markClasses q :=
  mem_biUnion.mpr ⟨norm z % q,mem_range.mpr (Nat.mod_lt _ hq),
    marked_mem hq (dvd_refl _) (Nat.mod_modEq _ _).symm he⟩

private theorem slit_first {q : ℕ} (hp : q.Prime) (h2 : 2 < q) (a : ℤ) (t : ℕ) :
    (slit q t q a).card ≤ 2 := by
  have h := slit_image (t := t) hp h2 (r := 1) (e := 1) (by decide)
    (n := q) (by rw [pow_one]) a
  rw [pow_one] at h
  have he : (slit q t q a).image (reduce q) = slit q t q a := by
    have he (z) (hz : z ∈ slit q t q a) : reduce q z = z := by
      obtain ⟨hx,hy,_⟩ := mem_fiber.mp (mem_filter.mp hz).1
      simp [reduce,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
    ext z
    constructor
    · intro hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      rwa [he v hv]
    · exact fun hz => mem_image.mpr ⟨z,hz,he z hz⟩
  rwa [he] at h

theorem marked_first {q : ℕ} (hp : q.Prime) (h2 : 2 < q) (t : ℕ) :
    (markedFiber q q t).card ≤ 4 := by
  exact (card_union_le _ _).trans
    (Nat.add_le_add (slit_first hp h2 _ t) (slit_first hp h2 _ t))

theorem markClasses_card {q : ℕ} (hp : q.Prime) (h2 : 2 < q) :
    (markClasses q).card ≤ 4*q := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := range q) fun t _ => marked_first hp h2 t).trans
  rw [sum_const,card_range,smul_eq_mul,mul_comm]

def extraClasses (q : ℕ) : Finset Quad :=
  (markClasses q ×ˢ markClasses q) ∪
    (markedFiber q q (q-1) ×ˢ (range q ×ˢ range q))

theorem extraClasses_card {q : ℕ} (hp : q.Prime) (h2 : 2 < q) :
    (extraClasses q).card ≤ 20*q^2 := by
  unfold extraClasses
  apply (card_union_le _ _).trans
  simp only [card_product,card_range]
  have h := markClasses_card hp h2
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul h h)
    (Nat.mul_le_mul_right _ (marked_first hp h2 _)))
  exact le_of_eq (by ring)

theorem extraClasses_mem {q : ℕ} (hp : q.Prime) {z v : Coord}
    (h : strikeBoth q z ∨ (strike q z ∧ strike q v)) :
    (reduce q z,reduce q v) ∈ extraClasses q := by
  rcases h with ⟨hz,hd⟩ | ⟨hz,hv⟩
  · have he : norm z ≡ q-1 [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_sub hp.one_lt.le,ZMod.natCast_self,Nat.cast_one]
      have hu := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_add,Nat.cast_one] at hu
      exact eq_sub_iff_add_eq.mpr hu
    exact mem_union_right _ (mem_product.mpr
      ⟨marked_mem hp.pos (dvd_refl _) he hz,mem_product.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩⟩)
  exact mem_union_left _ (mem_product.mpr
    ⟨markClasses_mem hp.pos hz,markClasses_mem hp.pos hv⟩)

def residues (m : ℕ) (A : Finset Vec) := A.image (residue m)

theorem residues_bound {n : ℕ} {A : Finset Vec} {S : Finset Quad}
    (h : ∀ v ∈ A, unpack (residue n v) ∈ S) :
    (residues n A).card ≤ S.card := by
  rw [residues,← card_image_of_injective _ unpack_inj]
  apply card_le_card
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  exact h v hv

theorem residue_pair {n q : ℕ} (hc : n.Coprime q) {A : Finset Vec} :
    (residues (n*q) A).card ≤ (residues n A).card * (residues q A).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun v => (residue n v,residue q v))
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have h (d : ℕ) (hd : d ∣ n*q) : residue d (residue (n*q) v) = residue d v :=
      funext fun i => (Nat.mod_modEq (v i) (n*q)).of_dvd hd
    change (residue n (residue (n*q) v),residue q (residue (n*q) v)) ∈
      residues n A ×ˢ residues q A
    rw [h n (dvd_mul_right _ _),h q (dvd_mul_left _ _)]
    exact mem_product.mpr ⟨mem_image_of_mem _ hv,mem_image_of_mem _ hv⟩
  intro z hz v hv he
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  funext i
  by_cases hn : n*q = 0
  · have hn' : n = 0 ∨ q = 0 := Nat.mul_eq_zero.mp hn
    rcases hn' with rfl | rfl
    · simpa [residue] using congrFun (congrArg Prod.fst he) i
    · simpa [residue] using congrFun (congrArg Prod.snd he) i
  have hp := Nat.pos_of_ne_zero hn
  have h₁ := congrFun (congrArg Prod.fst he) i
  have h₂ := congrFun (congrArg Prod.snd he) i
  exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,h₂⟩).eq_of_lt_of_lt
    (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)

/-- A pair of sites selects two norms in the same residue class modulo
W times their distance. -/
def matched (w c d : ℕ) (v : Vec) : Prop :=
  norm (unpack v).1 ≡ c [MOD wheel w] ∧
    norm (unpack v).1 ≡ norm (unpack v).2 [MOD wheel w*d]

theorem local_budget {w c d : ℕ} (hw : 2 ≤ w) (hc : Class w c)
    (hd : d ∣ wheel w) {f g : ℕ → Finset Coord} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Budget (wheel w*d) f a) (hg : Budget (wheel w*d) g b)
    {A : Finset Vec} (h : ∀ v ∈ A, matched w c d v)
    (h₁ : ∀ v ∈ A, ∀ t, norm (unpack v).1 ≡ t [MOD wheel w*d] →
      reduce (wheel w*d) (unpack v).1 ∈ f t)
    (h₂ : ∀ v ∈ A, ∀ t, norm (unpack v).2 ≡ t [MOD wheel w*d] →
      reduce (wheel w*d) (unpack v).2 ∈ g t) :
    ((residues (wheel w*d) A).card : ℝ) ≤
      d * (a*b*((wheel w : ℝ)*d)^2*(1024*room w)) := by
  refine le_trans (Nat.cast_le.mpr (residues_bound ?_)) (classes_bound hw hc hd ha hb hf hg)
  intro v hv
  obtain ⟨k,hk,ht,ht'⟩ := common_lift (h v hv).1 (h v hv).2 (Nat.pos_of_dvd_of_pos hd (wheel_pos _))
  exact mem_biUnion.mpr ⟨k,hk,mem_product.mpr ⟨h₁ v hv _ ht,h₂ v hv _ ht'⟩⟩

/-- The factor d from choosing the common norm cancels with the
thickness of the region in the covering lemma. -/
def Sparse (A : Finset Vec) (w d m : ℕ) (a : ℝ) : Prop :=
  ((residues m A).card : ℝ) * ((wheel w : ℝ)^2*d) ≤
    a*(m : ℝ)^4*(1024*room w)

private theorem normalize {A : Finset Vec} {w d : ℕ} {a : ℝ}
    (h : ((residues (wheel w*d) A).card : ℝ) ≤
      d * (a*((wheel w : ℝ)*d)^2*(1024*room w))) :
    Sparse A w d (wheel w*d) a := by
  unfold Sparse
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

variable {w c d : ℕ} {A : Finset Vec}

theorem sparse_basic (hw : 2 ≤ w) (hc : Class w c) (hd : d ∣ wheel w)
    (h : ∀ v ∈ A, matched w c d v) :
    Sparse A w d (wheel w*d) 1 := by
  have hn := Nat.mul_pos (wheel_pos w) (Nat.pos_of_dvd_of_pos hd (wheel_pos w))
  apply normalize
  simpa only [one_mul] using local_budget hw hc hd zero_le_one zero_le_one
    (fiber_budget _ hn) (fiber_budget _ hn) h
    (fun _ _ _ => reduce_mem hn (dvd_refl _)) (fun _ _ _ => reduce_mem hn (dvd_refl _))

theorem sparse_power (hw : 2 ≤ w) (hc : Class w c) (hd : d ∣ wheel w)
    (h : ∀ v ∈ A, matched w c d v)
    {p r : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hr : 0 < r) (he : p^(2*r) ∣ wheel w)
    (hm : ∀ v ∈ A, strike (p^(2*r)) (unpack v).1) :
    Sparse A w d (wheel w*d) (8/(p : ℝ)^r) := by
  have hn := Nat.mul_pos (wheel_pos w) (Nat.pos_of_dvd_of_pos hd (wheel_pos w))
  have he' := dvd_mul_of_dvd_left he d
  have hb := marked_budget hn hp hp2 (by omega : 2*r ≤ 2*r+1) hr he'
  apply normalize
  simpa only [mul_one] using local_budget hw hc hd (by positivity) zero_le_one hb
    (fiber_budget _ hn) h
    (fun v hv _ heq => marked_mem hn he' heq (hm v hv))
    (fun _ _ _ => reduce_mem hn (dvd_refl _))

theorem sparse_cross (hw : 2 ≤ w) (hc : Class w c) (hd : d ∣ wheel w)
    (h : ∀ v ∈ A, matched w c d v)
    {q : ℕ} (hp : q.Prime) (hp2 : 2 < q) (he : q ∣ wheel w)
    (hm : ∀ v ∈ A, strike q (unpack v).1 ∧ strike q (unpack v).2) :
    Sparse A w d (wheel w*d) (64/(q : ℝ)^2) := by
  have hn := Nat.mul_pos (wheel_pos w) (Nat.pos_of_dvd_of_pos hd (wheel_pos w))
  have he' := dvd_mul_of_dvd_left he d
  have hb := marked_budget hn hp hp2 (r := 1) (e := 1) (by decide) (by decide)
    (by rwa [pow_one])
  rw [pow_one,pow_one] at hb
  apply normalize
  rw [show (64 : ℝ)/(q : ℝ)^2 = (8/q)*(8/q : ℝ) by ring]
  exact local_budget hw hc hd (by positivity) (by positivity) hb hb h
    (fun v hv _ heq => marked_mem hn he' heq (hm v hv).1)
    (fun v hv _ heq => marked_mem hn he' heq (hm v hv).2)

theorem sparse_extra (hw : 2 ≤ w) (hc : Class w c) (hd : d ∣ wheel w)
    (h : ∀ v ∈ A, matched w c d v)
    {q : ℕ} (hp : q.Prime) (hq : w < q)
    (hm : ∀ v ∈ A, strikeBoth q (unpack v).1 ∨
      (strike q (unpack v).1 ∧ strike q (unpack v).2)) :
    Sparse A w d (wheel w*d*q) (64/(q : ℝ)^2) := by
  have hu : (wheel w).Coprime q :=
    (hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp hq.not_ge)).symm
  have hcop := hu.mul_left (hu.of_dvd_left hd)
  have hq2 := hw.trans_lt hq
  have hh : (residues q A).card ≤ 20*q^2 :=
    (residues_bound (S := extraClasses q) (fun v hv => extraClasses_mem hp (hm v hv))).trans
      (extraClasses_card hp hq2)
  have hpair := (residue_pair hcop (A := A)).trans (Nat.mul_le_mul_left _ hh)
  have hh' : ((residues (wheel w*d*q) A).card : ℝ) ≤
      (residues (wheel w*d) A).card * (64*(q : ℝ)^2) := by
    exact_mod_cast hpair.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 20 ≤ 64)))
  have hf := sparse_basic hw hc hd h
  unfold Sparse at hf ⊢
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (wheel w : ℝ)^2*d)
    _ = (64*(q : ℝ)^2) * ((residues (wheel w*d) A).card * ((wheel w : ℝ)^2*d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 64*(q : ℝ)^2)
    _ = _ := by
      have hn : 0 < (q : ℝ) := Nat.cast_pos.mpr hp.pos
      simp only [Nat.cast_mul]
      field_simp <;> ring

end
end Hqq17.Align.Sift

end

-- Rational.Align.Cover
section

/-!
Cover the thin region cut out by two norms of nearby primes. Specify
three coordinate intervals, the larger coordinate in the second pair,
and its interval index modulo 100 times the site separation. This
determines the fourth interval. Thus the number of boxes is of order
span cubed times separation. Within a box we sieve each residue class.
-/

namespace Hqq17.Align.Sift

open HqqTwin.RowProof Finset Probe Filter
noncomputable section

def Close (x y b : ℕ) : Prop := x ≤ y+b ∧ y ≤ x+b

theorem Close.symm {x y b : ℕ} (h : Close x y b) : Close y x b := ⟨h.2,h.1⟩

theorem Close.add {x y u v b d : ℕ} (h : Close x y b) (h' : Close u v d) :
    Close (x+u) (y+v) (b+d) := by
  unfold Close at *
  omega

theorem Close.trans {x y z b d : ℕ} (h : Close x y b) (h' : Close y z d) :
    Close x z (b+d) := by
  unfold Close at *
  omega

private theorem close_of_div {x y L : ℕ} (hL : 0 < L) (h : x/L = y/L) :
    Close x y L := by
  have hx := Nat.mod_add_div x L
  have hy := Nat.mod_add_div y L
  rw [h] at hx
  have := Nat.mod_lt x hL
  have := Nat.mod_lt y hL
  unfold Close
  omega

private theorem sq_le {x y L R : ℕ} (h : x ≤ y+L) (hx : x < R) (hy : y < R) :
    x^2 ≤ y^2+2*R*L := by
  have h₁ := Nat.mul_le_mul_right (x+y) h
  have h₂ := Nat.mul_le_mul_left L (show x+y ≤ 2*R by omega)
  nlinarith only [h₁,h₂]

private theorem sq_close {x y L R : ℕ} (hL : 0 < L) (hx : x < R) (hy : y < R)
    (h : x/L = y/L) : Close (x^2) (y^2) (2*R*L) :=
  ⟨sq_le (close_of_div hL h).1 hx hy,sq_le (close_of_div hL h).2 hy hx⟩

private theorem linear_le {x y d R L : ℕ} (hx : R ≤ 8*x) (hy : R ≤ 8*y)
    (hR : 0 < R) (h : x^2 ≤ y^2+10*d*R*L) : x ≤ y+80*d*L := by
  by_contra! hn
  have h₁ := Nat.mul_lt_mul_of_pos_right hn (show 0 < x+y by omega)
  have h₂ := Nat.mul_le_mul_left (10*d*L) (show R ≤ 8*(x+y) by omega)
  nlinarith only [h,h₁,h₂]

private theorem div_le {x y L k : ℕ} (hL : 0 < L) (h : x ≤ y+k*L) :
    x/L ≤ y/L+k := by
  have hh : x/L ≤ (y+k*L)/L := Nat.div_le_div_right h
  rw [Nat.add_mul_div_right _ _ hL] at hh
  exact hh

def lo (v : Vec) := min (v 2) (v 3)
def hi (v : Vec) := max (v 2) (v 3)

def tile (L : ℕ) (v : Vec) : Vec := fun i => v i/L

structure Region (d R L : ℕ) (v : Vec) : Prop where
  bound : ∀ i, v i < R
  large : R ≤ 8*hi v
  near : Close (norm (unpack v).1) (norm (unpack v).2) (2*d*R*L)

private theorem second_norm (v : Vec) :
    norm (unpack v).2 = (lo v)^2+(hi v)^2 := by
  unfold norm unpack lo hi
  rcases le_total (v 2) (v 3) with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

private theorem top_close {d R L : ℕ} (hd : 0 < d) (hR : 0 < R) (hL : 0 < L)
    {u v : Vec} (hu : Region d R L u) (hv : Region d R L v)
    (h₀ : u 0/L = v 0/L) (h₁ : u 1/L = v 1/L) (h₂ : lo u/L = lo v/L) :
    Close (hi u/L) (hi v/L) (80*d) := by
  have hfst : Close (norm (unpack u).1) (norm (unpack v).1) (2*R*L+2*R*L) :=
    (sq_close hL (hu.bound 0) (hv.bound 0) h₀).add (sq_close hL (hu.bound 1) (hv.bound 1) h₁)
  have hl := sq_close (x := lo u) (y := lo v) hL ((min_le_left _ _).trans_lt (hu.bound 2) : lo u < R)
    ((min_le_left _ _).trans_lt (hv.bound 2) : lo v < R) h₂
  have hs := (hu.near.symm.trans hfst).trans hv.near
  rw [second_norm,second_norm] at hs
  have hmul : R*L ≤ d*R*L := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ hd
  have hb : Close ((hi u)^2) ((hi v)^2) (10*d*R*L) := by
    unfold Close at hl hs ⊢
    constructor <;> linarith only [hl.1,hl.2,hs.1,hs.2,hmul]
  exact ⟨div_le hL (linear_le hu.large hv.large hR hb.1),
    div_le hL (linear_le hv.large hu.large hR hb.2)⟩

private theorem eq_of_close {a b d : ℕ} (hd : 0 < d) (h : Close a b (80*d))
    (he : a % (100*d) = b % (100*d)) : a = b := by
  have hv : (↑(100*d) : ℤ) ∣ (b : ℤ) - a :=
    Nat.modEq_iff_dvd.mp (show a ≡ b [MOD 100*d] from he)
  unfold Close at h
  have hz := Int.eq_zero_of_abs_lt_dvd hv (by rw [abs_lt]; omega)
  omega

private def label (L d : ℕ) (v : Vec) :=
  (decide (v 2 ≤ v 3), v 0/L, v 1/L, lo v/L, (hi v/L) % (100*d))

private theorem label_unique {d R L : ℕ} (hd : 0 < d) (hR : 0 < R) (hL : 0 < L)
    {u v : Vec} (hu : Region d R L u) (hv : Region d R L v)
    (he : label L d u = label L d v) : tile L u = tile L v := by
  simp only [label,Prod.mk.injEq] at he
  obtain ⟨htag,h₀,h₁,hl,hm⟩ := he
  have hh := eq_of_close hd (top_close hd hR hL hu hv h₀ h₁ hl) hm
  have ht : u 2 ≤ u 3 ↔ v 2 ≤ v 3 := by simpa using (congrArg (· = true) htag : (decide (u 2 ≤ u 3) = true) = (decide (v 2 ≤ v 3) = true))
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · by_cases h : u 2 ≤ u 3
    · simpa [tile,lo,min_eq_left h,min_eq_left (ht.mp h)] using hl
    · simpa [tile,hi,max_eq_left (le_of_not_ge h),max_eq_left (le_of_not_ge (mt ht.mpr h))] using hh
  · by_cases h : u 2 ≤ u 3
    · simpa [tile,hi,max_eq_right h,max_eq_right (ht.mp h)] using hh
    · simpa [tile,lo,min_eq_right (le_of_not_ge h),min_eq_right (le_of_not_ge (mt ht.mpr h))] using hl

theorem tile_count {M d R L : ℕ} (hd : 0 < d) (hR : 0 < R) (hL : 0 < L)
    (hsize : R ≤ 2*M*L) {A : Finset Vec} (ha : ∀ v ∈ A, Region d R L v) :
    (A.image (tile L)).card ≤ 1600*M^3*d := by
  let S := A.image (label L d)
  have sub : S ⊆ (univ : Finset Bool) ×ˢ range (2*M) ×ˢ range (2*M) ×ˢ
      range (2*M) ×ˢ range (100*d) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have h (i) := (Nat.div_lt_iff_lt_mul hL).mpr (((ha v hv).bound i).trans_le hsize)
    have hlo : lo v/L < 2*M := (Nat.div_lt_iff_lt_mul hL).mpr
      ((min_le_left _ _).trans_lt (((ha v hv).bound 2).trans_le hsize))
    simp only [label,mem_product,mem_univ,mem_range]
    exact ⟨trivial,h 0,h 1,hlo,Nat.mod_lt _ (by positivity)⟩
  have repr : ∀ z ∈ S, ∃ v ∈ A, label L d v = z := fun _ hz => mem_image.mp hz
  choose! repr hb hr using repr
  have hs : Set.SurjOn (fun z => tile L (repr z)) (↑S) ↑(A.image (tile L)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have h : label L d v ∈ S := mem_image_of_mem _ hv
    exact ⟨_,h,label_unique hd hR hL (ha _ (hb _ h)) (ha _ hv) (hr _ h)⟩
  refine (card_le_card_of_surjOn _ hs).trans ((card_le_card sub).trans ?_)
  simp only [card_product,card_univ,Fintype.card_bool,card_range]
  exact le_of_eq (by ring)

def BigRow (s : Layout) (i j : Index) (Y : ℕ) (v : Vec) : Prop :=
  ∃ x d : ℕ, norm (unpack v).1 = s.row x d i ∧ norm (unpack v).2 = s.row x d j ∧
    ∀ k, (s.row x d k).Prime ∧ Y < s.row x d k

def BoxEstimate (C : ℝ) (Y : ℕ) : Prop :=
  ∀ w n b : ℕ, 256 ≤ w → w ≤ Y → (Y^128)^4 ≤ n →
  ∀ A : Finset Vec, A ⊆ box n → (∀ q ∈ (sievePrimes w Y).erase b, Sifted A q) →
  (A.card : ℝ) * room w ≤ C*(n : ℝ)^4 *
    ((wheel w : ℝ)/(wheel w).totient/Real.log Y)^24

theorem box_estimates : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, BoxEstimate C Y :=
  sieve_bound

private def base (L : ℕ) (z : Vec × Vec) : Vec := fun i => L*z.1 i + z.2 i

private def piece (A : Finset Vec) (m n : ℕ) (z : Vec × Vec) : Finset Vec :=
  ((box n).filter (fun x => affine (base (m*n) z) m x ∈ A)).image
    (affine (base (m*n) z) m)

private theorem covered (A : Finset Vec) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    A ⊆ ((A.image (tile (m*n))) ×ˢ residues m A).biUnion (piece A m n) := by
  intro v hv
  let z := (tile (m*n) v,residue m v)
  let x : Vec := fun i => (v i % (m*n))/m
  have hx : x ∈ box n := by
    apply mem_box.mpr
    intro i
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [mul_comm n m]
    exact Nat.mod_lt _ (Nat.mul_pos hm hn)
  have he : affine (base (m*n) z) m x = v := by
    funext i
    have h := Nat.mod_add_div (v i % (m*n)) m
    rw [show v i % (m*n) % m = v i % m from
      (Nat.mod_modEq _ _).of_dvd (dvd_mul_right m n)] at h
    change m*n*(v i/(m*n))+v i % m+m*(v i % (m*n)/m) = v i
    rw [add_assoc,h,Nat.div_add_mod]
  exact mem_biUnion.mpr ⟨z,mem_product.mpr ⟨mem_image_of_mem _ hv,mem_image_of_mem _ hv⟩,
    mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he.symm ▸ hv⟩,he⟩⟩

private theorem piece_bound {C : ℝ} {Y w n b m : ℕ} (hC : BoxEstimate C Y)
    (hw : 256 ≤ w) (hy : w ≤ Y) (hn : (Y^128)^4 ≤ n)
    (hm : ∀ q ∈ (sievePrimes w Y).erase b, ¬ q ∣ m)
    {s : Layout} (hs : s.span ≤ w) {i j : Index} {A : Finset Vec}
    (ha : ∀ v ∈ A, BigRow s i j Y v) (z : Vec × Vec) :
    ((piece A m n z).card : ℝ) * room w ≤ C*(n : ℝ)^4 *
      ((wheel w : ℝ)/(wheel w).totient/Real.log Y)^24 := by
  let u := base (m*n) z
  let B := (box n).filter (fun x => affine u m x ∈ A)
  have hb : (piece A m n z).card ≤ B.card := card_image_le
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb)
    (prod_nonneg fun _ _ => sq_nonneg _)) (hC w n b hw hy hn B (filter_subset _ _) ?_)
  intro q hq
  obtain ⟨hp,hl,hY⟩ := mem_sieve.mp (mem_erase.mp hq).2
  let _ : Fact q.Prime := ⟨hp⟩
  apply sieve_local s i j (hs.trans_lt hl) (hw.trans hl.le) (hm q hq) u
  intro v hv
  obtain ⟨x,d,hx,hd,h⟩ := ha _ (mem_filter.mp hv).2
  refine ⟨x,d,hx,hd,?_⟩
  intro k hdiv
  have he := (Nat.prime_dvd_prime_iff_eq hp (h k).1).mp hdiv
  exact (h k).2.not_ge (he ▸ hY)

theorem room_pos (w : ℕ) : 0 < room w :=
  prod_pos fun _ hp => pow_pos (corr_pos (mem_primes.mp hp).1) _

private theorem pieces_bound {C : ℝ} {Y w n b m R d : ℕ} (hC : BoxEstimate C Y)
    (hC' : 0 < C) (hw : 256 ≤ w) (hy : w ≤ Y) (hn : (Y^128)^4 ≤ n)
    (hm : ∀ q ∈ (sievePrimes w Y).erase b, ¬ q ∣ m)
    {s : Layout} (hs : s.span ≤ w) {i j : Index} {A : Finset Vec}
    (ha : ∀ v ∈ A, BigRow s i j Y v) (hd : 0 < d) (hR : 0 < R) (hm0 : 0 < m)
    (hsize : R ≤ 2*s.span*(m*n)) (hreg : ∀ v ∈ A, Region d R (m*n) v) :
    (A.card : ℝ)*room w ≤
      1600*(s.span : ℝ)^3*d*(residues m A).card *
      (C*(n : ℝ)^4 * ((wheel w : ℝ)/(wheel w).totient/Real.log Y)^24) := by
  have hY : 0 < Y := by omega
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  let S := (A.image (tile (m*n))) ×ˢ residues m A
  let a := C*(n : ℝ)^4 * ((wheel w : ℝ)/(wheel w).totient/Real.log Y)^24
  have hp := room_pos w
  have hb : ((S.biUnion (piece A m n)).card : ℝ) ≤ S.card * (a / room w) :=
    union_bound _ (fun z _ => (le_div_iff₀ hp).mpr (piece_bound hC hw hy hn hm hs ha z))
  have htile : (S.card : ℝ) ≤ 1600*(s.span : ℝ)^3*d*(residues m A).card := by
    unfold S
    rw [card_product]
    exact_mod_cast Nat.mul_le_mul_right (residues m A).card
      (tile_count hd hR (Nat.mul_pos hm0 hn') hsize hreg)
  have he := (Nat.cast_le.mpr (card_le_card (covered A hm0 hn'))).trans hb
  rw [← mul_div_assoc,le_div_iff₀ hp] at he
  exact he.trans (mul_le_mul_of_nonneg_right htile (by positivity))

private theorem cancel_cost {M W n m R N d C F a H U Z : ℝ}
    (hM : 0 < M) (hW : 0 < W) (hd : 0 < d) (hH : 0 < H)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hC : 0 < C) (ha : 0 ≤ a) (hF : 0 ≤ F)
    (hs : M*m*n ≤ R) (hr : R^2 ≤ 4*W*N)
    (h₁ : U*H ≤ 1600*M^3*d*Z*(C*n^4*F))
    (h₂ : Z*(W^2*d) ≤ a*m^4*(1024*H)) :
    U ≤ (1600*1024*16*C)*a*(N^2/M)*F := by
  have h₃ : (M*m*n)^4 ≤ 16*W^2*N^2 := by
    have he := (pow_le_pow_left₀ (by positivity) hs 2).trans hr
    have hf := pow_le_pow_left₀ (sq_nonneg _) he 2
    linarith only [hf]
  apply le_of_mul_le_mul_right _ (show 0 < H*(W^2*d)*M by positivity)
  calc
    _ = U*H*(W^2*d*M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ W^2*d*M)
    _ = 1600*C*F*(M*n)^4*d*(Z*(W^2*d)) := by ring
    _ ≤ 1600*C*F*(M*n)^4*d*(a*m^4*(1024*H)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = 1600*C*F*d*(a*(1024*H))*(M*m*n)^4 := by ring
    _ ≤ 1600*C*F*d*(a*(1024*H))*(16*W^2*N^2) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by field_simp

theorem region_bound {Y w N b m R d n : ℕ} {C a : ℝ}
    (hC : BoxEstimate C Y) (hC' : 0 < C) (hw : 256 ≤ w) (hy : w ≤ Y)
    (hm : ∀ q ∈ (sievePrimes w Y).erase b, ¬ q ∣ m) (hm0 : 0 < m) (hd : 0 < d)
    (hR : 0 < R) (hR' : R^2 ≤ 4*wheel w*N)
    {s : Layout} (hs : s.span ≤ w) (hsize : R ≤ 2*s.span*(m*n)) (hle : s.span*(m*n) ≤ R)
    (hn : (Y^128)^4 ≤ n) {i j : Index} {A : Finset Vec}
    (ha : ∀ v ∈ A, BigRow s i j Y v) (hreg : ∀ v ∈ A, Region d R (m*n) v)
    (ha' : 0 ≤ a) (hsp : Sparse A w d m a) :
    (A.card : ℝ) ≤ (1600*1024*16*C)*a*((N : ℝ)^2/s.span)*
      ((wheel w : ℝ)/(wheel w).totient/Real.log Y)^24 := by
  have hp := pieces_bound hC hC' hw hy hn hm hs ha hd hR hm0 hsize hreg
  have hM : 0 < s.span := by unfold Layout.span; have := s.pos; omega
  exact cancel_cost (R := R) (n := n) (m := m)
    (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr (wheel_pos w)) (Nat.cast_pos.mpr hd)
    (room_pos w) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hC' ha' (by positivity)
    (by rw [mul_assoc]; exact_mod_cast hle) (by exact_mod_cast hR') hp hsp

/-- All size choices for a fixed layout, valid simultaneously for
the event moduli up to the sieve cutoff. -/
structure Scale (s : Layout) (w N Y R : ℕ) : Prop where
  large : 256 ≤ w
  span : s.span ≤ w
  sieve : w ≤ Y
  low : wheel w*N < R^2
  high : R^2 ≤ 4*wheel w*N
  prime : 4*Y < wheel w*N
  boxes : s.span * (wheel w*s.span*Y) * (Y^128)^4 ≤ R
  logs : Real.log N ≤ 8192*Real.log Y
  size : 1 < N
  tail : Y ≤ R
  ceiling : 4*R^2 ≤ Y^16384

theorem Scale.radius {s : Layout} {w N Y R : ℕ} (h : Scale s w N Y R) : 0 < R :=
  lt_of_lt_of_le ((by decide : 0 < 256).trans_le (h.large.trans h.sieve)) h.tail

private theorem blocks {s : Layout} {w N Y R m : ℕ} (h : Scale s w N Y R)
    (hm : 0 < m) (hle : m ≤ wheel w*s.span*Y) :
    ∃ n : ℕ, (Y^128)^4 ≤ n ∧ s.span*(m*n) ≤ R ∧ R ≤ 2*s.span*(m*n) := by
  let D := s.span*m
  have hs : 0 < s.span := by unfold Layout.span; have := s.pos; omega
  have hd : 0 < D := Nat.mul_pos hs hm
  have hb : D * (Y^128)^4 ≤ R :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left s.span hle)).trans h.boxes
  have h₀ : 0 < Y := (by decide : 0 < 256).trans_le (h.large.trans h.sieve)
  have hD : D ≤ R := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (Y^128)^4)).trans hb
  have hn := Nat.div_pos hD hd
  refine ⟨R/D,(Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hb),?_,?_⟩
  · rw [← mul_assoc]
    exact Nat.mul_div_le R D
  · rw [show 2*s.span*(m*(R/D)) = 2*(D*(R/D)) by unfold D; ring]
    have h₁ := Nat.mod_add_div R D
    have h₂ := Nat.mod_lt R hd
    have h₃ := Nat.le_mul_of_pos_right D hn
    omega

private theorem nearby {s : Layout} {w N Y R d L : ℕ} (h : Scale s w N Y R)
    (hl : R ≤ 2*s.span*L) {v : Vec} (hb : ∀ i, v i < R)
    (hx : wheel w*N ≤ 4*norm (unpack v).2)
    (hc : Close (s.span*norm (unpack v).1) (s.span*norm (unpack v).2) (d*(wheel w*N))) :
    Region d R L v := by
  have hs : 0 < s.span := by unfold Layout.span; have := s.pos; omega
  refine ⟨hb,?_,?_⟩
  · rw [second_norm] at hx
    have hm : lo v ≤ hi v := (min_le_left _ _).trans (le_max_left _ _)
    have hh := h.high
    by_contra! hn
    nlinarith only [hh,hx,Nat.pow_le_pow_left hm 2,Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0),
      Nat.zero_le (hi v^2)]
  · have hh : d*(wheel w*N) ≤ s.span*(2*d*R*L) := by
      calc
        _ ≤ d*R^2 := Nat.mul_le_mul_left _ h.low.le
        _ ≤ d*(R*(2*s.span*L)) := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul_left R hl)
        _ = _ := by ring
    constructor
    · apply le_of_mul_le_mul_left _ hs
      rw [mul_add]
      exact hc.1.trans (Nat.add_le_add le_rfl hh)
    · apply le_of_mul_le_mul_left _ hs
      rw [mul_add]
      exact hc.2.trans (Nat.add_le_add le_rfl hh)

def NearRow (s : Layout) (w N R d : ℕ) (v : Vec) : Prop :=
  (∀ i, v i < R) ∧ wheel w*N ≤ 4*norm (unpack v).2 ∧
  Close (s.span*norm (unpack v).1) (s.span*norm (unpack v).2) (d*(wheel w*N))

def constant (C : ℝ) := 1600*1024*16*C*8192^24

theorem sparse_sieve {s : Layout} {w N Y R b m d : ℕ} {C a : ℝ}
    (h : Scale s w N Y R) (hC : BoxEstimate C Y) (hC' : 0 < C) (hd : 0 < d)
    (hm0 : 0 < m) (hle : m ≤ wheel w*s.span*Y)
    (hm : ∀ q ∈ (sievePrimes w Y).erase b, ¬ q ∣ m)
    {i j : Index} {A : Finset Vec} (ha : ∀ v ∈ A, BigRow s i j Y v)
    (hr : ∀ v ∈ A, NearRow s w N R d v) (ha' : 0 ≤ a) (hsp : Sparse A w d m a) :
    (A.card : ℝ) ≤ constant C*a*normal s w N := by
  obtain ⟨n,hn,hn₁,hn₂⟩ := blocks h hm0 hle
  have hreg (v) (hv : v ∈ A) : Region d R (m*n) v :=
    nearby h hn₂ (hr v hv).1 (hr v hv).2.1 (hr v hv).2.2
  have hbound := region_bound hC hC' h.large h.sieve hm hm0 hd h.radius h.high h.span
    hn₂ hn₁ hn ha hreg ha' hsp
  have hlogN := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast h.size)
  have hlogY := Real.log_pos (show (1 : ℝ) < Y by
    exact_mod_cast (by have := h.large.trans h.sieve; omega : 1 < Y))
  let F := (wheel w : ℝ)/(wheel w).totient
  have hl : F/Real.log Y ≤ 8192*(F/Real.log N) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hlogY hlogN]
    have hF : 0 ≤ F := by unfold F; positivity
    linarith only [mul_le_mul_of_nonneg_left h.logs hF]
  have hu := pow_le_pow_left₀ (by unfold F; positivity) hl 24
  apply hbound.trans
  apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_pow]
  unfold F constant normal
  exact le_of_eq (by ring)

private theorem bracket {k B N : ℕ} (hk : k ≠ 0) (hb : B^k ≤ N) :
    ∃ Y : ℕ, B ≤ Y ∧ Y^k ≤ N ∧ N < (Y+1)^k := by
  have h : ∃ j : ℕ, N < j^k := ⟨N+1,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow hk _)⟩
  have hv : N < (Nat.find h)^k := Nat.find_spec h
  have hh : B < Nat.find h := lt_of_not_ge (fun he => hv.not_ge ((Nat.pow_le_pow_left he _).trans hb))
  refine ⟨Nat.find h - 1,by omega,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]

/-- Use Y at exponent 1/4096 so that all residual boxes dominate the
fourth power of the sieve level. No analytic limiting comparison of
integer roots is needed. -/
theorem large_scale (s : Layout) {w : ℕ} (hw : 256 ≤ w) (hs : s.span ≤ w)
    (B : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ Y R : ℕ, B ≤ Y ∧ Scale s w N Y R := by
  let J := B + w + wheel w + s.span*(wheel w*s.span)
  refine ⟨J^4096,?_⟩
  intro N hN
  obtain ⟨Y,hY,hl,hu⟩ := bracket (by decide : 4096 ≠ 0) hN
  have hh : w ≤ Y := by unfold J at hY; omega
  have hy : 256 ≤ Y := hw.trans hh
  have hY0 : 0 < Y := by omega
  have hW : wheel w ≤ Y := by unfold J at hY; omega
  have h₀ : Y ≤ N := (Nat.le_self_pow (by decide : 4096 ≠ 0) Y).trans hl
  have h₁ := Nat.le_mul_of_pos_left N (wheel_pos w)
  have hn : N ≤ Y^8192 := by
    have hle : Y+1 ≤ Y^2 := by nlinarith only [hy]
    apply hu.le.trans
    rw [show 8192 = 2*4096 by decide,pow_mul]
    exact Nat.pow_le_pow_left hle _
  obtain ⟨r,hr,hsmall,hbig⟩ := bracket (B := 1) (by decide : 2 ≠ 0)
    (by rw [one_pow]; omega : 1^2 ≤ wheel w*N)
  let R := r+1
  have hr' : R^2 ≤ 4*wheel w*N := by
    unfold R
    nlinarith only [hr,hsmall]
  have hradius : Y^2048 ≤ R := by
    by_contra! he
    have h := Nat.pow_le_pow_left he.le 2
    rw [← pow_mul,show 2048*2 = 4096 by decide] at h
    exact hbig.not_ge (h.trans (hl.trans h₁))
  have htail : Y ≤ R := (Nat.le_self_pow (by decide : 2048 ≠ 0) Y).trans hradius
  refine ⟨Y,R,by unfold J at hY; omega,hw,hs,hh,hbig,hr',?_,?_,?_,by omega,htail,?_⟩
  · have h := Nat.pow_le_pow_right hY0 (show 2 ≤ 4096 by decide)
    exact lt_of_lt_of_le (by nlinarith only [hy] : 4*Y < Y^2) (h.trans (hl.trans h₁))
  · have hle : s.span*(wheel w*s.span) ≤ Y := by unfold J at hY; omega
    calc
      _ = s.span*(wheel w*s.span)*Y*(Y^128)^4 := by simp only [mul_assoc]
      _ ≤ Y*Y*(Y^128)^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
      _ = Y^514 := by rw [← sq,← pow_mul,← pow_add]
      _ ≤ _ := (Nat.pow_le_pow_right hY0 (by decide : 514 ≤ 2048)).trans hradius
  · have he := Real.log_le_log (by exact_mod_cast (by omega : 0 < N) : 0 < (N : ℝ))
      (Nat.cast_le.mpr hn)
    simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using he
  · calc
      _ ≤ 4*(4*wheel w*N) := Nat.mul_le_mul_left 4 hr'
      _ = 16*wheel w*N := by ring
      _ ≤ Y*Y*Y^8192 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hW) hn
      _ = Y^8194 := by rw [← sq,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right hY0 (by decide : 8194 ≤ 16384)

end
end Hqq17.Align.Sift

end

-- Rational.Align.Incidence
section

/-!
From rows to their Gaussian coordinates, as in the two-prime lift in
Sun, hexagon:2612.05565v1, Appendix A. The two selected norms determine
the integer origin and common difference. The first coordinate of a
representation may change sign when passed to natural numbers.
-/

namespace Hqq17.Align.Sift

open HqqTwin.RowProof Finset Probe
noncomputable section

def distance (s : Layout) (i j : Index) := Nat.dist (s.site i) (s.site j)

theorem distance_pos (s : Layout) {i j : Index} (h : i ≠ j) : 0 < distance s i j := by
  have := s.inj.ne h
  unfold distance Nat.dist
  omega

theorem distance_le (s : Layout) (i j : Index) : distance s i j ≤ s.span := by
  have := s.le_span i
  have := s.le_span j
  unfold distance Nat.dist
  omega

variable {s : Layout} {w c N Y R : ℕ} {i j : Index}

private theorem diff (s : Layout) (i j : Index) (x r : ℕ) :
    s.row x r i = s.row x r j + distance s i j*r ∨
    s.row x r j = s.row x r i + distance s i j*r := by
  unfold Layout.row
  rcases le_total (s.site j) (s.site i) with h | h
  · left
    have he : s.site j + distance s i j = s.site i := by unfold distance Nat.dist; omega
    rw [add_assoc,← add_mul,he]
  · right
    have he : s.site i + distance s i j = s.site j := by unfold distance Nat.dist; omega
    rw [add_assoc,← add_mul,he]

theorem two_values (h : i ≠ j) {x r y t : ℕ}
    (hi : s.row x r i = s.row y t i) (hj : s.row x r j = s.row y t j) :
    x = y ∧ r = t := by
  have hr := diff s i j x r
  have ht := diff s i j y t
  have he : distance s i j*r = distance s i j*t := by omega
  have hrt := Nat.eq_of_mul_eq_mul_left (distance_pos s h) he
  rw [hrt,Layout.row,Layout.row] at hi
  exact ⟨Nat.add_right_cancel hi,hrt⟩

private theorem row_match {z : ℕ × ℕ} (hz : z ∈ rows s w c N) (i j : Index) :
    s.row z.1 z.2 i ≡ c [MOD wheel w] ∧
    s.row z.1 z.2 i ≡ s.row z.1 z.2 j [MOD wheel w*distance s i j] := by
  obtain ⟨_,_,_,hd,_,_,hp⟩ := mem_rows.mp hz
  refine ⟨(hp i).2.of_dvd (dvd_mul_left _ _),?_⟩
  have hh : wheel w*distance s i j ∣ distance s i j*z.2 := by
    rw [mul_comm (wheel w)]
    exact mul_dvd_mul_left _ hd
  have ha (x : ℕ) : x + distance s i j*z.2 ≡ x [MOD wheel w*distance s i j] := by
    unfold Nat.ModEq
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hh,add_zero,Nat.mod_mod]
  rcases diff s i j z.1 z.2 with he | he
  · rw [he]
    exact ha _
  · rw [he]
    exact (ha _).symm

private theorem row_range {z : ℕ × ℕ} (hz : z ∈ rows s w c N) (i : Index) :
    wheel w*N ≤ 4*s.row z.1 z.2 i ∧ s.row z.1 z.2 i ≤ wheel w*N := by
  obtain ⟨_,_,_,_,hx,hu,_⟩ := mem_rows.mp hz
  have := Nat.mul_le_mul_right z.2 (s.le_span i)
  unfold Layout.row
  omega

private theorem row_box (h : Scale s w N Y R) {z : ℕ × ℕ} (hz : z ∈ rows s w c N)
    {v : Vec} (h₁ : norm (unpack v).1 = s.row z.1 z.2 i)
    (h₂ : norm (unpack v).2 = s.row z.1 z.2 j) :
    NearRow s w N R (distance s i j) v := by
  have hi := row_range hz i
  have hj := row_range hz j
  have hR := h.low
  unfold NearRow
  rw [h₁,h₂]
  refine ⟨?_,hj.1,?_⟩
  · simp only [norm,unpack] at h₁ h₂
    intro k
    by_contra! hn
    have hk := Nat.pow_le_pow_left hn 2
    fin_cases k <;> norm_num at hk <;> omega
  · have hu := (mem_rows.mp hz).2.2.2.2.2.1
    have hs : s.span*z.2 ≤ wheel w*N := by omega
    have hm := Nat.mul_le_mul_left (distance s i j) hs
    rw [mul_left_comm] at hm
    rcases diff s i j z.1 z.2 with he | he <;>
      unfold Close <;> rw [he,mul_add] <;> omega

private theorem row_large (h : Scale s w N Y R) {z : ℕ × ℕ} (hz : z ∈ rows s w c N)
    {v : Vec} (h₁ : norm (unpack v).1 = s.row z.1 z.2 i)
    (h₂ : norm (unpack v).2 = s.row z.1 z.2 j) : BigRow s i j Y v := by
  refine ⟨z.1,z.2,h₁,h₂,?_⟩
  intro k
  have hu := (row_range hz k).1
  have hl := h.prime
  exact ⟨((mem_rows.mp hz).2.2.2.2.2.2 k).1,by omega⟩

def HasPair (s : Layout) (i j : Index) (z : ℕ × ℕ) (v : Vec) :=
  norm (unpack v).1 = s.row z.1 z.2 i ∧ norm (unpack v).2 = s.row z.1 z.2 j

theorem lift_rows (h : Scale s w N Y R) (hij : i ≠ j)
    {B : Finset (ℕ × ℕ)} (hb : B ⊆ rows s w c N) {P : Vec → Prop}
    (hp : ∀ z ∈ B, ∃ v, HasPair s i j z v ∧ P v) :
    ∃ A : Finset Vec, B.card = A.card ∧ (∀ v ∈ A, P v) ∧
      (∀ v ∈ A, BigRow s i j Y v) ∧
      (∀ v ∈ A, NearRow s w N R (distance s i j) v) ∧
      ∀ v ∈ A, matched w c (distance s i j) v := by
  classical
  choose! f hf hg using hp
  have hinj : Set.InjOn f (↑B) := by
    intro z hz u hu he
    obtain ⟨h₁,h₂⟩ := hf z hz
    rw [he] at h₁ h₂
    have ha := two_values hij (h₁.symm.trans (hf u hu).1) (h₂.symm.trans (hf u hu).2)
    exact Prod.ext ha.1 ha.2
  refine ⟨B.image f,(card_image_of_injOn hinj).symm,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact hg z hz
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact row_large h (hb hz) (hf z hz).1 (hf z hz).2
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact row_box h (hb hz) (hf z hz).1 (hf z hz).2
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    rw [matched,(hf z hz).1,(hf z hz).2]
    exact row_match (hb hz) i j

private theorem representation (hc : Class w c) {z : ℕ × ℕ} (hz : z ∈ rows s w c N)
    (i : Index) : ∃ u : Coord, norm u = s.row z.1 z.2 i := by
  let p := s.row z.1 z.2 i
  obtain ⟨hp,he⟩ := (mem_rows.mp hz).2.2.2.2.2.2 i
  have hm : p % 312 = 17 := Eq.trans (he.of_dvd (dvd_mul_right 312 (wheel w))) hc.tag
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  exact ⟨(a,b),hab⟩

private theorem from_hit {m p : ℕ} (h : Hit m p) :
    ∃ z : Coord, norm z = p ∧ strike m z := by
  obtain ⟨x,y,hp,hd⟩ := h
  have habs (a : ℤ) : (a.natAbs : ℤ)^2 = a^2 := by
    rw [Int.natCast_natAbs,sq_abs]
  have he : norm (x.natAbs,y.natAbs) = p := by
    apply Int.ofNat_inj.mp
    simp only [norm,Nat.cast_add,Nat.cast_pow,habs,hp]
  refine ⟨(x.natAbs,y.natAbs),he,?_⟩
  unfold strike
  rw [he]
  rcases (show (x.natAbs : ℤ) = x ∨ (x.natAbs : ℤ) = -x by omega) with hx | hx
  · right
    rw [Int.modEq_iff_dvd]
    change (m : ℤ) ∣ -((p : ℤ)+1) - 2*x.natAbs
    rw [hx,show -((p : ℤ)+1) - 2*x = -((x+1)^2+y^2) by linear_combination hp]
    exact dvd_neg.mpr hd
  · left
    rw [Int.modEq_iff_dvd]
    change (m : ℤ) ∣ (p : ℤ)+1 - 2*x.natAbs
    rw [hx,show (p : ℤ)+1 - 2*(-x) = (x+1)^2+y^2 by linear_combination -hp]
    exact hd

private theorem from_double {q p : ℕ} (h : DoubleHit q p) :
    ∃ z : Coord, norm z = p ∧ strikeBoth q z := by
  obtain ⟨x,y,hp,hx,hd⟩ := h
  have hs : Hit q p := by
    refine ⟨x,y,hp,?_⟩
    rw [show (x+1)^2+y^2 = (p : ℤ)+1+2*x by linear_combination hp]
    exact dvd_add hd (dvd_mul_of_dvd_right hx _)
  obtain ⟨z,hz,hh⟩ := from_hit hs
  exact ⟨z,hz,hh,by rw [hz]; exact_mod_cast hd⟩

def Twin (q : ℕ) (v : Vec) :=
  strikeBoth q (unpack v).1 ∨ (strike q (unpack v).1 ∧ strike q (unpack v).2)

def clash (s : Layout) (i j : Index) (q : ℕ) (z : ℕ × ℕ) :=
  DoubleHit q (s.row z.1 z.2 i) ∨
    (Hit q (s.row z.1 z.2 i) ∧ Hit q (s.row z.1 z.2 j))

private theorem pair_clash {q : ℕ} (hc : Class w c) {z : ℕ × ℕ} (hz : z ∈ rows s w c N)
    (h : clash s i j q z) : ∃ v, HasPair s i j z v ∧ Twin q v := by
  rcases h with h | ⟨h₁,h₂⟩
  · obtain ⟨u,hu,hs⟩ := from_double h
    obtain ⟨v,hv⟩ := representation hc hz j
    exact ⟨pack (u,v),⟨hu,hv⟩,Or.inl hs⟩
  obtain ⟨u,hu,ha⟩ := from_hit h₁
  obtain ⟨v,hv,hb⟩ := from_hit h₂
  exact ⟨pack (u,v),⟨hu,hv⟩,Or.inr ⟨ha,hb⟩⟩

theorem large_clash (h : Scale s w N Y R) (hc : Class w c) (hij : i ≠ j)
    {B : Finset (ℕ × ℕ)} (hb : B ⊆ rows s w c N)
    (hp : ∀ z ∈ B, ∃ q : ℕ, q.Prime ∧ Y < q ∧ clash s i j q z) :
    ∃ A : Finset Vec, B.card = A.card ∧ ∀ v ∈ A,
      v ∈ box R ∧ 1 < norm (unpack v).1 ∧ ∃ q : ℕ, q.Prime ∧ Y < q ∧ Twin q v := by
  have hv (z) (hz : z ∈ B) : ∃ v, HasPair s i j z v ∧
      ∃ q : ℕ, q.Prime ∧ Y < q ∧ Twin q v := by
    obtain ⟨q,hq,hl,hq'⟩ := hp z hz
    obtain ⟨v,he,hv⟩ := pair_clash hc (hb hz) hq'
    exact ⟨v,he,q,hq,hl,hv⟩
  obtain ⟨A,he,ht,ha,hr,_⟩ := lift_rows h hij hb hv
  refine ⟨A,he,?_⟩
  intro v hvm
  obtain ⟨x,d,hx,_,hpr⟩ := ha v hvm
  exact ⟨mem_box.mpr (hr v hvm).1,by rw [hx]; exact (hpr i).1.one_lt,ht v hvm⟩

theorem normal_pos (s : Layout) (w : ℕ) {N : ℕ} (hn : 1 < N) :
    0 < normal s w N := by
  have hw := wheel_pos w
  have ht := Nat.totient_pos.mpr hw
  have hs : 0 < s.span := by unfold Layout.span; have := s.pos; omega
  have hl := Real.log_pos (by exact_mod_cast hn : 1 < (N : ℝ))
  unfold normal
  positivity

private theorem base_mod (h : Scale s w N Y R) (hij : i ≠ j) :
    let m := wheel w*distance s i j
    0 < m ∧ m ≤ wheel w*s.span ∧
    ∀ q ∈ sievePrimes w Y, ¬ q ∣ m := by
  have hd := dvd_wheel (distance_pos s hij) ((distance_le s i j).trans h.span)
  refine ⟨Nat.mul_pos (wheel_pos _) (distance_pos _ hij),
    Nat.mul_le_mul_left _ (distance_le _ _ _),?_⟩
  intro q hq hdv
  obtain ⟨hp,hh,_⟩ := mem_sieve.mp hq
  exact hh.not_ge (hp.dvd_factorial.mp ((hp.dvd_mul.mp hdv).elim id (fun h => h.trans hd)))

theorem constant_pos {C : ℝ} (hC : 0 < C) : 0 < constant C := by
  unfold constant
  positivity

theorem power_bound {C : ℝ} (h : Scale s w N Y R) (hc : Class w c) (hij : i ≠ j)
    (hC : BoxEstimate C Y) (hC' : 0 < C) {q r : ℕ} (hp : q.Prime) (hq : 2 < q)
    (hr : 0 < r) (he : q^(2*r) ≤ w)
    {B : Finset (ℕ × ℕ)} (hb : B ⊆ rows s w c N)
    (hh : ∀ z ∈ B, Hit (q^(2*r)) (s.row z.1 z.2 i)) :
    (B.card : ℝ) ≤ constant C*(8/(q : ℝ)^r)*normal s w N := by
  have hu (z) (hz : z ∈ B) : ∃ v, HasPair s i j z v ∧ strike (q^(2*r)) (unpack v).1 := by
    obtain ⟨u,hu,ha⟩ := from_hit (hh z hz)
    obtain ⟨v,hv⟩ := representation hc (hb hz) j
    exact ⟨pack (u,v),⟨hu,hv⟩,ha⟩
  obtain ⟨A,ha,hm,hbig,hnear,hmatch⟩ := lift_rows h hij hb hu
  have hd := distance_pos s hij
  have hs := dvd_wheel hd ((distance_le s i j).trans h.span)
  have hw := (by decide : 2 ≤ 256).trans h.large
  have hd' := dvd_wheel (pow_pos hp.pos (2*r)) he
  have hsp := sparse_power hw hc hs hmatch hp hq hr hd' hm
  obtain ⟨hm0,hle,hn⟩ := base_mod h hij
  have hy : 0 < Y := lt_of_lt_of_le (by decide : 0 < 2) (hw.trans h.sieve)
  rw [ha]
  exact sparse_sieve h hC hC' hd hm0 (hle.trans (Nat.le_mul_of_pos_right _ hy))
    (b := 1) (fun p hv => hn p (mem_erase.mp hv).2) hbig hnear (by positivity) hsp

private theorem exclude_double {q d : ℕ} (hc : Class w c) (hp : q.Prime)
    (hq : 312 < q) (hw : q ≤ w) {v : Vec} (hm : matched w c d v) (ht : Twin q v) :
    strike q (unpack v).1 ∧ strike q (unpack v).2 := by
  refine Or.resolve_left ht ?_
  rintro ⟨_,hd⟩
  have hq' := dvd_wheel hp.pos hw
  have hmod := (hm.1.of_dvd hq').trans (hc.one q hp hq'
    (Nat.not_dvd_of_pos_of_lt (by decide) hq))
  have he : norm (unpack v).1 + 1 ≡ 2 [MOD q] := hmod.add_right 1
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q)
    (Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans he.symm (Nat.dvd_iff_mod_eq_zero.mp hd)))

theorem clash_bound {C : ℝ} (h : Scale s w N Y R) (hc : Class w c) (hij : i ≠ j)
    (hC : BoxEstimate C Y) (hC' : 0 < C) {q : ℕ} (hp : q.Prime) (hq : 312 < q)
    (hqY : q ≤ Y) {B : Finset (ℕ × ℕ)} (hb : B ⊆ rows s w c N)
    (hh : ∀ z ∈ B, clash s i j q z) :
    (B.card : ℝ) ≤ constant C*(64/(q : ℝ)^2)*normal s w N := by
  obtain ⟨A,ha,hm,hbig,hnear,hmatch⟩ := lift_rows h hij hb
    (fun z hz => pair_clash hc (hb hz) (hh z hz))
  have hd := distance_pos s hij
  have hs := dvd_wheel hd ((distance_le s i j).trans h.span)
  have hw := (by decide : 2 ≤ 256).trans h.large
  obtain ⟨hm0,hle,hn⟩ := base_mod h hij
  rw [ha]
  by_cases hqw : q ≤ w
  · have hsp := sparse_cross hw hc hs hmatch hp (by omega) (dvd_wheel hp.pos hqw)
      (fun v hv => exclude_double hc hp hq hqw (hmatch v hv) (hm v hv))
    have hy := hp.pos.trans_le hqY
    exact sparse_sieve h hC hC' hd hm0 (hle.trans (Nat.le_mul_of_pos_right _ hy))
      (b := q) (fun p hv => hn p (mem_erase.mp hv).2) hbig hnear (by positivity) hsp
  have hsp := sparse_extra hw hc hs hmatch hp (lt_of_not_ge hqw) hm
  apply sparse_sieve h hC hC' hd (Nat.mul_pos hm0 hp.pos) (Nat.mul_le_mul hle hqY)
    (b := q) _ hbig hnear (by positivity) hsp
  intro p hv hdiv
  obtain ⟨hne,hmem⟩ := mem_erase.mp hv
  have hp' := (mem_sieve.mp hmem).1
  exact hne ((Nat.prime_dvd_prime_iff_eq hp' hp).mp
    ((hp'.dvd_mul.mp hdiv).resolve_left (hn p hmem)))

end
end Hqq17.Align.Sift

end
