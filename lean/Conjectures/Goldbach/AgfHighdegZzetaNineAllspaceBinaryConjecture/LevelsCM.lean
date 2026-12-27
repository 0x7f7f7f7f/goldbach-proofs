import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TierCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TagsCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from ThreeLevels in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Numeric bounds for the positive test and the two moment estimates. -/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open CubicCount

variable {M : Test} {x τ a f : ℝ} {i d r n k : ℕ}

/-- Conditions common to the ordinary and the mixed moment. -/
structure Envelope (M : Test) (x : ℝ) : Prop where
  x0 : exp 20020 ≤ x
  exponent : M.J = 100*M.k
  level : 0 < M.v
  inverse : (M.v^2)⁻¹ ≤ x
  radius : x^120 ≤ M.R^2
  radiusUp : M.R^2 ≤ x^121

variable (h : Envelope M x)
include h

theorem Envelope.x1 : 1 ≤ x :=
  (one_le_exp (by norm_num : (0:ℝ) ≤ 20020)).trans h.x0

theorem Envelope.xpos : 0 < x := zero_lt_one.trans_le h.x1

theorem Envelope.rpos : 0 < M.R := by
  have ha := (one_le_pow₀ h.x1).trans h.radius
  rcases M.radius.eq_or_lt with hz|hs
  · rw [← hz] at ha
    norm_num at ha
  exact hs

theorem Envelope.k1 : (M.k:ℝ)+1 ≤ x^M.k := by
  rw [← exp_log h.xpos,← exp_nat_mul]
  apply (add_one_le_exp _).trans
  exact exp_le_exp.mpr (le_mul_of_one_le_right (by positivity)
    ((by norm_num : (1:ℝ) ≤ 20020).trans (le_log_iff_exp_le h.xpos |>.mpr h.x0)))

theorem Envelope.kk : (M.k:ℝ) ≤ x^M.k :=
  (le_add_of_nonneg_right zero_le_one).trans h.k1

theorem Envelope.lead :
    Cubic81.Small.lead M.k M.v ≤ ((M.k:ℝ)+1)*x^M.k := by
  rw [Cubic81.Small.lead,pow_mul,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.inverse _) (by positivity)

theorem Envelope.tail (hf : 0 ≤ f) (hu : f ≤ x^110) (hi : i ≤ M.k) :
    weight M.k M.J M.R M.v (i+1) * f^(i+M.J) ≤ ((M.k:ℝ)+1) / x^M.k := by
  have hx := h.xpos
  have hr := h.rpos
  have h₀ := h.x1
  have hq : f / M.R^2 ≤ (x^10)⁻¹ := by
    rw [div_le_iff₀ (by positivity : 0 < M.R^2),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x^10)).trans
      ((pow_add x 110 10).ge.trans h.radius)
  have h₁ : (M.R^2)^(M.k-i) ≤ (x^121)^M.k :=
    (pow_le_pow_left₀ (sq_nonneg M.R) h.radiusUp _).trans
      (pow_le_pow_right₀ (one_le_pow₀ h₀) (Nat.sub_le _ _))
  have h₂ : f^i ≤ (x^110)^M.k :=
    (pow_le_pow_left₀ hf hu _).trans (pow_le_pow_right₀ (one_le_pow₀ h₀) hi)
  calc
    _ = Cubic81.Small.lead M.k M.v * (M.R^2)^(M.k-i) * f^i * (f/M.R^2)^M.J := by
      rw [weight,tailWeight,pow_mul,pow_mul,pow_add,div_pow]
      ring
    _ ≤ (((M.k:ℝ)+1)*x^M.k) * (x^121)^M.k * (x^110)^M.k * ((x^10)⁻¹)^M.J := by
      have hv := h.level
      have hl := lead_nn M.k hv.le
      gcongr
      exact h.lead
    _ ≤ _ := by
      rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      simp only [mul_assoc,← pow_mul,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀
        (by rw [h.exponent]; omega)) (by positivity)

theorem Envelope.tails (hf : 0 ≤ f) (hu : f ≤ x^110) :
    (∑ i ∈ range M.k, weight M.k M.J M.R M.v (i+1) * f^(i+M.J)) ≤
      (M.k:ℝ) * ((M.k:ℝ)+1) / x^M.k := by
  apply (sum_le_sum (s:=range M.k) fun i hi => h.tail hf hu (mem_range.mp hi).le).trans
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_assoc]

theorem Envelope.mixed (hu : M.rate d a r ≤ x^110) :
    M.mixedCost d a r ≤ x^(115*M.k) := by
  have hf := M.rate_nn d a r
  have h₀ := h.x1
  have hx := h.xpos
  have hk := h.kk
  have hk₁ := h.k1
  have h₂ : 2 ≤ x^M.k := by linarith only [hk₁,show 1 ≤ (M.k:ℝ) by exact_mod_cast M.pos]
  have ht : (M.k:ℝ) * ((M.k:ℝ)+1) / x^M.k ≤ x^(112*M.k) := by
    apply (div_le_self (by positivity) (one_le_pow₀ h₀)).trans
    apply (mul_le_mul hk hk₁ (by positivity) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ h₀ (by omega)
  rw [Test.mixedCost,cost_split]
  apply (add_le_add (mul_le_mul h.lead (pow_le_pow_left₀ hf hu M.k) (by positivity)
    (by positivity)) ((h.tails hf hu).trans ht)).trans
  have ht' : (((M.k:ℝ)+1)*x^M.k) * (x^110)^M.k ≤ x^(112*M.k) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₁
      (by positivity : 0 ≤ x^M.k)) (by positivity : 0 ≤ (x^110)^M.k)).trans
    rw [← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ h₀ (by omega)
  apply (add_le_add ht' le_rfl).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ x^(112*M.k))).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ h₀ (by omega)


theorem Envelope.main (hw : Alphabet.weightMax (2*M.k) τ ≤ ((2*M.k:ℕ):ℝ)+2)
    (hd : Alphabet.decay (2*M.k) d a τ / M.v^2 ≤ x⁻¹) :
    Cubic81.Small.lead M.k M.v * M.main d a τ ≤ (((2*M.k:ℕ):ℝ)+2)^4 / x^M.k := by
  have hx := h.xpos
  have hv := h.level
  have hnn : 0 ≤ Alphabet.decay (2*M.k) d a τ := by unfold Alphabet.decay; positivity
  have h₁ : 0 ≤ Alphabet.weightMax (2*M.k) τ :=
    zero_le_one.trans (le_max_left _ _)
  have hk : (M.k:ℝ)+1 ≤ ((2*M.k:ℕ):ℝ)+2 := by push_cast; linarith
  calc
    _ = ((M.k:ℝ)+1) * (((2*M.k:ℕ):ℝ)+2)^2 * Alphabet.weightMax (2*M.k) τ *
          (Alphabet.decay (2*M.k) d a τ / M.v^2)^M.k := by
      rw [Cubic81.Small.lead,pow_mul,Test.main,div_pow]
      ring
    _ ≤ (((2*M.k:ℕ):ℝ)+2) * (((2*M.k:ℕ):ℝ)+2)^2 * (((2*M.k:ℕ):ℝ)+2) *
          (x⁻¹)^M.k := by gcongr
    _ = _ := by rw [inv_pow,← div_eq_mul_inv]; ring

theorem Envelope.trace (hw : Alphabet.weightMax (2*M.k) τ ≤ ((2*M.k:ℕ):ℝ)+2)
    (hd : Alphabet.decay (2*M.k) d a τ / M.v^2 ≤ x⁻¹)
    (hu : M.rate d a 1 ≤ x^110) :
    M.traceCost d a τ ≤ grain M.k * grain M.k := by
  have hx := h.xpos
  have hk : 1 ≤ (M.k:ℝ) := by exact_mod_cast M.pos
  have hi : ((2*M.k:ℕ):ℝ)+2 ≤ exp (4*M.k) := by
    apply le_trans _ (add_one_le_exp _)
    push_cast
    linarith
  have hq : ((2*M.k:ℕ):ℝ)+2 ≤ exp (8*M.k) :=
    hi.trans (exp_le_exp.mpr (by linarith))
  have ht : (M.k:ℝ)*((M.k:ℝ)+1) ≤ exp (8*M.k)*exp (8*M.k) :=
    mul_le_mul (by apply le_trans _ hq; push_cast; linarith)
      (by apply le_trans _ hq; push_cast; linarith) (by positivity) (by positivity)
  rw [Test.traceCost]
  apply (add_le_add (h.main hw hd) (h.tails (M.rate_nn _ _ _) hu)).trans
  rw [← add_div,div_le_iff₀ (by positivity)]
  apply (add_le_add (pow_le_pow_left₀ (by positivity) hi 4) ht).trans
  rw [← exp_nat_mul,← exp_add]
  have he : exp (4*M.k)^4 = exp (8*M.k + 8*M.k) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [exp_nat_mul,he,← two_mul]
  have hb : 2 ≤ exp (4*M.k) := by
    apply le_trans _ (add_one_le_exp _); linarith
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,grain,← exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h.x0 M.k)
    (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith

end
end NineCM.Low

end

section

/-! Explicit polynomial envelopes for the head and tail moments. -/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open CubicCount

variable {x α v τ c : ℝ} {d r k j m : ℕ} {M : Test}

/-- One common choice of scale for the six polynomials. -/
structure Uniform (x c v α τ : ℝ) (d : ℕ) : Prop where
  large : exp 20020 ≤ x
  radius : x^120 ≤ c^2
  radiusUp : c^2 ≤ x^121
  radiusPos : 0 < c
  level : 0 < v
  inverse : (v^2)⁻¹ ≤ x
  sparse : τ ≤ (x^19)⁻¹
  density : 64*α^2*d*203 ≤ x
  loss : (32*α*(1000*log x))^2*d*4 ≤ x*v^2

structure Instance (M : Test) (x c v : ℝ) (m : ℕ) : Prop where
  low : x^21 ≤ M.k
  high : (M.k:ℝ) ≤ x^86
  main : (M.k:ℝ) ≤ x^(36 + 2*m)
  order : M.J = 100*M.k
  radius : M.R = c
  level : M.v = v*x^m

variable (u : Uniform x c v α τ d)
include u

theorem Uniform.xlog : 20020 ≤ log x :=
  (le_log_iff_exp_le ((exp_pos _).trans_le u.large)).mpr u.large

theorem Uniform.x4 : 4 ≤ x := by linarith only [u.large,add_one_le_exp 20020]

theorem Uniform.x1 : 1 ≤ x := by linarith only [u.x4]

theorem Uniform.xpos : 0 < x := zero_lt_one.trans_le u.x1

theorem Uniform.atLevel (m : ℕ) : 0 < v*x^m :=
  mul_pos u.level (pow_pos u.xpos _)

theorem Uniform.env (i : Instance M x c v m) : Envelope M x := by
  have hx := u.xpos
  have hv := u.level
  refine ⟨u.large,i.order,i.level.symm ▸ u.atLevel m,?_,i.radius.symm ▸ u.radius,
    i.radius.symm ▸ u.radiusUp⟩
  rw [i.level,mul_pow,mul_inv_rev]
  apply le_trans _ u.inverse
  apply mul_le_of_le_one_left (by positivity)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ u.x1))

theorem Uniform.rate (i : Instance M x c v m) (hr : ((M.k*r:ℕ):ℝ) ≤ x^106) :
    M.rate d α r ≤ x^110 := by
  have hx := u.x1
  have hs : ((M.len*r:ℕ):ℝ)+1 ≤ 203*x^106 := by
    rw [Test.len,i.order]
    push_cast at *
    linarith only [hr,one_le_pow₀ (n:=106) hx]
  rw [Test.rate]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 64*α^2*d)).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right u.density (by positivity : 0 ≤ x^106)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hx (by decide)

theorem Uniform.edge (i : Instance M x c v m) :
    (WalkFamily.edgeFactor (2*M.k):ℝ) ≤ 1000*log x := by
  have hx := u.xpos
  have hq : (((2*M.k:ℕ):ℝ)+1) ≤ x^87 := by
    rw [pow_succ]
    push_cast
    have hh := one_le_pow₀ (n:=86) u.x1
    have h₄ := mul_le_mul_of_nonneg_left u.x4 (by positivity : 0 ≤ x^86)
    linarith only [i.high,h₄,hh]
  have hl := log_le_log (by positivity) hq
  rw [log_pow] at hl
  have hd : 0 ≤ log (((2*M.k:ℕ):ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (2*M.k)])
  have ht := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd)
  rw [WalkFamily.edgeFactor]
  push_cast at hl ht ⊢
  linarith only [ht,hl,u.xlog]

theorem Uniform.weightFine (i : Instance M x c v m) :
    Alphabet.weightMax (2*M.k) τ ≤ (((2*M.k:ℕ):ℝ)+2) / x^19 := by
  have hx := u.xpos
  rw [Alphabet.weightMax,div_eq_mul_inv]
  refine max_le ?_ (mul_le_mul_of_nonneg_left u.sparse (by positivity))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  apply (pow_le_pow_right₀ u.x1 (show 19 ≤ 21 by decide)).trans
  apply i.low.trans
  push_cast
  linarith

theorem Uniform.weight (i : Instance M x c v m) :
    Alphabet.weightMax (2*M.k) τ ≤ ((2*M.k:ℕ):ℝ)+2 :=
  (u.weightFine i).trans (div_le_self (by positivity) (one_le_pow₀ u.x1))

theorem Uniform.loss_bound (i : Instance M x c v m) :
    (32*α*WalkFamily.edgeFactor (2*M.k))^2*d*4 ≤ x*v^2 := by
  apply le_trans _ u.loss
  rw [mul_pow,mul_pow (32*α)]
  gcongr
  exact u.edge i

theorem Uniform.decay (i : Instance M x c v m) :
    Alphabet.decay (2*M.k) d α τ / M.v^2 ≤ x⁻¹ := by
  let n := ((2*M.k:ℕ):ℝ)+2
  let y := (32*α*WalkFamily.edgeFactor (2*M.k))^2*d
  let w := Alphabet.weightMax (2*M.k) τ
  have hw : 0 ≤ w := zero_le_one.trans (le_max_left _ _)
  have hy : 0 ≤ y := by unfold y; positivity
  have hv := u.level
  have hx := u.xpos
  have hn : 0 < n := by unfold n; positivity
  have hk : n ≤ 4*(M.k:ℝ) := by
    unfold n
    push_cast
    linarith only [show 1 ≤ (M.k:ℝ) by exact_mod_cast M.pos]
  have h₀ : y * n ≤ x*v^2 * x^(36+2*m) := by
    apply (mul_le_mul_of_nonneg_left hk hy).trans
    rw [← mul_assoc]
    exact mul_le_mul (u.loss_bound i) i.main (by positivity) (by positivity)
  change y * w^2 / n / M.v^2 ≤ _
  calc
    _ ≤ y * (n/x^19)^2 / n / M.v^2 := by gcongr; exact u.weightFine i
    _ = y * n / (x^19)^2 / M.v^2 := by field_simp
    _ ≤ x*v^2 * x^(36+2*m) / (x^19)^2 / M.v^2 := by gcongr
    _ = x⁻¹ := by
      rw [i.level,pow_add,pow_mul]
      field_simp
      ring

theorem Uniform.trace (i : Instance M x c v m) :
    M.traceCost d α τ ≤ grain M.k * grain M.k := by
  apply (u.env i).trace (u.weight i) (u.decay i)
  apply u.rate i
  rw [mul_one]
  exact i.high.trans (pow_le_pow_right₀ u.x1 (by decide))

theorem Uniform.mixed (i : Instance M x c v m) (hr : ((M.k*r:ℕ):ℝ) ≤ x^106) :
    M.mixedCost d α r ≤ x^(115*M.k) := (u.env i).mixed (u.rate i hr)


end
end NineCM.Low

end

section

/-!
Three levels suffice between the fixed spectral tolerance and the
cut-off at the cube of the iterated logarithm.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

def gainPow : Fin 3 → ℕ := ![12,32,62]
def levelPow : Fin 3 → ℕ := ![0,10,30]
def testPow (i : Fin 3) (tall : Bool) : ℕ := if tall then 24+gainPow i else 21
def reps (j : ℕ) (i : Fin 3) := j^(23+gainPow i)
def mainSize (j : ℕ) (i : Fin 3) := (j:ℝ)^(23+gainPow i)
def auxSize (j : ℕ) (i : Fin 3) := (j:ℝ)^(43+gainPow i)
def threshold (j : ℕ) (v : ℝ) (i : Fin 3) := v*(j:ℝ)^levelPow i

structure Plan (j : ℕ) (c v : ℝ) : Prop where
  large : 202 ≤ j
  radius : 0 < c
  level : 0 < v

variable {j d k : ℕ} {c v α τ : ℝ} (p : Plan j c v)

theorem Uniform.plan (u : Uniform (j:ℝ) c v α τ d) : Plan j c v := by
  refine ⟨?_,u.radiusPos,u.level⟩
  exact_mod_cast (by linarith only [u.large,add_one_le_exp 20020] : (202:ℝ) ≤ j)

theorem gain_bounds (i : Fin 3) :
    12 ≤ gainPow i ∧ gainPow i ≤ 62 ∧ 24+gainPow i ≤ 36+2*levelPow i := by
  fin_cases i <;> decide

theorem test_bounds (i : Fin 3) (b : Bool) :
    21 ≤ testPow i b ∧ testPow i b ≤ 86 ∧ testPow i b ≤ 36+2*levelPow i := by
  obtain ⟨hl,hu,h⟩ := gain_bounds i
  rw [testPow]
  split <;> omega

include p
theorem Plan.one : 1 ≤ j := le_trans (by decide) p.large

theorem Plan.oneR : 1 ≤ (j:ℝ) := by exact_mod_cast p.one

theorem Plan.positive : 0 < (j:ℝ) := zero_lt_one.trans_le p.oneR

theorem Plan.level_pos (i : Fin 3) : 0 < threshold j v i :=
  mul_pos p.level (pow_pos p.positive _)

def Plan.poly (i : Fin 3) (b : Bool) : Test :=
  ⟨j^testPow i b,100*j^testPow i b,c,threshold j v i,
    pow_pos p.one _,p.radius.le,(p.level_pos i).le⟩

theorem Plan.spec (i : Fin 3) (b : Bool) :
    Instance (p.poly i b) j c v (levelPow i) := by
  obtain ⟨hl,hu,hv⟩ := test_bounds i b
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩ <;>
    simp only [Plan.poly,Nat.cast_pow] <;> exact pow_le_pow_right₀ p.oneR (by assumption)

theorem Plan.klo (i : Fin 3) (b : Bool) : j^21 ≤ (p.poly i b).k :=
  Nat.pow_le_pow_right p.one (test_bounds i b).1

theorem Plan.khi (i : Fin 3) (b : Bool) : (p.poly i b).k ≤ j^86 :=
  Nat.pow_le_pow_right p.one (test_bounds i b).2.1

theorem Plan.tall (i : Fin 3) : (j:ℝ) * mainSize j i = ((p.poly i true).k:ℝ) := by
  simp only [mainSize,Plan.poly,testPow,ite_true,Nat.cast_pow]
  rw [← pow_succ',show 23 + gainPow i + 1 = 24 + gainPow i by omega]

theorem Plan.short (i : Fin 3) : (p.poly i false).k = j^21 := rfl

theorem Plan.pos_reps (i : Fin 3) : 1 ≤ reps j i :=
  one_le_pow₀ p.one

omit p in
theorem reps_cast (i : Fin 3) : (reps j i:ℝ) = mainSize j i :=
  Nat.cast_pow _ _

theorem Plan.repeat_le (i : Fin 3) :
    mainSize j i ≤ (j:ℝ)^21*reps j i := by
  rw [reps_cast]
  exact le_mul_of_one_le_left (by unfold mainSize; positivity) (one_le_pow₀ p.oneR)

omit p in
theorem repeat_eq (i : Fin 3) : (j:ℝ)*auxSize j i = (j:ℝ)^21*reps j i := by
  rw [reps_cast,auxSize,mainSize,← pow_succ',← pow_add,show 43+gainPow i+1 = 21+(23+gainPow i)
    by omega]

theorem Plan.repeat_hi (i : Fin 3) : j^21*reps j i ≤ j^106 := by
  rw [reps,← pow_add]
  exact Nat.pow_le_pow_right p.one (by have := gain_bounds i; omega)

theorem Plan.len (i : Fin 3) (b : Bool) : (p.poly i b).len = 202*(p.poly i b).k := by
  rw [Test.len,(p.spec i b).order]
  omega

theorem Plan.tiny {n : ℕ} (hn : n ≤ j^106) : 202*n ≤ j^110 := by
  apply (Nat.mul_le_mul p.large hn).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right p.one (by decide)

theorem Plan.len_bound (i : Fin 3) (b : Bool) : (p.poly i b).len ≤ j^110 :=
  (p.len i b).le.trans (p.tiny ((p.khi i b).trans (Nat.pow_le_pow_right p.one (by decide))))

theorem Plan.long_bound (i : Fin 3) : (p.poly i false).len*reps j i ≤ j^110 := by
  rw [p.len,mul_assoc,p.short]
  exact p.tiny (p.repeat_hi i)

theorem Plan.grain_bound (i : Fin 3) (b : Bool) :
    grain (p.poly i b).k ≤ exp (-((j:ℝ)^21)) := by
  apply exp_le_exp.mpr
  linarith only [(p.spec i b).low,Nat.cast_nonneg (α:=ℝ) (p.poly i b).k]

theorem Plan.trace (u : Uniform (j:ℝ) c v α τ d) (i : Fin 3) (b : Bool) :
    (p.poly i b).traceCost d α τ ≤ grain (p.poly i b).k * grain (p.poly i b).k :=
  u.trace (p.spec i b)

theorem Plan.mixed (u : Uniform (j:ℝ) c v α τ d) (i : Fin 3) :
    (p.poly i false).mixedCost d α (reps j i) ≤ (j:ℝ)^(115*(p.poly i false).k) :=
  u.mixed (p.spec i false) (by rw [p.short]; exact_mod_cast p.repeat_hi i)


end
end NineCM.Low

end

section

/-!
Six base tests use the same initial compression. The last three
selections preserve validity on every smaller set.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open CubicCount

variable {H U : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype U] [Nonempty U]
  {N : ℕ} [NeZero N] (X : Steps (Grid N) H U) {α c v : ℝ} {j h s m : ℕ} {t : ℝ}
  {z : Triple} {u : Cubic81.Triple} (p : Plan j c v)

def loss (j : ℕ) := exp (-((j:ℝ)^21))

def Six (α : ℝ) (B : Finset H) :=
  ∀ i b, MeanCap (X.test α (p.poly i b) B) (grain (p.poly i b).k)

theorem six_select {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] {ρ : ∀ i, Word.Residue (K i)}
    (X : Steps (Grid N) (∀ i, K i) U)
    (ha : 0 ≤ α) (hw : X.NoWrap (j^110)) (htag : ∀ x, X.tag (X.val x) = Word.tags ρ z X.val x)
    (hs : Word.Suitable X.val ρ z t h s (j^110) m u) (hb : 0 < reciprocalSum K)
    (hu : Uniform (j:ℝ) c v α (exp (-(reciprocalSum K))) (Fintype.card U)) :
    ∃ B ⊆ safe K, ((safe K \ B).card:ℝ) ≤ 6*loss j*Fintype.card (∀ i, K i) ∧ Six X p α B := by
  let M := fun i : Fin 3 × Bool => p.poly i.1 i.2
  let d := fun i => grain (M i).k
  obtain ⟨B,hB,hcard,h⟩ := select_tests X univ M d d ha hw htag hs hb
    (fun i _ => p.len_bound i.1 i.2) (fun i _ => grain_pos _)
    (fun i _ => p.trace hu i.1 i.2)
  refine ⟨B,hB,hcard.trans ?_,fun i b => h (i,b) (mem_univ _)⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (sum_le_sum (s:=univ) (fun i _ =>
    (show d i ≤ loss j from p.grain_bound i.1 i.2))).trans
  simp [sum_const,nsmul_eq_mul]

omit [AddCommGroup H] in
theorem three_select (A B : Finset H) (D : Fin 3 → Finset H → Prop)
    (hb : B ⊆ A) (h0 : ((A \ B).card:ℝ) ≤ 6*loss j*Fintype.card H)
    (h : ∀ i, ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ loss j*Fintype.card H ∧ ∀ C' ⊆ C, D i C') :
    ∃ C ⊆ B, ((A \ C).card:ℝ) ≤ 9*loss j*Fintype.card H ∧ ∀ i, D i C := by
  choose W hW hc hp using h
  let E := univ.biUnion (fun i => B \ W i)
  let C := B \ E
  have hcb : C ⊆ B := sdiff_subset
  have hsmall (i : Fin 3) : C ⊆ W i := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact of_not_not fun h' => h₂ (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨h₁,h'⟩⟩)
  refine ⟨C,hcb,?_,fun i => hp i _ (hsmall i)⟩
  have hE : (E.card:ℝ) ≤ 3 * (loss j*Fintype.card H) := by
    calc
      _ ≤ ∑ i, ((B \ W i).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ : Fin 3, (loss j*Fintype.card H) := sum_le_sum (fun i _ => hc i)
      _ = _ := by simp [nsmul_eq_mul]
  have hsd : B \ C ⊆ E := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact of_not_not fun h' => h₂ (mem_sdiff.mpr ⟨h₁,h'⟩)
  have h₁ := card_le_card hsd
  have h₂ := card_le_card hcb
  have h₃ := card_le_card hb
  have he : ((A \ C).card:ℝ) ≤ ((A \ B).card:ℝ) + E.card := by
    exact_mod_cast (show (A \ C).card ≤ (A \ B).card + E.card by
      rw [card_sdiff_of_subset (hcb.trans hb),card_sdiff_of_subset hb]
      rw [card_sdiff_of_subset hcb] at h₁
      omega)
  linarith only [he,h0,hE]


section

variable {P Q : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] [∀ p, Nontrivial (G p)]
  (q : ∀ p, Grid N →+ F p) (q' : ∀ p, Grid N →+ G p)
  {L a K D η : ℝ} {B : Finset H} {τ : AddChar H ℂ → Freq N}

theorem layer (i : Fin 3)
    (hf : Auxiliary F L a (mainSize j i) j) (hg : Auxiliary G L a (auxSize j i) j)
    (hk : exp (5*(j:ℝ)*mainSize j i) ≤ K) (hk' : exp (5*(j:ℝ)*auxSize j i) ≤ K)
    (hX : Frame X α K D a (p.poly i false)) (hτ : X.Compatible τ)
    (hw : X.NoWrap (j^110)) (hW : Cubic81.Word.Window t h X.val) (hg' : Cubic81.Word.scaleGood t h)
    (hb : Cubic81.Word.Budget (j^110) h s (Fintype.card U))
    (hr : Rare F q X (202*j^21) L) (hc : Clear G q' X (202*j^21))
    (hb' : 1 ≤ sieveB F) (hu : ∀ p, sieveW F p ≤ 2*exp (-((j:ℝ)^22)))
    (ht : log L ≤ 3*(j:ℝ)^20) (hj : 10020 + 115*log j ≤ (j:ℝ))
    (hU : Uniform (j:ℝ) c v α η (Fintype.card U))
    (h₀ : Six X p α B) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ loss j*Fintype.card H ∧
      ∀ C' ⊆ C, Pair F G q q' L a (mainSize j i) (auxSize j i) j C'
        (X.detect α B c (threshold j v i)) (X.test α (p.poly i false) B) := by
  have htv : (j:ℝ)*log L ≤ 3*((p.poly i false).k:ℝ) := by
    rw [p.short,Nat.cast_pow,pow_succ' (j:ℝ) 20,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hlo : (p.poly i false).len = 202*j^21 := by rw [p.len,p.short]
  have hJ : 0 < (p.poly i true).J := by
    rw [(p.spec i true).order]
    exact Nat.mul_pos (by decide) (p.poly i true).pos
  have hres := get_pair F G q q' X hf hg hk hk' hX hτ hw hW hg' hb (p.long_bound i)
    (hlo.symm ▸ hr) (hlo.symm ▸ hc) hb' hu (p.short i) htv hj (p.pos_reps i)
    (by rw [p.short,Nat.cast_pow]; exact p.repeat_le i)
    (by rw [p.short,Nat.cast_pow]; exact repeat_eq i)
    (p.tall i) rfl rfl hJ (p.mixed hU i) (h₀ i false) (h₀ i true)
  rw [p.short,Nat.cast_pow] at hres
  exact hres

end

end
end NineCM.Low

end
