import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Definite
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Theta
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Forest

-- Twists.Theta.Symbols
section

/-! A local sign on the nonzero nilpotent cone, in two coordinate systems. -/

namespace HqqPT.Theta
open HqqPT.Definite
open scoped Classical

noncomputable section

def cone (p : ℕ) (a b c : ZMod p) : ℤ :=
  if a^2+b*c = 0 ∧ (b ≠ 0 ∨ c ≠ 0) then
    if IsSquare (if b ≠ 0 then b else -c) then 1 else -1
  else 0

def posSign (p : ℕ) (x y z : ZMod p) : ℤ :=
  let a := (orientation p).1
  let b := (orientation p).2
  cone p (a*y+b*z) (x+b*y-a*z) (-x+b*y-a*z)

def oddWeight (u : ℕ) (L : Triple) : ℤ :=
  ∏ p ∈ u.primeFactors, posSign p L.1 L.2.1 L.2.2

end
end HqqPT.Theta

end

-- Twists.Theta.Transform
section

namespace HqqPT.Theta
open HqqPT.Definite
noncomputable section

def triFT (d : ℕ) [NeZero d] (W : Triple → ℤ) (m : Triple) : ℂ :=
  ∑ x : ZMod d, ∑ y : ZMod d, ∑ z : ZMod d,
    (W (x.val,y.val,z.val) : ℂ) *
    ZMod.stdAddChar (x * (m.1 : ZMod d) + y * (m.2.1 : ZMod d) + z * (m.2.2 : ZMod d))

end
end HqqPT.Theta

end

-- Twists.Positive.Gaussian
section

/-!
One dimensional Gaussian inversion for the definite theta comparison.
The starting identity is Complex.tsum_exp_neg_quadratic. Using it at the
dual scale avoids taking a complex power of an inverse. The substitution
n ↦ -n on the translated side gives the positive additive character used
in Theta.triFT. The two scales below satisfy d² α β = 1.
-/

namespace HqqPT.Positive
open UpperHalfPlane ModularGroup Theta
open Real (pi)
noncomputable section

variable {d : ℕ} [NeZero d] {α β : ℝ}

def gauss (α : ℝ) (z : ℍ) (n : ℤ) : ℂ :=
  Complex.exp (pi * Complex.I * (n:ℂ)^2 * ((α:ℂ)*z))

def liftZ (r : ZMod d) (n : ℤ) : ℤ := (d:ℤ)*n + r.val

def wave (r : ZMod d) (n : ℤ) : ℂ :=
  ZMod.stdAddChar (r * (n : ZMod d))

theorem liftZ_cast (r : ZMod d) (n : ℤ) : (liftZ r n : ZMod d) = r := by
  simp [liftZ]

theorem liftZ_inj (r : ZMod d) : Function.Injective (liftZ r) := by
  intro m n h
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne d
  exact mul_left_cancel₀ hd (add_right_cancel h)

theorem wave_eq (r : ZMod d) (n : ℤ) :
    wave r n = Complex.exp (2*pi*Complex.I*n*((r.val:ℂ)/d)) := by
  unfold wave
  have h : r * (n : ZMod d) = ((↑r.val * n : ℤ) : ZMod d) := by simp
  rw [h,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem sum_gauss (ha : 0 < α) (z : ℍ) : Summable (gauss α z) := by
  have h : 0 < ((α:ℂ)*z).im := by simpa using mul_pos ha z.im_pos
  apply ((summable_jacobiTheta₂_term_iff 0 _).mpr h).congr
  intro n
  simp [jacobiTheta₂_term,gauss]

theorem sum_wave (ha : 0 < α) (z : ℍ) (r : ZMod d) :
    Summable fun n : ℤ => wave r n * gauss α z n := by
  have h : 0 < ((α:ℂ)*z).im := by simpa using mul_pos ha z.im_pos
  apply ((summable_jacobiTheta₂_term_iff ((r.val:ℂ)/d) _).mpr h).congr
  intro n
  rw [wave_eq,gauss,← Complex.exp_add,jacobiTheta₂_term]

theorem norm_gauss (α : ℝ) (z : ℍ) (n : ℤ) :
    ‖gauss α z n‖ = Real.exp (-(pi*α*(n:ℝ)^2)*z.im) := by
  rw [gauss,Complex.norm_exp]
  congr 1
  simp [sq,Complex.mul_re,Complex.mul_im]
  ring

def scaleRoot (β : ℝ) := (β:ℂ)^(1/2:ℂ)

theorem root_ne (z : ℍ) : rootFactor z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) z.ne_zero))

private theorem dual_exponent (hβ : 0 < β) (hd : (d:ℝ)^2*α*β = 1)
    (z : ℍ) (r : ZMod d) (n : ℤ) :
    -(pi:ℂ) / ((β:ℂ)*(-Complex.I*z)) *
        ((↑(-n):ℂ)+Complex.I*(Complex.I*((r.val:ℂ)/d)))^2 =
      pi * Complex.I * (liftZ r n:ℂ)^2 * ((α:ℂ)*(↑(S • z) : ℂ)) := by
  have he : (d:ℂ)^2 * α * β = 1 := by exact_mod_cast hd
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hb : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have ha : (α:ℂ) = 1 / ((d:ℂ)^2 * β) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_left_comm,← mul_assoc,he]
  have hz := z.ne_zero
  have hI := Complex.I_ne_zero
  have hS : (↑(S • z):ℂ) = (-(z:ℂ))⁻¹ := by rw [modular_S_smul]
  rw [hS,ha,liftZ,Int.cast_neg,← mul_assoc Complex.I,Complex.I_mul_I]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem gauss_progression (hβ : 0 < β) (hd : (d:ℝ)^2*α*β = 1)
    (z : ℍ) (r : ZMod d) :
    (∑' n : ℤ, gauss α (S • z) (liftZ r n)) =
      (scaleRoot β * rootFactor z) * ∑' n : ℤ, wave r n * gauss β z n := by
  let a : ℂ := (β:ℂ)*(-Complex.I*z)
  let b : ℂ := Complex.I*((r.val:ℂ)/d)
  have ha : 0 < a.re := by simpa [a] using mul_pos hβ z.im_pos
  have hn : a ≠ 0 := by intro he; rw [he,Complex.zero_re] at ha; exact ha.false
  have hs := Complex.tsum_exp_neg_quadratic ha b
  have hleft (n : ℤ) :
      Complex.exp (-(pi:ℂ)*a*(n:ℂ)^2+2*pi*b*n) = wave r n * gauss β z n := by
    rw [wave_eq,gauss,← Complex.exp_add]
    congr 1
    unfold a b
    ring
  have hright :
      (∑' n : ℤ, Complex.exp (-(pi:ℂ)/a*((n:ℂ)+Complex.I*b)^2)) =
      ∑' n : ℤ, gauss α (S • z) (liftZ r n) := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => Complex.exp (-(pi:ℂ)/a*((n:ℂ)+Complex.I*b)^2))]
    exact tsum_congr fun n => congrArg Complex.exp (dual_exponent hβ hd z r n)
  simp_rw [hleft,hright] at hs
  have hh : scaleRoot β * rootFactor z = a^(1/2:ℂ) := by
    symm
    apply Complex.mul_cpow
    rw [Complex.arg_ofReal_of_nonneg hβ.le,zero_add]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have hn' : a^(1/2:ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn)
  rw [hs,hh,one_div (a^(1/2:ℂ)),← mul_assoc,mul_inv_cancel₀ hn',one_mul]

end
end HqqPT.Positive

/-!
Gaussian inversion on the three coordinates of a periodic weight.
First sum on each residue class, then sum the finitely many transforms.
The complex weight version also applies after the second cusp translation.
-/
namespace HqqPT.Positive
open UpperHalfPlane ModularGroup Theta Definite Finset
open scoped Classical
noncomputable section

variable {d : ℕ} [NeZero d] {α β : ℝ}

abbrev Cell (d : ℕ) := ZMod d × ZMod d × ZMod d

def red (d : ℕ) (L : Triple) : Cell d := (L.1,L.2.1,L.2.2)
def rep (r : Cell d) : Triple := (r.1.val,r.2.1.val,r.2.2.val)

theorem red_rep (r : Cell d) : red d (rep r) = r := by simp [red,rep]

def Period (d : ℕ) [NeZero d] {R : Type} (W : Triple → R) : Prop :=
  ∀ L, W (rep (red d L)) = W L

def kernel (α : ℝ) (z : ℍ) (L : Triple) : ℂ :=
  gauss α z L.1 * (gauss α z L.2.1 * gauss α z L.2.2)

def lattice (α : ℝ) (W : Triple → ℂ) (z : ℍ) : ℂ :=
  ∑' L, W L * kernel α z L

def character (r : Cell d) (m : Triple) : ℂ :=
  wave r.1 m.1 * (wave r.2.1 m.2.1 * wave r.2.2 m.2.2)

def fourier (d : ℕ) [NeZero d] (W : Triple → ℂ) (m : Triple) : ℂ :=
  ∑ r : Cell d, W (rep r) * character r m

theorem fourier_int (W : Triple → ℤ) (m : Triple) :
    fourier d (fun L => (W L : ℂ)) m = triFT d W m := by
  unfold fourier triFT
  simp only [Cell,Fintype.sum_prod_type,rep,character,wave,AddChar.map_add_eq_mul,mul_assoc]

theorem fourier_period (W : Triple → ℂ) : Period d (fourier d W) := by
  intro L
  simp [fourier,character,wave,rep,red]

theorem pair_sum {ι κ : Type} {a : ι → ℂ} {b : κ → ℂ} {x y : ℂ}
    (ha : HasSum a x) (hb : HasSum b y) :
    HasSum (fun u : ι × κ => a u.1 * b u.2) (x*y) :=
  ha.mul hb (summable_mul_of_summable_norm ha.summable.norm hb.summable.norm)

theorem sum_kernel (ha : 0 < α) (z : ℍ) : Summable (kernel α z) := by
  have h := (sum_gauss ha z).hasSum
  exact (pair_sum h (pair_sum h h)).summable

private def sector (α : ℝ) (z : ℍ) (r : ZMod d) (n : ℤ) : ℂ :=
  if (n : ZMod d) = r then gauss α z n else 0

private def component (β : ℝ) (z : ℍ) (r : ZMod d) : ℂ :=
  ∑' n, wave r n * gauss β z n

private theorem sector_sum (ha : 0 < α) (hb : 0 < β) (hd : (d:ℝ)^2*α*β = 1)
    (z : ℍ) (r : ZMod d) :
    HasSum (sector α (S • z) r) ((scaleRoot β * rootFactor z) * component β z r) := by
  have hn (n : ℤ) (h : n ∉ Set.range (liftZ r)) : sector α (S • z) r n = 0 := by
    have hne : (n : ZMod d) ≠ r := by
      intro he
      have hdiv : (d:ℤ) ∣ n-(r.val:ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [he]
      obtain ⟨k,hk⟩ := hdiv
      exact h ⟨k,(sub_eq_iff_eq_add.mp hk).symm⟩
    exact ite_eq_right hne
  apply ((liftZ_inj r).hasSum_iff hn).mp
  have hs := (sum_gauss ha (S • z)).comp_injective (liftZ_inj r)
  rw [component,← gauss_progression hb hd]
  simpa only [Function.comp_def,sector,liftZ_cast,ite_true] using hs.hasSum

private def productTerm (β : ℝ) (z : ℍ) (r : Cell d) :=
  component β z r.1 * (component β z r.2.1 * component β z r.2.2)

private theorem primal_cell (ha : 0 < α) (hb : 0 < β) (hd : (d:ℝ)^2*α*β = 1)
    (z : ℍ) (r : Cell d) :
    HasSum (fun L : Triple => if red d L = r then kernel α (S • z) L else 0)
      ((scaleRoot β * rootFactor z)^3 * productTerm β z r) := by
  have h := sector_sum ha hb hd z
  have hs := pair_sum (h r.1) (pair_sum (h r.2.1) (h r.2.2))
  rcases r with ⟨x,y,w⟩
  unfold productTerm
  convert hs using 1
  · funext L
    simp only [red,kernel,sector,Prod.mk.injEq]
    by_cases hx : (L.1 : ZMod d) = x <;>
      by_cases hy : (L.2.1 : ZMod d) = y <;>
      by_cases hz : (L.2.2 : ZMod d) = w <;> simp [hx,hy,hz]
  · ring

private theorem dual_cell (hb : 0 < β) (z : ℍ) (r : Cell d) :
    HasSum (fun L : Triple => character r L * kernel β z L) (productTerm β z r) := by
  have h := fun r : ZMod d => (sum_wave hb z r).hasSum
  refine (pair_sum (h r.1) (pair_sum (h r.2.1) (h r.2.2))).congr_fun ?_
  intro L
  unfold character kernel
  ring

theorem lattice_sum (ha : 0 < α) {W : Triple → ℂ} (hW : Period d W) (z : ℍ) :
    Summable (fun L => W L * kernel α z L) := by
  let C := ∑ r : Cell d, ‖W (rep r)‖
  apply Summable.of_norm_bounded ((sum_kernel ha z).norm.mul_left C)
  intro L
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← hW L]
  exact single_le_sum (f := fun r : Cell d => ‖W (rep r)‖) (fun _ _ => norm_nonneg _)
    (mem_univ _)

theorem lattice_reflect (ha : 0 < α) (hb : 0 < β) (hd : (d:ℝ)^2*α*β = 1)
    {W : Triple → ℂ} (hW : Period d W) (z : ℍ) :
    reflect (lattice α W) z = scaleRoot β ^ 3 * lattice β (fourier d W) z := by
  let A := ∑ r : Cell d, W (rep r) * productTerm β z r
  have hp : HasSum (fun L => W L * kernel α (S • z) L)
      ((scaleRoot β * rootFactor z)^3 * A) := by
    unfold A
    rw [mul_sum]
    have h (r : Cell d) : HasSum (fun L =>
        W (rep r) * (if red d L = r then kernel α (S • z) L else 0))
        ((scaleRoot β * rootFactor z)^3 * (W (rep r) * productTerm β z r)) := by
      rw [mul_left_comm]
      exact (primal_cell ha hb hd z r).mul_left _
    refine (hasSum_sum (s := univ) fun r _ => h r).congr_fun ?_
    intro L
    simp [mul_ite,hW L]
  have hq : HasSum (fun L => fourier d W L * kernel β z L) A := by
    refine (hasSum_sum (s := univ) fun r _ => (dual_cell hb z r).mul_left (W (rep r))).congr_fun ?_
    intro L
    simp only [fourier,sum_mul,mul_assoc]
  rw [reflect,lattice,lattice,hp.tsum_eq,hq.tsum_eq,mul_pow]
  field_simp [root_ne z]

end
end HqqPT.Positive

/-!
The translate by two on the dual side introduces a quadratic phase whose
period is still d since d is even. A second application of Gaussian
inversion gives boundedness at the last cusp with the same majorant argument.
-/
namespace HqqPT.Positive
open UpperHalfPlane ModularGroup Definite Theta
open Real (pi)
noncomputable section

variable {d : ℕ} [NeZero d] {α : ℝ} {W : Triple → ℂ}

def firstScale (d : ℕ) : ℝ := 2/(d:ℝ)
def otherScale (d : ℕ) : ℝ := 1/(2*(d:ℝ))

theorem firstScale_pos (d : ℕ) [NeZero d] : 0 < firstScale d := by
  unfold firstScale
  exact div_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos d))

theorem otherScale_pos (d : ℕ) [NeZero d] : 0 < otherScale d := by
  unfold otherScale
  exact div_pos one_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos d)))

theorem scales (d : ℕ) [NeZero d] : (d:ℝ)^2*firstScale d*otherScale d = 1 := by
  unfold firstScale otherScale
  field_simp [NeZero.ne (d:ℝ)]

theorem kernel_eq (α : ℝ) (z : ℍ) (L : Triple) :
    kernel α z L = Complex.exp (pi*Complex.I*(lengthSq L:ℂ)*(α*z)) := by
  unfold kernel gauss lengthSq
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem kernel_bound (ha : 0 < α) (z : ℍ) (hz : 1 ≤ z.im) (L : Triple) :
    ‖kernel α z L‖ ≤ ‖kernel α UpperHalfPlane.I L‖ := by
  have h (n : ℤ) : ‖gauss α z n‖ ≤ ‖gauss α UpperHalfPlane.I n‖ := by
    rw [norm_gauss,norm_gauss,UpperHalfPlane.I_im]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr (by positivity)))
  unfold kernel
  simp only [norm_mul]
  exact mul_le_mul (h _) (mul_le_mul (h _) (h _) (norm_nonneg _) (norm_nonneg _))
    (by positivity) (norm_nonneg _)

theorem lattice_strip (ha : 0 < α) (hw : Period d W) : boundedStrip (lattice α W) := by
  refine ⟨∑' L, ‖W L * kernel α UpperHalfPlane.I L‖,1,?_⟩
  intro z hz _
  have h := (lattice_sum ha hw z).norm
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_
    (lattice_sum ha hw UpperHalfPlane.I).norm)
  intro L
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (kernel_bound ha z hz L) (norm_nonneg _)

def phase (d : ℕ) (t : ℝ) (L : Triple) : ℂ :=
  Complex.exp (pi*Complex.I*(lengthSq L:ℂ)*(otherScale d*t))

theorem shift_lattice (d : ℕ) (W : Triple → ℂ) (t : ℝ) (z : ℍ) :
    lattice (otherScale d) W (t +ᵥ z) =
      lattice (otherScale d) (fun m => W m * phase d t m) z := by
  apply tsum_congr
  intro m
  change W m * kernel (otherScale d) (t +ᵥ z) m =
    W m * phase d t m * kernel (otherScale d) z m
  rw [mul_assoc,phase,kernel_eq,kernel_eq,← Complex.exp_add,coe_vadd]
  congr 2
  ring

private theorem square_change (hd : Even d) (x : ℤ) :
    2*(d:ℤ) ∣ (((x : ZMod d).val:ℤ)^2-x^2) := by
  let y : ℤ := (x : ZMod d).val
  have h : (d:ℤ) ∣ y-x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [y]
  obtain ⟨k,hk⟩ := h
  have ht : (2:ℤ) ∣ y+x := by
    obtain ⟨l,hl⟩ := hd
    refine ⟨(l:ℤ)*k+x,?_⟩
    rw [hl,Nat.cast_add] at hk
    linear_combination hk
  change 2*(d:ℤ) ∣ y^2-x^2
  rw [show y^2-x^2 = (y+x)*(y-x) by ring]
  exact mul_dvd_mul ht ⟨k,hk⟩

theorem phase_period (hd : Even d) : Period d (phase d 2) := by
  intro L
  have hdv : 2*(d:ℤ) ∣ lengthSq (rep (red d L)) - lengthSq L := by
    simp only [lengthSq,rep,red,add_sub_add_comm]
    exact dvd_add (dvd_add (square_change hd _) (square_change hd _)) (square_change hd _)
  obtain ⟨k,hk⟩ := hdv
  have he : (lengthSq (rep (red d L)):ℂ) = (lengthSq L:ℂ)+2*d*k := by
    exact_mod_cast (show lengthSq (rep (red d L)) = lengthSq L + 2*d*k by omega)
  unfold phase otherScale
  rw [he]
  push_cast
  have hd0 : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h (x : ℂ) :
      pi*Complex.I*(x+2*(d:ℂ)*k)*(1/(2*(d:ℂ))*2) =
        pi*Complex.I*x*(1/(2*(d:ℂ))*2) + k*(2*pi*Complex.I) := by
    field_simp
  rw [h,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem dual_bound (hw : Period d W) :
    boundedStrip (reflect (lattice (firstScale d) W)) := by
  let c := scaleRoot (otherScale d)^3
  obtain ⟨C,R,h⟩ := lattice_strip (otherScale_pos d) (fourier_period (d := d) W)
  refine ⟨‖c‖*C,R,fun z hz h₁ => ?_⟩
  rw [lattice_reflect (firstScale_pos d) (otherScale_pos d) (scales d) hw,norm_mul]
  exact mul_le_mul_of_nonneg_left (h z hz h₁) (norm_nonneg _)

theorem last_bound (hd : Even d) (hw : Period d W) :
    boundedStrip (lastCusp (lattice (firstScale d) W)) := by
  let V := fun L => fourier d W L * phase d 2 L
  have hv : Period d V := by
    intro L
    unfold V
    rw [fourier_period W L,phase_period hd L]
  have hs : (d:ℝ)^2*otherScale d*firstScale d = 1 := by rw [mul_right_comm,scales]
  let c := scaleRoot (otherScale d)^3 * scaleRoot (firstScale d)^3
  obtain ⟨C,R,h⟩ := lattice_strip (firstScale_pos d) (fourier_period (d := d) V)
  refine ⟨‖c‖*C,R,fun z hz h₁ => ?_⟩
  have he : lastCusp (lattice (firstScale d) W) z =
      c * lattice (firstScale d) (fourier d V) z := by
    change reflect (lattice (firstScale d) W) ((2:ℝ) +ᵥ S • z) / rootFactor z ^ 3 = _
    rw [lattice_reflect (firstScale_pos d) (otherScale_pos d) (scales d) hw,
      shift_lattice,mul_div_assoc]
    change _ * reflect (lattice (otherScale d) V) z = _
    rw [lattice_reflect (otherScale_pos d) (firstScale_pos d) hs hv]
    exact (mul_assoc _ _ _).symm
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_left (h z hz h₁) (norm_nonneg _)

end
end HqqPT.Positive

end

-- Twists.Positive.Weights
section

/-!
The six elementary factors at 2 in RankTheory/Analytic.md.
For a = 1 the retained even sector is determined by (2/u).
For a = 3 the two last characters include the factor (2/x).
-/
namespace HqqPT.Positive
open HqqPT.Definite Theta Finset
noncomputable section

def negSign (u : ℕ) : ℤ := if u % 4 = 3 then -1 else 1
def rotSign (u : ℕ) : ℤ := if u % 8 = 3 ∨ u % 8 = 5 then -1 else 1
def sectorTag (u : ℕ) : ℤ := if rotSign u = 1 then 0 else 2

def xWeight (u : ℕ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then 0 else if x % 4 = 1 then 1 else negSign u

def twoChar (x : ℤ) : ℤ := if x % 8 = 3 ∨ x % 8 = 5 then -1 else 1
def paritySign (x : ℤ) : ℤ := if x % 8 < 4 then 1 else -1

def yWeight (a u : ℕ) (x : ℤ) : ℤ :=
  if a = 3 then xWeight u x * twoChar x
  else if x % 4 = sectorTag u then paritySign x else 0

def twoWeight (a u : ℕ) (L : Triple) :=
  xWeight u L.1 * yWeight a u L.2.1 * yWeight a u L.2.2

def weight (a u : ℕ) (L : Triple) := twoWeight a u L * oddWeight u L

theorem negSign_sq (u : ℕ) : negSign u * negSign u = 1 := by
  unfold negSign
  split <;> norm_num

theorem rotSign_sq (u : ℕ) : rotSign u * rotSign u = 1 := by
  unfold rotSign
  split <;> norm_num

theorem tag_values (u : ℕ) : sectorTag u = 0 ∨ sectorTag u = 2 := by
  unfold sectorTag
  split <;> simp

theorem odd_mod8 {u : ℕ} (ho : Odd u) :
    u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by
  have := Nat.odd_iff.mp ho
  omega

theorem negSign_mul {u v : ℕ} (hu : Odd u) (hv : Odd v) :
    negSign (u*v) = negSign u * negSign v := by
  have h₁ : u % 4 = 1 ∨ u % 4 = 3 := by have := Nat.odd_iff.mp hu; omega
  have h₂ : v % 4 = 1 ∨ v % 4 = 3 := by have := Nat.odd_iff.mp hv; omega
  unfold negSign
  rw [Nat.mul_mod]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> norm_num [h₁,h₂]

theorem rotSign_mul {u v : ℕ} (hu : Odd u) (hv : Odd v) :
    rotSign (u*v) = rotSign u * rotSign v := by
  unfold rotSign
  rw [Nat.mul_mod]
  rcases odd_mod8 hu with h | h | h | h <;> rcases odd_mod8 hv with k | k | k | k <;>
    norm_num [h,k]

theorem xWeight_congr (u : ℕ) {x y : ℤ} (h : x ≡ y [ZMOD 4]) :
    xWeight u x = xWeight u y := by
  unfold Int.ModEq at h
  unfold xWeight
  rw [h,show x % 2 = y % 2 by omega]

theorem yWeight_congr (a u : ℕ) {x y : ℤ} (h : x ≡ y [ZMOD 8]) :
    yWeight a u x = yWeight a u y := by
  have hh := h.of_dvd (by decide : (4:ℤ) ∣ 8)
  unfold yWeight twoChar paritySign
  rw [xWeight_congr u hh,show x % 4 = y % 4 from hh,show x % 8 = y % 8 from h]

theorem twoWeight_congr (a u : ℕ) (x y : Triple)
    (h : x.1 ≡ y.1 [ZMOD 8]) (k : x.2.1 ≡ y.2.1 [ZMOD 8])
    (l : x.2.2 ≡ y.2.2 [ZMOD 8]) :
    twoWeight a u x = twoWeight a u y := by
  unfold twoWeight
  rw [xWeight_congr u (h.of_dvd (by decide)),yWeight_congr a u k,yWeight_congr a u l]

theorem xWeight_neg (u : ℕ) (x : ℤ) :
    xWeight u (-x) = negSign u * xWeight u x := by
  unfold xWeight
  split_ifs <;> first | omega | simp [negSign_sq]

theorem xWeight_shift {u : ℕ} (ho : Odd u) (x : ℤ) :
    xWeight u (x + 2*u) = negSign u * xWeight u x := by
  have := Nat.odd_iff.mp ho
  unfold xWeight
  split_ifs <;> first | omega | simp [negSign_sq]

private theorem twoChar_neg (x : ℤ) : twoChar (-x) = twoChar x := by
  unfold twoChar
  split_ifs <;> omega

theorem yWeight_neg_three (u : ℕ) (x : ℤ) :
    yWeight 3 u (-x) = negSign u * yWeight 3 u x := by
  simp [yWeight,twoChar_neg,xWeight_neg,mul_assoc]

theorem yWeight_neg_one (u : ℕ) (x : ℤ) :
    yWeight 1 u (-x) = rotSign u * yWeight 1 u x := by
  simp only [yWeight,show ¬ (1:ℕ) = 3 by decide,ite_false,sectorTag,paritySign]
  unfold rotSign
  split_ifs <;> norm_num <;> omega

theorem yWeight_shift {u : ℕ} (a : ℕ) (ho : Odd u) (x : ℤ) :
    yWeight a u (x + 4*u) = -yWeight a u x := by
  have hu := Nat.odd_iff.mp ho
  have h : x+4*u ≡ x [ZMOD 4] := by unfold Int.ModEq; omega
  unfold yWeight
  rw [xWeight_congr u h,show (x+4*(u:ℤ)) % 4 = x % 4 from h]
  by_cases ha : a = 3
  · rw [ite_eq_left ha,ite_eq_left ha]
    by_cases he : x % 2 = 0
    · simp [xWeight,he]
    have he' : twoChar (x + 4*u) = -twoChar x := by
      unfold twoChar
      split_ifs <;> omega
    rw [he',mul_neg]
  · rw [ite_eq_right ha,ite_eq_right ha]
    unfold paritySign
    split_ifs <;> omega

theorem weighted_coordinates {a u : ℕ} {L : Triple} (h : twoWeight a u L ≠ 0) :
    L.1 % 2 = 1 ∧
    (if a = 3 then L.2.1 % 2 = 1 ∧ L.2.2 % 2 = 1
     else L.2.1 % 4 = sectorTag u ∧ L.2.2 % 4 = sectorTag u) := by
  have hx (x : ℤ) (h : xWeight u x ≠ 0) : x % 2 = 1 := by
    by_contra! he
    exact h (by simp [xWeight,show x % 2 = 0 by omega])
  have hy (x : ℤ) (h : yWeight a u x ≠ 0) :
      if a = 3 then x % 2 = 1 else x % 4 = sectorTag u := by
    unfold yWeight at h
    split
    next ha =>
      rw [ite_eq_left ha] at h
      exact hx x (left_ne_zero_of_mul h)
    next ha =>
      rw [ite_eq_right ha] at h
      exact of_not_not (fun he => h (ite_eq_right he))
  have h₁ := left_ne_zero_of_mul h
  have h₂ := hy L.2.1 (right_ne_zero_of_mul h₁)
  have h₃ := hy L.2.2 (right_ne_zero_of_mul h)
  refine ⟨hx _ (left_ne_zero_of_mul h₁),?_⟩
  split <;> rename_i ha <;> simpa [ha] using And.intro h₂ h₃

end
end HqqPT.Positive

end

-- Twists.Theta.Spin
section

/-! A trace-zero matrix is written (a,b,c) for the rows (a,b) and
(c,-a). Conjugacy by the special linear group preserves its sign;
the full linear group acts through the sign of its determinant. -/

namespace HqqPT.Theta

open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]

private def entryOf (b c : ZMod p) := if b ≠ 0 then b else -c

theorem cone_char (a b c : ZMod p) :
    cone p a b c = if a^2+b*c = 0 then quadraticChar (ZMod p) (entryOf b c) else 0 := by
  by_cases h : a^2+b*c = 0
  · by_cases hz : b ≠ 0 ∨ c ≠ 0
    · have hn : entryOf b c ≠ 0 := by
        unfold entryOf
        split
        · assumption
        · exact neg_ne_zero.mpr (hz.resolve_left (by assumption))
      rw [cone, ite_eq_left (And.intro h hz), ite_eq_left h]
      by_cases hs : IsSquare (if b ≠ 0 then b else -c)
      · rw [ite_eq_left hs]
        exact ((quadraticChar_one_iff_isSquare hn).mpr hs).symm
      rw [ite_eq_right hs]
      exact (quadraticChar_neg_one_iff_not_isSquare.mpr hs).symm
    push Not at hz
    simp [hz.1,hz.2,cone,entryOf]
  simp [cone,h]

theorem cone_scale (a b c d : ZMod p) (hd : d ≠ 0) :
    cone p (d*a) (d*b) (d*c) = quadraticChar (ZMod p) d * cone p a b c := by
  have h : entryOf (d*b) (d*c) = d * entryOf b c := by
    by_cases hb : b = 0 <;> simp [entryOf, hb, hd]
  rw [cone_char, cone_char a, h, map_mul, show (d*a)^2+d*b*(d*c)=d^2*(a^2+b*c) by ring]
  simp [mul_ite,hd]

abbrev Axis (p : ℕ) := ZMod p × ZMod p × ZMod p

def act (r s t u : ZMod p) (X : Axis p) : Axis p :=
  let a := X.1
  let b := X.2.1
  let c := X.2.2
  ((r*u+s*t)*a+s*u*c-r*t*b, r^2*b-2*r*s*a-s^2*c, 2*t*u*a+u^2*c-t^2*b)

def form (X : Axis p) := X.1^2 + X.2.1 * X.2.2
def value (X : Axis p) := cone p X.1 X.2.1 X.2.2

theorem form_act (r s t u : ZMod p) (X : Axis p) :
    form (act r s t u X) = (r*u-s*t)^2 * form X := by
  simp only [form,act]
  ring

theorem reverse_act (r s t u : ZMod p) (X : Axis p) :
    act u (-s) (-t) r (act r s t u X) = (r*u-s*t)^2 • X := by
  ext <;> simp only [act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

private theorem entry_zero {X : Axis p} (hq : form X = 0) :
    entryOf X.2.1 X.2.2 = 0 ↔ X = 0 := by
  obtain ⟨a,b,c⟩ := X
  simp only [form] at hq
  constructor
  · intro he
    have hb : b = 0 := by
      by_contra h
      exact h ((show entryOf b c = b from ite_eq_left h).symm.trans he)
    have hc : c = 0 := by simpa [entryOf,hb] using he
    have ha : a = 0 := by simpa [hb] using hq
    simp [ha,hb,hc]
  · intro h
    have hb : b = 0 := congrArg (fun Y : Axis p => Y.2.1) h
    have hc : c = 0 := congrArg (fun Y : Axis p => Y.2.2) h
    simp [hb,hc,entryOf]

private theorem entry_square {X : Axis p} (hx : form X = 0) (r s t u : ZMod p) :
    IsSquare (entryOf (act r s t u X).2.1 (act r s t u X).2.2 *
      entryOf X.2.1 X.2.2) := by
  obtain ⟨a,b,c⟩ := X
  change IsSquare (entryOf (r^2*b-2*r*s*a-s^2*c) (2*t*u*a+u^2*c-t^2*b) * entryOf b c)
  unfold entryOf
  change a^2+b*c=0 at hx
  by_cases h : r^2*b-2*r*s*a-s^2*c ≠ 0
  · rw [ite_eq_left h]
    by_cases hb : b ≠ 0
    · rw [ite_eq_left hb]
      refine ⟨r*b-s*a,?_⟩
      linear_combination -s^2 * hx
    rw [ite_eq_right hb]
    refine ⟨r*a+s*c,?_⟩
    linear_combination -r^2 * hx
  rw [ite_eq_right h]
  by_cases hb : b ≠ 0
  · rw [ite_eq_left hb]
    refine ⟨t*b-u*a,?_⟩
    linear_combination -u^2 * hx
  rw [ite_eq_right hb]
  refine ⟨t*a+u*c,?_⟩
  linear_combination -t^2 * hx

theorem value_smul (X : Axis p) {d : ZMod p} (hd : d ≠ 0) :
    value (d • X) = quadraticChar (ZMod p) d * value X :=
  cone_scale X.1 X.2.1 X.2.2 d hd

theorem value_act {r s t u : ZMod p} (hd : r*u-s*t ≠ 0) (X : Axis p) :
    value (act r s t u X) = value X := by
  have h : form (act r s t u X) = 0 ↔ form X = 0 := by
    rw [form_act,mul_eq_zero]
    simp [hd]
  simp only [value, cone_char]
  change (if form (act r s t u X) = 0 then _ else _) =
    (if form X = 0 then _ else _)
  by_cases hx : form X = 0
  · rw [ite_eq_left (h.mpr hx), ite_eq_left hx]
    by_cases hz : X = 0
    · subst X
      simp [act]
    have hne : act r s t u X ≠ 0 := by
      intro e
      have v := reverse_act r s t u X
      rw [e, show act u (-s) (-t) r 0 = 0 by simp [act]] at v
      exact hz ((smul_eq_zero.mp v.symm).resolve_left (pow_ne_zero 2 hd))
    have a := mt (entry_zero hx).mp hz
    have b := mt (entry_zero (h.mpr hx)).mp hne
    have eq := (quadraticChar_one_iff_isSquare (mul_ne_zero b a)).mpr
      (entry_square hx r s t u)
    rw [map_mul] at eq
    exact mul_right_cancel₀ (mt quadraticChar_eq_zero_iff.mp a)
      (eq.trans (by rw [← sq,quadraticChar_sq_one a]))
  rw [ite_eq_right (mt h.mp hx), ite_eq_right hx]

end
end HqqPT.Theta

end

-- Twists.Theta.Stabilizer
section

/-!
The finite transform of the genus sign is supported on the nilpotent
cone. A matrix in the centralizer with nonsquare determinant fixes the
additive factor and negates the multiplicative one.
-/

namespace HqqPT.Theta
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem nonsquare_det (ho : p ≠ 2) {d : ZMod p} (hd : d ≠ 0) :
    ∃ r s : ZMod p, quadraticChar (ZMod p) (r^2-d*s^2) = -1 := by
  by_cases h : IsSquare (-d)
  · obtain ⟨c,hc⟩ := (isSquare_iff_exists_sq _).mp h
    have hc0 : c ≠ 0 := by
      intro he
      rw [he, zero_pow two_ne_zero] at hc
      exact neg_ne_zero.mpr hd hc
    obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one (F := ZMod p)
      (by rwa [ZMod.ringChar_zmod_n])
    obtain ⟨r,t,he⟩ := ZMod.sq_add_sq p z
    refine ⟨r,t/c,?_⟩
    rw [show r^2-d*(t/c)^2=z by
      rw [sub_eq_add_neg, ← neg_mul, hc, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hc0), he]]
    exact hz
  exact ⟨0,1,by simpa using quadraticChar_neg_one_iff_not_isSquare.mpr h⟩

def pairing (X Y : Axis p) : ZMod p :=
  2 * X.1 * Y.1 + X.2.1 * Y.2.2 + X.2.2 * Y.2.1

theorem pairing_act (r s t u : ZMod p) (X Y : Axis p) :
    pairing (act r s t u X) Y = pairing X (act u (-s) (-t) r Y) := by
  simp only [pairing,act]
  ring

theorem act_smul (a b c d : ZMod p) (L : Axis p) (x : ZMod p) :
    act a b c d (x • L) = x • act a b c d L := by
  ext <;> simp only [act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

def changeAxis (r s t u : ZMod p) (hd : r*u-s*t ≠ 0) : Axis p ≃ Axis p where
  toFun X := (r*u-s*t)⁻¹ • act r s t u X
  invFun X := (r*u-s*t)⁻¹ • act u (-s) (-t) r X
  left_inv := by
    intro X
    simp only [act_smul, reverse_act, ← mul_smul]
    rw [← mul_assoc, ← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hd), one_smul]
  right_inv := by
    intro X
    have hr := reverse_act u (-s) (-t) r X
    rw [neg_neg,neg_neg,show u*r- -s* -t = r*u-s*t by ring] at hr
    simp only [act_smul,hr,← mul_smul]
    rw [← mul_assoc, ← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hd), one_smul]

theorem change_value {r s t u : ZMod p} (hd : r*u-s*t ≠ 0) (X : Axis p) :
    value (changeAxis r s t u hd X) = quadraticChar (ZMod p) (r*u-s*t) * value X := by
  change value ((r*u-s*t)⁻¹ • act r s t u X) = _
  rw [value_smul _ (inv_ne_zero hd), value_act hd]
  have h := map_mul (quadraticChar (ZMod p)) (r*u-s*t)⁻¹ (r*u-s*t)
  rw [inv_mul_cancel₀ hd, map_one] at h
  have hc := quadraticChar_sq_one hd
  rw [sq] at hc
  rw [mul_right_cancel₀ (mt quadraticChar_eq_zero_iff.mp hd) (h.symm.trans hc.symm)]

theorem pairing_fix {r s t u : ZMod p} (hd : r*u-s*t ≠ 0)
    {Y : Axis p} (hY : act u (-s) (-t) r Y = (r*u-s*t) • Y) (X : Axis p) :
    pairing (changeAxis r s t u hd X) Y = pairing X Y := by
  change pairing ((r*u-s*t)⁻¹ • act r s t u X) Y = _
  have left (d : ZMod p) (V : Axis p) : pairing (d • V) Y = d * pairing V Y := by
    simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have right (d : ZMod p) : pairing X (d • Y) = d * pairing X Y := by
    simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [left,pairing_act,hY,right,inv_mul_cancel_left₀ hd]

theorem value_vanish_of_fix {r s t u : ZMod p}
    (hs : quadraticChar (ZMod p) (r*u-s*t) = -1)
    {Y : Axis p} (hY : act u (-s) (-t) r Y = (r*u-s*t) • Y)
    (f : ZMod p → ℂ) :
    (∑ X : Axis p, (value X : ℂ) * f (pairing X Y)) = 0 := by
  have hd : r*u-s*t ≠ 0 := by
    intro h0
    rw [h0,quadraticChar_zero] at hs
    norm_num at hs
  have h := Equiv.sum_comp (changeAxis r s t u hd)
    (fun X : Axis p => (value X : ℂ) * f (pairing X Y))
  simp only [change_value hd,pairing_fix hd hY,hs,one_mul,Int.cast_neg,neg_mul,
    Finset.sum_neg_distrib] at h
  exact CharZero.neg_eq_self_iff.mp h

theorem value_vanish (ho : p ≠ 2) (Y : Axis p)
    (hn : form Y ≠ 0 ∨ Y = 0) (f : ZMod p → ℂ) :
    (∑ X : Axis p, (value X : ℂ) * f (pairing X Y)) = 0 := by
  rcases hn with hn|rfl
  · obtain ⟨a,b,h⟩ := nonsquare_det ho hn
    let r := a+b*Y.1
    let s := b*Y.2.1
    let t := b*Y.2.2
    let u := a-b*Y.1
    have eq : r*u-s*t = a^2 - form Y*b^2 := by
      simp only [r,u,s,t,form]
      ring
    rw [← eq] at h
    refine value_vanish_of_fix h ?_ f
    ext <;> simp only [r,u,s,t,act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  exact value_vanish_of_fix (r := a) (s := 0) (t := 0) (u := 1)
    (by simpa using ha) (by simp [act]) f

end
end HqqPT.Theta

end

-- Twists.Theta.Axes
section

namespace HqqPT.Theta
open HqqPT.Definite
open scoped Classical
noncomputable section

variable {p : ℕ}

theorem two_ne (hp : p.Prime) (ho : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro e
  exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)))

def pureAxis (x y z : ZMod p) : Axis p :=
  let a := (orientation p).1
  let b := (orientation p).2
  (a*y+b*z,x+b*y-a*z,-x+b*y-a*z)

theorem form_pure [Fact p.Prime] (hp : p.Prime) (x y z : ZMod p) :
    form (pureAxis x y z) = -(x^2+y^2+z^2) := by
  simp only [form,pureAxis]
  linear_combination (y^2+z^2) * orientation_sq hp

theorem pairing_pure [Fact p.Prime] (hp : p.Prime) (x y z a b c : ZMod p) :
    pairing (pureAxis x y z) (pureAxis a b c) = -2 * (x*a+y*b+z*c) := by
  simp only [pairing,pureAxis]
  linear_combination 2*(y*b+z*c) * orientation_sq hp

private theorem pureAxis_inj (hp : p.Prime) (ho : p ≠ 2) :
    Function.Injective (fun L : Axis p => pureAxis L.1 L.2.1 L.2.2) := by
  let _ := Fact.mk hp
  intro X Y e
  obtain ⟨x,y,z⟩ := X
  obtain ⟨x',y',z'⟩ := Y
  have h (a b c : ZMod p) : x*a+y*b+z*c = x'*a+y'*b+z'*c := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (two_ne hp ho))
    rw [← pairing_pure hp, ← pairing_pure hp]
    exact congrArg (fun V => pairing V (pureAxis a b c)) e
  exact Prod.ext (by simpa using h 1 0 0)
    (Prod.ext (by simpa using h 0 1 0) (by simpa using h 0 0 1))

theorem posSign_vanish [NeZero p] (hp : p.Prime) (ho : p ≠ 2)
    (a b c : ZMod p) (ψ : AddChar (ZMod p) ℂ)
    (hn : a^2 + b^2 + c^2 ≠ 0) :
    (∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p,
      (posSign p x y z : ℂ) * ψ (x*a+y*b+z*c)) = 0 := by
  let _ := Fact.mk hp
  have hv := value_vanish ho (pureAxis a b c)
    (Or.inl (by rw [form_pure hp]; exact neg_ne_zero.mpr hn)) (fun t => ψ (t/(-2)))
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (pureAxis_inj hp ho))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type] at hv
  simp only [Fintype.sum_prod_type,e,Equiv.ofBijective_apply,pairing_pure hp,
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr (two_ne hp ho))] at hv
  exact hv

private theorem pureAxis_nonzero (hp : p.Prime) (ho : p ≠ 2) (x y z : ZMod p)
    (h : x^2+y^2+z^2 = 0) :
    ((pureAxis x y z).2.1 ≠ 0 ∨ (pureAxis x y z).2.2 ≠ 0) ↔
    ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
  let _ := Fact.mk hp
  constructor
  · rintro h₁ ⟨rfl,rfl,rfl⟩
    simp [pureAxis] at h₁
  contrapose!
  intro he
  have ha : (pureAxis x y z).1 = 0 := by
    have eq := form_pure hp x y z
    rw [h, neg_zero, form, he.1, zero_mul, add_zero] at eq
    exact sq_eq_zero_iff.mp eq
  have e : pureAxis x y z = pureAxis (0:ZMod p) 0 0 := by
    refine Prod.ext (ha.trans ?_) (Prod.ext (he.1.trans ?_) (he.2.trans ?_)) <;>
      simp [pureAxis]
  have eq : ((x,y,z) : Axis p) = 0 := pureAxis_inj hp ho e
  exact ⟨congrArg Prod.fst eq,congrArg (fun L => L.2.1) eq,congrArg (fun L => L.2.2) eq⟩

theorem posSign_eq (hp : p.Prime) (ho : p ≠ 2) (L : Triple) :
    posSign p L.1 L.2.1 L.2.2 =
    if (p:ℤ) ∣ lengthSq L ∧ ¬ ((p:ℤ) ∣ L.1 ∧ (p:ℤ) ∣ L.2.1 ∧ (p:ℤ) ∣ L.2.2)
    then nu p L else 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let X := pureAxis (L.1 : ZMod p) L.2.1 L.2.2
  have eq : form X = -(lengthSq L : ZMod p) := by
    simp only [X,form_pure hp,lengthSq,Int.cast_add,Int.cast_pow]
  have iff : (form X = 0 ∧ (X.2.1 ≠ 0 ∨ X.2.2 ≠ 0)) ↔
      (p:ℤ) ∣ lengthSq L ∧ ¬ ((p:ℤ) ∣ L.1 ∧ (p:ℤ) ∣ L.2.1 ∧ (p:ℤ) ∣ L.2.2) := by
    rw [eq,neg_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine and_congr_right fun h => ?_
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply pureAxis_nonzero hp ho
    simpa only [lengthSq,Int.cast_add,Int.cast_pow] using h
  change cone p X.1 X.2.1 X.2.2 = _
  have hentry : (if X.2.1 ≠ 0 then X.2.1 else -X.2.2) = entry p L := by
    simp only [X,pureAxis,entry]
    split <;> ring
  rw [cone, hentry, show (X.1^2+X.2.1*X.2.2) = form X from rfl]
  simp only [iff,nu]

end
end HqqPT.Theta

end

-- Twists.Theta.Cone
section

/-! Signed coordinate symmetries used to project the local condition at 2. -/

namespace HqqPT.Theta
open HqqPT.Definite
noncomputable section

variable {p : ℕ}

private theorem change_pure [Fact p.Prime] {r s t u d x y z X Y Z : ZMod p}
    (hd : d ≠ 0) (he : r*u-s*t = d)
    (h : act r s t u (pureAxis x y z) = d • pureAxis X Y Z) :
    posSign p X Y Z = quadraticChar (ZMod p) d * posSign p x y z := by
  have key := value_act (he.trans_ne hd) (pureAxis x y z)
  rw [h,value_smul _ hd] at key
  change value (pureAxis X Y Z) = quadraticChar (ZMod p) d * value (pureAxis x y z)
  rw [← key,← mul_assoc,← sq,quadraticChar_sq_one hd,one_mul]

theorem posSign_neg (hp : p.Prime) (ho : p ≠ 2) (x y z : ZMod p) :
    posSign p (-x) (-y) (-z) = (if p % 4 = 3 then -1 else 1) * posSign p x y z := by
  let _ := Fact.mk hp
  have h : pureAxis (-x) (-y) (-z) = (-1:ZMod p) • pureAxis x y z := by
    ext <;> simp only [pureAxis,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have hq : quadraticChar (ZMod p) (-1) = if p % 4 = 3 then -1 else 1 := by
    have e := legendreSym.at_neg_one ho
    simp only [legendreSym,Int.cast_neg,Int.cast_one,ZMod.χ₄_nat_eq_if_mod_four] at e
    have he := hp.mod_two_eq_one_iff_ne_two.mpr ho
    rw [e]
    split_ifs <;> first | rfl | omega
  change value (pureAxis (-x) (-y) (-z)) = _ * value (pureAxis x y z)
  rw [h,value_smul _ (neg_ne_zero.mpr one_ne_zero),hq]

theorem posSign_pair (hp : p.Prime) (_ho : p ≠ 2) (x y z : ZMod p) :
    posSign p x (-y) (-z) = posSign p x y z := by
  let _ := Fact.mk hp
  have h := value_act (r := 0) (s := 1) (t := -1) (u := 0)
    (by simp) (pureAxis x y z)
  rw [show act 0 1 (-1) 0 (pureAxis x y z) = pureAxis x (-y) (-z) by
    ext <;> simp only [act,pureAxis] <;> ring] at h
  exact h

set_option maxHeartbeats 600000 in
theorem posSign_cycle (hp : p.Prime) (ho : p ≠ 2) (x y z : ZMod p) :
    posSign p y z x = posSign p x y z := by
  let _ := Fact.mk hp
  let e := (orientation p).1
  let f := (orientation p).2
  have h : e^2+f^2 = -1 := orientation_sq hp
  have hd : (2:ZMod p)^2 ≠ 0 := pow_ne_zero _ (two_ne hp ho)
  have hdet : (1-e-f)*(1+e+f)-(-1-f+e)*(1-f+e) = (2:ZMod p)^2 := by
    linear_combination -2 * h
  have ha : act (1-e-f) (-1-f+e) (1-f+e) (1+e+f) (pureAxis x y z) =
      (2:ZMod p)^2 • pureAxis y z x := by
    change act _ _ _ _ (e*y+f*z,x+f*y-e*z,-x+f*y-e*z) =
      (2:ZMod p)^2 • (e*z+f*x,y+f*z-e*x,-y+f*z-e*x)
    ext <;> simp only [act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · linear_combination (-2*e*z-2*f*y) * h
    · linear_combination (2*e*y-2*f*z+2*x-4*y) * h
    · linear_combination (2*e*y-2*f*z-2*x+4*y) * h
  rw [change_pure hd hdet ha,quadraticChar_sq_one' (two_ne hp ho),one_mul]

theorem posSign_quarter (hp : p.Prime) (ho : p ≠ 2) (x y z : ZMod p) :
    posSign p x z (-y) =
      (if p % 8 = 3 ∨ p % 8 = 5 then -1 else 1) * posSign p x y z := by
  let _ := Fact.mk hp
  have h : act 1 (-1) 1 1 (pureAxis x y z) = (2:ZMod p) • pureAxis x z (-y) := by
    ext <;> simp only [act,pureAxis,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have hq : quadraticChar (ZMod p) 2 = if p % 8 = 3 ∨ p % 8 = 5 then -1 else 1 := by
    have e := legendreSym.at_two ho
    simp only [legendreSym,Int.cast_ofNat,ZMod.χ₈_nat_eq_if_mod_eight] at e
    have he := hp.mod_two_eq_one_iff_ne_two.mpr ho
    rw [e]
    split_ifs <;> first | rfl | omega
  rw [change_pure (r := 1) (s := -1) (t := 1) (u := 1) (two_ne hp ho) (by ring) h,hq]

end
end HqqPT.Theta

end

-- Twists.Theta.Factors
section

/-! Splitting a finite three-variable Fourier sum at a prime of exact
multiplicity one. The coefficient away from the prime is arbitrary. -/

namespace HqqPT.Theta
noncomputable section

open Finset ZMod

variable {d k p : ℕ} [NeZero d] [NeZero k] [NeZero p]

def restrictAt (e : ZMod d ≃+* ZMod k × ZMod p) : AddChar (ZMod p) ℂ :=
  (show AddChar (ZMod d) ℂ from stdAddChar).compAddMonoidHom
    { toFun := fun x => e.symm (0,x)
      map_zero' := e.symm.map_zero
      map_add' := fun x y => by rw [← map_add]; simp }

theorem reduction (R : ZMod d →+* ZMod k) (x : ZMod d) : R x = x.val := by
  calc
    R x = R (x.val : ZMod d) := by rw [ZMod.natCast_zmod_val]
    _ = x.val := map_natCast R _

private theorem sum_split {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (e : A ≃ B × C) (F : A → A → A → ℂ) :
    (∑ x, ∑ y, ∑ z, F x y z) =
       ∑ a : B, ∑ b : B, ∑ c : B, ∑ i : C, ∑ j : C, ∑ l : C,
         F (e.symm (a,i)) (e.symm (b,j)) (e.symm (c,l)) := by
  have ex (G : A → ℂ) : ∑ x, G x = ∑ x : B, ∑ y : C, G (e.symm (x,y)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [ex]
  refine sum_congr rfl fun a _ => ?_
  have ey (i : C) : (∑ y, ∑ z, F (e.symm (a,i)) y z) =
      ∑ b : B, ∑ j : C, ∑ c : B, ∑ l : C, F (e.symm (a,i)) (e.symm (b,j)) (e.symm (c,l)) := by
    rw [ex]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ex _
  simp_rw [ey]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [show ∀ i : C,
    (∑ j : C, ∑ c : B, ∑ l : C, F (e.symm (a,i)) (e.symm (b,j)) (e.symm (c,l))) =
    ∑ c : B, ∑ j : C, ∑ l : C, F (e.symm (a,i)) (e.symm (b,j)) (e.symm (c,l))
    from fun _ => sum_comm]
  rw [sum_comm]

theorem factor_at (hd : d = k*p) (hcop : Nat.Coprime k p)
    (W : ZMod d → ZMod d → ZMod d → ℂ)
    (w : ZMod p → ZMod p → ZMod p → ℂ)
    (a b c : ℤ)
    (hw : ∀ (x y z i j l : ZMod d),
      (x.val : ZMod k) = i.val → (y.val : ZMod k) = j.val → (z.val : ZMod k) = l.val →
      W x y z = W i j l)
    (hv : ∀ ψ : AddChar (ZMod p) ℂ, (∑ x, ∑ y, ∑ z, w x y z *
      ψ (x*(a:ZMod p)+y*(b:ZMod p)+z*(c:ZMod p))) = 0) :
    (∑ x : ZMod d, ∑ y : ZMod d, ∑ z : ZMod d,
      W x y z * w x.val y.val z.val *
        stdAddChar (x*(a:ZMod d)+y*(b:ZMod d)+z*(c:ZMod d))) = 0 := by
  let e := (ringEquivCongr hd).trans (chineseRemainder hcop)
  have fst (x : ZMod k) (i : ZMod p) :
      ((e.symm (x,i)).val : ZMod k) = x := by
    let R := (RingHom.fst _ _).comp e.toRingHom
    rw [← reduction R]
    change (e (e.symm _)).1 = _
    rw [e.apply_symm_apply]
  have snd (x : ZMod k) (i : ZMod p) :
      ((e.symm (x,i)).val : ZMod p) = i := by
    let R := (RingHom.snd _ _).comp e.toRingHom
    rw [← reduction R]
    change (e (e.symm _)).2 = _
    rw [e.apply_symm_apply]
  rw [sum_split e.toEquiv]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
  let P := x*(a:ZMod k)+y*(b:ZMod k)+z*(c:ZMod k)
  let K := W (e.symm (x,0)) (e.symm (y,0)) (e.symm (z,0)) * stdAddChar (e.symm (P,0))
  have total := congrArg (K * ·) (hv (restrictAt e))
  rw [mul_zero] at total
  simp only [mul_sum] at total
  refine Eq.trans ?_ total
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  have mat : e.symm (x,i)*(a:ZMod d)+e.symm (y,j)*(b:ZMod d)+e.symm (z,l)*(c:ZMod d) =
      e.symm (P,0) + e.symm (0,i*(a:ZMod p)+j*(b:ZMod p)+l*(c:ZMod p)) := by
    apply e.injective
    simp [P,Prod.ext_iff]
  have hw' := hw (e.symm (x,i)) (e.symm (y,j)) (e.symm (z,l))
    (e.symm (x,0)) (e.symm (y,0)) (e.symm (z,0))
    (by rw [fst,fst]) (by rw [fst,fst]) (by rw [fst,fst])
  change W (e.symm (x,i)) (e.symm (y,j)) (e.symm (z,l)) *
      w (e.symm (x,i)).val (e.symm (y,j)).val (e.symm (z,l)).val *
        stdAddChar (e.symm (x,i)*(a:ZMod d)+e.symm (y,j)*(b:ZMod d)+e.symm (z,l)*(c:ZMod d)) =
    K * (w i j l * stdAddChar (e.symm (0,i*(a:ZMod p)+j*(b:ZMod p)+l*(c:ZMod p))))
  rw [hw', mat, AddChar.map_add_eq_mul, snd, snd, snd]
  unfold K
  ring

end
end HqqPT.Theta

end

-- Twists.Theta.Product
section

/-! The support of the definite transform at all odd factors at once. -/

namespace HqqPT.Theta
open HqqPT.Definite Finset
noncomputable section

private theorem reduce_eq {x y d k : ℕ} (h : (x : ZMod k) = y) (hd : d ∣ k) :
    (x : ZMod d) = y :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (((ZMod.natCast_eq_natCast_iff _ _ _).mp h).of_dvd hd)

private theorem reduce_eq8 {x y k : ℕ} (h : (x : ZMod k) = y) :
    (8:ℕ) ∣ k → (x:ℤ) ≡ y [ZMOD 8] := by
  intro hk
  exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp (reduce_eq h hk))

def away (u p : ℕ) (W : Triple → ℤ) (L : Triple) : ℤ :=
  W L * ∏ q ∈ u.primeFactors.erase p, posSign q L.1 L.2.1 L.2.2

theorem away_mul {u p : ℕ} (hp : p ∈ u.primeFactors) (W : Triple → ℤ) (L : Triple) :
    W L * oddWeight u L = away u p W L * posSign p L.1 L.2.1 L.2.2 := by
  rw [away,mul_assoc,prod_erase_mul _ _ hp]
  rfl

private theorem away_constant {u p t : ℕ} (hp : p.Prime) (h : u = p*t)
    (W : Triple → ℤ)
    (hw : ∀ a b : Triple, a.1 ≡ b.1 [ZMOD 8] → a.2.1 ≡ b.2.1 [ZMOD 8] →
      a.2.2 ≡ b.2.2 [ZMOD 8] → W a = W b)
    {x y z i j l : ℕ}
    (hx : (x : ZMod (8*t)) = i) (hy : (y : ZMod (8*t)) = j)
    (hz : (z : ZMod (8*t)) = l) :
    away u p W (x,y,z) = away u p W (i,j,l) := by
  have h8 := dvd_mul_right 8 t
  unfold away
  rw [hw _ (i,j,l) (reduce_eq8 hx h8) (reduce_eq8 hy h8) (reduce_eq8 hz h8)]
  refine congrArg (W _ * ·) (prod_congr rfl fun q hq => ?_)
  obtain ⟨hneq,hq⟩ := mem_erase.mp hq
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hpq : q ∣ p*t := h ▸ Nat.dvd_of_mem_primeFactors hq
  have hd : q ∣ 8*t := dvd_mul_of_dvd_right
    ((hq'.dvd_mul.mp hpq).resolve_left (fun hh => hneq ((Nat.prime_dvd_prime_iff_eq hq' hp).mp hh))) _
  simp only [Int.cast_natCast,reduce_eq hx hd,reduce_eq hy hd,reduce_eq hz hd]

theorem oddWeight_support {u : ℕ} [NeZero (8*u)] (hu : Squarefree u) (ho : Odd u)
    (W : Triple → ℤ)
    (hw : ∀ a b : Triple, a.1 ≡ b.1 [ZMOD 8] → a.2.1 ≡ b.2.1 [ZMOD 8] →
      a.2.2 ≡ b.2.2 [ZMOD 8] → W a = W b)
    (m : Triple)
    (h : triFT (8*u) (fun L => W L * oddWeight u L) m ≠ 0) :
    (u : ℤ) ∣ lengthSq m := by
  have local_dvd (p : ℕ) (hp : p ∈ u.primeFactors) : (p : ℤ) ∣ lengthSq m := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dvd := Nat.dvd_of_mem_primeFactors hp
    have hp2 := ho.ne_two_of_dvd_nat dvd
    let _ := Fact.mk pr
    obtain ⟨t,ht⟩ := dvd
    have hc := Nat.coprime_of_squarefree_mul (ht ▸ hu : Squarefree (p*t))
    have h8 : Nat.Coprime p 8 := by
      rw [show 8 = 2^3 from rfl]
      exact ((Nat.coprime_primes pr Nat.prime_two).mpr hp2).pow_right _
    have hh : 8*u = 8*t*p := by rw [ht]; ring
    let _ : NeZero (8*t) := ⟨left_ne_zero_of_mul (hh ▸ NeZero.ne (8*u) : 8*t*p ≠ 0)⟩
    by_contra hn
    apply h
    let V : ZMod (8*u) → ZMod (8*u) → ZMod (8*u) → ℂ :=
      fun x y z => (away u p W (x.val,y.val,z.val) : ℂ)
    have hn' : (m.1 : ZMod p)^2 + (m.2.1 : ZMod p)^2 + (m.2.2 : ZMod p)^2 ≠ 0 := by
      simpa only [← ZMod.intCast_zmod_eq_zero_iff_dvd,lengthSq,Int.cast_add,
        Int.cast_pow,ne_eq] using hn
    have he := factor_at hh (h8.mul_right hc).symm V
      (fun a b c => (posSign p a b c : ℂ)) m.1 m.2.1 m.2.2
      (fun _ _ _ _ _ _ hx hy hz => congrArg (Int.cast : ℤ → ℂ)
        (away_constant pr ht W hw hx hy hz))
      (fun ψ => posSign_vanish pr hp2 _ _ _ ψ hn')
    unfold triFT
    simp only [away_mul hp W, Int.cast_mul, Int.cast_natCast]
    exact he
  have hn : u ∣ (lengthSq m).natAbs := by
    rw [← Nat.prod_primeFactors_of_squarefree hu]
    exact Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
      (fun p hp => Int.natCast_dvd.mp (local_dvd p hp))
  exact Int.natCast_dvd.mpr hn

end
end HqqPT.Theta

end

-- Twists.Positive.Series
section

/-!
Products of the local nilpotent signs. The zero values on imprimitive
vectors are retained until the norm is known to be squarefree.
-/
namespace HqqPT.Positive
open HqqPT.Definite Theta Finset
noncomputable section

variable {u : ℕ}

private theorem prod_sign (hs : Squarefree u) (ho : Odd u) (f : ℕ → ℤ)
    (h1 : f 1 = 1) (hf : ∀ {x y}, Odd x → Odd y → f (x*y) = f x * f y) :
    ∏ p ∈ u.primeFactors, f p = f u := by
  have H (s : Finset ℕ) (h : Odd (∏ p ∈ s, p)) :
      ∏ p ∈ s, f p = f (∏ p ∈ s, p) := by
    induction s using Finset.induction_on with
    | empty => simp [h1]
    | @insert p s hp ih =>
      rw [prod_insert hp] at h
      obtain ⟨ha,hb⟩ := Nat.odd_mul.mp h
      rw [prod_insert hp,prod_insert hp,hf ha hb,ih hb]
  have he := Nat.prod_primeFactors_of_squarefree hs
  exact (H u.primeFactors (by rwa [he])).trans (congrArg f he)

theorem odd_neg (hs : Squarefree u) (ho : Odd u) (x y z : ℤ) :
    oddWeight u (-x,-y,-z) = negSign u * oddWeight u (x,y,z) := by
  unfold oddWeight
  rw [← prod_sign hs ho negSign (by decide) negSign_mul,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  simp only [Int.cast_neg]
  exact posSign_neg (Nat.prime_of_mem_primeFactors hp)
    (ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) _ _ _

theorem odd_pair (ho : Odd u) (x y z : ℤ) :
    oddWeight u (x,-y,-z) = oddWeight u (x,y,z) := by
  unfold oddWeight
  refine prod_congr rfl fun p hp => ?_
  simp only [Int.cast_neg]
  exact posSign_pair (Nat.prime_of_mem_primeFactors hp)
    (ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) _ _ _

theorem odd_cycle (ho : Odd u) (x y z : ℤ) :
    oddWeight u (y,z,x) = oddWeight u (x,y,z) := by
  unfold oddWeight
  exact prod_congr rfl fun _ hp => posSign_cycle (Nat.prime_of_mem_primeFactors hp)
    (ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) _ _ _

theorem odd_quarter (hs : Squarefree u) (ho : Odd u) (x y z : ℤ) :
    oddWeight u (x,z,-y) = rotSign u * oddWeight u (x,y,z) := by
  unfold oddWeight
  rw [← prod_sign hs ho rotSign (by decide) rotSign_mul,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  simp only [Int.cast_neg]
  exact posSign_quarter (Nat.prime_of_mem_primeFactors hp)
    (ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) _ _ _

theorem odd_first (hs : Squarefree u) (ho : Odd u) (x y z : ℤ) :
    oddWeight u (-x,y,z) = negSign u * oddWeight u (x,y,z) := by
  rw [← odd_pair ho (-x),odd_neg hs ho]

theorem odd_second (hs : Squarefree u) (ho : Odd u) (x y z : ℤ) :
    oddWeight u (x,-y,z) = negSign u * oddWeight u (x,y,z) := by
  rw [← odd_cycle ho x (-y),odd_first hs ho,odd_cycle ho]

theorem odd_third (hs : Squarefree u) (ho : Odd u) (x y z : ℤ) :
    oddWeight u (x,y,-z) = negSign u * oddWeight u (x,y,z) := by
  rw [← odd_cycle ho x y (-z),odd_second hs ho,odd_cycle ho]

theorem odd_congr {x y : Triple} (hx : x.1 ≡ y.1 [ZMOD (u:ℤ)])
    (hy : x.2.1 ≡ y.2.1 [ZMOD (u:ℤ)]) (hz : x.2.2 ≡ y.2.2 [ZMOD (u:ℤ)]) :
    oddWeight u x = oddWeight u y := by
  unfold oddWeight
  refine prod_congr rfl fun p hp => ?_
  have hd : (p:ℤ) ∣ u := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have hh {a b : ℤ} (he : a ≡ b [ZMOD (u:ℤ)]) : (a:ZMod p) = b :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (he.of_dvd hd)
  rw [hh hx,hh hy,hh hz]

theorem odd_dvd (hs : Squarefree u) (ho : Odd u) {L : Triple}
    (hh : oddWeight u L ≠ 0) : (u:ℤ) ∣ lengthSq L := by
  have h (p : ℕ) (hp : p ∈ u.primeFactors) : (p:ℤ) ∣ lengthSq L := by
    have he : posSign p L.1 L.2.1 L.2.2 ≠ 0 := (prod_ne_zero_iff.mp hh) p hp
    rw [posSign_eq (Nat.prime_of_mem_primeFactors hp)
      (ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))] at he
    by_contra hn
    exact he (ite_eq_right fun hk => hn hk.1)
  have hd : ∏ p ∈ u.primeFactors, p ∣ (lengthSq L).natAbs :=
    prod_primes_dvd _ (fun _ hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
      (fun p hp => by simpa using Int.natAbs_dvd_natAbs.mpr (h p hp))
  rw [Nat.prod_primeFactors_of_squarefree hs] at hd
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hd)

theorem odd_primitive {n : ℕ} (hn : Squarefree n) (ho : Odd u) (hu : u ∣ n)
    {L : Triple} (hL : lengthSq L = n) :
    oddWeight u L = ∏ p ∈ u.primeFactors, nu p L := by
  unfold oddWeight
  refine prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [posSign_eq hpr (ho.ne_two_of_dvd_nat hd),ite_eq_left]
  refine ⟨by rw [hL]; exact_mod_cast hd.trans hu,?_⟩
  rintro ⟨hx,hy,hz⟩
  have hn' : (p:ℤ)^2 ∣ lengthSq L :=
    dvd_add (dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2))
      (pow_dvd_pow_of_dvd hz 2)
  rw [hL] at hn'
  exact hpr.ne_one (Nat.isUnit_iff.mp (hn p (by rw [← sq]; exact_mod_cast hn')))

end
end HqqPT.Positive

/-!
Translation by 2u or 4u in a single coordinate preserves every odd
factor. Its eigenvalue on the binary factors detects the dual residue
without evaluating any Gauss sum. Combine this with Theta.oddWeight_support.
-/
namespace HqqPT.Positive
open HqqPT.Definite Theta UpperHalfPlane Finset
open Real (pi)
noncomputable section

variable {d : ℕ} [NeZero d] {u : ℕ}

theorem reduce_mod (d : ℕ) [NeZero d] (x : ℤ) :
    ((x : ZMod d).val : ℤ) ≡ x [ZMOD (d:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

theorem weight_period (u : ℕ) [NeZero (8*u)] (a : ℕ) : Period (8*u) (weight a u) := by
  intro L
  have h8 : (8:ℤ) ∣ ((↑(8*u) : ℤ)) := by push_cast; exact dvd_mul_right _ _
  have hu : (u:ℤ) ∣ ((↑(8*u) : ℤ)) := by push_cast; exact dvd_mul_left _ _
  have h := reduce_mod (8*u) L.1
  have k := reduce_mod (8*u) L.2.1
  have l := reduce_mod (8*u) L.2.2
  exact congrArg₂ (· * ·)
    (twoWeight_congr a u (rep (red (8*u) L)) L (h.of_dvd h8) (k.of_dvd h8) (l.of_dvd h8))
    (odd_congr (x := rep (red (8*u) L)) (y := L) (h.of_dvd hu) (k.of_dvd hu) (l.of_dvd hu))

def complexWeight (a u : ℕ) (L : Triple) : ℂ := weight a u L

theorem complex_period (u : ℕ) [NeZero (8*u)] (a : ℕ) :
    Period (8*u) (complexWeight a u) :=
  fun L => congrArg Int.cast (weight_period u a L)

private theorem char_add (r s : Cell d) (m : Triple) :
    character (r+s) m = character r m * character s m := by
  simp only [character,wave,Prod.fst_add,Prod.snd_add,add_mul,AddChar.map_add_eq_mul]
  ring

private theorem char_shift {W : Triple → ℂ} (hw : Period d W)
    {m : Triple} (h : fourier d W m ≠ 0) (t : Triple) (c : ℂ) (hc : c*c = 1)
    (he : ∀ L, W (L+t) = c * W L) : character (red d t) m = c := by
  have hw' (r : Cell d) : W (rep (r + red d t)) = c * W (rep r) := by
    have hr : red d (rep r + t) = r + red d t := by
      simp [red,rep]
      rfl
    rw [← hr,hw (rep r + t),he]
  let f (r : Cell d) := W (rep r) * character r m
  have hs := Equiv.sum_comp (Equiv.addRight (red d t)) f
  have heq : (c*character (red d t) m) * fourier d W m = fourier d W m := by
    refine Eq.trans ?_ hs
    unfold fourier
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    change _ = W (rep (r + red d t)) * character (r + red d t) m
    rw [hw',char_add]
    ring
  have hv := mul_right_cancel₀ h (heq.trans (one_mul _).symm)
  calc
    _ = (c*c)*character (red d t) m := by rw [hc,one_mul]
    _ = c := by rw [mul_assoc,hv,mul_one]

private theorem char_inj (d : ℕ) [NeZero d] :
    Function.Injective (fun x : ZMod d => ZMod.stdAddChar x) := by
  intro x y h
  change ZMod.stdAddChar x = ZMod.stdAddChar y at h
  have he : ZMod.stdAddChar (x-y) = 1 := by
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,h,← AddChar.map_add_eq_mul,add_neg_cancel,
      AddChar.map_zero_eq_one]
  exact sub_eq_zero.mp (((ZMod.isPrimitive_stdAddChar d).zmod_char_eq_one_iff _ _).mp he)

private theorem half_char (u : ℕ) [NeZero (8*u)] :
    ZMod.stdAddChar ((4*(u:ℤ):ℤ) : ZMod (8*u)) = -1 := by
  let r : ZMod (8*u) := ((4*(u:ℤ):ℤ) : ZMod (8*u))
  have hd : 0 < u := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (8*u)))
  have hr : r ≠ 0 := by
    have he : ¬ 8*u ∣ 4*u := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    change ((4*(u:ℤ):ℤ) : ZMod (8*u)) ≠ 0
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast he
  have h : (ZMod.stdAddChar r)^2 = 1 := by
    have h₂ : r+r = 0 := by
      unfold r
      rw [← Int.cast_add,show 4*(u:ℤ)+4*u = (↑(8*u) : ℤ) by push_cast; ring,
        Int.cast_natCast,ZMod.natCast_self]
    rw [sq,← AddChar.map_add_eq_mul,h₂,AddChar.map_zero_eq_one]
  exact (sq_eq_one_iff.mp h).resolve_left fun hh =>
    hr (char_inj _ (hh.trans (AddChar.map_zero_eq_one _).symm))

private theorem cancel_char {a k x y : ℤ} (he : (d:ℤ) = k*a) (hk : k ≠ 0)
    (hc : ZMod.stdAddChar ((k*x:ℤ) : ZMod d) = ZMod.stdAddChar ((k*y:ℤ) : ZMod d)) :
    x ≡ y [ZMOD a] := by
  have h := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (char_inj _ hc))
  rw [he,← mul_sub] at h
  exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left hk).mp h)

private theorem odd_shift {x y : Triple} (hu : (u:ℤ) ∣ y.1)
    (hv : (u:ℤ) ∣ y.2.1) (hw : (u:ℤ) ∣ y.2.2) :
    oddWeight u (x+y) = oddWeight u x := by
  have e (a b : ℤ) (h : (u:ℤ) ∣ b) : a+b ≡ a [ZMOD (u:ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr h)
  exact odd_congr (x := x+y) (y := x) (e x.1 _ hu) (e x.2.1 _ hv) (e x.2.2 _ hw)

private theorem x_frequency [NeZero (8*u)] (a : ℕ) (ho : Odd u) {m : Triple}
    (h : fourier (8*u) (complexWeight a u) m ≠ 0) :
    m.1 ≡ (if u % 4 = 3 then 2 else 0) [ZMOD 4] := by
  let t : Triple := (2*u,0,0)
  have e (L : Triple) : complexWeight a u (L+t) = (negSign u:ℂ)*complexWeight a u L := by
    have hu : oddWeight u (L+t) = oddWeight u L :=
      odd_shift (x := L) (y := t) (dvd_mul_left _ _) (dvd_zero _) (dvd_zero _)
    unfold complexWeight weight
    rw [hu]
    simp only [t,twoWeight,Prod.fst_add,Prod.snd_add,add_zero,xWeight_shift ho,Int.cast_mul]
    ring
  have hc := char_shift (complex_period u a) h t (negSign u)
    (by exact_mod_cast negSign_sq u) e
  apply cancel_char (d := 8*u) (k := 2*u) (by push_cast; ring) (by
    have := (show 0 < u by have := Nat.odd_iff.mp ho; omega)
    positivity)
  simp only [character,wave,red,t,Int.cast_zero,zero_mul,AddChar.map_zero_eq_one,
    mul_one,← Int.cast_mul] at hc
  rw [hc]
  unfold negSign
  split
  · rw [show 2*(u:ℤ)*2 = 4*u by ring,half_char]
    simp
  · simp [AddChar.map_zero_eq_one]

private theorem yz_frequency [NeZero (8*u)] (a : ℕ) (ho : Odd u) {m : Triple}
    (h : fourier (8*u) (complexWeight a u) m ≠ 0) :
    m.2.1 ≡ 1 [ZMOD 2] ∧ m.2.2 ≡ 1 [ZMOD 2] := by
  have aux (t : Triple) (he : ∀ L, twoWeight a u (L+t) = -twoWeight a u L)
      (h₁ : (u:ℤ) ∣ t.1) (h₂ : (u:ℤ) ∣ t.2.1) (h₃ : (u:ℤ) ∣ t.2.2) :
      character (red (8*u) t) m = -1 := by
    apply char_shift (complex_period u a) h t (-1) (by norm_num)
    intro L
    unfold complexWeight weight
    rw [he,odd_shift h₁ h₂ h₃]
    simp
  have read (x : ℤ) (hx : ZMod.stdAddChar ((4*(u:ℤ)*x:ℤ) : ZMod (8*u)) = -1) :
      x ≡ 1 [ZMOD 2] :=
    cancel_char (d := 8*u) (k := 4*u) (by push_cast; ring) (by have := (show 0 < u by have := Nat.odd_iff.mp ho; omega); positivity)
      (by rw [hx,mul_one,half_char])
  constructor
  · have he := aux (0,4*u,0) (by
      intro L
      simp [twoWeight,yWeight_shift a ho]) (dvd_zero _) (dvd_mul_left _ _) (dvd_zero _)
    apply read
    simpa only [character,red,wave,Int.cast_zero,zero_mul,AddChar.map_zero_eq_one,
      mul_one,one_mul,Int.cast_mul] using he
  · have he := aux (0,0,4*u) (by
      intro L
      simp [twoWeight,yWeight_shift a ho]) (dvd_zero _) (dvd_zero _) (dvd_mul_left _ _)
    apply read
    simpa only [character,red,wave,Int.cast_zero,zero_mul,AddChar.map_zero_eq_one,
      mul_one,one_mul,Int.cast_mul] using he

theorem sq_mod_eight {x y : ℤ} (h : x ≡ y [ZMOD 4]) :
    x^2 ≡ y^2 [ZMOD 8] := by
  rw [Int.modEq_iff_dvd,show y^2-x^2 = (y-x)*(y+x) by ring]
  change (4:ℤ)*2 ∣ (y-x)*(y+x)
  exact mul_dvd_mul (Int.modEq_iff_dvd.mp h) (by unfold Int.ModEq at h; omega)

theorem odd_sq {x : ℤ} (h : x % 2 = 1) : x^2 % 8 = 1 := by
  rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with h₁ | h₁
  · exact sq_mod_eight (x := x) (y := 1) h₁
  · have h₃ : x^2 % 8 = (3:ℤ)^2 % 8 := sq_mod_eight (x := x) (y := 3) h₁
    exact h₃.trans (by decide)

private theorem norm_mod [NeZero (8*u)] (a : ℕ) (ho : Odd u) {m : Triple}
    (h : fourier (8*u) (complexWeight a u) m ≠ 0) :
    lengthSq m ≡ 2*u [ZMOD 8] := by
  have hx := sq_mod_eight (x_frequency a ho h)
  obtain ⟨hy,hz⟩ := yz_frequency a ho h
  have hy' := odd_sq (x := m.2.1) hy
  have hz' := odd_sq (x := m.2.2) hz
  have hu := Nat.odd_iff.mp ho
  unfold Int.ModEq at hx ⊢
  unfold lengthSq
  split at hx <;> norm_num at hx <;> omega

theorem frequency [NeZero (8*u)] (a : ℕ) (hs : Squarefree u) (ho : Odd u)
    {m : Triple} (h : fourier (8*u) (complexWeight a u) m ≠ 0) :
    ((↑(8*u):ℤ)) ∣ lengthSq m - 2*u := by
  have h₁ := Int.modEq_iff_dvd.mp (norm_mod a ho h).symm
  have ht : triFT (8*u) (weight a u) m ≠ 0 := by rw [← fourier_int]; exact h
  have h₂ : (u:ℤ) ∣ lengthSq m - 2*u :=
    dvd_sub (oddWeight_support hs ho _ (twoWeight_congr a u) m ht) (dvd_mul_left _ _)
  have hc : Nat.Coprime 8 u := by
    rw [show 8 = 2^3 by decide]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp ho; omega)).pow_left _
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact hc.mul_dvd_of_dvd_of_dvd (by simpa using Int.natAbs_dvd_natAbs.mpr h₁)
    (by simpa using Int.natAbs_dvd_natAbs.mpr h₂)

theorem phase_four [NeZero (8*u)] (m : Triple)
    (hm : (↑(8*u):ℤ) ∣ lengthSq m - 2*u) : phase (8*u) 4 m = Complex.I := by
  obtain ⟨k,hk⟩ := hm
  have h : (lengthSq m : ℂ) = 8*(u:ℂ)*k + 2*u := by
    have he := sub_eq_iff_eq_add.mp hk
    push_cast at he
    exact_mod_cast he
  have hu : u ≠ 0 := right_ne_zero_of_mul (NeZero.ne (8*u))
  unfold phase otherScale
  rw [h]
  push_cast
  rw [show pi*Complex.I*(8*(u:ℂ)*k+2*u)*(1/(2*(8*(u:ℂ)))*4) =
    k*(2*pi*Complex.I) + pi/2*Complex.I by field_simp; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul,Complex.exp_pi_div_two_mul_I]

theorem shift_four [NeZero (8*u)] (a : ℕ) (hs : Squarefree u) (ho : Odd u)
    (z : ℍ) :
    reflect (lattice (firstScale (8*u)) (complexWeight a u)) ((4:ℝ) +ᵥ z) =
      Complex.I * reflect (lattice (firstScale (8*u)) (complexWeight a u)) z := by
  have hf := lattice_reflect (firstScale_pos (8*u)) (otherScale_pos (8*u))
    (scales (8*u)) (complex_period u a)
  rw [hf,hf,shift_lattice,mul_left_comm Complex.I]
  congr 1
  unfold lattice
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  by_cases he : fourier (8*u) (complexWeight a u) m = 0
  · simp [he]
  simp only [phase_four m (frequency a hs ho he)]
  ring

end
end HqqPT.Positive

/-!
Group the absolutely summable ternary series on spheres first.
Coefficients at norms outside u times the naturals vanish prime by prime.
-/
namespace HqqPT.Positive
open HqqPT.Definite Theta Finset UpperHalfPlane
open scoped Classical
noncomputable section

def shell (n : ℕ) : Finset Triple :=
  let I := Icc (-(n:ℤ)) (n:ℤ)
  (I ×ˢ I ×ˢ I).filter (fun L => lengthSq L = n)

theorem mem_shell {n : ℕ} {L : Triple} : L ∈ shell n ↔ lengthSq L = n := by
  simp only [shell,mem_filter,mem_product,mem_Icc]
  refine ⟨And.right,fun he => ⟨?_,he⟩⟩
  unfold lengthSq at he
  have hb (x : ℤ) (hx : x^2 ≤ n) : -(n:ℤ) ≤ x ∧ x ≤ n := by
    rcases lt_trichotomy x 0 with h | h | h
    · have : x ≤ -1 := by omega
      constructor <;> nlinarith
    · omega
    · have : 1 ≤ x := by omega
      constructor <;> nlinarith
  exact ⟨hb _ (by nlinarith [sq_nonneg L.2.1,sq_nonneg L.2.2]),
    hb _ (by nlinarith [sq_nonneg L.1,sq_nonneg L.2.2]),
    hb _ (by nlinarith [sq_nonneg L.1,sq_nonneg L.2.1])⟩

def coeff (a u m : ℕ) : ℤ := ∑ L ∈ shell (u*m), weight a u L

def form (a u : ℕ) := lattice (firstScale (8*u)) (complexWeight a u)

theorem shell_sum {F : Triple → ℂ} {s : ℂ} (h : HasSum F s) :
    HasSum (fun n => ∑ L ∈ shell n, F L) s := by
  let g := fun L => (lengthSq L).toNat
  refine (h.tsum_fiberwise g).congr_fun ?_
  intro n
  have he : g ⁻¹' {n} = (↑(shell n) : Set Triple) := by
    ext L
    have h0 : 0 ≤ lengthSq L := by unfold lengthSq; positivity
    simp only [g,Set.mem_preimage,Set.mem_singleton_iff,mem_coe,mem_shell]
    omega
  rw [he,Finset.tsum_subtype']

variable {u a : ℕ}

private theorem kernel_param (ho : Odd u) (z : ℍ) {m : ℕ} {L : Triple}
    (hL : L ∈ shell (u*m)) :
    kernel (firstScale (8*u)) z L = Function.Periodic.qParam 8 (z:ℂ)^m := by
  have hu := (show 0 < u by have := Nat.odd_iff.mp ho; omega)
  have hu0 : (u:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  rw [kernel_eq,mem_shell.mp hL,firstScale,Function.Periodic.qParam,← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  <;> ring

theorem form_expansion (a : ℕ) (hs : Squarefree u) (ho : Odd u) :
    expansion (fun m => (coeff a u m:ℂ)) (form a u) := by
  have hpos : 0 < u := by have := Nat.odd_iff.mp ho; omega
  let _ : NeZero u := ⟨hpos.ne'⟩
  intro z
  let F (L : Triple) := complexWeight a u L * kernel (firstScale (8*u)) z L
  have hh : HasSum F (form a u z) :=
    (lattice_sum (firstScale_pos (8*u)) (complex_period u a) z).hasSum
  have hi : Function.Injective (fun m : ℕ => u*m) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hpos he
  have hz (n : ℕ) (hn : n ∉ Set.range (fun m : ℕ => u*m)) :
      ∑ L ∈ shell n, F L = 0 := by
    apply sum_eq_zero
    intro L hL
    have he : oddWeight u L = 0 := by
      by_contra h
      have hd := odd_dvd hs ho h
      rw [mem_shell.mp hL] at hd
      obtain ⟨k,hk⟩ : u ∣ n := by exact_mod_cast hd
      exact hn ⟨k,hk.symm⟩
    simp [F,complexWeight,weight,he]
  refine ((hi.hasSum_iff hz).mpr (shell_sum hh)).congr_fun ?_
  intro m
  change (↑(coeff a u m) : ℂ) * Function.Periodic.qParam 8 (z:ℂ)^m =
    ∑ L ∈ shell (u*m), F L
  rw [coeff,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro L hL
  unfold F complexWeight
  rw [kernel_param ho z hL]

theorem twoWeight_residue (ha : a = 1 ∨ a = 3) {L : Triple}
    (h : twoWeight a u L ≠ 0) : lengthSq L % 8 = a := by
  obtain ⟨hx,hy⟩ := weighted_coordinates h
  have h₁ := odd_sq hx
  unfold lengthSq
  rcases ha with rfl | rfl
  · rw [ite_eq_right (by decide : (1:ℕ) ≠ 3)] at hy
    have he : L.2.1^2 % 8 = L.2.2^2 % 8 :=
      sq_mod_eight (x := L.2.1) (y := L.2.2) (hy.1.trans hy.2.symm)
    rcases tag_values u with htag | htag
    · have h₂ : L.2.1^2 % 8 = 0 :=
        sq_mod_eight (x := L.2.1) (y := 0) (hy.1.trans htag)
      omega
    · have h₂ : L.2.1^2 % 8 = 4 :=
        sq_mod_eight (x := L.2.1) (y := 2) (hy.1.trans htag)
      omega
  · rw [ite_eq_left rfl] at hy
    have h₂ := odd_sq hy.1
    have h₃ := odd_sq hy.2
    omega

theorem residue_mul {u m : ℕ} (ho : Odd u) :
    m % 8 = ((u*m) % 8*u) % 8 := by
  have hu : u^2 ≡ 1 [MOD 8] := by
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases odd_mod8 ho with h | h | h | h <;> norm_num [h]
  have he : ((u*m) % 8*u) ≡ m [MOD 8] := by
    refine ((Nat.mod_modEq _ _).mul_right _).trans ?_
    rw [show u*m*u = m*u^2 by ring]
    simpa using hu.mul_left m
  exact he.symm

theorem form_series (hs : Squarefree u) (ho : Odd u) (ha : a = 1 ∨ a = 3) :
    Series ((a*u) % 8) (fun m => (coeff a u m:ℂ)) (form a u) := by
  let _ : NeZero u := ⟨(show 0 < u by have := Nat.odd_iff.mp ho; omega).ne'⟩
  refine ⟨?_,form_expansion a hs ho,shift_four a hs ho,dual_bound (complex_period u a),
    last_bound (by exact ⟨4*u,by ring⟩)
      (complex_period u a)⟩
  intro m h
  rw [Int.cast_eq_zero]
  apply sum_eq_zero
  intro L hL
  have he : twoWeight a u L = 0 := by
    by_contra hn
    have hr := twoWeight_residue ha hn
    rw [mem_shell.mp hL] at hr
    have hk : (u*m) % 8 = a := by omega
    exact h (by rw [residue_mul ho,hk])
  rw [weight,he,zero_mul]

end
end HqqPT.Positive

end

-- Twists.Assembly.Coeff
section

/-!
Interface to the definite theta identity in RankTheory/Definite.md.
The signs can be chosen independently. The value at the empty support
is normalized by the single triple (1,0,0).
-/

namespace HqqPT.Assembly

open Finset
open scoped Classical
noncomputable section

def A (n : ℕ) : ℤ := ∑ L ∈ Definite.X n, Definite.mu L

def weighted (u v : ℕ) : ℤ :=
  ∑ L ∈ Definite.X (u*v), Definite.mu L *
    ∏ p ∈ u.primeFactors, Definite.nu p L

def small (n : ℕ) := n % 8 = 1 ∨ n % 8 = 3

def splitValue (u v : ℕ) : ℤ :=
  if u % 8 = 3 ∧ v % 8 = 3 then 4*A u*A v
  else if (u % 8 = 1 ∨ u % 8 = 3) ∧ (v % 8 = 1 ∨ v % 8 = 3)
    then A u*A v else 0

def Signed (a b : ℤ) := a = b ∨ a = -b

def DefiniteSplit : Prop :=
  ∀ {u v : ℕ}, Squarefree (u*v) → small (u*v) → 1 < u → 1 < v →
    Signed (weighted u v) (splitValue u v)

structure DefiniteLaws : Prop where
  odd_three : ∀ {n p₀ : ℕ}, Squarefree n → n % 8 = 3 → p₀ ∈ n.primeFactors →
    ∀ σ : ℕ → ℤ, (∀ p ∈ n.primeFactors, p ≠ p₀ → σ p = 1 ∨ σ p = -1) →
      (Odd (Definite.Y n p₀ σ).card ↔ Definite.Full n)
  four_one : ∀ {n p₀ : ℕ}, Squarefree n → n % 8 = 1 → 1 < n → p₀ ∈ n.primeFactors →
    ∀ σ : ℕ → ℤ, (4 : ℤ) ∣ ∑ L ∈ Definite.Y n p₀ σ, Definite.mu L

def ForestLaw : Prop :=
  ∀ {N j : ℕ}, Squarefree N → N % 8 = 5 → j ∣ N → j % 8 = 7 →
    Rigid N.primeFactors j.primeFactors →
    ∀ {c : Finset ℕ → ZMod 2}, Forest.RecOn N.primeFactors c →
      (∑ U ∈ N.primeFactors.powerset,
        if Forest.Good 7 U then c (N.primeFactors \ U) else 0) = 1

end
end HqqPT.Assembly

end

-- Twists.Positive.Fold
section

/-!
Sign normalization on the complete shell. At residue 1 only negation of
the entire vector is used. At residue 3 the three coordinate reflections
act independently. No primitivity is assumed in these changes of variables.
-/
namespace HqqPT.Positive
open Definite Theta Assembly Finset
open scoped Classical
noncomputable section

variable {a u m n : ℕ}

def scale (a : ℕ) : ℤ := if a = 3 then 8 else 2

private def cut (x : Triple → ℤ) (W : Triple → ℤ) (L : Triple) : ℤ :=
  if x L % 4 = 1 then W L else 0

private theorem collapse (n : ℕ) (W : Triple → ℤ) (x : Triple → ℤ) (g : Triple → Triple)
    (hg : ∀ L, lengthSq (g L) = lengthSq L) (hgg : Function.Involutive g)
    (hx : ∀ L, x (g L) = -x L)
    (hw : ∀ L, W (g L) = W L) (ho : ∀ L, W L ≠ 0 → x L % 2 = 1) :
    (∑ L ∈ shell n, W L) = 2 * ∑ L ∈ shell n, cut x W L := by
  have hm (L) (hL : L ∈ shell n) : g L ∈ shell n :=
    mem_shell.mpr ((hg L).trans (mem_shell.mp hL))
  have he : (∑ L ∈ shell n, cut x W (g L)) = ∑ L ∈ shell n, cut x W L :=
    sum_nbij' g g hm hm (fun L _ => hgg L) (fun L _ => hgg L) (fun _ _ => rfl)
  rw [two_mul]
  conv_rhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro L _
  unfold cut
  rw [hx,hw]
  by_cases hn : W L = 0
  · simp [hn]
  have := ho L hn
  split_ifs <;> omega

private theorem cut_nonzero {x W : Triple → ℤ} {L : Triple}
    (h : cut x W L ≠ 0) : W L ≠ 0 := by
  intro he
  exact h (by simp [cut,he])

private theorem weight_neg_one (hs : Squarefree u) (ho : Odd u) (L : Triple) :
    weight 1 u (-L.1,-L.2.1,-L.2.2) = weight 1 u L := by
  rcases L with ⟨x,y,z⟩
  simp only [weight,twoWeight,xWeight_neg,yWeight_neg_one,odd_neg hs ho]
  linear_combination
    xWeight u x * yWeight 1 u y * yWeight 1 u z * oddWeight u (x,y,z) *
      (rotSign u * rotSign u) * negSign_sq u +
    xWeight u x * yWeight 1 u y * yWeight 1 u z * oddWeight u (x,y,z) * rotSign_sq u

private theorem weight_neg_x (hs : Squarefree u) (ho : Odd u) (L : Triple) :
    weight 3 u (-L.1,L.2.1,L.2.2) = weight 3 u L := by
  rcases L with ⟨x,y,z⟩
  simp only [weight,twoWeight,xWeight_neg,odd_first hs ho]
  linear_combination
    xWeight u x * yWeight 3 u y * yWeight 3 u z * oddWeight u (x,y,z) * negSign_sq u

private theorem weight_neg_y (hs : Squarefree u) (ho : Odd u) (L : Triple) :
    weight 3 u (L.1,-L.2.1,L.2.2) = weight 3 u L := by
  rcases L with ⟨x,y,z⟩
  simp only [weight,twoWeight,yWeight_neg_three,odd_second hs ho]
  linear_combination
    xWeight u x * yWeight 3 u y * yWeight 3 u z * oddWeight u (x,y,z) * negSign_sq u

private theorem weight_neg_z (hs : Squarefree u) (ho : Odd u) (L : Triple) :
    weight 3 u (L.1,L.2.1,-L.2.2) = weight 3 u L := by
  rcases L with ⟨x,y,z⟩
  simp only [weight,twoWeight,yWeight_neg_three,odd_third hs ho]
  linear_combination
    xWeight u x * yWeight 3 u y * yWeight 3 u z * oddWeight u (x,y,z) * negSign_sq u

private def picked (a : ℕ) (L : Triple) : Prop :=
  L.1 % 4 = 1 ∧ (a = 3 → L.2.1 % 4 = 1 ∧ L.2.2 % 4 = 1)

private theorem normalize (hs : Squarefree u) (ho : Odd u) (m : ℕ)
    (h₀ : a = 1 ∨ a = 3) :
    coeff a u m = scale a * ∑ L ∈ shell (u*m), if picked a L then weight a u L else 0 := by
  unfold coeff
  have hx (a : ℕ) (L : Triple) (h : weight a u L ≠ 0) : L.1 % 2 = 1 :=
    (weighted_coordinates (a := a) (u := u) (L := L) (left_ne_zero_of_mul h)).1
  rcases h₀ with rfl | rfl
  · rw [collapse _ _ Prod.fst (fun L => (-L.1,-L.2.1,-L.2.2))
      (by intro L; simp [lengthSq]) (by intro L; simp) (fun _ => rfl)
      (weight_neg_one hs ho) (hx 1)]
    simp [cut,scale,picked]
  let A := cut Prod.fst (weight 3 u)
  let B := cut (fun L => L.2.1) A
  have hyz (L : Triple) (h : weight 3 u L ≠ 0) :
      L.2.1 % 2 = 1 ∧ L.2.2 % 2 = 1 := by
    simpa using (weighted_coordinates (a := 3) (u := u) (L := L) (left_ne_zero_of_mul h)).2
  have h₁ : (∑ L ∈ shell (u*m), weight 3 u L) = 2*∑ L ∈ shell (u*m), A L :=
    collapse _ _ Prod.fst (fun L => (-L.1,L.2.1,L.2.2))
      (by intro L; simp [lengthSq]) (by intro L; simp) (fun _ => rfl)
      (weight_neg_x hs ho) (hx 3)
  have h₂ : (∑ L ∈ shell (u*m), A L) = 2*∑ L ∈ shell (u*m), B L :=
    collapse _ A (fun L => L.2.1) (fun L => (L.1,-L.2.1,L.2.2))
      (by intro L; simp [lengthSq]) (by intro L; simp) (fun _ => rfl)
      (by intro L; simp only [A,cut,weight_neg_y hs ho])
      (fun L h => (hyz L (cut_nonzero h)).1)
  have h₃ := collapse (u*m) B (fun L => L.2.2) (fun L => (L.1,L.2.1,-L.2.2))
    (by intro L; simp [lengthSq]) (by intro L; simp) (fun _ => rfl)
    (by intro L; simp only [B,A,cut,weight_neg_z hs ho])
    (fun L h => (hyz L (cut_nonzero (cut_nonzero h))).2)
  rw [h₁,h₂,h₃,← mul_assoc,← mul_assoc,show (2:ℤ)*2*2 = scale 3 by decide]
  apply congrArg (scale 3 * ·)
  apply sum_congr rfl
  intro L _
  simp only [B,A,cut,picked]
  split_ifs <;> first | rfl | tauto

theorem even_pair (h8 : n % 8 = 1) {L : Triple} (hL : L ∈ X n) :
    L.2.1 % 4 = L.2.2 % 4 := by
  obtain ⟨hN,hx,hy⟩ := mem_X.mp hL
  rw [ite_eq_right (by omega : n % 8 ≠ 3)] at hy
  have hx' := odd_sq (x := L.1) (by omega)
  have e (x : ℤ) (h : x % 2 = 0) : x^2 % 8 = 2*(x % 4) := by
    have h₁ : x % 4 = 0 ∨ x % 4 = 2 := by omega
    rcases h₁ with h₁ | h₁
    · have he : x^2 % 8 = 0 := sq_mod_eight (x := x) (y := 0) h₁
      omega
    · have he : x^2 % 8 = 4 := sq_mod_eight (x := x) (y := 2) h₁
      omega
  have h₁ := e _ hy.1
  have h₂ := e _ hy.2
  unfold lengthSq at hN
  omega

def good (a u : ℕ) (L : Triple) : Prop := a = 3 ∨ L.2.1 % 4 = sectorTag u

def active (a u : ℕ) (L : Triple) : ℤ :=
  if good a u L then mu L * oddWeight u L else 0

private theorem odd_x {x : ℤ} (hx : x % 4 = 1) (u : ℕ) : xWeight u x = 1 := by
  simp [xWeight,hx,show x % 2 ≠ 0 by omega]

private theorem even_mu (L : Triple) (h : L.2.1 % 4 = L.2.2 % 4) :
    paritySign L.2.1 * paritySign L.2.2 = mu L := by
  unfold paritySign mu
  split_ifs <;> norm_num <;> omega

private theorem odd_mu (L : Triple) (hy : L.2.1 % 4 = 1) (hz : L.2.2 % 4 = 1) :
    twoChar L.2.1 * twoChar L.2.2 = mu L := by
  unfold twoChar mu
  split_ifs <;> norm_num <;> omega

private theorem picked_weight (ha : a = 1 ∨ a = 3) (h8 : n % 8 = a) {L : Triple}
    (hL : L ∈ shell n) (u : ℕ) :
    (if picked a L then weight a u L else 0) =
      if Definite.normalized n L then active a u L else 0 := by
  by_cases hn : Definite.normalized n L
  · have hX : L ∈ X n := mem_X.mpr ⟨mem_shell.mp hL,hn⟩
    rw [ite_eq_left hn]
    unfold Definite.normalized at hn
    rw [h8] at hn
    rcases ha with rfl | rfl
    · have hp : picked 1 L := ⟨hn.1,fun h => by omega⟩
      have hh := even_pair h8 hX
      rw [ite_eq_left hp,weight,twoWeight,odd_x hn.1,one_mul]
      by_cases h : L.2.1 % 4 = sectorTag u
      · have h' := hh.symm.trans h
        simp only [active,good,yWeight,show ¬ (1:ℕ) = 3 by decide,ite_false,
          h,h',ite_true,or_true,even_mu L hh]
      · simp [active,good,yWeight,h]
    · rw [ite_eq_left rfl] at hn
      have hp : picked 3 L := ⟨hn.1,fun _ => hn.2⟩
      rw [ite_eq_left hp,weight,twoWeight]
      simp only [active,good,yWeight,ite_true,true_or,odd_x hn.1,odd_x hn.2.1,odd_x hn.2.2,
        one_mul,odd_mu L hn.2.1 hn.2.2]
  rw [ite_eq_right hn]
  split
  next hp =>
    by_contra he
    obtain ⟨_,hw⟩ := weighted_coordinates (a := a) (u := u) (L := L)
      (left_ne_zero_of_mul he)
    apply hn
    refine ⟨hp.1,?_⟩
    rw [h8]
    split
    next he => exact hp.2 he
    next he =>
      rw [ite_eq_right he] at hw
      rcases tag_values u with h | h <;> constructor <;> omega
  rfl

theorem coeff_active (hs : Squarefree u) (ho : Odd u) (ha : a = 1 ∨ a = 3)
    (h8 : (u*m) % 8 = a) :
    coeff a u m = scale a * ∑ L ∈ X (u*m), active a u L := by
  have he : X (u*m) = (shell (u*m)).filter (Definite.normalized (u*m)) := by
    ext L
    rw [mem_X,mem_filter,mem_shell]
  rw [normalize hs ho m ha,he,sum_filter]
  exact congrArg (scale a * ·) (sum_congr rfl fun _ hL => picked_weight ha h8 hL u)

end
end HqqPT.Positive

/-!
Pass from the retained part of each shell to the oriented sums of
Assembly.Coeff. The complementary sector at residue 1 cancels by a
quarter turn. The swap of coprime factors only uses sign constancy
on the retained sector.
-/
namespace HqqPT.Positive
open HqqPT.Definite Theta Assembly Finset
open scoped Classical
noncomputable section

variable {a n u v : ℕ}

def quarter (L : Triple) : Triple := (L.1,L.2.2,-L.2.1)
def inverseQuarter (L : Triple) : Triple := (L.1,-L.2.2,L.2.1)

theorem quarter_mem (h8 : n % 8 = 1) {L : Triple} (h : L ∈ X n) : quarter L ∈ X n := by
  rw [mem_X,Definite.normalized,h8,ite_eq_right (by decide : (1:ℕ) ≠ 3)] at h ⊢
  refine ⟨?_,h.2.1,h.2.2.2,?_⟩
  · rw [← h.1]
    unfold quarter lengthSq
    ring
  · change (-L.2.1) % 2 = 0
    omega

set_option maxHeartbeats 600000 in
private theorem quarter_mu (h8 : n % 8 = 1) {L : Triple} (h : L ∈ X n) (u : ℕ) :
    mu (quarter L)*rotSign u = if good 1 u L then mu L else -mu L := by
  have hh := even_pair h8 h
  have ht := (mem_X.mp h).2
  rw [Definite.normalized,h8,ite_eq_right (by decide : (1:ℕ) ≠ 3)] at ht
  simp only [good,show ¬(1:ℕ) = 3 by decide,false_or,mu,quarter,sectorTag]
  unfold rotSign
  split_ifs <;> norm_num <;> omega

theorem active_sum (hs : Squarefree u) (ho : Odd u) (ha : a = 1 ∨ a = 3)
    (h8 : n % 8 = a) :
    (∑ L ∈ X n, active a u L) = ∑ L ∈ X n, mu L * oddWeight u L := by
  rcases ha with rfl | rfl
  · let F (L : Triple) := mu L * oddWeight u L
    have hq (L) (hL : L ∈ X n) : inverseQuarter L ∈ X n := by
      simpa [quarter,inverseQuarter] using
        quarter_mem h8 (quarter_mem h8 (quarter_mem h8 hL))
    have he : (∑ L ∈ X n, F (quarter L)) = ∑ L ∈ X n, F L :=
      sum_nbij' quarter inverseQuarter (fun _ h => quarter_mem h8 h) hq
        (by intro L _; simp [quarter,inverseQuarter])
        (by intro L _; simp [quarter,inverseQuarter]) (fun _ _ => rfl)
    change _ = ∑ L ∈ X n, F L
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rw [mul_sum,two_mul]
    conv_rhs => rhs; rw [← he]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro L hL
    have hwt : oddWeight u (quarter L) = rotSign u * oddWeight u L :=
      odd_quarter hs ho _ _ _
    unfold F active
    rw [hwt,← mul_assoc (mu (quarter L)),quarter_mu h8 hL u]
    split <;> ring
  · simp [active,good]

theorem odd_l (ha : a = 1 ∨ a = 3) (h8 : (u*v) % 8 = a) : Odd u := by
  have h : Odd (u*v) := Nat.odd_iff.mpr (by omega)
  exact (Nat.odd_mul.mp h).1

theorem coeff_weighted (hs : Squarefree (u*v)) (ha : a = 1 ∨ a = 3)
    (h8 : (u*v) % 8 = a) : coeff a u v = scale a * weighted u v := by
  have hf := hs.squarefree_of_dvd (dvd_mul_right _ _)
  have ho := odd_l ha h8
  rw [coeff_active hf ho ha h8,active_sum hf ho ha h8]
  unfold weighted
  apply congrArg (scale a * ·)
  refine sum_congr rfl fun L hL => ?_
  rw [odd_primitive hs ho (dvd_mul_right _ _) (mem_X.mp hL).1]

theorem coeff_ref (hs : Squarefree n) (ha : a = 1 ∨ a = 3) (h8 : n % 8 = a) :
    coeff a 1 n = scale a * A n := by
  rw [coeff_weighted (u := 1) (v := n) (by simpa using hs) ha (by simpa using h8)]
  simp [weighted,A]

def productSign (n : ℕ) (L : Triple) := ∏ p ∈ n.primeFactors, nu p L

def Constancy : Prop :=
  ∀ {n : ℕ}, Squarefree n → small n → ∀ {x y : Triple}, x ∈ X n → y ∈ X n →
    (n % 8 = 1 → x.2.1 % 4 = y.2.1 % 4) → productSign n x = productSign n y

theorem productSign_sq (n : ℕ) (L : Triple) : productSign n L * productSign n L = 1 := by
  unfold productSign
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro p _
  unfold nu
  split <;> norm_num

theorem productSign_mul (hs : Squarefree (u*v)) (L : Triple) :
    productSign (u*v) L = productSign u L * productSign v L := by
  have hu := left_ne_zero_of_mul hs.ne_zero
  have hv := right_ne_zero_of_mul hs.ne_zero
  have hc := Nat.coprime_of_squarefree_mul hs
  have hd : Disjoint u.primeFactors v.primeFactors := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)) (Nat.dvd_of_mem_primeFactors hp')
  unfold productSign
  rw [Nat.primeFactors_mul hu hv,prod_union hd]

private theorem active_eq (hs : Squarefree n) (ho : Odd u) (hu : u ∣ n)
    (a : ℕ) {L : Triple} (hL : L ∈ X n) :
    active a u L = if good a u L then mu L * productSign u L else 0 := by
  rw [active,odd_primitive hs ho hu (mem_X.mp hL).1]
  rfl

private theorem interchange (hc : Constancy) (hs : Squarefree (u*v))
    (ha : a = 1 ∨ a = 3) (h8 : (u*v) % 8 = a) :
    ∃ c : ℤ, c*c = 1 ∧ ∀ L ∈ X (u*v), active a u L = c*active a v L := by
  have hu := odd_l ha h8
  have hv := odd_l (u := v) (v := u) ha (by rw [mul_comm]; exact h8)
  have he : ∀ L, good a u L ↔ good a v L := by
    intro L
    rcases ha with rfl | rfl
    · have hm : v % 8 = u % 8 := by rw [residue_mul hu,h8,one_mul]
      simp [good,sectorTag,rotSign,hm]
    · simp [good]
  have hx : ∃ c : ℤ, c*c = 1 ∧ ∀ L ∈ X (u*v), good a u L → productSign (u*v) L = c := by
    by_cases h : ∃ L ∈ X (u*v), good a u L
    · obtain ⟨R,hR,hr⟩ := h
      refine ⟨productSign (u*v) R,productSign_sq _ _,fun L hL hl => hc hs
        (by unfold small; omega) hL hR ?_⟩
      intro hn
      have hne : a ≠ 3 := by omega
      exact (Or.resolve_left hl hne).trans (Or.resolve_left hr hne).symm
    · exact ⟨1,by norm_num,fun L hL hl => (h ⟨L,hL,hl⟩).elim⟩
  obtain ⟨c,hc',hc''⟩ := hx
  refine ⟨c,hc',?_⟩
  intro L hL
  rw [active_eq hs hu (dvd_mul_right _ _) a hL,active_eq hs hv (dvd_mul_left _ _) a hL,← he L]
  split
  next h =>
    rw [← hc'' L hL h,productSign_mul hs]
    linear_combination -mu L * productSign u L * productSign_sq v L
  rw [mul_zero]

theorem coeff_swap (hc : Constancy) (hs : Squarefree (u*v))
    (ha : a = 1 ∨ a = 3) (h8 : (u*v) % 8 = a) :
    |coeff a u v| = |coeff a v u| := by
  have hu := odd_l ha h8
  have hv := odd_l (u := v) (v := u) ha (by rw [mul_comm]; exact h8)
  obtain ⟨c,hc',he⟩ := interchange hc hs ha h8
  have hu' := hs.squarefree_of_dvd (dvd_mul_right _ _)
  have hv' := hs.squarefree_of_dvd (dvd_mul_left _ _)
  rw [coeff_active hu' hu ha h8,coeff_active (m := u) hv' hv ha (by rw [mul_comm]; exact h8),
    mul_comm v u,sum_congr rfl he,← mul_sum,abs_mul,abs_mul,abs_mul]
  have hcs : |c| = 1 := by
    rcases sq_eq_one_iff.mp (by rwa [sq] : c^2 = 1) with rfl | rfl <;> norm_num
  rw [hcs,one_mul]

end
end HqqPT.Positive

/-!
The first coefficients. The four contributing points of norm 9 form
one quarter-turn orbit. The imprimitive point is outside the retained
sector, so no coprimality argument at the repeated prime is used.
-/
namespace HqqPT.Positive
open Definite Assembly Theta Finset
open scoped Classical
noncomputable section

private theorem small_X {n : ℕ} (h : n = 1 ∨ n = 3) :
    X n = {if n = 1 then (1,0,0) else (1,1,1)} := by
  ext L
  rw [mem_X,mem_singleton]
  constructor
  · rintro ⟨hl,hx,hy⟩
    have bound (x : ℤ) (hb : x^2 ≤ n) : -1 ≤ x ∧ x ≤ 1 := by
      have hn : (n:ℤ) ≤ 3 := by omega
      constructor <;> by_contra! hh <;> nlinarith
    unfold lengthSq at hl
    have bx := bound L.1 (by nlinarith [sq_nonneg L.2.1,sq_nonneg L.2.2])
    have by' := bound L.2.1 (by nlinarith [sq_nonneg L.1,sq_nonneg L.2.2])
    have bz := bound L.2.2 (by nlinarith [sq_nonneg L.1,sq_nonneg L.2.1])
    rcases h with rfl | rfl <;> norm_num [Prod.ext_iff] at hy ⊢ <;> omega
  · rintro rfl
    rcases h with rfl | rfl <;> unfold Definite.normalized lengthSq <;> decide

theorem A_small {n : ℕ} (h : n = 1 ∨ n = 3) : A n = 1 := by
  rw [A,small_X h,sum_singleton]
  rcases h with rfl | rfl <;> decide

private def nineBase : Triple := (1,2,2)
private def nineSet : Finset Triple := {(1,2,2),(1,2,-2),(1,-2,-2),(1,-2,2)}

private theorem nine_set : (X 9).filter (good 1 3) = nineSet := by
  ext L
  rw [mem_filter,mem_X]
  constructor
  · rintro ⟨⟨h,hx,hy⟩,he⟩
    have he' := even_pair (by decide : 9 % 8 = 1) (mem_X.mpr ⟨h,hx,hy⟩)
    have h₂ : L.2.1 % 4 = 2 := Or.resolve_left he (by decide)
    have h₃ : L.2.2 % 4 = 2 := by omega
    have hb (x : ℤ) (ht : x^2 ≤ 9) : -3 ≤ x ∧ x ≤ 3 := by
      constructor <;> by_contra! hn <;> nlinarith
    unfold lengthSq at h
    norm_num at h
    have by' := hb L.2.1 (by nlinarith [sq_nonneg L.1,sq_nonneg L.2.2])
    have bz := hb L.2.2 (by nlinarith [sq_nonneg L.1,sq_nonneg L.2.1])
    have hx' : L.1 = 1 := by
      have hy' : L.2.1^2 = 4 := by
        rcases (show L.2.1 = 2 ∨ L.2.1 = -2 by omega) with h | h <;> rw [h] <;> norm_num
      have hz' : L.2.2^2 = 4 := by
        rcases (show L.2.2 = 2 ∨ L.2.2 = -2 by omega) with h | h <;> rw [h] <;> norm_num
      have hx'' : L.1^2 = 1 := by omega
      rcases sq_eq_one_iff.mp hx'' with he | he <;> omega
    simp only [nineSet,mem_insert,mem_singleton,Prod.ext_iff]
    omega
  · simp only [nineSet,mem_insert,mem_singleton]
    rintro (rfl | rfl | rfl | rfl) <;> unfold lengthSq Definite.normalized good sectorTag rotSign <;> decide

private theorem active_orbit {L : Triple} (h : L ∈ nineSet) :
    mu (quarter L) * oddWeight 3 (quarter L) = mu L * oddWeight 3 L := by
  have he : mu (quarter L) = -mu L := by
    simp only [nineSet,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have ho : oddWeight 3 (quarter L) = rotSign 3 * oddWeight 3 L :=
    odd_quarter ((show Nat.Prime 3 by decide).squarefree) (by decide) _ _ _
  rw [he,ho,show rotSign 3 = -1 by decide]
  ring

theorem lead_nine : |coeff 1 3 3| = scale 1 * 4 := by
  have he := coeff_active (u := 3) (m := 3) (show Nat.Prime 3 by decide).squarefree (by decide)
    (Or.inl rfl) (by decide)
  change coeff 1 3 3 = scale 1 * ∑ L ∈ X 9, active 1 3 L at he
  unfold active at he
  rw [← sum_filter,nine_set] at he
  let F (L : Triple) := mu L * oddWeight 3 L
  have h₁ : F (1,2,-2) = F (1,2,2) := active_orbit (L := (1,2,2)) (by decide)
  have h₂ : F (1,-2,-2) = F (1,2,-2) := active_orbit (L := (1,2,-2)) (by decide)
  have h₃ : F (1,-2,2) = F (1,-2,-2) := active_orbit (L := (1,-2,-2)) (by decide)
  have hs : (∑ L ∈ nineSet, F L) = 4*F nineBase := by
    unfold nineSet nineBase
    rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,
      h₃,h₂,h₁]
    ring
  have ht : F nineBase = nu 3 nineBase := by
    unfold F oddWeight
    rw [(show Nat.Prime 3 by decide).primeFactors,prod_singleton,posSign_eq (show Nat.Prime 3 by decide) (by decide) nineBase,
      ite_eq_left (by decide),show mu nineBase = 1 by decide,one_mul]
  change coeff 1 3 3 = scale 1 * ∑ L ∈ nineSet, F L at he
  rw [he,hs,ht,show scale 1 = 2 by decide]
  unfold nu
  split <;> norm_num

end
end HqqPT.Positive

end

-- Twists.Positive
section

/-!
Positive definite comparison as in RankTheory/Analytic.md.
If both factors have residue 3, at least one is coprime to 3 because
their product is squarefree. Put it first to swap with 3 directly.
-/
namespace HqqPT.Positive
open Definite Assembly Theta Finset
open scoped Classical
noncomputable section

variable {a u v t : ℕ}

theorem constant_sign : Constancy := by
  intro n hs hn x y hx hy he
  rcases hn with h | h
  · exact product_one hs h hx hy (he h)
  · exact product_three hs h hx hy

theorem scale_pos (a : ℕ) : 0 < scale a := by unfold scale; split <;> decide

private theorem proportional (hu : Squarefree u) (ho : Odd u) (hv : Squarefree v)
    (ha : a = 1 ∨ a = 3) (ht : t = 1 ∨ t = 3) (hm : (a*u) % 8 = t) (h8 : v % 8 = t) :
    coeff a u v = coeff a u t * A v := by
  have h := form_series hu ho ha
  rw [hm] at h
  have hr := form_series (u := 1) (by simp) (by decide) ht
  have htt : t % 8 = t := by omega
  rw [mul_one,htt] at hr
  have he : coeff t 1 t * coeff a u v = coeff a u t * coeff t 1 v := by
    have hc : (↑(coeff t 1 t * coeff a u v) : ℂ) = ↑(coeff a u t * coeff t 1 v) := by
      rw [Int.cast_mul,Int.cast_mul]
      exact Series.proportional ht h hr v
    exact_mod_cast hc
  have hst : Squarefree t := by
    rcases ht with rfl | rfl
    · simp
    · exact (show Nat.Prime 3 by decide).squarefree
  rw [coeff_ref hst ht htt,A_small ht,mul_one,coeff_ref hv ht h8] at he
  apply mul_left_cancel₀ (scale_pos t).ne'
  rw [he,mul_left_comm (coeff a u t)]

private theorem lead_one (hu : Squarefree u) (ha : a = 1 ∨ a = 3) (h8 : u % 8 = a) :
    |coeff a u 1| = scale a * |A u| := by
  have hs : Squarefree (u*1) := by simpa using hu
  rw [coeff_swap constant_sign hs ha (by simpa using h8),coeff_ref hu ha h8,abs_mul,
    abs_of_pos (scale_pos a)]

private theorem times_three (hu : Squarefree u) (hv : Squarefree v)
    (h : u % 8 = 3) (k : v % 8 = 3) :
    coeff 1 u v = coeff 1 u 3 * A v :=
  proportional hu (Nat.odd_iff.mpr (by omega)) hv (Or.inl rfl)
    (Or.inr rfl) (by rwa [one_mul]) k

private theorem coprime_three (hs : Squarefree (u*v)) (hu : u % 8 = 3) (hv : v % 8 = 3)
    (hn : ¬ 3 ∣ u) : |coeff 1 u v| = scale 1 * 4 * |A u| * |A v| := by
  have hp : Nat.Prime 3 := by decide
  obtain ⟨su,sv⟩ := (Nat.squarefree_mul (Nat.coprime_of_squarefree_mul hs)).mp hs
  have h3 : Squarefree (u*3) :=
    (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hn).symm).mpr ⟨su,hp.squarefree⟩
  have he : (u*3) % 8 = 1 := by rw [Nat.mul_mod,hu]
  rw [times_three su sv hu hv,abs_mul,coeff_swap constant_sign h3 (Or.inl rfl) he,
    times_three hp.squarefree su (by decide) hu,abs_mul,lead_nine]

private theorem both_three (hs : Squarefree (u*v)) (hu : u % 8 = 3) (hv : v % 8 = 3) :
    |coeff 1 u v| = scale 1 * 4 * |A u| * |A v| := by
  by_cases hd : 3 ∣ u
  · have hn : ¬ 3 ∣ v := fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
      hd h (Nat.coprime_of_squarefree_mul hs)
    have he : (u*v) % 8 = 1 := by rw [Nat.mul_mod,hu,hv]
    have hs' : Squarefree (v*u) := by rwa [mul_comm]
    rw [coeff_swap constant_sign hs (Or.inl rfl) he,coprime_three hs' hv hu hn]
    ring
  exact coprime_three hs hu hv hd

private theorem right_one (hs : Squarefree (u*v)) (ha : a = 1 ∨ a = 3)
    (h8 : (u*v) % 8 = a) (hv : v % 8 = 1) :
    |coeff a u v| = scale a * |A u| * |A v| := by
  have hu8 : u % 8 = a := by simpa [Nat.mul_mod u v 8,hv] using h8
  have ho := odd_l ha h8
  have he : a*u % 8 = 1 := by rw [← hv,residue_mul (m := v) ho,h8]
  obtain ⟨hu,hv'⟩ := (Nat.squarefree_mul (Nat.coprime_of_squarefree_mul hs)).mp hs
  rw [proportional hu ho hv' ha (Or.inl rfl) he hv,abs_mul,lead_one hu ha hu8]

private theorem split_abs (hs : Squarefree (u*v)) (ha : a = 1 ∨ a = 3)
    (h8 : (u*v) % 8 = a) :
    |coeff a u v| = scale a * |splitValue u v| := by
  have ho := odd_l ha h8
  have hv := odd_l (u := v) (v := u) ha (by rw [mul_comm]; exact h8)
  have hu8 : u % 8 = a*v % 8 := by
    have h := residue_mul (m := u) hv
    rwa [mul_comm v u,h8] at h
  have hres : a*u % 8 = v % 8 := by rw [← h8]; exact (residue_mul ho).symm
  have hu' : Squarefree u := hs.squarefree_of_dvd (dvd_mul_right _ _)
  rcases odd_mod8 hv with h | h | h
  · rw [right_one hs ha h8 h]
    have he : u % 8 = a := by rw [hu8,Nat.mul_mod a v,h]; rcases ha with rfl | rfl <;> decide
    rcases ha with rfl | rfl <;> simp [splitValue,h,he,abs_mul,mul_assoc]
  · rcases ha with rfl | rfl
    · have he : u % 8 = 3 := by rw [hu8,one_mul,h]
      rw [both_three hs he h]
      norm_num [splitValue,h,he,abs_mul,mul_assoc]
    · have he : u % 8 = 1 := by rw [hu8,Nat.mul_mod 3 v,h]
      have hs' : Squarefree (v*u) := by rwa [mul_comm]
      rw [coeff_swap constant_sign hs (Or.inr rfl) h8,
        right_one hs' (Or.inr rfl) (by rwa [mul_comm]) he]
      simp [splitValue,h,he,abs_mul]
      <;> ring
  · have hh := form_series hu' ho ha
    rw [hres] at hh
    have hc : (coeff a u v : ℂ) = 0 := Series.vanish h hh v
    have hzero := Int.cast_eq_zero.mp hc
    have h₁ : v % 8 ≠ 1 := by omega
    have h₃ : v % 8 ≠ 3 := by omega
    simp [hzero,splitValue,h₁,h₃]

theorem definite_split : DefiniteSplit := by
  intro u v hs h8 _ _
  have h := split_abs (a := (u*v) % 8) hs h8 rfl
  rw [coeff_weighted (a := (u*v) % 8) hs h8 rfl,abs_mul,abs_of_pos (scale_pos _)] at h
  exact abs_eq_abs.mp (mul_left_cancel₀ (scale_pos ((u*v) % 8)).ne' h)

end
end HqqPT.Positive

end
