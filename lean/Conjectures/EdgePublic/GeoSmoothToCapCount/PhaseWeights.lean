import Conjectures.EdgePublic.GeoSmoothToCapCount.TangentGram

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def tailG (n : ℕ) (L : ℝ) (x y a c : Vec (d+1)) (b e : ℂ) :=
  (wt d n L : ℂ) * (mixed x y a c (coef d n L*b) (coef d n L*e) +
    ((d:ℂ)+1+n-1) * (star ((coef d n L : ℂ)*b) * ((coef d n L : ℂ)*e))) * n * dot x y ^ (n-1)

variable {L : ℝ}
lemma tailstep (n : ℕ) (hL : 0 < L) (x y a c : Vec (d+1)) (b e : ℂ) :
    tailG (n+1) L x y a c b e = (wt d n L:ℂ) * dot x y ^ n * (mixed x y a c b e + L * star b * e) := by
  have hh := congrArg Complex.ofReal (wtsucc n d hL)
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast] at hh
  unfold tailG
  rw [mixedmul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, star_mul, 
    show star (coef d (n+1) L : ℂ) = _ from Complex.conj_ofReal _]
  nth_rw 1 [← hh]
  have he := coeffix n d L
  linear_combination
    ((wt d (n+1) L : ℂ) * (n+1) * coef d (n+1) L * dot x y ^ n * star b * e) * he

lemma wtHasSum (d : ℕ) {u : ℂ} (hu : ‖u / L‖ < 1) :
    HasSum (fun n => (wt d n L:ℂ) * u ^ n) (1 / (1 - u / L) ^ (d+1)) := by
  apply (hasSum_choose_mul_geometric_of_norm_lt_one d hu).congr_fun
  intro n
  unfold wt
  push_cast
  rw [div_pow]
  ring
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable {L : ℝ}
lemma tailHasSum (hL : 0 < L) (x y a c : Vec (d+1)) (b e : ℂ) (hu : ‖dot x y / L‖ < 1) :
    HasSum (fun n => tailG n L x y a c b e)
      (1 / (1 - dot x y / L) ^ (d+1) * (mixed x y a c b e + L * star b * e)) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one, show tailG 0 L x y a c b e = 0 by simp [tailG], sub_zero]
  exact ((wtHasSum d hu).mul_right _).congr_fun fun n => tailstep n hL x y a c b e

lemma coupledPSD (hL : 0 < L) (z a : X → Vec (d+1)) (b : X → ℂ)
    (hu : ∀ x y, ‖dot (z x) (z y) / L‖ < 1) :
    PSD (fun x y => 1 / (1 - dot (z x) (z y) / L) ^ (d+1) *
      (dot (a x) (a y) + mixed (z x) (z y) (a x) (a y) (b x) (b y) + L * star (b x) * b y)) := by
  apply PSD.series (fun n x y => (wt d n L:ℂ) * polar n (z x) (z y) (a x) (a y)
    (coef d n L * b x) (coef d n L * b y))
  · intro n
    apply PSD.scale (t := wt d n L)
    · exact fun f => polarPSD n z a (fun x => coef d n L * b x) f
    unfold wt
    positivity
  intro x y
  rw [add_assoc, mul_add]
  apply (((wtHasSum d (hu x y)).mul_right _).add
    (tailHasSum hL (z x) (z y) (a x) (a y) (b x) (b y) (hu x y))).congr_fun
  intro n
  simp only [polar, tailG, Nat.cast_add, Nat.cast_one]
  ring
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def co (x : S d) : Vec (d+1) := fun j => x.val j
lemma coStar (x : S d) : star (co x) = co x := by
  ext1 j
  exact Complex.conj_ofReal _
lemma coSq (x : S d) : dot (co x) (co x) = 1 := by
  have he := (norm_toE_eq_one_iff x.val).mp (unit x)
  simp only [dot, co, Complex.star_def, Complex.conj_ofReal, ← sq,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, he, Complex.ofReal_one]
lemma coDist (x y : S d) :
    (dist x y : ℂ) ^ 2 = 2 - 2 * dot (co x) (co y) := by
  have h : dist x y ^ 2 = ∑ i, (x.val i - y.val i) ^ 2 := by
    change dist (toE x.val) (toE y.val) ^ 2 = _
    rw [dist_toE_eq_chord, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← Complex.ofReal_pow, h, Complex.ofReal_sum]
  calc
    _ = dot (co x) (co x) + dot (co y) (co y) - 2 * dot (co x) (co y) := by
      simp only [dot, co, Complex.star_def, Complex.conj_ofReal, ← Finset.sum_add_distrib,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
    _ = _ := by rw [coSq, coSq]; ring

lemma coNorm (x y : S d) : ‖dot (co x) (co y)‖ ≤ 1 := by
  have h : dot (co x) (co y) = ((1 - dist x y ^ 2 / 2 : ℝ):ℂ) := by
    push_cast
    linear_combination coDist x y / 2
  rw [h, Complex.norm_real,Real.norm_eq_abs,abs_le]
  have he : dist x y ≤ 2 := sphere_dist_le_two x y
  constructor <;> nlinarith [dist_nonneg (x:=x) (y:=y)]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def radius (t : ℝ) := 1+t^2 / 2
def denom (t : ℝ) (x y : S d) : ℂ := (t:ℂ)^2 + (dist x y:ℂ)^2

def tilt (t : ℝ) (j : Fin (d+1)) (x : S d) : Vec (d+1) :=
  stepA (co x) (fun _ => 1) (Complex.I * t) j
lemma tiltFormula (t : ℝ) (j : Fin (d+1)) (x y : S d) :
    dot (tilt t j x) (tilt t j y) +
    mixed (co x) (co y) (tilt t j x) (tilt t j y) (-1) (-1) +
      radius t * star (-1:ℂ) * (-1) =
    2 * t * (t + Complex.I * (co x j - co y j)) - denom t x y / 2 := by
  unfold tilt mixed
  rw [dotstep, coStar, coStar, dotstepL, dotstepR, coSq, coSq]
  have hx : star (co x j) = co x j := Complex.conj_ofReal _
  have hy : star (co y j) = co y j := Complex.conj_ofReal _
  rw [hx, hy, star_mul, star_neg, star_one,
    show star Complex.I = -Complex.I from Complex.conj_I,
    show star (t:ℂ) = (t:ℂ) from Complex.conj_ofReal _]
  unfold radius denom
  rw [coDist]
  push_cast
  linear_combination -(t:ℂ)^2 * Complex.I_sq

lemma radiusGT (ht : 0 < t) : 1 < radius t := by unfold radius; nlinarith
lemma radiusLT (ht : 0 < t) (x y : S d) : ‖dot (co x) (co y) / radius t‖ < 1 := by
  have h := radiusGT ht
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < radius t)]
  exact (div_lt_one (by linarith : 0 < radius t)).mpr ((coNorm x y).trans_lt h)
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


lemma PSD.one : PSD (fun _ _ : X => (1:ℂ)) := by
  have h : PSD (fun _ _ : X => star (1:ℂ) * 1) := fun f => PSD.point (fun _ => 1) f
  simp only [star_one, mul_one] at h
  exact @h
lemma PSD.natPow (h : PSD H) (n : ℕ) : PSD (fun x y => H x y ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact fun f => PSD.one f
  | succ n ih =>
    simp only [pow_succ]
    apply PSD.times
    · exact fun f => ih f
    · exact fun f => h f

lemma dotcoPSD (d : ℕ) : PSD (fun x y : S d => dot (co x) (co y)) := by
  exact PSD.total Finset.univ (fun j x y => star (co x j) * co y j)
    (fun j _ => PSD.point (fun x => co x j))

lemma denpos (ht : 0 < t) (x y : S d) : denom t x y ≠ 0 := by
  unfold denom
  exact_mod_cast (show t^2 + dist x y ^ 2 ≠ 0 by positivity)

lemma denRadius (ht : 0 < t) (x y : S d) :
    denom t x y = (2 * radius t) * (1 - dot (co x) (co y) / radius t) := by
  have hp : 0 < radius t := lt_trans zero_lt_one (radiusGT ht)
  have ne := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [denom, coDist]
  field_simp
  unfold radius
  push_cast
  ring

lemma plainPSD (ht : 0 < t) (n : ℕ) :
    PSD (fun x y : S d => 1 / (1 - dot (co x) (co y) / radius t) ^ (n+1)) := by
  apply PSD.series (fun k x y => (wt n k (radius t):ℂ) * dot (co x) (co y) ^ k)
  · intro k
    apply PSD.scale (t := wt n k (radius t))
    · apply PSD.natPow
      exact fun f => dotcoPSD d f
    have hp : 0 < radius t := lt_trans zero_lt_one (radiusGT ht)
    unfold wt
    positivity
  exact fun x y => wtHasSum n (radiusLT ht x y)
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def Q (t : ℝ) (n : ℕ) (x y : S d) := 1 / (denom t x y) ^ n

lemma scaleQ (ht : 0 < t) (x y : S d) (n : ℕ) :
    Q t n x y = ((1 / (2 * radius t)^n : ℝ):ℂ) *
      (1 / (1 - dot (co x) (co y) / radius t) ^ n) := by
  unfold Q
  rw [denRadius ht, mul_pow, div_mul_eq_div_div, mul_comm]
  push_cast
  ring

lemma PSD.change {g : X → X → ℂ} (h : PSD H) (heq : ∀ x y, H x y = g x y) : PSD g := by
  rw [← show H = g from funext fun x => funext (heq x)]
  exact @h

lemma QPSD (ht : 0 < t) (n : ℕ) : PSD (Q (d:=d) t n) := by
  cases n with
  | zero =>
    unfold Q
    simp only [pow_zero, div_one]
    exact PSD.one
  | succ n =>
    have hp : 0 < radius t := lt_trans zero_lt_one (radiusGT ht)
    apply PSD.change (H := fun x y => ((1 / (2 * radius t)^(n+1) : ℝ):ℂ) *
      (1 / (1 - dot (co x) (co y) / radius t) ^ (n+1)))
    · apply PSD.scale
      · exact fun f => plainPSD ht n f
      positivity
    exact fun x y => (scaleQ ht x y (n+1)).symm

lemma tiltPSD (ht : 0 < t) (j : Fin (d+1)) :
    PSD (fun x y : S d => Q t (d+1) x y *
    (2 * t * (t + Complex.I * (co x j - co y j)) - denom t x y / 2)) := by
  have hp : 0 < radius t := lt_trans zero_lt_one (radiusGT ht)
  have h : PSD (fun x y : S d => 1 / (1 - dot (co x) (co y) / radius t) ^ (d+1) *
      (dot (tilt t j x) (tilt t j y) + mixed (co x) (co y) (tilt t j x) (tilt t j y) (-1) (-1) +
      radius t * star (-1:ℂ) * (-1))) :=
    fun f => coupledPSD hp co (tilt t j) (fun _ => -1) (radiusLT ht) f
  simp only [tiltFormula] at h
  simp only [mul_assoc] at h
  simp only [scaleQ ht, mul_assoc]
  apply PSD.scale
  · exact @h
  positivity
end CapScale
end
