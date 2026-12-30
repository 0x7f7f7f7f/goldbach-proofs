import Conjectures.EdgePublic.GeoSmoothToCapCount.PhaseWeights

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def directional (t : ℝ) (j : Fin (d+1)) (x y : S d) :=
  Q t (d+1) x y * (t + Complex.I * (co x j - co y j))

lemma cancelQ (ht : 0 < t) (x y : S d) (n : ℕ) :
    Q t n x y = Q t (n+1) x y * denom t x y := by
  unfold Q
  rw [pow_succ]
  have hn := denpos ht x y
  field_simp

lemma directionalPSD (ht : 0 < t) (j : Fin (d+1)) : PSD (directional (d:=d) t j) := by
  apply PSD.change (H := fun x y => ((1 / (2 * t):ℝ):ℂ) *
    (Q t (d+1) x y * (2 * t * (t + Complex.I * (co x j - co y j)) - denom t x y / 2)
       + ((1 / 2:ℝ):ℂ) * Q t d x y))
  · apply PSD.scale
    · apply PSD.plus
      · exact fun f => tiltPSD ht j f
      · apply PSD.scale
        · exact fun f => QPSD ht d f
        norm_num
    positivity
  intro x y
  rw [cancelQ ht x y d, directional]
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring

lemma PSD.flip (h : PSD H) : PSD (fun x y => H y x) := by
  intro U _ f
  exact (h f).transpose

lemma PSD.weight (h : PSD H) (w : X → ℝ) :
    PSD (fun x y => H x y * (w x * (w y:ℂ))) := by
  apply PSD.times
  · exact @h
  have aux : PSD (fun x y => star (w x : ℂ) * w y) := PSD.point (fun x => (w x:ℂ))
  simp only [Complex.star_def, Complex.conj_ofReal] at aux
  exact @aux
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


def offset (z : S d) (j : Fin (d+1)) (x : S d) : ℝ := x.val j - z.val j
def compTerm (t u : ℝ) (z : S d) (j : Fin (d+1)) (x y : S d) : ℂ :=
  2 * (offset z j x : ℂ) * offset z j y + 2 * (u:ℂ)^2 +
    Complex.I * (u / (t:ℂ)) * ((offset z j x : ℂ)^2 - (offset z j y : ℂ)^2) * 2

lemma compPSD (ht : 0 < t) (u : ℝ) (z : S d) (j : Fin (d+1)) :
    PSD (fun x y => Q t (d+1) x y * compTerm t u z j x y) := by
  apply PSD.change (H := fun x y => ((1 / t:ℝ):ℂ) *
    (directional t j x y * (((offset z j x + u:ℝ):ℂ) * ((offset z j y + u:ℝ):ℂ)) +
     directional t j y x * (((offset z j x - u:ℝ):ℂ) * ((offset z j y - u:ℝ):ℂ))))
  · apply PSD.scale
    · apply PSD.plus
      · refine PSD.weight (H := directional t j) ?_ (fun x => offset z j x + u)
        exact fun f => directionalPSD ht j f
      · refine PSD.weight (H := fun x y => directional t j y x) ?_ (fun x => offset z j x - u)
        apply PSD.flip (H := directional t j)
        exact fun f => directionalPSD ht j f
    positivity
  intro x y
  have sy : Q t (d+1) y x = Q t (d+1) x y := by unfold Q denom; rw [dist_comm]
  unfold directional compTerm co offset
  rw [sy]
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring

lemma offsetSq (x z : S d) :
    ∑ j, (offset z j x : ℂ)^2 = (dist x z:ℂ)^2 := by
  have h : dist x z ^ 2 = ∑ i, (x.val i - z.val i) ^ 2 := by
    change dist (toE x.val) (toE z.val) ^ 2 = _
    rw [dist_toE_eq_chord, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← Complex.ofReal_pow, h, Complex.ofReal_sum]
  simp only [offset, Complex.ofReal_pow]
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


lemma crossDist (x y z : S d) :
    ∑ j, 2 * (offset z j x:ℂ) * offset z j y =
      (dist x z:ℂ)^2 + (dist y z:ℂ)^2 - (dist x y:ℂ)^2 := by
  rw [← offsetSq, ← offsetSq, ← offsetSq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold offset
  push_cast
  ring

lemma sumComp (t u : ℝ) (x y z : S d) :
    ∑ j, compTerm t u z j x y =
      (dist x z:ℂ)^2 + (dist y z:ℂ)^2 - (dist x y:ℂ)^2 + (d+1:ℂ) * (2 * (u:ℂ)^2) +
      Complex.I * (u / (t:ℂ)) * ((dist x z:ℂ)^2 - (dist y z:ℂ)^2) * 2 := by
  unfold compTerm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, crossDist, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, offsetSq, offsetSq]

def smooth (B : ℝ) (z x : S d) : ℂ := (B:ℂ)^2 + (dist x z:ℂ)^2
def massGap (d : ℕ) (B t u : ℝ) := 2 * B^2 - t^2 - (d+1:ℝ) * (2*u^2)
lemma phaseExpand (B t u : ℝ) (x y z : S d) :
    (∑ j, compTerm t u z j x y) + denom t x y + massGap d B t u =
      (1 + 2 * (u:ℂ) / t * Complex.I) * smooth B z x +
      (1 - 2 * (u:ℂ) / t * Complex.I) * smooth B z y := by
  rw [sumComp]
  unfold denom smooth massGap
  push_cast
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


def phase (a b : ℝ) (r s : ℂ) := ((a:ℂ) + b * Complex.I) * r + ((a:ℂ) - b * Complex.I) * s

lemma linearPSD (ht : 0 < t) (B u : ℝ) (z : S d) (hg : 0 ≤ massGap d B t u) :
    PSD (fun x y => Q t (d+1) x y * phase 1 (2 * u / t) (smooth B z x) (smooth B z y)) := by
  apply PSD.change (H := fun x y =>
    ((∑ j, Q t (d+1) x y * compTerm t u z j x y) + Q t d x y) +
     (massGap d B t u:ℂ) * Q t (d+1) x y)
  · apply PSD.plus
    · apply PSD.plus
      · refine PSD.total Finset.univ (fun j x y => Q t (d+1) x y * compTerm t u z j x y) ?_
        exact fun j _ => compPSD ht u z j
      exact fun f => QPSD ht d f
    apply PSD.scale
    · exact fun f => QPSD ht (d+1) f
    exact hg
  intro x y
  unfold phase
  push_cast
  rw [← phaseExpand, cancelQ ht x y d, ← Finset.mul_sum]
  ring

lemma phasePSD (ht : 0 < t) (B a b : ℝ) (ha : 0 < a) (z : S d)
    (hg : 0 ≤ massGap d B t (t * (b / (2*a)))) :
    PSD (fun x y => Q t (d+1) x y * phase a b (smooth B z x) (smooth B z y)) := by
  let u := t * (b / (2*a))
  apply PSD.change (H := fun x y => (a:ℂ) * (Q t (d+1) x y *
    phase 1 (2*u / t) (smooth B z x) (smooth B z y)))
  · apply PSD.scale
    · exact fun f => linearPSD ht B u z hg f
    exact ha.le
  intro x y
  have h : 2*u / t = b / a := by unfold u; field_simp
  rw [h]
  unfold phase
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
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


lemma splitReal (a b : ℝ) (ha : 0 < a) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ a = 2*r*s ∧ b = r^2-s^2 := by
  let c := Real.sqrt (a^2+b^2)
  have hc : c^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have h₁ : 0 < (c+b) / 2 := by nlinarith [sq_pos_of_pos ha]
  have h₂ : 0 < (c-b) / 2 := by nlinarith [sq_pos_of_pos ha]
  let r := Real.sqrt ((c+b) / 2)
  let s := Real.sqrt ((c-b) / 2)
  have hr : 0 < r := Real.sqrt_pos.mpr h₁
  have hs : 0 < s := Real.sqrt_pos.mpr h₂
  have hr' : r^2 = (c+b) / 2 := Real.sq_sqrt h₁.le
  have hs' : s^2 = (c-b) / 2 := Real.sq_sqrt h₂.le
  refine ⟨r,s,hr,hs,?_,by linarith⟩
  have he : a^2 = (2*r*s)^2 := by rw [mul_pow, mul_pow, hr',hs']; linarith
  nlinarith [show 0 < 2*r*s by positivity]

lemma phaseSplit (r s : ℝ) (x y : ℂ) :
    phase (2*r*s) (r^2-s^2) (x^2) (y^2) =
    phase r (-s) x y * phase s r x y := by
  unfold phase
  push_cast
  linear_combination ((r:ℂ)*s*(x-y)^2) * Complex.I_sq

lemma massBound (d : ℕ) (v : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t B : ℝ, 0 < t → C*t ≤ B → 0 ≤ massGap d B t (t * v) := by
  let C := 1 + (d+1:ℝ) * (2*v^2)
  have hc : 1 ≤ C := by unfold C; exact le_add_of_nonneg_right (by positivity)
  refine ⟨C,hc,?_⟩
  intro t B ht hb
  have he : C * t^2 ≤ B^2 := calc
    _ ≤ (C*t)^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ ≤ _ := by
      have : 0 < C := by linarith
      gcongr
  unfold C at he
  unfold massGap
  nlinarith [sq_nonneg B]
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


def block (m : ℕ) (a b B t : ℝ) (z x y : S d) : ℂ :=
  Q t ((d+1)*m) x y * phase a b (smooth B z x ^ m) (smooth B z y ^ m)

lemma blockTwice (m : ℕ) (r s B t : ℝ) (z x y : S d) :
    block (m*2) (2*r*s) (r^2-s^2) B t z x y =
      block m r (-s) B t z x y * block m s r B t z x y := by
  unfold block
  rw [pow_mul, pow_mul, phaseSplit]
  unfold Q
  rw [← Nat.mul_assoc, pow_mul]
  ring

lemma blockPSD (d k : ℕ) (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t B : ℝ, 0 < t → C*t ≤ B →
      ∀ z : S d, PSD (block (2^k) a b B t z) := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨C,hc,h⟩ := massBound d (b / (2*a))
    refine ⟨C,hc,?_⟩
    intro t B ht hb z
    unfold block
    simp only [pow_zero, Nat.mul_one, pow_one]
    exact fun f => phasePSD ht B a b ha z (h t B ht hb) f
  | succ k ih =>
    obtain ⟨r,s,hr,hs,rfl,rfl⟩ := splitReal a b ha
    obtain ⟨C,hc,h⟩ := ih r (-s) hr
    obtain ⟨E,he,g⟩ := ih s r hs
    refine ⟨max C E,hc.trans (le_max_left _ _),?_⟩
    intro t B ht hb z
    rw [pow_succ]
    apply PSD.change (H := fun x y => block (2^k) r (-s) B t z x y * block (2^k) s r B t z x y)
    · apply PSD.times
      · exact fun f => h t B ht ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le).trans hb) z f
      · exact fun f => g t B ht ((mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le).trans hb) z f
    exact fun x y => (blockTwice _ _ _ _ _ z x y).symm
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


lemma PSD.exp (h : PSD H) : PSD (fun x y => Complex.exp (H x y)) := by
  apply PSD.series (fun n x y => ((1 / n.factorial:ℝ):ℂ) * H x y ^ n)
  · intro n
    apply PSD.scale
    · apply PSD.natPow
      exact @h
    positivity
  intro x y
  rw [Complex.exp_eq_exp_ℂ]
  apply (NormedSpace.expSeries_div_hasSum_exp (H x y)).congr_fun
  intro n
  push_cast
  ring

variable {g : X → X → ℝ}
lemma PSD.log (h : PSD (fun x y => (g x y:ℂ))) (hb : ∀ x y, |g x y| < 1) :
    PSD (fun x y => ((-Real.log (1 - g x y):ℝ):ℂ)) := by
  apply PSD.series (fun n x y => ((1 / ((n:ℝ)+1):ℝ):ℂ) * (g x y:ℂ) ^ (n+1))
  · intro n
    apply PSD.scale
    · apply PSD.natPow
      exact @h
    positivity
  intro x y
  apply (Complex.hasSum_ofReal.mpr (Real.hasSum_pow_div_log_of_abs_lt_one (hb x y))).congr_fun
  intro n
  push_cast
  ring

lemma PSD.binomial (h : PSD (fun x y => (g x y:ℂ))) (hb : ∀ x y, |g x y| < 1) (hs : 0 ≤ s) :
    PSD (fun x y => (((1 - g x y)^(-s):ℝ):ℂ)) := by
  apply PSD.change (H := fun x y => Complex.exp ((s:ℂ) * ((-Real.log (1 - g x y):ℝ):ℂ)))
  · apply PSD.exp
    apply PSD.scale
    · exact fun f => PSD.log (g:=g) h hb f
    exact hs
  intro x y
  rw [Real.rpow_def_of_pos (sub_pos.mpr ((le_abs_self _).trans_lt (hb x y)))]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, show s * -Real.log (1-g x y) = _ from
    (by ring : s * -Real.log (1-g x y) = Real.log (1-g x y) * -s)]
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


def cosRad (t : ℝ) (x y : S d) := (1 - dist x y ^ 2 / 2) / radius t
def powK (t s : ℝ) (x y : S d) := (t^2 + dist x y ^ 2) ^ (-s)

lemma cosRad_co (t : ℝ) (x y : S d) :
    (cosRad t x y:ℂ) = dot (co x) (co y) / radius t := by
  unfold cosRad
  push_cast
  rw [coDist]
  ring

lemma cosRadLT (ht : 0 < t) (x y : S d) : |cosRad t x y| < 1 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, cosRad_co]
  exact radiusLT ht x y

lemma cosRadPSD (ht : 0 < t) : PSD (fun x y : S d => (cosRad t x y:ℂ)) := by
  apply PSD.change (H := fun x y => ((1 / radius t:ℝ):ℂ) * dot (co x) (co y))
  · apply PSD.scale
    · exact fun f => dotcoPSD d f
    have h := radiusGT ht
    apply one_div_nonneg.mpr
    linarith
  intro x y
  rw [cosRad_co]
  push_cast
  ring

lemma powKPSD (ht : 0 < t) (hs : 0 ≤ s) : PSD (fun x y : S d => (powK t s x y:ℂ)) := by
  have hp : 0 < radius t := lt_trans zero_lt_one (radiusGT ht)
  apply PSD.change (H := fun x y =>
    (((2 * radius t)^(-s):ℝ):ℂ) * (((1 - cosRad t x y)^(-s):ℝ):ℂ))
  · apply PSD.scale
    · apply PSD.binomial
      · exact fun f => cosRadPSD ht f
      · exact cosRadLT ht
      exact hs
    positivity
  intro x y
  rw [← Complex.ofReal_mul, ← Real.mul_rpow (by positivity)
    (sub_nonneg.mpr ((le_abs_self _).trans (cosRadLT ht x y).le))]
  unfold powK
  have he : 2 * radius t * (1 - cosRad t x y) = t^2 + dist x y ^ 2 := by
    unfold cosRad
    field_simp
    unfold radius
    ring
  rw [he]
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


def weight (m : ℕ) (B : ℝ) (z x : S d) := 1 / (B^2 + dist x z ^ 2) ^ m
def locK (m : ℕ) (s B t : ℝ) (z x y : S d) :=
  powK t s x y * (weight m B z x + weight m B z y)

lemma weightedDen (m : ℕ) {B : ℝ} (hB : 0 < B) (z x : S d) :
    smooth B z x ^ m * weight m B z x = (1:ℂ) := by
  unfold weight smooth
  have hn : (B^2 + dist x z ^ 2)^m ≠ 0 := by positivity
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, mul_one_div, div_self hn, Complex.ofReal_one]

lemma powKQ (ht : 0 < t) (x y : S d) (n : ℕ) (s : ℝ) :
    (powK t s x y:ℂ) = Q t n x y * (powK t (s-n) x y:ℂ) := by
  have hp : 0 < t^2 + dist x y ^ 2 := by positivity
  unfold powK Q denom
  rw [show -s = -(n:ℝ) + -(s - n) by ring, Real.rpow_add hp, Real.rpow_neg hp.le,
      Real.rpow_natCast]
  push_cast
  rw [one_div]

lemma localFormula (m : ℕ) (s : ℝ) {B : ℝ} (hB : 0 < B) (ht : 0 < t) (z x y : S d) :
    block m 1 0 B t z x y * (weight m B z x * (weight m B z y:ℂ)) *
      (powK t (s-((d+1)*m:ℕ)) x y:ℂ) = locK m s B t z x y := by
  unfold block phase locK
  rw [Complex.ofReal_mul, Complex.ofReal_add, powKQ ht x y ((d+1)*m) s,
      Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, one_mul, one_mul]
  let c := Q t ((d+1)*m) x y * (powK t (s-((d+1)*m:ℕ)) x y:ℂ)
  linear_combination c * weight m B z y * weightedDen m hB z x +
    c * weight m B z x * weightedDen m hB z y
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


theorem localPSD (d k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t B s : ℝ, 0 < t → C*t ≤ B → (((d+1)*2^k:ℕ):ℝ) ≤ s →
      ∀ z : S d, PSD (fun x y => (locK (2^k) s B t z x y:ℂ)) := by
  obtain ⟨C,hc,h⟩ := blockPSD d k 1 0 one_pos
  refine ⟨C,hc,?_⟩
  intro t B s ht hb hs z
  have hc' : 0 < C := by linarith
  have hp : 0 < B := (mul_pos hc' ht).trans_le hb
  apply PSD.change (H := fun x y =>
    block (2^k) 1 0 B t z x y * (weight (2^k) B z x * (weight (2^k) B z y:ℂ)) *
      (powK t (s-((d+1)*2^k:ℕ)) x y:ℂ))
  · apply PSD.times
    · refine PSD.weight (H := block (2^k) 1 0 B t z) ?_ (weight (2^k) B z)
      exact fun f => h t B ht hb z f
    exact fun f => powKPSD ht (sub_nonneg.mpr hs) f
  exact fun x y => localFormula (2^k) s hp ht z x y
end CapScale
end
