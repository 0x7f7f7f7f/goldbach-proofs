import Conjectures.EdgePublic.GeoSmoothToCapCount.Contact

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}

def PSD (H : X → X → ℂ) : Prop :=
  ∀ {U : Type} [Fintype U] (x : U → X), (Matrix.of fun i j => H (x i) (x j)).PosSemidef

lemma PSD.plus (h : PSD H) (k : PSD J) : PSD (fun x y => H x y + J x y) :=
  fun x => (h x).add (k x)

lemma PSD.times (h : PSD H) (k : PSD J) : PSD (fun x y => H x y * J x y) :=
  fun x => (h x).hadamard (k x)

lemma PSD.scale (h : PSD H) (ht : 0 ≤ t) : PSD (fun x y => (t:ℂ) * H x y) :=
  fun x => (h x).smul (show (0:ℂ) ≤ t by exact_mod_cast ht)

lemma PSD.point (f : X → ℂ) : PSD (fun x y => star (f x) * f y) :=
  fun x => Matrix.posSemidef_vecMulVec_star_self (f ∘ x)

lemma PSD.total {α : Type} (T : Finset α) (g : α → X → X → ℂ)
    (h : ∀ a ∈ T, PSD (g a)) : PSD (fun x y => ∑ a ∈ T, g a x y) := by
  intro U _ x
  convert Matrix.posSemidef_sum T (x := fun a => Matrix.of fun i j => g a (x i) (x j))
    (fun a ha => h a ha x) using 1
  ext i j
  rw [Matrix.sum_apply]
  rfl

lemma PSD.series (g : ℕ → X → X → ℂ)
    (h : ∀ n, PSD (g n)) (hs : ∀ x y, HasSum (fun n => g n x y) (H x y)) : PSD H := by
  intro U _ x
  refine PosSemidef.of_hasSum (L := .unconditional ℕ) (f := fun n => Matrix.of fun i j => g n (x i) (x j)) ?_ (fun n => h n x)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [Matrix.sum_apply, Matrix.of_apply]
  exact hs (x i) (x j)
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
abbrev Vec (D : ℕ) := Fin D → ℂ

def dot (a b : Vec D) := ∑ i, star (a i) * b i
def stepA (a z : Vec D) (b : ℂ) (j : Fin D) : Vec D :=
  fun i => a i * z j + if i = j then b else 0

variable (x y a c : Vec D) (b e : ℂ) (j : Fin D)

lemma dotstep :
    dot (stepA a x b j) (stepA c y e j) =
    dot a c * (star (x j) * y j) + star (a j) * star (x j) * e + star b * c j * y j + star b * e := by
  unfold dot stepA
  simp only [star_add, star_mul, apply_ite star, star_zero, add_mul, mul_add, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_mul]
  have aux : ∑ i, star (x j) * star (a i) * (c i * y j) =
       ∑ i, star (a i) * c i * (star (x j) * y j) := Finset.sum_congr rfl fun _ _ => by ring
  rw [aux]
  ring

lemma dotstepL :
    dot x (stepA c y e j) = dot x c * y j + star (x j) * e := by
  unfold dot stepA
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← mul_assoc, ← Finset.sum_mul]

lemma dotstepR :
    dot (stepA a x b j) y = star (x j) * dot a y + star b * y j := by
  unfold dot stepA
  simp only [star_add, star_mul, apply_ite star, star_zero, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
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


def mixed (x y a c : Vec D) (b e : ℂ) :=
  dot a (star x) * e + star b * dot (star y) c
variable (x y a c : Vec D) (b e : ℂ)
lemma sumdot :
    ∑ j, dot (stepA a x b j) (stepA c y e j) =
    dot a c * dot x y + mixed x y a c b e + D * star b * e := by
  simp only [dotstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mixed]
  unfold dot
  simp only [Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum]
  have h : ∑ j, star b * c j * y j = ∑ j, star b * (y j * c j) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

lemma summixed :
    ∑ j, mixed x y (stepA a x b j) (stepA c y e j) (b * x j) (e * y j) =
      (mixed x y a c b e + 2 * star b * e) * dot x y := by
  unfold mixed
  simp only [dotstepR, dotstepL, Pi.star_apply, star_star, star_mul]
  rw [show dot x y = ∑ i, star (x i) * y i from rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma sumbeta :
    ∑ j, star (b * x j) * (e * y j) = star b * e * dot x y := by
  rw [show dot x y = ∑ i, star (x i) * y i from rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [star_mul]; ring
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


def polar (n : ℕ) (x y a c : Vec D) (b e : ℂ) : ℂ :=
  dot a c * dot x y ^ n + (mixed x y a c b e + (D + (n:ℂ) - 1) * (star b * e)) * n * dot x y ^ (n - 1)

lemma polarstep (n : ℕ) (x y a c : Vec D) (b e : ℂ) :
    polar (n+1) x y a c b e = ∑ j, polar n x y (stepA a x b j) (stepA c y e j)
       (b * x j) (e * y j) := by
  unfold polar
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sumdot, summixed, sumbeta]
  cases n with
  | zero => simp; ring
  | succ n =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

lemma polarPSD (n : ℕ) (z a : X → Vec D) (b : X → ℂ) :
    PSD (fun x y => polar n (z x) (z y) (a x) (a y) (b x) (b y)) := by
  induction n generalizing a b with
  | zero =>
    simp only [polar, pow_zero, Nat.cast_zero, mul_zero, zero_mul, mul_one, add_zero]
    exact PSD.total Finset.univ (fun j x y => star (a x j) * a y j)
      (fun j _ => PSD.point fun x => a x j)
  | succ n ih =>
    simp only [polarstep n]
    exact PSD.total Finset.univ
      (fun j x y => polar n (z x) (z y) (stepA (a x) (z x) (b x) j)
        (stepA (a y) (z y) (b y) j) (b x * z x j) (b y * z y j))
      (fun j _ => ih (fun x => stepA (a x) (z x) (b x) j) (fun x => b x * z x j))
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


def wt (d n : ℕ) (L : ℝ) : ℝ := (n+d).choose d / L^n
def coef (d n : ℕ) (L : ℝ) : ℝ := L / (n + (d:ℝ))

variable {L : ℝ}
lemma wtsucc (n d : ℕ) (hL : 0 < L) :
    wt d (n+1) L * (n + 1 : ℝ) * coef d (n+1) L = wt d n L := by
  have h := Nat.choose_mul_succ_eq (n+d) d
  rw [show n+d+1-d=n+1 by omega] at h
  unfold wt coef
  rw [show n+1+d=n+d+1 by omega, pow_succ]
  push_cast
  field_simp
  have e : (((n+d).choose d : ℝ)) * (n+d+1) = (((n+d+1).choose d : ℝ)) * (n+1) := by
    exact_mod_cast h
  linarith only [e]

lemma coeffix (n d : ℕ) (L : ℝ) :
    ((d:ℂ) + 1 + (n + 1) - 1) * (coef d (n+1) L : ℂ) = L := by
  unfold coef
  push_cast
  have hp : (n:ℂ) + 1 + d ≠ 0 := by exact_mod_cast (show n+1+d ≠ 0 by omega)
  rw [show (d:ℂ) + 1 + (n + 1) - 1 = n + 1 + d by ring]
  field_simp

lemma mixedmul (x y a c : Vec D) (b e : ℂ) (r : ℝ) :
    mixed x y a c (r*b) (r*e) = (r:ℂ) * mixed x y a c b e := by
  simp only [mixed, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring
end CapScale
end
