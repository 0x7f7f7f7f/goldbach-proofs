import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneLink
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.PositiveGrid -/
section
/-! # A positive discrete partition of unity at all translations -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open scoped ComplexConjugate

namespace Grid

variable {T : ℕ} [NeZero T]

def index (i j : ZMod T) : ℤ := (i.val:ℤ)-j.val
def node (j : ZMod T) := (j.val:ℝ) / T
def gap (j : ZMod T) (x : ℝ) := x - node j
def packet (j : ZMod T) (x : ℝ) := ∑ i : ZMod T, additive (i.val * gap j x)
def kernel (j : ZMod T) (x : ℝ) := (‖packet j x‖ / (T:ℝ))^2

theorem node_bounds (j : ZMod T) : 0 ≤ node j ∧ node j < 1 := by
  have hp : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  exact ⟨by unfold node;positivity,div_lt_one hp |>.mpr (by exact_mod_cast j.val_lt)⟩

theorem index_ne {i j : ZMod T} (h : i ≠ j) : index i j ≠ 0 :=
  sub_ne_zero.mpr fun he => h (ZMod.val_injective _ (by exact_mod_cast he))

theorem index_bound (i j : ZMod T) : |((index i j:ℤ):ℝ)| < T := by
  have h : |index i j| < (T:ℤ) := by
    have := i.val_lt
    have := j.val_lt
    rw [abs_lt,index]
    omega
  exact_mod_cast h

theorem nonneg (j : ZMod T) (x : ℝ) : 0 ≤ kernel j x := sq_nonneg _

theorem packet_sq (t : ZMod T) (x : ℝ) :
    (T:ℂ)^2 * (kernel t x:ℂ) =
    ∑ i : ZMod T, ∑ j : ZMod T, additive ((index i j:ℝ) * gap t x) := by
  have hp : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  have hh : (T:ℝ)^2*kernel t x = ‖packet t x‖^2 := by
    rw [kernel,div_pow];field_simp
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,hh,
    Complex.sq_norm,← Complex.mul_conj,packet,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [index,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul]
  exact (FreeNumerator.phase_sub _ _).symm

theorem translate (k : ℤ) (x : ℝ) (t : ZMod T) :
    additive ((k:ℝ)*gap t x) =
      additive ((k:ℝ)*x) * ZMod.stdAddChar (t*(-(k:ZMod T))) := by
  have he : t*(-(k:ZMod T)) = ((-(t.val:ℤ)*k:ℤ):ZMod T) := by simp
  rw [he,additive_iff_char,← additive_add,gap,node]
  push_cast
  congr 1
  ring

theorem orthogonal (i j : ZMod T) (x : ℝ) :
    ∑ t : ZMod T, additive ((index i j:ℝ)*gap t x) = if i = j then (T:ℂ) else 0 := by
  simp_rw [translate,← mul_sum,FreeNumerator.char_orthogonal]
  by_cases h : i = j
  · simp [h,index,additive_zero]
  · simp [index,sub_eq_zero,h,Ne.symm h]

theorem mass (T : ℕ) [NeZero T] (x : ℝ) :
    ∑ t : ZMod T, kernel t x = 1 := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (T:ℂ) ≠ 0 by exact_mod_cast NeZero.ne T))
  rw [Complex.ofReal_one,Complex.ofReal_sum,mul_sum]
  simp_rw [packet_sq]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (ZMod T))) (t := (univ : Finset (ZMod T))) (f :=
    fun t j => additive ((index _ j:ℝ) * gap t x))]
  simp [orthogonal,ZMod.card,sq]

theorem val_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i : ZMod T, f i.val = ∑ n ∈ range T, f n :=
  sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective T h)
    (fun n hn => ⟨n,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hn)⟩) (fun _ _ => rfl)

theorem distant (t : ZMod T) (x : ℝ) {δ : ℝ} (hd : 0 < δ)
    (h : δ ≤ |gap t x - (round (gap t x):ℝ)|) :
    kernel t x ≤ 1 / ((T:ℝ)^2*δ^2) := by
  let z := gap t x
  have hp : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  have he : packet t x = ∑ i ∈ range T, FreeNumerator.phase z ^ i := by
    rw [← val_sum]
    exact sum_congr rfl fun i _ => FreeNumerator.phase_nat_mul _ _
  have hg : ‖packet t x‖ * ‖FreeNumerator.phase z - 1‖ ≤ 2 := by
    rw [← norm_mul,he,geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow,FreeNumerator.phase_norm,one_pow,norm_one];norm_num)
  have hc : 4*δ ≤ ‖FreeNumerator.phase z - 1‖ :=
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans (FreeNumerator.chord z)
  have hm : ‖packet t x‖ * δ ≤ 1 := by
    linarith [(mul_le_mul_of_nonneg_left hc (norm_nonneg (packet t x))).trans hg]
  rw [kernel,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_one₀ (mul_nonneg (norm_nonneg _) hd.le) hm (n := 2)
  rw [mul_pow] at hh
  calc
    _ = ‖packet t x‖ ^ 2 * δ^2 * (T:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)

end Grid

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.GridDiscrepancy -/
section
/-! # An error of one nonzero mode for a positive grid weight -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open scoped ComplexConjugate

namespace Grid

variable {T : ℕ} [NeZero T]

variable {α : Type*} {s : Finset α} {x : α → ℝ} {F : α → ℂ} {B : ℝ}

/-- The bound is needed only for nonzero frequencies of absolute value below T. -/
def Modes (s : Finset α) (x : α → ℝ) (F : α → ℂ) (T : ℕ) (B : ℝ) :=
  ∀ k : ℤ, k ≠ 0 → |(k:ℝ)| < T → ‖∑ v ∈ s, F v * additive (k*x v)‖ ≤ B

def part (t i j : ZMod T) (y : ℝ) :=
  additive ((index i j:ℝ)*gap t y) - if i = j then 1 else 0

theorem expand (t : ZMod T) (y : ℝ) :
    (kernel t y:ℂ) * (T:ℂ)^2 - (T:ℂ) = ∑ i, ∑ j, part t i j y := by
  rw [mul_comm,packet_sq]
  simp [part,sum_sub_distrib,ZMod.card]

theorem Modes.bound (h : Modes s x F T B) (hb : 0 ≤ B) (t i j : ZMod T) :
    ‖∑ v ∈ s, F v * part t i j (x v)‖ ≤ B := by
  by_cases he : i = j
  · simpa [he,part,index,additive_zero] using hb
  have hh (v : α) : F v * part t i j (x v) =
      F v * additive ((index i j:ℝ) * x v) * additive (-((index i j:ℝ)*node t)) := by
    rw [part,ite_eq_right he,sub_zero,gap,mul_sub,sub_eq_add_neg,additive_add,mul_assoc]
  simp_rw [hh]
  rw [← sum_mul,norm_mul,additive_norm,mul_one]
  exact h _ (index_ne he) (index_bound _ _)

theorem Modes.error (h : Modes s x F T B) (hb : 0 ≤ B) (t : ZMod T) :
    ‖(∑ v ∈ s, F v * (kernel t (x v):ℂ)) - (∑ v ∈ s, F v)/(T:ℂ)‖ ≤ B := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  have hn : (T:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne T
  have he : ((∑ v ∈ s, F v * (kernel t (x v):ℂ)) - (∑ v ∈ s, F v)/(T:ℂ)) * (T:ℂ)^2 =
      ∑ i, ∑ j, ∑ v ∈ s, F v * part t i j (x v) := by
    rw [sub_mul,show (∑ v ∈ s, F v)/(T:ℂ)*(T:ℂ)^2 = (∑ v ∈ s, F v)*(T:ℂ) by field_simp,
      sum_mul,sum_mul,← sum_sub_distrib]
    simp_rw [mul_assoc,← mul_sub,expand,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  rw [← Complex.norm_natCast,← norm_pow,← norm_mul,he]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum (fun j _ => h.bound hb t i j)))) ?_
  simp [ZMod.card]
  exact le_of_eq (by ring)

theorem Modes.weighted (h : Modes s x F T B) (hb : 0 ≤ B) (t : ZMod T) {C : ℝ}
    (hc : ‖∑ v ∈ s, F v‖ ≤ C) :
    ‖∑ v ∈ s, F v * (kernel t (x v):ℂ)‖ ≤ C/T + B := by
  refine (norm_le_norm_sub_add _ ((∑ v ∈ s, F v)/(T:ℂ))).trans ?_
  rw [norm_div,Complex.norm_natCast,add_comm]
  exact add_le_add (div_le_div_of_nonneg_right hc (by positivity)) (h.error hb t)

theorem Modes.count (h : Modes s x (fun _ => 1) T B) (hb : 0 ≤ B) (t : ZMod T) :
    ∑ v ∈ s, kernel t (x v) ≤ (s.card:ℝ)/T + B := by
  have hh := h.weighted hb t (C := s.card) (by simp)
  simp only [one_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

end Grid

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.GridCells -/
section
/-! # Integral lifts of grid nodes and their nearest complements -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open scoped ComplexConjugate

namespace Grid

variable {T : ℕ} [NeZero T]

abbrev Cell (T : ℕ) := ℤ × ZMod T

def cells (T : ℕ) [NeZero T] (K : ℝ) : Finset (Cell T) := axis K ×ˢ univ

theorem cells_size {K : ℝ} (hk : 1 ≤ K) :
    ((cells T K).card:ℝ) ≤ 3*K*T := by
  rw [cells,card_product,card_univ,ZMod.card,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (axis_size hk) (by positivity)

def label (c : Cell T) : ℤ := (T:ℤ)*c.1 + c.2.val

def center (c : Cell T) : ℝ := c.1 + node c.2

theorem label_real (c : Cell T) : (label c:ℝ) = T * center c := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  simp only [label,center,node,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [mul_add,mul_div_cancel₀ _ ht.ne']

theorem label_inj : Function.Injective (label (T := T)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hm := congrArg (fun z : ℤ => (z:ZMod T)) h
  simp [label] at hm
  subst b
  simp only [label,add_left_inj] at h
  have hn : (T:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne T
  rw [mul_left_cancel₀ hn h]

theorem center_bound {K : ℝ} {c : Cell T} (h : c ∈ cells T K) :
    |center c| ≤ K+1 := by
  obtain ⟨ha,hb⟩ := node_bounds c.2
  exact (abs_add_le ..).trans (add_le_add (mem_axis.mp (mem_product.mp h).1)
    (by rw [abs_of_nonneg ha];exact hb.le))

def nearest (c : Cell T) (x : ℝ) : ℤ := c.1 - round (gap c.2 x)

def residual (t : ZMod T) (x : ℝ) := gap t x - (round (gap t x):ℝ)

omit [NeZero T] in
theorem residual_eq (c : Cell T) (x : ℝ) :
    x + nearest c x - center c = residual c.2 x := by
  simp only [nearest,Int.cast_sub,residual,gap,center]
  ring

omit [NeZero T] in
theorem residual_bound (j : ZMod T) (x : ℝ) : |residual j x| ≤ 1/2 :=
  abs_sub_round _

theorem full_range {K : ℝ} {x : ℝ} {m : ℤ} (h : |x + m| ≤ K-2)
    (j : ZMod T) :
    ∃ n ∈ axis K, nearest (n,j) x = m := by
  let c : Cell T := (m+round (gap j x),j)
  have he : nearest c x = m := by simp [c,nearest]
  refine ⟨c.1,mem_axis.mpr ?_,he⟩
  have hh := residual_bound c.2 x
  rw [← residual_eq,he,center] at hh
  obtain ⟨ha,hb⟩ := node_bounds c.2
  rw [abs_le] at hh h ⊢
  constructor <;> linarith

theorem partition {M α : Type*} [AddCommMonoid M] (K : ℝ)
    (F : α → M) (g : ℤ → α) (hg : Function.Injective g) (x : ℝ)
    (hf : ∀ i, F (g i) ≠ 0 → |x+i| ≤ K-2)
    (j : ZMod T) {s : Finset α} (hs : ∀ i, F (g i) ≠ 0 → g i ∈ s)
    (hr : ∀ a ∈ s, F a ≠ 0 → ∃ i, g i = a) :
    ∑ i ∈ s, F i = ∑ n ∈ axis K, F (g (nearest (n,j) x)) := by
  symm
  refine sum_bij_ne_zero (fun n _ _ => g (nearest (n,j) x))
    (fun _ _ h => hs _ h) ?_ ?_ (fun _ _ _ => rfl)
  · intro a _ _ b _ _ he
    simpa [nearest] using hg he
  · intro a ha hi
    obtain ⟨i,rfl⟩ := hr a ha hi
    obtain ⟨n,hn,he⟩ := full_range (hf _ hi) j
    exact ⟨n,hn,by simpa only [he] using hi,congrArg g he⟩

theorem distribute {α : Type*} (T : ℕ) [NeZero T] (K : ℝ)
    (F : α → ℂ) (g : ℤ → α) (hg : Function.Injective g) (x : ℝ)
    (hf : ∀ i, F (g i) ≠ 0 → |x+i| ≤ K-2)
    {s : Finset α} (hs : ∀ i, F (g i) ≠ 0 → g i ∈ s)
    (hr : ∀ a ∈ s, F a ≠ 0 → ∃ i, g i = a) :
    ∑ i ∈ s, F i =
      ∑ c ∈ cells T K, F (g (nearest c x)) * (kernel c.2 x:ℂ) := by
  rw [cells,sum_product,sum_comm (s := axis K)]
  simp_rw [← sum_mul,← partition K F g hg x hf _ hs hr]
  rw [← mul_sum,← Complex.ofReal_sum,mass,Complex.ofReal_one,mul_one]

end Grid

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.NormalProjection -/
section
/-! # Replacing the complement in a boundary form by its orthogonal projection -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {v w b : Point} {L S R H δ : ℝ} {D : ℤ}

theorem projected_bound (hv : v ≠ 0) (hl : 0 < L) (hlv : L ≤ size v) (hw : size w ≤ R) :
    |position v v w| ≤ 2*R/L := by
  have hp := size_pos hv
  have hn := (sq_pos_of_pos hp).trans_le (size_sq_le v)
  have hr := (size_nonneg _).trans hw
  rw [position,abs_div,abs_of_pos hn]
  calc
    _ ≤ 2 * size v * R / size v ^ 2 :=
      (div_le_div_of_nonneg_right (dot_bound le_rfl hw) hn.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (size_sq_le v))
    _ = 2*R/size v := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hl hlv

theorem transverse (hv : v ≠ 0) (b w : Point) :
    ((dot b w:ℤ):ℝ) - position v v w * ((dot b v:ℤ):ℝ) =
      ((det v b:ℤ):ℝ)*((det v w:ℤ):ℝ) / (dot v v:ℤ) := by
  have hn := (sq_pos_of_pos (size_pos hv)).trans_le (size_sq_le v)
  unfold position
  field_simp
  simp only [dot,det]
  push_cast
  ring

theorem transverse_bound (hv : v ≠ 0) (hl : 0 < L) (hlv : L ≤ size v)
    (hb : size b ≤ H) (hw : det v w = D) :
    |((dot b w:ℤ):ℝ) - position v v w * ((dot b v:ℤ):ℝ)| ≤ 2*H*|(D:ℝ)|/L := by
  have hp := size_pos hv
  have hn := (sq_pos_of_pos hp).trans_le (size_sq_le v)
  have hh := (size_nonneg _).trans hb
  rw [transverse hv,hw,abs_div,abs_mul,abs_of_pos hn]
  calc
    _ ≤ 2*size v*H*|(D:ℝ)|/size v^2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (det_bound le_rfl hb)
        (abs_nonneg _)) hn.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (size_sq_le v))
    _ = 2*H*|(D:ℝ)|/size v := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hl hlv

variable {d T : ℕ} [NeZero d] [NeZero T]

def level (d : ℕ) (v w : Point) := position v v w / d

def lift (d : ℕ) (v w : Point) (m : ℤ) := shift w v ((d:ℤ)*m)

def sample (d : ℕ) (v w : Point) (c : Cell T) :=
  lift d v w (nearest c (level d v w))

theorem lifted_level (hv : primitive v) (w : Point) (m : ℤ) :
    level d v (lift d v w m) = level d v w + m := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [level,lift,position_shift (dot_self_pos hv).ne',Int.cast_mul,Int.cast_natCast,level, add_div,mul_div_cancel_left₀ _ hd]

theorem lift_inj (hv : primitive v) (w : Point) :
    Function.Injective (lift d v w) := by
  intro i j he
  have h := congrArg (level d v) he
  rw [lifted_level hv,lifted_level hv,add_right_inj] at h
  exact_mod_cast h

omit [NeZero T] in
theorem sample_error (hv : primitive v) (w : Point) (c : Cell T) :
    position v v (sample d v w c) - d*center c =
      d * residual c.2 (level d v w) := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [← residual_eq,← lifted_level hv,sample,mul_sub]
  unfold level
  rw [mul_div_cancel₀ _ hd]

omit [NeZero T] in
theorem replacement (hv : primitive v) (hl : 0 < L) (hlv : L ≤ size v)
    (hs : size v ≤ S) (hb : size b ≤ H) (hw : det v w = D)
    {c : Cell T} (he : |residual c.2 (level d v w)| ≤ δ) :
    |((dot b (sample d v w c):ℤ):ℝ) - d * center c * ((dot b v:ℤ):ℝ)| ≤
      2*H*|(D:ℝ)|/L + d*δ*(2*H*S) := by
  have hi : det v (sample d v w c) = D := (shift_det _ _ _).trans hw
  have hh := transverse_bound hv.nonzero hl hlv hb hi
  refine (abs_sub_le _ (position v v (sample d v w c) * ((dot b v:ℤ):ℝ)) _).trans
    (add_le_add hh ?_)
  rw [← sub_mul,sample_error hv,abs_mul,abs_mul,Nat.abs_cast]
  have hp := (abs_nonneg _).trans he
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) (dot_bound hb hs)
    (abs_nonneg _) (by positivity)

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.RoutedColumns -/
section
/-! # An exact finite grid sum for each prescribed residue of the second column -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {d T : ℕ} {D : ℤ} {β : Residue d} {v w : Point} {R K L : ℝ}

def fiber (R : ℝ) (D : ℤ) (β : Residue d) (v : Point) :=
  (square R).filter fun w => det v w = D ∧ red d w = β

def compatible (D : ℤ) (β a : Residue d) := det a β = (D:ZMod d)

theorem necessary (h : w ∈ fiber R D β v) : compatible D β (red d v) := by
  obtain ⟨_,hd,hb⟩ := mem_filter.mp h
  rw [compatible,← hb,red_det,hd]

theorem column_lift_iff [NeZero d] :
    liftAt v (represent β) D d w ↔ det v w = D ∧ red d w = β := by
  rw [liftAt,← ZMod.intCast_eq_intCast_iff,← ZMod.intCast_eq_intCast_iff]
  simp [represent,red,Prod.ext_iff,eq_comm]

structure Route (D : ℤ) (β : Residue d) where
  w : Point → Point
  valid : ∀ v, primitive v →
    det v (w v) = D ∧ red d (w v) = completeRule D (fun _ => β) (red d v)

namespace Route
variable (U : Route D β)

def x (v : Point) := level d v (U.w v)
def atCell (c : Cell T) (v : Point) := sample d v (U.w v) c

theorem at_lift [NeZero d] (hv : primitive v) (ha : compatible D β (red d v)) :
    liftAt v (represent β) D d (U.w v) := by
  unfold compatible at ha
  obtain ⟨hl,hr⟩ := U.valid v hv
  exact column_lift_iff.mpr ⟨hl,by rw [hr,completeRule,ite_eq_left ha]⟩

variable [NeZero d]

def choose (D : ℤ) (β : Residue d) : Route D β :=
  let he := full_rule (fun x hx => rule_det D (fun _ => β) (x := x) hx)
  ⟨he.choose,he.choose_spec⟩

theorem grid_sum (T : ℕ) [NeZero T] (hv : primitive v)
    (hl : 0 < L) (hlv : L ≤ size v) (hk : 2*R/L/d ≤ K-2)
    (ha : compatible D β (red d v))
    (F : Point → ℂ) (hs : ∀ w, det v w = D → red d w = β → F w ≠ 0 → size w ≤ R) :
    ∑ w ∈ fiber R D β v, F w =
      ∑ c ∈ cells T K, F (U.atCell c v) * (kernel c.2 (U.x v):ℂ) := by
  have H := U.at_lift hv ha
  have HH (i : ℤ) : det v (lift d v (U.w v) i) = D ∧ red d (lift d v (U.w v) i) = β :=
    column_lift_iff.mp (lift_translate H i)
  apply distribute T K F (lift d v (U.w v)) (lift_inj hv _) (U.x v)
  · intro i hi
    have hw := hs _ (HH i).1 (HH i).2 hi
    rw [x,← lifted_level hv,level,abs_div,Nat.abs_cast]
    exact (div_le_div_of_nonneg_right (projected_bound hv.nonzero hl hlv hw)
      (by positivity)).trans hk
  · intro i hi
    exact mem_filter.mpr ⟨size_le.mp (hs _ (HH i).1 (HH i).2 hi),HH i⟩
  · intro w hw _
    obtain ⟨i,hi⟩ := lift_progression hv H (column_lift_iff.mpr (mem_filter.mp hw).2)
    exact ⟨i,hi.symm⟩

end Route

end Columns

end Plane

end
end
end Complements
end
