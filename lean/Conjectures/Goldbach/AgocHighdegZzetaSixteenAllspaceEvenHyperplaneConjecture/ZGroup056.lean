import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup054
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup055

-- SPDX-License-Identifier: Apache-2.0

section
-- RowSquare
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable [Fintype (O ⧸ I)] {A B : (O ⧸ I) → ℂ}
variable {W : ℝ}

def table (ρ : Freq) (A B : (O ⧸ I) → ℂ) :=
   ∑ j, ∑ k, A j * B k * ρ (rep I (j*k))

lemma table_cost (he : I = modulus ρ) (h : Period I ρ) (hi : I ≠ 0)
    (ha : ∀ j, ‖A j‖ * I.absNorm ≤ R) (hb : ∀ j, ‖B j‖ * I.absNorm ≤ W) :
    I.absNorm * ‖table ρ A B‖^2 ≤ R^2 * W^2 := by
  have hp : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr (absNorm_pos hi)
  have h₀ := total_sq (A:=A) (R:=R/I.absNorm) fun j => (le_div_iff₀ hp).mpr (ha j)
  have h₁ := total_sq (A:=B) (R:=W/I.absNorm) fun j => (le_div_iff₀ hp).mpr (hb j)
  have hh := (table_sq he h A B).trans (mul_le_mul h₀ (mul_le_mul_of_nonneg_left h₁ hp.le)
    (by positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_left hh hp.le).trans_eq ?_
  field_simp

lemma row_form (he : I = modulus ρ) (h : Period I ρ) (hi : I ≠ 0)
    (ha : ∀ j, ‖A j‖ * I.absNorm ≤ R) (hb : ∀ j, ‖B j‖ * I.absNorm ≤ W)
    (hu : Q ≤ 2*I.absNorm) :
    Q * ‖table ρ A B‖^2 ≤ 2 * (R^2 * W^2) := by
  have hq : (Q:ℝ) ≤ 2*I.absNorm := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg ‖table ρ A B‖), table_cost he h hi ha hb]

end
end Sixteen.Front.Arcs

end

section
-- ShiftBox
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}

def boxavg (I : Ideal O) (n : ℕ) (f : O → ℝ) (u : O) (j : O ⧸ I) :=
  Brun.slice I (rep I j) u n f / (n:ℝ)^8

def smooth (I : Ideal O) (n : ℕ) (f : O → ℝ) (u : O) (j : O ⧸ I) : ℂ :=
  boxavg I n f u j

lemma congruent_rep (I : Ideal O) (j : O ⧸ I) (x : O) :
    congruent I (rep I j) x ↔ Ideal.Quotient.mk I x = j := by
  rw [congruent,←Ideal.Quotient.eq,mk_rep]

lemma avg_nonneg (hf : ∀ x, 0 ≤ f x) (I : Ideal O) (n : ℕ) (u : O) (j : O ⧸ I) :
    0 ≤ boxavg I n f u j := by
  unfold boxavg Brun.slice
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => ite_nonneg (hf _) le_rfl

lemma boxavg_le (h : ∀ x, f x ≤ E*g x) (I : Ideal O) (n : ℕ) (u : O) (j : O ⧸ I) :
    boxavg I n f u j ≤ E * boxavg I n g u j := by
  rw [boxavg,boxavg,Brun.slice,Brun.slice,←mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun a _ => ?_
  split
  · exact h _
  · simp

def Controlled (n : ℕ) (f : O → ℝ) (δ t₀ : ℝ) :=
  ∀ (I : Ideal O), I ≠ 0 → I.absNorm ≤ exp (δ*t₀) → ∀ v, Valid I v →
    ∀ u j, ‖smooth I n f u j‖ * v ≤ 2+13*δ

theorem control (hd : 0 < δ) (hd' : δ ≤ 1/100) :
    ∀ᶠ t₀ : ℝ in atTop, ∀ n : ℕ, exp ((1-δ)*t₀) ≤ n →
      ∀ f : O → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 8*t₀/((dedekindZeta_residue K)⁻¹) * isLarge (threshold δ t₀) x) →
      Controlled n f δ t₀ := by
  filter_upwards [broad hd hd'] with t₀ hh n hn f hf hf' I hi hq v hv u j
  have hc := hh n hn I hi v hv hq (rep I j) u
  have hk := inv_pos.mpr (dedekindZeta_residue_pos K)
  have hnp := (exp_pos _).trans_le hn
  rw [smooth,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (avg_nonneg hf I n u j)]
  refine (mul_le_mul_of_nonneg_right (boxavg_le hf' I n u j) hv.nonneg).trans ?_
  rw [boxavg]
  rw [div_mul_div_comm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hc]

end
end Sixteen.Front.Arcs

end

section
-- PushCells
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}

structure Moves (S U : Finset O) (n : ℕ) (f : O → ℝ) : Prop where
  src : ∀ x, f x ≠ 0 → x ∈ S
  dst : ∀ x, f x ≠ 0 → ∀ a ∈ cubeBase n, x+a ∈ U

lemma Moves.shift (h : Moves S U n f) {a : O} (ha : a ∈ cubeBase n) (F : O → ℂ) :
    ∑ u ∈ U, (f (u-a):ℂ) * F u = ∑ x ∈ S, (f x:ℂ) * F (x+a) := by
  let D := S.filter (fun x => f x ≠ 0)
  have hs : D.image (·+a) ⊆ U := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact h.dst x (mem_filter.mp hx).2 a ha
  have hz : ∀ u ∈ U, u ∉ D.image (·+a) → (f (u-a):ℂ) * F u = 0 := by
    intro u _ hu
    by_cases hx : f (u-a) = 0
    · simp [hx]
    exact (hu (mem_image.mpr ⟨u-a,mem_filter.mpr ⟨h.src _ hx,hx⟩,sub_add_cancel _ _⟩)).elim
  rw [←sum_subset hs hz,sum_image (add_left_injective a).injOn]
  simp only [add_sub_cancel_right]
  exact sum_subset (filter_subset _ _) fun x hx hx' => by
    have he : f x = 0 := by by_contra hn; exact hx' (mem_filter.mpr ⟨hx,hn⟩)
    simp [he]

variable [Fintype (O ⧸ I)]

lemma smooth_repr (I : Ideal O) (n : ℕ) (f : O → ℝ) (u : O) (j : O ⧸ I) :
    smooth I n f u j = 𝔼 a ∈ cubeBase n,
      if Ideal.Quotient.mk I (u-a) = j then (f (u-a):ℂ) else 0 := by
  rw [smooth, boxavg, Brun.slice,expect_eq_sum_div_card (K:=ℂ),cube_card]
  simp only [congruent_rep,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_natCast,Nat.cast_pow,apply_ite Complex.ofReal,Complex.ofReal_zero]

lemma Moves.test (h : Moves S U n f) (F : O → (O ⧸ I) → ℂ) :
    ∑ u ∈ U, ∑ j, smooth I n f u j * F u j =
      𝔼 a ∈ cubeBase n, ∑ x ∈ S, (f x:ℂ) * F (x+a) (Ideal.Quotient.mk I x) := by
  simp_rw [smooth_repr,expect_mul,←expect_sum_comm]
  refine expect_congr rfl fun a ha => ?_
  simpa [ite_mul] using h.shift ha (fun u => F u (Ideal.Quotient.mk I (u-a)))

end
end Sixteen.Front.Arcs

end

section
-- PushTable
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m : ℕ} [Fintype (O ⧸ I)]

def along (U V : Finset O) (f g : O → ℝ) (F : O → ℂ) :=
  ∑ x ∈ U, ∑ y ∈ V, (f x:ℂ) * (g y:ℂ) * F (x*y)

def shape (I : Ideal O) [Fintype (O ⧸ I)] (n m : ℕ) (f g : O → ℝ) (ρ : Freq) (u v : O) :=
  table ρ (smooth I n f u) (smooth I m g v)

def folded (U V : Finset O) (A : O → O → ℂ) (F : O → ℂ) :=
  ∑ u ∈ U, ∑ v ∈ V, A u v * F (u*v)

lemma enroute (n m : ℕ) (f g : O → ℝ) (ρ : Freq) (F : O → ℂ) (u : O) (V : Finset O) :
    ∑ v ∈ V, shape I n m f g ρ u v * F (u*v) =
    ∑ j, smooth I n f u j * ∑ v ∈ V, ∑ k, smooth I m g v k * (ρ (rep I (j*k)) * F (u*v)) := by
  simp only [shape,table,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

lemma Moves.contract (h : Moves S U n f) (h' : Moves T V m g)
    (hp : Period I ρ) (F : O → ℂ) :
    folded U V (shape I n m f g ρ) F =
      𝔼 a ∈ cubeBase n, ∑ x ∈ S, (f x:ℂ) * (𝔼 b ∈ cubeBase m, ∑ y ∈ T,
        (g y:ℂ) * (ρ (x*y) * F ((x+a)*(y+b)))) := by
  rw [folded]
  simp_rw [enroute]
  rw [h.test]
  refine expect_congr rfl fun a _ => sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  rw [h'.test]
  simp only [← map_mul,rep_eval hp]

end
end Sixteen.Front.Arcs

end

section
-- Drift
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m : ℕ} [Fintype (O ⧸ I)]

lemma avg_error {α : Type} {W : Finset α} (hw : W.Nonempty) {F : α → ℂ} {c : ℂ}
    (h : ∀ x ∈ W, ‖c - F x‖ ≤ ε) : ‖c - 𝔼 x ∈ W, F x‖ ≤ ε := by
  have hh := (RCLike.norm_expect_le (K:=ℂ) (s:=W) (f:=fun x => c - F x)).trans
    (expect_le hw h)
  rwa [expect_sub_distrib,expect_const hw] at hh

def weight (S : Finset O) (f : O → ℝ) := ∑ x ∈ S, |f x|

lemma sum_error {F G : O → ℂ}
    (h : ∀ x ∈ S, ‖F x - G x‖ ≤ ε) (f : O → ℝ) :
    ‖(∑ x ∈ S, (f x:ℂ)*F x) - ∑ x ∈ S, (f x:ℂ)*G x‖ ≤ weight S f * ε := by
  rw [←sum_sub_distrib,weight,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

lemma Moves.approx (h : Moves S U n f) (h' : Moves T V m g)
    (hp : Period I ρ) (hn : 0 < n) (hm : 0 < m) {F G : O → ℂ}
    (hw : ∀ x ∈ S, ∀ y ∈ T, ∀ a ∈ cubeBase n, ∀ b ∈ cubeBase m,
      ‖G (x*y) - ρ (x*y) * F ((x+a)*(y+b))‖ ≤ ε) :
    ‖along S T f g G - folded U V (shape I n m f g ρ) F‖ ≤ weight S f * (weight T g * ε) := by
  rw [h.contract h' hp,along]
  simp only [mul_assoc,←mul_sum]
  refine avg_error (card_pos.mp (by rw [cube_card]; positivity)) fun a ha =>
    sum_error (fun x hx => ?_) f
  exact avg_error (card_pos.mp (by rw [cube_card]; positivity)) fun b hb =>
    sum_error (fun y hy => hw x hx y hy a ha b hb) g

end
end Sixteen.Front.Arcs

end

section
-- ShiftRadius
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m : ℕ} [Fintype (O ⧸ I)]

def radius (M Y n m : ℕ) : ℝ :=
  geoConst K * ((M:ℝ)*m + n*((Y:ℝ)+m))

lemma radius_pos (M Y n m : ℕ) : 0 ≤ radius M Y n m :=
  mul_nonneg (geoConst_pos K).le (by positivity)

lemma radius_bound (hx : x ∈ cube K M) (hy : y ∈ cube K Y) {s t : O} (hs : s ∈ cubeBase n)
    (ht : t ∈ cubeBase m) : CMGold.ht (x*y-(x+s)*(y+t)) ≤ radius M Y n m := by
  have h₀ := geoConst_pos K
  have h₁ : CMGold.ht (x*t) ≤ geoConst K * M * m :=
    (ht_mul_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (mem_cube.mp hx)
      h₀.le) (cube_ht ht) (ht_nonneg _) (by positivity))
  have h₂ : CMGold.ht (s*(y+t)) ≤ geoConst K * n * ((Y:ℝ)+m) :=
    (ht_mul_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (cube_ht hs) h₀.le)
      ((ht_add_le _ _).trans (add_le_add (mem_cube.mp hy) (cube_ht ht))) (ht_nonneg _) (by positivity))
  rw [show x*y-(x+s)*(y+t) = -(x*t+s*(y+t)) by ring,ht_neg]
  exact (ht_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold radius;ring))

lemma Moves.character (h : Moves (cube K M) U n f) (h' : Moves (cube K Y) V m g)
    (hp : Period I ρ) (hn : 0 < n) (hm : 0 < m) (hi : I ≠ 0)
    (hz : 0 ≤ Z) (hc : Calm ξ ρ Z) :
    ‖along (cube K M) (cube K Y) f g ξ -
      folded U V (shape I n m f g ρ) (ξ/ρ : Freq)‖ ≤
      weight (cube K M) f * (weight (cube K Y) g * (Z * radius M Y n m)) := by
  exact h.approx h' hp hn hm fun x hx y hy a ha b hb =>
    (hc.variation (hp.norm hi _) _).trans (mul_le_mul_of_nonneg_left
      (radius_bound hx hy ha hb) hz)

end
end Sixteen.Front.Arcs

end

section
-- ArcTail
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}

def grade (ρ : Freq) := Nat.log 2 (modulus ρ).absNorm + 1

lemma grade_low (hi : modulus ρ ≠ 0) : 2^grade ρ ≤ 2*(modulus ρ).absNorm := by
  rw [grade,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (absNorm_pos hi).ne')

lemma grade_high (ρ : Freq) : (modulus ρ).absNorm < 2^grade ρ :=
  Nat.lt_pow_succ_log_self (by decide) _

def fade := (2:ℝ)^((9999:ℝ)/10000)/2

lemma fade_bounds : 0 < fade ∧ fade < 1 := by
  refine ⟨by unfold fade; positivity, (div_lt_one (by norm_num : (0:ℝ)<2)).mpr ?_⟩
  have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (by norm_num : (9999:ℝ)/10000 < 1)
  rwa [Real.rpow_one] at hh

lemma fade_eq (i : ℕ) :
    ((2:ℝ)^i)^((9999:ℝ)/10000) / (2:ℝ)^i = fade^i := by
  rw [fade,div_pow,←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

def expense (R : ℝ) (i : ℕ) := (162*R) * ((i:ℝ)^16 * fade^i)

lemma tail (R : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ B : Finset ℕ, (∀ i ∈ B, N ≤ i) → ∑ i ∈ B, expense R i ≤ ε := by
  have hm : ‖fade‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos fade_bounds.1]; exact fade_bounds.2
  have h : Summable (expense R) :=
    (summable_pow_mul_geometric_of_norm_lt_one 16 hm).mul_left _
  obtain ⟨t,ht⟩ := summable_iff_vanishing_norm.mp h ε he
  refine ⟨t.sup id + 1,fun B hB => ?_⟩
  have hd : Disjoint B t := disjoint_left.mpr fun i hi hi' =>
    (not_lt_of_ge (le_sup (f:=id) hi')) (hB _ hi)
  have hx := ht B hd
  rw [Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans hx.le

end
end Sixteen.Front.Arcs

end

section
-- SparseRows
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}

def actual (n m : ℕ) (f g : O → ℝ) (ρ : Freq) (u v : O) : ℂ :=
  if h : modulus ρ ≠ 0 then
    let _ := finite_res h
    let _ := Fintype.ofFinite (O ⧸ modulus ρ)
    shape (modulus ρ) n m f g ρ u v
  else 0

lemma Controlled.standard (hf : Controlled n f δ t₀) (hd : δ ≤ 1/100)
    (hi : I ≠ 0) (hs : I.absNorm ≤ exp (δ*t₀)) (h : SelScale i)
    (hle : I.absNorm ≤ 2^i) (u : O) (j : O ⧸ I) :
    ‖smooth I n f u j‖ * I.absNorm ≤ 3*(i:ℝ)^4 := by
  have he : I.absNorm ≤ exp (i:ℝ) := by
    rw [←mul_one (i:ℝ),exp_nat_mul]
    have h₂ : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    exact (show (I.absNorm:ℝ) ≤ 2^i by exact_mod_cast hle).trans
      (pow_le_pow_left₀ (by norm_num) h₂ _)
  have h' := (hf I hi hs _ (valid_coarse hi h he) u j).trans (show 2+13*δ ≤ 3 by linarith)
  rw [←mul_div_assoc,div_le_iff₀ (pow_pos (show (0:ℝ) < i by linarith [h.1]) _)] at h'
  exact h'

lemma actual_cost (hf : Controlled n f δ t₀) (hg : Controlled m g δ L) (hd : δ ≤ 1/100)
    (hi : modulus ρ ≠ 0) (hs : (modulus ρ).absNorm ≤ exp (δ*t₀))
    (hs' : (modulus ρ).absNorm ≤ exp (δ*L))
    (h : SelScale (grade ρ)) (u v : O) :
    (2:ℝ)^grade ρ * ‖actual n m f g ρ u v‖^2 ≤ 162 * (grade ρ:ℝ)^16 := by
  let _ := finite_res hi
  let _ := Fintype.ofFinite (O ⧸ modulus ρ)
  have ha := hf.standard hd hi hs h (grade_high ρ).le u
  have hb := hg.standard hd hi hs' h (grade_high ρ).le v
  have he := row_form rfl (period_modulus ρ) hi ha hb (grade_low hi)
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  rw [actual,dite_eq_left hi]
  exact he.trans_eq (by ring)

end
end Sixteen.Front.Arcs

end

section
-- Fading
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}

def isolated (B : Finset Freq) (R : ℝ) :=
  ∀ i : ℕ, ((B.filter (fun ρ => grade ρ = i)).card:ℝ) ≤ R * ((2:ℝ)^i)^((9999:ℝ)/10000)

lemma within_grade (h : isolated B R) {F : Freq → ℂ}
    (hc : ∀ ρ ∈ B, (2:ℝ)^grade ρ * ‖F ρ‖^2 ≤ 162 * (grade ρ:ℝ)^16) (i : ℕ) :
    ∑ ρ ∈ B.filter (fun ρ => grade ρ = i), ‖F ρ‖^2 ≤ expense R i := by
  have hw (ρ) (hρ : ρ ∈ B.filter (fun ρ => grade ρ = i)) :
      ‖F ρ‖^2 ≤ 162*(i:ℝ)^16/2^i := by
    obtain ⟨ht,rfl⟩ := mem_filter.mp hρ
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hc ρ ht
  refine (sum_le_card_nsmul _ _ _ hw).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h i) (by positivity)).trans_eq ?_
  rw [expense,←fade_eq]
  ring

def Closeout (N : ℕ) (R ε : ℝ) :=
  (∀ i : ℕ, N ≤ i → SelScale i) ∧
    ∀ S : Finset ℕ, (∀ i ∈ S, N ≤ i) → ∑ i ∈ S, expense R i ≤ ε

lemma closeout (R : ℝ) (he : 0 < ε) : ∃ N, Closeout N R ε := by
  obtain ⟨N,hN⟩ := tail R he
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R:=ℝ) : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually selScale_eventually)
  exact ⟨max N M,fun i hi => hM i (le_trans (le_max_right _ _) hi),
    fun S hs => hN S fun i hi => le_trans (le_max_left _ _) (hs i hi)⟩

lemma Closeout.sum (hh : Closeout N R ε) (h : isolated B R)
    (hb : ∀ ρ ∈ B, N ≤ grade ρ) {F : Freq → ℂ}
    (hc : ∀ ρ ∈ B, SelScale (grade ρ) →
       (2:ℝ)^grade ρ * ‖F ρ‖^2 ≤ 162 * (grade ρ:ℝ)^16) :
    ∑ ρ ∈ B, ‖F ρ‖^2 ≤ ε := by
  have hm : ∀ ρ ∈ B, grade ρ ∈ B.image grade := fun _ hρ => mem_image_of_mem _ hρ
  rw [←sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum fun i _ => within_grade h
    (fun ρ hρ => hc ρ hρ (hh.1 _ (hb _ hρ))) i).trans (hh.2 _ ?_)
  intro i hi
  obtain ⟨ρ,hρ,rfl⟩ := mem_image.mp hi
  exact hb ρ hρ

end
end Sixteen.Front.Arcs

end

section
-- FiberPhase
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}
variable {P : ℕ} {D : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {θ f g : Freq} {ρ : AddChar G ℂ → Freq} {H Q B : ℕ} {R : ℝ}

def act (z : O) (f : Freq) : Freq := f.compAddMonoidHom (AddMonoidHom.mulLeft z)

lemma act_eval (z : O) (f : Freq) (x : O) : act z f x = f (z*x) := rfl

lemma act_finite (z : O) (hf : FinitePhase Q f) : FinitePhase Q (act z f) := by
  obtain ⟨I,hI,hq,h⟩ := hf
  exact ⟨I,hI,hq,fun x y hxy => h _ _
    (show z*x-z*y ∈ I by rw [← mul_sub]; exact I.mul_mem_left _ hxy)⟩

lemma descends (h : act z f = 1) :
    ∃ ψ : AddChar (QMod z) ℂ, ∀ x, ψ (qModMk z x) = f x := by
  choose r hr using qModMk_surjective z
  have he (x : O) : f (r (qModMk z x)) = f x := by
    obtain ⟨a,ha⟩ := qModMk_eq_iff.mp (hr (qModMk z x))
    rw [sub_eq_iff_eq_add.mp ha,AddChar.map_add_eq_mul,←act_eval,h,one_apply,one_mul]
  refine ⟨⟨fun x => f (r x),?_,?_⟩,he⟩
  · simpa using he 0
  intro a b
  simpa only [map_add,hr,AddChar.map_add_eq_mul] using he (r a+r b)

lemma fiber_bound (hz : z ≠ 0) (hi : Set.InjOn ρ (s:Set (AddChar G ℂ))) (ξ : AddChar G ℂ) :
    (s.filter fun η => act z (ρ η) = act z (ρ ξ)).card ≤ nrm z := by
  let _ := fintypeQMod hz
  let t := s.filter fun η => act z (ρ η) = act z (ρ ξ)
  have h (i : t) : act z (ρ i.val / ρ ξ) = 1 := by
    have hi := (mem_filter.mp i.property).2
    have h₁ : act z (ρ i.val / ρ ξ) = act z (ρ i.val) / act z (ρ ξ) := by
      ext x; rw [act_eval,AddChar.div_apply',AddChar.div_apply']; rfl
    rw [h₁,hi,div_self']
  choose ψ hψ using fun i => descends (h i)
  have hu : Function.Injective ψ := by
    intro i j he
    have hh : ρ i.val / ρ ξ = ρ j.val / ρ ξ := by
      ext x; rw [← hψ i,← hψ j,he]
    exact Subtype.ext (hi (mem_filter.mp i.property).1 (mem_filter.mp j.property).1
      (div_left_inj.mp hh))
  have hh := Fintype.card_le_of_injective ψ hu
  rwa [Fintype.card_coe,AddChar.card_eq,card_qMod hz] at hh

end
end Sixteen.Front.Patch

end

section
-- RichCount
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}
variable {P : ℕ} {D : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {θ f g : Freq} {ρ : AddChar G ℂ → Freq} {H Q B : ℕ} {R : ℝ}
variable {x : ℝ} {J : ℕ}

lemma approx_act (hz : z ≠ 0) (hi : Set.InjOn ρ (s:Set (AddChar G ℂ)))
    (hb : geoConst K * ht z * B ≤ H)
    (hp : ∀ ξ ∈ s, FinitePhase Q (ρ ξ))
    (ha : ∀ ξ ∈ s, Local H (pull φ 1 ξ) (ρ ξ) (1/4)) :
    Approx B Q 1 (fun ξ => act z (ρ ξ)) (pull φ z) s (nrm z) := by
  intro ξ hξ
  refine ⟨act_finite z (hp ξ hξ),?_,Nat.cast_le.mpr (fiber_bound hz hi ξ)⟩
  intro y hy
  have hg := geoConst_pos K
  have h₁ := ht_nonneg z
  have hu : ht (z*y) ≤ H := (ht_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left hy (by positivity)).trans hb)
  simpa only [one_mul,act_eval,pull_eval] using ha ξ hξ _ hu

set_option maxHeartbeats 600000 in
theorem Rich.count (h : Rich V m γ δ R T) (hc : U.Covers V m L)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000000) (hg : 0 ≤ γ) (hg' : γ ≤ 1/10000)
    (ht : 0 < T) (hR : 0 < R) (hx : R ≤ x) (hx' : x ≤ 3*T/4)
    (hr : CoreReady δ (3*T/4) J) (hq : Q ≤ exp (4*x))
    (hb : spanRadius L J ≤ B) (ha : Approx B Q θ ρ (pull φ z) s D)
    (hu : ∀ v, ‖θ v‖ = 1) (hD : 0 ≤ D)
    (hs : ∀ ξ ∈ s, 999/1000 ≤ U.intensity φ z ξ) :
    (s.card:ℝ) ≤ 10000000*exp (8*x*saved)*D := by
  obtain ⟨A,hA,hc⟩ := hc
  obtain ⟨W,hw,hW⟩ := h.2
  have h₁ : 0 < 3*T/4 := by positivity
  let w := x/(3*T/4)
  have hw' : w*(3*T/4) = x := div_mul_cancel₀ _ h₁.ne'
  have hw₁ : w ≤ 1 := (div_le_one h₁).mpr hx'
  have hh : (s.card:ℝ) * (1/1000) ≤ exp (8*x*saved)*D*10000 := by
    refine high_transfer (g:=fun j ξ => V.intensity φ (z*A.raw j) ξ)
      (t:=998/1000) (fun _ _ _ => Batch.intensity_le _ _ _ _) (by norm_num)
      (fun ξ hξ => le_trans (by norm_num : (998/1000:ℝ)+1/1000 ≤ 999/1000)
        ((hs ξ hξ).trans (hc φ z ξ))) ?_
    intro i
    have hk := hW.subroot (s:=s.filter fun ξ => 998/1000 ≤ V.intensity φ (z*A.raw i) ξ) hd hd' hg (show 0 < (1/10000:ℝ) by norm_num)
      (by linarith only [hg']) h₁.le hR (hx.trans_eq hw'.symm) hw₁ hr (by rw [hw']; exact hq)
      (θ:=twistPhase (A.u i) θ) (fun _ => hu _) hD
      (ha.twistPhase (hA i).2 hb (filter_subset _ _))
      (fun ξ hξ => by
        change 67/200 ≤ W.intensity φ (z*A.raw i) ξ
        have hx : 998/1000 ≤ V.intensity φ (z*A.raw i) ξ := (mem_filter.mp hξ).2
        linarith only [hw.passes φ (z*A.raw i) ξ,hx])
    rw [hw'] at hk
    linarith only [hk]
  linarith only [hh]

end
end Sixteen.Front.Patch

end

section
-- InsetRoom
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}
variable {P : ℕ} {D : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {θ f g : Freq} {ρ : AddChar G ℂ → Freq} {H Q B : ℕ} {R : ℝ}
variable {J : ℕ}

lemma step_cost {a b t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hm : 2*M ≤ exp (b*t)) :
    M * ⌈exp (a*t)⌉₊ ≤ exp ((a+b)*t) := by
  have hx : (⌈exp (a*t)⌉₊:ℝ) ≤ 2 * exp (a*t) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
      (by linarith only [one_le_exp_iff.mpr (mul_nonneg ha ht)])
  refine (mul_le_mul_of_nonneg_left hx hM).trans ?_
  rw [←mul_assoc,mul_comm M,add_mul,exp_add,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_right hm (exp_pos _).le

lemma core_room (hd : 0 < δ) (hd' : δ ≤ 1/1000000) (z : O) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, exp (9/10*T) ≤ H →
      ∃ J B : ℕ, CoreReady δ (3*T/4) J ∧ spanRadius (δ*T) J ≤ B ∧
        geoConst K * ht z * B ≤ H := by
  have hh : Tendsto (fun T : ℝ => 3*T/4) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)).atTop_div_const (by positivity)
  have hg := geoConst_pos K
  have hz := ht_nonneg z
  filter_upwards [hh.eventually (core_ready hd),
    beats (by norm_num : (0:ℝ)<1/50) (2*(geoConst K)^2),
    beats (by norm_num : (0:ℝ)<1/20) (2*(geoConst K * ht z)),eventually_ge_atTop (0:ℝ)]
    with T hc h₁ h₂ ht H hH
  let J := ⌈exp (4/5*T)⌉₊
  refine ⟨J,⌈exp (17/20*T)⌉₊,hc J (le_trans (exp_le_exp.mpr ?_) (Nat.le_ceil _)),?_,?_⟩
  · linarith only [ht,mul_le_mul_of_nonneg_right hd' ht]
  · have hu := step_cost ht (by norm_num : (0:ℝ) ≤ 4/5) (sq_nonneg (geoConst K)) h₁
    rw [spanRadius,show geoConst K*(geoConst K*exp (δ*T))*J =
      exp (δ*T)*((geoConst K)^2*J) by ring]
    refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans
      (le_trans ?_ (Nat.le_ceil _))
    rw [←exp_add,exp_le_exp]
    linarith only [ht,mul_le_mul_of_nonneg_right hd' ht]
  refine (step_cost ht (by norm_num : (0:ℝ) ≤ 17/20) (mul_nonneg hg.le hz) h₂).trans ?_
  rwa [show (17/20:ℝ)+1/20 = 9/10 by norm_num]

end
end Sixteen.Front.Patch

end

section
-- RationalList
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}
variable {P : ℕ} {D : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {θ f g : Freq} {ρ : AddChar G ℂ → Freq} {H Q B : ℕ} {R : ℝ}

def Seen (U : Batch) (φ : O →+ G) (z : O) (H : ℕ) (f : Freq) :=
  ∃ ξ, 999/1000 ≤ U.intensity φ z ξ ∧ Local H (pull φ 1 ξ) f (1/4)

lemma reps {S : Finset Freq}
    (hH : geoConst K * B ≤ H) (hQ : Q^2 < B^8)
    (h : ∀ f ∈ S, Seen U φ z H f ∧ FinitePhase Q f) :
    ∃ ρ : AddChar G ℂ → Freq, ∃ s : Finset (AddChar G ℂ),
      S.card ≤ s.card ∧ Set.InjOn ρ (s:Set (AddChar G ℂ)) ∧
      (∀ ξ ∈ s, FinitePhase Q (ρ ξ)) ∧ (∀ ξ ∈ s, Local H (pull φ 1 ξ) (ρ ξ) (1/4)) ∧
      ∀ ξ ∈ s, 999/1000 ≤ U.intensity φ z ξ := by
  choose ξ hξ using fun i : S => (h i i.property).1
  have hi : Function.Injective ξ := by
    intro i j he
    by_contra hn
    have hne : i.val ≠ j.val := fun hh => hn (Subtype.ext hh)
    obtain ⟨x,hx,hx'⟩ := (h i i.property).2.gap (h j j.property).2 hQ hH hne
    have hu := (hξ i).2 x hx
    rw [he,norm_sub_rev] at hu
    linarith only [hx', (hξ j).2 x hx,hu,
      norm_sub_le_norm_sub_add_norm_sub (i.val x) (pull φ 1 (ξ j) x) (j.val x)]
  let ρ (y : AddChar G ℂ) : Freq :=
    if h : ∃ i, ξ i = y then h.choose.val else 1
  have hρ (i) : ρ (ξ i) = i.val := by
    have he : ∃ j, ξ j = ξ i := ⟨i,rfl⟩
    unfold ρ
    rw [dif_pos he,hi he.choose_spec]
  refine ⟨ρ,univ.image ξ,?_,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  · intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [hρ,hρ] at hxy
    exact congrArg ξ (Subtype.ext hxy)
  · intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [hρ]; exact (h _ i.property).2
  · intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [hρ]; exact (hξ i).2
  intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (hξ i).1

end
end Sixteen.Front.Patch

end

section
-- SeenCount
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}
variable {P : ℕ} {D : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {θ f g : Freq} {ρ : AddChar G ℂ → Freq} {H Q B : ℕ} {R : ℝ}

def stamp (R : ℝ) (z : O) := 10000000 * exp (4*R) * nrm z

def SparseRationals (U : Batch) (φ : O →+ G) (z : O) (T R : ℝ) (H : ℕ) :=
  ∀ Q : ℕ, 1 ≤ Q → Q ≤ exp (3*T) → ∀ S : Finset Freq,
    (∀ f ∈ S, Seen U φ z H f ∧ FinitePhase Q f) →
    (S.card:ℝ) ≤ stamp R z * (Q:ℝ)^((9999:ℝ)/10000)

set_option maxHeartbeats 600000 in
theorem seen_count (hz : z ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1/1000000) (hR : 0 < R) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, exp (9/10*T) ≤ H →
      ∀ {m : ℕ} {γ : ℝ} {U V : Batch}, 0 ≤ γ → γ ≤ 1/10000 →
      Rich V m γ δ R T → U.Covers V m (δ*T) →
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (φ : O →+ G), SparseRationals U φ z T R H := by
  have hh : Tendsto (fun T : ℝ => 3*T/4) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)).atTop_div_const (by positivity)
  filter_upwards [core_room hd hd' z,hh.eventually (eventually_ge_atTop R),
    hh.eventually (horizon_bound (by norm_num : (0:ℝ) < 1/5)),eventually_gt_atTop (0:ℝ)]
    with T hr ht' hJ ht H hH m γ U V hg hg' h hc G _ _ φ Q hQ hQ' S hs
  obtain ⟨J,B,hj,hb,hb'⟩ := hr H hH
  have hq : Q ≤ exp (4*(3*T/4)) := by rwa [show 4*(3*T/4) = 3*T by ring]
  have hk : geoConst K * denHeight (3*T/4) ≤ H :=
    (Nat.le_ceil _).trans (hJ.trans ((exp_le_exp.mpr (by linarith only [ht])).trans hH))
  obtain ⟨ρ,s,hs',hi,hp,ha,hσ⟩ := reps hk (denHeight_gt hq) hs
  have hA := approx_act hz hi hb' hp ha
  have h₀ : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have h₁ := Real.log_nonneg h₀
  let x := max R (Real.log Q/4)
  have hx : x ≤ 3*T/4 := max_le ht' ((div_le_iff₀ (by norm_num)).mpr
    (by linarith [(log_le_iff_le_exp (by positivity : 0 < (Q:ℝ))).mpr hQ']))
  have hqx : Q ≤ exp (4*x) := (log_le_iff_le_exp (by positivity)).mp
    (by linarith only [le_max_right R (Real.log Q/4)])
  refine (Nat.cast_le.mpr hs').trans ((h.count hc hd hd' hg hg' ht hR (le_max_left _ _) hx
    hj hqx hb hA (by simp) (by positivity) hσ).trans ?_)
  rw [stamp,Real.rpow_def_of_pos (by positivity : 0 < (Q:ℝ)),mul_right_comm _ (nrm z:ℝ),
    mul_assoc 10000000 (exp (4*R)),←exp_add]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (by norm_num)) (by positivity)
  unfold saved
  rcases le_total R (Real.log Q/4) with h|h
  · rw [max_eq_right h]; linarith
  rw [max_eq_left h]; linarith

end
end Sixteen.Front.Patch

end

section
-- VariableArc
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}

lemma few (hs : SparseRationals μ φ z τ R H) (hq : 1 ≤ Q) (hq' : Q ≤ exp (3*τ))
    (hb : ∀ ρ ∈ B, Seen μ φ z H ρ ∧ FinitePhase Q ρ) : isolated B (stamp R z) := by
  intro i
  have hi : 1 ≤ (2:ℕ)^i := Nat.one_le_pow _ _ (by decide)
  have hm : 1 ≤ min Q (2^i) := le_min hq hi
  have hl : (min Q (2^i):ℕ) ≤ exp (3*τ) := (Nat.cast_le.mpr (min_le_left _ _)).trans hq'
  refine (hs _ hm hl _ ?_).trans ?_
  · intro ρ hρ
    obtain ⟨hB,rfl⟩ := mem_filter.mp hρ
    obtain ⟨hw,hF⟩ := hb ρ hB
    obtain ⟨hi,hy⟩ := primitive hF
    exact ⟨hw,modulus ρ,hi,le_min hy (grade_high ρ).le,period_modulus ρ⟩
  · refine mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ?_ (by norm_num))
      (by unfold stamp; positivity)
    exact_mod_cast min_le_right Q ((2:ℕ)^i)

lemma fade_cost (hh : Closeout N (stamp R z) ε) (hs : SparseRationals μ φ z τ R H)
    (hq : 1 ≤ Q) (hq' : Q ≤ exp (3*τ))
    (hb : ∀ ρ ∈ B, N ≤ grade ρ ∧ Seen μ φ z H ρ ∧ FinitePhase Q ρ)
    (hf : Controlled n f δ t₀) (hg : Controlled m g δ L) (hd : δ ≤ 1/100)
    (hm : Q ≤ exp (δ*t₀)) (hm' : Q ≤ exp (δ*L)) (u v : O) :
    ∑ ρ ∈ B, ‖actual n m f g ρ u v‖^2 ≤ ε := by
  refine hh.sum (few hs hq hq' (fun ρ hρ => (hb _ hρ).2)) (fun ρ hρ => (hb _ hρ).1) ?_
  intro ρ hρ hh'
  obtain ⟨hi,hl⟩ := primitive (hb _ hρ).2.2
  exact actual_cost hf hg hd hi ((Nat.cast_le.mpr hl).trans hm)
    ((Nat.cast_le.mpr hl).trans hm') hh' _ _

end
end Sixteen.Front.Arcs

end

section
-- Bands
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}
variable {c : AddChar G ℂ → ℂ} {p : AddChar G ℂ → Freq}

def sectionSum (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) (x : G) :=
  ∑ ξ ∈ s, c ξ * ξ x

def total (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) := ∑ ξ ∈ s, ‖c ξ‖^2

def ampSum (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) := ∑ ξ ∈ s, ‖c ξ‖

def signal (φ : O →+ G) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ)
    (ρ : Freq) (x : O) := ∑ ξ ∈ s, c ξ * (pull φ 1 ξ / ρ) x

lemma transform (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) (ξ : AddChar G ℂ) :
    fiberFourier (sectionSum s c) (-ξ) =
      if ξ ∈ s then c ξ * Fintype.card G else 0 := by
  have he (x) (η : AddChar G ℂ) : c η * η x * (-ξ) x = c η * (η-ξ) x := by
    rw [mul_assoc,AddChar.sub_apply,AddChar.neg_apply]
  simp only [fiberFourier, sectionSum, sum_mul, he]
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_eq_ite,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq']

lemma parseval (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) :
    ∑ x, ‖sectionSum s c x‖^2 = Fintype.card G * total s c := by
  rw [←fiber_fourier_parseval,Fintype.expect_eq_sum_div_card]
  rw [←Equiv.sum_comp (Equiv.neg (AddChar G ℂ)) (fun ξ => ‖fiberFourier (sectionSum s c) ξ‖^2)]
  simp only [Equiv.neg_apply,transform,apply_ite Norm.norm,norm_mul,Complex.norm_natCast,
    norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),←sum_filter,filter_mem_eq_inter,
    univ_inter,mul_pow,←sum_mul,AddChar.card_eq,total]
  field_simp

lemma signal_abs (φ : O →+ G) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ)
    (h : ∀ x, ‖ρ x‖=1) (x : O) : ‖signal φ s c ρ x‖ = ‖sectionSum s c (φ x)‖ := by
  simp only [signal,AddChar.div_apply',← mul_div_assoc,pull_eval,one_mul,←sum_div,norm_div,
    h,div_one,sectionSum]

end
end Sixteen.Front.Arcs

end

section
-- PadLift
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}
variable {c : AddChar G ℂ → ℂ} {p : AddChar G ℂ → Freq}

def CalmSet (φ : O →+ G) (s : Finset (AddChar G ℂ)) (ρ : Freq) (Z : ℝ) :=
  ∀ ξ ∈ s, Calm (pull φ 1 ξ) ρ Z

lemma CalmSet.nearby (h : CalmSet φ s ρ Z) (c : AddChar G ℂ → ℂ) (x y : O) :
    ‖signal φ s c ρ x - signal φ s c ρ y‖ ≤ ampSum s c * (Z*ht (x-y)) := by
  rw [signal,signal,←sum_sub_distrib,ampSum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ξ hξ => ?_)
  rw [←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left ((h ξ hξ).lipschitz _ _) (norm_nonneg _)

lemma inflate {a b e d : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : a ≤ b+e) :
    a^2 ≤ (1+d)*b^2 + (1+1/d)*e^2 := by
  refine (pow_le_pow_left₀ ha hh 2).trans ?_
  field_simp
  linarith only [sq_nonneg (d*b-e)]

def Packed (φ : O →+ G) (V : Finset O) (N : ℕ) (u : O) :=
  Set.InjOn (fun p : O × O => φ (u*p.1+p.2)) (↑(V ×ˢ cubeBase N))

lemma Packed.vol (h : Packed φ V N u) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) :
    ∑ v ∈ V, ∑ r ∈ cubeBase N, ‖sectionSum s c (φ (u*v+r))‖^2 ≤
      Fintype.card G * total s c := by
  let f := fun p : O × O => φ (u*p.1+p.2)
  have hh := sum_image (f:=fun x => ‖sectionSum s c x‖^2) (g:=f) h
  rw [sum_product] at hh
  rw [←parseval,←hh]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end
end Sixteen.Front.Arcs

end

section
-- BandVolume
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}
variable {c : AddChar G ℂ → ℂ} {p : AddChar G ℂ → Freq}

def air (d Z : ℝ) (N : ℕ) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) :=
  (1+1/d)*(ampSum s c*(Z*N))^2

lemma Packed.mass (h : Packed φ V N u) (hc : CalmSet φ s ρ Z)
    (hρ : ∀ x, ‖ρ x‖=1) (hz : 0 ≤ Z) (hd : 0 < E) (c : AddChar G ℂ → ℂ) :
    (N:ℝ)^8 * ∑ v ∈ V, ‖signal φ s c ρ (u*v)‖^2 ≤
      (1+E)*(Fintype.card G * total s c) + V.card * ((N:ℝ)^8 * air E Z N s c) := by
  have he (v : O) (r : O) (hr : r ∈ cubeBase N) :
      ‖signal φ s c ρ (u*v)‖^2 ≤ (1+E)*‖sectionSum s c (φ (u*v+r))‖^2 + air E Z N s c := by
    rw [←signal_abs φ s c hρ]
    apply inflate hd (norm_nonneg _) (norm_nonneg _)
    rw [← sub_le_iff_le_add']
    refine (norm_sub_norm_le _ _).trans ((hc.nearby _ _ _).trans ?_)
    rw [show u*v-(u*v+r) = -r by abel,ht_neg]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cube_ht hr) hz)
      (by unfold ampSum; positivity)
  have hh := sum_le_sum (s:=V) fun v _ => sum_le_sum (s:=cubeBase N) fun r hr => he v r hr
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow,←mul_sum] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left (h.vol s c) (by positivity)

lemma Packed.average (h : Packed φ V N u) (hc : CalmSet φ s ρ Z)
    (hρ : ∀ x, ‖ρ x‖=1) (hz : 0 ≤ Z) (hd : 0 < E) (hn : 0 < N)
    (hV : (Fintype.card G : ℝ) ≤ (1+E)*V.card*(N:ℝ)^8) (c : AddChar G ℂ → ℂ) :
    ∑ v ∈ V, ‖signal φ s c ρ (u*v)‖^2 ≤
      V.card * ((1+E)^2*total s c + air E Z N s c) := by
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^8 by positivity)
  refine (h.mass hc hρ hz hd c).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hV
    (show 0 ≤ (1+E)*total s c by unfold total; positivity)]

end
end Sixteen.Front.Arcs

end

section
-- Bundles
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}
variable {c : AddChar G ℂ → ℂ} {p : AddChar G ℂ → Freq}

def lines (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq) (ρ : Freq) :=
  s.filter (fun ξ => p ξ = ρ)

def packet (φ : O →+ G) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ)
    (p : AddChar G ℂ → Freq) (ρ : Freq) := signal φ (lines s p ρ) c ρ

lemma totals (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) :
    ∑ ρ ∈ s.image p, total (lines s p ρ) c = total s c :=
  sum_fiberwise_of_maps_to (fun ξ hξ => mem_image_of_mem p hξ) _

lemma amps (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) :
    ∑ ρ ∈ s.image p, ampSum (lines s p ρ) c = ampSum s c :=
  sum_fiberwise_of_maps_to (fun ξ hξ => mem_image_of_mem p hξ) _

lemma airs (hd : 0 < E) (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq)
    (c : AddChar G ℂ → ℂ) (Z : ℝ) (N : ℕ) :
    ∑ ρ ∈ s.image p, air E Z N (lines s p ρ) c ≤ air E Z N s c := by
  simp only [air,←mul_sum,mul_pow,←sum_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  rw [←amps s p c,sq (∑ _ ∈ _, _),mul_sum]
  refine sum_le_sum fun ρ h => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (single_le_sum
    (f:=fun r => ampSum (lines s p r) c) (fun _ _ => by unfold ampSum; positivity) h)
    (by unfold ampSum; positivity)

def budget (E Z : ℝ) (N : ℕ) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) :=
  (1+E)^2*total s c + air E Z N s c

lemma aggregate (hd : 0 < E) (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq)
    (c : AddChar G ℂ → ℂ) (Z : ℝ) (N : ℕ) :
    ∑ ρ ∈ s.image p, budget E Z N (lines s p ρ) c ≤ budget E Z N s c := by
  simp only [budget,sum_add_distrib,← mul_sum,totals]
  exact add_le_add le_rfl (airs hd s p c Z N)

end
end Sixteen.Front.Arcs

end

section
-- BundlePay
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}
variable {c : AddChar G ℂ → ℂ} {p : AddChar G ℂ → Freq}

lemma packet_total (h : Packed φ V N u)
    (hc : ∀ ξ ∈ s, Calm (pull φ 1 ξ) (p ξ) Z) (hr : ∀ ρ ∈ s.image p, ∀ x, ‖ρ x‖=1)
    (hz : 0 ≤ Z) (hd : 0 < E) (hn : 0 < N)
    (hV : (Fintype.card G : ℝ) ≤ (1+E)*V.card*(N:ℝ)^8) (c : AddChar G ℂ → ℂ) :
    ∑ ρ ∈ s.image p, ∑ v ∈ V, ‖packet φ s c p ρ (u*v)‖^2 ≤ V.card * budget E Z N s c := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (aggregate hd s p c Z N) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun ρ hρ => h.average ?_ (hr ρ hρ) hz hd hn hV _
  intro ξ hξ
  obtain ⟨hy,rfl⟩ := mem_filter.mp hξ
  exact hc _ hy

lemma spend {α β : Type} {A : Finset α} {D : Finset β}
    {f g : α → β → ℂ} (hf : ∀ v ∈ D, ∑ ρ ∈ A, ‖f ρ v‖^2 ≤ ε)
    (hg : ∑ ρ ∈ A, ∑ v ∈ D, ‖g ρ v‖^2 ≤ D.card * W)
    (he : 0 ≤ ε) (hr : 0 ≤ R) (hR : ε*W ≤ R^2) :
    ‖∑ ρ ∈ A, ∑ v ∈ D, f ρ v * g ρ v‖ ≤ D.card * R := by
  have h₁ : ∑ x ∈ A ×ˢ D, ‖f x.1 x.2‖^2 ≤ D.card*ε := by
    rw [sum_product,sum_comm]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hf
  have h₂ : ∑ x ∈ A ×ˢ D, ‖g x.1 x.2‖^2 ≤ D.card*W := by rwa [sum_product]
  rw [←sum_product']
  apply le_of_sq_le_sq _ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hR (sq_nonneg (D.card:ℝ))]

end
end Sixteen.Front.Arcs

end
