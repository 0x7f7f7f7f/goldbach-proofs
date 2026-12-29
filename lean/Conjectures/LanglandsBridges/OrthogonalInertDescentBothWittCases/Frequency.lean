import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Spherical

/- 三维二次型的有限壳层和、仿射变换与球函数末端值。 -/

namespace LiuInert

noncomputable section
namespace IFreq

variable {k : Type} [NontriviallyNormedField k] {q : ℕ}

def rad (y : k) : k := if ‖y‖ ≤ 1 then 1 else y
def center (y z : k) : k := if ‖y‖ ≤ 1 then 0 else z^2 / y
def bottom (y z : k) : ℝ := max 1 ‖z / rad y‖

theorem norm_rad (y : k) : ‖rad y‖ = max 1 ‖y‖ := by
  unfold rad
  split
  · next h => rw [norm_one,max_eq_left h]
  · next h => rw [max_eq_right (not_le.mp h).le]

theorem rad_ge (y : k) : 1 ≤ ‖rad y‖ := (norm_rad y).symm ▸ le_max_left _ _
theorem rad_pos (y : k) : 0 < ‖rad y‖ := zero_lt_one.trans_le (rad_ge y)
theorem rad_ne (y : k) : rad y ≠ 0 := norm_pos_iff.mp (rad_pos y)
theorem y_le_rad (y : k) : ‖y‖ ≤ ‖rad y‖ := by rw [norm_rad]; exact le_max_right _ _

theorem bottom_ge (y z : k) : 1 ≤ bottom y z := le_max_left _ _
theorem z_le_rad (y z : k) : ‖z‖ ≤ ‖rad y‖ * bottom y z := by
  rw [mul_comm,← div_le_iff₀ (rad_pos y),← norm_div]
  exact le_max_right _ _

theorem rad_bottom_sq (y z : k) :
    ‖rad y‖ * bottom y z ^ 2 = max ‖rad y‖ (‖z‖^2 / ‖rad y‖) := by
  rw [bottom,max_pow_of_nonneg zero_le_one (norm_nonneg _) _,one_pow,
    mul_max_of_nonneg _ _ (norm_nonneg _),mul_one,norm_div]
  have h := (rad_pos y).ne'
  congr 1
  field_simp

theorem center_norm (y z : k) : ‖center y z‖ ≤ ‖z‖^2 / ‖rad y‖ := by
  by_cases h : ‖y‖ ≤ 1
  · rw [center,ite_eq_left h,norm_zero]
    exact div_nonneg (sq_nonneg _) (norm_nonneg _)
  rw [center,ite_eq_right h,norm_div,norm_pow,rad,ite_eq_right h]

theorem size_le {x y z : k} {b : ℝ} :
    size ![x,y,z] ≤ b ↔ 1 ≤ b ∧ ‖x‖ ≤ b ∧ ‖y‖ ≤ b ∧ ‖z‖ ≤ b ∧ ‖x*y+z^2‖ ≤ b := by
  change max (max (max (max 1 ‖x‖) ‖y‖) ‖z‖) ‖x*y+z^2‖ ≤ b ↔ _
  simp only [max_le_iff,and_assoc]

theorem Q_center {x y z : k} (hy : ¬ ‖y‖ ≤ 1) :
    ‖x*y+z^2‖ = ‖rad y‖ * ‖x + center y z‖ := by
  have hn : y ≠ 0 := fun e => hy (by rw [e,norm_zero];exact zero_le_one)
  rw [← norm_mul,rad,ite_eq_right hy,center,ite_eq_right hy,mul_add,mul_div_cancel₀ _ hn,
    mul_comm y x]

namespace Balls

variable (B : Balls k q)

include B

theorem square_bound {x y z : k} {b : ℝ} (hb : size ![x,y,z] ≤ b) :
    ‖z‖^2 / ‖rad y‖ ≤ b := by
  obtain ⟨h1,hx,_,_,hq⟩ := size_le.mp hb
  rw [div_le_iff₀ (rad_pos y),← norm_pow]
  have hxy : ‖x*y‖ ≤ b * ‖rad y‖ := by
    rw [norm_mul]
    exact mul_le_mul hx (y_le_rad y) (norm_nonneg _) (zero_le_one.trans h1)
  have hq' := hq.trans (le_mul_of_one_le_right (zero_le_one.trans h1) (rad_ge y))
  have he := B.sub_le hq' hxy
  rwa [add_sub_cancel_left] at he

theorem size_eq (x y z : k) : size ![x,y,z] =
    ‖rad y‖ * max (bottom y z ^ 2) ‖x+center y z‖ := by
  let a := size ![x,y,z]
  let b := ‖rad y‖ * max (bottom y z ^ 2) ‖x+center y z‖
  have hb : ‖rad y‖ * bottom y z ^ 2 ≤ b :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  have hc : ‖rad y‖ * ‖x+center y z‖ ≤ b :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
  have hz := (z_le_rad y z).trans ((mul_le_mul_of_nonneg_left
    (le_self_pow₀ (bottom_ge y z) (by decide : (2:ℕ) ≠ 0)) (norm_nonneg _)).trans hb)
  rw [rad_bottom_sq] at hb
  obtain ⟨hr,hz'⟩ := max_le_iff.mp hb
  have h1 := (rad_ge y).trans hr
  have hx : ‖x‖ ≤ b := by
    have hu := (le_mul_of_one_le_left (norm_nonneg _) (rad_ge y)).trans hc
    have hv := B.sub_le hu ((center_norm y z).trans hz')
    rwa [add_sub_cancel_right] at hv
  apply le_antisymm
  · refine size_le.mpr ⟨h1,hx,(y_le_rad y).trans hr,hz,?_⟩
    by_cases hy : ‖y‖ ≤ 1
    · rw [rad,ite_eq_left hy,norm_one,div_one] at hz'
      apply B.add_le
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx
      · rwa [norm_pow]
    rw [Q_center hy]
    exact hc
  · have hh : size ![x,y,z] ≤ a := le_rfl
    obtain ⟨ha,hx',hy',_,hq⟩ := size_le.mp hh
    rw [mul_max_of_nonneg _ _ (norm_nonneg _),rad_bottom_sq]
    refine max_le (max_le (by rw [norm_rad];exact max_le ha hy') (B.square_bound hh)) ?_
    by_cases hy : ‖y‖ ≤ 1
    · rw [rad,ite_eq_left hy,norm_one,one_mul,center,ite_eq_left hy,add_zero]
      exact hx'
    rw [← Q_center hy]
    exact hq

end Balls
end IFreq
end

noncomputable section
namespace IFreq

variable {k : Type} [NontriviallyNormedField k] {q : ℕ}

def shearMap (s : k) (x : Triple k) : Triple k :=
  ![x 0, x 1 - s*x 2 - s*(x 2+s*x 0), x 2+s*x 0]

theorem shear_cancel (s : k) (x : Triple k) : shearMap (-s) (shearMap s x) = x := by
  funext i
  fin_cases i <;> simp [shearMap]

def shear (s : k) : Triple k ≃ₗ[k] Triple k where
  toFun := shearMap s
  invFun := shearMap (-s)
  left_inv := shear_cancel s
  right_inv := fun x => by simpa only [neg_neg] using shear_cancel (-s) x
  map_add' x y := by funext i; fin_cases i <;> simp [shearMap] <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp [shearMap] <;> ring

def flipXY : Triple k ≃ₗ[k] Triple k where
  toFun x := ![x 1,x 0,x 2]
  invFun x := ![x 1,x 0,x 2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

theorem shear_Q (s : k) (x : Triple k) : Q (shear s x) = Q x := by
  change x 0 * (x 1 - s*x 2 - s*(x 2+s*x 0)) + (x 2+s*x 0)^2 = x 0*x 1+x 2^2
  ring

theorem flip_Q (x : Triple k) : Q (flipXY x) = Q x := by
  change x 1*x 0 + x 2^2 = x 0*x 1+x 2^2
  rw [mul_comm]

theorem flip_size (x : Triple k) : size (flipXY x) = size x := by
  rw [size,flip_Q]
  change max (max (max (max 1 ‖x 1‖) ‖x 0‖) ‖x 2‖) ‖Q x‖ = _
  rw [max_right_comm (1:ℝ) ‖x 1‖ ‖x 0‖]
  rfl

theorem size_spec {x : Triple k} {b : ℝ} :
    size x ≤ b ↔ 1 ≤ b ∧ ‖x 0‖ ≤ b ∧ ‖x 1‖ ≤ b ∧ ‖x 2‖ ≤ b ∧ ‖Q x‖ ≤ b := by
  simp only [size,max_le_iff,and_assoc]

namespace Balls

variable (B : Balls k q)
include B

theorem shear_le {s : k} (hs : ‖s‖ ≤ 1) (X : Triple k) : size (shear s X) ≤ size X := by
  obtain ⟨h1,hx,hy,hz,hq⟩ := size_spec.mp (le_refl (size X))
  have mul (a : k) (ha : ‖a‖ ≤ size X) : ‖s*a‖ ≤ size X := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans ha
  have hz' := B.add_le hz (mul _ hx)
  exact size_spec.mpr ⟨h1,hx,B.sub_le (B.sub_le hy (mul _ hz)) (mul _ hz'),hz',
    by rw [shear_Q];exact hq⟩

theorem shear_size {s : k} (hs : ‖s‖ ≤ 1) (X : Triple k) : size (shear s X) = size X := by
  apply le_antisymm (B.shear_le hs X)
  have h := B.shear_le (s:=-s) (by rwa [norm_neg]) (shear s X)
  change size (shearMap (-s) (shearMap s X)) ≤ size (shear s X) at h
  rwa [shear_cancel] at h

theorem first_axis (x : Triple k) (hn : x ≠ 0) (hx : Q x = 0) (hb : ‖x 1‖ ≤ ‖x 0‖) :
    ∃ (A : Triple k ≃ₗ[k] Triple k) (t : k), t ≠ 0 ∧ A ![t,0,0] = x ∧
      (∀ y, Q (A y) = Q y) ∧ ∀ y, size (A y) = size y := by
  have hz : ‖x 2‖^2 = ‖x 0‖ * ‖x 1‖ := by
    have e : x 2 ^ 2 = -(x 0 * x 1) := eq_neg_of_add_eq_zero_right hx
    rw [← norm_pow,e,norm_neg,norm_mul]
  have hle : ‖x 2‖ ≤ ‖x 0‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hz,sq]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have ht : x 0 ≠ 0 := by
    intro e
    rw [e,norm_zero, norm_le_zero_iff] at hb hle
    apply hn
    funext i
    fin_cases i
    · exact e
    · exact hb
    · exact hle
  let s := x 2 / x 0
  have hs : ‖s‖ ≤ 1 := by
    rw [show s = x 2 / x 0 from rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr ht),one_mul]
    exact hle
  have hst : s*x 0 = x 2 := div_mul_cancel₀ _ ht
  refine ⟨shear s,x 0,ht,?_,shear_Q s,B.shear_size hs⟩
  funext a
  fin_cases a
  · rfl
  · change 0-s*0-s*(0+s*x 0) = x 1
    rw [mul_zero,sub_zero,zero_add,hst,zero_sub]
    apply mul_left_cancel₀ ht
    rw [mul_neg,← mul_assoc,mul_comm (x 0) s,hst,← sq]
    exact (eq_neg_of_add_eq_zero_left hx).symm
  · change 0+s*x 0=x 2
    rw [zero_add,hst]

theorem axis (x : Triple k) (hn : x ≠ 0) (hx : Q x = 0) :
    ∃ (A : Triple k ≃ₗ[k] Triple k) (t : k), t ≠ 0 ∧ A ![t,0,0] = x ∧
      (∀ y, Q (A y) = Q y) ∧ ∀ y, size (A y) = size y := by
  rcases le_total ‖x 1‖ ‖x 0‖ with h|h
  · exact B.first_axis x hn hx h
  have hn' : flipXY x ≠ 0 := fun e => hn (flipXY.injective (e.trans (map_zero _).symm))
  obtain ⟨A,t,ht,he,hq,hs⟩ := B.first_axis (flipXY x) hn' ((flip_Q x).trans hx) h
  refine ⟨A.trans flipXY,t,ht,?_,fun y => (flip_Q _).trans (hq y),
    fun y => (flip_size _).trans (hs y)⟩
  rw [LinearEquiv.trans_apply,he]
  funext i
  fin_cases i <;> rfl

end Balls
end IFreq
end

noncomputable section
namespace IFreq

variable {k : Type} [NontriviallyNormedField k] {q : ℕ}

def valAt (q m : ℕ) : ℂ := if Even m then 1 else (q:ℂ)⁻¹

theorem valAt_even (q t : ℕ) : valAt q (2*t) = 1 := ite_eq_left (even_two_mul _)

theorem valAt_step (hq : 2 ≤ q) (m : ℕ) (a : ℂ) :
    (q:ℂ) * ((q:ℂ)^m * (a * (-(q:ℂ)⁻¹)^(m+1))) +
    (a * valAt q m - (q:ℂ)^m * (a * (-(q:ℂ)⁻¹)^(m+1))) = a * valAt q (m+1) := by
  have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (q:ℂ)^m * (a * (-(q:ℂ)⁻¹)^(m+1)) = -(a * (-1:ℂ)^m * (q:ℂ)⁻¹) := by
    rw [pow_succ,mul_left_comm,← mul_assoc ((q:ℂ)^m),← mul_pow,mul_neg (q:ℂ) (q:ℂ)⁻¹,mul_inv_cancel₀ hn]
    ring
  rw [he]
  have hc : (q:ℂ) * -(a * (-1:ℂ)^m * (q:ℂ)⁻¹) = -(a * (-1:ℂ)^m) := by
    rw [mul_neg, mul_left_comm, mul_inv_cancel₀ hn,mul_one]
  rw [hc]
  rcases Nat.even_or_odd m with hm|hm
  · simp only [hm.neg_one_pow,valAt,hm,Nat.even_add_one,not_true_eq_false,ite_false,ite_true]
    ring
  · have hn' := Nat.not_even_iff_odd.mpr hm
    simp only [hm.neg_one_pow,valAt,hn',Nat.even_add_one,not_false_eq_true,ite_false,ite_true]
    ring

def Radial (q t : ℕ) (a : ℂ) (F : k → ℂ) :=
  ∀ z (j : ℕ), max ((q:ℝ)^(2*t)) ‖z‖ = (q:ℝ)^j → F z = a * (-(q:ℂ)⁻¹)^j

structure Packet (k : Type) [NontriviallyNormedField k] (q m : ℕ) where
  shift : Fin (q^m) → k
  bound : ∀ i, ‖shift i‖ ≤ (q:ℝ)^m
  total : ∀ (x : k), ‖x‖ ≤ (q:ℝ)^m → ∀ (t : ℕ), 2*t ≤ m →
    ∀ (a : ℂ) (F : k → ℂ), Radial q t a F →
      ∑ i, F (x + shift i) = a * valAt q m

namespace Balls

variable (B : Balls k q)

include B

theorem level_exact {m t : ℕ} (hmt : 2*t = m) (s : Fin (q^m) → k) (hs : ∀ i, ‖s i‖ ≤ (q:ℝ)^m)
    (x : k) (hx : ‖x‖ ≤ (q:ℝ)^m) (a : ℂ) (F : k → ℂ) (hf : Radial q t a F) :
    (∑ i, F (x+s i)) = a * valAt q m := by
  subst m
  have he (i) : F (x+s i) = a * (-(q:ℂ)⁻¹)^(2*t) :=
    hf _ _ (max_eq_left (B.add_le hx (hs i)))
  have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := B.large; omega)
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  rw [mul_left_comm,← mul_pow,mul_neg,mul_inv_cancel₀ hn,(even_two_mul t).neg_one_pow,valAt_even]

theorem shell {m t : ℕ} (ht : 2*t ≤ m+1) (x : k) (hx : ‖x‖ = (q:ℝ)^(m+1))
    (P : Packet k q m) (a : ℂ) (F : k → ℂ) (hf : Radial q t a F) :
    (∑ i, F (x+P.shift i)) = (q:ℂ)^m * (a * (-(q:ℂ)⁻¹)^(m+1)) := by
  have he (i) : F (x+P.shift i) = a * (-(q:ℂ)⁻¹)^(m+1) := by
    have hi : ‖P.shift i‖ < ‖x‖ := (P.bound i).trans_lt (by
      rw [hx]
      exact (pow_lt_pow_iff_right₀ B.big).mpr (Nat.lt_succ_self _))
    apply hf
    rw [B.small_shift hi,hx,max_eq_right ((pow_le_pow_iff_right₀ B.big).mpr ht)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]

theorem dense_gap (z : k) (m : ℕ) (h1 : (q:ℝ)^m < ‖z‖) (h2 : ‖z‖ ≤ (q:ℝ)^(m+1)) :
    ‖z‖ = (q:ℝ)^(m+1) := by
  obtain ⟨j,hj⟩ := B.level z
  rw [max_eq_right ((one_le_pow₀ B.big.le).trans h1.le)] at hj
  rw [hj] at h1 h2
  have ha := (pow_lt_pow_iff_right₀ B.big).mp h1
  have hb := (pow_le_pow_iff_right₀ B.big).mp h2
  rw [hj,show j = m+1 from by omega]

theorem packets (m : ℕ) : Nonempty (Packet k q m) := by
  induction m with
  | zero =>
    refine ⟨⟨fun _ => 0,fun _ => by rw [norm_zero,pow_zero]; exact zero_le_one,?_⟩⟩
    intro x hx t ht a F hf
    exact B.level_exact (show 2*t=0 by omega) (fun _ => 0)
      (fun _ => by rw [norm_zero,pow_zero]; exact zero_le_one) x hx a F hf
  | succ m ih =>
    obtain ⟨P⟩ := ih
    obtain ⟨u,hu,hu'⟩ := B.digits m
    let e : Fin (q^(m+1)) ≃ Fin q × Fin (q^m) :=
      Fintype.equivOfCardEq (by simp [pow_succ,mul_comm])
    let s := fun i => u (e i).1 + P.shift (e i).2
    have hs (i) : ‖s i‖ ≤ (q:ℝ)^(m+1) := B.add_le (hu _)
      ((P.bound _).trans ((pow_le_pow_iff_right₀ B.big).mpr (Nat.le_succ _)))
    refine ⟨⟨s,hs,?_⟩⟩
    intro x hx t ht a F hf
    rcases ht.eq_or_lt with he | ht'
    · exact B.level_exact he _ hs x hx a F hf
    obtain ⟨i,hi,huniq⟩ := hu' x hx
    let c := (q:ℂ)^m * (a * (-(q:ℂ)⁻¹)^(m+1))
    have hv (j : Fin q) :
        (∑ l, F (x + u j + P.shift l)) = c + if j = i then a * valAt q m - c else 0 := by
      by_cases hji : j = i
      · subst j
        rw [P.total _ hi t (by omega) a F hf,ite_eq_left rfl]
        ring
      · have hlt : (q:ℝ)^m < ‖x+u j‖ := lt_of_not_ge fun hj => hji (huniq _ hj)
        rw [ite_eq_right hji, add_zero]
        exact B.shell ht _ (B.dense_gap _ _ hlt (B.add_le hx (hu j))) P a F hf
    have ee := Equiv.sum_comp e (fun p => F (x + u p.1 + P.shift p.2))
    simp only [Fintype.sum_prod_type,hv,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ee
    simp only [s,← add_assoc]
    exact ee.trans (valAt_step B.large m a)

end Balls
end IFreq
end

noncomputable section
namespace IFreq

variable {k : Type} [NontriviallyNormedField k] {q : ℕ}

def Profile (q : ℕ) (φ : Triple k → ℂ) :=
  ∀ X (m : ℕ), size X = (q:ℝ)^m → φ X = (-(q:ℂ)⁻¹)^m

namespace Balls

variable (B : Balls k q)

include B

theorem size_power (X : Triple k) : ∃ m : ℕ, size X = (q:ℝ)^m := by
  have aux (a : ℝ) (z : k) (ha : ∃ m : ℕ, a = (q:ℝ)^m) :
      ∃ m : ℕ, max a ‖z‖ = (q:ℝ)^m := by
    obtain ⟨m,hm⟩ := ha
    rcases le_total ‖z‖ a with h|h
    · exact ⟨m,(max_eq_left h).trans hm⟩
    have he : 1 ≤ a := by rw [hm]; exact one_le_pow₀ B.big.le
    obtain ⟨r,hr⟩ := B.level z
    rw [max_eq_right (he.trans h)] at hr
    exact ⟨r,(max_eq_right h).trans hr⟩
  exact aux _ _ (aux _ _ (aux _ _ (B.level (X 0))))

theorem perturb {R : ℝ} (hR : 1 ≤ R) (x y z u d : k) (hu : ‖u‖ ≤ R^2) (hd : ‖d‖ ≤ R) :
    size ![x+u,y,z+d] ≤ max (‖rad y‖*R^2) (size ![x,y,z]) := by
  let a := max (‖rad y‖*R^2) (size ![x,y,z])
  have hh : size ![x,y,z] ≤ a := le_max_right _ _
  obtain ⟨h1,hx,hy,hz,hxy⟩ := size_le.mp hh
  have hbig : ‖rad y‖*R^2 ≤ a := le_max_left _ _
  have hsq : R^2 ≤ a := (le_mul_of_one_le_left (sq_nonneg _) (rad_ge y)).trans hbig
  have hR' : 0 ≤ R := zero_le_one.trans hR
  have hR'' : R ≤ R^2 := by rw [sq];exact le_mul_of_one_le_left hR' hR
  have hu' := B.add_le hx (hu.trans hsq)
  have hd' := B.add_le hz ((hd.trans hR'').trans hsq)
  refine size_le.mpr ⟨h1,hu',hy,hd',?_⟩
  have huy : ‖u*y‖ ≤ a := by
    rw [norm_mul,mul_comm]
    exact (mul_le_mul (y_le_rad y) hu (norm_nonneg _) (norm_nonneg _)).trans hbig
  have hzz (v : k) (hv : ‖v‖ ≤ max ‖z‖ R) : ‖v*d‖ ≤ a := by
    rw [norm_mul]
    apply (mul_le_mul hv hd (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))).trans
    rw [max_mul_of_nonneg _ _ hR']
    refine max_le ?_ (by rwa [← sq])
    rcases le_total ‖z‖ (‖rad y‖*R) with h|h
    · rw [sq,← mul_assoc] at hbig
      exact (mul_le_mul_of_nonneg_right h hR').trans hbig
    · apply le_trans _ (B.square_bound hh)
      rw [le_div_iff₀ (rad_pos y),sq,mul_assoc,mul_comm R]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hz1 := hzz z (le_max_left _ _)
  have hz2 := hzz (z+d) (B.add_le (le_max_left _ _) (hd.trans (le_max_right _ _)))
  rw [show (x+u)*y+(z+d)^2 = x*y+z^2+u*y+z*d+(z+d)*d by ring]
  exact B.add_le (B.add_le (B.add_le hxy huy) hz1) hz2

theorem high_shift {R : ℝ} (hR : 1 ≤ R) (x y z u d : k) (hu : ‖u‖ ≤ R^2)
    (hd : ‖d‖ ≤ R) (hx : ‖rad y‖*R^2 < size ![x,y,z]) :
    size ![x+u,y,z+d] = size ![x,y,z] := by
  have h1 := B.perturb hR x y z u d hu hd
  have h2 := B.perturb hR (x+u) y (z+d) (-u) (-d)
    (by rwa [norm_neg]) (by rwa [norm_neg])
  rw [add_neg_cancel_right,add_neg_cancel_right] at h2
  rw [max_eq_right hx.le] at h1
  exact le_antisymm h1 ((le_max_iff.mp h2).resolve_left hx.not_ge)

theorem profile_eq {φ : Triple k → ℂ} (hf : Profile q φ) {X Y : Triple k} (he : size X = size Y) :
    φ X = φ Y := by
  obtain ⟨m,hm⟩ := B.size_power Y
  exact (hf X m (he.trans hm)).trans (hf Y m hm).symm

end Balls
end IFreq
end

noncomputable section
namespace IFreq.Balls

variable {k : Type} [NontriviallyNormedField k] {q : ℕ} {φ : Triple k → ℂ}
    (B : Balls k q)

include B

theorem inside (hf : Profile q φ) (r : ℕ) (P : Packet k q (2*r))
    (x y z : k) (hx : size ![x,y,z] ≤ ‖rad y‖ * (q:ℝ)^(2*r)) (h : ℕ)
    (hy : ‖rad y‖ = (q:ℝ)^h) :
    (∑ i, φ ![x + P.shift i,y,z]) = (-(q:ℂ)⁻¹)^h := by
  obtain ⟨t,ht⟩ := B.level (z / rad y)
  have hb : bottom y z ^ 2 = (q:ℝ)^(2*t) := by
    rw [bottom,ht,mul_comm 2 t,pow_mul]
  rw [B.size_eq,hb,mul_le_mul_iff_right₀ (rad_pos y),max_le_iff,
    pow_le_pow_iff_right₀ B.big] at hx
  let F := fun a : k => φ ![a-center y z,y,z]
  have hF : Radial q t ((-(q:ℂ)⁻¹)^h) F := by
    intro a j hj
    rw [← pow_add]
    apply hf
    rw [B.size_eq,hb,sub_add_cancel,hj,hy,pow_add]
  have he := P.total _ hx.2 t hx.1 _ _ hF
  rw [valAt_even,mul_one] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  dsimp only [F]
  rw [add_right_comm,add_sub_cancel_right]

theorem stable (hf : Profile q φ) (r : ℕ) (P : Packet k q (2*r))
    (x y z d : k) (hd : ‖d‖ ≤ (q:ℝ)^r) :
    (∑ i, φ ![x + P.shift i,y,z]) = ∑ i, φ ![x + P.shift i,y,z+d] := by
  have hR := one_le_pow₀ B.big.le (n:=r)
  have hpow : ((q:ℝ)^r)^2 = (q:ℝ)^(2*r) := by rw [← pow_mul,mul_comm r]
  by_cases h : size ![x,y,z] ≤ ‖rad y‖ * ((q:ℝ)^r)^2
  · have he := B.perturb hR x y z 0 d (by rw [norm_zero]; exact sq_nonneg _) hd
    rw [add_zero,max_eq_left h,hpow] at he
    rw [hpow] at h
    obtain ⟨m,hm⟩ := B.level y
    have hy := (norm_rad _).trans hm
    rw [B.inside hf r P _ _ _ h m hy,B.inside hf r P _ _ _ he m hy]
  refine Finset.sum_congr rfl fun i _ => B.profile_eq hf ?_
  have hi : ‖P.shift i‖ ≤ ((q:ℝ)^r)^2 := hpow.symm ▸ P.bound i
  have ha := B.high_shift hR x y z (P.shift i) 0 hi
    (by rw [norm_zero]; exact zero_le_one.trans hR) (not_le.mp h)
  rw [add_zero] at ha
  exact ha.trans (B.high_shift hR x y z (P.shift i) d hi hd (not_le.mp h)).symm

end IFreq.Balls
end

noncomputable section
namespace IFreq

variable {k : Type} [NontriviallyNormedField k] {q : ℕ}

def Split (L : Triple k →ₗ[k] k) :=
  ∃ x y : Triple k, Q x = 0 ∧ Q y = 0 ∧ Q (x+y) ≠ 0 ∧ L x = 0 ∧ L y = 0

theorem nonzero_comp (L : Triple k →ₗ[k] k) (hn : L ≠ 0)
    (A : Triple k ≃ₗ[k] Triple k) : L.comp A.toLinearMap ≠ 0 := by
  intro e
  apply hn
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := A.surjective x
  exact DFunLike.congr_fun e y

theorem Split.move {L : Triple k →ₗ[k] k} (hx : Split L)
    (A : Triple k ≃ₗ[k] Triple k) (μ : k) (hμ : μ ≠ 0)
    (hA : ∀ x, Q (A x) = μ * Q x) : Split (L.comp A.symm.toLinearMap) := by
  obtain ⟨x,y,hx,hy,hxy,hl,hr⟩ := hx
  refine ⟨A x,A y,by rw [hA,hx,mul_zero],by rw [hA,hy,mul_zero],?_,?_,?_⟩
  · rw [← map_add,hA]
    exact mul_ne_zero hμ hxy
  · exact (congrArg L (A.symm_apply_apply x)).trans hl
  · exact (congrArg L (A.symm_apply_apply y)).trans hr

theorem axis_vanish (L : Triple k →ₗ[k] k) {t : k} (ht : t ≠ 0) (he : L ![t,0,0] = 0)
    (a : k) : L ![a,0,0] = 0 := by
  have eq : ![a,0,0] = (a/t) • ![t,0,0] := by
    funext i
    fin_cases i <;> simp [div_mul_cancel₀ _ ht]
  rw [eq,map_smul,he,smul_zero]

theorem axis_last (L : Triple k →ₗ[k] k) (hn : L ≠ 0)
    {t : k} (y : Triple k) (hy : Q y = 0) (hxy : Q (![t,0,0]+y) ≠ 0)
    (hl : ∀ a, L ![a,0,0] = 0) (hr : L y = 0) : L ![0,0,1] ≠ 0 := by
  have hy' : y 1 ≠ 0 := by
    intro h
    apply hxy
    simpa [Q,h] using hy
  intro hz
  apply hn
  apply LinearMap.ext
  intro u
  let b := u 1 / y 1
  have he : b*y 1 = u 1 := div_mul_cancel₀ _ hy'
  have hu : u = b • y + ![u 0-b*y 0,0,0] + (u 2-b*y 2) • ![0,0,1] := by
    funext i
    fin_cases i
    · change u 0 = b*y 0+(u 0-b*y 0)+(u 2-b*y 2)*0
      ring
    · change u 1 = b*y 1+0+(u 2-b*y 2)*0
      rw [he,mul_zero,add_zero,add_zero]
    · change u 2 = b*y 2+0+(u 2-b*y 2)*1
      ring
  calc
    L u = L (b • y + ![u 0-b*y 0,0,0] + (u 2-b*y 2) • ![0,0,1]) := congrArg L hu
    _ = (0 : Triple k →ₗ[k] k) u := by rw [map_add,map_add,map_smul,map_smul,hr,hl,hz];simp

theorem Balls.split_axis (B : Balls k q) (L : Triple k →ₗ[k] k) (hn : L ≠ 0) (hx : Split L) :
    ∃ A : Triple k ≃ₗ[k] Triple k, (∀ y, size (A y) = size y) ∧
      (∀ a, L (A ![a,0,0]) = 0) ∧ L (A ![0,0,1]) ≠ 0 := by
  obtain ⟨x,y,hx,hy,hxy,hl,hr⟩ := hx
  have hnx : x ≠ 0 := fun e => hxy (by rw [e,zero_add,hy])
  obtain ⟨A,t,ht,he,hQ,hS⟩ := B.axis x hnx hx
  let ℓ := L.comp A.toLinearMap
  have hv := axis_vanish ℓ ht ((congrArg L he).trans hl)
  refine ⟨A,hS,hv,?_⟩
  apply axis_last ℓ (nonzero_comp _ hn _) (t:=t) (A.symm y) _ _ hv
  · exact (congrArg L (A.apply_symm_apply y)).trans hr
  · rw [← hQ,A.apply_symm_apply,hy]
  · rw [← hQ,map_add,he,A.apply_symm_apply]
    exact hxy

theorem eval_last (L : Triple k →ₗ[k] k) (d : k) :
    L ![0,0,d] = d * L ![0,0,1] := by
  have he : ![0,0,d] = d • ![0,0,1] := by
    funext i
    fin_cases i <;> simp
  rw [he,map_smul,smul_eq_mul]

theorem Balls.shift_axis (B : Balls k q) {φ : Triple k → ℂ} (hf : Profile q φ)
    (r : ℕ) (P : Packet k q (2*r)) (a : Triple k) (d : k) (hd : ‖d‖ ≤ (q:ℝ)^r) :
    (∑ i, φ (a + ![P.shift i,0,0])) =
      ∑ i, φ (a + ![P.shift i,0,0] + ![0,0,d]) := by
  have h1 (x : k) : a + ![x,0,0] = ![a 0 + x,a 1,a 2] := by
    funext i
    fin_cases i <;> simp
  have h2 (x : k) : a + ![x,0,0] + ![0,0,d] = ![a 0 + x,a 1,a 2+d] := by
    funext i
    fin_cases i <;> simp <;> rfl
  simp only [h2]
  simp only [h1]
  exact B.stable hf r P _ _ _ d hd

end IFreq
end

noncomputable section
namespace IFreq

variable {k : Type} [NontriviallyNormedField k]

theorem terminal (q : ℕ) (ord : k → ℤ) (π : k) (ψ : k → ℂ)
    (hq : 2 ≤ q) (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : π ≠ 0) (ho : ord π = 1)
    (hnorm : ∀ x : k, x ≠ 0 → ‖x‖ = (q:ℝ)^(-ord x)) (hr : Reps k q)
    (hne : ∃ x, ψ x ≠ 1) (φ : Triple k → ℂ) (hf : Profile q φ)
    (L : Triple k →ₗ[k] k) (hn : L ≠ 0) (hx : Split L) :
    ∃ (m : ℕ) (u : Fin m → Triple k) (t : Triple k), 0 < m ∧
      (∀ i, L (u i) = 0) ∧ ψ (L t) ≠ 1 ∧
      ∀ a, (∑ i, φ (a+u i)) = ∑ i, φ (a+u i+t) := by
  have B := balls q ord π hq hu hp ho hnorm hr
  obtain ⟨A,hA,hfirst,hlast⟩ := B.split_axis L hn hx
  obtain ⟨b,hb⟩ := hne
  let d := b/L (A ![0,0,1])
  obtain ⟨r,hr⟩ := B.level d
  have hd : ‖d‖ ≤ (q:ℝ)^r := (le_max_right _ _).trans hr.le
  obtain ⟨P⟩ := B.packets (2*r)
  refine ⟨q^(2*r),fun i => A ![P.shift i,0,0],A ![0,0,d],
    pow_pos (by omega) _,fun _ => hfirst _,?_,fun a => ?_⟩
  · have e : L (A ![0,0,d]) = b :=
      (eval_last (L.comp A.toLinearMap) d).trans (div_mul_cancel₀ _ hlast)
    rwa [e]
  have hf' : Profile q (fun y => φ (A y)) := fun y m he =>
    hf (A y) m ((hA y).trans he)
  have e := B.shift_axis hf' r P (A.symm a) d hd
  simpa only [map_add,A.apply_symm_apply] using e

theorem terminal_affine (q : ℕ) (ord : k → ℤ) (π : k) (ψ : k → ℂ)
    (hq : 2 ≤ q) (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : π ≠ 0) (ho : ord π = 1)
    (hnorm : ∀ x : k, x ≠ 0 → ‖x‖ = (q:ℝ)^(-ord x)) (hr : Reps k q)
    (hne : ∃ x, ψ x ≠ 1) (φ : Triple k → ℂ) (hf : Profile q φ)
    (L : Triple k →ₗ[k] k) (hn : L ≠ 0) (hx : Split L)
    (A : Triple k ≃ₗ[k] Triple k) (μ : k) (hμ : μ ≠ 0)
    (hA : ∀ x, Q (A x) = μ * Q x) :
    ∃ (m : ℕ) (u : Fin m → Triple k) (t : Triple k), 0 < m ∧
      (∀ i, L (u i) = 0) ∧ ψ (L t) ≠ 1 ∧
      ∀ a, (∑ i, φ (a+A (u i))) = ∑ i, φ (a+A (u i)+A t) := by
  obtain ⟨m,v,s,hm,hv,hs,he⟩ := terminal q ord π ψ hq hu hp ho hnorm hr hne φ hf
    _ (nonzero_comp L hn A.symm) (hx.move A μ hμ hA)
  refine ⟨m,fun i => A.symm (v i), A.symm s,hm,hv,hs,?_⟩
  simpa only [A.apply_symm_apply] using he

end IFreq
end

noncomputable section
namespace IFreq.Tail
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {ord : k → ℤ} {π : k} {g : G →* M k n} {i : J n} {a b d : G}

def Fix (g : G →* M k n) (i : J n) (a : G) :=
  ∀ l : J n, l.val < i.val →
    (g a).mulVec (Pi.single (e l) 1) = Pi.single (e l) 1

def bound (i : J n) (v : P k n) (R : ℝ) :=
  ∀ r : I n, i.val ≤ grade n (2*n) r → ‖v r‖ ≤ R

theorem low_index {r : I n} (h : grade n (2*n) r < i.val) :
    ∃ l : J n, l.val < i.val ∧ r = e l := by
  rcases r with l|l|⟨⟩
  · change grade n (2*n) (e l) < _ at h
    exact ⟨l,by rwa [ge] at h,rfl⟩
  · change grade n (2*n) (f l) < _ at h
    rw [gf] at h
    omega
  change grade n (2*n) (z : I n) < _ at h
  rw [gz] at h
  omega

theorem same_index {r : I n} (h : i.val = grade n (2*n) r) : r = e i := by
  rcases r with l|l|⟨⟩
  · change i.val = grade n (2*n) (e l) at h
    rw [ge] at h
    rw [Fin.ext h]
    rfl
  · change _ = grade n (2*n) (f l) at h
    rw [gf] at h
    omega
  change _ = grade n (2*n) (z : I n) at h
  rw [gz] at h
  omega

theorem flip (ha : Fix g i a) : Fix g i a⁻¹ := by
  intro l hl
  have h := congrArg (g a⁻¹).mulVec (ha l hl)
  rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec] at h
  exact h.symm

theorem fixed_col (ha : Fix g i a) (hb : B g b) (u : G)
    {l : J n} (hl : l.val < i.val) (r : I n) :
    g (u*(a*b)) r (e l) = g (u*b) r (e l) := by
  have h (t : I n) : g (a*b) t (e l) = g b t (e l) := by
    rw [map_mul]
    conv_rhs => rw [← Matrix.one_mul (g b)]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : grade n (2*n) j < i.val
    · obtain ⟨m,hm,rfl⟩ := low_index hj
      have he := ha m hm
      rw [Matrix.mulVec_single_one] at he
      have hi : g a t (e m) = (1 : M k n) t (e m) := by
        rw [Matrix.one_apply]
        simpa only [Matrix.col_apply,Pi.single_apply] using congrFun he t
      rw [hi]
    rw [bcol hb _ _ (by omega),mul_zero,mul_zero]
  rw [map_mul g u,map_mul g u,Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun j _ => by rw [h])

theorem fix_late (ha : Fix g i a) (hb : B g b) (hd : B g d)
    {r t : I n} (hr : i.val ≤ grade n (2*n) r) (ht : grade n (2*n) t < i.val) :
    g (d*(a*b)) r t = 0 := by
  obtain ⟨l,hl,rfl⟩ := low_index ht
  rw [fixed_col ha hb d hl]
  exact bcol (bmul hd hb) _ _ (hl.trans_le hr)

theorem fixed_diag (s : Scale k q ord π) (hg : model g)
    (ha : Fix g i a⁻¹) (hb : B g b) (hd : B g d) (hk : K g (d⁻¹*(a*b)))
    {l : J n} (hl : l.val < i.val) :
    ord (g d (e l) (e l)) = ord (g b (e l) (e l)) := by
  have hle := hk (e l) (e l)
  have hge := kinv s.ds.na hg hk (e l) (e l)
  have hu := flip ha
  rw [inv_inv] at hu
  rw [fixed_col hu hb _ hl] at hle
  rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,fixed_col ha hd _ hl] at hge
  have hnorm : ‖g (d⁻¹*b) (e l) (e l)‖ = 1 := by
    refine le_antisymm hle ?_
    have e1 := bunit hg (bmul (binv hg hd) hb) (e l)
    rw [mul_inv_rev,inv_inv] at e1
    rw [← norm_one (α:=k),← e1,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hge
  have ht := s.ord_norm hnorm
  rw [bdiag (binv hg hd) hb,s.ord_mul (bne hg (binv hg hd) _) (bne hg hb _)] at ht
  have he := s.ord_mul (bne hg hd (e l)) (bne hg (binv hg hd) (e l))
  rw [bunit hg hd,s.ord_one] at he
  omega

theorem bound_act (s : Scale k q ord π) (ha : Fix g i a) (hb : B g b) (hd : B g d)
    (hk : K g (d*(a*b))) {v : P k n} {R : ℝ} (hR : 0 ≤ R) (hv : bound i v R) :
    bound i ((g (d*(a*b))).mulVec v) R := by
  intro r hr
  change ‖∑ t : I n, g (d*(a*b)) r t * v t‖ ≤ R
  apply nsum s.ds.na _ _ hR
  intro t _
  rcases lt_or_ge (grade n (2*n) t) i.val with ht|ht
  · rw [fix_late ha hb hd hr ht,zero_mul,norm_zero]
    exact hR
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hk r t)).trans (hv t ht)

theorem bound_diag (hd : B g d) {R : ℝ} (hR : 0 ≤ R) :
    bound i ((g d).mulVec (Pi.single (e i) 1)) R ↔ ‖g d (e i) (e i)‖ ≤ R := by
  rw [Matrix.mulVec_single_one]
  constructor
  · intro h
    exact h (e i) (ge i).ge
  intro h r hr
  change ‖g d r (e i)‖ ≤ R
  rcases hr.eq_or_lt with he|he
  · rw [same_index he]
    exact h
  rw [bcol hd _ _ he,norm_zero]
  exact hR

theorem bound_rot (s : Scale k q ord π) (hg : model g) (ha : Fix g i a⁻¹)
    (hb : B g b) (hd : B g d) (hk : K g (d⁻¹*(a*b))) {R : ℝ} (hR : 0 ≤ R) :
    bound i ((g (a*b)⁻¹).mulVec (Pi.single (e i) 1)) R ↔
      ‖g d⁻¹ (e i) (e i)‖ ≤ R := by
  rw [← bound_diag (binv hg hd) hR]
  constructor
  · intro hv
    have hu := flip ha
    rw [inv_inv] at hu
    have e1 := bound_act s hu hb (binv hg hd) hk hR hv
    rwa [Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel_right] at e1
  intro hv
  have hki := kinv s.ds.na hg hk
  rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc] at hki
  have e1 := bound_act s ha hd (binv hg hb) hki hR hv
  rwa [Matrix.mulVec_mulVec,← map_mul,← mul_assoc,mul_inv_cancel_right,← mul_inv_rev] at e1

end IFreq.Tail
end

noncomputable section
namespace IFreq.Tail
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {i j : J n} {b : G}

def cut (j : J n) (v : P k n) : Triple k := ![v (e j), v (f j), v z]

def ins (j : J n) (Y : Triple k) : P k n :=
  Y 0 • (Pi.single (e j) 1 : P k n) + Y 1 • Pi.single (f j) 1 + Y 2 • Pi.single z 1

def line (i j : J n) (Y : Triple k) : P k n :=
  Pi.single (f i) 1 + ins j Y - IFreq.Q Y • Pi.single (e i) 1

theorem ins_at (m : M k n) (j : J n) (Y : Triple k) (r : I n) :
    m.mulVec (ins j Y) r = Y 0*m r (e j) + Y 1*m r (f j) + Y 2*m r z := by
  simp only [ins,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_single_one,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem line_at (m : M k n) (i j : J n) (Y : Triple k) (r : I n) :
    m.mulVec (line i j Y) r = m r (f i) + m.mulVec (ins j Y) r - IFreq.Q Y*m r (e i) := by
  simp only [line,Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_single_one,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem split_Q (hij : i ≠ j) {v : P k n} (hv : ∀ l, l ≠ i → l ≠ j → v (f l) = 0) :
    Inert.Q v = v (e i)*v (f i) + IFreq.Q (cut j v) := by
  have he (l : J n) : v (e l)*v (f l) =
      (if l=i then v (e i)*v (f i) else 0) + (if l=j then v (e j)*v (f j) else 0) := by
    by_cases h : l=i
    · subst l; simp [hij]
    by_cases h' : l=j
    · subst l; simp [hij.symm]
    simp [h,h',hv l h h']
  rw [Inert.Q,Finset.sum_congr (s₁:=Finset.univ) rfl (fun l _ => he l)]
  simp [Finset.sum_add_distrib,IFreq.Q,cut,add_assoc]

theorem ins_Q (j : J n) (Y : Triple k) : Inert.Q (ins j Y) = IFreq.Q Y := by
  rw [Inert.Q,Finset.sum_eq_single j]
  · simp [ins,IFreq.Q,e,f,z]
  · intro l _ hl
    simp [ins,e,f,z,hl]
  · simp

theorem line_Q (hij : i ≠ j) (Y : Triple k) : Inert.Q (line i j Y) = 0 := by
  rw [split_Q (i:=i) (j:=j) hij]
  · have he : cut j (line i j Y) = Y := by
      funext l
      fin_cases l <;> simp [cut,line,ins,e,f,z,hij.symm]
    rw [he]
    simp [line,ins,e,f,z,hij]
  intro l hi hj
  simp [line,ins,e,f,z,hi,hj]

theorem ins_b (hb : B g b) (hj : j.val+1=2*n) (Y : Triple k)
    {l : J n} (hl : l ≠ j) : (g b).mulVec (ins j Y) (f l) = 0 := by
  have hv : l.val ≠ j.val := fun e => hl (Fin.ext e)
  have h1 : g b (f l) (e j) = 0 := hb _ _ (by rw [ge,gf];omega)
  have h2 : g b (f l) (f j) = 0 := hb _ _ (by rw [gf,gf];omega)
  have h3 : g b (f l) z = 0 := hb _ _ (by rw [gz,gf];omega)
  rw [ins_at,h1,h2,h3,mul_zero,mul_zero,mul_zero,add_zero,add_zero]

def chart (m : M k n) (j : J n) (β : k) : Triple k →ₗ[k] Triple k where
  toFun Y := β⁻¹ • cut j (m.mulVec (ins j Y))
  map_add' Y W := by
    funext l
    fin_cases l <;> simp [cut,ins_at] <;> ring
  map_smul' c Y := by
    funext l
    fin_cases l <;> simp [cut,ins_at] <;> ring

theorem triple_scale (x : Triple k) (a : k) : IFreq.Q (a • x) = a^2 * IFreq.Q x := by
  simp only [IFreq.Q,Pi.smul_apply,smul_eq_mul]
  ring

theorem chart_Q (hg : model g) (hb : B g b) (hij : i ≠ j)
    (hj : j.val+1=2*n) (β : k) (Y : Triple k) :
    IFreq.Q (chart (g b) j β Y) = (β⁻¹)^2 * IFreq.Q Y := by
  have h := mq hg b (ins j Y)
  rw [ins_Q,split_Q hij (fun l _ hl => ins_b hb hj Y hl),ins_b hb hj Y hij,
    mul_zero,zero_add] at h
  change IFreq.Q (β⁻¹ • cut j ((g b).mulVec (ins j Y))) = _
  rw [triple_scale,h]

theorem triple_bij {A : Triple k →ₗ[k] Triple k} {μ : k} (hn : μ ≠ 0)
    (h : ∀ Y, IFreq.Q (A Y) = μ * IFreq.Q Y) : Function.Bijective A := by
  have ker (Y : Triple k) (he : A Y = 0) : Y = 0 := by
    have h0 : IFreq.Q Y = 0 := by
      apply mul_left_cancel₀ hn
      rw [← h,he,mul_zero]
      simp [IFreq.Q]
    have hh (X : Triple k) : IFreq.Q (Y+X) = IFreq.Q X := by
      apply mul_left_cancel₀ hn
      rw [← h,← h,map_add,he,zero_add]
    have h1 : Y 1 = 0 := by
      calc
        Y 1 = IFreq.Q (Y+![1,0,0]) - IFreq.Q Y := by simp [IFreq.Q];ring
        _ = 0 := by rw [hh,h0];simp [IFreq.Q]
    have h2 : Y 0 = 0 := by
      calc
        Y 0 = IFreq.Q (Y+![0,1,0]) - IFreq.Q Y := by simp [IFreq.Q];ring
        _ = 0 := by rw [hh,h0];simp [IFreq.Q]
    have h3 : Y 2 = 0 := by simpa [IFreq.Q,h1,h2] using h0
    funext l
    fin_cases l <;> simp [h1,h2,h3]
  have hinj : Function.Injective A := by
    intro x y he
    exact sub_eq_zero.mp (ker _ (by rw [map_sub,he,sub_self]))
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end IFreq.Tail
end

noncomputable section
namespace IFreq.Tail
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {i j : J n} {b : G}

def origin (m : M k n) (i j : J n) (β : k) : Triple k :=
  β⁻¹ • cut j (fun r => m r (f i))

theorem line_cut (hb : B g b) (hij : i.val < j.val) {β : k} (hβ : β ≠ 0)
    (Y : Triple k) :
    cut j ((g b).mulVec (line i j Y)) =
      β • (origin (g b) i j β + chart (g b) j β Y) := by
  have he : g b (e j) (e i) = 0 := bcol hb _ _ (by rwa [ge])
  have hf : g b (f j) (e i) = 0 := bcol hb _ _ (by rw [gf];omega)
  have hz : g b z (e i) = 0 := bcol hb _ _ (by rw [gz];omega)
  change _ = β • (β⁻¹ • cut j (fun r => g b r (f i)) +
    β⁻¹ • cut j ((g b).mulVec (ins j Y)))
  rw [← smul_add,smul_inv_smul₀ hβ]
  funext l
  fin_cases l <;> simp [cut,line_at,he,hf,hz]

theorem line_f (hb : B g b) (i : J n) (hj : j.val+1=2*n) (Y : Triple k)
    {l : J n} (hl : l ≠ j) :
    (g b).mulVec (line i j Y) (f l) = g b (f l) (f i) := by
  have hf : g b (f l) (e i) = 0 := bcol hb _ _ (by rw [gf];omega)
  rw [line_at,ins_b hb hj Y hl,hf,mul_zero,add_zero,sub_zero]

theorem line_low (hb : B g b) (hi : i.val+2=2*n) (hj : j.val+1=2*n) (Y : Triple k)
    (l : J n) (hl : l ≠ i) (hl' : l ≠ j) : (g b).mulVec (line i j Y) (f l) = 0 := by
  rw [line_f hb i hj Y hl']
  apply hb
  rw [gf,gf]
  have h1 : l.val ≠ i.val := fun h => hl (Fin.ext h)
  have h2 : l.val ≠ j.val := fun h => hl' (Fin.ext h)
  omega

theorem line_bound (hi : i.val+2=2*n) (hj : j.val+1=2*n) {v : P k n} (hv : Inert.Q v = 0)
    (hl : ∀ l, l ≠ i → l ≠ j → v (f l) = 0) {β : k} (hβ : β ≠ 0)
    (hfi : v (f i) = β) {X : Triple k} (hc : cut j v = β • X)
    {R : ℝ} (hR : 0 ≤ R) : bound i v R ↔ ‖β‖ * size X ≤ R := by
  have hij : i ≠ j := by rintro rfl;omega
  have hei : v (e i) = -(β*IFreq.Q X) := by
    rw [split_Q hij hl,hfi,hc,triple_scale] at hv
    apply mul_right_cancel₀ hβ
    calc
      _ = -(β^2 * IFreq.Q X) := eq_neg_of_add_eq_zero_left hv
      _ = _ := by ring
  have h0 : v (e j) = β*X 0 := congrFun hc 0
  have h1 : v (f j) = β*X 1 := congrFun hc 1
  have h2 : v z = β*X 2 := congrFun hc 2
  simp only [size,mul_max_of_nonneg _ _ (norm_nonneg β),mul_one,max_le_iff]
  have hq : ‖v (e i)‖ = ‖β‖*‖IFreq.Q X‖ := by rw [hei,norm_neg,norm_mul]
  rw [← hq,← norm_mul,← norm_mul,← norm_mul,← h0,← h1,← h2,← hfi]
  constructor
  · intro h
    exact ⟨⟨⟨⟨h _ (by rw [gf];omega),h _ (by rw [ge];omega)⟩,
      h _ (by rw [gf];omega)⟩,h _ (by rw [gz];omega)⟩,h _ (ge i).ge⟩
  rintro ⟨⟨⟨⟨hf,ha⟩,hb⟩,hz⟩,he⟩ r hr
  rcases r with l|l|⟨⟩
  · change i.val ≤ grade n (2*n) (e l) at hr
    rw [ge] at hr
    by_cases h : l = i
    · subst l;exact he
    have hli : l.val ≠ i.val := fun t => h (Fin.ext t)
    have hj' : l = j := Fin.ext (by omega)
    subst l
    exact ha
  · by_cases h : l=i
    · subst l;exact hf
    by_cases h' : l=j
    · subst l;exact hb
    change ‖v (f l)‖ ≤ R
    rw [hl l h h',norm_zero]
    exact hR
  exact hz

theorem line_height (hg : model g) (hb : B g b)
    (hi : i.val+2=2*n) (hj : j.val+1=2*n) (Y : Triple k) {R : ℝ} (hR : 0 ≤ R) :
    let β := g b (f i) (f i)
    bound i ((g b).mulVec (line i j Y)) R ↔
      ‖β‖ * size (origin (g b) i j β + chart (g b) j β Y) ≤ R := by
  have hij : i ≠ j := by rintro rfl;omega
  have hβ := bne hg hb (f i)
  exact line_bound hi hj ((mq hg b _).trans (line_Q hij _)) (line_low hb hi hj Y)
    hβ (line_f hb i hj Y hij) (line_cut hb (by omega) hβ Y) hR

end IFreq.Tail
end

noncomputable section
namespace IFreq
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {ord : k → ℤ} {π : k} {g : G →* M k n} {i j : J n} {x b d : G}

namespace Tail

theorem value_i (s : Scale k q ord π) (hg : model g)
    (hi : i.val+2=2*n) (hj : j.val+1=2*n) (hb : B g b) (hd : B g d)
    (hk : K g (d⁻¹*(x*b))) (ha : Fix g i x⁻¹)
    {Y : Triple k} (he : (g x⁻¹).mulVec (Pi.single (e i) 1) = line i j Y)
    (m : ℕ) :
    let β := g b⁻¹ (f i) (f i)
    size (origin (g b⁻¹) i j β + chart (g b⁻¹) j β Y) = (q:ℝ)^m →
      ord (g d (e i) (e i)) = -ord β + m := by
  let β := g b⁻¹ (f i) (f i)
  have hβ : β ≠ 0 := bne hg (binv hg hb) _
  dsimp only
  intro hsize
  have h (R : ℝ) (hR : 0 ≤ R) : ‖g d⁻¹ (e i) (e i)‖ ≤ R ↔ ‖β‖*(q:ℝ)^m ≤ R := by
    rw [← bound_rot s hg ha hb hd hk hR,mul_inv_rev,map_mul,← Matrix.mulVec_mulVec,he]
    have he' := line_height hg (binv hg hb) hi hj Y hR
    dsimp only at he'
    rw [he',hsize]
  have hu : ‖g d⁻¹ (e i) (e i)‖ = ‖β‖*(q:ℝ)^m := by
    apply le_antisymm
    · exact (h _ (mul_nonneg (norm_nonneg _) (pow_nonneg s.ds.pos.le _))).mpr le_rfl
    exact (h _ (norm_nonneg _)).mp le_rfl
  rw [s.hn _ (bne hg (binv hg hd) _),s.hn _ hβ,← zpow_natCast,← zpow_add₀ s.ds.pos.ne'] at hu
  have hv := zpow_right_injective₀ s.ds.pos s.ds.big.ne' hu
  have hinv := s.ord_mul (bne hg hd (e i)) (bne hg (binv hg hd) (e i))
  rw [bunit hg hd,s.ord_one] at hinv
  change ord (g d (e i) (e i)) = -ord β + (m:ℤ)
  omega

def baseVal (g : G →* M k n) (ord : k → ℤ) (i : J n) (b : G) (β : k) (l : J n) :=
  if l = i then -ord β else ord (g b (e l) (e l))

theorem gain (s : Scale k q ord π) (δ : J n → ℂ)
    (hi : i.val+2=2*n) (hj : j.val+1=2*n) (hδi : δ i = -(q:ℂ)⁻¹) (hδj : δ j = 1)
    {β : k} {m : ℕ} (h : ord (g d (e i) (e i)) = -ord β + m)
    (hlo : ∀ l : J n, l.val < i.val → ord (g d (e l) (e l)) = ord (g b (e l) (e l))) :
    chi g ord δ d = ev δ (baseVal g ord i b β) * (-(q:ℂ)⁻¹)^m := by
  have hterm (l : J n) :
      (δ l)^(dv g ord d l) =
        (δ l)^(baseVal g ord i b β l) * if l=i then (-(q:ℂ)⁻¹)^m else 1 := by
    rw [baseVal,dv]
    by_cases hl : l=i
    · subst l
      rw [ite_eq_left rfl,ite_eq_left rfl,h,hδi,zpow_add₀ (neg_ne_zero.mpr (inv_ne_zero s.qnz)),
        zpow_natCast]
    rw [ite_eq_right hl,ite_eq_right hl,mul_one]
    by_cases hlj : l=j
    · subst l
      rw [hδj,one_zpow,one_zpow]
    have h1 : l.val ≠ i.val := fun e => hl (Fin.ext e)
    have h2 : l.val ≠ j.val := fun e => hlj (Fin.ext e)
    rw [hlo l (by omega)]
  simp only [chi,ev,hterm,Finset.prod_mul_distrib]
  simp

end Tail
open Tail

theorem sphere (s : Scale k q ord π) (hg : model g) (h : BK g)
    (δ : J n → ℂ) (i j : J n) (hi : i.val+2=2*n) (hj : j.val+1=2*n)
    (hδi : δ i = -(q:ℂ)⁻¹) (hδj : δ j = 1) (T : Triple k → G)
    (hT : ∀ Y (l : J n), l.val < i.val →
      (g (T Y)⁻¹).mulVec (Pi.single (e l) 1) = Pi.single (e l) 1)
    (hTi : ∀ Y, (g (T Y)⁻¹).mulVec (Pi.single (e i) 1) =
      Pi.single (f i) 1 +
        (Y 0 • (Pi.single (e j) 1 : P k n) + Y 1 • Pi.single (f j) 1 + Y 2 • Pi.single z 1)
        - IFreq.Q Y • Pi.single (e i) 1)
    (a : G) :
    ∃ (c : ℂ) (A : Triple k ≃ₗ[k] Triple k) (u : Triple k) (μ : k),
      μ ≠ 0 ∧ (∀ Y, IFreq.Q (A Y) = μ*IFreq.Q Y) ∧
        ∀ Y (m : ℕ), size (u+A Y) = (q:ℝ)^m →
          phi h ord δ (T Y * a) = c * (-(q:ℂ)⁻¹)^m := by
  obtain ⟨b,hb,hk⟩ := h a
  let β := g b⁻¹ (f i) (f i)
  have hβ : β ≠ 0 := bne hg (binv hg hb) _
  have hμ : (β⁻¹)^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hβ)
  have hij : i ≠ j := by rintro rfl;omega
  have hQ := chart_Q hg (binv hg hb) hij hj β
  let A := LinearEquiv.ofBijective (chart (g b⁻¹) j β) (triple_bij hμ hQ)
  refine ⟨ev δ (baseVal g ord i b β), A, origin (g b⁻¹) i j β, (β⁻¹)^2, hμ, hQ, ?_⟩
  intro Y m hY
  obtain ⟨d,hd,hd'⟩ := h (T Y*b)
  have hx : Fix g i (T Y)⁻¹ := hT Y
  have ht : (g (T Y)⁻¹).mulVec (Pi.single (e i) 1) = line i j Y := hTi Y
  have hv := value_i s hg hi hj hb hd hd' hx ht m hY
  have hk' := phi_k s hg h δ (T Y*b) _ hk
  rw [mul_assoc,mul_inv_cancel_left] at hk'
  rw [hk',phi_at s hg h δ _ hd hd']
  exact gain s δ hi hj hδi hδj hv (fun l hl => fixed_diag s hg hx hb hd hd' hl)

end IFreq
end

end LiuInert
