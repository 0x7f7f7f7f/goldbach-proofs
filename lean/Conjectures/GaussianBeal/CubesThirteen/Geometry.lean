import Conjectures.GaussianBeal.CubesThirteen.Local
import Conjectures.GaussianBeal.SeventeenThreeHigh.Core

noncomputable section
namespace CubesThirteen
open SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

structure Data where
  a : GaussianInt
  b : GaussianInt
  d : GaussianInt
  e : GaussianInt
  k : ℕ
  r : ℕ
  hr : 13 ≤ r
  hk : k ≤ 1
  hd : (3:GaussianInt)^k * (a+b) = d^r
  he : a^2-a*b+b^2 = 3^k*e^r
  hde : IsCoprime d e
  hd0 : d ≠ 0
  he0 : e ≠ 0
  he2 : ¬2 ∣ gN e
  hk3 : k = 1 → (3:GaussianInt) ∣ d

namespace Data
variable (s : Data)
variable {K : Type*} [Field K] [CharZero K]

def Y (f : GaussianInt →+* K) (w : K) : K :=
  f (s.a + s.b) / (hex.det w)^s.k

def X (f : GaussianInt →+* K) (w : K) : K :=
  -w * s.Y f w + (hex.det w)^(1-s.k) * f s.b

def Z (f : GaussianInt →+* K) (w : K) : K :=
  s.Y f w - s.X f w

def lhs (b : Bool) (f : GaussianInt →+* K) (w : K) :=
  if b then s.X f w else s.Y f w

def rhs (b : Bool) (f : GaussianInt →+* K) (w : K) :=
  if b then -s.Z f w else s.Z f w

lemma det_sq {w : K} (hw : hex.Root w) : (hex.det w)^2 = -3 := by
  simp [Root,Shape.e,det,vel] at *
  linear_combination 4*hw

lemma det_ne {w : K} (hw : hex.Root w) : hex.det w ≠ 0 := by
  intro eq
  have h := det_sq hw
  rw [eq] at h
  norm_num at h

lemma Y_eq (f : GaussianInt →+* K) (w : K) :
    s.Y f w = f (s.d^s.r) / ((3:K)^s.k*(hex.det w)^s.k) := by
  unfold Y
  rw [← s.hd,map_mul,map_pow,map_ofNat,← div_div,mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]

lemma XZ (f : GaussianInt →+* K) {w : K} (hw : hex.Root w) :
    s.X f w * s.Z f w = (-1:K)^s.k * f (s.e^s.r) := by
  have eq := congrArg f s.he
  rw [map_add,map_sub,map_pow,map_mul,map_pow,map_mul,map_pow,map_ofNat] at eq
  have root : w^2+w+1 = 0 := by simpa [Root,Shape.e] using hw
  have h2 := det_sq hw
  have h1 : hex.det w = 2*w+1 := by simp [det,vel,Shape.e]; ring
  have hu := det_ne hw
  have hk := s.hk
  rcases (show s.k = 0 ∨ s.k = 1 by omega) with h|h
  · simp only [Z,X,Y,h,pow_zero,div_one,Nat.sub_zero,pow_one,map_add,one_mul] at eq ⊢
    rw [h1]
    linear_combination eq - (f s.a - f s.b)^2 * root
  · simp only [Z,X,Y,h,pow_one,Nat.sub_self,pow_zero,map_add,one_mul] at eq ⊢
    field_simp [hu]
    rw [h1]
    linear_combination eq + (4 * f (s.e ^ s.r) - (f s.a - f s.b)^2) * root

lemma Y_ne (f : GaussianInt →+* K) {w : K} (hw : hex.Root w) (hd : f s.d ≠ 0) :
    s.Y f w ≠ 0 := by
  rw [s.Y_eq,map_pow]
  exact div_ne_zero (pow_ne_zero _ hd) (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (det_ne hw)))

lemma XZ_ne (f : GaussianInt →+* K) {w : K} (hw : hex.Root w) (he : f s.e ≠ 0) :
    s.X f w ≠ 0 ∧ s.Z f w ≠ 0 := by
  rw [← mul_ne_zero_iff,s.XZ f hw,map_pow]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ he)

lemma Y_flip (f : GaussianInt →+* K) (w : K) :
    s.Y f (-w-1) = (-1:K)^s.k * s.Y f w := by
  unfold Y
  rw [show hex.det (-w-1) = - hex.det w by simp [det,vel,Shape.e]; ring]
  rcases (show s.k = 0 ∨ s.k = 1 by have := s.hk; omega) with h|h <;> simp [h,div_neg]

lemma X_flip (f : GaussianInt →+* K) (w : K) :
    s.X f (-w-1) = (-1:K)^s.k * s.Z f w := by
  unfold Z X
  rw [s.Y_flip,show hex.det (-w-1) = -hex.det w by simp [det,vel,Shape.e]; ring]
  have hk := s.hk
  rcases (show s.k = 0 ∨ s.k = 1 by omega) with h|h <;> simp [h] <;> ring

lemma incident (b : Bool) (f : GaussianInt →+* K) {w : K} (hw : hex.Root w)
    (hd : f s.d ≠ 0) (he : f s.e ≠ 0) :
    s.lhs b f w ≠ 0 ∧ s.rhs b f w ≠ 0 ∧ s.lhs b f w ≠ s.rhs b f w := by
  have hy := s.Y_ne f hw hd
  obtain ⟨hx,hz⟩ := s.XZ_ne f hw he
  cases b
  · exact ⟨hy,hz,fun h => hx (by
      change s.Y f w = s.Y f w - s.X f w at h
      linear_combination h)⟩
  · exact ⟨hx,neg_ne_zero.mpr hz,fun h => hy (by
      change s.X f w = -(s.Y f w - s.X f w) at h
      linear_combination h)⟩

end Data
end CubesThirteen
