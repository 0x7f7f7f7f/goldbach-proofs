import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- CUT6. NSA/Analytic.lean. hexp and hlog are imported from the arena.
   Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit

universe u
def hcOfReal (x : Hy ℝ) : Hy ℂ := hyMap Complex.ofReal x
instance : CoeHTCT (Hy ℝ) (Hy ℂ) := ⟨hcOfReal⟩

abbrev hcOfRealHom : Hy ℝ →+* Hy ℂ where
  toFun := hcOfReal
  map_zero' := by
    change hyMap Complex.ofReal (std 0) = std 0
    rw [hyMap_std,Complex.ofReal_zero]
  map_one' := by
    change hyMap Complex.ofReal (std 1) = std 1
    rw [hyMap_std,Complex.ofReal_one]
  map_add' x y := by
    obtain ⟨s,a,b,rfl,rfl⟩ := hy_pair_germ x y
    change hyMap Complex.ofReal (hyMap₂ (· + ·) (germ s a) (germ s b)) =
      hyMap₂ (· + ·) (hyMap Complex.ofReal (germ s a)) (hyMap Complex.ofReal (germ s b))
    simp only [hyMap₂_germ,hyMap_germ,Complex.ofReal_add]
  map_mul' x y := by
    obtain ⟨s,a,b,rfl,rfl⟩ := hy_pair_germ x y
    change hyMap Complex.ofReal (hyMap₂ (· * ·) (germ s a) (germ s b)) =
      hyMap₂ (· * ·) (hyMap Complex.ofReal (germ s a)) (hyMap Complex.ofReal (germ s b))
    simp only [hyMap₂_germ,hyMap_germ,Complex.ofReal_mul]

def hre (x : Hy ℂ) : Hy ℝ := hyMap Complex.re x
def him (x : Hy ℂ) : Hy ℝ := hyMap Complex.im x
def hiComplex : Hy ℂ := std Complex.I
def hconj (x : Hy ℂ) : Hy ℂ := hyMap (starRingEnd ℂ) x
def hnorm {α : Type} [Norm α] (x : Hy α) : Hy ℝ := hyMap (fun a : α => ‖a‖) x
def hcexp (x : Hy ℂ) : Hy ℂ := hyMap Complex.exp x
def hclog (x : Hy ℂ) : Hy ℂ := hyMap Complex.log x

instance : SMul (Hy ℝ) (Hy ℂ) := ⟨fun x y => hyMap₂ (fun a : ℝ => fun b : ℂ => a • b) x y⟩

instance : Algebra (Hy ℝ) (Hy ℂ) where
  algebraMap := hcOfRealHom
  commutes' _ _ := mul_comm _ _
  smul_def' x y := by
    obtain ⟨s,a,b,rfl,rfl⟩ := hy_pair_germ x y
    change hyMap₂ (fun a : ℝ => fun b : ℂ => a • b) (germ s a) (germ s b) =
      hyMap₂ (· * ·) (hyMap Complex.ofReal (germ s a)) (germ s b)
    simp only [hyMap₂_germ,hyMap_germ,Complex.real_smul]

@[simp] theorem halgebraMap_complex (x : Hy ℝ) : algebraMap (Hy ℝ) (Hy ℂ) x = ↑x := rfl

@[simp] theorem hcOfReal_inj {x y : Hy ℝ} : (x : Hy ℂ) = ↑y ↔ x=y :=
  hcOfRealHom.injective.eq_iff

@[simp] theorem hcOfReal_zero : hcOfReal 0 = 0 := map_zero hcOfRealHom
@[simp] theorem hcOfReal_one : hcOfReal 1 = 1 := map_one hcOfRealHom
@[simp] theorem hcOfReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    hcOfReal ofNat(n) = ofNat(n) := map_ofNat hcOfRealHom n
@[simp] theorem hcOfReal_natCast (n : ℕ) : hcOfReal ↑n = ↑n := map_natCast hcOfRealHom n
@[simp] theorem hcOfReal_intCast (n : ℤ) : hcOfReal ↑n = ↑n := map_intCast hcOfRealHom n
@[simp] theorem hcOfReal_ratCast (n : ℚ) : hcOfReal ↑n = ↑n := map_ratCast hcOfRealHom n

@[simp] theorem hcOfReal_hnatCast (n : Hy ℕ) :
    hcOfReal (hnatToReal n) = hyMap (fun k : ℕ => (k : ℂ)) n := by
  obtain ⟨s,a,rfl⟩ := hy_single_germ n
  simp only [hcOfReal,hnatToReal,hyMap_germ,Complex.ofReal_natCast]

@[simp] theorem hcOfReal_hintCast (n : Hy ℤ) :
    hcOfReal (hintToReal n) = hyMap (fun k : ℤ => (k : ℂ)) n := by
  obtain ⟨s,a,rfl⟩ := hy_single_germ n
  simp only [hcOfReal,hintToReal,hyMap_germ,Complex.ofReal_intCast]

@[simp] theorem hcOfReal_hratCast (n : Hy ℚ) :
    hcOfReal (hyMap (fun k : ℚ => (k : ℝ)) n) = hyMap (fun k : ℚ => (k : ℂ)) n := by
  obtain ⟨s,a,rfl⟩ := hy_single_germ n
  simp only [hcOfReal,hyMap_germ,Complex.ofReal_ratCast]

@[simp] theorem hcOfReal_add (x y : Hy ℝ) :
    hcOfReal (x+y) = (x : Hy ℂ) + ↑y := map_add hcOfRealHom x y
@[simp] theorem hcOfReal_mul (x y : Hy ℝ) :
    hcOfReal (x*y) = (x : Hy ℂ) * ↑y := map_mul hcOfRealHom x y
@[simp] theorem hcOfReal_sub (x y : Hy ℝ) :
    hcOfReal (x-y) = (x : Hy ℂ) - ↑y := map_sub hcOfRealHom x y
@[simp] theorem hcOfReal_div (x y : Hy ℝ) :
    hcOfReal (x/y) = (x : Hy ℂ) / ↑y := map_div₀ hcOfRealHom x y
@[simp] theorem hcOfReal_neg (x : Hy ℝ) : hcOfReal (-x) = -(x : Hy ℂ) :=
  map_neg hcOfRealHom x
@[simp] theorem hcOfReal_pow (x : Hy ℝ) (n : ℕ) :
    hcOfReal (x^n) = (x : Hy ℂ)^n := map_pow hcOfRealHom x n

end Conjectures.Bsd.ShaInitialV2.W2
