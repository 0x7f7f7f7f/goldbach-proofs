import Mathlib

noncomputable section
open Finset
namespace ZReg

def J (a b : Fin 4 → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ∑ i, a i * b i ^ k * Complex.exp (b i * (x : ℂ))

def top (K : ℕ) : Finset (Fin (K+1)) :=
  univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)

def x {K : ℕ} (p : Fin (K+1)) := Real.log ((p.val:ℝ)/K)

def box := Set.Icc (-1:ℝ) 0

theorem derivJ (a b : Fin 4 → ℂ) (k : ℕ) (u : ℝ) :
    HasDerivAt (J a b k) (J a b (k+1) u) u := by
  unfold J
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((Complex.ofRealCLM.hasDerivAt (x:=u)).const_mul (b i)).cexp).const_mul (a i * b i ^ k)
  convert h using 1
  · rfl
  · change _ = a i * b i ^ k * (Complex.exp (b i * (u : ℂ)) * (b i * ((1:ℝ):ℂ)))
    rw [Complex.ofReal_one]
    ring
end ZReg
