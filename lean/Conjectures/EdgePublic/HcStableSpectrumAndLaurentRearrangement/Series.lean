import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Stable

theorem series : ∀ (q:ℝ) (r N b k j e:ℕ) (w:Fin k → ℕ) (T:ℂ),
      let d:=r+2*N
      let L:ℤ:=(r:ℤ)+2*N-j-↑(∑ i,w i)
      let a:ℂ:=(↑(q^(-((b:ℤ)*L))):ℂ)*T^(2*N*b)
      1<q → 0<b → e<b → j≤N → (∀ i, w i≤N) →
      (∀ v:ℕ, let u:=b*v+e
        (↑(q^(-((d*u:ℕ):ℤ)+↑(b*v*(∑ i,w i))+↑(b*j*v))):ℂ)*T^(2*N*u)=
          (↑(q^(-((d*e:ℕ):ℤ))):ℂ)*T^(2*N*e)*a^v) ∧
      ∀ m n:ℕ, (1-a)*(∑ v∈Finset.range n, a^(m+v))=a^m-a^(m+n) := by
  intro q r N b k j e w T d L a hq _hb _he _hj _hw
  constructor
  · intro v u
    have hq0 : q ≠ 0 := by linarith
    have hz : -((d*u:ℕ):ℤ)+↑(b*v*(∑ i,w i))+↑(b*j*v) =
        -((d*e:ℕ):ℤ) + (-((b:ℤ)*L)) * (v:ℤ) := by
      dsimp [d, u, L]
      push_cast
      ring
    have ht : 2*N*u = 2*N*e + (2*N*b)*v := by
      dsimp [u]
      ring
    dsimp only [a]
    rw [hz, ht, zpow_add₀ hq0, zpow_mul, zpow_natCast, Complex.ofReal_mul,
      Complex.ofReal_pow, pow_add, pow_mul, mul_pow]
    ring
  · intro m n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, ← Nat.add_assoc, pow_succ]
      ring

end Stable
