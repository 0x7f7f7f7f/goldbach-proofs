import Conjectures.TriangleLogSaving.Ig03.Negative
import Conjectures.TriangleLogSaving.Ig03.Convolution
import Conjectures.TriangleLogSaving.Ig03.Tail

noncomputable section
namespace Swing

open Shape Extend Finset Filter IntegerGenerator
open scoped Classical Topology

theorem full_size {R : ℕ → Bool} {D : ℝ}
    (hn : value (quotient R) < 0)
    (ha : ∀ N, (∑ n ∈ sectionAt R N, increase n) ≤ reserve)
    (hs : Extend.Slow D (Shape.quotient R)) :
    ∀ᶠ m : ℕ in Filter.atTop, rate ^ m < size R m := by
  have ht : thetaB < q := by linarith [thetaB_lt,q_lower]
  have hf : quotient R 0 = 0 := (quotient R).map_zero
  have hs' (x : ℝ) (hx : 1 ≤ x) :
      |∑ n ∈ Icc 1 ⌊x⌋₊, quotient R n| ≤ D * x^thetaB := by
    rw [←scan_prefix]
    exact hs x hx
  have hn' := hn
  simp only [value_set,weightAF,scan_prefix] at hn'
  have hg : L (added R) 0 = 0 := by simp [L]
  have hb (N : ℕ) : (∑ k ∈ Icc 1 N, L (added R) k) ≤
      Real.sqrt N * reserve * Real.log N :=
    (mass_upper (added R) N).trans (mul_le_mul_of_nonneg_right
      (few (ha N)) (Real.log_natCast_nonneg _))
  obtain ⟨s,hq,hu,P,l,hp,hl,h⟩ := negative_prefix (r:=L R)
    ht q_upper q_lower reserve_pos hf hs' hn' hg (L_nn (added R)) hb (log_convolution R)
  exact tail_full hq hu hn P hp hl h

end Swing
end
