import Conjectures.GaussianBeal.CubeLargePair.PairLine

namespace CubesSeven

open GaussianBealOdd OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private theorem integral337 : Exclude 3 3 7 := by
  exact exclude33k (global_of_spectral @Spectral.inequality localBridge)
    (show Nat.Prime 7 by decide) (by decide)

theorem area {a b c : GaussianInt}
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (h : a^3+b^3=c^7) :
    a.re*b.im ≠ a.im*b.re := by
  intro eq
  have s : GaussianBealOdd.Solution a b c 3 3 7 :=
    ⟨ha,hb,hc,le_rfl,le_rfl,by decide,ab,ac,bc,h⟩
  have col : Parallel (a^3) (b^3) := by
    obtain ⟨u,m,n,_,h₁,h₂⟩ := GaussianBealOdd.common ab ((nontrivial_iff a).mp ha).1 eq
    rw [h₁, h₂, mul_pow, mul_pow, ← Int.cast_pow, ← Int.cast_pow]
    have aux (p q : ℤ) (z : GaussianInt) :
        Parallel ((p : GaussianInt) * z) ((q : GaussianInt) * z) := by
      simp [Parallel] <;> ring
    exact aux (m^3) (n^3) (u^3)
  obtain ⟨w,d,e,hw,ad,be,ce⟩ := GaussianBealOdd.line s col
  obtain ⟨x,hx,dx⟩ := odd_length s.ha (by decide : Odd 3) (length_eq ad hw)
  obtain ⟨y,hy,ey⟩ := odd_length s.hb (by decide : Odd 3) (length_eq be hw)
  obtain ⟨z,hz,fz⟩ := odd_length s.hc (by decide : Odd 7) (length_eq ce hw)
  have xy : IsCoprime (a^3) (b^3) := ab.pow_left.pow_right
  have yz : IsCoprime (b^3) (c^7) := bc.pow_left.pow_right
  have xz : IsCoprime (a^3) (c^7) := ac.pow_left.pow_right
  rw [ad, be] at xy
  rw [be, ce] at yz
  rw [ad, ce] at xz
  have d_e := PairLine.cop_mag xy
  have e_f := PairLine.cop_mag yz
  have d_f := PairLine.cop_mag xz
  rw [dx, ey] at d_e
  rw [ey, fz] at e_f
  rw [dx, fz] at d_f
  exact integral337 (a := x) (b := y) (c := z)
    ⟨pow_pos hx _, pow_pos hy _, pow_pos hz _, d_e, e_f, d_f, by omega⟩

end CubesSeven
