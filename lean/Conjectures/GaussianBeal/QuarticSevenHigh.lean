import Mathlib
import Conjectures.GaussianBeal.QuarticSevenHigh.Area
import Conjectures.GaussianBeal.QuarticSevenHigh.DEnd
import Conjectures.GaussianBeal.QuarticSevenHigh.XHeight
import Conjectures.GaussianBeal.QuarticSevenHigh.Normalize
import Conjectures.GaussianBeal.QuarticSevenHigh.Bridge
import Conjectures.GaussianBeal.QuarticSevenHigh.AtZero
import Conjectures.GaussianBeal.QuarticSevenHigh.Assemble

theorem Conjectures.GaussianBeal.QuarticSevenHigh : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 7 < 2 ^ 194 →
    31238 < N c →
    a ^ 3 + b ^ 4 ≠ c ^ 7) := by
  intro a b c
  dsimp only
  intro ha hb hc ab ac bc Ub Uc Lc h
  have hno := Q7H.area ha hb hc ab ac bc Ub Uc Lc h
  have gap := G347D.strong_gap ha hb hc ab ac bc Lc h hno
  obtain ⟨hB,hc',_,hpar⟩ := G347X.cap ha hb hc ab ac bc Lc h gap
  have hC : GQ7H.N c ^ 7 < 2 ^ 120 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hc' 7) (by decide)
  obtain ⟨x,y,z,hz,hr,hi⟩ := GQ7H.initial a b c ha hb hc ac hB hC ⟨hc',Lc,hpar⟩ h
  obtain ⟨f,p,q,hf⟩ := GQ7H.bridge x y z hz
  obtain ⟨g,u,v,hg,hit⟩ := GQ7H.normalize z f p q hz.hc hf
  obtain ⟨hz1,hz2,hz3⟩ := hz.bound
  rcases hg with ⟨ha,hb,hf⟩ | ⟨ha,hb,hd⟩
  · exact GQ7H.Rows.exclude z g u v hz.hc hz1 hz2 hz3 hr hi ha hb hf hit
  · exact GQ7H.AtZero.exclude z g u v hz.hc hz1 hz2 hz3 hr hi ha hb hd hit
