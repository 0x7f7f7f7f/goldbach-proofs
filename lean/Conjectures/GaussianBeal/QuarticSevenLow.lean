import Mathlib
import Conjectures.GaussianBeal.QuarticSevenLow.Normalize
import Conjectures.GaussianBeal.QuarticSevenLow.Bridge
import Conjectures.GaussianBeal.QuarticSevenLow.AtZero
import Conjectures.GaussianBeal.QuarticSevenLow.Assemble

theorem Conjectures.GaussianBeal.QuarticSevenLow : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 7 < 2 ^ 194 →
    N c ≤ 31238 →
    a ^ 3 + b ^ 4 ≠ c ^ 7) := by
  intro a b c
  dsimp only
  intro ha hb hc _ ac _ hB hC cbound he
  obtain ⟨x,y,z,h,hr,hi⟩ := GQ7L.initial a b c ha hb hc ac hB hC cbound he
  obtain ⟨f,p,q,hf⟩ := GQ7L.bridge x y z h
  obtain ⟨g,u,v,hg,hit⟩ := GQ7L.normalize z f p q h.hc hf
  rcases hg with ⟨ha,hb,hf⟩ | ⟨ha,hb,hd⟩
  · exact GQ7L.Rows.exclude z g u v h.hc h.bound hr hi ha hb hf hit
  · exact GQ7L.AtZero.exclude z g u v h.hc h.bound hr hi ha hb hd hit
