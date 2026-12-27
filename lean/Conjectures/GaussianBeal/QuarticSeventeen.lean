import Mathlib
import Conjectures.GaussianBeal.QuarticSeventeen.Normalize
import Conjectures.GaussianBeal.QuarticSeventeen.Bridge
import Conjectures.GaussianBeal.QuarticSeventeen.Assemble

theorem Conjectures.GaussianBeal.QuarticSeventeen : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 17 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 17) := by
  intro a b c
  dsimp only
  intro ha hb hc _ ac _ hB hC he
  obtain ⟨x,y,z,h,hr,hi⟩ := GQ17.initial a b c ha hb hc ac hB hC he
  obtain ⟨f,p,q,hf⟩ := GQ17.bridge x y z h
  obtain ⟨g,u,v,hg,hit⟩ := GQ17.normalize z f p q h.hc hf
  exact GQ17.Rows.exclude z g u v h.hc h.bound hr hi hg hit

