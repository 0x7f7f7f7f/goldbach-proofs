import Mathlib
import Conjectures.GaussianBeal.QuarticNineteen.Normalize
import Conjectures.GaussianBeal.QuarticNineteen.Bridge
import Conjectures.GaussianBeal.QuarticNineteen.Assemble

theorem Conjectures.GaussianBeal.QuarticNineteen : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 19 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 19) := by
  intro a b c
  dsimp only
  intro ha hb hc _ ac _ hB hC he
  obtain ⟨x,y,z,h,hr,hi⟩ := GQ19.initial a b c ha hb hc ac hB hC he
  obtain ⟨f,p,q,hf⟩ := GQ19.bridge x y z h
  obtain ⟨g,u,v,hg,hit⟩ := GQ19.normalize z f p q h.hc hf
  exact GQ19.Rows.exclude z g u v h.hc h.bound hr hi hg hit

