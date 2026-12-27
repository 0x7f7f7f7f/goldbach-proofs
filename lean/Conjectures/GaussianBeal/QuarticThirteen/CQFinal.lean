import Conjectures.GaussianBeal.QuarticThirteen.CQAllAxis
import Conjectures.GaussianBeal.QuarticThirteen.CQReduce
import Conjectures.GaussianBeal.QuarticThirteen.CQSpan

namespace QuarticOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem noThirteen (all : Code.Span 0 297000) : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 13 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 13) := by
  intro a b c
  dsimp only
  intro ha hb hc _ ac _ hB hC he
  obtain ⟨z,f,p,q,rx,ry,_,cm,cz,hf,hit⟩ := reduce_odd (k0:=6) a b c ha hb hc ac hB hC he
  rcases hf with ⟨ha, _⟩ | ⟨ha, rb, _⟩
  · obtain ⟨g,u,v,hga,hgb,hs,ht⟩ := TightForms.rightSide ha hit
    exact Code.exclude cm cz rx ry hga hgb hs ht all
  · exact Axis.noAxis ha rb hit rx ry cm cz

end QuarticOdd
