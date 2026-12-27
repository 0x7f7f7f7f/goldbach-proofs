import Mathlib
import Conjectures.GaussianBeal.CubeLargePair.PairLine
import Conjectures.GaussianBeal.CubesThirteen.Factor
import Conjectures.GaussianBeal.CubesThirteen.Sieve
import Conjectures.GaussianBeal.CubesThirteen.Constants
import Conjectures.GaussianBeal.CubesThirteen.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem Conjectures.GaussianBeal.CubesThirteen : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ 13) := by
  intro a b c
  dsimp only
  intro ha hb hc hab hac hbc h
  have hr : Nat.Prime 13 := by decide
  obtain ⟨d,e,k,hk,hd,he,hde,hd0,he0,he2,hk3⟩ :=
    CubesThirteen.factor hr le_rfl ha hb hc hab hac hbc h
  let s : CubesThirteen.Data :=
    ⟨a,b,d,e,k,13,le_rfl,hk,hd,he,hde,hd0,he0,he2,hk3⟩
  have hg := global_of_spectral @Spectral.inequality localBridge
  obtain ⟨bd,be⟩ := s.bounds hg CubesThirteen.valid CubesThirteen.expense
  exact CubesThirteen.sieve ha hb hc hab hac hbc h hk hd he hde hd0 he0 he2 hk3 bd be
