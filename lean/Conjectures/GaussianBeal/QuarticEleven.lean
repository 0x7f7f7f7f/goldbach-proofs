import Mathlib
import Conjectures.GaussianBeal.QuarticEleven.Cap
import Conjectures.GaussianBeal.QuarticEleven.Normalize
import Conjectures.GaussianBeal.QuarticEleven.Bridge
import Conjectures.GaussianBeal.QuarticEleven.Assemble

-- Bridge and zero-leading reductions adapted with allezgavin (Sol, Astra).
-- Based on rtchou67's Gaussian Beal reductions and finite verification for seven and nineteen.
-- Here a new exponent-eleven height bound limits the table, with a parity-dependent cost at two.
-- The exceptional zero-leading forms are eliminated by primitivity.

theorem Conjectures.GaussianBeal.QuarticEleven : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 11 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 11) := by
  intro a b c
  dsimp only
  intro ha hb hc ab ac bc hB hC he
  have hcap := GQ11.cap ha hb hc ab ac bc hB hC he
  obtain ⟨x,y,z,h,hr,hi⟩ := GQ11.initial a b c ha hb hc ac hB hcap he
  obtain ⟨f,p,q,hf⟩ := GQ11.bridge x y z h
  obtain ⟨g,u,v,hg,hit⟩ := GQ11.normalize z f p q h.hc hf
  exact GQ11.Rows.exclude z g u v h.hc h.bound hr hi hg hit
