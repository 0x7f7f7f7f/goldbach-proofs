import Mathlib
import Conjectures.GaussianBeal.QuinticSevenGap.Finish
import Conjectures.GaussianBeal.QuinticSevenGap.Residues
import Conjectures.GaussianBeal.QuinticSevenGap.Extract
import Conjectures.GaussianBeal.QuinticSevenGap.Sector

/-!
The two shifted coordinates of b are decomposed modulo 9 and 13, so
both quotients are below 228. The 84,838 sector points of c produce
21,004,550 pairs of residue classes. A grid of bits indexed by those
two quotients is intersected with necessary cubic residue conditions
at the two roots of -1 for each split prime from 37 through 193.

The first two phase functions in Tables reduce to the desired offsets
simultaneously at all eight primes. Grid places one in every third row
of each of three products to avoid carries. Sparse remaining bits are
checked by further residue conditions and a direct divisibility test.
-/

theorem Conjectures.GaussianBeal.QuinticSevenGap : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 85 < max (N b ^ 5) (N c ^ 7) →
    N c ^ 7 < N b ^ 5 →
    N b ≤ 177101353 →
    N c ≤ 215045 →
    1825676 < N b →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 7) := by
  intro a b c
  dsimp only
  intro _ha _hb hc _hab _hac hbc _high _ord hB hC _low hs he
  obtain ⟨x,y,hx,hy,hlo,hhi,hxr,hyi⟩ := QSG.cbox hc hC hs
  obtain ⟨hr,hr',hi,hi'⟩ := G33.b_box hB
  obtain ⟨h9,h13⟩ := QSG.residues hxr hyi hB he
  let u := (b.re + 13307).toNat
  let v := (b.im + 13307).toNat
  have hu : u < 26615 := by unfold u; omega
  have hv : v < 26615 := by unfold v; omega
  have surv : G33.Survive x y 7 u v := by
    intro p e hp h
    refine ⟨G33.val p e a, G33.val_lt hp e a, ?_⟩
    have hproj := G33.reduce_pow hp h he
    rw [G33.val_natCast hp hxr hyi, G33.val_shift hp hr hi] at hproj
    exact hproj
  exact QSG.blocked_false hxr hyi hB hc hbc
    (QSG.spot_sound hu hv h9 h13 surv (QSG.complete hx y hy hlo hhi))

