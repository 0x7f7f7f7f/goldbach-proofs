import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LevelSeventeen
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LevelNineteen
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.IsogenyReduction
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.Transfer
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.RationalDisk
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.HeckeNorms

section MiddleRange

/-! The first three admissible prime orders can be discharged entirely
by the explicit rational loci, before the uniform argument. -/

open WeierstrassCurve
open scoped Classical
namespace MazurTate

theorem small_pairs {p ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hp : p.Prime)
    (lo : 17 ≤ p) (hi : p < 23) (hodd : 2 < ℓ) (a b : ℚ) : ¬PairAt ℓ p a b := by
  intro pair
  obtain ⟨P,ho,hs⟩ := pair.stable hodd hp (hp.odd_of_ne_two (by omega))
  have hd : ℓ ∣ (ofJ b).j.den := by rw [ofJ_j]; exact pair.den.2.1
  have hcases : p = 17 ∨ p = 19 := by
    have aux : ∀ q : Fin 23, q.val.Prime → 17 ≤ q.val → q.val = 17 ∨ q.val = 19 := by decide
    exact aux ⟨p,hi⟩ hp lo
  rcases hcases with rfl | rfl
  · exact X017.odd_integrality _ P ho hs ℓ hℓ.out hodd hd
  · exact X019.odd_integrality _ P ho hs ℓ hℓ.out hodd hd

def LargePairsExcluded : Prop :=
  ∀ p : ℕ, p.Prime → 23 ≤ p → ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2 < ℓ →
    ∀ a b : ℚ, ¬PairAt ℓ p a b

theorem odd_iff_large : DeskTargets.MazurIsogenyOddIntegrality ↔ LargePairsExcluded := by
  rw [odd_iff_no_rational_pairs]
  constructor
  · exact fun h p hp h23 => h p hp (by omega)
  · intro h p hp h17 ℓ pr hodd a b
    rcases lt_or_ge p 23 with hi | hi
    · exact small_pairs hp h17 hi hodd a b
    · exact h p hp hi ℓ hodd a b

end MazurTate

end MiddleRange

section DiskConclusion

/-! Exclusion of rational Tate pairs on every odd disk. -/

open Curve ColemanLog CuspOperators CuspField.ClassicalJ MazurQuotient MazurTate
open scoped Classical
noncomputable section
namespace CuspZeros

variable {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime] {s : Finset Word} {b : Word → ℤ}

theorem level_exclusion (hl : 23 ≤ p) (hk : KillsFibres p s b)
    (hn : (∑ w ∈ s, b w • (CuspOperators.ClassicalJ.stable p).word ℚ w) ≠ 0) :
    ∀ a c : ℚ, ¬ PairAt p p a c := by
  intro a c pair
  obtain ⟨T,hT₀,hT,_,_,x,hx,hz⟩ := pair.disk_place
  have hs : diskOf hT ∈ (localFibres p p).atPoint x :=
    (mem_fibres (model p) (relation p)).mpr hz
  have hf := full_of_rational hx hs 1
  have hv := centered_vanish hk (CuspMove.point_nonneg x 1) hf
  rw [centered_point_disk hx hs,Nat.cast_one,one_smul] at hv
  exact hn (detect_combo (CuspOperators.ClassicalJ.stable p) ((model p).hasPoles (relation p))
    (by omega) hT₀ hT s b hv)

theorem odd_exclusion (hl : 23 ≤ p) (hℓ : 2 < ℓ) (hk : KillsFibres p s b)
    (hn : (∑ w ∈ s, b w • (CuspOperators.ClassicalJ.stable p).word ℚ w) ≠ 0) :
    ∀ a c : ℚ, ¬ PairAt ℓ p a c := by
  intro a c pair
  have hint := pair.integral_at_level hℓ hl (level_exclusion hl hk hn)
  obtain ⟨T,hT₀,hT,ha,_,x,hx,hz⟩ := pair.disk_place
  have hs : diskOf hT ∈ (localFibres p ℓ).atPoint x :=
    (mem_fibres (model p) (relation p)).mpr hz
  have safe : Safe p (diskOf hT) := safe_of_rat p ha hint
  have hT' : (diskOf hT).val ≠ 0 := (map_ne_zero (algebraMap ℚ_[ℓ] ℂ_[ℓ])).mpr hT₀
  exact hn (detect_combo (CuspOperators.ClassicalJ.stable p) ((model p).hasPoles (relation p))
    hℓ hT₀ hT s b (transfer hk hx hs hT' safe))

theorem large_exclusion (hl : 23 ≤ p) (law : AbsoluteLaw p) (hℓ : 2 < ℓ) :
    ∀ a c : ℚ, ¬ PairAt ℓ p a c := by
  obtain ⟨s,b,hn,h⟩ := integer_operator (model p) (relation p) (expansion_x p) hl law
    (CuspOperators.ClassicalJ.stable p)
  have hk : KillsFibres p s b := fun E hE hf => h E 1 hE ((Fibres.full_iff hE).mp hf)
  exact odd_exclusion hl hℓ hk hn

theorem odd_integral_of_law (law : ∀ (p : ℕ) [Fact p.Prime], 23 ≤ p → AbsoluteLaw p) :
    DeskTargets.MazurIsogenyOddIntegrality := by
  apply odd_iff_large.mpr
  intro q hq hl l inst ho
  haveI : Fact q.Prime := ⟨hq⟩
  exact large_exclusion hl (law q hl) ho

end CuspZeros

end
end DiskConclusion
