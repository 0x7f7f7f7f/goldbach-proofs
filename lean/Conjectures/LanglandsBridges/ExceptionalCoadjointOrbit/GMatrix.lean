import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GMask
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GTable

noncomputable section
open scoped Classical
open Matrix
namespace ECO


private def gb (x y : Vec 2) : ℤ :=
  x 0 * y 0 + 3 * x 1 * y 1 - 3 * x 0 * y 1

private theorem eq_gb (x y : Vec 2) : B 2 x y = gb x y := g_B x y

private def gCount (u v : Vec 2) : ℕ :=
  ((Finset.range 3).filter (fun m => gRoot (v - (m+1) • u) = true)).card

private def entry (i : Fin 6) (d : ℕ) (l j : GIdx) : ℤ :=
  let u := gList i
  let v := root gList j
  match j with
  | .inl q =>
    if d = 1 then
      if root gList l = u then (gb u (e q) + gb (e q) u) / len 2 q else 0
    else 0
  | .inr _ =>
    if v = -u then
      match l with
      | .inl q => if d = 1 then u q * len 2 q / gb u u else 0
      | .inr _ => if d = 2 then (if root gList l = u then 1 else 0) else 0
    else
      if root gList l = v + d • u then ↑(Nat.choose (gCount u v + d) d) else 0

private def maskEntry (i : Fin 6) (d : Fin 4) (l j : GIdx) : ℤ :=
  if (gMasks i d (gIndex j)).testBit (gIndex l).val then 1 else 0

set_option maxHeartbeats 30000000 in
private theorem entry_check :
    ∀ (i : Fin 6) (l j : GIdx),
      entry i 1 l j % 2 = maskEntry i 1 l j ∧
      entry i 2 l j % 2 = maskEntry i 2 l j ∧
      entry i 3 l j % 2 = maskEntry i 3 l j := by
  decide +kernel

private theorem gCount_eq (u v : Vec 2) :
    ((Finset.range 3).filter (fun m => isRoot gList (v - (m+1) • u))).card = gCount u v :=
  congrArg Finset.card (Finset.filter_congr (fun _ _ => g_root_iff g_good _))

private theorem cast_mask (S : Type) [CommRing S] [CharP S 2]
    (i : Fin 6) (d : Fin 4) (l j : GIdx)
    (h : entry i d.val l j % 2 = maskEntry i d l j) :
    (entry i d.val l j : S) = gCoeff S i d l j := by
  have hc : (entry i d.val l j : S) = (maskEntry i d l j : S) := by
    rw [CharP.intCast_eq_intCast S 2]
    change entry i d.val l j % 2 = maskEntry i d l j % 2
    rw [← h, Int.emod_emod]
  simpa only [maskEntry, Int.cast_ite, Int.cast_one, Int.cast_zero, gCoeff, gMaskMat,
    of_apply] using hc

private theorem sum_three {S : Type} [CommRing S] (f : ℕ → S) :
    ∑ d ∈ Finset.Icc 1 3, f d = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (show 1 ≤ 2+1 by decide),
    Finset.sum_Icc_succ_top (show 1 ≤ 1+1 by decide)]
  simp

theorem g_gen_mask (S : Type) [CommRing S] [CharP S 2] (i : Fin 6) :
    gen gList S 2 i = gCoeff S i 1 := by
  ext l j
  rw [← cast_mask S i 1 l j (entry_check i l j).1]
  cases j with
  | inl q =>
    simp [gen, entry, eq_gb, CharTwo.neg_eq]
  | inr j =>
    by_cases h : root gList (.inr j) = -gList i
    · cases l <;> simp [gen, entry, h, eq_gb, CharTwo.neg_eq]
    · simp [gen, entry, h, ← gCount_eq, CharTwo.neg_eq]

theorem g_step_mask {S : Type} [CommRing S] [CharP S 2] (i : Fin 6) (t : S) :
    step gList 2 i t = (1 : Matrix GIdx GIdx S) + t • gCoeff S i 1 +
      t^2 • gCoeff S i 2 + t^3 • gCoeff S i 3 := by
  ext l j
  obtain ⟨h₁, h₂, h₃⟩ := entry_check i l j
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    ← cast_mask S i 1 l j h₁, ← cast_mask S i 2 l j h₂, ← cast_mask S i 3 l j h₃]
  cases j with
  | inl q =>
    simp [step, entry, eq_gb, CharTwo.neg_eq, mul_ite, mul_comm]
  | inr j =>
    by_cases h : root gList (.inr j) = -gList i
    · cases l <;> simp [step, entry, h, eq_gb, CharTwo.neg_eq, mul_ite, mul_comm]
    · simp [step, entry, h, ← gCount_eq, CharTwo.neg_eq, sum_three, mul_ite, mul_comm, add_assoc]

end ECO
