import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqHit
import Mathlib.Tactic.LinearCombination

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

def loc (z : ℕ) (u : ZMod P × ZMod P) : ZMod P :=
  ((z : ZMod P) + 2) * (((z : ZMod P) - 1)*u.1 + (z : ZMod P)*u.2)

theorem necessary (Z z : ℕ) (hz : 1 ≤ z) (hz' : z ≤ 2*Z) (i j : ZMod P)
    (h : (hit Z z i j).Nonempty) : Short (10*Z^2) (loc z (i,j)) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨hl,hr⟩ := (mem_filter.mp hm).2
  unfold left at hl
  unfold right at hr
  have he := (hr.scale z).sub (hl.scale (z-1))
  rw [Nat.cast_sub hz, Nat.cast_one] at he
  have hle : z*(3*Z)+(z-1)*(2*Z) ≤ 10*Z^2 := by
    have h1 := Nat.mul_le_mul_right (3*Z) hz'
    have h2 := Nat.mul_le_mul_right (2*Z) ((Nat.sub_le z 1).trans hz')
    nlinarith
  have h := he.mono hle
  convert h using 1
  unfold loc
  dsimp
  ring

private theorem cast_distinct (z z' : ℕ) (hz : z < P) (hz' : z' < P) (hne : z ≠ z') :
    (z : ZMod P) ≠ (z' : ZMod P) := by
  rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz']
  exact hne

private theorem pair_inj (z z' : ℕ) (hz : z+2 < P) (hz' : z'+2 < P) (hn : z ≠ z') :
    Function.Injective (fun u : ZMod P × ZMod P => (loc z u,loc z' u)) := by
  have hz0 : (z : ZMod P)+2 ≠ 0 := by
    simpa using cast_distinct (z+2) 0 hz (by omega) (by omega)
  have hz0' : (z' : ZMod P)+2 ≠ 0 := by
    simpa using cast_distinct (z'+2) 0 hz' (by omega) (by omega)
  have hd : (z : ZMod P) - (z' : ZMod P) ≠ 0 :=
    sub_ne_zero.mpr (cast_distinct z z' (by omega) (by omega) hn)
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [Prod.mk.injEq, loc] at h
  have h1 := mul_left_cancel₀ hz0 h.1
  have h2 := mul_left_cancel₀ hz0' h.2
  have hsum : a+b=c+d := by
    apply mul_left_cancel₀ hd
    linear_combination h1 - h2
  have ha : a=c := by
    linear_combination (z : ZMod P) * hsum - h1
  have hb : b=d := by rw [ha] at hsum; exact add_left_cancel hsum
  exact Prod.ext ha hb

def excPart (Z : ℕ) (p : ℕ × ℕ) : Finset (ZMod P × ZMod P) :=
  univ.filter fun u => p.1 ≠ p.2 ∧ Short (10*Z^2) (loc p.1 u) ∧ Short (10*Z^2) (loc p.2 u)

def exceptional (Z : ℕ) (S : Finset ℕ) : Finset (ZMod P × ZMod P) :=
  (S ×ˢ S).biUnion (excPart Z)

private theorem card_excPart (Z z z' : ℕ) (hz : z+2 < P) (hz' : z'+2 < P) :
    (excPart (P := P) Z (z,z')).card ≤ (20*Z^2+1)^2 := by
  by_cases hn : z = z'
  · simp [excPart, hn]
  let A := Icc (-((10*Z^2 : ℕ) : ℤ)) ((10*Z^2 : ℕ) : ℤ)
  let B := A.image (fun t : ℤ => (t : ZMod P))
  have hB : B.card ≤ 20*Z^2+1 := by
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  have hm (u : ZMod P) (hu : Short (10*Z^2) u) : u ∈ B := by
    obtain ⟨t,ht,he⟩ := hu
    exact mem_image.mpr ⟨t, mem_Icc.mpr (abs_le.mp ht), he⟩
  have hcard : (excPart (P := P) Z (z,z')).card ≤ (B ×ˢ B : Finset (ZMod P × ZMod P)).card := by
    refine card_le_card_of_injOn _ ?_ (pair_inj z z' hz hz' hn).injOn
    intro u hu
    obtain ⟨_,h1,h2⟩ := (mem_filter.mp hu).2
    exact mem_product.mpr ⟨hm _ h1,hm _ h2⟩
  refine hcard.trans ?_
  rw [card_product, sq (20*Z^2+1)]
  exact Nat.mul_le_mul hB hB

theorem exceptional_card (Z : ℕ) (S : Finset ℕ) (hZ : 1 ≤ Z) (hP : 40*Z^2 < P)
    (hs : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z) :
    (exceptional (P := P) Z S).card ≤ S.card^2 * (20*Z^2+1)^2 := by
  have hp (z : ℕ) (hz : z ∈ S) : z + 2 < P := by
    have := (hs z hz).2
    nlinarith
  rw [sq S.card, ← card_product]
  apply card_biUnion_le_card_mul
  rintro ⟨z,z'⟩ h
  exact card_excPart Z z z' (hp _ (mem_product.mp h).1) (hp _ (mem_product.mp h).2)

theorem sum_card_hit (Z : ℕ) (S : Finset ℕ) (hZ : 1 ≤ Z) (hP : 40*Z^2 < P)
    (hs : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z) (i j : ZMod P) :
    (∑ z ∈ S, ((hit Z z i j).card : ℝ)) ≤
      10 + if (i,j) ∈ exceptional Z S then (S.card : ℝ)*10 else 0 := by
  have hc (z : ℕ) (hz : z ∈ S) : ((hit Z z i j).card : ℝ) ≤ 10 := by
    exact_mod_cast card_hit Z z hZ hP (hs z hz) i j
  by_cases he : (i,j) ∈ exceptional Z S
  · rw [ite_eq_left he]
    refine (sum_le_sum hc).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact le_add_of_nonneg_left (by norm_num)
  rw [ite_eq_right he, add_zero]
  by_cases hv : ∃ z ∈ S, (hit Z z i j).Nonempty
  · obtain ⟨z,hz,hv⟩ := hv
    rw [sum_eq_single_of_mem z hz]
    · exact hc z hz
    intro z' hz' hne
    have hemp : hit Z z' i j = ∅ := by
      by_contra! hu
      apply he
      refine mem_biUnion.mpr ⟨(z',z),mem_product.mpr ⟨hz',hz⟩,mem_filter.mpr ⟨mem_univ _,hne,?_,?_⟩⟩
      · exact necessary Z z' (hZ.trans (hs z' hz').1) (hs z' hz').2 i j hu
      · exact necessary Z z (hZ.trans (hs z hz).1) (hs z hz).2 i j hv
    simp [hemp]
  · have hzero (z : ℕ) (hz : z ∈ S) : hit Z z i j = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun hm => hv ⟨z,hz,hm⟩)
    rw [sum_eq_zero (fun z hz => by simp [hzero z hz])]
    norm_num

end Freq

end EG02
