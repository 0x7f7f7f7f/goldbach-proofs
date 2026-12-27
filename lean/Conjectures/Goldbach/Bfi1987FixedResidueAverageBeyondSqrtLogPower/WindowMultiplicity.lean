import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowEnergy
-- SPDX-License-Identifier: Apache-2.0

/- Bounded multiplicity for the derivative displacement a(r-B). Its
first coordinate is a positive divisor of the absolute displacement. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N]

def offsets (A B : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2*A)) ×ˢ (range (2*B))).filter (fun p => mark A p.1 ∧ p.2 ≠ B)

def dispZ (B : ℕ) (p : ℕ × ℕ) := (p.1:ℤ)*((p.2:ℤ)-B)

def disp (N B : ℕ) (p : ℕ × ℕ) : ZMod N := p.1 • stepB N B p.2

lemma disp_cast (N B : ℕ) (p : ℕ × ℕ) :
    (dispZ B p : ZMod N) = disp N B p := by
  simp [dispZ,disp,stepB,nsmul_eq_mul]

lemma disp_abs {A B : ℕ} {p : ℕ × ℕ} (hp : p ∈ offsets A B) :
    0 < (dispZ B p).natAbs ∧ (dispZ B p).natAbs < 2*A*B := by
  obtain ⟨hr,hm,hne⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hr
  rw [mem_range] at ha hb
  have hap := hm.1
  have hb0 : 0 < B := by omega
  have ht : ((p.2:ℤ)-B).natAbs ≤ B := by omega
  rw [dispZ,Int.natAbs_mul,Int.natAbs_natCast]
  exact ⟨Nat.mul_pos hap (by omega),
    (Nat.mul_le_mul_left _ ht).trans_lt (Nat.mul_lt_mul_of_pos_right ha hb0)⟩

omit [NeZero N] in
lemma disp_lift {A B : ℕ} (hN : 4*A*B ≤ N) {p p' : ℕ × ℕ}
    (hp : p ∈ offsets A B) (hp' : p' ∈ offsets A B)
    (h : disp N B p = disp N B p') : dispZ B p = dispZ B p' := by
  have h₀ : (((dispZ B p - dispZ B p' : ℤ)) : ZMod N) = 0 := by
    rw [Int.cast_sub,disp_cast,disp_cast,h,sub_self]
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
  by_contra hn
  have hh := Int.natAbs_le_of_dvd_ne_zero hdvd (sub_ne_zero.mpr hn)
  rw [Int.natAbs_natCast] at hh
  have hb := (Int.natAbs_sub_le _ _).trans_lt
    (add_lt_add (disp_abs hp).2 (disp_abs hp').2)
  exact hb.not_ge ((show 2*A*B+2*A*B=4*A*B by ring).le.trans (hN.trans hh))

def DivisorBound (A B K : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n < 2*A*B → n.divisors.card ≤ K

omit [NeZero N] in
lemma offset_count {A B K : ℕ} (hA : 2 ≤ A) (hN : 4*A*B ≤ N)
    (hK : DivisorBound A B K) (y : ZMod N) :
    ((offsets A B).filter (fun p => disp N B p = y)).card ≤ K := by
  let S := (offsets A B).filter (fun p => disp N B p = y)
  have hpair (p p') (hp : p ∈ S) (hp' : p' ∈ S) : dispZ B p = dispZ B p' :=
    disp_lift hN (mem_filter.mp hp).1 (mem_filter.mp hp').1
      ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm)
  have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    rintro ⟨a,r⟩ ha ⟨b,s⟩ hb he
    have hl := hpair _ _ ha hb
    change a = b at he
    subst b
    have hp : 0 < a := (mem_filter.mp (mem_filter.mp ha).1).2.1.1
    have hne : (a:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [dispZ] at hl
    have hr := mul_left_cancel₀ hne hl
    congr 1
    omega
  change S.card ≤ K
  rcases S.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  have hd := disp_abs (mem_filter.mp hp).1
  rw [← card_image_of_injOn hinj]
  refine (card_le_card ?_).trans (hK _ hd.1 hd.2)
  intro a ha
  obtain ⟨p',hp',rfl⟩ := mem_image.mp ha
  have hmark : mark A p'.1 := (mem_filter.mp (mem_filter.mp hp').1).2.1
  refine Nat.mem_divisors.mpr ⟨?_,hd.1.ne'⟩
  rw [hpair _ _ hp hp',dispZ,Int.natAbs_mul,Int.natAbs_natCast]
  exact dvd_mul_right .. 

lemma offset_sum {A B K : ℕ} (hA : 2 ≤ A) (hN : 4*A*B ≤ N)
    (hK : DivisorBound A B K) (F : ZMod N → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ p ∈ offsets A B, F (disp N B p) ≤ K * ∑ y, F y := by
  rw [← sum_fiberwise _ (disp N B) (fun p => F (disp N B p)),mul_sum]
  apply sum_le_sum
  intro y _
  calc
    _ = ∑ _p ∈ (offsets A B).filter (fun p => disp N B p = y), F y :=
      sum_congr rfl (fun p hp => congrArg F (mem_filter.mp hp).2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (offset_count hA hN hK y)) (hF y)

end Conjectures.Goldbach.Maynard11over21.Single
