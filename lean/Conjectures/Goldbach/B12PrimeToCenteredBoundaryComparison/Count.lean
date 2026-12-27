import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Basic

noncomputable section
namespace B12P.Core
open Finset

def hit (k m : ℕ) : ℝ := if 0 < m ∧ k ∣ m then 1 else 0

def resSet (X q r : ℕ) := (Icc 1 X).filter (fun m => m % q = r % q)

lemma res_upper (X q r : ℕ) : (resSet X q r).card ≤ X / q + 1 := by
  rw [← card_range (X / q + 1)]
  apply card_le_card_of_injOn (fun m => m / q)
  · intro m hm
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp
      (mem_filter.mp hm).1).2))
  · intro a ha b hb h
    change a / q = b / q at h
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    calc
      a = a % q + q * (a / q) := (Nat.mod_add_div a q).symm
      _ = b := by rw [he,h,Nat.mod_add_div]

lemma res_lower (X r : ℕ) {q : ℕ} (hq : 0 < q) : X / q ≤ (resSet X q r).card := by
  have hr : ∃ y : ℕ, 1 ≤ y ∧ y ≤ q ∧ y % q = r % q := by
    by_cases hz : r % q = 0
    · exact ⟨q,hq,le_rfl,by rw [Nat.mod_self,hz]⟩
    exact ⟨r % q,Nat.pos_of_ne_zero hz,(Nat.mod_lt r hq).le,Nat.mod_mod _ _⟩
  obtain ⟨y,hy,hyq,hyr⟩ := hr
  rw [← card_range (X / q)]
  apply card_le_card_of_injOn (fun j => y + q * j)
  · intro j hj
    change y + q * j ∈ resSet X q r
    have hjq : q * (j+1) ≤ X :=
      (Nat.mul_le_mul_left q (mem_range.mp hj)).trans (Nat.mul_div_le X q)
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,?_⟩,by rw [Nat.add_mul_mod_self_left,hyr]⟩
    rw [Nat.mul_succ] at hjq
    omega
  · intro i hi j hj h
    exact Nat.mul_left_cancel hq (Nat.add_left_cancel h)

lemma res_error (X r : ℕ) {q : ℕ} (hq : 0 < q) :
    |((resSet X q r).card : ℝ) - (X : ℝ) / q| ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo : ((X / q : ℕ) : ℝ) ≤ (resSet X q r).card := by exact_mod_cast res_lower X r hq
  have hhi : ((resSet X q r).card : ℝ) ≤ ((X / q : ℕ) : ℝ) + 1 := by exact_mod_cast res_upper X q r
  have hd : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / q := by
    rw [le_div_iff₀ hq0]
    exact_mod_cast Nat.div_mul_le_self X q
  have hu : (X : ℝ) / q < ((X / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hq0]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (X / q))
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

def aCount (n q X k : ℕ) :=
  ((range (X+1)).filter (fun m => m % q = n % q)).filter (fun m => 0 < m ∧ k ∣ m)

lemma AP_hit_eq (n q X k : ℕ) : AP n q X (hit k) = (aCount n q X k).card := by
  rw [AP,aCount,← sum_boole]
  rfl

def countMain (n q X k : ℕ) : ℝ :=
  if Nat.gcd k q ∣ n then (X : ℝ) * Nat.gcd k q / ((q : ℝ) * k) else 0

theorem AP_hit {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (n X : ℕ) :
    |AP n q X (hit k) - countMain n q X k| ≤ 1 := by
  rw [AP_hit_eq,countMain]
  by_cases hg : Nat.gcd k q ∣ n
  · rw [ite_eq_left hg]
    obtain ⟨r,hrk,hrq⟩ := Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr hg).symm
    have he : aCount n q X k = resSet X (Nat.lcm k q) r := by
      ext m
      simp only [aCount,resSet,mem_filter,mem_range,mem_Icc]
      change (((m < X + 1) ∧ m ≡ n [MOD q]) ∧ 0 < m ∧ k ∣ m) ↔
        (1 ≤ m ∧ m ≤ X) ∧ m ≡ r [MOD Nat.lcm k q]
      rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
      constructor
      · rintro ⟨⟨hm,hq⟩,hm0,hk⟩
        exact ⟨⟨hm0,Nat.le_of_lt_succ hm⟩,
          (Nat.modEq_zero_iff_dvd.mpr hk).trans hrk.symm,hq.trans hrq.symm⟩
      · rintro ⟨⟨hm0,hm⟩,hk,hq⟩
        exact ⟨⟨Nat.lt_succ_of_le hm,hq.trans hrq⟩,hm0,Nat.modEq_zero_iff_dvd.mp (hk.trans hrk)⟩
    have hl : 0 < Nat.lcm k q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hk.ne' hq.ne')
    have hm : (X : ℝ) * Nat.gcd k q / ((q : ℝ) * k) = (X : ℝ) / Nat.lcm k q := by
      rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,← Nat.cast_mul,
        Nat.gcd_mul_lcm,Nat.cast_mul,mul_comm (k : ℝ)]
    rw [he,hm]
    exact res_error X r hl
  · have he : aCount n q X k = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro m hm
      obtain ⟨hm,_,hkm⟩ := mem_filter.mp hm
      have hm' : m ≡ n [MOD q] := (mem_filter.mp hm).2
      exact hg ((hm'.dvd_iff (Nat.gcd_dvd_right k q)).mp
        ((Nat.gcd_dvd_left k q).trans hkm))
    simp [he,hg]

end B12P.Core
