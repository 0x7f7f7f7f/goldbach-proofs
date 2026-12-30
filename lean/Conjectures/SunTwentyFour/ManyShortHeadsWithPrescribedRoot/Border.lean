import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Weight

open Finset
namespace Heads
def border (k v m n : ℕ) : ℝ :=
  (((n-m).divisors.filter fun d => k ≤ d ∧ v*d^2 ≤ n ∧ n < v*(d+2*k)^2).card : ℝ)

private lemma border_column (X k v m d : ℕ) (hd : 1 ≤ d) (hu : v ≤ 8) :
    ((Icc 1 X).filter fun n => d ∈ (n-m).divisors.filter
      (fun i => k ≤ i ∧ v*i^2 ≤ n ∧ n < v*(i+2*k)^2)).card ≤ 64*k := by
  let S := (Icc 1 X).filter fun n => d ∈ (n-m).divisors.filter
      (fun i => k ≤ i ∧ v*i^2 ≤ n ∧ n < v*(i+2*k)^2)
  have hr {n : ℕ} (hn : n ∈ S) : m % d = n % d := by
    obtain ⟨hdiv,hpos⟩ := Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hn).2).1
    exact (Nat.modEq_iff_dvd' (by omega : m ≤ n)).mpr hdiv
  have hi : Set.InjOn (fun n : ℕ => n/d) S := by
    intro a ha b hb he
    change a / d = b / d at he
    have h := Nat.mod_add_div a d
    rw [← hr ha, he, hr hb, Nat.mod_add_div] at h
    exact h.symm
  have hmap : Set.MapsTo (fun n : ℕ => n/d) S (Ico (v*d) (v*d+64*k) : Finset ℕ) := by
    intro n hn
    obtain ⟨hk,hlo,hhi⟩ := (mem_filter.mp (mem_filter.mp hn).2).2
    apply mem_Ico.mpr
    rw [Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hd]
    constructor
    · simpa only [sq,mul_assoc] using hlo
    · apply hhi.trans_le
      calc
        _ = v*d*d + v*(4*k*(d+k)) := by ring
        _ ≤ v*d*d + 8*(4*k*(d+d)) := by gcongr
        _ = _ := by ring
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card_of_injOn _ hmap hi

theorem border_total (X k v m : ℕ) (hk : 1 ≤ k) (hv : 1 ≤ v) (hu : v ≤ 8) :
    ∑ n ∈ Icc 1 X, border k v m n ≤ 70 * (Nat.sqrt X : ℝ) * k := by
  let S (n : ℕ) := (n-m).divisors.filter fun d => k ≤ d ∧ v*d^2 ≤ n ∧ n < v*(d+2*k)^2
  let I := Icc 1 (Nat.sqrt X)
  have he (n : ℕ) (hn : n ∈ Icc 1 X) :
      border k v m n = ∑ d ∈ I, if d ∈ S n then (1:ℝ) else 0 := by
    have sub : S n ⊆ I := by
      intro d hd
      obtain ⟨hkd,hl,_⟩ := (mem_filter.mp hd).2
      refine mem_Icc.mpr ⟨hk.trans hkd,Nat.le_sqrt.mpr ?_⟩
      have h : d^2 ≤ X := calc
        _ = 1*d^2 := by simp
        _ ≤ v*d^2 := by gcongr
        _ ≤ X := hl.trans (mem_Icc.mp hn).2
      simpa [sq] using h
    have eq : I.filter (fun d => d ∈ S n) = S n := by
      ext d
      exact mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
    rw [sum_boole,eq]
    rfl
  rw [sum_congr rfl he,sum_comm]
  calc
    _ ≤ ∑ _d ∈ I, (64:ℝ)*k := by
      refine sum_le_sum fun d hd => ?_
      rw [sum_boole]
      exact_mod_cast border_column X k v m d (mem_Icc.mp hd).1 hu
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,I,Nat.card_Icc,Nat.add_sub_cancel]
      nlinarith [show 0 ≤ (Nat.sqrt X : ℝ)*k by positivity]

theorem cut_choice (X k v n : ℕ) (hk : 1 ≤ k) (hv : 1 ≤ v) (hu : v ≤ 8)
    (hv2 : ∃ e : ℕ, v = 2^e)
    (hn : 128*k^2 ≤ n) (hx : n ≤ X) :
    ∃ j ∈ Icc 1 (Nat.sqrt X / k),
      (j*k)^2 ≤ X ∧ ∀ m : ℕ, m ≤ k^2 → v ∣ n-m → ((n-m)/v) % 4 = 1 →
        2 * small (n-m) (j*k) ≤ W (n-m) + 2 * border k v m n := by
  let q := Nat.sqrt (n/v) / k
  have hq : 2 ≤ q := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le hv).mpr
    calc
      _ ≤ 2*k*(2*k)*8 := by gcongr
      _ ≤ 128*k^2 := by nlinarith
      _ ≤ n := hn
  let j := q - 1
  have hj : 1 ≤ j := by omega
  have hjq : j+1 = q := by omega
  have hjX : j ≤ Nat.sqrt X / k := by
    exact (show j ≤ q by omega).trans (Nat.div_le_div_right (Nat.sqrt_le_sqrt
      ((Nat.div_le_self n v).trans hx)))
  have hlo : v*(j*k)^2 + k^2 ≤ n := by
    have hle : (j+1)*k ≤ Nat.sqrt (n/v) := by
      rw [hjq]
      exact Nat.div_mul_le_self _ _
    have hmul := (Nat.le_div_iff_mul_le hv).mp (Nat.le_sqrt.mp hle)
    calc
      _ ≤ v*(j*k)^2 + v*k^2 := by gcongr; exact Nat.le_mul_of_pos_left _ hv
      _ ≤ (j+1)*k*((j+1)*k)*v := by nlinarith [show 0 ≤ j*k^2*v by positivity]
      _ ≤ n := hmul
  have hhi : n < v*(j*k+2*k)^2 := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hv, sq, ← Nat.sqrt_lt, ← add_mul,
      ← Nat.div_lt_iff_lt_mul hk]
    change q < j+2
    omega
  refine ⟨j,mem_Icc.mpr ⟨hj,hjX⟩,?_,?_⟩
  · exact (Nat.le_mul_of_pos_left _ hv).trans ((Nat.le_add_right _ _).trans (hlo.trans hx))
  intro m hm hd hmod
  have hpos : 0 < n-m := by apply Nat.sub_pos_of_lt; nlinarith [show 0 < k^2 by positivity]
  have hb : (j*k)^2 ≤ (n-m)/v := by
    rw [Nat.le_div_iff_mul_le hv,mul_comm]
    omega
  apply (weight_short hpos hv hmod hd hv2 hb).trans
  unfold border
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by norm_num))
  intro d h
  obtain ⟨hd',hbd,hds⟩ := mem_filter.mp h
  have hkd : k ≤ d := (Nat.le_mul_of_pos_left k hj).trans hbd
  have hdn : v*d^2 ≤ n := by
    rw [mul_comm]
    exact ((Nat.le_div_iff_mul_le hv).mp hds).trans (Nat.sub_le _ _)
  exact mem_filter.mpr ⟨hd',hkd,hdn,hhi.trans_le (by gcongr)⟩

end Heads
