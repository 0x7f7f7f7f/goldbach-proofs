import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Weight

open Finset
namespace Heads

private lemma shifted_sq (X p : ℕ) :
    ∑ n ∈ Icc 1 X, W (n-p)^2 ≤ ∑ m ∈ Icc 1 X, W m ^ 2 := by
  let s := (Icc 1 X).filter (fun n => p < n)
  have e : ∑ n ∈ s, W (n-p)^2 = ∑ n ∈ Icc 1 X, W (n-p)^2 := by
    refine sum_subset (filter_subset _ _) fun n hn h => ?_
    have hle : n ≤ p := le_of_not_gt fun hpn => h (mem_filter.mpr ⟨hn,hpn⟩)
    simp [Nat.sub_eq_zero_of_le hle,W]
  have hi : Set.InjOn (fun n : ℕ => n-p) s := by
    intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    change a-p = b-p at he
    omega
  have sub : s.image (fun n => n-p) ⊆ Icc 1 X := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hn',hp⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt hp,(Nat.sub_le _ _).trans (mem_Icc.mp hn').2⟩
  rw [← e, ← sum_image (f := fun m => W m ^ 2) hi]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

theorem sq_total (P : ℕ → ℕ) (T X H : ℕ) (hx : 1 ≤ X) (hh : 1+Real.log X ≤ (H:ℝ)) :
    ∑ n ∈ Icc 1 X, ∑ j ∈ range T, W (n-P j)^2 ≤ (T:ℝ)*X*H^3 := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range T, (X:ℝ)*H^3 := by
      refine sum_le_sum fun j _ => (shifted_sq X (P j)).trans ((weight_sq X hx).trans ?_)
      have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
      gcongr
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

theorem support (A D n T H a r : ℕ) (ha : a = head n) (ht : 1 ≤ T) (hh : 1 ≤ H)
    (hn : ∀ j < T, poly a r j < n)
    (hs : ∀ j < T, step r j ≤ n ∧ (yy a (step r j) : ℝ) ≤ Real.log n ^ (2*D))
    (h1 : (T:ℝ)/H ≤ ∑ j ∈ range T, W (n-poly a r j))
    (h2 : ∑ j ∈ range T, W (n-poly a r j)^2 ≤ (T:ℝ)*H^(A+3)) :
    (T:ℝ)/(H:ℝ)^(A+5) ≤ ((good D n).card:ℝ) := by
  classical
  subst a
  let f (j : ℕ) := W (n-poly (head n) r j)
  let s := (range T).filter fun j => f j ≠ 0
  have hc : s.card ≤ (good D n).card := by
    apply card_le_card_of_injOn (step r)
    · intro j hj
      obtain ⟨hjt,hf⟩ := mem_filter.mp hj
      have hj' := mem_range.mp hjt
      have hlt := hn j hj'
      obtain ⟨z,w,hzw,he⟩ := weight_norm (Nat.sub_pos_of_lt hlt) hf
      obtain ⟨hu,hl⟩ := hs j hj'
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold step; omega,hu⟩,hl,z,w,hzw,?_⟩
      unfold poly at he hlt
      omega
    · intro i _ j _ he
      unfold step at he
      omega
  have he : ∑ j ∈ s, f j = ∑ j ∈ range T, f j := by
    exact sum_subset (filter_subset _ _) fun j hj hj' =>
      by_contra fun h => hj' (mem_filter.mpr ⟨hj,h⟩)
  have hb : ∑ j ∈ s, f j ^ 2 ≤ (T:ℝ)*H^(A+3) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans h2
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,he] at hcs
  have h : ((T:ℝ)/H)^2 ≤ ((good D n).card:ℝ) * ((T:ℝ)*H^(A+3)) := by
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans (hcs.trans ?_)
    exact mul_le_mul (by exact_mod_cast hc) hb (by positivity) (by positivity)
  rw [div_pow,div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (T:ℝ))
  rw [show A+5 = A+3+2 by omega, pow_add]
  nlinarith only [h]

end Heads
