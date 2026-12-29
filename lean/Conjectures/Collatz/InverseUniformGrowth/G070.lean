import Conjectures.Collatz.InverseUniformGrowth.G050
import Conjectures.Collatz.InverseUniformGrowth.G069
section
 



noncomputable section

namespace Ternary.Critical.Observation

open Filter

variable {ι : Type*} {w : ι → ℝ} {c : ι → ℤ} {h : ℕ} {u : ℤ}

theorem average_periodic (w : ι → ℝ) (c : ι → ℤ) (n : ℕ) {x y : ℤ}
    (he : x ≡ y [ZMOD (3:ℤ)^(n+1)]) :
    average w c n x = average w c n y := by
  unfold average
  apply tsum_congr
  intro i
  have ht := he.add_right (c i)
  have hv := (ht.of_dvd (dvd_pow_self (3:ℤ) (Nat.succ_ne_zero n))).dvd_iff
  by_cases hx : ¬3 ∣ x+c i
  · have hy : ¬3 ∣ y+c i := fun h' => hx (hv.mpr h')
    rw [readW_eq _ hx,readW_eq _ hy,W_periodic n _ ⟨y+c i,hy⟩ ht]
  · have hx' := not_not.mp hx
    simp [readW,hx',hv.mp hx']

private theorem readW_children (n : ℕ) (x : ℤ) :
    readW (n+1) x + readW (n+1) (x+3^(n+1)) +
      readW (n+1) (x+2*3^(n+1)) = 3 * readW n x := by
  by_cases hx : ¬3 ∣ x
  · let t : Target := ⟨x,hx⟩
    have h1 : readW (n+1) (x+3^(n+1)) = W (n+1) (child n t 1) := by
      simpa only [child_val,one_mul] using readW_target (n+1) (child n t 1)
    have h2 : readW (n+1) (x+2*3^(n+1)) = W (n+1) (child n t 2) :=
      readW_target (n+1) (child n t 2)
    rw [readW_eq _ hx,h1,h2,readW_eq _ hx]
    exact congrFun (W_three_children n) t
  · have h0 := not_not.mp hx
    have h3 := dvd_pow_self (3:ℤ) (Nat.succ_ne_zero n)
    have h1 := dvd_add h0 h3
    have h2 := dvd_add h0 (dvd_mul_of_dvd_right h3 2)
    simp [readW,h0,h1,h2]


 
theorem average_children (hw : Probability w) (c : ι → ℤ) (n : ℕ) (x : ℤ) :
    average w c (n+1) x + average w c (n+1) (x+3^(n+1)) +
      average w c (n+1) (x+2*3^(n+1)) = 3 * average w c n x := by
  have hs := ((average_sum hw c (n+1) x).add
    (average_sum hw c (n+1) (x+3^(n+1)))).add
    (average_sum hw c (n+1) (x+2*3^(n+1)))
  refine hs.unique (((average_sum hw c n x).mul_left 3).congr_fun ?_)
  intro i
  rw [← mul_add,← mul_add,add_right_comm x _ (c i),add_right_comm x (2*_) (c i),
    readW_children]
  ring

 
theorem average_lift (hw : Probability w) (c : ι → ℤ) (σ : ℝ)
    {m n : ℕ} (hmn : m ≤ n) (x : ℤ) :
    ∃ y : ℤ, y ≡ x [ZMOD (3:ℤ)^(m+1)] ∧
      σ * average w c m x ≤ σ * average w c n y := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨x,Int.ModEq.refl _,le_rfl⟩
  | succ n hn ih =>
    obtain ⟨y,hy,he⟩ := ih
    have ht (i : ℤ) : y+i*3^(n+1) ≡ x [ZMOD (3:ℤ)^(m+1)] := by
      have hz : i*3^(n+1) ≡ 0 [ZMOD (3:ℤ)^(m+1)] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
          (pow_dvd_pow _ (Nat.succ_le_succ hn)) _)
      simpa only [add_zero] using hy.add hz
    by_cases h0 : σ * average w c n y ≤ σ * average w c (n+1) y
    · exact ⟨y,hy,he.trans h0⟩
    by_cases h1 : σ * average w c n y ≤ σ * average w c (n+1) (y+3^(n+1))
    · exact ⟨_,by simpa only [one_mul] using ht 1,he.trans h1⟩
    refine ⟨_,ht 2,he.trans ?_⟩
    have hsum := congrArg (fun r : ℝ => σ*r) (average_children hw c n y)
    linarith only [hsum,h0,h1]

 
def CofinalObserved (w : ι → ℝ) (c : ι → ℤ) (h : ℕ) (u : ℤ) : Prop :=
  (∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, ∃ n ≥ N, ∀ x : ℤ, x ≡ u [ZMOD (3:ℤ)^h] →
    a ≤ average w c n x) ∧
  (∃ b : ℝ, ∀ N : ℕ, ∃ n ≥ N, ∀ x : ℤ, x ≡ u [ZMOD (3:ℤ)^h] →
    average w c n x ≤ b)

theorem observed_iff_cofinal (hw : Probability w) :
    Observed w c h u ↔ CofinalObserved w c h u := by
  constructor
  · rintro ⟨a,b,ha,he⟩
    obtain ⟨M,hM⟩ := eventually_atTop.mp he
    exact ⟨⟨a,ha,fun N => ⟨max M N,le_max_right _ _,fun x hx =>
      (hM _ (le_max_left _ _) x hx).1⟩⟩,
      ⟨b,fun N => ⟨max M N,le_max_right _ _,fun x hx =>
      (hM _ (le_max_left _ _) x hx).2⟩⟩⟩
  · rintro ⟨⟨a,ha,hl⟩,⟨b,hu⟩⟩
    refine ⟨a,b,ha,?_⟩
    filter_upwards [eventually_ge_atTop h] with m hm
    intro x hx
    have lift {y : ℤ} (hy : y ≡ x [ZMOD (3:ℤ)^(m+1)]) :
        y ≡ u [ZMOD (3:ℤ)^h] :=
      (hy.of_dvd (pow_dvd_pow _ (by omega))).trans hx
    constructor
    · obtain ⟨n,hn,hb⟩ := hl m
      obtain ⟨y,hy,he⟩ := average_lift hw c (-1) hn x
      exact (hb y (lift hy)).trans (by linarith only [he])
    · obtain ⟨n,hn,hb⟩ := hu m
      obtain ⟨y,hy,he⟩ := average_lift hw c 1 hn x
      exact le_trans (by simpa only [one_mul] using he) (hb y (lift hy))

theorem cofinal_iff_countBounds (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) : CofinalObserved w c h u ↔ CountBounds :=
  (observed_iff_cofinal hw).symm.trans (observed_iff_countBounds hw hh hc)

private theorem average_le_level (hw : Probability w) (c : ι → ℤ) (n : ℕ) (x : ℤ) :
    average w c n x ≤ 3^n*(8/7) := by
  have h (i : ι) : readW n (x+c i) ≤ 3^n*(8/7) := by
    unfold readW
    split
    · exact (W_between n _).2
    · positivity
  simpa only [one_mul] using hasSum_le
    (fun i => mul_le_mul_of_nonneg_left (h i) (hw.nonneg i))
    (average_sum hw c n x) (hw.total.mul_right (3^n*(8/7)))


 
theorem meanBounds_of_localCauchy (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ (l : ℕ) (x : ℤ),
      x ≡ u [ZMOD (3:ℤ)^h] → |average w c (m+l) x - average w c m x| ≤ ε) :
    MeanBounds := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hE 1 zero_lt_one)
  have upper : ∀ᶠ j : ℕ in atTop, ∀ x : ℤ, x ≡ u [ZMOD (3:ℤ)^h] →
      average w c j x ≤ 3^N*(8/7)+1 := by
    filter_upwards [eventually_ge_atTop N] with j hj
    intro x hx
    have he := (abs_le.mp (hN N le_rfl (j-N) x hx)).2
    rw [Nat.add_sub_of_le hj] at he
    linarith only [he,average_le_level hw c N x]
  obtain ⟨H,hH,hU⟩ := global_upper hw hc upper
  let a := average w c h u
  have ha : 0 < a := by
    obtain ⟨i,hi⟩ := some_atom hw
    refine lt_of_lt_of_le ?_ (average_atom hw c h u i)
    rw [readW_eq _ (hc i)]
    exact mul_pos hi (W_pos _ _)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hE (a/2) (half_pos ha))
  let m := max h M
  have hm : h ≤ m := le_max_left _ _
  obtain ⟨y,hy,hv⟩ := average_lift hw c 1 hm u
  have hu : y ≡ u [ZMOD (3:ℤ)^h] := hy.of_dvd (pow_dvd_pow _ (by omega))
  have hv' : a ≤ average w c m y := by simpa only [one_mul] using hv
  have lower : ∀ᶠ j : ℕ in atTop, ∀ x : ℤ, x ≡ y [ZMOD (3:ℤ)^(m+1)] →
      a/2 ≤ average w c j x := by
    filter_upwards [eventually_ge_atTop m] with j hj
    intro x hx
    have hx' : x ≡ u [ZMOD (3:ℤ)^h] :=
      (hx.of_dvd (pow_dvd_pow _ (by omega))).trans hu
    have he := (abs_le.mp (hM m (le_max_right _ _) (j-m) x hx')).1
    rw [Nat.add_sub_of_le hj,average_periodic w c m hx] at he
    linarith only [he,hv']
  obtain ⟨A,hA,hL⟩ := global_lower hw (Nat.succ_pos m)
    (fun i => unit_add hh (hc i) hu) (half_pos ha) hH hU lower
  exact ⟨A,H,hA,fun n t => ⟨hL n t,hU n t⟩⟩

end Ternary.Critical.Observation
end
end
