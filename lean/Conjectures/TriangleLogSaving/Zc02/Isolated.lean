import Conjectures.TriangleLogSaving.Zc02.Defs

noncomputable section
open scoped Classical
namespace ZDensityWindow

private def mass (x : ℝ) : ℝ := mu x

private theorem mass_pos {x : ℝ} (hx : 0 < mu x) : 1 ≤ mass x := by
  unfold mass
  exact_mod_cast hx

private theorem mass_nn (x : ℝ) : 0 ≤ mass x := by
  unfold mass
  positivity

private theorem pairs_eq (A : Finset ℝ) (r : ℝ) :
    (∑ y ∈ A, ∑ z ∈ A, if |y-z| ≤ r then (mu y:ℝ)*mu z else 0) =
      ∑ y ∈ A, mass y * close A y r := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [close, Finset.sum_filter, Finset.mul_sum]
  simp only [mass, mul_ite, mul_zero]

private theorem self_bound {A : Finset ℝ} {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ A) :
    mass x ≤ close A x r := by
  have hm : x ∈ A.filter (fun y => |x-y| ≤ r) := Finset.mem_filter.mpr ⟨hx, by simpa⟩
  exact Finset.single_le_sum (f := mass) (fun y _ => mass_nn y) hm

private theorem extra {A : Finset ℝ} {r x : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ A) (hm : 0 < mu x) (h : close A x r ≠ 1) : 2 ≤ close A x r := by
  have hlt := lt_of_le_of_ne ((mass_pos hm).trans (self_bound hr hx)) (Ne.symm h)
  unfold close at hlt ⊢
  have hh : 1 < ∑ y ∈ A.filter (fun y => |x-y| ≤ r), mu y := by exact_mod_cast hlt
  exact_mod_cast hh

private theorem unique_neighbor {A : Finset ℝ} {r x y : ℝ}
    (hr : 0 ≤ r) (hm : ∀ a ∈ A, 0 < mu a)
    (hx : x ∈ A) (hy : y ∈ A) (hne : y ≠ x)
    (h : close A x r = 1) : r < |x-y| := by
  by_contra! he
  have hsub : ({x,y} : Finset ℝ) ⊆ A.filter (fun a => |x-a| ≤ r) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hx, by simpa⟩
    · exact Finset.mem_filter.mpr ⟨hy, he⟩
  have hp : (∑ a ∈ ({x,y} : Finset ℝ), mass a) ≤ close A x r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => mass_nn a)
  rw [Finset.sum_pair hne.symm, h] at hp
  linarith [mass_pos (hm x hx), mass_pos (hm y hy)]

private theorem retained {A W : Finset ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hm : ∀ a ∈ A, 0 < mu a) (hw : W ⊆ A) :
    (∑ y ∈ W, mass y) ≤ ((W.filter (fun y => close A y r = 1)).card : ℝ) +
      ((∑ y ∈ A, mass y * close A y r) - ∑ y ∈ A, mass y) := by
  have he (y : ℝ) (hy : y ∈ A) : 0 ≤ mass y * close A y r - mass y := by
    apply sub_nonneg.mpr
    exact le_mul_of_one_le_right (mass_nn y) ((mass_pos (hm y hy)).trans (self_bound hr hy))
  rw [← Finset.sum_sub_distrib]
  have hc : ((W.filter (fun y => close A y r = 1)).card : ℝ) =
      ∑ y ∈ W, if close A y r = 1 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hc]
  refine le_trans ?_ (add_le_add_right
    (Finset.sum_le_sum_of_subset_of_nonneg hw (fun y hy _ => he y hy)) _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases h : close A y r = 1
  · rw [ite_eq_left h]
    linarith [self_bound hr (hw hy), he y (hw hy)]
  · rw [ite_eq_right h]
    have h2 := extra hr (hw hy) (hm y (hw hy)) h
    linarith [mul_le_mul_of_nonneg_left h2 (mass_nn y)]

private theorem high_mass (Z : Finset ℝ) (r : ℝ) {K M : ℝ} (hK : 0 < K)
    (hb : (∑ y ∈ Z, mass y * close Z y r) ≤ M) :
    (∑ y ∈ Z.filter (fun y => K < close Z y r), mass y) ≤ M/K := by
  rw [le_div_iff₀ hK, Finset.sum_mul]
  refine le_trans ?_ hb
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun y => K < close Z y r) Z) ?_)
  · exact Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hy).2.le (mass_nn y)
  · intro y _ _
    exact mul_nonneg (mass_nn y) (Finset.sum_nonneg fun z _ => mass_nn z)

private theorem radius (T : ℝ) (hT : 1000 ≤ T) :
    0 < 100*Real.log (3*T) ∧
    0 ≤ 1/(100*Real.log (2*T)) ∧
    1/(100*Real.log (3*T)) ≤ 1/(100*Real.log (2*T)) ∧
    1/(100*Real.log (3*T)) ≤ 1 := by
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 3) (show 3 ≤ 2*T by linarith)
  have h3 := Real.log_le_log (show 0 < 2*T by linarith) (show 2*T ≤ 3*T by linarith)
  have h4 := Real.log_three_gt_d9
  have p : 0 < 100*Real.log (2*T) := by linarith
  exact ⟨by linarith, by positivity, one_div_le_one_div_of_le p (by linarith),
    div_le_self zero_le_one (by linarith)⟩

theorem isolation (Z : Finset ℝ) (T : ℝ) (hT : 1000 ≤ T) (hm : ∀ y ∈ Z, 0 < mu y)
    (h₁ : (317/1000:ℝ)*T*Real.log T ≤ ∑ y ∈ Z.filter (fun y => y ≤ 2*T), (mu y:ℝ))
    (h₂ : (157/1000:ℝ)*T*Real.log T ≤ ∑ y ∈ Z.filter (fun y => T < y ∧ y ≤ (1995/1000)*T), (mu y:ℝ))
    (hp : (∑ y ∈ Z.filter (fun y => y ≤ 2*T), ∑ z ∈ Z.filter (fun y => y ≤ 2*T),
      if |y-z| ≤ 1/(100*Real.log (2*T)) then (mu y:ℝ)*mu z else 0) ≤ (471/1000)*T*Real.log T)
    (hq : (∑ y ∈ Z, ∑ z ∈ Z,
      if |y-z| ≤ 1/(100*Real.log (3*T)) then (mu y:ℝ)*mu z else 0) ≤ T*Real.log T) :
    ∃ U H : Finset ℝ, U ⊆ Z ∧ H ⊆ Z ∧
     (3/1000:ℝ)*T*Real.log T ≤ U.card ∧
     (∑ y ∈ H, (mu y:ℝ)) ≤ T*Real.log T/100000 ∧
     (∀ g ∈ U, T ≤ g ∧ g ≤ 2*T ∧ ∀ y ∈ Z.erase g, 1 ≤ |100*Real.log (3*T)*g - 100*Real.log (3*T)*y|) ∧
     ∀ g ∈ Z \ H, (∑ y ∈ Z.filter (fun y => |g-y| ≤ 1/(100*Real.log (3*T))), (mu y:ℝ)) ≤ 100000 := by
  let A := Z.filter (fun y => y ≤ 2*T)
  let W := Z.filter (fun y => T < y ∧ y ≤ (1995/1000)*T)
  let r := 1/(100*Real.log (2*T))
  let d := 1/(100*Real.log (3*T))
  let U := W.filter (fun y => close A y r = 1)
  let H := Z.filter (fun y => 100000 < close Z y d)
  obtain ⟨hpos, hr, hdr, hd⟩ := radius T hT
  have ha : A ⊆ Z := Finset.filter_subset _ _
  have hw : W ⊆ A := by
    intro y hy
    obtain ⟨hy, _, hy'⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, by linarith⟩
  have hu : U ⊆ W := Finset.filter_subset _ _
  have hmA : ∀ y ∈ A, 0 < mu y := fun y hy => hm y (ha hy)
  rw [pairs_eq] at hp hq
  refine ⟨U, H, hu.trans (hw.trans ha), Finset.filter_subset _ _, ?_,
    high_mass Z d (K := 100000) (by norm_num) hq, ?_, ?_⟩
  · have hs : (∑ y ∈ W, mass y) ≤ (U.card : ℝ) +
        ((∑ y ∈ A, mass y * close A y r) - ∑ y ∈ A, mass y) :=
      retained hr hmA hw
    change _ ≤ ∑ y ∈ A, mass y at h₁
    change _ ≤ ∑ y ∈ W, mass y at h₂
    change (∑ y ∈ A, mass y * close A y r) ≤ _ at hp
    linarith only [hs, h₁, h₂, hp]
  · intro g hg
    obtain ⟨_, hgt, hg'⟩ := Finset.mem_filter.mp (hu hg)
    have hga := hw (hu hg)
    have hc : close A g r = 1 := (Finset.mem_filter.mp hg).2
    refine ⟨hgt.le, by linarith, ?_⟩
    intro y hy
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    rw [← mul_sub, abs_mul, abs_of_pos hpos, mul_comm, ← div_le_iff₀ hpos]
    by_cases h : y ≤ 2*T
    · have hya : y ∈ A := Finset.mem_filter.mpr ⟨hy, h⟩
      exact hdr.trans (unique_neighbor hr hmA hga hya hne hc).le
    · exact hd.trans (by linarith [neg_le_abs (g-y)])
  · intro g hg
    obtain ⟨hg, hn⟩ := Finset.mem_sdiff.mp hg
    exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hg, h⟩)

end ZDensityWindow
