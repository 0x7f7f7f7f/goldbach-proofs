import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkRoutes

section FileWalkCore

namespace AdjacentPair.Walk.Law
open Finset
open scoped Classical Pointwise
noncomputable section
variable (p : Law)

theorem mean_nonneg {f : ℤ → ℝ} (h : ∀ i ∈ p.support, 0 ≤ f i) :
    0 ≤ p.mean f :=
  sum_nonneg fun i hi => mul_nonneg (p.nonneg i) (h i hi)

theorem mean_sub (f g : ℤ → ℝ) :
    p.mean (fun i => f i - g i) = p.mean f - p.mean g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem mean_comm (f : ℤ → ℤ → ℝ) :
    p.mean (fun i => p.mean (f i)) = p.mean (fun j => p.mean (fun i => f i j)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem mean_upper {f : ℤ → ℝ} {B : ℝ} (h : ∀ i ∈ p.support, f i ≤ B) :
    p.mean f ≤ B := (p.mean_mono h).trans_eq (p.mean_const B)

theorem support_nonempty : p.support.Nonempty := by
  by_contra h
  have t := p.total
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at t
  norm_num at t

theorem mean_choice (f : ℤ → ℝ) : ∃ i ∈ p.support, p.mean f ≤ f i := by
  obtain ⟨i,hi,hh⟩ := exists_max_image p.support f p.support_nonempty
  exact ⟨i,hi,p.mean_upper hh⟩

/-- The maximum atom is attained. -/
def peak := p.support.sup' p.support_nonempty p.w

theorem peak_mem : ∃ i ∈ p.support, p.w i = p.peak := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' p.support_nonempty p.w
  exact ⟨i,hi,he.symm⟩

theorem peak_pos : 0 < p.peak := by
  by_contra! h
  have ht : ∑ i ∈ p.support, p.w i ≤ 0 := sum_nonpos fun i hi =>
    (le_sup' p.w hi).trans h
  rw [p.total] at ht
  norm_num at ht

theorem le_peak (i : ℤ) : p.w i ≤ p.peak := by
  by_cases hi : i ∈ p.support
  · exact le_sup' p.w hi
  rw [p.outside _ hi]
  exact p.peak_pos.le

theorem peak_le : p.peak ≤ 1 := by
  obtain ⟨i,hi,h⟩ := p.peak_mem
  rw [← h,← p.total]
  exact single_le_sum (fun a _ => p.nonneg a) hi

theorem card_peak : 1 ≤ p.support.card * p.peak := by
  have h := sum_le_sum (s := p.support) (fun i _ => p.le_peak i)
  rwa [p.total,sum_const,nsmul_eq_mul] at h

def mass (S : Finset ℤ) : ℝ := p.mean fun x => event (x ∈ S)

theorem mass_cap (S : Finset ℤ) : p.mass S ≤ S.card * p.peak := by
  calc
    _ = ∑ i ∈ p.support ∩ S, p.w i := by
      rw [mass,mean,show p.support ∩ S = p.support.filter (· ∈ S) by ext; simp,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ S <;> simp [h,event]
    _ ≤ ∑ _i ∈ p.support ∩ S, p.peak := sum_le_sum fun i _ => p.le_peak i
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right))
        p.peak_pos.le

variable (M : Finset ℤ)

def link (M : Finset ℤ) (x y : ℤ) : ℝ := event (x+y ∈ M)
def common (x z : ℤ) := p.mean fun y => link M x y * link M z y
def density := p.mean fun y => p.mean fun x => link M x y

theorem link_pos (x y : ℤ) : 0 ≤ link M x y := event_nonneg _
theorem common_pos (x z : ℤ) : 0 ≤ p.common M x z :=
  p.mean_nonneg fun _y _ => mul_nonneg (link_pos _ _ _) (link_pos _ _ _)

def poor (t : ℝ) (x z : ℤ) := event (p.common M x z < t^4)
def losses (t : ℝ) (x y : ℤ) :=
  p.mean fun z => link M z y * p.poor M t x z

theorem losses_pos (t : ℝ) (x y : ℤ) : 0 ≤ p.losses M t x y :=
  p.mean_nonneg fun _z _ => mul_nonneg (link_pos _ _ _) (event_nonneg _)

theorem losses_small (t : ℝ) :
    p.mean (fun y => p.mean fun x => link M x y * p.losses M t x y) ≤ t^4 := by
  rw [p.mean_comm]
  apply p.mean_upper
  intro x _
  unfold losses
  simp_rw [← p.mean_mul]
  rw [p.mean_comm]
  apply p.mean_upper
  intro z _
  simp_rw [show ∀ y, link M x y * (link M z y * p.poor M t x z) =
    p.poor M t x z * (link M x y * link M z y) by intro; ring,p.mean_mul]
  change p.poor M t x z * p.common M x z ≤ _
  by_cases h : p.common M x z < t^4
  · rw [poor,event_true h,one_mul]
    exact h.le
  rw [poor,event_false h,zero_mul]
  positivity

def core (t : ℝ) (y : ℤ) := p.support.filter fun x => x+y ∈ M ∧ p.losses M t x y ≤ t

theorem core_mass {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hd : 8*t ≤ p.density M) :
    ∃ y, 6*t ≤ p.mass (p.core M t y) := by
  let f := fun y => t * (p.mean fun x => link M x y) -
    p.mean (fun x => link M x y * p.losses M t x y)
  obtain ⟨y,_,hy⟩ := p.mean_choice f
  have hu : t^4 ≤ t^2 := pow_le_pow_of_le_one ht.le ht' (by decide)
  have hx : 6*t*t ≤ f y := by
    apply le_trans _ hy
    unfold f
    rw [p.mean_sub,p.mean_mul]
    unfold density at hd
    linarith only [hu,p.losses_small M t,mul_le_mul_of_nonneg_left hd ht.le,sq_nonneg t]
  refine ⟨y,le_of_mul_le_mul_right (hx.trans ?_) ht⟩
  unfold f mass
  rw [mul_comm (p.mean _),← p.mean_mul,← p.mean_mul,← p.mean_sub]
  apply p.mean_mono
  intro x h
  by_cases hxy : x+y ∈ M
  · rw [link,event_true hxy,mul_one,one_mul]
    by_cases hgood : p.losses M t x y ≤ t
    · rw [event_true (show x ∈ p.core M t y from mem_filter.mpr ⟨h,hxy,hgood⟩),mul_one]
      exact sub_le_self _ (p.losses_pos M t x y)
    exact (sub_nonpos.mpr (le_of_not_ge hgood)).trans (mul_nonneg ht.le (event_nonneg _))
  · rw [link,event_false hxy,mul_zero,zero_mul,sub_zero]
    exact mul_nonneg ht.le (event_nonneg _)

theorem many_paths {t : ℝ} (ht : 0 < t) {y : ℤ} (hy : 6*t ≤ p.mass (p.core M t y))
    {x w : ℤ} (hx : x ∈ p.core M t y) (hw : w ∈ p.core M t y) :
    t^9 ≤ p.mean (fun z => p.common M x z * p.common M w z) := by
  let f := fun z => event (z ∈ p.core M t y) -
    link M z y * p.poor M t x z - link M z y * p.poor M t w z
  have h1 := (mem_filter.mp hx).2.2
  have h2 := (mem_filter.mp hw).2.2
  have hlow : t ≤ p.mean f := by
    unfold f
    rw [mean_sub,mean_sub]
    unfold losses at h1 h2
    unfold mass at hy
    linarith only [hy,h1,h2,ht]
  calc
    _ = t^8*t := by ring
    _ ≤ t^8*p.mean f := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ ≤ _ := by
      rw [← p.mean_mul]
      apply p.mean_mono
      intro z _
      have hp := mul_nonneg (p.common_pos M x z) (p.common_pos M w z)
      by_cases hz : z ∈ p.core M t y
      · have hz' := (mem_filter.mp hz).2.1
        unfold f
        rw [event_true hz,link,event_true hz',one_mul,one_mul]
        by_cases h3 : p.common M x z < t^4
        · rw [poor,event_true h3,sub_self]
          exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (sub_nonpos.mpr (event_nonneg _))).trans hp
        by_cases h4 : p.common M w z < t^4
        · rw [poor,event_false h3,poor,event_true h4,sub_zero,sub_self,mul_zero]
          exact hp
        rw [poor,event_false h3,poor,event_false h4,sub_zero,sub_zero,mul_one]
        exact (show t^8 = t^4*t^4 by ring).trans_le
          (mul_le_mul (le_of_not_gt h3) (le_of_not_gt h4) (by positivity) (p.common_pos M _ _))
      · unfold f
        rw [event_false hz]
        have h3 := mul_nonneg (link_pos M z y) (event_nonneg (p.common M x z < t^4))
        have h4 := mul_nonneg (link_pos M z y) (event_nonneg (p.common M w z < t^4))
        apply le_trans _ hp
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        unfold poor
        linarith only [h3,h4]

theorem count_shift {f g : ℤ → ℝ} (d : ℤ)
    (h0 : ∀ x ∈ M, 0 ≤ g x)
    (h1 : ∀ i ∈ p.support, i+d ∈ M → f i ≤ g (i+d))
    (h2 : ∀ i ∈ p.support, i+d ∉ M → f i = 0) :
    p.mean f ≤ p.peak * ∑ x ∈ M, g x := by
  let R := p.support.filter fun i => i+d ∈ M
  have he : p.mean f = ∑ i ∈ R, p.w i * f i := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    rw [h2 i hi (fun h => hn (mem_filter.mpr ⟨hi,h⟩)),mul_zero]
  rw [he]
  calc
    _ ≤ ∑ i ∈ R, p.peak * g (i+d) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      exact (mul_le_mul_of_nonneg_left (h1 i hi hd) (p.nonneg _)).trans
        (mul_le_mul_of_nonneg_right (p.le_peak i) (h0 _ hd))
    _ = p.peak * ∑ x ∈ R.image (· + d), g x := by
      rw [sum_image (fun x _ y _ h => add_right_cancel h),mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ p.peak_pos.le
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · exact fun x hx _ => h0 x hx

def reps (a : ℤ) := ∑ x ∈ M, event (x+a ∈ M)

theorem reps_pos (a : ℤ) : 0 ≤ reps M a := sum_nonneg fun _ _ => event_nonneg _

theorem reps_zero {a : ℤ} (ha : a ∉ M-M) : reps M a = 0 := by
  apply sum_eq_zero
  intro x hx
  apply event_false
  intro h
  exact ha (mem_sub.mpr ⟨_,h,x,hx,add_sub_cancel_left _ _⟩)

theorem common_bound (x z : ℤ) : p.common M x z ≤ p.peak * reps M (z-x) := by
  apply p.count_shift M x (fun _ _ => event_nonneg _)
  · intro i _ hi
    rw [link,link,add_comm x,event_true hi,one_mul,show i+x+(z-x)=z+i by ring]
  · intro i _ hi
    rw [link,add_comm x,event_false hi,zero_mul]

def four (a : ℤ) := ∑ u ∈ M-M, reps M u * reps M (u+a)

theorem four_bound (x w : ℤ) :
    p.mean (fun z => p.common M x z * p.common M w z) ≤ p.peak^3 * four M (x-w) := by
  calc
    _ ≤ p.mean (fun z => p.peak^2 * (reps M (z-x) * reps M (z-w))) := by
      apply p.mean_mono
      intro z _
      have hl := mul_le_mul (p.common_bound M x z) (p.common_bound M w z)
        (p.common_pos M w z) (mul_nonneg p.peak_pos.le (reps_pos M _))
      exact hl.trans_eq (by ring)
    _ ≤ _ := by
      rw [p.mean_mul,show p.peak^3 = p.peak^2*p.peak by ring,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply p.count_shift (M-M) (-x)
        (fun _ _ => mul_nonneg (reps_pos _ _) (reps_pos _ _))
      · intro i _ _
        rw [← sub_eq_add_neg,show i-x+(x-w)=i-w by ring]
      · intro i _ hi
        rw [← sub_eq_add_neg] at hi
        rw [reps_zero M hi,zero_mul]

theorem reps_total (D : Finset ℤ) (a : ℤ) :
    ∑ d ∈ D, reps M (a+d) ≤ (M.card:ℝ)^2 := by
  unfold reps
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ M, (M.card:ℝ) := by
      apply sum_le_sum
      intro x _
      let R := D.filter fun d => x + (a+d) ∈ M
      have he : ∑ d ∈ D, event (x+(a+d) ∈ M) = ∑ _d ∈ R, (1:ℝ) := by
        unfold R
        rw [sum_filter]
        apply sum_congr rfl
        intro d _
        by_cases h : x+(a+d) ∈ M <;> simp [event,h]
      rw [he,sum_const,nsmul_eq_mul,mul_one]
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn (fun d => x+(a+d))
      · intro i hi
        exact (mem_filter.mp hi).2
      · intro i _ j _ hij
        exact add_left_cancel (add_left_cancel hij)
    _ = _ := by rw [sum_const,nsmul_eq_mul,sq]

theorem four_total (D : Finset ℤ) :
    ∑ d ∈ D, four M d ≤ (M.card:ℝ)^4 := by
  unfold four
  rw [sum_comm]
  calc
    _ ≤ ∑ u ∈ M-M, reps M u * (M.card:ℝ)^2 := by
      apply sum_le_sum
      intro u _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (reps_total M D u) (reps_pos M _)
    _ ≤ _ := by
      rw [← sum_mul,show (M.card:ℝ)^4 = (M.card:ℝ)^2*(M.card:ℝ)^2 by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using reps_total M (M-M) 0

theorem core_bound {t : ℝ} (ht : 0 < t) {y : ℤ} (hy : 6*t ≤ p.mass (p.core M t y)) :
    ((p.core M t y - p.core M t y).card:ℝ) * t^9 ≤ p.peak^3 * (M.card:ℝ)^4 := by
  let S := p.core M t y
  calc
    _ = ∑ _a ∈ S-S, t^9 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ S-S, p.peak^3 * four M a := by
      apply sum_le_sum
      intro a ha
      obtain ⟨x,hx,w,hw,rfl⟩ := mem_sub.mp ha
      exact (p.many_paths M ht hy hx hw).trans (p.four_bound M x w)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (four_total M _) (pow_nonneg p.peak_pos.le _)

theorem atom_event (a : ℤ) :
    p.mean (fun x => event (x=a)) = p.w a := by
  classical
  rw [mean]
  by_cases h : a ∈ p.support
  · rw [sum_eq_single_of_mem a h]
    · simp [event]
    · intro b _ hb
      rw [event_false hb,mul_zero]
  · rw [p.outside _ h]
    apply sum_eq_zero
    intro i hi
    rw [event_false (show i ≠ a by rintro rfl;contradiction),mul_zero]

end
end AdjacentPair.Walk.Law

namespace AdjacentPair.Walk.Family
open Finset Law
open scoped Classical Pointwise
noncomputable section
variable (F : Family)

theorem double_w (a : ℤ) :
    F.double.law.w a = F.law.mean (fun i => F.law.w (a-i)) := by
  rw [← atom_event,double_law]
  apply mean_congr
  intro i _
  rw [← atom_event]
  apply mean_congr
  intro j _
  exact congrArg event (propext (by omega))

theorem peak_mono : F.double.law.peak ≤ F.law.peak := by
  obtain ⟨i,_,he⟩ := F.double.law.peak_mem
  rw [← he,double_w]
  exact F.law.mean_upper (fun _ _ => F.law.le_peak _)

def popular (t : ℝ) (z : ℤ) := (F.law.support + F.law.support).filter
  (fun a => t * F.law.peak ≤ F.double.law.w (z-a))

theorem popular_small {t : ℝ} (ht : 0 < t) (z : ℤ) :
    ((F.popular t z).card:ℝ) * (t * F.law.peak) ≤ 1 := by
  let S := F.popular t z
  calc
    _ = ∑ _a ∈ S, t * F.law.peak := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ S, F.double.law.w (z-a) := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ = ∑ b ∈ S.image (z - ·), F.double.law.w b := by
      rw [sum_image (fun i _ j _ h => sub_right_injective h)]
    _ ≤ _ := by
      rw [← F.double.law.total]
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
        by_contra hn
        have hh : t*F.law.peak ≤ F.double.law.w (z-a) := (mem_filter.mp ha).2
        rw [F.double.law.outside _ hn] at hh
        exact (mul_pos ht F.law.peak_pos).not_ge hh
      · exact fun x _ _ => F.double.law.nonneg x

theorem popular_dense {t : ℝ} (ht : 0 < t) {z : ℤ}
    (hz : 9 * t * F.law.peak ≤ F.double.double.law.w z) :
    8 * t ≤ F.law.density (F.popular t z) := by
  rw [double_w, double_law] at hz
  have h : F.law.mean (fun x => F.law.mean (fun y => F.double.law.w (z-(x+y)))) ≤
      F.law.mean (fun x => F.law.mean (fun y => t*F.law.peak +
         F.law.peak * link (F.popular t z) y x)) := by
    apply F.law.mean_mono
    intro x hx
    apply F.law.mean_mono
    intro y hy
    by_cases hh : t * F.law.peak ≤ F.double.law.w (z-(x+y))
    · have hmem : y+x ∈ F.popular t z := by
        rw [add_comm]
        exact mem_filter.mpr ⟨add_mem_add hx hy,hh⟩
      rw [link,event_true hmem,mul_one]
      exact le_add_of_nonneg_of_le (mul_nonneg ht.le F.law.peak_pos.le)
        ((F.double.law.le_peak _).trans F.peak_mono)
    · exact le_add_of_le_of_nonneg (le_of_not_ge hh)
        (mul_nonneg F.law.peak_pos.le (link_pos _ _ _))
  have hh := hz.trans h
  simp_rw [mean_add,mean_const,mean_mul] at hh
  apply le_of_mul_le_mul_right _ F.law.peak_pos
  unfold density
  linarith only [hh]

theorem extract {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h : 9*t*F.law.peak ≤ F.double.double.law.peak) :
    ∃ G : Finset ℤ, t ≤ F.law.mass G ∧
      ((G-G).card:ℝ) * t^13 * F.law.peak ≤ 1 := by
  obtain ⟨z,_,hz⟩ := F.double.double.law.peak_mem
  let M := F.popular t z
  obtain ⟨y,hy⟩ := F.law.core_mass M ht ht' (F.popular_dense ht (h.trans_eq hz.symm))
  let G := F.law.core M t y
  refine ⟨G,by linarith only [hy,ht],?_⟩
  have ha : ((G-G).card:ℝ) * t^9 ≤ F.law.peak^3 * (M.card:ℝ)^4 :=
    F.law.core_bound M ht hy
  have hp := F.law.peak_pos
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  calc
    _ = ((G-G).card:ℝ) * t^9 * (t^4 * F.law.peak^4) := by ring
    _ ≤ F.law.peak^3 * (M.card:ℝ)^4 * (t^4 * F.law.peak^4) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (((M.card:ℝ)*(t*F.law.peak))^4) * F.law.peak^3 := by ring
    _ ≤ 1 * F.law.peak^3 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (F.popular_small ht z)) (by positivity)

end
end AdjacentPair.Walk.Family

end FileWalkCore

section FileWalkContainer

namespace AdjacentPair.Walk.Family
open Finset Law
open scoped Classical Pointwise NNRat
noncomputable section

variable {U G : Finset ℤ}

theorem shift_average (hu : U.Nonempty) (j : ℕ) (f : ℤ → ℝ) :
    ∃ a : ℤ, (level hu j).law.mean f ≤ av U (fun x => f (x-a)) := by
  induction j generalizing f with
  | zero =>
    rw [level,push,first_avg]
    obtain ⟨a,_,ha⟩ := exists_max_image U (fun y => av U (fun x => f (x-y))) hu
    refine ⟨a,?_⟩
    apply le_trans _ (av_const hu _).le
    exact av_mono ha
  | succ j ih =>
    rw [level,double_law]
    obtain ⟨i,_,hi⟩ := (level hu j).law.mean_choice
      (fun x => (level hu j).law.mean fun y => f (x+y))
    obtain ⟨a,ha⟩ := ih (fun y => f (i+y))
    refine ⟨a-i, (hi.trans ha).trans_eq ?_⟩
    exact av_congr (fun x _ => congrArg f (by ring))

theorem shift_subset (hu : U.Nonempty) {t : ℝ} (ht : 0 < t)
    (j : ℕ) (hm : t ≤ (level hu j).law.mass G) :
    ∃ (S : Finset ℤ) (a : ℤ), S ⊆ U ∧ S.Nonempty ∧ t * U.card ≤ S.card ∧
      ∀ x ∈ S, x-a ∈ G := by
  obtain ⟨a,ha⟩ := shift_average hu j (fun x => event (x ∈ G))
  let S := U.filter fun x => x-a ∈ G
  have hs : t * U.card ≤ S.card := by
    have hu' := hu.card_pos
    apply (le_div_iff₀ (by positivity : (0:ℝ) < U.card)).mp
    apply (hm.trans ha).trans_eq
    rw [av_apply,show (S.card:ℝ) = ∑ _x ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    congr 1
    exact sum_congr rfl fun x _ => by
      by_cases h : x-a ∈ G <;> simp [h,event]
  have hn : S.Nonempty := by
    have hu' := hu.card_pos
    exact card_pos.mp (by have hp : (0:ℝ) < S.card := lt_of_lt_of_le (by positivity) hs;exact_mod_cast hp)
  exact ⟨S,a,filter_subset _ _,hn,hs,fun _ h => (mem_filter.mp h).2⟩

theorem level_subset (hu : U.Nonempty) {a : ℤ} (hg : ∀ x ∈ U, x-a ∈ G) (j : ℕ) :
    (level hu j).law.support ⊆ (2^j:ℕ) • G - (2^j:ℕ) • G := by
  induction j with
  | zero =>
    rw [level,pow_zero,one_smul]
    intro z hz
    obtain ⟨i,hi,rfl⟩ := law_exists _ hz
    change ℤ × ℤ at i
    obtain ⟨x,y⟩ := i
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    exact mem_sub.mpr ⟨_,hg y hy,_,hg x hx,show y-a-(x-a) = y-x by ring⟩
  | succ j ih =>
    rw [level,pow_succ,Nat.mul_two,add_nsmul]
    intro z hz
    obtain ⟨d,hd,e,he,rfl⟩ := (double_support _ _).mp hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp (ih hd)
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp (ih he)
    exact mem_sub.mpr ⟨_,add_mem_add hu hs,_,add_mem_add hv ht,by ring⟩

theorem pluennecke (hg : G.Nonempty) (m : ℕ) :
    (((m • G) - (m • G)).card:ℝ) ≤
    (((G-G).card:ℝ) / G.card)^(m+m) * G.card := by
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hg G m m
  have h' := (NNRat.cast_le (K := ℝ)).mpr h
  simpa using h'

theorem short_container {t A : ℝ} (ht : 0 < t) (ha : 0 < A)
    (hg : t ≤ G.card * A) (hG : ((G-G).card:ℝ) * t^13 * A ≤ 1)
    (m : ℕ) :
    (((m • G) - (m • G)).card:ℝ) * A ≤ (t⁻¹)^(14*(m+m)+13) := by
  have hn : G.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.cast_zero,zero_mul] at hg
    exact ht.not_ge hg
  have h1 : ((G-G).card:ℝ) / G.card ≤ (t⁻¹)^14 := by
    rw [inv_pow,div_le_iff₀ (by have := hn.card_pos; positivity),← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ ha
    calc
      _ = ((G-G).card:ℝ) * t^13 * A * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right hG ht.le
      _ ≤ _ := by simpa
  have h2 : (G.card:ℝ) * A ≤ (t⁻¹)^13 := by
    obtain ⟨y,hy⟩ := hn
    have hm : G.card ≤ (G-G).card := by
      apply card_le_card_of_injOn (· - y)
      · intro x hx
        exact mem_sub.mpr ⟨_,hx,_,hy,rfl⟩
      · intro x _ z _ he
        exact sub_left_injective he
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
    exact (show (G.card:ℝ) * A * t^13 ≤ _ from
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) ha.le) (by positivity))
        (by rw [mul_right_comm];exact hG))
  rw [pow_add,pow_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (pluennecke hn m) ha.le) ?_
  rw [mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h2 (by positivity) (by positivity)

theorem level_peak_anti (hu : U.Nonempty) :
    Antitone (fun j => (level hu j).law.peak) :=
  antitone_nat_of_succ_le (fun j => (level hu j).peak_mono)

theorem plateau (hu : U.Nonempty) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hc : (9*t)^2 ≤ t)
    (hp : t^n < (level hu (2*n*2)).law.peak) :
    ∃ j ≤ 2*n*2, 9*t*(level hu j).law.peak ≤ (level hu j).double.double.law.peak := by
  by_contra! h
  have h' : ∀ m ≤ 2*n, (level hu (m*2)).law.peak ≤ (9*t)^m := by
    intro m
    induction m with
    | zero => intro _; rw [pow_zero]; exact peak_le _
    | succ m ih =>
      intro hm
      rw [Nat.succ_mul, pow_succ']
      exact (h (m*2) (by omega)).le.trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
  have hb := h' _ le_rfl
  rw [pow_mul] at hb
  exact hp.not_ge (hb.trans (pow_le_pow_left₀ (by positivity) hc _))

open Filter

def Covered (A : Finset ℤ) (N : ℕ) (M : ℝ) : Prop :=
  ∀ U ⊆ A, ∀ hu : U.Nonempty, ∀ j ≤ N,
    ((level hu (j+1)).law.support.card:ℝ) ≤ M

def Flat (A : Finset ℤ) (i : ℕ) (Z : ℝ) (b : ℕ) : Prop :=
  ∀ U ⊆ A, ∀ hu : U.Nonempty, (A.card:ℝ) ≤ Z * U.card →
    (level hu i).law.peak * (level hu (i+1)).law.support.card ≤ Z^(b+1)

theorem root_scale {L : ℕ} (hl : 1 ≤ L) {Z : ℝ} (hz : (81:ℝ)^L ≤ Z) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (9*t)^2 ≤ t ∧ t⁻¹ ≤ Z ∧ (t⁻¹)^L = Z := by
  have hz' := le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 81)) hz
  let v := Z ^ ((L:ℝ)⁻¹)
  have hp : 0 < v := by unfold v; positivity
  have hv : v ^ L = Z := by
    unfold v
    rw [← Real.rpow_mul_natCast (by positivity)]
    field_simp
    rw [Real.rpow_one]
  have h81 : 81 ≤ v := by
    exact le_of_pow_le_pow_left₀ (by omega : L ≠ 0) hp.le (hz.trans_eq hv.symm)
  refine ⟨v⁻¹,by positivity,inv_le_one_of_one_le₀ (by linarith),?_,?_,?_⟩
  · field_simp
    nlinarith
  · rw [inv_inv,← hv]
    exact le_self_pow₀ (by linarith) (by omega)
  · rwa [inv_inv]

theorem reduce {b k N L : ℕ}
    (hl : 14*(2^(N+1)+2^(N+1))+13 ≤ L) {Z : ℝ} (hz : (81:ℝ)^L ≤ Z)
    {A : Finset ℤ} (hcov : Covered A (2*(L*(b*k))*2) (Z^(b*(k+1))))
    (hbad : ¬ Flat A (2*(L*(b*k))*2) Z b) :
    ∃ S ⊆ A, S.Nonempty ∧ (A.card:ℝ) ≤ Z^2*S.card ∧ Covered S N (Z^(b*k)) := by
  let i := 2*(L*(b*k))*2
  have hz' : 1 ≤ Z := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 81)).trans hz
  obtain ⟨t,ht,ht',h9,htz,he⟩ := root_scale (by omega : 1 ≤ L) hz
  unfold Flat at hbad
  push Not at hbad
  obtain ⟨V,hv,hV,hv',hbad⟩ := hbad
  let p := (level hV i).law.peak
  have hp : 0 < p := peak_pos _
  have hc : Z < p * Z^(b*k) := by
    have h := hbad.trans_le
      (mul_le_mul_of_nonneg_left (hcov V hv hV i le_rfl) hp.le)
    rw [Nat.mul_succ b k,pow_add Z (b*k),← mul_assoc,pow_succ' Z b] at h
    exact lt_of_mul_lt_mul_right (h : Z*Z^b < p*Z^(b*k)*Z^b) (by positivity)
  have hh : t^(L*(b*k)) < p := by
    rw [← inv_inv t,pow_mul, inv_pow, he, inv_pow, ← one_div,div_lt_iff₀ (by positivity)]
    exact hz'.trans_lt hc
  obtain ⟨j,hj,hj'⟩ := plateau hV ht _ h9 hh
  obtain ⟨G,hm,hG⟩ := (level hV j).extract ht ht' hj'
  obtain ⟨S,a,hs,hn,hsize,hsub⟩ := shift_subset hV ht j hm
  refine ⟨S,hs.trans hv,hn,?_,?_⟩
  · have h1 : (V.card:ℝ) ≤ t⁻¹*S.card := (le_inv_mul_iff₀ ht).mpr hsize
    rw [sq,mul_assoc]
    exact hv'.trans (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right htz (by positivity))) (by positivity))
  intro T htS hT r hr
  have hle := level_subset hT (fun x hx => hsub x (htS hx)) (r+1)
  have hh' : ((level hT (r+1)).law.support.card:ℝ) * p ≤ Z := by
    have h1 : p ≤ (level hV j).law.peak := level_peak_anti hV hj
    refine (mul_le_mul (Nat.cast_le.mpr (card_le_card hle)) h1 hp.le (by positivity)).trans ?_
    refine (short_container ht (peak_pos _) (hm.trans (mass_cap _ _)) hG _).trans ?_
    rw [← he]
    apply pow_le_pow_right₀ (one_le_inv₀ ht |>.mpr ht')
    apply le_trans _ hl
    gcongr
  apply le_of_mul_le_mul_right _ hp
  exact hh'.trans (hc.le.trans_eq (mul_comm _ _))

/-- At fixed budget rank, descent extracts a large set with a dyadic
time that works simultaneously for all its large subsets. -/
theorem descend (b k : ℕ) :
    ∃ N : ℕ, ∀ᶠ Z : ℝ in atTop, ∀ A : Finset ℤ, A.Nonempty →
      Covered A N (Z^(b*k)) →
      ∃ U ⊆ A, U.Nonempty ∧ (A.card:ℝ) ≤ Z^(2*k)*U.card ∧ ∃ i ≤ N, Flat U i Z b := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with Z hz A ha hc
    refine ⟨A,Subset.rfl,ha,by simp,0,le_rfl,?_⟩
    intro V hv hV _
    have h := hc V hv hV 0 le_rfl
    rw [mul_zero,pow_zero] at h
    exact (mul_le_of_le_one_left (by positivity) (peak_le _)).trans
      (h.trans (one_le_pow₀ hz))
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    let L := 14*(2^(N+1)+2^(N+1))+13
    let i := 2*(L*(b*k))*2
    refine ⟨max i N,?_⟩
    filter_upwards [eventually_ge_atTop ((81:ℝ)^L),hN] with Z hz ih' A ha hc
    have hz' : 1 ≤ Z := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 81)).trans hz
    by_cases hf : Flat A i Z b
    · refine ⟨A,Subset.rfl,ha,?_,i,le_max_left _ _,hf⟩
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hz')
    have hci : Covered A i (Z^(b*(k+1))) :=
      fun V hv hV j hj => hc V hv hV j (hj.trans (le_max_left _ _))
    obtain ⟨S,hs,hn,hc',hc''⟩ := reduce (N := N) le_rfl hz hci hf
    obtain ⟨T,ht,htn,htc,j,hj,hf'⟩ := ih' S hn hc''
    refine ⟨T,ht.trans hs,htn,hc'.trans ?_,j,hj.trans (le_max_right _ _),hf'⟩
    rw [Nat.mul_succ,pow_add,mul_comm (Z^(2*k)),mul_assoc]
    exact mul_le_mul_of_nonneg_left htc (by positivity)

theorem level_cap (hu : U.Nonempty) (j : ℕ) :
    (level hu j).law.peak ≤ 1 / U.card := by
  refine (level_peak_anti hu (Nat.zero_le j)).trans ?_
  obtain ⟨z,_,he⟩ := (level hu 0).law.peak_mem
  change (level hu 0).law.peak ≤ _
  rw [← he,← atom,level,first_avg]
  apply le_trans _ (av_const hu _).le
  apply av_mono
  intro x _
  apply le_trans _ (av_point U (z+x))
  apply av_mono
  intro y _
  apply event_le
  exact sub_eq_iff_eq_add.mp

def Diameter (A : Finset ℤ) (X : ℕ) := ∀ x ∈ A, ∀ y ∈ A, |x-y| ≤ X

theorem covered_diam {A : Finset ℤ} {X N : ℕ} (hd : Diameter A X)
    (hx : 2*2^(N+1)+1 ≤ X) : Covered A N ((X:ℝ)^2) := by
  intro U hu hn j hj
  obtain ⟨h,hh⟩ := id hn
  let t : ℤ := 2^(N+1)*X
  have hsub : (level hn (j+1)).law.support ⊆ Icc (-t) t := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := law_exists _ hz
    have h' := (short_level hn hh (fun x hx y hy =>
      ⟨hd x (hu hx) y (hu hy), one_dvd _⟩) (j+1) i hi).1.1
    exact mem_Icc.mpr (abs_le.mp (h'.trans (by unfold t;gcongr;norm_num)))
  apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
  have h : (Icc (-t) t).card ≤ X^2 := by
    rw [Int.card_Icc,Int.toNat_le]
    have h1 : (2:ℤ)*2^(N+1)+1 ≤ X := by exact_mod_cast hx
    have h2 : (1:ℤ) ≤ X := by omega
    unfold t
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (X:ℤ))]
  exact_mod_cast h

/-- Convenient form for asymptotic applications. At most X^η of the
cardinality is spent. A power-sized further thinning is allowed. -/
theorem select {η : ℝ} (hη : 0 < η) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ, ∀ᶠ X : ℕ in atTop, ∀ A : Finset ℤ, A.Nonempty →
      Diameter A X → ∃ U ⊆ A, U.Nonempty ∧ (A.card:ℝ) ≤ (X:ℝ)^η*U.card ∧
      ∃ i ≤ N, ∀ V ⊆ U, ∀ hv : V.Nonempty, (U.card:ℝ) ≤ (X:ℝ)^σ * V.card →
        (level hv i).law.peak * (level hv (i+1)).law.support.card ≤ (X:ℝ)^η := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3/η)
  have hk' := (div_lt_iff₀ hη).mp hk
  have hk0 : (0:ℝ) < k := (by positivity : 0 < 3/η).trans hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by exact_mod_cast hk0)
  let σ := 1 / (k:ℝ)^2
  have hp : 0 < σ := by unfold σ;positivity
  have hl : σ * (2*(k:ℝ)+1) ≤ η := by
    unfold σ
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hk' hk0]
  obtain ⟨N,hN⟩ := descend (2*k) k
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^σ) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  refine ⟨σ,hp,N,?_⟩
  filter_upwards [eventually_ge_atTop (2*2^(N+1)+1),ht.eventually hN] with X hx hh A ha hd
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have he : ((X:ℝ)^σ)^(2*k*k) = (X:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    have h : σ*↑(2*k*k) = (2:ℝ) := by
      unfold σ
      push_cast
      field_simp
    rw [h, Real.rpow_two]
  have hc := covered_diam hd hx
  rw [← he] at hc
  obtain ⟨U,hu,hn,hs,i,hi,hf⟩ := hh A ha hc
  refine ⟨U,hu,hn,hs.trans ?_,i,hi,?_⟩
  · rw [← Real.rpow_mul_natCast (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hx1
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hp.le) hl
  intro V hv hV hhV
  refine (hf V hv hV hhV).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hx1
  push_cast
  exact hl

end
end AdjacentPair.Walk.Family

end FileWalkContainer

section FileWalkBudget

namespace AdjacentPair.Walk.Reflect
open Finset
open scoped Classical
noncomputable section

variable {Y A B b L M K H ε : ℝ} {U : Finset ℤ} {i j n : ℕ}

structure Budget (hu : U.Nonempty) (i j n : ℕ) (Y b L M K A B : ℝ) : Prop where
  base : 1 ≤ Y
  fringe : b = 1/Y^4
  level : 1 ≤ K
  many : K * Y^6 ≤ U.card
  cap : 1 ≤ M
  pow : M ^ degree i ≤ Y
  log_pos : 0 ≤ L
  log_le : L ≤ Y
  coarse : 0 ≤ A
  coarse_size : A * (Family.level hu (i+1)).law.support.card ≤ Y
  atom : B ≤ 1 / U.card
  atom_pos : 0 ≤ B
  fine : ∀ l ≤ n, (B * (Family.level hu (j+1)).law.support.card)^l ≤ Y

variable {hu : U.Nonempty} (q : Budget hu i j n Y b L M K A B)
include q

theorem Budget.size : Y^6 ≤ (U.card:ℝ) :=
  (le_mul_of_one_le_left (by positivity) q.level).trans q.many

theorem Budget.loss (he : 1/Y ≤ ε) :
    0 ≤ b ∧ 0 ≤ ε ∧ b ≤ ε ∧ Y*b ≤ ε ∧ Y^2*b ≤ ε ∧
    Y * (1 / (U.card:ℝ)) ≤ ε ∧ (1 / (U.card:ℝ)) ≤ 1 := by
  have hy := q.base
  have hn := hu.card_pos
  have hp : 0 < Y := by linarith
  rw [q.fringe]
  have hb : 1 / Y^4 ≤ 1 / Y := one_div_le_one_div_of_le hp (by
    exact le_self_pow₀ hy (by decide))
  have h1 : Y * (1 / Y^4) ≤ 1 / Y := by field_simp; exact one_le_pow₀ hy
  have h2 : Y^2 * (1 / Y^4) ≤ 1 / Y := by field_simp; exact hy
  have h3 : Y * (1 / (U.card:ℝ)) ≤ 1 / Y := by
    field_simp
    apply le_trans _ q.size
    exact pow_le_pow_right₀ hy (by decide)
  refine ⟨by positivity,(by positivity : 0 < 1/Y).le.trans he,hb.trans he,h1.trans he,
    h2.trans he,h3.trans he,?_⟩
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast hn : (1:ℝ) ≤ U.card)).trans_eq (by norm_num)

theorem Budget.transverse (he : 1/Y ≤ ε) {l : ℕ} (hl : l ≤ n) :
    K*L*B*((Family.level hu (j+1)).law.support.card * B)^l ≤ ε := by
  have hy := q.base
  have hn := hu.card_pos
  have hL := q.log_pos
  have hK := q.level
  have hB := q.atom_pos
  rw [mul_comm ((Family.level hu (j+1)).law.support.card:ℝ) B]
  have h0 : 0 ≤ K := by linarith
  calc
    _ ≤ K*Y*(1 / U.card)*Y := by
      apply mul_le_mul _ (q.fine _ hl) (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left q.log_le h0)
        q.atom hB (by positivity)
    _ ≤ 1/Y := by
      field_simp
      apply le_trans _ q.many
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) h0
    _ ≤ _ := he

theorem Budget.flat (he : 1/Y ≤ ε) :
    4 * ε + 2 * M^2 * b + M^3 * (1 / U.card) ≤ 7 * ε := by
  obtain ⟨hb,_,_,hy,_,hs,_⟩ := q.loss he
  have h3 : M^3 ≤ Y := (pow_le_pow_right₀ q.cap (degree_ge i)).trans q.pow
  have h2 : M^2 ≤ Y := (pow_le_pow_right₀ q.cap (by decide : 2 ≤ 3)).trans h3
  linarith only [hy,hs,mul_le_mul_of_nonneg_right h2 hb,mul_le_mul_of_nonneg_right h3
    (by positivity : (0:ℝ) ≤ 1/U.card)]

omit q in
theorem bad_nn (i : ℕ) : 0 ≤ Family.badCost i := by
  induction i with
  | zero => rw [Family.badCost];norm_num
  | succ i ih => rw [Family.badCost];positivity

def extra (i : ℕ) := (2 * (2:ℝ)^(i+1)) * (2 * (2 * 2^i))

theorem Budget.cost_bound (he : 1/Y ≤ ε) :
    M ^ degree i * cost hu i A ≤ (2 * Family.badCost (i+1) + extra i) * ε := by
  have hy := q.base
  have ha := q.coarse
  have hm := q.cap
  have hn := hu.card_pos
  have hd := bad_nn (i+1)
  have hh : Y^2 * (1 / (U.card:ℝ)) ≤ ε := by
    apply le_trans _ he
    field_simp
    exact le_trans (pow_le_pow_right₀ hy (by decide)) q.size
  let d := Family.badCost (i+1)
  let D : ℝ := (Family.level hu (i+1)).law.support.card
  have hc : 0 ≤ extra i := by unfold extra; positivity
  have h0 : 0 ≤ d := hd
  have hp : 0 ≤ D := Nat.cast_nonneg _
  calc
    _ = 2 * d * (M ^ degree i * (1 / U.card)) +
        extra i * (M ^ degree i * (A * D) * (1 / U.card)) := by
      unfold cost extra d D
      ring
    _ ≤ 2 * d * ε + extra i * ε := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_right q.pow (by positivity)).trans (q.loss he).2.2.2.2.2.1
      apply mul_le_mul_of_nonneg_left _ hc
      apply le_trans _ hh
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul q.pow q.coarse_size (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by rw [add_mul]

def pairRate (i : ℕ) :=
  (2 + Family.badCost (i+1)) *
    ((2:ℝ)^degree i * 2 + (2 * Family.badCost (i+1) + extra i))

theorem Budget.pair (he : 1/Y ≤ ε) :
    let J := M ^ degree i
    (2 + J * (Family.badCost (i+1) / U.card)) *
      (2^degree i * (ε + J*b) + J * cost hu i A) ≤ pairRate i * ε := by
  obtain ⟨hb,he',_,hyb,_,hsize,_⟩ := q.loss he
  have hy := q.base
  have ha := q.coarse
  have hm := q.cap
  have hd := bad_nn (i+1)
  have h1 : M ^ degree i * (Family.badCost (i+1) / U.card) ≤ Family.badCost (i+1) := by
    rw [div_eq_mul_one_div, mul_left_comm]
    apply mul_le_of_le_one_right hd
    apply le_trans (mul_le_mul_of_nonneg_right q.pow (by positivity))
    have h : 1/Y ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hy).trans_eq (by norm_num)
    exact (q.loss le_rfl).2.2.2.2.2.1.trans h
  have h2 : M ^ degree i * b ≤ ε :=
    (mul_le_mul_of_nonneg_right q.pow hb).trans hyb
  dsimp only
  unfold pairRate
  rw [mul_assoc,add_mul _ (_ + _),mul_assoc]
  apply mul_le_mul (add_le_add le_rfl h1)
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [h2]) (by positivity))
      (q.cost_bound he)
  · unfold cost
    positivity
  · positivity

def longRate (j l : ℕ) (H : ℝ) :=
  H^(l+1)*4 + ((l+1:ℕ):ℝ)*H^(l+1) * ((2:ℝ)^j+2^j)

theorem Budget.long (he : 1/Y ≤ ε) (hH : 0 < H) {l : ℕ} (hl : l ≤ n) :
    longCost j l H ε L b K B (Family.level hu (j+1)).law.support.card ≤
      longRate j l H * ε := by
  have hh := q.loss he
  have hb := hh.1
  have h := (mul_le_mul_of_nonneg_right q.log_le hb).trans hh.2.2.2.1
  have h' := q.transverse he hl
  unfold longCost longRate
  rw [add_mul (H^(l+1)*4),mul_assoc _ 4]
  apply add_le_add (mul_le_mul_of_nonneg_left (by linarith only [h,h']) (by positivity))
  rw [show L * (((l+1:ℕ):ℝ)*H^(l+1)) * ((2^j+2^j:ℝ)*b) =
    (((l+1:ℕ):ℝ)*H^(l+1) * ((2:ℝ)^j+2^j)) * (L*b) by ring]
  exact mul_le_mul_of_nonneg_left h (by positivity)

open Filter Topology

omit q in
theorem obtain_accuracy (i j n : ℕ) {H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ {U : Finset ℤ} {hu : U.Nonempty}
      {Y b L M K A B : ℝ}, Budget hu i j n Y b L M K A B → 1/Y ≤ ε →
      Bill hu i j n H δ ε b L M K A B := by
  have small (C : ℝ) {d : ℝ} (hd : 0 < d) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε ≤ d := by
    have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuousAt_id (x := (0:ℝ))).const_mul C) (s := Set.Ioi 0))
    exact ht.eventually (ge_mem_nhds hd)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ l ∈ Iic n, longRate j l H * ε ≤ δ :=
    (eventually_all_finset _).mpr fun _ _ => small _ hδ
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ 1 * ε ≤ 1 ∧ 7 * ε ≤ δ ∧
      pairRate i * ε ≤ ((δ / (2*H)^2)^(2^(i+1):ℕ))^2 ∧
      ∀ l ∈ Iic n, longRate j l H * ε ≤ δ :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((small _ zero_lt_one).and ((small _ hδ).and ((small _ (by positivity)).and hall)))
  obtain ⟨ε,hε,h1,h2,h3,h4⟩ := hh.exists
  refine ⟨ε,hε,by linarith only [h1],?_⟩
  intro U hu Y b L M K A B q he
  have ht : ε ≤ δ := by linarith only [hε,h2]
  exact ⟨ht,(q.loss he).2.2.1.trans ht,(q.flat he).trans h2,
    fun l hl => (q.long he hH (by omega : l ≤ n)).trans (h4 l (mem_Iic.mpr (by omega))),
    (q.pair he).trans h3⟩

end
end AdjacentPair.Walk.Reflect

end FileWalkBudget
