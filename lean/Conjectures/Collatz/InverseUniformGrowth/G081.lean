import Conjectures.Collatz.InverseUniformGrowth.G050
import Conjectures.Collatz.InverseUniformGrowth.G060
section
 



noncomputable section

namespace Ternary.Critical.Sparse

open Finset Filter Real
open scoped Topology

variable {m n r s : ℕ} {θ : ℝ}

 
def parents (m : ℕ) : Finset Target :=
  (Ico (0:ℤ) (3^(m+1))).subtype (fun t => ¬3 ∣ t)

 
def parent (m : ℕ) (t : Target) : Target := by
  let M := (3 : ℤ)^(m+1)
  refine ⟨t.val % M,?_⟩
  intro h
  have hd : 3 ∣ M := dvd_pow_self _ (Nat.succ_ne_zero _)
  have he := dvd_add h (dvd_mul_of_dvd_left hd (t.val / M))
  rw [Int.emod_add_mul_ediv] at he
  exact t.property he

theorem parent_mem (m : ℕ) (t : Target) : parent m t ∈ parents m := by
  rw [parents,mem_subtype,mem_Ico]
  exact ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

theorem parent_eq_iff {x y : Target} :
    parent m x = parent m y ↔ x.val ≡ y.val [ZMOD (3:ℤ)^(m+1)] := by
  constructor
  · exact fun h => congrArg Subtype.val h
  · exact fun h => Subtype.ext h.eq

theorem parent_congr (m : ℕ) (t : Target) :
    (parent m t).val ≡ t.val [ZMOD (3:ℤ)^(m+1)] := by
  change (t.val % (3:ℤ)^(m+1)) % (3:ℤ)^(m+1) = t.val % (3:ℤ)^(m+1)
  simp

theorem parents_nonempty (m : ℕ) : (parents m).Nonempty :=
  ⟨_,parent_mem m ⟨1,by decide⟩⟩

 
def delta (m : ℕ) (t : Target) : ℝ := W (m+1) t / W m t - 1

 
def b (m : ℕ) (t : Target) : ℝ :=
  max |delta m t| (max |delta m (child m t 1)| |delta m (child m t 2)|)

 
def B (m : ℕ) : ℝ := (parents m).sup' (parents_nonempty m) (b m)

theorem delta_periodic (m : ℕ) : AtDepth (m+2) (delta m) := by
  intro t s h
  rw [delta,delta,W_periodic (m+1) _ _ h,
    W_periodic m _ _ (h.of_dvd (pow_dvd_pow _ (by omega)))]

theorem b_periodic (m : ℕ) : AtDepth (m+1) (b m) := by
  intro t s hs
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp hs
  have he : s = child m t i := by
    apply Subtype.ext
    rw [child_val,mul_comm i,← hi]
    ring
  rw [he]
  have hc (j k : ℤ) : child m (child m t j) k = child m t (j+k) := by
    apply Subtype.ext
    simp only [child_val]
    ring
  have hstep (j : ℤ) : b m (child m t (j+1)) = b m (child m t j) := by
    simp only [b,hc]
    rw [show j+1+2 = j+3 by ring, show j+1+1 = j+2 by ring,
      child_cycle (delta_periodic m)]
    simp only [max_comm,max_left_comm]
  clear hi he
  induction i using Int.induction_on with
  | zero => rw [child_zero]
  | succ i ih => rw [hstep,← ih]
  | pred i ih =>
    apply ih.trans
    simpa only [sub_add_cancel] using hstep (-(i:ℤ)-1)

theorem abs_delta_le_b (m : ℕ) (t : Target) : |delta m t| ≤ b m t :=
  le_max_left _ _

theorem b_le_B (m : ℕ) (t : Target) : b m t ≤ B m := by
  rw [← b_periodic m _ _ (parent_congr m t)]
  exact le_sup' _ (parent_mem m t)

theorem abs_delta_le_B (m : ℕ) (t : Target) : |delta m t| ≤ B m :=
  (abs_delta_le_b m t).trans (b_le_B m t)

theorem B_nonneg (m : ℕ) : 0 ≤ B m :=
  (abs_nonneg _).trans (abs_delta_le_B m ⟨1,by decide⟩)

theorem B_attained (m : ℕ) : ∃ t, B m = |delta m t| := by
  obtain ⟨t,_,h⟩ := exists_mem_eq_sup' (parents_nonempty m) (b m)
  change B m = b m t at h
  unfold b at h
  rcases le_total |delta m t| (max |delta m (child m t 1)| |delta m (child m t 2)|)
    with h1 | h1
  · rw [max_eq_right h1] at h
    rcases le_total |delta m (child m t 1)| |delta m (child m t 2)| with h2 | h2
    · exact ⟨_,h.trans (max_eq_right h2)⟩
    · exact ⟨_,h.trans (max_eq_left h2)⟩
  · exact ⟨_,h.trans (max_eq_left h1)⟩

 
def bad (θ : ℝ) (m : ℕ) : Finset Target :=
  (parents m).filter (fun t => θ * B m ≤ b m t)

theorem bad_iff (θ : ℝ) (m : ℕ) (t : Target) :
    parent m t ∈ bad θ m ↔ θ * B m ≤ b m t := by
  rw [bad,mem_filter,b_periodic m _ _ (parent_congr m t)]
  exact and_iff_right (parent_mem m t)

def badMass (θ : ℝ) (m : ℕ) (t : Target) : ℝ :=
  if parent m t ∈ bad θ m then W m t else 0

 
def hit (θ : ℝ) (m r : ℕ) (t : Target) : ℝ :=
  Q^[r] (badMass θ m) t / W (m+r) t

theorem badMass_between (θ : ℝ) (m : ℕ) : Between 0 (3^m*(8/7)) (badMass θ m) := by
  intro t
  unfold badMass
  split
  · exact W_nonneg m t
  · exact ⟨le_rfl,by positivity⟩

theorem delta_abs (m : ℕ) (t : Target) :
    |delta m t| = |W (m+1) t - W m t| / W m t := by
  have hp := W_pos m t
  unfold delta
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp]

end Ternary.Critical.Sparse
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse

open Finset Filter Real
open scoped Topology

variable {m n r s : ℕ} {θ : ℝ}

variable {f g z : Weight} {A G Z α β γ : ℝ}


 
theorem Q_compare_sum (hf : Between 0 A f) (hg : Between 0 G g) (hz : Between 0 Z z)
    (h : ∀ t, γ*f t ≤ α*g t + β*z t) (t : Target) :
    γ*Q f t ≤ α*Q g t + β*Q z t := by
  have hs := (Q_summable hf t).mul_left γ
  have hu := ((Q_summable hg t).mul_left α).add ((Q_summable hz t).mul_left β)
  unfold Q
  rw [← tsum_mul_left,← tsum_mul_left,← tsum_mul_left,
    ← ((Q_summable hg t).mul_left α).tsum_add ((Q_summable hz t).mul_left β)]
  refine hs.tsum_le_tsum ?_ hu
  intro j
  have hv : γ * V f (double^[j] t) ≤
      α * V g (double^[j] t) + β * V z (double^[j] t) := by
    unfold V jump
    split
    · exact h _
    · simp
  linarith only [mul_le_mul_of_nonneg_left hv (pow_nonneg q_pos.le (j+1))]

theorem Q_abs_compare (hf : Between 0 A f) (hg : Between 0 G g) (hz : Between 0 Z z)
    (h : ∀ t, |f t - g t| ≤ α*g t + β*z t) (t : Target) :
    |Q f t - Q g t| ≤ α*Q g t + β*Q z t := by
  have h1 (t) : 1*f t ≤ (1+α)*g t + β*z t := by
    linarith only [(abs_sub_le_iff.mp (h t)).1]
  have h2 (t) : (1-α)*g t ≤ 1*f t + β*z t := by
    linarith only [(abs_sub_le_iff.mp (h t)).2]
  rw [abs_sub_le_iff]
  exact ⟨by linarith only [Q_compare_sum hf hg hz h1 t],
    by linarith only [Q_compare_sum hg hf hz h2 t]⟩

theorem Qn_nonneg (hf : Between 0 A f) (r : ℕ) :
    Between 0 (3^r*A) (Q^[r] f) := by
  simpa only [mul_zero] using Q_iterate_between le_rfl hf r

theorem Qn_abs_compare (hf : Between 0 A f) (hg : Between 0 G g) (hz : Between 0 Z z)
    (h : ∀ t, |f t - g t| ≤ α*g t + β*z t) (r : ℕ) (t : Target) :
    |Q^[r] f t - Q^[r] g t| ≤ α*Q^[r] g t + β*Q^[r] z t := by
  induction r generalizing t with
  | zero => exact h _
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    exact Q_abs_compare (Qn_nonneg hf r) (Qn_nonneg hg r) (Qn_nonneg hz r) ih t

theorem Qn_mono (hf : Between 0 A f) (hg : Between 0 G g)
    (h : ∀ t, f t ≤ g t) (r : ℕ) (t : Target) : Q^[r] f t ≤ Q^[r] g t := by
  induction r generalizing t with
  | zero => exact h _
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    simpa only [one_mul] using Q_compares (c := 1) (Qn_nonneg hf r) (Qn_nonneg hg r)
      (fun u => by rw [one_mul]; exact ih u) t

theorem W_advance (m r : ℕ) : Q^[r] (W m) = W (m+r) := by
  rw [W_iterate m,W_iterate (m+r),Nat.add_comm m r,Function.iterate_add_apply]

theorem hit_between (θ : ℝ) (m r : ℕ) : Between 0 1 (hit θ m r) := by
  intro t
  have hbad := badMass_between θ m
  have hw := W_nonneg m
  have he (u) : badMass θ m u ≤ W m u := by
    unfold badMass
    split
    · exact le_rfl
    · exact (hw u).1
  have hle := Qn_mono hbad hw he r t
  rw [W_advance] at hle
  exact ⟨div_nonneg ((Qn_nonneg hbad r t).1) (W_pos _ _).le,
    (div_le_one (W_pos _ _)).mpr hle⟩


 
theorem split_deviation (hθ : 0 ≤ θ) (m : ℕ) (t : Target) :
    |W (m+1) t - W m t| ≤ θ*B m*W m t + B m*badMass θ m t := by
  unfold badMass
  split
  next =>
    have hu := abs_delta_le_B m t
    rw [delta_abs,div_le_iff₀ (W_pos m t)] at hu
    exact hu.trans (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg hθ (B_nonneg m)) (W_pos _ _).le))
  next h =>
    have ht := (abs_delta_le_b m t).trans (le_of_not_ge (mt (bad_iff θ m t).mpr h))
    rw [delta_abs,div_le_iff₀ (W_pos m t)] at ht
    simpa only [mul_zero,add_zero] using ht

 
theorem selection_pointwise (hθ : 0 ≤ θ) (m r : ℕ) (t : Target) :
    |delta (m+r) t| ≤ θ*B m + B m*hit θ m r t := by
  have he := Qn_abs_compare (W_nonneg (m+1)) (W_nonneg m) (badMass_between θ m)
    (split_deviation hθ m) r t
  rw [W_advance,W_advance, show m+1+r = m+r+1 by omega] at he
  rw [delta_abs,div_le_iff₀ (W_pos _ _),add_mul,hit,mul_assoc (B m),
    div_mul_cancel₀ _ (W_pos _ _).ne']
  exact he

 
theorem selection (hθ : 0 ≤ θ) {p : ℝ} (hp : ∀ t, hit θ m r t ≤ p) :
    B (m+r) ≤ θ*B m + B m*p := by
  obtain ⟨t,he⟩ := B_attained (m+r)
  rw [he]
  exact (selection_pointwise hθ m r t).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp t) (B_nonneg m)))

theorem B_antitone : Antitone B := by
  intro m n h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [zero_mul,zero_add,mul_one] using selection
    (θ := 0) le_rfl (m := m) (r := r) (p := 1) (fun t => (hit_between 0 m r t).2)

theorem hit_periodic (θ : ℝ) (m r : ℕ) : AtDepth (m+r+1) (hit θ m r) := by
  have hp (r : ℕ) : AtDepth (m+r+1) (Q^[r] (badMass θ m)) := by
    induction r with
    | zero =>
      intro t u hu
      simp only [Function.iterate_zero_apply,badMass,parent_eq_iff.mpr hu,
        W_periodic m t u hu]
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact Q_periodic ih
  intro t u h
  rw [hit,hit,hp r t u h,W_periodic _ t u h]

 
def maxHit (θ : ℝ) (m r : ℕ) : ℝ :=
  (parents (m+r)).sup' (parents_nonempty _) (hit θ m r)

theorem hit_le_maxHit (θ : ℝ) (m r : ℕ) (t : Target) :
    hit θ m r t ≤ maxHit θ m r := by
  rw [← hit_periodic θ m r _ _ (parent_congr (m+r) t)]
  exact le_sup' _ (parent_mem _ _)

theorem maxHit_le (θ : ℝ) (m r : ℕ) : maxHit θ m r ≤ 1 :=
  sup'_le _ _ (fun t _ => (hit_between θ m r t).2)

theorem selection_max (hθ : 0 ≤ θ) (m r : ℕ) :
    B (m+r) ≤ θ*B m + B m*maxHit θ m r :=
  selection hθ (hit_le_maxHit θ m r)

end Ternary.Critical.Sparse
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse

open Finset Filter Real
open scoped Topology

variable {m n r s : ℕ} {θ : ℝ}

variable {h : Weight} {C : ℝ}


 
def coeff (h : Weight) : ℕ → ℕ → Weight
  | 0, 0 => h
  | 0, _+1 => 0
  | _+1, 0 => 0
  | s+1, r+1 => fun t => coeff h s (r+1) (double t) + V (coeff h s r) t

theorem coeff_step (h : Weight) (s r : ℕ) (t : Target) :
    coeff h (s+1) (r+1) t = coeff h s (r+1) (double t) + V (coeff h s r) t := rfl

theorem coeff_nonneg (hh : ∀ t, 0 ≤ h t) (s r : ℕ) (t : Target) :
    0 ≤ coeff h s r t := by
  induction s generalizing r t with
  | zero =>
    cases r with
    | zero => exact hh _
    | succ r => exact le_rfl
  | succ s ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [coeff_step,V,jump]
      refine add_nonneg (ih _ _) ?_
      split
      · exact ih _ _
      · exact le_rfl

theorem coeff_zero_of_lt (h : Weight) (hs : s < r) : coeff h s r = 0 := by
  induction s generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => rfl
  | succ s ih =>
    cases r with
    | zero => omega
    | succ r =>
      funext t
      rw [coeff_step,ih (by omega : s < r+1),ih (by omega : s < r),V,jump]
      split <;> simp

 
def truncated (h : Weight) (m r : ℕ) (t : Target) : ℝ :=
  ∑ s ∈ range (m+1), q^s * coeff h s r t

theorem truncated_zero (h : Weight) (m : ℕ) (t : Target) :
    truncated h m 0 t = h t := by
  unfold truncated
  rw [sum_range_succ']
  simp only [coeff,Pi.zero_apply,mul_zero,sum_const_zero,pow_zero,one_mul,zero_add]

theorem truncated_nonneg (hh : ∀ t, 0 ≤ h t) (m r : ℕ) (t : Target) :
    0 ≤ truncated h m r t :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg q_pos.le _) (coeff_nonneg hh _ _ _)

theorem truncated_step (h : Weight) (m r : ℕ) (t : Target) :
    truncated h (m+1) (r+1) t =
    q * truncated h m (r+1) (double t) + q * V (truncated h m r) t := by
  rw [truncated,sum_range_succ',truncated,V,jump]
  simp only [coeff_step,V,jump,show coeff h 0 (r+1) = 0 from rfl,Pi.zero_apply,mul_zero,add_zero]
  split
  · unfold truncated
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rw [pow_succ]
    ring
  · rw [mul_sum,mul_zero,add_zero]
    apply sum_congr rfl
    intro s _
    rw [pow_succ]
    ring


 
theorem truncated_tail (hC : 0 ≤ C) (hh : Between 0 C h) (m r : ℕ) (t : Target) :
    Q^[r] h t ≤ truncated h m r t + (7/8:ℝ)^m * 6^r * C := by
  induction m generalizing r t with
  | zero =>
    rw [pow_zero,one_mul]
    have hu := (Qn_nonneg hh r t).2
    exact hu.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 6) r) hC).trans
      (le_add_of_nonneg_left (truncated_nonneg (fun s => (hh s).1) _ _ _)))
  | succ m ih =>
    cases r with
    | zero =>
      rw [Function.iterate_zero_apply,truncated_zero]
      exact le_add_of_nonneg_right (by positivity)
    | succ r =>
      have hv : V (Q^[r] h) t ≤ V (truncated h m r) t + (7/8:ℝ)^m * 6^r * C := by
        unfold V jump
        split
        · exact ih _ _
        · exact le_add_of_nonneg_right (by positivity)
      have hd := ih (r+1) (double t)
      rw [Function.iterate_succ_apply',Q_step (Qn_nonneg hh r),truncated_step]
      rw [Function.iterate_succ_apply'] at hd
      rw [pow_succ (6:ℝ)] at hd
      rw [pow_succ (6:ℝ),pow_succ (7/8:ℝ)]
      unfold q
      linarith only [hd,hv]

end Ternary.Critical.Sparse
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse

open Finset Filter Real
open scoped Topology

variable {m n r s : ℕ} {θ : ℝ}

open Ternary.IntegerTree (T)



 
def Window (s r : ℕ) (t x : Target) : Prop :=
  (3:ℤ)^r * x.val ≤ (2:ℤ)^s * t.val ∧
  (2:ℤ)^s * t.val < (3:ℤ)^r * (x.val + (2:ℤ)^s)

theorem even_window {t x : Target} (hw : Window s r (double t) x) :
    Window (s+1) r t x := by
  obtain ⟨h1,h2⟩ := hw
  simp only [double] at h1 h2
  unfold Window
  rw [pow_succ]
  constructor
  · linarith only [h1]
  · linarith only [h2,show 0 < (3:ℤ)^r*2^s by positivity]

theorem odd_window {t x y : Target} (hy : 3*y.val+1 = 2*t.val)
    (hw : Window s r y x) : Window (s+1) (r+1) t x := by
  obtain ⟨h1,h2⟩ := hw
  have hm : (2:ℤ)^s * (3*y.val+1) = 2^s * (2*t.val) := congrArg ((2:ℤ)^s * ·) hy
  have hp : (1:ℤ) ≤ 3^r := one_le_pow₀ (by decide)
  unfold Window
  rw [pow_succ,pow_succ]
  constructor
  · linarith only [hm,h1,show 0 < (2:ℤ)^s by positivity]
  · linarith only [hm,h2,mul_le_mul_of_nonneg_right hp
      (show 0 ≤ (2:ℤ)^s by positivity),show 0 < (2:ℤ)^s by positivity]

 
theorem same_endpoint {t x y : Target} (hs : s ≤ m)
    (hx : Window s r t x) (hy : Window s r t y)
    (he : parent m x = parent m y) : x = y := by
  have h1 : x.val < y.val + (2:ℤ)^s :=
    lt_of_mul_lt_mul_left (hx.1.trans_lt hy.2) (by positivity)
  have h2 : y.val < x.val + (2:ℤ)^s :=
    lt_of_mul_lt_mul_left (hy.1.trans_lt hx.2) (by positivity)
  have h3 : (2:ℤ)^s ≤ 3^(m+1) :=
    (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (by decide : (2:ℤ) ≤ 3) s).trans
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (by omega))
  have hd := (parent_eq_iff.mp he).dvd
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  exact Subtype.ext (by omega)

variable {f : Weight} {C : ℝ}

theorem coeff_witness (t : Target) (h : 0 < coeff f s r t) :
    ∃ x : Target, 0 < f x ∧ T^[s] x.val = t.val ∧ Window s r t x := by
  induction s generalizing r t with
  | zero =>
    cases r with
    | zero => exact ⟨t,h,rfl,by simp [Window]⟩
    | succ r => exact False.elim ((lt_irrefl (0:ℝ)) h)
  | succ s ih =>
    cases r with
    | zero => exact False.elim ((lt_irrefl (0:ℝ)) h)
    | succ r =>
      rw [coeff_step] at h
      rcases lt_or_ge 0 (coeff f s (r+1) (double t)) with he | he
      · obtain ⟨x,hx,ht,hw⟩ := ih _ he
        refine ⟨x,hx,?_,even_window hw⟩
        rw [Function.iterate_succ_apply',ht]
        simp [double,T]
      · have hv : 0 < V (coeff f s r) t := by linarith only [he,h]
        unfold V jump at hv
        split at hv
        next hh =>
          let y : Target := ⟨(2*t.val-1)/3,by omega⟩
          have hy : 3*y.val+1 = 2*t.val := by change 3*((2*t.val-1)/3)+1 = _; omega
          obtain ⟨x,hx,ht,hw⟩ := ih y hv
          refine ⟨x,hx,?_,odd_window hy hw⟩
          rw [Function.iterate_succ_apply',ht]
          unfold T
          split <;> omega
        next => exact False.elim ((lt_irrefl _) hv)


 
theorem only_one_branch (t : Target) (hs : s+1 ≤ m)
    (hsupp : ∀ x y, 0 < f x → 0 < f y → parent m x = parent m y)
    (he : 0 < coeff f s (r+1) (double t)) (ho : 0 < V (coeff f s r) t) : False := by
  unfold V jump at ho
  split at ho
  next hh =>
    let u : Target := ⟨(2*t.val-1)/3,by omega⟩
    have hu : 3*u.val+1 = 2*t.val := by change 3*((2*t.val-1)/3)+1 = _; omega
    obtain ⟨x,hx,ht,h1⟩ := coeff_witness _ he
    obtain ⟨y,hy,ht',h2⟩ := coeff_witness u ho
    have heq := same_endpoint hs (even_window h1) (odd_window hu h2) (hsupp x y hx hy)
    rw [heq,ht'] at ht
    change u.val = 2*t.val at ht
    omega
  next => exact (lt_irrefl _) ho

theorem coeff_one_parent (hC : 0 ≤ C) (hf : Between 0 C f)
    (hsupp : ∀ x y, 0 < f x → 0 < f y → parent m x = parent m y)
    (hs : s ≤ m) (r : ℕ) (t : Target) : coeff f s r t ≤ C := by
  induction s generalizing r t with
  | zero =>
    cases r with
    | zero => exact (hf t).2
    | succ r => exact hC
  | succ s ih =>
    cases r with
    | zero => exact hC
    | succ r =>
      rw [coeff_step]
      have hs' : s ≤ m := by omega
      rcases lt_or_ge 0 (coeff f s (r+1) (double t)) with he | he
      · have ho := le_of_not_gt (only_one_branch t hs hsupp he)
        exact (add_le_of_nonpos_right ho).trans (ih hs' _ _)
      · apply (add_le_of_nonpos_left he).trans
        unfold V jump
        split
        · exact ih hs' _ _
        · exact hC

end Ternary.Critical.Sparse
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse

open Finset Filter Real
open scoped Topology

variable {m n r s : ℕ} {θ : ℝ}

variable {f : Weight} {C A : ℝ}

theorem coeff_add (f g : Weight) (s r : ℕ) (t : Target) :
    coeff (fun x => f x+g x) s r t = coeff f s r t + coeff g s r t := by
  induction s generalizing r t with
  | zero =>
    cases r with
    | zero => rfl
    | succ r => simp [coeff]
  | succ s ih =>
    cases r with
    | zero => simp [coeff]
    | succ r =>
      rw [coeff_step,coeff_step,coeff_step,ih,V,V,V,jump,jump,jump]
      split
      · rw [ih]
        ring
      · ring

 
def restrict (m : ℕ) (S : Finset Target) (f : Weight) (t : Target) : ℝ :=
  if parent m t ∈ S then f t else 0

theorem restrict_between (hC : 0 ≤ C) (hf : Between 0 C f) (m : ℕ) (S : Finset Target) :
    Between 0 C (restrict m S f) := by
  intro t
  unfold restrict
  split
  · exact hf _
  · exact ⟨le_rfl,hC⟩

theorem coeff_few_parents (hC : 0 ≤ C) (hf : Between 0 C f)
    (S : Finset Target) (hs : s ≤ m) (r : ℕ) (t : Target) :
    coeff (restrict m S f) s r t ≤ S.card * C := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty,Nat.cast_zero,zero_mul]
    by_contra! h
    obtain ⟨x,hx,_⟩ := coeff_witness _ h
    simp [restrict] at hx
  | @insert x S hx ih =>
    have he : restrict m (insert x S) f =
        fun u => restrict m {x} f u + restrict m S f u := by
      funext u
      by_cases hu : parent m u = x <;> simp [restrict,hu,hx]
    have hp (u : Target) (h : 0 < restrict m {x} f u) : parent m u = x := by
      by_contra h'
      simp [restrict,h'] at h
    have hu := coeff_one_parent hC (restrict_between hC hf m {x})
      (fun u v h₁ h₂ => (hp u h₁).trans (hp v h₂).symm) hs r t
    rw [he,coeff_add,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    linarith only [hu,ih]

theorem truncated_few_parents (hC : 0 ≤ C) (hf : Between 0 C f)
    (m r : ℕ) (S : Finset Target) (t : Target) :
    truncated (restrict m S f) m r t ≤ C * (S.card * 4 * q^r) := by
  let h := restrict m S f
  have hh : ∀ x, 0 ≤ h x := fun x => (restrict_between hC hf m S x).1
  have bound (s : ℕ) (hs : s ∈ range (m+1)) :
      q^s * coeff h s r t ≤ if r ≤ s then q^s * (S.card*C) else 0 := by
    split
    · exact mul_le_mul_of_nonneg_left
        (coeff_few_parents hC hf S (Nat.le_of_lt_succ (mem_range.mp hs)) r t)
        (pow_nonneg q_pos.le _)
    next hs' => simp [coeff_zero_of_lt h (lt_of_not_ge hs')]
  have hg : ∑ i ∈ range (m+1), q^i ≤ 4 := by
    have he := geom_sum_mul_neg q (m+1)
    have hp := pow_nonneg q_pos.le (m+1)
    unfold q at *
    linarith only [he,hp]
  refine (sum_le_sum bound).trans ?_
  have hu : 0 ≤ (S.card:ℝ)*C := mul_nonneg (Nat.cast_nonneg _) hC
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.mpr (Nat.le_add_left (m+1) r)) ?_) ?_
  · intro s _ _
    split
    · exact mul_nonneg (pow_nonneg q_pos.le _) hu
    · exact le_rfl
  rw [sum_range_add]
  have he : ∑ s ∈ range r, (if r ≤ s then q^s * (S.card*C) else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [(mem_range.mp hi).not_ge]
  rw [he,zero_add]
  simp only [Nat.le_add_right,ite_true,pow_add,← sum_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg (pow_nonneg q_pos.le r) hu)]


 
theorem return_few_parents (hC : 0 ≤ C) (hf : Between 0 C f)
    (m r : ℕ) (S : Finset Target) (t : Target) :
    Q^[r] (restrict m S f) t ≤ C * (S.card * 4 * q^r + (7/8:ℝ)^m * 6^r) := by
  have h1 := truncated_tail hC (restrict_between hC hf m S) m r t
  have h2 := truncated_few_parents hC hf m r S t
  linarith only [h1,h2]

 
theorem hit_bound (hA : 0 < A) (hlo : ∀ t, A ≤ W (m+r) t)
    (hhi : ∀ t, W m t ≤ C) (θ : ℝ) (t : Target) :
    hit θ m r t ≤ (C/A) * ((bad θ m).card * 4 * q^r + (7/8:ℝ)^m * 6^r) := by
  have hC := (W_pos m t).le.trans (hhi t)
  have hw : Between 0 C (W m) := fun u => ⟨(W_pos _ _).le,hhi u⟩
  have h1 := return_few_parents hC hw m r (bad θ m) t
  rw [div_mul_eq_mul_div]
  apply div_le_div₀ _ h1 hA (hlo t)
  have hq := q_pos
  positivity

 
theorem maxHit_bound (hA : 0 < A) (hlo : ∀ t, A ≤ W (m+r) t)
    (hhi : ∀ t, W m t ≤ C) {L : ℕ} (hL : (bad θ m).card ≤ L) :
    maxHit θ m r ≤ (C/A) * ((L:ℝ)*4*q^r + (7/8:ℝ)^m*6^r) := by
  have hC := (W_pos m ⟨1,by decide⟩).le.trans (hhi _)
  apply sup'_le
  intro t _
  refine (hit_bound hA hlo hhi θ t).trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg hC hA.le))
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) (by norm_num))
    (pow_nonneg q_pos.le _)) le_rfl

theorem sparse_selection (hθ : 0 ≤ θ)
    (hA : 0 < A) (hlo : ∀ t, A ≤ W (m+r) t)
    (hhi : ∀ t, W m t ≤ C) {L : ℕ} (hL : (bad θ m).card ≤ L) :
    B (m+r) ≤ (θ + (C/A)*((L:ℝ)*4*q^r + (7/8:ℝ)^m*6^r)) * B m := by
  have he := mul_le_mul_of_nonneg_left (maxHit_bound hA hlo hhi hL) (B_nonneg m)
  linarith only [he,selection_max hθ m r]

end Ternary.Critical.Sparse
end
end
