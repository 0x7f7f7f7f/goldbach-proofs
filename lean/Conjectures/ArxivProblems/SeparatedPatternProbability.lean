import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real

variable {I J : Type} [Fintype I] [Fintype J]

def av (f : I → ℝ) := (∑ i, f i) / Fintype.card I

lemma av_eq (f : I → ℝ) [Nonempty I] :
    (Fintype.card I : ℝ) * av f = ∑ i, f i := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold av
  field_simp

@[simp] lemma av_zero : av (fun _ : I => (0 : ℝ)) = 0 := by simp [av]

@[simp] lemma av_const (c : ℝ) [Nonempty I] : av (fun _ : I => c) = c := by
  rw [av,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma av_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : av f = av g :=
  congrArg av (funext h)

lemma av_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma av_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f := by
  simpa only [av_zero] using av_mono h

lemma av_le [Nonempty I] {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : av f ≤ a :=
  (av_mono h).trans_eq (av_const _)

lemma le_av [Nonempty I] {f : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ av f :=
  (av_const _).symm.trans_le (av_mono h)

lemma av_add (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp [av,sum_add_distrib,add_div]

lemma av_sub (f g : I → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp [av,sum_sub_distrib,sub_div]

lemma av_mul (c : ℝ) (f : I → ℝ) : av (fun i => c * f i) = c * av f := by
  simp [av,← mul_sum,mul_div_assoc]

lemma av_rmul (f : I → ℝ) (c : ℝ) : av (fun i => f i * c) = av f * c := by
  rw [show (fun i => f i * c) = (fun i => c * f i) by ext; ring,av_mul,mul_comm]

lemma av_div (f : I → ℝ) (c : ℝ) : av (fun i => f i / c) = av f / c := by
  simp only [div_eq_mul_inv,av_rmul]

lemma av_sum {A : Type} (s : Finset A) (f : I → A → ℝ) :
    av (fun i => ∑ a ∈ s, f i a) = ∑ a ∈ s, av (fun i => f i a) := by
  simp only [av,← sum_div]
  rw [sum_comm]

lemma av_swap (f : I → J → ℝ) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) := by
  simp only [av,← sum_div]
  rw [sum_comm,div_right_comm]

lemma av_equiv (f : I → ℝ) (e : I ≃ J) (g : J → ℝ) (h : ∀ i, f i = g (e i)) :
    av f = av g := by
  simp only [av,Fintype.card_congr e,Fintype.sum_equiv e f g h]

lemma av_invol (f : I → ℝ) {e : I → I} (he : Function.Involutive e) :
    av (fun i => f (e i)) = av f :=
  av_equiv _ (⟨e,e,he,he⟩ : I ≃ I) _ (fun _ => rfl)

lemma av_indicator (a : Finset I) [DecidableEq I] :
    av (fun i => if i ∈ a then (1 : ℝ) else 0) = a.card / (Fintype.card I : ℝ) := by
  simp [av]

lemma av_exp (f : I → ℝ) [Nonempty I] :
    exp (av f) ≤ av (fun i => exp (f i)) := by
  have tang (i : I) : (f i - av f + 1) * exp (av f) ≤ exp (f i) := by
    apply le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp (f i - av f)) (exp_pos _).le)
    rw [← Real.exp_add,sub_add_cancel]
  have h := av_mono tang
  rwa [av_rmul,av_add,av_sub,av_const,av_const,sub_self,zero_add,one_mul] at h

lemma exists_small [Nonempty I] (f : I → ℝ) : ∃ i, f i ≤ av f := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image f univ_nonempty
  exact ⟨i,le_av fun j => hi j (mem_univ _)⟩

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

def turn (v : V) (S : Finset V) := symmDiff S {v}

def spin (v : V) (S : Finset V) : ℝ := if v ∈ S then 1 else -1

lemma turn_invol (v : V) : Function.Involutive (turn v) :=
  fun S => symmDiff_symmDiff_cancel_right _ S

@[simp] lemma turn_twice (v : V) (S : Finset V) : turn v (turn v S) = S :=
  turn_invol v S

lemma turn_swap (v w : V) (S : Finset V) :
    turn v (turn w S) = turn w (turn v S) := by
  ext u
  simp only [turn,mem_symmDiff,mem_singleton]
  tauto

@[simp] lemma turn_mem (v : V) (S : Finset V) : v ∈ turn v S ↔ v ∉ S := by
  simp [turn,mem_symmDiff]

lemma turn_mem' {v w : V} (h : v ≠ w) (S : Finset V) :
    v ∈ turn w S ↔ v ∈ S := by simp [turn,mem_symmDiff,h]

lemma turn_more {v : V} {S : Finset V} (h : v ∉ S) : S ⊂ turn v S := by
  exact ⟨fun u hu => (turn_mem' (show u ≠ v by rintro rfl; contradiction) S).mpr hu,
    fun he => h (he ((turn_mem _ _).mpr h))⟩

lemma turn_less {v : V} {S : Finset V} (h : v ∈ S) : turn v S ⊂ S := by
  simpa only [turn_twice] using turn_more (show v ∉ turn v S by simp [h])

@[simp] lemma spin_turn (v : V) (S : Finset V) : spin v (turn v S) = - spin v S := by
  by_cases h : v ∈ S <;> simp [spin,h]

lemma spin_turn' {v w : V} (h : v ≠ w) (S : Finset V) :
    spin v (turn w S) = spin v S := by simp [spin,turn_mem' h S]

@[simp] lemma spin_sq (v : V) (S : Finset V) : spin v S ^ 2 = 1 := by
  unfold spin
  split <;> norm_num

@[simp] lemma spin_abs (v : V) (S : Finset V) : |spin v S| = 1 := by
  unfold spin
  split <;> simp

def both (v : V) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  (f S + f (turn v S))/2

lemma both_turn (v : V) (f : Finset V → ℝ) (S : Finset V) :
    both v f (turn v S) = both v f S := by
  simp only [both,turn_twice,add_comm]

lemma steady {f : Finset V → ℝ} (h : ∀ v S, f (turn v S) = f S) (S : Finset V) :
    f S = f ∅ := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert v S hv ih =>
    have e : insert v S = turn v S := by
      ext u
      by_cases he : u = v
      · simp [he,hv]
      · simp [turn_mem' he,he]
    rw [e,h,ih]

variable [Fintype V]

lemma av_both (v : V) (f : Finset V → ℝ) : av (both v f) = av f := by
  unfold both
  rw [av_div,av_add,av_invol f (turn_invol v)]
  ring

lemma av_odd (v : V) (f : Finset V → ℝ) (h : ∀ S, f (turn v S) = -f S) : av f = 0 := by
  rw [← av_both v f]
  have e : both v f = (fun _ => 0) := by funext S; simp [both,h]
  rw [e,av_zero]

@[simp] lemma av_spin (v : V) : av (spin v) = 0 := av_odd v _ (spin_turn v)

lemma sum_along (v : V) (f g : Finset V → ℝ)
    (h : ∀ S, v ∉ S → f S + f (turn v S) ≤ g S + g (turn v S)) :
    av f ≤ av g := by
  rw [← av_both v f,← av_both v g]
  apply av_mono
  intro S
  by_cases hv : v ∈ S
  · rw [← both_turn v f,← both_turn v g]
    exact div_le_div_of_nonneg_right (h _ (by simp [hv])) (by norm_num)
  · exact div_le_div_of_nonneg_right (h _ hv) (by norm_num)

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real

lemma pos_from_derivative {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y _ => (h y).continuousAt.continuousWithinAt)
      (fun y _ => (h y).hasDerivWithinAt)
      (fun y hy => hg y (interior_subset hy))
  exact mono (by simp) (Set.mem_Ici.mpr hx) hx

lemma sinh_estimate {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have d (y : ℝ) : HasDerivAt (fun z => z * cosh z - sinh z) (y * sinh y) y := by
    have hp := ((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
    convert hp using 1
    ring
  have s (y : ℝ) (hy : 0 ≤ y) : 0 ≤ y * sinh y := by
    apply mul_nonneg hy
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  simpa using pos_from_derivative d s hx

lemma cosh_estimate_nn {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp (x^2/2) := by
  have d (y : ℝ) : HasDerivAt (fun z => -(cosh z * exp (-(z^2/2))))
      ((y * cosh y - sinh y) * exp (-(y^2/2))) y := by
    have hp := ((hasDerivAt_cosh y).mul
      (((((hasDerivAt_id' y).pow 2).div_const 2).neg).exp)).neg
    convert hp using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  have h := pos_from_derivative d (fun y hy =>
    mul_nonneg (sub_nonneg.mpr (sinh_estimate hy)) (exp_pos _).le) hx
  have h' : cosh x * (exp (x^2/2))⁻¹ ≤ 1 := by
    simpa [Real.exp_neg] using h
  rwa [← div_eq_mul_inv,div_le_one (exp_pos _)] at h'

lemma cosh_estimate (x : ℝ) : cosh x ≤ exp (x^2/2) := by
  rcases le_total 0 x with h|h
  · exact cosh_estimate_nn h
  · simpa using cosh_estimate_nn (neg_nonneg.mpr h)

lemma exp_pair (x y b : ℝ) (h : |x-y| ≤ 2*b) :
    (exp x + exp y)/2 ≤ exp (b^2/2) * exp ((x+y)/2) := by
  have sq : ((x-y)/2)^2 ≤ b^2 := by
    rw [sq_le_sq]
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [le_abs_self b]
  calc
    _ = cosh ((x-y)/2) * exp ((x+y)/2) := by
      rw [cosh_eq,div_mul_eq_mul_div,add_mul,← exp_add,← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right ((cosh_estimate _).trans
      (exp_le_exp.mpr (by linarith))) (exp_pos _).le

lemma pin_offset :
    5/4 ≤ exp (0.223145) ∧ 3/4 ≤ exp (-0.28768) := by
  constructor
  · refine le_trans ?_ (sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.223145 by norm_num) 7)
    norm_num [sum_range_succ,Nat.factorial]
  · rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    refine le_trans (exp_bound' (show (0:ℝ) ≤ 0.28768 by norm_num)
      (by norm_num) (by decide : 0 < 7)) ?_
    norm_num [sum_range_succ,Nat.factorial]

lemma cosh_tangent (x : ℝ) : exp (x/4 - 0.03159) ≤ cosh x := by
  let t := x/4 - 0.03159
  have step (x a b : ℝ) (hb : 0 ≤ b) (h : b ≤ exp a) :
      b * (x-a-t+1) * exp t ≤ exp x := by
    calc
      _ ≤ b * exp (x-a-t) * exp t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_one_le_exp _) hb)
          (exp_pos t).le
      _ ≤ exp a * exp (x-a-t) * exp t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (exp_pos _).le)
          (exp_pos _).le
      _ = _ := by rw [← exp_add,← exp_add]; ring_nf
  have h₁ := step x _ _ (by norm_num) pin_offset.1
  have h₂ := step (-x) _ _ (by norm_num) pin_offset.2
  change exp t ≤ _
  rw [cosh_eq]
  have hz : 2 ≤ 5/4*(x-0.223145-t+1)+3/4*(-x- -0.28768-t+1) := by unfold t; linarith
  linarith [mul_le_mul_of_nonneg_right hz (exp_pos t).le]

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Cylinder

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

def chance (δ t : ℝ) (v : V) (S : Finset V) := (δ - t * spin v S) / 2

def step (δ t : ℝ) (v : V) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  (1 - chance δ t v S) * f S + chance δ t v S * f (turn v S)

def noise (δ t : ℝ) : List V → (Finset V → ℝ) → (Finset V → ℝ)
  | [], f => f
  | v :: l, f => step δ t v (noise δ t l f)

def inc (v : V) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  spin v S * (f S - f (turn v S))

lemma inc_turn (v : V) (f : Finset V → ℝ) (S : Finset V) :
    inc v f (turn v S) = inc v f S := by
  simp only [inc,spin_turn,turn_twice]
  ring

lemma inc_step {v w : V} (h : v ≠ w) (δ t : ℝ) (f : Finset V → ℝ) :
    inc v (step δ t w f) = step δ t w (inc v f) := by
  funext S
  simp only [inc,step,chance,spin_turn' h,spin_turn' h.symm,turn_swap w v S]
  ring

lemma inc_noise {v : V} {l : List V} (h : v ∉ l) (δ t : ℝ) (f : Finset V → ℝ) :
    inc v (noise δ t l f) = noise δ t l (inc v f) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [noise,noise,inc_step h.1,ih h.2]

lemma noise_const (δ t : ℝ) (l : List V) (c : ℝ) (S : Finset V) :
    noise δ t l (fun _ => c) S = c := by
  induction l generalizing S with
  | nil => rfl
  | cons v l ih =>
    simp only [noise,step,ih]
    ring

lemma noise_sum {I : Type} (δ t : ℝ) (l : List V) (s : Finset I)
    (f : Finset V → I → ℝ) (S : Finset V) :
    noise δ t l (fun T => ∑ i ∈ s, f T i) S =
      ∑ i ∈ s, noise δ t l (fun T => f T i) S := by
  induction l generalizing S with
  | nil => rfl
  | cons v l ih =>
    simp only [noise,step,ih,mul_sum,sum_add_distrib]

lemma noise_mul (δ t : ℝ) (l : List V) (c : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    noise δ t l (fun T => c * f T) S = c * noise δ t l f S := by
  induction l generalizing S with
  | nil => rfl
  | cons v l ih =>
    simp only [noise,step,ih]
    ring

lemma noise_add (δ t : ℝ) (l : List V) (f g : Finset V → ℝ) (S : Finset V) :
    noise δ t l (fun T => f T + g T) S = noise δ t l f S + noise δ t l g S := by
  induction l generalizing S with
  | nil => rfl
  | cons v l ih =>
    simp only [noise,step,ih]
    ring

lemma chance_bounds {δ t : ℝ} (ht : |t| ≤ δ) (hd : δ ≤ 1) (v : V) (S : Finset V) :
    0 ≤ chance δ t v S ∧ chance δ t v S ≤ 1 := by
  have e : |t * spin v S| ≤ δ := by simpa only [abs_mul,spin_abs,mul_one] using ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp e
  unfold chance
  constructor <;> linarith

lemma noise_mono {δ t : ℝ} (ht : |t| ≤ δ) (hd : δ ≤ 1) (l : List V)
    {f g : Finset V → ℝ} (h : ∀ T, f T ≤ g T) (S : Finset V) :
    noise δ t l f S ≤ noise δ t l g S := by
  induction l generalizing S with
  | nil => exact h S
  | cons v l ih =>
    obtain ⟨ha,hb⟩ := chance_bounds ht hd v S
    exact add_le_add (mul_le_mul_of_nonneg_left (ih S) (sub_nonneg.mpr hb))
      (mul_le_mul_of_nonneg_left (ih _) ha)

end
end PartitionCuts.Square.Hits.Cylinder
end

section
namespace PartitionCuts.Square.Hits.Cylinder

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

def rate (l : List V) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ l.toFinset, (1 / 2 : ℝ) * inc v f S

lemma rate_cons {v : V} {l : List V} (hv : v ∉ l) (f : Finset V → ℝ) :
    rate (v :: l) f = fun S => (1/2 : ℝ) * inc v f S + rate l f S := by
  funext S
  simp [rate,hv]

lemma noise_rate_cons {v : V} {l : List V} (hv : v ∉ l)
    (δ t : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    noise δ t (v :: l) (rate (v :: l) f) S =
      1/2 * inc v (noise δ t l f) S + noise δ t (v :: l) (rate l f) S := by
  rw [rate_cons hv,noise_add,noise_mul,inc_noise hv]
  congr 2
  rw [noise,step,← inc_noise hv,inc_turn]
  ring

lemma chance_deriv (δ t : ℝ) (v : V) (S : Finset V) :
    HasDerivAt (fun s => chance δ s v S) (-spin v S / 2) t := by
  have h := (((hasDerivAt_id' t).mul_const (spin v S)).const_sub δ).div_const 2
  simpa only [one_mul,chance] using h

theorem noise_deriv {l : List V} (hl : l.Nodup) (δ t : ℝ)
    (f : Finset V → ℝ) (S : Finset V) :
    HasDerivAt (fun s => noise δ s l f S) (noise δ t l (rate l f) S) t := by
  induction l generalizing S with
  | nil => simpa [noise,rate] using hasDerivAt_const t (f S)
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := List.nodup_cons.mp hl
    have hc := chance_deriv δ t v S
    have h := ((hc.const_sub 1).mul (ih hl S)).add (hc.mul (ih hl (turn v S)))
    rw [noise_rate_cons hv]
    convert h using 1
    · rfl
    · simp only [noise,step,inc]
      ring

variable [Fintype V]

def weigh (p f : Finset V → ℝ) := av (fun S => p S * f S)

omit [DecidableEq V] in
lemma weigh_mono {p f g : Finset V → ℝ} (hp : ∀ S, 0 ≤ p S) (h : ∀ S, f S ≤ g S) :
    weigh p f ≤ weigh p g :=
  av_mono fun S => mul_le_mul_of_nonneg_left (h S) (hp S)

omit [DecidableEq V] in
lemma weigh_const (p : Finset V → ℝ) (c : ℝ) : weigh p (fun _ => c) = av p * c :=
  av_rmul p c

omit [DecidableEq V] in
lemma weigh_mul (p : Finset V → ℝ) (c : ℝ) (f : Finset V → ℝ) :
    weigh p (fun T => c * f T) = c * weigh p f := by
  simp only [weigh,mul_left_comm (p _) c,av_mul]

omit [DecidableEq V] in
lemma weigh_sum {I : Type} (p : Finset V → ℝ) (a : Finset I) (f : Finset V → I → ℝ) :
    weigh p (fun T => ∑ i ∈ a, f T i) = ∑ i ∈ a, weigh p (fun T => f T i) := by
  simp only [weigh,mul_sum,av_sum]

theorem weigh_deriv {l : List V} (hl : l.Nodup) (δ t : ℝ)
    (p f : Finset V → ℝ) :
    HasDerivAt (fun s => weigh p (noise δ s l f))
      (weigh p (noise δ t l (rate l f))) t := by
  unfold weigh av
  apply HasDerivAt.div_const
  exact HasDerivAt.fun_sum fun S _ => (noise_deriv hl δ t f S).const_mul _

end
end PartitionCuts.Square.Hits.Cylinder
end

section
namespace PartitionCuts.Square.Hits.Cylinder

open Finset
noncomputable section
variable {V I : Type}

structure Pattern (V : Type) where
  sites : Finset V
  pos : Finset V

def Pattern.fits (C : Pattern V) (S : Finset V) : Prop :=
  ∀ v ∈ C.sites, v ∈ S ↔ v ∈ C.pos

def Separate (C : I → Pattern V) : Prop :=
  ∀ ⦃i j : I⦄ ⦃S T : Finset V⦄, (C i).fits S → (C j).fits T → S ⊆ T → i = j

lemma separate_of_witness {C : I → Pattern V}
    (h : ∀ i j, i ≠ j → ∃ v, v ∈ (C i).sites ∧ v ∈ (C i).pos ∧
      v ∈ (C j).sites ∧ v ∉ (C j).pos) : Separate C := by
  intro i j S T hi hj hst
  by_contra he
  obtain ⟨v,hv,hp,hw,hm⟩ := h i j he
  exact hm ((hj v hw).mp (hst ((hi v hv).mpr hp)))

def present (C : I → Pattern V) (S : Finset V) : Prop := ∃ i, (C i).fits S

def above (C : I → Pattern V) (S : Finset V) : Prop :=
  ∃ i T, (C i).fits T ∧ T ⊆ S

lemma present_above {C : I → Pattern V} {S : Finset V} (h : present C S) :
    above C S := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,S,hi,Subset.rfl⟩

lemma above_mono {C : I → Pattern V} {S T : Finset V} (h : above C S)
    (hst : S ⊆ T) : above C T := by
  obtain ⟨i,U,hi,hu⟩ := h
  exact ⟨i,U,hi,hu.trans hst⟩

lemma between {C : I → Pattern V} (hs : Separate C) {S T : Finset V}
    (h : above C S) (ht : present C T) (hst : S ⊆ T) : present C S := by
  obtain ⟨i,U,hi,hu⟩ := h
  obtain ⟨j,hj⟩ := ht
  obtain rfl := hs hi hj (hu.trans hst)
  exact ⟨i,fun v hv => ⟨fun hvs => (hj v hv).mp (hst hvs),
    fun hvp => hu ((hi v hv).mpr hvp)⟩⟩

open scoped Classical in
def level (C : I → Pattern V) (S : Finset V) : ℝ :=
  if present C S then 0 else if above C S then 1 else -1

lemma level_bounds (C : I → Pattern V) (S : Finset V) :
    -1 ≤ level C S ∧ level C S ≤ 1 := by
  unfold level
  split_ifs <;> norm_num

lemma level_mono {C : I → Pattern V} (hs : Separate C) {S T : Finset V}
    (hst : S ⊆ T) : level C S ≤ level C T := by
  by_cases h : above C S
  · have ht := above_mono h hst
    unfold level
    by_cases hy : present C T
    · simp [hy,between hs h hy hst]
    · rw [ite_eq_right hy,ite_eq_left ht]
      exact (level_bounds C S).2
  · have hn : ¬ present C S := fun h' => h (present_above h')
    rw [level,ite_eq_right hn,ite_eq_right h]
    exact (level_bounds C T).1

open scoped Classical in
def Pattern.chi (C : Pattern V) (S : Finset V) : ℝ :=
  if C.fits S then 1 else 0

lemma Pattern.chi_nonneg (C : Pattern V) (S : Finset V) : 0 ≤ C.chi S := by
  unfold chi
  split <;> norm_num

variable [DecidableEq V]

lemma Pattern.fits_turn {C : Pattern V} {S : Finset V} {v : V}
    (h : C.fits S) (hv : v ∈ C.sites) : ¬ C.fits (turn v S) := by
  intro he
  have hh := (he v hv).trans (h v hv).symm
  rw [turn_mem] at hh
  tauto

lemma inc_nonneg {C : I → Pattern V} (hs : Separate C) (v : V) (S : Finset V) :
    0 ≤ inc v (level C) S := by
  by_cases hv : v ∈ S
  · simpa [inc,spin,hv] using sub_nonneg.mpr (level_mono hs (turn_less hv).1)
  · have he := level_mono hs (turn_more hv).1
    simp [inc,spin,hv,he]

lemma inc_one {C : I → Pattern V} (hs : Separate C) {i : I} {S : Finset V}
    (hi : (C i).fits S) {v : V} (hv : v ∈ (C i).sites) :
    inc v (level C) S = 1 := by
  have hp : present C S := ⟨i,hi⟩
  have hu : above C S := present_above hp
  by_cases he : v ∈ S
  · have hl := (turn_less he).1
    have ha : ¬ above C (turn v S) := by
      intro hx
      obtain ⟨j,hj⟩ := between hs hx hp hl
      obtain rfl := hs hj hi hl
      exact Pattern.fits_turn hi hv hj
    have hn : ¬ present C (turn v S) := fun h => ha (present_above h)
    simp [inc,spin,he,level,hp,hn,ha]
  · have hl := (turn_more he).1
    have hn : ¬ present C (turn v S) := by
      rintro ⟨j,hj⟩
      obtain rfl := hs hi hj hl
      exact Pattern.fits_turn hi hv hj
    simp [inc,spin,he,level,hp,hn,above_mono hu hl]

variable [Fintype I] [Fintype V]

lemma rate_bound {C : I → Pattern V} (hs : Separate C) (S : Finset V) :
    (∑ i, ((C i).sites.card / 2 : ℝ) * (C i).chi S) ≤
      rate univ.toList (level C) S := by
  classical
  simp only [rate,toList_toFinset]
  by_cases hp : present C S
  · obtain ⟨i,hi⟩ := hp
    rw [sum_eq_single i]
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (C i).sites)
        (fun v _ _ => mul_nonneg (by norm_num) (inc_nonneg hs v S)))
      have hc : ∀ v ∈ (C i).sites, (1/2 : ℝ) * inc v (level C) S = 1/2 :=
        fun _ hv => by rw [inc_one hs hi hv,mul_one]
      rw [sum_congr rfl hc,sum_const,nsmul_eq_mul,Pattern.chi,ite_eq_left hi]
      exact le_of_eq (by ring)
    · intro j _ hji
      have hn : ¬ (C j).fits S := fun hj => hji (hs hj hi Subset.rfl)
      simp [Pattern.chi,hn]
    · simp
  · have hn : ∀ i, ¬ (C i).fits S := fun i hi => hp ⟨i,hi⟩
    simp only [Pattern.chi,ite_eq_right (hn _),mul_zero,sum_const_zero]
    exact sum_nonneg fun v _ => mul_nonneg (by norm_num) (inc_nonneg hs v S)

end
end PartitionCuts.Square.Hits.Cylinder
end

section
namespace PartitionCuts.Square.Hits.Cylinder

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

lemma Pattern.fits_free {C : Pattern V} {v : V} (hv : v ∉ C.sites)
    (S : Finset V) : C.fits (turn v S) ↔ C.fits S := by
  constructor
  · intro h w hw
    have hne : w ≠ v := by rintro rfl; contradiction
    exact (turn_mem' hne S).symm.trans (h w hw)
  · intro h w hw
    have hne : w ≠ v := by rintro rfl; contradiction
    exact (turn_mem' hne S).trans (h w hw)

lemma noise_free {C : Pattern V} {v : V} (hv : v ∉ C.sites)
    (δ t : ℝ) {l : List V} (hl : v ∉ l) (S : Finset V) :
    noise δ t l C.chi (turn v S) = noise δ t l C.chi S := by
  induction l generalizing S with
  | nil =>
    have h := Pattern.fits_free (C := C) hv S
    by_cases hf : C.fits S
    · simp [noise,Pattern.chi,hf,h.mpr hf]
    · simp [noise,Pattern.chi,hf,mt h.mp hf]
  | cons w l ih =>
    simp only [List.mem_cons,not_or] at hl
    simp only [noise,step,chance,spin_turn' (Ne.symm hl.1),turn_swap w v S,ih hl.2]

lemma noise_zero {C : Pattern V} {v : V} (hv : v ∈ C.sites)
    (δ t : ℝ) {l : List V} (hl : v ∉ l) (S : Finset V)
    (he : spin v S ≠ spin v C.pos) :
    noise δ t l C.chi S = 0 := by
  induction l generalizing S with
  | nil =>
    have hn : ¬ C.fits S := by
      intro h
      exact he (by simp only [spin,h v hv])
    simp [noise,Pattern.chi,hn]
  | cons w l ih =>
    simp only [List.mem_cons,not_or] at hl
    have hne : spin v (turn w S) ≠ spin v C.pos := by rwa [spin_turn' hl.1]
    simp only [noise,step,ih hl.2 S he,ih hl.2 _ hne,mul_zero,add_zero]

lemma noise_chi_nonneg {δ t : ℝ} (ht : |t| ≤ δ) (hd : δ ≤ 1)
    (l : List V) (C : Pattern V) (S : Finset V) :
    0 ≤ noise δ t l C.chi S := by
  simpa only [noise_const] using
    (noise_mono ht hd l (f := fun _ => 0) (g := C.chi) C.chi_nonneg S)

variable [Fintype V]

lemma weigh_step (δ t : ℝ) (v : V) (p f : Finset V → ℝ) :
    weigh p (step δ t v f) =
      av (fun S => (p S * (1 - chance δ t v S) +
        p (turn v S) * chance δ t v (turn v S)) * f S) := by
  have h := av_invol (fun S => p S * chance δ t v S * f (turn v S)) (turn_invol v)
  simp only [turn_twice] at h
  simp only [weigh,step,mul_add,add_mul,← mul_assoc,av_add]
  rw [h]

structure Control (p : Finset V → ℝ) (b : V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ p S
  lower : ∀ v, 0 ≤ b v
  upper : ∀ v, b v ≤ 1/2
  flip : ∀ v S, (1 - 2*b v) * p S ≤ p (turn v S)

def factor (δ t : ℝ) (b : V → ℝ) (C : Pattern V) (v : V) : ℝ :=
  1 - δ * b v + t * spin v C.pos * (1 - b v)

omit [Fintype V] in
lemma factor_le {p : Finset V → ℝ} {b : V → ℝ} (h : Control p b)
    {δ t : ℝ} (ht : |t| ≤ δ) (hd : δ ≤ 1)
    (C : Pattern V) (v : V) {S : Finset V} (he : spin v S = spin v C.pos) :
    factor δ t b C v * p S ≤
      p S * (1 - chance δ t v S) + p (turn v S) * chance δ t v (turn v S) := by
  have e := mul_le_mul_of_nonneg_right (h.flip v S) (chance_bounds ht hd v (turn v S)).1
  apply le_trans _ (add_le_add_right e (p S * (1 - chance δ t v S)))
  simp only [factor,chance,spin_turn,he]
  exact le_of_eq (by ring)

omit [Fintype V] in
lemma factor_nonneg {p : Finset V → ℝ} {b : V → ℝ} (h : Control p b)
    {δ t : ℝ} (ht : |t| ≤ δ) (hd : δ ≤ 1) (C : Pattern V) (v : V) :
    0 ≤ factor δ t b C v := by
  have hu := (chance_bounds ht hd v C.pos).2
  have hb := mul_nonneg (show 0 ≤ 1 - 2*b v by linarith [h.upper v])
    (chance_bounds ht hd v (turn v C.pos)).1
  simp only [chance,spin_turn] at hu hb
  unfold factor
  linarith

end
end PartitionCuts.Square.Hits.Cylinder
end

section
namespace PartitionCuts.Square.Hits.Cylinder

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]
variable {p : Finset V → ℝ} {b : V → ℝ} {δ t : ℝ}

lemma weigh_fixed (h : Control p b) (ht : |t| ≤ δ) (hd : δ ≤ 1)
    {C : Pattern V} {v : V} (hv : v ∈ C.sites) {l : List V} (hl : v ∉ l) :
    factor δ t b C v * weigh p (noise δ t l C.chi) ≤
      weigh p (noise δ t (v :: l) C.chi) := by
  rw [noise,weigh_step,weigh,← av_mul]
  apply av_mono
  intro S
  by_cases he : spin v S = spin v C.pos
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (factor_le h ht hd C v he)
      (noise_chi_nonneg ht hd _ _ _)
  · rw [noise_zero hv δ t hl S he,mul_zero,mul_zero,mul_zero]

omit [Fintype V] in
lemma noise_skip {C : Pattern V} {v : V} (hv : v ∉ C.sites)
    {l : List V} (hl : v ∉ l) (δ t : ℝ) :
    noise δ t (v :: l) C.chi = noise δ t l C.chi := by
  funext S
  rw [noise,step,noise_free hv δ t hl]
  ring

theorem weigh_product (h : Control p b) (ht : |t| ≤ δ) (hd : δ ≤ 1)
    (C : Pattern V) {l : List V} (hl : l.Nodup) :
    (∏ v ∈ l.toFinset ∩ C.sites, factor δ t b C v) * weigh p C.chi ≤
      weigh p (noise δ t l C.chi) := by
  induction l with
  | nil => simp [noise]
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons]
    by_cases he : v ∈ C.sites
    · have hh : insert v l.toFinset ∩ C.sites = insert v (l.toFinset ∩ C.sites) := by
        ext u
        by_cases e : u = v <;> simp [e,he]
      rw [hh,prod_insert (by simp [hv]),mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih hl) (factor_nonneg h ht hd C v)).trans
        (weigh_fixed h ht hd he hv)
    · have hh : insert v l.toFinset ∩ C.sites = l.toFinset ∩ C.sites := by
        ext u
        by_cases e : u = v <;> simp [e,he]
      rw [hh,noise_skip he hv]
      exact ih hl

lemma weigh_all (h : Control p b) (ht : |t| ≤ δ) (hd : δ ≤ 1) (C : Pattern V) :
    (∏ v ∈ C.sites, factor δ t b C v) * weigh p C.chi ≤
      weigh p (noise δ t univ.toList C.chi) := by
  simpa only [toList_toFinset,univ_inter] using
    weigh_product h ht hd C (nodup_toList univ)

end
end PartitionCuts.Square.Hits.Cylinder
end

section
namespace PartitionCuts.Square.Hits.Cylinder

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]
variable {p : Finset V → ℝ} {b : V → ℝ} {δ t : ℝ}

lemma factor_main (h : Control p b) (hd : δ ≤ 1) (v : V) :
    0 ≤ 1 - δ * b v := by
  nlinarith [h.lower v,h.upper v]

lemma factor_pair (h : Control p b) (ht : |t| ≤ δ) (hd : δ ≤ 1)
    (C : Pattern V) (v : V) :
    (1-δ^2) * (1-δ*b v)^2 ≤ factor δ t b C v * factor δ (-t) b C v := by
  have h₁ : t^2 ≤ δ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have h₂ : (1-b v)^2 ≤ (1-δ*b v)^2 :=
    pow_le_pow_left₀ (by linarith [h.upper v]) (by nlinarith [h.lower v]) 2
  have h₃ := mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ (1-δ*b v)^2 - t^2 * (1-b v)^2 := by linarith
    _ = _ := by
      unfold factor
      linear_combination (t^2 * (1-b v)^2) * (spin_sq v C.pos)

def atten (δ : ℝ) (b : V → ℝ) (C : Pattern V) : ℝ :=
  ∏ v ∈ C.sites, (1-δ*b v)

lemma atten_nonneg (h : Control p b) (hd : δ ≤ 1) (C : Pattern V) :
    0 ≤ atten δ b C := prod_nonneg fun v _ => factor_main h hd v

lemma product_pair (h : Control p b) (ht : |t| ≤ δ) (hd : δ ≤ 1)
    (C : Pattern V) {a : ℝ} (ha : a^2 ≤ (1-δ^2)^C.sites.card) :
    (a * atten δ b C)^2 ≤ (∏ v ∈ C.sites, factor δ t b C v) *
      (∏ v ∈ C.sites, factor δ (-t) b C v) := by
  have h₀ : 0 ≤ 1 - δ^2 := by nlinarith [(abs_nonneg t).trans ht]
  rw [mul_pow,← prod_mul_distrib]
  apply le_trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  unfold atten
  rw [← prod_const,← prod_pow,← prod_mul_distrib]
  exact prod_le_prod₀ (fun v _ => mul_nonneg h₀ (sq_nonneg _))
    fun v _ => factor_pair h ht hd C v

lemma double_le_sum {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a^2 ≤ x*y) :
    2 * a ≤ x+y := by
  by_contra! hn
  nlinarith [sq_nonneg (x-y),mul_pos (sub_pos.mpr hn)
    (show 0 < 2*a + (x+y) by linarith)]

variable [Fintype V]

theorem weigh_pair (h : Control p b) (ht : |t| ≤ δ) (hd : δ ≤ 1)
    (C : Pattern V) {a : ℝ} (ha : a^2 ≤ (1-δ^2)^C.sites.card) :
    2 * (a * atten δ b C) * weigh p C.chi ≤
      weigh p (noise δ t univ.toList C.chi) +
      weigh p (noise δ (-t) univ.toList C.chi) := by
  have ht' : |-t| ≤ δ := by rwa [abs_neg]
  have h₁ := double_le_sum
    (prod_nonneg fun v _ => factor_nonneg h ht hd C v)
    (prod_nonneg fun v _ => factor_nonneg h ht' hd C v) (product_pair h ht hd C ha)
  have hp : 0 ≤ weigh p C.chi := av_nonneg fun S =>
    mul_nonneg (h.nonneg S) (C.chi_nonneg S)
  apply le_trans (mul_le_mul_of_nonneg_right h₁ hp)
  rw [add_mul]
  exact add_le_add (weigh_all h ht hd C) (weigh_all h ht' hd C)

end
end PartitionCuts.Square.Hits.Cylinder
end

section
namespace PartitionCuts.Square.Hits.Cylinder

open Finset
noncomputable section

lemma slope_two {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    {δ a : ℝ} (hd : 0 ≤ δ) (h : ∀ t, |t| ≤ δ → a ≤ g' t + g' (-t)) :
    δ * a ≤ g δ - g (-δ) := by
  let F (t : ℝ) := g t - g (-t) - t * a
  have hf (t : ℝ) : HasDerivAt F (g' t + g' (-t) - a) t := by
    have hn := (hg (-t)).comp t (hasDerivAt_id' t).neg
    convert ((hg t).sub hn).sub ((hasDerivAt_id' t).mul_const a) using 1
    · rfl
    · ring
  have hm : MonotoneOn F (Set.Icc 0 δ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).hasDerivWithinAt)
      (fun y hy => by
        obtain ⟨hl,hr⟩ := Set.mem_Icc.mp (interior_subset hy)
        exact sub_nonneg.mpr (h y (by rwa [abs_of_nonneg hl])))
  have he := hm (Set.left_mem_Icc.mpr hd) (Set.right_mem_Icc.mpr hd) hd
  simpa [F,sub_nonneg] using he

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
variable {p : Finset V → ℝ} {b : V → ℝ} {δ t : ℝ} {C : I → Pattern V}

lemma deriv_lower (hp : ∀ S, 0 ≤ p S) (hs : Separate C)
    (ht : |t| ≤ δ) (hd : δ ≤ 1) :
    (∑ i, ((C i).sites.card / 2 : ℝ) * weigh p (noise δ t univ.toList (C i).chi)) ≤
      weigh p (noise δ t univ.toList (rate univ.toList (level C))) := by
  have e := weigh_mono hp (noise_mono ht hd univ.toList (rate_bound hs))
  have he : noise δ t univ.toList
      (fun S => ∑ i, ((C i).sites.card / 2 : ℝ) * (C i).chi S) =
      fun S => ∑ i, ((C i).sites.card / 2 : ℝ) * noise δ t univ.toList (C i).chi S := by
    funext S
    rw [noise_sum]
    exact sum_congr rfl fun i _ => noise_mul δ t univ.toList _ (C i).chi _
  rw [he,weigh_sum] at e
  simp only [weigh_mul] at e
  exact e

lemma deriv_pair (h : Control p b) (hs : Separate C)
    (ht : |t| ≤ δ) (hd : δ ≤ 1) {a : I → ℝ}
    (ha : ∀ i, (a i)^2 ≤ (1-δ^2)^(C i).sites.card) :
    (∑ i, (C i).sites.card * (a i * atten δ b (C i)) * weigh p (C i).chi) ≤
      weigh p (noise δ t univ.toList (rate univ.toList (level C))) +
      weigh p (noise δ (-t) univ.toList (rate univ.toList (level C))) := by
  have ht' : |-t| ≤ δ := by rwa [abs_neg]
  apply le_trans _ (add_le_add (deriv_lower h.nonneg hs ht hd)
    (deriv_lower h.nonneg hs ht' hd))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (weigh_pair h ht hd (C i) (ha i)) (by positivity))
  exact le_of_eq (by ring)

omit [Fintype I] in
lemma level_mass (hp : ∀ S, 0 ≤ p S) (C : I → Pattern V)
    (ht : |t| ≤ δ) (hd : δ ≤ 1) :
    -av p ≤ weigh p (noise δ t univ.toList (level C)) ∧
    weigh p (noise δ t univ.toList (level C)) ≤ av p := by
  have hl := weigh_mono hp (noise_mono ht hd univ.toList
    (f := fun _ => -1) (g := level C) (fun S => (level_bounds C S).1))
  have hr := weigh_mono hp (noise_mono ht hd univ.toList
    (f := level C) (g := fun _ => 1) (fun S => (level_bounds C S).2))
  have hc (c : ℝ) : noise δ t (univ : Finset V).toList (fun _ => c) = fun _ => c :=
    funext (noise_const _ _ _ c)
  simpa only [hc,weigh_const,mul_one,mul_neg] using And.intro hl hr

theorem width (h : Control p b) (hs : Separate C) (h₀ : 0 ≤ δ) (hd : δ ≤ 1)
    {a : I → ℝ} (ha : ∀ i, (a i)^2 ≤ (1-δ^2)^(C i).sites.card) :
    δ * (∑ i, (C i).sites.card * (a i * atten δ b (C i)) * weigh p (C i).chi) ≤
      2 * av p := by
  have e := slope_two (fun t => weigh_deriv (nodup_toList univ) δ t p (level C))
    h₀ (fun _ ht => deriv_pair h hs ht hd ha)
  have hδ : |δ| ≤ δ := le_of_eq (abs_of_nonneg h₀)
  have hδ' : |-δ| ≤ δ := by rwa [abs_neg]
  exact e.trans (by linarith [(level_mass h.nonneg C hδ hd).2,(level_mass h.nonneg C hδ' hd).1])

theorem width_sqrt (h : Control p b) (hs : Separate C) (h₀ : 0 ≤ δ) (hd : δ ≤ 1) :
    δ * (∑ i, (C i).sites.card *
      (Real.sqrt ((1-δ^2)^(C i).sites.card) * atten δ b (C i)) * weigh p (C i).chi) ≤
      2 * av p := by
  apply width h hs h₀ hd
  intro i
  rw [Real.sq_sqrt (pow_nonneg (by nlinarith) _)]

end
end PartitionCuts.Square.Hits.Cylinder
end

section
namespace PartitionCuts.Square.Hits.Cylinder

open Finset
noncomputable section
variable {V : Type}

lemma prod_lower (s : Finset V) (u : V → ℝ) (h : ∀ v, 0 ≤ u v) (h' : ∀ v, u v ≤ 1) :
    1 - ∑ v ∈ s, u v ≤ ∏ v ∈ s, (1-u v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [prod_insert hv,sum_insert hv]
    have h₀ : 0 ≤ ∑ w ∈ s, u w := sum_nonneg fun w _ => h w
    exact le_trans (by nlinarith [h v]) (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h' v)))

lemma sum_lower_square (s : Finset V) (b : V → ℝ) :
    (∑ v ∈ s, b v)^2 ≤ (s.card : ℝ) * ∑ v ∈ s, (b v)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) b

variable [DecidableEq V] {p : Finset V → ℝ} {b : V → ℝ} {δ P : ℝ}

lemma atten_half (h : Control p b) (h₀ : 0 ≤ δ) (hd : δ ≤ 1) (C : Pattern V)
    (hs : δ^2 * (C.sites.card * ∑ v ∈ C.sites, (b v)^2) ≤ 1/4) :
    1/2 ≤ atten δ b C := by
  have hb : δ * ∑ v ∈ C.sites, b v ≤ 1/2 := by
    have he := (mul_le_mul_of_nonneg_left (sum_lower_square C.sites b) (sq_nonneg δ)).trans hs
    rw [← mul_pow] at he
    nlinarith
  have he := prod_lower C.sites (fun v => δ * b v) (fun v => mul_nonneg h₀ (h.lower v))
    (fun v => sub_nonneg.mp (factor_main h hd v))
  rw [← mul_sum] at he
  exact le_trans (by linarith) he

def scale (m P : ℝ) := 2 / Real.sqrt (m * (P+8))

def retained (P : ℝ) := Real.sqrt ((P+4)/(P+8))

omit [DecidableEq V] in
lemma scale_sq {m : ℝ} (hm : 1 ≤ m) (hp : 0 ≤ P) :
    scale m P ^ 2 * m = 4/(P+8) := by
  have hm' : 0 < m := by linarith
  have hn : 0 < P+8 := by positivity
  rw [scale,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

omit [DecidableEq V] in
lemma scale_bounds {m : ℝ} (hm : 1 ≤ m) (hp : 0 ≤ P) :
    0 < scale m P ∧ scale m P ≤ 1 := by
  have hm' : 0 < m := by linarith
  unfold scale
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  rw [one_mul,Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith

omit [DecidableEq V] in
lemma retained_sq {m : ℕ} (hm : 1 ≤ (m : ℝ)) (hp : 0 ≤ P) :
    retained P ^ 2 ≤ (1 - scale m P ^ 2)^m := by
  have ⟨hl,hr⟩ := scale_bounds hm hp
  have hn : 0 < P+8 := by positivity
  have he := one_add_mul_le_pow (show -2 ≤ -(scale m P ^ 2) by nlinarith) m
  rw [retained,Real.sq_sqrt (by positivity)]
  rw [← sub_eq_add_neg,mul_neg,← sub_eq_add_neg,mul_comm,scale_sq hm hp] at he
  apply le_trans _ he
  exact le_of_eq (by field_simp; ring)

lemma half_at_scale (h : Control p b) (C : Pattern V) (hm : 1 ≤ (C.sites.card : ℝ))
    (hp : 0 ≤ P) (hc : (∑ v ∈ C.sites, (b v)^2) ≤ P/16) :
    1/2 ≤ atten (scale C.sites.card P) b C := by
  obtain ⟨ha,hb⟩ := scale_bounds hm hp
  apply atten_half h ha.le hb
  rw [← mul_assoc,scale_sq hm hp,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

omit [DecidableEq V] in
lemma scale_large {m : ℝ} (hm : 1 ≤ m) (hp : 0 ≤ P) :
    2 ≤ (scale m P * (m * (retained P * (1/2)))) * (2 * Real.sqrt ((P+16)/m)) := by
  have hm' : 0 < m := by linarith
  have hn : 0 < P+8 := by positivity
  have hr : 0 < retained P := by unfold retained; positivity
  have hs := (scale_bounds hm hp).1
  have ha : 0 < (scale m P * (m * (retained P * (1/2)))) * (2 * Real.sqrt ((P+16)/m)) :=
    by positivity
  suffices he : (2:ℝ)^2 ≤
      ((scale m P * (m * (retained P * (1/2)))) * (2 * Real.sqrt ((P+16)/m)))^2 by
    nlinarith
  rw [mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,retained,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),scale,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith

end
end PartitionCuts.Square.Hits.Cylinder
end

section
namespace PartitionCuts.Square.Hits.Cylinder

open Finset
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I]
variable {C : I → Pattern V} {p : Finset V → ℝ} {b : V → ℝ} {P : ℝ} {m : ℕ}

open scoped Classical in
def total (C : I → Pattern V) (p : Finset V → ℝ) : ℝ :=
  av fun S => if present C S then p S else 0

lemma total_eq (hs : Separate C) (p : Finset V → ℝ) :
    total C p = ∑ i, weigh p (C i).chi := by
  classical
  simp only [total,weigh,← av_sum]
  apply av_congr
  intro S
  by_cases he : present C S
  · rw [ite_eq_left he]
    obtain ⟨i,hi⟩ := he
    rw [sum_eq_single i]
    · simp [Pattern.chi,hi]
    · intro j _ hji
      have hn : ¬ (C j).fits S := fun hj => hji (hs hj hi Subset.rfl)
      simp [Pattern.chi,hn]
    · simp
  · have hn : ∀ i, ¬ (C i).fits S := fun i hi => he ⟨i,hi⟩
    simp [he,Pattern.chi,hn]

variable [DecidableEq V]

theorem uniform_weight (h : Control p b) (hs : Separate C) (hm : 1 ≤ m)
    (hp : 0 ≤ P) (hl : ∀ i, (C i).sites.card = m)
    (hc : ∀ i, (∑ v ∈ (C i).sites, (b v)^2) ≤ P/16) :
    total C p ≤ 2 * Real.sqrt ((P+16)/m) * av p := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨ha,hb⟩ := scale_bounds hm' hp
  have hr : 0 < retained P := by unfold retained; positivity
  have he (i : I) : retained P ^ 2 ≤ (1 - scale m P ^ 2)^(C i).sites.card := by
    rw [hl]
    exact retained_sq hm' hp
  have hw := width h hs ha.le hb (a := fun _ => retained P) he
  have hx : 0 < (m : ℝ) := by linarith
  have hq : 0 < scale m P * (m * (retained P * (1/2))) := by positivity
  apply le_of_mul_le_mul_left _ hq
  rw [total_eq hs,mul_assoc (scale m P) _ (∑ i, weigh p (C i).chi),mul_sum]
  apply le_trans _ (hw.trans _)
  · apply mul_le_mul_of_nonneg_left _ ha.le
    apply sum_le_sum
    intro i _
    have hm₁ : 1 ≤ ((C i).sites.card : ℝ) := by rwa [hl]
    have ht := half_at_scale h (C i) hm₁ hp (hc i)
    rw [hl] at ht ⊢
    have hp' : 0 ≤ weigh p (C i).chi :=
      av_nonneg fun S => mul_nonneg (h.nonneg S) ((C i).chi_nonneg S)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht hr.le) hx.le) hp'
  · rw [← mul_assoc _ _ (av p)]
    exact mul_le_mul_of_nonneg_right (scale_large hm' hp) (av_nonneg h.nonneg)

open scoped Classical in

theorem uniform_probability (h : Control p b) (hs : Separate C) (hm : 1 ≤ m)
    (hp : 0 ≤ P) (hl : ∀ i, (C i).sites.card = m)
    (hc : ∀ i, (∑ v ∈ (C i).sites, (b v)^2) ≤ P/16)
    (hn : ∑ S, p S = 1) :
    (∑ S, if present C S then p S else 0) ≤ 2 * Real.sqrt ((P+16)/m) := by
  have he := uniform_weight h hs hm hp hl hc
  simp only [total,av,hn,← mul_div_assoc,mul_one] at he
  exact (div_le_div_iff_of_pos_right (by positivity)).mp he

end
end PartitionCuts.Square.Hits.Cylinder
end

theorem Conjectures.ArxivProblems.SeparatedPatternProbability :
  (by
  classical
  exact ∀ (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] (D W : I → Finset V)
    (p : Finset V → ℝ) (b : V → ℝ) (P : ℝ) (m : ℕ),
    let fits := fun i (S : Finset V) => ∀ v ∈ D i, v ∈ S ↔ v ∈ W i
    (∀ S, 0 ≤ p S) → (∀ v, 0 ≤ b v) → (∀ v, b v ≤ 1/2) →
    (∀ v S, (1-2*b v)*p S ≤ p (symmDiff S {v})) →
    (∀ i j S T, fits i S → fits j T → S ⊆ T → i = j) →
    1 ≤ m → 0 ≤ P → (∀ i, (D i).card = m) →
    (∀ i, (∑ v ∈ D i, (b v)^2) ≤ P/16) → (∑ S, p S) = 1 →
    (∑ S, @ite ℝ (∃ i, fits i S) (Classical.propDecidable _) (p S) 0) ≤ 2 * Real.sqrt ((P+16)/m)) := by
  classical
  intro V I _ _ _ D W p b P m fits nn low high flip sep hm hp width cap one
  let C : I → PartitionCuts.Square.Hits.Cylinder.Pattern V := fun i => ⟨D i,W i⟩
  exact PartitionCuts.Square.Hits.Cylinder.uniform_probability (C:=C) (p:=p) (b:=b) (P:=P)
    ⟨nn,low,high,flip⟩ (fun {i j S T} => sep i j S T) hm hp width cap one
