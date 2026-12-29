import Conjectures.Collatz.InverseUniformGrowth.G003
section
 
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover
open scoped Classical

theorem avg_mono (k : ℕ) {f g : Word → ℝ} (h : ∀ w, f w ≤ g w) :
    avg k f ≤ avg k g := by
  induction k generalizing f g with
  | zero => exact h []
  | succ k ih =>
    rw [avg,avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun w => h (false::w))) (by norm_num))
      (mul_le_mul_of_nonneg_left (ih (fun w => h (true::w))) (by norm_num))

theorem avg_add (k : ℕ) (f g : Word → ℝ) :
    avg k (fun w => f w+g w) = avg k f+avg k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [avg,ih,ih,avg,avg]; ring

theorem avg_sum {ι : Type} (k : ℕ) (s : Finset ι) (f : ι → Word → ℝ) :
    avg k (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [avg_add,ih]

theorem avg_abs (k : ℕ) (f : Word → ℝ) :
    |avg k f| ≤ avg k (fun w => |f w|) := by
  apply abs_le.mpr
  refine ⟨?_,avg_mono k (fun w => le_abs_self _)⟩
  have hv := avg_mono k (f := fun w => (0:ℝ)) (g := fun w => |f w| + f w)
    (fun w => by linarith [neg_le_abs (f w)])
  rw [avg_const,avg_add] at hv
  linarith only [hv]

theorem catalog_avg (k m n a : ℕ) (f : Plan → Word → ℝ) :
    avg k (fun w => catalog m n a (fun xs => f xs w)) =
    catalog m n a (fun xs => avg k (f xs)) := by
  induction n generalizing a f with
  | zero => rfl
  | succ n ih =>
    simp only [catalog]
    rw [avg_add,avg_sum k _ (fun g w => ∑ b ∈ range (m+1),
      catalog m n (a+g+b) (fun xs => f ((a+g,a+g+b)::xs) w))]
    congr 1
    apply sum_congr rfl
    intro g _
    rw [avg_sum k _ (fun b w => catalog m n (a+g+b)
      (fun xs => f ((a+g,a+g+b)::xs) w))]
    exact sum_congr rfl (fun b _ => ih _ (fun xs => f ((a+g,a+g+b)::xs)))

theorem avg_cover {N H : ℕ} {ok : Word → ℕ → ℕ → Prop}
    (F : Word → ℝ) (f : Plan → Word → ℝ) (hf : ∀ xs w, 0 ≤ f xs w)
    (wit : ∀ w, F w ≠ 0 → ∃ xs, Legal (ok w) H 0 N xs ∧ F w ≤ f xs w)
    {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ xs, avg N (f xs) ≤ C * exp (-4 * price logSegment logGap 0 xs)) :
    avg N F ≤ 2*C := by
  have hu (w : Word) : F w ≤ catalog N N 0 (fun xs => f xs w) := by
    by_cases hz : F w = 0
    · rw [hz]
      exact catalog_nonneg _ _ _ (fun xs => hf xs w)
    obtain ⟨xs,hx,hf'⟩ := wit w hz
    have h1 : Legal (ok w) 1 0 N xs := by
      have hL (a b : ℕ) (ys : Plan) (hy : Legal (ok w) H a b ys) :
          Legal (ok w) 1 a b ys := by
        induction ys generalizing a with
        | nil => exact hy
        | cons y ys ih =>
          obtain ⟨l,r⟩ := y
          obtain ⟨hal,hlr,_,hb,ht⟩ := hy
          exact ⟨hal,hlr,by omega,hb,ih _ ht⟩
      exact hL _ _ _ hx
    have hl := length_charge h1
    have hcov := (legal_bounds hx).2.2
    exact hf'.trans (catalog_one (fun xs => hf xs w) hx (by omega))
  have hv := avg_mono N hu
  rw [catalog_avg] at hv
  exact hv.trans (catalog_bound N N 0 hc bound)

def bad (d : ℕ) (w : Word) : ℕ → ℕ → Prop :=
  high d (fun i => ones (w.take i))

def allowed (d H N : ℕ) (ε : ℝ) (xs : Plan) (w : Word) : Prop :=
  Allowed (bad d w) logSegment logGap ε H 0 N xs

def cover (d H N : ℕ) (ε : ℝ) (w : Word) : ℝ :=
  S (bad d w) ε H 0 N

def mark (p : Prop) : ℝ := if p then 1 else 0

theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> norm_num

 
theorem pay_plan {d H N : ℕ} {ε c u K : ℝ} (hc : 0 < c) (he : 4*ε ≤ c/4)
    (hK : 0 ≤ K) (f : Plan → Word → ℝ)
    (hb : ∀ xs, avg N (f xs) ≤ K * exp (-(3*c/4) * covered xs))
    (hs : ∀ xs w, f xs w ≠ 0 → allowed d H N ε xs w ∧ u ≤ covered xs) (xs : Plan) :
    avg N (f xs) ≤ K * exp (-(c/2) * u) * exp (-4 * price logSegment logGap 0 xs) := by
  by_cases hz : ∀ w, f xs w = 0
  · rw [show f xs = (fun _ => 0) from funext hz,avg_const]
    positivity
  obtain ⟨w,hw⟩ := not_forall.mp hz
  obtain ⟨⟨_,hp⟩,hu⟩ := hs xs w hw
  have hcost := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (covered xs))
  refine (hb xs).trans ?_
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hK
  apply exp_le_exp.mpr
  linarith only [hp,hcost,mul_le_mul_of_nonneg_left hu hc.le]

 
def ListProbability (d H N : ℕ) (ε c : ℝ) : Prop :=
  ∀ xs, avg N (fun w => mark (allowed d H N ε xs w)) ≤ exp (-c * covered xs)

 
theorem cover_tail {d H N : ℕ} {ε c : ℝ} (hc : 0 < c) (he : 4*ε ≤ c/4)
    (hp : ListProbability d H N ε c) (u : ℝ) :
    avg N (fun w => mark (u ≤ cover d H N ε w)) ≤ 2 * exp (-(c/2)*u) := by
  let f : Plan → Word → ℝ := fun xs w =>
    mark (allowed d H N ε xs w ∧ u ≤ covered xs)
  have hn : ∀ xs w, 0 ≤ f xs w := fun _ _ => mark_nonneg _
  have hw (w : Word) (hz : mark (u ≤ cover d H N ε w) ≠ 0) :
      ∃ xs, Legal (bad d w) H 0 N xs ∧ mark (u ≤ cover d H N ε w) ≤ f xs w := by
    obtain ⟨xs,hx,heq⟩ := best_attained (bad d w) logSegment logGap ε H (Nat.zero_le N)
    have hv : u ≤ cover d H N ε w := by
      by_contra h
      simp [mark,h] at hz
    have hu : u ≤ (covered xs : ℝ) := by rw [heq]; exact hv
    have ha : allowed d H N ε xs w := hx
    exact ⟨xs,hx.1,by simp [f,mark,ha,hv,hu]⟩
  have hb (xs : Plan) : avg N (f xs) ≤ 1 * exp (-(3*c/4) * covered xs) := by
    refine le_trans ?_ ((hp xs).trans ?_)
    · apply avg_mono
      intro w
      simp only [f,mark]
      by_cases ha : allowed d H N ε xs w
      · simp only [ha,true_and,ite_true]
        split <;> norm_num
      · simp [ha]
    · rw [one_mul]
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hs (xs : Plan) (w : Word) (hz : f xs w ≠ 0) :
      allowed d H N ε xs w ∧ u ≤ covered xs := by
    by_contra h
    simp [f,mark,h] at hz
  have ha := avg_cover _ f hn hw (mul_nonneg zero_le_one (exp_pos _).le)
    (pay_plan hc he zero_le_one f hb hs)
  simpa only [one_mul] using ha

end MathFind.Bridge
end
end

section
 
noncomputable section
namespace MathFind.Bridge
open Finset Filter Real Ternary.Cover

def sizeLog (d j h : ℕ) : ℝ :=
  log (2 + ((j+2:ℕ):ℝ) + (((h+1)*d:ℕ):ℝ))

def decay (d : ℕ) (c : ℝ) (p : ℕ × ℕ) :=
  exp (-c * (sizeLog d p.1 p.2)^2)

theorem product_tokens : Summable (fun p : ℕ × ℕ => token p.1 * token p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (token_pos p.1).le (token_pos p.2).le)]
  constructor
  · exact fun i => token_summable.mul_left (token i)
  · simp only [tsum_mul_left]
    exact token_summable.mul_right _

theorem decay_le {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) (j h : ℕ) :
    decay d c (j,h) ≤ exp (16/c) * (token j * token h) := by
  have hhd : (h:ℝ)+1 ≤ (((h+1)*d:ℕ):ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (h+1) hd
  have h1 : logGap j ≤ sizeLog d j h := by
    apply log_le_log (by positivity)
    push_cast
    push_cast at hhd
    linarith
  have h2 : logGap h ≤ sizeLog d j h := by
    apply log_le_log (by positivity)
    push_cast
    push_cast at hhd
    linarith
  unfold decay token
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  have hq : 8 * sizeLog d j h - c * (sizeLog d j h)^2 ≤ 16/c := by
    rw [le_div_iff₀ hc]
    nlinarith only [sq_nonneg (c*sizeLog d j h - 4)]
  dsimp only
  linarith only [h1,h2,hq]

theorem decay_summable {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    Summable (decay d c) :=
  Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
    (fun p => decay_le hd hc p.1 p.2)
    (product_tokens.mul_left (exp (16/c)))

 
theorem series_of_two_bounds {d : ℕ} (hd : 0 < d) {U : ℕ × ℕ → ℝ} (hu : Summable U)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (K B : ℝ)
    (h : ∀ j i : ℕ, ∀ x : ℤ, x ≡ 1 [ZMOD 3] →
      |endpoint d (j+1) i x| ≤ U (j,i) + K*decay d c (j,i) + B*decay d r (j,i)) :
    StoppedSeries d :=
  ⟨_, (hu.add ((decay_summable hd hc).mul_left K)).add
    ((decay_summable hd hr).mul_left B), h⟩

def geoCost : ℝ := 2*(1-exp (-1/2))⁻¹

theorem bins_decay (s : Finset ℕ) {C y : ℝ} (hc : 0 < C)
    (hs : ∀ m ∈ s, y ≤ C*m) :
    (∑ m ∈ s, 2*exp (-(m:ℝ))) ≤ geoCost * exp (-(1/(2*C))*y) := by
  have hsum := (hasSum_geometric_of_lt_one (exp_pos (-1/2)).le
    (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)/2 < 0))).mul_left (2:ℝ)
  have hn (m : ℕ) (_ : m ∉ s) : 0 ≤ 2*exp (-1/2)^m := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((hsum.summable.sum_le_tsum s hn).trans_eq hsum.tsum_eq) (exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro m hm
  rw [mul_assoc,← exp_nat_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have hh : y / (2*C) ≤ (m:ℝ)/2 :=
    (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by linarith only [hs m hm])
  rw [neg_mul,one_div,← div_eq_inv_mul]
  linarith only [hh]

end MathFind.Bridge
end
end
