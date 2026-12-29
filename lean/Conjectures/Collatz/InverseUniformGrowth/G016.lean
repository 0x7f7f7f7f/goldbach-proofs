import Conjectures.Collatz.InverseUniformGrowth.G002
import Conjectures.Collatz.InverseUniformGrowth.G096
section
 
noncomputable section
namespace MathFind.Bridge
open Real Ternary.Cover
open scoped Classical

theorem avg_eqOn (k : ℕ) {f g : Word → ℝ} (he : ∀ w, w.length=k → f w=g w) :
    avg k f = avg k g := by
  induction k generalizing f g with
  | zero => exact he [] rfl
  | succ k ih =>
    rw [avg,avg]
    congr 2
    · exact ih (fun w hw => he (false::w) (by simp [hw]))
    · exact ih (fun w hw => he (true::w) (by simp [hw]))

theorem avg_cat (a b : ℕ) (f : Word → ℝ) :
    avg (a+b) f = avg a (fun u => avg b (fun v => f (u++v))) := by
  induction a generalizing f with
  | zero => simp only [Nat.zero_add,avg,List.nil_append]
  | succ a ih =>
    rw [Nat.succ_add,avg,ih,ih]
    simp only [avg,List.cons_append]

def density (n r : ℕ) : ℝ := (39/37:ℝ)^r * (74/75:ℝ)^n

theorem density_pos (n r : ℕ) : 0 < density n r := by unfold density; positivity

theorem density_mean (n : ℕ) : avg n (fun w => density n (ones w)) = 1 := by
  induction n with
  | zero => simp [avg,density,ones]
  | succ n ih =>
    have h0 (w : Word) : density (n+1) (ones (false::w)) =
        (74/75:ℝ) * density n (ones w) := by
      simp only [density,ones,pow_succ]
      ring
    have h1 (w : Word) : density (n+1) (ones (true::w)) =
        (78/75:ℝ) * density n (ones w) := by
      simp only [density,ones,pow_succ]
      ring
    rw [avg]
    simp only [h0,h1,avg_mul,ih]
    norm_num

theorem density_high {n r : ℕ} (h : 13*n ≤ 50*r) :
    1 ≤ exp (-(1/40000:ℝ)*n) * density n r := by
  have hl : (4999/5000:ℝ) ≤ exp (-(1/40000:ℝ)) :=
    le_trans (by norm_num) (Real.add_one_le_exp _)
  have hp := (MathFind.UpperTail.likelihood h).trans
    (pow_le_pow_left₀ (by norm_num) hl n)
  rw [← Real.exp_nat_mul, mul_comm (n:ℝ)] at hp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hp (density_pos _ _).le)
  unfold density
  rw [mul_mul_mul_comm,← mul_pow,← mul_pow]
  norm_num

def bank (w : Word) : Plan → ℝ
  | [] => 1
  | (l,r) :: xs =>
    density (r-l) (ones (w.take r) - ones (w.take l)) * bank w xs

theorem bank_pos (w : Word) (xs : Plan) : 0 < bank w xs := by
  induction xs with
  | nil => exact zero_lt_one
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    exact mul_pos (density_pos _ _) ih

theorem bank_high {w : Word} {d H a N : ℕ} {xs : Plan} (h : Legal (bad d w) H a N xs) :
    1 ≤ exp (-(1/40000:ℝ)*covered xs) * bank w xs := by
  induction xs generalizing a with
  | nil => simp [bank,covered]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨_,_,_,⟨_,_,hh⟩,ht⟩ := h
    rw [covered,bank,Nat.cast_add,mul_add,exp_add,mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le (density_high hh) (ih ht)

theorem count_window {l r : ℕ} (u v w : Word) (hl : u.length=l)
    (hr : (u++v).length=r) :
    ones (((u++v)++w).take r) - ones (((u++v)++w).take l) = ones v := by
  rw [← hr,List.take_left,List.append_assoc,← hl,List.take_left,ones_append]
  omega


 
theorem bank_mean {ok : ℕ → ℕ → Prop} {H a N : ℕ} {xs : Plan}
    (h : Legal ok H a N xs) (u : Word) (hu : u.length=a) :
    avg (N-a) (fun w => bank (u++w) xs) = 1 := by
  induction xs generalizing a u with
  | nil => simpa only [bank] using avg_const (N-a) 1
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal,hlr,_,_,ht⟩ := h
    have hr := (legal_bounds ht).1.trans (legal_bounds ht).2.1
    rw [show N-a = (l-a)+((r-l)+(N-r)) by omega,avg_cat]
    have eq : avg (l-a) (fun g => avg (r-l+(N-r)) (fun w =>
        bank (u++(g++w)) ((l,r)::xs))) = avg (l-a) (fun _ => 1) := by
      apply avg_eqOn
      intro g hg
      rw [avg_cat]
      refine (avg_eqOn (r-l) (g := fun v => density (r-l) (ones v)) ?_).trans (density_mean _)
      intro v hv
      have h1 : (u++g).length=l := by rw [List.length_append]; omega
      have h2 : ((u++g)++v).length=r := by rw [List.length_append]; omega
      have he (w : Word) : bank (u++(g++(v++w))) ((l,r)::xs) =
          density (r-l) (ones v) * bank (((u++g)++v)++w) xs := by
        rw [← List.append_assoc u g,← List.append_assoc (u++g),bank,
          count_window (u++g) v w h1 h2]
      simp_rw [he]
      rw [avg_mul,ih ht _ h2,mul_one]
    exact eq.trans (avg_const (l-a) 1)

 
theorem probability_verified (d H N : ℕ) (ε : ℝ) :
    ListProbability d H N ε (1/40000) := by
  intro xs
  by_cases hn : ∃ w, allowed d H N ε xs w
  · obtain ⟨v,hv,_⟩ := hn
    have hm : avg N (fun w => bank w xs) = 1 := by
      simpa only [Nat.sub_zero,List.nil_append] using bank_mean hv [] rfl
    have h (w : Word) : mark (allowed d H N ε xs w) ≤
        exp (-(1/40000:ℝ)*covered xs) * bank w xs := by
      by_cases hp : allowed d H N ε xs w
      · rw [show mark (allowed d H N ε xs w) = 1 by simp [mark,hp]]
        exact bank_high hp.1
      · rw [show mark (allowed d H N ε xs w) = 0 by simp [mark,hp]]
        exact mul_nonneg (exp_pos _).le (bank_pos _ _).le
    exact (avg_mono N h).trans_eq (by rw [avg_mul,hm,mul_one])
  · have hz (w : Word) : mark (allowed d H N ε xs w) = 0 := by
      have hh : ¬allowed d H N ε xs w := fun h => hn ⟨w,h⟩
      simp [mark,hh]
    simp_rw [hz]
    rw [avg_const]
    positivity

end MathFind.Bridge
end
end

section
 

noncomputable section
namespace MathFind.Bridge

open Real Ternary.Cover ApplegateLagarias

def c₀ : ℝ := 1/40000
theorem c₀_pos : 0 < c₀ := by norm_num [c₀]




 
structure Inputs (d : ℕ) where
  ε : ℝ
  σ : ℝ
  F : ℝ
  C : ℝ
  A : ℝ
  H₀ : ℕ
  K : ℕ → ℝ
  small : 4*ε ≤ c₀/4
  sigma_pos : 0 < σ
  clock_pos : 0 < C
  tilt_pos : 0 < A
  cost_pos : ∀ n, 0 < K n
  signed : ∀ (δ : ℝ), 0 < δ → ∀ (L : ℕ), 0 < L →
    ∀ H : ℕ → ℕ, H 0 = H₀ → StrictMono H →
      ∃ U : ℕ × ℕ → ℝ, Summable U ∧
        ∀ j h : ℕ, ∀ x : ℤ, x ≡ 1 [ZMOD 3] →
          Residual d j h x H L ε δ σ F C (U (j,h))
  weighted : ∀ a b : ℕ, H₀ ≤ a → a < b →
    ∀ j h : ℕ, ∀ x : ℤ, x ≡ 1 [ZMOD 3] →
    ∀ xs : Plan, (∃ w, allowed d b ((h+1)*d) ε xs w) →
      avg ((h+1)*d) (separatedCost d (j+1) h x a b ε A xs) ≤
        2*exp (-c₀*covered xs)*K a^(xs.length+1)

variable {d : ℕ}

theorem stopped_of_analytic (hd : 0 < d) (I : Inputs d) : StoppedSeries d := by
  let δ := c₀/8/I.A
  have ha := I.tilt_pos
  have hc := c₀_pos
  have hδ : 0 < δ := by unfold δ; positivity
  have had : I.A * δ ≤ c₀/8 := by
    unfold δ
    rw [mul_div_cancel₀ _ ha.ne']
  obtain ⟨L,hl,hL⟩ := choose_length hδ I.sigma_pos hc I.F
  obtain ⟨H,h0,hh,hr⟩ := thresholds hc I.K I.H₀
  obtain ⟨U,hu,hb⟩ := I.signed δ hδ L hl H h0 hh
  refine stopped_of_inputs (K := fun i => I.K (H i)) hd hc I.small hδ hl hL
    I.sigma_pos I.clock_pos had (fun i => I.cost_pos (H i)) hh hr
    (fun h => probability_verified d (H 0) ((h+1)*d) I.ε) hu hb ?_
  intro j h x hx
  apply fixed_to_gap ha.le
  intro i _ xs hw
  have hn : I.H₀ ≤ H i := h0 ▸ hh.monotone (Nat.zero_le i)
  exact I.weighted _ _ hn (hh (Nat.lt_succ_self i)) j h x hx xs hw

theorem counts_of_analytic (hd : 0 < d) (I : Inputs d) :
    ∃ c C : ℝ, 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
       c*(4/3:ℝ)^k ≤ (countStar k x : ℝ) ∧
       (countStar k x : ℝ) ≤ C*(4/3:ℝ)^k :=
  counts_of_stopped hd (stopped_of_analytic hd I)

theorem conjecture_prime_of_analytic (hd : 0 < d) (I : Inputs d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      c*(4/3:ℝ)^k ≤ ((sInf (totals k) : ℕ) : ℝ) ∧
      sInf (totals k) < sSup (totals k) ∧
      ((sSup (totals k) : ℕ) : ℝ) ≤ C*(4/3:ℝ)^k :=
  conjecture_prime_of_stopped hd (stopped_of_analytic hd I)

end MathFind.Bridge
end
end

section
 
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover
open scoped Classical

def probe (j : ℕ) (x : ℤ) (w : Word) : ℝ :=
  if j ≤ ones w ∧ hit j x w then (3:ℝ)^j else 0

theorem probe_nonneg (j : ℕ) (x : ℤ) (w : Word) : 0 ≤ probe j x w := by
  unfold probe
  split <;> positivity


 
theorem residual_target (j : ℕ) (x : ℤ) (u : Word) :
    ∃ y : ℤ, ∀ v : Word, hit j x (u++v) →
      hit (min j (ones u)) x u ∧ hit (j-ones u) y v := by
  induction u generalizing j x with
  | nil => exact ⟨x,fun v h => by simpa [ones] using h⟩
  | cons a u ih =>
    cases a with
    | false =>
      obtain ⟨y,hy⟩ := ih j (2*x)
      refine ⟨y,fun v h => ?_⟩
      rw [List.cons_append,hit_false] at h
      rw [hit_false]
      exact hy v h
    | true =>
      cases j with
      | zero => exact ⟨0,fun _ _ => by simp⟩
      | succ j =>
        obtain ⟨y,hy⟩ := ih j ((2*x-1)/3)
        refine ⟨y,fun v h => ?_⟩
        rw [List.cons_append,hit_true] at h
        obtain ⟨hl,hr⟩ := hy v h.2
        rw [ones,show min (j+1) (ones u+1) = min j (ones u)+1 by omega,
          hit_true,show j+1-(ones u+1) = j-ones u by omega]
        exact ⟨⟨h.1,hl⟩,hr⟩

theorem peel (j : ℕ) (x : ℤ) (u : Word) :
    ∃ y : ℤ, ∀ v : Word, probe j x (u++v) ≤
      probe (min j (ones u)) x u * probe (j-ones u) y v := by
  obtain ⟨y,hy⟩ := residual_target j x u
  refine ⟨y,fun v => ?_⟩
  by_cases hh : j ≤ ones (u++v) ∧ hit j x (u++v)
  · have hl := hh.1
    rw [ones_append] at hl
    obtain ⟨h1,h2⟩ := hy v hh.2
    simp only [probe,ite_eq_left hh,ite_eq_left (And.intro (min_le_right j (ones u)) h1),
      ite_eq_left (And.intro (show j-ones u ≤ ones v by omega) h2)]
    rw [← pow_add,show min j (ones u)+(j-ones u)=j by omega]
  · rw [show probe j x (u++v) = 0 by simp [probe,hh]]
    exact mul_nonneg (probe_nonneg _ _ _) (probe_nonneg _ _ _)

theorem avg_mono_on (n : ℕ) {f g : Word → ℝ}
    (h : ∀ w : Word, w.length=n → f w ≤ g w) : avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih (fun w hw => h (false::w) (by simp [hw]))) (by norm_num))
      (mul_le_mul_of_nonneg_left (ih (fun w hw => h (true::w) (by simp [hw]))) (by norm_num))

def SectionBound (a b : ℕ) (F : Word → ℝ) (K : ℝ) : Prop :=
  ∀ u : Word, u.length=a → ∃ f : Word → ℝ, (∀ v, 0 ≤ f v) ∧
    (∀ v : Word, v.length=b-a → ∀ t, F ((u++v)++t) ≤ f v) ∧
    ∀ j x, avg (b-a) (fun v => f v * probe (min j (ones v)) x v) ≤ K

def Through (a N : ℕ) (F : Word → ℝ) (K : ℝ) : Prop :=
  ∀ u : Word, u.length=a → ∀ j x,
    avg (N-a) (fun v => F (u++v) * probe j x v) ≤ K

theorem through_end (N : ℕ) : Through N N (fun _ => 1) 1 := by
  intro u _ j x
  rw [Nat.sub_self,avg,one_mul]
  cases j <;> simp [probe,ones]

theorem prepend {a b N : ℕ} {F G J : Word → ℝ} {K L : ℝ}
    (hab : a ≤ b) (hbn : b ≤ N) (hl : 0 ≤ L)
    (hf : SectionBound a b F K) (hg : Through b N G L) (hn : ∀ w, 0 ≤ G w)
    (hj : ∀ w, J w ≤ F w * G w) : Through a N J (K*L) := by
  intro u hu j x
  obtain ⟨f,hp,hd,hb⟩ := hf u hu
  rw [show N-a = (b-a)+(N-b) by omega,avg_cat]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb j x) hl)
  rw [mul_comm _ L,← avg_mul]
  apply avg_mono_on
  intro v hv
  have he : (u++v).length=b := by rw [List.length_append]; omega
  obtain ⟨y,hy⟩ := peel j x v
  rw [mul_comm L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg (u++v) he (j-ones v) y)
    (mul_nonneg (hp v) (probe_nonneg _ _ _)))
  rw [← avg_mul]
  apply avg_mono
  intro t
  rw [← List.append_assoc]
  have hJ := (hj ((u++v)++t)).trans (mul_le_mul_of_nonneg_right (hd v hv t) (hn _))
  refine (mul_le_mul hJ (hy t) (probe_nonneg _ _ _) (mul_nonneg (hp _) (hn _))).trans_eq ?_
  ring

theorem flag_pay (d j h : ℕ) (x : ℤ) (w : Word) :
    |flag d j h x w| ≤ probe (j+1) x w + probe j x w := by
  by_cases hh : ones (w.take (h*d)) ≤ j
  · unfold flag
    rw [ite_eq_left hh]
    by_cases hr : j < ones w
    · have he : score j x w = probe (j+1) x w - probe j x w := by
        simp [score,probe,hr,hr.le,show j+1 ≤ ones w from hr]
      rw [he]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (probe_nonneg _ _ _),abs_of_nonneg (probe_nonneg _ _ _)])
    · simp only [score,ite_eq_right hr,abs_zero]
      exact add_nonneg (probe_nonneg _ _ _) (probe_nonneg _ _ _)
  · rw [flag,ite_eq_right hh,abs_zero]
    exact add_nonneg (probe_nonneg _ _ _) (probe_nonneg _ _ _)

theorem through_flag {N : ℕ} {F : Word → ℝ} {K : ℝ} (hn : ∀ w, 0 ≤ F w)
    (hf : Through 0 N F K) (d j h : ℕ) (x : ℤ) :
    avg N (fun w => F w * |flag d j h x w|) ≤ 2*K := by
  have hl (l : ℕ) : avg N (fun w => F w * probe l x w) ≤ K := by
    simpa using hf [] rfl l x
  have he (w : Word) : F w * |flag d j h x w| ≤
      F w * probe (j+1) x w + F w * probe j x w := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (flag_pay _ _ _ _ _) (hn _)
  refine (avg_mono N he).trans ?_
  rw [avg_add,two_mul]
  exact add_le_add (hl _) (hl _)

end MathFind.Bridge
end
end

section
 
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover ApplegateLagarias
open scoped Classical

def gapWeight (d H a b : ℕ) (ε A : ℝ) (w : Word) :=
  exp (-A * (S (bad d w) ε H a b : ℝ))

def paidLayout (d H J a N : ℕ) (ε A : ℝ) (xs : Plan) (w : Word) :=
  mark (Legal (bad d w) J a N xs) *
    exp (-A * (((gaps a N xs).map fun g => S (bad d w) ε H g.1 g.2).sum : ℕ))

theorem paid_nonneg (d H J a N : ℕ) (ε A : ℝ) (xs : Plan) (w : Word) :
    0 ≤ paidLayout d H J a N ε A xs w :=
  mul_nonneg (mark_nonneg _) (exp_pos _).le

theorem layout_step (d H J a N l r : ℕ) (ε A : ℝ) (xs : Plan) (w : Word) :
    paidLayout d H J a N ε A ((l,r)::xs) w ≤
      gapWeight d H a l ε A w *
        (mark (bad d w l r)*paidLayout d H J r N ε A xs w) := by
  by_cases he : Legal (bad d w) J a N ((l,r)::xs)
  · have hb := he.2.2.2.1
    have ht := he.2.2.2.2
    unfold paidLayout gapWeight
    simp only [mark,he,hb,ht,ite_true,one_mul,gaps,List.map_cons,List.sum_cons,
      Nat.cast_add,mul_add,exp_add]
    exact le_rfl
  · rw [show paidLayout d H J a N ε A ((l,r)::xs) w = 0 by simp [paidLayout,mark,he]]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (mark_nonneg _) (paid_nonneg _ _ _ _ _ _ _ _ _))

def GapSections (d H : ℕ) (ε A K : ℝ) : Prop :=
  ∀ a b, a ≤ b → d ∣ a → d ∣ b → SectionBound a b (gapWeight d H a b ε A) K

def HighSections (d J : ℕ) : Prop :=
  ∀ a b, a < b → d ∣ a → d ∣ b → J ≤ b-a →
    SectionBound a b (fun w => mark (bad d w a b)) (exp (-c₀*(b-a:ℕ)))

theorem through_layout {d H J a N : ℕ} {K ε A : ℝ} {xs : Plan} {v : Word}
    (hk : 0 < K) (hg : GapSections d H ε A K) (hb : HighSections d J)
    (ha : d ∣ a) (hN : d ∣ N) (hw : Legal (bad d v) J a N xs) :
    Through a N (paidLayout d H J a N ε A xs) (exp (-c₀*covered xs)*K^(xs.length+1)) := by
  induction xs generalizing a with
  | nil =>
    have ht : a ≤ N := hw
    have hprice : exp (-c₀*(covered []:ℝ))*K^(([] : Plan).length+1) = K*1 := by
      simp [covered]
    rw [hprice]
    apply prepend ht le_rfl zero_le_one (hg a N ht ha hN) (through_end N)
      (fun _ => zero_le_one)
    intro w
    simp [paidLayout,mark,Legal,ht,gaps,gapWeight]
  | cons y xs ih =>
    obtain ⟨l,r⟩ := y
    obtain ⟨hal,hlr,hlen,⟨hl,hr,_⟩,ht⟩ := hw
    have hrn := (legal_bounds ht).1.trans (legal_bounds ht).2.1
    have htail := ih hr ht
    have hseg := prepend hlr.le hrn (by positivity) (hb l r hlr hl hr hlen) htail
      (fun w => paid_nonneg _ _ _ _ _ _ _ _ w)
      (J := fun w => mark (bad d w l r)*paidLayout d H J r N ε A xs w) (fun _ => le_rfl)
    have hstep := prepend hal (hlr.le.trans hrn) (by positivity)
      (hg a l hal ha hl) hseg (fun w => mul_nonneg (mark_nonneg _) (paid_nonneg _ _ _ _ _ _ _ _ w))
      (layout_step d H J a N l r ε A xs)
    have he : exp (-c₀*(covered ((l,r)::xs):ℝ))*K^(((l,r)::xs).length+1) =
        K*(exp (-c₀*(r-l:ℕ))*(exp (-c₀*covered xs)*K^(xs.length+1))) := by
      rw [covered,Nat.cast_add,mul_add,exp_add,List.length_cons,pow_succ K (xs.length+1)]
      ring
    rw [he]
    exact hstep

theorem separated_of_sections {d H J j h : ℕ} {x : ℤ} {K ε A : ℝ} {xs : Plan}
    (hk : 0 < K) (hg : GapSections d H ε A K) (hb : HighSections d J)
    (hw : ∃ w, allowed d J ((h+1)*d) ε xs w) :
    avg ((h+1)*d) (separatedCost d j h x H J ε A xs) ≤
        2*exp (-c₀*covered xs)*K^(xs.length+1) := by
  obtain ⟨v,hv,_⟩ := hw
  have hp := through_layout hk hg hb (dvd_zero d) (dvd_mul_left d (h+1)) hv
  rw [mul_assoc]
  refine le_trans ?_ (through_flag (paid_nonneg _ _ _ _ _ _ _ _) hp d j h x)
  apply avg_mono
  intro w
  unfold separatedCost paidLayout gapMass
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  by_cases ht : allowed d J ((h+1)*d) ε xs w
  · simp [mark,ht,ht.1]
  · rw [show mark (allowed d J ((h+1)*d) ε xs w) = 0 by simp [mark,ht]]
    exact mark_nonneg _


 
structure SegmentInputs (d : ℕ) where
  ε : ℝ
  σ : ℝ
  F : ℝ
  C : ℝ
  A : ℝ
  H₀ : ℕ
  K : ℕ → ℝ
  small : 4*ε ≤ c₀/4
  sigma_pos : 0 < σ
  clock_pos : 0 < C
  tilt_pos : 0 < A
  cost_pos : ∀ n, 0 < K n
  signed : ∀ (δ : ℝ), 0 < δ → ∀ (L : ℕ), 0 < L →
    ∀ H : ℕ → ℕ, H 0 = H₀ → StrictMono H →
      ∃ U : ℕ × ℕ → ℝ, Summable U ∧
        ∀ j h : ℕ, ∀ x : ℤ, x ≡ 1 [ZMOD 3] →
          Residual d j h x H L ε δ σ F C (U (j,h))
  high : ∀ J, H₀ ≤ J → HighSections d J
  gap : ∀ H, H₀ ≤ H → GapSections d H ε A (K H)

def analytic {d : ℕ} (I : SegmentInputs d) : Inputs d where
  ε := I.ε
  σ := I.σ
  F := I.F
  C := I.C
  A := I.A
  H₀ := I.H₀
  K := I.K
  small := I.small
  sigma_pos := I.sigma_pos
  clock_pos := I.clock_pos
  tilt_pos := I.tilt_pos
  cost_pos := I.cost_pos
  signed := I.signed
  weighted := fun a b ha hab _ _ _ _ _ hw =>
    separated_of_sections (I.cost_pos a) (I.gap a ha) (I.high b (ha.trans hab.le)) hw

theorem counts_of_segments {d : ℕ} (hd : 0 < d) (I : SegmentInputs d) :
    ∃ c C : ℝ, 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
       c*(4/3:ℝ)^k ≤ (countStar k x : ℝ) ∧
       (countStar k x : ℝ) ≤ C*(4/3:ℝ)^k :=
  counts_of_analytic hd (analytic I)

theorem conjecture_prime_of_segments {d : ℕ} (hd : 0 < d) (I : SegmentInputs d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      c*(4/3:ℝ)^k ≤ ((sInf (totals k) : ℕ) : ℝ) ∧
      sInf (totals k) < sSup (totals k) ∧
      ((sSup (totals k) : ℕ) : ℝ) ≤ C*(4/3:ℝ)^k :=
  conjecture_prime_of_analytic hd (analytic I)

end MathFind.Bridge
end
end
