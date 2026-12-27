import Conjectures.SampleCompression.QuadraticBound.CoordinateWalk
import Conjectures.SampleCompression.QuadraticBound.UniformDriving

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.RateMachine

open Finset Potential Driving UniformDriving SharedSegment CoordinateWalk LocalRates
open FinalCost (rates)
open PublicTree (elapsed elapsed_le Visits)
open WalkHistory (land)
open SurvivorSet (Grid advance read_rate)
open scoped Classical

variable {N m d k : ℕ} {σ : ℝ}

theorem law_eq (hn : 0 < N) (α : Law (Fin N)) (hun : ∀ i, α.prob i = (N:ℝ)⁻¹) (m : ℕ) :
    WalkHistory.law α m = UniformDriving.law hn m := by
  apply (Law.mk.injEq ..).mpr
  funext w
  simp only [WalkHistory.step,hun,prod_const,card_univ,Fintype.card_fin,
    Word,Fintype.card_fun,Coin,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv]
  rw [← inv_pow,mul_inv]

def uniform (hn : 0 < N) : Law (Fin N) where
  prob _ := (N:ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [hn.ne']

theorem uniform_law (hn : 0 < N) (m : ℕ) :
    WalkHistory.law (uniform hn) m = UniformDriving.law hn m :=
  law_eq hn _ (fun _ => rfl) _

def tail (w : Word N (m+1)) : Word N m := fun i => w i.succ

theorem draw_tail (hn : 0 < N) (w : Word N (m+1)) (j : ℕ) :
    draw hn (j+1) w = draw hn j (tail w) := by
  by_cases h : j < m
  · rw [draw, dite_eq_left (Nat.succ_lt_succ h), draw, dite_eq_left h]
    rfl
  · simp [draw,h]

theorem run_tail {S : Type} (hn : 0 < N) (f : S → Coin N → S) (x : S)
    (w : Word N (m+1)) (j : ℕ) :
    run hn f x w (j+1) = run hn f (f x (w 0)) (tail w) j := by
  induction j with
  | zero =>
    rw [run,run,run,draw,dite_eq_left (Nat.zero_lt_succ _)]
    rfl
  | succ j ih =>
    rw [run,ih,draw_tail,run]

abbrev Rates := SurvivorSet.Vector

def step (hd : 2 ≤ d) (base : Fin N → ℝ) (r : Rates d N σ) (z : Coin N) :
    Rates d N σ :=
  if base z.1 / 20 < |r.val z.1 - base z.1| then r
  else ⟨advance d r.val z.1 z.2,r.property.step (by exact_mod_cast hd) _ _⟩

def rateCode (hd : 2 ≤ d) : Rates d N σ ↪ (Fin N → Fin (d^64)) where
  toFun r := SurvivorSet.vectorCode hd (r,fun _ => 0)
  inj' _ _ e := (Prod.mk.inj ((SurvivorSet.vectorCode hd).injective e)).1

abbrev finite (hd : 2 ≤ d) : Fintype (Rates d N σ) :=
  Fintype.ofInjective (rateCode hd) (rateCode hd).injective

section Compare

variable {I J : Type} {H : I → Type} [∀ c, Fintype (H c)] [Fintype J] [DecidableEq J]
  {g : I → SegmentBudget.Base N} {B : ℝ} {s : States N H}

theorem one (hd : 2 ≤ d) (c : I) (F : Frames g J B s) (hf : Rule d (F c))
    (x : Rates d N σ) (hx : x.val = rates (s c).μ) (z : Coin N) :
    (step hd (g c).a x z).val = rates (SharedSegment.next F z.1 z.2 c).μ := by
  have he := hx.trans (read_rate (F c).mask)
  obtain ⟨i,b⟩ := z
  have hp : rates ((F c).move i).next.μ =
      Function.update (F c).r i ((F c).r i + (F c).w i) :=
    read_rate ((F c).step i).new_mask.1
  have hm : rates ((F c).move i).flip.next.μ =
      Function.update (F c).r i ((F c).r i - (F c).w i) :=
    read_rate ((F c).step i).new_mask.2
  cases b
  · change (step hd _ x (i,false)).val = rates ((F c).move i).flip.next.μ
    rw [hm,hf i]
    by_cases h : frozen (g c) (F c).r i
    · rw [ite_eq_left h]
      unfold frozen at h
      simp [step, he, h]
    · rw [ite_eq_right h]
      unfold frozen at h
      simp [step, he, h, advance]
  · change (step hd _ x (i,true)).val = rates ((F c).move i).next.μ
    rw [hp,hf i]
    by_cases h : frozen (g c) (F c).r i
    · rw [ite_eq_left h]
      unfold frozen at h
      simp [step, he, h]
    · rw [ite_eq_right h]
      unfold frozen at h
      simp [step, he, h, advance]

theorem at_stop (hd : 2 ≤ d) (hn : 0 < N) (c : I)
    (T : Walk g J H B m s) (hf : follows d c T)
    (x : Rates d N σ) (hx : x.val = rates (s c).μ) (w : Word N m) :
    (run hn (step hd (g c).a) x w (elapsed T w)).val = rates (land T w c).μ := by
  induction T generalizing x with
  | stop => exact hx
  | node F a b up down =>
    obtain ⟨rule,hu,hdn⟩ := hf
    have he := one hd c F rule x hx (w 0)
    rw [elapsed,land,run_tail]
    split
    · rename_i pos
      rw [pos] at he
      exact up _ (hu _) _ he (tail w)
    · rename_i neg
      rw [Bool.eq_false_iff.mpr neg] at he
      exact down _ (hdn _) _ he (tail w)

theorem landed_product (c : I) (T : Walk g J H B m s)
    (init : FinalCost.ProductLaw (s c).μ) (w : Word N m) :
    FinalCost.ProductLaw (land T w c).μ := by
  induction T with
  | stop => exact init
  | node F a b up down =>
    rw [land]
    split
    · exact up _ (FinalCost.product_next (F c) _).1 _
    · exact down _ (FinalCost.product_next (F c) _).2 _

def interrupt : {m : ℕ} → {s : States N H} →
    Walk g J H B m s → ℕ → Walk g J H B m s
  | _, _, .stop, _ => .stop
  | _, _, .node _ _ _, 0 => .stop
  | _, _, .node F a b, j+1 =>
    .node F (fun i => interrupt (a i) j) (fun i => interrupt (b i) j)

theorem interrupt_follows {D : ℝ} (c : I) (T : Walk g J H B m s)
    (hf : follows D c T) (j : ℕ) : follows D c (interrupt T j) := by
  induction T generalizing j with
  | stop => trivial
  | node _ _ _ up down =>
    cases j with
    | zero => trivial
    | succ j =>
      obtain ⟨h,h1,h2⟩ := hf
      exact ⟨h,fun i => up i (h1 i) j,fun i => down i (h2 i) j⟩

theorem interrupt_time (T : Walk g J H B m s) (w : Word N m) (j : ℕ) :
    elapsed (interrupt T j) w = min j (elapsed T w) := by
  induction T generalizing j with
  | stop => simp [interrupt,elapsed]
  | node _ _ _ up down =>
    cases j with
    | zero => simp [interrupt,elapsed]
    | succ j =>
      rw [interrupt,elapsed,elapsed]
      split
      · rw [up]; omega
      · rw [down]; omega

end Compare

def trace (hd : 2 ≤ d) (hn : 0 < N) (x : Rates d N σ) (cuts : Finset ℕ) (w : Word N m) :=
  skeleton hn (step hd x.val) x cuts w

def read (hd : 2 ≤ d) (hn : 0 < N) (x : Rates d N σ) (w : Word N m) (j : ℕ) :=
  run hn (step hd x.val) x w j

def failed (x y : Rates d N σ) : Prop :=
  ∃ i, x.val i / 20 < |y.val i - x.val i|

def product (hd : 2 ≤ d) (r : Rates d N σ) :=
  GibbsBudget.product r.val (r.property.positive (by exact_mod_cast hd))

theorem restart (hd : 2 ≤ d) (hn : 0 < N) (x : Rates d N σ)
    (cuts : Finset ℕ) (j : ↥cuts) (hj : j.val ≤ m)
    (h : Word N j.val) (u : Word N (m-j.val)) {l : ℕ} (hl : l ≤ m-j.val) :
    read hd hn x (join h u : Word N m) (j.val+l) =
      run hn (step hd x.val)
        (trace hd hn x cuts (join h u : Word N m) j) u l := by
  unfold read trace skeleton
  rw [run_before hn _ _ hj h u le_rfl, run_after hn _ _ hj h u hl]

section Start

variable {I J : Type} {H : I → Type} [∀ c, Fintype (H c)] [Fintype J] [DecidableEq J]
  {g : I → SegmentBudget.Base N} {B : ℝ} {s : States N H}
  (hd : 2 ≤ d) (hn : 0 < N) (x : Rates d N σ)
  (c : I) (T : Walk g J H B m s) (hf : follows d c T)
  (base : (g c).a = x.val) (init : rates (s c).μ = x.val)

include hf base init

theorem read_end (w : Word N m) :
    (read hd hn x w (elapsed T w)).val = rates (land T w c).μ := by
  simpa only [base,read] using at_stop hd hn c T hf x init.symm w

theorem product_end (p : FinalCost.ProductLaw (s c).μ) (w : Word N m) :
    product hd (read hd hn x w (elapsed T w)) = (land T w c).μ := by
  have he := read_end hd hn x c T hf base init w
  obtain ⟨r,hr,eq⟩ := landed_product c T p w
  rw [eq,FinalCost.rates_product] at he
  subst r
  exact eq.symm

theorem failed_end (w : Word N m) :
    failed x (read hd hn x w (elapsed T w)) ↔ crossed c T w := by
  rw [endpoint c T hf]
  unfold failed outside
  apply exists_congr
  intro i
  rw [shift,abs_div,abs_of_pos ((g c).rates i).1,lt_div_iff₀ ((g c).rates i).1,
    base,read_end hd hn x c T hf base init]
  rw [one_div,inv_mul_eq_div]

theorem failed_bound {C L u R M : ℝ} (h : Finish.Scale C d L u R M N)
    (hm : m ≤ Finish.ticks (Finish.tick d N) (1/u^880)) :
    (∑ w, if failed x (read hd hn x w (elapsed T w))
      then (UniformDriving.law hn m).prob w else 0) ≤ 1/(d:ℝ)^8 := by
  rw [← uniform_law]
  simpa only [failed_end hd hn x c T hf base init,mul_ite,mul_one,mul_zero] using
    crossing_bound h hm (uniform hn) (fun _ => rfl) c T hf (init.trans base.symm)

theorem visits (ok : Word N m → Prop) (hk : m ≤ k)
    (good : ∀ w, ok w → ¬failed x (read hd hn x w (elapsed T w))) :
    Visits d ok (fun w => k - elapsed T w)
      (fun w => (read hd hn x w (elapsed T w)).val) k x.val (UniformDriving.law hn m) := by
  rw [← uniform_law]
  have result := public_visits (uniform hn) (fun _ => rfl) c T hf ok
    (fun w => k - elapsed T w) (fun w => (read hd hn x w (elapsed T w)).val)
    k hk (fun w hw => ⟨fun h => good w hw ((failed_end hd hn x c T hf base init w).mpr
       ((endpoint c T hf w).mpr h)),Nat.sub_add_cancel ((elapsed_le T w).trans hk),
      read_end hd hn x c T hf base init w⟩)
  rwa [init] at result

theorem at_boundary (w : Word N m) (cuts : Finset ℕ) (j : ↥cuts)
    (live : j.val ≤ elapsed T w) :
    (trace hd hn x cuts w j).val = rates (land (interrupt T j.val) w c).μ := by
  have e := read_end hd hn x c _ (interrupt_follows c T hf j.val) base init w
  rw [interrupt_time,min_eq_left live] at e
  exact e

theorem stopped_boundary (w : Word N m) (cuts : Finset ℕ) (j : ↥cuts)
    (stop : elapsed T w = j.val) :
    (trace hd hn x cuts w j).val = rates (land T w c).μ := by
  have e := read_end hd hn x c T hf base init w
  rw [stop] at e
  exact e

theorem coupled (w v : Word N m) (cuts : Finset ℕ) (j : ↥cuts)
    (live : j.val ≤ elapsed T w) (live' : j.val ≤ elapsed T v)
    (same : trace hd hn x cuts w = trace hd hn x cuts v) :
    rates (land (interrupt T j.val) w c).μ = rates (land (interrupt T j.val) v c).μ := by
  rw [← at_boundary hd hn x c T hf base init w cuts j live,
    ← at_boundary hd hn x c T hf base init v cuts j live',same]

end Start

end SampleCompression.RateMachine
end
