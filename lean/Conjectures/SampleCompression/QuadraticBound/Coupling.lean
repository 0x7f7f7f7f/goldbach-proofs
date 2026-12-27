import Conjectures.SampleCompression.QuadraticBound.Permanent

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Coupling

open Finset SampleCompression.Potential
open scoped Classical

variable {W U H G V A I : Type} [Fintype W] [Fintype U]

def avg (p : Law W) (f : W → ℝ) := ∑ x, p.prob x * f x

@[simp] theorem avg_const (p : Law W) (c : ℝ) : avg p (fun _ => c) = c := by
  simp only [avg, ← sum_mul, p.total, one_mul]

theorem avg_add (p : Law W) (f g : W → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_div (p : Law W) (f : W → ℝ) (c : ℝ) :
    avg p (fun x => f x / c) = avg p f / c := by
  simp only [avg, div_eq_mul_inv, ← mul_assoc, sum_mul]

theorem avg_sum (p : Law W) (f : U → W → ℝ) :
    avg p (fun x => ∑ i, f i x) = ∑ i, avg p (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_mono (p : Law W) {f g : W → ℝ} (h : ∀ x, f x ≤ g x) :
    avg p f ≤ avg p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg _)

theorem avg_congr (p : Law W) {f g : W → ℝ} (h : ∀ x, 0 < p.prob x → f x = g x) :
    avg p f = avg p g := by
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with hx|hx
  · simp [← hx]
  · rw [h x hx]

theorem avg_comm (p : Law W) (q : Law U) (f : W → U → ℝ) :
    avg p (fun x => avg q (f x)) = avg q (fun y => avg p (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

def observed (p : Law W) (s : W → U) : Law U where
  prob := push p.prob s
  nonneg _ := mass_nonneg (cut_nonneg p.nonneg _ _)
  total := (mass_push _ _).trans p.total

def given (p : Law W) (s : W → V) (v : V) : Law W :=
  if h : 0 < push p.prob s v then
    ⟨normLaw (cut p.prob s v),
      fun x => div_nonneg (cut_nonneg p.nonneg _ _ x) h.le, by
        simp only [normLaw, div_eq_mul_inv, ← sum_mul]
        exact mul_inv_cancel₀ h.ne'⟩
  else p

theorem given_positive (p : Law W) (s : W → V) (v : V) (hv : 0 < push p.prob s v) (x : W) :
    (given p s v).prob x = cut p.prob s v x / push p.prob s v := by
  rw [given, dite_eq_left hv]
  rfl

theorem given_weight (p : Law W) (s : W → V) (v : V) (x : W) :
    push p.prob s v * (given p s v).prob x = cut p.prob s v x := by
  rcases (cut_nonneg p.nonneg s v x).eq_or_lt with hx|hx
  · by_cases h : 0 < push p.prob s v
    · rw [given_positive _ _ _ h, ← hx, zero_div, mul_zero]
    · have hz : push p.prob s v = 0 :=
        le_antisymm (le_of_not_gt h) (mass_nonneg (cut_nonneg p.nonneg s v))
      rw [hz, zero_mul, hx]
  · have h : 0 < push p.prob s v := mass_pos (cut_nonneg p.nonneg s v) hx
    rw [given_positive _ _ _ h, mul_div_cancel₀ _ h.ne']

theorem disintegrate (p : Law W) (s : W → U) (f : U → W → ℝ) :
    avg (observed p s) (fun u => avg (given p s u) (f u)) =
      avg p (fun x => f (s x) x) := by
  simp only [avg, observed, mul_sum, ← mul_assoc, given_weight]
  rw [sum_comm]
  simp [cut]

def pair (p : Law W) (s : W → U) (f : W → W → ℝ) :=
  avg (observed p s) (fun u => avg (given p s u) fun x => avg (given p s u) (f x))

theorem pair_swap (p : Law W) (s : W → U) (f : W → W → ℝ) :
    pair p s f = pair p s (fun x y => f y x) :=
  avg_congr _ fun _ _ => avg_comm _ _ _

theorem pair_left (p : Law W) (s : W → U) (f : W → ℝ) :
    pair p s (fun x _ => f x) = avg p f := by
  simp only [pair, avg_const]
  exact disintegrate p s (fun _ => f)

theorem pair_mono (p : Law W) (s : W → U) {f g : W → W → ℝ}
    (h : ∀ x y, f x y ≤ g x y) : pair p s f ≤ pair p s g :=
  avg_mono _ fun _ => avg_mono _ fun x => avg_mono _ (h x)

theorem pair_add (p : Law W) (s : W → U) (f g : W → W → ℝ) :
    pair p s (fun x y => f x y + g x y) = pair p s f + pair p s g := by
  simp only [pair, avg_add]

theorem pair_sum (p : Law W) (s : W → U) [Fintype I] (f : I → W → W → ℝ) :
    pair p s (fun x y => ∑ i, f i x y) = ∑ i, pair p s (f i) := by
  simp only [pair, avg_sum]

omit [Fintype U] in
theorem given_avg (p : Law W) (s : W → U) (u : U) (f : W → ℝ) :
    push p.prob s u * avg (given p s u) f = ∑ x, cut p.prob s u x * f x := by
  simp only [avg, mul_sum, ← mul_assoc, given_weight]

structure Boundary (p : Law W) (s : W → U) where
  H : Type
  G : Type
  V : Type
  [finH : Fintype H]
  [finG : Fintype G]
  split : W ≃ H × G
  first : Law H
  last : Law G
  independent : ∀ h g, p.prob (split.symm (h,g)) = first.prob h * last.prob g
  trace : H → V
  restricts : ∀ h g h' g', s (split.symm (h,g)) = s (split.symm (h',g')) →
    trace h = trace h'
  continues : ∀ h h', trace h = trace h' →
    ∀ g, s (split.symm (h,g)) = s (split.symm (h',g))

instance {p : Law W} {s : W → U} (b : Boundary p s) : Fintype b.H := b.finH
instance {p : Law W} {s : W → U} (b : Boundary p s) : Fintype b.G := b.finG

namespace Boundary
variable {p : Law W} {s : W → U} (b : Boundary p s)

def past (x : W) := (b.split x).1
def join (h : b.H) (g : b.G) := b.split.symm (h,g)

omit [Fintype U] in
@[simp] theorem past_join (h : b.H) (g : b.G) : b.past (b.join h g) = h := by
  simp [past, join]

omit [Fintype U] in
theorem marginal (f : W → ℝ) :
    avg p f = avg b.first (fun h => avg b.last (fun g => f (b.join h g))) := by
  unfold avg
  rw [← b.split.symm.sum_comp (fun x => p.prob x * f x), Fintype.sum_prod_type]
  simp only [b.independent, mul_assoc, mul_sum, join]

omit [Fintype U] in

theorem factor (h : b.H) (g : b.G) (f : b.H → ℝ) :
    (∑ y, cut p.prob s (s (b.join h g)) y * f (b.past y)) =
      (∑ j, cut b.first.prob b.trace (b.trace h) j * f j) *
        push b.last.prob (fun t => s (b.join h t)) (s (b.join h g)) := by
  rw [← b.split.symm.sum_comp (fun y => cut p.prob s (s (b.join h g)) y * f (b.past y)),
      Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [push, mass, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  change cut p.prob s (s (b.join h g)) (b.join j t) * f (b.past (b.join j t)) = _
  rw [b.past_join]
  simp only [cut, join, b.independent]
  by_cases e : b.trace j = b.trace h
  · rw [ite_eq_left e, b.continues j h e t]
    by_cases et : s (b.split.symm (h, t)) = s (b.split.symm (h, g)) <;> simp [et] <;> ring
  · have hn : s (b.split.symm (j, t)) ≠ s (b.split.symm (h,g)) :=
      fun eq => e (b.restricts _ _ _ _ eq)
    rw [ite_eq_right e, ite_eq_right hn]
    ring

omit [Fintype U] in

theorem partner (x : W) (hx : 0 < p.prob x) (f : b.H → ℝ) :
    avg (given p s (s x)) (fun y => f (b.past y)) =
      avg (given b.first b.trace (b.trace (b.past x))) f := by
  obtain ⟨⟨h, g⟩, rfl⟩ := b.split.symm.surjective x
  have hs := push_pos p.nonneg s hx
  change 0 < push p.prob s (s (b.join h g)) at hs
  change avg (given p s (s (b.join h g))) _ =
    avg (given b.first b.trace (b.trace (b.past (b.join h g)))) f
  apply mul_left_cancel₀ hs.ne'
  rw [given_avg, b.factor h g f, ← given_avg, b.past_join]
  have hw := b.factor h g (fun _ => 1)
  simp only [mul_one] at hw
  change push p.prob s (s (b.join h g)) = push b.first.prob b.trace (b.trace h) * _ at hw
  rw [hw]
  ring

theorem continuation (f : W → b.H → ℝ) :
    pair p s (fun x y => f x (b.past y)) =
      avg b.first (fun h => avg (given b.first b.trace (b.trace h))
        (fun j => avg b.last (fun g => f (b.join h g) j))) := by
  unfold pair
  rw [disintegrate p s (fun u x => avg (given p s u) (fun y => f x (b.past y)))]
  refine Eq.trans (avg_congr p (g := fun x =>
    avg (given b.first b.trace (b.trace (b.past x))) (f x))
    fun x hx => b.partner x hx (f x)) ?_
  rw [b.marginal]
  refine avg_congr _ fun h _ => ?_
  simp only [b.past_join]
  exact avg_comm _ _ _

theorem selected {D : Type} (test : W → D → ℝ) (select : b.H → b.H → D)
    {ε : ℝ} (bound : ∀ h, 0 < b.first.prob h → ∀ d,
      avg b.last (fun g => test (b.join h g) d) ≤ ε) :
    pair p s (fun x y => test x (select (b.past x) (b.past y))) ≤ ε := by
  rw [b.continuation (fun x j => test x (select (b.past x) j))]
  simp only [b.past_join]
  refine le_trans ?_ (avg_const b.first ε).le
  refine sum_le_sum fun h _ => ?_
  rcases (b.first.nonneg h).eq_or_lt with hh|hh
  · simp [← hh]
  · refine mul_le_mul_of_nonneg_left ?_ hh.le
    refine le_trans ?_ (avg_const (given b.first b.trace (b.trace h)) ε).le
    exact avg_mono _ fun j => bound h hh (select h j)

end Boundary

section Groups

open SampleCompression.FirstWindow

variable [Fintype A] [LinearOrder I]
variable {p : Law W} {s : W → U}

structure Known (b : Boundary p s) (P : W → Path I A) (i : I) : Prop where
  mark : ∀ x y, b.past x = b.past y → ∀ a, (P x).mark i a = (P y).mark i a
  active : ∀ x y, b.past x = b.past y → ∀ a, i ≤ (P x).time a ↔ i ≤ (P y).time a
  exit : ∀ x y, b.past x = b.past y → ∀ a, (P x).time a = i ↔ (P y).time a = i
  reason : ∀ x y, b.past x = b.past y → ∀ a, (P x).time a = i →
    (P x).why a = (P y).why a

private theorem min_iff {j k i : I} :
    min j k = i ↔ j = i ∧ i ≤ k ∨ k = i ∧ i ≤ j := by
  rw [min_eq_iff]
  constructor <;> rintro (⟨rfl, h⟩|⟨rfl,h⟩)
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩

namespace Known
variable {b : Boundary p s} {P : W → Path I A} {i : I}

omit [Fintype U] in
private theorem same_reason (h : Known b P i) {x y : W} (e : b.past x = b.past y)
    (a : A) (r : Reason) :
    (P x).time a = i ∧ (P x).why a = r ↔ (P y).time a = i ∧ (P y).why a = r := by
  constructor
  · exact fun ⟨ht,hw⟩ => ⟨(h.exit x y e a).mp ht, (h.reason x y e a ht).symm.trans hw⟩
  · exact fun ⟨ht,hw⟩ => ⟨(h.exit y x e.symm a).mp ht, (h.reason y x e.symm a ht).symm.trans hw⟩

omit [Fintype U] in
theorem same_bucket (h : Known b P i) {x y x' y' : W}
    (e : b.past x = b.past x') (f : b.past y = b.past y') (c : Tag) :
    bucket (P x) (P y) i c = bucket (P x') (P y') i c := by
  ext a
  rw [mem_bucket, mem_bucket]
  have eq : classify (P x) (P y) i a = classify (P x') (P y') i a := by
    simp only [classify, h.mark x x' e, h.mark y y' f,
      h.same_reason e a, h.same_reason f a]
  rw [eq, earlier, earlier, min_iff, min_iff, h.exit x x' e, h.exit y y' f,
    h.active x x' e, h.active y y' f]

omit [Fintype U] in
theorem select_bucket (h : Known b P i) (c : Tag) :
    ∃ S : b.H → b.H → Finset A, ∀ x y,
      S (b.past x) (b.past y) = bucket (P x) (P y) i c := by
  obtain ⟨g, _, _⟩ := exists_ne_zero_of_sum_ne_zero (b.last.total.trans_ne one_ne_zero)
  refine ⟨fun u v => bucket (P (b.join u g)) (P (b.join v g)) i c, ?_⟩
  exact fun _ _ => h.same_bucket (b.past_join _ _) (b.past_join _ _) c

end Known

def drift (P : Path I A) (i : I) (δ : ℝ) (S : Finset A) : ℝ :=
  if δ < |onSet P.final S - onSet (P.after i) S| then 1 else 0

def hazard (x y : Path I A) (i : I) (c : Tag) (δ : ℝ) :=
  drift x i δ (bucket x y i c) + drift y i δ (bucket x y i c)

theorem hazard_bound (b : Boundary p s) (P : W → Path I A) (i : I)
    (c : Tag) (δ τ : ℝ) (h : Known b P i)
    (bound : ∀ u, 0 < b.first.prob u → ∀ S : Finset A,
      avg b.last (fun g => drift (P (b.join u g)) i δ S) ≤ τ) :
    pair p s (fun x y => hazard (P x) (P y) i c δ) ≤ τ + τ := by
  obtain ⟨S, hS⟩ := h.select_bucket c
  let test := fun x => drift (P x) i δ
  have left := b.selected test S bound
  have right := b.selected test (fun u v => S v u) bound
  rw [pair_swap] at right
  simp only [hS, test] at left right
  unfold hazard
  rw [pair_add]
  exact add_le_add left right

end Groups

end SampleCompression.Coupling
end
