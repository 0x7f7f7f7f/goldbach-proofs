import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Fintype.Basic

section
open Finset

namespace GirthPeriod

def Step (f : ℕ → ℕ) (b p : ℕ) : Prop :=
  ∃ N : ℕ, ∀ t ≥ N, f (t+b) = f t + p

theorem stabilize (d : ℕ → ℕ) (b N : ℕ) (h : ∀ t ≥ N, d (t+b) ≤ d t) :
    ∃ M ≥ N, ∀ t ≥ M, d (t+b) = d t := by
  classical
  let w := fun n => ∑ a ∈ range b, d (N+n+a)
  have shift (n : ℕ) : w (n+1) + d (N+n) = w n + d (N+n+b) := by
    have he := (sum_range_succ' (fun a => d (N+n+a)) b).symm.trans
      (sum_range_succ (fun a => d (N+n+a)) b)
    simp only [Nat.add_zero] at he
    unfold w
    refine Eq.trans ?_ he
    congr 1
    exact sum_congr rfl fun i _ => congrArg d (by omega)
  have mono : Antitone w := antitone_nat_of_succ_le (by
    intro n
    have := shift n
    have := h (N+n) (by omega)
    omega)
  have has : ∃ y, ∃ i, w i = y := ⟨w 0, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec has
  refine ⟨N+j, by omega, ?_⟩
  intro t ht
  obtain ⟨i, rfl⟩ := Nat.le.dest (show N ≤ t by omega)
  have hlow := Nat.find_min' has (m := w (i+1)) ⟨i+1, rfl⟩
  have hhigh := mono (show j ≤ i by omega)
  have hm := mono (show i ≤ i+1 by omega)
  have hs := shift i
  omega

theorem ray (f : ℕ → ℕ) (b p N : ℕ) (hb : 0 < b)
    (floor : ∀ t ≥ N, p*t ≤ b*f t)
    (add : ∀ t ≥ N, f (t+b) ≤ f t+p) : Step f b p := by
  let d := fun t => b*f t - p*t
  have dec : ∀ t ≥ N, d (t+b) ≤ d t := by
    intro t ht
    have h := Nat.mul_le_mul_left b (add t ht)
    rw [Nat.mul_add, Nat.mul_comm b p] at h
    dsimp [d]
    rw [Nat.mul_add p]
    omega
  obtain ⟨M, hM, st⟩ := stabilize d b N dec
  refine ⟨M, ?_⟩
  intro t ht
  have he := st t ht
  have ht0 := floor t (by omega)
  have ht1 := floor (t+b) (by omega)
  dsimp [d] at he
  apply Nat.eq_of_mul_eq_mul_left hb
  rw [Nat.mul_add b, Nat.mul_comm b p]
  rw [Nat.mul_add p] at he ht1
  omega

theorem multiple {f : ℕ → ℕ} {b p : ℕ} (h : Step f b p) (k : ℕ) :
    Step f (k*b) (k*p) := by
  obtain ⟨N, hn⟩ := h
  refine ⟨N, fun t ht => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, hn (t+k*b) (by omega), ih]
    omega

theorem envelope {ι : Type*} (f : ι → ℕ → ℕ) (F : ℕ → ℕ)
    (p : ι → ℕ) (b N : ℕ) (best : ι)
    (step : ∀ i t, t ≥ N → f i (t+b) = f i t + p i)
    (least : ∀ i, p best ≤ p i)
    (bound : ∀ i t, F t ≤ f i t)
    (attain : ∀ t, ∃ i, F t = f i t) : Step F b (p best) := by
  let d := fun t => f best t - F t
  have dec : ∀ t ≥ N, d (t+b) ≤ d t := by
    intro t ht
    obtain ⟨i, hi⟩ := attain (t+b)
    have hl := least i
    have hb := bound i t
    dsimp [d]
    rw [step best t ht, hi, step i t ht]
    omega
  obtain ⟨M, hM, st⟩ := stabilize d b N dec
  refine ⟨M, ?_⟩
  intro t ht
  have he := st t ht
  have ht0 := bound best t
  have ht1 := bound best (t+b)
  dsimp [d] at he
  rw [step best t (by omega)] at he ht1
  omega

theorem inverse (f g : ℕ → ℕ) (b p : ℕ)
    (step : Step f b p) (inv : ∀ t m, f t ≤ m ↔ t ≤ g m) : Step g p b := by
  obtain ⟨N, hn⟩ := step
  refine ⟨f N, ?_⟩
  intro m hm
  have ht := (inv N m).mp hm
  have good := (inv (g m) m).mpr le_rfl
  have bad : ¬ f (g m+1) ≤ m := fun h => (Nat.not_succ_le_self _) ((inv _ _).mp h)
  have hl : g m+b ≤ g (m+p) := (inv _ _).mp (by rw [hn _ ht]; omega)
  have hu : ¬ g m+1+b ≤ g (m+p) := by
    intro he
    have hz := (inv _ _).mpr he
    rw [hn _ (by omega)] at hz
    omega
  omega

end GirthPeriod
end

section
namespace GirthRates

def Record (f : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → f n * m < f m * n

theorem next_record (f : ℕ → ℕ) (n : ℕ) (prev : Record f n)
    (less : ∃ t : ℕ, 0 < t ∧ f t * n < f n * t) :
    ∃ t : ℕ, Record f t ∧ n < t := by
  classical
  let t := Nat.find less
  have ht : 0 < t ∧ f t * n < f n * t := Nat.find_spec less
  have hn : n < t := by
    by_contra! h
    rcases h.eq_or_lt with he | hl
    · have := ht.2
      rw [he] at this
      omega
    · exact (not_lt_of_ge (prev.2 t ht.1 hl).le) ht.2
  refine ⟨t, ⟨ht.1, ?_⟩, hn⟩
  intro m hm hmt
  have hmn : f n * m ≤ f m * n := le_of_not_gt fun hz =>
    Nat.find_min less hmt ⟨hm, hz⟩
  have h₁ := Nat.mul_lt_mul_of_pos_right ht.2 hm
  have h₂ := Nat.mul_le_mul_right t hmn
  rw [Nat.mul_right_comm (f n) t m, Nat.mul_right_comm (f t) n m] at h₁
  rw [Nat.mul_right_comm (f m) n t] at h₂
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h₁ h₂)

theorem no_split (f : ℕ → ℕ) {n m : ℕ} (h : Record f n) (hm : 0 < m) (hlt : m < n) :
    f n < f m + f (n-m) := by
  have a := h.2 m hm hlt
  have b := h.2 (n-m) (by omega) (by omega)
  have hs := Nat.add_lt_add a b
  rw [← Nat.mul_add, ← Nat.add_mul, Nat.add_sub_of_le hlt.le] at hs
  exact Nat.lt_of_mul_lt_mul_right hs

theorem least_rate {α : Type*} [LE α] [WellQuasiOrderedLE α]
    (f : ℕ → ℕ) (x : ℕ → α)
    (split : ∀ i j, i < j → x i ≤ x j → f i + f (j-i) ≤ f j) :
    ∃ b : ℕ, 0 < b ∧ ∀ t : ℕ, f b * t ≤ f t * b := by
  classical
  by_contra! bad
  have later (n : {k // Record f k}) : ∃ m : {k // Record f k}, n.val < m.val := by
    obtain ⟨t, ht⟩ := bad n.val n.property.1
    have hp : 0 < t := by
      by_contra! hz
      rw [show t = 0 by omega, Nat.mul_zero] at ht
      omega
    obtain ⟨u, hu, hnu⟩ := next_record f n.val n.property ⟨t, hp, ht⟩
    exact ⟨⟨u, hu⟩, hnu⟩
  choose next hnext using later
  let start : {k // Record f k} := ⟨1, by
    refine ⟨by omega, ?_⟩
    intro t ht hlt
    omega⟩
  let seq := Nat.rec (motive := fun _ => {k // Record f k}) start fun _ m => next m
  have hm : StrictMono (fun i => (seq i).val) :=
    strictMono_nat_of_lt_succ fun i => hnext (seq i)
  obtain ⟨i, j, hij, hcmp⟩ := wellQuasiOrdered_le (fun i => x (seq i).val)
  have ht := hm hij
  exact (not_lt_of_ge (split _ _ ht hcmp)) (no_split f (seq j).property (seq i).property.1 ht)

theorem cost_period {α : Type*} [LE α] [WellQuasiOrderedLE α]
    (f : ℕ → ℕ) (x : ℕ → α)
    (split : ∀ i j, i < j → x i ≤ x j → f i + f (j-i) ≤ f j)
    (add : ∀ i j, f (i+j) ≤ f i + f j) :
    ∃ b : ℕ, 0 < b ∧ (∀ t, f b * t ≤ f t * b) ∧ GirthPeriod.Step f b (f b) := by
  obtain ⟨b, hb, best⟩ := least_rate f x split
  refine ⟨b, hb, best, GirthPeriod.ray f b (f b) 0 hb ?_ (fun t _ => add t b)⟩
  intro t _
  rw [Nat.mul_comm b]
  exact best t

end GirthRates
end

section
namespace GirthLinear

variable {ε ι : Type*} [Fintype ε]

def cost (w x : ε → ℕ) : ℕ := ∑ i, w i * x i

theorem cost_add (w x y : ε → ℕ) : cost w (x+y) = cost w x + cost w y := by
  simp only [cost, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]

structure LinearData (ε ι : Type*) where
  left : ι → ε → ℕ
  right : ι → ε → ℕ
  lhs : ι → ℕ
  rhs : ι → ℕ

def Fits (A : LinearData ε ι) (t : ℕ) (x : ε → ℕ) : Prop :=
  ∀ i, cost (A.left i) x + t*A.lhs i = cost (A.right i) x + t*A.rhs i

def Minimum (A : LinearData ε ι) (w : ε → ℕ) (t m : ℕ) : Prop :=
  (∃ x, Fits A t x ∧ cost w x = m) ∧ (∀ x, Fits A t x → m ≤ cost w x)

variable {A : LinearData ε ι} {t u : ℕ} {x y : ε → ℕ}

theorem add_cancel (h : Fits A t x) :
    Fits A (t+u) (x+y) ↔ Fits A u y := by
  unfold Fits
  refine forall_congr' fun i => ?_
  have hi := h i
  rw [cost_add, cost_add, Nat.add_mul, Nat.add_mul]
  omega

theorem scalable (h : Fits A 1 x) (k : ℕ) : ∃ y, Fits A k y := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro i
    simp [cost]
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y+x, (add_cancel hy).mpr h⟩

theorem minima (h : Fits A 1 x) (w : ε → ℕ) (k : ℕ) : ∃ m, Minimum A w k m := by
  classical
  obtain ⟨y, hy⟩ := scalable h k
  have hf : ∃ m, ∃ z, Fits A k z ∧ cost w z = m := ⟨cost w y, y, hy, rfl⟩
  exact ⟨Nat.find hf, Nat.find_spec hf, fun a ha => Nat.find_min' hf ⟨a, ha, rfl⟩⟩

theorem periodic (w : ε → ℕ) (h : Fits A 1 x) :
    ∃ f : ℕ → ℕ, (∀ k, Minimum A w k (f k)) ∧
    ∃ b : ℕ, 0 < b ∧ (∀ t, f b * t ≤ f t * b) ∧ GirthPeriod.Step f b (f b) := by
  classical
  choose f hf using minima h w
  choose z hz hc using fun k => (hf k).1
  refine ⟨f, hf, GirthRates.cost_period f z ?_ ?_⟩
  · intro i j hij hle
    let d : ε → ℕ := fun a => z j a - z i a
    have eq : z i + d = z j := funext fun a => Nat.add_sub_of_le (hle a)
    have hv : Fits A (j-i) d := by
      apply (add_cancel (hz i)).mp
      rw [eq, Nat.add_sub_of_le hij.le]
      exact hz j
    have hb := (hf (j-i)).2 d hv
    have ha := cost_add w (z i) d
    rw [eq, hc i, hc j] at ha
    omega
  · intro i j
    have hb := (hf (i+j)).2 (z i + z j) ((add_cancel (hz i)).mpr (hz j))
    rwa [cost_add, hc i, hc j] at hb

end GirthLinear
end

theorem Conjectures.Goldbach.IntegerCostEventualPeriod :
  (by
  classical
  exact ∀ (V I : Type) [Fintype V] (L R : I → V → ℕ) (a b : I → ℕ)
    (w x : V → ℕ),
    let cost := fun u y : V → ℕ => ∑ v, u v * y v
    let ok := fun t (y : V → ℕ) => ∀ i, cost (L i) y + t*a i = cost (R i) y + t*b i
    ok 1 x → ∃ f : ℕ → ℕ,
      (∀ t, (∃ y, ok t y ∧ cost w y = f t) ∧ (∀ y, ok t y → f t ≤ cost w y)) ∧
      ∃ h : ℕ, 0 < h ∧ (∀ t, f h * t ≤ f t * h) ∧
        ∃ N : ℕ, ∀ t ≥ N, f (t+h) = f t + f h) := by
  intro V I _ L R a b w x cost ok hx
  exact GirthLinear.periodic (A:=⟨L,R,a,b⟩) (x:=x) w hx
