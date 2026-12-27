import Conjectures.SampleCompression.QuadraticBound.BinaryTrace
import Conjectures.SampleCompression.QuadraticBound.QueryScale

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Driving

open Finset Real SampleCompression.Potential SampleCompression.FirstWindow
open SampleCompression.Coupling SampleCompression.TransferLaw
open scoped Classical

variable {W A I U : Type} [Fintype W] [Fintype A] {n : ℕ} {B : ℝ}

abbrev Coin (n : ℕ) := Fin n × Bool

def moment (n : ℕ) (B : ℝ) := (n:ℝ)⁻¹ * (64*(12*B)^2)

def change (q : Law A) (next : Coin n → Law A) (D : Finset A) (ω : Coin n) :=
  onSet (next ω) D - onSet q D

structure Tick (n : ℕ) (A : Type) [Fintype A] (B : ℝ) where
  now : Law A
  next : Coin n → Law A
  rel : A → Coin n → ℝ
  eq : ∀ a ω, (next ω).prob a = now.prob a * (1 + rel a ω)
  bounded : ∀ a ω, |rel a ω| ≤ 2*(12*B)
  centered : ∀ a, ∑ ω, QueryScale.prob ω * rel a ω = 0
  size : ∀ D ω, |change now next D ω| ≤ 12*B
  fair : ∀ D, ∑ ω, QueryScale.prob ω * change now next D ω = 0
  variance : ∀ D, WalkTail.var QueryScale.prob (change now next D) ≤ moment n B

def Tick.idle (hB : 0 ≤ B) (q : Law A) : Tick n A B where
  now := q
  next _ := q
  rel _ _ := 0
  eq := by simp
  bounded := by intros; rw [abs_zero]; positivity
  centered := by simp
  size := by intros; rw [change, sub_self, abs_zero]; positivity
  fair := by simp [change]
  variance := by simp [WalkTail.var, change]; unfold moment; positivity

section Realization

open SampleCompression.Prefix SampleCompression.SegmentBudget SampleCompression.LeafMove
open SampleCompression.LeafAncestry SampleCompression.GlobalStep SampleCompression.Drift
open SampleCompression.GlobalQueries SampleCompression.StepTails

variable {Z J Y : Type} [Fintype Z] {H : Z → Type} [∀ c, Fintype (H c)]
  [DecidableEq (Space n H)] {g : Z → Base n} {C b : ℝ}
  {s : ∀ c, State (H c) (Mask n)}

private def test (D : Finset A) : A → Bool := fun x => decide (x ∈ D)

private theorem test_mass (q : Law A) (D : Finset A) :
    (∑ x, q.prob x * Query.bit (test D) x) = onSet q D := by
  simp only [Query.bit, test, decide_eq_true_eq, mul_ite, mul_one, mul_zero,
    ← sum_filter, filter_mem_eq_inter, univ_inter, onSet]

variable (w : Law Z) (F : ∀ c, Frame (g c) J C (s c))
    (u : QueryBatch.Frontier (Space n H) Y)

private theorem test_identity (D : Finset (Space n H)) :
    change (mix w s) (fun ω : Coin n => mix w (moveAll (install F u) ω.1 ω.2)) D =
      QueryScale.output w (install F u) (test D) true := by
  funext ω
  simp only [change, QueryScale.output, sign, if_true, GlobalStep.actual, test_mass]

def physical (hw : ∀ c, 0 < w.prob c)
    (good : ∀ c, FrozenBudget.Good (install F u c) b B) (hB : 0 < B) :
    Tick n (Space n H) B where
  now := mix w s
  next ω := mix w (moveAll (install F u) ω.1 ω.2)
  rel x ω := sign ω.2 (((install F u x.1).move ω.1).x x.2.1 x.2.2)
  eq := by
    intro x ω
    simp only [mix, moveAll, updated, mul_assoc]
  bounded := by
    intro x ω
    rw [abs_sign]
    apply actual_bound (install F u x.1) _ (by positivity) ω.1 x.2
    intro i y
    exact (FrozenBudget.score_size ((g x.1).local_valid (install F u x.1).close i y.1)
      hB ((good x.1).1 i) (y.1 i)).2
  centered := by
    intro x
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun i _ => ?_
    rw [Fintype.sum_bool]
    simp [QueryScale.prob, sign]
  size := by
    intro D ω
    rw [test_identity]
    exact (fixed_set w F hw good hB (test D)).1 ω.1 ω.2
  fair := by
    intro D
    rw [test_identity]
    exact QueryScale.center _ _ _ _
  variance := by
    intro D
    rw [test_identity, QueryScale.variance_eq]
    exact (fixed_set w F hw good hB (test D)).2

end Realization

structure Stream (p : Law W) (n : ℕ) (B : ℝ) (m : ℕ)
    (start : Law A) (last : W → Law A) where
  H : Type
  [finite : Fintype H]
  hist : ℕ → W → H
  draw : ℕ → W → Coin n
  old : ℕ → H → H
  fresh : ℕ → H → Coin n
  remember : ∀ j, j < m → ∀ w, old j (hist (j+1) w) = hist j w
  record : ∀ j, j < m → ∀ w, fresh j (hist (j+1) w) = draw j w
  fair : ∀ j, j < m → ∀ h, 0 < (observed p (hist j)).prob h →
    push (given p (hist j) h).prob (draw j) = QueryScale.prob
  tick : ℕ → H → Tick n A B
  initial : ∀ w, (tick 0 (hist 0 w)).now = start
  move : ∀ j, j < m → ∀ w,
    (tick (j+1) (hist (j+1) w)).now = (tick j (hist j w)).next (draw j w)
  final : ∀ w, (tick m (hist m w)).now = last w

instance {p : Law W} {m : ℕ} {start : Law A} {last : W → Law A} (a : Stream p n B m start last) : Fintype a.H := a.finite

namespace Stream
variable {m : ℕ} {p : Law W} {q : Law A} {Q : W → Law A}
variable (d : Stream p n B m q Q)

def state (j : ℕ) (w : W) := (d.tick j (d.hist j w)).now

theorem integrate {j : ℕ} (hj : j < m) {h : d.H}
    (hh : 0 < (observed p (d.hist j)).prob h) (f : d.H → Coin n → ℝ) :
    avg (given p (d.hist j) h) (fun w => f (d.hist j w) (d.draw j w)) =
      ∑ ω, QueryScale.prob ω * f h ω := by
  rw [← d.fair j hj h hh, push_sum]
  exact avg_congr _ fun w hw => by rw [(TransferTail.raw_support hh hw).2]

def relative (j : ℕ) (a : A) (w : W) :=
  (d.tick j (d.hist j w)).rel a (d.draw j w)

def rel_update {j : ℕ} (hj : j < m) (a : A) (S : d.H → ℝ) :
    Update p (fun w => S (d.hist j w)) (d.relative j a) (2*(12*B)) where
  H := d.H
  history := d.hist j
  past := S
  adapted _ := rfl
  centered h hh := (d.integrate hj hh (fun u => (d.tick j u).rel a)).trans
    ((d.tick j h).centered a)
  size w := (d.tick j (d.hist j w)).bounded a (d.draw j w)

theorem capital (a : A) (j : ℕ) (hj : j ≤ m) :
    ∃ S : d.H → ℝ, Capital p (2*(12*B)) (q.prob a)
      (fun w => (d.state j w).prob a) (fun w => S (d.hist j w)) (j*(2*(12*B))^2) := by
  induction j with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simp only [state, d.initial, Nat.cast_zero, zero_mul]
    exact .initial
  | succ j ih =>
    obtain ⟨S, hs⟩ := ih (Nat.le_of_succ_le hj)
    refine ⟨fun h => S (d.old j h) + (d.tick j (d.old j h)).rel a (d.fresh j h), ?_⟩
    simp only [state, d.move j hj, Tick.eq, d.remember j hj, d.record j hj, Nat.cast_succ, add_mul, one_mul]
    exact .multiply hs (d.rel_update hj a S)

def increment (j : ℕ) (D : Finset A) (h : d.H) :=
  change (d.tick j h).now (d.tick j h).next D

def set_update {j : ℕ} (hj : j < m) (D : Finset A) :
    Update p (fun w => onSet (d.state j w) D - onSet q D)
      (fun w => d.increment j D (d.hist j w) (d.draw j w)) (12*B) where
  H := d.H
  history := d.hist j
  past h := onSet (d.tick j h).now D - onSet q D
  adapted _ := rfl
  centered h hh := (d.integrate hj hh (d.increment j D)).trans ((d.tick j h).fair D)
  size w := (d.tick j (d.hist j w)).size D (d.draw j w)

theorem set_variance {j : ℕ} (hj : j < m) (D : Finset A) :
    (d.set_update hj D).Variance (moment n B) := by
  intro h hh
  exact (d.integrate hj hh (fun u ω => d.increment j D u ω ^ 2)).trans_le
    ((d.tick j h).variance D)

theorem walk (D : Finset A) (j : ℕ) (hj : j ≤ m) :
    Walk p (12*B) (fun w => onSet (d.state j w) D - onSet q D)
      (j * moment n B) := by
  induction j with
  | zero =>
    simp only [state, d.initial, sub_self, Nat.cast_zero, zero_mul]
    exact .zero
  | succ j ih =>
    have next := Walk.add (ih (Nat.le_of_succ_le hj)) (d.set_update hj D) (d.set_variance hj D)
    have eq (w : W) : onSet (d.state j w) D - onSet q D +
        d.increment j D (d.hist j w) (d.draw j w) = onSet (d.state (j+1) w) D - onSet q D := by
      unfold state increment change
      rw [d.move j hj]
      ring
    simp only [eq] at next
    rw [Nat.cast_succ, add_mul, one_mul]
    exact next

include d in
theorem likelihood {V : ℝ} (hv : m*(2*(12*B))^2 ≤ V) (a : A) :
    ∃ S, Capital p (2*(12*B)) (q.prob a) (fun w => (Q w).prob a) S V := by
  obtain ⟨S, hs⟩ := d.capital a m le_rfl
  simp only [state, d.final] at hs
  exact ⟨_, hs.pad hv⟩

include d in
theorem fluctuation {V : ℝ} (hv : m*moment n B ≤ V) (D : Finset A) :
    Walk p (12*B) (fun w => onSet (Q w) D - onSet q D) V := by
  have hs := d.walk D m le_rfl
  simp only [state, d.final] at hs
  exact hs.pad hv

end Stream

section Application

open SampleCompression.Cross SampleCompression.Permanent SampleCompression.BinaryTrace
open SampleCompression.Teaching.TraceEntropy

variable {V Vw Vs Vf : ℝ} {p : Law W} {P : W → Path I A} {p₀ : Law A} {i : I}
variable {s : W → U}

structure InWindow (p : Law W) (P : W → Path I A) (i : I) (n : ℕ) (B V : ℝ) where
  b : Boundary p (fun _ => ())
  prior : b.H → Law A
  fixed : ∀ h g, (P (b.join h g)).before i = prior h
  positive : ∀ h, 0 < b.first.prob h → Cross.positive (prior h)
  m : ℕ
  pay : m*(2*(12*B))^2 ≤ V
  drive : ∀ h, 0 < b.first.prob h →
    Stream b.last n B m (prior h) (fun g => (P (b.join h g)).after i)

def InWindow.window (d : InWindow p P i n B V) : Window p P i (2*(12*B)) V where
  b := d.b
  prior := d.prior
  fixed := d.fixed
  pos := d.positive
  capital h hh := (d.drive h hh).likelihood d.pay

variable [LinearOrder I]

structure Beyond (p : Law W) (s : W → U) (P : W → Path I A) (i : I) (n : ℕ)
    (B V : ℝ) where
  b : Boundary p s
  known : Known b P i
  prior : b.H → Law A
  fixed : ∀ h g, (P (b.join h g)).after i = prior h
  m : ℕ
  pay : m * moment n B ≤ V
  drive : ∀ h, 0 < b.first.prob h →
    Stream b.last n B m (prior h) (fun g => (P (b.join h g)).final)

def Beyond.suffix (d : Beyond p s P i n B V) : Suffix p s P i (12*B) V where
  b := d.b
  known := d.known
  walk h hh D := by
    simp only [d.fixed]
    exact (d.drive h hh).fluctuation d.pay D

variable {m : ℕ} {T C Z : Type}
variable [Fintype I] [Fintype U] [Fintype T] [Fintype Z] [DecidableEq T] [DecidableEq Z]
variable {z : A → Z} {mark : W → Option I} {run : W → Run I A T (List C)}
variable {budget : Budget I} {column : C → A → Bool} {θ : ℝ}

theorem driven_columns (ref : U → I → A → ℝ) (hp : positive p₀)
    (ht : 0 < θ) (hN : 2 * (lengthBound budget θ : ℝ) ≤ budget.N)
    (hη : 0 < budget.η) (hd : 0 < budget.δ) (hB : 0 < B) (hr : 2*(12*B) ≤ 1/2)
    (hw : 0 ≤ Vw) (hm : 0 < log 2 - 2*Vw) (hf : 0 ≤ Vf)
    (stops : ∀ x, 0 < p.prob x → ∀ k, mark x = some k →
      Early budget p₀ (ref (s x)) z column θ k (run x))
    (window : ∀ j, InWindow p (fun x => (run x).path) j n B Vw)
    (stream : Stream p n B m p₀ (fun x => (run x).path.final))
    (pay : m*(2*(12*B))^2 ≤ Vs)
    (suffix : ∀ j, Beyond p s (fun x => (run x).path) j n B Vf) :
    ∃ (reject : U → I → Bool) (choose : U → I → List C),
      rejected p s mark reject ≤ allowance budget (2*(12*B)) (12*B) Vw Vs Vf ∧
      (∀ u k, (choose u k).length ≤ lengthBound budget θ) ∧
      ∀ u k, 0 < weight p s mark u k → reject u k = false →
        (∃ x, 0 < p.prob x ∧ s x = u ∧ mark x = some k ∧ (run x).table = choose u k) ∧
        budget.a / 68 ≤ cond (mean p s mark run u k) z
          (answers column (lengthBound budget θ) (choose u k)) :=
  permanent_columns ref hp ht hN hη hd (by positivity) hr (by positivity) hw hm
    (le_trans (by positivity) pay) hf stops (fun j => (window j).window)
    (stream.likelihood pay) (fun j => (suffix j).suffix)

end Application

end SampleCompression.Driving
end
