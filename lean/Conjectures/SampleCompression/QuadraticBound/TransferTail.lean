import Conjectures.SampleCompression.QuadraticBound.Coupling

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.TransferTail

open Finset Real SampleCompression.Potential SampleCompression.Coupling
open SampleCompression.FirstWindow SampleCompression.Cross
open SampleCompression.Permanent SampleCompression.Signal
open scoped Classical

variable {W A I U Z T E Y : Type} [Fintype W] [Fintype A]

theorem avg_le (p : Law W) {f : W → ℝ} {t : ℝ}
    (h : ∀ x, 0 < p.prob x → f x ≤ t) : avg p f ≤ t := by
  refine le_trans ?_ (avg_const p t).le
  refine sum_le_sum fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with hx|hx
  · simp [← hx]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem restricted (p : Law W) (f : W → ℝ) (m : W → Bool) {r τ ν : ℝ}
    (hr : 0 ≤ r)
    (tail : avg p (fun x => if m x then 1 else 0) ≤ τ)
    (moment : avg p (fun x => (f x)^2) ≤ r^2 * ν) :
    avg p (fun x => if m x then f x else 0) ≤ r * √(τ * ν) := by
  have ht : 0 ≤ avg p (fun x => if m x then 1 else 0) :=
    sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (by dsimp only; split <;> norm_num)
  have hv : 0 ≤ avg p (fun x => f x ^ 2) :=
    sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _)
  have sq : (avg p (fun x => if m x then f x else 0))^2 ≤
      avg p (fun x => if m x then 1 else 0) * avg p (fun x => (f x)^2) := by
    unfold avg
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => ?_) (fun x _ => ?_) ?_
    · exact mul_nonneg (p.nonneg x) (by dsimp only; split <;> norm_num)
    · exact mul_nonneg (p.nonneg x) (sq_nonneg _)
    · intro x _
      dsimp only
      split <;> exact le_of_eq (by ring)
  have h : (avg p (fun x => if m x then f x else 0))^2 ≤ r^2 * (τ * ν) := by
    exact (sq.trans (mul_le_mul tail moment hv (ht.trans tail))).trans_eq (by ring)
  by_cases hν : 0 ≤ ν
  · have ha := Real.le_sqrt_of_sq_le h
    rwa [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr] at ha
  · have h0 : r ^ 2 * (τ * ν) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (ht.trans tail) (le_of_not_ge hν))
    exact (show avg p (fun x => if m x then f x else 0) ≤ 0 by
      nlinarith only [h, h0]).trans (mul_nonneg hr (sqrt_nonneg _))

structure Within (p : Law W) (P : W → Path I A) (i : I) (τ ν : ℝ) where
  b : Boundary p (fun _ => ())
  prior : b.H → Law A
  fixed : ∀ h g, (P (b.join h g)).before i = prior h
  probability : ∀ h, 0 < b.first.prob h → ∀ a,
    avg b.last (fun g => if (P (b.join h g)).mark i a then 1 else 0) ≤ τ
  moment : ∀ h, 0 < b.first.prob h → ∀ a,
    avg b.last (fun g => ((P (b.join h g)).after i).prob a ^ 2) ≤ (prior h).prob a ^ 2 * ν

def start (P : Path I A) (i : I) := onSet (P.before i) (flagged P i)
def finish (P : Path I A) (i : I) := onSet (P.after i) (flagged P i)

theorem split_start (P : Path I A) (i : I) :
    start P i = ∑ a, if P.mark i a then (P.before i).prob a else 0 := by
  rw [start, onSet, flagged, sum_filter]

theorem split_finish (P : Path I A) (i : I) :
    finish P i = ∑ a, if P.mark i a then (P.after i).prob a else 0 := by
  rw [finish, onSet, flagged, sum_filter]

variable {p : Law W} {P : W → Path I A} {i : I} {τ ν : ℝ}

theorem Within.start_bound (w : Within p P i τ ν) :
    avg p (fun x => start (P x) i) ≤ τ := by
  rw [w.b.marginal]
  refine avg_le _ fun h hh => ?_
  simp only [split_start, w.fixed, avg_sum]
  calc
    _ ≤ ∑ a, (w.prior h).prob a * τ := by
      refine sum_le_sum fun a _ => ?_
      apply le_trans _ (mul_le_mul_of_nonneg_left (w.probability h hh a)
        ((w.prior h).nonneg a))
      unfold avg
      rw [mul_sum]
      refine sum_le_sum fun g _ => ?_
      dsimp only
      split <;> exact le_of_eq (by ring)
    _ = τ := by rw [← sum_mul, Law.total, one_mul]

theorem Within.finish_bound (w : Within p P i τ ν) :
    avg p (fun x => finish (P x) i) ≤ √(τ * ν) := by
  rw [w.b.marginal]
  refine avg_le _ fun h hh => ?_
  simp only [split_finish, avg_sum]
  calc
    _ ≤ ∑ a, (w.prior h).prob a * √(τ * ν) := by
      exact sum_le_sum fun a _ => restricted _ _ _ ((w.prior h).nonneg a)
        (w.probability h hh a) (w.moment h hh a)
    _ = √(τ * ν) := by rw [← sum_mul, Law.total, one_mul]

theorem start_nonneg (Q : Path I A) (i : I) : 0 ≤ start Q i :=
  sum_nonneg fun a _ => (Q.before i).nonneg a

theorem finish_nonneg (Q : Path I A) (i : I) : 0 ≤ finish Q i :=
  sum_nonneg fun a _ => (Q.after i).nonneg a

theorem second_nonneg (q r : Law A) : 0 ≤ second q r :=
  sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (r.nonneg a)

variable [Fintype I] {B : Budget I} {p₀ : Law A}

def risk (B : Budget I) (p₀ : Law A) (Q : Path I A) :=
  (second Q.final p₀ + second p₀ Q.final) / exp B.κ +
    (∑ i, (start Q i + finish Q i)) / B.η

theorem risk_nonneg (hη : 0 < B.η) (p₀ : Law A) (Q : Path I A) :
    0 ≤ risk B p₀ Q := add_nonneg (div_nonneg (add_nonneg (second_nonneg _ _) (second_nonneg _ _))
    (exp_pos _).le) (div_nonneg (sum_nonneg fun _ _ => add_nonneg (start_nonneg _ _) (finish_nonneg _ _)) hη.le)

theorem estimates (hη : 0 < B.η) (x : Run I A T E) (h : risk B p₀ x.path < 1) :
    Estimates B p₀ x := by
  have hc : second x.path.final p₀ + second p₀ x.path.final ≤ exp B.κ := by
    refine (div_le_one (exp_pos _)).mp (le_trans ?_ h.le)
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => add_nonneg (start_nonneg _ _) (finish_nonneg _ _)) hη.le)
  have hm : ∀ i, start x.path i + finish x.path i ≤ B.η := by
    intro i
    refine le_trans (single_le_sum (f := fun j => start x.path j + finish x.path j)
      (fun _ _ => add_nonneg (start_nonneg _ _) (finish_nonneg _ _)) (mem_univ i)) ?_
    refine (div_le_one hη).mp (le_trans ?_ h.le)
    exact le_add_of_nonneg_left (div_nonneg (add_nonneg (second_nonneg _ _)
      (second_nonneg _ _)) (exp_pos _).le)
  exact ⟨fun i => (le_add_of_nonneg_right (finish_nonneg x.path i)).trans (hm i),
    fun i => (le_add_of_nonneg_left (start_nonneg x.path i)).trans (hm i),
    (le_add_of_nonneg_right (second_nonneg _ _)).trans hc,
    (le_add_of_nonneg_left (second_nonneg _ _)).trans hc⟩

def cost (B : Budget I) (τ ν M : ℝ) :=
  (M + M) / exp B.κ + (Fintype.card I : ℝ) * (τ + √(τ * ν)) / B.η

theorem risk_bound (hη : 0 < B.η) (within : ∀ i, Within p P i τ ν) {M : ℝ}
    (forward : avg p (fun x => second (P x).final p₀) ≤ M)
    (reverse : avg p (fun x => second p₀ (P x).final) ≤ M) :
    avg p (fun x => risk B p₀ (P x)) ≤ cost B τ ν M := by
  simp only [risk, cost, avg_add, avg_div, avg_sum]
  refine add_le_add (div_le_div_of_nonneg_right (add_le_add forward reverse) (exp_pos _).le)
    (div_le_div_of_nonneg_right ?_ hη.le)
  have h := sum_le_sum (s := (univ : Finset I)) fun i _ => add_le_add (within i).start_bound (within i).finish_bound
  simpa only [sum_const, card_univ, nsmul_eq_mul] using h

variable [LinearOrder I] [Fintype U] {s : W → U} {σ : ℝ}

abbrev Charged := {c : Tag // c ≠ .rest}

theorem card_charged : Fintype.card Charged = 5 := by decide

def driftPrice (x y : Path I A) (δ : ℝ) :=
  ∑ j, ∑ c : Charged, hazard x y j c.1 δ

omit [Fintype I] [LinearOrder I] in
private theorem drift_nonneg (x : Path I A) (i : I) (S : Finset A) (δ : ℝ) :
    0 ≤ drift x i δ S := by
  unfold drift
  split <;> norm_num

omit [Fintype I] in
private theorem hazard_nonneg (x y : Path I A) (i : I) (c : Tag) (δ : ℝ) :
    0 ≤ hazard x y i c δ := add_nonneg (drift_nonneg _ _ _ _) (drift_nonneg _ _ _ _)

theorem driftPrice_nonneg (x y : Path I A) (δ : ℝ) : 0 ≤ driftPrice x y δ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hazard_nonneg _ _ _ _ _

omit [LinearOrder I] in
private theorem every_term {J : Type} [Fintype J] (f : I → J → ℝ)
    (nn : ∀ i j, 0 ≤ f i j) (h : (∑ i, ∑ j, f i j) < 1) (i : I) (j : J) :
    f i j < 1 := by
  have k := single_le_sum (f := fun a => ∑ b, f a b)
    (fun a _ => sum_nonneg fun b _ => nn a b) (mem_univ i)
  exact lt_of_le_of_lt ((single_le_sum (f := f i)
    (fun b _ => nn i b) (mem_univ j)).trans k) h

theorem driftPrice_good {x y : Path I A} {δ : ℝ} (h : driftPrice x y δ < 1) :
    Future x y δ := by
  intro j c hc
  have h1 := every_term (fun k (t : Charged) => hazard x y k t.1 δ)
    (fun k t => hazard_nonneg x y k t.1 δ) h j ⟨c, hc⟩
  change hazard x y j c δ < 1 at h1
  have one (w : Path I A) (hw : drift w j δ (bucket x y j c) < 1) :
      |onSet w.final (bucket x y j c) - onSet (w.after j) (bucket x y j c)| ≤ δ := by
    by_contra! hbad
    rw [drift, ite_eq_left hbad] at hw
    exact (lt_irrefl _ hw)
  exact ⟨one x (lt_of_le_of_lt (le_add_of_nonneg_right (drift_nonneg _ _ _ _)) h1),
    one y (lt_of_le_of_lt (le_add_of_nonneg_left (drift_nonneg _ _ _ _)) h1)⟩

structure After (p : Law W) (s : W → U) (P : W → Path I A) (i : I) (δ σ : ℝ) where
  b : Boundary p s
  known : Known b P i
  test : ∀ u, 0 < b.first.prob u → ∀ S : Finset A,
    avg b.last (fun g => drift (P (b.join u g)) i δ S) ≤ σ

theorem driftPrice_bound {δ : ℝ} (after : ∀ i, After p s P i δ σ) :
    pair p s (fun x y => driftPrice (P x) (P y) δ) ≤
      (Fintype.card I : ℝ) * (5 * (σ + σ)) := by
  simp only [driftPrice, pair_sum]
  have h := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    sum_le_sum (s := (univ : Finset Charged)) fun c _ =>
      hazard_bound (after i).b P i c.1 δ σ (after i).known (after i).test
  simpa only [sum_const, card_univ, nsmul_eq_mul, card_charged, Nat.cast_ofNat] using h

def raw (p : Law W) (s : W → U) (mark : W → Option I) (run : W → Run I A T E)
    (u : U) : Family W I A T E :=
  ⟨given p s u, mark, run⟩

def failed (B : Budget I) (p₀ : Law A) (mark : W → Option I) (run : W → Run I A T E)
    (x y : W) : ℝ :=
  if ¬ (Estimates B p₀ (run x) ∧ Estimates B p₀ (run y) ∧
      ∀ k, mark x = some k → mark y = some k →
        Future (run x).path (run y).path B.δ) then 1 else 0

theorem failure_eq (p : Law W) (s : W → U) (mark : W → Option I)
    (run : W → Run I A T E) :
    originalFailure (observed p s).prob (fun u => fiber B p₀ (raw p s mark run u)) =
      pair p s (failed B p₀ mark run) := by
  unfold originalFailure Fiber.originalBad pairMass pair avg
  refine sum_congr rfl fun u _ => congrArg _ ?_
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [fiber, raw, stable, failed, decide_eq_true_eq]
  by_cases e : Estimates B p₀ (run x) ∧ Estimates B p₀ (run y) ∧ ∀ (k : I), mark x = some k → mark y = some k → Future (run x).path (run y).path B.δ
  · simp [e]
  · simp [e]

omit [Fintype W] in
theorem failure_price (hη : 0 < B.η) (p₀ : Law A) (mark : W → Option I)
    (run : W → Run I A T E) (x y : W) :
    failed B p₀ mark run x y ≤ risk B p₀ (run x).path + risk B p₀ (run y).path +
      driftPrice (run x).path (run y).path B.δ := by
  have hx := risk_nonneg hη p₀ (run x).path
  have hy := risk_nonneg hη p₀ (run y).path
  have hd := driftPrice_nonneg (run x).path (run y).path B.δ
  unfold failed
  split
  · rename_i bad
    by_contra! h
    exact bad ⟨estimates hη _ (by linarith only [h, hy, hd]),
      estimates hη _ (by linarith only [h, hx, hd]),
      fun _ _ _ => driftPrice_good (by linarith only [h, hx, hy])⟩
  · exact add_nonneg (add_nonneg hx hy) hd

def loss (B : Budget I) (τ ν M σ : ℝ) :=
  cost B τ ν M + cost B τ ν M + (Fintype.card I : ℝ) * (5 * (σ + σ))

variable {M : ℝ} {mark : W → Option I} {run : W → Run I A T E}

theorem original_bound (hη : 0 < B.η)
    (within : ∀ j, Within p (fun x => (run x).path) j τ ν)
    (after : ∀ j, After p s (fun x => (run x).path) j B.δ σ)
    (forward : avg p (fun x => second (run x).path.final p₀) ≤ M)
    (reverse : avg p (fun x => second p₀ (run x).path.final) ≤ M) :
    originalFailure (observed p s).prob (fun u => fiber B p₀ (raw p s mark run u)) ≤
      loss B τ ν M σ := by
  rw [failure_eq]
  refine (pair_mono p s (failure_price hη p₀ mark run)).trans ?_
  rw [pair_add, pair_add]
  refine add_le_add (add_le_add ?_ ?_) (driftPrice_bound after)
  · rw [pair_left]
    exact risk_bound hη within forward reverse
  · rw [pair_swap, pair_left]
    exact risk_bound hη within forward reverse

theorem raw_support {x : W} {u : U} (hu : 0 < (observed p s).prob u)
    (hx : 0 < (given p s u).prob x) : 0 < p.prob x ∧ s x = u := by
  have h : 0 < cut p.prob s u x := (mul_pos hu hx).trans_eq (given_weight p s u x)
  unfold cut at h
  split at h
  · exact ⟨h, by assumption⟩
  · exact (lt_irrefl _ h).elim

variable [Fintype Z] [Fintype T] [Fintype Y] [DecidableEq Z] [DecidableEq T] [DecidableEq Y]

theorem transferred {z : A → Z} {read : E → A → Y} (r : U → I → A → ℝ)
    (h₀ : positive p₀) (hη : 0 < B.η)
    (stops : ∀ x, 0 < p.prob x → ∀ k, mark x = some k →
      Stopped B p₀ (r (s x)) z read k (run x))
    (within : ∀ j, Within p (fun x => (run x).path) j τ ν)
    (after : ∀ j, After p s (fun x => (run x).path) j B.δ σ)
    (forward : avg p (fun x => second (run x).path.final p₀) ≤ M)
    (reverse : avg p (fun x => second p₀ (run x).path.final) ≤ M) :
    Selection B p₀ z read (observed p s) (raw p s mark run)
      (2 * √((Fintype.card I : ℝ) * loss B τ ν M σ)) := by
  refine permanent _ _ r h₀ ?_ (original_bound hη within after forward reverse)
  intro u hu k x hx hmark
  obtain ⟨hp, rfl⟩ := raw_support hu hx
  exact stops x hp k hmark

end SampleCompression.TransferTail
end
