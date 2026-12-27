import Conjectures.SampleCompression.QuadraticBound.RealEdges
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching.Positive
open OneInclusion OneInclusion.Row

variable {n k d κ : ℕ} {p r K : ℝ}

def restrict (F : Row n → Prop) (f : Row n → ℝ) (x : Row n) : ℝ := by
  classical
  exact if F x then f x else 0

def mass (F : Row n → Prop) (f : Row n → ℝ) := total (restrict F f)

theorem mass_mono {F : Row n → Prop} {f g : Row n → ℝ}
    (h : ∀ x, F x → f x ≤ g x) : mass F f ≤ mass F g := by
  apply total_mono
  intro x
  by_cases hx : F x
  · simpa [restrict, hx] using h x hx
  · simp [restrict, hx]

theorem mass_add (F : Row n → Prop) (f g : Row n → ℝ) :
    mass F (fun x => f x + g x) = mass F f + mass F g := by
  unfold mass
  rw [← total_add]
  congr 1
  funext x
  by_cases hx : F x <;> simp [restrict, hx]

theorem mass_scale (F : Row n → Prop) (a : ℝ) (f : Row n → ℝ) :
    mass F (fun x => a * f x) = a * mass F f := by
  have scale (u : Row n → ℝ) : total (fun x => a * u x) = a * total u := by
    clear F f
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total_succ, total_succ u, ih (fun x => u (cons false x)),
        ih (fun x => u (cons true x)), mul_add]
  unfold mass
  rw [← scale]
  congr 1
  funext x
  by_cases hx : F x <;> simp [restrict, hx]

theorem mass_const (F : Row n → Prop) (a : ℝ) :
    mass F (fun _ => a) = a * vertices F := by
  have one : mass F (fun _ => 1) = (vertices F : ℝ) := by
    unfold mass vertices
    rw [← total_natCast]
    congr 1
    funext x
    by_cases hx : F x <;> simp [restrict, indicator, hx]
  simpa only [mul_one, one] using mass_scale F a (fun _ => 1)

theorem mass_indicator (F G : Row n → Prop) [DecidablePred G] :
    mass F (fun x => if G x then 1 else 0) =
      (vertices (fun x => F x ∧ G x) : ℝ) := by
  unfold mass vertices
  rw [← total_natCast]
  congr 1
  funext x
  by_cases hx : F x <;> by_cases hg : G x <;> simp [restrict, indicator, hx, hg]

theorem mass_split (F : Row (n+1) → Prop) (f : Row (n+1) → ℝ) :
    mass F f = mass (branch F false) (slice f false) + mass (branch F true) (slice f true) := by
  unfold mass
  rw [total_succ]
  rfl

theorem mass_swap (F : Row n → Prop) (G : Row k → Prop) (f : Row n → Row k → ℝ) :
    mass F (fun x => mass G (f x)) = mass G (fun y => mass F (fun x => f x y)) := by
  induction n with
  | zero =>
    by_cases h : F nil
    · simp [mass, total, restrict, h]
    · simp [mass, total, restrict, h]
      change 0 = mass G (fun _ => 0)
      rw [mass_const, zero_mul]
  | succ n ih =>
    rw [mass_split]
    unfold slice
    dsimp only
    rw [ih _ (fun x => f (cons false x)), ih _ (fun x => f (cons true x)), ← mass_add]
    congr 1

theorem expect_mass (F : Row n → Prop) (f : Row n → Row k → ℝ) (p : ℝ) :
    expect p (fun s => mass F (fun x => f x s)) =
    mass F (fun x => expect p (f x)) := by
  unfold mass
  rw [expect_total p (fun s => restrict F (fun x => f x s))]
  congr 1
  funext x
  by_cases hx : F x <;> simp [restrict, hx, expect_const]

theorem positive_vertices {F : Row n → Prop} {x : Row n} (hx : F x) :
    0 < vertices F := by
  induction n with
  | zero =>
    cases x
    simp [vertices, total, indicator, hx]
  | succ n ih =>
    rw [vertices_split]
    cases x with
    | cons b x =>
      cases b
      · have := ih (F := branch F false) (x := x) hx
        omega
      · have := ih (F := branch F true) (x := x) hx
        omega

theorem mass_project_le (P : Projection n k) (F : Row n → Prop)
    (f : Row k → ℝ) (hf : ∀ y, 0 ≤ f y) :
    mass (P.project F) f ≤ mass F (fun x => f (P.read x)) := by
  induction P with
  | done =>
    rw [empty_projection]
    exact mass_mono (fun x _ => by cases x; exact le_rfl)
  | keep P ih =>
    rw [mass_split, Projection.read_branch, Projection.read_branch, mass_split F]
    exact add_le_add
      (ih (branch F false) (slice f false) (fun y => hf (cons false y)))
      (ih (branch F true) (slice f true) (fun y => hf (cons true y)))
  | skip P ih =>
    rw [Projection.project_skip, Projection.project_union, mass_split F]
    apply le_trans _ (add_le_add (ih (branch F false) f hf) (ih (branch F true) f hf))
    unfold mass
    rw [← total_add]
    apply total_mono
    intro y
    by_cases h₀ : P.project (branch F false) y <;>
      by_cases h₁ : P.project (branch F true) y <;>
      simp [restrict, union, h₀, h₁, hf y]

theorem vc_subfamily {F G : Row n → Prop} (h : VCAtMost F d) (sub : ∀ x, G x → F x) :
    VCAtMost G d := by
  intro s hs
  apply h s
  intro y
  obtain ⟨x, hx, ha⟩ := hs y
  exact ⟨x, sub x hx, ha⟩

theorem size_read (P : Projection n k) (x : Row n) : size (P.read x) ≤ size x := by
  induction P with
  | done => cases x; exact le_rfl
  | skip P ih =>
    cases x with
    | cons b x =>
      simpa only [Projection.read, size] using
        (ih x).trans (Nat.le_add_right (size x) (if b then 1 else 0))
  | keep P ih =>
    cases x with
    | cons b x =>
      simp only [Projection.read, size]
      exact Nat.add_le_add_right (ih x) _

theorem contained_count (F : Row n → Prop) (z : Row n) :
    vertices (fun x => F x ∧ miss x z = 0) ≤ vertices ((selected z).project F) := by
  induction z with
  | nil =>
    change vertices _ ≤ vertices (Projection.done.project F)
    rw [empty_projection]
    exact vertices_mono _ _ fun _ hx => hx.1
  | @cons n b z ih =>
    cases b
    · have hzero : vertices (branch (fun x => F x ∧ miss x (cons false z) = 0) true) = 0 := by
        unfold vertices
        rw [show indicator (branch (fun x => F x ∧ miss x (cons false z) = 0) true) =
              fun _ => 0 by funext x; simp [indicator, branch, miss]]
        exact total_zero
      change vertices _ ≤ vertices ((Projection.skip (selected z)).project F)
      rw [vertices_split, hzero, Nat.add_zero, Projection.project_skip]
      apply le_trans _ (ih _)
      apply vertices_mono
      intro x hx
      exact ⟨Or.inl hx.1, by simpa [miss] using hx.2⟩
    · change vertices _ ≤ vertices ((Projection.keep (selected z)).project F)
      rw [vertices_split, vertices_split ((Projection.keep (selected z)).project F),
        Projection.read_branch, Projection.read_branch]
      simpa only [branch, miss, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] using! Nat.add_le_add (ih (branch F false)) (ih (branch F true))

private theorem sauer_budget {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (F : Row n → Prop) (offset : ℕ)
    (h : ∀ s, Shatters F s → size s + offset ≤ d) :
    x^d * (vertices F : ℝ) ≤ x^offset * (1+x)^n := by
  induction n generalizing offset with
  | zero =>
    by_cases he : F nil
    · have hs : Shatters F nil := by
        intro y
        cases y
        exact ⟨nil, he, trivial⟩
      have ho : offset ≤ d := by simpa [size] using h nil hs
      simpa [vertices, total, indicator, he] using pow_le_pow_of_le_one hx hx' ho
    · simp [vertices, total, indicator, he]
      positivity
  | succ n ih =>
    let U := union (branch F false) (branch F true)
    let I := inter (branch F false) (branch F true)
    have hu : ∀ s, Shatters U s → size s + offset ≤ d := by
      intro s hs
      simpa [size] using h _ (shatters_union F s hs)
    have hi : ∀ s, Shatters I s → size s + (offset+1) ≤ d := by
      intro s hs
      have h' := h _ (shatters_inter F s hs)
      simp only [size, ↓reduceIte] at h'
      omega
    have vu : vertices F = vertices U + vertices I := by
      rw [vertices_union_inter, vertices_split]
    rw [vu, Nat.cast_add, mul_add]
    refine (add_le_add (ih U offset hu) (ih I (offset+1) hi)).trans ?_
    rw [pow_succ, pow_succ]
    exact le_of_eq (by ring)

theorem sauer_weighted {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (F : Row n → Prop) (h : VCAtMost F d) :
    x^d * (vertices F : ℝ) ≤ (1+x)^n := by
  simpa only [pow_zero, one_mul] using
    sauer_budget (d := d) hx hx' F 0 (by simpa [VCAtMost] using h)

def base (d κ : ℕ) : ℝ := Real.exp 1 * (1 + (κ : ℝ) / d)

theorem sauer (hd : 0 < d) (hn : n ≤ κ) (F : Row n → Prop) (h : VCAtMost F d) :
    (vertices F : ℝ) ≤ (base d κ)^d := by
  let x := (d : ℝ) / ((d : ℝ) + κ)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hden : (0 : ℝ) < (d : ℝ) + κ := by positivity
  have hx : 0 < x := div_pos hd' hden
  have hx' : x ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hnx : (n : ℝ) * x ≤ d := by
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ hden]
    have hnk : (n : ℝ) ≤ κ := Nat.cast_le.mpr hn
    nlinarith [mul_le_mul_of_nonneg_right hnk hd'.le, sq_nonneg (d : ℝ)]
  have hbx : x * base d κ = Real.exp 1 := by
    unfold x base
    field_simp
  apply le_of_mul_le_mul_left _ (pow_pos hx d)
  rw [← mul_pow, hbx, ← Real.exp_nat_mul, mul_one]
  refine (sauer_weighted hx.le hx' F h).trans ?_
  calc
    _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity)
      (by simpa [add_comm] using Real.add_one_le_exp x) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp d := Real.exp_le_exp.mpr hnx

lemma base_two (d κ : ℕ) : 2 ≤ base d κ := by
  have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h' : 0 ≤ (κ : ℝ) / d := by positivity
  unfold base
  exact h.trans (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith))

lemma miss_self (x : Row n) : miss x x = 0 := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [miss, ih]

def extensions (F : Row n → Prop) (P : Projection n k) (y : Row k) : ℕ :=
  vertices (fun w => F w ∧ miss y (P.read w) = 0)

def compatible (s x w : Row n) : Prop :=
  miss ((selected s).read x) ((selected s).read w) = 0

def candidates (F : Row n → Prop) (x s : Row n) : ℕ :=
  extensions F (selected s) ((selected s).read x)

def score (F : Row n → Prop) (x s : Row n) : ℝ := 1 / (candidates F x s : ℝ)

theorem candidates_eq (F : Row n → Prop) (x s : Row n) :
    candidates F x s = vertices (fun y => F y ∧ compatible s x y) := rfl

theorem extensions_pos (F : Row n → Prop) (P : Projection n k) {y : Row k}
    (hy : P.project F y) : (0 : ℝ) < extensions F P y := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact Nat.cast_pos.mpr (positive_vertices (x := x) ⟨hx, miss_self _⟩)

theorem candidates_pos (F : Row n → Prop) {x : Row n} (hx : F x) (s : Row n) :
    (0 : ℝ) < candidates F x s :=
  extensions_pos F (selected s) ⟨x, hx, rfl⟩

theorem score_pos (F : Row n → Prop) {x : Row n} (hx : F x) (s : Row n) :
    0 < score F x s :=
  one_div_pos.mpr (candidates_pos F hx s)

theorem score_le_one (F : Row n → Prop) {x : Row n} (hx : F x) (s : Row n) :
    score F x s ≤ 1 := by
  have h := candidates_pos F hx s
  rw [score, div_le_one h]
  exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h)

theorem extensions_total (hd : 0 < d) (F : Row n → Prop)
    (h : VCAtMost F d) (sparse : ∀ x, F x → size x ≤ κ) (P : Projection n k) :
    mass (P.project F) (fun y => (extensions F P y : ℝ)) ≤
      (base d κ)^d * vertices F := by
  let E := P.project F
  have hv := P.vc_project F d h
  let f (y : Row k) (w : Row n) : ℝ := if miss y (P.read w) = 0 then 1 else 0
  have hcount : (fun y => (extensions F P y : ℝ)) = fun y => mass F (f y) := by
    funext y
    exact (mass_indicator F (fun w => miss y (P.read w) = 0)).symm
  rw [hcount, mass_swap E F f, ← mass_const]
  apply mass_mono
  intro w hw
  let z := P.read w
  have hz : size z ≤ κ := (size_read P w).trans (sparse w hw)
  change mass E (fun y => if miss y z = 0 then 1 else 0) ≤ _
  rw [mass_indicator E (fun y => miss y z = 0)]
  exact (Nat.cast_le.mpr (contained_count E z)).trans
    (sauer hd hz _ ((selected z).vc_project E d hv))

theorem reciprocal_sum (E : Row k → Prop) (L : Row k → ℝ) (hL : ∀ y, E y → 0 < L y)
    {D : ℝ} (hD : 0 < D) (bound : mass E L ≤ D) :
    (vertices E : ℝ)^2 ≤ D * mass E (fun y => 1 / L y) := by
  let r : ℝ := vertices E
  have step : mass E (fun _ => 2*r*D) ≤
      mass E (fun y => D^2 * (1 / L y) + r^2 * L y) := by
    apply mass_mono
    intro y hy
    have hpos := hL y hy
    field_simp
    linarith [sq_nonneg (D - r * L y)]
  rw [mass_const, mass_add, mass_scale, mass_scale] at step
  have h₂ := mul_le_mul_of_nonneg_left bound (sq_nonneg r)
  unfold r at step h₂
  apply le_of_mul_le_mul_left _ hD
  linarith only [step, h₂]

theorem positive_count (hd : 0 < d) (F : Row n → Prop) (hF : 0 < vertices F)
    (h : VCAtMost F d) (sparse : ∀ x, F x → size x ≤ κ) (s : Row n) :
    (traceCount F s : ℝ)^2 ≤
    ((base d κ)^d * (vertices F : ℝ)) * mass F (fun x => score F x s) := by
  let P := selected s
  have hb : 0 < base d κ := lt_of_lt_of_le (by norm_num) (base_two d κ)
  have hD : 0 < (base d κ)^d * (vertices F : ℝ) := by positivity
  have hr := reciprocal_sum (P.project F) (fun y => (extensions F P y : ℝ))
    (fun _ hy => extensions_pos F P hy) hD (extensions_total hd F h sparse P)
  exact hr.trans (mul_le_mul_of_nonneg_left
    (mass_project_le P F (fun y => 1 / (extensions F P y : ℝ)) (fun _ => by positivity)) hD.le)

theorem positive_average (hd : 0 < d) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (F : Row n → Prop) (hF : 0 < vertices F) (h : VCAtMost F d)
    (sparse : ∀ x, F x → size x ≤ κ) :
    (p^(2*d) / (base d κ)^d) * (vertices F : ℝ) ≤
      mass F (fun x => expect p (score F x)) := by
  have hb : 0 < base d κ := lt_of_lt_of_le (by norm_num) (base_two d κ)
  have hk := pow_pos hb d
  have h' := (projection_second_moment hp hp' F h).trans
    (expect_mono hp hp' (positive_count hd F hF h sparse))
  rw [expect_scale, expect_mass F (score F)] at h'
  apply le_of_mul_le_mul_left _ (mul_pos hk (Nat.cast_pos.mpr hF))
  exact le_trans (by field_simp; exact le_of_eq (by ring)) h'

structure Design where
  d : ℕ
  κ : ℕ
  p : ℝ
  hd : 0 < d
  hp : 0 < p
  hp' : p ≤ 1

namespace Design
variable (A : Design)

def rare := (A.p / base A.d A.κ)^2
def density := A.rare^(2*A.d) / (base A.d A.κ)^A.d
def limit := 2 / A.density^2

theorem base_pos : 0 < base A.d A.κ := lt_of_lt_of_le (by norm_num) (base_two _ _)

theorem rare_pos : 0 < A.rare := pow_pos (div_pos A.hp A.base_pos) _

theorem rare_lt : A.rare < A.p := by
  let b := base A.d A.κ
  have hb : 1 < b := lt_of_lt_of_le (by norm_num) (base_two _ _)
  have h₁ : A.p / b < A.p := div_lt_self A.hp hb
  have h₂ : A.p / b ≤ 1 := h₁.le.trans A.hp'
  exact (pow_le_of_le_one (div_pos A.hp A.base_pos).le h₂ (by decide : (2 : ℕ) ≠ 0)).trans_lt h₁

theorem density_pos : 0 < A.density := div_pos (pow_pos A.rare_pos _) (pow_pos A.base_pos _)

theorem density_le : A.density ≤ 1 := by
  unfold density
  rw [div_le_one (pow_pos A.base_pos _)]
  exact (pow_le_one₀ A.rare_pos.le (A.rare_lt.le.trans A.hp')).trans
    (one_le_pow₀ (le_trans (by norm_num) (base_two _ _)))

theorem limit_pos : 0 < A.limit := div_pos (by norm_num) (pow_pos A.density_pos _)

theorem limit_bound : A.limit ≤ (A.p/A.rare)^(8*A.d) := by
  rw [limit, div_le_iff₀ (pow_pos A.density_pos 2)]
  have h : (A.p/A.rare)^(8*A.d) * A.density^2 = ((base A.d A.κ)^6)^A.d := by
    let b := base A.d A.κ
    have hb : 0 < b := A.base_pos
    have hp := A.hp
    have hl : (A.p/A.rare)^8 * (A.rare^2 / b)^2 = b^6 := by
      change (A.p / (A.p/b)^2)^8 * (((A.p/b)^2)^2 / b)^2 = b^6
      field_simp
    unfold density
    rw [pow_mul, pow_mul, ← div_pow, ← pow_mul (A.rare^2 / base A.d A.κ), mul_comm A.d 2, pow_mul, ← mul_pow]
    exact congrArg (fun t => t^A.d) hl
  rw [h, ← pow_mul]
  have hb := base_two A.d A.κ
  exact hb.trans (le_self_pow₀ (by linarith : 1 ≤ base A.d A.κ) (by have := A.hd; omega))

def weak (F : Row n → Prop) (x : Row n) : Prop :=
  expect A.rare (score F x) < A.density / 2

def residual (F : Row n → Prop) : ℕ → Row n → Prop
  | 0 => F
  | j+1 => fun x => residual F j x ∧ A.weak (residual F j) x

theorem residual_sub (F : Row n → Prop) (j : ℕ) :
    ∀ x, A.residual F j x → F x := by
  induction j with
  | zero => exact fun _ hx => hx
  | succ j ih => exact fun x hx => ih x hx.1

theorem contraction (F : Row n → Prop) (h : VCAtMost F A.d)
    (sparse : ∀ x, F x → size x ≤ A.κ) :
    (vertices (fun x => F x ∧ A.weak F x) : ℝ) ≤
      (1 - A.density / 2) * vertices F := by
  classical
  let g := fun x => expect A.rare (score F x)
  let bad := fun x => if A.weak F x then (1 : ℝ) else 0
  by_cases hF : 0 < vertices F
  · have hav : A.density * (vertices F : ℝ) ≤ mass F g :=
      positive_average A.hd A.rare_pos.le (A.rare_lt.le.trans A.hp') F hF h sparse
    have hub : mass F (fun x => g x + bad x) ≤ mass F (fun _ => 1 + A.density / 2) := by
      apply mass_mono
      intro x hx
      by_cases hw : A.weak F x
      · have h' : g x < A.density / 2 := hw
        simp only [bad, ite_eq_left hw]
        linarith
      · have h' : g x ≤ 1 := by
          have hu := expect_mono A.rare_pos.le (A.rare_lt.le.trans A.hp')
            (f := score F x) (g := fun _ => 1) (score_le_one F hx)
          rwa [expect_const] at hu
        simp only [bad, ite_eq_right hw]
        linarith [A.density_pos]
    rw [mass_add, mass_const] at hub
    unfold bad at hub
    rw [mass_indicator F (A.weak F)] at hub
    linarith
  · have hu := vertices_mono (fun x => F x ∧ A.weak F x) F (fun _ h => h.1)
    rw [show vertices (fun x => F x ∧ A.weak F x) = 0 by omega,
        show vertices F = 0 by omega]
    simp

theorem residual_bound (F : Row n → Prop) (h : VCAtMost F A.d)
    (sparse : ∀ x, F x → size x ≤ A.κ) (j : ℕ) :
    (vertices (A.residual F j) : ℝ) ≤ (1 - A.density / 2)^j * vertices F := by
  induction j with
  | zero => simp [residual]
  | succ j ih =>
    have hsub := A.residual_sub F j
    have hc := A.contraction _ (vc_subfamily h hsub) (fun x hx => sparse x (hsub x hx))
    rw [pow_succ', mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left ih (by linarith [A.density_le]))

def depth (n : ℕ) := ⌈((n : ℝ) * Real.log 2) / (A.density / 2)⌉₊ + 1

theorem residual_end (F : Row n → Prop) (h : VCAtMost F A.d)
    (sparse : ∀ x, F x → size x ≤ A.κ) (x : Row n) :
    ¬ A.residual F (A.depth n) x := by
  have hcard : (vertices F : ℝ) ≤ 2^n := by
    clear h sparse x
    induction n with
    | zero =>
      by_cases hx : F nil <;> simp [vertices, total, indicator, hx]
    | succ n ih =>
      rw [vertices_split, Nat.cast_add, pow_succ]
      linarith [ih (branch F false), ih (branch F true)]
  let l := A.depth n
  let a := A.density / 2
  have ha : 0 < a := half_pos A.density_pos
  have h₁ : (n : ℝ) * Real.log 2 < (l : ℝ) * a := by
    rw [← div_lt_iff₀ ha]
    exact (Nat.le_ceil _).trans_lt (by
      change (⌈((n : ℝ) * Real.log 2) / a⌉₊ : ℝ) <
        ((⌈((n : ℝ) * Real.log 2) / a⌉₊ + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one]
      exact lt_add_one _)
  have hb : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have hc : 0 ≤ 1 - a := by unfold a; linarith [A.density_le]
  have hlast : (vertices (A.residual F l) : ℝ) < 1 := by
    calc
      _ ≤ (1 - a)^l * (vertices F : ℝ) := A.residual_bound F h sparse l
      _ ≤ (Real.exp (-a))^l * 2^n :=
        mul_le_mul (pow_le_pow_left₀ hc hb _) hcard (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp ((l : ℝ) * (-a) + n * Real.log 2) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  intro hx
  have hv : 1 ≤ vertices (A.residual F l) := positive_vertices hx
  exact hlast.not_ge (Nat.one_le_cast.mpr hv)

def Eligible (F : Row n → Prop) (x : Row n) (j : ℕ) : Prop :=
  j < A.depth n ∧ A.residual F j x ∧
    A.density / 2 ≤ expect A.rare (score (A.residual F j) x)

theorem layer_exists (F : Row n → Prop) (h : VCAtMost F A.d)
    (sparse : ∀ x, F x → size x ≤ A.κ) (x : Row n) (hx : F x) :
    ∃ j, A.Eligible F x j := by
  by_contra hn
  have persist (j : ℕ) (hj : j ≤ A.depth n) : A.residual F j x := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      have hxj := ih (by omega)
      refine ⟨hxj, ?_⟩
      unfold weak
      exact lt_of_not_ge fun hc => hn ⟨j, hj, hxj, hc⟩
  exact A.residual_end F h sparse x (persist _ le_rfl)

end Design

def joinMask : {n : ℕ} → Row n → Row n → Row n
  | 0, nil, nil => nil
  | _+1, cons a s, cons b t => cons (a || b) (joinMask s t)

def extra : {n : ℕ} → Row n → Row n → Row n → Row n
  | 0, nil, nil, nil => nil
  | _+1, cons a x, cons b s, cons c g => cons (a && b && !c) (extra x s g)

theorem extra_spec (x s g : Row n) :
    miss (extra x s g) x = 0 ∧ miss (extra x s g) g = size (extra x s g) ∧
    size (extra x s g) ≤ miss s g := by
  induction x with
  | nil => cases s; cases g; exact ⟨rfl, rfl, le_rfl⟩
  | cons a x ih =>
    cases s with
    | cons b s =>
      cases g with
      | cons c g =>
        obtain ⟨h₁, h₂, h₃⟩ := ih s g
        cases a <;> cases b <;> cases c <;> simp [extra, miss, size, h₁, h₂, h₃]
        omega

theorem compatible_cons (a b c : Bool) (s x y : Row n) :
    compatible (cons a s) (cons b x) (cons c y) ↔
      (a = true → b = true → c = true) ∧ compatible s x y := by
  cases a
  · change compatible s x y ↔ _
    simp
  · change miss (cons b ((selected s).read x)) (cons c ((selected s).read y)) = 0 ↔ _
    cases b <;> cases c <;> simp [compatible, miss]

theorem extra_compatible (x s g y : Row n)
    (h : compatible (joinMask g (extra x s g)) x y) : compatible s x y := by
  induction x with
  | nil => cases s; cases y; rfl
  | cons a x ih =>
    cases s with
    | cons b s =>
      cases g with
      | cons c g =>
        cases y with
        | cons e y =>
          rw [extra, joinMask, compatible_cons] at h
          rw [compatible_cons]
          refine ⟨?_, ih s g y h.2⟩
          intro hb ha
          exact h.1 (by cases c <;> simp [ha, hb]) ha

theorem extra_count (F : Row n → Prop) (x s g : Row n) :
    candidates F x (joinMask g (extra x s g)) ≤ candidates F x s :=
  vertices_mono _ _ fun y hy => ⟨hy.1, extra_compatible x s g y hy.2⟩

namespace Design
variable (A : Design)

def cost (F : Row n → Prop) (x g : Row n) :=
  1 / peak (fun s => (A.rare / A.p)^miss s g * score F x s)

theorem cost_mean (F : Row n → Prop) (x : Row n) (hx : F x)
    (hav : A.density / 2 ≤ expect A.rare (score F x)) :
    expect A.p (A.cost F x) ≤ 2 / A.density := by
  have ret := retention_comparison A.rare_pos A.rare_lt.le A.hp' (score F x) (score_pos F hx)
  apply ret.trans
  have hh := one_div_le_one_div_of_le (half_pos A.density_pos) hav
  rwa [one_div_div] at hh

theorem cost_pos (F : Row n → Prop) (x : Row n) (hx : F x) (g : Row n) :
    0 < A.cost F x g := by
  let f (s : Row n) := (A.rare / A.p)^miss s g * score F x s
  have h : 0 < f g := mul_pos (pow_pos (div_pos A.rare_pos A.hp) _) (score_pos F hx g)
  exact one_div_pos.mpr (h.trans_le (le_peak f g))

def badBit (F : Row n → Prop) (x g : Row n) : ℝ :=
  if A.limit < A.cost F x g then 1 else 0

theorem bad_mean (F : Row n → Prop) (x : Row n) (hx : F x)
    (hav : A.density / 2 ≤ expect A.rare (score F x)) :
    expect A.p (A.badBit F x) ≤ A.density := by
  have hm : expect A.p (fun g => A.limit * A.badBit F x g) ≤ expect A.p (A.cost F x) := by
    apply expect_mono A.hp.le A.hp'
    intro g
    unfold badBit
    split
    next h => simpa only [mul_one] using h.le
    next => simpa only [mul_zero] using (A.cost_pos F x hx g).le
  rw [expect_scale] at hm
  apply le_of_mul_le_mul_left _ A.limit_pos
  apply (hm.trans (A.cost_mean F x hx hav)).trans
  unfold limit
  have h := A.density_pos
  exact le_of_eq (by field_simp)

def Certificate (F : Row n → Prop) (x g t : Row n) : Prop :=
  miss t x = 0 ∧ miss t g = size t ∧ size t ≤ 8*A.d ∧
    (candidates F x (joinMask g t) : ℝ) ≤ A.limit

theorem certificate_of_cost (F : Row n → Prop) (x g : Row n) (hx : F x)
    (hc : A.cost F x g ≤ A.limit) : ∃ t, A.Certificate F x g t := by
  let q := A.p / A.rare
  have hq : 1 < q := (one_lt_div A.rare_pos).mpr A.rare_lt
  have hq' : 0 < q := zero_lt_one.trans hq
  obtain ⟨s, hs⟩ := peak_attained (fun s => (A.rare/A.p)^miss s g * score F x s)
  have hcost : A.cost F x g = q^(miss s g) * (candidates F x s : ℝ) := by
    rw [cost, hs, score, one_div, mul_inv, ← inv_pow, inv_div, one_div, inv_inv]
  rw [hcost] at hc
  have hcand : 1 ≤ (candidates F x s : ℝ) :=
    Nat.one_le_cast.mpr (Nat.cast_pos.mp (candidates_pos F hx s))
  have hpow : q^(miss s g) ≤ q^(8*A.d) :=
    (le_mul_of_one_le_right (pow_pos hq' _).le hcand).trans (hc.trans A.limit_bound)
  have hlen : miss s g ≤ 8*A.d := (pow_le_pow_iff_right₀ hq).mp hpow
  have hlist : (candidates F x s : ℝ) ≤ A.limit :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq.le)).trans hc
  obtain ⟨h₁, h₂, h₃⟩ := extra_spec x s g
  exact ⟨extra x s g, h₁, h₂, h₃.trans hlen,
    (Nat.cast_le.mpr (extra_count F x s g)).trans hlist⟩

end Design

theorem expect_size (p : ℝ) (n : ℕ) :
    expect p (n := n) (fun g => (size g : ℝ)) = (n : ℝ) * p := by
  induction n with
  | zero => simp [expect, size]
  | succ n ih =>
    rw [expect]
    simp only [size, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.cast_add, Nat.cast_one]
    rw [expect_add, expect_const, ih]
    unfold mix
    ring

theorem exists_le_expect (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Row n → ℝ) :
    ∃ g, f g ≤ expect p f := by
  obtain ⟨g, hg⟩ := peak_attained (fun x => -f x)
  have hmin (x : Row n) : f g ≤ f x := by
    have h := le_peak (fun x => -f x) x
    rw [hg] at h
    exact neg_le_neg_iff.mp h
  have h := expect_mono hp hp' (f := fun _ => f g) (g := f) hmin
  rw [expect_const] at h
  exact ⟨g, h⟩

variable {ι : Type*}

theorem expect_finset (p : ℝ) (I : Finset ι) (f : ι → Row n → ℝ) :
    expect p (fun g => ∑ i ∈ I, f i g) = ∑ i ∈ I, expect p (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expect]
    rw [ih (fun i g => f i (cons false g)), ih (fun i g => f i (cons true g))]
    simp only [mix, Finset.mul_sum, Finset.sum_add_distrib]

namespace Design
variable {A : Design}

structure Entry (A : Design) (n : ℕ) where
  F : Row n → Prop
  vc : VCAtMost F A.d
  sparse : ∀ x, F x → size x ≤ A.κ
  x : Row n
  hx : F x

namespace Entry

def layer (e : A.Entry n) : ℕ := (A.layer_exists e.F e.vc e.sparse e.x e.hx).choose

def family (e : A.Entry n) := A.residual e.F e.layer

theorem layer_spec (e : A.Entry n) : A.Eligible e.F e.x e.layer :=
  (A.layer_exists e.F e.vc e.sparse e.x e.hx).choose_spec

theorem member (e : A.Entry n) : e.family e.x := e.layer_spec.2.1

def failed (e : A.Entry n) := A.badBit e.family e.x

theorem failure_bound (e : A.Entry n) : expect A.p e.failed ≤ A.density :=
  A.bad_mean e.family e.x e.member e.layer_spec.2.2

theorem certificate (e : A.Entry n) {g : Row n} (hg : e.failed g = 0) :
    ∃ t, A.Certificate e.family e.x g t := by
  apply A.certificate_of_cost e.family e.x g e.member
  by_contra! h
  simp [failed, badBit, h] at hg

end Entry

theorem common_table (I : Finset ι) (e : ι → A.Entry n) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (m : ℕ) (hm : 0 < m) (hsize : (n : ℝ) * A.p ≤ m / 4) :
    ∃ g : Row n, size g ≤ m ∧
      ∑ i ∈ I, w i * (e i).failed g ≤ 2 * A.density * ∑ i ∈ I, w i := by
  let W := ∑ i ∈ I, w i
  let B (g : Row n) := ∑ i ∈ I, w i * (e i).failed g
  have hW : 0 ≤ W := Finset.sum_nonneg hw
  have hB (g : Row n) : 0 ≤ B g := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) ?_
    unfold Entry.failed badBit
    split <;> norm_num
  have hb : expect A.p B ≤ A.density * W := by
    unfold B W
    rw [expect_finset A.p I (fun i g => w i * (e i).failed g), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [expect_scale, mul_comm A.density]
    exact mul_le_mul_of_nonneg_left (e i).failure_bound (hw i hi)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hz : W = 0
  · obtain ⟨g, hg⟩ := exists_le_expect A.hp.le A.hp' (n := n) (fun g => (size g : ℝ))
    rw [expect_size] at hg
    refine ⟨g, Nat.cast_le.mp (hg.trans (by linarith : (n : ℝ)*A.p ≤ (m : ℝ))), ?_⟩
    have hBW : B g ≤ W := by
      refine Finset.sum_le_sum fun i hi => mul_le_of_le_one_right (hw i hi) ?_
      unfold Entry.failed badBit
      split <;> norm_num
    change B g ≤ 2 * A.density * W
    rw [hz, mul_zero]
    exact hBW.trans_eq hz
  have hD : 0 < A.density * W := mul_pos A.density_pos (lt_of_le_of_ne hW (Ne.symm hz))
  let c := A.density * W
  obtain ⟨g, hg⟩ := exists_le_expect A.hp.le A.hp'
    (fun g => 2*c * (size g : ℝ) + (m : ℝ) * B g)
  rw [expect_add, expect_scale, expect_scale, expect_size] at hg
  have hu : 2*c * (size g : ℝ) + (m : ℝ) * B g ≤ 2*c * (m : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hsize (show 0 ≤ c from hD.le)
    have h₂ := mul_le_mul_of_nonneg_left hb hm'.le
    unfold c at *
    linarith only [h₁, h₂, hg, mul_pos hm' hD]
  refine ⟨g, (Nat.cast_le (α := ℝ)).mp ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 2*c from mul_pos (by norm_num) hD)
    exact (le_add_of_nonneg_right (mul_nonneg hm'.le (hB g))).trans hu
  · change B g ≤ 2 * A.density * W
    apply le_of_mul_le_mul_left _ hm'
    have h₃ := mul_nonneg hD.le (Nat.cast_nonneg (α := ℝ) (size g))
    unfold c at hu
    linarith only [hu, h₃]

end Design

def rank : {n : ℕ} → (Row n → Prop) → Row n → ℕ
  | 0, _, nil => 0
  | _+1, F, cons false x => rank (branch F false) x
  | _+1, F, cons true x => vertices (branch F false) + rank (branch F true) x

theorem rank_lt (F : Row n → Prop) (x : Row n) (hx : F x) : rank F x < vertices F := by
  induction x with
  | nil => exact positive_vertices hx
  | cons b x ih =>
    rw [vertices_split]
    cases b
    · exact Nat.lt_of_lt_of_le (ih (branch F false) hx) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (ih (branch F true) hx) _

theorem rank_injective (F : Row n → Prop) (x y : Row n)
    (hx : F x) (hy : F y) (he : rank F x = rank F y) : x = y := by
  induction x with
  | nil => cases y; rfl
  | cons b x ih =>
    cases y with
    | cons c y =>
      cases b <;> cases c
      · exact congrArg (cons false) (ih (branch F false) y hx hy he)
      · have hlt := rank_lt (branch F false) x hx
        rw [rank, rank] at he
        omega
      · have hlt := rank_lt (branch F false) y hy
        rw [rank, rank] at he
        omega
      · exact congrArg (cons true)
          (ih (branch F true) y hx hy (Nat.add_left_cancel he))

def listFamily (F : Row n → Prop) (g x t : Row n) : Row n → Prop :=
  fun y => F y ∧ compatible g x y ∧ miss t y = 0

theorem list_sub (g x t y : Row n) (hg : compatible g x y) (ht : miss t y = 0) :
    compatible (joinMask g t) x y := by
  induction x with
  | nil => cases g; cases t; cases y; rfl
  | cons b x ih =>
    cases g with
    | cons a g =>
      cases t with
      | cons c t =>
        cases y with
        | cons e y =>
          rw [compatible_cons] at hg
          rw [miss, Nat.add_eq_zero_iff] at ht
          rw [joinMask, compatible_cons]
          refine ⟨?_, ih g t y hg.2 ht.1⟩
          intro hac hb
          rcases Bool.or_eq_true_iff.mp hac with ha|hc
          · exact hg.1 ha hb
          · cases e
            · simp [hc] at ht
            · rfl

theorem list_bound (F : Row n → Prop) (g x t : Row n) :
    vertices (listFamily F g x t) ≤ candidates F x (joinMask g t) :=
  vertices_mono _ _ fun y hy => ⟨hy.1, list_sub g x t y hy.2.1 hy.2.2⟩

theorem list_congr {g x y : Row n} (F : Row n → Prop) (t : Row n)
    (h : (selected g).read x = (selected g).read y) :
    listFamily F g x t = listFamily F g y t := by
  unfold listFamily compatible
  rw [h]

namespace Design.Entry

variable {A : Design}

def index (e : A.Entry n) (g t : Row n) := rank (listFamily e.family g e.x t) e.x

theorem list_member (e : A.Entry n) (g t : Row n) (ht : miss t e.x = 0) :
    listFamily e.family g e.x t e.x := ⟨e.member, miss_self _, ht⟩

theorem index_lt (e : A.Entry n) (g t : Row n)
    (hc : A.Certificate e.family e.x g t) : e.index g t < ⌊A.limit⌋₊ :=
  (rank_lt _ _ (e.list_member g t hc.1)).trans_le
    ((list_bound _ _ _ _).trans (Nat.le_floor hc.2.2.2))

theorem recover (e e' : A.Entry n) (g t : Row n)
    (hf : e.F = e'.F) (hl : e.layer = e'.layer)
    (hg : (selected g).read e.x = (selected g).read e'.x)
    (ht : miss t e.x = 0) (ht' : miss t e'.x = 0)
    (hi : e.index g t = e'.index g t) : e.x = e'.x := by
  have he : e.family = e'.family := by unfold family; rw [hf, hl]
  have he' : listFamily e.family g e.x t = listFamily e'.family g e'.x t := by
    rw [he, list_congr _ _ hg]
  have hm := e.list_member g t ht
  unfold index at hi
  rw [he'] at hm hi
  exact rank_injective _ _ _ hm (e'.list_member g t ht') hi

theorem success (e : A.Entry n) {g : Row n} (hg : e.failed g = 0) :
    ∃ t, miss t e.x = 0 ∧ miss t g = size t ∧ size t ≤ 8*A.d ∧
      (candidates e.family e.x (joinMask g t) : ℝ) ≤ A.limit ∧
      e.layer < A.depth n ∧ e.index g t < ⌊A.limit⌋₊ := by
  obtain ⟨t, ht⟩ := e.certificate hg
  exact ⟨t, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, e.layer_spec.1, e.index_lt _ _ ht⟩
end Design.Entry

def meetMask : {n : ℕ} → Row n → Row n → Row n
  | 0, nil, nil => nil
  | _+1, cons b x, cons c y => cons (b && c) (meetMask x y)

theorem read_meet (P : Projection n k) (x y : Row n) :
    P.read (meetMask x y) = meetMask (P.read x) (P.read y) := by
  induction P with
  | done => cases x; cases y; rfl
  | skip P ih => cases x; cases y; exact ih _ _
  | keep P ih => cases x; cases y; simp [meetMask, Projection.read, ih]

theorem size_of_inclusion (x t : Row n) (h : miss t x = 0) : size t ≤ size x := by
  induction x with
  | nil => cases t; exact le_rfl
  | cons a x ih =>
    cases t with
    | cons b t =>
      rw [miss, Nat.add_eq_zero_iff] at h
      rw [size, size]
      apply Nat.add_le_add (ih t h.1)
      cases a <;> cases b <;> simp_all

theorem selector_probability (x t : Row n) (h : miss t x = 0) (p : ℝ) :
    expect p (fun b => if meetMask x b = t then 1 else 0) =
      p^size t * (1-p)^(size x - size t) := by
  induction x with
  | nil =>
    cases t
    simp [meetMask, size, expect]
  | cons a x ih =>
    cases t with
    | cons c t =>
      rw [miss, Nat.add_eq_zero_iff] at h
      have hsub := size_of_inclusion x t h.1
      have hs : size x + 1 - size t = size x - size t + 1 := by omega
      have hi := ih t h.1
      cases a <;> cases c
      · simp [expect, meetMask, size, hi, mix]
        ring
      · simp at h
      · simp [expect, meetMask, size, hi, mix, expect_const, hs, pow_succ]
        ring
      · simp [expect, meetMask, size, hi, mix, expect_const, pow_succ]
        ring

def pairBit (R : Row n → Row n → Prop) (x t : Row n) : ℝ := by
  classical
  exact if R x t then 1 else 0

def pairCount (R : Row n → Row n → Prop) := total (fun x => total (pairBit R x))

theorem pairCount_mono {R S : Row n → Row n → Prop}
    (h : ∀ x t, R x t → S x t) : pairCount R ≤ pairCount S := by
  apply total_mono
  intro x
  apply total_mono
  intro t
  by_cases hr : R x t
  · simp [pairBit, hr, h x t hr]
  · simp [pairBit, hr]
    split <;> norm_num

theorem pairCount_ge_one (R : Row n → Row n → Prop) (x t : Row n) (h : R x t) :
    1 ≤ pairCount R := by
  have single := pairCount_mono (R := fun y s => x = y ∧ t = s) (S := R)
    (by rintro y s ⟨rfl,rfl⟩; exact h)
  apply le_trans _ single
  have e : pairBit (fun y s => x = y ∧ t = s) =
      fun y s => if x = y then (if t = s then 1 else 0) else 0 := by
    funext y s
    by_cases hxy : x = y <;> by_cases hts : t = s <;> simp [pairBit, hxy, hts]
  unfold pairCount
  rw [e]
  have eh (y : Row n) :
      total (fun s => if x = y then (if t = s then (1:ℝ) else 0) else 0) =
      if x = y then 1 else 0 := by
    by_cases hxy : x = y
    · simpa only [ite_eq_left hxy] using total_single t (fun _ => (1:ℝ))
    · simp [hxy, total_zero]
  simp only [eh]
  exact (total_single x (fun _ => (1:ℝ))).ge

theorem pairCount_all (n : ℕ) :
    pairCount (n := n) (fun x t => miss t x = 0) = 3^n := by
  induction n with
  | zero => simp [pairCount, total, pairBit, miss]
  | succ n ih =>
    let R := fun x t : Row n => miss t x = 0
    let S := fun x t : Row (n+1) => miss t x = 0
    have e₀ (x : Row n) : total (pairBit S (cons false x)) = total (pairBit R x) := by
      rw [total_succ]
      have h₁ : (fun t => pairBit S (cons false x) (cons true t)) = fun _ => 0 := by
        funext t
        simp [S, pairBit, miss]
      rw [h₁, total_zero, add_zero]
      rfl
    have e₁ (x : Row n) : total (pairBit S (cons true x)) =
        total (pairBit R x) + total (pairBit R x) := by
      rw [total_succ]
      rfl
    change total (fun x => total (pairBit S x)) = _
    rw [total_succ]
    simp only [e₀, e₁]
    rw [total_add (fun x => total (pairBit R x)) (fun x => total (pairBit R x))]
    change pairCount R + (pairCount R + pairCount R) = _
    change pairCount R = _ at ih
    rw [ih, pow_succ]
    ring

theorem total_scale_real (a : ℝ) (f : Row n → ℝ) :
    total (fun x => a * f x) = a * total f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ, total_succ f, ih (fun x => f (cons false x)),
      ih (fun x => f (cons true x)), mul_add]

def uncovered (R : Row n → Row n → Prop) (b : Row n) (x t : Row n) :=
  R x t ∧ meetMask x b ≠ t

theorem selector_step (R : Row n → Row n → Prop)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : ∀ x t, R x t → K ≤ expect p (fun b => if meetMask x b = t then 1 else 0)) :
    ∃ b, pairCount (uncovered R b) ≤ (1 - K) * pairCount R := by
  have hbit (x t : Row n) :
      expect p (fun b => pairBit (uncovered R b) x t) ≤ (1 - K) * pairBit R x t := by
    by_cases hr : R x t
    · have e : (fun b => pairBit (uncovered R b) x t) =
          fun b => 1 + (-1 : ℝ) * (if meetMask x b = t then 1 else 0) := by
        funext b
        by_cases he : meetMask x b = t <;> simp [uncovered, pairBit, hr, he]
      rw [e, expect_add, expect_const, expect_scale, show pairBit R x t = 1 by simp [pairBit, hr]]
      linarith [h x t hr]
    · simp [uncovered, pairBit, hr, expect_const]
  obtain ⟨b, hb⟩ := exists_le_expect hp hp' (fun b => pairCount (uncovered R b))
  refine ⟨b, hb.trans ?_⟩
  unfold pairCount
  rw [expect_total p (fun b x => total (pairBit (uncovered R b) x)), ← total_scale_real]
  apply total_mono
  intro x
  rw [expect_total p (fun b => pairBit (uncovered R b) x), ← total_scale_real]
  exact total_mono _ _ (hbit x)

theorem selector_cover (R : Row n → Row n → Prop) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hK : K ≤ 1)
    (h : ∀ x t, R x t → K ≤ expect p (fun b => if meetMask x b = t then 1 else 0))
    (L : ℕ) (hL : (1-K)^L * pairCount R < 1) :
    ∃ B : List (Row n), B.length = L ∧ ∀ x t, R x t → ∃ b ∈ B, meetMask x b = t := by
  induction L generalizing R with
  | zero =>
    rw [pow_zero, one_mul] at hL
    exact ⟨[], rfl, fun x t hr => False.elim (hL.not_ge (pairCount_ge_one R x t hr))⟩
  | succ L ih =>
    obtain ⟨b, hb⟩ := selector_step R hp hp' h
    have hnext : (1-K)^L * pairCount (uncovered R b) < 1 := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (pow_nonneg (sub_nonneg.mpr hK) _))
      rwa [← mul_assoc, ← pow_succ]
    obtain ⟨B, hB, hget⟩ := ih _ (fun x t hr => h x t hr.1) hnext
    refine ⟨b :: B, by simp [hB], ?_⟩
    intro x t hr
    by_cases he : meetMask x b = t
    · exact ⟨b, List.mem_cons_self, he⟩
    obtain ⟨b', hb', he'⟩ := hget x t ⟨hr, he⟩
    exact ⟨b', List.mem_cons_of_mem _ hb', he'⟩

namespace Design
variable (A : Design)

def selectorRate := 1 / (2 + (A.κ : ℝ) / A.d)
def hitRate := A.selectorRate^(8*A.d) * (1-A.selectorRate)^A.κ
def selectorLength (n : ℕ) := ⌈(1 + n * Real.log 3) / A.hitRate⌉₊

theorem rate_pos : 0 < A.selectorRate := by unfold selectorRate; positivity

theorem rate_lt_one : A.selectorRate < 1 := by
  have h : 0 ≤ (A.κ : ℝ) / A.d := by positivity
  exact (div_lt_one (by positivity : 0 < 2 + (A.κ : ℝ) / A.d)).mpr (by linarith)

theorem hit_pos : 0 < A.hitRate :=
  mul_pos (pow_pos A.rate_pos _) (pow_pos (sub_pos.mpr A.rate_lt_one) _)

theorem hit_le_one : A.hitRate ≤ 1 :=
  mul_le_one₀ (pow_le_one₀ A.rate_pos.le A.rate_lt_one.le)
    (pow_nonneg (sub_nonneg.mpr A.rate_lt_one.le) _)
    (pow_le_one₀ (sub_nonneg.mpr A.rate_lt_one.le) (sub_le_self _ A.rate_pos.le))

theorem selectors (n : ℕ) :
    ∃ B : List (Row n), B.length = A.selectorLength n ∧
      ∀ x t : Row n, size x ≤ A.κ → size t ≤ 8*A.d → miss t x = 0 →
        ∃ j : Fin B.length, meetMask x (B.get j) = t := by
  let R (x t : Row n) := size x ≤ A.κ ∧ size t ≤ 8*A.d ∧ miss t x = 0
  have h (x t) (hr : R x t) :
      A.hitRate ≤ expect A.selectorRate (fun b => if meetMask x b = t then 1 else 0) := by
    rw [selector_probability x t hr.2.2]
    have hq := sub_pos.mpr A.rate_lt_one
    exact mul_le_mul (pow_le_pow_of_le_one A.rate_pos.le A.rate_lt_one.le hr.2.1)
      (pow_le_pow_of_le_one hq.le (sub_le_self _ A.rate_pos.le)
        ((Nat.sub_le _ _).trans hr.1))
      (pow_nonneg hq.le _) (pow_nonneg A.rate_pos.le _)
  let l := A.selectorLength n
  have hsize : 1 + (n : ℝ)*Real.log 3 ≤ (l : ℝ) * A.hitRate :=
    (div_le_iff₀ A.hit_pos).mp (Nat.le_ceil _)
  have hR : pairCount R ≤ 3^n :=
    (pairCount_mono (S := fun x t => miss t x = 0) (fun _ _ hr => hr.2.2)).trans_eq
      (pairCount_all n)
  have hL : (1-A.hitRate)^l * pairCount R < 1 := by
    have h₁ : 1 - A.hitRate ≤ Real.exp (-A.hitRate) := by
      linarith [Real.add_one_le_exp (-A.hitRate)]
    calc
      _ ≤ (1-A.hitRate)^l * 3^n :=
        mul_le_mul_of_nonneg_left hR (pow_nonneg (sub_nonneg.mpr A.hit_le_one) _)
      _ ≤ (Real.exp (-A.hitRate))^l * 3^n :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sub_nonneg.mpr A.hit_le_one) h₁ _) (by positivity)
      _ = Real.exp ((l : ℝ) * (-A.hitRate) + n * Real.log 3) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<3)]
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨B, hB, hgood⟩ := selector_cover R A.rate_pos.le A.rate_lt_one.le A.hit_le_one h l hL
  refine ⟨B, hB, ?_⟩
  intro x t hx ht htx
  obtain ⟨b, hb, he⟩ := hgood x t ⟨hx, ht, htx⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
  exact ⟨j, he⟩

end Design

namespace Design

variable {A : Design} {ι : Type*}

theorem positive_teaching (I : Finset ι) (e : ι → A.Entry n) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (m : ℕ) (hm : 0 < m) (hsize : (n : ℝ) * A.p ≤ m / 4) :
    ∃ (g : Row n) (B : List (Row n)), size g ≤ m ∧ B.length = A.selectorLength n ∧
      (∑ i ∈ I, w i * (e i).failed g ≤ 2 * A.density * ∑ i ∈ I, w i) ∧
      ∀ v : A.Entry n, v.failed g = 0 →
        ∃ (t : Row n) (j : Fin B.length), A.Certificate v.family v.x g t ∧
          v.layer < A.depth n ∧ v.index g t < ⌊A.limit⌋₊ ∧
          t = meetMask v.x (B.get j) ∧
          ∀ k (P : Projection n k), P.read t = meetMask (P.read v.x) (P.read (B.get j)) := by
  obtain ⟨g, hg, hw'⟩ := common_table I e w hw m hm hsize
  obtain ⟨B, hB, hsel⟩ := A.selectors n
  refine ⟨g, B, hg, hB, hw', ?_⟩
  intro v hv
  obtain ⟨t, ht⟩ := v.certificate hv
  obtain ⟨j, hj⟩ := hsel v.x t (v.sparse v.x v.hx) ht.2.2.1 ht.1
  refine ⟨t, j, ht, v.layer_spec.1, v.index_lt _ _ ht, hj.symm, ?_⟩
  intro k P
  rw [← hj, read_meet]

end Design

namespace Hash
variable {α ι : Type*} [DecidableEq α] {m : ℕ}

theorem average_bucket (hm : 0 < m) (f : Fin m → ℝ) :
    ∃ j, (m : ℝ) * f j ≤ ∑ b, f b := by
  let t := ∑ b, f b
  have h : ∑ j, (m : ℝ) * f j ≤ ∑ _j : Fin m, t := by
    rw [← Finset.mul_sum]
    simp [nsmul_eq_mul, t]
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le
    (show (Finset.univ : Finset (Fin m)).Nonempty from
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩) h
  exact ⟨j, hj⟩

theorem choose_bucket (hm : 0 < m) (hn : 2*m ≤ n) (u v : Fin m → ℝ)
    (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) (hu' : ∑ b, u b ≤ (n : ℝ)) :
    ∃ j, (m : ℝ) * (u j + 1) ≤ 2*n ∧ (m : ℝ) * v j ≤ 3 * ∑ b, v b := by
  let T := ∑ b, v b
  have ht : 0 ≤ T := Finset.sum_nonneg fun j _ => hv j
  have hn' : (2:ℝ)*m ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hz : T = 0
  · obtain ⟨j, hj⟩ := average_bucket hm u
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      (f := v) (s := Finset.univ) (fun i _ => hv i)).mp hz j (Finset.mem_univ _)
    refine ⟨j, by linarith, ?_⟩
    rw [hz', mul_zero]
    exact mul_nonneg (by norm_num) ht
  have ht' := lt_of_le_of_ne ht (Ne.symm hz)
  obtain ⟨j, hj⟩ := average_bucket hm (fun i => 2*T * u i + n * v i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hj
  have hb : (m : ℝ) * (2*T * u j + n * v j) ≤ 3*n*T := by
    change (m : ℝ) * _ ≤ 2*T * (∑ b, u b) + n*T at hj
    linarith only [hj, mul_le_mul_of_nonneg_left hu' ht]
  refine ⟨j, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ ht'
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (mul_nonneg hp.le (hv j))
    linarith only [hb, h₁, mul_le_mul_of_nonneg_left hn' ht]
  · apply le_of_mul_le_mul_left _ hp
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (mul_nonneg ht (hu j))
    change (n : ℝ) * _ ≤ n * (3*T)
    linarith only [hb, h₁]

def pairs (X : Finset α) (W : α → α → ℝ) := ∑ x ∈ X, ∑ y ∈ X, W x y

def collide (W : α → α → ℝ) (f : α → Fin m) (x y : α) :=
  if f x = f y then W x y else 0

def load (X : Finset α) (f : α → Fin m) (b : Fin m) : ℝ :=
  ∑ x ∈ X, if f x = b then 1 else 0

def bounded (X : Finset α) (f : α → Fin m) (n : ℕ) : Prop :=
  ∀ b, (m : ℝ) * load X f b ≤ 2*n

theorem pairs_insert (X : Finset α) (W : α → α → ℝ) (x : α)
    (hx : x ∉ X) (hz : W x x = 0) :
    pairs (insert x X) W = pairs X W + ∑ y ∈ X, (W x y + W y x) := by
  unfold pairs
  rw [Finset.sum_insert hx, Finset.sum_insert hx, hz, zero_add]
  simp only [Finset.sum_insert hx, Finset.sum_add_distrib]
  ring

omit [DecidableEq α] in
theorem pairs_congr {X : Finset α} {W V : α → α → ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ X, W x y = V x y) : pairs X W = pairs X V :=
  Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl (h x hx)

theorem balanced_map (hm : 0 < m) (hn : 2*m ≤ n)
    (W : α → α → ℝ) (hw : ∀ x y, 0 ≤ W x y) (hz : ∀ x, W x x = 0)
    (X : Finset α) (hX : X.card ≤ n) :
    ∃ f : α → Fin m, bounded X f n ∧ (m : ℝ) * pairs X (collide W f) ≤ 3 * pairs X W := by
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, hm⟩, by simp [bounded, load], by simp [pairs]⟩
  | @insert x X hx ih =>
    rw [Finset.card_insert_of_notMem hx] at hX
    obtain ⟨f, hf, hc⟩ := ih (by omega)
    let v (j : Fin m) := ∑ y ∈ X, if f y = j then W x y + W y x else 0
    have hu : ∀ b, 0 ≤ load X f b := by
      intro b
      exact Finset.sum_nonneg fun y _ => by split <;> norm_num
    have hv : ∀ b, 0 ≤ v b := by
      intro b
      exact Finset.sum_nonneg fun y _ => by split; exact add_nonneg (hw _ _) (hw _ _); exact le_rfl
    have hu' : ∑ b, load X f b ≤ (n : ℝ) := by
      unfold load
      rw [Finset.sum_comm]
      simpa using (Nat.cast_le (α := ℝ)).mpr (show X.card ≤ n by omega)
    obtain ⟨j, hj, hj'⟩ := choose_bucket hm hn (load X f) v hu hv hu'
    let g (y : α) := if y = x then j else f y
    have hg (y : α) (hy : y ∈ X) : g y = f y := by
      have h : y ≠ x := by rintro rfl; exact hx hy
      exact ite_eq_right h
    have gx : g x = j := ite_eq_left rfl
    refine ⟨g, ?_, ?_⟩
    · intro b
      have he : load (insert x X) g b = (if j = b then 1 else 0) + load X f b := by
        unfold load
        rw [Finset.sum_insert hx, gx]
        congr 1
        exact Finset.sum_congr rfl fun y hy => by rw [hg y hy]
      rw [he]
      by_cases h : j = b
      · subst b; simpa [add_comm] using hj
      · simpa [h] using hf b
    · have hpair : pairs X (collide W g) = pairs X (collide W f) :=
        pairs_congr fun y hy z hz => by unfold collide; rw [hg y hy, hg z hz]
      have hnew : (∑ y ∈ X, (collide W g x y + collide W g y x)) = v j := by
        apply Finset.sum_congr rfl
        intro y hy
        unfold collide
        rw [gx, hg y hy]
        by_cases he : f y = j
        · simp [he]
        · simp [he, Ne.symm he]
      have hvsum : ∑ b, v b = ∑ y ∈ X, (W x y + W y x) := by
        unfold v
        rw [Finset.sum_comm]
        simp
      rw [pairs_insert X _ x hx (by simp [collide, hz]), pairs_insert X W x hx (hz x)]
      rw [hpair, hnew, ← hvsum, mul_add, mul_add]
      exact add_le_add hc hj'
end Hash

namespace Hash

variable {α ι : Type*} [DecidableEq α] {m : ℕ}

def occupied (f : α → Fin m) (T : Finset α) := T.image f

def retain (f : α → Fin m) (T R : Finset α) := R.filter fun x => f x ∈ occupied f T

def cross (R T : Finset α) (w : ℝ) (x y : α) :=
  if x ∈ R then if y ∈ T then w else 0 else 0

def cost (I : Finset ι) (w : ι → ℝ) (R : ι → Finset α) :=
  ∑ i ∈ I, w i * (R i).card

omit [DecidableEq α] in
theorem pairs_sum (X : Finset α) (I : Finset ι) (W : ι → α → α → ℝ) :
    pairs X (fun x y => ∑ i ∈ I, W i x y) = ∑ i ∈ I, pairs X (W i) := by
  unfold pairs
  rw [Finset.sum_comm (s := I)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem cross_total {X R T : Finset α} (hR : R ⊆ X) (hT : T ⊆ X) (w : ℝ) :
    pairs X (cross R T w) = w * R.card * T.card := by
  have ht : X.filter (fun y => y ∈ T) = T := by ext y; simp only [Finset.mem_filter]; exact
    ⟨fun h => h.2, fun h => ⟨hT h,h⟩⟩
  have hr : X.filter (fun y => y ∈ R) = R := by ext y; simp only [Finset.mem_filter]; exact
    ⟨fun h => h.2, fun h => ⟨hR h,h⟩⟩
  have row (x : α) : ∑ y ∈ X, cross R T w x y = if x ∈ R then T.card * w else 0 := by
    by_cases hx : x ∈ R
    · simp only [cross, ite_eq_left hx]
      rw [← Finset.sum_filter, ht, Finset.sum_const, nsmul_eq_mul]
    · simp [cross, hx]
  unfold pairs
  simp only [row]
  rw [← Finset.sum_filter, hr, Finset.sum_const, nsmul_eq_mul]
  ring

theorem cross_hit {X R T : Finset α} (hR : R ⊆ X) (hT : T ⊆ X)
    {w : ℝ} (hw : 0 ≤ w) (f : α → Fin m) :
    w * (retain f T R).card ≤ pairs X (collide (cross R T w) f) := by
  let S := retain f T R
  have hs : S ⊆ X := fun x hx => hR (Finset.mem_filter.mp hx).1
  have hpos (x y : α) : 0 ≤ collide (cross R T w) f x y := by
    unfold collide cross
    split_ifs <;> first | exact hw | exact le_rfl
  have he : w * (retain f T R).card = ∑ _x ∈ S, w := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [he]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fun x => ∑ y ∈ X, collide (cross R T w) f x y)
    (fun x _ _ => Finset.sum_nonneg fun y _ => hpos x y))
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hxr, hxb⟩ := Finset.mem_filter.mp hx
  obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hxb
  exact le_trans (by simp [cross, collide, hxr, hyt, hy])
    (Finset.single_le_sum (f := fun y => collide (cross R T w) f x y)
      (fun y _ => hpos x y) (hT hyt))

theorem one_map (hm : 0 < m) (hn : 2*m ≤ n)
    (X : Finset α) (hX : X.card ≤ n) (I : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (T R : ι → Finset α) (hT : ∀ i ∈ I, T i ⊆ X)
    (hR : ∀ i ∈ I, R i ⊆ X) (hdis : ∀ i ∈ I, ∀ x ∈ R i, x ∉ T i)
    (hsize : ∀ i ∈ I, (T i).card ≤ d) :
    ∃ f : α → Fin m, bounded X f n ∧
      cost I w (fun i => retain f (T i) (R i)) ≤ (3*d / (m:ℝ)) * cost I w R := by
  let W (i : ι) := cross (R i) (T i) (w i)
  let V (x y : α) := ∑ i ∈ I, W i x y
  have hpos (x y : α) : 0 ≤ V x y := by
    apply Finset.sum_nonneg
    intro i hi
    unfold W cross
    split_ifs <;> first | exact hw i hi | exact le_rfl
  have hz (x : α) : V x x = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hx : x ∈ R i
    · simp [W, cross, hx, hdis i hi x hx]
    · simp [W, cross, hx]
  obtain ⟨f,hf,hu⟩ := balanced_map hm hn V hpos hz X hX
  have h₁ : pairs X V ≤ (d : ℝ) * cost I w R := by
    unfold V cost
    rw [pairs_sum X I W, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    unfold W
    rw [cross_total (hR i hi) (hT i hi), mul_comm (d : ℝ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hsize i hi))
      (mul_nonneg (hw i hi) (Nat.cast_nonneg _))
  have h₂ : cost I w (fun i => retain f (T i) (R i)) ≤ pairs X (collide V f) := by
    have he : collide V f = fun x y => ∑ i ∈ I, collide (W i) f x y := by
      funext x y
      by_cases h : f x = f y <;> simp [V, collide, h]
    rw [he, pairs_sum X I (fun i => collide (W i) f)]
    exact Finset.sum_le_sum fun i hi => cross_hit (hR i hi) (hT i hi) (hw i hi) f
  refine ⟨f, hf, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hm), mul_comm _ (m : ℝ)]
  apply (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m)).trans
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
end Hash

namespace Hash

variable {α ι : Type*} [DecidableEq α] {m : ℕ}

open scoped Classical in
def survivors (f : Fin k → α → Fin m) (T R : Finset α) :=
  R.filter fun x => ∀ j, f j x ∈ occupied (f j) T

omit [DecidableEq α] in
theorem mem_survivors (f : Fin k → α → Fin m) (T R : Finset α) (x : α) :
    x ∈ survivors f T R ↔ x ∈ R ∧ ∀ j, f j x ∈ occupied (f j) T :=
  Finset.mem_filter

omit [DecidableEq α] in
theorem survivors_cons (f : α → Fin m) (g : Fin k → α → Fin m) (T R : Finset α) :
    survivors (Fin.cases f g) T R = survivors g T (retain f T R) := by
  ext x
  rw [mem_survivors, mem_survivors, retain, Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, h 0⟩, fun j => h j.succ⟩
  · rintro ⟨⟨hx, h⟩, h'⟩
    refine ⟨hx, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact h
    | succ j => exact h' j

theorem many_maps (hm : 0 < m) (hn : 2*m ≤ n) (k : ℕ)
    (X : Finset α) (hX : X.card ≤ n) (I : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (T R : ι → Finset α) (hT : ∀ i ∈ I, T i ⊆ X)
    (hR : ∀ i ∈ I, R i ⊆ X) (hdis : ∀ i ∈ I, ∀ x ∈ R i, x ∉ T i)
    (hsize : ∀ i ∈ I, (T i).card ≤ d) :
    ∃ f : Fin k → α → Fin m, (∀ j, bounded X (f j) n) ∧
      cost I w (fun i => survivors f (T i) (R i)) ≤
        (3*d / (m:ℝ))^k * cost I w R := by
  induction k generalizing R with
  | zero =>
    let f : Fin 0 → α → Fin m := Fin.elim0
    have he : (fun i => survivors f (T i) (R i)) = R := by
      funext i
      ext x
      simp [mem_survivors]
    exact ⟨f, fun j => j.elim0, by rw [he, pow_zero, one_mul]⟩
  | succ k ih =>
    obtain ⟨f,hf,hu⟩ := one_map hm hn X hX I w hw T R hT hR hdis hsize
    let S (i : ι) := retain f (T i) (R i)
    have hsub (i : ι) : S i ⊆ R i := Finset.filter_subset _ _
    obtain ⟨g,hg,hv⟩ := ih S (fun i hi => (hsub i).trans (hR i hi))
      (fun i hi x hx => hdis i hi x (hsub i hx))
    refine ⟨Fin.cases f g, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hf
      | succ j => exact hg j
    · simp only [survivors_cons]
      rw [pow_succ, mul_assoc]
      exact hv.trans (mul_le_mul_of_nonneg_left hu (by positivity))

def tests (f : Fin k → α → Fin m) (T : Finset α) :=
  (Finset.univ : Finset (Fin k)).biUnion fun j =>
    (occupied (f j) T).image (fun b => (j,b))

omit [DecidableEq α] in
theorem mem_tests (f : Fin k → α → Fin m) (T : Finset α) (j : Fin k) (b : Fin m) :
    (j,b) ∈ tests f T ↔ b ∈ occupied (f j) T := by
  simp [tests]

omit [DecidableEq α] in
theorem sparse_tests (f : Fin k → α → Fin m) (T : Finset α) :
    (tests f T).card ≤ k * T.card := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _j : Fin k, T.card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans Finset.card_image_le
    _ = _ := by simp

def bucket (X : Finset α) (f : Fin k → α → Fin m) (u : Fin k × Fin m) :=
  X.filter fun x => f u.1 x = u.2

def reads (X : Finset α) (f : Fin k → α → Fin m) (U : Finset (Fin k × Fin m)) :=
  U.biUnion (bucket X f)

theorem reads_bound (X : Finset α) (f : Fin k → α → Fin m)
    (hb : ∀ j, bounded X (f j) n) (U : Finset (Fin k × Fin m)) :
    m * (reads X f U).card ≤ U.card * (2*n) := by
  apply (Nat.mul_le_mul_left m (Finset.card_biUnion_le (s := U) (t := bucket X f))).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _u ∈ U, (2*n) := by
      apply Finset.sum_le_sum
      intro u _
      have h := hb u.1 u.2
      unfold load at h
      rw [Finset.sum_boole] at h
      unfold bucket
      exact_mod_cast h
    _ = _ := by simp

theorem read_tests (X : Finset α) (f : Fin k → α → Fin m) (T : Finset α)
    (hT : T ⊆ X) (U : Finset (Fin k × Fin m)) :
    tests f (T ∩ reads X f U) ∩ U = tests f T ∩ U := by
  ext ⟨j,b⟩
  rw [Finset.mem_inter, Finset.mem_inter, mem_tests, mem_tests]
  constructor
  · rintro ⟨h, hu⟩
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h
    exact ⟨Finset.mem_image.mpr ⟨x, (Finset.mem_inter.mp hx).1, hx'⟩, hu⟩
  · rintro ⟨h, hu⟩
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h
    have hr : x ∈ reads X f U :=
      Finset.mem_biUnion.mpr ⟨(j,b), hu, Finset.mem_filter.mpr ⟨hT hx,hx'⟩⟩
    exact ⟨Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hx,hr⟩, hx'⟩, hu⟩

end Hash

namespace Hash
variable {α ι : Type*} [DecidableEq α] {m : ℕ}

open scoped Classical in

def candidates (X : Finset α) (f : Fin k → α → Fin m) (Y : Finset (Fin k × Fin m)) :=
  X.filter fun x => ∀ j, (j, f j x) ∈ Y

omit [DecidableEq α] in
theorem mem_candidates (X : Finset α) (f : Fin k → α → Fin m) (T : Finset α) (x : α) :
    x ∈ candidates X f (tests f T) ↔ x ∈ X ∧ ∀ j, f j x ∈ occupied (f j) T := by
  simp [candidates, mem_tests]

omit [DecidableEq α] in
theorem subset_candidates {X T : Finset α} (hT : T ⊆ X) (f : Fin k → α → Fin m) :
    T ⊆ candidates X f (tests f T) := by
  intro x hx
  exact (mem_candidates _ _ _ _).mpr ⟨hT hx, fun _ => Finset.mem_image_of_mem _ hx⟩

theorem candidates_subset (X T : Finset α) (f : Fin k → α → Fin m) :
    candidates X f (tests f T) ⊆ T ∪ survivors f T (X \ T) := by
  intro x hx
  obtain ⟨hx', hj⟩ := (mem_candidates _ _ _ _).mp hx
  by_cases ht : x ∈ T
  · exact Finset.mem_union_left _ ht
  · exact Finset.mem_union_right _ ((mem_survivors _ _ _ _).mpr
      ⟨Finset.mem_sdiff.mpr ⟨hx', ht⟩, hj⟩)

def marks (L T : Finset α) : Σ l : ℕ, Fin l → Bool :=
  ⟨L.card, fun i => decide ((L.equivFin.symm i).val ∈ T)⟩

theorem marks_injective {L T U : Finset α} (hT : T ⊆ L) (hU : U ⊆ L)
    (he : marks L T = marks L U) : T = U := by
  have h := eq_of_heq (Sigma.mk.inj he).2
  ext x
  by_cases hx : x ∈ L
  · have e := congrFun h (L.equivFin ⟨x,hx⟩)
    simpa using e
  · exact ⟨fun ht => False.elim (hx (hT ht)), fun hu => False.elim (hx (hU hu))⟩

def tag (X : Finset α) (f : Fin k → α → Fin m) (T : Finset α) :=
  marks (candidates X f (tests f T)) T

theorem recover {X T U : Finset α} (hT : T ⊆ X) (hU : U ⊆ X)
    (f : Fin k → α → Fin m) (hy : tests f T = tests f U)
    (ht : tag X f T = tag X f U) : T = U := by
  have hs := subset_candidates hU f
  unfold tag at ht
  rw [← hy] at hs ht
  exact marks_injective (subset_candidates hT f) hs ht

theorem balanced_tests (hm : 0 < m) (hn : 2*m ≤ n) (k : ℕ)
    (X : Finset α) (hX : X.card ≤ n) (I : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (T : ι → Finset α)
    (hT : ∀ i ∈ I, T i ⊆ X) (hsize : ∀ i ∈ I, (T i).card ≤ d) :
    ∃ f : Fin k → α → Fin m, (∀ j, bounded X (f j) n) ∧
      ∑ i ∈ I, w i * (tag X f (T i)).1 ≤
        (d + (3*d / (m:ℝ))^k * n) * ∑ i ∈ I, w i := by
  let R (i : ι) := X \ T i
  have hr (i : ι) : R i ⊆ X := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hdis (i : ι) : ∀ x ∈ R i, x ∉ T i := fun _ hx => (Finset.mem_sdiff.mp hx).2
  obtain ⟨f,hf,hc⟩ := many_maps hm hn k X hX I w hw T R hT
    (fun i _ => hr i) (fun i _ => hdis i) hsize
  have hr' : cost I w R ≤ (n : ℝ) * ∑ i ∈ I, w i := by
    rw [mul_comm, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((Finset.card_le_card (hr i)).trans hX)) (hw i hi)
  have ht' : cost I w T ≤ (d : ℝ) * ∑ i ∈ I, w i := by
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hsize i hi)) (hw i hi)
  refine ⟨f, hf, ?_⟩
  rw [add_mul, mul_assoc]
  apply le_trans _ (add_le_add ht' (hc.trans (mul_le_mul_of_nonneg_left hr' (by positivity))))
  unfold cost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr
    ((Finset.card_le_card (candidates_subset X (T i) f)).trans (Finset.card_union_le _ _))

end Hash

def ones : {n : ℕ} → Row n → Finset (Fin n)
  | 0, nil => ∅
  | _+1, cons false x => (ones x).image Fin.succ
  | _+1, cons true x => insert 0 ((ones x).image Fin.succ)

theorem zero_ones (b : Bool) (x : Row n) : 0 ∈ ones (cons b x) ↔ b = true := by
  cases b <;> simp [ones, Fin.succ_ne_zero]

theorem succ_ones (b : Bool) (x : Row n) (i : Fin n) :
    i.succ ∈ ones (cons b x) ↔ i ∈ ones x := by
  cases b <;> simp [ones, Fin.succ_ne_zero]

theorem card_ones (x : Row n) : (ones x).card = size x := by
  induction x with
  | nil => rfl
  | @cons n b x ih =>
    have hn : (0 : Fin (n+1)) ∉ (ones x).image Fin.succ := by simp [Fin.succ_ne_zero]
    cases b <;> simp [ones, size, Finset.card_insert_of_notMem hn,
      Finset.card_image_of_injective _ (Fin.succ_injective _), ih]

theorem ones_injective (x y : Row n) (h : ones x = ones y) : x = y := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih =>
    cases y with
    | cons b y =>
      have hb : a = b := by
        have he : (a = true) ↔ (b = true) := by rw [← zero_ones a x, h, zero_ones]
        cases a <;> cases b <;> simp_all
      have ht : ones x = ones y := by
        ext i
        rw [← succ_ones a x i, h, succ_ones]
      rw [hb, ih y ht]

theorem ones_meet (x t : Row n) : ones (meetMask x t) = ones x ∩ ones t := by
  induction x with
  | nil => cases t; simp [meetMask, ones]
  | cons a x ih =>
    cases t with
    | cons b t =>
      ext i
      cases i using Fin.cases with
      | zero => simp [meetMask, zero_ones]
      | succ i => simp [meetMask, succ_ones, ih]

namespace Design.Entry
variable {A : Design} {m : ℕ}

theorem selected_tests (x t b : Row n) (he : t = meetMask x b)
    (f : Fin k → Fin n → Fin m) (U : Finset (Fin k × Fin m)) :
    Hash.tests f ((ones x ∩ Hash.reads Finset.univ f U) ∩ ones b) ∩ U =
      Hash.tests f (ones t) ∩ U := by
  rw [Finset.inter_right_comm]
  have h : ones x ∩ ones b = ones t := by rw [he, ones_meet]
  rw [h]
  exact Hash.read_tests Finset.univ f (ones t) (Finset.subset_univ _) U

theorem recover_tests (e e' : A.Entry n) (g t t' : Row n) (f : Fin k → Fin n → Fin m)
    (hf : e.F = e'.F) (hl : e.layer = e'.layer)
    (hg : (selected g).read e.x = (selected g).read e'.x)
    (ht : miss t e.x = 0) (ht' : miss t' e'.x = 0)
    (hi : e.index g t = e'.index g t')
    (hy : Hash.tests f (ones t) = Hash.tests f (ones t'))
    (hc : Hash.tag Finset.univ f (ones t) = Hash.tag Finset.univ f (ones t')) :
    e.x = e'.x := by
  have he := Hash.recover (Finset.subset_univ _) (Finset.subset_univ _) f hy hc
  have ht₀ := ones_injective t t' he
  subst t'
  exact e.recover e' g t hf hl hg ht ht' hi

end Design.Entry

def emptyMask : (n : ℕ) → Row n
  | 0 => nil
  | n+1 => cons false (emptyMask n)

theorem emptyMask_spec (x : Row n) :
    size (emptyMask n) = 0 ∧ miss (emptyMask n) x = 0 := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih => simp [emptyMask, size, miss, ih]

namespace Design
variable {A : Design} {ι : Type*}

namespace Entry

def address (e : A.Entry n) (g : Row n) :=
  if h : e.failed g = 0 then (e.certificate h).choose else emptyMask n

theorem address_certificate (e : A.Entry n) (g : Row n) (h : e.failed g = 0) :
    A.Certificate e.family e.x g (e.address g) := by
  rw [address, dite_eq_left h]
  exact (e.certificate h).choose_spec

theorem address_bounds (e : A.Entry n) (g : Row n) :
    size (e.address g) ≤ 8*A.d ∧ miss (e.address g) e.x = 0 := by
  by_cases h : e.failed g = 0
  · have hc := e.address_certificate g h
    exact ⟨hc.2.2.1, hc.1⟩
  · rw [address, dite_eq_right h]
    have he := emptyMask_spec e.x
    exact ⟨he.1.trans_le (Nat.zero_le _), he.2⟩

end Entry

theorem hashed_teaching (I : Finset ι) (e : ι → A.Entry n)
    (u w : ι → ℝ) (hu : ∀ i ∈ I, 0 ≤ u i) (hw : ∀ i ∈ I, 0 ≤ w i)
    (m : ℕ) (hm : 0 < m) (hsize : (n : ℝ) * A.p ≤ m / 4)
    (M k : ℕ) (hM : 0 < M) (hn : 2*M ≤ n) :
    ∃ (g : Row n) (B : List (Row n)) (f : Fin k → Fin n → Fin M),
      size g ≤ m ∧ B.length = A.selectorLength n ∧
      (∑ i ∈ I, u i * (e i).failed g ≤ 2 * A.density * ∑ i ∈ I, u i) ∧
      (∑ i ∈ I, w i * (Hash.tag Finset.univ f (ones ((e i).address g))).1 ≤
        (8*A.d + (3*(8*A.d) / (M:ℝ))^k * n) * ∑ i ∈ I, w i) ∧
      (∀ U, M * (Hash.reads Finset.univ f U).card ≤ U.card * (2*n)) ∧
      ∀ v : A.Entry n,
        (Hash.tests f (ones (v.address g))).card ≤ k * (8*A.d) ∧
        v.layer < A.depth n ∧
        (v.failed g = 0 → v.index g (v.address g) < ⌊A.limit⌋₊) ∧
        ∃ j : Fin B.length, ∀ U,
          Hash.tests f ((ones v.x ∩ Hash.reads Finset.univ f U) ∩ ones (B.get j)) ∩ U =
            Hash.tests f (ones (v.address g)) ∩ U := by
  obtain ⟨g, hg, hu'⟩ := common_table I e u hu m hm hsize
  obtain ⟨B, hB, hsel⟩ := A.selectors n
  let T (i : ι) := ones ((e i).address g)
  have hs (v : A.Entry n) : (ones (v.address g)).card ≤ 8*A.d := by
    rw [card_ones]
    exact (v.address_bounds g).1
  obtain ⟨f, hf, hw'⟩ := Hash.balanced_tests hM hn k (Finset.univ : Finset (Fin n))
    (by simp) I w hw T (fun _ _ => Finset.subset_univ _) (fun i _ => hs (e i))
  refine ⟨g, B, f, hg, hB, hu', ?_, Hash.reads_bound _ _ hf, ?_⟩
  · simpa only [T, Nat.cast_mul, Nat.cast_ofNat] using hw'
  intro v
  refine ⟨(Hash.sparse_tests f _).trans (Nat.mul_le_mul_left k (hs v)),
    v.layer_spec.1, fun h => v.index_lt _ _ (v.address_certificate g h), ?_⟩
  obtain ⟨ht, hp⟩ := v.address_bounds g
  obtain ⟨j, hj⟩ := hsel v.x _ (v.sparse v.x v.hx) ht hp
  exact ⟨j, Entry.selected_tests _ _ _ hj.symm f⟩

end Design

end SampleCompression.Teaching.Positive
end
