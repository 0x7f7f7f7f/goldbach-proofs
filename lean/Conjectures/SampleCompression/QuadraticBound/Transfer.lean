import Mathlib.Data.Real.Basic

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Transfer

universe u v

variable {R : Type u} {α : Type v}

def total [Add R] [OfNat R 0] (xs : List α) (f : α → R) : R :=
  match xs with
  | [] => 0
  | x :: tail => f x + total tail f

structure Atom (R : Type u) where
  w₁ : R
  w₂ : R
  p₁ : R
  p₂ : R
  u₁ : R
  u₂ : R
  s₁ : R
  s₂ : R
  v₁ : R
  v₂ : R
  e₁ : R
  e₂ : R

def Atom.swap (x : Atom R) : Atom R :=
  ⟨x.w₂, x.w₁, x.p₂, x.p₁, x.u₂, x.u₁, x.s₂, x.s₁, x.v₂, x.v₁, x.e₂, x.e₁⟩

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem total_append (xs ys : List α) (f : α → R) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp only [List.nil_append, total]; grind
  | cons x xs ih => simp only [List.cons_append, total, ih, add_assoc]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem total_add (xs : List α) (f g : α → R) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem total_scale (xs : List α) (c : R) (g : α → R) :
    total xs (fun x => c * g x) = c * total xs g := by
  induction xs with
  | nil => simp only [total, mul_zero]
  | cons x xs ih => simp only [total, ih, left_distrib]

private theorem total_mono {xs : List α} {f g : α → R}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp only [total]; exact le_refl _
  | cons x xs ih =>
    exact add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem total_congr {xs : List α} {f g : α → R}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

def own (x : Atom R) := x.p₁ * x.u₁ + x.p₂ * x.u₂
def cross (x : Atom R) := x.p₂ * x.u₁ + x.p₁ * x.u₂

structure Clipped (b : R) (x : Atom R) : Prop where
  p₁ : 0 ≤ x.p₁
  p₂ : 0 ≤ x.p₂
  u₁ : 0 ≤ x.u₁
  u₂ : 0 ≤ x.u₂
  cap₁ : x.u₁ ≤ b
  cap₂ : x.u₂ ≤ b
  raw₁ : x.u₁ ≤ x.s₁
  raw₂ : x.u₂ ≤ x.s₂

variable {C b δ ε : R} {xs : List (Atom R)}

private theorem own_le (h : ∀ x ∈ xs, Clipped b x) :
    total xs own ≤ b * (total xs Atom.p₁ + total xs Atom.p₂) := by
  rw [← total_add, ← total_scale]
  apply total_mono
  intro x hx
  have p := h x hx
  have hl := mul_le_mul_of_nonneg_left p.cap₁ p.p₁
  have hr := mul_le_mul_of_nonneg_left p.cap₂ p.p₂
  unfold own
  grind

private theorem cross_nonneg (h : ∀ x ∈ xs, Clipped b x) :
    0 ≤ total xs cross := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    have p := h x List.mem_cons_self
    have h₁ := mul_nonneg p.p₁ p.u₂
    have h₂ := mul_nonneg p.p₂ p.u₁
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [total, cross] at tail ⊢
    grind

structure Saturated (C b δ : R) (xs : List (Atom R)) : Prop where
  clipped : ∀ x ∈ xs, Clipped b x
  frozen : ∀ x ∈ xs, x.p₁ = x.w₁
  equalCap : ∀ x ∈ xs, x.u₁ = b
  comparable : ∀ x ∈ xs, x.w₁ ≤ C * x.w₂
  drift : total xs Atom.w₂ ≤ total xs Atom.p₂ + δ

theorem saturated_payment (hC : 0 ≤ C) (hb : 0 ≤ b)
    (ok : Saturated C b δ xs) :
    total xs own ≤ (1+C) * total xs cross + C*b*δ := by
  have cmp := total_mono ok.comparable
  rw [total_scale, ← total_congr ok.frozen] at cmp
  have drift := mul_le_mul_of_nonneg_left ok.drift hC
  have cap : b * total xs Atom.p₂ ≤ total xs cross := by
    rw [← total_scale]
    apply total_mono
    intro x hx
    have p := ok.clipped x hx
    have nz := mul_nonneg p.p₁ p.u₂
    simp only [cross, ok.equalCap x hx]
    grind
  have pay := mul_le_mul_of_nonneg_left cap
    (show 0 ≤ 1+C by grind)
  have cmp' := mul_le_mul_of_nonneg_left cmp hb
  have drift' := mul_le_mul_of_nonneg_left drift hb
  have raw := own_le ok.clipped
  grind

structure Exceptional (C b δ : R) (xs : List (Atom R)) : Prop where
  clipped : ∀ x ∈ xs, Clipped b x
  frozen : ∀ x ∈ xs, x.p₁ = x.w₁
  comparable : ∀ x ∈ xs, x.w₂ ≤ C * x.w₁
  drift : total xs Atom.p₂ ≤ total xs Atom.w₂ + δ

theorem exceptional_mass (ok : Exceptional C b δ xs) :
    total xs Atom.p₁ + total xs Atom.p₂ ≤ (1+C) * total xs Atom.p₁ + δ := by
  have cmp := total_mono ok.comparable
  rw [total_scale, ← total_congr ok.frozen] at cmp
  have drift := ok.drift
  grind

structure Observation (R : Type u) where
  atom : Atom R
  q₁ : R
  q₂ : R
  bad₁ : Bool
  bad₂ : Bool

namespace Observation

structure Valid (D : R) (o : Observation R) : Prop where
  start₁ : 0 ≤ o.q₁
  start₂ : 0 ≤ o.q₂
  forward : o.q₁ ≤ D * o.q₂
  reverse : o.q₂ ≤ D * o.q₁
  move₁ : o.bad₁ = false → o.atom.w₁ ≤ 2 * o.q₁ ∧ o.q₁ ≤ 2 * o.atom.w₁
  move₂ : o.bad₂ = false → o.atom.w₂ ≤ 2 * o.q₂ ∧ o.q₂ ≤ 2 * o.atom.w₂

variable {D : R} {o : Observation R}

theorem comparable (hD : 0 ≤ D) (ok : Valid D o)
    (good₁ : o.bad₁ = false) (good₂ : o.bad₂ = false) :
    o.atom.w₁ ≤ 4*D*o.atom.w₂ ∧ o.atom.w₂ ≤ 4*D*o.atom.w₁ := by
  have up₁ := (ok.move₁ good₁).1
  have up₂ := (ok.move₂ good₂).1
  have low₁ := mul_le_mul_of_nonneg_left (ok.move₁ good₁).2 hD
  have low₂ := mul_le_mul_of_nonneg_left (ok.move₂ good₂).2 hD
  have fwd := ok.forward
  have rev := ok.reverse
  grind

def start₁ (o : Observation R) : R := if o.bad₁ then o.q₁ else 0
def start₂ (o : Observation R) : R := if o.bad₂ then o.q₂ else 0
def end₁ (o : Observation R) : R := if o.bad₁ then o.atom.w₁ else 0
def end₂ (o : Observation R) : R := if o.bad₂ then o.atom.w₂ else 0

private theorem charge (hD : 0 ≤ D) (ok : Valid D o)
    (exit : o.bad₁ = true ∨ o.bad₂ = true) :
    o.atom.w₁ + o.atom.w₂ ≤ end₁ o + end₂ o + 2*D * (start₁ o + start₂ o) := by
  have n₁ := mul_nonneg hD ok.start₁
  have n₂ := mul_nonneg hD ok.start₂
  have fwd := ok.forward
  have rev := ok.reverse
  cases h₁ : o.bad₁ <;> cases h₂ : o.bad₂
  · grind
  · have bound := (ok.move₁ h₁).1
    simp only [start₁, start₂, end₁, end₂, h₁, h₂, Bool.false_eq_true, if_false, if_true]
    grind
  · have bound := (ok.move₂ h₂).1
    simp only [start₁, start₂, end₁, end₂, h₁, h₂, Bool.false_eq_true, if_false, if_true]
    grind
  · simp only [start₁, start₂, end₁, end₂, h₁, h₂, if_true]
    grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem total_atoms (os : List (Observation R)) (f : Atom R → R) :
    total (os.map Observation.atom) f = total os (fun o => f o.atom) := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [List.map_cons, total, ih]

theorem union_mass {os : List (Observation R)} {η : R} (hD : 0 ≤ D)
    (ok : ∀ o ∈ os, Valid D o)
    (exit : ∀ o ∈ os, o.bad₁ = true ∨ o.bad₂ = true)
    (s₁ : total os start₁ ≤ η) (s₂ : total os start₂ ≤ η)
    (e₁ : total os end₁ ≤ η) (e₂ : total os end₂ ≤ η) :
    total (os.map Observation.atom) Atom.w₁ + total (os.map Observation.atom) Atom.w₂ ≤
      (2+4*D)*η := by
  have sum := total_mono (xs := os) (fun o ho => charge hD (ok o ho) (exit o ho))
  rw [total_add, total_add, total_add, total_scale, total_add] at sum
  rw [total_atoms, total_atoms]
  have starts := mul_le_mul_of_nonneg_left (add_le_add s₁ s₂) hD
  grind

end Observation

structure Outliers (b δ ε : R) (xs : List (Atom R)) : Prop where
  clipped : ∀ x ∈ xs, Clipped b x
  windowMass : total xs Atom.w₁ + total xs Atom.w₂ ≤ ε
  drift₁ : total xs Atom.p₁ ≤ total xs Atom.w₁ + δ
  drift₂ : total xs Atom.p₂ ≤ total xs Atom.w₂ + δ

theorem outlier_mass (ok : Outliers b δ ε xs) :
    total xs Atom.p₁ + total xs Atom.p₂ ≤ ε + 2*δ := by
  have := add_le_add ok.drift₁ ok.drift₂
  have bound := ok.windowMass
  grind

private theorem discarded_payment {e : R} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (clip : ∀ x ∈ xs, Clipped b x)
    (small : total xs Atom.p₁ + total xs Atom.p₂ ≤ e) :
    total xs own ≤ (1+C) * total xs cross + b * e := by
  have h₁ := mul_nonneg (show 0 ≤ 1+C by grind) (cross_nonneg clip)
  have h₂ := mul_le_mul_of_nonneg_left small hb
  have h₃ := own_le clip
  grind

structure Remainder (C b : R) (xs : List (Atom R)) : Prop where
  clipped : ∀ x ∈ xs, Clipped b x
  fixed₁ : ∀ x ∈ xs, x.p₁ = x.w₁
  fixed₂ : ∀ x ∈ xs, x.p₂ = x.w₂
  forward : ∀ x ∈ xs, x.w₁ ≤ C * x.w₂
  reverse : ∀ x ∈ xs, x.w₂ ≤ C * x.w₁

theorem remainder_payment (ok : Remainder C b xs) :
    total xs own ≤ (1+C) * total xs cross := by
  have small : total xs own ≤ C * total xs cross := by
    rw [← total_scale]
    apply total_mono
    intro x hx
    have p := ok.clipped x hx
    have forward := mul_le_mul_of_nonneg_right (ok.forward x hx) p.u₁
    have reverse := mul_le_mul_of_nonneg_right (ok.reverse x hx) p.u₂
    simp only [own, cross, ok.fixed₁ x hx, ok.fixed₂ x hx]
    grind
  have := cross_nonneg ok.clipped
  grind

structure Window (R : Type u) where
  sat₁ : List (Atom R)
  sat₂ : List (Atom R)
  exc₁ : List (Atom R)
  exc₂ : List (Atom R)
  out : List (Atom R)
  rest : List (Atom R)

def Window.atoms (w : Window R) : List (Atom R) :=
  w.sat₁ ++ (w.sat₂.map Atom.swap) ++ w.exc₁ ++ (w.exc₂.map Atom.swap) ++
    w.out ++ w.rest

def Window.abnormal (w : Window R) : R :=
  total w.exc₁ Atom.p₁ + total w.exc₂ Atom.p₁

structure Window.Valid (C b δ ε : R) (w : Window R) : Prop where
  sat₁ : Saturated C b δ w.sat₁
  sat₂ : Saturated C b δ w.sat₂
  exc₁ : Exceptional C b δ w.exc₁
  exc₂ : Exceptional C b δ w.exc₂
  out : Outliers b δ ε w.out
  rest : Remainder C b w.rest

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem own_swap (xs : List (Atom R)) :
    total (xs.map Atom.swap) own = total xs own := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, total, ih]
    have h : own x.swap = own x := by simp only [Atom.swap, own]; grind
    rw [h]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem cross_swap (xs : List (Atom R)) :
    total (xs.map Atom.swap) cross = total xs cross := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, total, ih]
    have h : cross x.swap = cross x := by simp only [Atom.swap, cross]; grind
    rw [h]

theorem window_payment {w : Window R} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (ok : w.Valid C b δ ε) :
    total w.atoms own ≤ (1+C) * total w.atoms cross +
      b * ((2*C + 4)*δ + ε + (1+C)*w.abnormal) := by
  have sl := saturated_payment hC hb ok.sat₁
  have sr := saturated_payment hC hb ok.sat₂
  have el := discarded_payment hC hb ok.exc₁.clipped (exceptional_mass ok.exc₁)
  have er := discarded_payment hC hb ok.exc₂.clipped (exceptional_mass ok.exc₂)
  have out := discarded_payment hC hb ok.out.clipped (outlier_mass ok.out)
  have rest := remainder_payment ok.rest
  simp only [Window.atoms, Window.abnormal, total_append, own_swap, cross_swap]
  grind

def population (ws : List (Window R)) : List (Atom R) :=
  ws.flatMap Window.atoms

def allowance (n : Nat) (C b δ ε A : R) : R :=
  b * ((n : R) * ((2*C+4)*δ + ε) + (1+C)*A)

variable {ws : List (Window R)}

theorem grouped_payment (hC : 0 ≤ C) (hb : 0 ≤ b)
    (ok : ∀ w ∈ ws, w.Valid C b δ ε) :
    total (population ws) own ≤ (1+C) * total (population ws) cross +
      allowance ws.length C b δ ε (total ws Window.abnormal) := by
  induction ws with
  | nil =>
    simp only [population, List.flatMap_nil, List.length_nil, total, allowance,
      Nat.cast_zero]
    grind
  | cons w ws ih =>
    have hd := window_payment hC hb (ok w List.mem_cons_self)
    have tl := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    have eq : population (w :: ws) = w.atoms ++ population ws := rfl
    rw [eq, total_append, total_append, List.length_cons]
    simp only [allowance, Nat.cast_succ, total] at tl ⊢
    grind

private theorem Clipped.swap {x : Atom R} (h : Clipped b x) :
    Clipped b x.swap :=
  ⟨h.p₂, h.p₁, h.u₂, h.u₁, h.cap₂, h.cap₁, h.raw₂, h.raw₁⟩

theorem population_clipped (ok : ∀ w ∈ ws, w.Valid C b δ ε) :
    ∀ x ∈ population ws, Clipped b x := by
  intro x hx
  obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp hx
  have good := ok w hw
  simp only [Window.atoms, List.mem_append, List.mem_map] at hx
  rcases hx with ((((h | ⟨y, h, rfl⟩) | h) | ⟨y, h, rfl⟩) | h) | h
  · exact good.sat₁.clipped _ h
  · exact (good.sat₂.clipped _ h).swap
  · exact good.exc₁.clipped _ h
  · exact (good.exc₂.clipped _ h).swap
  · exact good.out.clipped _ h
  · exact good.rest.clipped _ h

def raw₁ (x : Atom R) : R := x.p₁ * x.s₁
def raw₂ (x : Atom R) : R := x.p₂ * x.s₂

def loss (x : Atom R) : R :=
  x.p₁ * (x.s₁ - x.u₁) + x.p₂ * (x.s₂ - x.u₂)

def kl₁ (x : Atom R) : R := x.p₂ * (x.s₁ - x.v₁)
def kl₂ (x : Atom R) : R := x.p₁ * (x.s₂ - x.v₂)

def table₁ (x : Atom R) : R := x.p₂ * x.e₁
def table₂ (x : Atom R) : R := x.p₁ * x.e₂

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem raw_identity (xs : List (Atom R)) :
    total xs raw₁ + total xs raw₂ = total xs own + total xs loss := by
  rw [← total_add, ← total_add]
  apply total_congr
  intro x _
  unfold raw₁ raw₂ own loss
  grind

theorem cross_to_tables
    (clip : ∀ x ∈ xs, Clipped b x)
    (refines : ∀ x ∈ xs, x.v₁ ≤ x.e₁ ∧ x.v₂ ≤ x.e₂) :
    total xs cross ≤
      (total xs table₁ + total xs table₂) + (total xs kl₁ + total xs kl₂) := by
  rw [← total_add, ← total_add, ← total_add]
  apply total_mono
  intro x hx
  have p := clip x hx
  have c₁ := mul_le_mul_of_nonneg_left p.raw₁ p.p₂
  have c₂ := mul_le_mul_of_nonneg_left p.raw₂ p.p₁
  have r₁ := mul_le_mul_of_nonneg_left (refines x hx).1 p.p₂
  have r₂ := mul_le_mul_of_nonneg_left (refines x hx).2 p.p₁
  unfold cross table₁ table₂ kl₁ kl₂
  grind

variable {a A L κ : R}

theorem cross_budget (hC : 0 ≤ C) (hb : 0 ≤ b)
    (ok : ∀ w ∈ ws, w.Valid C b δ ε)
    (exceptional : total ws Window.abnormal ≤ A)
    (stop₁ : a ≤ total (population ws) raw₁)
    (stop₂ : a ≤ total (population ws) raw₂)
    (truncate : total (population ws) loss ≤ L) :
    2*a ≤ (1+C) * total (population ws) cross +
      allowance ws.length C b δ ε A + L := by
  have grouped := grouped_payment hC hb ok
  have refine := mul_le_mul_of_nonneg_left exceptional
    (show 0 ≤ 1+C by grind)
  have charge := mul_le_mul_of_nonneg_left refine hb
  have raw := raw_identity (population ws)
  unfold allowance at grouped ⊢
  grind

theorem transfer (hC : 0 ≤ C) (hb : 0 ≤ b)
    (ok : ∀ w ∈ ws, w.Valid C b δ ε)
    (exceptional : total ws Window.abnormal ≤ A)
    (stop₁ : a ≤ total (population ws) raw₁)
    (stop₂ : a ≤ total (population ws) raw₂)
    (truncate : total (population ws) loss ≤ L)
    (refines : ∀ x ∈ population ws, x.v₁ ≤ x.e₁ ∧ x.v₂ ≤ x.e₂)
    (project₁ : total (population ws) kl₁ ≤ 3*κ)
    (project₂ : total (population ws) kl₂ ≤ 3*κ) :
    2*a ≤ (1+C) * (total (population ws) table₁ + total (population ws) table₂) +
      allowance ws.length C b δ ε A + L + (1+C)*6*κ := by
  have q := cross_budget hC hb ok exceptional stop₁ stop₂ truncate
  have table := cross_to_tables (population_clipped ok) refines
  have pay : total (population ws) cross ≤
      (total (population ws) table₁ + total (population ws) table₂) + 6*κ := by
    grind
  have mul := mul_le_mul_of_nonneg_left pay
    (show 0 ≤ 1+C by grind)
  grind

theorem transfer_lower_bound (hC : 0 ≤ C) (hb : 0 ≤ b)
    (ok : ∀ w ∈ ws, w.Valid C b δ ε)
    (exceptional : total ws Window.abnormal ≤ A)
    (stop₁ : a ≤ total (population ws) raw₁)
    (stop₂ : a ≤ total (population ws) raw₂)
    (truncate : total (population ws) loss ≤ L)
    (refines : ∀ x ∈ population ws, x.v₁ ≤ x.e₁ ∧ x.v₂ ≤ x.e₂)
    (project₁ : total (population ws) kl₁ ≤ 3*κ)
    (project₂ : total (population ws) kl₂ ≤ 3*κ)
    (budget : allowance ws.length C b δ ε A + L + (1+C)*6*κ ≤ a) :
    a ≤ (1+C) * (total (population ws) table₁ + total (population ws) table₂) := by
  have bound := transfer hC hb ok exceptional stop₁ stop₂ truncate
    refines project₁ project₂
  grind

end SampleCompression.Transfer
