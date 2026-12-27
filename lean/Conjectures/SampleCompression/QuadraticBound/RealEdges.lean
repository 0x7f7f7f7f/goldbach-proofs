import Conjectures.SampleCompression.QuadraticBound.TeachingProduct

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching

open OneInclusion OneInclusion.Row

variable {n k d : ℕ} {p : ℝ}

theorem real_edges (w : Row n → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : VCAtMost (support w) d) :
    edgeMass w ≤ (d : ℝ) * total w := by
  simpa only [nsmul_eq_mul] using weighted_edges w d hw h

theorem real_projected_edges (P : Projection n k) (F : Row n → Prop)
    (h : VCAtMost F d) (w : Row k → ℝ) (hw : ∀ y, 0 ≤ w y)
    (sub : ∀ y, w y ≠ 0 → P.project F y) :
    edgeMass w ≤ (d : ℝ) * total w := by
  simpa only [nsmul_eq_mul] using P.projected_weighted_edges F d h w hw sub

theorem real_ordered_pairs (w : Row n → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : VCAtMost (support w) d) :
    total (fun x => total (fun y =>
      if distance x y = 1 then min (w x) (w y) else 0)) ≤ 2 * ((d : ℝ) * total w) := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using weighted_pairs w d hw h

theorem expect_const (p c : ℝ) (n : ℕ) : expect p (n := n) (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [expect, ih]
    unfold mix
    ring

theorem expect_add (p : ℝ) (f g : Row n → ℝ) :
    expect p (fun s => f s + g s) = expect p f + expect p g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expect]
    rw [ih (fun s => f (cons false s)) (fun s => g (cons false s)),
        ih (fun s => f (cons true s)) (fun s => g (cons true s))]
    unfold mix
    ring

theorem expect_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Row n → ℝ}
    (h : ∀ s, f s ≤ g s) : expect p f ≤ expect p g := by
  induction n with
  | zero => exact h nil
  | succ n ih =>
    simp only [expect, mix]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih fun s => h (cons false s)) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih fun s => h (cons true s)) hp)

theorem expect_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) {f : Row n → ℝ}
    (hf : ∀ s, 0 ≤ f s) : 0 ≤ expect p f := by
  simpa only [expect_const] using
    expect_mono hp hp' (f := fun _ => 0) (g := f) hf

theorem expect_total (p : ℝ) (f : Row n → Row k → ℝ) :
    expect p (fun s => total (f s)) = total (fun x => expect p (fun s => f s x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [total_succ]
    rw [expect_add, ih (fun s x => f s (cons false x)), ih (fun s x => f s (cons true x))]

theorem sq_expect_le (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Row n → ℝ) :
    (expect p f)^2 ≤ expect p (fun s => (f s)^2) := by
  let c := expect p f
  have h := expect_mono hp hp'
    (f := fun s => 2*c * f s + (-(c^2))) (g := fun s => (f s)^2)
    (fun s => by linarith [sq_nonneg (f s - c)])
  rw [expect_add, expect_scale, expect_const] at h
  unfold c at h
  linarith

def fiberMax : {n k : ℕ} → Projection n k → (Row n → ℝ) → Row k → ℝ
  | _, _, .done, w, nil => w nil
  | _, _, .skip P, w, y =>
    max (fiberMax P (slice w false) y) (fiberMax P (slice w true) y)
  | _, _, .keep P, w, cons b y => fiberMax P (slice w b) y

theorem fiberMax_attained (P : Projection n k) (w : Row n → ℝ) (y : Row k) :
    ∃ x, P.read x = y ∧ fiberMax P w y = w x := by
  induction P with
  | done =>
    cases y
    exact ⟨nil, rfl, rfl⟩
  | skip P ih =>
    obtain ⟨x, hx, h₀⟩ := ih (slice w false) y
    obtain ⟨z, hz, h₁⟩ := ih (slice w true) y
    rw [fiberMax, h₀, h₁]
    rcases max_choice (slice w false x) (slice w true z) with h|h
    · exact ⟨cons false x, hx, h⟩
    · exact ⟨cons true z, hz, h⟩
  | keep P ih =>
    cases y with
    | cons b y =>
      obtain ⟨x, hx, h⟩ := ih (slice w b) y
      exact ⟨cons b x, by simp [Projection.read, hx], h⟩

theorem le_fiberMax (P : Projection n k) (w : Row n → ℝ) (x : Row n) :
    w x ≤ fiberMax P w (P.read x) := by
  induction P with
  | done => cases x; exact le_rfl
  | skip P ih =>
    cases x with
    | cons b x =>
      cases b
      · exact le_max_of_le_left (ih (slice w false) x)
      · exact le_max_of_le_right (ih (slice w true) x)
  | keep P ih =>
    cases x with
    | cons b x => exact ih (slice w b) x

theorem fiberMax_mono (P : Projection n k) {u v : Row n → ℝ}
    (h : ∀ x, u x ≤ v x) (y : Row k) :
    fiberMax P u y ≤ fiberMax P v y := by
  obtain ⟨x, rfl, hx⟩ := fiberMax_attained P u y
  rw [hx]
  exact (h x).trans (le_fiberMax P v x)

theorem fiberMax_upper (P : Projection n k) (u v : Row n → ℝ) (y : Row k) :
    fiberMax P (upper u v) y = max (fiberMax P u y) (fiberMax P v y) := by
  apply le_antisymm
  · obtain ⟨x, rfl, hx⟩ := fiberMax_attained P (upper u v) y
    rw [hx]
    exact max_le_max (le_fiberMax P u x) (le_fiberMax P v x)
  · exact max_le (fiberMax_mono P (fun x => le_max_left (u x) (v x)) y)
      (fiberMax_mono P (fun x => le_max_right (u x) (v x)) y)

theorem fiberMax_lower (P : Projection n k) (u v : Row n → ℝ) (y : Row k) :
    fiberMax P (lower u v) y ≤ min (fiberMax P u y) (fiberMax P v y) :=
  le_min (fiberMax_mono P (fun x => min_le_left (u x) (v x)) y)
    (fiberMax_mono P (fun x => min_le_right (u x) (v x)) y)

def projectedMass (w : Row n → ℝ) (s : Row n) : ℝ :=
  total (fiberMax (selected s) w)

theorem projectedMass_discard (w : Row (n+1) → ℝ) (s : Row n) :
    projectedMass w (cons false s) =
      projectedMass (upper (slice w false) (slice w true)) s := by
  unfold projectedMass
  change total (fun y => max (fiberMax (selected s) (slice w false) y)
    (fiberMax (selected s) (slice w true) y)) = _
  congr 1
  funext y
  exact (fiberMax_upper _ _ _ _).symm

theorem projectedMass_retain (w : Row (n+1) → ℝ) (s : Row n) :
    projectedMass w (cons true s) =
      projectedMass (slice w false) s + projectedMass (slice w true) s := by
  change total (fiberMax (.keep (selected s)) w) = _
  rw [total_succ]
  rfl

theorem projectedMass_sort (u v : Row n → ℝ) (s : Row n) :
    projectedMass (upper u v) s + projectedMass (lower u v) s ≤
      projectedMass u s + projectedMass v s := by
  unfold projectedMass
  rw [← total_split (fiberMax (selected s) u) (fiberMax (selected s) v)]
  exact add_le_add
    (total_mono _ _ fun y => (fiberMax_upper (selected s) u v y).le)
    (total_mono _ _ fun y => fiberMax_lower (selected s) u v y)

theorem expect_projected_split (hp : 0 ≤ p) (hp' : p ≤ 1) (w : Row (n+1) → ℝ) :
    expect p (projectedMass (upper (slice w false) (slice w true))) +
      p * expect p (projectedMass (lower (slice w false) (slice w true))) ≤
    expect p (projectedMass w) := by
  let u := slice w false
  let v := slice w true
  have h := expect_mono hp hp' (projectedMass_sort u v)
  rw [expect_add, expect_add] at h
  simp only [expect]
  simp only [projectedMass_discard, projectedMass_retain, expect_add]
  change expect p (projectedMass (upper u v)) + p * expect p (projectedMass (lower u v)) ≤
    mix p (expect p (projectedMass (upper u v)))
      (expect p (projectedMass u) + expect p (projectedMass v))
  unfold mix
  linarith [mul_le_mul_of_nonneg_left h hp]

private theorem projection_budget_real (hp : 0 ≤ p) (hp' : p ≤ 1)
    (w : Row n → ℝ) (hw : ∀ x, 0 ≤ w x) (offset : ℕ)
    (h : ∀ s, Shatters (support w) s → size s + offset ≤ d) :
    p^d * total w ≤ p^offset * expect p (projectedMass w) := by
  induction n generalizing offset with
  | zero =>
    change p^d * w nil ≤ p^offset * w nil
    by_cases he : w nil = 0
    · simp [he]
    · have hs : Shatters (support w) nil := by
        intro y
        cases y
        exact ⟨nil, he, trivial⟩
      have ho : offset ≤ d := by simpa [size] using h nil hs
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hp' ho) (hw nil)
  | succ n ih =>
    let u := slice w false
    let v := slice w true
    have hu : ∀ s, Shatters (support (upper u v)) s → size s + offset ≤ d := by
      intro s hs
      simpa [size] using h _ (shatters_upper w s hs)
    have hl : ∀ s, Shatters (support (lower u v)) s → size s + (offset+1) ≤ d := by
      intro s hs
      have h' := h _ (shatters_lower w hw s hs)
      simp only [size, ↓reduceIte] at h'
      omega
    have hnu : ∀ x, 0 ≤ upper u v x := fun x => le_max_of_le_left (hw (cons false x))
    have hnl : ∀ x, 0 ≤ lower u v x :=
      fun x => le_min (hw (cons false x)) (hw (cons true x))
    have hu' := ih (upper u v) hnu offset hu
    have hl' := ih (lower u v) hnl (offset+1) hl
    have hsum : total w = total (upper u v) + total (lower u v) := by
      rw [total_split, total]
    rw [hsum, mul_add]
    refine (add_le_add hu' hl').trans ?_
    rw [pow_succ, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (expect_projected_split hp hp' w) (pow_nonneg hp _)

theorem weighted_projection (hp : 0 ≤ p) (hp' : p ≤ 1) (w : Row n → ℝ)
    (hw : ∀ x, 0 ≤ w x) (h : VCAtMost (support w) d) :
    p^d * total w ≤ expect p (projectedMass w) := by
  simpa only [pow_zero, one_mul] using
    projection_budget_real (d := d) hp hp' w hw 0 (by simpa [VCAtMost] using h)

theorem total_natCast (u : Row n → ℕ) :
    total (fun x => (u x : ℝ)) = ((total u : ℕ) : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ, total_succ u, Nat.cast_add]
    exact congrArg₂ (· + ·) (ih (slice u false)) (ih (slice u true))

theorem fiberMax_indicator (P : Projection n k) (F : Row n → Prop) (y : Row k) :
    fiberMax P (fun x => (indicator F x : ℝ)) y = (indicator (P.project F) y : ℝ) := by
  by_cases hy : P.project F y
  · apply le_antisymm
    · obtain ⟨x, _, hx⟩ := fiberMax_attained P (fun x => (indicator F x : ℝ)) y
      rw [hx]
      by_cases hf : F x <;> simp [indicator, hf, hy]
    · obtain ⟨x, hx, rfl⟩ := hy
      have h : P.project F (P.read x) := ⟨x, hx, rfl⟩
      simpa [indicator, h, hx] using le_fiberMax P (fun z => (indicator F z : ℝ)) x
  · obtain ⟨x, hxy, hx⟩ := fiberMax_attained P (fun x => (indicator F x : ℝ)) y
    have h : ¬ F x := fun hfx => hy ⟨x, hfx, hxy⟩
    rw [hx]
    simp [indicator, h, hy]

theorem projectedMass_indicator (F : Row n → Prop) (s : Row n) :
    projectedMass (fun x => (indicator F x : ℝ)) s = (traceCount F s : ℝ) := by
  unfold projectedMass traceCount vertices
  rw [← total_natCast]
  congr 1
  funext y
  exact fiberMax_indicator _ _ _

theorem projection_expect (hp : 0 ≤ p) (hp' : p ≤ 1) (F : Row n → Prop)
    (h : VCAtMost F d) :
    p^d * (vertices F : ℝ) ≤ expect p (fun s => (traceCount F s : ℝ)) := by
  let w := fun x => (indicator F x : ℝ)
  have hw : ∀ x, 0 ≤ w x := fun _ => Nat.cast_nonneg _
  have hs : support w = F := by
    funext x
    by_cases hx : F x <;> simp [w, support, indicator, hx]
  have htotal : total w = (vertices F : ℝ) := total_natCast _
  have hproj : projectedMass w = fun s => (traceCount F s : ℝ) :=
    funext (projectedMass_indicator F)
  have h' := weighted_projection (d := d) hp hp' w hw (by rw [hs]; exact h)
  rw [htotal, hproj] at h'
  exact h'

theorem projection_second_moment (hp : 0 ≤ p) (hp' : p ≤ 1) (F : Row n → Prop)
    (h : VCAtMost F d) :
    p^(2*d) * (vertices F : ℝ)^2 ≤
      expect p (fun s => (traceCount F s : ℝ)^2) := by
  have h₀ : 0 ≤ p^d * (vertices F : ℝ) := mul_nonneg (pow_nonneg hp _) (Nat.cast_nonneg _)
  have h₁ := pow_le_pow_left₀ h₀ (projection_expect hp hp' F h) 2
  rw [Nat.mul_comm, pow_mul, ← mul_pow]
  exact h₁.trans (sq_expect_le hp hp' (fun s => (traceCount F s : ℝ)))

theorem projection_score_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (F : Row n → Prop)
    (h : VCAtMost F d) (hF : 0 < vertices F) {K : ℝ} (hK : 0 < K)
    (score : Row n → Row n → ℝ)
    (count : ∀ s, (traceCount F s : ℝ)^2 ≤
      (K * (vertices F : ℝ)) * total (fun x => score x s)) :
    p^(2*d) * (vertices F : ℝ) / K ≤ total (fun x => expect p (score x)) := by
  have h' := (projection_second_moment hp hp' F h).trans (expect_mono hp hp' count)
  rw [expect_scale, expect_total p (fun s x => score x s)] at h'
  have hpos : (0 : ℝ) < vertices F := Nat.cast_pos.mpr hF
  apply (div_le_iff₀ hK).mpr
  apply le_of_mul_le_mul_right _ hpos
  linarith only [h']

end SampleCompression.Teaching
end
