import Mathlib

/-!
# Convex concentration on the uniform sign cube

The distance is Euclidean. We use coordinate sums on ordinary function spaces,
so the statement does not use the sup norm on a finite product. The proof of
the convex distance inequality constructs a point of the convex hull for every
vertex by slicing off one coordinate. No minimizing point needs to be chosen.
-/

noncomputable section

namespace ConvexCube

open Real
open scoped Classical

abbrev Vertex (ι : Type*) := ι → Bool

variable {ι κ : Type*}

def sign (x : Vertex ι) (i : ι) : ℝ := if x i then 1 else -1

def hull (A : Finset (Vertex ι)) : Set (ι → ℝ) :=
  convexHull ℝ (sign '' (A : Set (Vertex ι)))

/-- An affine map that sends the specified vertices to vertices of the second
set sends the first hull into the second. -/
private theorem map_hull {A : Finset (Vertex ι)} {B : Finset (Vertex κ)}
    (g : (ι → ℝ) → κ → ℝ)
    (ha : ∀ x y : ι → ℝ, ∀ a b : ℝ, a + b = 1 →
      g (a • x + b • y) = a • g x + b • g y)
    (hv : ∀ x ∈ A, ∃ y ∈ B, sign y = g (sign x)) :
    ∀ x ∈ hull A, g x ∈ hull B := by
  suffices h : hull A ⊆ g ⁻¹' hull B from fun _ hx => h hx
  refine convexHull_min ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact subset_convexHull ℝ _ (hv x hx)
  · intro x hx y hy a b h₁ h₂ hab
    change g (a • x + b • y) ∈ hull B
    rw [ha x y a b hab]
    exact convex_convexHull ℝ _ hx hy h₁ h₂ hab

/-! The scalar cost of mixing the smaller slice into the larger one. -/

private def factor (r : ℝ) : ℝ := exp ((1-r)^2 / 4 - r * log r)

private theorem exp_chord (x y : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    exp ((1-r)*x + r*y) ≤ (1-r)*exp x + r*exp y :=
  convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr hr') hr
    (sub_add_cancel 1 r)

private theorem mix_exp (x y : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    exp ((1-r)^2 / 4 + (1-r)*x + r*y) ≤
      factor r * ((1-r)*exp x + r^2*exp y) := by
  have h := exp_chord x (log r + y) hr hr'
  rw [exp_add (log r)] at h
  have hlog : r * exp (log r) = r^2 := by
    rcases hr.eq_or_lt with h₀ | h₀
    · simp [← h₀]
    · rw [exp_log h₀, sq]
  rw [← mul_assoc r, hlog] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  unfold factor
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

-- A second exponential chord bounds exp (-r log r) by 2-r. The remaining
-- slack pays for the squared distance in the newly added coordinate.
private theorem factor_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1+r) * (1 + factor r) ≤ 4 := by
  let z := (1-r)^2 / 4
  have hc : exp (-(r * log r)) ≤ 2-r := by
    rcases hr.eq_or_lt with h₀ | h₀
    · subst r; norm_num
    have h := exp_chord 0 (-log r) hr hr'
    rw [exp_zero, exp_neg, exp_log h₀, mul_inv_cancel₀ h₀.ne'] at h
    rw [mul_zero, zero_add, mul_neg, mul_one] at h
    linarith
  have hz : (1-z) * exp z ≤ 1 := by
    calc
      _ ≤ exp (-z) * exp z := mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp (-z)]) (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hp : (1+r)*(2-r) ≤ (3-r)*(1-z) := by
    dsimp [z]
    nlinarith [mul_nonneg (show 0 ≤ 1+r by linarith) (sq_nonneg (1-r))]
  calc
    (1+r) * (1 + factor r) = (1+r) + (1+r)*exp (-(r * log r))*exp z := by
      unfold factor
      rw [sub_eq_add_neg _ (r * log r), exp_add]
      dsimp [z]
      ring
    _ ≤ (1+r) + (1+r)*(2-r)*exp z := by gcongr
    _ ≤ (1+r) + (3-r)*(1-z)*exp z := by gcongr
    _ = (1+r) + (3-r)*((1-z)*exp z) := by ring
    _ ≤ (1+r) + (3-r)*1 := by gcongr; linarith
    _ = 4 := by ring

private theorem combine {b c u v n : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hcb : c ≤ b) (hn : 0 ≤ n)
    (hu : b*u ≤ n) (hv : c*v ≤ n) :
    (b+c) * (u + factor (c/b) * ((1-c/b)*u + (c/b)^2*v)) ≤ 4*n := by
  let r := c/b
  have hr : 0 ≤ r := div_nonneg hc hb.le
  have hr' : r ≤ 1 := (div_le_one hb).mpr hcb
  have he : r*b = c := div_mul_cancel₀ _ hb.ne'
  have hmix : b*((1-r)*u + r^2*v) ≤ n := by
    calc
      _ = (1-r)*(b*u) + r*(c*v) := by rw [← he]; ring
      _ ≤ (1-r)*n + r*n := by
        exact add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr'))
          (mul_le_mul_of_nonneg_left hv hr)
      _ = n := by ring
  have hf : 0 ≤ factor r := (exp_pos _).le
  calc
    _ = (1+r) * (b*u + factor r * (b*((1-r)*u + r^2*v))) := by
      change (b+c) * (u + factor r * ((1-r)*u + r^2*v)) = _
      rw [← he]
      ring
    _ ≤ (1+r) * (n + factor r * n) := by gcongr
    _ = ((1+r) * (1 + factor r))*n := by ring
    _ ≤ 4*n := mul_le_mul_of_nonneg_right (factor_bound hr hr') hn

/-! Slicing and recombining the cube. -/

private def join {α : Type*} (b : α) (x : ι → α) (i : Option ι) : α :=
  Option.casesOn i b x

private def push (b : Bool) (x : ι → ℝ) : Option ι → ℝ :=
  join (if b then 1 else -1) x

variable [Fintype ι] [Fintype κ]

def sqDist (x y : ι → ℝ) : ℝ := ∑ i, (x i - y i)^2

/-- Squared Euclidean distance from the sign vector to the specified convex hull. -/
def squaredDistance (A : Finset (Vertex ι)) (x : Vertex ι) : ℝ :=
  sInf (sqDist (sign x) '' hull A)

def prob (A : Finset (Vertex ι)) : ℝ :=
  (A.card : ℝ) / Fintype.card (Vertex ι)

private def weight (x : Vertex ι) (y : ι → ℝ) : ℝ := exp (sqDist (sign x) y / 16)

private def slice (A : Finset (Vertex (Option ι))) (b : Bool) : Finset (Vertex ι) :=
  Finset.univ.filter fun x => join b x ∈ A

-- Keep the same function-space enumeration before and after specializing to Option.
local instance (priority := high) {α : Type*} : DecidableEq (Option α) :=
  fun x y => Classical.propDecidable (x = y)

private theorem slice_sum (f : Vertex (Option ι) → ℝ) (b : Bool) :
    ∑ x, f x = (∑ x : Vertex ι, f (join b x)) + ∑ x : Vertex ι, f (join (!b) x) := by
  let e : Vertex (Option ι) ≃ Bool × (Vertex ι) := Equiv.piOptionEquivProd
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [hu, Finset.sum_pair (by decide : true ≠ false)]
  cases b
  · rw [add_comm]; rfl
  · rfl

private theorem slice_card (A : Finset (Vertex (Option ι))) (b : Bool) :
    (A.card : ℝ) = ((slice A b).card : ℝ) + (slice A (!b)).card := by
  simpa [← Finset.sum_filter, slice] using
    slice_sum (fun x => if x ∈ A then (1:ℝ) else 0) b

private theorem push_mem {A : Finset (Vertex (Option ι))} {b : Bool} {x : ι → ℝ}
    (hx : x ∈ hull (slice A b)) : push b x ∈ hull A := by
  refine map_hull (A := slice A b) (B := A) (push b) ?_ ?_ _ hx
  · intro x y a c hac
    funext i
    cases i with
    | none =>
      simp only [push, join, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← add_mul, hac, one_mul]
    | some i => rfl
  · intro z hz
    refine ⟨join b z, (Finset.mem_filter.mp hz).2, ?_⟩
    funext i
    cases i <;> rfl

private theorem push_weight (b : Bool) (x : Vertex ι) (u : ι → ℝ) :
    weight (join b x) (push b u) = weight x u := by
  cases b <;> simp [weight, sqDist, Fintype.sum_option, push, sign, join] <;> rfl

private theorem mix_weight (b : Bool) (x : Vertex ι) (u v : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    weight (join (!b) x) ((1-r) • push b u + r • push (!b) v) ≤
      factor r * ((1-r) * weight x u + r^2 * weight x v) := by
  have h : (∑ i, (sign x i - ((1-r)*u i + r*v i))^2) ≤
      (1-r)*sqDist (sign x) u + r*sqDist (sign x) v := by
    unfold sqDist
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    nlinarith [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) (sq_nonneg (u i - v i))]
  apply le_trans _ (mix_exp (sqDist (sign x) u / 16) (sqDist (sign x) v / 16) hr hr')
  apply exp_le_exp.mpr
  rw [sqDist, Fintype.sum_option]
  change (((if !b then (1:ℝ) else -1) -
      ((1-r) * (if b then 1 else -1) + r * (if !b then 1 else -1)))^2 +
      ∑ i, (sign x i - ((1-r)*u i + r*v i))^2) / 16 ≤ _
  cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    linarith

-- Multiplying by the cardinality lets us include an empty slice with zero mass.
private def Certificate (A : Finset (Vertex ι)) : Prop :=
  ∃ u : Vertex ι → ι → ℝ,
    (A.Nonempty → ∀ x, u x ∈ hull A) ∧
    (A.card : ℝ) * (∑ x, weight x (u x)) ≤ (Fintype.card (Vertex ι) : ℝ)^2

private def Bound (ι : Type*) [Fintype ι] : Prop := ∀ A : Finset (Vertex ι), Certificate A

private theorem certificate_empty {A : Finset (Vertex ι)} (h : ¬ A.Nonempty) :
    Certificate A := by
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  refine ⟨sign, ?_, ?_⟩
  · simp
  · simp

private theorem step (ih : Bound ι) (A : Finset (Vertex (Option ι))) (ha : A.Nonempty)
    (b : Bool) (hb : (slice A (!b)).card ≤ (slice A b).card) : Certificate A := by
  obtain ⟨u, hu, hU⟩ := ih (slice A b)
  obtain ⟨v, hv, hV⟩ := ih (slice A (!b))
  let m : ℝ := (slice A b).card
  let n : ℝ := (slice A (!b)).card
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  have hmn : (A.card : ℝ) = m+n := slice_card A b
  have hnm : n ≤ m := Nat.cast_le.mpr hb
  have hm : 0 < m := by linarith
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hne : (slice A b).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hm)
  let r := n/m
  have hr : 0 ≤ r := div_nonneg hn hm.le
  have hr' : r ≤ 1 := (div_le_one hm).mpr hnm
  let mix (x : Vertex ι) := (1-r) • push b (u x) + r • push (!b) (v x)
  let w (x : Vertex (Option ι)) :=
    if x none = b then push b (u (x ∘ some)) else mix (x ∘ some)
  refine ⟨w, ?_, ?_⟩
  · intro _ x
    have hleft : push b (u (x ∘ some)) ∈ hull A := push_mem (hu hne _)
    unfold w
    split
    · exact hleft
    rcases hn.eq_or_lt with hn₀ | hn₀
    · simpa [mix, r, ← hn₀] using hleft
    have hc : (slice A (!b)).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hn₀)
    exact convex_convexHull ℝ _ hleft (push_mem (hv hc _))
      (sub_nonneg.mpr hr') hr (sub_add_cancel 1 r)
  · let U := ∑ x, weight x (u x)
    let V := ∑ x, weight x (v x)
    have hleft (x : Vertex ι) : w (join b x) = push b (u x) := by
      simp [w, join]; rfl
    have hright (x : Vertex ι) : w (join (!b) x) = mix x := by
      simp [w, join]; rfl
    have hsum : (∑ x, weight x (w x)) ≤ U + factor r * ((1-r)*U + r^2*V) := by
      rw [slice_sum (fun x => weight x (w x)) b]
      simp only [hleft, hright, push_weight]
      apply add_le_add le_rfl
      unfold U V
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun x _ => mix_weight b x (u x) (v x) hr hr')
    have hcard : (Fintype.card (Vertex (Option ι)) : ℝ) = 2 * (Fintype.card (Vertex ι) : ℝ) := by
      simpa [two_mul] using slice_sum (ι := ι) (fun _ => (1:ℝ)) b
    apply le_trans (mul_le_mul_of_nonneg_left hsum hA.le)
    rw [hmn, hcard, mul_pow]
    rw [show (2:ℝ)^2 = 4 by norm_num]
    exact combine hm hn hnm (sq_nonneg _) hU hV

private theorem transfer (e : ι ≃ κ) (ih : Bound ι) : Bound κ := by
  intro A
  let f : Vertex ι ≃ Vertex κ := Equiv.arrowCongr e (Equiv.refl Bool)
  let D := A.map f.symm.toEmbedding
  obtain ⟨u, hu, hU⟩ := ih D
  let g := fun (x : ι → ℝ) (j : κ) => x (e.symm j)
  refine ⟨fun y => g (u (f.symm y)), ?_, ?_⟩
  · intro ha y
    have hd : D.Nonempty := ha.map
    refine map_hull (A := D) (B := A) g (fun _ _ _ _ _ => rfl) ?_ _ (hu hd _)
    intro x hx
    refine ⟨f x, ?_, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    simpa using hz
  · have hg (x : Vertex ι) : weight (f x) (g (u x)) = weight x (u x) := by
      unfold weight sqDist
      rw [← Equiv.sum_comp e]
      simp [g, sign, f]
    rw [← Equiv.sum_comp f (fun y => weight y (g (u (f.symm y)))),
      ← Fintype.card_congr f]
    simp only [Equiv.symm_apply_apply, hg]
    simpa only [D, Finset.card_map] using hU

universe u

private theorem bound (ι : Type u) [Fintype ι] : Bound ι := by
  refine Fintype.induction_empty_option (P := Bound) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let := Fintype.ofEquiv β e.symm
    exact transfer e ih
  · intro A
    by_cases ha : A.Nonempty
    · refine ⟨sign, ?_, ?_⟩
      · intro _ x
        obtain ⟨y, hy⟩ := ha
        exact subset_convexHull ℝ _ ⟨y, hy, congrArg sign (Subsingleton.elim _ _)⟩
      · have h := Finset.card_le_univ A
        have hc : Fintype.card (Vertex PEmpty.{u+1}) = 1 := Fintype.card_eq_one_iff.mpr
          ⟨fun _ => true, fun _ => Subsingleton.elim _ _⟩
        simpa [weight, sqDist, hc] using (Nat.cast_le (α := ℝ)).mpr h
    · exact certificate_empty ha
  · intro α _ ih A
    by_cases ha : A.Nonempty
    · rcases le_total (slice A false).card (slice A true).card with h | h
      · exact step ih A ha true h
      · exact step ih A ha false h
    · exact certificate_empty ha

/-- The exponential moment of the squared distance to the convex hull of a
nonempty event is at most the reciprocal of its uniform probability. -/
theorem convex_distance (A : Finset (Vertex ι)) (ha : A.Nonempty) :
    prob A * ((∑ x, exp (squaredDistance A x / 16)) / Fintype.card (Vertex ι)) ≤ 1 := by
  obtain ⟨u, hu, hU⟩ := bound ι A
  have hp : (0:ℝ) < Fintype.card (Vertex ι) := by positivity
  unfold prob
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hp hp), one_mul, ← sq]
  apply le_trans _ hU
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun x _ => exp_le_exp.mpr ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine csInf_le ?_ ⟨u x, hu ha x, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Uniform events separated from one another's convex hull on one side. -/
theorem separation (A B : Finset (Vertex ι)) {d : ℝ}
    (h : ∀ x ∈ B, ∀ y ∈ hull A, d ≤ sqDist (sign x) y) :
    prob A * prob B ≤ exp (-(d/16)) := by
  by_cases ha : A.Nonempty
  · have hp : (0:ℝ) < Fintype.card (Vertex ι) := by positivity
    have hl : (B.card : ℝ) * exp (d/16) ≤ ∑ x, exp (squaredDistance A x / 16) := by
      calc
        _ = ∑ _x ∈ B, exp (d/16) := by simp
        _ ≤ ∑ x ∈ B, exp (squaredDistance A x / 16) := by
          refine Finset.sum_le_sum fun x hx => exp_le_exp.mpr ?_
          apply div_le_div_of_nonneg_right _ (by norm_num)
          obtain ⟨z, hz⟩ := ha
          have hs : sign z ∈ hull A := subset_convexHull ℝ _ ⟨z, hz, rfl⟩
          refine le_csInf ⟨_, sign z, hs, rfl⟩ ?_
          rintro _ ⟨y, hy, rfl⟩
          exact h x hx y hy
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => (exp_pos _).le)
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_assoc]
    apply le_trans _ (convex_distance A ha)
    apply mul_le_mul_of_nonneg_left _ (by unfold prob; positivity)
    unfold prob
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hl hp.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
    simpa [prob] using (exp_pos (-(d/16))).le

/-- An event-wise form. The parameter L bounds the squared Lipschitz constant,
so no square roots are needed when applying a Parseval estimate. -/
theorem concentration_sq (f : (ι → ℝ) → ℝ) (hf : ConvexOn ℝ Set.univ f)
    {L : ℝ} (hL : 0 < L)
    (h : ∀ x y, (f x - f y)^2 ≤ L * ∑ i, (x i - y i)^2)
    (a : ℝ) {t : ℝ} (ht : 0 < t) (A D : Finset (Vertex ι))
    (ha : ∀ x ∈ A, f (sign x) ≤ a) (hd : ∀ x ∈ D, a+t ≤ f (sign x)) :
    prob A * prob D ≤ exp (-(t^2)/(16*L)) := by
  have hs : hull A ⊆ {x ∈ Set.univ | f x ≤ a} := by
    refine convexHull_min ?_ (hf.convex_le a)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Set.mem_univ _, ha x hx⟩
  rw [show -(t^2)/(16*L) = -((t^2/L)/16) by ring]
  apply separation
  intro x hx y hy
  have hxy : t ≤ f (sign x) - f y := by linarith [hd x hx, (hs hy).2]
  rw [div_le_iff₀ hL, mul_comm]
  exact le_trans ((sq_le_sq₀ ht.le (ht.le.trans hxy)).mpr hxy) (h _ _)

/-- Two-sided tail inequality for convex functions of independent uniform signs.
The squared Lipschitz bound uses the Euclidean sum of squares. -/
theorem concentration (f : (ι → ℝ) → ℝ) (hf : ConvexOn ℝ Set.univ f)
    {B : ℝ} (hB : 0 < B)
    (hL : ∀ x y, (f x - f y)^2 ≤ B^2 * ∑ i, (x i - y i)^2)
    (a : ℝ) {t : ℝ} (ht : 0 < t) :
    prob (Finset.univ.filter fun x => f (sign x) ≤ a) *
      prob (Finset.univ.filter fun x => a+t ≤ f (sign x)) ≤
        exp (-(t^2)/(16*B^2)) :=
  concentration_sq f hf (sq_pos_of_pos hB) hL a ht _ _
    (fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun _ hx => (Finset.mem_filter.mp hx).2)

end ConvexCube

end

/-! Additional finite-sum consequences of ConvexCube.lean.
Check this file after the ConvexCube checkpoint, or append its body to that file. -/

noncomputable section

namespace ConvexCube

open Real
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Uniform average over all independent signs. -/
def mean (f : Vertex ι → ℝ) : ℝ := (∑ x, f x) / Fintype.card (Vertex ι)

theorem mean_mono {f g : Vertex ι → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem mean_const (c : ℝ) : mean (ι := ι) (fun _ => c) = c := by
  have h : (0 : ℝ) < Fintype.card (Vertex ι) := by positivity
  unfold mean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ h.ne']

theorem mean_add (f g : Vertex ι → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem mean_mul_left (c : ℝ) (f : Vertex ι → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_indicator (A : Finset (Vertex ι)) :
    mean (fun x => if x ∈ A then 1 else 0) = prob A := by
  simp [mean, prob]

theorem prob_nonneg (A : Finset (Vertex ι)) : 0 ≤ prob A := by
  unfold prob
  positivity

theorem prob_le_one (A : Finset (Vertex ι)) : prob A ≤ 1 := by
  have hp : (0:ℝ) < Fintype.card (Vertex ι) := by positivity
  exact (div_le_one hp).mpr (Nat.cast_le.mpr (Finset.card_le_univ A))

theorem prob_mono {A B : Finset (Vertex ι)} (h : A ⊆ B) : prob A ≤ prob B :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (Nat.cast_nonneg _)

/-- The variable L controls the square of the Euclidean Lipschitz constant. -/
def Regular (f : (ι → ℝ) → ℝ) (L : ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ ∀ x y, (f x - f y)^2 ≤ L * ∑ i, (x i - y i)^2

/-- A second-moment lower bound for an upper level set. The pointwise
inequality completes a square on that set. -/
theorem prob_at_least (f : Vertex ι → ℝ) {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (h₁ : 2*a ≤ mean f) (h₂ : mean (fun x => (f x)^2) ≤ K*a^2) :
    1 ≤ K * prob (Finset.univ.filter fun x => a ≤ f x) := by
  let D := Finset.univ.filter fun x => a ≤ f x
  have hp (x : Vertex ι) : 2*K*a * f x ≤
      2*K*a^2 + (f x)^2 + (K*a)^2 * (if x ∈ D then 1 else 0) := by
    by_cases hx : a ≤ f x
    · rw [ite_eq_left (show x ∈ D from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)]
      nlinarith [sq_nonneg (f x - K*a), show 0 ≤ K*a^2 by positivity]
    · rw [ite_eq_right (show x ∉ D from fun h => hx (Finset.mem_filter.mp h).2)]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx)
        (show 0 ≤ 2*K*a by positivity), sq_nonneg (f x)]
  have hm := mean_mono hp
  rw [mean_mul_left, mean_add, mean_add, mean_const, mean_mul_left, mean_indicator] at hm
  change 1 ≤ K * prob D
  apply le_of_mul_le_mul_left _ (show 0 < K*a^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*K*a by positivity)]

/-- Markov's inequality at twice the root mean square. -/
theorem prob_at_most (f : Vertex ι → ℝ) {a : ℝ} (ha : 0 < a)
    (h₂ : mean (fun x => (f x)^2) ≤ a^2 / 4) :
    1 ≤ (4/3) * prob (Finset.univ.filter fun x => f x ≤ a) := by
  let D := Finset.univ.filter fun x => f x ≤ a
  have hp (x : Vertex ι) :
      a^2 ≤ (f x)^2 + a^2 * (if x ∈ D then 1 else 0) := by
    by_cases hx : f x ≤ a
    · rw [ite_eq_left (show x ∈ D from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)]
      nlinarith [sq_nonneg (f x)]
    · rw [ite_eq_right (show x ∉ D from fun h => hx (Finset.mem_filter.mp h).2)]
      nlinarith [lt_of_not_ge hx]
  have hm := mean_mono hp
  rw [mean_const, mean_add, mean_mul_left, mean_indicator] at hm
  change 1 ≤ (4/3) * prob D
  apply le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
  linarith

/-- In particular, any convex observable with the indicated two moments has
an exponentially small lower tail. No nonnegativity assumption is needed. -/
theorem lower_tail (f : (ι → ℝ) → ℝ) {L t K : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hK : 0 < K) (hf : Regular f L)
    (h₁ : 4*t ≤ mean (fun x => f (sign x)))
    (h₂ : mean (fun x => (f (sign x))^2) ≤ K*(2*t)^2) :
    prob (Finset.univ.filter fun x => f (sign x) ≤ t) ≤ K * exp (-(t^2)/(16*L)) := by
  let A := Finset.univ.filter fun x => f (sign x) ≤ t
  let D := Finset.univ.filter fun x => 2*t ≤ f (sign x)
  have hm : 1 ≤ K * prob D := prob_at_least (fun x => f (sign x))
    (show 0 < 2*t by positivity) hK (by linarith) h₂
  have hc := concentration_sq f hf.1 hL hf.2 t ht A D
    (fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun _ hx => (two_mul t) ▸ (Finset.mem_filter.mp hx).2)
  calc
    prob A ≤ prob A * (K * prob D) := le_mul_of_one_le_right (prob_nonneg A) hm
    _ = K * (prob A * prob D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hK.le

variable {s R : ℝ}

/-- First estimate in (4), with R the ratio p/n. -/
theorem tail_F (hs : 0 < s) (hR : 0 < R) (F : (κ → ℝ) → ℝ)
    (hf : Regular F (12*s*R))
    (hf₁ : s/4 ≤ mean (fun y => F (sign y)))
    (hf₂ : mean (fun y => (F (sign y))^2) ≤ 9*s^2) :
    prob (Finset.univ.filter fun y => F (sign y) ≤ s/16) ≤
      576 * exp (-s/(49152*R)) := by
  have h := lower_tail F (L := 12*s*R) (t := s/16) (K := 576)
    (by positivity) (by positivity) (by norm_num) hf (by linarith) (by linarith)
  rwa [show -((s/16)^2)/(16*(12*s*R)) = -s/(49152*R) by field_simp; ring] at h

/-- Second estimate in (4). Only the second moment of G is needed. -/
theorem tail_G (hs : 0 < s) (hR : 0 < R) (G : (κ → ℝ) → ℝ)
    (hg : Regular G (12*R))
    (hg₂ : mean (fun y => (G (sign y))^2) ≤ 9*s) :
    prob (Finset.univ.filter fun y => 12*√s ≤ G (sign y)) ≤
      (4/3) * exp (-3*s/(16*R)) := by
  let A := Finset.univ.filter fun y => G (sign y) ≤ 6*√s
  let D := Finset.univ.filter fun y => 12*√s ≤ G (sign y)
  have ht : 0 < 6*√s := by positivity
  have hm : 1 ≤ (4/3) * prob A := by
    apply prob_at_most (fun y => G (sign y)) ht
    rw [mul_pow, Real.sq_sqrt hs.le]
    linarith
  have hc := concentration_sq G hg.1 (by positivity) hg.2 (6*√s) ht A D
    (fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun _ hx => by rw [show 6*√s + 6*√s = 12*√s by ring]; exact (Finset.mem_filter.mp hx).2)
  rw [mul_pow, Real.sq_sqrt hs.le,
      show -(6^2*s)/(16*(12*R)) = -3*s/(16*R) by ring] at hc
  calc
    prob D ≤ ((4/3) * prob A) * prob D := le_mul_of_one_le_left (prob_nonneg D) hm
    _ = (4/3) * (prob A * prob D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)

/-- The uniform conditional estimate (5) for one fixed outer sign vector. -/
theorem tail_H (hs : 0 < s) (hR : 0 < R) (H : (ι → ℝ) → ℝ)
    (hh : Regular H (576*s*R))
    (hh₁ : s/64 ≤ mean (fun x => H (sign x)))
    (hh₂ : mean (fun x => (H (sign x))^2) ≤ 432*s^2) :
    prob (Finset.univ.filter fun x => H (sign x) ≤ s/256) ≤
      (432*128^2) * exp (-s/(16*576*256^2*R)) := by
  have h := lower_tail H (L := 576*s*R) (t := s/256) (K := 432*128^2)
    (by positivity) (by positivity) (by norm_num) hh (by linarith) (by linarith)
  rwa [show -((s/256)^2)/(16*(576*s*R)) = -s/(16*576*256^2*R) by field_simp] at h

/-- The fraction of cells in a rectangular product is the average column fraction. -/
theorem pair_fraction (E : Finset (Vertex ι × Vertex κ)) :
    (E.card : ℝ) / ((Fintype.card (Vertex ι) : ℝ) * Fintype.card (Vertex κ)) =
      mean (fun y => prob (Finset.univ.filter fun x => (x,y) ∈ E)) := by
  have hc : (E.card : ℝ) =
      ∑ y, ((Finset.univ.filter fun x => (x,y) ∈ E).card : ℝ) := by
    simpa [← Finset.sum_filter] using Fintype.sum_prod_type_right
      (fun z : Vertex ι × Vertex κ => if z ∈ E then (1:ℝ) else 0)
  rw [hc]
  simp only [mean, prob, ← Finset.sum_div]
  ring

/-- Admissible outer signs for the conditional estimate. -/
def Good (s : ℝ) (F G : (κ → ℝ) → ℝ) (y : Vertex κ) : Prop :=
  s/16 ≤ F (sign y) ∧ G (sign y) ≤ 12*√s

/-- The joint event can be arbitrary. Its columns at admissible y need only
lie below the required threshold of H y. -/
theorem pair_tail (hs : 0 < s) (hR : 0 < R) (F G : (κ → ℝ) → ℝ)
    (H : Vertex κ → (ι → ℝ) → ℝ)
    (hf : Regular F (12*s*R)) (hg : Regular G (12*R))
    (hf₁ : s/4 ≤ mean (fun y => F (sign y)))
    (hf₂ : mean (fun y => (F (sign y))^2) ≤ 9*s^2)
    (hg₂ : mean (fun y => (G (sign y))^2) ≤ 9*s)
    (hh : ∀ y, Good s F G y →
      Regular (H y) (576*s*R) ∧ s/64 ≤ mean (fun x => H y (sign x)) ∧
        mean (fun x => (H y (sign x))^2) ≤ 432*s^2)
    (E : Finset (Vertex ι × Vertex κ))
    (he : ∀ x y, (x,y) ∈ E → H y (sign x) ≤ s/256) :
    (E.card : ℝ) / ((Fintype.card (Vertex ι) : ℝ) * Fintype.card (Vertex κ)) ≤
      (576+4/3+432*128^2) * exp (-s/(16*576*256^2*R)) := by
  let A := Finset.univ.filter fun y => F (sign y) ≤ s/16
  let B := Finset.univ.filter fun y => 12*√s ≤ G (sign y)
  let q := exp (-s/(16*576*256^2*R))
  have hq : 0 < q := exp_pos _
  have hA : prob A ≤ 576*q := by
    apply le_trans (tail_F hs hR F hf hf₁ hf₂)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    field_simp
    linarith
  have hB : prob B ≤ (4/3)*q := by
    apply le_trans (tail_G hs hR G hg hg₂)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    field_simp
    linarith
  have hp (y : Vertex κ) :
      prob (Finset.univ.filter fun x => (x,y) ∈ E) ≤
        (if y ∈ A then 1 else 0) + (if y ∈ B then 1 else 0) + (432*128^2)*q := by
    by_cases ha : y ∈ A
    · rw [ite_eq_left ha]
      apply le_trans (prob_le_one _)
      split <;> linarith
    rw [ite_eq_right ha]
    by_cases hb : y ∈ B
    · rw [ite_eq_left hb]
      apply le_trans (prob_le_one _)
      linarith
    rw [ite_eq_right hb, zero_add, zero_add]
    have hy : Good s F G y :=
      ⟨le_of_not_ge fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
       le_of_not_ge fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
    obtain ⟨hr, h₁, h₂⟩ := hh y hy
    apply le_trans _ (tail_H hs hR (H y) hr h₁ h₂)
    apply prob_mono
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he x y (Finset.mem_filter.mp hx).2⟩
  have hm := mean_mono hp
  rw [mean_add, mean_add, mean_indicator, mean_indicator, mean_const] at hm
  rw [pair_fraction]
  apply le_trans hm
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add hA hB) le_rfl

end ConvexCube

end

/-! Sign sums on the real inner product space underlying a Euclidean observable.
This body uses ConvexCube.lean followed by CubeTails.lean.
-/

noncomputable section

namespace ConvexCube

open Real
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Flip one independent bit, leaving all other coordinates fixed. -/
private def flip (i : ι) : Equiv.Perm (Vertex ι) :=
  let g := fun (x : Vertex ι) j => if j = i then !(x j) else x j
  have h : Function.Involutive g := by
    intro x
    funext j
    by_cases e : j = i <;> simp [g, e]
  ⟨g, g, h, h⟩

private def partialSum (w : ι → E) (s : Finset ι) (x : Vertex ι) : E :=
  ∑ i ∈ s, sign x i • w i

/-- Pairing each vertex with its flip averages over the two choices at i. -/
private theorem mean_insert (w : ι → E) {s : Finset ι} {i : ι} (hi : i ∉ s) (F : E → ℝ) :
    2 * mean (fun x => F (partialSum w (insert i s) x)) =
      mean (fun x => F (partialSum w s x + w i) + F (partialSum w s x - w i)) := by
  let g (x : Vertex ι) := F (partialSum w (insert i s) x)
  have he : mean (fun x => g (flip i x)) = mean g := by
    unfold mean
    rw [Equiv.sum_comp]
  have hp (x : Vertex ι) : partialSum w s (flip i x) = partialSum w s x := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [sign, flip, hji]
  have hstep (x : Vertex ι) :
      partialSum w (insert i s) x = sign x i • w i + partialSum w s x :=
    Finset.sum_insert hi
  calc
    _ = mean (fun x => g x + g (flip i x)) := by rw [mean_add, he, two_mul]
    _ = _ := by
      congr 1
      funext x
      unfold g
      rw [hstep, hstep, hp]
      cases hx : x i <;> simp [sign, flip, hx, sub_eq_add_neg, add_comm]

private theorem two_norms (u v : E) :
    ‖u+v‖^2 + ‖u-v‖^2 = 2 * (‖u‖^2 + ‖v‖^2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

private theorem four_norms (u v : E) :
    ‖u+v‖^4 + ‖u-v‖^4 ≤ 2 * (‖u‖^4 + 6*‖v‖^2 * ‖u‖^2 + ‖v‖^4) := by
  have h : (inner ℝ u v)^2 ≤ (‖u‖ * ‖v‖)^2 :=
    sq_le_sq.mpr ((abs_real_inner_le_norm u v).trans (le_abs_self _))
  have hp (a : ℝ) : a^4 = (a^2)^2 := by ring
  rw [hp ‖u+v‖, hp ‖u-v‖, norm_add_sq_real, norm_sub_sq_real]
  nlinarith only [h]

private theorem partial_moments (w : ι → E) (s : Finset ι) :
    mean (fun x => ‖partialSum w s x‖^2) = ∑ i ∈ s, ‖w i‖^2 ∧
    mean (fun x => ‖partialSum w s x‖^4) ≤
      3*(∑ i ∈ s, ‖w i‖^2)^2 - 2*∑ i ∈ s, ‖w i‖^4 := by
  induction s using Finset.induction_on with
  | empty => simp [partialSum, mean_const]
  | @insert i s hi ih =>
    have h₂ := mean_insert w hi (fun v => ‖v‖^2)
    simp_rw [two_norms] at h₂
    rw [mean_mul_left, mean_add, mean_const, ih.1] at h₂
    have h₄ := (mean_insert w hi (fun v => ‖v‖^4)).le.trans
      (mean_mono fun x => four_norms (partialSum w s x) (w i))
    rw [mean_mul_left, mean_add, mean_add, mean_mul_left, mean_const, ih.1] at h₄
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨by linarith only [h₂], by nlinarith only [h₄, ih.2]⟩

/-- Exact second moment of a finite Rademacher sum. -/
theorem sign_second (w : ι → E) :
    mean (fun x => ‖∑ i, sign x i • w i‖^2) = ∑ i, ‖w i‖^2 :=
  (partial_moments w Finset.univ).1

/-- Fourth moment, with the diagonal correction retained. -/
theorem sign_fourth_sharp (w : ι → E) :
    mean (fun x => ‖∑ i, sign x i • w i‖^4) ≤
      3*(∑ i, ‖w i‖^2)^2 - 2*∑ i, ‖w i‖^4 :=
  (partial_moments w Finset.univ).2

theorem sign_fourth (w : ι → E) :
    mean (fun x => ‖∑ i, sign x i • w i‖^4) ≤
      3 * (mean (fun x => ‖∑ i, sign x i • w i‖^2))^2 := by
  rw [sign_second]
  exact (sign_fourth_sharp w).trans (sub_le_self _ (by positivity))

/-- A nonnegative observable with the fourth-moment bound has a substantial
first moment. The proof uses z*(z-c)^2*(z+2*c) ≥ 0 with c three times the target. -/
theorem mean_ge_sqrt_third (f : Vertex ι → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h₄ : mean (fun x => (f x)^4) ≤ 3*(mean (fun x => (f x)^2))^2) :
    √(mean (fun x => (f x)^2) / 3) ≤ mean f := by
  let d := mean (fun x => (f x)^2)
  have hd : 0 ≤ d := by
    unfold d mean
    positivity
  let a := √(d/3)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have he : d = 3*a^2 := by
    unfold a
    rw [Real.sq_sqrt (by positivity)]
    ring
  change a ≤ mean f
  rcases ha.eq_or_lt with h | h
  · rw [← h, ← mean_const (ι := ι) 0]
    exact mean_mono hf
  have hp (x : Vertex ι) :
      (3*(3*a)^2) * (f x)^2 ≤ (f x)^4 + (2*(3*a)^3) * f x := by
    have hnn := mul_nonneg (mul_nonneg (hf x) (sq_nonneg (f x - 3*a)))
      (add_nonneg (hf x) (show 0 ≤ 2*(3*a) by positivity))
    nlinarith only [hnn]
  have hm := mean_mono hp
  rw [mean_mul_left, mean_add, mean_mul_left] at hm
  change (3*(3*a)^2) * d ≤ _ at hm
  change _ ≤ 3*d^2 at h₄
  rw [he] at hm h₄
  apply le_of_mul_le_mul_left _ (show 0 < 54*a^3 by positivity)
  linarith only [hm, h₄]

/-- First moment directly in terms of the coefficient energy. -/
theorem sign_first (w : ι → E) :
    √((∑ i, ‖w i‖^2) / 3) ≤ mean (fun x => ‖∑ i, sign x i • w i‖) := by
  have h := mean_ge_sqrt_third (fun x => ‖∑ i, sign x i • w i‖)
    (fun _ => norm_nonneg _) (sign_fourth w)
  rwa [sign_second] at h

/-- A lower bound using a pointwise majorant and an energy comparison. -/
theorem mean_ge_of_coefficients (w : ι → E) (f : Vertex ι → ℝ)
    (h : ∀ x, ‖∑ i, sign x i • w i‖ ≤ f x) {a : ℝ} (ha : 3*a^2 ≤ ∑ i, ‖w i‖^2) :
    a ≤ mean f := by
  apply le_trans _ ((sign_first w).trans (mean_mono h))
  exact Real.le_sqrt_of_sq_le (by linarith only [ha])

/-! Complex scalar versions using ordinary multiplication. -/

theorem complex_sign_second (w : ι → ℂ) :
    mean (fun x => ‖∑ i, (sign x i : ℂ) * w i‖^2) = ∑ i, ‖w i‖^2 := by
  simpa only [Complex.real_smul] using sign_second w

theorem complex_sign_fourth (w : ι → ℂ) :
    mean (fun x => ‖∑ i, (sign x i : ℂ) * w i‖^4) ≤
      3*(mean (fun x => ‖∑ i, (sign x i : ℂ) * w i‖^2))^2 := by
  simpa only [Complex.real_smul] using sign_fourth w

theorem complex_sign_first (w : ι → ℂ) :
    √((∑ i, ‖w i‖^2) / 3) ≤ mean (fun x => ‖∑ i, (sign x i : ℂ) * w i‖) := by
  simpa only [Complex.real_smul] using sign_first w

end ConvexCube

end

/-! Linear observables on the uniform sign cube.
Use after ConvexCube, CubeTails and SignMoments. -/

noncomputable section

namespace ConvexCube

open Real
open scoped Classical

variable {ι τ E : Type*} [Fintype ι] [Fintype τ]

/-- The two Fourier estimates required of a pair of coordinate families. -/
structure FamilyBound (R : ℝ) (U V : τ → (ι → ℝ) →ₗ[ℝ] ℂ) : Prop where
  energy : ∀ z, (∑ k, (‖U k z‖^2 + ‖V k z‖^2)) ≤ 4*R*∑ i, (z i)^2
  second : ∀ k (u v : ℂ),
    let q := mean (fun x => ‖u * U k (sign x) + v * V k (sign x)‖^2)
    (‖u‖^2 + ‖v‖^2)/5 ≤ q ∧ q ≤ 3*(‖u‖^2 + ‖v‖^2)

theorem mean_sum (g : τ → Vertex ι → ℝ) :
    mean (fun x => ∑ k, g k x) = ∑ k, mean (g k) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

theorem sq_sum_le (f : τ → ℝ) :
    (∑ k, f k)^2 ≤ (Fintype.card τ : ℝ) * ∑ k, (f k)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : τ => (1:ℝ)) f

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] in
theorem convex_norm_linear (A : (ι → ℝ) →ₗ[ℝ] E) :
    ConvexOn ℝ Set.univ (fun z => ‖A z‖) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  change ‖A (a • x + b • y)‖ ≤ a * ‖A x‖ + b * ‖A y‖
  rw [map_add, map_smul, map_smul]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

theorem regular_norm_linear (A : (ι → ℝ) →ₗ[ℝ] E) {L : ℝ}
    (h : ∀ z, ‖A z‖^2 ≤ L * ∑ i, (z i)^2) :
    Regular (fun z => ‖A z‖) L := by
  refine ⟨convex_norm_linear A, ?_⟩
  intro x y
  apply le_trans _ (h (x-y))
  rw [map_sub]
  exact sq_le_sq.mpr ((abs_norm_sub_norm_le _ _).trans (le_abs_self _))

theorem regular_sum_norm (A : τ → (ι → ℝ) →ₗ[ℝ] E) {L : ℝ}
    (h : ∀ z, (∑ k, ‖A k z‖)^2 ≤ L * ∑ i, (z i)^2) :
    Regular (fun z => ∑ k, ‖A k z‖) L := by
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => (convex_norm_linear (A k)).2 hx hy ha hb hab
  · intro x y
    apply le_trans _ (h (x-y))
    apply sq_le_sq.mpr
    rw [← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans _ (le_abs_self _)
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [map_sub]
    exact abs_norm_sub_norm_le _ _

/-- Collect the output coordinates using their Euclidean norm. -/
def stack (A : τ → (ι → ℝ) →ₗ[ℝ] E) :
    (ι → ℝ) →ₗ[ℝ] PiLp 2 (fun _ : τ => E) :=
  (WithLp.linearEquiv 2 ℝ (τ → E)).symm.toLinearMap.comp (LinearMap.pi A)

omit [Fintype ι] in
theorem stack_sq (A : τ → (ι → ℝ) →ₗ[ℝ] E) (z : ι → ℝ) :
    ‖stack A z‖^2 = ∑ k, ‖A k z‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ (stack A z)

theorem mean_stack_second (A : τ → (ι → ℝ) →ₗ[ℝ] E) :
    mean (fun x => ‖stack A (sign x)‖^2) =
      ∑ k, mean (fun x => ‖A k (sign x)‖^2) := by
  simp_rw [stack_sq]
  exact mean_sum (fun k x => ‖A k (sign x)‖^2)

theorem sum_norm_second (A : τ → (ι → ℝ) →ₗ[ℝ] E) :
    mean (fun x => (∑ k, ‖A k (sign x)‖)^2) ≤
      (Fintype.card τ : ℝ) * ∑ k, mean (fun x => ‖A k (sign x)‖^2) := by
  have h := mean_mono (fun x => sq_sum_le (fun k => ‖A k (sign x)‖))
  rw [mean_mul_left, mean_sum (fun k x => ‖A k (sign x)‖^2)] at h
  exact h

end Normed

section Hilbert

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Identify the coefficient expansion by applying the map to the coordinate basis. -/
theorem linear_sign_fourth (A : (ι → ℝ) →ₗ[ℝ] E) :
    mean (fun x => ‖A (sign x)‖^4) ≤ 3*(mean (fun x => ‖A (sign x)‖^2))^2 := by
  let w (i : ι) := A (Pi.single i 1)
  have h (z : ι → ℝ) : A z = ∑ i, z i • w i := by
    have e : (∑ i, z i • (Pi.single i 1 : ι → ℝ)) = z := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    exact (congrArg A e.symm).trans (by simp [map_sum, w])
  simp_rw [h]
  exact sign_fourth w

theorem linear_sign_first (A : (ι → ℝ) →ₗ[ℝ] E) {d : ℝ}
    (hd : 3*d^2 ≤ mean (fun x => ‖A (sign x)‖^2)) :
    d ≤ mean (fun x => ‖A (sign x)‖) := by
  apply le_trans _ (mean_ge_sqrt_third (fun x => ‖A (sign x)‖)
    (fun _ => norm_nonneg _) (linear_sign_fourth A))
  exact Real.le_sqrt_of_sq_le (by linarith only [hd])

theorem sum_norm_first (A : τ → (ι → ℝ) →ₗ[ℝ] E) (d : τ → ℝ)
    (h : ∀ k, 3*(d k)^2 ≤ mean (fun x => ‖A k (sign x)‖^2)) :
    (∑ k, d k) ≤ mean (fun x => ∑ k, ‖A k (sign x)‖) := by
  rw [mean_sum (fun k x => ‖A k (sign x)‖)]
  exact Finset.sum_le_sum (fun k _ => linear_sign_first (A k) (h k))

end Hilbert

end ConvexCube

end

/-! Conditional concentration for two pairs of complex linear observables.
This file follows LinearMoments.lean. -/

noncomputable section

namespace ConvexCube

open Real
open scoped Classical

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] {R : ℝ}

private abbrev Block := WithLp 2 (ℂ × ℂ)

private def block (u v : ℂ) : Block := WithLp.toLp 2 (u,v)

private theorem block_sq (u v : ℂ) : ‖block u v‖^2 = ‖u‖^2 + ‖v‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

private theorem row_estimate (w : Block) (u v : ℂ) :
    ‖w.fst * u + w.snd * v‖ ≤ ‖w‖ * ‖block u v‖ := by
  apply le_trans (norm_add_le _ _)
  rw [norm_mul, norm_mul]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 w, block_sq]
  nlinarith only [sq_nonneg (‖w.fst‖*‖v‖ - ‖w.snd‖*‖u‖)]

private theorem coeff_size {a b : ℂ} (h : max ‖a‖ ‖b‖ = 1) :
    1 ≤ ‖a‖^2 + 2*‖b‖^2 ∧ ‖a‖^2 + 2*‖b‖^2 ≤ 3 := by
  rcases le_total ‖a‖ ‖b‖ with hab | hab
  · rw [max_eq_right hab] at h
    rw [h] at hab ⊢
    constructor <;> nlinarith [norm_nonneg a, sq_nonneg ‖a‖]
  · rw [max_eq_left hab] at h
    rw [h] at hab ⊢
    constructor <;> nlinarith [norm_nonneg b, sq_nonneg ‖b‖]

/-- The two entries of the bilinear expression viewed as coefficients for X. -/
private def outer (Y₁ Y₂ : τ → (κ → ℝ) →ₗ[ℝ] ℂ) (a b : τ → ℂ) (k : τ) :
    (κ → ℝ) →ₗ[ℝ] Block :=
  (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).symm.toLinearMap.comp
    ((a k • Y₁ k + b k • Y₂ k).prod (b k • Y₁ k))

omit [Fintype κ] [Fintype τ] in
private theorem outer_sq (Y₁ Y₂ : τ → (κ → ℝ) →ₗ[ℝ] ℂ) (a b : τ → ℂ)
    (k : τ) (z : κ → ℝ) :
    ‖outer Y₁ Y₂ a b k z‖^2 =
      ‖a k * Y₁ k z + b k * Y₂ k z‖^2 + ‖b k * Y₁ k z‖^2 :=
  block_sq _ _

private theorem outer_energy {Y₁ Y₂ : τ → (κ → ℝ) →ₗ[ℝ] ℂ}
    (hY : FamilyBound R Y₁ Y₂) {a b : τ → ℂ} (hab : ∀ k, max ‖a k‖ ‖b k‖ = 1)
    (z : κ → ℝ) :
    (∑ k, ‖outer Y₁ Y₂ a b k z‖^2) ≤ 12*R * ∑ i, (z i)^2 := by
  calc
    _ ≤ ∑ k, 3 * (‖Y₁ k z‖^2 + ‖Y₂ k z‖^2) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have row (c d : ℂ) :
          ‖c * Y₁ k z + d * Y₂ k z‖^2 ≤ (‖c‖^2 + ‖d‖^2) *
            (‖Y₁ k z‖^2 + ‖Y₂ k z‖^2) := by
        have h := pow_le_pow_left₀ (norm_nonneg _)
          (row_estimate (block c d) (Y₁ k z) (Y₂ k z)) 2
        rw [mul_pow, block_sq, block_sq] at h
        exact h
      rw [outer_sq]
      have h := row (b k) 0
      simp only [zero_mul, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
      have hd := mul_le_mul_of_nonneg_right (coeff_size (hab k)).2
        (show 0 ≤ ‖Y₁ k z‖^2 + ‖Y₂ k z‖^2 by positivity)
      linarith only [h, row (a k) (b k), hd]
    _ = 3 * ∑ k, (‖Y₁ k z‖^2 + ‖Y₂ k z‖^2) := (Finset.mul_sum ..).symm
    _ ≤ 3 * (4*R * ∑ i, (z i)^2) := mul_le_mul_of_nonneg_left (hY.energy z) (by norm_num)
    _ = _ := by ring

private theorem outer_second {Y₁ Y₂ : τ → (κ → ℝ) →ₗ[ℝ] ℂ}
    (hY : FamilyBound R Y₁ Y₂) {a b : τ → ℂ} (hab : ∀ k, max ‖a k‖ ‖b k‖ = 1)
    (k : τ) :
    let q := mean (fun y => ‖outer Y₁ Y₂ a b k (sign y)‖^2)
    1/5 ≤ q ∧ q ≤ 9 := by
  have h₁ := hY.second k (a k) (b k)
  have h₂ := hY.second k (b k) 0
  simp only [zero_mul, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h₂
  have hc := coeff_size (hab k)
  simp only [outer_sq, mean_add]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hc.1, hc.2]

/-- Aggregate row bounds into the two outer observables. -/
private theorem outer_estimates (W : τ → (κ → ℝ) →ₗ[ℝ] Block)
    (he : ∀ z, (∑ k, ‖W k z‖^2) ≤ 12*R * ∑ i, (z i)^2)
    (hm : ∀ k, let q := mean (fun y => ‖W k (sign y)‖^2)
               1/5 ≤ q ∧ q ≤ 9) :
    let s : ℝ := Fintype.card τ
    let F := fun z => ∑ k, ‖W k z‖
    let G := fun z => ‖stack W z‖
    Regular F (12*s*R) ∧ Regular G (12*R) ∧
      s/4 ≤ mean (fun y => F (sign y)) ∧
      mean (fun y => (F (sign y))^2) ≤ 9*s^2 ∧
      mean (fun y => (G (sign y))^2) ≤ 9*s := by
  let s : ℝ := Fintype.card τ
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hsum : (∑ k, mean (fun y => ‖W k (sign y)‖^2)) ≤ 9*s := by
    calc
      _ ≤ ∑ _k : τ, (9:ℝ) := Finset.sum_le_sum fun k _ => (hm k).2
      _ = 9*s := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  refine ⟨regular_sum_norm W ?_, regular_norm_linear (stack W) ?_, ?_, ?_, ?_⟩
  · intro z
    apply le_trans (sq_sum_le (fun k => ‖W k z‖))
    apply le_trans (mul_le_mul_of_nonneg_left (he z) hs)
    change s * _ ≤ 12*s*R * _
    exact le_of_eq (by ring)
  · intro z
    rw [stack_sq]
    exact he z
  · have h := sum_norm_first W (fun _ => 1/4) (by
      intro k
      exact le_trans (by norm_num) (hm k).1)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← div_eq_mul_one_div] at h
    exact h
  · apply le_trans (sum_norm_second W)
    apply le_trans (mul_le_mul_of_nonneg_left hsum hs)
    change s*(9*s) ≤ 9*s^2
    exact le_of_eq (by ring)
  · rw [mean_stack_second]
    exact hsum

/-- With y fixed, each summand is the norm of a complex linear combination
of the two observations of x. The maps are real-linear in x. -/
private def contract (X₁ X₂ : τ → (ι → ℝ) →ₗ[ℝ] ℂ) (w : τ → Block) (k : τ) :
    (ι → ℝ) →ₗ[ℝ] ℂ :=
  (w k).fst • X₁ k + (w k).snd • X₂ k

private theorem contract_energy {X₁ X₂ : τ → (ι → ℝ) →ₗ[ℝ] ℂ}
    (hX : FamilyBound R X₁ X₂) (w : τ → Block)
    {s : ℝ} (hw : (∑ k, ‖w k‖^2) ≤ 144*s) (z : ι → ℝ) :
    (∑ k, ‖contract X₁ X₂ w k z‖)^2 ≤ 576*s*R * ∑ i, (z i)^2 := by
  let X (k : τ) := block (X₁ k z) (X₂ k z)
  have he : (∑ k, ‖X k‖^2) ≤ 4*R * ∑ i, (z i)^2 := by
    simp only [X, block_sq]
    exact hX.energy z
  have hn : 0 ≤ 144*s := le_trans (by positivity) hw
  calc
    _ ≤ (∑ k, ‖w k‖ * ‖X k‖)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact Finset.sum_le_sum (fun k _ => row_estimate (w k) (X₁ k z) (X₂ k z))
    _ ≤ (∑ k, ‖w k‖^2) * ∑ k, ‖X k‖^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ (fun k => ‖w k‖) (fun k => ‖X k‖)
    _ ≤ (144*s) * (4*R * ∑ i, (z i)^2) := mul_le_mul hw he (by positivity) hn
    _ = _ := by ring

private theorem contract_estimates {X₁ X₂ : τ → (ι → ℝ) →ₗ[ℝ] ℂ}
    (hX : FamilyBound R X₁ X₂) (w : τ → Block)
    (h₁ : (Fintype.card τ : ℝ)/16 ≤ ∑ k, ‖w k‖)
    (h₂ : (∑ k, ‖w k‖^2) ≤ 144*(Fintype.card τ : ℝ)) :
    let s : ℝ := Fintype.card τ
    let H := fun z => ∑ k, ‖contract X₁ X₂ w k z‖
    Regular H (576*s*R) ∧ s/64 ≤ mean (fun x => H (sign x)) ∧
      mean (fun x => (H (sign x))^2) ≤ 432*s^2 := by
  let s : ℝ := Fintype.card τ
  let T := contract X₁ X₂ w
  have hm (k : τ) :
      let q := mean (fun x => ‖T k (sign x)‖^2)
      ‖w k‖^2/5 ≤ q ∧ q ≤ 3*‖w k‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact hX.second k (w k).fst (w k).snd
  refine ⟨regular_sum_norm T (contract_energy hX w h₂), ?_, ?_⟩
  · apply le_trans _ (sum_norm_first T (fun k => ‖w k‖/4) ?_)
    · rw [← Finset.sum_div]
      linarith only [h₁]
    · intro k
      nlinarith only [(hm k).1, sq_nonneg ‖w k‖]
  · apply le_trans (sum_norm_second T)
    have htotal : (∑ k, mean (fun x => ‖T k (sign x)‖^2)) ≤ 432*s := by
      calc
        _ ≤ ∑ k, 3*‖w k‖^2 := Finset.sum_le_sum (fun k _ => (hm k).2)
        _ = 3*∑ k, ‖w k‖^2 := (Finset.mul_sum ..).symm
        _ ≤ 432*s := by unfold s; linarith only [h₂]
    apply le_trans (mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg _))
    change s*(432*s) ≤ 432*s^2
    exact le_of_eq (by ring)

/-- A simultaneous small-value bound for the bilinear four-corner expression.
The assumptions on each side of the product concern only its own signs.
Dependence among the different frequencies is allowed. -/
theorem bilinear_tail (hR : 0 < R) (hs : 0 < Fintype.card τ)
    (X₁ X₂ : τ → (ι → ℝ) →ₗ[ℝ] ℂ) (Y₁ Y₂ : τ → (κ → ℝ) →ₗ[ℝ] ℂ)
    (hX : FamilyBound R X₁ X₂) (hY : FamilyBound R Y₁ Y₂)
    (a b : τ → ℂ) (hab : ∀ k, max ‖a k‖ ‖b k‖ = 1)
    (E : Finset (Vertex ι × Vertex κ))
    (he : ∀ x y, (x,y) ∈ E →
      (∑ k, ‖X₁ k (sign x) * (a k * Y₁ k (sign y) + b k * Y₂ k (sign y)) +
        X₂ k (sign x) * (b k * Y₁ k (sign y))‖) ≤ (Fintype.card τ : ℝ)/256) :
    (E.card : ℝ) / ((Fintype.card (Vertex ι) : ℝ) * Fintype.card (Vertex κ)) ≤
      (576+4/3+432*128^2) * exp (-(Fintype.card τ : ℝ)/(16*576*256^2*R)) := by
  let W := outer Y₁ Y₂ a b
  let w (y : Vertex κ) (k : τ) := W k (sign y)
  let F (z : κ → ℝ) := ∑ k, ‖W k z‖
  let G (z : κ → ℝ) := ‖stack W z‖
  let H (y : Vertex κ) (z : ι → ℝ) := ∑ k, ‖contract X₁ X₂ (w y) k z‖
  have hs' : 0 < (Fintype.card τ : ℝ) := Nat.cast_pos.mpr hs
  obtain ⟨hf, hg, hf₁, hf₂, hg₂⟩ :=
    outer_estimates W (outer_energy hY hab) (outer_second hY hab)
  refine pair_tail hs' hR F G H hf hg hf₁ hf₂ hg₂ ?_ E ?_
  · intro y hy
    have he' := pow_le_pow_left₀ (norm_nonneg _) hy.2 2
    change ‖stack W (sign y)‖^2 ≤ (12*√(Fintype.card τ : ℝ))^2 at he'
    rw [stack_sq, mul_pow, Real.sq_sqrt hs'.le, show (12:ℝ)^2 = 144 by norm_num] at he'
    exact contract_estimates hX (w y) hy.1 he'
  · intro x y hxy
    apply le_trans _ (he x y hxy)
    unfold H
    refine Finset.sum_le_sum (fun k _ => le_of_eq ?_)
    change ‖(a k * Y₁ k (sign y) + b k * Y₂ k (sign y)) * X₁ k (sign x) +
      (b k * Y₁ k (sign y)) * X₂ k (sign x)‖ = _
    rw [mul_comm _ (X₁ k (sign x)), mul_comm _ (X₂ k (sign x))]

end ConvexCube

end
