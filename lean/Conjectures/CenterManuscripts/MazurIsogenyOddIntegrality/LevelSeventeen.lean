import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LevelSeventeenModel
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LevelSeventeenFibres

section X017

/-!
Stable lines of order 17 over ℚ. The formula for j from the first three
abscissas adapts the translation calculation in Workbench/X011.lean.
The two numerical values agree with D. Zywina, On the possible images of
the mod ℓ representations associated to elliptic curves over ℚ, Thm 1.10.
Only the explicit orbit, trace, descent and polynomial identities enter
the proof.
-/

open scoped Classical
open WeierstrassCurve Affine Affine.Point OrbitStep
noncomputable section
namespace X017

private def C (r c B : L) := B^2 - 24*(r-c)
private def delta (r c B : L) :=
  B^2*c - 8*(r-c)^3 - 27*c^2 + 9*B*(r-c)*c

private structure Source (r c B j : L) : Prop where
  b : (B+4)*c = (r-c)^2
  nz : delta r c B ≠ 0
  inv : j * delta r c B = C r c B^3

private lemma pair_sum {A : Affine L} {P Q : A.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : P + Q ≠ 0) (hs : P - Q ≠ 0) :
    (x (P+Q)+x (P-Q)) * (x P-x Q)^2 =
      2*(x P+x Q)*(x P*x Q) + A.b₂*(x P*x Q) + A.b₄*(x P+x Q) + A.b₆ := by
  obtain ⟨t, _, eq⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some c d h' =>
      rw [addSubMap_sym2x_some_some h h'] at eq
      have h1 := congrFun eq 1
      have h2 := congrFun eq 2
      simp [sym2x, affine _ ha, affine _ hs] at h1 h2
      simp only [x, xRep_some, Matrix.cons_val_zero]
      rw [← h2]
      linear_combination h1

private lemma third {A : Affine L} {P : A.Point} (ho : addOrderOf P = 17) :
    gap P 3 * gap P 2 ^ 2 =
      (6*x P^2 + A.b₂*x P + A.b₄) * gap P 2 + den (x P) A := by
  have h1 : P ≠ 0 := by
    intro e
    rw [e, addOrderOf_zero] at ho
    norm_num at ho
  have h2 : 2 • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by omega)
  have h3 : 3 • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by omega)
  have ha : 2 • P + P = 3 • P := by rw [← succ_nsmul]
  have hs : 2 • P - P = P := by rw [two_nsmul, add_sub_cancel_right]
  have e := pair_sum h2 h1 (by rw [ha]; exact h3) (by rw [hs]; exact h1)
  rw [ha, hs] at e
  unfold gap ab den
  linear_combination e

set_option maxHeartbeats 2000000 in
private lemma source {A : WeierstrassCurve L} [A.IsElliptic] {P : A.toAffine.Point}
    (ho : addOrderOf P = 17) :
    ∃ B : L, Source (orbit P 3) (den (x P) A.toAffine / gap P 2 ^ 3) B A.j := by
  let a := x P
  let d := gap P 2
  let f := den a A.toAffine
  let g := 6*a^2 + A.b₂*a + A.b₄
  let b := 12*a + A.b₂
  have hd : d ≠ 0 := away ho 2 le_rfl (by decide)
  have td : num a A.toAffine = den a A.toAffine * (a+d) := by
    have e := relation ho 2 le_rfl (by decide)
    have h1 : gap P (2-1) = 0 := by change gap P 1 = 0; simp [gap, ab]
    rw [h1, mul_zero, zero_mul] at e
    dsimp only [a, d, gap]
    linear_combination -e
  unfold num den at td
  have hrel : (b+4*d)*f = g^2 := by
    dsimp only [b, g, f, den]
    linear_combination -4*td - A.b_relation
  have hdelta : b^2*d*f - 8*g^3 - 27*f^2 + 9*b*g*f = A.Δ := by
    dsimp only [b, g, f, den, WeierstrassCurve.Δ]
    linear_combination -(12*a+A.b₂)^2 * td - 6*a*(6*a+A.b₂)*A.b_relation
  have hr : orbit P 3 - f / d^3 = g / d^2 := by
    have he : gap P 3 * d^2 = g*d + f := third ho
    change gap P 3 / d - f / d^3 = g / d^2
    field_simp [hd]
    linear_combination he
  have hc : C (orbit P 3) (f / d^3) (b / d) = A.c₄ / d^2 := by
    unfold C
    rw [hr]
    dsimp only [b, g, WeierstrassCurve.c₄]
    field_simp [hd]
    ring
  have hD : delta (orbit P 3) (f / d^3) (b / d) = A.Δ / d^6 := by
    unfold delta
    rw [hr, ← hdelta]
    field_simp [hd]
  change ∃ B : L, Source (orbit P 3) (f / d^3) B A.j
  refine ⟨b/d, ⟨?_, ?_, ?_⟩⟩
  · rw [hr]
    field_simp [hd]
    linear_combination hrel
  · rw [hD]
    exact div_ne_zero A.isUnit_Δ.ne_zero (pow_ne_zero 6 hd)
  · rw [hc, hD, A.j_eq]
    field_simp [hd, A.isUnit_Δ.ne_zero]

section Recovery
open Fibre

private structure Invariants (s t j : L) : Prop where
  nz : bval s t disc * bval s t d ^ 3 ≠ 0
  eq : j * (bval s t disc * bval s t d ^ 3) = bval s t four ^ 3

/-- Clear the denominators in the chart s = a₃, t = a₄. -/
private lemma recover_invariants {s t c B j : L} (h : Source s c B j)
    (hs : s ≠ 0) (hs1 : s ≠ 1) (ht : t ≠ 0) (hc : c = t * s^2 / (1-s)) :
    Invariants s t j := by
  have hu := sub_ne_zero.mpr hs1.symm
  have hd : bval s t d ≠ 0 := by rw [value_d]; exact mul_ne_zero ht hu
  have hn : bval s t n = c * bval s t d := by
    rw [value_n, value_d, hc]
    field_simp [hu]
  have hm : bval s t m = (s-c) * bval s t d := by
    rw [value_m, value_z, value_d, hc]
    field_simp [hu]
  have hk : bval s t k = B * bval s t d := by
    have e : bval s t m ^ 2 = (B+4) * bval s t n * bval s t d := by
      rw [hm, hn, mul_pow, ← h.b]
      ring
    rw [value_m, value_n, mul_pow, mul_pow] at e
    have hz : bval s t z ^ 2 = (B+4) * bval s t d := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 ht))
      linear_combination e
    rw [value_k, hz]
    ring
  have h4 : bval s t four = C s c B * bval s t d ^ 2 := by
    rw [value_four, hk, hm]
    unfold C
    ring
  have hD : bval s t disc = delta s c B * bval s t d ^ 3 := by
    rw [value_disc, hk, hm, hn]
    unfold delta
    ring
  constructor
  · rw [hD]
    exact mul_ne_zero (mul_ne_zero h.nz (pow_ne_zero 3 hd)) (pow_ne_zero 3 hd)
  · rw [h4, hD]
    linear_combination (bval s t d)^6 * h.inv

private lemma identify {s t j a b : L} (h : Invariants s t j) (ha : a ≠ 0)
    (hc : a * bval s t four ^ 3 + b * bval s t disc * bval s t d ^ 3 = 0) :
    j = -b / a := by
  apply (eq_div_iff ha).mpr
  apply mul_right_cancel₀ h.nz
  linear_combination hc + a * h.eq

private lemma classify {W : WeierstrassCurve L} [W.IsElliptic] {P : W.toAffine.Point}
    (ho : addOrderOf P = 17) (hm : Model (orbit P))
    (ha : Acoord (orbit P) = 0 ∨ Acoord (orbit P) = 17) :
    W.j = -882216989 / 131072 ∨ W.j = -297756989 / 2 := by
  obtain ⟨B, h⟩ := source (A := W) (P := P) ho
  have ch := chain ho (by decide)
  have ht := ch.ne 4 (by decide) (by decide)
  have ht1 := ch.other 4 (by decide) (by decide)
  have hi := recover_invariants h (ch.ne 3 (by decide) (by decide))
    (ch.other 3 (by decide) (by decide)) ht (ch.chart (by decide)).1
  unfold Acoord at ha
  rcases ha with e|e
  · left
    apply identify (a := 131072) (b := 882216989) hi (by norm_num)
    apply zero_case ht ht1 hm.condition
    rw [hm.trace]
    linear_combination (bval (orbit P 3) (orbit P 4) Plane17.Bi.dx) * e
  · right
    apply identify (a := 2) (b := 297756989) hi (by norm_num)
    apply seventeen_case ht ht1 (left_ne_zero_of_mul hi.nz) hm.condition
    rw [hm.trace]
    linear_combination (bval (orbit P 3) (orbit P 4) Plane17.Bi.dx) * e / 4

end Recovery

/-- The two possible j-invariants for a Galois-stable line of order 17. -/
theorem j_values (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : Geom E)
    (ho : addOrderOf P = 17)
    (hs : ∀ σ : Gal, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom P = k • P) :
    E.j = -882216989 / 131072 ∨ E.j = -297756989 / 2 := by
  have hm := orbit_model ho
  have ha := rational_A E P ho hs hm
  have h := classify (W := E.map (algebraMap ℚ L)) (P := P) ho hm ha
  rw [WeierstrassCurve.map_j] at h
  rcases h with e|e
  · left
    apply (algebraMap ℚ L).injective
    simpa only [map_div₀, map_neg, map_ofNat] using e
  · right
    apply (algebraMap ℚ L).injective
    simpa only [map_div₀, map_neg, map_ofNat] using e

theorem odd_integrality (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : Geom E)
    (ho : addOrderOf P = 17)
    (hs : ∀ σ : Gal, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom P = k • P) :
    ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ E.j.den := by
  intro p hp hgt hd
  have h2 : p ∣ 2 := by
    rcases j_values E P ho hs with e|e
    · have he : E.j.den = 2^17 := by
        have h := Rat.den_div_eq_of_coprime (a := -882216989) (b := 131072)
          (by decide +kernel) (by decide +kernel)
        rw [e, show (2:ℕ)^17 = 131072 by decide]
        apply Nat.cast_injective (R := ℤ)
        simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using h
      rw [he] at hd
      exact hp.dvd_of_dvd_pow hd
    · have he : E.j.den = 2 := by
        have h := Rat.den_div_eq_of_coprime (a := -297756989) (b := 2)
          (by decide +kernel) (by decide +kernel)
        rw [e]
        apply Nat.cast_injective (R := ℤ)
        simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using h
      rwa [he] at hd
  exact (not_le_of_gt hgt) (Nat.le_of_dvd (by decide) h2)

end X017
end

end X017
