import Mathlib
import Conjectures.CenterManuscripts.MazurElevenModel
import Conjectures.CenterManuscripts.MazurElevenRationalLocus

section X011

/-!
The order-eleven stable-line case.  The recurrence and the concrete two-descent
come from CGandGameEngineLearner/goldbach-proofs at
c5da554a9fe50e81035c99b22e0c75c63a87eb54.  The quotient and reverse map
are checked as polynomial identities here.  For the geometric interpretation
see J. Parson, Moduli of Elliptic Curves, section 8.
-/

open scoped Classical
open WeierstrassCurve Affine Affine.Point OrbitStep
noncomputable section
namespace X011

abbrev L := AlgebraicClosure ℚ
abbrev Gal := L ≃ₐ[ℚ] L
abbrev Geom (E : WeierstrassCurve ℚ) := (E.toAffine.baseChange L).Point

private def H (x r : L) := (1-x)^2*r^2 - (4*x^2-5*x+2)*r + (1-x)^3
private def T (x r : L) := 2*(1-x)^2*r - (4*x^2-5*x+2)
private def D (x : L) := x*(x-1)
private def N (x : L) := x^5 - 2*x^4 + 3*x^3 - 2*x + 1
private def M (x : L) := (x^3-4*x^2+4*x-2)*(x^3+x^2+x-1)

private structure Params (x r c : L) : Prop where
  x0 : x ≠ 0
  s0 : 1-x ≠ 0
  r1 : 1-r ≠ 0
  c0 : c ≠ 0
  coeff : (1-r)*c = (1-x)*r^2
  plane : H x r = 0

private lemma Params.den_ne {x r c : L} (h : Params x r c) : D x ≠ 0 :=
  mul_ne_zero h.x0 (sub_ne_zero.mpr (sub_ne_zero.mp h.s0).symm)

private lemma params_of_chain {a : ℕ → L} {c : L} (h : OrbitStep.Chain 11 a c) :
    Params (1-a 4) (a 3) c := by
  obtain ⟨hc, ht, hu⟩ := h.chart (by decide)
  have e := h.flip 6 5 (by decide)
  rw [hu, ht] at e
  have hr := h.ne 3 (by decide) (by decide)
  have hs := h.ne 4 (by decide) (by decide)
  have v := sub_ne_zero.mpr (h.other 4 (by decide) (by decide)).symm
  have w := sub_ne_zero.mpr (h.other 3 (by decide) (by decide)).symm
  have he := (eq_div_iff w).mp hc
  refine ⟨v, by rw [sub_sub_cancel]; exact hs, w, ?_, ?_, ?_⟩
  · rw [hc]
    exact div_ne_zero (mul_ne_zero hs (pow_ne_zero 2 hr)) w
  · rw [sub_sub_cancel, mul_comm, he]
  · field_simp at e
    unfold H
    linear_combination e

private def U {A : Affine L} (P : A.Point) := 1 - orbit P 4
private def X {A : Affine L} (P : A.Point) := N (U P) / D (U P)^2
private def W {A : Affine L} (P : A.Point) :=
  T (U P) (orbit P 3) * M (U P) / (U P * D (U P)^3)

section Quotient
variable {A : Affine L} {P : A.Point}

private lemma params (ho : addOrderOf P = 11) :
    Params (U P) (orbit P 3) (den (x P) A / gap P 2 ^ 3) :=
  params_of_chain (chain ho (by decide))

set_option maxHeartbeats 1500000 in
private lemma quotient_eq (ho : addOrderOf P = 11) :
    W P ^ 2 = 4*X P^3 - 4*X P^2 - 40*X P - 79 := by
  have h := params ho
  have he := h.plane
  unfold H at he
  have hT : T (U P) (orbit P 3) ^ 2 = U P^2 * (4*U P^3 - 4*U P^2 + 1) := by
    unfold T
    linear_combination 4*(1-U P)^2 * he
  have hv (z : L) : (4*z^3 - 4*z^2 + 1) * M z^2 =
      4*N z^3 - 4*N z^2*D z^2 - 40*N z*D z^4 - 79*D z^6 := by
    unfold D M N
    ring
  calc
    W P ^ 2 = (4*U P^3 - 4*U P^2 + 1) * M (U P)^2 / D (U P)^6 := by
      unfold W
      rw [div_pow, mul_pow, mul_pow, hT]
      field_simp [h.x0, h.den_ne]
    _ = _ := by
      rw [hv]
      unfold X
      field_simp [h.den_ne]

private lemma twice_order (ho : addOrderOf P = 11) : addOrderOf (2 • P) = 11 := by
  rw [addOrderOf_nsmul' P (by norm_num), ho]
  norm_num

private lemma relation_double (ho : addOrderOf P = 11) :
    orbit P 3 = 1 - U P + U P * U (2 • P) := by
  have e : (8 : ℕ) • P = -((3 : ℕ) • P) := by
    rw [eq_neg_iff_add_eq_zero, ← add_smul, show (8:ℕ)+3 = 11 by decide,
      ← ho, addOrderOf_nsmul_eq_zero]
  have e8 : ab (2 • P) 4 = ab P 3 := by
    simp only [ab, ← mul_nsmul, show (4:ℕ)*2 = 8 by decide, e, x, xRep_neg]
  have e4 : ab (2 • P) 2 = ab P 4 := by
    simp only [ab, ← mul_nsmul, show (2:ℕ)*2 = 4 by decide]
  have e2 : x (2 • P) = ab P 2 := rfl
  have h0 := away ho 2 le_rfl (by decide)
  have h1 := away (twice_order ho) 2 le_rfl (by decide)
  unfold gap at h0 h1
  rw [e4, e2] at h1
  unfold U orbit gap
  rw [e4, e8, e2]
  field_simp [h0, h1]
  ring

private def F (x z : L) :=
  x^2*z^2 - 2*x^2*z + x^2 - 2*x*z^2 + 2*x*z - x + z^2 - z

set_option maxHeartbeats 900000 in
private lemma double_X (ho : addOrderOf P = 11) : X (2 • P) = X P := by
  have h := params ho
  have h' := params (twice_order ho)
  have e := h.plane
  rw [relation_double ho] at e
  have hf : F (U P) (U (2 • P)) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h.x0)
    unfold F
    unfold H at e
    linear_combination e
  symm
  unfold X
  apply (div_eq_div_iff (pow_ne_zero 2 h.den_ne) (pow_ne_zero 2 h'.den_ne)).mpr
  unfold F at hf
  unfold N D
  linear_combination (U P - U (2 • P)) * (U P^2 * U (2 • P)^2 - U P - U (2 • P) + 1) * hf

private lemma powers_X (ho : addOrderOf P = 11) (i : ℕ) :
    addOrderOf ((2^i : ℕ) • P) = 11 ∧ X ((2^i : ℕ) • P) = X P := by
  induction i with
  | zero => simp [ho]
  | succ i ih =>
    rw [pow_succ', mul_smul]
    exact ⟨twice_order ih.1, (double_X ih.1).trans ih.2⟩

private lemma neg_W (P : A.Point) : W (-P) = W P := by
  simp only [W, U, orbit, gap, ab, smul_neg, x, xRep_neg]

end Quotient

section Descent
variable {E : WeierstrassCurve ℚ}

private def act (E : WeierstrassCurve ℚ) (σ : Gal) : Geom E →+ Geom E :=
  Point.map (W' := E.toAffine) σ.toAlgHom

private lemma map_x (σ : Gal) (P : Geom E) : σ (x P) = x (act E σ P) := by
  cases P with
  | zero => exact map_one σ
  | some => rfl

private lemma map_orbit (σ : Gal) (P : Geom E) (n : ℕ) :
    σ (orbit P n) = orbit (act E σ P) n := by
  simp only [orbit, gap, ab, map_div₀, map_sub, map_x, map_nsmul]

private lemma map_X (σ : Gal) (P : Geom E) : σ (X P) = X (act E σ P) := by
  simp only [X, U, D, N, map_div₀, map_mul, map_pow, map_add, map_sub, map_one,
    map_ofNat, map_orbit]

private lemma map_W (σ : Gal) (P : Geom E) : σ (W P) = W (act E σ P) := by
  simp only [W, U, D, M, T, map_div₀, map_mul, map_pow, map_add, map_sub, map_one,
    map_ofNat, map_orbit]

private lemma units_eleven : ∀ k : Fin 11, k.val ≠ 0 →
    (∃ i : Fin 10, 2^i.val % 11 = k.val) ∧
    (k.val^5 % 11 = 1 ∨ k.val^5 % 11 = 10) := by decide

private lemma fixed_coords {P : Geom E} (ho : addOrderOf P = 11)
    (σ : Gal) (hσ : ∃ n : ℕ, act E σ P = n • P) :
    σ (X P) = X P ∧ σ (W P) = W P := by
  obtain ⟨n, hn⟩ := hσ
  have hmod (j : ℕ) : (j % 11) • P = j • P := by
    rw [← ho, mod_addOrderOf_nsmul]
  let k : Fin 11 := ⟨n % 11, Nat.mod_lt _ (by decide)⟩
  have he : act E σ P = k.val • P := hn.trans (hmod n).symm
  have hk : k.val ≠ 0 := by
    intro h
    have hzero : act E σ P = 0 :=
      he.trans ((congrArg (fun j : ℕ => j • P) h).trans (zero_nsmul P))
    have h0 : P = 0 := Point.map_injective (W' := E.toAffine) σ.toAlgHom
      (hzero.trans (map_zero (act E σ)).symm)
    rw [h0, addOrderOf_zero] at ho
    norm_num at ho
  obtain ⟨⟨i, hi⟩, h5⟩ := units_eleven k hk
  have hx : σ (X P) = X P := by
    rw [map_X, he, ← hi, hmod]
    exact (powers_X ho i.val).2
  refine ⟨hx, ?_⟩
  have hs : σ (W P)^2 = W P^2 := by
    rw [← map_pow, quotient_eq ho]
    simp only [map_sub, map_mul, map_pow, map_ofNat, hx]
  have ht : σ (σ (σ (σ (σ (W P))))) = W P := by
    have hpow : σ (σ (σ (σ (σ (W P))))) = W ((k.val^5) • P) := by
      rw [show k.val^5 = k.val*k.val*k.val*k.val*k.val by ring]
      simp only [map_W, map_nsmul, he, ← mul_nsmul, mul_assoc]
    rw [hpow, ← hmod (k.val^5)]
    rcases h5 with h|h
    · rw [h, one_nsmul P]
    · have h10 : (10 : ℕ) • P = -P := by
        rw [eq_neg_iff_add_eq_zero, ← succ_nsmul]
        change (11:ℕ) • P = 0
        rw [← ho, addOrderOf_nsmul_eq_zero]
      rw [h, h10, neg_W]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e|e
  · exact e
  · rw [e]
    simpa only [e, map_neg, neg_neg] using ht

private lemma fixed_scalar {t : L} (h : ∀ σ : Gal, σ t = t) :
    ∃ a : ℚ, algebraMap ℚ L a = t := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_bot]
  exact fun σ => h σ

end Descent

/- A reverse map to the conductor-eleven model with an available two-descent. -/
private def q (t : ℚ) := 5*t^2 + 5*t - 29
private def p (t : ℚ) := t^5 + 10*t^4 + 45*t^3 - 400*t^2 - 845*t - 775
private def v (t : ℚ) :=
  t^6 + 3*t^5 - 54*t^4 + 613*t^3 + 1752*t^2 + 8585*t + 6451

private lemma large {t w : ℚ} (hw : w^2 = 4*t^3 - 4*t^2 - 40*t - 79) : 2 < t := by
  by_contra! h
  rcases le_or_gt t (-2) with h1|h1
  · have h3 : t^3 ≤ -8 := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show t+2 ≤ 0 by linarith)
        (show 0 ≤ t^2-2*t+4 by nlinarith [sq_nonneg (t-1)])]
    nlinarith only [hw, h3, sq_nonneg w, sq_nonneg (t+5)]
  rcases le_or_gt t 0 with h2|h2
  · have h3 := mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg t)
    nlinarith only [hw, h3, sq_nonneg w, mul_pos (show 0 < t+2 by linarith)
      (show 0 < t+8 by linarith)]
  have ht : t^2 ≤ 4 := by nlinarith
  nlinarith only [hw, h2, sq_nonneg w, sq_nonneg t, mul_le_mul_of_nonneg_left ht h2.le]

set_option maxHeartbeats 1800000 in
private lemma affine_locus {t w : ℚ} (hw : w^2 = 4*t^3 - 4*t^2 - 40*t - 79) :
    t = 5 ∨ t = 16 := by
  have ht := large hw
  have hq : q t ≠ 0 := by unfold q; nlinarith [sq_nonneg (t-2)]
  have hv : (4*t^3 - 4*t^2 - 40*t - 79) * v t^2 =
      4*p t^3 - 4*p t^2*q t^2 + q t^6 := by
    unfold p q v
    ring
  have hsq : (w * v t / q t^3)^2 =
      4*(p t / q t^2)^3 - 4*(p t / q t^2)^2 + 1 := by
    rw [div_pow, mul_pow, hw, hv]
    field_simp [hq]
  have he : ((w * v t / q t^3 - 1)/2)^2 + (w * v t / q t^3 - 1)/2 =
      (p t / q t^2)^3 - (p t / q t^2)^2 := by
    linear_combination hsq / 4
  have ht0 : 0 < t := by linarith
  rcases Conjectures.CenterManuscripts.MazurElevenRationalLocus _ _ he with hp|hp
  · left
    have e := (div_eq_iff (pow_ne_zero 2 hq)).mp hp
    rw [zero_mul] at e
    apply mul_right_cancel₀ (show t^4 + 15*t^3 + 120*t^2 + 200*t + 155 ≠ 0 by positivity)
    unfold p at e
    linear_combination e
  · right
    have e := (div_eq_iff (pow_ne_zero 2 hq)).mp hp
    apply mul_right_cancel₀ (show t^4 + t^3 + 11*t^2 + 41*t + 101 ≠ 0 by positivity)
    unfold p q at e
    linear_combination e

private lemma rational_X {E : WeierstrassCurve ℚ} {P : Geom E} (ho : addOrderOf P = 11)
    (hs : ∀ σ : Gal, ∃ n : ℕ, act E σ P = n • P) : X P = 5 ∨ X P = 16 := by
  have h (σ : Gal) := fixed_coords ho σ (hs σ)
  obtain ⟨a, ha⟩ := fixed_scalar (fun σ => (h σ).1)
  obtain ⟨b, hb⟩ := fixed_scalar (fun σ => (h σ).2)
  have he : b^2 = 4*a^3 - 4*a^2 - 40*a - 79 := by
    apply (algebraMap ℚ L).injective
    simp only [map_pow, map_sub, map_mul, map_ofNat, ha, hb, quotient_eq ho]
  rw [← ha]
  rcases affine_locus he with e|e
  · left; rw [e, map_ofNat]
  · right; rw [e, map_ofNat]

/- Translation by the first abscissa, followed by weight scaling by its gap. -/
private def C (r c B : L) := B^2 - 24*(r-c)
private def delta (r c B : L) :=
  B^2*c - 8*(r-c)^3 - 27*c^2 + 9*B*(r-c)*c

private structure Source (z r c B j : L) : Prop where
  h : Params z r c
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

private lemma third {A : Affine L} {P : A.Point} (ho : addOrderOf P = 11) :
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
    (ho : addOrderOf P = 11) :
    ∃ B : L, Source (U P) (orbit P 3) (den (x P) A.toAffine / gap P 2 ^ 3) B A.j := by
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
  change ∃ B : L, Source (U P) (orbit P 3) (f / d^3) B A.j
  refine ⟨b/d, ⟨params ho, ?_, ?_, ?_⟩⟩
  · rw [hr]
    field_simp [hd]
    linear_combination hrel
  · rw [hD]
    exact div_ne_zero A.isUnit_Δ.ne_zero (pow_ne_zero 6 hd)
  · rw [hc, hD, A.j_eq]
    field_simp [hd, A.isUnit_Δ.ne_zero]

/- The two equations for a fibre recover the original chart uniquely. -/
private lemma identify {x r c B j w R Z Y : L} (h : Source x r c B j)
    (hw0 : w ≠ 0) (hw : T x r * M x = w * (x * D x^3))
    (hr : T x R * M x = w * (x * D x^3)) (hc : (1-R)*Z = (1-x)*R^2)
    (hb : (Y+4)*Z = (R-Z)^2) : Source x R Z Y j := by
  have hm : M x ≠ 0 := by
    have hn := mul_ne_zero hw0 (mul_ne_zero h.h.x0 (pow_ne_zero 3 h.h.den_ne))
    intro e
    rw [e, mul_zero] at hw
    exact hn hw.symm
  have er : r = R := by
    have e := mul_right_cancel₀ hm (hw.trans hr.symm)
    unfold T at e
    apply mul_left_cancel₀ (mul_ne_zero (show (2:L) ≠ 0 by norm_num) (pow_ne_zero 2 h.h.s0))
    linear_combination e
  subst R
  have ec : c = Z := mul_left_cancel₀ h.h.r1 (h.h.coeff.trans hc.symm)
  subst Z
  have eb : B = Y := add_right_cancel (mul_right_cancel₀ h.h.c0 (h.b.trans hb.symm))
  subst Y
  exact h

set_option maxHeartbeats 2400000 in
private lemma fibre_5_pos {x r c B j : L} (h : Source x r c B j)
    (hm : N x = 5 * D x^2) (hw : T x r * M x = (11) * (x * D x^3)) :
    j = -32768 := by
  unfold N D at hm
  let R : L := 3*x^4 - 19*x^3 + 27*x^2 + x - 4
  let Z : L := -3*x^4 + 21*x^3 - 37*x^2 + 13*x
  let Y : L := -16*x^4 + 104*x^3 - 156*x^2 + 8*x + 16
  have h' : Source x R Z Y j := by
    refine identify h (w := 11) (by norm_num) hw ?_ ?_ ?_
    · dsimp only [T, M, D, R]
      linear_combination (6*x^7 - 26*x^6 + 32*x^5 - 28*x^4 + 62*x^3 - 90*x^2 + 66*x - 20) * hm
    · dsimp only [R, Z]
      linear_combination (9*x^4 - 51*x^3 + 43*x^2 + 57*x - 16) * hm
    · dsimp only [R, Z, Y]
      linear_combination (12*x^3 - 84*x^2 + 132*x - 16) * hm
  let I : L := 192*x^4 - 1216*x^3 + 1728*x^2 + 96*x - 288
  have hi : C R Z Y = I := by
    dsimp only [C, R, Z, Y, I]
    linear_combination (256*x^3 - 1536*x^2 + 1728*x + 640) * hm
  apply mul_right_cancel₀ h'.nz
  rw [h'.inv, hi]
  dsimp only [delta, R, Z, Y, I]
  linear_combination (10223616*x^7 - 139984896*x^6 + 704118784*x^5
    - 1579810816*x^4 + 1509064704*x^3 - 428441600*x^2
    + 24346624*x - 7110656) * hm

set_option maxHeartbeats 2400000 in
private lemma fibre_5_neg {x r c B j : L} (h : Source x r c B j)
    (hm : N x = 5 * D x^2) (hw : T x r * M x = (-11) * (x * D x^3)) :
    j = -121 := by
  unfold N D at hm
  let R : L := -2*x^4 + 12*x^3 - 15*x^2 - x + 4
  let Z : L := x^4 - 7*x^3 + 10*x^2 + 9*x - 8
  let Y : L := 8*x^4 - 51*x^3 + 71*x^2 + 12*x - 26
  have h' : Source x R Z Y j := by
    refine identify h (w := -11) (by norm_num) hw ?_ ?_ ?_
    · dsimp only [T, M, D, R]
      linear_combination (-4*x^7 + 16*x^6 - 18*x^5 + 18*x^4 - 38*x^3 + 54*x^2 - 38*x + 12) * hm
    · dsimp only [R, Z]
      linear_combination (4*x^4 - 22*x^3 + 20*x^2 + 5*x + 8) * hm
    · dsimp only [R, Z, Y]
      linear_combination (-x^3 + 10*x + 32) * hm
  let I : L := -17*x^4 + 104*x^3 - 137*x^2 + x + 31
  have hi : C R Z Y = I := by
    dsimp only [C, R, Z, Y, I]
    linear_combination (64*x^3 - 368*x^2 + 329*x + 357) * hm
  apply mul_right_cancel₀ h'.nz
  rw [h'.inv, hi]
  dsimp only [delta, R, Z, Y, I]
  linear_combination (2831*x^7 - 24446*x^6 + 49508*x^5 + 19455*x^4 + 60015*x^3 - 330928*x^2 - 158723*x + 211775) * hm

set_option maxHeartbeats 2400000 in
private lemma fibre_16_pos {x r c B j : L} (h : Source x r c B j)
    (hm : N x = 16 * D x^2) (hw : T x r * M x = (121) * (x * D x^3)) :
    j = -24729001 := by
  unfold N D at hm
  let R : L := (29*x^4 - 499*x^3 + 620*x^2 + 19*x - 27) / 11
  let Z : L := -3*x^4 + 54*x^3 - 105*x^2 + 56*x - 7
  let Y : L := (-222*x^4 + 3848*x^3 - 5223*x^2 + 466*x + 102) / 11
  have h' : Source x R Z Y j := by
    refine identify h (w := 121) (by norm_num) hw ?_ ?_ ?_
    · dsimp only [T, M, D, R]
      linear_combination ((58*x^7 - 244*x^6 + 272*x^5 - 246*x^4 + 634*x^3 - 854*x^2 + 554*x - 152) / 11) * hm
    · dsimp only [R, Z]
      linear_combination ((841*x^4 - 13688*x^3 + 4391*x^2 + 19316*x - 3655) / 121) * hm
    · dsimp only [R, Z, Y]
      linear_combination ((3482*x^3 - 60644*x^2 + 86270*x - 13742) / 121) * hm
  let I : L := (17947*x^4 - 309160*x^3 + 389856*x^2 + 7336*x - 20436) / 11
  have hi : C R Z Y = I := by
    dsimp only [C, R, Z, Y, I]
    linear_combination ((49284*x^3 - 821400*x^2 + 615976*x + 222000) / 121) * hm
  apply mul_right_cancel₀ h'.nz
  rw [h'.inv, hi]
  dsimp only [delta, R, Z, Y, I]
  linear_combination ((19503054940035*x^7 - 689894723606568*x^6 + 7252279556905947*x^5
    - 20768363579083721*x^4 + 24190117018869330*x^3 - 12231710818338568*x^2
    + 2544598466263000*x - 184019617747177) / 1331) * hm

set_option maxHeartbeats 2400000 in
private lemma fibre_16_neg {x r c B j : L} (h : Source x r c B j)
    (hm : N x = 16 * D x^2) (hw : T x r * M x = (-121) * (x * D x^3)) :
    False := by
  unfold N D at hm
  let R : L := (-18*x^4 + 301*x^3 - 246*x^2 - 19*x + 27) / 11
  let Z : L := x^4 - 18*x^3 + 34*x^2 - x - 12
  let Y : L := (13*x^4 - 240*x^3 + 537*x^2 - 4*x - 212) / 11
  have h' : Source x R Z Y j := by
    refine identify h (w := -121) (by norm_num) hw ?_ ?_ ?_
    · dsimp only [T, M, D, R]
      linear_combination ((-36*x^7 + 134*x^6 - 118*x^5 + 136*x^4 - 370*x^3 + 458*x^2 - 246*x + 64) / 11) * hm
    · dsimp only [R, Z]
      linear_combination ((324*x^4 - 5130*x^3 - 262*x^2 + 2189*x + 1383) / 121) * hm
    · dsimp only [R, Z, Y]
      linear_combination ((-698*x^3 + 11164*x^2 - 1290*x - 3105) / 121) * hm
  apply h'.nz
  dsimp only [delta, R, Z, Y]
  linear_combination ((159648*x^7 - 5297187*x^6 + 47540195*x^5
    - 58082480*x^4 - 7344363*x^3 + 27183767*x^2
    - 1088708*x - 3219864) / 1331) * hm

private lemma classify {A : WeierstrassCurve L} [A.IsElliptic] {P : A.toAffine.Point}
    (ho : addOrderOf P = 11) (hX : X P = 5 ∨ X P = 16) :
    A.j = -32768 ∨ A.j = -121 ∨ A.j = -24729001 := by
  obtain ⟨B, h⟩ := source (A := A) (P := P) ho
  have hd := pow_ne_zero 2 h.h.den_ne
  have hw := mul_ne_zero h.h.x0 (pow_ne_zero 3 h.h.den_ne)
  rcases hX with hx|hx
  · have he : W P^2 = (11:L)^2 := by rw [quotient_eq ho, hx]; norm_num
    unfold X at hx
    have hm := (div_eq_iff hd).mp hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · unfold W at e
      exact .inl (fibre_5_pos h hm ((div_eq_iff hw).mp e))
    · unfold W at e
      exact .inr (.inl (fibre_5_neg h hm ((div_eq_iff hw).mp e)))
  · have he : W P^2 = (121:L)^2 := by rw [quotient_eq ho, hx]; norm_num
    unfold X at hx
    have hm := (div_eq_iff hd).mp hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · unfold W at e
      exact .inr (.inr (fibre_16_pos h hm ((div_eq_iff hw).mp e)))
    · unfold W at e
      exact (fibre_16_neg h hm ((div_eq_iff hw).mp e)).elim

/-- The three possible j-invariants of an elliptic curve with a stable line of order 11. -/
theorem j_values (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : Geom E)
    (ho : addOrderOf P = 11)
    (hs : ∀ σ : Gal, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom P = k • P) :
    E.j = -32768 ∨ E.j = -121 ∨ E.j = -24729001 := by
  have hx := rational_X (E := E) (P := P) ho hs
  have h := classify (A := E.map (algebraMap ℚ L)) (P := P) ho hx
  rw [WeierstrassCurve.map_j] at h
  rcases h with e|e|e
  · left
    apply (algebraMap ℚ L).injective
    simpa only [map_neg, map_ofNat] using e
  · right; left
    apply (algebraMap ℚ L).injective
    simpa only [map_neg, map_ofNat] using e
  · right; right
    apply (algebraMap ℚ L).injective
    simpa only [map_neg, map_ofNat] using e

theorem odd_integrality (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : Geom E)
    (ho : addOrderOf P = 11)
    (hs : ∀ σ : Gal, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom P = k • P) :
    ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ E.j.den := by
  intro p hp _
  have hd : E.j.den = 1 := by
    rcases j_values E P ho hs with e|e|e <;> rw [e] <;> decide
  rw [hd]
  exact hp.not_dvd_one

end X011
end

end X011
