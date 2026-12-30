import Mathlib

/-
This file includes material adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0. Added proofs for the rational specialization and the Euler product.
-/

-- HWDesk.lean
section
namespace HWEuler

noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k]

theorem degree_add_lt' {a b : k[X]} {d} (ha : a.degree < d) (hb : b.degree < d) : (a + b).degree < d :=
  (degree_add_le _ _).trans_lt (max_lt ha hb)

theorem degree_mul_lt {a b c d : k[X]} (h : a.degree ≤ c.degree) (h' : b.degree < d.degree) (hc : c ≠ 0) :
    (a * b).degree < (c * d).degree := by
  rw [degree_mul, degree_mul]
  exact (add_le_add h le_rfl).trans_lt (WithBot.add_lt_add_left (by simpa) h')

theorem degree_C_mul_le' (c : k) (a : k[X]) : (C c * a).degree ≤ a.degree := by
  rw [C_mul']; exact degree_smul_le _ _

theorem exists_factor {a b c u v : k[X]} (hu : u ≠ 0) (h : IsCoprime u v) (e : a * v ^ 2 - b * u * v + c * u ^ 2 = 0) :
    ∃ r s, a = u * r ∧ b = u * s + v * r ∧ c = v * s := by
  obtain ⟨r, rfl⟩ : u ∣ a := (h.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨b * v - c * u, by linear_combination e⟩
  have e' : (b - v * r) * v = u * c := mul_left_cancel₀ hu (by linear_combination -e)
  obtain ⟨s, hs⟩ := h.dvd_of_dvd_mul_right ⟨c, e'⟩
  exact ⟨r, s, rfl, by linear_combination hs, mul_left_cancel₀ hu (by linear_combination v * hs - e')⟩

variable {W : Affine k}

variable (W) in
theorem exists_point [IsAlgClosed k] [W.IsElliptic] (x : k) : ∃ y, W.Nonsingular x y := by
  have : (X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).degree = 2 := by
    generalize W.a₁ * x + W.a₃ = a, x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = b
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ (this.trans_ne (by decide))
  refine ⟨y, equation_iff_nonsingular.1 ((equation_iff ..).2 ?_)⟩
  simp at hy
  linear_combination hy

variable [DecidableEq k] {φ ψ : Module.End ℤ W.Point} {u v : k[X]} {a b c : ℤ}

structure IsRep (φ : Module.End ℤ W.Point) (u v : k[X]) : Prop where
  lt : v.degree < u.degree
  eval {x y} (h : W.Nonsingular x y) : ∃ t ≠ 0, u.eval x = t * (φ (.some x y h)).xRep 0 ∧ v.eval x = t * (φ (.some x y h)).xRep 1

def HasDeg (φ : Module.End ℤ W.Point) (d : ℤ) : Prop := ∃ u v, IsRep φ u v ∧ u.natDegree = d

theorem IsRep.ne_zero (h : IsRep φ u v) : u ≠ 0 := ne_zero_of_degree_gt h.lt

theorem HasDeg.nonneg (h : HasDeg φ a) : 0 ≤ a := by
  obtain ⟨u, v, -, rfl⟩ := h; positivity

theorem HasDeg.congr (h : HasDeg φ a) (e : φ = ψ) (e' : a = b) : HasDeg ψ b := e ▸ e' ▸ h

theorem hasDeg_zero : HasDeg (0 : Module.End ℤ W.Point) 0 := ⟨1, 0, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem hasDeg_one : HasDeg (1 : Module.End ℤ W.Point) 1 := ⟨X, 1, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem HasDeg.eq_zero (h : HasDeg φ 0) : φ = 0 := by
  obtain ⟨u, v, h, hu⟩ := h
  obtain rfl : v = 0 := by
    by_contra hv
    have := natDegree_lt_natDegree hv h.lt
    omega
  ext (_ | ⟨x, y, hx⟩)
  · exact map_zero φ
  obtain ⟨t, ht, -, e⟩ := h.eval hx
  rcases hP : φ (.some x y hx) with _ | _
  · rfl
  · simp [hP, ht.symm] at e

theorem HasDeg.mul (hφ : HasDeg φ a) (hψ : HasDeg ψ b) : HasDeg (φ * ψ) (a * b) := by
  obtain ⟨u, v, hφ, rfl⟩ := hφ
  obtain ⟨r, s, hψ, rfl⟩ := hψ
  set d := u.natDegree
  have hr := hψ.ne_zero
  have hu : u.coeff d ≠ 0 := leadingCoeff_ne_zero.2 hφ.ne_zero
  have hv : v.coeff d = 0 := coeff_natDegree_eq_zero_of_degree_lt hφ.lt
  let low (w : k[X]) := ∑ i ∈ .range d, C (w.coeff i) * (r ^ i * s ^ (d - i))
  have hlow (w) : (low w).degree < (r ^ d).degree := by
    refine Finset.sum_induction _ (degree · < _) (fun _ _ => degree_add_lt') (degree_zero.trans_lt
      (Ne.bot_lt (degree_ne_bot.2 (pow_ne_zero _ hr)))) fun i hi => (degree_C_mul_le' _ _).trans_lt ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [show d - i = j + 1 by omega, hj, pow_succ, pow_succ, ← mul_assoc]
    refine degree_mul_lt ?_ hψ.lt (pow_ne_zero _ hr)
    simp only [pow_add, degree_mul, degree_pow]
    exact add_le_add le_rfl (nsmul_le_nsmul_right hψ.lt.le _)
  let H (w : k[X]) := low w + C (w.coeff d) * r ^ d
  have hH : (H u).degree = (r ^ d).degree := by
    rw [degree_add_eq_right_of_degree_lt] <;> rw [degree_C_mul hu]
    exact hlow u
  refine ⟨H u, H v, ⟨?_, fun {x y} h => ?_⟩, by simp [natDegree_eq_of_degree_eq hH]⟩
  · rw [hH]; simpa only [H, hv, C_0, zero_mul, add_zero] using hlow v
  obtain ⟨t, ht, e₁, e₂⟩ := hψ.eval h
  rw [show (φ * ψ) (.some x y h) = φ (ψ (.some x y h)) from rfl]
  generalize ψ (.some x y h) = Q at e₁ e₂
  rcases Q with _ | ⟨x', y', h'⟩ <;> simp [← Point.zero_def] at e₁ e₂
  · have (w : k[X]) : (low w).eval x = 0 := by
      rw [eval_finsetSum]
      exact Finset.sum_eq_zero fun i hi => by simp [e₂, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]
    exact ⟨u.coeff d * t ^ d, by simp [H, this, hu, hv, ht, e₁, ← Point.zero_def]⟩
  have (w : k[X]) (hw : w.natDegree ≤ d) : (H w).eval x = t ^ d * w.eval x' := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.sum_range_succ, mul_add, Finset.mul_sum, eval_add, eval_finsetSum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (by simp [e₁]; ring)
    rw [← pow_mul_pow_sub t (Finset.mem_range.1 hi).le]
    simp [e₁, e₂]; ring
  obtain ⟨t', ht', f₁, f₂⟩ := hφ.eval h'
  exact ⟨t ^ d * t', by simp [ht, ht'], by rw [this u le_rfl, f₁, mul_assoc],
    by rw [this v (natDegree_le_natDegree hφ.lt.le), f₂, mul_assoc]⟩

theorem sum_and_difference (P Q : W.Point) {t t' s m w : k} (ht : t ≠ 0) (ht' : t' ≠ 0) (hs : s = t * P.xRep 0 * (t' * Q.xRep 0))
    (hm : m = t * P.xRep 0 * (t' * Q.xRep 1) + t' * Q.xRep 0 * (t * P.xRep 1)) (hw : w = t * P.xRep 1 * (t' * Q.xRep 1)) :
    ∃ c ≠ 0, s * s - (W.b₄ * (s * w) + W.b₆ * (m * w) + W.b₈ * (w * w)) = c * ((P + Q).xRep 0 * (P - Q).xRep 0) ∧
      2 * (s * m) + W.b₂ * (s * w) + W.b₄ * (m * w) + W.b₆ * (w * w) =
        c * ((P + Q).xRep 0 * (P - Q).xRep 1 + (P + Q).xRep 1 * (P - Q).xRep 0) ∧
      m * m - 4 * (s * w) = c * ((P + Q).xRep 1 * (P - Q).xRep 1) := by
  obtain ⟨c, hc, e⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x Q
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  have e₂ := congrFun e 2
  simp [addSubMap, Point.sym2x_eq] at e₀ e₁ e₂
  subst hs hm hw
  exact ⟨(t * t') ^ 2 * c, by simp [ht, ht', hc], by linear_combination -(t * t') ^ 2 * e₀,
    by linear_combination -(t * t') ^ 2 * e₁, by linear_combination -(t * t') ^ 2 * e₂⟩

omit [DecidableEq k] in
theorem xRep_ne (P : W.Point) : P.xRep 0 ≠ 0 ∨ P.xRep 1 ≠ 0 := by cases P <;> simp [← Point.zero_def]

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.eval_ne (h : IsRep φ u v) (x : k) : u.eval x ≠ 0 ∨ v.eval x ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_point W x
  obtain ⟨t, ht, e₁, e₂⟩ := h.eval hy
  simpa [e₁, e₂, ht] using xRep_ne _

theorem IsRep.isCoprime (h : IsRep φ u v) : IsCoprime u v :=
  (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k u v).2 h.eval_ne

theorem HasDeg.add (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ - ψ) c) : HasDeg (φ + ψ) (2 * a + 2 * b - c) := by
  obtain ⟨u₁, v₁, h₁, rfl⟩ := hφ
  obtain ⟨u₂, v₂, h₂, rfl⟩ := hψ
  obtain ⟨u, v, h, rfl⟩ := h
  let s := u₁ * u₂
  let m := u₁ * v₂ + u₂ * v₁
  let w := v₁ * v₂
  let A := s * s - (C W.b₄ * (s * w) + C W.b₆ * (m * w) + C W.b₈ * (w * w))
  let B := C 2 * (s * m) + C W.b₂ * (s * w) + C W.b₄ * (m * w) + C W.b₆ * (w * w)
  let D := m * m - C 4 * (s * w)
  have key {x y} (hx : W.Nonsingular x y) : let R := ((φ + ψ) (.some x y hx)).xRep
      ∃ c ≠ 0, A.eval x = c * (R 0 * u.eval x) ∧ B.eval x = c * (R 0 * v.eval x + R 1 * u.eval x) ∧ D.eval x = c * (R 1 * v.eval x) := by
    obtain ⟨t₁, ht₁, e₁, f₁⟩ := h₁.eval hx
    obtain ⟨t₂, ht₂, e₂, f₂⟩ := h₂.eval hx
    obtain ⟨t, ht, e, f⟩ := h.eval hx
    obtain ⟨c, hc, hA, hB, hD⟩ := sum_and_difference (φ (.some x y hx)) (ψ (.some x y hx)) (s := s.eval x) (m := m.eval x)
      (w := w.eval x) ht₁ ht₂ (by simp [s, e₁, e₂]) (by simp [m, e₁, e₂, f₁, f₂]) (by simp [w, f₁, f₂])
    refine ⟨c / t, div_ne_zero hc ht, ?_⟩
    simp only [A, B, D, eval_add, eval_sub, eval_mul, eval_C, hA, hB, hD, e, f,
      show ∀ P, (φ - ψ) P = φ P - ψ P from fun _ => rfl, show ∀ P, (φ + ψ) P = φ P + ψ P from fun _ => rfl]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨u', v', hA, hB, hD⟩ := exists_factor (a := A) (b := B) (c := D) h.ne_zero h.isCoprime <| Polynomial.funext fun x => by
    obtain ⟨y, hx⟩ := exists_point W x
    obtain ⟨c, -, hA, hB, hD⟩ := key hx
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_zero, hA, hB, hD]
    ring
  have hs : s ≠ 0 := mul_ne_zero h₁.ne_zero h₂.ne_zero
  have hm : m.degree < s.degree := degree_add_lt' (degree_mul_lt le_rfl h₂.lt h₁.ne_zero)
    (by simpa only [mul_comm u₂ u₁] using degree_mul_lt le_rfl h₁.lt h₂.ne_zero)
  have hw : w.degree < s.degree := degree_mul_lt h₁.lt.le h₂.lt h₁.ne_zero
  have l {c} {a b : k[X]} (ha : a.degree ≤ s.degree) (hb : b.degree < s.degree) : (C c * (a * b)).degree < (s * s).degree :=
    (degree_C_mul_le' _ _).trans_lt (degree_mul_lt ha hb hs)
  have dA : (u * u').degree = (s * s).degree :=
    hA ▸ degree_sub_eq_left_of_degree_lt (degree_add_lt' (degree_add_lt' (l le_rfl hw) (l hm.le hw)) (l hw.le hw))
  have dB : B.degree < (s * s).degree :=
    degree_add_lt' (degree_add_lt' (degree_add_lt' (l le_rfl hm) (l le_rfl hw)) (l hm.le hw)) (l hw.le hw)
  have hu' : u' ≠ 0 := fun e => mul_ne_zero hs hs (degree_eq_bot.1 (by rw [← dA, e, mul_zero, degree_zero]))
  refine ⟨u', v', ⟨?_, fun {x y} hx => ?_⟩, ?_⟩
  · have : (u * v').degree < (u * u').degree := by
      rw [show u * v' = B + u' * -v by linear_combination -hB]
      exact degree_add_lt' (dA ▸ dB) (mul_comm u' u ▸ degree_mul_lt le_rfl (by simpa using h.lt) hu')
    rw [degree_mul, degree_mul] at this
    exact lt_of_add_lt_add_left this
  · obtain ⟨c, hc, eA, eB, eD⟩ := key hx
    rw [hA] at eA
    rw [hB] at eB
    rw [hD] at eD
    simp only [eval_add, eval_mul] at eA eB eD
    have := h.eval_ne x
    clear * - hc eA eB eD this
    exact ⟨c, hc, by grind, by grind⟩
  · have := natDegree_eq_of_degree_eq dA
    rw [natDegree_mul h.ne_zero hu', natDegree_mul hs hs, natDegree_mul h₁.ne_zero h₂.ne_zero] at this
    omega

theorem HasDeg.line (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (n : ℤ) :
    HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) := by
  suffices HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) ∧ HasDeg (φ + (n + 1) • ψ) (a + (n + 1) * c + (n + 1) ^ 2 * b) from this.1
  induction n with
  | zero => simpa using ⟨hφ, h⟩
  | succ n ih => exact ⟨ih.2, (ih.2.add hψ (ih.1.congr (by module) rfl)).congr (by module) (by ring)⟩
  | pred n ih =>
    have : HasDeg (-ψ) b := by
      obtain ⟨u, v, h, e⟩ := hψ
      exact ⟨u, v, ⟨h.lt, fun hx => by simpa only [show ∀ P, (-ψ) P = -ψ P from fun _ => rfl, Point.xRep_neg] using h.eval hx⟩, e⟩
    exact ⟨(ih.1.add this (ih.2.congr (by module) rfl)).congr (by module) (by ring), ih.1.congr (by module) (by ring)⟩

theorem HasDeg.plane (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (m n : ℤ) :
    HasDeg (m • φ + n • ψ) (m ^ 2 * a + m * n * c + n ^ 2 * b) := by
  have h₁ : HasDeg (m • φ) (m ^ 2 * a) := (hasDeg_zero.line (c := 0) hφ (by simpa) m).congr (zero_add _) (by ring)
  have h₂ := hψ.line (c := c) hφ (h.congr (add_comm _ _) (by ring)) m
  exact (h₁.line (c := m * c) hψ (h₂.congr (add_comm _ _) (by ring)) n).congr rfl (by ring)

theorem hasDeg_int (n : ℤ) : HasDeg (n : Module.End ℤ W.Point) (n ^ 2) := by
  simpa using hasDeg_zero.line (c := 0) (hasDeg_one (W := W)) (by simpa using hasDeg_one) n

theorem HasDeg.affine (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (m n : ℤ) :
    HasDeg (m • φ - n • 1) (m ^ 2 * b - m * n * a + n ^ 2) :=
  (hφ.plane (c := -a) (hasDeg_int (-1)) (h.congr (by simp [sub_eq_add_neg]) (by ring)) m n).congr (by simp [sub_eq_add_neg]) (by ring)

theorem HasDeg.sq_le (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) : a ^ 2 ≤ 4 * b := by
  linarith [(hφ.affine h 2 a).nonneg]
end GaussianFoundations.Motives.Example
end

noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine Filter

variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k} {φ : Module.End ℤ W.Point} {u v : k[X]} {x y c z : k}

theorem IsRep.root_iff (h : IsRep φ u v) (hx : W.Nonsingular x y) (hc : W.Nonsingular c z) :
    (u - C c * v).IsRoot x ↔ φ (.some x y hx) = .some c z hc ∨ φ (.some x y hx) = -.some c z hc := by
  obtain ⟨t, ht, e, f⟩ := h.eval hx
  rw [← Point.xRep_eq_xRep_iff, IsRoot, eval_sub, eval_C_mul, e, f]
  cases φ (.some x y hx) <;> simp [← Point.zero_def, ht, sub_eq_zero, mul_comm c]

theorem IsRep.degree_sub (h : IsRep φ u v) (c : k) : (u - C c * v).degree = u.degree :=
  degree_sub_eq_left_of_degree_lt ((degree_C_mul_le' _ _).trans_lt h.lt)

theorem IsRep.sub_ne_zero (h : IsRep φ u v) (c : k) : u - C c * v ≠ 0 := ne_zero_of_degree_gt (h.degree_sub c ▸ h.lt)

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.exists_preimage (h : IsRep φ u v) (hc : W.Nonsingular c z) (hx : (u - C c * v).IsRoot x) :
    ∃ P, φ P = .some c z hc ∧ P.xRep 0 = x := by
  obtain ⟨y, hy⟩ := exists_point W x
  rcases (h.root_iff hy hc).1 hx with e | e
  · exact ⟨_, e, by simp⟩
  · exact ⟨-.some x y hy, by rw [map_neg, e, neg_neg], by simp⟩

theorem IsRep.surjective (h : IsRep φ u v) (hu : 0 < u.natDegree) : Function.Surjective φ := by
  rintro (_ | ⟨c, z, hc⟩)
  · exact ⟨0, map_zero φ⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ ((h.degree_sub c).trans_ne (natDegree_pos_iff_degree_pos.1 hu).ne')
  exact (h.exists_preimage hc hx).imp fun _ => And.left
end GaussianFoundations.Motives.Example
end

noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k] [DecidableEq k]

variable {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F] [Algebra R k] [Algebra F k]
  [IsScalarTower R F k]

variable (k) in
def frob : Module.End ℤ (W⁄k).Point := (Point.map (W' := W) (FiniteField.frobeniusAlgHom F k)).toIntLinearMap

theorem frob_some {x y : k} (h) : ∃ h', frob k W F (.some x y h) = .some (x ^ Fintype.card F) (y ^ Fintype.card F) h' := ⟨_, rfl⟩

theorem hasDeg_frob : HasDeg (frob k W F) (Fintype.card F) := by
  refine ⟨X ^ Fintype.card F, 1, ⟨by simp [Fintype.card_pos], fun h => ⟨1, ?_⟩⟩, by simp⟩
  obtain ⟨h', e⟩ := frob_some W F h
  simp [e]

omit [DecidableEq k] in
theorem mem_range_of_pow_card {x : k} (h : x ^ Fintype.card F = x) : x ∈ Set.range (algebraMap F k) := by
  have : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
    rfl
  exact this.mem_range_of_isRoot (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card) (by simp [h])

theorem card_fixed : Nat.card {P | (frob k W F - 1) P = 0} = Nat.card (W⁄F).Point := by
  classical
  rw [← Nat.card_range_of_injective (Point.map_injective (W' := W) (Algebra.ofId F k))]
  congr 2
  ext P
  refine sub_eq_zero.trans ⟨fun e => ?_, fun ⟨Q, e⟩ => e ▸ Point.map_baseChange _ Q⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  obtain ⟨x, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).1
  obtain ⟨y, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).2
  exact ⟨.some x y ((W.baseChange_nonsingular (Algebra.ofId F k).injective x y).1 h), rfl⟩
end GaussianFoundations.Motives.Example
end

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Filter Matrix PadicInt Motives.Example

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] {W : Affine k} [W.IsElliptic] {φ : Module.End ℤ W.Point} {u v : k[X]}

theorem encard_ker (h : IsRep φ u v) (hu : 0 < u.natDegree) :
    ∀ᶠ c in cofinite, {P | φ P = 0}.encard = (u - C c * v).roots.toFinset.card := by
  have hg : W.Ψ₂Sq ≠ 0 := fun e => W.isUnit_Δ.ne_zero <| by
    have h₀ : W.b₆ = 0 := by simpa [Ψ₂Sq] using congrArg (fun P : k[X] => P.coeff 0) e
    have h₂ : W.b₂ = 0 := by simpa [Ψ₂Sq, -map_mul] using congrArg (fun P : k[X] => P.coeff 2) e
    have h₃ : (4 : k) = 0 := by simpa using congrArg (fun P : k[X] => P.coeff 3) e
    rw [Δ, h₀, h₂]
    linear_combination -2 * W.b₄ ^ 3 * h₃
  filter_upwards [(finite_setOfPred_isRoot hg).eventually_cofinite_notMem] with c hg
  obtain ⟨z, hc⟩ := exists_point W c
  have hQ : Point.some c z hc ≠ -.some c z hc := fun e =>
    hg (by simpa [Ψ₂Sq] using (den_duplication_eq_zero_iff hc.1).2 (Point.some.inj e).2)
  obtain ⟨R, hR⟩ := h.surjective hu (.some c z hc)
  have h0 : φ .zero ≠ .some c z hc := by rw [← Point.zero_def, map_zero]; exact (Point.some_ne_zero _).symm
  have : Set.BijOn (fun P : W.Point => P.xRep 0) {P | φ P = .some c z hc} (u - C c * v).roots.toFinset := by
    refine ⟨?_, ?_, fun x hx => h.exists_preimage hc (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))⟩
    · rintro (_ | ⟨x, y, hx⟩) e
      · exact (h0 e).elim
      · exact Multiset.mem_toFinset.2 ((mem_roots (h.sub_ne_zero c)).2 (by simpa using (h.root_iff hx hc).2 (.inl e)))
    · rintro (_ | ⟨x, y, hx⟩) e (_ | ⟨x', y', hx'⟩) e' f <;> try first | exact (h0 e).elim | exact (h0 e').elim
      refine (Point.X_eq_iff.1 (by simpa using f)).resolve_right fun f => hQ ?_
      exact e.symm.trans (by rw [f, map_neg, e'])
  rw [← Set.encard_coe_eq_coe_finsetCard, ← this.image_eq, this.injOn.encard_image]
  exact Set.encard_congr ((Equiv.addRight R).subtypeEquiv fun P => by simp [hR])
theorem card_ker (h : IsRep φ u v) (hs : (u.natDegree : k) ≠ v.natDegree) :
    Nat.card {P | φ P = 0} = u.natDegree := by
  have hu : 0 < u.natDegree := by
    have := natDegree_le_natDegree h.lt.le
    have := ne_of_apply_ne _ hs
    omega
  have hw : wronskian u v ≠ 0 := fun e => by
    have (w : k[X]) (hw : derivative w = 0) : (w.natDegree : k) = 0 := by
      rcases hn : w.natDegree with _ | n
      · simp
      have h0 : w.coeff (n + 1) ≠ 0 := hn ▸ leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
      simpa [hw, h0] using (coeff_derivative w n).symm
    obtain ⟨e, f⟩ := h.isCoprime.wronskian_eq_zero_iff.1 e
    exact hs (by rw [this u e, this v f])
  obtain ⟨c, hc, hn⟩ := ((encard_ker h hu).and
    ((finite_setOfPred_isRoot hw).image fun x => u.eval x / v.eval x).eventually_cofinite_notMem).exists
  rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_eq_of_degree_eq (h.degree_sub c)]
  refine nodup_roots ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_)
  by_contra! e
  simp [sub_eq_zero] at e
  have hv : v.eval x ≠ 0 := by have := h.eval_ne x; grind
  exact hn ⟨x, by simp [wronskian, e]; ring, by simp [e, hv]⟩
end GaussianFoundations.SlidingFunctions.Elliptic
end

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Motives.Example

variable {k : Type*} [Field k]

theorem exists_powerSum (W : Affine k) (n : ℕ) :
    ∃ s : k[X], 2 * s.natDegree ≤ 3 * n ∧ ∀ {x y}, W.Equation x y → s.eval x = y ^ n + W.negY x y ^ n := by
  obtain ⟨h, dh, eh⟩ : ∃ h : k[X], h.natDegree ≤ 1 ∧ ∀ x, h.eval x = -W.a₁ * x - W.a₃ := ⟨C (-W.a₁) * X - C W.a₃, by compute_degree, by simp⟩
  obtain ⟨g, dg, eg⟩ : ∃ g : k[X], g.natDegree ≤ 3 ∧ ∀ x, g.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    ⟨X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆, by compute_degree, by simp⟩
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨C 2, by simp, fun _ => by norm_num⟩
  | one => exact ⟨h, by omega, fun _ => by rw [eh, negY]; ring⟩
  | more n hs ht =>
    obtain ⟨s, ds, es⟩ := hs
    obtain ⟨t, dt, et⟩ := ht
    refine ⟨h * t + g * s, ?_, fun {x y} e => ?_⟩
    · have := natDegree_add_le_of_le (natDegree_mul_le (p := h) (q := t)) (natDegree_mul_le (p := g) (q := s))
      omega
    have : -W.a₁ * x - W.a₃ = y + W.negY x y := by rw [negY]; ring
    rw [eval_add, eval_mul, eval_mul, es e, et e, eh, eg, this, ← (equation_iff ..).1 e,
      show y ^ 2 + W.a₁ * x * y + W.a₃ * y = -(y * W.negY x y) by rw [negY]; ring]
    ring

section Law
variable {W : Affine k} {x₁ y₁ x₂ y₂ A B G u v : k} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
  (hA : A = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈)
  (hB : B = 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆)
  (hG : G = (x₁ + x₂ + 2 * W.a₂) * (x₁ * x₂) + W.a₄ * (x₁ + x₂) + 2 * W.a₆ + (y₁ * y₂ + W.negY x₁ y₁ * W.negY x₂ y₂))
include h₁ h₂ hA hB hG

theorem sub_det : G * (B - G) = A * (x₁ - x₂) ^ 2 := by
  have e₁ := (equation_iff ..).1 h₁.1
  have e₂ := (equation_iff ..).1 h₂.1
  subst hA hB hG
  simp only [negY, b₂, b₄, b₆, b₈]
  linear_combination -(2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 * e₁ -
    ((W.a₁ * x₁ + W.a₃) ^ 2 + 4 * (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) * e₂

theorem sub_law [DecidableEq k] (h : u ≠ 0 ∨ v ≠ 0) (e₁ : u * (x₁ - x₂) ^ 2 = v * G) (e₂ : u * (B - G) = v * A) :
    ∃ t ≠ 0, u = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 ∧ v = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 := by
  suffices u * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 = v * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 by
    generalize Point.some _ _ h₁ - .some _ _ h₂ = P at this
    clear * - this h
    cases P <;> simp [← Point.zero_def] at this ⊢ <;> grind
  have g₁ := (equation_iff ..).1 h₁.1
  obtain rfl | hx := eq_or_ne x₁ x₂
  · obtain rfl | hy := eq_or_ne y₁ y₂
    · rw [sub_self]
      suffices v = 0 by simp [this]
      obtain rfl : G = B := by rw [hG, hB, negY, b₂, b₄, b₆]; linear_combination 2 * g₁
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero h₁ with g | g <;> apply mul_left_cancel₀ g
      · linear_combination -v * hB - e₁
      · linear_combination -v * hA - e₂
    obtain rfl := (Y_eq_of_X_eq h₂.1 h₁.1 rfl).resolve_left hy.symm
    rw [← Point.neg_some h₁, sub_neg_eq_add, Point.xRep_add_self_of_Y_ne h₁ hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_assoc', eq_div_iff ((den_duplication_eq_zero_iff h₁.1).not.2 hy)]
    obtain rfl : G = 0 := by simp only [hG, negY]; linear_combination -2 * g₁
    linear_combination e₂ - u * hB + v * hA
  rw [Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 hx))]
  simp only [hG, negY] at e₁
  linear_combination e₁ - v * g₁ - v * (equation_iff ..).1 h₂.1

end Law

theorem degree_frob_sub [DecidableEq k] [IsAlgClosed k] {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F]
    [Algebra R k] [Algebra F k] [IsScalarTower R F k] [(W⁄k).IsElliptic] : HasDeg (frob k W F - 1) (Nat.card (W⁄F).Point) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let E := W⁄k
  obtain ⟨s, ds, es⟩ := exists_powerSum E (q + 1)
  let Q : k[X] := X ^ q
  let A := (Q * X) ^ 2 - C E.b₄ * (Q * X) - C E.b₆ * (Q + X) - C E.b₈
  let B := C 2 * (Q + X) * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆
  let G := (Q + X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s
  have hG {x y} (h : E.Nonsingular x y) : G.eval x =
      (x ^ q + x + 2 * E.a₂) * (x ^ q * x) + E.a₄ * (x ^ q + x) + 2 * E.a₆ + (y ^ q * y + E.negY (x ^ q) (y ^ q) * E.negY x y) := by
    have : E.negY (x ^ q) (y ^ q) = E.negY x y ^ q := W.baseChange_negY (FiniteField.frobeniusAlgHom F k) x y
    simp only [G, Q, eval_add, eval_mul, eval_C, eval_pow, eval_X, es h.1, this, pow_succ]
  have dN : G.natDegree = 2 * q + 1 := by
    have dB : ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆)).natDegree ≤ 2 * q := by
      unfold Q
      compute_degree
      omega
    have dC := natDegree_X_pow (R := k) (2 * q + 1)
    rw [show G = X ^ (2 * q + 1) + ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s) by
      unfold G Q; ring, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega)), dC]
  have dD : ((Q - X) ^ 2).natDegree = 2 * q := by rw [natDegree_pow, Polynomial.natDegree_X_pow_sub_X hq]
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd G ((Q - X) ^ 2)
  generalize gcd G ((Q - X) ^ 2) = w at hu hv
  rw [hu] at dN
  rw [hv] at dD
  obtain ⟨w0, u0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * u) (by omega))
  obtain ⟨-, v0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * v) (by omega))
  have hd : u.natDegree = v.natDegree + 1 := by rw [natDegree_mul w0 ‹_›] at dN dD; omega
  have hw : u * (B - G) = v * A := by
    suffices G * (B - G) = A * (Q - X) ^ 2 from mul_left_cancel₀ w0 (by linear_combination this + A * hv - (B - G) * hu)
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, h⟩ := exists_point E x
    obtain ⟨h', -⟩ := frob_some W F h
    simpa [Q] using sub_det (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
  have H : IsRep (frob k W F - 1) u v := by
    refine ⟨degree_lt_degree (by omega), fun {x y} h => ?_⟩
    obtain ⟨h', -⟩ := frob_some W F h
    have : u * (Q - X) ^ 2 = v * G := by rw [hu, hv]; ring
    exact sub_law (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
      (aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 huv) x) (by simpa [Q] using congrArg (eval x) this)
      (by simpa using congrArg (eval x) hw)
  exact ⟨u, v, H, by rw [← card_ker H (by simp [hd]), card_fixed]⟩

theorem hasse {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card F + 1 - Nat.card W.toAffine.Point : ℤ) ^ 2 ≤ 4 * Nat.card F := by
  classical
  have := Fintype.ofFinite F
  let k := AlgebraicClosure F
  have : (W.toAffine⁄k).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  refine ((hasDeg_frob (k := k) W.toAffine F).congr rfl (by simp)).sq_le ((degree_frob_sub W.toAffine F).congr rfl ?_)
  change (Nat.card W.toAffine.Point : ℤ) = _
  ring

end GaussianFoundations.SlidingFunctions.Elliptic
end

noncomputable section
namespace GaussianFoundations.Motives.Series
open Polynomial Filter ArithmeticFunction Finset

def Hasse (p : ℕ) (P : ℤ[X]) : Prop := ∃ a b : ℂ, ‖a‖ ≤ √p ∧ ‖b‖ ≤ √p ∧ P.map (Int.castRingHom ℂ) = (1 - C a * X) * (1 - C b * X)

theorem Hasse.coeff_zero {p P} (h : Hasse p P) : P.coeff 0 = 1 := by
  obtain ⟨a, b, -, -, e⟩ := h
  simpa using congrArg (fun P : ℂ[X] => P.coeff 0) e

theorem geom (a : ℂ) : (PowerSeries.mk fun n => a ^ n) * (1 - PowerSeries.C a * .X) = 1 := by
  simpa [PowerSeries.rescale_mk, PowerSeries.rescale_X] using congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)

theorem Hasse.series {p P} (h : Hasse p P) : (∀ k, ‖((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ)‖ ≤ (k + 1) * √p ^ k) ∧
    ∀ x : ℂ, √p * ‖x‖ < 1 → aeval x P ≠ 0 ∧ ∑' k, ((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ) * x ^ k = (aeval x P)⁻¹ := by
  have z := h.coeff_zero
  obtain ⟨a, b, ha, hb, e⟩ := h
  have i := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 (by simpa using z))
  have m : PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ) = (1 - .C a * .X) * (1 - .C b * .X) := by
    trans ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ)
    · ext; simp
    · rw [e]; simp
  rw [map_mul, map_one, m] at i
  have j : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) = (.mk fun n => a ^ n) * .mk fun n => b ^ n :=
    (left_inv_eq_right_inv (by rw [mul_mul_mul_comm, geom, geom, one_mul]) i).symm
  have c (k) : ((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ) = ∑ q ∈ antidiagonal k, a ^ q.1 * b ^ q.2 := by
    simpa [PowerSeries.coeff_mul] using congrArg (PowerSeries.coeff k) j
  simp only [c]
  refine ⟨fun k => (norm_sum_le_of_le _ (n := fun _ => √p ^ k) fun q hq => ?_).trans (by simp), fun x hx => ?_⟩
  · rw [← mem_antidiagonal.1 hq, pow_add, norm_mul, norm_pow, norm_pow]; gcongr
  have la : ‖a * x‖ < 1 := by rw [norm_mul]; grw [ha]; exact hx
  have lb : ‖b * x‖ < 1 := by rw [norm_mul]; grw [hb]; exact hx
  have v : aeval x P = (1 - a * x) * (1 - b * x) := by
    rw [← eval_map_algebraMap, algebraMap_int_eq, e]; simp
  refine ⟨v ▸ mul_ne_zero (isUnit_one_sub_of_norm_lt_one la).ne_zero (isUnit_one_sub_of_norm_lt_one lb).ne_zero, ?_⟩
  rw [v, mul_inv, ← tsum_geometric_of_norm_lt_one la, ← tsum_geometric_of_norm_lt_one lb,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_geometric_of_norm_lt_one la) (summable_norm_geometric_of_norm_lt_one lb)]
  refine tsum_congr fun k => (sum_mul ..).trans (sum_congr rfl fun q hq => ?_)
  rw [← mem_antidiagonal.1 hq]; ring
end GaussianFoundations.Motives.Series
end

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial Filter Topology ArithmeticFunction Finset
open Motives.Series (Hasse)

variable {ι : Type*} {s : ℂ}

theorem hasSum_local {q : ℕ} (hq : 1 < q) {f : PowerSeries ℤ} {a} (h : HasSum (fun k => (f.coeff k : ℤ) * ((q : ℂ) ^ (-s)) ^ k) a) :
    LSeriesHasSum ((↑) ∘ ofPowerSeries q f) s a := by
  have t (n) := LSeries.term_def₀ (f := (↑) ∘ ofPowerSeries q f) (by simp) s n
  refine ((Nat.pow_right_injective hq).hasSum_iff fun n h => ?_).1 (h.congr_fun fun k => ?_)
  · simp [t, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h]
  · simp only [Function.comp, t, ofPowerSeries_apply_pow hq]
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem hasSum_prod {f : ι → ArithmeticFunction ℤ} {a : ι → ℂ} (h : ∀ i, LSeriesHasSum ((↑) ∘ f i) s (a i)) (t : Finset ι) :
    LSeriesHasSum ((↑) ∘ ⇑(∏ i ∈ t, f i)) s (∏ i ∈ t, a i) := by
  induction t using Finset.cons_induction with
  | empty => simpa [LSeriesHasSum] using hasSum_single (f := LSeries.term ((↑) ∘ (1 : ArithmeticFunction ℤ)) s) 1 (by simp +contextual [LSeries.term])
  | cons i t _ ih =>
    have := LSeriesHasSum_mul (f := (f i : ArithmeticFunction ℂ)) (g := ((∏ i ∈ t, f i : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (h i) ih
    rw [← intCoe_mul] at this
    rwa [prod_cons, prod_cons]

theorem hasProd_euler {q : ι → ℕ} [Northcott q] (hq : ∀ i, 1 < q i) {f : ι → PowerSeries ℤ} (one : ∀ i, (f i).constantCoeff = 1) {b : ι → ℝ} {B}
    (hb : ∀ i, HasSum (fun k => ‖((f i).coeff k : ℤ) * ((q i : ℂ) ^ (-s)) ^ k‖) (b i)) (hB : ∀ t, ∏ i ∈ t, b i ≤ B) :
    ∃ a, LSeriesHasSum ((↑) ∘ eulerProduct fun i => ofPowerSeries (q i) (f i)) s a ∧
      HasProd (fun i => ∑' k, ((f i).coeff k : ℤ) * ((q i : ℂ) ^ (-s)) ^ k) a := by
  classical
  let g (i) := PowerSeries.mk fun k => |(f i).coeff k|
  have one' (i) : (g i).constantCoeff = 1 := by simp [g, one]
  have abs (i n) : ofPowerSeries (q i) (g i) n = |ofPowerSeries (q i) (f i) n| := by
    simp only [ofPowerSeries_apply (hq i), Function.extend]; split_ifs <;> simp [g]
  have limF := tendsTo_eulerProduct_ofPowerSeries q f one
  have limG := tendsTo_eulerProduct_ofPowerSeries q g one'
  have sumF := hasSum_prod fun i => hasSum_local (hq i) (hb i).summable.of_norm.hasSum
  have sumG := hasSum_prod fun i => hasSum_local (s := s.re) (f := g i) (hq i) <| (Complex.hasSum_ofReal.2 (hb i)).congr_fun fun k => by
    simp [g, Complex.norm_natCast_cpow_of_pos (hq i).le, Complex.ofReal_cpow, ← Int.cast_abs]
  generalize eulerProduct (fun i => ofPowerSeries (q i) (f i)) = F, eulerProduct (fun i => ofPowerSeries (q i) (g i)) = G at *
  have le (t n) : |(∏ i ∈ t, ofPowerSeries (q i) (f i)) n| ≤ G n := by
    obtain ⟨u, e, l⟩ := ((limG n).and (eventually_ge_atTop t)).exists
    rw [← e, ← inter_eq_right.2 l, ← prod_ite_mem]
    refine prod_hom_rel (r := fun a b : ArithmeticFunction ℤ => ∀ n, |a n| ≤ b n) (fun n => by by_cases h : n = 1 <;> simp [h]) (fun i a c h n => ?_) n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => (abs_mul ..).trans_le (mul_le_mul ?_ (h _) (abs_nonneg _) (by simp [abs])))
    rw [abs]; split_ifs; · rfl
    rw [ArithmeticFunction.one_apply]; split_ifs with e <;> simp [e, one]
  have dom (t n) : ‖LSeries.term ((↑) ∘ ⇑(∏ i ∈ t, ofPowerSeries (q i) (f i))) s n‖ ≤ ‖LSeries.term ((↑) ∘ G) s n‖ :=
    LSeries.norm_term_le s (by simpa [← Int.cast_abs] using (le t n).trans (le_abs_self _))
  have sum : Summable fun n => ‖LSeries.term ((↑) ∘ G) s n‖ := summable_of_sum_le (c := B) (fun _ => norm_nonneg _) fun T => by
    obtain ⟨t, e⟩ := (T.eventually_all.2 fun n _ => limG n).exists
    have pos : ∀ n, 0 ≤ (∏ i ∈ t, ofPowerSeries (q i) (g i)) n := prod_induction _ (fun a : ArithmeticFunction ℤ => ∀ n, 0 ≤ a n)
      (fun _ _ a b _ => by rw [ArithmeticFunction.mul_apply]; exact sum_nonneg fun _ _ => mul_nonneg (a _) (b _))
      (fun n => by by_cases h : n = 1 <;> simp [h]) (by simp [abs])
    have := Complex.hasSum_re (sumG t)
    generalize ∏ i ∈ t, ofPowerSeries (q i) (g i) = A at e pos this
    rw [← Complex.ofReal_prod] at this
    refine le_trans (.trans (sum_le_sum fun n m => by simp [LSeries.term, e n m])
      (sum_le_hasSum T (fun n _ => norm_nonneg (LSeries.term ((↑) ∘ A) s n)) (this.congr_fun fun n => ?_))) (hB t)
    rw [LSeries.norm_term_eq, LSeries.term]; split_ifs; · rfl
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow n.cast_nonneg, Complex.div_ofReal_re]
    simp [← Int.cast_abs, abs_of_nonneg (pos n)]
  refine ⟨_, (sum.of_norm_bounded fun n => ?_).hasSum, (tendsto_tsum_of_dominated_convergence sum (fun n => ?_) (.of_forall dom)).congr
    fun t => HasSum.tsum_eq (sumF t)⟩
  · obtain ⟨t, e⟩ := (limF n).exists
    simpa only [LSeries.term, Function.comp, e] using dom t n
  · exact tendsto_const_nhds.congr' ((limF n).mono fun t e => by simp only [LSeries.term, Function.comp, e])

theorem small {q : ℕ} (hq : 1 < q) (h : 1 / 2 < s.re) : √q * ‖(q : ℂ) ^ (-s)‖ = ((q : ℝ) ^ (s.re - 1 / 2))⁻¹ ∧ √q * ‖(q : ℂ) ^ (-s)‖ < 1 := by
  have one : (1 : ℝ) < q := mod_cast hq
  rw [Complex.norm_natCast_cpow_of_pos hq.le, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith), ← Real.rpow_neg q.cast_nonneg, Complex.neg_re]
  exact ⟨by ring_nf, Real.rpow_lt_one_of_one_lt_of_neg one (by linarith)⟩

theorem hasProd_of_hasse {q : ι → ℕ} [Northcott q] (hq : ∀ i, 1 < q i) {P : ι → ℤ[X]} (h : ∀ i, Hasse (q i) (P i)) (hs : 1 / 2 < s.re)
    (sum : Summable fun i => ((q i : ℝ) ^ (s.re - 1 / 2))⁻¹) :
    ∃ a, LSeriesHasSum ((↑) ∘ eulerProduct fun i => ofPowerSeries (q i) (PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1)) s a ∧
      HasProd (fun i => (aeval ((q i : ℂ) ^ (-s)) (P i))⁻¹) a := by
  let x (i) := √(q i) * ‖(q i : ℂ) ^ (-s)‖
  have x0 (i) : 0 ≤ x i := by positivity
  have x1 (i) : x i < 1 := (small (hq i) hs).2
  have geom (i) := hasSum_choose_mul_geometric_of_norm_lt_one 1 ((Real.norm_of_nonneg (x0 i)).trans_lt (x1 i))
  have le (i k) : ‖((PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1).coeff k : ℤ) * ((q i : ℂ) ^ (-s)) ^ k‖ ≤ (k + 1).choose 1 * x i ^ k := by
    grw [norm_mul, (h i).series.1 k]
    simp [x, mul_pow, mul_assoc]
  have loc (i) := ((geom i).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (le i)).hasSum
  have log := (Real.summable_log_one_add_of_summable (f := fun i => -x i) (sum.congr fun i => (small (hq i) hs).1.symm).neg).mul_left (-2)
  obtain ⟨a, S, T⟩ := hasProd_euler (B := Real.exp (∑' i, -2 * Real.log (1 + -x i))) hq (by simp) loc fun t => by
    grw [← log.sum_le_tsum t fun i _ => by linarith [Real.log_nonpos (x := 1 + -x i) (by linarith [x1 i]) (by linarith [x0 i])], Real.exp_sum]
    gcongr with i
    refine (hasSum_le (le i) (loc i) (geom i)).trans_eq ?_
    rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith [x1 i])]
    simp [sub_eq_add_neg]
  exact ⟨a, S, T.congr_fun fun i => ((h i).series.2 _ (x1 i)).2.symm⟩

end GaussianFoundations.SlidingFunctions.Elliptic
end

section
open NumberField Complex Filter Topology
variable {K : Type*} [Field K] [NumberField K]

variable (K) in
theorem summable_ideals {σ : ℝ} (h : 1 < σ) : Summable fun 𝔞 : Ideal (𝓞 K) => ((𝔞.absNorm : ℝ) ^ σ)⁻¹ := by
  obtain ⟨a, ne, le⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and
    (nhdsWithin_le_nhds (eventually_le_nhds h))).exists
  have := (LSeriesSummable.of_re_le_re (s := a) (s' := σ) le
    (not_not.1 (mt (LSeries.eq_zero_of_not_LSeriesSummable _ _) (right_ne_zero_of_mul ne)))).norm
  have _ (n) : Finite {𝔞 : Ideal (𝓞 K) // 𝔞.absNorm = n} := Ring.HasFiniteQuotients.finite_absNorm_eq n
  refine (Equiv.sigmaFiberEquiv fun 𝔞 : Ideal (𝓞 K) => 𝔞.absNorm).summable_iff.1 ((summable_sigma_of_nonneg fun _ => ?_).2
    ⟨fun n => .of_finite, this.congr fun n => ?_⟩)
  · dsimp; positivity
  rw [tsum_congr (g := fun _ => ((n : ℝ) ^ σ)⁻¹) fun a => by simp [a.2], LSeries.norm_term_eq]
  split_ifs with z
  · simp [z, (zero_lt_one.trans h).ne']
  · simp [div_eq_mul_inv]
end

noncomputable section
namespace GaussianFoundations.EllipticCurves
open NumberField IsDedekindDomain WeierstrassCurve Polynomial Filter Topology Real MeasureTheory ComplexConjugate
open Complex (I)

section
variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) (𝔭 : HeightOneSpectrum (𝓞 K))

abbrev minimalAt := (E⁄(𝔭.adicCompletion K)).minimal (𝔭.adicCompletionIntegers K)

def IsGood : Prop := (minimalAt E 𝔭).HasGoodReduction (𝔭.adicCompletionIntegers K)

def trace : ℤ := 𝔭.asIdeal.absNorm + 1 - Nat.card ((minimalAt E 𝔭).reduction (𝔭.adicCompletionIntegers K)).toAffine.Point

def angle : ℝ := arccos (trace E 𝔭 / (2 * √𝔭.asIdeal.absNorm))

def IsModel (W : WeierstrassCurve (𝓞 K)) : Prop := W.Δ ∉ 𝔭.asIdeal ∧ ∃ c : VariableChange K, W⁄K = c • E
abbrev factor : ℤ[X] := (E⁄(𝔭.adicCompletion K)).localPolynomial (𝔭.adicCompletionIntegers K)
end
end GaussianFoundations.EllipticCurves
end

noncomputable section
namespace GaussianFoundations.Motives.Series
open WeierstrassCurve Polynomial IsLocalRing

def count {k : Type*} [CommRing k] (W : WeierstrassCurve k) : ℕ := Nat.card {q : k × k // W.toAffine.Equation q.1 q.2}

section
variable {k k' : Type*} [Field k] [Field k'] (W : WeierstrassCurve k)

theorem card_point [Finite k] (h : W.Δ ≠ 0) : Nat.card W.toAffine.Point = count W + 1 := by
  have : W.IsElliptic := ⟨h.isUnit⟩
  rw [Nat.card_congr W.toAffine.pointEquiv]; exact Finite.card_option

theorem count_map (e : k ≃+* k') : count (W.map e.toRingHom) = count W :=
  (Nat.card_congr <| (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun q => (W.toAffine.map_equation (f := e.toRingHom) e.injective q.1 q.2).symm).symm

theorem count_smul (c : VariableChange k) : count (c • W) = count W := by
  have u := c.u.ne_zero
  let e : k × k ≃ k × k := ⟨fun q => (c.u ^ 2 * q.1 + c.r, c.u ^ 3 * q.2 + c.s * c.u ^ 2 * q.1 + c.t),
    fun q => ((q.1 - c.r) / c.u ^ 2, (q.2 - c.s * (q.1 - c.r) - c.t) / c.u ^ 3),
    fun q => by ext <;> dsimp only <;> field_simp <;> ring, fun q => by ext <;> dsimp only <;> field_simp <;> ring⟩
  refine Nat.card_congr (e.subtypeEquiv fun q => ?_)
  rw [Affine.equation_iff', Affine.equation_iff', ← mul_eq_zero_iff_left (pow_ne_zero 6 u)]
  refine Eq.congr_left ?_
  simp only [e, Equiv.coe_fn_mk, toAffine, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp; ring
end
end GaussianFoundations.Motives.Series
end

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain HeightOneSpectrum WeierstrassCurve Polynomial IsLocalRing Filter EllipticCurves
open Motives.Series (count card_point count_map count_smul)

theorem local_model {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {E : WeierstrassCurve K} {V : WeierstrassCurve R} {c : VariableChange K} (v : V.map (algebraMap R K) = c • E) (unit : IsUnit V.Δ) :
    (E.minimal R).HasGoodReduction R ∧ count ((E.minimal R).reduction R) = count (V.map (residue R)) := by
  have i : WeierstrassCurve.IsIntegral R (c • E) := ⟨V, v.symm⟩
  obtain ⟨k, hk⟩ : ∃ k : VariableChange K, k • c • E = E.minimal R := ⟨(E.exists_isMinimal R).choose * c⁻¹, by rw [mul_smul, inv_smul_smul]; rfl⟩
  have ker := IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid (A := R) (K := K)
  have one : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c • E).Δ = 1 := ker.ge ⟨V.Δ, unit, by rw [← v, map_Δ V]⟩
  have one' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (E.minimal R).Δ = 1 := by
    have b : k⁻¹ • E.minimal R = c • E := by rw [← hk, inv_smul_smul]
    have mx := (IsMinimal.val_Δ_maximal (R := R) (W := E.minimal R)).2 (j := k⁻¹) (by simpa only [b] using i)
    have l := (valuation_Δ_aux R (E.minimal R)).2
    simp only [b, one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, one] at mx l
    exact l.antisymm (mx l)
  have vu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (k.u : K) = 1 := by
    rw [← hk, variableChange_Δ, map_mul, one, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at one'
    simpa using (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 one'
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ker.le vu
  obtain ⟨r, hr⟩ := variableChange_integral_of_u_integral (R := R) hk (u := u) hu
  have model : integralModel R (E.minimal R) = r • V := map_injective (IsFractionRing.injective R K) <| by
    dsimp only
    rw [← map_variableChange, v]
    exact (baseChange_integralModel_eq R _).trans (hk.symm.trans (by rw [← hr]; rfl))
  exact ⟨⟨one'⟩, by rw [reduction, model, ← map_variableChange, count_smul]⟩

theorem count_equiv {A B : Type*} [CommRing A] [CommRing B] (W : WeierstrassCurve A) (e : A ≃+* B) : count (W.map e.toRingHom) = count W :=
  (Nat.card_congr <| (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun q => (W.toAffine.map_equation (f := e.toRingHom) e.injective q.1 q.2).symm).symm

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {𝔭 : HeightOneSpectrum (𝓞 K)} {W : WeierstrassCurve (𝓞 K)}

theorem isUnit_iff {x : 𝓞 K} : IsUnit (algebraMap _ (𝔭.adicCompletionIntegers K) x) ↔ x ∉ 𝔭.asIdeal := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_eq_one_iff_notMem]

theorem isOpen_units : IsOpen {x : 𝔭.adicCompletion K | Valued.v x = 1} :=
  isOpen_iff_mem_nhds.2 fun x (h : _ = _) => by simpa only [h] using Valued.locally_const (x := x) (by simp [h])

variable (𝔭) in
theorem exists_residue : ∃ e : 𝓞 K ⧸ 𝔭.asIdeal ≃+* ResidueField (𝔭.adicCompletionIntegers K),
    e.toRingHom.comp (Ideal.Quotient.mk _) = (residue _).comp (algebraMap _ _) := by
  let f := (residue (𝔭.adicCompletionIntegers K)).comp (algebraMap (𝓞 K) _)
  have ker (x) : f x = 0 ↔ x ∈ 𝔭.asIdeal := not_iff_not.1 ((residue_ne_zero_iff_isUnit _).trans isUnit_iff)
  refine ⟨.ofBijective (Ideal.Quotient.lift _ f fun x => (ker x).2) ⟨RingHom.lift_injective_of_ker_le_ideal _ _ fun x => (ker x).1, fun y => ?_⟩, rfl⟩
  obtain ⟨y, rfl⟩ := residue_surjective y
  have o : IsOpen {x : 𝔭.adicCompletion K | Valued.v x < 1} := by simpa using Valued.isOpen_ball (𝔭.adicCompletion K) 1
  obtain ⟨x, hx : Valued.v ((x : 𝔭.adicCompletion K) - y) < 1⟩ := (𝔭.denseRange_algebraMap K).exists_mem_open
    (o.preimage (continuous_sub_right y.1)) ⟨y, by simp⟩
  obtain ⟨a, ha⟩ := 𝔭.exists_valuation_sub_lt_of_integer (x := x) (by simpa using Valued.v.map_add_le hx.le y.2) 1
  refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.2 fun u => (adicCompletionIntegers.isUnit_iff_valued_eq_one.1 u).not_lt ?_⟩
  rw [← valuedAdicCompletion_eq_valuation'] at ha
  refine lt_of_eq_of_lt (congrArg _ ?_) (Valued.v.map_add_lt ha hx)
  change algebraMap K (𝔭.adicCompletion K) a - y = algebraMap K _ (a - x) + (algebraMap K _ x - y)
  rw [map_sub, sub_add_sub_cancel]

variable (𝔭) in
theorem card_residue : Nat.card (ResidueField (𝔭.adicCompletionIntegers K)) = 𝔭.asIdeal.absNorm :=
  by rw [Ideal.absNorm_eq_natCard]; exact (Nat.card_congr (exists_residue 𝔭).choose.toEquiv).symm

variable (𝔭) in
theorem one_lt_norm : 1 < 𝔭.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭

theorem finite_norm_le (x : ℕ) : {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal.absNorm ≤ x}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le x).preimage (f := asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext

local instance instFiniteResidueFieldSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers : Finite (ResidueField (𝔭.adicCompletionIntegers K)) := Nat.finite_of_card_ne_zero (card_residue 𝔭 ▸ (one_lt_norm 𝔭).ne_bot)

theorem of_model (h : IsModel E 𝔭 W) : IsGood E 𝔭 ∧ trace E 𝔭 = 𝔭.asIdeal.absNorm - count (W.map (Ideal.Quotient.mk 𝔭.asIdeal)) := by
  obtain ⟨d, c, h⟩ := h
  obtain ⟨g, n⟩ := local_model (V := W.map (algebraMap _ (𝔭.adicCompletionIntegers K))) (E := E⁄(𝔭.adicCompletion K)) (c := c.map (algebraMap _ _))
    (by rw [WeierstrassCurve.baseChange, map_variableChange, ← h]; rfl) (by rwa [map_Δ, isUnit_iff])
  obtain ⟨e, he⟩ := exists_residue 𝔭
  refine ⟨g, ?_⟩
  rw [trace, card_point _ ((hasGoodReduction_iff_isElliptic_reduction _).1 g).isUnit.ne_zero, n, ← count_equiv _ e, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map, he]
  simp

omit [NumberField K] in
theorem exists_scale (d : 𝓞 K) (d0 : d ≠ 0) (h : ∀ i, ∃ n : 𝓞 K, ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆] i * d = n) :
    ∃ W : WeierstrassCurve (𝓞 K), (W.Δ : K) = d ^ 12 * E.Δ ∧ ∃ c : VariableChange K, W⁄K = c • E := by
  choose a ha using h
  let W : WeierstrassCurve (𝓞 K) := ⟨a 0, d * a 1, d ^ 2 * a 2, d ^ 3 * a 3, d ^ 5 * a 4⟩
  let c : VariableChange K := ⟨(Units.mk0 (d : K) (by simpa))⁻¹, 0, 0, 0⟩
  have e : W⁄K = c • E := by ext <;> simp [W, c, WeierstrassCurve.baseChange, variableChange_def, ← ha] <;> ring
  exact ⟨W, by simpa [WeierstrassCurve.baseChange, c, variableChange_Δ] using congrArg Δ e, c, e⟩

theorem exists_near {K L : Type*} [Field K] [Field L] [TopologicalSpace L] [IsTopologicalRing L] {j : K →+* L} (dense : DenseRange j) {O U : Set L}
    (o : IsOpen O) (u : IsOpen U) (u0 : 0 ∉ U) {E : WeierstrassCurve K} {V} {c : VariableChange L} (e : c • E.map j = V)
    (hO : ∀ i, ![V.a₁, V.a₂, V.a₃, V.a₄, V.a₆] i ∈ O) (hU : V.Δ ∈ U) :
    ∃ c : VariableChange K, (∀ i, j (![(c • E).a₁, (c • E).a₂, (c • E).a₃, (c • E).a₄, (c • E).a₆] i) ∈ O) ∧ j (c • E).Δ ∈ U := by
  let F (p : Fin 4 → L) := let V := VariableChange.mk 1 (p 1) (p 2) (p 3) • E.map j
    ![p 0 * V.a₁, p 0 ^ 2 * V.a₂, p 0 ^ 3 * V.a₃, p 0 ^ 4 * V.a₄, p 0 ^ 6 * V.a₆]
  have hF (c : VariableChange L) {V} (e : c • E.map j = V) : F ![c.u⁻¹, c.r, c.s, c.t] = ![V.a₁, V.a₂, V.a₃, V.a₄, V.a₆] := by
    simp [F, ← e, variableChange_def]
  have cF : Continuous F := by simp only [F, variableChange_def]; fun_prop
  obtain ⟨p, hi, hd : j (p 0) ^ 12 * j E.Δ ∈ U⟩ := (DenseRange.piMap fun _ : Fin 4 => dense).exists_mem_open
    (((isOpen_set_pi Set.finite_univ fun _ _ => o).preimage cF).inter (u.preimage (f := fun p => p 0 ^ 12 * j E.Δ) (by fun_prop)))
    ⟨![c.u⁻¹, c.r, c.s, c.t], fun i _ => hF c e ▸ hO i, by simpa [← e, variableChange_Δ] using hU⟩
  let c : VariableChange K := ⟨(Units.mk0 (p 0) fun e => by simp [e, u0] at hd)⁻¹, p 1, p 2, p 3⟩
  refine ⟨c, fun i => ?_, by simpa [c, variableChange_Δ] using hd⟩
  have e := hF (c.map j) (map_variableChange ..)
  rw [show ![_, _, _, _] = Pi.map (fun _ => j) p by ext1 i; fin_cases i <;> simp [c]] at e
  have := hi i trivial
  rw [e] at this
  fin_cases i <;> exact this

theorem exists_model (g : IsGood E 𝔭) : ∃ W, IsModel E 𝔭 W := by
  have u := ((hasGoodReduction_iff_isElliptic_reduction _).1 g).isUnit.ne_zero
  rw [reduction, map_Δ, residue_ne_zero_iff_isUnit, adicCompletionIntegers.isUnit_iff_valued_eq_one] at u
  obtain ⟨c, hi, hd⟩ := exists_near (𝔭.denseRange_algebraMap K) (Valued.isOpen_valuationSubring _) isOpen_units (by simp) (E := E)
    (baseChange_integralModel_eq (𝔭.adicCompletionIntegers K) (minimalAt E 𝔭)).symm (fun i => by fin_cases i <;> exact Subtype.prop _)
    (by rw [WeierstrassCurve.baseChange, map_Δ]; exact u)
  have val (x : K) : Valued.v (algebraMap K (𝔭.adicCompletion K) x) = 𝔭.valuation K x := valuedAdicCompletion_eq_valuation' ..
  have int (i) := (val _).ge.trans (hi i)
  replace hd := (val _).symm.trans hd
  choose n d h using fun i => 𝔭.exists_primeCompl_mul_eq_of_integer _ (int i)
  obtain ⟨W, Δ, c', e⟩ := exists_scale (E := c • E) (∏ i, d i).1 (fun e => (∏ i, d i).2 (e ▸ zero_mem _)) fun i => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    exact ⟨n i * m, by rw [hm]; push_cast; rw [← mul_assoc, h]⟩
  refine ⟨W, (𝔭.valuation_eq_one_iff_notMem (K := K)).1 ?_, c' * c, by rw [e, mul_smul]⟩
  rw [show algebraMap _ K W.Δ = _ from Δ, map_mul, map_pow, 𝔭.valuation_eq_one_iff_notMem.2 (∏ i, d i).2, hd]
  simp

variable (E) in
theorem eventually_good [E.IsElliptic] : ∀ᶠ 𝔭 in cofinite, IsGood E 𝔭 := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆]
  obtain ⟨W, Δ, h⟩ := exists_scale (E := E) d (by simp) fun i => (hd i).imp fun n e => by rw [mul_comm]; exact e.symm
  have : W.Δ ≠ 0 := fun e => by simp [e, E.isUnit_Δ.ne_zero] at Δ
  filter_upwards [(Ideal.finite_factors (I := .span {W.Δ}) (by simpa)).eventually_cofinite_notMem] with 𝔭 n
  exact (of_model ⟨fun m => n (Ideal.dvd_span_singleton.2 m), h⟩).1

theorem trace_sq_le (g : IsGood E 𝔭) : trace E 𝔭 ^ 2 ≤ 4 * 𝔭.asIdeal.absNorm := by
  have := (hasGoodReduction_iff_isElliptic_reduction _).1 g
  rw [trace, ← card_residue]
  exact hasse _

theorem factor_good (g : IsGood E 𝔭) : factor E 𝔭 = 1 - C (trace E 𝔭) * X + C (𝔭.asIdeal.absNorm : ℤ) * X ^ 2 := by
  rw [trace, ← card_residue]
  exact ite_eq_left g

theorem factor_bad (g : ¬IsGood E 𝔭) : ∃ a : ℤ, |a| ≤ 1 ∧ factor E 𝔭 = 1 - C a * X := by
  rw [show factor E 𝔭 = _ from ite_eq_right g]
  split_ifs
  exacts [⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨0, by simp⟩]

variable {L : Type*} [Field L] [NumberField L] (e : K ≃+* L)

omit [NumberField K] [NumberField L] in
theorem model_map (h : IsModel E 𝔭 W) {𝔮 : HeightOneSpectrum (𝓞 L)} (m : ∀ x, RingOfIntegers.mapRingEquiv e x ∈ 𝔮.asIdeal ↔ x ∈ 𝔭.asIdeal) :
    IsModel (E.map e.toRingHom) 𝔮 (W.map (RingOfIntegers.mapRingEquiv e).toRingHom) :=
  let ⟨d, c, h⟩ := h
  ⟨by simpa [m] using d, c.map e.toRingHom, by rw [map_variableChange, ← h]; rfl⟩

variable (E) in
theorem exists_transport : ∃ t : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L), ∀ 𝔭, (t 𝔭).asIdeal.absNorm = 𝔭.asIdeal.absNorm ∧
    (∀ p : ℕ, (p : 𝓞 L) ∈ (t 𝔭).asIdeal ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal) ∧
    (IsGood (E.map e.toRingHom) (t 𝔭) ↔ IsGood E 𝔭) ∧ (IsGood E 𝔭 → trace (E.map e.toRingHom) (t 𝔭) = trace E 𝔭) := by
  let o := RingOfIntegers.mapRingEquiv e
  refine ⟨equivOfRingEquiv o, fun 𝔭 => ?_⟩
  have m (x) : o x ∈ (equivOfRingEquiv o 𝔭).asIdeal ↔ x ∈ 𝔭.asIdeal := iff_of_eq (congrArg (· ∈ 𝔭.asIdeal) (o.symm_apply_apply x))
  let q := Ideal.quotientEquiv 𝔭.asIdeal (equivOfRingEquiv o 𝔭).asIdeal o (Ideal.map_comap_of_equiv _).symm
  have n : (equivOfRingEquiv o 𝔭).asIdeal.absNorm = 𝔭.asIdeal.absNorm := by rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]; exact (Nat.card_congr q.toEquiv).symm
  refine ⟨n, fun p => by rw [← m, map_natCast], ⟨fun g => ?_, fun g => ?_⟩, fun g => ?_⟩ <;> obtain ⟨W, h⟩ := exists_model g
  · simpa [WeierstrassCurve.map_map] using (of_model (model_map e.symm h (𝔮 := 𝔭) fun _ => .rfl)).1
  · exact (of_model (model_map e h m)).1
  · rw [(of_model (model_map e h m)).2, (of_model h).2, n, ← count_equiv _ q]; rfl

end GaussianFoundations.SlidingFunctions.Elliptic
end

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Polynomial EllipticCurves
open Complex (I exp)

def symAngles (n : ℕ) (θ : ℝ) : Multiset ℂ := (Finset.range (n + 1)).val.map fun j : ℕ => exp ((n - 2 * j) * θ * I)
theorem sum_and_product {a : ℤ} {q : ℕ} {θ : ℝ} (h : a = 2 * √q * θ.cos) :
    a = √q * exp (θ * I) + √q * exp (-θ * I) ∧ q = √q * exp (θ * I) * (√q * exp (-θ * I)) := by
  constructor
  · rw [← mul_add, ← Complex.two_cos, ← Complex.ofReal_intCast, h]; push_cast; ring
  · rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul, Real.mul_self_sqrt q.cast_nonneg]; simp

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem trace_eq_cos (g : EllipticCurves.IsGood E 𝔭) : trace E 𝔭 = 2 * √𝔭.asIdeal.absNorm * (angle E 𝔭).cos := by
  have pos : 0 < 2 * √𝔭.asIdeal.absNorm := by have := (one_lt_norm 𝔭).pos; positivity
  have := abs_le_of_sq_le_sq' (a := (trace E 𝔭 : ℝ)) (by rw [mul_pow, Real.sq_sqrt (by simp)]; exact mod_cast trace_sq_le g) pos.le
  rw [angle, Real.cos_arccos ((le_div_iff₀ pos).2 (by linarith)) ((div_le_one pos).2 this.2), mul_div_cancel₀ _ pos.ne']

variable (E 𝔭) in
theorem exists_roots : ∃ u v : ℂ, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (EllipticCurves.IsGood E 𝔭 → {u, v} = symAngles 1 (angle E 𝔭)) ∧
    (EllipticCurves.factor E 𝔭).map (Int.castRingHom ℂ) = (1 - C (√𝔭.asIdeal.absNorm * u) * X) * (1 - C (√𝔭.asIdeal.absNorm * v) * X) := by
  by_cases g : EllipticCurves.IsGood E 𝔭
  · obtain ⟨s, p⟩ := sum_and_product (trace_eq_cos g)
    refine ⟨.exp (angle E 𝔭 * .I), .exp (-angle E 𝔭 * .I), by simp, by simp [Complex.norm_exp], fun _ => ?_, ?_⟩
    · rw [Multiset.pair_comm]; norm_num [symAngles, Multiset.range_succ]
    simp only [factor_good g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, map_C, map_X,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [s, p]; simp only [C_add, C_mul]; ring
  obtain ⟨a, l, e⟩ := factor_bad g
  have one : 1 ≤ √𝔭.asIdeal.absNorm := Real.one_le_sqrt.2 (mod_cast (one_lt_norm 𝔭).le)
  refine ⟨a / √𝔭.asIdeal.absNorm, 0, ?_, by simp, g.elim, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg (by positivity), Complex.norm_intCast]
    exact div_le_one_of_le₀ (.trans (mod_cast l) one) (by positivity)
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))]; simp [e]
end GaussianFoundations.SlidingFunctions.Elliptic
end

noncomputable section

open NumberField IsDedekindDomain Polynomial GaussianFoundations
open GaussianFoundations.SlidingFunctions.Elliptic GaussianFoundations.EllipticCurves

theorem hasse {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card F + 1 - Nat.card W.toAffine.Point : ℤ) ^ 2 ≤ 4 * Nat.card F :=
  GaussianFoundations.SlidingFunctions.Elliptic.hasse W

variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
  (v : HeightOneSpectrum (𝓞 K))

lemma local_bound : GaussianFoundations.Motives.Series.Hasse v.asIdeal.absNorm (factor E v) := by
  obtain ⟨u, w, hu, hw, -, e⟩ := exists_roots E v
  refine ⟨_, _, ?_, ?_, e⟩ <;> rw [norm_mul, Complex.norm_of_nonneg (by positivity)] <;>
    exact mul_le_of_le_one_right (by positivity) ‹_›

theorem coeff_bound (n : ℕ) :
    ‖((PowerSeries.coeff n ((E.baseChange (v.adicCompletion K)).localPowerSeries
      (v.adicCompletionIntegers K)) : ℤ) : ℂ)‖ ≤ (n+1) * √v.asIdeal.absNorm ^ n :=
  (local_bound E v).series.1 n

theorem local_ne_zero (s : ℂ) (hs : 1/2 < s.re) :
    aeval ((v.asIdeal.absNorm : ℂ)^(-s))
      ((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)) ≠ 0 :=
  ((local_bound E v).series.2 _ (small (one_lt_norm v) hs).2).1

theorem summable_places (K : Type*) [Field K] [NumberField K] {σ : ℝ} (h : 1 < σ) :
    Summable fun v : HeightOneSpectrum (𝓞 K) => ((v.asIdeal.absNorm : ℝ)^σ)⁻¹ :=
  (summable_ideals K h).comp_injective (i := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h

theorem euler (s : ℂ) (hs : 3/2 < s.re) :
    LSeriesSummable ((↑) ∘ E.LFunction) s ∧
      HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
        (aeval ((v.asIdeal.absNorm:ℂ)^(-s))
          ((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)))⁻¹)
        (E.LSeries s) := by
  let : Northcott (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal.absNorm) := ⟨finite_norm_le⟩
  obtain ⟨a, hsum, hprod⟩ := hasProd_of_hasse (s := s) (P := factor E) one_lt_norm
    (local_bound E) (by linarith) (summable_places K (σ := s.re-1/2) (by linarith))
  replace hsum : LSeriesHasSum ((↑) ∘ E.LFunction) s a := by
    simpa only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor,
      WeierstrassCurve.localPowerSeries, card_residue] using hsum
  refine ⟨hsum.LSeriesSummable, ?_⟩
  rw [WeierstrassCurve.LSeries, hsum.LSeries_eq]
  exact hprod

theorem abscissa : LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) ≤ ((3/2:ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    (euler E y (by simpa)).1

theorem analytic : AnalyticOnNhd ℂ E.LSeries {s : ℂ | 3/2 < s.re} :=
  fun _s hs => LSeries_analyticOnNhd _ _ ((abscissa E).trans_lt (EReal.coe_lt_coe_iff.mpr hs))

end

noncomputable section

open NumberField IsDedekindDomain Polynomial GaussianFoundations
open GaussianFoundations.SlidingFunctions.Elliptic GaussianFoundations.EllipticCurves

lemma eval_sub_one {q : ℕ} {P : ℤ[X]} (h : GaussianFoundations.Motives.Series.Hasse q P)
    (x : ℂ) (hx : √q * ‖x‖ < 1) :
    ‖aeval x P - 1‖ ≤ 3 * (√q * ‖x‖) := by
  obtain ⟨a, b, ha, hb, hP⟩ := h
  have hax : ‖a * x‖ ≤ √q * ‖x‖ := by rw [norm_mul]; gcongr
  have hbx : ‖b * x‖ ≤ √q * ‖x‖ := by rw [norm_mul]; gcongr
  have hprod : ‖a * x * (b * x)‖ ≤ √q * ‖x‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hbx.trans hx.le)).trans hax
  have v : aeval x P = (1 - a * x) * (1 - b * x) := by
    rw [← eval_map_algebraMap, algebraMap_int_eq, hP]; simp
  rw [v, show (1 - a * x) * (1 - b * x) - 1 = a * x * (b * x) - (a * x + b * x) by ring]
  exact (norm_sub_le _ _).trans <| by linarith [norm_add_le (a*x) (b*x)]

variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)

theorem summable_local_sub_one (s : ℂ) (hs : 3/2 < s.re) :
    Summable fun v : HeightOneSpectrum (𝓞 K) =>
      ‖aeval ((v.asIdeal.absNorm : ℂ)^(-s))
        ((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)) - 1‖ := by
  refine ((summable_places K (σ := s.re - 1/2) (by linarith)).mul_left 3).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun v => ?_
  obtain ⟨heq, hlt⟩ := small (s := s) (one_lt_norm v) (by linarith)
  exact (eval_sub_one (local_bound E v) _ hlt).trans_eq (congrArg (3 * ·) heq)

theorem reciprocal (s : ℂ) (hs : 3/2 < s.re) :
    E.LSeries s * ∏' v : HeightOneSpectrum (𝓞 K),
      aeval ((v.asIdeal.absNorm : ℂ)^(-s))
        ((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)) = 1 := by
  let f (v : HeightOneSpectrum (𝓞 K)) := aeval ((v.asIdeal.absNorm : ℂ)^(-s)) (factor E v)
  have h : Multipliable f := by
    simpa only [add_sub_cancel] using
      (multipliable_one_add_of_summable (f := fun v => f v - 1) (summable_local_sub_one E s hs))
  have hprod : HasProd (fun _ : HeightOneSpectrum (𝓞 K) => (1:ℂ)) (E.LSeries s * ∏' v, f v) :=
    ((euler E s hs).2.mul h.hasProd).congr_fun fun v =>
      (inv_mul_cancel₀ (local_ne_zero E v s (by linarith))).symm
  exact hprod.unique hasProd_one

theorem nonvanishing (s : ℂ) (hs : 3/2 < s.re) : E.LSeries s ≠ 0 :=
  left_ne_zero_of_mul ((reciprocal E s hs).trans_ne one_ne_zero)

end

end HWEuler

noncomputable section
namespace HWPoint
open Polynomial WeierstrassCurve

variable {k : Type*} [Field k] {l : Type*} [Field l]

def tangent (W : WeierstrassCurve k) : k[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

theorem tangent_map (W : WeierstrassCurve k) (e : k →+* l) :
    tangent (W.map e) = (tangent W).map e := by
  simp [tangent, map_ofNat]

theorem tangent_change (W : WeierstrassCurve k) (c : VariableChange k) :
    C ((c.u : k)^6) * tangent (c • W) =
      (tangent W).comp (C (c.u : k) * X + C c.s) := by
  have h₂ : (c.u : k)^6 * (c • W).c₄ = W.c₄ * (c.u : k)^2 := by
    rw [variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp
  have h₁ : (c.u : k)^6 * ((c • W).a₁ * (c • W).c₄) =
      (W.a₁ + 2 * c.s) * W.c₄ * (c.u : k) := by
    rw [variableChange_c₄, variableChange_a₁, Units.val_inv_eq_inv_val]
    field_simp
  have h₀ : (c.u : k)^6 * (54 * (c • W).b₆ - 3 * (c • W).b₂ * (c • W).b₄ +
      (c • W).a₂ * (c • W).c₄) =
      (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) - (W.a₁ * c.s + c.s^2) * W.c₄ := by
    rw [variableChange_b₆, variableChange_b₂, variableChange_b₄, variableChange_a₂,
        variableChange_c₄, Units.val_inv_eq_inv_val, WeierstrassCurve.c₄]
    field_simp
    ring
  unfold tangent
  rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul, h₂, h₁, h₀]
  simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [map_sub, map_mul, map_pow, map_add, map_ofNat]
  ring

theorem tangent_splits (W : WeierstrassCurve k) (c : VariableChange k) :
    (tangent (c • W)).Splits ↔ (tangent W).Splits := by
  have hdeg : (C (c.u : k) * X + C c.s).natDegree = 1 := by
    exact natDegree_linear c.u.ne_zero
  have hne : C ((c.u : k)^6) ≠ 0 := by simp
  rw [← splits_mul_iff_right hne (Splits.C _), tangent_change,
    ← splits_iff_comp_splits_of_natDegree_eq_one hdeg]

lemma tangent_equiv (W : WeierstrassCurve k) (e : k ≃+* l) :
    (tangent (W.map e.toRingHom)).Splits ↔ (tangent W).Splits := by
  rw [tangent_map]
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have hv := h.map e.symm.toRingHom
  rw [Polynomial.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id k by
    ext; simp, Polynomial.map_id] at hv
  exact hv

end HWPoint
end

noncomputable section
namespace HWPoint
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  {K L : Type*} [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra S L] [IsFractionRing S L]

lemma lift_inv_scale (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal R W]
    (c : VariableChange K) (hi : IsIntegral R (c • W)) :
    ∃ u : R, algebraMap R K u = ↑c.u⁻¹ := by
  apply IsDiscreteValuationRing.exists_lift_of_le_one
  by_contra! h
  have hm := (IsMinimal.val_Δ_maximal (R := R) (W := W)).2 (j := c) hi
  simp only [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral] at hm
  rw [variableChange_Δ, map_mul, map_pow] at hm
  have hd : 0 < valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ :=
    (Valuation.pos_iff _).mpr W.isUnit_Δ.ne_zero
  have ht := lt_mul_of_one_lt_left hd (one_lt_pow₀ h (show (12:ℕ) ≠ 0 by decide))
  exact ht.not_ge (hm ht.le)

variable (a : R ≃+* S) (b : K ≃+* L)
  (hab : ∀ x : R, b (algebraMap R K x) = algebraMap S L (a x))

include hab

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
  [IsFractionRing R K] [IsFractionRing S L] in
lemma push_integral (W : WeierstrassCurve K) [IsIntegral R W] :
    ((integralModel R W).map a.toRingHom).baseChange L = W.map b.toRingHom := by
  have h := congrArg (fun V : WeierstrassCurve K => V.map b.toRingHom)
    (baseChange_integralModel_eq R W)
  refine Eq.trans ?_ h
  ext1 <;> exact (hab _).symm

lemma unit_scale (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal R W]
    (V : WeierstrassCurve L) [V.IsElliptic] [IsMinimal S V]
    (c : VariableChange L) (hc : c • W.map b.toRingHom = V) :
    ∃ u : Sˣ, algebraMap S L u = c.u := by
  have forward : IsIntegral S (W.map b.toRingHom) := ⟨_, (push_integral a b hab W).symm⟩
  have rev (y : S) : b.symm (algebraMap S L y) = algebraMap R K (a.symm y) := by
    apply b.injective
    rw [b.apply_symm_apply, hab, a.apply_symm_apply]
  have backward : IsIntegral R (V.map b.symm.toRingHom) :=
    ⟨_, (push_integral a.symm b.symm rev V).symm⟩
  obtain ⟨u, hu⟩ := lift_inv_scale (R := S) V c⁻¹ (by rw [← hc, inv_smul_smul]; exact forward)
  rw [VariableChange.inv_def] at hu
  change algebraMap S L u = ↑(c.u⁻¹)⁻¹ at hu
  rw [inv_inv] at hu
  have eh : (c.map b.symm.toRingHom) • W = V.map b.symm.toRingHom := by
    rw [← hc, ← map_variableChange, WeierstrassCurve.map_map,
      show b.symm.toRingHom.comp b.toRingHom = RingHom.id K by ext; simp, WeierstrassCurve.map_id]
  obtain ⟨w, hw⟩ := lift_inv_scale (R := R) W (c.map b.symm.toRingHom) (by rw [eh]; exact backward)
  have hv : algebraMap S L (a w) = ↑c.u⁻¹ := by
    rw [← hab, hw]
    exact b.apply_symm_apply _
  have he : u * a w = 1 := by
    apply IsFractionRing.injective S L
    rw [map_mul, hu, hv, map_one, Units.mul_inv]
  exact ⟨⟨u, a w, he, (mul_comm _ _).trans he⟩, hu⟩

lemma integral_change (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal R W]
    (V : WeierstrassCurve L) [V.IsElliptic] [IsMinimal S V]
    (c : VariableChange L) (hc : c • W.map b.toRingHom = V) :
    ∃ d : VariableChange S, integralModel S V = d • ((integralModel R W).map a.toRingHom) := by
  obtain ⟨u, hu⟩ := unit_scale a b hab W V c hc
  have hi : IsIntegral S (W.map b.toRingHom) := ⟨_, (push_integral a b hab W).symm⟩
  obtain ⟨d, hd⟩ := variableChange_integral_of_u_integral hc (u := u) hu
  refine ⟨d, WeierstrassCurve.map_injective (IsFractionRing.injective S L) ?_⟩
  dsimp only
  rw [← map_variableChange]
  change (integralModel S V).baseChange L =
    d.baseChange L • ((integralModel R W).map a.toRingHom).baseChange L
  rw [baseChange_integralModel_eq, hd, push_integral a b hab, hc]

lemma integral_minimal (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ d : VariableChange S, integralModel S ((E.map b.toRingHom).minimal S) =
      d • ((integralModel R (E.minimal R)).map a.toRingHom) := by
  have : (E.minimal R).IsElliptic := by unfold minimal; infer_instance
  have : ((E.map b.toRingHom).minimal S).IsElliptic := by unfold minimal; infer_instance
  refine integral_change a b hab (E.minimal R) ((E.map b.toRingHom).minimal S)
    (((E.map b.toRingHom).exists_isMinimal S).choose *
      ((E.exists_isMinimal R).choose.map b.toRingHom)⁻¹) ?_
  rw [minimal, minimal, ← map_variableChange, mul_smul, inv_smul_smul]

end HWPoint
end

noncomputable section
namespace HWPoint
open Polynomial WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum
open HWEuler.GaussianFoundations.Motives.Series (card_point count_map count_smul)
open scoped Classical

section
variable {k : Type*} [Field k] {l : Type*} [Field l]

def fiber (W : WeierstrassCurve k) : ℤ[X] :=
  if W.Δ ≠ 0 then
    1 - C (Nat.card k + 1 - Nat.card W.toAffine.Point : ℤ) * X + C (Nat.card k : ℤ) * X ^ 2
  else if W.c₄ ≠ 0 then
    if (tangent W).Splits then 1 - X else 1 + X
  else 1

lemma fiber_change [Finite k] (W : WeierstrassCurve k) (d : VariableChange k) :
    fiber (d • W) = fiber W := by
  by_cases h : W.Δ ≠ 0
  · have h' : (d • W).Δ ≠ 0 := by simp [variableChange_Δ, h]
    simp only [fiber, ite_eq_left h, ite_eq_left h', card_point _ h, card_point _ h', count_smul]
  simp [fiber, variableChange_Δ, h, variableChange_c₄, tangent_splits]

lemma fiber_equiv [Finite k] (W : WeierstrassCurve k) (e : k ≃+* l) :
    fiber (W.map e.toRingHom) = fiber W := by
  have : Finite l := Finite.of_equiv k e.toEquiv
  by_cases h : W.Δ ≠ 0
  · have h' : (W.map e.toRingHom).Δ ≠ 0 := by simp [map_Δ, h]
    simp only [fiber, ite_eq_left h, ite_eq_left h', card_point _ h, card_point _ h', count_map,
      Nat.card_congr e.toEquiv]
  unfold fiber
  rw [tangent_equiv W e]
  simp [map_Δ, h, map_c₄]
end

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  {K L : Type*} [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra S L] [IsFractionRing S L]

lemma good (W : WeierstrassCurve K) [IsMinimal R W] :
    HasGoodReduction R W ↔ (W.reduction R).Δ ≠ 0 := by
  rw [hasGoodReduction_iff_isElliptic_reduction, isElliptic_iff, isUnit_iff_ne_zero]

lemma multiplicative (W : WeierstrassCurve K) [hm : IsMinimal R W] :
    HasMultiplicativeReduction R W ↔ (W.reduction R).Δ = 0 ∧ (W.reduction R).c₄ ≠ 0 := by
  rw [hasMultiplicativeReduction_iff, ← integralModel_Δ_eq R W, ← integralModel_c₄_eq R W,
    valuation_lt_one_iff_mem, valuation_eq_one_iff_notMem, reduction, map_Δ, map_c₄,
    residue_eq_zero_iff, ne_eq, residue_eq_zero_iff]
  simp only [hm, true_and]
  rfl

lemma split_criterion (W : WeierstrassCurve K) [IsMinimal R W] :
    HasSplitMultiplicativeReduction R W ↔
      HasMultiplicativeReduction R W ∧ (tangent (W.reduction R)).Splits := by
  rw [hasSplitMultiplicativeReduction_iff]
  simp [ResidueField.algebraMap_eq, reduction, tangent, map_ofNat]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩

theorem local_eq_fiber (E : WeierstrassCurve K) :
    E.localPolynomial R = fiber ((E.minimal R).reduction R) := by
  simp only [localPolynomial, good, split_criterion, multiplicative, fiber]
  split_ifs <;> simp_all

variable (a : R ≃+* S) (b : K ≃+* L)
  (hab : ∀ x : R, b (algebraMap R K x) = algebraMap S L (a x))

include hab

theorem local_poly [Finite (ResidueField R)] (E : WeierstrassCurve K) [E.IsElliptic] :
    (E.map b.toRingHom).localPolynomial S = E.localPolynomial R := by
  obtain ⟨d, hd⟩ := integral_minimal a b hab E
  have : Finite (ResidueField S) := Finite.of_equiv _ (ResidueField.mapEquiv a).toEquiv
  rw [local_eq_fiber, local_eq_fiber, reduction, hd, ← map_variableChange, fiber_change,
    ← fiber_equiv _ (ResidueField.mapEquiv a)]
  rfl

theorem local_factor [Finite (ResidueField R)] (E : WeierstrassCurve K) [E.IsElliptic] :
    (E.map b.toRingHom).localEulerFactor S = E.localEulerFactor R := by
  unfold localEulerFactor localPowerSeries
  rw [local_poly a b hab E, ← Nat.card_congr (ResidueField.mapEquiv a).toEquiv]

end HWPoint
end

namespace HWEuler
noncomputable section
open Polynomial WeierstrassCurve IsLocalRing
open GaussianFoundations.SlidingFunctions.Elliptic
open GaussianFoundations.Motives.Series (Hasse)

lemma quadratic_bound {q : ℕ} {a : ℤ} (hq : 1 < q) (ht : a ^ 2 ≤ 4 * q) :
    Hasse q (1 - C a * X + C (q : ℤ) * X ^ 2) := by
  let θ := Real.arccos ((a:ℝ) / (2 * √q))
  have pos : 0 < 2 * √q := by have := hq.pos; positivity
  have hcos : (a:ℝ) = 2 * √q * θ.cos := by
    have ha := abs_le_of_sq_le_sq' (a := (a:ℝ))
      (by rw [mul_pow, Real.sq_sqrt (by simp)]; exact mod_cast ht) pos.le
    unfold θ
    rw [Real.cos_arccos ((le_div_iff₀ pos).2 (by linarith)) ((div_le_one pos).2 ha.2),
      mul_div_cancel₀ _ pos.ne']
  obtain ⟨s, p⟩ := sum_and_product hcos
  refine ⟨√q * Complex.exp (θ * Complex.I), √q * Complex.exp (-θ * Complex.I), ?_, ?_, ?_⟩
  · simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp [Complex.norm_exp, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, map_C, map_X, Int.coe_castRingHom, Int.cast_natCast]
  rw [s, p]; simp only [C_add, C_mul]; ring

theorem dvr_bound (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (E : WeierstrassCurve K)
    [Finite (ResidueField R)] :
    Hasse (Nat.card (ResidueField R)) (E.localPolynomial R) := by
  classical
  have hq := Finite.one_lt_card (α := ResidueField R)
  have h1 : 1 ≤ √(Nat.card (ResidueField R)) := Real.one_le_sqrt.2 (mod_cast hq.le)
  by_cases g : (E.minimal R).HasGoodReduction R
  · have := (hasGoodReduction_iff_isElliptic_reduction R).1 g
    rw [show E.localPolynomial R = _ from ite_eq_left g]
    exact quadratic_bound hq (HWEuler.hasse _)
  rw [show E.localPolynomial R = _ from ite_eq_right g]
  split_ifs
  · exact ⟨1, 0, by simpa using h1, by simp, by simp⟩
  · exact ⟨-1, 0, by simpa using h1, by simp, by simp⟩
  · exact ⟨0, 0, by simp, by simp, by simp⟩

theorem padic_bound (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    Hasse p ((E.baseChange (Padic p)).localPolynomial (PadicInt p)) := by
  have hc : Nat.card (ResidueField (PadicInt p)) = p := by
    rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card]
  have : Finite (ResidueField (PadicInt p)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact (Fact.out : Nat.Prime p).ne_zero)
  simpa only [hc] using dvr_bound (PadicInt p) (E.baseChange (Padic p))

end
end HWEuler

namespace HWEuler.Rational
noncomputable section

open WeierstrassCurve Polynomial IsLocalRing
open GaussianFoundations.SlidingFunctions.Elliptic

variable (E : WeierstrassCurve ℚ)

def poly (p : Nat.Primes) : ℤ[X] :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))

def lf (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let P := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (P.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

def coefficientsOf (P : Nat.Primes → ℤ[X]) : ArithmeticFunction ℤ :=
  ArithmeticFunction.eulerProduct fun p : Nat.Primes =>
    ArithmeticFunction.ofPowerSeries p (PowerSeries.invOfUnit ((P p) : PowerSeries ℤ) 1)

def coefficients := coefficientsOf (poly E)

def series (s : ℂ) : ℂ := LSeries ((↑) ∘ coefficients E) s

lemma P_bound (p : Nat.Primes) : GaussianFoundations.Motives.Series.Hasse p (poly E p) := by
  let : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  exact padic_bound E p

lemma summable_primes {σ : ℝ} (h : 1 < σ) :
    Summable fun p : Nat.Primes => (((p : ℕ) : ℝ)^σ)⁻¹ :=
  (Real.summable_nat_rpow_inv.mpr h).comp_injective (i := fun p : Nat.Primes => (p:ℕ))
    Subtype.val_injective

lemma lf_eq (s : ℂ) (p : Nat.Primes) :
    lf E s p = (aeval (((p:ℕ) : ℂ)^(-s)) (poly E p))⁻¹ := by
  rw [aeval_def, algebraMap_int_eq]; rfl

lemma expansion (P : Nat.Primes → ℤ[X])
    (hP : ∀ p : Nat.Primes, GaussianFoundations.Motives.Series.Hasse p (P p))
    (s : ℂ) (hs : 3/2 < s.re) :
    LSeriesSummable ((↑) ∘ coefficientsOf P) s ∧
      HasProd (fun p : Nat.Primes => (aeval (((p:ℕ) : ℂ)^(-s)) (P p))⁻¹)
        (LSeries ((↑) ∘ coefficientsOf P) s) := by
  let : Northcott (fun p : Nat.Primes => (p:ℕ)) :=
    ⟨fun n => (Set.finite_Iic n).preimage (f := fun p : Nat.Primes => (p:ℕ))
      Subtype.val_injective.injOn⟩
  unfold coefficientsOf
  obtain ⟨a, hsum, hprod⟩ := hasProd_of_hasse (s := s) (P := P)
    (q := fun p : Nat.Primes => (p:ℕ)) (fun p => p.property.one_lt)
    hP (by linarith) (summable_primes (σ := s.re-1/2) (by linarith))
  refine ⟨hsum.LSeriesSummable, ?_⟩
  rw [hsum.LSeries_eq]
  exact hprod

theorem euler (s : ℂ) (hs : 3/2 < s.re) :
    LSeriesSummable ((↑) ∘ coefficients E) s ∧ HasProd (lf E s) (series E s) :=
  let h := expansion (poly E) (P_bound E) s hs
  ⟨h.1, h.2.congr_fun (lf_eq E s)⟩

theorem analytic : AnalyticOnNhd ℂ (series E) {s : ℂ | 3/2 < s.re} := by
  have h : LSeries.abscissaOfAbsConv ((↑) ∘ coefficients E) ≤ ((3/2:ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      (euler E y (by simpa)).1
  exact fun _s hs => LSeries_analyticOnNhd _ _ (h.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

theorem nonvanishing {z s : ℂ} (hs : 3/2 < s.re) (hz : HasProd (lf E s) z) : z ≠ 0 := by
  let f (p : Nat.Primes) := aeval (((p : ℕ) : ℂ)^(-s)) (poly E p)
  have hs' : 1/2 < s.re := by linarith
  have hsum : Summable fun p => ‖f p - 1‖ := by
    refine ((summable_primes (σ := s.re - 1/2) (by linarith)).mul_left 3).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    obtain ⟨heq, hlt⟩ := small p.property.one_lt hs'
    exact (eval_sub_one (P_bound E p) _ hlt).trans_eq (congrArg (3 * ·) heq)
  have h : Multipliable f := by
    simpa only [add_sub_cancel] using
      (multipliable_one_add_of_summable (f := fun p => f p - 1) hsum)
  have hprod : HasProd (fun _ : Nat.Primes => (1:ℂ)) (z * ∏' p, f p) := by
    refine (hz.mul h.hasProd).congr_fun fun p => ?_
    rw [lf_eq]
    exact (inv_mul_cancel₀ (((P_bound E p).series.2 _ (small p.property.one_lt hs').2).1)).symm
  exact left_ne_zero_of_mul ((hprod.unique hasProd_one).trans_ne one_ne_zero)

theorem series_nonzero (s : ℂ) (hs : 3/2 < s.re) : series E s ≠ 0 :=
  nonvanishing E hs (euler E s hs).2

end
end HWEuler.Rational

namespace HWEuler.Rational
noncomputable section

open NumberField IsDedekindDomain IsLocalRing WeierstrassCurve
open Rat.HeightOneSpectrum

lemma reindex {ι κ : Type*} {f : ι → ArithmeticFunction ℤ}
    {g : κ → ArithmeticFunction ℤ} (t : ι ≃ κ) (he : ∀ v, f v = g (t v)) :
    ArithmeticFunction.eulerProduct f = ArithmeticFunction.eulerProduct g := by
  let : UniformSpace (ArithmeticFunction ℤ) := ArithmeticFunction.uniformSpace
  rw [show f = fun v => g (t v) from funext he]
  exact t.tprod_eq g

variable (E : WeierstrassCurve ℚ)

lemma factor_eq (p : Nat.Primes) [Fact (Nat.Prime p)] :
    (E.baseChange (Padic p)).localEulerFactor (PadicInt p) =
      ArithmeticFunction.ofPowerSeries p (PowerSeries.invOfUnit ((poly E p) : PowerSeries ℤ) 1) := by
  have hc : Nat.card (ResidueField (PadicInt p)) = p := by
    rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card]
  unfold localEulerFactor localPowerSeries
  rw [hc]
  rfl

theorem coefficients_eq [E.IsElliptic] : E.LFunction = coefficients E := by
  unfold LFunction coefficients coefficientsOf
  apply reindex primesEquiv
  intro v
  let : Fact (Nat.Prime ↑(primesEquiv v)) := ⟨(primesEquiv v).property⟩
  let : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  let a := (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  let b := (adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
  have : Finite (ResidueField (v.adicCompletionIntegers ℚ)) :=
    Nat.finite_of_card_ne_zero (by
      rw [GaussianFoundations.SlidingFunctions.Elliptic.card_residue]
      exact (GaussianFoundations.SlidingFunctions.Elliptic.one_lt_norm v).ne_bot)
  have hb : (E.baseChange (v.adicCompletion ℚ)).map b.toRingHom =
      E.baseChange (Padic (primesEquiv v)) := by
    ext1 <;> exact (adicCompletion.padicEquiv v).commutes _
  have ha := HWPoint.local_factor a b (fun _ => rfl) (E.baseChange (v.adicCompletion ℚ))
  rw [hb] at ha
  exact ha.symm.trans (factor_eq E (primesEquiv v))

theorem series_eq [E.IsElliptic] : E.LSeries = series E := by
  funext s
  unfold WeierstrassCurve.LSeries series
  rw [coefficients_eq E]

theorem rational_euler [E.IsElliptic] (s : ℂ) (hs : 3/2 < s.re) :
    HasProd (lf E s) (E.LSeries s) := by
  rw [series_eq E]
  exact (euler E s hs).2

end
end HWEuler.Rational

namespace HWEuler
noncomputable section
open Rational

theorem rational_iff (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ) :
    (∀ s : ℂ, 3/2 < s.re → HasProd (Rational.lf E s) (L s)) ↔
      ∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s := by
  constructor
  · exact fun h s hs => (h s hs).unique (Rational.rational_euler E s hs)
  · intro h s hs
    rw [h s hs]
    exact Rational.rational_euler E s hs

theorem rational_euler (E : WeierstrassCurve ℚ) [E.IsElliptic] (s : ℂ) (hs : 3/2 < s.re) :
    HasProd (fun p : Nat.Primes =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let P := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (P.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹)
      (E.LSeries s) :=
  Rational.rational_euler E s hs

theorem rational_continuation_iff (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ) :
    (Differentiable ℂ L ∧ ∀ s : ℂ, 3/2 < s.re → HasProd (Rational.lf E s) (L s)) ↔
      (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s := by
  rw [rational_iff]
  exact and_congr ⟨fun h z => h.analyticAt z, fun h z => (h z).differentiableAt⟩ Iff.rfl

end
end HWEuler

noncomputable section
namespace HWLink
open Filter Topology

def stripTarget : Prop := by
  classical
  exact
    let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    ∀ s : ℂ, 1 < s.re → s.re ≤ 3/2 → L s ≠ 0

def rationalCritical : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ F : ℂ → ℂ,
    (∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) ∧
    DifferentiableOn ℂ F {s | 1 / 2 < s.re} ∧
    ∀ s : ℂ, 1 / 2 < s.re → F s = 0 → s.re = 1

theorem strip_of_rationalCritical (h : rationalCritical) : stripTarget := by
  intro E he L hL s hs _hu
  obtain ⟨F, hf, hd, hz⟩ := h E
  have hmatch (z : ℂ) (h : 3 / 2 < z.re) : L z = F z :=
    ((hL.2 z h).unique (HWEuler.rational_euler E z h)).trans (hf z h).symm
  let U := {z : ℂ | 1 / 2 < z.re}
  have c : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear (1 / 2)
  have A : AnalyticOnNhd ℂ L U := fun z _ => hL.1.analyticAt z
  have e : Set.EqOn L F U := by
    apply A.eqOn_of_preconnected_of_eventuallyEq
      (hd.analyticOnNhd (Complex.isOpen_re_gt _)) c.isPreconnected (z₀ := 2)
    · norm_num [U]
    · have h₂ : (2 : ℂ) ∈ {z : ℂ | 3 / 2 < z.re} := by norm_num
      filter_upwards [(Complex.isOpen_re_gt _).mem_nhds h₂] with z hz
      exact hmatch z hz
  have hsu : 1 / 2 < s.re := by linarith
  intro h₀
  exact hs.ne' (hz s hsu ((e hsu).symm.trans h₀))

end HWLink
end
end

