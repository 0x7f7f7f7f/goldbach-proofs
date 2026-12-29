import Mathlib

namespace Conjectures.LanglandsBridges.SymmetricConeConormal_aux

open MvPolynomial

noncomputable section

abbrev P (R : Type) [CommRing R] := MvPolynomial (Fin 6) R
abbrev S (R : Type) [CommRing R] := MvPolynomial (Fin 3) R

variable {R : Type} [CommRing R]

def g₀ : P R := X 1 * X 2 - X 5 ^ 2
def g₁ : P R := X 0 * X 2 - X 4 ^ 2
def g₂ : P R := X 0 * X 1 - X 3 ^ 2
def g₃ : P R := X 4 * X 5 - X 2 * X 3
def g₄ : P R := X 3 * X 5 - X 1 * X 4
def g₅ : P R := X 3 * X 4 - X 0 * X 5

def det : P R :=
  X 0 * X 1 * X 2 + 2 * X 3 * X 4 * X 5 - X 0 * X 5 ^ 2 - X 1 * X 4 ^ 2 - X 2 * X 3 ^ 2

def cone (R : Type) [CommRing R] : Ideal (P R) :=
  Ideal.span {g₀, g₁, g₂, g₃, g₄, g₅}

def ver : P R →ₐ[R] S R :=
  aeval ![X 0 ^ 2, X 1 ^ 2, X 2 ^ 2, X 0 * X 1, X 0 * X 2, X 1 * X 2]

def diag : S R →ₐ[R] P R := aeval ![X 0, X 1, X 2]

theorem ver_diag (p : S R) : ver (diag p) = expand 2 p := by
  have h : (ver (R := R)).comp diag = expand 2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ver, diag, expand_X]
  exact DFunLike.congr_fun h p

theorem ver_zero {p : P R} (hp : p ∈ cone R) : ver p = 0 := by
  suffices cone R ≤ RingHom.ker (ver (R := R)) from this hp
  rw [cone, Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    change ver _ = (0 : S R) <;>
    simp [ver, g₀, g₁, g₂, g₃, g₄, g₅] <;> ring

-- The four parity classes are separated by the three coordinate reflections.
theorem separate {T : Type} [CommRing T] (h₂ : IsUnit (2 : T)) {a b c d : T}
    (h : a + b + c + d = 0) (hx : a + -b + -c + d = 0)
    (hy : a + -b + c + -d = 0) (hz : a + b + -c + -d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply (h₂.mul h₂).mul_right_eq_zero.mp
  · linear_combination h + hx + hy + hz
  · linear_combination h - hx - hy + hz
  · linear_combination h - hx + hy - hz
  · linear_combination h + hx - hy - hz

def flipVar (i : Fin 3) : S R →ₐ[R] S R :=
  aeval fun j => if j = i then -X j else X j

theorem flip_expand (i : Fin 3) (p : S R) : flipVar i (expand 2 p) = expand 2 p := by
  have h : (flipVar (R := R) i).comp (expand 2) = expand 2 := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i <;> simp [flipVar, hj, expand_X]
  exact DFunLike.congr_fun h p

theorem cancel_pair {p : S R} {i j : Fin 3} (h : p * (X i * X j) = 0) : p = 0 := by
  apply (X_mul_cancel_right_iff (i := i)).mp
  apply (X_mul_cancel_right_iff (i := j)).mp
  rw [zero_mul, zero_mul, mul_assoc, h]

theorem independent (h₂ : IsUnit (2 : R)) {a b c d : S R}
    (h : expand 2 a + expand 2 b * (X 0 * X 1) + expand 2 c * (X 0 * X 2) +
      expand 2 d * (X 1 * X 2) = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hu : IsUnit (2 : S R) := by simpa only [map_ofNat] using h₂.map (C : R →+* S R)
  have refl (i : Fin 3) := congrArg (flipVar (R := R) i) h
  have hx := refl 0
  have hy := refl 1
  have hz := refl 2
  simp only [map_add, map_mul, flip_expand, map_zero] at hx hy hz
  simp [flipVar] at hx hy hz
  obtain ⟨ha, hb, hc, hd⟩ := separate hu h hx hy hz
  exact ⟨(expand_eq_zero (by decide : 0 < 2)).mp ha,
    (expand_eq_zero (by decide : 0 < 2)).mp (cancel_pair hb),
    (expand_eq_zero (by decide : 0 < 2)).mp (cancel_pair hc),
    (expand_eq_zero (by decide : 0 < 2)).mp (cancel_pair hd)⟩

def normal (a b c d : S R) : P R :=
  diag a + diag b * X 3 + diag c * X 4 + diag d * X 5

theorem diag_X (i : Fin 3) : diag (X i : S R) = ![X 0, X 1, X 2] i := aeval_X _ _

section
variable {T : Type} [CommRing T] (f : P R →+* T)

theorem normal_diag (a b c d : S R) (i : Fin 3) (j : Fin 6)
    (h : diag (X i : S R) = X j) :
    f (normal a b c d * X j) =
      f (normal (a * X i) (b * X i) (c * X i) (d * X i)) := by
  simp only [normal, map_add, map_mul, h]
  ring

theorem normal_u (a b c d : S R) (h₂ : f g₂ = 0) (h₄ : f g₄ = 0) (h₅ : f g₅ = 0) :
    f (normal a b c d * X 3) =
      f (normal (b * X 0 * X 1) a (d * X 1) (c * X 0)) := by
  simp only [g₂, g₄, g₅, map_sub, map_mul, map_pow] at h₂ h₄ h₅
  simp [normal, diag_X]
  linear_combination - f (diag b) * h₂ + f (diag d) * h₄ + f (diag c) * h₅

theorem normal_v (a b c d : S R) (h₁ : f g₁ = 0) (h₃ : f g₃ = 0) (h₅ : f g₅ = 0) :
    f (normal a b c d * X 4) =
      f (normal (c * X 0 * X 2) (d * X 2) a (b * X 0)) := by
  simp only [g₁, g₃, g₅, map_sub, map_mul, map_pow] at h₁ h₃ h₅
  simp [normal, diag_X]
  linear_combination - f (diag c) * h₁ + f (diag d) * h₃ + f (diag b) * h₅

theorem normal_w (a b c d : S R) (h₀ : f g₀ = 0) (h₃ : f g₃ = 0) (h₄ : f g₄ = 0) :
    f (normal a b c d * X 5) =
      f (normal (d * X 1 * X 2) (c * X 2) (b * X 1) a) := by
  simp only [g₀, g₃, g₄, map_sub, map_mul, map_pow] at h₀ h₃ h₄
  simp [normal, diag_X]
  linear_combination - f (diag d) * h₀ + f (diag c) * h₃ + f (diag b) * h₄

-- Multiplication by one variable preserves the span of 1, u, v, w.
theorem reduce_normal (hf : ∀ p ∈ cone R, f p = 0) (p : P R) :
    ∃ a b c d : S R, f p = f (normal a b c d) := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 0, 0, 0, by simp [normal, diag, algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨a, b, c, d, ha⟩ := hp
    obtain ⟨e, i, j, k, he⟩ := hq
    refine ⟨a + e, b + i, c + j, d + k, ?_⟩
    rw [map_add, ha, he]
    simp only [normal, map_add, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨a, b, c, d, ha⟩ := hp
    rw [map_mul, ha, ← map_mul]
    fin_cases i
    · exact ⟨_, _, _, _, normal_diag f a b c d 0 0 (by simp [diag])⟩
    · exact ⟨_, _, _, _, normal_diag f a b c d 1 1 (by simp [diag])⟩
    · exact ⟨_, _, _, _, normal_diag f a b c d 2 2 (by simp [diag])⟩
    · refine ⟨_, _, _, _, normal_u f a b c d (hf _ ?_) (hf _ ?_) (hf _ ?_)⟩ <;>
        apply Ideal.subset_span <;> simp
    · refine ⟨_, _, _, _, normal_v f a b c d (hf _ ?_) (hf _ ?_) (hf _ ?_)⟩ <;>
        apply Ideal.subset_span <;> simp
    · refine ⟨_, _, _, _, normal_w f a b c d (hf _ ?_) (hf _ ?_) (hf _ ?_)⟩ <;>
        apply Ideal.subset_span <;> simp

end

theorem mem_cone (h₂ : IsUnit (2 : R)) {p : P R} (hp : ver p = 0) : p ∈ cone R := by
  obtain ⟨a, b, c, d, h⟩ := reduce_normal (Ideal.Quotient.mk (cone R))
    (fun _ hq => Ideal.Quotient.eq_zero_iff_mem.mpr hq) p
  have hn := Ideal.Quotient.eq.mp h
  have hz := ver_zero hn
  rw [map_sub, hp, zero_sub, neg_eq_zero] at hz
  simp only [normal, map_add, map_mul, ver_diag] at hz
  simp [ver] at hz
  obtain ⟨rfl, rfl, rfl, rfl⟩ := independent h₂ hz
  simpa [normal] using hn

theorem mem₀ : g₀ ∈ cone R := Ideal.subset_span (by simp)
theorem mem₁ : g₁ ∈ cone R := Ideal.subset_span (by simp)
theorem mem₂ : g₂ ∈ cone R := Ideal.subset_span (by simp)
theorem mem₃ : g₃ ∈ cone R := Ideal.subset_span (by simp)
theorem mem₄ : g₄ ∈ cone R := Ideal.subset_span (by simp)
theorem mem₅ : g₅ ∈ cone R := Ideal.subset_span (by simp)

def target (R : Type) [CommRing R] : Ideal (P R) :=
  Ideal.span {det} ⊔ cone R ^ 2

theorem in_target {p : P R} : p ∈ target R ↔ ∃ k : P R, p - k * det ∈ cone R ^ 2 := by
  rw [target, Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨k, q, hq, rfl⟩
    exact ⟨k, by simpa using hq⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, _, hk, by ring⟩

theorem det_mem : det ∈ cone R := by
  have e : (det : P R) = X 0 * g₀ + X 3 * g₃ + X 4 * g₄ := by
    unfold det g₀ g₃ g₄
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ mem₀)
    (Ideal.mul_mem_left _ _ mem₃)) (Ideal.mul_mem_left _ _ mem₄)

theorem deriv_det (i : Fin 6) : pderiv i (det : P R) ∈ cone R := by
  have htwo (j : Fin 6) : pderiv j (2 : P R) = 0 := by
    rw [← one_add_one_eq_two, map_add, pderiv_one, zero_add]
  have h : pderiv i (det : P R) = ![g₀, g₁, g₂, 2 * g₃, 2 * g₄, 2 * g₅] i := by
    fin_cases i <;>
      simp [det, g₀, g₁, g₂, g₃, g₄, g₅, htwo, pderiv_X] <;> ring
  rw [h]
  fin_cases i
  · exact mem₀
  · exact mem₁
  · exact mem₂
  · exact Ideal.mul_mem_left _ 2 mem₃
  · exact Ideal.mul_mem_left _ 2 mem₄
  · exact Ideal.mul_mem_left _ 2 mem₅

theorem deriv_square {p : P R} (hp : p ∈ cone R ^ 2) (i : Fin 6) :
    pderiv i p ∈ cone R := by
  rw [pow_two] at hp
  refine Submodule.mul_induction_on (C := fun q => pderiv i q ∈ cone R) hp ?_ ?_
  · intro m hm n hn
    rw [pderiv_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hn) (Ideal.mul_mem_right _ _ hm)
  · intro x y hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy

theorem backward {p : P R} (hp : p ∈ target R) :
    p ∈ cone R ∧ ∀ i : Fin 6, pderiv i p ∈ cone R := by
  obtain ⟨k, q, hq, rfl⟩ := Ideal.mem_span_singleton_sup.mp hp
  refine ⟨Ideal.add_mem _ (Ideal.mul_mem_left _ k det_mem)
    (Ideal.pow_le_self (by decide : 2 ≠ 0) hq), fun i => ?_⟩
  rw [map_add, pderiv_mul]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ det_mem)
    (Ideal.mul_mem_left _ _ (deriv_det i))) (deriv_square hq i)

def comb (a b c d e f : P R) : P R :=
  a * g₀ + (b * g₁ + (c * g₂ + (d * g₃ + (e * g₄ + f * g₅))))

theorem represent {p : P R} (hp : p ∈ cone R) :
    ∃ a b c d e f : P R, p = comb a b c d e f := by
  obtain ⟨a, _, ha, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨b, _, hb, rfl⟩ := Ideal.mem_span_insert.mp ha
  obtain ⟨c, _, hc, rfl⟩ := Ideal.mem_span_insert.mp hb
  obtain ⟨d, _, hd, rfl⟩ := Ideal.mem_span_insert.mp hc
  obtain ⟨e, _, he, rfl⟩ := Ideal.mem_span_insert.mp hd
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.mp he
  exact ⟨a, b, c, d, e, f, rfl⟩

theorem deriv_prod (i : Fin 6) (p : P R) {q : P R} (hq : q ∈ cone R) :
    ver (pderiv i (p * q)) = ver p * ver (pderiv i q) := by
  rw [pderiv_mul, map_add, map_mul, ver_zero hq, mul_zero, zero_add, map_mul]

def relation (i j : Fin 3) (a b d : S R) : Prop :=
  a * X j ^ 2 + (b * X i ^ 2 + d * -(X i * X j)) = 0

-- Only the three derivatives in the diagonal directions are needed here.
theorem equations {a b c d e f : P R}
    (h : ∀ i : Fin 6, pderiv i (comb a b c d e f) ∈ cone R) :
    relation 1 2 (ver b) (ver c) (ver f) ∧
    relation 0 2 (ver a) (ver c) (ver e) ∧
    relation 0 1 (ver a) (ver b) (ver d) := by
  have eqn (i : Fin 6) := ver_zero (h i)
  simp only [comb, map_add, deriv_prod _ _ mem₀, deriv_prod _ _ mem₁, deriv_prod _ _ mem₂,
    deriv_prod _ _ mem₃, deriv_prod _ _ mem₄, deriv_prod _ _ mem₅] at eqn
  refine ⟨?_, ?_, ?_⟩
  · simpa [relation, g₀, g₁, g₂, g₃, g₄, g₅, ver, pderiv_X] using eqn 0
  · simpa [relation, g₀, g₁, g₂, g₃, g₄, g₅, ver, pderiv_X] using eqn 1
  · simpa [relation, g₀, g₁, g₂, g₃, g₄, g₅, ver, pderiv_X] using eqn 2

def cut (i : Fin 3) : S R →ₐ[R] S R := aeval fun j => if j = i then 0 else X j

theorem restrict_relation {i j : Fin 3} (hij : i ≠ j) {a b d : S R}
    (h : relation i j a b d) : cut i a = 0 ∧ cut j b = 0 := by
  unfold relation at h
  constructor
  · apply cancel_pair (i := j) (j := j)
    simpa [cut, hij.symm, pow_two] using congrArg (cut (R := R) i) h
  · apply cancel_pair (i := i) (j := i)
    simpa [cut, hij, pow_two] using congrArg (cut (R := R) j) h

theorem off_relation {i j : Fin 3} {d : S R} (h : relation i j 0 0 d) : d = 0 := by
  apply cancel_pair (i := i) (j := j)
  simpa [relation] using h

-- Modulo the target ideal, first eliminate the diagonal cofactors.
def middle (R : Type) [CommRing R] : Ideal (P R) :=
  Ideal.span {g₃, g₄, g₅} ⊔ target R

theorem square_term {p q : P R} (hp : p ∈ cone R) (hq : q ∈ cone R) :
    p * q ∈ target R := by
  apply Ideal.mem_sup_right
  rw [pow_two]
  exact Ideal.mul_mem_mul hp hq

theorem middle_det : det ∈ middle R :=
  Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

theorem middle₃ : g₃ ∈ middle R := Ideal.mem_sup_left (Ideal.subset_span (by simp))
theorem middle₄ : g₄ ∈ middle R := Ideal.mem_sup_left (Ideal.subset_span (by simp))
theorem middle₅ : g₅ ∈ middle R := Ideal.mem_sup_left (Ideal.subset_span (by simp))

theorem row_identity {p q r s : P R} (a b : P R)
    (hq : q ∈ middle R) (hr : r ∈ middle R) (hs : s ∈ middle R)
    (h : p = q - a * r - b * s) : p ∈ middle R := by
  rw [h]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ hq (Ideal.mul_mem_left _ _ hr))
    (Ideal.mul_mem_left _ _ hs)

def row_condition (i : Fin 3) (g : P R) : Prop :=
  ∀ k : Fin 6, cut i (ver (X k : P R)) = ver (X k) ∨
    (cut i (ver (X k : P R)) = 0 ∧ X k * g ∈ middle R)

-- Each row of the matrix times its adjugate is a row of the scalar determinant.
theorem row₀ : row_condition 0 (g₀ : P R) := by
  intro k
  fin_cases k
  · refine Or.inr ⟨by simp [cut, ver], ?_⟩
    change X 0 * g₀ ∈ middle R
    apply row_identity (X 3) (X 4) middle_det middle₃ middle₄
    unfold g₀ det g₃ g₄
    ring
  · left; simp [cut, ver]
  · left; simp [cut, ver]
  · refine Or.inr ⟨by simp [cut, ver], ?_⟩
    change X 3 * g₀ ∈ middle R
    apply row_identity (X 1) (X 5) (zero_mem _) middle₃ middle₄
    unfold g₀ g₃ g₄
    ring
  · refine Or.inr ⟨by simp [cut, ver], ?_⟩
    change X 4 * g₀ ∈ middle R
    apply row_identity (X 5) (X 2) (zero_mem _) middle₃ middle₄
    unfold g₀ g₃ g₄
    ring
  · left; simp [cut, ver]

theorem row₁ : row_condition 1 (g₁ : P R) := by
  intro k
  fin_cases k
  · left; simp [cut, ver]
  · refine Or.inr ⟨by simp [cut, ver], ?_⟩
    change X 1 * g₁ ∈ middle R
    apply row_identity (X 3) (X 5) middle_det middle₃ middle₅
    unfold g₁ det g₃ g₅
    ring
  · left; simp [cut, ver]
  · refine Or.inr ⟨by simp [cut, ver], ?_⟩
    change X 3 * g₁ ∈ middle R
    apply row_identity (X 0) (X 4) (zero_mem _) middle₃ middle₅
    unfold g₁ g₃ g₅
    ring
  · left; simp [cut, ver]
  · refine Or.inr ⟨by simp [cut, ver], ?_⟩
    change X 5 * g₁ ∈ middle R
    apply row_identity (X 4) (X 2) (zero_mem _) middle₃ middle₅
    unfold g₁ g₃ g₅
    ring

theorem row₂ : row_condition 2 (g₂ : P R) := by
  intro k
  fin_cases k
  · left; simp [cut, ver]
  · left; simp [cut, ver]
  · refine Or.inr ⟨by simp [cut, ver], ?_⟩
    change X 2 * g₂ ∈ middle R
    apply row_identity (X 4) (X 5) middle_det middle₄ middle₅
    unfold g₂ det g₄ g₅
    ring
  · left; simp [cut, ver]
  · refine Or.inr ⟨by simp [cut, ver], ?_⟩
    change X 4 * g₂ ∈ middle R
    apply row_identity (X 0) (X 3) (zero_mem _) middle₄ middle₅
    unfold g₂ g₄ g₅
    ring
  · refine Or.inr ⟨by simp [cut, ver], ?_⟩
    change X 5 * g₂ ∈ middle R
    apply row_identity (X 3) (X 1) (zero_mem _) middle₄ middle₅
    unfold g₂ g₄ g₅
    ring

-- Lift restriction to a coordinate plane while keeping the cofactor product
-- unchanged modulo the intermediate ideal.
theorem lift_cut {i : Fin 3} {g : P R} (h : row_condition i g) (p : P R) :
    ∃ q : P R, ver q = cut i (ver p) ∧ (p - q) * g ∈ middle R := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, by simp [ver, cut, algebraMap_eq], by simp⟩
  | add p r hp hr =>
    obtain ⟨q, hq, hpg⟩ := hp
    obtain ⟨s, hs, hrg⟩ := hr
    refine ⟨q + s, by rw [map_add, hq, hs, map_add, map_add], ?_⟩
    rw [show (p + r - (q + s)) * g = (p - q) * g + (r - s) * g by ring]
    exact Ideal.add_mem _ hpg hrg
  | mul_X p k hp =>
    rcases h k with hk | ⟨hk, hkg⟩
    · obtain ⟨q, hq, hpg⟩ := hp
      refine ⟨q * X k, by rw [map_mul, hq, map_mul, map_mul, hk], ?_⟩
      rw [← sub_mul, mul_right_comm]
      exact Ideal.mul_mem_right _ _ hpg
    · refine ⟨0, by rw [map_zero, map_mul, map_mul, hk, mul_zero], ?_⟩
      rw [sub_zero, mul_assoc]
      exact Ideal.mul_mem_left _ _ hkg

theorem diagonal_term (h₂ : IsUnit (2 : R)) {i : Fin 3} {p g : P R}
    (h : row_condition i g) (hg : g ∈ cone R) (hp : cut i (ver p) = 0) :
    p * g ∈ middle R := by
  obtain ⟨q, hq, hpg⟩ := lift_cut h p
  have hqg : q * g ∈ middle R :=
    Ideal.mem_sup_right (square_term (mem_cone h₂ (hq.trans hp)) hg)
  rw [sub_mul] at hpg
  exact (sub_add_cancel (p * g) (q * g)) ▸ Ideal.add_mem _ hpg hqg

theorem eliminate_diagonal (h₂ : IsUnit (2 : R)) {p : P R}
    (hp : p ∈ cone R) (hd : ∀ i : Fin 6, pderiv i p ∈ cone R) : p ∈ middle R := by
  obtain ⟨a, b, c, d, e, f, rfl⟩ := represent hp
  obtain ⟨hbc, _, hab⟩ := equations hd
  obtain ⟨ha, hb⟩ := restrict_relation (by decide) hab
  have hc := (restrict_relation (by decide) hbc).2
  exact Ideal.add_mem _ (diagonal_term h₂ row₀ mem₀ ha)
    (Ideal.add_mem _ (diagonal_term h₂ row₁ mem₁ hb)
      (Ideal.add_mem _ (diagonal_term h₂ row₂ mem₂ hc)
        (Ideal.add_mem _ (Ideal.mul_mem_left _ d middle₃)
          (Ideal.add_mem _ (Ideal.mul_mem_left _ e middle₄) (Ideal.mul_mem_left _ f middle₅)))))

theorem eliminate_off (h₂ : IsUnit (2 : R)) {p : P R}
    (hp : p ∈ Ideal.span {g₃, g₄, g₅}) (hd : ∀ i : Fin 6, pderiv i p ∈ cone R) :
    p ∈ target R := by
  obtain ⟨d, _, hd₁, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨e, _, he, rfl⟩ := Ideal.mem_span_insert.mp hd₁
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.mp he
  have hd' : ∀ i : Fin 6, pderiv i (comb 0 0 0 d e f) ∈ cone R := by
    simpa only [comb, zero_mul, zero_add] using hd
  obtain ⟨hf, he, hd⟩ := equations hd'
  simp only [map_zero] at hf he hd
  exact Ideal.add_mem _ (square_term (mem_cone h₂ (off_relation hd)) mem₃)
    (Ideal.add_mem _ (square_term (mem_cone h₂ (off_relation he)) mem₄)
      (square_term (mem_cone h₂ (off_relation hf)) mem₅))

theorem forward (h₂ : IsUnit (2 : R)) {p : P R}
    (hp : p ∈ cone R) (hd : ∀ i : Fin 6, pderiv i p ∈ cone R) : p ∈ target R := by
  have hm := eliminate_diagonal h₂ hp hd
  obtain ⟨q, hq, r, hr, rfl⟩ := Submodule.mem_sup.mp hm
  refine Ideal.add_mem _ (eliminate_off h₂ hq ?_) hr
  intro i
  have h := hd i
  rw [map_add] at h
  simpa only [add_sub_cancel_right] using (cone R).sub_mem h ((backward hr).2 i)

end

end Conjectures.LanglandsBridges.SymmetricConeConormal_aux

open Conjectures.LanglandsBridges.SymmetricConeConormal_aux

theorem Conjectures.LanglandsBridges.SymmetricConeConormal : (by
  classical
  exact
    ∀ (R : Type) [CommRing R], IsUnit (2 : R) →
      let X : Fin 6 → MvPolynomial (Fin 6) R := MvPolynomial.X
      let a := X 0
      let b := X 1
      let c := X 2
      let u := X 3
      let v := X 4
      let w := X 5
      let D := a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2
      let I : Ideal (MvPolynomial (Fin 6) R) :=
        Ideal.span {b * c - w ^ 2, a * c - v ^ 2, a * b - u ^ 2,
                    v * w - c * u, u * w - b * v, u * v - a * w}
      ∀ F : MvPolynomial (Fin 6) R,
        ((F ∈ I ∧ ∀ i : Fin 6, MvPolynomial.pderiv i F ∈ I) ↔
          ∃ C : MvPolynomial (Fin 6) R, F - C * D ∈ I ^ 2)) := by
  intro R _ h₂
  dsimp only
  intro F
  change (F ∈ cone R ∧ ∀ i : Fin 6, MvPolynomial.pderiv i F ∈ cone R) ↔
    ∃ k : P R, F - k * det ∈ cone R ^ 2
  rw [← in_target]
  exact ⟨fun h => forward h₂ h.1 h.2, backward⟩
