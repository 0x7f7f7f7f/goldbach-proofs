import Mathlib

/- Source. Jihao Liu, Global Langlands reciprocity and functoriality over function fields, liuxiv:2612.0205v2, Proposition 4.7(5)(a)–(d), pp. 37–38. The complete classical comparison, including pinned exchange, descent, unramified and Whittaker data, and the matching excursion spaces. https://jihaoliu.org/abs/2612.0205v2/
   Polynomial correction, the pinned isometry and the descent argument. -/

section

open Polynomial

/-- A Newton step for the inverse square root makes the new error divisible
by the square of the old one. This works directly in the polynomial ring. -/
private theorem polyDoubleError {k : Type} [Field k] [CharZero k] (Q : k[X]) :
    ∃ P : k[X], (1 - X * Q ^ 2) ^ 2 ∣ 1 - X * P ^ 2 := by
  let t : k[X] := C (2 : k)⁻¹
  have ht : 2 * t = 1 := by
    have h := congrArg (C : k →+* k[X]) (mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0))
    simpa only [map_mul, map_ofNat, map_one] using h
  let E := 1 - X * Q ^ 2
  refine ⟨Q + t * Q * E, 1 - X * (t * Q) ^ 2, ?_⟩
  calc
    _ = E - (2 * t) * (X * Q ^ 2) * E - X * (t * Q) ^ 2 * E ^ 2 := by unfold E; ring
    _ = _ := by rw [ht]; unfold E; ring

/-- Retain the congruence modulo q while also solving it at a. If a is
already a root of q, no interpolation is needed. -/
private theorem polyInterpolate {k : Type} [Field k] [IsAlgClosed k] (q Q : k[X])
    (a : k) (ha : a ≠ 0) (hQ : q ∣ 1 - X * Q ^ 2) :
    ∃ U : k[X], (X - C a) ∣ 1 - X * U ^ 2 ∧ q ∣ 1 - X * U ^ 2 := by
  by_cases hq : eval a q = 0
  · exact ⟨Q, (dvd_iff_isRoot.mpr hq).trans hQ, hQ⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 2)
  let c := (u - eval a Q) / eval a q
  refine ⟨Q + C c * q, dvd_iff_isRoot.mpr ?_, ?_⟩
  · change eval a (1 - X * (Q + C c * q) ^ 2) = 0
    have he : eval a Q + c * eval a q = u := by
      unfold c
      rw [div_mul_cancel₀ _ hq, add_sub_cancel]
    rw [eval_sub, eval_one, eval_mul, eval_X, eval_pow, eval_add, eval_mul, eval_C, he,
      hu, mul_inv_cancel₀ ha, sub_self]
  · obtain ⟨b, hb⟩ := hQ
    refine ⟨b - X * (2 * Q * C c + q * C c ^ 2), ?_⟩
    rw [mul_sub, ← hb]
    ring

/-- Peel off one linear factor at a time. Squaring the simultaneous error
also handles a repeated factor without a coprimality condition. -/
private theorem polySolveMod {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (p : k[X]) (hp : eval 0 p ≠ 0) : ∃ P : k[X], p ∣ 1 - X * P ^ 2 := by
  induction he : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hn : n = 0
    · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp (he.trans hn)
      rw [eval_C] at hp
      exact ⟨0, (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hp)).dvd⟩
    have hpos : 0 < p.natDegree := by omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p
      (natDegree_pos_iff_degree_pos.mp hpos).ne'
    have ha0 : a ≠ 0 := by
      intro h
      subst a
      exact hp ha
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha
    rw [hq, eval_mul] at hp
    have heq := right_ne_zero_of_mul hp
    have hq0 : q ≠ 0 := fun h => heq (h ▸ eval_zero)
    rw [hq, natDegree_mul (X_sub_C_ne_zero a) hq0, natDegree_X_sub_C] at he
    obtain ⟨Q, hQ⟩ := ih q.natDegree (by omega) q heq rfl
    obtain ⟨U, hU₁, hU₂⟩ := polyInterpolate q Q a ha0 hQ
    obtain ⟨P, hP⟩ := polyDoubleError U
    rw [hq]
    exact ⟨P, dvd_trans (mul_dvd_mul hU₁ hU₂) (by rw [← pow_two]; exact hP)⟩

private theorem invSqrtPolynomial {k R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Ring R] [Algebra k R] [FiniteDimensional k R] (D : R) (hD : IsUnit D) :
    ∃ P : Polynomial k, D * (Polynomial.aeval D P)^2 = 1 := by
  have hmin : eval 0 (minpoly k D) ≠ 0 := by
    intro h0
    rw [← coeff_zero_eq_eval_zero] at h0
    obtain ⟨q, hq⟩ := X_dvd_iff.mpr h0
    have hn := minpoly.ne_zero (IsIntegral.of_finite k D)
    rw [hq] at hn
    have hne := right_ne_zero_of_mul hn
    have he := minpoly.aeval k D
    rw [hq, map_mul, aeval_X, hD.mul_right_eq_zero] at he
    have hle := natDegree_le_of_dvd (minpoly.dvd k D he) hne
    rw [hq, natDegree_mul X_ne_zero hne, natDegree_X] at hle
    omega
  obtain ⟨P, hP⟩ := polySolveMod _ hmin
  have h := aeval_dvd D hP
  rw [minpoly.aeval, map_sub, map_one, map_mul, aeval_X, map_pow, zero_dvd_iff,
    sub_eq_zero] at h
  exact ⟨P, h.symm⟩

end

private theorem matrixPolySelf {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    (D B : Matrix ι ι k) (hD : D.transpose * B = B * D) (P : Polynomial k) :
    (Polynomial.aeval D P).transpose * B = B * Polynomial.aeval D P := by
  have ht (n : ℕ) : (D ^ n).transpose * B = B * D ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.transpose_mul, mul_assoc, ih, ← mul_assoc, hD,
        mul_assoc, ← pow_succ', pow_succ]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.transpose_add, add_mul, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.transpose_smul, smul_mul_assoc, ht, mul_smul_comm]

private theorem matrixPolyComm {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    {D X : Matrix ι ι k} (h : Commute D X) (P : Polynomial k) :
    Commute (Polynomial.aeval D P) X := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact (show Commute (algebraMap k (Matrix ι ι k) a) X from Algebra.commutes a X).mul_left (h.pow_left n)

private theorem matrixIsometryDet {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    {B x : Matrix ι ι k} (hB : IsUnit B) (hx : x.transpose * B * x = B) :
    x.det = 1 ∨ x.det = -1 := by
  have h := congrArg Matrix.det hx
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  apply sq_eq_one_iff.mp
  apply ((Matrix.isUnit_iff_isUnit_det B).mp hB).mul_left_cancel
  rw [sq, ← mul_assoc, mul_comm B.det, h, mul_one]

private theorem comparisonBase : (by
  classical
  exact
    (∀ (k Γ : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Γ]
      (ι : Type) [Fintype ι] [DecidableEq ι] (alt : Bool),
      let n := Fintype.card ι
      let M := Matrix ι ι k
      ∀ (B : M) (χ : Γ →* kˣ) (σ τ : Γ →* M) (u : M),
        let iso := fun x : M => x.transpose * B * x = B
        let proper := fun x : M => iso x ∧ (alt = false → x.det = 1)
        let conjugates := fun (x : M) (r : Γ → M) =>
          IsUnit x ∧ ∀ g, x * r g = τ g * x
        let admissible := fun r : Γ → M =>
          ∀ g, (r g).transpose * B * r g = (χ g : k) • B
        let good := fun r : Γ → M => ∃ x : M, proper x ∧ conjugates x r
        IsUnit B → B.transpose = (if alt then -B else B) →
        admissible σ → admissible τ → conjugates u σ →
        let D := B⁻¹ * (u.transpose * B * u)
        (IsUnit D ∧ D.transpose * B = B * D ∧ ∀ g, Commute D (σ g)) ∧
        (∃ P : Polynomial k,
          let C := Polynomial.aeval D P
          D * C^2 = 1 ∧ iso (u*C) ∧ conjugates (u*C) σ) ∧
        ((alt = true ∨ Odd n) → good σ) ∧
        (alt = false → Even n → 4 ≤ n →
          ∀ w : M, w*w = 1 → w.det = -1 → iso w →
            good σ ∨ good (fun g => w * σ g * w)))) := by
  classical
  intro k Γ _ _ _ _ ι _ _ alt n M B χ σ τ u iso proper conjugates admissible good
    hB hBt hσ hτ hu D
  have hBD : B * D = u.transpose * B * u := by
    unfold D
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB), one_mul]
  have hd : IsUnit D :=
    (Matrix.isUnit_nonsing_inv_iff.mpr hB).mul
      ((((Matrix.isUnit_transpose u).mpr hu.1).mul hB).mul hu.1)
  have hself : D.transpose * B = B * D := by
    have he := congrArg Matrix.transpose hBD
    rw [Matrix.transpose_mul B D, Matrix.transpose_mul (u.transpose * B) u,
      Matrix.transpose_mul u.transpose B, Matrix.transpose_transpose, hBt] at he
    rw [hBD]
    cases alt <;> simpa [mul_assoc] using he
  have hc (g : Γ) : Commute D (σ g) := by
    have hg : IsUnit (σ g) := (Group.isUnit g).map σ
    rw [commute_iff_eq]
    apply (((Matrix.isUnit_transpose _).mpr hg).mul hB).mul_left_cancel
    calc
      _ = (σ g).transpose * (B * D) * σ g := by simp only [mul_assoc]
      _ = (u * σ g).transpose * B * (u * σ g) := by
        rw [hBD, Matrix.transpose_mul]
        simp only [mul_assoc]
      _ = u.transpose * ((τ g).transpose * B * τ g) * u := by
        rw [hu.2, Matrix.transpose_mul]
        simp only [mul_assoc]
      _ = (χ g : k) • (B * D) := by
        rw [hτ, hBD, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [← mul_assoc ((σ g).transpose * B) (σ g) D, hσ, smul_mul_assoc]
  refine ⟨⟨hd, hself, hc⟩, ?_⟩
  obtain ⟨P, hP⟩ := invSqrtPolynomial (k := k) D hd
  let C := Polynomial.aeval D P
  have hC : D * C ^ 2 = 1 := hP
  have hCself : C.transpose * B = B * C := matrixPolySelf D B hself P
  have hCD : C * D = D * C := (matrixPolyComm (Commute.refl D) P).eq
  have hiso : iso (u * C) := by
    change (u * C).transpose * B * (u * C) = B
    calc
      _ = C.transpose * (u.transpose * B * u) * C := by
        rw [Matrix.transpose_mul]
        simp only [mul_assoc]
      _ = B * (D * C ^ 2) := by
        rw [← hBD, ← mul_assoc, hCself, mul_assoc B C, hCD, mul_assoc, sq, mul_assoc]
      _ = B := by rw [hC, mul_one]
  have hs := matrixIsometryDet hB (x := u * C) hiso
  have hconj : conjugates (u * C) σ := by
    constructor
    · rw [Matrix.isUnit_iff_isUnit_det]
      rcases hs with h | h <;> simp [h]
    · intro g
      have hCg : C * σ g = σ g * C := (matrixPolyComm (hc g) P).eq
      rw [mul_assoc, hCg, ← mul_assoc, hu.2, mul_assoc]
  refine ⟨⟨P, hC, hiso, hconj⟩, ?_, ?_⟩
  · rintro (halt | hodd)
    · exact ⟨u*C, ⟨hiso, by simp [halt]⟩, hconj⟩
    rcases hs with h | h
    · exact ⟨u*C, ⟨hiso, fun _ => h⟩, hconj⟩
    refine ⟨-(u*C), ⟨?_, ?_⟩, hconj.1.neg, ?_⟩
    · unfold iso
      rw [Matrix.transpose_neg, neg_mul, neg_mul_neg]
      exact hiso
    · intro _
      rw [Matrix.det_neg, hodd.neg_one_pow, h, neg_one_mul, neg_neg]
    · intro g
      rw [neg_mul, hconj.2, mul_neg]
  · intro _ _ _ w hw hdet hwiso
    rcases hs with h | h
    · exact Or.inl ⟨u*C, ⟨hiso, fun _ => h⟩, hconj⟩
    right
    refine ⟨u*C*w, ⟨?_, ?_⟩, hconj.1.mul (IsUnit.of_mul_eq_one w hw), ?_⟩
    · change (u * C * w).transpose * B * (u * C * w) = B
      rw [Matrix.transpose_mul]
      calc
        _ = w.transpose * ((u*C).transpose * B * (u*C)) * w := by simp only [mul_assoc]
        _ = B := by rw [show (u*C).transpose * B * (u*C) = B from hiso]; exact hwiso
    · intro _
      rw [Matrix.det_mul, h, hdet, neg_one_mul, neg_neg]
    · intro g
      change u * C * w * (w * σ g * w) = _
      rw [← mul_assoc, ← mul_assoc, mul_assoc (u*C) w w, hw, mul_one, hconj.2, mul_assoc]

/- Jihao Liu, liuxiv 2612.0205v2, Proposition 4.7(5), pp. 37–38.
   Exchange of the two terminal roots in the split coordinates. -/
private theorem pinCol {α k : Type} [Fintype α] [DecidableEq α] [Field k]
    (A : Matrix α α k) (f : α → α) :
    A * (1 : Matrix α α k).submatrix id f = A.submatrix id f :=
  Matrix.mul_submatrix_one (Equiv.refl α) f A

private theorem pinRow {α k : Type} [Fintype α] [DecidableEq α] [Field k]
    (A : Matrix α α k) (f : α → α) :
    (1 : Matrix α α k).submatrix f id * A = A.submatrix f id :=
  Matrix.one_submatrix_mul f (Equiv.refl α) A

private theorem pinSquare {α k : Type} [Fintype α] [DecidableEq α] [Field k]
    (f : α → α) (hf : Function.Involutive f) :
    (1 : Matrix α α k).submatrix id f * (1 : Matrix α α k).submatrix id f = 1 := by
  rw [pinCol]
  refine Matrix.ext fun i j => ?_
  change (1 : Matrix α α k) i (f (f j)) = _
  rw [hf j]

private theorem pinnedExchange : (by
  classical
  exact
    ∀ (m : ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
      let I := Fin (m+2)
      let J := Option (Fin (m+1))
      let B := I × Bool
      let r := Equiv.swap (none : J) (some (Fin.last m))
      let w := Equiv.swap (Fin.last (m+1),false) (Fin.last (m+1),true)
      let Mat := Matrix B B k
      let W₀ : Mat := Matrix.of fun x y => if w y = x then 1 else 0
      let B₀ : Mat := Matrix.of fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then 1 else 0
      let E := fun i j : B => Matrix.of (fun a b : B =>
        if a = i ∧ b = j then (1 : k) else 0)
      let root : J → Mat := fun i =>
        match i with
        | some j => E (j.castSucc,false) (j.succ,false) -
            E (j.succ,true) (j.castSucc,true)
        | none => E ((Fin.last m).castSucc,false) (Fin.last (m+1),true) -
            E (Fin.last (m+1),false) ((Fin.last m).castSucc,true)
      (W₀ * W₀ = 1 ∧ W₀.det = -1 ∧ W₀.transpose * B₀ * W₀ = B₀) ∧
      (∀ i x y, root (r i) x y = root i (w x) (w y)) ∧
      IsUnit B₀ ∧ B₀.transpose = B₀) := by
  classical
  intro m k _ _ _ I J B r w Mat W₀ B₀ E root
  let τ := fun x : B => (x.1, !x.2)
  have hτ : Function.Involutive τ := by
    intro x
    simp [τ]
  have hW : W₀ = (1 : Matrix B B k).submatrix id w := by
    refine Matrix.ext fun x y => ?_
    change (if w y = x then (1 : k) else 0) = (1 : Matrix B B k) x (w y)
    simp only [Matrix.one_apply, eq_comm]
  have hB : B₀ = (1 : Matrix B B k).submatrix id τ := by
    refine Matrix.ext fun x y => ?_
    change (if x.1 = y.1 ∧ x.2 ≠ y.2 then (1 : k) else 0) = (1 : Matrix B B k) x (τ y)
    have ht : x = τ y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 :=
      Prod.ext_iff.trans (and_congr_right' Bool.eq_not_iff)
    simp only [Matrix.one_apply, ht]
  have hwτ (x : B) : w (τ x) = τ (w x) := by
    rcases x with ⟨i, b⟩
    by_cases hi : i = Fin.last (m+1)
    · subst i
      cases b <;> simp [τ, w]
    · simp [τ, w, Equiv.swap_apply_def, hi]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hW]
    exact pinSquare w (Equiv.swap_apply_self _ _)
  · rw [hW, Matrix.det_permute', Matrix.det_one, mul_one]
    have hne : (Fin.last (m+1), false) ≠ (Fin.last (m+1), true) := by simp
    simp [w, Equiv.Perm.sign_swap hne]
  · rw [hW, Matrix.transpose_submatrix, Matrix.transpose_one,
      pinRow, pinCol]
    refine Matrix.ext fun x y => ?_
    change B₀ (w x) (w y) = B₀ x y
    rw [hB]
    change (1 : Matrix B B k) (w x) (τ (w y)) = (1 : Matrix B B k) x (τ y)
    simp only [← hwτ, Matrix.one_apply, w.injective.eq_iff]
  · have hw (i : I) (b : Bool) (hi : i ≠ Fin.last (m+1)) : w (i,b) = (i,b) :=
      Equiv.swap_apply_of_ne_of_ne (fun he => hi (congrArg Prod.fst he))
        (fun he => hi (congrArg Prod.fst he))
    have hcast (j : Fin (m+1)) (b : Bool) : w (j.castSucc,b) = (j.castSucc,b) :=
      hw _ _ (Fin.castSucc_ne_last j)
    have hw₁ : w (Fin.last (m+1),false) = (Fin.last (m+1),true) := Equiv.swap_apply_left _ _
    have hw₂ : w (Fin.last (m+1),true) = (Fin.last (m+1),false) := Equiv.swap_apply_right _ _
    intro i x y
    have hE (a b : B) : E a b (w x) (w y) = E (w a) (w b) x y := by
      simp only [E, Matrix.of_apply, w, Equiv.swap_apply_eq_iff]
    cases i with
    | none =>
      simp only [r, Equiv.swap_apply_left, root, Matrix.sub_apply, hE, Fin.succ_last,
        hcast, hw₁, hw₂]
    | some j =>
      by_cases hj : j = Fin.last m
      · subst j
        simp only [r, Equiv.swap_apply_right, root, Matrix.sub_apply, hE, Fin.succ_last,
          hcast, hw₁, hw₂]
      · have hr : r (some j) = some j :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hj)
        have hs := hw j.succ
        have hs' (b : Bool) := hs b ((Fin.succ_ne_last_iff j).mpr hj)
        simp only [hr, root, Matrix.sub_apply, hE, hcast, hs']
  · rw [hB]
    exact IsUnit.of_mul_eq_one _ (pinSquare τ hτ)
  · refine Matrix.ext fun x y => ?_
    simp only [B₀, Matrix.transpose_apply, Matrix.of_apply, eq_comm, ne_comm]

theorem Conjectures.LanglandsBridges.V24Part7ClassicalConjugacyAndExchange : (by
  classical
  exact
    (∀ (k Γ : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Γ]
      (ι : Type) [Fintype ι] [DecidableEq ι] (alt : Bool),
      let n := Fintype.card ι
      let M := Matrix ι ι k
      ∀ (B : M) (χ : Γ →* kˣ) (σ τ : Γ →* M) (u : M),
        let iso := fun x : M => x.transpose * B * x = B
        let proper := fun x : M => iso x ∧ (alt = false → x.det = 1)
        let conjugates := fun (x : M) (r : Γ → M) =>
          IsUnit x ∧ ∀ g, x * r g = τ g * x
        let admissible := fun r : Γ → M =>
          ∀ g, (r g).transpose * B * r g = (χ g : k) • B
        let good := fun r : Γ → M => ∃ x : M, proper x ∧ conjugates x r
        IsUnit B → B.transpose = (if alt then -B else B) →
        admissible σ → admissible τ → conjugates u σ →
        let D := B⁻¹ * (u.transpose * B * u)
        (IsUnit D ∧ D.transpose * B = B * D ∧ ∀ g, Commute D (σ g)) ∧
        (∃ P : Polynomial k,
          let C := Polynomial.aeval D P
          D * C^2 = 1 ∧ iso (u*C) ∧ conjugates (u*C) σ) ∧
        ((alt = true ∨ Odd n) → good σ) ∧
        (alt = false → Even n → 4 ≤ n →
          ∀ w : M, w*w = 1 → w.det = -1 → iso w →
            good σ ∨ good (fun g => w * σ g * w))) ∧
    ∀ (m : ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
      let I := Fin (m+2)
      let J := Option (Fin (m+1))
      let B := I × Bool
      let r := Equiv.swap (none : J) (some (Fin.last m))
      let w := Equiv.swap (Fin.last (m+1),false) (Fin.last (m+1),true)
      let Mat := Matrix B B k
      let W₀ : Mat := Matrix.of fun x y => if w y = x then 1 else 0
      let B₀ : Mat := Matrix.of fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then 1 else 0
      let E := fun i j : B => Matrix.of (fun a b : B =>
        if a = i ∧ b = j then (1 : k) else 0)
      let root : J → Mat := fun i =>
        match i with
        | some j => E (j.castSucc,false) (j.succ,false) -
            E (j.succ,true) (j.castSucc,true)
        | none => E ((Fin.last m).castSucc,false) (Fin.last (m+1),true) -
            E (Fin.last (m+1),false) ((Fin.last m).castSucc,true)
      (W₀ * W₀ = 1 ∧ W₀.det = -1 ∧ W₀.transpose * B₀ * W₀ = B₀) ∧
      (∀ i x y, root (r i) x y = root i (w x) (w y)) ∧
      ∀ (D Γ G C V S Z L A P M T : Type)
        [Group Γ] [Group D] [Group G] [Group C] [CommGroup T] [Fintype L] [AddCommGroup A]
        (e : D ≃* D) (a : Γ → D ≃* D) (ε : Γ → Bool)
        (H : Subgroup D) (eval : (I → ℤ) → ℤ → Z → D)
        (tor : T →* D) (u : L → Z → T) (τ : Equiv.Perm L)
        (b : G ≃* G) (N : Subgroup G) (X : G → J → A)
        (entry : G → M → A) (row : Equiv.Perm M)
        (K : V → Subgroup G) (O : V → Set A)
        (coord : V → G → P → A) (perm : V → Equiv.Perm P)
        (W : Type) (act : W ≃ W) (Y : S → Submodule k (W → k))
        (dual : S ≃ S) (embed : G → W),
        let gal := fun g x => if ε g then e (a g x) else a g x
        let twist := fun (v : I → ℤ) i =>
          if i = Fin.last (m+1) then -(v i) else v i
        let fix := fun x => ∀ g, gal g x = x
        let val := fun g => ∑ i : J, X g i
        let ext := fun (f : G → k) (p : W) =>
          if h : ∃ g, embed g = p then f h.choose else 0
        Function.Involutive e →
        (∀ g x, e (a g x) = a g (e x)) →
        (∀ v d z, e (eval v d z) =
          eval (twist v) (d + v (Fin.last (m+1))) z) →
        (∀ h ∈ H, e h ∈ H) →
        (∀ x : D, ∃ d z h, h ∈ H ∧ x = eval 0 d z * h) →
        (∀ i z, e (tor (u i z)) = tor (u (τ i) z)) →
        (∀ g, g ∈ N ↔ ∀ i, entry g i = 0) →
        (∀ g i, entry (b g) i = entry g (row i)) →
        (∀ g ∈ N, ∀ i, X (b g) i = X g (r i)) →
        (∀ v g, g ∈ K v ↔ ∀ i, coord v g i ∈ O v) →
        (∀ v g i, coord v (b g) i = coord v g (perm v i)) →
        Function.Injective embed → Function.Involutive act →
        (∀ g, act (embed g) = embed (b g)) → Function.Involutive dual →
        (∀ s, ∀ f ∈ Y s, f ∘ act ∈ Y (dual s)) →
        (∀ g x, e (gal g x) = gal g (e x)) ∧
        (∀ x, fix (e x) ↔ fix x) ∧
        (∀ d z, e (eval 0 d z) = eval 0 d z) ∧
        (∀ chi' : D →* C, (∀ h ∈ H, chi' h = 1) → ∀ x, chi' (e x) = chi' x) ∧
        (∀ v g, b g ∈ K v ↔ g ∈ K v) ∧
        (∀ g, b g ∈ N ↔ g ∈ N) ∧
        (∀ g ∈ N, val (b g) = val g) ∧
        (∀ z, e (tor (∏ i : L, u i z)) = tor (∏ i : L, u i z)) ∧
        (∀ s f, ext f ∈ Y s ↔ ext (f ∘ b) ∈ Y (dual s)) ∧
        ∀ (std : S → Γ →* Mat) (χ : S → Γ →* kˣ),
          let so := fun s t =>
            ∃ x : Mat, x.transpose * B₀ * x = B₀ ∧ x.det = 1 ∧
              ∀ g, x * std s g = std t g * x
          (∀ s g, std (dual s) g = W₀ * std s g * W₀) →
          (∀ s g, (std s g).transpose * B₀ * std s g = (χ s g : k) • B₀) →
          (∀ s t, so s t → Y s = Y t) →
          ∀ s t, χ s = χ t →
            (∃ p : Mat, IsUnit p ∧ ∀ g, p * std s g = std t g * p) →
            (so s t ∧ Y s = Y t) ∨
              (so (dual s) t ∧ ∀ f, ext f ∈ Y s ↔ ext (f ∘ b) ∈ Y t)) := by
  have base := comparisonBase
  have exchange := pinnedExchange
  refine ⟨base, ?_⟩
  classical
  intro m k _ _ _ I J B r w Mat W₀ B₀ E root
  obtain ⟨hW, hroot, hB, hBt⟩ := exchange m k
  refine ⟨hW, hroot, ?_⟩
  intro D Γ G C V S Z L A P M T _ _ _ _ _ _ _
    e a ε H eval tor u τ b N X entry row K O coord perm W act Y dual embed
    gal twist fix val ext _he hcomm heval hH hdecomp htor hN hentry hX hK hcoord
    hinj hact hembed hdual hY
  have hgal (g : Γ) (x : D) : e (gal g x) = gal g (e x) := by
    dsimp only [gal]
    split <;> rw [hcomm]
  have hzero (d : ℤ) (z : Z) : e (eval 0 d z) = eval 0 d z := by
    have hz : twist 0 = 0 := by
      funext i
      simp [twist]
    simpa only [hz, Pi.zero_apply, add_zero] using heval 0 d z
  refine ⟨hgal, ?_, hzero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change (∀ g, gal g (e x) = e x) ↔ ∀ g, gal g x = x
    simp only [← hgal, e.injective.eq_iff]
  · intro χ hχ x
    obtain ⟨d, z, h, hh, rfl⟩ := hdecomp x
    rw [map_mul, hzero, map_mul, map_mul, hχ _ hh, hχ _ (hH _ hh)]
  · intro v g
    rw [hK, hK]
    simp only [hcoord]
    refine ⟨?_, fun h i => h (perm v i)⟩
    intro h i
    obtain ⟨j, rfl⟩ := (perm v).surjective i
    exact h j
  · intro g
    rw [hN, hN]
    simp only [hentry]
    refine ⟨?_, fun h i => h (row i)⟩
    intro h i
    obtain ⟨j, rfl⟩ := row.surjective i
    exact h j
  · intro g hg
    dsimp only [val]
    simp only [hX g hg]
    exact Equiv.sum_comp r (X g)
  · intro z
    have hp (s : Finset L) :
        e (tor (∏ i ∈ s, u i z)) = tor (∏ i ∈ s, u (τ i) z) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, map_mul, map_mul,
          htor, ih]
    exact (hp Finset.univ).trans (congrArg tor (Equiv.prod_comp τ (fun i => u i z)))
  have hext (f : G → k) : ext (f ∘ b) = ext f ∘ act := by
    have hon (φ : G → k) (g : G) : ext φ (embed g) = φ g := by
      have h : ∃ x, embed x = embed g := ⟨g, rfl⟩
      dsimp only [ext]
      rw [dite_eq_left h]
      exact congrArg φ (hinj h.choose_spec)
    funext p
    by_cases h : ∃ g, embed g = p
    · obtain ⟨g, rfl⟩ := h
      rw [Function.comp_apply, hembed, hon, hon]
      rfl
    · have hn : ¬∃ g, embed g = act p := by
        rintro ⟨g, hg⟩
        exact h ⟨b g, (hembed g).symm.trans ((congrArg act hg).trans (hact p))⟩
      simp only [Function.comp_apply, ext, dite_eq_right h, dite_eq_right hn]
  have hpull (s : S) (f : G → k) : ext f ∈ Y s ↔ ext (f ∘ b) ∈ Y (dual s) := by
    rw [hext]
    refine ⟨hY s _, ?_⟩
    intro h
    have h' := hY (dual s) _ h
    have hh : (ext f ∘ act) ∘ act = ext f := funext fun p => congrArg (ext f) (hact p)
    rwa [hdual s, hh] at h'
  refine ⟨hpull, ?_⟩
  intro std χ so hstd hadm hconst s t hχ hconj
  obtain ⟨p, hp, hpt⟩ := hconj
  have hmul (g : Γ) : (std s g).transpose * B₀ * std s g = (χ t g : k) • B₀ := by
    rw [← hχ]
    exact hadm s g
  have hb := base k Γ B false B₀ (χ t) (std s) (std t) p hB hBt hmul (hadm t) ⟨hp, hpt⟩
  have hcard : Fintype.card B = (m + 2) * 2 := by
    change Fintype.card (Fin (m + 2) × Bool) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have heven : Even (Fintype.card B) := by
    rw [hcard, mul_two]
    exact ⟨m + 2, rfl⟩
  have hfour : 4 ≤ Fintype.card B := by rw [hcard]; omega
  rcases hb.2.2.2 rfl heven hfour W₀ hW.1 hW.2.1 hW.2.2 with
    ⟨x, ⟨hx, hd⟩, _, hi⟩ | ⟨x, ⟨hx, hd⟩, _, hi⟩
  · have hs : so s t := ⟨x, hx, hd rfl, hi⟩
    exact Or.inl ⟨hs, hconst _ _ hs⟩
  · have hs : so (dual s) t := by
      refine ⟨x, hx, hd rfl, ?_⟩
      intro g
      rw [hstd]
      exact hi g
    refine Or.inr ⟨hs, ?_⟩
    intro f
    rw [← hconst _ _ hs]
    exact hpull s f
