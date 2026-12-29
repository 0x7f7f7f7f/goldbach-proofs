import Mathlib

namespace ThickRoot

open Polynomial

/-- Pick a common exponent, then increase each contact independently. -/
theorem indices (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I]
    (e b bound : I → ℕ) (he : ∀ i, 0 < e i ∧ Nat.Coprime (e i) p) :
    ∃ (d : ℕ) (a m : I → ℕ), 1 < d ∧ Nat.Coprime d p ∧
      ∀ i, bound i < a i ∧ e i ∣ a i + 1 ∧ e i ∣ d + 1 ∧
        d * a i = 1 + e i * (b i + m i) := by
  classical
  let E := ∏ i, e i
  have hp := (Fact.out : p.Prime).two_le
  have hE : 0 < E := Finset.prod_pos fun i _ => (he i).1
  let d := p * 2 * E - 1
  have hlarge : 4 ≤ p * 2 * E := by
    have := Nat.le_mul_of_pos_right (p * 2) hE
    omega
  have hd : 1 < d := by unfold d; omega
  have hd1 : d + 1 = p * 2 * E := by unfold d; omega
  have hdprime : Nat.Coprime d p := by
    apply (show Nat.Coprime d (d+1) from (Nat.coprime_self_add_left.mpr (by simp)).symm).of_dvd_right
    rw [hd1]
    exact dvd_mul_of_dvd_left (dvd_mul_right p 2) E
  have pick (i : I) : ∃ a m : ℕ, bound i < a ∧ e i ∣ a + 1 ∧ e i ∣ d + 1 ∧
      d * a = 1 + e i * (b i + m) := by
    have hi := (he i).1
    have hdiv : e i ∣ d + 1 := by
      rw [hd1]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem e (Finset.mem_univ i)) _
    let a := e i * (b i + bound i + 3) - 1
    have h1 := Nat.le_mul_of_pos_left (b i + bound i + 3) hi
    have h2 : e i * (b i + 3) ≤ e i * (b i + bound i + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    have ha : e i ∣ a + 1 := by
      rw [show a + 1 = e i * (b i + bound i + 3) by unfold a; omega]
      exact dvd_mul_right _ _
    have hmin : 1 + e i * b i ≤ d * a := by
      have := Nat.le_mul_of_pos_left a (by omega : 0 < d)
      rw [Nat.mul_add] at h2
      unfold a at *
      omega
    have hdv : e i ∣ d * a - 1 := by
      have hh := Nat.dvd_sub (dvd_mul_of_dvd_left hdiv a) ha
      rwa [Nat.add_mul, one_mul, show d * a + a - (a + 1) = d * a - 1 by omega] at hh
    obtain ⟨m, hm⟩ := Nat.dvd_sub hdv (dvd_mul_right (e i) (b i))
    refine ⟨a, m, by unfold a; omega, ha, hdiv, ?_⟩
    rw [Nat.mul_add]
    omega
  choose a m hm using pick
  exact ⟨d,a,m,hd,hdprime,hm⟩

theorem coprimeAt {L : Type} [Field L] [IsAlgClosed L] (f g : L[X]) :
    IsCoprime f g ↔ ∀ x, f.eval x = 0 → g.eval x ≠ 0 := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L]
  change (∀ x, f.eval x ≠ 0 ∨ g.eval x ≠ 0) ↔ _
  simp only [ne_eq, or_iff_not_imp_left, not_not]

/-- The power substitution is unramified away from zero. Distinct new
    factors avoid zero, one another and the old roots. -/
theorem separated {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    {e m : ℕ} (he : 0 < e) (B : L[X]) (c : Fin m → L)
    (hB : B.Separable) (h0 : B.eval 0 ≠ 0)
    (hc : ∀ h, c h ≠ 0 ∧ B.eval (c h) ≠ 0) (hinj : Function.Injective c) :
    (X * B.comp (X ^ e) * ∏ h, (X ^ e - C (c h))).Separable := by
  have heL : (e : L) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hsub : (B.comp (X ^ e)).Separable := by
    apply (coprimeAt _ _).2
    intro x hx
    rw [eval_comp, eval_pow, eval_X] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow he.ne'] at hx
      exact h0 hx
    rw [derivative_comp, derivative_X_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_comp]
    exact mul_ne_zero (mul_ne_zero heL (pow_ne_zero _ hx0))
      ((coprimeAt B (derivative B)).1 hB _ hx)
  have hbase : (X * B.comp (X ^ e)).Separable := by
    apply separable_X.mul hsub
    apply (coprimeAt _ _).2
    intro x hx
    rw [eval_X] at hx
    simpa only [eval_comp, eval_pow, eval_X, hx, zero_pow he.ne'] using h0
  apply hbase.mul
  · apply separable_prod
    · intro i j hij
      apply (coprimeAt _ _).2
      intro x hx hy
      simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx hy
      exact hij (hinj (hx.symm.trans hy))
    · intro i
      exact separable_X_pow_sub_C _ heL (hc i).1
  · apply IsCoprime.prod_right
    intro i _
    apply (coprimeAt _ _).2
    intro x hx hy
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
    simp only [eval_mul, eval_X, eval_comp, eval_pow, hy, mul_eq_zero] at hx
    rcases hx with rfl | h
    · exact (hc i).1 (hy.symm.trans (zero_pow he.ne'))
    · exact (hc i).2 h

theorem branch {p e m a b d : ℕ} (he : 0 < e) (ha : e ∣ a + 1)
    (hdeg : d * a = 1 + e * (b + m))
    {R k L : Type} [CommRing R] [Nontrivial R] [Field k] [CharP k p]
    [Field L] [CharZero L] [IsAlgClosed L] (π : R →+* k) (j : R →+* L)
    (B : R[X]) (c : Fin m → R)
    (hB : B.Monic ∧ B.natDegree = b ∧ B.map π = X ^ b ∧
      (B.map j).Separable ∧ (B.map j).eval 0 ≠ 0)
    (hc : ∀ h, π (c h) = 0 ∧ j (c h) ≠ 0 ∧ (B.map j).eval (j (c h)) ≠ 0)
    (hinj : Function.Injective (fun h => j (c h))) :
    let D := X * B.comp (X ^ e) * ∏ h, (X ^ e - C (c h))
    D.Monic ∧ D.natDegree = d*a ∧ D.map π = X ^ (d*a) ∧ (D.map j).Separable ∧
      ∀ (E : Type) [Field E] (f : R →+* E) (ζ x y : E), ζ ^ e = 1 →
        (D.map f).eval (ζ*x) = ζ * (D.map f).eval x ∧
        ((ζ ^ a * y) ^ d - (D.map f).eval (ζ*x)) =
          ζ * (y^d - (D.map f).eval x) ∧ ζ * ζ ^ a = 1 := by
  intro D
  obtain ⟨hmon, hb, hπ, hj, h0⟩ := hB
  have hcomp : (B.comp (X ^ e)).Monic :=
    hmon.comp (monic_X_pow _) (by rw [natDegree_X_pow]; exact he.ne')
  have hprod : (∏ h, (X ^ e - C (c h))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_pow_sub_C _ he.ne'
  refine ⟨(monic_X.mul hcomp).mul hprod, ?_, ?_, ?_, ?_⟩
  · dsimp only [D]
    rw [(monic_X.mul hcomp).natDegree_mul hprod, monic_X.natDegree_mul hcomp,
      natDegree_X, ← expand_eq_comp_X_pow, natDegree_expand, hb,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_pow_sub_C _ he.ne'), hdeg]
    simp only [natDegree_X_pow_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  · dsimp only [D]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_comp, hπ, X_pow_comp,
      Polynomial.map_prod, Polynomial.map_sub, map_C, fun h => (hc h).1, map_zero, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdeg]
    rw [pow_add, pow_one, Nat.mul_add, pow_add, pow_mul, pow_mul, mul_assoc]
  · dsimp only [D]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_comp,
      Polynomial.map_prod, Polynomial.map_sub, map_C]
    exact separated he _ (fun h => j (c h)) hj h0 (fun h => (hc h).2) hinj
  · intro E _ f ζ x y hζ
    have hval : (D.map f).eval (ζ*x) = ζ * (D.map f).eval x := by
      dsimp only [D]
      simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_comp,
        Polynomial.map_prod, Polynomial.map_sub, map_C, eval_mul, eval_comp, eval_X,
        eval_pow, eval_prod, eval_sub, eval_C, mul_pow, hζ, one_mul, mul_assoc]
    refine ⟨hval, ?_, ?_⟩
    · rw [mul_pow, ← pow_mul, Nat.mul_comm a d, hdeg, pow_add, pow_one, pow_mul,
        hζ, one_pow, mul_one, hval, mul_sub]
    · obtain ⟨n,hn⟩ := ha
      rw [mul_comm, ← pow_succ, hn, pow_mul, hζ, one_pow]

/-- A single Bézout coefficient inverts multiplication by d on every kernel. -/
theorem tower {d p : ℕ} (hcp : Nat.Coprime d p) :
    ∀ (P : ℕ → Type) [∀ j, AddCommGroup (P j)]
      (r : ∀ j, P (j+1) →+ P j) (D : ∀ j, P j) (L : P 0),
      (∀ j, Function.Surjective (r j)) →
      (∀ j, ∀ x : P (j+1), r j x = 0 → p • x = 0) →
      (∀ j, r j (D (j+1)) = D j) → d • L = D 0 →
      ∃! l : ∀ j, P j, l 0 = L ∧
        (∀ j, r j (l (j+1)) = l j) ∧ (∀ j, d • l j = D j) := by
  classical
  intro P _ r D L hsur hker hD hL
  obtain ⟨a, b, hab⟩ := hcp.isCoprime
  have hinv (j : ℕ) (x : P (j+1)) (hx : r j x = 0) : a • (d • x) = x := by
    have h := congrArg (fun n : ℤ => n • x) hab
    simpa only [add_smul, mul_smul, natCast_zsmul, hker j x hx,
      smul_zero, add_zero, one_smul] using h
  have hs : ∀ j, ∀ x : P j, ∃ y : P (j+1), r j y = x := hsur
  choose t ht using hs
  let step (j : ℕ) (x : P j) : P (j+1) :=
    t j x + a • (D (j+1) - d • t j x)
  have correct (j : ℕ) (x : P j) (hx : d • x = D j) :
      r j (step j x) = x ∧ d • step j x = D (j+1) := by
    have hk : r j (D (j+1) - d • t j x) = 0 := by
      rw [map_sub, hD, map_nsmul, ht, hx, sub_self]
    unfold step
    constructor
    · rw [map_add, ht, map_zsmul, hk, smul_zero, add_zero]
    · rw [smul_add, smul_comm d a, hinv j _ hk, add_sub_cancel]
  let l : ∀ j, P j := Nat.rec (motive := P) L step
  have ls (j : ℕ) : l (j+1) = step j (l j) := rfl
  have ld (j : ℕ) : d • l j = D j := by
    induction j with
    | zero => exact hL
    | succ j ih => exact (correct j (l j) ih).2
  have lr (j : ℕ) : r j (l (j+1)) = l j := by
    rw [ls]
    exact (correct j (l j) (ld j)).1
  refine ⟨l, ⟨rfl, lr, ld⟩, ?_⟩
  rintro v ⟨hv, vr, vd⟩
  funext j
  induction j with
  | zero => exact hv
  | succ j ih =>
    have hk : r j (v (j+1) - l (j+1)) = 0 := by
      rw [map_sub, vr, lr, ih, sub_self]
    apply sub_eq_zero.mp
    have hz : d • (v (j+1) - l (j+1)) = 0 :=
      (smul_sub _ _ _).trans (sub_eq_zero.mpr ((vd (j+1)).trans (ld (j+1)).symm))
    exact (hinv j _ hk).symm.trans
      ((congrArg (fun x : P (j+1) => a • x) hz).trans (smul_zero a))

/-- The kernel and image of restriction to zero and to the divisor of f. -/
theorem glueAtZero {R : Type} [CommRing R] (s : R)
    (hs : ∀ x : R, x * s = 0 → x = 0)
    (f : Polynomial R) (hf : f.eval 0 = -s) :
    (∀ h : Polynomial R, X * f ∣ h ↔ h.eval 0 = 0 ∧ f ∣ h) ∧
    (∀ (x : R) (g : Polynomial R),
      (∃ h : Polynomial R, h.eval 0 = x ∧ f ∣ h - g) ↔ s ∣ x - g.eval 0) := by
  constructor
  · intro h
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨by simp, dvd_mul_of_dvd_left (dvd_mul_left f X) q⟩
    · rintro ⟨hh, q, rfl⟩
      have hq : X ∣ q := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero]
        apply hs
        rw [eval_mul, hf, neg_mul, neg_eq_zero] at hh
        rwa [mul_comm]
      obtain ⟨w, rfl⟩ := hq
      exact ⟨w, by ring⟩
  · intro x g
    constructor
    · rintro ⟨h, hx, hdiv⟩
      have h0 := eval_dvd (x := 0) hdiv
      rwa [hf, neg_dvd, eval_sub, hx] at h0
    · rintro ⟨q, hq⟩
      refine ⟨g - f * C q, ?_, -C q, by ring⟩
      rw [eval_sub, eval_mul, eval_C, hf, neg_mul, sub_neg_eq_add, ← hq]
      ring

theorem gluePower :
    ∀ (R : Type) [CommRing R] [Nontrivial R] (s : R)
      (b : ℕ), 0 < b → (∀ x, x*s = 0 → x = 0) →
      let X := (Polynomial.X : Polynomial R)
      let f := X^b - Polynomial.C s
      let T := X*f
      f.Monic ∧ T.Monic ∧ f.natDegree = b ∧ T.natDegree = b+1 ∧
      (∀ h g : Polynomial R,
        (T ∣ h-g ↔ h.eval 0 = g.eval 0 ∧ f ∣ h-g)) ∧
      (∀ (x : R) (g : Polynomial R),
        ((∃ h : Polynomial R, h.eval 0 = x ∧ f ∣ h-g) ↔ s ∣ x - g.eval 0)) ∧
      (∀ (S : Type) [CommRing S] (φ : R →+* S),
        T.map φ = Polynomial.X * (Polynomial.X ^ b - Polynomial.C (φ s))) ∧
      (∀ (u : Rˣ) (z : R),
        T.eval ((u : R)*z) =
          (u : R)^(b+1) * (z * (z^b - ((u⁻¹ : Rˣ) : R)^b * s))) := by
  intro R _ _ s b hb hs X f T
  have hm : f.Monic := monic_X_pow_sub_C s hb.ne'
  have hn : f.natDegree = b := natDegree_X_pow_sub_C s
  have hf : f.eval 0 = -s := by simp [f, X, zero_pow hb.ne']
  obtain ⟨hk, hi⟩ := glueAtZero s hs f hf
  refine ⟨hm, monic_X.mul hm, hn, ?_, ?_, hi, ?_, ?_⟩
  · change (Polynomial.X * f).natDegree = b + 1
    rw [monic_X.natDegree_mul hm, natDegree_X, hn, Nat.add_comm]
  · intro h g
    simpa only [eval_sub, sub_eq_zero] using hk (h - g)
  · intro S _ φ
    simp only [T, f, X, Polynomial.map_mul, map_X, Polynomial.map_sub,
      Polynomial.map_pow, map_C]
  · intro u z
    have hu : (u : R)^b * ((u⁻¹ : Rˣ) : R)^b = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    simp only [T, f, X, eval_mul, eval_sub, eval_X, eval_C, eval_pow, mul_pow, pow_succ]
    calc
      _ = (u : R) * z * ((u : R)^b * z^b - ((u : R)^b * ((u⁻¹ : Rˣ) : R)^b) * s) := by
        rw [hu, one_mul]
      _ = _ := by ring

theorem glueLinear :
    ∀ (R : Type) [CommRing R] (t : R),
      (∀ x : R, x*t = 0 → x = 0) →
      let f := (Polynomial.X : Polynomial R) *
        (Polynomial.X - Polynomial.C t)
      (∀ h : Polynomial R, (f ∣ h ↔ h.eval 0 = 0 ∧ h.eval t = 0)) ∧
      (∀ x y : R, ((∃ h : Polynomial R, h.eval 0 = x ∧ h.eval t = y) ↔ t ∣ x-y)) := by
  intro R _ t ht f
  obtain ⟨hk, hi⟩ := glueAtZero t ht (X - C t) (by simp)
  constructor
  · intro h
    simpa only [f, dvd_iff_isRoot, IsRoot] using hk h
  · intro x y
    simpa only [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_eq_zero] using hi x (C y)

/-- The first order term is exact when the increment has square zero. -/
theorem squareZeroPower {R : Type} [CommRing R] (x h : R) (hh : h*h = 0) (n : ℕ) :
    (x+h)^(n+1) = x^(n+1) + ((n+1 : ℕ) : R) * x^n * h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+h), ih]
    calc
      _ = x^(n+1+1) + ((n+1+1 : ℕ) : R) * x^(n+1) * h +
          ((n+1 : ℕ) : R) * x^n * (h*h) := by push_cast; ring
      _ = _ := by rw [hh, mul_zero, add_zero]

/-- Correct an arbitrary lift using the invertible derivative. -/
theorem liftRoot {d : ℕ} (hd : 1 < d) :
    ∀ (R S : Type) [CommRing R] [CommRing S] (q : R →+* S),
      Function.Surjective q → (∀ x y, q x = 0 → q y = 0 → x*y = 0) →
      IsUnit (d : R) → ∀ (s : R) (z : S), IsUnit z → z^d = q s →
      ∃! u : R, q u = z ∧ u^d = s := by
  intro R S _ _ q hsur hsq hunit s z hz hroot
  obtain ⟨x, hx⟩ := hsur z
  have hxu : IsUnit x := by
    obtain ⟨z', hz'⟩ := hz.exists_right_inv
    obtain ⟨y, hy⟩ := hsur z'
    have hk : q (x*y - 1) = 0 := by rw [map_sub, map_mul, hx, hy, hz', map_one, sub_self]
    have hn : IsNilpotent (x*y - 1) := ⟨2, by rw [pow_two, hsq _ _ hk hk]⟩
    have hu := hn.isUnit_one_add
    rw [add_sub_cancel] at hu
    exact isUnit_of_mul_isUnit_left hu
  cases d with
  | zero => omega
  | succ n =>
    have hder := hunit.mul (hxu.pow n)
    obtain ⟨w, hw⟩ := hder.exists_right_inv
    let h := w * (s - x^(n+1))
    have hq : q h = 0 := by
      unfold h
      rw [map_mul, map_sub, map_pow, hx, hroot, sub_self, mul_zero]
    have hs : (x+h)^(n+1) = s := by
      rw [squareZeroPower x h (hsq _ _ hq hq)]
      unfold h
      rw [← mul_assoc, hw, one_mul, add_sub_cancel]
    refine ⟨x+h, ⟨by rw [map_add, hx, hq, add_zero], hs⟩, ?_⟩
    rintro u ⟨hu, hus⟩
    have hk : q (u-x) = 0 := by rw [map_sub, hu, hx, sub_self]
    have he : (x+(u-x))^(n+1) = (x+h)^(n+1) := by rw [add_sub_cancel, hus, hs]
    rw [squareZeroPower x (u-x) (hsq _ _ hk hk), squareZeroPower x h (hsq _ _ hq hq)] at he
    have hc : u-x = h := hder.mul_left_cancel (add_left_cancel he)
    rw [← hc, add_sub_cancel]

private theorem vertical_derivative {F : Type} [Field F] {d : ℕ}
    (hd : d ≠ 0) (hc : (d : F) ≠ 0) {s y : F} (hy : y * (y ^ d - s) = 0) :
    ((d + 1 : F) * y ^ d - s = 0 ↔ s = 0) := by
  rcases mul_eq_zero.mp hy with h | h
  · simp [h, zero_pow hd]
  · rw [sub_eq_zero.mp h, add_mul, one_mul, add_sub_cancel_right, mul_eq_zero,
      or_iff_right hc]

theorem roots {p d : ℕ} [Fact p.Prime] {I : Type} (a : I → ℕ) (hd : 1 < d)
    (hcp : Nat.Coprime d p) (ha : ∀ i, 0 < a i) :
    ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
      ∃ ζ : Fin d → k, Function.Injective ζ ∧ (∀ j, ζ j ^ d = 1) ∧
        (∀ (R : Type) [CommRing R] [Algebra k R] (t : R),
          (Polynomial.X : Polynomial R)^d - Polynomial.C (t^d) =
            ∏ j, (Polynomial.X - Polynomial.C (algebraMap k R (ζ j)*t))) ∧
        ∀ (i : I) (x y : k),
          (y * (y^d - x^(d*a i)) = 0 ↔
            y = 0 ∨ ∃ j, y = ζ j * x ^ a i) ∧
          (x ≠ 0 → Function.Injective (fun j => ζ j * x ^ a i)) ∧
          (y * (y^d - x^(d*a i)) = 0 →
            ((d+1 : k) * y^d - x^(d*a i) = 0 ↔ x = 0)) := by
  intro k _ _ _
  have hd' : 0 < d := lt_trans Nat.zero_lt_one hd
  have hc : (d : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hcp.symm
  let _ : NeZero (d : k) := ⟨hc⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k d
  let ζ := fun j : Fin d => z ^ j.val
  have hinj : Function.Injective ζ :=
    fun i j h => Fin.ext (hz.pow_inj i.isLt j.isLt h)
  have hpow (j : Fin d) : ζ j ^ d = 1 := by
    unfold ζ
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  -- First factor over k[T], then specialize T to t in any k-algebra.
  have hfac (R : Type) [CommRing R] [Algebra k R] (t : R) :
      (X : Polynomial R)^d - C (t^d) =
        ∏ j, (X - C (algebraMap k R (ζ j) * t)) := by
    have hC : IsPrimitiveRoot (C z : Polynomial k) d :=
      hz.map_of_injective (f := C) C_injective
    have hX : (X : Polynomial (Polynomial k))^d - C ((X : Polynomial k)^d) =
        ∏ j : Fin d, (X - C ((C z)^j.val * X)) := by
      rw [X_pow_sub_C_eq_prod hC hd' (α := (X : Polynomial k)) rfl]
      exact (Fin.prod_univ_eq_prod_range
        (fun n => (X : Polynomial (Polynomial k)) - C ((C z)^n * X)) d).symm
    let ev := eval₂RingHom (algebraMap k R) t
    have evX : ev X = t := by simp [ev, coe_eval₂RingHom]
    have evC : ev (C z) = algebraMap k R z := by simp [ev, coe_eval₂RingHom]
    have hm := congrArg (Polynomial.map ev) hX
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Polynomial.map_prod] at hm
    simpa only [map_pow, map_mul, evX, evC, ζ] using hm
  refine ⟨ζ, hinj, hpow, hfac, ?_⟩
  intro i x y
  refine ⟨?_, ?_, ?_⟩
  · have hy := congrArg (Polynomial.eval y) (hfac k (x ^ a i))
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, Algebra.algebraMap_self_apply] at hy
    rw [mul_eq_zero, Nat.mul_comm d (a i), pow_mul, hy, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, sub_eq_zero]
  · intro hx j l h
    exact hinj (mul_right_cancel₀ (pow_ne_zero (a i) hx) h)
  · intro hy
    exact (vertical_derivative hd'.ne' hc hy).trans
      (pow_eq_zero_iff (Nat.mul_pos hd' (ha i)).ne')

theorem jacobian {d : ℕ} (hd : 1 < d) :
    ∀ (L : Type) [Field L] [CharZero L] (s t y : L),
      (s = 0 → t ≠ 0) → y * (y^d-s) = 0 →
      (((d+1 : L)*y^d - s = 0 ∧ -y*t = 0) ↔ s = 0 ∧ y = 0) ∧
      (s = 0 → ∀ x : L, x * (x^d - s) = 0 → x = 0) := by
  intro L _ _ s t y _ hy
  have hd' : d ≠ 0 := (lt_trans Nat.zero_lt_one hd).ne'
  have hc : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr hd'
  have unique (hs : s = 0) (x : L) (hx : x * (x^d - s) = 0) : x = 0 := by
    rw [hs, sub_zero, mul_eq_zero, pow_eq_zero_iff hd'] at hx
    exact hx.elim id id
  refine ⟨?_, unique⟩
  rw [vertical_derivative hd' hc hy]
  exact ⟨fun h => ⟨h.1, unique h.1 y hy⟩, fun h => ⟨h.1, by rw [h.2, neg_zero, zero_mul]⟩⟩

end ThickRoot

theorem Conjectures.LanglandsBridges.ThickRootDivisorDoublePushout : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [Nonempty I]
      (e b₀ bound : I → ℕ), (∀ i, 0 < e i ∧ Nat.Coprime (e i) p) →
      ∃ (d : ℕ) (a m : I → ℕ),
        1 < d ∧ Nat.Coprime d p ∧
        (∀ i, bound i < a i ∧ e i ∣ a i + 1 ∧ e i ∣ d + 1 ∧
          d * a i = 1 + e i * (b₀ i + m i)) ∧
        (∀ (R k L : Type) [CommRing R] [Nontrivial R] [Field k] [CharP k p]
          [Field L] [CharZero L] [IsAlgClosed L] (π : R →+* k) (j : R →+* L)
          (B : I → Polynomial R) (c : ∀ i, Fin (m i) → R),
          (∀ i, (B i).Monic ∧ (B i).natDegree = b₀ i ∧
            (B i).map π = Polynomial.X ^ b₀ i ∧
            ((B i).map j).Separable ∧ ((B i).map j).eval 0 ≠ 0) →
          (∀ i h, π (c i h) = 0 ∧ j (c i h) ≠ 0 ∧
            ((B i).map j).eval (j (c i h)) ≠ 0) →
          (∀ i, Function.Injective (fun h => j (c i h))) →
          ∀ i,
            let X := (Polynomial.X : Polynomial R)
            let D := X * (B i).comp (X ^ e i) * ∏ h, (X ^ e i - Polynomial.C (c i h))
            D.Monic ∧ D.natDegree = d*a i ∧
            D.map π = Polynomial.X ^ (d*a i) ∧ (D.map j).Separable ∧
            ∀ (E : Type) [Field E] (f : R →+* E) (ζ x y : E),
              ζ ^ e i = 1 →
              (D.map f).eval (ζ*x) = ζ * (D.map f).eval x ∧
              ((ζ ^ a i * y) ^ d - (D.map f).eval (ζ*x)) =
                ζ * (y^d - (D.map f).eval x) ∧
              ζ * ζ ^ a i = 1) ∧
        (∀ (P : ℕ → Type) [∀ j, AddCommGroup (P j)]
          (r : ∀ j, P (j+1) →+ P j) (D : ∀ j, P j) (L : P 0),
          (∀ j, Function.Surjective (r j)) →
          (∀ j, ∀ x : P (j+1), r j x = 0 → p • x = 0) →
          (∀ j, r j (D (j+1)) = D j) → d • L = D 0 →
          ∃! l : ∀ j, P j, l 0 = L ∧
            (∀ j, r j (l (j+1)) = l j) ∧ (∀ j, d • l j = D j)) ∧
        (∀ (R : Type) [CommRing R] [Nontrivial R] (s : R)
          (b : ℕ), 0 < b → (∀ x, x*s = 0 → x = 0) →
          let X := (Polynomial.X : Polynomial R)
          let f := X^b - Polynomial.C s
          let T := X*f
          f.Monic ∧ T.Monic ∧ f.natDegree = b ∧ T.natDegree = b+1 ∧
          (∀ h g : Polynomial R,
            (T ∣ h-g ↔ h.eval 0 = g.eval 0 ∧ f ∣ h-g)) ∧
          (∀ (x : R) (g : Polynomial R),
            ((∃ h : Polynomial R, h.eval 0 = x ∧ f ∣ h-g) ↔ s ∣ x - g.eval 0)) ∧
          (∀ (S : Type) [CommRing S] (φ : R →+* S),
            T.map φ = Polynomial.X * (Polynomial.X ^ b - Polynomial.C (φ s))) ∧
          (∀ (u : Rˣ) (z : R),
            T.eval ((u : R)*z) =
              (u : R)^(b+1) * (z * (z^b - ((u⁻¹ : Rˣ) : R)^b * s)))) ∧
        (∀ (R S : Type) [CommRing R] [CommRing S] (q : R →+* S),
          Function.Surjective q → (∀ x y, q x = 0 → q y = 0 → x*y = 0) →
          IsUnit (d : R) → ∀ (s : R) (z : S), IsUnit z → z^d = q s →
          ∃! u : R, q u = z ∧ u^d = s) ∧
        (∀ (R : Type) [CommRing R] (t : R),
          (∀ x : R, x*t = 0 → x = 0) →
          let f := (Polynomial.X : Polynomial R) *
            (Polynomial.X - Polynomial.C t)
          (∀ h : Polynomial R, (f ∣ h ↔ h.eval 0 = 0 ∧ h.eval t = 0)) ∧
          (∀ x y : R, ((∃ h : Polynomial R, h.eval 0 = x ∧ h.eval t = y) ↔ t ∣ x-y))) ∧
        (∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
          ∃ ζ : Fin d → k, Function.Injective ζ ∧ (∀ j, ζ j ^ d = 1) ∧
            (∀ (R : Type) [CommRing R] [Algebra k R] (t : R),
              (Polynomial.X : Polynomial R)^d - Polynomial.C (t^d) =
                ∏ j, (Polynomial.X - Polynomial.C (algebraMap k R (ζ j)*t))) ∧
            ∀ (i : I) (x y : k),
              (y * (y^d - x^(d*a i)) = 0 ↔
                y = 0 ∨ ∃ j, y = ζ j * x ^ a i) ∧
              (x ≠ 0 → Function.Injective (fun j => ζ j * x ^ a i)) ∧
              (y * (y^d - x^(d*a i)) = 0 →
                ((d+1 : k) * y^d - x^(d*a i) = 0 ↔ x = 0))) ∧
        (∀ (L : Type) [Field L] [CharZero L] (s t y : L),
          (s = 0 → t ≠ 0) → y * (y^d-s) = 0 →
          (((d+1 : L)*y^d - s = 0 ∧ -y*t = 0) ↔ s = 0 ∧ y = 0) ∧
          (s = 0 → ∀ x : L, x * (x^d - s) = 0 → x = 0))) := by
  intro p _ I _ _ e b₀ bound he
  obtain ⟨d, a, m, hd, hcp, hi⟩ := ThickRoot.indices p I e b₀ bound he
  have ha (i : I) : 0 < a i := Nat.lt_of_le_of_lt (Nat.zero_le _) (hi i).1
  refine ⟨d, a, m, hd, hcp, hi, ?_, ThickRoot.tower hcp, ThickRoot.gluePower,
    ThickRoot.liftRoot hd, ThickRoot.glueLinear, ThickRoot.roots a hd hcp ha,
    ThickRoot.jacobian hd⟩
  intro R k L _ _ _ _ _ _ _ π j B c hB hc hinj i
  exact ThickRoot.branch (p := p) (he i).1 (hi i).2.1 (hi i).2.2.2 π j
    (B i) (c i) (hB i) (hc i) (hinj i)
