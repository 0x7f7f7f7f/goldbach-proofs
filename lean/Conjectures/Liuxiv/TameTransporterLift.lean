import Mathlib

private theorem tameAvg {R A H : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype H] [Nonempty H] (m : Ideal R) (e : ℕ) (he : 0 < e)
    (hu : IsUnit (Fintype.card H : R)) (f : H → (A →ₐ[R] R))
    (hf : ∀ h i x, f h x - f i x ∈ m ^ e) :
    ∃ g : A →ₐ[R] R ⧸ (m ^ (e+1)), ∀ x, (Fintype.card H : R ⧸ (m ^ (e+1))) * g x =
      ∑ h, Ideal.Quotient.mk (m ^ (e+1)) (f h x) := by
  obtain ⟨c, hc⟩ := hu.exists_left_inv
  let p (x : A) := c * ∑ h, f h x
  have hp (x : A) : (Fintype.card H : R) * p x = ∑ h, f h x := by
    unfold p
    rw [← mul_assoc, mul_comm _ c, hc, one_mul]
  have hd (h : H) (x : A) : f h x - p x ∈ m ^ e := by
    have hsum := Ideal.mul_mem_left (m ^ e) c
      ((m ^ e).sum_mem (t := Finset.univ) (f := fun i => f h x - f i x) (fun i _ => hf h i x))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← mul_assoc, hc, one_mul] at hsum
    exact hsum
  have hz (x : A) : ∑ h, (f h x - p x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp, sub_self]
  have hmul (x y : A) : p (x * y) - p x * p y ∈ m ^ (e+1) := by
    have hsum : ∑ h, (f h x - p x) * (f h y - p y) =
        (∑ h, f h (x*y)) - (∑ h, f h x) * p y := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, map_mul]
      simp only [Finset.sum_sub_distrib] at hz
      rw [hz, mul_zero, sub_zero]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show p (x*y) - p x * p y = c * ∑ h, (f h x - p x) * (f h y - p y) by
      rw [hsum, mul_sub, ← mul_assoc c]]
    apply Ideal.mul_mem_left
    apply Ideal.pow_le_pow_right (show e+1 ≤ e+e by omega)
    rw [pow_add]
    exact (m^e * m^e : Ideal R).sum_mem fun h _ => Ideal.mul_mem_mul (hd h x) (hd h y)
  let q := Ideal.Quotient.mk (m ^ (e+1))
  let g : A →ₐ[R] R ⧸ (m ^ (e+1)) :=
    { toFun := fun x => q (p x)
      map_zero' := by simp [p]
      map_one' := by simp [p, hc]
      map_add' := by intros; simp [p, Finset.sum_add_distrib, mul_add]
      map_mul' := by
        intro x y
        change q (p (x*y)) = q (p x) * q (p y)
        rw [← map_mul]
        exact Ideal.Quotient.eq.mpr (hmul x y)
      commutes' := by
        intro r
        change q (p (algebraMap R A r)) = q r
        simp [p, ← mul_assoc, hc] }
  refine ⟨g, fun x => ?_⟩
  change _ * q (p x) = ∑ h, q (f h x)
  simpa only [map_mul, map_natCast, map_sum] using congrArg q (hp x)

private theorem tameWeights {R H I : Type} [CommRing R] [IsDomain R] [Group H]
    [Fintype I] [DecidableEq I] (a b : H →* Matrix I I R) (g : Matrix I I R)
    (hg : ∀ h, g * a h = b h * g) :
    ∀ (J : Type) [Fintype J] (w : J → H →* Rˣ)
      (P Q : J → Matrix I I R), Function.Injective w →
      (∀ h, a h = ∑ j, (w j h).val • P j) →
      (∀ h, b h = ∑ j, (w j h).val • Q j) →
      ∀ t : J → R, g * (∑ j, t j • P j) = (∑ j, t j • Q j) * g := by
  intro J _ w P Q hw ha hb t
  let χ (j : J) := (Units.coeHom R).comp (w j)
  have hχ : Function.Injective χ := by
    intro j k h
    apply hw
    ext x
    exact DFunLike.congr_fun h x
  have hi : LinearIndependent R (fun j (h : H) => (w j h).val) :=
    (linearIndependent_monoidHom H R).comp χ hχ
  have hPQ (j : J) : g * P j = Q j * g := by
    ext u v
    refine Fintype.linearIndependent_iffₛ.mp hi
      (fun i => (g * P i) u v) (fun i => (Q i * g) u v) ?_ j
    funext h
    have e := hg h
    rw [ha, hb, Matrix.mul_sum, Matrix.sum_mul] at e
    have he := congrArg (fun M : Matrix I I R => M u v) e
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using he
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hPQ]

private theorem tameAgree {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (X : Matrix (Fin n) (Fin n) A) (d : A) (hd : d * X.det = 1)
    (hgen : Algebra.adjoin R (Set.range (fun p : Fin n × Fin n => X p.1 p.2) ∪ {d}) = ⊤)
    (I : Ideal R) (f g : A →ₐ[R] R) (hfg : ∀ i j, f (X i j) - g (X i j) ∈ I) :
    ∀ x, f x - g x ∈ I := by
  let p := (Ideal.Quotient.mkₐ R I).comp f
  let q := (Ideal.Quotient.mkₐ R I).comp g
  have he : ∀ i j, p (X i j) = q (X i j) :=
    fun i j => Ideal.Quotient.eq.mpr (hfg i j)
  have heq : p = q := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro x (⟨⟨i,j⟩, rfl⟩ | hx)
    · exact he i j
    have hX : p.mapMatrix X = q.mapMatrix X := Matrix.ext he
    have hdet : p X.det = q X.det := by rw [p.map_det, q.map_det, hX]
    have hp : p d * p X.det = 1 := by rw [← map_mul, hd, map_one]
    have hq : p X.det * q d = 1 := by rw [hdet, mul_comm, ← map_mul, hd, map_one]
    rw [Set.mem_singleton_iff.mp hx]
    exact left_inv_eq_right_inv hp hq
  intro x
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun heq x)

private theorem tameLimit (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {A : Type} [CommRing A] [Algebra R A] {n : ℕ} {H : Type} [Group H]
    (X : Matrix (Fin n) (Fin n) A) (d : A) (hd : d * X.det = 1)
    (hgen : Algebra.adjoin R (Set.range (fun p : Fin n × Fin n => X p.1 p.2) ∪ {d}) = ⊤)
    (a b : H →* Matrix (Fin n) (Fin n) R) :
    let m := IsLocalRing.maximalIdeal R
    let pts := fun M => ∃ f : A →ₐ[R] R, M = X.map f
    (∀ e : ℕ, 0 < e → ∀ y, pts y →
      (∀ h i j, (y * a h - b h * y) i j ∈ m ^ e) →
      ∃ g, pts g ∧ (∀ h i j, (g * a h - b h * g) i j ∈ m ^ (e + 1)) ∧
        ∀ i j, (g - y) i j ∈ m ^ e) →
    ∀ e : ℕ, 0 < e → ∀ y, pts y →
      (∀ h i j, (y * a h - b h * y) i j ∈ m ^ e) →
      ∃ g, pts g ∧ (∀ h, g * a h = b h * g) ∧ ∀ i j, (g - y) i j ∈ m ^ e := by
  classical
  intro m pts step e he y hy hyc
  obtain ⟨f, rfl⟩ := hy
  let Point (k : ℕ) := {u : A →ₐ[R] R //
    ∀ h i j, (X.map u * a h - b h * X.map u) i j ∈ m ^ (e+k)}
  have advance (k : ℕ) (u : Point k) :
      ∃ v : Point (k+1), ∀ x, v.val x - u.val x ∈ m ^ (e+k) := by
    obtain ⟨_, ⟨v, rfl⟩, hv, hdiff⟩ :=
      step (e+k) (by omega) (X.map u.val) ⟨u.val, rfl⟩ u.property
    refine ⟨⟨v, by rw [← Nat.add_assoc]; exact hv⟩, ?_⟩
    exact tameAgree X d hd hgen _ v u.val hdiff
  choose nxt hnxt using advance
  let seq : ∀ k : ℕ, Point k := Nat.rec (motive := Point) ⟨f, hyc⟩ nxt
  let F (k : ℕ) := (seq k).val
  have compat (k l : ℕ) (hkl : k ≤ l) (x : A) : F l x - F k x ∈ m ^ (e+k) := by
    induction l, hkl using Nat.le_induction with
    | base => rw [sub_self]; exact Ideal.zero_mem _
    | succ l hl ih =>
      have hstep : F (l+1) x - F l x ∈ m ^ (e+l) := hnxt l (seq l) x
      rw [← sub_add_sub_cancel (F (l+1) x) (F l x) (F k x)]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.add_le_add_left hl e) hstep) ih
  let proj (k : ℕ) := (Ideal.Quotient.mkₐ R (m ^ k)).comp (F k)
  have hproj : ∀ {k l : ℕ} (hkl : k ≤ l),
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hkl)).comp (proj l) = proj k := by
    intro k l hkl
    apply AlgHom.ext
    intro x
    exact Ideal.Quotient.eq.mpr
      (Ideal.pow_le_pow_right (Nat.le_add_left k e) (compat k l hkl x))
  let g := IsAdicComplete.liftAlgHom m proj hproj
  have hg (k : ℕ) (x : A) :
      Ideal.Quotient.mk (m ^ k) (g x) = Ideal.Quotient.mk (m ^ k) (F k x) :=
    IsAdicComplete.mk_liftAlgHom m proj hproj k x
  refine ⟨X.map g, ⟨g, rfl⟩, ?_, ?_⟩
  · intro h
    apply Matrix.ext
    intro i j
    have hrow : (X.map g * a h) i = (b h * X.map g) i := by
      apply IsHausdorff.funext' m
      intro k u
      let q := Ideal.Quotient.mk (m ^ k)
      have hm : (X.map g).map q = (X.map (F k)).map q :=
        Matrix.ext (fun i j => hg k (X i j))
      change q ((X.map g * a h) i u) = q ((b h * X.map g) i u)
      rw [RingHom.map_matrix_mul, RingHom.map_matrix_mul, hm,
        ← RingHom.map_matrix_mul, ← RingHom.map_matrix_mul]
      exact Ideal.Quotient.eq.mpr
        (Ideal.pow_le_pow_right (Nat.le_add_left k e) ((seq k).property h i u))
    exact congrFun hrow j
  · intro i j
    apply Ideal.Quotient.eq.mp
    exact (hg e (X i j)).trans (Ideal.Quotient.eq.mpr (compat 0 e (Nat.zero_le _) (X i j)))

open Polynomial in
private theorem tameFixedField (k L : Type) [Field k] [Fintype k] [Field L] [Algebra k L]
    (x : L) (hx : x ^ Fintype.card k = x) : ∃ t : k, algebraMap k L t = x := by
  have sp : Splits (X ^ Fintype.card k - X : k[X]) := by
    rw [splits_iff_card_roots, natDegree_X_pow_sub_X Fintype.one_lt_card,
      FiniteField.roots_X_pow_card_sub_X k, ← Finset.card_def, Finset.card_univ]
  change x ∈ (algebraMap k L).range
  apply sp.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card)
  simp [Polynomial.IsRoot, hx]

private theorem tameFixedPoint (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (k : Type) [Field k] [Fintype k] [Algebra R k]
    (L : Type) [Field L] [Algebra k L] [Algebra R L] [IsScalarTower R k L]
    (X : Matrix (Fin n) (Fin n) A) (d : A) (hd : d * X.det = 1)
    (hadj : Algebra.adjoin R (Set.range (fun p : Fin n × Fin n => X p.1 p.2) ∪ {d}) = ⊤)
    (f : A →ₐ[R] L)
    (hfix : (X.map f).map (fun z => z ^ Fintype.card k) = X.map f) :
    ∃ g : A →ₐ[R] k, (X.map g).map (algebraMap k L) = X.map f := by
  let φ := (FiniteField.frobeniusAlgHom k L).restrictScalars R
  let f' := φ.comp f
  have hm : X.map f' = X.map f := hfix
  have he : f' = f := by
    apply AlgHom.ext_of_adjoin_eq_top hadj
    rintro z (⟨⟨i,j⟩,rfl⟩ | hz)
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) L => M i j) hm
    · have hz' : z = d := hz
      subst z
      have hdet : f' X.det = f X.det := by
        rw [AlgHom.map_det, AlgHom.map_det]
        exact congrArg Matrix.det hm
      have h1 : f d * f X.det = 1 := by rw [← map_mul, hd, map_one]
      have h2 : f' d * f X.det = 1 := by rw [← hdet, ← map_mul, hd, map_one]
      exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)
  let i := IsScalarTower.toAlgHom R k L
  have hf (t : A) : f t ∈ i.range :=
    tameFixedField k L (f t) (DFunLike.congr_fun he t)
  let e := AlgEquiv.ofInjective i i.injective
  let g := f.codRestrict i.range hf
  refine ⟨e.symm.toAlgHom.comp g, ?_⟩
  ext u v
  exact congrArg Subtype.val (e.apply_symm_apply (g (X u v)))

private theorem tameDescent (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (H : Type) [Group H] (k : Type) [Field k] [Fintype k] [Algebra R k]
    (L : Type) [Field L] [Algebra k L] [Algebra R L] [IsScalarTower R k L]
    (X : Matrix (Fin n) (Fin n) A) (d : A) (hd : d * X.det = 1)
    (hadj : Algebra.adjoin R (Set.range (fun p : Fin n × Fin n => X p.1 p.2) ∪ {d}) = ⊤) :
    let I := Fin n
    let r := algebraMap R k
    let pts := fun (S : Type) [CommRing S] [Algebra R S] (M : Matrix I I S) =>
      ∃ f : A →ₐ[R] S, M = X.map f
    (∀ (S : Type) [CommRing S] [Algebra R S], pts S 1 ∧
        ∀ U V, pts S U → pts S V → pts S (U * V⁻¹)) →
    ∀ (a b : H →* Matrix I I R),
      let red := fun M : Matrix I I R => (M.map r).map (algebraMap k L)
      let F := fun M : Matrix I I L => M.map (fun x => x ^ Fintype.card k)
      let C := fun z => pts L z ∧ ∀ h, z * red (a h) = red (a h) * z
      (∀ z, C z → ∃ c, C c ∧ z * F c = c) →
      ∀ x, pts L x → (∀ h, x * red (a h) = red (b h) * x) →
        ∃ y, pts k y ∧ (∀ h, y * (a h).map r = (b h).map r * y) ∧
          (F x = x → y.map (algebraMap k L) = x) := by
  intro I r pts hgrp a b red F C hLang x hx hconj
  have unit (M : Matrix I I L) (hM : pts L M) : IsUnit M.det := by
    obtain ⟨f, rfl⟩ := hM
    have hu : IsUnit X.det := isUnit_iff_exists_inv'.mpr ⟨d, hd⟩
    have h := hu.map f
    rw [AlgHom.map_det] at h
    exact h
  have inv (M : Matrix I I L) (hM : pts L M) : pts L M⁻¹ := by
    simpa only [one_mul] using (hgrp L).2 1 M (hgrp L).1 hM
  have mul (M N : Matrix I I L) (hM : pts L M) (hN : pts L N) : pts L (M * N) := by
    let _ := (N.isUnit_iff_isUnit_det.mpr (unit N hN)).invertible
    simpa only [Matrix.inv_inv_of_invertible] using (hgrp L).2 M N⁻¹ hM (inv N hN)
  let φ := FiniteField.frobeniusAlgHom k L
  have fm (M N : Matrix I I L) : F (M * N) = F M * F N :=
    Matrix.map_mul (f := φ)
  have fr (M : Matrix I I R) : F (red M) = red M := by
    ext i j
    exact φ.commutes (r (M i j))
  have fx : pts L (F x) := by
    obtain ⟨f, rfl⟩ := hx
    exact ⟨(φ.restrictScalars R).comp f, rfl⟩
  have fc (h : H) : F x * red (a h) = red (b h) * F x := by
    have hh := congrArg F (hconj h)
    rwa [fm, fm, fr, fr] at hh
  have fixed : ∃ y, pts L y ∧ (∀ h, y * red (a h) = red (b h) * y) ∧
      F y = y ∧ (F x = x → y = x) := by
    by_cases he : F x = x
    · exact ⟨x, hx, hconj, he, fun _ => rfl⟩
    let z := x⁻¹ * F x
    have ux := unit x hx
    have hz : C z := by
      refine ⟨mul _ _ (inv _ hx) fx, fun h => ?_⟩
      have e : x⁻¹ * red (b h) = red (a h) * x⁻¹ := by
        calc
          x⁻¹ * red (b h) = x⁻¹ * (red (b h) * x) * x⁻¹ := by
            rw [mul_assoc, x.mul_nonsing_inv_cancel_right _ ux]
          _ = red (a h) * x⁻¹ := by rw [← hconj, x.nonsing_inv_mul_cancel_left _ ux]
      unfold z
      rw [mul_assoc, fc, ← mul_assoc, e, mul_assoc]
    obtain ⟨c, ⟨hc, hc'⟩, hzc⟩ := hLang z hz
    refine ⟨x * c, mul _ _ hx hc, fun h => ?_, ?_, fun h => (he h).elim⟩
    · rw [mul_assoc, hc', ← mul_assoc, hconj, mul_assoc]
    · rw [fm]
      calc
        F x * F c = x * (z * F c) := by
          rw [← mul_assoc, show x * z = F x from x.mul_nonsing_inv_cancel_left _ ux]
        _ = x * c := by rw [hzc]
  obtain ⟨y, ⟨f, rfl⟩, hy, hfix, he⟩ := fixed
  obtain ⟨g, hg⟩ := tameFixedPoint R A n k L X d hd hadj f hfix
  refine ⟨X.map g, ⟨g, rfl⟩, fun h => ?_, fun h => hg.trans (he h)⟩
  apply Matrix.map_injective (algebraMap k L).injective
  simp only [Matrix.map_mul, hg]
  exact hy h

private theorem tameComplete {R : Type} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (e : ℕ) (he : 0 < e) : IsAdicComplete (I ^ e) R where
  haus' x h := by
    apply IsHausdorff.haus (I := I) inferInstance x
    intro n
    have t := h n
    rw [← pow_mul] at t
    exact t.mono (Submodule.pow_smul_top_le I R (Nat.le_mul_of_pos_left _ he))
  prec' f h := by
    have le (n : ℕ) : n ≤ e*n := Nat.le_mul_of_pos_left _ he
    obtain ⟨x,hx⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance (f := f)
      (fun {m n} mn => by
        have z := h mn
        rw [← pow_mul] at z
        exact z.mono (Submodule.pow_smul_top_le I R (le m)))
    refine ⟨x, fun n => ?_⟩
    have z := h (le n)
    rw [← pow_mul] at z ⊢
    exact z.trans (hx (e*n))

private theorem tameMean {R : Type} [CommRing R] {n : ℕ} {H : Type} [Group H] [Fintype H]
    (a b : H →* Matrix (Fin n) (Fin n) R) (y : Matrix (Fin n) (Fin n) R)
    (I : Ideal R) (g : Matrix (Fin n) (Fin n) R)
    (hu : IsUnit (Fintype.card H : R))
    (heq : ∀ i j, (Fintype.card H : R ⧸ I) * Ideal.Quotient.mk I (g i j) =
        ∑ h, Ideal.Quotient.mk I ((b h * y * a h⁻¹) i j)) :
    ∀ h i j, (g * a h - b h * g) i j ∈ I := by
  let F := Ideal.Quotient.mk I
  let z := fun h => b h * y * a h⁻¹
  have avg : (Fintype.card H : R ⧸ I) • g.map F = ∑ h, (z h).map F := by
    ext i j
    rw [Matrix.sum_apply,Matrix.smul_apply]
    exact heq i j
  have unit : IsUnit (Fintype.card H : R ⧸ I) := by simpa using hu.map F
  intro h i j
  have same : (g * a h).map F = (b h * g).map F := by
    rw [Matrix.map_mul,Matrix.map_mul]
    apply unit.smul_left_cancel.mp
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, avg, Matrix.sum_mul, Matrix.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun k => ?_
    rw [← Matrix.map_mul,← Matrix.map_mul]
    congr 1
    change z k * a h = b h * z (h⁻¹ * k)
    simp only [z,mul_inv_rev,inv_inv,map_mul,mul_assoc]
    rw [← mul_assoc (b h) (b h⁻¹),← map_mul b,mul_inv_cancel,map_one,one_mul]
  rw [Matrix.sub_apply, ← Ideal.Quotient.eq]
  exact congrArg (fun M => M i j) same

private theorem tameStep {R A H : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    [Group H] [Fintype H] {n : ℕ} (hu : IsUnit (Fintype.card H : R))
    (X : Matrix (Fin n) (Fin n) A) (d : A) (hd : d * X.det = 1)
    (hgen : Algebra.adjoin R (Set.range (fun p : Fin n × Fin n => X p.1 p.2) ∪ {d}) = ⊤)
    (a b : H →* Matrix (Fin n) (Fin n) R) :
    let pts := fun M => ∃ f : A →ₐ[R] R, M = X.map f
    (pts 1 ∧ ∀ U V, pts U → pts V → pts (U * V⁻¹)) →
    (∀ h, pts (a h) ∧ pts (b h)) →
    let m := IsLocalRing.maximalIdeal R
    ∀ (e : ℕ), 0 < e → ∀ y, pts y →
      (∀ h i j, (y * a h - b h * y) i j ∈ m ^ e) →
        ∃ g, pts g ∧ (∀ h i j, (g * a h - b h * g) i j ∈ m ^ (e+1)) ∧
          ∀ i j, (g - y) i j ∈ m ^ e := by
  classical
  intro pts closed hab m e he y hy hyc
  let z (h : H) := b h * y * a h⁻¹
  have unit (h : H) : a h * a h⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have ptz (h : H) : pts (z h) := by
    have t := closed.2 y (a h) hy (hab h).1
    rw [Matrix.inv_eq_right_inv (unit h)] at t
    have t' := closed.2 1 _ closed.1 t
    rw [one_mul] at t'
    have b' := closed.2 (b h) _ (hab h).2 t'
    have yi : IsUnit y.det := by
      obtain ⟨u,rfl⟩ := hy
      have h' := congrArg u hd
      rw [map_mul,map_one,u.map_det] at h'
      exact isUnit_iff_exists_inv'.mpr ⟨_, h'⟩
    have ai : IsUnit (a h⁻¹).det := by
      have k := congrArg Matrix.det (unit h)
      rw [Matrix.det_mul,Matrix.det_one] at k
      exact isUnit_iff_exists_inv'.mpr ⟨_, k⟩
    have iu : IsUnit (y * a h⁻¹).det :=
      (by rw [Matrix.det_mul]; exact yi.mul ai)
    unfold z
    rw [mul_assoc]
    rwa [Matrix.nonsing_inv_nonsing_inv _ iu] at b'
  have cong (h : H) (i j) : (z h) i j - y i j ∈ m ^ e := by
    let r := Ideal.Quotient.mk (m ^ e)
    have t : (y * a h).map r = (b h * y).map r :=
      Matrix.ext (fun k l => Ideal.Quotient.eq.mpr (hyc h k l))
    apply Ideal.Quotient.eq.mp
    have u : (z h).map r = y.map r := by
      unfold z
      rw [Matrix.map_mul,← t,← Matrix.map_mul,mul_assoc,unit,mul_one]
    exact congrArg (fun M => M i j) u
  choose f hf using ptz
  have near (h l : H) : ∀ x, f h x - f l x ∈ m ^ e := by
    apply tameAgree X d hd hgen
    intro i j
    have t := (m ^ e).sub_mem (cong h i j) (cong l i j)
    rw [sub_sub_sub_cancel_right,hf,hf] at t
    exact t
  obtain ⟨q,hq⟩ := tameAvg m e he hu f near
  let I := m^(e+1)
  have : IsAdicComplete I R := tameComplete m (e+1) (by omega)
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  let G := X.map g
  have eq (i j : Fin n) : (Fintype.card H : R ⧸ I) * Ideal.Quotient.mk I (G i j) =
      ∑ h, Ideal.Quotient.mk I (z h i j) := by
    have t := hq (X i j)
    rw [← hg] at t
    simp only [hf]
    exact t
  refine ⟨G,⟨g,rfl⟩,tameMean a b y I G hu eq,?_⟩
  intro i j
  have t : (Fintype.card H : R) * G i j - ∑ h, z h i j ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul,map_natCast,map_sum]
    exact eq i j
  have s : ∑ h, (z h i j - y i j) ∈ m ^ e :=
    Ideal.sum_mem _ (fun h _ => cong h i j)
  rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at s
  have v := (m^e).add_mem ((Ideal.pow_le_pow_right (Nat.le_succ e)) t) s
  rw [sub_add_sub_cancel,← mul_sub] at v
  obtain ⟨c,hc⟩ := hu.exists_left_inv
  have u := (m ^ e).mul_mem_left c v
  rw [← mul_assoc,hc,one_mul] at u
  exact u

set_option maxHeartbeats 1500000 in

theorem Conjectures.Liuxiv.TameTransporterLift : (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (A : Type) [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    (n : ℕ) (H : Type) [Group H] [Fintype H],
    IsUnit (Fintype.card H : R) →
    let I := Fin n
    let k := R ⧸ IsLocalRing.maximalIdeal R
    let r := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
    ∀ [Fintype k] (L : Type) [Field L] [Algebra k L] [Algebra R L] [IsScalarTower R k L]
      (X : Matrix I I A) (d : A),
      d * X.det = 1 →
      Algebra.adjoin R (Set.range (fun p : I × I => X p.1 p.2) ∪ {d}) = ⊤ →
      let pts := fun (S : Type) [CommRing S] [Algebra R S] (M : Matrix I I S) =>
        ∃ f : A →ₐ[R] S, M = X.map f
      (∀ (S : Type) [CommRing S] [Algebra R S], pts S 1 ∧
        ∀ U V, pts S U → pts S V → pts S (U * V⁻¹)) →
      ∀ (a b : H →* Matrix I I R), (∀ h, pts R (a h) ∧ pts R (b h)) →
        let red := fun M : Matrix I I R => (M.map r).map (algebraMap k L)
        let F := fun M : Matrix I I L => M.map (fun x => x ^ Fintype.card k)
        let C := fun z => pts L z ∧ ∀ h, z * red (a h) = red (a h) * z
        (∀ z, C z → ∃ c, C c ∧ z * F c = c) →
        ∀ x, pts L x → (∀ h, x * red (a h) = red (b h) * x) →
          (∃ g, pts R g ∧ (∀ h, g * a h = b h * g) ∧
            (F x = x → red g = x) ∧
            ∀ (J : Type) [Fintype J] (w : J → H →* Rˣ)
              (P Q : J → Matrix I I R), Function.Injective w →
              (∀ h, a h = ∑ j, (w j h).val • P j) →
              (∀ h, b h = ∑ j, (w j h).val • Q j) →
              ∀ t : J → R, g * (∑ j, t j • P j) = (∑ j, t j • Q j) * g) ∧
          ∀ (e : ℕ), 0 < e → ∀ y, pts R y →
            (∀ h i j, (y * a h - b h * y) i j ∈ IsLocalRing.maximalIdeal R ^ e) →
            ∃ g, pts R g ∧ (∀ h, g * a h = b h * g) ∧
              ∀ i j, (g - y) i j ∈ IsLocalRing.maximalIdeal R ^ e) := by
  intro R _ _ _ _ A _ _ _ n H _ _ hu I k r _ L _ _ _ _ X d hd hadj pts hgrp a b hab red F C hLang x hx hconj
  classical
  have step := tameStep hu X d hd hadj a b (hgrp R) hab
  have lift := tameLimit R X d hd hadj a b step
  refine ⟨?_,lift⟩
  let _ : Field k := Ideal.Quotient.field _
  obtain ⟨y,hy,cy,fixy⟩ := tameDescent R A n H k L X d hd hadj hgrp a b hLang x hx hconj
  obtain ⟨f,hf⟩ := hy
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := IsLocalRing.maximalIdeal R) f
  let Y := X.map g
  have Yeq : Y.map r = y := by rw [hf,← hg]; rfl
  have approx (h : H) (i j : I) :
      (Y * a h - b h * Y) i j ∈ IsLocalRing.maximalIdeal R ^ 1 := by
    rw [pow_one, Matrix.sub_apply, ← Ideal.Quotient.eq]
    have e : (Y * a h).map r = (b h * Y).map r := by
      rw [Matrix.map_mul, Matrix.map_mul, Yeq]
      exact cy h
    exact congrArg (fun M => M i j) e
  obtain ⟨z,hz,cz,near⟩ := lift 1 Nat.one_pos Y ⟨g,rfl⟩ approx
  refine ⟨z,hz,cz,?_,tameWeights a b z cz⟩
  intro h
  have E : z.map r = Y.map r := by
    ext i j
    apply Ideal.Quotient.eq.mpr
    simpa only [pow_one,Matrix.sub_apply] using near i j
  unfold red
  rw [E,Yeq]
  exact fixy h
