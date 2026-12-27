import Mathlib

private theorem bc03Ratio {p : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (σ : K ≃ₐ[ℚ] K) (x : K) (hx : x ≠ 0) (hs : σ x = x ^ 2) :
    ∃ j < p, ζ ^ j = x := by
  have hpow (n : ℕ) : (σ ^ n) x = x ^ (2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change (σ ^ n) (σ x) = _
      rw [hs, map_pow, ih, pow_mul]
  have hfin : IsOfFinOrder x := by
    have he := hpow (orderOf σ)
    rw [pow_orderOf_eq_one] at he
    change x = _ at he
    have hlt : 1 < 2 ^ (orderOf σ) := one_lt_pow₀ (by decide) (orderOf_pos σ).ne'
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ (orderOf σ) - 1, by omega, ?_⟩
    apply mul_right_cancel₀ hx
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hlt.le, ← he]
  have hd := (IsPrimitiveRoot.orderOf x).dvd_of_isCyclotomicExtension p hfin.orderOf_pos.ne'
  have hroot : x ^ p = 1 := by
    apply σ.injective
    rw [map_pow, hs, ← pow_mul, map_one]
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  exact hζ.eq_pow_of_pow_eq_one hroot

private theorem bc03Phase {p : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (σ : K ≃ₐ[ℚ] K) (x X y Y : K) (hx : x ≠ 0) (hX : X ≠ 0)
    (he : x*X = y*Y)
    (hb : x^2 * σ X + X^2 * σ x = y^2 * σ Y + Y^2 * σ y) :
    (∃ j < p, x = ζ ^ j * y) ∨ (∃ j < p, x = ζ ^ j * Y) := by
  have aux (z Z : K) (hz : x * X = z * Z)
      (ht : x^2 * σ X = z^2 * σ Z) : ∃ j < p, x = ζ ^ j * z := by
    have hn : z ≠ 0 := left_ne_zero_of_mul (hz ▸ mul_ne_zero hx hX)
    have hs : σ (x/z) = (x/z)^2 := by
      have hu : σ X ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hX
      have hv : σ z ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hn
      rw [map_div₀, div_pow, div_eq_div_iff hv (pow_ne_zero _ hn)]
      apply mul_right_cancel₀ hu
      have hmap := congrArg σ hz
      rw [map_mul, map_mul] at hmap
      calc
        _ = z^2 * (σ x * σ X) := by ring
        _ = (z^2 * σ Z) * σ z := by rw [hmap]; ring
        _ = _ := by rw [← ht]; ring
    obtain ⟨j,hj,h⟩ := bc03Ratio hζ σ (x/z) (div_ne_zero hx hn) hs
    exact ⟨j,hj, (eq_div_iff hn).mp h |>.symm⟩
  have hp : (x^2 * σ X) * (X^2 * σ x) = (y^2 * σ Y) * (Y^2 * σ y) := by
    calc
      _ = (x*X)^2 * σ (x*X) := by rw [map_mul]; ring
      _ = _ := by rw [he, map_mul]; ring
  have hf : (x^2 * σ X - y^2 * σ Y) * (x^2 * σ X - Y^2 * σ y) = 0 := by
    linear_combination (x^2 * σ X) * hb - hp
  rcases mul_eq_zero.mp hf with h|h
  · exact Or.inl (aux y Y he (sub_eq_zero.mp h))
  · exact Or.inr (aux Y y (he.trans (mul_comm _ _)) (sub_eq_zero.mp h))

private theorem bc03Complex {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p)
    (P : Finset ℕ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ p)
    (a b : ℕ → ℝ) (ha : ∀ q ∈ P, a q = 1 ∨ a q = -1)
    (hb : ∀ q ∈ P, b q = 1 ∨ b q = -1) :
    let A := fun (c : ℕ → ℝ) (w : ℂ) => ∑ q ∈ P, (c q : ℂ) * w^q
    A a ζ ≠ 0 → ‖A a ζ‖^2 = ‖A b ζ‖^2 →
    ((A a ζ)^2 * star (A a (ζ^2))).re = ((A b ζ)^2 * star (A b (ζ^2))).re →
    (∃ j < p, A a ζ = ζ^j * A b ζ) ∨ (∃ j < p, A a ζ = ζ^j * star (A b ζ)) := by
  classical
  intro A h0 he ht
  have : Fact p.Prime := ⟨hp⟩
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have : IsCyclotomicExtension {p} ℚ K := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  let w : K := ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)⟩
  have hw : IsPrimitiveRoot w p :=
    (show IsPrimitiveRoot (K.val w) p from hz).of_map_of_injective K.val.injective
  have hir := Polynomial.cyclotomic.irreducible_rat hp.pos
  let u : (ZMod p)ˣ := Units.mk0 ((2:ℕ) : ZMod p) (by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega)
  let σ := (IsCyclotomicExtension.autEquivPow K hir).symm u
  have hs : σ w = w^2 := by
    rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K hir σ hw.pow_eq_one]
    simp only [σ, MulEquiv.apply_symm_apply]
    exact congrArg (w ^ ·) (ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega))
  let F := fun (c : ℕ → ℝ) (s : K) =>
    ∑ q ∈ P, (if c q = 1 then (1 : K) else -1) * s^q
  have ev (c : ℕ → ℝ) (hc : ∀ q ∈ P, c q = 1 ∨ c q = -1) (s : K) :
      K.val (F c s) = A c (K.val s) := by
    unfold F A
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rcases hc i hi with h|h <;> norm_num [h]
  have es (c : ℕ → ℝ) (s : K) : σ (F c s) = F c (σ s) := by
    simp [F, apply_ite σ]
  have ez : star ζ = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [Complex.star_def, Complex.conj_mul', hz.norm'_eq_one hp.ne_zero]
    simp
  have ec (c : ℕ → ℝ) (z : ℂ) : A c (star z) = star (A c z) := by
    simp [A]
  have ew : K.val w = ζ := rfl
  have ei : K.val w⁻¹ = star ζ := by rw [map_inv₀, ew, ez]
  have ha0 : F a w ≠ 0 := by
    intro h
    have h' := congrArg K.val h
    rw [ev a ha, ew, map_zero] at h'
    exact h0 h'
  have ha1 : F a w⁻¹ ≠ 0 := by
    intro h
    have h' := congrArg K.val h
    rw [ev a ha, ei, ec, map_zero, star_eq_zero] at h'
    exact h0 h'
  have he' : F a w * F a w⁻¹ = F b w * F b w⁻¹ := by
    apply (show Function.Injective K.val from K.val.injective)
    rw [map_mul, map_mul, ev a ha, ev a ha, ev b hb, ev b hb, ew, ei, ec, ec,
      Complex.star_def, Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast he
  have ht' : F a w ^ 2 * σ (F a w⁻¹) + F a w⁻¹ ^ 2 * σ (F a w) =
      F b w ^ 2 * σ (F b w⁻¹) + F b w⁻¹ ^ 2 * σ (F b w) := by
    apply (show Function.Injective K.val from K.val.injective)
    have hconj (x y : ℂ) : x^2 * star y + star (x^2) * y =
        ((2 * (x^2 * star y).re : ℝ) : ℂ) := by
      rw [← Complex.add_conj]
      simp
    simp only [es, map_inv₀, hs, map_add, map_pow, map_mul, ev a ha, ev b hb, ew,
      ← inv_pow, ← ez, ← star_pow, ec, hconj, ht]
  rcases bc03Phase hw σ _ _ _ _ ha0 ha1 he' ht' with ⟨j,hj,hj'⟩|⟨j,hj,hj'⟩
  · left
    refine ⟨j,hj,?_⟩
    simpa only [ev a ha, ev b hb, map_mul, map_pow, ew] using congrArg K.val hj'
  · right
    refine ⟨j,hj,?_⟩
    simpa only [ev a ha, ev b hb, map_mul, map_pow, ew, ei, ec] using congrArg K.val hj'

private theorem bcLin (p : ℕ) (hp : p.Prime) (ζ : ℂ) (hz : IsPrimitiveRoot ζ p)
    (S : Finset ℕ) (hs : S ⊆ Finset.range p) (hc : S.card < p) (a : ℕ → ℚ)
    (he : (∑ q ∈ S, (a q : ℂ) * ζ^q) = 0) : ∀ q ∈ S, a q = 0 := by
  obtain ⟨r,hr,hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.range p).card by simpa using hc)
  let b := fun q : ℕ => if q ∈ S then a q else 0
  have hb : (∑ i : Fin p, (b i.val : ℂ) * ζ^i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (b i : ℂ) * ζ ^ i)]
    rw [← Finset.sum_subset hs (by intro i _ hi; simp [b, hi])]
    refine (Finset.sum_congr rfl ?_).trans he
    intro i hi
    simp [b, hi]
  intro q hq
  have hh := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq hp hz (fun i => b i.val)).mp hb
    ⟨q, Finset.mem_range.mp (hs hq)⟩ ⟨r, Finset.mem_range.mp hr⟩
  simpa [b, hq, hr'] using hh

private theorem bcExp (p : ℕ) (a : ℕ → ℝ) (c : ℕ → ℚ) (P : Finset ℕ)
    (h : ∀ q ∈ P, (c q : ℝ) = a q) (k : ℕ) :
    (∑ q ∈ P, (a q : ℂ) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * k * q / p)) =
      ∑ q ∈ P, (c q : ℂ) * (Complex.exp (2 * (Real.pi:ℂ) * Complex.I / p) ^ k)^q := by
  apply Finset.sum_congr rfl
  intro q hq
  rw [← h q hq, Complex.ofReal_ratCast, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 2
  ring

private theorem bcSign (P : Finset ℕ) (a : ℕ → ℝ) (h : ∀ q ∈ P, a q = 1 ∨ a q = -1) :
    ∃ c : ℕ → ℚ, (∀ q ∈ P, (c q : ℝ) = a q) ∧ (∀ q ∈ P, c q ≠ 0) := by
  refine ⟨fun q => if a q = 1 then 1 else -1, ?_, ?_⟩
  · intro q hq
    rcases h q hq with hh | hh <;> norm_num [hh]
  · intro q _
    by_cases hh : a q = 1 <;> norm_num [hh]

private theorem bcSmall (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    2*((Finset.range p).filter Nat.Prime).card < p := by
  have hod := hp.eq_two_or_odd
  have he : ((Finset.range p).filter Nat.Prime).card ≤ (Finset.range (p/2)).card := by
    apply Finset.card_le_card_of_injOn (fun q => if q = 2 then 0 else q / 2)
    · intro q hq
      obtain ⟨hq, hpr⟩ := Finset.mem_filter.mp hq
      have hlt := Finset.mem_range.mp hq
      have odd := hpr.eq_two_or_odd
      apply Finset.mem_range.mpr
      dsimp only
      split <;> omega
    · intro x hx y hy heq
      have hpx := (Finset.mem_filter.mp hx).2
      have hpy := (Finset.mem_filter.mp hy).2
      have ox := hpx.eq_two_or_odd
      have oy := hpy.eq_two_or_odd
      have lx := hpx.two_le
      have ly := hpy.two_le
      dsimp only at heq
      split_ifs at heq <;> omega
  rw [Finset.card_range] at he
  omega

private theorem bcRigid (p j : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (hj : j < p) (neg : Bool) :
    let P := (Finset.range p).filter Nat.Prime
    (P.image (fun q => (j + (if neg then p-q else q)) % p)) = P → neg = false ∧ j = 0 := by
  intro P h
  have hod := hp.eq_two_or_odd
  have mod_case (n : ℕ) (hn : n < 2*p) :
      n % p = n ∧ n < p ∨ n % p = n - p ∧ p ≤ n := by
    by_cases hlt : n < p
    · exact Or.inl ⟨Nat.mod_eq_of_lt hlt,hlt⟩
    · exact Or.inr ⟨by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],by omega⟩
  have type (q : ℕ) (hq : q ∈ P) : q < p ∧ 2 ≤ q ∧ (q = 2 ∨ q % 2 = 1) := by
    obtain ⟨hlt, hpr⟩ := Finset.mem_filter.mp hq
    exact ⟨Finset.mem_range.mp hlt, hpr.two_le, hpr.eq_two_or_odd⟩
  have h2 : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num⟩
  have h3 : 3 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num⟩
  have h5 : 5 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num⟩
  have fwd (q : ℕ) (hq : q ∈ P) :
      (j + (if neg then p-q else q)) % p ∈ P := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  cases neg with
  | false =>
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h fwd
    by_cases hj0 : j % 2 = 0
    · have hf := type _ (fwd 2 h2)
      have hmod := mod_case (j+2) (by omega)
      omega
    · obtain ⟨q, hq, he⟩ := Finset.mem_image.mp (h.symm ▸ h2 : 2 ∈ P.image (fun q => (j + q) % p))
      have hq' := type q hq
      have hm := mod_case (j+q) (by omega)
      omega
  | true =>
    simp only [↓reduceIte] at fwd
    exfalso
    have aux (q : ℕ) (hq : q ∈ P) :
        (j < q ∧ ((j+p-q) = 2 ∨ (j+p-q) % 2 = 1)) ∨
        (q ≤ j ∧ ((j-q) = 2 ∨ (j-q) % 2 = 1)) := by
      have hlt := (type _ hq).1
      have hm := mod_case (j+(p-q)) (by omega)
      have hf := type _ (fwd q hq)
      omega
    have ha := aux 2 h2
    have hb := aux 3 h3
    have hc := aux 5 h5
    omega

private theorem bcMove (p j : ℕ) (hp : p.Prime) (ζ : ℂ) (hz : IsPrimitiveRoot ζ p)
    (P : Finset ℕ) (hs : P ⊆ Finset.range p) (b : ℕ → ℚ) (neg : Bool) :
    ζ^j * (if neg then star (∑ q ∈ P, (b q : ℂ)*ζ^q) else ∑ q ∈ P, (b q : ℂ)*ζ^q) =
      ∑ q ∈ P, (b q : ℂ)*ζ^((j + (if neg then p-q else q)) % p) := by
  have red (n : ℕ) : ζ^(n % p) = ζ^n := by
    rw [hz.eq_orderOf, pow_mod_orderOf]
  have he : star ζ = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [Complex.star_def, Complex.conj_mul', hz.norm'_eq_one hp.ne_zero]
    simp
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, red, pow_add]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  | true =>
    simp only [↓reduceIte, star_sum, Finset.mul_sum, red, pow_add]
    apply Finset.sum_congr rfl
    intro q hq
    have hpq : ζ^(p-q) = (ζ^q)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp (hs hq)).le]
      exact hz.pow_eq_one
    rw [star_mul, star_pow, he, inv_pow, hpq]
    simp
    ring

private theorem bcMatch (p : ℕ) (ζ : ℂ) (P : Finset ℕ)
    (hsub : P ⊆ Finset.range p) (hsize : 2*P.card < p)
    (hlin : ∀ S : Finset ℕ, S ⊆ Finset.range p → S.card < p → ∀ a : ℕ → ℚ,
      (∑ q ∈ S, (a q : ℂ) * ζ^q) = 0 → ∀ q ∈ S, a q = 0)
    (a b : ℕ → ℚ) (ha : ∀ q ∈ P, a q ≠ 0)
    (f : ℕ → ℕ) (hf : ∀ q ∈ P, f q < p)
    (he : (∑ q ∈ P, (a q : ℂ)*ζ^q) = ∑ q ∈ P, (b q : ℂ)*ζ^(f q)) :
    P.image f = P ∧ ∀ q ∈ P, a q = ∑ i ∈ P, if f i = q then b i else 0 := by
  let S := P ∪ P.image f
  have hs : S ⊆ Finset.range p := by
    apply Finset.union_subset hsub
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hf j hj)
  have hc : S.card < p := by
    have h := Finset.card_union_le P (P.image f)
    have h' := Finset.card_image_le (s := P) (f := f)
    unfold S
    omega
  let A := fun q => if q ∈ P then a q else 0
  let B := fun q => ∑ i ∈ P, if f i = q then b i else 0
  have hA : (∑ q ∈ S, (A q : ℂ)*ζ^q) = ∑ q ∈ P, (a q : ℂ)*ζ^q := by
    have ht : P ⊆ S := Finset.subset_union_left
    rw [← Finset.sum_subset ht (f := fun q => (A q : ℂ)*ζ^q)]
    · exact Finset.sum_congr rfl fun q hq => by simp [A,hq]
    · intro q _ hq
      simp [A,hq]
  have hB : (∑ q ∈ S, (B q : ℂ)*ζ^q) = ∑ i ∈ P, (b i : ℂ)*ζ^(f i) := by
    unfold B
    simp only [Rat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hf' : f i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    rw [Finset.sum_eq_single_of_mem _ hf']
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
  have h : ∀ q ∈ S, (fun q => A q - B q) q = 0 := by
    apply hlin S hs hc
    simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, hA, hB, he, sub_self]
  have eq (q : ℕ) (hq : q ∈ P) : a q = B q := by
    simpa [A, hq] using sub_eq_zero.mp (h q (Finset.mem_union_left _ hq))
  refine ⟨?_, eq⟩
  symm
  apply Finset.eq_of_subset_of_card_le _ Finset.card_image_le
  intro q hq
  by_contra hh
  apply ha q hq
  rw [eq q hq]
  exact Finset.sum_eq_zero (fun i hi => ite_eq_right fun heq => hh (Finset.mem_image.mpr ⟨i,hi,heq⟩))

private theorem bcEnd (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p)
    (ζ : ℂ) (hz : IsPrimitiveRoot ζ p)
    (a b : ℕ → ℚ) :
    let P := (Finset.range p).filter Nat.Prime
    (∀ q ∈ P, a q ≠ 0) →
    let x := ∑ q ∈ P, (a q : ℂ)*ζ^q
    let y := ∑ q ∈ P, (b q : ℂ)*ζ^q
    ((∃ j < p, x = ζ^j * y) ∨ (∃ j < p, x = ζ^j * star y)) →
    ∀ q ∈ P, a q = b q := by
  intro P ha x y h
  have hs : P ⊆ Finset.range p := Finset.filter_subset _ _
  have hex : ∃ (neg : Bool) (j : ℕ), j < p ∧ x = ζ^j * (if neg then star y else y) := by
    rcases h with ⟨j,hj,he⟩|⟨j,hj,he⟩
    · exact ⟨false, j, hj, he⟩
    · exact ⟨true, j, hj, he⟩
  obtain ⟨neg,j,hj,hx⟩ := hex
  obtain ⟨hi, hh⟩ := bcMatch p ζ P hs (bcSmall p hp h11) (bcLin p hp ζ hz)
    a b ha (fun q => (j + (if neg then p-q else q)) % p)
    (fun _ _ => Nat.mod_lt _ hp.pos) (hx.trans (bcMove p j hp ζ hz P hs b neg))
  obtain ⟨rfl,rfl⟩ := bcRigid p j hp h11 hj neg hi
  intro q hq
  rw [hh q hq, Finset.sum_eq_single_of_mem _ hq]
  · simp [Nat.mod_eq_of_lt (Finset.mem_range.mp (hs hq))]
  · intro i hmem hiq
    simp [Nat.mod_eq_of_lt (Finset.mem_range.mp (hs hmem)), hiq]

set_option maxHeartbeats 1600000 in
theorem Conjectures.TriangleLogSaving.Bc03 : (open scoped Classical in
∀ p : ℕ, Nat.Prime p → 11 ≤ p →
let P := (Finset.range p).filter Nat.Prime
let sig := fun a : ℕ → ℝ => ∀ q ∈ P, a q = 1 ∨ a q = -1
let A := fun (a : ℕ → ℝ) (k : ℕ) =>
 ∑ q ∈ P, (a q : ℂ) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * k * q / p)
let B := fun (a : ℕ → ℝ) (k : ℕ) => (A a k)^2 * (star (A a (2*k)))
∀ a b, sig a → sig b → ‖A a 1‖^2 = ‖A b 1‖^2 →
 (B a 1).re = (B b 1).re → ∀ q ∈ P, a q = b q) := by
  classical
  intro p hp h11 P sig A B a b ha hb he ht
  let ζ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / p)
  have hz : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨c,hc,hc'⟩ := bcSign P a ha
  obtain ⟨d,hd,_⟩ := bcSign P b hb
  let F := fun (v : ℕ → ℝ) (z : ℂ) => ∑ q ∈ P, (v q : ℂ)*z^q
  have cast (v : ℕ → ℝ) (e : ℕ → ℚ) (hv : ∀ q ∈ P, (e q : ℝ) = v q) (z : ℂ) :
      F v z = ∑ q ∈ P, (e q : ℂ)*z^q := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [← hv q hq, Complex.ofReal_ratCast]
  have ev (v : ℕ → ℝ) (e : ℕ → ℚ) (hv : ∀ q ∈ P, (e q : ℝ) = v q) (k : ℕ) :
      A v k = F v (ζ^k) := (bcExp p v e P hv k).trans (cast v e hv _).symm
  have h0 : F a ζ ≠ 0 := by
    rw [cast a c hc]
    intro h
    have h2 : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    have hsize : 2 * P.card < p := bcSmall p hp h11
    exact hc' 2 h2 (bcLin p hp ζ hz P (Finset.filter_subset _ _) (by omega) c h 2 h2)
  simp only [B, ev a c hc, ev b d hd, mul_one, pow_one] at he ht
  have hh := bc03Complex hp h11 P ζ hz a b ha hb h0 he ht
  change (∃ j < p, F a ζ = ζ ^ j * F b ζ) ∨ (∃ j < p, F a ζ = ζ ^ j * star (F b ζ)) at hh
  simp only [cast a c hc, cast b d hd] at hh
  intro q hq
  rw [← hc q hq, ← hd q hq, bcEnd p hp h11 ζ hz c d hc' hh q hq]
