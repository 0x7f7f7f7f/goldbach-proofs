import Mathlib

namespace PicardTest

open scoped Classical
open MvPowerSeries

abbrev GroupAt (d q : ℕ) := Fin d → ZMod q
abbrev Series (d : ℕ) (k : Type) [Field k] := MvPowerSeries (Fin d) k

noncomputable def jet {d q : ℕ} {k : Type} [Field k] (x : GroupAt d q) : Series d k :=
  ∏ i, (1 + X i) ^ (x i).val

noncomputable def gen {d q : ℕ} {k : Type} [Field k] [NeZero q] (b : GroupAt d q → k) :
    Series d k := ∑ x, C (b x) * jet x

end PicardTest

namespace PicardTest

open scoped Classical
open MvPowerSeries
variable {d q : ℕ} {k : Type} [Field k]

/-- Quotient by the series with no term in the box of side q. -/
private def box (d q : ℕ) (k : Type) [Field k] : Ideal (Series d k) := by
  refine { carrier := {f | ∀ v : Fin d →₀ ℕ, (∀ i, v i < q) → coeff v f = 0},
           zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro f g hf hg v hv
    rw [map_add, hf v hv, hg v hv, add_zero]
  · intro v _
    exact map_zero _
  · intro f g hg v hv
    change coeff v (f * g) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro a ha
    have he : a.1 + a.2 = v := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    have hb : ∀ i, a.2 i < q := by
      intro i
      have hi := hv i
      rw [← he, Finsupp.add_apply] at hi
      omega
    rw [hg _ hb, mul_zero]

private theorem boxOrder {f : Series d k} (h : f ∈ box d q k) :
    (q : ℕ∞) ≤ f.order :=
  nat_le_order fun v hv => h v fun i => lt_of_le_of_lt (Finsupp.le_degree i v) hv

private theorem boxCoeff {f g : Series d k}
    (h : Ideal.Quotient.mk (box d q k) f = Ideal.Quotient.mk (box d q k) g)
    (v : Fin d →₀ ℕ) (hv : ∀ i, v i < q) : coeff v f = coeff v g := by
  have hh : coeff v (f - g) = 0 := (Ideal.Quotient.eq.mp h) v hv
  exact sub_eq_zero.mp (by rwa [map_sub] at hh)

variable {l : ℕ} [Fact l.Prime] [CharP k l]

private theorem boxPow (i : Fin d) (m : ℕ) :
    (Ideal.Quotient.mk (box d (l^m) k) (1 + X i)) ^ (l^m) = 1 := by
  let : CharP (Series d k) l := (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).mpr (by
    rw [← map_natCast (C : k →+* Series d k), CharP.cast_eq_zero k l, map_zero])
  rw [← map_pow, add_pow_char_pow, one_pow, map_add, map_one]
  have h : (X i : Series d k) ^ (l^m) ∈ box d (l^m) k := by
    intro v hv
    exact X_pow_dvd_iff.mp (dvd_refl _) v (hv i)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, add_zero]

private theorem jetAdd (n : ℕ) (x y : GroupAt d (l^n)) :
    Ideal.Quotient.mk (box d (l^n) k) (jet (x + y)) =
      Ideal.Quotient.mk (box d (l^n) k) (jet x) * Ideal.Quotient.mk (box d (l^n) k) (jet y) := by
  simp only [jet, map_prod, map_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, ZMod.val_add, ← pow_eq_pow_mod _ (boxPow (k := k) (l := l) i n), pow_add]

private theorem jetDown (m n : ℕ) (hm : m ≤ n) (x : GroupAt d (l^(n+1))) :
    Ideal.Quotient.mk (box d (l^m) k) (jet x) =
    Ideal.Quotient.mk (box d (l^m) k) (jet (fun i : Fin d => ((x i).val : ZMod (l^n)))) := by
  simp only [jet, map_prod, map_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := boxPow (k := k) (l := l) i m
  obtain ⟨a,ha⟩ := pow_dvd_pow l hm
  have ht : (Ideal.Quotient.mk (box d (l^m) k) (1 + X i)) ^ (l^n) = 1 := by
    rw [ha, pow_mul, h, one_pow]
  rw [ZMod.val_natCast]
  exact pow_eq_pow_mod _ ht

end PicardTest

open PicardTest in
open MvPolynomial in
open scoped Classical in
private theorem prDetect {d q : ℕ} {k : Type} [Field k] [NeZero q]
    (b : GroupAt d q → k) (h : ∃ x, b x ≠ 0) :
    ∃ v : Fin d →₀ ℕ, (∀ i, v i < q) ∧ MvPowerSeries.coeff v (gen b) ≠ 0 := by
  let P : MvPolynomial (Fin d) k :=
    ∑ x : GroupAt d q, C (b x) * ∏ i, (1 + X i) ^ (x i).val
  let e (x : GroupAt d q) := Finsupp.indicator Finset.univ (fun i _ => (x i).val)
  have hinj : Function.Injective e := by
    intro x y he
    funext i
    apply ZMod.val_injective q
    simpa [e] using DFunLike.congr_fun he i
  have hn : P ≠ 0 := by
    let σ : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
      aeval (fun i : Fin d => (X i : MvPolynomial (Fin d) k) - 1)
    have hm (i : Fin d) : σ (1 + X i) = X i := by
      simp [σ, add_comm (1 : MvPolynomial (Fin d) k)]
    have hσ : σ P = ∑ x : GroupAt d q, C (b x) * ∏ i, X i ^ (x i).val := by
      simp only [P, map_sum, map_mul, map_prod, map_pow, hm]
      simp [σ]
    obtain ⟨x,hx⟩ := h
    have hc : (σ P).coeff (e x) = b x := by
      rw [hσ, coeff_sum, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
      · rw [coeff_C_mul, coeff_prod_X_pow _ (fun i => (x i).val), ite_eq_left rfl, mul_one]
      · intro y _ hy
        rw [coeff_C_mul, coeff_prod_X_pow _ (fun i => (y i).val),
          ite_eq_right (hinj.ne hy.symm), mul_zero]
    intro hz
    rw [hz, map_zero] at hc
    exact hx hc.symm
  obtain ⟨v,hv⟩ := support_nonempty.mpr hn
  refine ⟨v, ?_, ?_⟩
  · intro i
    apply lt_of_le_of_lt (le_degreeOf_of_mem_support i hv)
    unfold P
    apply lt_of_le_of_lt (degreeOf_sum_le _ _ _)
    apply (Finset.sup_lt_iff (Nat.pos_of_ne_zero (NeZero.ne q))).mpr
    intro x _
    apply lt_of_le_of_lt (degreeOf_mul_le _ _ _)
    rw [degreeOf_C, zero_add]
    apply lt_of_le_of_lt (degreeOf_prod_le _ _ _)
    refine lt_of_le_of_lt ?_ (ZMod.val_lt (x i))
    calc
      _ ≤ ∑ j : Fin d, (x j).val * max (degreeOf i (1 : MvPolynomial (Fin d) k))
            (degreeOf i (X j : MvPolynomial (Fin d) k)) := by
        refine Finset.sum_le_sum (fun j _ => (degreeOf_pow_le _ _ _).trans ?_)
        exact Nat.mul_le_mul_left _ (degreeOf_add_le _ _ _)
      _ = (x i).val := by simp [degreeOf_X, mul_ite]
  · have hcoe : gen b = (P : Series d k) := by
      change gen b = coeToMvPowerSeries.ringHom P
      simp only [P, map_sum, map_mul, map_prod, map_pow, map_add, map_one]
      simp [gen, jet]
    rw [hcoe, coeff_coe]
    exact mem_support_iff.mp hv

namespace PicardTest
open scoped Classical
open MvPowerSeries
variable {d l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l]

abbrev shrink (d l n : ℕ) (x : GroupAt d (l^(n+1))) : GroupAt d (l^n) :=
  fun i => ((x i).val : ZMod (l^n))

/-- The low coefficients visible at a fixed level are unchanged higher up. -/
private theorem stable (b : ∀ n : ℕ, GroupAt d (l^n) → k)
    (hc : ∀ n y, b n y =
      ∑ z ∈ Finset.univ.filter (fun z => shrink d l n z = y), b (n+1) z)
    (m n : ℕ) (hm : m ≤ n) :
    Ideal.Quotient.mk (box d (l^m) k) (gen (b m)) =
    Ideal.Quotient.mk (box d (l^m) k) (gen (b n)) := by
  let φ := Ideal.Quotient.mk (box d (l^m) k)
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [ih]
    simp only [gen, map_sum, map_mul]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (GroupAt d (l^(n+1))))
      (shrink d l n) (fun x => φ (C (b (n+1) x)) * φ (jet x))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hc n y, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have he := jetDown (k := k) (l := l) m n h x
    change φ (jet x) = φ (jet (shrink d l n x)) at he
    rw [(Finset.mem_filter.mp hx).2] at he
    exact congrArg (_ * ·) he.symm

private theorem bounded (b : ∀ n : ℕ, GroupAt d (l^n) → k)
    (hc : ∀ n y, b n y =
      ∑ z ∈ Finset.univ.filter (fun z => shrink d l n z = y), b (n+1) z)
    (hne : ∃ n x, b n x ≠ 0) :
    ∃ m c : ℕ, ∀ n, m ≤ n → (gen (b n)).order ≤ c := by
  obtain ⟨m, x, hx⟩ := hne
  obtain ⟨v, hv, ht⟩ := prDetect (b m) ⟨x, hx⟩
  refine ⟨m, Finsupp.degree v, fun n hn => order_le (d := v) ?_⟩
  rwa [← boxCoeff (stable b hc m n hn) v hv]

private theorem simultaneous {I : Type} [Fintype I] (b : I → ∀ n : ℕ, GroupAt d (l^n) → k)
    (hc : ∀ i n y, b i n y =
      ∑ z ∈ Finset.univ.filter (fun z => shrink d l n z = y), b i (n+1) z)
    (hne : ∀ i, ∃ n x, b i n x ≠ 0) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Ideal.Quotient.mk (box d (l^n) k) (∏ i, gen (b i n)) ≠ 0 := by
  choose m c h using fun i => bounded (b i) (hc i) (hne i)
  let n := N + (∑ i, m i) + (∑ i, c i)
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have hn : (∑ i, c i) < l^n := lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_pow_self hl)
  refine ⟨n, by unfold n; omega, fun he => ?_⟩
  have ho := boxOrder (Ideal.Quotient.eq_zero_iff_mem.mp he)
  rw [order_prod] at ho
  have hh : (l^n : ℕ) ≤ ∑ i, c i := by
    apply (Nat.cast_le (α := ℕ∞)).mp
    rw [Nat.cast_sum]
    apply ho.trans
    apply Finset.sum_le_sum
    intro i hi
    have hm := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hi
    exact h i n (by unfold n; omega)
  exact (not_le_of_gt hn) hh

end PicardTest

open scoped Classical in
private theorem prPrimitive {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {T : ℕ → Type} (a : ∀ n, T n → R) (ha : ∃ n z, a n z ≠ 0) :
    ∃ t : R, t ≠ 0 ∧ ∃ b : ∀ n, T n → R, (∀ n z, a n z = t * b n z) ∧
       ∃ n z, IsLocalRing.residue R (b n z) ≠ 0 := by
  let I := Ideal.span {x : R | ∃ n z, a n z = x}
  let t := Submodule.IsPrincipal.generator I
  have hdiv (n : ℕ) (z : T n) : t ∣ a n z :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
      (Ideal.subset_span (show ∃ n' z', a n' z' = a n z from ⟨n,z,rfl⟩))
  choose b hb using hdiv
  have ht : t ≠ 0 := by
    obtain ⟨n,z,hz⟩ := ha
    intro he
    exact hz ((hb n z).trans (by rw [he, zero_mul]))
  refine ⟨t,ht,b,hb,?_⟩
  by_contra! hn
  have hle : I ≤ Ideal.span {t} * IsLocalRing.maximalIdeal R := by
    apply Ideal.span_le.mpr
    rintro x ⟨n,z,rfl⟩
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨b n z, (IsLocalRing.residue_eq_zero_iff _).mp (hn n z), (hb n z).symm⟩
  have hm : t ∈ I := Submodule.IsPrincipal.generator_mem I
  obtain ⟨x,hx,he⟩ := Ideal.mem_span_singleton_mul.mp (hle hm)
  have hx1 : x = 1 := mul_left_cancel₀ ht (he.trans (mul_one t).symm)
  have hz := (IsLocalRing.residue_eq_zero_iff _).mpr hx
  rw [hx1,map_one] at hz
  exact one_ne_zero hz

open scoped Classical in
private theorem prFourier {H I R E S : Type} [AddCommGroup H] [Fintype H] [Fintype I]
    [CommRing R] [Field E] [IsAlgClosed E] [CharZero E] [CommRing S]
    (f : R →+* E) (hf : Function.Injective f) (φ : R →+* S)
    (u : H → S) (hu : ∀ x y, u (x+y) = u x * u y) (hu0 : u 0 = 1)
    (b : I → H → R) (hne : (∏ i, ∑ x, φ (b i x) * u x) ≠ 0) :
    ∃ χ : Multiplicative H →* Eˣ, ∀ i, (∑ x, f (b i x) * (χ (Multiplicative.ofAdd x) : E)) ≠ 0 := by
  classical
  let t : (I → H) → H := fun y => ∑ i, y i
  let c : H → R := fun x => ∑ y : I → H with t y = x, ∏ i, b i (y i)
  have hex (T : Type) [CommRing T] (g : R →+* T) (v : H → T)
      (hv : ∀ x y, v (x + y) = v x * v y) (hv0 : v 0 = 1) :
      (∏ i, ∑ x, g (b i x) * v x) = ∑ x, g (c x) * v x := by
    have hprod (y : I → H) (s : Finset I) : v (∑ i ∈ s, y i) = ∏ i ∈ s, v (y i) := by
      induction s using Finset.induction_on with
      | empty => simpa using hv0
      | @insert i s hi ih => rw [Finset.sum_insert hi, hv, ih, Finset.prod_insert hi]
    rw [Fintype.prod_sum, ← Finset.sum_fiberwise Finset.univ t]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [c]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.prod_mul_distrib, map_prod, ← hprod, show (∑ i, y i) = x from
      (Finset.mem_filter.mp hy).2]
  let D := Multiplicative H →* Eˣ
  let ev (x : H) : D →* E :=
    { toFun := fun χ => χ (Multiplicative.ofAdd x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he : Function.Injective ev := by
    intro x y h
    apply Multiplicative.ofAdd.injective
    apply (CommGroup.forall_apply_eq_apply_iff (Multiplicative H) (M := E)).mp
    intro χ
    exact Units.ext (congrArg (fun a : D →* E => a χ) h)
  have hli : LinearIndependent E (fun x : H => (ev x : D → E)) :=
    (linearIndependent_monoidHom D E).comp ev he
  by_contra! h
  have hz : ∑ x : H, f (c x) • (ev x : D → E) = 0 := by
    funext χ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change ∑ x, f (c x) * (χ (Multiplicative.ofAdd x) : E) = 0
    rw [← hex E f (fun y => (χ (Multiplicative.ofAdd y) : E))
      (by intros; simp) (by simp)]
    obtain ⟨i, hi⟩ := h χ
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hc (x : H) : c x = 0 := by
    apply hf
    rw [map_zero]
    exact Fintype.linearIndependent_iff.mp hli (fun y => f (c y)) hz x
  apply hne
  rw [hex S φ u hu hu0]
  simp [hc]

private theorem prRank : (by
  classical
  exact
    ∀ (l : ℕ) [Fact l.Prime] (g : ℕ) (R E : Type)
      [CommRing R] [IsDomain R] (hR : IsDiscreteValuationRing R)
      [Field E] [IsAlgClosed E] [CharZero E] (f : R →+* E),
      letI : IsDiscreteValuationRing R := hR
      (l ≠ 3 → 1 < g → Function.Injective f →
      (l : R) ∈ IsLocalRing.maximalIdeal R →
      let H := fun n : ℕ => Fin (2*g) → ZMod (l^n)
      let down := fun (n : ℕ) (x : H (n+1)) =>
        fun i : Fin (2*g) => ((x i).val : ZMod (l^n))
      let X := Σ n : ℕ, (Multiplicative (H n) →* Eˣ)
      let V := fun d : ℕ => Fin d → E
      ∀ (I J : Type) [Fintype I] [Fintype J]
        (a : I → ∀ n, H n → R)
        (b : J → ℤ) (u v : X → J → ℕ)
        (A : ∀ x j, V (u x j) →ₗ[E] V (v x j)),
        ((∀ i n y, a i n y =
          ∑ z ∈ (Finset.univ : Finset (H (n+1))).filter (fun z => down n z = y),
            a i (n+1) z) →
        (∀ i, ∃ n z, a i n z ≠ 0) →
        let good := fun x : X =>
          ∀ i, (∑ y : H x.1, f (a i x.1 y) * (x.2 (Multiplicative.ofAdd y) : E)) ≠ 0
        (∀ N : ℕ, ∃ x : X, N ≤ x.1 ∧ good x) →
        ∀ (B : X → J → ℤ → ℕ) (c d : X → J → ℕ) (w : Finset ℤ)
          (p : ∀ x j, V (u x j) →ₗ[E] V (B x j 0))
          (q : ∀ x j, V (B x j 0) →ₗ[E] V (v x j))
          (left : ∀ x j, V (d x j) →ₗ[E] V (B x j 0))
          (right : ∀ x j, V (B x j 0) →ₗ[E] V (c x j)),
          (0 ∈ w →
          (∀ x j, b j = ∑ h ∈ w, (-1 : ℤ) ^ h.natAbs * (B x j h : ℤ)) →
          (∀ x, (good x → ∀ j,
            c x j = 0 ∧ d x j = 0 ∧
            (∀ i : ℤ, (i ≠ 0 → B x j i = 0)) ∧
            A x j = (q x j).comp (p x j) ∧
            LinearMap.range (p x j) = LinearMap.ker (right x j) ∧
            LinearMap.range (left x j) = LinearMap.ker (q x j))) →
          (∀ x, (good x → ∀ j,
            b j = (Module.finrank E ↥(LinearMap.range (A x j)) : ℤ))) ∧
          (∀ N : ℕ, ∃ x : X, N ≤ x.1 ∧ good x ∧
            ∀ j, b j = (Module.finrank E ↥(LinearMap.range (A x j)) : ℤ)))))) := by
  intro l _ g R E _ _ hR _ _ _ f _ _ _ _ H down X V I J _ _ a b u v A _ _ good hgood
    B c d w p q left right hw hb h
  have hrank (x : X) (hx : good x) (j : J) :
      b j = (Module.finrank E ↥(LinearMap.range (A x j)) : ℤ) := by
    obtain ⟨hc,hd,hB,hA,hp,hq⟩ := h x hx j
    have hright : right x j = 0 := by
      apply LinearMap.ext
      intro y
      funext z
      exact Fin.elim0 (hc ▸ z)
    have hleft : left x j = 0 := by
      apply LinearMap.ext
      intro y
      have hy : y = 0 := by
        funext z
        exact Fin.elim0 (hd ▸ z)
      rw [hy, map_zero]
      rfl
    have htop := hp.trans (LinearMap.ker_eq_top.mpr hright)
    have hinj := LinearMap.ker_eq_bot.mp (hq.symm.trans (LinearMap.range_eq_bot.mpr hleft))
    rw [hA, LinearMap.range_comp_of_range_eq_top _ htop, LinearMap.finrank_range_of_inj hinj]
    rw [hb x j, Finset.sum_eq_single_of_mem 0 hw]
    · simp [V]
    · intro i _ hi
      rw [hB i hi, Nat.cast_zero, mul_zero]
  refine ⟨hrank,?_⟩
  intro N
  obtain ⟨x,hN,hx⟩ := hgood N
  exact ⟨x,hN,hx,hrank x hx⟩

theorem Conjectures.LanglandsBridges.PicardSimultaneousCharacterRank : (by
  classical
  exact
    ∀ (l : ℕ) [Fact l.Prime] (g : ℕ) (R E : Type)
      [CommRing R] [IsDomain R] (hR : IsDiscreteValuationRing R)
      [Field E] [IsAlgClosed E] [CharZero E] (f : R →+* E),
      letI : IsDiscreteValuationRing R := hR
      (l ≠ 3 → 1 < g → Function.Injective f →
      (l : R) ∈ IsLocalRing.maximalIdeal R →
      let H := fun n : ℕ => Fin (2*g) → ZMod (l^n)
      let down := fun (n : ℕ) (x : H (n+1)) =>
        fun i : Fin (2*g) => ((x i).val : ZMod (l^n))
      let X := Σ n : ℕ, (Multiplicative (H n) →* Eˣ)
      let V := fun d : ℕ => Fin d → E
      ∀ (I J : Type) [Fintype I] [Fintype J]
        (a : I → ∀ n, H n → R)
        (b : J → ℤ) (u v : X → J → ℕ)
        (A : ∀ x j, V (u x j) →ₗ[E] V (v x j)),
        ((∀ i n y, a i n y =
          ∑ z ∈ (Finset.univ : Finset (H (n+1))).filter (fun z => down n z = y),
            a i (n+1) z) →
        (∀ i, ∃ n z, a i n z ≠ 0) →
        let good := fun x : X =>
          ∀ i, (∑ y : H x.1, f (a i x.1 y) * (x.2 (Multiplicative.ofAdd y) : E)) ≠ 0
        ∀ (B : X → J → ℤ → ℕ) (c d : X → J → ℕ) (w : Finset ℤ)
          (p : ∀ x j, V (u x j) →ₗ[E] V (B x j 0))
          (q : ∀ x j, V (B x j 0) →ₗ[E] V (v x j))
          (left : ∀ x j, V (d x j) →ₗ[E] V (B x j 0))
          (right : ∀ x j, V (B x j 0) →ₗ[E] V (c x j)),
          (0 ∈ w →
          (∀ x j, b j = ∑ h ∈ w, (-1 : ℤ) ^ h.natAbs * (B x j h : ℤ)) →
          (∀ x, (good x → ∀ j,
            c x j = 0 ∧ d x j = 0 ∧
            (∀ i : ℤ, (i ≠ 0 → B x j i = 0)) ∧
            A x j = (q x j).comp (p x j) ∧
            LinearMap.range (p x j) = LinearMap.ker (right x j) ∧
            LinearMap.range (left x j) = LinearMap.ker (q x j))) →
          (∀ x, (good x → ∀ j,
            b j = (Module.finrank E ↥(LinearMap.range (A x j)) : ℤ))) ∧
          (∀ N : ℕ, ∃ x : X, N ≤ x.1 ∧ good x ∧
            ∀ j, b j = (Module.finrank E ↥(LinearMap.range (A x j)) : ℤ)))))) := by
  classical
  intro l _ g R E _ _ hR _ _ _ f hl hg hf hp H down X V I J _ _ a b u v A hc ha good
  apply prRank l g R E hR f hl hg hf hp I J a b u v A hc ha
  intro N
  let k := IsLocalRing.ResidueField R
  let ρ : R →+* k := IsLocalRing.residue R
  let : CharP k l := (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).mpr (by
    rw [← map_natCast ρ]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hp)
  choose t ht e he hne using fun i => prPrimitive (a i) (ha i)
  let r := fun i n y => ρ (e i n y)
  have hr : ∀ i n y, r i n y = ∑ z ∈ Finset.univ.filter (fun z => down n z = y), r i (n+1) z := by
    intro i n y
    have hh := hc i n y
    simp only [he, ← Finset.mul_sum] at hh
    have hz := mul_left_cancel₀ (ht i) hh
    simpa only [r, map_sum] using congrArg ρ hz
  obtain ⟨n, hn, hnz⟩ := PicardTest.simultaneous (d := 2*g) (l := l) (k := k) r hr hne N
  let φ := Ideal.Quotient.mk (PicardTest.box (2*g) (l^n) k)
  let ψ := (φ.comp MvPowerSeries.C).comp ρ
  let w := fun x : H n => φ (PicardTest.jet x)
  have hmain : (∏ i, ∑ y, ψ (e i n y) * w y) ≠ 0 := by
    simpa only [PicardTest.gen, r, ψ, w, φ, RingHom.comp_apply, map_prod, map_sum, map_mul]
      using hnz
  have hw0 : w 0 = 1 := by
    change φ (∏ i : Fin (2*g), (1 + MvPowerSeries.X i) ^ (0 : ZMod (l^n)).val) = 1
    simp
  obtain ⟨χ, hχ⟩ := prFourier f hf ψ w (PicardTest.jetAdd (l := l) (k := k) n)
    hw0 (fun i => e i n) hmain
  refine ⟨⟨n, χ⟩, hn, ?_⟩
  intro i
  change (∑ y : H n, f (a i n y) * (χ (Multiplicative.ofAdd y) : E)) ≠ 0
  simp only [he, map_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_ne_zero ((map_ne_zero_iff f hf).mpr (ht i)) (hχ i)
