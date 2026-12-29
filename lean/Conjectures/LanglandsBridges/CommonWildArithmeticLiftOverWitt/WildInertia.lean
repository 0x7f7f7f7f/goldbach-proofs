import Mathlib

section WLActData

/-! Tame roots in the two algebraic closures. -/
namespace WL

def IsRootData (p : ℕ) {F : Type} [Field F] (z x : F) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ (x ^ n = 1 ∨ x ^ n = z)

def SpecialRoot (p : ℕ) {F : Type} [Field F] (z x : F) : Prop :=
  ∃ n : ℕ, (0 < n ∧ x ^ (p ^ n) = x) ∨ (¬ p ∣ n ∧ x ^ n = z)

theorem IsRootData.gal {p : ℕ} {K : Type} [Field K] {z : K} {x : AlgebraicClosure K}
    (h : IsRootData p (algebraMap K (AlgebraicClosure K) z) x)
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    IsRootData p (algebraMap K (AlgebraicClosure K) z) (g x) := by
  obtain ⟨n,hn,hp,he⟩ := h
  refine ⟨n,hn,hp,?_⟩
  rw [← map_pow]
  rcases he with h|h
  · exact Or.inl (h ▸ map_one g)
  · exact Or.inr (by rw [h,g.commutes])

theorem SpecialRoot.gal {p : ℕ} {E : Type} [Field E] {z : E} {x : AlgebraicClosure E}
    (h : SpecialRoot p (algebraMap E (AlgebraicClosure E) z) x)
    (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :
    SpecialRoot p (algebraMap E (AlgebraicClosure E) z) (g x) := by
  obtain ⟨n,hn|hn⟩ := h
  · exact ⟨n,Or.inl ⟨hn.1, by rw [← map_pow,hn.2]⟩⟩
  · exact ⟨n,Or.inr ⟨hn.1, by rw [← map_pow,hn.2,g.commutes]⟩⟩

theorem isRootData_iff {p : ℕ} [Fact p.Prime] {F : Type} [Field F] {z x : F}
    (hz : z ≠ 0) : IsRootData p z x ↔ SpecialRoot p z x ∧ x ≠ 0 := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨n,hn,hpn,he⟩
    constructor
    · rcases he with h|h
      · refine ⟨Nat.totient n,Or.inl ⟨Nat.totient_pos.mpr hn,?_⟩⟩
        have hmod := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hpn)
        simpa only [pow_one] using pow_eq_pow_of_modEq hmod h
      · exact ⟨n,Or.inr ⟨hpn,h⟩⟩
    · intro h
      rw [h,zero_pow hn.ne'] at he
      exact he.elim zero_ne_one hz.symm
  · rintro ⟨⟨n,⟨hn,he⟩ | ⟨hn,he⟩⟩,hx⟩
    · have hgt : 1 < p^n := one_lt_pow₀ hp.one_lt hn.ne'
      refine ⟨p^n - 1, by omega, ?_, Or.inl ?_⟩
      · intro h
        have h1 := Nat.dvd_sub (dvd_pow_self p hn.ne') h
        rw [Nat.sub_sub_self hgt.le] at h1
        exact hp.not_dvd_one h1
      · apply mul_right_cancel₀ hx
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hgt.le, he]
    · exact ⟨n, Nat.pos_of_ne_zero (fun h => hn (by rw [h]; exact dvd_zero _)), hn, Or.inr he⟩

structure RootReduction (p : ℕ) {K E Ω : Type} [Field K] [Field E]
    [NontriviallyNormedField Ω] (zK : K) (zE : E) (j : AlgebraicClosure K →+* Ω)
    (res : Ω → AlgebraicClosure E) : Prop where
  unit : ∀ x, IsRootData p (algebraMap K (AlgebraicClosure K) zK) x → ‖j x‖ = 1
  bij : Set.BijOn (fun x => res (j x))
    {x | IsRootData p (algebraMap K (AlgebraicClosure K) zK) x}
    {y | SpecialRoot p (algebraMap E (AlgebraicClosure E) zE) y ∧ y ≠ 0}

end WL

end WLActData

section WLActWild

/-! The kernel of the tame action and a valuation criterion for its finite images. -/
namespace WL

def wild (p : ℕ) {E : Type} [Field E] (z : E) :
    Subgroup (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) where
  carrier := {g | ∀ x, SpecialRoot p (algebraMap E (AlgebraicClosure E) z) x → g x = x}
  one_mem' _ _ := rfl
  mul_mem' hg hh x hx := by rw [AlgEquiv.mul_apply, hh x hx, hg x hx]
  inv_mem' {g} hg x hx := by
    apply g.injective
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hg x hx]

section
variable {E : Type} [Field E] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {p : ℕ} [Fact p.Prime] [CharP E p]

private theorem finite_period (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
    (x : AlgebraicClosure E) : ∃ n : ℕ, 0 < n ∧ (g^n) x = x := by
  have hx : IsIntegral E x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let f (n : ℕ) : (minpoly E x).rootSet (AlgebraicClosure E) :=
    ⟨(g^n) x, (isConjRoot_iff_mem_minpoly_rootSet hx).mp (isConjRoot_of_algEquiv x _)⟩
  obtain ⟨m,n,hne,h⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux (a b : ℕ) (hab : a < b) (he : f a = f b) :
      ∃ i : ℕ, 0 < i ∧ (g^i) x = x := by
    refine ⟨b-a, Nat.sub_pos_of_lt hab, (g^a).injective ?_⟩
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]
    exact congrArg Subtype.val he.symm
  exact (lt_or_gt_of_ne hne).elim (fun hmn => aux m n hmn h) (fun hnm => aux n m hnm h.symm)

private theorem nat_unit (v : Valuation (AlgebraicClosure E) Γ)
    {n : ℕ} (hn : ¬ p ∣ n) : v (n : AlgebraicClosure E) = 1 := by
  have hp : p.Prime := Fact.out
  have hn0 : (n : AlgebraicClosure E) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff _ p n).mp hn
  have hf : (n : AlgebraicClosure E)^p = n := map_natCast (frobenius _ p) n
  have hv : v (n : AlgebraicClosure E) ≠ 0 := ((map_ne_zero v).mpr hn0)
  apply (pow_left_inj₀ zero_le zero_le (show p - 1 ≠ 0 by have := hp.one_lt; omega)).mp
  apply mul_right_cancel₀ hv
  rw [← pow_succ, Nat.sub_add_cancel hp.one_le, ← map_pow, hf, one_pow, one_mul]

private theorem tame_period (v : Valuation (AlgebraicClosure E) Γ)
    {z : E} {g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E} (hg : g ∈ wild p z)
    (hdrop : ∀ h ∈ wild p z, ∀ x, x ≠ 0 → v (h x - x) < v x)
    {n : ℕ} (hn : ¬ p ∣ n) (x : AlgebraicClosure E) (hx : (g^n) x = x) :
    g x = x := by
  by_contra hne
  let d := g x - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have ht (i : ℕ) : v ((g^i) x - x - (i : AlgebraicClosure E) * d) < v d := by
    induction i with
    | zero => simpa using (show 0 < v d from lt_of_le_of_ne zero_le ((map_ne_zero v).mpr hd).symm)
    | succ i ih =>
      have hc := hdrop _ ((wild p z).pow_mem hg i) d hd
      have he : (g^(i+1)) x - x - ((i+1 : ℕ) : AlgebraicClosure E) * d =
          ((g^i) d - d) + ((g^i) x - x - (i : AlgebraicClosure E) * d) := by
        dsimp [d]
        rw [map_sub, pow_succ, AlgEquiv.mul_apply, Nat.cast_succ]
        ring
      rw [he]
      exact (v.map_add _ _).trans_lt (max_lt hc ih)
  have h := ht n
  rw [hx, sub_self, zero_sub, v.map_neg, map_mul, nat_unit v hn, one_mul] at h
  exact (lt_irrefl _ h)

private theorem p_period (v : Valuation (AlgebraicClosure E) Γ)
    {z : E} {g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E} (hg : g ∈ wild p z)
    (hdrop : ∀ h ∈ wild p z, ∀ x, x ≠ 0 → v (h x - x) < v x)
    (x : AlgebraicClosure E) : ∃ a : ℕ, (g^(p^a)) x = x := by
  obtain ⟨n,hn,hx⟩ := finite_period g x
  have hp : p.Prime := Fact.out
  obtain ⟨a,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  rw [he,pow_mul] at hx
  exact ⟨a, tame_period v ((wild p z).pow_mem hg _) hdrop hb x hx⟩

private theorem fix_pow {g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    {x : AlgebraicClosure E} {m n : ℕ} (h : (g^m) x = x) (hd : m ∣ n) : (g^n) x = x := by
  obtain ⟨a,rfl⟩ := hd
  rw [pow_mul]
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem wild_image_from_drop (v : Valuation (AlgebraicClosure E) Γ)
    {z : E} (hdrop : ∀ h ∈ wild p z, ∀ x, x ≠ 0 → v (h x - x) < v x)
    {F : Type} [Group F] (θ : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →* F)
    (hθ : ∃ S : Finset (AlgebraicClosure E), ∀ g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E,
      (∀ x ∈ S, g x = x) → θ g = 1) : IsPGroup p ((wild p z).map θ) := by
  obtain ⟨S,hS⟩ := hθ
  intro y
  obtain ⟨g,hg,he⟩ := y.property
  choose a ha using p_period v hg hdrop
  refine ⟨S.sup a, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← he, ← map_pow]
  exact hS _ (fun x hx => fix_pow (ha x) (pow_dvd_pow p (Finset.le_sup hx)))

end

end WL

end WLActWild

section WLActScale

/-! Removal of the value-group contribution to the tame action. -/
namespace WL

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP E p]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem wild_fixes_parameter_root {z : E}
    {g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E} (hg : g ∈ wild p z)
    {n : ℕ} (hn : 0 < n) {x : AlgebraicClosure E}
    (hx : x ^ n = algebraMap E (AlgebraicClosure E) z) : g x = x := by
  have hp : p.Prime := Fact.out
  obtain ⟨a,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  rw [he,pow_mul] at hx
  apply iterateFrobenius_inj _ p a
  rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow]
  exact hg _ ⟨b,Or.inr ⟨hb,hx⟩⟩

theorem wild_scale (v : Valuation (AlgebraicClosure E) Γ) {z : E}
    (hv : ∀ a : E, a ≠ 0 → ∃ m : ℤ, v (algebraMap E (AlgebraicClosure E) a) =
      v (algebraMap E (AlgebraicClosure E) z)^m)
    {g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E} (hg : g ∈ wild p z)
    {x : AlgebraicClosure E} (hx : x ≠ 0) :
    ∃ c : AlgebraicClosure E, v x = v c ∧ g c = c := by
  obtain ⟨n,r,hn,_,he⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := E) x)
  have hr : r ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at he
    exact pow_ne_zero _ ((map_ne_zero v).mpr hx) he
  obtain ⟨m,hm⟩ := hv r hr
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E (AlgebraicClosure E) z) hn
  refine ⟨a^m, ?_, by rw [map_zpow₀, wild_fixes_parameter_root hg hn ha]⟩
  apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
  rw [he,hm,← ha,map_pow,map_zpow₀,← zpow_natCast, zpow_comm, zpow_natCast]

theorem wild_drop (v : Valuation (AlgebraicClosure E) Γ) {z : E}
    (hv : ∀ a : E, a ≠ 0 → ∃ m : ℤ, v (algebraMap E (AlgebraicClosure E) a) =
      v (algebraMap E (AlgebraicClosure E) z)^m)
    (hi : ∀ (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) x, v (g x) = v x)
    (hu : ∀ y, v y = 1 → ∃ b, SpecialRoot p (algebraMap E (AlgebraicClosure E) z) b ∧
      v (y-b) < 1) : ∀ g ∈ wild p z, ∀ x, x ≠ 0 → v (g x - x) < v x := by
  intro g hg x hx
  obtain ⟨c,hv',hc⟩ := wild_scale v hv hg hx
  have hx' := (map_ne_zero v).mpr hx
  have hc' : c ≠ 0 := (map_ne_zero v).mp (by rwa [← hv'])
  have hy : v (x/c) = 1 := by rw [map_div₀,← hv',div_self hx']
  obtain ⟨b,hb,h⟩ := hu _ hy
  have h' := (hi g (x/c-b)).trans_lt h
  rw [map_sub,map_div₀,hc,hg b hb] at h'
  have h'' := v.map_sub_lt h' h
  rw [sub_sub_sub_cancel_right,← sub_div,map_div₀,← hv'] at h''
  exact (div_lt_one₀ (zero_lt_iff.mpr hx')).mp h''

end WL

end WLActScale

section WLActApprox

/-! Reduction of a normalized polynomial relation gives a constant approximation. -/
namespace WL

open Polynomial

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {E k L : Type} [Field E] [Field k] [Field L]

theorem approximate_relation [Algebra E L] [Algebra k L] (v : Valuation L Γ)
    (hsmall : ∀ a : E, v (algebraMap E L a) ≤ 1 →
      ∃ b : k, v (algebraMap E L a - algebraMap k L b) < 1)
    {y : L} (hy : v y = 1) (ha : IsAlgebraic E y) :
    ∃ P : Polynomial k, P ≠ 0 ∧ v (aeval y P) < 1 := by
  let f := minpoly E y
  let s := Finset.range (f.natDegree+1)
  let a (i : ℕ) := algebraMap E L (f.coeff i)
  have hd : f.natDegree ∈ s := Finset.self_mem_range_succ _
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => v (a i)) ⟨_,hd⟩
  have hj' : 1 ≤ v (a j) := by
    have hm : f.coeff f.natDegree = 1 := minpoly.monic ha.isIntegral
    have hd' : a f.natDegree = 1 := (congrArg (algebraMap E L) hm).trans (map_one _)
    exact (show 1 = v (a f.natDegree) by rw [hd',map_one]).trans_le (hmax _ hd)
  have hj0 : a j ≠ 0 := (map_ne_zero v).mp (zero_lt_one.trans_le hj').ne'
  have hc (i : ℕ) : ∃ b : k, i ∈ s → v (a i / a j - algebraMap k L b) < 1 := by
    by_cases hi : i ∈ s
    · have h : v (algebraMap E L (f.coeff i / f.coeff j)) ≤ 1 := by
        rw [map_div₀,map_div₀]
        exact (div_le_one₀ (zero_lt_one.trans_le hj')).mpr (hmax i hi)
      obtain ⟨b,hb⟩ := hsmall _ h
      rw [map_div₀] at hb
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose b hb using hc
  let P : Polynomial k := ∑ i ∈ s, C (b i) * X^i
  have hP : P ≠ 0 := by
    intro h
    have hcoeff : P.coeff j = b j := by
      simp [P,hj]
    have he := hb j hj
    rw [h,coeff_zero] at hcoeff
    rw [← hcoeff,map_zero,sub_zero,div_self hj0,map_one] at he
    exact lt_irrefl _ he
  have hzero : (∑ i ∈ s, a i / a j * y^i) = 0 := by
    have he : (∑ i ∈ s, a i * y^i) = 0 := by
      have hz : aeval y f = 0 := minpoly.aeval E y
      rw [aeval_eq_sum_range] at hz
      simpa only [Algebra.smul_def] using hz
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,he,zero_div]
  refine ⟨P,hP,?_⟩
  rw [← v.map_neg, ← zero_sub, ← hzero]
  simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X, ← Finset.sum_sub_distrib]
  apply v.map_sum_lt' zero_lt_one
  intro i hi
  rw [← sub_mul,map_mul,map_pow,hy,one_pow,mul_one]
  exact hb i hi

theorem constant_special {p : ℕ} [Finite k] [CharP k p] [Algebra k L]
    {x : L} (hx : IsAlgebraic k x) (z : L) : SpecialRoot p z x := by
  let B := IntermediateField.adjoin k {x}
  let : FiniteDimensional k B := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let : Finite B := Module.finite_of_finite k
  let : Fintype B := Fintype.ofFinite _
  let : CharP B p := charP_of_injective_ringHom (algebraMap k B).injective p
  obtain ⟨n,_,hn⟩ := FiniteField.card B p
  let b : B := ⟨x,IntermediateField.mem_adjoin_simple_self k x⟩
  refine ⟨n,Or.inl ⟨n.2,?_⟩⟩
  rw [← hn]
  exact congrArg (fun b : B => (b : L)) (FiniteField.pow_card b)

theorem constant_approx {p : ℕ} [Finite k] [CharP k p] [Algebra k L] [IsAlgClosed L]
    (v : Valuation L Γ) {P : Polynomial k} (hP : P ≠ 0) {y : L} (hv : v (aeval y P) < 1)
    (z : L) : ∃ b, SpecialRoot p z b ∧ v (y-b) < 1 := by
  have hs : (P.map (algebraMap k L)).Splits := IsAlgClosed.splits _
  rw [hs.aeval_eq_prod_aroots, map_mul,
    FiniteField.valuation_algebraMap_eq_one v _ (leadingCoeff_ne_zero.mpr hP),
    one_mul,map_multiset_prod,Multiset.map_map] at hv
  by_contra! h
  apply hv.not_ge
  apply Multiset.one_le_prod_map
  intro b hb
  have halg : IsAlgebraic k b := ⟨P, hP, (mem_aroots.mp hb).2⟩
  exact h b (constant_special halg z)

end WL

end WLActApprox

section WLActSpectral

/-! Invariant extensions of valuations transported from complete ultrametric fields. -/
namespace WL

open scoped NNReal

private theorem spectral_extension (E : Type) [NontriviallyNormedField E]
    [IsUltrametricDist E] [CompleteSpace E] :
    ∃ v : Valuation (AlgebraicClosure E) ℝ≥0,
      (∀ a : E, v (algebraMap E (AlgebraicClosure E) a) = ‖a‖₊) ∧
      ∀ (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) x, v (g x) = v x := by
  let v : Valuation (AlgebraicClosure E) ℝ≥0 := {
    toFun x := ⟨spectralNorm E _ x, spectralNorm_nonneg x⟩
    map_zero' := NNReal.eq spectralNorm_zero
    map_one' := NNReal.eq spectralNorm_one
    map_mul' x y := NNReal.eq (spectralAlgNorm_mul x y)
    map_add_le_max' x y := by
      have h := isNonarchimedean_spectralNorm (K := E) x y
      exact le_max_iff.mpr (le_max_iff.mp h) }
  exact ⟨v, fun a => NNReal.eq (spectralNorm_extends a),
    fun g x => NNReal.eq (spectralNorm_eq_of_equiv g x).symm⟩

theorem valuation_extension {E K : Type} [Field E] [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (e : E ≃+* K) :
    ∃ v : Valuation (AlgebraicClosure E) ℝ≥0,
      (∀ a : E, v (algebraMap E (AlgebraicClosure E) a) = ‖e a‖₊) ∧
      ∀ (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) x, v (g x) = v x := by
  let ne : NontriviallyNormedField E := {
    NormedField.induced E K e e.injective with
    non_trivial := by
      obtain ⟨x,hx⟩ := NontriviallyNormedField.non_trivial (α := K)
      refine ⟨e.symm x,?_⟩
      change 1 < ‖e (e.symm x)‖
      rwa [e.apply_symm_apply] }
  have hi : Isometry e := fun _ _ => rfl
  have : CompleteSpace E :=
    (completeSpace_congr (e := e.toEquiv) hi.isUniformEmbedding).mpr inferInstance
  have : IsUltrametricDist E := by
    constructor
    intro x y z
    exact IsUltrametricDist.dist_triangle_max (e x) (e y) (e z)
  exact spectral_extension E

end WL

end WLActSpectral

section WLActLaurent

/-! Values and residue representatives in the power series fraction field. -/
namespace WL

open scoped NNReal WithZero Valued
open IsDedekindDomain.HeightOneSpectrum

variable {k : Type} [Field k]

private theorem laurent_residue {a : LaurentSeries k} (h : Valued.v a ≤ 1) :
    ∃ b : k, Valued.v (a - algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C b)) < 1 := by
  obtain ⟨f,hf⟩ := (LaurentSeries.val_le_one_iff_eq_coe k a).mp h
  refine ⟨PowerSeries.constantCoeff f,?_⟩
  rw [← hf,← LaurentSeries.coe_algebraMap,← map_sub,LaurentSeries.valuation_def,
    valuation_of_algebraMap,intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr (by simp))

private theorem laurent_discrete {a : LaurentSeries k} (ha : a ≠ 0) :
    ∃ m : ℤ, Valued.v a =
      Valued.v ((algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X)^m) := by
  have hv : Valued.v a ≠ 0 := (map_ne_zero (Valued.v (R := LaurentSeries k))).mpr ha
  refine ⟨-WithZero.log (Valued.v a),?_⟩
  have he : Valued.v (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X) =
      WithZero.exp (-1 : ℤ) := by
    rw [LaurentSeries.valuation_def, valuation_of_algebraMap,PowerSeries.intValuation_X]
  rw [map_zpow₀,he,← WithZero.exp_zsmul,zsmul_eq_mul,mul_neg_one,Int.cast_id,neg_neg,WithZero.exp_log hv]

noncomputable abbrev laurentRank (k : Type) [Field k] :
    (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne ((PowerSeries.idealX k).valuation (LaurentSeries k))
    (e := 2) (by norm_num)

section
variable [(Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).RankOne]

theorem laurent_constants {a : LaurentSeries k} (h : ‖a‖₊ ≤ 1) :
    ∃ b : k, ‖a - algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C b)‖₊ < 1 := by
  have hv := Valued.toNormedField.norm_le_one_iff.mp (show ‖a‖ ≤ 1 from h)
  obtain ⟨b,hb⟩ := laurent_residue hv
  exact ⟨b,Valued.toNormedField.norm_lt_one_iff.mpr hb⟩

theorem laurent_powers {a : LaurentSeries k} (ha : a ≠ 0) :
    ∃ m : ℤ, ‖a‖₊ = ‖algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X‖₊^m := by
  obtain ⟨m,hm⟩ := laurent_discrete ha
  refine ⟨m,?_⟩
  rw [← nnNorm_zpow]
  exact NNReal.eq (le_antisymm (Valued.toNormedField.norm_le_iff.mpr hm.le)
    (Valued.toNormedField.norm_le_iff.mpr hm.ge))

end

end WL

end WLActLaurent

section WLActImage

/-! Wild inertia in finite quotients of the power series fraction field. -/
namespace WL

open scoped NNReal WithZero Valued

section

variable {k E : Type} [Field k] [Field E]
  [Algebra (PowerSeries k) E] [(Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).RankOne]
  (e : E ≃ₐ[PowerSeries k] LaurentSeries k)
  (v : Valuation (AlgebraicClosure E) ℝ≥0)
  (he : ∀ a : E, v (algebraMap E (AlgebraicClosure E) a) = ‖e a‖₊)

include he

private theorem powers_base (a : E) (ha : a ≠ 0) :
    ∃ m : ℤ, v (algebraMap E (AlgebraicClosure E) a) =
      v (algebraMap E (AlgebraicClosure E) (algebraMap (PowerSeries k) E PowerSeries.X))^m := by
  rw [he,he,e.commutes]
  exact laurent_powers ((map_ne_zero e).mpr ha)

private theorem residue_base {p : ℕ} [Finite k] [CharP k p]
    (z : AlgebraicClosure E) (y : AlgebraicClosure E) (hy : v y = 1) :
    ∃ b, SpecialRoot p z b ∧ v (y-b) < 1 := by
  let A : Algebra k (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp ((algebraMap (PowerSeries k) E).comp
      PowerSeries.C)).toAlgebra
  have hsmall (a : E) (ha : v (algebraMap E (AlgebraicClosure E) a) ≤ 1) :
      ∃ b : k, v (algebraMap E (AlgebraicClosure E) a -
        algebraMap k (AlgebraicClosure E) b) < 1 := by
    rw [he] at ha
    obtain ⟨b,hb⟩ := laurent_constants ha
    refine ⟨b,?_⟩
    change v (algebraMap E (AlgebraicClosure E) a -
      algebraMap E (AlgebraicClosure E) (algebraMap (PowerSeries k) E (PowerSeries.C b))) < 1
    rw [← map_sub,he,map_sub,e.commutes]
    exact hb
  obtain ⟨P,hP,hv⟩ := approximate_relation v hsmall hy (Algebra.IsAlgebraic.isAlgebraic y)
  exact constant_approx v hP hv z

end

theorem wild_image (p : ℕ) [Fact p.Prime] (k E : Type) [Field k] [Finite k] [CharP k p]
    [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    {F : Type} [Group F] (θ : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →* F)
    (hθ : ∃ S : Finset (AlgebraicClosure E), ∀ g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E,
      (∀ x ∈ S, g x = x) → θ g = 1) :
    IsPGroup p ((wild p (algebraMap (PowerSeries k) E PowerSeries.X)).map θ) := by
  let e := IsLocalization.algEquiv (nonZeroDivisors (PowerSeries k)) E (LaurentSeries k)
  have : CharP E p := charP_of_injective_ringHom
    ((algebraMap (PowerSeries k) E).comp (PowerSeries.C (R := k))).injective p
  let rank := laurentRank k
  obtain ⟨v,he,hi⟩ := valuation_extension e.toRingEquiv
  exact wild_image_from_drop v
    (wild_drop v (powers_base e v he) hi (residue_base e v he _)) θ hθ

end WL

end WLActImage
