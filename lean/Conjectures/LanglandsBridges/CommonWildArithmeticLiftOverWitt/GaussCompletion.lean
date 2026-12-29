import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.TameTests

section WLDiscGaussData

/-! Data for the Gauss completion and its algebraic closure. -/

namespace WL

open Polynomial

noncomputable def normAbs (M : Type) [NormedField M] : AbsoluteValue M ℝ :=
  NormedField.toAbsoluteValue M

structure GaussData {M k : Type} [NontriviallyNormedField M] [Field k] (r : M → k)
    (V Ω : Type) [NontriviallyNormedField V] [CompleteSpace V]
    [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω] where
  b : RatFunc M →+* V
  dense : DenseRange b
  gauss : ∀ P : M[X], ‖b (algebraMap M[X] (RatFunc M) P)‖ = P.gaussNorm (normAbs M) 1
  ext : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖
  res : Ω → AlgebraicClosure (RatFunc k)
  laws : ResidueLaws res
  const : ∀ m : M, ‖m‖ ≤ 1 → res (algebraMap V Ω (b (RatFunc.C m))) =
    algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (RatFunc.C (r m))
  var : res (algebraMap V Ω (b RatFunc.X)) =
    algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X
  j : AlgebraicClosure (RatFunc M) →+* Ω
  comm : ∀ x : RatFunc M, j (algebraMap (RatFunc M) (AlgebraicClosure (RatFunc M)) x) =
    algebraMap V Ω (b x)

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω]

namespace GaussData

variable (D : GaussData r V Ω)

theorem norm_C (m : M) : ‖D.b (RatFunc.C m)‖ = ‖m‖ := by
  rw [← RatFunc.algebraMap_C, D.gauss, Polynomial.gaussNorm_C]
  rfl

theorem norm_X : ‖D.b RatFunc.X‖ = 1 := by
  rw [← RatFunc.algebraMap_X, D.gauss, ← monomial_one_one_eq_X, gaussNorm_monomial]
  simp

theorem norm_X_pow (n : ℕ) : ‖D.b (RatFunc.X ^ n)‖ = 1 := by
  rw [map_pow, norm_pow, D.norm_X, one_pow]

theorem norm_j (x : RatFunc M) :
    ‖D.j (algebraMap (RatFunc M) (AlgebraicClosure (RatFunc M)) x)‖ = ‖D.b x‖ := by
  rw [D.comm, D.ext]

end GaussData

end WL

end WLDiscGaussData

section WLDiscCompletion

/-! Construction of the completed rational function field for the Gauss norm. -/

namespace WL

open Polynomial
open scoped nonZeroDivisors

variable {M : Type} [NontriviallyNormedField M]

private theorem rational_abs (v : AbsoluteValue M[X] ℝ) :
    ∃ w : AbsoluteValue (RatFunc M) ℝ, ∀ P : M[X], w (algebraMap M[X] (RatFunc M) P) = v P := by
  have h : M[X]⁰ ≤ ℝ⁰.comap v.toMonoidWithZeroHom := fun P hP =>
    mem_nonZeroDivisors_of_ne_zero (v.ne_zero (nonZeroDivisors.ne_zero hP))
  let u := RatFunc.liftMonoidWithZeroHom v.toMonoidWithZeroHom h
  have hu (P Q : M[X]) :
      u (algebraMap M[X] (RatFunc M) P / algebraMap M[X] (RatFunc M) Q) = v P / v Q :=
    RatFunc.liftMonoidWithZeroHom_apply_div _ h P Q
  have hpos (x : RatFunc M) : 0 ≤ u x := by
    rw [← x.num_div_denom, hu]
    exact div_nonneg (v.nonneg _) (v.nonneg _)
  have hadd (x y : RatFunc M) : u (x + y) ≤ u x + u y := by
    let Q := x.denom * y.denom
    have hQ : Q ≠ 0 := mul_ne_zero x.denom_ne_zero y.denom_ne_zero
    obtain ⟨P, hx⟩ := (RatFunc.denom_dvd (x := x) hQ).mp (dvd_mul_right _ _)
    obtain ⟨R, hy⟩ := (RatFunc.denom_dvd (x := y) hQ).mp (dvd_mul_left _ _)
    rw [hx, hy, ← add_div, ← map_add, hu, hu, hu, ← add_div]
    exact div_le_div_of_nonneg_right (v.add_le _ _) (v.nonneg _)
  have heq (x : RatFunc M) : u x = 0 ↔ x = 0 := by
    refine ⟨fun hx => ?_, fun hx => hx ▸ map_zero u⟩
    by_contra hne
    have he := congrArg u (mul_inv_cancel₀ hne)
    rw [map_mul, hx, zero_mul, map_one] at he
    exact zero_ne_one he
  let w : AbsoluteValue (RatFunc M) ℝ := ⟨⟨u, map_mul u⟩, hpos, heq, hadd⟩
  refine ⟨w, fun P => ?_⟩
  change u (algebraMap M[X] (RatFunc M) P) = v P
  simpa only [map_one, div_one] using hu P 1

theorem complete_gauss (h : ∀ x y : M, ‖x + y‖ ≤ max ‖x‖ ‖y‖) :
    ∃ (V : Type) (_ : NontriviallyNormedField V) (_ : CompleteSpace V)
      (b : RatFunc M →+* V), DenseRange b ∧ IsUltrametricDist V ∧
      ∀ P : M[X], ‖b (algebraMap M[X] (RatFunc M) P)‖ = P.gaussNorm (normAbs M) 1 := by
  have hna : IsNonarchimedean (normAbs M) := h
  have : IsAbsoluteValue (gaussNorm (normAbs M) 1) :=
    Polynomial.gaussNorm_isAbsoluteValue hna zero_lt_one
  obtain ⟨v, hv⟩ := rational_abs (IsAbsoluteValue.toAbsoluteValue (gaussNorm (normAbs M) 1))
  let b : RatFunc M →+* v.Completion := {
    toFun := fun x => (WithAbs.toAbs v x : v.Completion)
    map_one' := AbsoluteValue.Completion.coe_one
    map_zero' := AbsoluteValue.Completion.coe_zero
    map_add' := fun x y => AbsoluteValue.Completion.coe_add (WithAbs.toAbs v x) (WithAbs.toAbs v y)
    map_mul' := fun x y => AbsoluteValue.Completion.coe_mul (WithAbs.toAbs v x) (WithAbs.toAbs v y)
  }
  have hnorm (P : M[X]) :
      ‖b (algebraMap M[X] (RatFunc M) P)‖ = P.gaussNorm (normAbs M) 1 :=
    (AbsoluteValue.Completion.norm_coe (WithAbs.toAbs v _)).trans (hv P)
  have hc (m : M) : ‖b (RatFunc.C m)‖ = ‖m‖ := by
    rw [← RatFunc.algebraMap_C, hnorm, gaussNorm_C]
    rfl
  have hnt : ∃ z : v.Completion, 1 < ‖z‖ := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm M
    exact ⟨b (RatFunc.C x), (hc x).symm ▸ hx⟩
  let Vnorm : NontriviallyNormedField v.Completion := {
    (inferInstance : NormedField v.Completion) with non_trivial := hnt
  }
  have hd : DenseRange b := by
    intro z
    have he : Set.range b = Set.range ((↑) : WithAbs v → v.Completion) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨WithAbs.toAbs v y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y.ofAbs, rfl⟩
    rw [he]
    exact AbsoluteValue.Completion.denseRange_coe v z
  have hM : IsUltrametricDist M :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm h
  have hu : IsUltrametricDist v.Completion := by
    apply isUltrametricDist_iff_forall_norm_natCast_le_one.mpr
    intro n
    have he := hc n
    rw [map_natCast, map_natCast] at he
    exact he.le.trans (IsUltrametricDist.norm_natCast_le_one M n)
  exact ⟨_, Vnorm, inferInstance, b, hd, hu, hnorm⟩

theorem spectral_closure (V : Type) [NontriviallyNormedField V] [CompleteSpace V]
    [IsUltrametricDist V] :
    ∃ (Ω : Type) (_ : NontriviallyNormedField Ω) (_ : Algebra V Ω) (_ : IsAlgClosure V Ω),
      IsUltrametricDist Ω ∧ ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖ := by
  let Ω := AlgebraicClosure V
  let _ := spectralNorm.nontriviallyNormedField V Ω
  have hu : IsUltrametricDist Ω :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := V) (L := Ω))
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, hu, fun _ => spectralNorm_extends _⟩

end WL

end WLDiscCompletion

section WLDiscReduction

/-! Coefficient reduction and evaluation for the closed unit ball. -/

namespace WL

open Polynomial

variable {M k Ω R : Type} [NontriviallyNormedField M] [Field k]
variable [NontriviallyNormedField Ω] [Field R]

theorem gauss_bound (P : M[X]) (n : ℕ) :
    ‖P.coeff n‖ ≤ P.gaussNorm (normAbs M) 1 := by
  have h := P.le_gaussNorm (normAbs M) zero_le_one n
  rw [one_pow, mul_one] at h
  exact h

theorem gauss_max (P : M[X]) : ∃ n, P.gaussNorm (normAbs M) 1 = ‖P.coeff n‖ := by
  obtain ⟨n, hn⟩ := P.exists_eq_gaussNorm (normAbs M) 1
  rw [one_pow, mul_one] at hn
  exact ⟨n, hn⟩

theorem scale_gauss {P : M[X]} (hP : P ≠ 0) :
    ∃ m : M, m ≠ 0 ∧ ‖m‖ = P.gaussNorm (normAbs M) 1 ∧
      (∀ n, ‖(C m⁻¹ * P).coeff n‖ ≤ 1) ∧ ∃ n, (C m⁻¹ * P).coeff n = 1 := by
  obtain ⟨i, hi⟩ := gauss_max P
  have hm : P.coeff i ≠ 0 := by
    intro hz
    have hn := (gaussNorm_eq_zero_iff (normAbs M) P
      (fun _ h => norm_eq_zero.mp h) zero_lt_one).mp
    exact hP (hn (by rw [hi, hz, norm_zero]))
  refine ⟨P.coeff i, hm, hi.symm, ?_, i, by rw [coeff_C_mul, inv_mul_cancel₀ hm]⟩
  intro n
  rw [coeff_C_mul, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.mpr hm), ← hi]
  exact gauss_bound P n

noncomputable def coeffMap {A B : Type} [Semiring A] [Semiring B] (r : A → B)
    (P : A[X]) : B[X] := P.sum fun n a => monomial n (r a)

theorem coeff_coeffMap {A B : Type} [Semiring A] [Semiring B] {r : A → B} (hr : r 0 = 0)
    (P : A[X]) (n : ℕ) : (coeffMap r P).coeff n = r (P.coeff n) := by
  rw [coeffMap, coeff_sum, sum_def]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq']
  split
  · rfl
  · next h => rw [Polynomial.notMem_support_iff.mp h, hr]

namespace ResidueLaws

variable {res : Ω → R} (h : ResidueLaws res)
include h

theorem pow_res {x : Ω} (hx : ‖x‖ ≤ 1) (n : ℕ) : res (x ^ n) = res x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h.res_one]
  | succ n ih =>
    have hn : ‖x ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    rw [pow_succ, pow_succ, (h.operations _ _ hn hx).2, ih]

theorem sum_res {I : Type} (s : Finset I) (f : I → Ω) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 ∧ res (∑ i ∈ s, f i) = ∑ i ∈ s, res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.res_zero]
  | @insert i s hi ih =>
    obtain ⟨hb, he⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hx := hf i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, (h.operations _ _ hx hb).1, he]
    exact ⟨h.bounded_add hx hb, rfl⟩

theorem eval_res (i : M →+* Ω) (q : k →+* R) (r : M → k) (P : M[X]) {x : Ω}
    (hx : ‖x‖ ≤ 1) (hc : ∀ n, ‖i (P.coeff n)‖ ≤ 1)
    (hr : ∀ n, res (i (P.coeff n)) = q (r (P.coeff n))) :
    ‖P.eval₂ i x‖ ≤ 1 ∧ res (P.eval₂ i x) = (coeffMap r P).eval₂ q (res x) := by
  let f := fun n => i (P.coeff n) * x ^ n
  have hf (n : ℕ) : ‖f n‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc n)).trans
      (pow_le_one₀ (norm_nonneg _) hx)
  have he (n : ℕ) : res (f n) = q (r (P.coeff n)) * res x ^ n := by
    have hxn : ‖x ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    exact (h.operations _ _ (hc n) hxn).2.trans (congrArg₂ (· * ·) (hr n) (h.pow_res hx n))
  obtain ⟨hb, hsum⟩ := h.sum_res P.support f (fun n _ => hf n)
  refine ⟨hb, hsum.trans ?_⟩
  rw [coeffMap, eval₂_sum, sum_def]
  exact Finset.sum_congr rfl fun n _ => (he n).trans (eval₂_monomial _ _).symm

end ResidueLaws

end WL

end WLDiscReduction

section WLDiscGaussBase

/-! Gauss norms of evaluation homomorphisms are characterized by
transcendence of the reduced variable. -/

namespace WL

open Polynomial

variable {M k Ω R : Type} [NontriviallyNormedField M] [Field k]
variable [NontriviallyNormedField Ω] [Field R]
variable {r : M → k} {res : Ω → R}

theorem residue_constants (hr : ResidueLaws r) (hs : ResidueLaws res)
    (i : M →+* Ω) (hi : ∀ m, ‖i m‖ = ‖m‖) :
    ∃ q : k →+* R, ∀ m : M, ‖m‖ ≤ 1 → res (i m) = q (r m) := by
  choose a ha he using hr.onto
  let f := fun z => res (i (a z))
  have hf (x : M) (hx : ‖x‖ ≤ 1) : res (i x) = f (r x) := by
    apply (hs.equal_iff (by rwa [hi]) (by rw [hi]; exact ha _)).mpr
    rw [← map_sub, hi]
    exact (hr.equal_iff hx (ha _)).mp (he _).symm
  have hb (z : k) : ‖i (a z)‖ ≤ 1 := (hi _).le.trans (ha z)
  let q : k →+* R := {
    toFun := f
    map_zero' := by
      have h := hf 0 (by simp)
      rw [map_zero, hr.res_zero, hs.res_zero] at h
      exact h.symm
    map_one' := by
      have h := hf 1 (by simp)
      rw [map_one, hr.res_one, hs.res_one] at h
      exact h.symm
    map_add' := by
      intro x y
      have h := hf _ (hr.bounded_add (ha x) (ha y))
      rw [(hr.operations _ _ (ha x) (ha y)).1, he, he, map_add, (hs.operations _ _ (hb x) (hb y)).1] at h
      exact h.symm
    map_mul' := by
      intro x y
      have hn : ‖a x * a y‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha x)).trans (ha y)
      have h := hf _ hn
      rw [(hr.operations _ _ (ha x) (ha y)).2, he, he, map_mul, (hs.operations _ _ (hb x) (hb y)).2] at h
      exact h.symm
  }
  exact ⟨q, hf⟩

theorem gauss_injective (hr : ResidueLaws r) (hs : ResidueLaws res)
    (i : M →+* Ω) (hi : ∀ m, ‖i m‖ = ‖m‖)
    (q : k →+* R) (hq : ∀ m : M, ‖m‖ ≤ 1 → res (i m) = q (r m))
    {x : Ω} (hx : ‖x‖ ≤ 1)
    (hg : ∀ P : M[X], ‖P.eval₂ i x‖ = P.gaussNorm (normAbs M) 1) :
    Function.Injective (eval₂RingHom q (res x)) := by
  classical
  choose a ha he using hr.onto
  let t := fun z : k => if z = 0 then 0 else a z
  have ht : t 0 = 0 := by simp [t]
  have hb (z : k) : ‖t z‖ ≤ 1 ∧ r (t z) = z := by
    by_cases h : z = 0
    · rw [h, ht, hr.res_zero]
      simp
    · simp only [t, ite_eq_right h]
      exact ⟨ha z, he z⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro P hP
  let Q := coeffMap t P
  have hbQ (n : ℕ) : ‖Q.coeff n‖ ≤ 1 := by
    rw [coeff_coeffMap ht]
    exact (hb _).1
  have heQ : coeffMap r Q = P := by
    ext n
    rw [coeff_coeffMap hr.res_zero, coeff_coeffMap ht]
    exact (hb _).2
  obtain ⟨h1, h2⟩ := hs.eval_res i q r Q hx (fun n => (hi _).le.trans (hbQ n))
    (fun n => hq _ (hbQ n))
  rw [heQ] at h2
  have hlt := (hs.zero_iff _ h1).mp (h2.trans hP)
  rw [hg] at hlt
  ext n
  have hh := (hr.zero_iff _ (hbQ n)).mpr ((gauss_bound Q n).trans_lt hlt)
  exact (congrArg (fun S : k[X] => S.coeff n) heQ.symm).trans
    ((coeff_coeffMap hr.res_zero Q n).trans (hh.trans (coeff_zero _).symm))

theorem gauss_of_injective (hr : ResidueLaws r) (hs : ResidueLaws res)
    (i : M →+* Ω) (hi : ∀ m, ‖i m‖ = ‖m‖)
    (q : k →+* R) (hq : ∀ m : M, ‖m‖ ≤ 1 → res (i m) = q (r m))
    {x : Ω} (hx : ‖x‖ ≤ 1) (he : Function.Injective (eval₂RingHom q (res x)))
    (P : M[X]) : ‖P.eval₂ i x‖ = P.gaussNorm (normAbs M) 1 := by
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨m, hm, hgm, hb, n, hn⟩ := scale_gauss hP
  let Q := C m⁻¹ * P
  have hQ : coeffMap r Q ≠ 0 := by
    intro heq
    have hc := congrArg (fun S : k[X] => S.coeff n) heq
    change (coeffMap r Q).coeff n = (0 : k[X]).coeff n at hc
    rw [coeff_coeffMap hr.res_zero, hn, hr.res_one, coeff_zero] at hc
    exact one_ne_zero hc
  obtain ⟨h1, h2⟩ := hs.eval_res i q r Q hx (fun j => (hi _).le.trans (hb j))
    (fun j => hq _ (hb j))
  have hu : ‖Q.eval₂ i x‖ = 1 := by
    apply h1.antisymm
    by_contra! hlt
    exact hQ (he (h2.symm.trans (((hs.zero_iff _ h1).mpr hlt).trans (map_zero _).symm)))
  rw [show Q = C m⁻¹ * P from rfl, eval₂_mul, eval₂_C, norm_mul, hi, norm_inv,
    inv_mul_eq_div, div_eq_iff (norm_ne_zero_iff.mpr hm), one_mul] at hu
  exact hu.trans hgm

theorem GaussData.norm_eval {V : Type} [NontriviallyNormedField V] [CompleteSpace V]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω) (hr : ResidueLaws r)
    {y : Ω} (hy : ‖y‖ ≤ 1)
    (ht : Function.Injective (eval₂RingHom
      ((algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).comp RatFunc.C) (D.res y)))
    (P : M[X]) :
    ‖P.eval₂ ((algebraMap V Ω).comp (D.b.comp RatFunc.C)) y‖ = P.gaussNorm (normAbs M) 1 :=
  gauss_of_injective hr D.laws _ (fun m => (D.ext _).trans (D.norm_C m)) _ D.const hy ht P

end WL

end WLDiscGaussBase

section WLDiscRational

/-! The residue field of the rational functions with the Gauss norm is
the rational function field of the residue field. -/

namespace WL

open Polynomial
open scoped nonZeroDivisors

variable {M k Ω R : Type} [NontriviallyNormedField M] [Field k]
variable [NontriviallyNormedField Ω] [Field R]
variable {r : M → k} {res : Ω → R}

theorem eval_rat {K L : Type} [Field K] [Field L] (b : RatFunc K →+* L) (P : K[X]) :
    P.eval₂ (b.comp RatFunc.C) (b RatFunc.X) = b (algebraMap K[X] (RatFunc K) P) := by
  rw [← Polynomial.hom_eval₂]
  exact congrArg b (RatFunc.aeval_X_left_eq_algebraMap P)

private theorem reduce_fraction (hs : ResidueLaws res)
    (b : RatFunc M →+* Ω) (hg : ∀ P : M[X],
      ‖b (algebraMap M[X] (RatFunc M) P)‖ = P.gaussNorm (normAbs M) 1)
    (q : RatFunc k →+* R)
    (hq : ∀ P : M[X], ‖b (algebraMap M[X] (RatFunc M) P)‖ ≤ 1 →
      res (b (algebraMap M[X] (RatFunc M) P)) ∈ Set.range q)
    (z : RatFunc M) (hz : ‖b z‖ ≤ 1) : res (b z) ∈ Set.range q := by
  let i := algebraMap M[X] (RatFunc M)
  obtain ⟨m, hm, hgm, _, _⟩ := scale_gauss z.denom_ne_zero
  let Q := C m⁻¹ * z.denom
  let P := C m⁻¹ * z.num
  have he : b z * b (i Q) = b (i P) := by
    rw [← map_mul]
    apply congrArg b
    have hden : i z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
    dsimp only [P, Q]
    rw [map_mul, map_mul, mul_left_comm z]
    apply congrArg (fun t => i (C m⁻¹) * t)
    apply (eq_div_iff hden).mp
    exact z.num_div_denom.symm
  have hQ : ‖b (i Q)‖ = 1 := by
    dsimp only [Q, i]
    rw [map_mul, map_mul, norm_mul, hg, hg, gaussNorm_C]
    change ‖m⁻¹‖ * _ = _
    rw [norm_inv, ← hgm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  have hP : ‖b (i P)‖ ≤ 1 := by rw [← he, norm_mul, hQ, mul_one]; exact hz
  obtain ⟨u, hu⟩ := hq P hP
  obtain ⟨v, hv⟩ := hq Q hQ.le
  have hn : res (b (i Q)) ≠ 0 := fun h => ((hs.zero_iff _ hQ.le).mp h).ne hQ
  refine ⟨u / v, ?_⟩
  rw [map_div₀, hu, hv, div_eq_iff hn, ← he, (hs.operations _ _ hz hQ.le).2]

theorem residue_ratfunc (hr : ResidueLaws r) (hs : ResidueLaws res)
    (b : RatFunc M →+* Ω) (hg : ∀ P : M[X],
      ‖b (algebraMap M[X] (RatFunc M) P)‖ = P.gaussNorm (normAbs M) 1) :
    ∃ Q : RatFunc k →+* R,
      (∀ m : M, ‖m‖ ≤ 1 → res (b (RatFunc.C m)) = Q (RatFunc.C (r m))) ∧
      res (b RatFunc.X) = Q RatFunc.X ∧
      ∀ z : RatFunc M, ‖b z‖ ≤ 1 → res (b z) ∈ Set.range Q := by
  let i := b.comp RatFunc.C
  have hi (m : M) : ‖i m‖ = ‖m‖ :=
    (hg (C m)).trans (gaussNorm_C (normAbs M) 1 m)
  have hx : ‖b RatFunc.X‖ ≤ 1 := by
    rw [← RatFunc.algebraMap_X, hg, ← monomial_one_one_eq_X, gaussNorm_monomial]
    simp
  obtain ⟨q, hq⟩ := residue_constants hr hs i hi
  let e := eval₂RingHom q (res (b RatFunc.X))
  have he : Function.Injective e :=
    gauss_injective hr hs i hi q hq hx (fun P => by rw [eval_rat, hg])
  have hne : k[X]⁰ ≤ R⁰.comap e := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ he
  let Q := RatFunc.liftRingHom e hne
  have hQC (m : k) : Q (RatFunc.C m) = q m := by
    rw [RatFunc.liftRingHom_C]
    exact eval₂_C _ _
  have hQX : Q RatFunc.X = res (b RatFunc.X) := by
    rw [RatFunc.liftRingHom_X]
    exact eval₂_X _ _
  refine ⟨Q, fun m hm => (hq m hm).trans (hQC _).symm, hQX.symm, ?_⟩
  apply reduce_fraction hs b hg Q
  intro P hP
  rw [hg] at hP
  have hp (n : ℕ) : ‖P.coeff n‖ ≤ 1 := (gauss_bound P n).trans hP
  have hsP := (hs.eval_res i q r P hx (fun n => (hi _).le.trans (hp n))
    (fun n => hq _ (hp n))).2
  refine ⟨algebraMap k[X] (RatFunc k) (coeffMap r P), ?_⟩
  rw [RatFunc.liftRingHom_algebraMap, ← eval_rat b]
  exact hsP.symm

end WL

end WLDiscRational

section WLDiscResidue

/-! The valuation ring of an algebraically closed field has algebraically
closed residue field. A monic lift has a root in the valuation ring by
integral closedness. -/

namespace WL

open IsLocalRing Polynomial

private theorem closed_residue (A Ω : Type) [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsIntegrallyClosed A] [Field Ω] [Algebra A Ω] [IsFractionRing A Ω] [IsAlgClosed Ω] :
    IsAlgClosed (ResidueField A) := by
  apply IsAlgClosed.of_exists_root
  intro P hP hirr
  have hl : P ∈ lifts (residue A) := mem_lifts_of_surjective residue_surjective P
  obtain ⟨Q, hQ, hd, hm⟩ := lifts_and_degree_eq_and_monic hl hP
  have hn : (Q.map (algebraMap A Ω)).degree ≠ 0 := by
    rw [hm.degree_map, hd]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hn
  have hi : IsIntegral A x := ⟨Q, hm, by rw [← eval_map]; exact hx⟩
  obtain ⟨a, rfl⟩ := (isIntegrallyClosed_iff Ω).mp inferInstance hi
  have he : Q.eval a = 0 := by
    apply IsFractionRing.injective A Ω
    rw [← eval₂_at_apply, map_zero, ← eval_map]
    exact hx
  refine ⟨residue A a, ?_⟩
  rw [← hQ, eval_map, eval₂_at_apply, he, map_zero]

theorem closed_residue_laws (Ω : Type) [NontriviallyNormedField Ω]
    [IsUltrametricDist Ω] [IsAlgClosed Ω] :
    ∃ (R : Type) (_ : Field R) (_ : IsAlgClosed R) (res : Ω → R), ResidueLaws res := by
  classical
  let A := (NormedField.valuation (K := Ω)).valuationSubring
  have hmem (x : Ω) : x ∈ A ↔ ‖x‖ ≤ 1 := Iff.rfl
  let f := fun x : Ω => if hx : x ∈ A then residue A ⟨x, hx⟩ else 0
  have hf (x : Ω) (hx : x ∈ A) : f x = residue A ⟨x, hx⟩ := dite_eq_left hx
  have hres (x : A) : f x = residue A x := hf _ x.property
  refine ⟨ResidueField A, inferInstance, closed_residue A Ω, f, ?_⟩
  refine ⟨IsUltrametricDist.norm_add_le_max, ?_, ?_, ?_⟩
  · intro x hx
    rw [hf x ((hmem x).mpr hx), residue_eq_zero_iff]
    exact (NormedField.valuation (K := Ω)).mem_maximalIdeal_iff
  · intro x y hx hy
    let a : A := ⟨x, (hmem _).mpr hx⟩
    let b : A := ⟨y, (hmem _).mpr hy⟩
    change f ((a + b : A) : Ω) = f a + f b ∧ f ((a * b : A) : Ω) = f a * f b
    rw [hres, hres, hres, hres, map_add, map_mul]
    exact ⟨rfl, rfl⟩
  · intro a
    obtain ⟨x, rfl⟩ := residue_surjective (R := A) a
    exact ⟨x, x.property, hres x⟩

end WL

end WLDiscResidue

section WLDiscGauss

/-! The Gauss completion has rational residue field. Its algebraic closure
has the corresponding algebraic closure as residue field. -/

namespace WL

open Polynomial

variable {M k V Ω R E : Type} [NontriviallyNormedField M] [Field k]
variable [NontriviallyNormedField V] [NontriviallyNormedField Ω] [Algebra V Ω]
variable [Field R] [Field E] {res : Ω → R}

private theorem residue_algebraic [Algebra.IsAlgebraic V Ω] [Algebra E R]
    (hs : ResidueLaws res) (hv : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖)
    (hr : ∀ x : V, ‖x‖ ≤ 1 → res (algebraMap V Ω x) ∈ Set.range (algebraMap E R)) :
    Algebra.IsAlgebraic E R := by
  have hex (x : V) : ∃ y : E, ‖x‖ ≤ 1 → res (algebraMap V Ω x) = algebraMap E R y := by
    by_cases h : ‖x‖ ≤ 1
    · obtain ⟨y, hy⟩ := hr x h
      exact ⟨y, fun _ => hy.symm⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose r he using hex
  have h0 : r 0 = 0 := by
    apply (algebraMap E R).injective
    rw [← he _ (by simp), map_zero, map_zero, hs.res_zero]
  have h1 : r 1 = 1 := by
    apply (algebraMap E R).injective
    rw [← he _ (by simp), map_one, map_one, hs.res_one]
  constructor
  intro y
  obtain ⟨x, hx, rfl⟩ := hs.onto y
  obtain ⟨P, hP, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := V) x
  obtain ⟨m, _, _, hb, n, hn⟩ := scale_gauss hP
  let Q := C m⁻¹ * P
  have hq : Q.eval₂ (algebraMap V Ω) x = 0 := by
    rw [← aeval_def, show Q = C m⁻¹ * P from rfl, map_mul, hp, mul_zero]
  refine ⟨coeffMap r Q, ?_, ?_⟩
  · intro h
    have hc : (coeffMap r Q).coeff n = (0 : E[X]).coeff n :=
      congrArg (fun S : E[X] => S.coeff n) h
    rw [coeff_coeffMap h0, hn, h1, coeff_zero] at hc
    exact one_ne_zero hc
  · have h := (hs.eval_res (algebraMap V Ω) (algebraMap E R) r Q hx
      (fun j => (hv _).le.trans (hb j)) (fun j => he _ (hb j))).2
    rw [aeval_def, ← h, hq, hs.res_zero]

theorem residue_completion (hs : ResidueLaws res)
    (hv : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖)
    (b : RatFunc M →+* V) (hd : DenseRange b) (q : E →+* R)
    (hr : ∀ z : RatFunc M, ‖algebraMap V Ω (b z)‖ ≤ 1 →
      res (algebraMap V Ω (b z)) ∈ Set.range q) (x : V) (hx : ‖x‖ ≤ 1) :
    res (algebraMap V Ω x) ∈ Set.range q := by
  obtain ⟨z, hz⟩ := hd.exists_dist_lt x zero_lt_one
  rw [dist_eq_norm] at hz
  have he : ‖algebraMap V Ω x - algebraMap V Ω (b z)‖ < 1 := by rw [← map_sub, hv]; exact hz
  have hi : ‖algebraMap V Ω x‖ ≤ 1 := (hv x).le.trans hx
  have hj : ‖algebraMap V Ω (b z)‖ ≤ 1 := by
    have h := hs.bounded_add hi (show ‖-(algebraMap V Ω x - algebraMap V Ω (b z))‖ ≤ 1 by
      rw [norm_neg]
      exact he.le)
    rwa [neg_sub, add_sub_cancel] at h
  rw [(hs.equal_iff hi hj).mpr he]
  exact hr z hj

private theorem change_residue [Algebra E R] (hs : ResidueLaws res) (e : R ≃ₐ[E] AlgebraicClosure E)
    : ResidueLaws (e ∘ res) := by
  refine ⟨hs.ultrametric, ?_, ?_, ?_⟩
  · intro x hx
    rw [Function.comp_apply, map_eq_zero_iff e e.injective, hs.zero_iff x hx]
  · intro x y hx hy
    obtain ⟨ha, hm⟩ := hs.operations x y hx hy
    simp only [Function.comp_apply, ha, hm, map_add, map_mul, and_self]
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨x, hx, rfl⟩ := hs.onto z
    exact ⟨x, hx, rfl⟩

theorem gauss_data (r : M → k) (hr : ResidueLaws r) :
    ∃ (V Ω : Type) (_ : NontriviallyNormedField V) (_ : CompleteSpace V)
      (_ : NontriviallyNormedField Ω) (_ : Algebra V Ω) (_ : IsAlgClosure V Ω),
      Nonempty (GaussData r V Ω) := by
  obtain ⟨V, hV, hcomp, b, hd, hU, hg⟩ := complete_gauss hr.ultrametric
  obtain ⟨Ω, hΩ, hA, hcl, hΩU, hv⟩ := spectral_closure V
  have : IsAlgClosed Ω := hcl.isAlgClosed
  obtain ⟨R, hR, hRcl, s, hs⟩ := closed_residue_laws Ω
  let i := (algebraMap V Ω).comp b
  have hi (P : M[X]) : ‖i (algebraMap M[X] (RatFunc M) P)‖ = P.gaussNorm (normAbs M) 1 :=
    (hv _).trans (hg P)
  obtain ⟨q, hq, hX, hred⟩ := residue_ratfunc hr hs i hi
  let _ := q.toAlgebra
  have halg : Algebra.IsAlgebraic (RatFunc k) R :=
    residue_algebraic hs hv (residue_completion hs hv b hd q hred)
  have : IsAlgClosure (RatFunc k) R := ⟨hRcl, halg⟩
  let e := IsAlgClosure.equiv (RatFunc k) R (AlgebraicClosure (RatFunc k))
  let _ := i.toAlgebra
  let j : AlgebraicClosure (RatFunc M) →ₐ[RatFunc M] Ω := IsAlgClosed.lift
  refine ⟨V, Ω, hV, hcomp, hΩ, hA, hcl, ⟨⟨b, hd, hg, hv, e ∘ s, change_residue hs e,
    ?_, ?_, j.toRingHom, j.commutes⟩⟩⟩
  · exact fun m hm => (congrArg e (hq m hm)).trans (e.commutes _)
  · exact (congrArg e hX).trans (e.commutes _)

end WL

end WLDiscGauss
