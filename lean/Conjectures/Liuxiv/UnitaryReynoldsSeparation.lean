import Mathlib

namespace URpoly
open MvPolynomial MeasureTheory
noncomputable section

variable {K J : Type} [TopologicalSpace K]

def evp (k : K) (x : J → ℂ) : MvPolynomial J C(K, ℂ) →+* ℂ :=
  eval₂Hom { toFun := fun a => a k
             map_one' := rfl
             map_zero' := rfl
             map_add' := fun _ _ => rfl
             map_mul' := fun _ _ => rfl } x

@[simp] theorem evpc (k : K) (x : J → ℂ) (c : C(K, ℂ)) :
    evp k x (MvPolynomial.C c) = c k := eval₂Hom_C _ _ _
@[simp] theorem evpx (k : K) (x : J → ℂ) (i : J) :
    evp k x (X i) = x i := eval₂Hom_X' _ _ _

theorem liftF (g : J → MvPolynomial J C(K, ℂ)) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (f : MvPolynomial J ℂ) :
    ∃ q : MvPolynomial J C(K, ℂ), q.totalDegree ≤ f.totalDegree ∧
      ∀ k x, evp k x q = eval (fun i => evp k x (g i)) f := by
  refine ⟨∑ d ∈ f.support, MvPolynomial.C (ContinuousMap.const K (f.coeff d)) *
    ∏ i ∈ d.support, g i ^ d i, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro d hd
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
    apply Finset.sum_le_sum
    intro i _
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hg i)).trans (Nat.mul_one _).le)
  · intro k x
    rw [eval_eq, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [map_mul, map_prod, map_pow, evpc, ContinuousMap.const_apply]

variable [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
omit [T2Space K] in
theorem average (μ : Measure K) [IsProbabilityMeasure μ] (q : MvPolynomial J C(K, ℂ)) :
    ∃ u : MvPolynomial J ℂ, u.totalDegree ≤ q.totalDegree ∧
      ∀ x, eval x u = ∫ k, evp k x q ∂μ := by
  refine ⟨∑ d ∈ q.support, monomial d (∫ k, q.coeff d k ∂μ), ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro d hd
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  · intro x
    have e (k : K) : evp k x q =
        ∑ d ∈ q.support, q.coeff d k * ∏ i ∈ d.support, x i ^ d i := eval₂_eq _ _ _
    simp only [e, map_sum, eval_monomial, Finsupp.prod]
    rw [integral_finsetSum]
    · simp only [integral_mul_const]
    · intro d _
      exact ((q.coeff d).continuous.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
variable (n m : ℕ)
abbrev Ind (n m : ℕ) := Fin m × Fin n × Fin n
abbrev GenLin (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ

def act (g : GenLin n) (x : Ind n m → ℂ) (a : Ind n m) :=
  (g.val * (Matrix.of fun i j => x (a.1,i,j)) * (g⁻¹).val) a.2.1 a.2.2

omit [MeasurableSpace K] [CompactSpace K] [T2Space K] [BorelSpace K] in
theorem orbit [Nonempty K] (g : K → GenLin n)
    (h : ∀ i j, Continuous (fun k => (g k).val i j))
    (hi : ∀ i j, Continuous (fun k => ((g k)⁻¹).val i j))
    (f : MvPolynomial (Ind n m) ℂ) :
    ∃ q : MvPolynomial (Ind n m) C(K, ℂ), q.totalDegree ≤ f.totalDegree ∧
      ∀ k x, evp k x q = eval (act n m (g k) x) f := by
  let A (i j : Fin n) : C(K, ℂ) := ⟨_, h i j⟩
  let B (i j : Fin n) : C(K, ℂ) := ⟨_, hi i j⟩
  let t (a : Ind n m) : MvPolynomial (Ind n m) C(K, ℂ) :=
    ∑ j : Fin n, (∑ i : Fin n, MvPolynomial.C (A a.2.1 i) * X (a.1,i,j)) *
      MvPolynomial.C (B j a.2.2)
  have ht (a : Ind n m) : (t a).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X, zero_add]
  obtain ⟨q, hd, hq⟩ := liftF t ht f
  refine ⟨q, hd, fun k x => ?_⟩
  rw [hq]
  have he : (fun a => evp k x (t a)) = act n m (g k) x := by
    funext a
    simp only [t, map_sum, map_mul, evpc, evpx, act, Matrix.mul_apply, Matrix.of_apply]
    rfl
  rw [he]

theorem translate (g : GenLin n) (f : MvPolynomial (Ind n m) ℂ) :
    ∃ u : MvPolynomial (Ind n m) ℂ, u.totalDegree ≤ f.totalDegree ∧
      ∀ x, eval x u = eval (act n m g x) f := by
  obtain ⟨q, hd, hq⟩ := orbit n m (fun _ : Unit => g)
    (fun _ _ => continuous_const) (fun _ _ => continuous_const) f
  obtain ⟨u, hu, eu⟩ := average (Measure.dirac ()) q
  refine ⟨u, hu.trans hd, fun x => ?_⟩
  rw [eu]
  simp only [hq, integral_const, probReal_univ, one_smul]

theorem integral (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] (ι : K →* GenLin n)
    (hc : ∀ i j, Continuous (fun k => (ι k).val i j)) (f : MvPolynomial (Ind n m) ℂ) :
    ∃ u : MvPolynomial (Ind n m) ℂ, u.totalDegree ≤ f.totalDegree ∧
      ∀ x, eval x u = ∫ k, eval (act n m (ι k)⁻¹ x) f ∂μ := by
  have ha (i j : Fin n) : Continuous (fun k => ((ι k)⁻¹).val i j) := by
    simp_rw [← map_inv]
    exact (hc i j).comp continuous_inv
  obtain ⟨q, hd, hq⟩ := orbit n m (fun k => (ι k)⁻¹) ha
    (fun i j => by simpa only [inv_inv] using hc i j) f
  obtain ⟨u, hu, eu⟩ := average μ q
  exact ⟨u, hu.trans hd, fun x => by simp only [eu, hq]⟩

end
end URpoly


namespace URdense

open Matrix
open scoped ComplexOrder
noncomputable section

-- Exponential polynomials with real exponents.
private def wave (r : ℝ) (z : ℂ) := Complex.exp ((r : ℂ) * z)
private def waves : Submodule ℂ (ℂ → ℂ) := Submodule.span ℂ (Set.range wave)

private theorem wave_mem (r : ℝ) : wave r ∈ waves :=
  Submodule.subset_span ⟨r, rfl⟩

private theorem const_mem (c : ℂ) : (fun _ : ℂ => c) ∈ waves := by
  have he : (fun _ : ℂ => c) = c • wave 0 := by funext z; simp [wave]
  rw [he]
  exact waves.smul_mem c (wave_mem 0)

private theorem waves_mul {f g : ℂ → ℂ} (hf : f ∈ waves) (hg : g ∈ waves) :
    f * g ∈ waves := by
  unfold waves at hf hg
  refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ waves)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    have he : wave a * wave b = wave (a + b) := by
      funext z
      simp only [wave, Pi.mul_apply, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [he]
    exact wave_mem _
  · intro x _
    rw [zero_mul]
    exact waves.zero_mem
  · intro x _
    rw [mul_zero]
    exact waves.zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact waves.add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact waves.add_mem hy hz
  · intro c x y _ _ h
    rw [smul_mul_assoc]
    exact waves.smul_mem c h
  · intro c x y _ _ h
    rw [mul_smul_comm]
    exact waves.smul_mem c h

private theorem waves_eval {J : Type} (a : ℂ → J → ℂ)
    (ha : ∀ i, (fun z => a z i) ∈ waves) (p : MvPolynomial J ℂ) :
    (fun z => MvPolynomial.eval (a z) p) ∈ waves := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact const_mem c
  | add p q hp hq => simp only [map_add]; exact waves.add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact waves_mul hp (ha i)

-- Restrict to any additive set on which the characters remain distinct.
private theorem restrict_zero {M : Type} [Monoid M] (φ : M → ℂ) (h1 : φ 1 = 0)
    (hm : ∀ x y, φ (x*y) = φ x + φ y)
    (hin : ∀ a b : ℝ, (∀ x, wave a (φ x) = wave b (φ x)) → a = b)
    {f : ℂ → ℂ} (hf : f ∈ waves) (hz : ∀ x, f (φ x) = 0) : ∀ z, f z = 0 := by
  let χ : ℝ → M →* ℂ := fun r =>
    { toFun := fun x => wave r (φ x)
      map_one' := by simp [wave, h1]
      map_mul' := by intro x y; simp only [wave, hm, mul_add, Complex.exp_add] }
  have hχ : Function.Injective χ := fun a b he =>
    hin a b (fun x => DFunLike.congr_fun he x)
  have hi : LinearIndependent ℂ (fun r => (χ r : M → ℂ)) :=
    (linearIndependent_monoidHom M ℂ).comp χ hχ
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have hc : c = 0 := by
    apply linearIndependent_iff.mp hi
    rw [Finsupp.linearCombination_apply]
    funext x
    specialize hz x
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hz ⊢
    exact hz
  subst c
  simp

private theorem nat_zero {f : ℂ → ℂ} (hf : f ∈ waves) (hz : ∀ m : ℕ, f m = 0) :
    ∀ z, f z = 0 := by
  refine restrict_zero (M := Multiplicative ℕ) (fun x => (x.toAdd : ℂ))
    (Nat.cast_zero) (fun x y => Nat.cast_add x.toAdd y.toAdd) ?_ hf (fun x => hz x.toAdd)
  intro a b h
  have he : wave a 1 = wave b 1 := by
    simpa only [Nat.cast_one] using (show wave a ((1 : ℕ) : ℂ) = wave b ((1 : ℕ) : ℂ)
      from h (Multiplicative.ofAdd 1))
  simp only [wave, mul_one, ← Complex.ofReal_exp, Complex.ofReal_inj] at he
  exact Real.exp_injective he

private theorem imag_zero {f : ℂ → ℂ} (hf : f ∈ waves)
    (hz : ∀ t : ℝ, f (t * Complex.I) = 0) : ∀ z, f z = 0 := by
  refine restrict_zero (M := Multiplicative ℝ) (fun x => (x.toAdd : ℂ) * Complex.I)
    ?_ ?_ ?_ hf (fun x => hz x.toAdd)
  · change ((0 : ℝ) : ℂ) * Complex.I = 0
    simp
  · intro x y
    change ((↑(x.toAdd + y.toAdd) : ℂ) * Complex.I) = _
    rw [Complex.ofReal_add, add_mul]
  · intro a b h
    by_contra hne
    let t : ℝ := Real.pi / (a-b)
    have ht : (a-b) * t = Real.pi := mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
    have he : wave a (t * Complex.I) = wave b (t * Complex.I) :=
      h (Multiplicative.ofAdd t)
    have hπ : Complex.exp (Real.pi * Complex.I) = 1 := by
      rw [← ht, Complex.ofReal_mul, Complex.ofReal_sub, mul_assoc, sub_mul, Complex.exp_sub]
      unfold wave at he
      rw [he, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_pi_mul_I] at hπ
    norm_num at hπ

variable {I : Type} [Fintype I] [DecidableEq I]

-- A diagonal one-parameter subgroup in a fixed orthonormal basis.
private def pathM (U : unitary (Matrix I I ℂ)) (r : I → ℝ) (z : ℂ) : Matrix I I ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U (diagonal fun i => wave (r i) z)

private theorem path_zero (U : unitary (Matrix I I ℂ)) (r : I → ℝ) :
    pathM U r 0 = 1 := by
  simp only [pathM, wave, mul_zero, Complex.exp_zero, diagonal_one, map_one]

private theorem path_add (U : unitary (Matrix I I ℂ)) (r : I → ℝ) (z w : ℂ) :
    pathM U r (z+w) = pathM U r z * pathM U r w := by
  unfold pathM
  rw [← map_mul, diagonal_mul_diagonal]
  simp only [wave, mul_add, Complex.exp_add]

private theorem path_nat (U : unitary (Matrix I I ℂ)) (r : I → ℝ) (m : ℕ) :
    pathM U r m = (pathM U r 1) ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero, path_zero, pow_zero]
  | succ m ih => rw [Nat.cast_succ, path_add, ih, pow_succ]

private theorem path_star (U : unitary (Matrix I I ℂ)) (r : I → ℝ) (z : ℂ) :
    (pathM U r z).conjTranspose = pathM U r (star z) := by
  unfold pathM
  rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext i
  change star (wave (r i) z) = wave (r i) (star z)
  simp only [wave, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

private def pathG (U : unitary (Matrix I I ℂ)) (r : I → ℝ) (z : ℂ) :
    Matrix.GeneralLinearGroup I ℂ :=
  ⟨pathM U r z, pathM U r (-z),
    by rw [← path_add, add_neg_cancel, path_zero],
    by rw [← path_add, neg_add_cancel, path_zero]⟩

private theorem gram_path (h : Matrix.GeneralLinearGroup I ℂ) :
    ∃ (U : unitary (Matrix I I ℂ)) (r : I → ℝ),
      h.val.conjTranspose * h.val = pathM U r 1 := by
  have hp := Matrix.PosDef.conjTranspose_mul_self h.val
    (Matrix.mulVec_injective_of_isUnit h.isUnit)
  refine ⟨hp.1.eigenvectorUnitary, fun i => Real.log (hp.1.eigenvalues i),
    hp.1.spectral_theorem.trans ?_⟩
  unfold pathM
  congr 2
  funext i
  rw [wave, mul_one, ← Complex.ofReal_exp, Real.exp_log (hp.eigenvalues_pos i)]
  rfl

private theorem path_entry (U : unitary (Matrix I I ℂ)) (r : I → ℝ)
    (A : Matrix I I ℂ) (i j : I) :
    (fun z => (A * pathM U r z) i j) ∈ waves := by
  let B : Matrix I I ℂ := U.val
  have he : (fun z => (A * pathM U r z) i j) =
      ∑ k, ((A * B) i k * (star B) k j) • wave (r k) := by
    funext z
    rw [pathM, Unitary.conjStarAlgAut_apply, ← mul_assoc, ← mul_assoc,
      Matrix.mul_apply, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_right_comm]
  rw [he]
  exact waves.sum_mem (fun k _ => waves.smul_mem _ (wave_mem (r k)))

private theorem path_eval (U : unitary (Matrix I I ℂ)) (r : I → ℝ)
    (A : Matrix I I ℂ) (p : MvPolynomial (I × I) ℂ) :
    (fun z => MvPolynomial.eval (fun a : I × I => (A * pathM U r z) a.1 a.2) p) ∈ waves :=
  waves_eval (fun z (a : I × I) => (A * pathM U r z) a.1 a.2)
    (fun a => path_entry U r A a.1 a.2) p

-- Membership on the natural powers implies membership on the whole path.
private theorem path_mem (H : Subgroup (Matrix.GeneralLinearGroup I ℂ))
    (hs : ∃ S : Set (MvPolynomial (I × I) ℂ), ∀ g : Matrix.GeneralLinearGroup I ℂ, g ∈ H ↔
      ∀ f ∈ S, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0)
    (U : unitary (Matrix I I ℂ)) (r : I → ℝ)
    (k : Matrix.GeneralLinearGroup I ℂ) (hk : k ∈ H) (he : k.val = pathM U r 1)
    (z : ℂ) : pathG U r z ∈ H := by
  obtain ⟨S,hS⟩ := hs
  apply (hS _).mpr
  intro p hp
  have hf : (fun t => MvPolynomial.eval
      (fun a : I × I => pathM U r t a.1 a.2) p) ∈ waves := by
    simpa only [one_mul] using path_eval U r 1 p
  refine nat_zero hf ?_ z
  intro m
  have hm := (hS (k ^ m)).mp (H.pow_mem hk m) p hp
  have he' : pathM U r (m : ℂ) = (k ^ m).val := by
    rw [path_nat, ← he]
    rfl
  rw [he']
  exact hm

private theorem path_unitary (U : unitary (Matrix I I ℂ)) (r : I → ℝ)
    (A : Matrix I I ℂ) (ha : A.conjTranspose * A = pathM U r 1)
    (w : ℂ) (hw : star w + 1 + w = 0) :
    (A * pathM U r w).conjTranspose * (A * pathM U r w) = 1 := by
  rw [Matrix.conjTranspose_mul, path_star, ← mul_assoc,
    mul_assoc (pathM U r (star w)) A.conjTranspose A, ha, ← path_add,
    ← path_add, hw, path_zero]

private theorem shift_star (t : ℝ) :
    star (- (1/2 : ℂ) + t * Complex.I) + 1 + (- (1/2 : ℂ) + t * Complex.I) = 0 := by
  simp only [Complex.star_def, map_add, map_neg, map_div₀, map_one, map_ofNat, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem path_translate (U : unitary (Matrix I I ℂ)) (r : I → ℝ)
    (A : Matrix I I ℂ) (ha : A.conjTranspose * A = pathM U r 1) (t : ℝ) :
    (A * pathM U r (-(1/2)) * pathM U r (t * Complex.I)).conjTranspose *
      (A * pathM U r (-(1/2)) * pathM U r (t * Complex.I)) = 1 := by
  rw [mul_assoc A, ← path_add]
  exact path_unitary U r A ha _ (shift_star t)

private theorem dense_aux (H : Subgroup (Matrix.GeneralLinearGroup I ℂ))
    (hadj : ∀ h ∈ H, ∃ k ∈ H, k.val = h.val.conjTranspose)
    (hclosed : ∃ S : Set (MvPolynomial (I × I) ℂ),
      ∀ g : Matrix.GeneralLinearGroup I ℂ, g ∈ H ↔
        ∀ f ∈ S, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0)
    (f : MvPolynomial (I × I) ℂ)
    (hf : ∀ g ∈ H, g.val.conjTranspose * g.val = 1 →
      MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0)
    (g : Matrix.GeneralLinearGroup I ℂ) (hg : g ∈ H) :
    MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0 := by
  obtain ⟨U,r,hgram⟩ := gram_path g
  obtain ⟨k,hk,hkval⟩ := hadj g hg
  have hline : ∀ z, pathG U r z ∈ H := by
    apply path_mem H hclosed U r (k * g) (H.mul_mem hk hg)
    change k.val * g.val = _
    rw [hkval, hgram]
  let B := g.val * pathM U r (-(1/2))
  have hz : ∀ t : ℝ, MvPolynomial.eval
      (fun a : I × I => (B * pathM U r (t * Complex.I)) a.1 a.2) f = 0 := by
    intro t
    let y := g * pathG U r (-(1/2)) * pathG U r (t * Complex.I)
    have hy : y ∈ H := H.mul_mem (H.mul_mem hg (hline (-(1/2)))) (hline (t * Complex.I))
    have hval : y.val = B * pathM U r (t * Complex.I) := rfl
    have hu : y.val.conjTranspose * y.val = 1 := by
      rw [hval]
      exact path_translate U r g.val hgram t
    have hyzero := hf y hy hu
    rw [hval] at hyzero
    exact hyzero
  have hev := imag_zero (path_eval U r B f) hz (1/2)
  have hb : B * pathM U r (1/2) = g.val := by
    unfold B
    rw [mul_assoc, ← path_add, neg_add_cancel, path_zero, mul_one]
  change MvPolynomial.eval (fun a : I × I => (B * pathM U r (1/2)) a.1 a.2) f = 0 at hev
  rw [hb] at hev
  exact hev

theorem dense (n : ℕ) :
    let I := Fin n
    let G := Matrix.GeneralLinearGroup I ℂ
    ∀ (H : Subgroup G), (∀ h ∈ H, ∃ k ∈ H, k.val = h.val.conjTranspose) →
      (∃ S : Set (MvPolynomial (I × I) ℂ), ∀ g : G, g ∈ H ↔
        ∀ f ∈ S, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) →
      ∀ f : MvPolynomial (I × I) ℂ,
        (∀ g ∈ H, g.val.conjTranspose * g.val = 1 →
          MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) →
        ∀ g ∈ H, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0 :=
  dense_aux (I := Fin n)

end
end URdense



namespace URgeo
open MvPolynomial

theorem separate {J : Type} [Finite J] (X Y : Set (J → ℂ))
    (hX : ∃ S : Set (MvPolynomial J ℂ), ∀ x, x ∈ X ↔ ∀ f ∈ S, MvPolynomial.eval x f = 0)
    (hY : ∃ S : Set (MvPolynomial J ℂ), ∀ x, x ∈ Y ↔ ∀ f ∈ S, MvPolynomial.eval x f = 0)
    (hd : Disjoint X Y) :
    ∃ f : MvPolynomial J ℂ, (∀ x ∈ X, MvPolynomial.eval x f = 0) ∧
      (∀ x ∈ Y, MvPolynomial.eval x f = 1) := by
  obtain ⟨S,hS⟩ := hX
  obtain ⟨T,hT⟩ := hY
  have hm : Ideal.span S ⊔ Ideal.span T = ⊤ := by
    by_contra hn
    obtain ⟨I,hI,hsub⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hI
    have he (f : MvPolynomial J ℂ) (hf : f ∈ Ideal.span S ⊔ Ideal.span T) : eval x f = 0 := by
      rw [← aeval_eq_eval]
      exact (mem_vanishingIdeal_singleton_iff x f).mp (hsub hf)
    have hs : Ideal.span S ≤ Ideal.span S ⊔ Ideal.span T := le_sup_left
    have ht : Ideal.span T ≤ Ideal.span S ⊔ Ideal.span T := le_sup_right
    have hx : x ∈ X := (hS x).mpr fun f hf => he f (hs (Ideal.subset_span hf))
    have hy : x ∈ Y := (hT x).mpr fun f hf => he f (ht (Ideal.subset_span hf))
    exact Set.disjoint_left.mp hd hx hy
  have ho : (1 : MvPolynomial J ℂ) ∈ Ideal.span S ⊔ Ideal.span T := by
    rw [hm]
    exact Submodule.mem_top
  obtain ⟨f,hf,g,hg,he⟩ := Submodule.mem_sup.mp ho
  have h0 (U : Set (MvPolynomial J ℂ)) (x : J → ℂ) (hx : ∀ u ∈ U, eval x u = 0) :
      Ideal.span U ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun u hu => RingHom.mem_ker.mpr (hx u hu)
  refine ⟨f, fun x hx => RingHom.mem_ker.mp (h0 S x ((hS x).mp hx) hf), ?_⟩
  intro x hx
  have hz : eval x g = 0 := RingHom.mem_ker.mp (h0 T x ((hT x).mp hx) hg)
  simpa only [map_add,hz,add_zero,map_one] using congrArg (eval x) he

theorem evalSub {J K : Type} (f : MvPolynomial J ℂ)
    (u : J → MvPolynomial K ℂ) (g : K → ℂ) :
    eval g (bind₁ u f) = eval (fun i => eval g (u i)) f :=
  eval₂Hom_bind₁ (RingHom.id ℂ) g u f

theorem extend (n m : ℕ) :
    let I := Fin n
    let G := Matrix.GeneralLinearGroup I ℂ
    let J := Fin m × I × I
    let V := J → ℂ
    let P := MvPolynomial J ℂ
    let ev := fun (f : P) (x : V) => MvPolynomial.eval x f
    let act := fun (g : G) (x : V) (a : J) =>
      (g.val * (Matrix.of fun i j => x (a.1,i,j)) * (g⁻¹).val) a.2.1 a.2.2
    ∀ H : Subgroup G,
      (∀ f : MvPolynomial (I × I) ℂ,
        (∀ g ∈ H, g.val.conjTranspose * g.val = 1 →
          MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) →
        ∀ g ∈ H, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) →
      ∀ f : P, (∀ g ∈ H, g.val.conjTranspose * g.val = 1 → ∀ x, ev f (act g x) = ev f x) →
        ∀ g ∈ H, ∀ x, ev f (act g x) = ev f x := by
  intro I G J V P ev act H hd f hf g hg x
  let W : Fin m → Matrix I I ℂ :=
    fun t => (Matrix.of fun i j => x (t,i,j)) * (g⁻¹).val
  let L : J → MvPolynomial (I × I) ℂ :=
    fun a => ∑ k : I, X (a.2.1,k) * C (W a.1 k a.2.2)
  let R : J → MvPolynomial (I × I) ℂ :=
    fun a => ∑ k : I, C (W a.1 a.2.1 k) * X (k,a.2.2)
  let l : G → V := fun h a => (h.val * W a.1) a.2.1 a.2.2
  let r : G → V := fun h a => (W a.1 * h.val) a.2.1 a.2.2
  let q := bind₁ L f - bind₁ R f
  have he (h : G) : eval (fun a : I × I => h.val a.1 a.2) q = 0 ↔ ev f (l h) = ev f (r h) := by
    have hL : (fun i => eval (fun a : I × I => h.val a.1 a.2) (L i)) = l h := by
      funext a
      simp only [L,map_sum,map_mul,eval_X,eval_C,l,Matrix.mul_apply]
    have hR : (fun i => eval (fun a : I × I => h.val a.1 a.2) (R i)) = r h := by
      funext a
      simp only [R,map_sum,map_mul,eval_X,eval_C,r,Matrix.mul_apply]
    unfold q
    rw [map_sub,sub_eq_zero,evalSub,evalSub,hL,hR]
  have ha (h : G) : act h (r h) = l h := by
    funext a
    change (h.val * (W a.1 * h.val) * (h⁻¹).val) a.2.1 a.2.2 =
      (h.val * W a.1) a.2.1 a.2.2
    have hh : h.val * (h⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel h)
    rw [mul_assoc, mul_assoc,hh,mul_one]
  have hu (h : G) (hh : h ∈ H) (hk : h.val.conjTranspose * h.val = 1) :
      eval (fun a : I × I => h.val a.1 a.2) q = 0 := by
    rw [he,← ha]
    exact hf h hh hk (r h)
  have hrg : r g = x := by
    funext a
    have hh : (g⁻¹).val * g.val = 1 := congrArg Units.val (inv_mul_cancel g)
    change ((Matrix.of fun i j => x (a.1,i,j)) * (g⁻¹).val * g.val) a.2.1 a.2.2 = x a
    rw [mul_assoc,hh,mul_one]
    rfl
  have h := (he g).mp (hd q hu g hg)
  rwa [← ha,hrg] at h

end URgeo


namespace URK
open Matrix MeasureTheory
noncomputable section

theorem unitCompact (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  have hset : IsCompact {a : Fin n → Fin n → ℂ |
      ∀ i j, a i j ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall 0 1)
  have hmat := hset.image (f := fun a => Matrix.of a)
    (continuous_matrix fun i j => continuous_apply_apply i j)
  apply isCompact_iff_compactSpace.mp
  apply hmat.of_isClosed_subset isClosed_unitary
  intro A hA
  refine ⟨fun i j => A i j, ?_, rfl⟩
  intro i j
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re)
    (Matrix.mem_unitaryGroup_iff.mp hA)
  change ((A * star A) i i).re = ((1 : Matrix (Fin n) (Fin n) ℂ) i i).re at he
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] at he
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq]
  exact (Finset.single_le_sum (f := fun k => Complex.normSq (A i k))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans_eq he

theorem compact (n : ℕ) (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hH : ∃ S : Set (MvPolynomial (Fin n × Fin n) ℂ),
      ∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ, g ∈ H ↔
        ∀ f ∈ S, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) :
    ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (μ : MeasureTheory.Measure K) (_ : MeasureTheory.IsProbabilityMeasure μ)
      (_ : MeasureTheory.Measure.IsMulLeftInvariant μ)
      (ι : K →* Matrix.GeneralLinearGroup (Fin n) ℂ),
      (∀ i j, Continuous (fun k => (ι k).val i j)) ∧
      (∀ k, ι k ∈ H) ∧ ∀ g ∈ H, g.val.conjTranspose * g.val = 1 → ∃ k, ι k = g := by
  obtain ⟨S, hs⟩ := hH
  let U := Matrix.unitaryGroup (Fin n) ℂ
  let F : U →* Matrix.GeneralLinearGroup (Fin n) ℂ := U.subtype.toHomUnits
  let K : Subgroup U := H.comap F
  have hc (i j : Fin n) : Continuous fun u : U => (F u).val i j :=
    continuous_subtype_val.matrix_elem i j
  have hk : IsClosed (K : Set U) := by
    have he : (K : Set U) =
        ⋂ f ∈ S, {u : U | MvPolynomial.eval (fun a => (F u).val a.1 a.2) f = 0} := by
      ext u
      change F u ∈ H ↔ _
      simp only [hs, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [he]
    apply isClosed_biInter
    intro f _
    exact isClosed_eq (f.continuous_eval.comp (continuous_pi fun a => hc a.1 a.2))
      continuous_const
  let _ : CompactSpace U := unitCompact n
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let c : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Set.univ, isCompact_univ⟩, by
      change (interior (Set.univ : Set K)).Nonempty
      rw [interior_univ]
      exact Set.univ_nonempty⟩
  let μ : Measure K := Measure.haarMeasure c
  have hp : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := c)⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, μ, hp, inferInstance, F.comp K.subtype, ?_, ?_, ?_⟩
  · intro i j
    exact (hc i j).comp continuous_subtype_val
  · intro k
    exact k.property
  · intro g hg hu
    let u : U := ⟨g.val, Matrix.mem_unitaryGroup_iff'.mpr hu⟩
    have he : F u = g := Units.ext rfl
    exact ⟨⟨u, show F u ∈ H by rw [he]; exact hg⟩, he⟩

end
end URK


namespace URfin
noncomputable section

theorem invariantSum {G X : Type} [Group G] (H Γ : Subgroup G) [Fintype Γ]
    (hn : ∀ γ ∈ Γ, ∀ h ∈ H, γ * h * γ⁻¹ ∈ H)
    (act : G → X → X) (ho : ∀ x, act 1 x = x)
    (hm : ∀ g h x, act g (act h x) = act (g*h) x)
    (F : X → ℂ) (hf : ∀ g ∈ H, ∀ x, F (act g x) = F x) :
    ∀ g ∈ H ⊔ Γ, ∀ x, (∑ γ : Γ, F (act γ.val (act g x))) = ∑ γ : Γ, F (act γ.val x) := by
  let u (x : X) := ∑ γ : Γ, F (act γ.val x)
  let K : Subgroup G :=
    { carrier := {g | ∀ x, u (act g x) = u x}
      one_mem' := by intro x; rw [ho]
      mul_mem' := by
        intro a b ha hb x
        rw [← hm, ha, hb]
      inv_mem' := by
        intro a ha x
        have e := ha (act a⁻¹ x)
        rw [hm, mul_inv_cancel, ho] at e
        exact e.symm }
  have hl : H ≤ K := by
    intro g hg x
    apply Finset.sum_congr rfl
    intro γ _
    have e := hf _ (hn γ γ.property g hg) (act γ.val x)
    rw [hm, mul_assoc, inv_mul_cancel, mul_one] at e
    rw [hm]
    exact e
  have hr : Γ ≤ K := by
    intro g hg x
    change (∑ γ : Γ, F (act γ.val (act g x))) = ∑ γ : Γ, F (act γ.val x)
    simp only [hm]
    exact Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : Γ)) (fun γ : Γ => F (act γ.val x))
  exact fun _ hg => (show H ⊔ Γ ≤ K from sup_le hl hr) hg

theorem extend (n m : ℕ) :
    let I := Fin n
    let G := Matrix.GeneralLinearGroup I ℂ
    let J := Fin m × I × I
    let V := J → ℂ
    let P := MvPolynomial J ℂ
    let ev := fun (f : P) (x : V) => MvPolynomial.eval x f
    let act := fun (g : G) (x : V) (a : J) =>
      (g.val * (Matrix.of fun i j => x (a.1,i,j)) * (g⁻¹).val) a.2.1 a.2.2
    ∀ (H Γ : Subgroup G), Finite Γ →
      (∀ γ ∈ Γ, ∀ h ∈ H, γ * h * γ⁻¹ ∈ H) →
      (∀ (g : G) (f : P), ∃ u : P, u.totalDegree ≤ f.totalDegree ∧
        ∀ x, ev u x = ev f (act g x)) →
      (let L := H
      let inv := fun f : P => ∀ g ∈ L, ∀ x : V, ev f (act g x) = ev f x
      let stable := fun X : Set V => ∀ g ∈ L, ∀ x ∈ X, act g x ∈ X
      ∃ R : P →ₗ[ℂ] P,
        (∀ f, inv (R f) ∧ (R f).totalDegree ≤ f.totalDegree) ∧
        (∀ f, inv f → R f = f ∧ ∀ h, R (f*h) = f * R h) ∧
        (∀ (X : Set V) (f : P), stable X → (∀ x ∈ X, ev f x = 0) →
          ∀ x ∈ X, ev (R f) x = 0)) →
      let L := H ⊔ Γ
      let inv := fun f : P => ∀ g ∈ L, ∀ x : V, ev f (act g x) = ev f x
      let stable := fun X : Set V => ∀ g ∈ L, ∀ x ∈ X, act g x ∈ X
      ∃ R : P →ₗ[ℂ] P,
        (∀ f, inv (R f) ∧ (R f).totalDegree ≤ f.totalDegree) ∧
        (∀ f, inv f → R f = f ∧ ∀ h, R (f*h) = f * R h) ∧
        (∀ (X : Set V) (f : P), stable X → (∀ x ∈ X, ev f x = 0) →
          ∀ x ∈ X, ev (R f) x = 0) := by
  intro I G J V P ev act H Γ fin hn sub hh
  classical
  let _ := Fintype.ofFinite Γ
  have ho (x : V) : act 1 x = x := by
    funext a
    simp [act, Matrix.of_apply]
  have hm (g h : G) (x : V) : act g (act h x) = act (g*h) x := by
    funext a
    let A := Matrix.of fun i j => x (a.1, i, j)
    change (g.val * (h.val * A * (h⁻¹).val) * (g⁻¹).val) a.2.1 a.2.2 =
      ((g*h).val * A * ((g*h)⁻¹).val) a.2.1 a.2.2
    rw [mul_inv_rev g h]
    change _ = (g.val * h.val * A * ((h⁻¹).val * (g⁻¹).val)) a.2.1 a.2.2
    simp only [mul_assoc]
  obtain ⟨R, hR, hfix, hz⟩ := hh
  choose T hdeg ht using sub
  let c : ℂ := (Fintype.card Γ : ℂ)⁻¹
  let A : P → P := fun f => c • ∑ γ : Γ, T γ.val (R f)
  have he (f : P) (x : V) : ev (A f) x = c * ∑ γ : Γ, ev (R f) (act γ.val x) := by
    unfold A ev
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    exact fun γ _ => ht γ.val (R f) x
  let D : P →ₗ[ℂ] P :=
    { toFun := A
      map_add' := by
        intro f h
        apply MvPolynomial.funext
        intro x
        change ev (A (f+h)) x = _
        rw [he, map_add (MvPolynomial.eval x)]
        change _ = ev (A f) x + ev (A h) x
        rw [he, he, map_add]
        simp only [ev, map_add, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro r f
        apply MvPolynomial.funext
        intro x
        change ev (A (r • f)) x = ev (r • A f) x
        have hs (g : P) (v : V) : ev (r • g) v = r * ev g v :=
          MvPolynomial.smul_eval v g r
        rw [he, hs, he, map_smul]
        simp only [hs, ← Finset.mul_sum, mul_left_comm c r] }
  have hd (f : P) (x : V) : ev (D f) x = c * ∑ γ : Γ, ev (R f) (act γ.val x) :=
    he f x
  have hl : H ≤ H ⊔ Γ := le_sup_left
  have hr : Γ ≤ H ⊔ Γ := le_sup_right
  refine ⟨D, ?_, ?_, ?_⟩
  · intro f
    constructor
    · intro g hg x
      rw [hd, hd]
      exact congrArg (fun z => c * z)
        (invariantSum H Γ hn act ho hm (ev (R f)) (hR f).1 g hg x)
    · change (c • ∑ γ : Γ, T γ.val (R f)).totalDegree ≤ f.totalDegree
      refine (MvPolynomial.totalDegree_smul_le c _).trans
        (MvPolynomial.totalDegree_finsetSum_le ?_)
      exact fun γ _ => (hdeg γ.val (R f)).trans (hR f).2
  · intro f hf
    obtain ⟨h0, hmul⟩ := hfix f (fun g hg => hf g (hl hg))
    constructor
    · apply MvPolynomial.funext
      intro x
      change ev (D f) x = ev f x
      rw [hd, h0]
      have hc : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hx (γ : Γ) : ev f (act γ.val x) = ev f x := hf _ (hr γ.property) x
      simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c,
        ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    · intro h
      apply MvPolynomial.funext
      intro x
      have hm' (u w : P) (v : V) : ev (u*w) v = ev u v * ev w v := map_mul _ _ _
      change ev (D (f*h)) x = ev (f * D h) x
      rw [hd, hmul, hm', hd]
      have hx (γ : Γ) : ev f (act γ.val x) = ev f x := hf _ (hr γ.property) x
      simp only [hm', hx, ← Finset.mul_sum, mul_left_comm c (ev f x)]
  · intro X f hx hf x hxx
    rw [hd]
    have hz' := hz X f (fun _ hg => hx _ (hl hg)) hf
    have hγ (γ : Γ) : ev (R f) (act γ.val x) = 0 := hz' _ (hx _ (hr γ.property) x hxx)
    simp only [hγ, Finset.sum_const_zero, mul_zero]

end
end URfin



namespace URavg
open MeasureTheory
theorem reynolds (n m : ℕ) :
    let I := Fin n
    let G := Matrix.GeneralLinearGroup I ℂ
    let J := Fin m × I × I
    let V := J → ℂ
    let P := MvPolynomial J ℂ
    let ev := fun (f : P) (x : V) => MvPolynomial.eval x f
    let act := fun (g : G) (x : V) (a : J) =>
      (g.val * (Matrix.of fun i j => x (a.1,i,j)) * (g⁻¹).val) a.2.1 a.2.2
    ∀ H : Subgroup G,
      (∃ S : Set (MvPolynomial (I × I) ℂ), ∀ g : G, g ∈ H ↔
        ∀ f ∈ S, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) →
      (∀ f : MvPolynomial (I × I) ℂ,
        (∀ g ∈ H, g.val.conjTranspose * g.val = 1 →
          MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) →
        ∀ g ∈ H, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) →
      (∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
          [T2Space K] [MeasurableSpace K] [BorelSpace K] (μ : MeasureTheory.Measure K)
          [MeasureTheory.IsProbabilityMeasure μ] (ι : K →* G),
        (∀ i j, Continuous (fun k => (ι k).val i j)) → ∀ (f : P), ∃ u : P,
          u.totalDegree ≤ f.totalDegree ∧ ∀ x, ev u x = ∫ k, ev f (act (ι k)⁻¹ x) ∂μ) →
      let L := H
      let inv := fun f : P => ∀ g ∈ L, ∀ x : V, ev f (act g x) = ev f x
      let stable := fun X : Set V => ∀ g ∈ L, ∀ x ∈ X, act g x ∈ X
      ∃ R : P →ₗ[ℂ] P,
        (∀ f, inv (R f) ∧ (R f).totalDegree ≤ f.totalDegree) ∧
        (∀ f, inv f → R f = f ∧ ∀ h, R (f*h) = f * R h) ∧
        (∀ (X : Set V) (f : P), stable X → (∀ x ∈ X, ev f x = 0) →
          ∀ x ∈ X, ev (R f) x = 0) := by
  intro I G J V P ev act H hh hd hp L inv stable
  obtain ⟨K,gr,tp,tg,cp,ts,ms,bs,μ,pr,mi,ι,hc,hι,hs⟩ := URK.compact n H hh
  choose R hR using hp K μ ι hc
  have hE (f : P) (x : V) : ev (R f) x = ∫ k, ev f (act (ι k)⁻¹ x) ∂μ :=
    (hR f).2 x
  have hint (f : P) (x : V) : Integrable (fun k => ev f (act (ι k)⁻¹ x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    have ha : Continuous (fun k => act (ι k)⁻¹ x) := by
      have hi : Continuous (fun k => (ι k).val) := continuous_matrix hc
      have hj : Continuous (fun k => ((ι k)⁻¹).val) := by
        simpa only [Function.comp_def,map_inv] using hi.comp (continuous_inv : Continuous (Inv.inv : K → K))
      apply continuous_pi
      intro a
      let A : Matrix I I ℂ := Matrix.of fun i j => x (a.1,i,j)
      simp only [act,inv_inv]
      exact ((hj.matrix_mul (continuous_const (y := A))).matrix_mul hi).matrix_elem a.2.1 a.2.2
    exact f.continuous_eval.comp ha
  have hadd (f g : P) : R (f + g) = R f + R g := by
    apply MvPolynomial.funext
    intro x
    have ha (f g : P) (x : V) : ev (f+g) x = ev f x + ev g x :=
      map_add (MvPolynomial.eval x) f g
    change ev _ x = ev _ x
    simp only [ha,hE]
    exact integral_add (hint f x) (hint g x)
  have hsmul (c : ℂ) (f : P) : R (c • f) = c • R f := by
    apply MvPolynomial.funext
    intro x
    have ha (f : P) (x : V) : ev (c • f) x = c • ev f x := by
      change MvPolynomial.eval x (c • f) = c • MvPolynomial.eval x f
      rw [← MvPolynomial.aeval_eq_eval]
      exact map_smul (MvPolynomial.aeval x : P →ₐ[ℂ] ℂ) c f
    change ev _ x = ev _ x
    simp only [ha,hE]
    exact integral_smul c (fun k => ev f (act (ι k)⁻¹ x))
  have hact (g h : G) (x : V) : act g (act h x) = act (g*h) x := by
    funext a
    let A : Matrix I I ℂ := Matrix.of fun i j => x (a.1,i,j)
    change (g.val * (h.val * A * (h⁻¹).val) * (g⁻¹).val) a.2.1 a.2.2 =
      ((g*h).val * A * ((g*h)⁻¹).val) a.2.1 a.2.2
    have hm (u v : G) : (u*v).val = u.val * v.val := rfl
    simp only [mul_inv_rev,hm,mul_assoc]
  let T : P →ₗ[ℂ] P := { toFun := R, map_add' := hadd, map_smul' := hsmul }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro f
    refine ⟨URgeo.extend n m H hd (R f) ?_, (hR f).1⟩
    intro g hg hu x
    obtain ⟨a,rfl⟩ := hs g hg hu
    change ev (R f) (act (ι a) x) = ev (R f) x
    rw [hE,hE]
    simpa only [map_mul,map_inv,mul_inv_rev,inv_inv,hact] using
      (integral_mul_left_eq_self (μ := μ) (fun k => ev f (act (ι k)⁻¹ x)) a⁻¹)
  · intro f hf
    have he (x : V) (k : K) : ev f (act (ι k)⁻¹ x) = ev f x :=
      hf _ (H.inv_mem (hι k)) x
    constructor
    · apply MvPolynomial.funext
      intro x
      change ev (R f) x = ev f x
      simp [hE,he]
    · intro g
      apply MvPolynomial.funext
      intro x
      have ha (u v : P) (z : V) : ev (u * v) z = ev u z * ev v z :=
        map_mul (MvPolynomial.eval z) u v
      change ev (R (f*g)) x = ev (f * R g) x
      simp only [ha,hE,he]
      exact integral_const_mul _ (fun k => ev g (act (ι k)⁻¹ x))
  · intro X f hX hf x hx
    have he (k : K) : ev f (act (ι k)⁻¹ x) = 0 :=
      hf _ (hX _ (H.inv_mem (hι k)) x hx)
    change ev (R f) x = 0
    simp only [hE,he,integral_zero]

end URavg

theorem Conjectures.Liuxiv.UnitaryReynoldsSeparation : (∀ n m : ℕ,
    let I := Fin n
    let G := Matrix.GeneralLinearGroup I ℂ
    let J := Fin m × I × I
    let V := J → ℂ
    let P := MvPolynomial J ℂ
    let ev := fun (f : P) (x : V) => MvPolynomial.eval x f
    let act := fun (g : G) (x : V) (a : J) =>
      (g.val * (Matrix.of fun i j => x (a.1,i,j)) * (g⁻¹).val) a.2.1 a.2.2
    ∀ (H Γ : Subgroup G), Finite Γ →
      (∀ γ ∈ Γ, ∀ h ∈ H, γ * h * γ⁻¹ ∈ H) →
      (∀ h ∈ H, ∃ k ∈ H, k.val = h.val.conjTranspose) →
      (∃ S : Set (MvPolynomial (I × I) ℂ), ∀ g : G, g ∈ H ↔
        ∀ f ∈ S, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) →
      let L := H ⊔ Γ
      let inv := fun f : P => ∀ g ∈ L, ∀ x : V, ev f (act g x) = ev f x
      let stable := fun X : Set V => ∀ g ∈ L, ∀ x ∈ X, act g x ∈ X
      let alg := fun X : Set V => ∃ S : Set P, ∀ x, x ∈ X ↔ ∀ f ∈ S, ev f x = 0
      (∀ f : MvPolynomial (I × I) ℂ,
        (∀ g ∈ H, g.val.conjTranspose * g.val = 1 →
          MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) →
        ∀ g ∈ H, MvPolynomial.eval (fun a => g.val a.1 a.2) f = 0) ∧
      ∃ R : P →ₗ[ℂ] P,
        (∀ f, inv (R f) ∧ (R f).totalDegree ≤ f.totalDegree) ∧
        (∀ f, inv f → R f = f ∧ ∀ h, R (f*h) = f * R h) ∧
        (∀ (X : Set V) (f : P), stable X → (∀ x ∈ X, ev f x = 0) →
          ∀ x ∈ X, ev (R f) x = 0) ∧
        ∀ X Y : Set V, alg X → alg Y → stable X → stable Y → Disjoint X Y →
          ∃ f : P, (∀ x ∈ X, ev (R f) x = 0) ∧ (∀ y ∈ Y, ev (R f) y = 1)) := by
  intro n m I G J V P ev act H Γ hΓ hn had hc L inv stable alg
  have hd := URdense.dense n H had hc
  have hh := URavg.reynolds n m H hc hd (URpoly.integral n m)
  obtain ⟨R, hr, hi, hs⟩ := URfin.extend n m H Γ hΓ hn (URpoly.translate n m) hh
  refine ⟨hd, R, hr, hi, hs, ?_⟩
  intro X Y ax ay sx sy hxy
  obtain ⟨f, hx, hy⟩ := URgeo.separate X Y ax ay hxy
  refine ⟨f, hs X f sx hx, ?_⟩
  have hu : inv (1 : P) := by
    intro g hg x
    exact (map_one (MvPolynomial.eval (act g x))).trans (map_one (MvPolynomial.eval x)).symm
  have hz := hs Y (f - 1) sy (by
    intro y h
    change MvPolynomial.eval y (f - 1) = 0
    rw [map_sub, map_one, hy y h, sub_self])
  intro y h
  have he := hz y h
  change MvPolynomial.eval y (R (f - 1)) = 0 at he
  rw [map_sub, (hi _ hu).1, map_sub, map_one, sub_eq_zero] at he
  exact he

