import Mathlib

/-! Monic division commutes with coefficientwise limits on bounded degree
families. The universal remainder formula also gives analyticity for §4. -/

noncomputable section
open Polynomial Filter
open scoped Topology

namespace LDReflect

section Universal
variable {R : Type*} [CommRing R]

/-- Left coordinates are coefficients of the dividend, right of the divisor. -/
def coordinates (A P : Polynomial R) : ℕ ⊕ ℕ → R
  | .inl j => A.coeff j
  | .inr j => P.coeff j

private def dividend (R : Type*) [CommRing R] (q : ℕ) :
    Polynomial (MvPolynomial (ℕ ⊕ ℕ) R) :=
  ∑ j ∈ Finset.range (q + 1), C (MvPolynomial.X (Sum.inl j)) * X ^ j

private def divisor (R : Type*) [CommRing R] (d : ℕ) :
    Polynomial (MvPolynomial (ℕ ⊕ ℕ) R) :=
  X ^ d + ∑ j ∈ Finset.range d, C (MvPolynomial.X (Sum.inr j)) * X ^ j

private theorem divisor_monic (R : Type*) [CommRing R] (d : ℕ) :
    (divisor R d).Monic := by
  apply monic_X_pow_add
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
  intro j hj
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le j _)
    (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))

/-- A polynomial expression for a remainder coefficient. Its variables are
independent of the evaluation points and of all root multiplicities. -/
def remainderFormula (R : Type*) [CommRing R] (q d n : ℕ) :
    MvPolynomial (ℕ ⊕ ℕ) R :=
  (dividend R q %ₘ divisor R d).coeff n

theorem eval_remainderFormula {A P : Polynomial R} {q d : ℕ}
    (hq : A.natDegree ≤ q) (hp : P.Monic) (hd : P.natDegree = d) (n : ℕ) :
    MvPolynomial.eval (coordinates A P) (remainderFormula R q d n) =
      (A %ₘ P).coeff n := by
  have ha := (A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)).symm
  have hb := hp.as_sum.symm
  rw [hd] at hb
  rw [remainderFormula, ← coeff_map, map_modByMonic _ (divisor_monic R d)]
  simp only [dividend, divisor, Polynomial.map_add, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, MvPolynomial.eval_X,
    coordinates, ha, hb]

end Universal

section Limits
variable {R ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {l : Filter ι} {a p : ι → Polynomial R} {A P : Polynomial R} {q d : ℕ}

/-- Remainder coefficients converge when the monic degree stays fixed.
Neither simplicity of roots nor nonvanishing of the dividend is required. -/
theorem tendsto_coeff_modByMonic
    (ha : ∀ j, Tendsto (fun i => (a i).coeff j) l (𝓝 (A.coeff j)))
    (hp : ∀ j, Tendsto (fun i => (p i).coeff j) l (𝓝 (P.coeff j)))
    (hb : ∀ᶠ i in l, (a i).natDegree ≤ q ∧ (p i).Monic ∧ (p i).natDegree = d)
    (hA : A.natDegree ≤ q) (hP : P.Monic) (hd : P.natDegree = d) (n : ℕ) :
    Tendsto (fun i => (a i %ₘ p i).coeff n) l (𝓝 ((A %ₘ P).coeff n)) := by
  have ht : Tendsto (fun i => coordinates (a i) (p i)) l (𝓝 (coordinates A P)) := by
    apply tendsto_pi_nhds.mpr
    rintro (j | j)
    · exact ha j
    · exact hp j
  rw [← eval_remainderFormula hA hP hd]
  have ht' := ((MvPolynomial.continuous_eval (remainderFormula R q d n)).tendsto
    (coordinates A P)).comp ht
  apply ht'.congr'
  filter_upwards [hb] with i hi
  exact eval_remainderFormula hi.1 hi.2.1 hi.2.2 n

variable [T2Space R] [l.NeBot]

omit [IsTopologicalRing R] in
theorem natDegree_le_of_tendsto_coeff
    (ha : ∀ j, Tendsto (fun i => (a i).coeff j) l (𝓝 (A.coeff j)))
    (hb : ∀ᶠ i in l, (a i).natDegree ≤ q) : A.natDegree ≤ q := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  apply tendsto_nhds_unique (ha n)
  apply tendsto_const_nhds.congr'
  filter_upwards [hb] with i hi
  exact (coeff_eq_zero_of_natDegree_lt (hi.trans_lt hn)).symm

/-- Closedness of monic divisibility for an arbitrary nontrivial filter.
The hypotheses only impose degree conditions on the approximants. -/
theorem dvd_of_tendsto_coeff [Nontrivial R]
    (ha : ∀ j, Tendsto (fun i => (a i).coeff j) l (𝓝 (A.coeff j)))
    (hp : ∀ j, Tendsto (fun i => (p i).coeff j) l (𝓝 (P.coeff j)))
    (hb : ∀ᶠ i in l, (a i).natDegree ≤ q ∧ (p i).Monic ∧
      (p i).natDegree = d ∧ p i ∣ a i) :
    P.Monic ∧ P.natDegree = d ∧ P ∣ A := by
  have hA := natDegree_le_of_tendsto_coeff (q := q) ha (hb.mono fun _ hi => hi.1)
  have hP := natDegree_le_of_tendsto_coeff (q := d) hp (hb.mono fun _ hi => hi.2.2.1.le)
  have hc : P.coeff d = 1 := by
    apply tendsto_nhds_unique (hp d)
    apply tendsto_const_nhds.congr'
    filter_upwards [hb] with i hi
    rw [← hi.2.2.1, coeff_natDegree, hi.2.1.leadingCoeff]
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hP (hc.trans_ne one_ne_zero)
  have hm : P.Monic := by rw [Monic.def, ← coeff_natDegree, hd, hc]
  refine ⟨hm, hd, (modByMonic_eq_zero_iff_dvd hm).mp ?_⟩
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro n
  rw [coeff_zero]
  have he := tendsto_coeff_modByMonic ha hp
    (hb.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩) hA hm hd n
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr'
  filter_upwards [hb] with i hi
  rw [(modByMonic_eq_zero_iff_dvd hi.2.1).mpr hi.2.2.2, coeff_zero]

end Limits

/-- A local analytic version for the differentiations at the next step. -/
theorem analyticAt_coeff_modByMonic {a p : ℂ → Polynomial ℂ} {q d : ℕ} {x : ℂ}
    (ha : ∀ j, AnalyticAt ℂ (fun y => (a y).coeff j) x)
    (hp : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x)
    (hb : ∀ᶠ y in 𝓝 x, (a y).natDegree ≤ q ∧ (p y).Monic ∧ (p y).natDegree = d)
    (n : ℕ) : AnalyticAt ℂ (fun y => (a y %ₘ p y).coeff n) x := by
  let v := fun y => coordinates (a y) (p y)
  have hv : ∀ j, AnalyticAt ℂ (fun y => v y j) x := by
    rintro (j | j)
    · exact ha j
    · exact hp j
  apply (AnalyticAt.aeval_mvPolynomial (f := v) hv (remainderFormula ℂ q d n)).congr
  filter_upwards [hb] with y hy
  exact eval_remainderFormula hy.1 hy.2.1 hy.2.2 n

section Bridge
variable {K G : Polynomial (Polynomial ℂ)} {A : ℂ → Polynomial ℂ}
    {S : Set ℂ} {z : ℂ} {q : ℕ}

/-- Evaluate the coefficient variable, then normalize in the outer variable.
Use on the open set where K.leadingCoeff does not vanish. -/
def normalizedAt (K : Polynomial (Polynomial ℂ)) (z : ℂ) : Polynomial ℂ :=
  K.map (evalRingHom z) * C (K.leadingCoeff.eval z)⁻¹

theorem coeff_normalizedAt (K : Polynomial (Polynomial ℂ)) (z : ℂ) (j : ℕ) :
    (normalizedAt K z).coeff j = (K.coeff j).eval z * (K.leadingCoeff.eval z)⁻¹ := by
  rw [normalizedAt, coeff_mul_C, coeff_map]
  rfl

theorem regular_isOpen (K : Polynomial (Polynomial ℂ)) :
    IsOpen {y : ℂ | K.leadingCoeff.eval y ≠ 0} :=
  isOpen_ne_fun K.leadingCoeff.continuous continuous_const

theorem analyticAt_coeff_normalizedAt (hz : K.leadingCoeff.eval z ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun y => (normalizedAt K y).coeff j) z := by
  simp only [coeff_normalizedAt]
  exact ((K.coeff j).differentiable.analyticAt z).mul
    ((K.leadingCoeff.differentiable.analyticAt z).inv hz)

theorem normalizedAt_dvd (hKG : K ∣ G) (hz : K.leadingCoeff.eval z ≠ 0) :
    (normalizedAt K z).Monic ∧ (normalizedAt K z).natDegree = K.natDegree ∧
    normalizedAt K z ∣ G.map (evalRingHom z) := by
  have h : evalRingHom z K.leadingCoeff ≠ 0 := hz
  refine ⟨?_, ?_, ?_⟩
  · apply monic_mul_C_of_leadingCoeff_mul_eq_one
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero (evalRingHom z) h]
    exact mul_inv_cancel₀ hz
  · rw [normalizedAt, natDegree_mul_C (inv_ne_zero hz),
      natDegree_map_of_leadingCoeff_ne_zero (evalRingHom z) h]
  · have hu : IsUnit (C (K.leadingCoeff.eval z)⁻¹) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hz))
    exact hu.mul_right_dvd.mpr (Polynomial.map_dvd _ hKG)

/-- The remainder of a fixed test polynomial is analytic through all
collisions of roots on the regular leading-coefficient locus. -/
theorem analyticAt_coeff_remainder (B : Polynomial ℂ)
    (hz : K.leadingCoeff.eval z ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun y => (B %ₘ normalizedAt K y).coeff j) z := by
  apply analyticAt_coeff_modByMonic (a := fun _ => B) (p := normalizedAt K)
    (q := B.natDegree) (d := K.natDegree) (fun _ => analyticAt_const)
    (analyticAt_coeff_normalizedAt hz)
  filter_upwards [K.leadingCoeff.continuousAt.eventually_ne hz] with y hy
  obtain ⟨hm, hn, _⟩ := normalizedAt_dvd (dvd_refl K) hy
  exact ⟨le_rfl, hm, hn⟩

/-- A single closure point suffices. The coefficients of A need only be
continuous within S there, and the degree bound is only needed on S. -/
theorem normalizedAt_dvd_of_mem_closure (hKG : K ∣ G)
    (hs : z ∈ closure S) (hz : K.leadingCoeff.eval z ≠ 0)
    (ha : ∀ j, ContinuousWithinAt (fun y => (A y).coeff j) S z)
    (hb : ∀ y ∈ S, (A y).natDegree ≤ q)
    (hd : ∀ y ∈ S, G.map (evalRingHom y) ∣ A y) :
    (normalizedAt K z).Monic ∧ (normalizedAt K z).natDegree = K.natDegree ∧
    normalizedAt K z ∣ A z := by
  have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hs
  apply dvd_of_tendsto_coeff (l := 𝓝[S] z) (a := A) (p := normalizedAt K) (q := q)
  · exact ha
  · exact fun j => (analyticAt_coeff_normalizedAt hz j).continuousAt.continuousWithinAt
  · have hreg : ∀ᶠ y in 𝓝[S] z, K.leadingCoeff.eval y ≠ 0 :=
      (K.leadingCoeff.continuousAt.eventually_ne hz).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hreg] with y hy hy'
    obtain ⟨hm, hn, hdiv⟩ := normalizedAt_dvd hKG hy'
    exact ⟨hb y hy, hm, hn, hdiv.trans (hd y hy)⟩

/-- Dense divisibility of the original bivariate polynomial extends to every
regular specialization of the selected factor. No assumption on the roots of A. -/
theorem normalizedAt_dvd_of_dense (hKG : K ∣ G) (hs : Dense S)
    (ha : ∀ j, Continuous (fun y => (A y).coeff j))
    (hb : ∀ y, (A y).natDegree ≤ q)
    (hd : ∀ y ∈ S, G.map (evalRingHom y) ∣ A y)
    (z : ℂ) (hz : K.leadingCoeff.eval z ≠ 0) :
    (normalizedAt K z).Monic ∧ (normalizedAt K z).natDegree = K.natDegree ∧
    normalizedAt K z ∣ A z :=
  normalizedAt_dvd_of_mem_closure hKG (hs z) hz
    (fun j => (ha j).continuousWithinAt) (fun y _ => hb y) hd

/-- Finite continuous linear combinations of fixed polynomial tests.
For the Landau family the fixed tests can be powers of a scalar times X. -/
theorem normalizedAt_dvd_of_dense_sum {ι : Type*} (I : Finset ι)
    (f : ι → ℂ → ℂ) (B : ι → Polynomial ℂ) (hf : ∀ i ∈ I, Continuous (f i))
    (hKG : K ∣ G) (hs : Dense S)
    (hd : ∀ y ∈ S, G.map (evalRingHom y) ∣ ∑ i ∈ I, C (f i y) * B i)
    (z : ℂ) (hz : K.leadingCoeff.eval z ≠ 0) :
    (normalizedAt K z).Monic ∧ (normalizedAt K z).natDegree = K.natDegree ∧
    normalizedAt K z ∣ ∑ i ∈ I, C (f i z) * B i := by
  refine normalizedAt_dvd_of_dense (A := fun y => ∑ i ∈ I, C (f i y) * B i)
    (q := I.sup fun i => (B i).natDegree) hKG hs ?_ ?_ hd z hz
  · intro j
    simp only [finsetSum_coeff, coeff_C_mul]
    exact continuous_finsetSum I fun i hi => (hf i hi).mul continuous_const
  · intro y
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (Finset.le_sup (f := fun k => (B k).natDegree) hi)

end Bridge
end LDReflect
