import Mathlib

/-! Two shifted powers cannot annihilate a nonzero jet of the right length.
The reduction works over any integral domain. -/

open Finset
noncomputable section
namespace ConfluentJet

variable {R : Type*} [CommRing R]

def diff (a : R) (v : ℕ → R) : ℕ → R := fun i => v (i+1) - a * v i

theorem commute (a b : R) : Function.Commute (diff a) (diff b) := by
  intro v
  ext i
  unfold diff
  ring

theorem geometric {a : R} {v : ℕ → R} {n : ℕ} (h : ∀ i < n, diff a v i = 0)
    (b : R) (q i : ℕ) (hi : i+q ≤ n) :
    (diff b)^[q] v i = (a-b)^q * v i := by
  induction q generalizing i with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', diff]
    rw [ih (i+1) (by omega), ih i (by omega),
      sub_eq_zero.mp (h i (by omega) : v (i+1) - a*v i = 0), pow_succ]
    ring

theorem zero [IsDomain R] {a b : R} (hne : a ≠ b) {p q : ℕ}
    {v : ℕ → R} (ha : ∀ i < q, (diff a)^[p] v i = 0)
    (hb : ∀ i < p, (diff b)^[q] v i = 0) :
    ∀ i < p+q, v i = 0 := by
  induction p generalizing v with
  | zero => simpa using ha
  | succ p ih =>
    have hz : ∀ i < p+q, diff a v i = 0 := by
      apply ih
      · intro i hi
        exact ha i hi
      · intro i hi
        rw [← (commute a b).iterate_right q v]
        simp [diff, hb (i+1) (by omega), hb i (by omega)]
    intro i hi
    induction i with
    | zero =>
      have e := hb 0 (by omega)
      rw [geometric hz b q 0 (by omega)] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne))
    | succ i h => simpa [diff, h (by omega)] using hz i (by omega)

def wt (a : R) (q j : ℕ) : R := q.choose j * (-a)^(q-j)

lemma wt_step (a : R) (q j : ℕ) :
    wt a (q+1) (j+1) = wt a q j - a * wt a q (j+1) := by
  unfold wt
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
  by_cases h : q < j+1
  · simp [Nat.choose_eq_zero_of_lt h]
  · rw [show q-j = q-(j+1)+1 by omega, pow_succ]
    ring

theorem expand (a : R) (v : ℕ → R) (q i : ℕ) :
    (diff a)^[q] v i = ∑ j ∈ range (q+1), wt a q j * v (i+j) := by
  induction q generalizing i with
  | zero => simp [wt]
  | succ q ih =>
    rw [Function.iterate_succ_apply', diff, ih (i+1), ih i]
    let c (j : ℕ) := wt a q j * v (i+j)
    have roll : (∑ j ∈ range (q+1), c (j+1)) + c 0 = ∑ j ∈ range (q+1), c j := by
      rw [← sum_range_succ', sum_range_succ c (q+1)]
      simp [c, wt]
    rw [sum_range_succ' _ (q+1)]
    simp_rw [wt_step, sub_mul, mul_assoc a, sum_sub_distrib, ← mul_sum]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    change _ - a * (∑ j ∈ range (q+1), c j) = _ - a * (∑ j ∈ range (q+1), c (j+1)) + _
    rw [← roll]
    simp only [c, wt, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_succ,
      Nat.add_zero]
    ring

open Filter Topology

private theorem tendsto_diff {ι : Type*} {l : Filter ι} (a : ℂ) (p q : ℕ)
    {u : ι → ℕ → ℂ} {v : ℕ → ℂ}
    (h : ∀ j < p + q, Tendsto (fun n => u n j) l (𝓝 (v j))) :
    ∀ i < q, Tendsto (fun n => (diff a)^[p] (u n) i) l (𝓝 ((diff a)^[p] v i)) := by
  induction p generalizing u v with
  | zero => simpa using h
  | succ p ih =>
    apply ih (u := fun n => diff a (u n)) (v := diff a v)
    intro j hj
    exact (h (j+1) (by omega)).sub ((h j (by omega)).const_mul a)

/-- Two limiting annihilators on a sequence of normalized finite jets
must have the same shift, even if they have different orders. -/
theorem common_limit {p q : ℕ} {v : ℕ → ℕ → ℂ}
    (hunit : ∀ n, ‖fun i : Fin (p+q) => v n i.val‖ = 1)
    {a b : ℂ}
    (ha : ∀ i < q, Tendsto (fun n => (diff a)^[p] (v n) i) atTop (𝓝 0))
    (hb : ∀ i < p, Tendsto (fun n => (diff b)^[q] (v n) i) atTop (𝓝 0)) :
    a = b := by
  by_contra hne
  let U : ℕ → Fin (p+q) → ℂ := fun n i => v n i.val
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : Fin (p+q) → ℂ) 1).tendsto_subseq
      (x := U) (fun n => mem_sphere_zero_iff_norm.mpr (hunit n))
  let y (j : ℕ) := if h : j < p+q then x ⟨j, h⟩ else 0
  have hv : ∀ j < p+q, Tendsto (fun n => v (φ n) j) atTop (𝓝 (y j)) := by
    intro j hj
    simp only [y, dite_eq_left hj]
    exact tendsto_pi_nhds.mp hlim ⟨j, hj⟩
  have hz : ∀ j < p+q, y j = 0 := by
    apply zero hne (p := p) (q := q)
    · intro i hi
      exact tendsto_nhds_unique (tendsto_diff a p q hv i hi)
        ((ha i hi).comp hφ.tendsto_atTop)
    · intro i hi
      exact tendsto_nhds_unique (tendsto_diff b q p (by rw [Nat.add_comm]; exact hv) i hi)
        ((hb i hi).comp hφ.tendsto_atTop)
  have hx0 : x = 0 := by
    ext i
    simpa [y] using hz i i.isLt
  simp [hx0] at hx

/-- A monic constant-coefficient operator with symbol (X-a)^q, perturbed
by analytic coefficients flat in the limit at the base point. -/
def NearPower (q : ℕ) (a : ℂ) (g : ℕ → ℂ → ℂ) : Prop :=
  ∃ E : ℕ → ℕ → ℂ → ℂ,
    (∀ n j, j ≤ q → AnalyticAt ℂ (E n j) 0) ∧
    (∀ j ≤ q, ∀ l < q, Tendsto (fun n => iteratedDeriv l (E n j) 0) atTop (𝓝 0)) ∧
    (∀ n, ∀ᶠ z in 𝓝 (0 : ℂ), ∑ j ∈ range (q+1),
      (wt a q j + E n j z) * iteratedDeriv j (g n) z = 0)

def jet (g : ℂ → ℂ) (i : ℕ) : ℂ := iteratedDeriv i g 0

theorem iter_deriv {g : ℂ → ℂ} (i j : ℕ) :
    iteratedDeriv i (iteratedDeriv j g) = iteratedDeriv (i+j) g := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

lemma perturbed_jet (q i : ℕ) (a : ℂ) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (E : ℕ → ℂ → ℂ) (he : ∀ j ≤ q, AnalyticAt ℂ (E j) 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), ∑ j ∈ range (q+1),
      (wt a q j + E j z) * iteratedDeriv j g z = 0) :
    (diff a)^[q] (jet g) i =
      -(∑ j ∈ range (q+1), ∑ l ∈ range (i+1),
        i.choose l * iteratedDeriv l (E j) 0 * jet g (i-l+j)) := by
  have hD (j : ℕ) : ContDiffAt ℂ i (iteratedDeriv j g) 0 :=
    by
      have hgj : Differentiable ℂ (iteratedDeriv j g) := by
        induction j with
        | zero => simpa using hg
        | succ j ih =>
          rw [iteratedDeriv_succ]
          exact ih.deriv
      exact hgj.contDiff.contDiffAt
  let W (j : ℕ) := fun z => wt a q j * iteratedDeriv j g z
  let B (j : ℕ) := E j * iteratedDeriv j g
  have hW (j : ℕ) : ContDiffAt ℂ i (W j) 0 := contDiffAt_const.mul (hD j)
  have hB (j : ℕ) (hj : j ≤ q) : ContDiffAt ℂ i (B j) 0 :=
    (he j hj).contDiffAt.mul (hD j)
  have hz : (fun z => ∑ j ∈ range (q+1), (W j + B j) z) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h] with z hz
    simpa only [add_mul, W, B, Pi.add_apply, Pi.mul_apply] using hz
  have hz' := hz.iteratedDeriv_eq i
  rw [iteratedDeriv_fun_sum (f := fun j => W j + B j)
    (fun j hj => (hW j).add (hB j (Nat.le_of_lt_succ (mem_range.mp hj)))), iteratedDeriv_const] at hz'
  rw [expand, eq_neg_iff_add_eq_zero, ← sum_add_distrib]
  trans ∑ j ∈ range (q+1), iteratedDeriv i (W j + B j) 0
  · refine sum_congr rfl fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [iteratedDeriv_add (hW j) (hB j hj')]
    unfold W B jet
    rw [iteratedDeriv_const_mul _ (hD j), iteratedDeriv_mul (he j hj').contDiffAt (hD j)]
    simp only [iter_deriv]
  · simpa using hz'

variable {g : ℕ → ℂ → ℂ} {q : ℕ}

private theorem vanish_sum {S : Finset ℕ} {f : ℕ → ℕ → ℂ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ S, f i n) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (f := f) (a := fun _ => (0 : ℂ)) S hf

private theorem approach (hg : ∀ n, Differentiable ℂ (g n)) {a : ℂ}
    (ha : NearPower q a g) (c : ℕ → ℂ)
    (hc : ∀ n j, j < q+q → ‖c n * jet (g n) j‖ ≤ 1)
    (i : ℕ) (hi : i < q) :
    Tendsto (fun n => (diff a)^[q] (fun j => c n * jet (g n) j) i) atTop (𝓝 0) := by
  obtain ⟨E, he, ht, h⟩ := ha
  have eq (n : ℕ) :
      (diff a)^[q] (fun j => c n * jet (g n) j) i =
        -(∑ j ∈ range (q+1), ∑ l ∈ range (i+1),
          (i.choose l * iteratedDeriv l (E n j) 0) * (c n * jet (g n) (i-l+j))) := by
    calc
      _ = c n * (diff a)^[q] (jet (g n)) i := by
        rw [expand, expand, mul_sum]
        exact sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = _ := by
        rw [perturbed_jet q i a (g n) (hg n) (E n) (he n) (h n), mul_neg, mul_sum]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun l _ => mul_left_comm _ _ _
  simp_rw [eq]
  suffices Tendsto (fun n => ∑ j ∈ range (q+1), ∑ l ∈ range (i+1),
      (i.choose l * iteratedDeriv l (E n j) 0) * (c n * jet (g n) (i-l+j))) atTop (𝓝 0) by
    simpa only [neg_zero] using this.neg
  apply vanish_sum
  intro j hj
  apply vanish_sum
  intro l hl
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have ht' := (ht j hj' l (by have := mem_range.mp hl; omega)).const_mul (i.choose l : ℂ)
  rw [mul_zero] at ht'
  exact ht'.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun n => hc n (i-l+j) (by omega)))

/-- For families admitting the same nonvanishing analytic solutions, a limiting
constant-coefficient symbol with a single repeated root has a unique center. -/
theorem unique_shift {a b : ℂ} (hq : 0 < q)
    (hg : ∀ n, Differentiable ℂ (g n)) (h0 : ∀ n, g n 0 ≠ 0)
    (ha : NearPower q a g) (hb : NearPower q b g) : a = b := by
  let U (n : ℕ) (i : Fin (q+q)) := jet (g n) i.val
  have hu (n : ℕ) : U n ≠ 0 := by
    intro he
    have := congrFun he ⟨0, by omega⟩
    exact h0 n (by simpa [U, jet] using this)
  let c (n : ℕ) : ℂ := (‖U n‖ : ℂ)⁻¹
  have hn (n : ℕ) : ‖c n • U n‖ = 1 := norm_smul_inv_norm (hu n)
  have hc (n j : ℕ) (hj : j < q+q) : ‖c n * jet (g n) j‖ ≤ 1 :=
    (norm_le_pi_norm (c n • U n) ⟨j, hj⟩).trans (hn n).le
  exact common_limit (p := q) (q := q) (v := fun n j => c n * jet (g n) j) hn
    (approach hg ha c hc) (approach hg hb c hc)

/-- Convergence of coefficient germs is enough for convergence of all
the finitely many derivatives used in the jet obstruction. -/
lemma jet_limit {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U)
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hl : ∀ z ∈ U, Tendsto (fun y : ℕ × ℂ => F y.1 y.2) (atTop ×ˢ 𝓝 z) (𝓝 0))
    (l : ℕ) : Tendsto (fun n => iteratedDeriv l (F n) 0) atTop (𝓝 0) := by
  have hloc : TendstoLocallyUniformlyOn F (fun _ => 0) atTop U := by
    refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun z hz => ?_
    rw [hU.nhdsWithin_eq hz]
    exact (tendsto_const_nhds.prodMk_nhds (hl z hz)).mono_right (nhds_le_uniformity 0)
  have hd (r : ℕ) :
      TendstoLocallyUniformlyOn (fun n => iteratedDeriv r (F n)) (fun _ => 0) atTop U ∧
      ∀ n, DifferentiableOn ℂ (iteratedDeriv r (F n)) U := by
    induction r with
    | zero => simpa using And.intro hloc hF
    | succ r ih =>
      simp only [iteratedDeriv_succ]
      refine ⟨?_, fun n => (ih.2 n).deriv hU⟩
      simpa only [Function.comp_def, deriv_const'] using
        ih.1.deriv (Eventually.of_forall ih.2) hU
  exact (hd l).1.tendsto_at h0

theorem NearPower.of_limit {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U)
    {a : ℂ} {T : ℕ → ℕ → ℂ → ℂ}
    (hT : ∀ n j, j ≤ q → DifferentiableOn ℂ (T n j) U)
    (hl : ∀ j ≤ q, ∀ z ∈ U, Tendsto (fun y : ℕ × ℂ => T y.1 j y.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (wt a q j)))
    (he : ∀ n, ∀ᶠ z in 𝓝 (0 : ℂ), ∑ j ∈ range (q+1),
      T n j z * iteratedDeriv j (g n) z = 0) : NearPower q a g := by
  let E := fun (n j : ℕ) z => T n j z - wt a q j
  have hE (n j : ℕ) (hj : j ≤ q) : DifferentiableOn ℂ (E n j) U :=
    (hT n j hj).sub_const _
  refine ⟨E, fun n j hj => (hE n j hj).analyticAt (hU.mem_nhds h0), ?_, ?_⟩
  · intro j hj l _
    apply jet_limit hU h0 (F := fun n => E n j) (fun n => hE n j hj)
    intro z hz
    simpa only [sub_self] using (hl j hj z hz).sub_const (wt a q j)
  · simpa only [E, add_sub_cancel] using he

open Polynomial
variable {d : ℕ}

/-- Monic polynomial with the coefficients on the right of its recurrence. -/
def mono (c : Fin d → R) : Polynomial R :=
  X ^ d - ∑ j : Fin d, C (c j) * X ^ j.val

/-- Remainder evaluation by a recurrence, without any root simplicity hypothesis. -/
def moments (c : Fin d → R) (a : R) (n : ℕ) : R :=
  if n < d then a ^ n
  else ∑ j : Fin d, c j * moments c a (n - d + j.val)
termination_by n
decreasing_by omega

lemma moments_add (c : Fin d → R) (a : R) (n : ℕ) :
    moments c a (n+d) = ∑ j : Fin d, c j * moments c a (n + j.val) := by
  rw [moments]
  simp [Nat.not_lt.mpr (show d ≤ n+d by omega)]

lemma moments_root {c : Fin d → R} {a : R} (h : (mono c).eval a = 0) (n : ℕ) :
    moments c a n = a ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [moments]
    split
    · rfl
    · rename_i hn
      have hz : a ^ d = ∑ j : Fin d, c j * a ^ j.val := by
        simpa [mono, eval_finsetSum, sub_eq_zero] using h
      calc
        _ = ∑ j : Fin d, c j * a ^ (n - d + j.val) :=
          sum_congr rfl fun j _ => congrArg (c j * ·) (ih _ (by omega))
        _ = a^(n-d) * (∑ j : Fin d, c j * a^j.val) := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by rw [pow_add, mul_left_comm]
        _ = _ := by rw [← hz, ← pow_add, Nat.sub_add_cancel (by omega)]

def test (c : Fin d → R) (a : R) : Polynomial R →ₗ[R] R :=
  Polynomial.lsum fun k => moments c a k • LinearMap.id

lemma test_monomial (c : Fin d → R) (a b : R) (k : ℕ) :
    test c a (C b * X^k) = b * moments c a k := by
  rw [test, Polynomial.lsum_apply, C_mul_X_pow_eq_monomial, sum_monomial_index]
  · simp [mul_comm]
  · simp

lemma test_zero (c : Fin d → R) (a : R) {F : Polynomial R} (h : mono c ∣ F) :
    test c a F = 0 := by
  obtain ⟨P, rfl⟩ := h
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, zero_add]
  | monomial k b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comm, mono, mul_sub, mul_assoc,
      ← pow_add, map_sub, test_monomial, Finset.mul_sum, map_sum, moments_add,
      Finset.mul_sum, sub_eq_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm, ← pow_add, ← map_mul, test_monomial, mul_assoc]

theorem entire_moments (a : ℂ) (n : ℕ) :
    Differentiable ℂ (fun c : Fin d → ℂ => moments c a n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < d
    · have e (c : Fin d → ℂ) : moments c a n = a^n := by rw [moments, ite_eq_left hn]
      simp_rw [e]
      exact differentiable_const _
    · have e (c : Fin d → ℂ) :
        moments c a n = ∑ j : Fin d, c j * moments c a (n-d+j.val) := by
        rw [moments, ite_eq_right hn]
      simp_rw [e]
      apply Differentiable.fun_sum
      exact fun j _ => (differentiable_apply j).mul (ih _ (by omega))

def symbol (q : ℕ) (f : ℂ → ℂ) (z : ℂ) : Polynomial ℂ :=
  ∑ j ∈ range (q+1), C ((q.choose j : ℂ) * (-1)^(q-j) * iteratedDeriv j f z) * X^(q-j)

lemma power_equation (c : Fin d → ℂ) (f : ℂ → ℂ) (z a : ℂ)
    (h : mono c ∣ symbol q f z) :
    ∑ j ∈ range (q+1), ((q.choose j : ℂ) * (-1)^(q-j) *
      moments c a (q-j)) * iteratedDeriv j f z = 0 := by
  have hz := test_zero c a h
  unfold symbol at hz
  rw [map_sum] at hz
  simp_rw [test_monomial] at hz
  convert hz using 1
  exact sum_congr rfl fun j _ => mul_right_comm _ _ _

/-- A monic moving divisor of the frozen differential symbols, with coefficients
holomorphic in a fixed neighborhood and tending there locally uniformly to constants,
can have only one distinct limiting root. -/
theorem limiting_roots (hq : 0 < q)
    (hg : ∀ n, Differentiable ℂ (g n)) (hn : ∀ n, g n 0 ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U)
    (c : ℕ → ℂ → Fin d → ℂ) (C₀ : Fin d → ℂ)
    (hc : ∀ n, DifferentiableOn ℂ (c n) U)
    (ht : ∀ z ∈ U, Tendsto (fun y : ℕ × ℂ => c y.1 y.2) (atTop ×ˢ 𝓝 z) (𝓝 C₀))
    (hd : ∀ n, ∀ᶠ z in 𝓝 (0 : ℂ), mono (c n z) ∣ symbol q (g n) z) :
    ∀ a b, (mono C₀).eval a = 0 → (mono C₀).eval b = 0 → a = b := by
  suffices h : ∀ a, (mono C₀).eval a = 0 → NearPower q a g from
    fun a b ha hb => unique_shift hq hg hn (h a ha) (h b hb)
  intro a ha
  let T (n j : ℕ) (z : ℂ) :=
    (q.choose j : ℂ) * (-1)^(q-j) * moments (c n z) a (q-j)
  apply NearPower.of_limit hU h0 (T := T)
  · intro n j _
    exact ((entire_moments a (q-j)).comp_differentiableOn (hc n)).const_mul _
  · intro j _ z hz
    have A := ((entire_moments a (q-j) (d := d)).continuous.tendsto C₀).comp (ht z hz)
    rw [moments_root ha] at A
    unfold wt
    rw [neg_eq_neg_one_mul a, mul_pow, ← mul_assoc]
    exact A.const_mul _
  · intro n
    filter_upwards [hd n] with z hz
    exact power_equation _ _ _ _ hz

open Complex

/-- Gauge transform of the frozen symbol. -/
theorem weighted_deriv (q : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z w : ℂ) :
    iteratedDeriv q (fun u => f u * exp (-w * u)) z =
      (symbol q f z).eval w * exp (-w * z) := by
  rw [iteratedDeriv_fun_mul hf.contDiff.contDiffAt (by fun_prop), symbol, eval_finsetSum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [iteratedDeriv_cexp_const_mul, eval_mul, eval_C, eval_pow, eval_X]
  rw [neg_eq_neg_one_mul w, mul_pow]
  ring

def tilt (f : ℂ → ℂ) (u t b z : ℂ) : ℂ := f (u+t*z) * exp (b*z)

lemma tilt_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (u t b : ℂ) :
    Differentiable ℂ (tilt f u t b) := by unfold tilt; fun_prop

theorem symbol_affine (q : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (u t b z v : ℂ) :
    (symbol q (tilt f u t b) z).eval (b + t*v) =
      t^q * exp (b*z) * (symbol q f (u+t*z)).eval v := by
  let h (x : ℂ) := f x * exp (-v * x)
  have he : (fun x => tilt f u t b x * exp (-(b+t*v) * x)) =
      fun x => exp (v*u) * h (u+t*x) := by
    ext x
    simp only [tilt, h, mul_assoc, ← exp_add, mul_left_comm (exp (v*u)) (f _)]
    ring_nf
  have hd : ContDiff ℂ q (fun x => h (u+x)) := by
    have hh : Differentiable ℂ (fun x => h (u+x)) := by unfold h; fun_prop
    exact hh.contDiff
  apply mul_right_cancel₀ (exp_ne_zero (-(b+t*v)*z))
  rw [← weighted_deriv q (tilt_entire hf u t b), he, iteratedDeriv_const_mul_field]
  change exp (v*u) * iteratedDeriv q (fun x => (fun y => h (u+y)) (t*x)) z = _
  rw [iteratedDeriv_comp_const_mul hd t, iteratedDeriv_comp_const_add]
  dsimp only [h]
  rw [weighted_deriv q hf]
  have ee : exp (v*u) * exp (-v * (u + t*z)) = exp (b*z) * exp (-(b+t*v) * z) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  linear_combination t^q * (symbol q f (u+t*z)).eval v * ee

/-- A single change of variables for magnetic translations and blow-ups.
The frozen variable is the physical conjugate coordinate, scaled by `α`. -/
def magnetic (α : ℂ) (q : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ[X] :=
  (symbol q f z).comp (C α * X)

lemma magnetic_eval (α : ℂ) (q : ℕ) (f : ℂ → ℂ) (z w : ℂ) :
    (magnetic α q f z).eval w = (symbol q f z).eval (α*w) := by
  simp [magnetic, eval_comp]

theorem scaled (q : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (α u t b c s z : ℂ) (ht : t * (α*s) = 1) (hb : b + t*(α*c) = 0) :
    symbol q (tilt f u t b) z = C (t^q * exp (b*z)) *
      (magnetic α q f (u+t*z)).comp (C c + C s * X) := by
  apply Polynomial.funext
  intro w
  rw [eval_mul, eval_C, eval_comp, eval_add, eval_C, eval_mul, eval_C, eval_X, magnetic_eval]
  have h := symbol_affine q hf u t b z (α*(c+s*w))
  rwa [show b+t*(α*(c+s*w)) = w by linear_combination hb + w*ht] at h

theorem scaled_dvd (q : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (α u t b c s z : ℂ) (ht : t * (α*s) = 1) (hb : b + t*(α*c) = 0)
    {P Q : ℂ[X]} (hP : P ∣ magnetic α q f (u+t*z))
    (hQ : Q ∣ P.comp (C c + C s * X)) :
    Q ∣ symbol q (tilt f u t b) z := by
  obtain ⟨R, e⟩ := hP
  rw [scaled q hf α u t b c s z ht hb, e, mul_comp]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hQ _) _

/-- Limiting roots after arbitrary affine blow-up of both coordinates.
No separation of the moving roots and no bound on the growth of `f` is used. -/
theorem blowup_roots {q d : ℕ} (hq : 0 < q) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {α : ℂ} (hα : α ≠ 0) (u c s : ℕ → ℂ) (hs : ∀ n, s n ≠ 0) (hu : ∀ n, f (u n) ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U)
    (A : ℕ → ℂ → Fin d → ℂ) (L : Fin d → ℂ)
    (ha : ∀ n, DifferentiableOn ℂ (A n) U)
    (ht : ∀ z ∈ U, Tendsto (fun y : ℕ × ℂ => A y.1 y.2) (atTop ×ˢ 𝓝 z) (𝓝 L))
    (hd : ∀ n, ∀ᶠ z in 𝓝 (0 : ℂ), mono (A n z) ∣
      (magnetic α q f (u n + (α * s n)⁻¹*z)).comp (C (c n) + C (s n) * X)) :
    ∀ a b, (mono L).eval a = 0 → (mono L).eval b = 0 → a = b := by
  let t (n : ℕ) := (α * s n)⁻¹
  let b (n : ℕ) := -(t n * (α * c n))
  apply limiting_roots (g := fun n => tilt f (u n) (t n) (b n)) hq
    (fun n => tilt_entire hf _ _ _) _ hU h0 A L ha ht
  · intro n
    filter_upwards [hd n] with z hz
    apply scaled_dvd q hf α (u n) (t n) (b n) (c n) (s n) z _ _ (dvd_refl _) hz
    · exact inv_mul_cancel₀ (mul_ne_zero hα (hs n))
    · exact neg_add_cancel _
  · intro n
    simpa [tilt] using hu n

end ConfluentJet
end
