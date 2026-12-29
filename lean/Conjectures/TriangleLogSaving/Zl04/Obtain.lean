import Conjectures.TriangleLogSaving.Zl04.Resolve
import Conjectures.TriangleLogSaving.Zl04.Large
import Conjectures.TriangleLogSaving.Zl04.Uniform

/- Uses xiao-qiu-qiu's verified Za01.Basis.Result and Za01.Theta.Result for
finite syntheses, their decay, and the everywhere positive lower bound. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology NNReal
namespace PhiCone

private lemma raise_level {m n : ℕ} (hm : m ≤ n) (c : Fin (m+1) → ℝ) :
    ∃ d : Fin (n+1) → ℝ, synthesis c = synthesis d := by
  induction n, hm using Nat.le_induction with
  | base => exact ⟨c, rfl⟩
  | succ n _ ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨Fin.snoc (α := fun _ => ℝ) d 0, hd.trans ?_⟩
    funext x
    unfold synthesis
    rw [Fin.sum_univ_castSucc (n := n+1)]
    simp [basis]

private def synSpace : Submodule ℝ (ℝ → ℝ) :=
 {carrier := {f | ∃ m : ℕ, ∃ c : Fin (m+1) → ℝ, f = synthesis c}
  smul_mem' := by
    rintro a _ ⟨m, c, rfl⟩
    exact ⟨m, fun i => a*c i, by ext x; simp [synthesis, Finset.mul_sum, mul_assoc]⟩
  zero_mem' := ⟨0, fun _ => 0, by ext x; simp [synthesis]⟩, add_mem' := by
    rintro _ _ ⟨m, c, rfl⟩ ⟨n, d, rfl⟩
    obtain ⟨u, hu⟩ := raise_level (le_max_left m n) c
    obtain ⟨v, hv⟩ := raise_level (le_max_right m n) d
    refine ⟨max m n, fun i => u i + v i, ?_⟩
    rw [hu, hv]
    ext x
    simp [synthesis, add_mul, Finset.sum_add_distrib] }

private lemma syn_basis (k : ℕ) : iteratedDeriv (2*k) phi ∈ synSpace := by
  refine ⟨k, fun i => if i = Fin.last k then 1 else 0, ?_⟩
  ext x
  simp [synthesis, ite_mul, basis]

private lemma syn_cont (f : synSpace) : Continuous f.val := by
  obtain ⟨m, c, he⟩ := f.property
  rw [he]
  exact synthesis_cont c

private lemma syn_tail {m : ℕ} (c : Fin (m+1) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in cocompact ℝ, |synthesis c x| ≤ ε * iteratedDeriv (2*(m+1)) phi x := by
  obtain ⟨C, _, hC⟩ := synthesis_env c
  have ha : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop :=
    tendsto_norm_cocompact_atTop
  have h2 := (Real.tendsto_exp_atTop.comp (ha.const_mul_atTop (show (0:ℝ)<2 by norm_num))).const_mul_atTop Real.pi_pos
  have h4 := (Real.tendsto_exp_atTop.comp (ha.const_mul_atTop (show (0:ℝ)<4 by norm_num))).const_mul_atTop (half_pos hε)
  filter_upwards [h2.eventually (eventually_ge_atTop (40 * (((m+1:ℕ):ℝ)+1))),
    h4.eventually (eventually_ge_atTop C)] with x hx hxc
  let d := 2*(m+1)+2
  have hp : Real.exp (2*|x|)^d ≤ (π*Real.exp (2*|x|))^d := by
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [Real.pi_gt_three])
  refine (hC x).trans ?_
  calc
    _ ≤ (ε / 2 * Real.exp (4*|x|)) * Real.exp ((9/2+4*(m:ℝ))*|x|-π*Real.exp (2*|x|)) :=
      mul_le_mul_of_nonneg_right hxc (Real.exp_pos _).le
    _ = ε * (Real.exp (|x|/2-π*Real.exp (2*|x|)) * Real.exp (2*|x|)^d / 2) := by
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have he : 4*|x| + ((9/2+4*(m:ℝ))*|x|-π*Real.exp (2*|x|)) =
          |x|/2-π*Real.exp (2*|x|) + (d:ℝ)*(2*|x|) := by
        unfold d
        push_cast
        ring
      rw [he]
      ring
    _ ≤ ε * (Real.exp (|x|/2-π*Real.exp (2*|x|)) * (π*Real.exp (2*|x|))^d / 2) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (large (m+1) x hx) hε.le

private lemma syn_phi : phi ∈ synSpace := by
  simpa using syn_basis 0

private lemma syn_pos (x : ℝ) : 0 < phi x := (Real.exp_pos _).trans_le (phi_lower x)

private lemma syn_dom (f : synSpace) :
    ∃ g : synSpace, (∀ x : ℝ, |f.val x| ≤ g.val x) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in cocompact ℝ, |f.val x| ≤ ε * g.val x := by
  obtain ⟨m, c, hf⟩ := f.property
  let u := iteratedDeriv (2*(m+1)) phi
  have hu : u ∈ synSpace := syn_basis _
  obtain ⟨K, hK, hk⟩ := mem_cocompact.mp (syn_tail c 1 one_pos)
  have hct : Continuous (fun x => (|f.val x| - u x) / phi x) :=
    ((syn_cont f).abs.sub (syn_cont ⟨u, hu⟩)).div phi_cont (fun x => (syn_pos x).ne')
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hct.continuousOn
  refine ⟨⟨u + max B 0 • phi, synSpace.add_mem hu (synSpace.smul_mem _ syn_phi)⟩, ?_, ?_⟩
  · intro x
    change |f.val x| ≤ u x + max B 0 * phi x
    by_cases hx : x ∈ K
    · have hh : (|f.val x| - u x) / phi x ≤ max B 0 :=
        (le_abs_self _).trans ((hB x hx).trans (le_max_left _ _))
      linarith [(div_le_iff₀ (syn_pos x)).mp hh]
    · have ht : |synthesis c x| ≤ 1 * u x := hk hx
      rw [hf]
      exact (ht.trans_eq (one_mul _)).trans
        (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (syn_pos x).le))
  · intro ε hε
    filter_upwards [syn_tail c ε hε] with x hx
    rw [hf]
    exact hx.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (syn_pos x).le)) hε.le)

private lemma syn_weight (b : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => (Real.cosh (x/2) - b) * iteratedDeriv (2*k) phi x) := by
  have hi : Integrable (fun x : ℝ => Real.exp (-|x| / 2)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/2) 0).congr_fun ?_
        measurableSet_Iic
      intro x hx
      dsimp only
      rw [abs_of_nonpos (Set.mem_Iic.mp hx), neg_neg]
      congr 1
      ring
    · refine (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/2 < 0) 0).congr_fun ?_
        measurableSet_Ioi
      intro x hx
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp hx)]
      congr 1
      ring
  obtain ⟨C, hC, h⟩ := uniform
  let D := C * 24^(2*k) * (2*k).factorial
  have hc : Continuous (iteratedDeriv (2*k) phi) := syn_cont ⟨_, syn_basis k⟩
  refine (hi.const_mul ((1+|b|)*D)).mono' ((by fun_prop :
    Continuous (fun x : ℝ => (Real.cosh (x/2) - b) * iteratedDeriv (2*k) phi x))).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hw : |Real.cosh (x/2) - b| ≤ (1+|b|)*Real.exp (|x|/2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq, add_mul, one_mul]
    have h1 := Real.exp_le_exp.mpr (show x/2 ≤ |x|/2 by linarith [le_abs_self x])
    have h2 := Real.exp_le_exp.mpr (show -(x/2) ≤ |x|/2 by linarith [neg_le_abs x])
    have h3 := le_mul_of_one_le_right (abs_nonneg b)
      (Real.one_le_exp (x := |x|/2) (by positivity))
    linarith
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul hw (h (2*k) x) (abs_nonneg _) (by positivity)).trans_eq ?_
  change _ * (D * Real.exp (-|x|)) = _
  rw [mul_mul_mul_comm, ← Real.exp_add]
  ring_nf

private lemma syn_int (b : ℝ) (f : synSpace) :
    Integrable (fun x : ℝ => (Real.cosh (x/2) - b) * f.val x) := by
  obtain ⟨m, c, hf⟩ := f.property
  rw [hf]
  simp only [synthesis, Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  simp_rw [mul_left_comm (Real.cosh _ - b) (c i)]
  exact (syn_weight b i.val).const_mul (c i)

private def syn_func (b : ℝ) : synSpace →ₗ[ℝ] ℝ where
  toFun f := ∫ x, (Real.cosh (x/2) - b) * f.val x
  map_add' f g := by
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (syn_int b f) (syn_int b g)
  map_smul' a f := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (Real.cosh _ - b) a]
    exact integral_const_mul _ _

theorem obtainMeasure (b : ℝ)
    (h : ∀ (m : ℕ) (c : Fin (m+1) → ℝ), (∀ x, 0 ≤ synthesis c x) →
      0 ≤ ∫ x, (Real.cosh (x/2) - b) * synthesis c x) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
      (∀ f : ℝ → ℝ, (Integrable f μ ↔ Integrable (fun x => f (-x)) μ) ∧
       (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ) ∧
      ∀ k : ℕ, Integrable (iteratedDeriv (2*k) phi) μ ∧
      (∫ x, iteratedDeriv (2*k) phi x ∂μ) =
        ∫ x, (Real.cosh (x/2) - b) * iteratedDeriv (2*k) phi x := by
  have hpos (f : synSpace) (hf : ∀ x, 0 ≤ f.val x) : 0 ≤ syn_func b f := by
    obtain ⟨m,c,hc⟩ := f.property
    change 0 ≤ ∫ x, (Real.cosh (x/2) - b) * f.val x
    rw [hc] at hf ⊢
    exact h m c hf
  obtain ⟨ν, hν, he⟩ := resolve synSpace (syn_func b) syn_cont hpos
    ⟨⟨phi, syn_phi⟩, syn_pos⟩ syn_dom
  let e := MeasurableEquiv.neg ℝ
  have hev : e ∘ e = id := funext fun x => neg_neg x
  have hl : IsFiniteMeasureOnCompacts (ν.map e) := by
    constructor
    intro K hK
    rw [Measure.map_apply e.measurable hK.measurableSet]
    have hk : IsCompact (e ⁻¹' K) := by
      rw [show e ⁻¹' K = e '' K by
        ext x
        exact ⟨fun hx => ⟨e x, hx, neg_neg x⟩, by
          rintro ⟨y, hy, rfl⟩
          change -(-y) ∈ K
          rwa [neg_neg]⟩]
      exact hK.image (continuous_neg : Continuous (fun x : ℝ => -x))
    exact hk.measure_lt_top
  let μ := (1/2:ℝ≥0) • (ν + ν.map e)
  have hmu : μ.map e = μ := by
    unfold μ
    rw [Measure.map_smul _ e.measurable.aemeasurable, Measure.map_add _ _ e.measurable,
      Measure.map_map e.measurable e.measurable, hev, Measure.map_id, add_comm]
  have hloc : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    simp only [μ, smul_apply, add_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr
      ⟨hK.measure_lt_top, hK.measure_lt_top⟩)
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · intro f
    have h1 := integrable_map_equiv (μ := μ) e f
    have h2 := integral_map_equiv (μ := μ) e f
    rw [hmu] at h1 h2
    exact ⟨h1, h2.symm⟩
  · intro k
    let f := iteratedDeriv (2*k) phi
    have hs : (fun x => f (e x)) = f := funext (basis_sym (Fin.last k))
    obtain ⟨hi, hh⟩ := he ⟨f, syn_basis k⟩
    change Integrable f ν at hi
    have hi' : Integrable f (ν.map e) := (integrable_map_equiv e f).mpr (by
      change Integrable (fun x => f (e x)) ν
      rwa [hs])
    refine ⟨(hi.add_measure hi').smul_measure_nnreal, ?_⟩
    refine Eq.trans ?_ hh
    change (∫ x, f x ∂μ) = ∫ x, f x ∂ν
    unfold μ
    rw [integral_smul_nnreal_measure, integral_add_measure hi hi', integral_map_equiv, hs]
    norm_num [NNReal.smul_def]
    ring

end PhiCone
