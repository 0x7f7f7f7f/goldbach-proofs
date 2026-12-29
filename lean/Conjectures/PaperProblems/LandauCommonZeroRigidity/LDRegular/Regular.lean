import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Jet
/-! Regular singularities of the frozen magnetic polynomial.

At a zero of order `m`, every logarithmic jet scaled by the corresponding
power of the local parameter is regular, with value the falling factorial
of `m`. This also identifies the limiting equation for rescaled roots. -/

noncomputable section
namespace LDRegular

open Filter Topology Polynomial Finset ConfluentJet

variable {f g : ℂ → ℂ} {α p : ℂ} {q m : ℕ}

private lemma euler_product (n : ℕ) (p z : ℂ) (hg : DifferentiableAt ℂ g z) :
    (z-p) * deriv (fun y => (y-p)^n * g y) z =
      (n:ℂ) * (z-p)^n * g z + (z-p)^n * ((z-p) * deriv g z) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := (((hasDerivAt_id' z).sub_const p).pow (n+1)).mul hg.hasDerivAt
    change (z-p) * deriv ((fun y : ℂ => y-p) ^ (n+1) * g) z = _
    rw [h.deriv, Nat.succ_sub_one, Pi.pow_apply, pow_succ]
    ring

/-- Apply the Euler operator, differentiating an identity of germs without
dividing by the local parameter. This works even beyond the order of vanishing. -/
lemma euler_jet (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hfg : f =ᶠ[𝓝 p] fun z => (z-p)^m * g z) (j : ℕ) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u p ∧ u p = (m.descFactorial j : ℂ) * g p ∧
      (fun z => (z-p)^j * iteratedDeriv j f z) =ᶠ[𝓝 p] fun z => (z-p)^m * u z := by
  induction j with
  | zero => exact ⟨g, hg, by simp, by simpa using hfg⟩
  | succ j ih =>
    obtain ⟨u, hu, hu0, he⟩ := ih
    refine ⟨fun z => ((m:ℂ)-j) * u z + (z-p) * deriv u z,
      (analyticAt_const.mul hu).add ((analyticAt_id.sub analyticAt_const).mul hu.deriv), ?_, ?_⟩
    · dsimp only
      rw [hu0, Nat.descFactorial_succ, Nat.cast_mul]
      by_cases h : j ≤ m
      · rw [Nat.cast_sub h]
        ring
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
    · have hj : AnalyticAt ℂ (iteratedDeriv j f) p := by
        rw [iteratedDeriv_eq_iterate]
        exact hf.iterated_deriv _
      filter_upwards [he, he.deriv, hj.eventually_analyticAt, hu.eventually_analyticAt]
        with z ez dz hz uz
      have h := congrArg (fun a : ℂ => (z-p) * a) dz
      change (z-p) * _ = (z-p) * _ at h
      rw [euler_product j p z hz.differentiableAt, euler_product m p z uz.differentiableAt] at h
      rw [iteratedDeriv_succ, pow_succ]
      linear_combination h - (j:ℂ) * ez

/-- Holomorphic extension and exact value of the scaled logarithmic jets. -/
theorem regular_jet (hf : AnalyticAt ℂ f p) (hfin : analyticOrderAt f p ≠ ⊤) (j : ℕ) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u p ∧
      u p = ((analyticOrderNatAt f p).descFactorial j : ℂ) ∧
      (∀ᶠ z in 𝓝[≠] p, f z ≠ 0 ∧ (z-p)^j * iteratedDeriv j f z / f z = u z) := by
  obtain ⟨g, hg, hg0, he⟩ := hf.analyticOrderAt_ne_top.mp hfin
  simp only [smul_eq_mul] at he
  obtain ⟨v, hv, hv0, hvf⟩ := euler_jet hf hg he j
  refine ⟨fun z => v z / g z, hv.div hg hg0, ?_, ?_⟩
  · dsimp only
    rw [hv0, mul_div_cancel_right₀ _ hg0]
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds, hvf.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z ez vz gz hz
    have hzp := pow_ne_zero (analyticOrderNatAt f p) (sub_ne_zero.mpr (show z ≠ p from hz))
    rw [vz, ez, mul_div_mul_left _ _ hzp]
    exact ⟨mul_ne_zero hzp gz, rfl⟩

theorem jet_tendsto (hf : AnalyticAt ℂ f p) (hfin : analyticOrderAt f p ≠ ⊤) (j : ℕ) :
    Tendsto (fun z => (z-p)^j * iteratedDeriv j f z / f z) (𝓝[≠] p)
      (𝓝 ((analyticOrderNatAt f p).descFactorial j : ℂ)) := by
  obtain ⟨u, hu, hu0, he⟩ := regular_jet hf hfin j
  rw [← hu0]
  exact (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (he.mono fun _ h => h.2.symm)

/-- A root estimate for a polynomial specified by descending coefficients. -/
theorem norm_root {b : ℕ → ℂ} {W : ℂ} (hb : b 0 = 1)
    (h : ∑ j ∈ range (q+1), b j * W^(q-j) = 0) :
    ‖W‖ ≤ max 1 (∑ j ∈ range q, ‖b (j+1)‖) := by
  rcases le_or_gt ‖W‖ 1 with hW | hW
  · exact hW.trans (le_max_left _ _)
  refine (le_max_right _ _).trans' ?_
  cases q with
  | zero => simp [hb] at h
  | succ q =>
    rw [sum_range_succ'] at h
    simp only [Nat.add_sub_add_right, hb, Nat.sub_zero, one_mul] at h
    have he := eq_neg_of_add_eq_zero_right h
    apply (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans hW) q)).mp
    rw [← pow_succ, ← norm_pow, he, norm_neg, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hW.le (Nat.sub_le _ _)) (norm_nonneg _)

/-- Descending coefficients in the variable `W = -α (z-p) w`. -/
def jetCoeff (q : ℕ) (f : ℂ → ℂ) (p z : ℂ) (j : ℕ) : ℂ :=
  (q.choose j : ℂ) * ((z-p)^j * iteratedDeriv j f z / f z)

def limitCoeff (q m j : ℕ) : ℂ := (q.choose j : ℂ) * (m.descFactorial j : ℂ)

lemma jetCoeff_tendsto (hf : AnalyticAt ℂ f p) (hfin : analyticOrderAt f p ≠ ⊤)
    (q j : ℕ) : Tendsto (fun z => jetCoeff q f p z j) (𝓝[≠] p)
      (𝓝 (limitCoeff q (analyticOrderNatAt f p) j)) :=
  tendsto_const_nhds.mul (jet_tendsto hf hfin j)

lemma magnetic_rescale (α : ℂ) (q : ℕ) (f : ℂ → ℂ) (p z w : ℂ) :
    ∑ j ∈ range (q+1), jetCoeff q f p z j * (-α * ((z-p)*w))^(q-j) =
      (z-p)^q * (magnetic α q f z).eval w / f z := by
  rw [magnetic_eval, symbol, eval_finsetSum, mul_sum, Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hpow : (z-p)^q = (z-p)^j * (z-p)^(q-j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [eval_mul, eval_C, eval_pow, eval_X, hpow, jetCoeff, neg_eq_neg_one_mul α]
  simp only [mul_pow, div_eq_mul_inv]
  ring

/-- A finite-order analytic germ suffices to bound every rescaled root at once. -/
theorem local_root_bound (hα : α ≠ 0) (hf : AnalyticAt ℂ f p)
    (hfin : analyticOrderAt f p ≠ ⊤) (q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝[≠] p,
      ∀ w : ℂ, (magnetic α q f z).eval w = 0 → ‖(z-p)*w‖ ≤ B := by
  let R := ∑ j ∈ range q, ‖limitCoeff q (analyticOrderNatAt f p) (j+1)‖
  have hR : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
  have hA : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have ht : Tendsto (fun z => ∑ j ∈ range q, ‖jetCoeff q f p z (j+1)‖)
      (𝓝[≠] p) (𝓝 R) :=
    tendsto_finsetSum _ fun j _ => (jetCoeff_tendsto hf hfin q (j+1)).norm
  obtain ⟨_, _, _, he⟩ := regular_jet hf hfin 0
  refine ⟨(R+1) / ‖α‖, by positivity, ?_⟩
  filter_upwards [he, ht.eventually (gt_mem_nhds (lt_add_one R))] with z hz hsum
  intro w hw
  have h0 : jetCoeff q f p z 0 = 1 := by simp [jetCoeff, hz.1]
  have h := magnetic_rescale α q f p z w
  rw [hw, mul_zero, zero_div] at h
  have hb := norm_root h0 h
  rw [norm_mul, norm_neg] at hb
  rw [le_div_iff₀ hA, mul_comm]
  exact hb.trans (max_le (le_add_of_nonneg_left hR) (le_of_lt hsum))

/-- A nonzero entire function has at worst a simple pole in each branch of
the frozen root correspondence, in the sense of this uniform norm estimate. -/
theorem magnetic_root_bound (hα : α ≠ 0) (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (q : ℕ) (p : ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝[≠] p,
      ∀ w : ℂ, (magnetic α q f z).eval w = 0 → ‖(z-p)*w‖ ≤ B := by
  have hfin : analyticOrderAt f p ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero p hf.analyticAt).mp hne
  exact local_root_bound hα (hf.analyticAt p) hfin q

/-! Vieta bounds retain multiplicities even for colliding roots. -/

private lemma multiset_prod_bound {B : ℝ} (hB : 0 ≤ B) (s : Multiset ℂ)
    (h : ∀ x ∈ s, ‖x‖ ≤ B) : ‖s.prod‖ ≤ B^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h x (Multiset.mem_cons_self _ _))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (norm_nonneg _) hB

private lemma sum_prod_bound (s : Multiset (Multiset ℂ)) (B : ℝ)
    (h : ∀ t ∈ s, ‖t.prod‖ ≤ B) : ‖(s.map Multiset.prod).sum‖ ≤ s.card * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ,
      show ((s.card : ℝ)+1) * B = B + s.card * B by ring]
    exact (norm_add_le _ _).trans (add_le_add (h t (Multiset.mem_cons_self _ _))
      (ih fun u hu => h u (Multiset.mem_cons_of_mem hu)))

lemma esymm_bound {B : ℝ} (hB : 0 ≤ B) (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ ≤ B)
    (j : ℕ) : ‖s.esymm j‖ ≤ s.card.choose j * B^j := by
  rw [Multiset.esymm, ← Multiset.card_powersetCard]
  apply sum_prod_bound
  intro t ht
  obtain ⟨hts, htj⟩ := Multiset.mem_powersetCard.mp ht
  rw [← htj]
  exact multiset_prod_bound hB t fun x hx => h x (Multiset.mem_of_le hts hx)

/-- The sharp coefficient bound in a closed disk, after dividing by the
leading coefficient. A repeated boundary root attains equality. -/
theorem coeff_bound {P : ℂ[X]} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ B) (i : ℕ) (hi : i ≤ P.natDegree) :
    ‖P.coeff i / P.leadingCoeff‖ ≤ P.natDegree.choose i * B^(P.natDegree-i) := by
  by_cases hp : P = 0
  · rw [hp, coeff_zero, zero_div, norm_zero]
    positivity
  have hs := IsAlgClosed.splits P
  rw [coeff_eq_esymm_roots_of_splits hs hi, mul_assoc,
    mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hp), norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  have he := esymm_bound hB P.roots (fun x hx => h x ((mem_roots hp).mp hx)) (P.natDegree-i)
  rwa [← hs.natDegree_eq_card_roots, Nat.choose_symm hi] at he

theorem scaled_coeff_bound {P : ℂ[X]} {t : ℂ} (ht : t ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : ℂ, P.eval w = 0 → ‖t*w‖ ≤ B) (i : ℕ) (hi : i ≤ P.natDegree) :
    ‖t^(P.natDegree-i) * P.coeff i / P.leadingCoeff‖ ≤
      P.natDegree.choose i * B^(P.natDegree-i) := by
  have hr : ∀ w : ℂ, (P.scaleRoots t).eval w = 0 → ‖w‖ ≤ B := by
    intro w hw
    have e := mul_div_cancel₀ w ht
    rw [← e, scaleRoots_eval_mul] at hw
    rw [← e]
    exact h _ ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ ht))
  have he := coeff_bound hB hr i (by simpa using hi)
  rwa [coeff_scaleRoots, leadingCoeff_scaleRoots, natDegree_scaleRoots, mul_comm (P.coeff i)] at he

/-- Pointwise form for a polynomial in two variables. No simplicity or
irreducibility assumption is required on the specialized fibers. -/
lemma fiber_scaled_coeff {K : ℂ[X][X]} {z t : ℂ} (ht : t ≠ 0)
    (hz : K.leadingCoeff.eval z ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : ℂ, (K.map (evalRingHom z)).eval w = 0 → ‖t*w‖ ≤ B)
    (i : ℕ) (hi : i ≤ K.natDegree) :
    ‖t^(K.natDegree-i) * (K.coeff i).eval z / K.leadingCoeff.eval z‖ ≤
      K.natDegree.choose i * B^(K.natDegree-i) := by
  have hd := natDegree_map_of_leadingCoeff_ne_zero (p := K) (evalRingHom z) hz
  have hl := leadingCoeff_map_of_leadingCoeff_ne_zero (p := K) (evalRingHom z) hz
  have he := scaled_coeff_bound ht hB h i (by rwa [hd])
  rw [hd, hl, coeff_map] at he
  exact he

/-- At any finite point, the normalized coefficient of index `i` has a pole
of order at most `natDegree - i`. Root containment suffices on a deleted disk. -/
theorem fiber_coeff_bound {K : ℂ[X][X]} (hα : α ≠ 0) (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (hK : K ≠ 0)
    (hroot : ∀ᶠ z in 𝓝[≠] p, ∀ w : ℂ, (K.map (evalRingHom z)).eval w = 0 →
      (magnetic α q f z).eval w = 0) :
    ∀ i ≤ K.natDegree, ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] p,
      ‖(z-p)^(K.natDegree-i) * (K.coeff i).eval z / K.leadingCoeff.eval z‖ ≤ B := by
  obtain ⟨B, hB, he⟩ := magnetic_root_bound hα hf hne q p
  intro i hi
  refine ⟨K.natDegree.choose i * B^(K.natDegree-i), ?_⟩
  have hl := (eventually_eval_ne_zero_codiscrete (leadingCoeff_ne_zero.mpr hK)).filter_mono
    (nhdsNE_le_codiscrete p)
  filter_upwards [hl, hroot, he, self_mem_nhdsWithin] with z hz hr hb hn
  exact fiber_scaled_coeff (K := K) (sub_ne_zero.mpr (show z ≠ p from hn)) hz hB.le
    (fun w hw => hb w (hr w hw)) i hi

/-- One constant bounds every coefficient of every scaled monic divisor,
with no regularity assumption on the choice of divisor. -/
theorem magnetic_monic_coeff_bound (hα : α ≠ 0) (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (q : ℕ) (p : ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝[≠] p, ∀ P : ℂ[X], P.Monic →
      P ∣ magnetic α q f z → ∀ i ≤ P.natDegree,
        ‖(P.scaleRoots (z-p)).coeff i‖ ≤ P.natDegree.choose i * B^(P.natDegree-i) := by
  obtain ⟨B, hB, he⟩ := magnetic_root_bound hα hf hne q p
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hb hz
  intro P hP hd i hi
  have hr : ∀ w : ℂ, P.eval w = 0 → ‖(z-p)*w‖ ≤ B :=
    fun w hw => hb w ((IsRoot.def.mpr hw).dvd hd)
  have hc := scaled_coeff_bound (sub_ne_zero.mpr (show z ≠ p from hz)) hB.le hr i hi
  rw [hP.leadingCoeff, div_one, mul_comm] at hc
  rwa [coeff_scaleRoots]

/-- The indicial polynomial depends only on the derivative index and the
order of vanishing at the center. -/
def indicial (q m : ℕ) : ℂ[X] :=
  ∑ j ∈ range (q+1), C (limitCoeff q m j) * X^(q-j)

lemma indicial_ne_zero (q m : ℕ) : indicial q m ≠ 0 := by
  have h : (indicial q m).coeff q = 1 := by
    rw [indicial, finsetSum_coeff, sum_eq_single 0]
    · simp [limitCoeff]
    · intro j hj hj0
      rw [coeff_C_mul, coeff_X_pow]
      have hne : q-j ≠ q := by have := mem_range.mp hj; omega
      simp [Ne.symm hne]
    · simp
  exact fun h0 => by simp [h0] at h

/-- All finite cluster values satisfy the same equation, even for arbitrary
selections of roots along a filter. -/
theorem magnetic_cluster (hf : AnalyticAt ℂ f p) (hfin : analyticOrderAt f p ≠ ⊤)
    {ι : Type*} {l : Filter ι} [l.NeBot] {z w : ι → ℂ} {W : ℂ}
    (hz : Tendsto z l (𝓝[≠] p)) (hw : Tendsto (fun i => (z i-p)*w i) l (𝓝 W))
    (he : ∀ᶠ i in l, (magnetic α q f (z i)).eval (w i) = 0) :
    (indicial q (analyticOrderNatAt f p)).eval (-α * W) = 0 := by
  have ht : Tendsto
      (fun i => ∑ j ∈ range (q+1), jetCoeff q f p (z i) j * (-α * ((z i-p)*w i))^(q-j))
      l (𝓝 ((indicial q (analyticOrderNatAt f p)).eval (-α * W))) := by
    simp only [indicial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact tendsto_finsetSum _ fun j _ => ((jetCoeff_tendsto hf hfin q j).comp hz).mul
      ((tendsto_const_nhds.mul hw).pow _)
  apply tendsto_nhds_unique_of_eventuallyEq ht (tendsto_const_nhds (x := (0 : ℂ)))
  filter_upwards [he] with i hi
  rw [magnetic_rescale, hi, mul_zero, zero_div]

end LDRegular
end
