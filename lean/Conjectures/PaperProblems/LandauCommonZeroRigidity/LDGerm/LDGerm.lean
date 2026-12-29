import Mathlib

/-!
# The initial form of a Landau diagonal zero

After w = z u, index the summands by their exponent j of u. An occupied term
of order s in z then uses the derivative of order (s-j)+(q-j) of F at zero.
If 0 < j < s, the same derivative occurs at (s-2,j-1). Hence a first occupied
order has at most two contributing columns. This argument includes arbitrary
gaps, leading-coefficient zeros and the possible absence of every high jet.
-/

noncomputable section
namespace LandauGerm

open Finset Filter Topology
open scoped ComplexConjugate

variable {q s : ℕ} {α : ℂ} {F : ℂ → ℂ} {S : Set ℂ}

def A (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  ∑ i ∈ range (q + 1), (-α * w)^(q-i) * (q.choose i : ℂ) * iteratedDeriv i F z

def family (q : ℕ) (c : ℕ → ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  ∑ j ∈ range (q + 1), c j v.1 * v.2^j

theorem family_analytic {c : ℕ → ℂ → ℂ} (hc : ∀ j ≤ q, AnalyticAt ℂ (c j) 0) (u : ℂ) :
    AnalyticAt ℂ (family q c) (0,u) := by
  refine Finset.analyticAt_fun_sum (f := fun j (v : ℂ × ℂ) => c j v.1 * v.2^j)
    (range (q + 1)) ?_
  intro j hj
  have h₁ := (hc j (Nat.le_of_lt_succ (mem_range.mp hj))).comp
    (f := Prod.fst) (x := ((0 : ℂ),u)) analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun v : ℂ × ℂ => v.2) (0,u) := analyticAt_snd
  exact h₁.mul (h₂.pow j)

private theorem reindex (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (z u : ℂ) :
    A q α F z (z*u) =
      ∑ j ∈ range (q + 1), (-α)^j * (q.choose j : ℂ) *
        (z^j * iteratedDeriv (q-j) F z) * u^j := by
  unfold A
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self h, Nat.choose_symm h, mul_pow, mul_pow]
  ring

/-- Divide an analytic germ by a power, retaining the exact value at the origin. -/
theorem divide_jet {f : ℂ → ℂ} {k : ℕ} (hf : AnalyticAt ℂ f 0)
    (hzero : ∀ i < k, iteratedDeriv i f 0 = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (∀ᶠ z in 𝓝 0, f z = z^k * g z) ∧
      g 0 = iteratedDeriv k f 0 / k.factorial := by
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt hf).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr hzero)
  have he' : f =ᶠ[𝓝 0] (fun z => z^k * g z) := by
    filter_upwards [he] with z hz using by simpa using hz
  refine ⟨g, hg, he', ?_⟩
  have hgd : ContDiffAt ℂ k g 0 := hg.contDiffAt
  rw [he'.iteratedDeriv_eq k, iteratedDeriv_fun_mul (by fun_prop) hgd,
    sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self _))]
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_fun_pow_zero,
      Nat.sub_self, iteratedDeriv_zero]
    exact (mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero k : (k.factorial : ℂ) ≠ 0)).symm
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right hi, Nat.cast_zero, mul_zero, zero_mul]

/-- A nonzero Taylor coefficient in a column after substitution. -/
def occupied (q : ℕ) (F : ℂ → ℂ) (s : ℕ) : Prop :=
  ∃ j, j ≤ q ∧ j ≤ s ∧ iteratedDeriv ((s-j)+(q-j)) F 0 ≠ 0

private theorem first_order (q : ℕ) (hf : Differentiable ℂ F) (hne : F ≠ 0) :
    ∃ s, occupied q F s ∧ ∀ t < s, ¬ occupied q F t := by
  classical
  have hfin : analyticOrderAt F 0 ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hf.analyticAt).mp hne
  have hjet := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf.analyticAt 0)).mp
    (Nat.cast_analyticOrderNatAt hfin).symm).2
  have hex : ∃ s, occupied q F s :=
    ⟨analyticOrderNatAt F 0 + q, q, le_rfl, by omega, by simpa using hjet⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ ht => Nat.find_min hex ht⟩

private theorem outer_columns (hmin : ∀ t < s, ¬ occupied q F t) {j : ℕ}
    (hj : j ≤ q) (hjs : j ≤ s) (hne : iteratedDeriv ((s-j)+(q-j)) F 0 ≠ 0) :
    j = 0 ∨ j = s := by
  by_contra! h
  apply hmin (s-2) (by omega)
  refine ⟨j-1, by omega, by omega, ?_⟩
  rwa [show (s-2-(j-1))+(q-(j-1)) = (s-j)+(q-j) by omega]

theorem jet_gap (hmin : ∀ t < s, ¬ occupied q F t) (k : ℕ) (hl : q < k+s)
    (hu : k < q+s) : iteratedDeriv k F 0 = 0 := by
  by_contra h
  rcases le_total k q with hk | hk
  · apply hmin (q-k) (by omega)
    exact ⟨q-k, by omega, le_rfl, by simpa [Nat.sub_sub_self hk] using h⟩
  · apply hmin (k-q) (by omega)
    exact ⟨0, Nat.zero_le _, Nat.zero_le _, by simpa [Nat.sub_add_cancel hk] using h⟩

private theorem divide_column (hf : AnalyticAt ℂ F 0) (hmin : ∀ t < s, ¬ occupied q F t)
    (j : ℕ) (hj : j ≤ q) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      (∀ᶠ z in 𝓝 0, z^j * iteratedDeriv (q-j) F z = z^s * b z) ∧
      b 0 = if j ≤ s then iteratedDeriv ((s-j)+(q-j)) F 0 / (s-j).factorial else 0 := by
  have hd : AnalyticAt ℂ (iteratedDeriv (q-j) F) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact hf.iterated_deriv _
  have he (i : ℕ) : iteratedDeriv i (iteratedDeriv (q-j) F) = iteratedDeriv (i+(q-j)) F := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Function.iterate_add_apply]
  have hz : ∀ i < s-j, iteratedDeriv i (iteratedDeriv (q-j) F) 0 = 0 := by
    intro i hi
    rw [he]
    exact jet_gap hmin _ (by omega) (by omega)
  obtain ⟨g,hg,hfact,hval⟩ := divide_jet hd hz
  refine ⟨fun z => z^(j-s) * g z, (analyticAt_id.pow _).mul hg, ?_, ?_⟩
  · filter_upwards [hfact] with z h
    rw [h, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add,
      show j + (s-j) = s + (j-s) by omega]
  · dsimp only
    rw [hval, he]
    split_ifs with h
    · simp [Nat.sub_eq_zero_of_le h]
    · simp [zero_pow (show j-s ≠ 0 by omega)]

def lead (q s j : ℕ) (α : ℂ) (F : ℂ → ℂ) : ℂ :=
  (-α)^j * (q.choose j : ℂ) * (iteratedDeriv ((s-j)+(q-j)) F 0 / (s-j).factorial)

/-- One neighborhood in z works simultaneously for every value of u. -/
theorem factor_family (α : ℂ) (hf : AnalyticAt ℂ F 0)
    (hmin : ∀ t < s, ¬ occupied q F t) :
    ∃ c : ℕ → ℂ → ℂ, (∀ j ≤ q, AnalyticAt ℂ (c j) 0) ∧
      (∀ j ≤ q, c j 0 = if j ≤ s then lead q s j α F else 0) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ u : ℂ, A q α F z (z*u) = z^s * family q c (z,u) := by
  choose! b hb hfct hval using divide_column hf hmin
  let c := fun j (z : ℂ) => (-α)^j * (q.choose j : ℂ) * b j z
  refine ⟨c, fun j hj => analyticAt_const.mul (hb j hj), ?_, ?_⟩
  · intro j hj
    unfold c
    rw [hval j hj]
    split_ifs <;> simp [lead]
  · have hall : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j ∈ range (q+1),
        z^j * iteratedDeriv (q-j) F z = z^s * b j z :=
      (eventually_all_finset _).mpr fun j hj => hfct j (Nat.le_of_lt_succ (mem_range.mp hj))
    filter_upwards [hall] with z hz
    intro u
    rw [reindex, family, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [hz j hj]
    dsimp [c]
    ring

section PolynomialFamily

open Polynomial

/-- Polynomial-valued presentation of the finite expansion, for use with root lemmas. -/
def poly (q : ℕ) (c : ℕ → ℂ → ℂ) (z : ℂ) : ℂ[X] :=
  ∑ j ∈ range (q+1), monomial j (c j z)

theorem poly_eval (q : ℕ) (c : ℕ → ℂ → ℂ) (z u : ℂ) :
    (poly q c z).eval u = family q c (z,u) := by
  simp only [poly, eval_finsetSum, eval_monomial, family]

theorem poly_degree (q : ℕ) (c : ℕ → ℂ → ℂ) (z : ℂ) : (poly q c z).natDegree ≤ q := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hj))

theorem poly_coeff {c : ℕ → ℂ → ℂ} (hc : ∀ j ≤ q, AnalyticAt ℂ (c j) 0) (i : ℕ) :
    AnalyticAt ℂ (fun z => (poly q c z).coeff i) 0 := by
  have he : (fun z => (poly q c z).coeff i) = if i ≤ q then c i else fun _ => 0 := by
    funext z
    simp only [poly, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range,
      Nat.lt_succ_iff, ite_apply]
  rw [he]
  split_ifs with hi
  · exact hc i hi
  · exact analyticAt_const

end PolynomialFamily

def slope (z : ℂ) : ℂ := conj z / z

theorem slope_norm {z : ℂ} (hz : z ≠ 0) : ‖slope z‖ = 1 := by
  simp [slope, hz]

theorem mul_slope {z : ℂ} (hz : z ≠ 0) : z * slope z = conj z :=
  mul_div_cancel₀ _ hz

/-- Every point of the sequence is an actual punctured diagonal witness in S. -/
structure Witnesses (S : Set ℂ) (G : ℂ × ℂ → ℂ) where
  u : ℂ
  norm : ‖u‖ = 1
  root : G (0,u) = 0
  z : ℕ → ℂ
  mem : ∀ n, z n ∈ S
  ne : ∀ n, z n ≠ 0
  tends : Tendsto (fun n => (z n, slope (z n))) atTop (𝓝 (0,u))
  zeros : ∀ n, G (z n, slope (z n)) = 0

theorem Witnesses.u_ne {G : ℂ × ℂ → ℂ} (w : Witnesses S G) : w.u ≠ 0 := by
  intro he
  have h := w.norm
  simp [he] at h

theorem Witnesses.tends_punctured {G : ℂ × ℂ → ℂ} (w : Witnesses S G) :
    Tendsto w.z atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨w.tends.fst_nhds, Eventually.of_forall w.ne⟩

private theorem get_witnesses {G : ℂ × ℂ → ℂ}
    (hacc : AccPt 0 (𝓟 S)) (hzero : ∀ z ∈ S, A q α F z (conj z) = 0)
    (hG : ∀ u, ContinuousAt G (0,u))
    (hfac : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ u : ℂ, A q α F z (z*u) = z^s * G (z,u)) :
    Nonempty (Witnesses S G) := by
  let U := {z : ℂ | ∀ u : ℂ, A q α F z (z*u) = z^s * G (z,u)}
  have hU : U ∈ 𝓝[S \ {0}] (0 : ℂ) := mem_nhdsWithin_of_mem_nhds hfac
  have hcl : (0 : ℂ) ∈ closure ((S \ {0}) ∩ U) := by
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem' hU]
    exact accPt_principal_iff_nhdsWithin.mp hacc
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp hcl
  have hx0 (n : ℕ) : x n ≠ 0 := (hx n).1.2
  have hdir (n : ℕ) : slope (x n) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, slope_norm (hx0 n)]
  obtain ⟨u,hu,φ,hφ,htφ⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hdir
  have hp : Tendsto (fun n => (x (φ n), slope (x (φ n)))) atTop (𝓝 (0,u)) :=
    (ht.comp hφ.tendsto_atTop).prodMk_nhds htφ
  have hz (n : ℕ) : G (x n, slope (x n)) = 0 := by
    have h := (hx n).2 (slope (x n))
    rw [mul_slope (hx0 n), hzero _ (hx n).1.1] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (hx0 n))
  have hroot : G (0,u) = 0 := by
    exact tendsto_nhds_unique ((hG u).tendsto.comp hp)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz (φ n)).symm))
  exact ⟨⟨u, by simpa [Metric.mem_sphere] using hu, hroot, x ∘ φ,
    fun n => (hx (φ n)).1.1, fun n => hx0 (φ n), hp, fun n => hz (φ n)⟩⟩

private theorem lead_ne_iff (hα : α ≠ 0) {j : ℕ} (hj : j ≤ q) :
    lead q s j α F ≠ 0 ↔ iteratedDeriv ((s-j)+(q-j)) F 0 ≠ 0 := by
  have hb : (q.choose j : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hf : ((s-j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp [lead, hα, hb, hf]

private theorem two_columns (hα : α ≠ 0) (ho : occupied q F s)
    (hmin : ∀ t < s, ¬ occupied q F t) {c : ℕ → ℂ → ℂ}
    (hc : ∀ j ≤ q, c j 0 = if j ≤ s then lead q s j α F else 0)
    (w : Witnesses S (family q c)) :
    0 < s ∧ s ≤ q ∧ c s 0 ≠ 0 ∧ c 0 0 ≠ 0 ∧
      ∀ u : ℂ, family q c (0,u) = c s 0 * u^s + c 0 0 := by
  have hnon : ∃ j ∈ range (q+1), c j 0 ≠ 0 := by
    obtain ⟨j,hj,hjs,hne⟩ := ho
    refine ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    rw [hc j hj, ite_eq_left hjs]
    exact (lead_ne_iff hα hj).mpr hne
  have hout (j : ℕ) (hj : j ∈ range (q+1)) (hne : c j 0 ≠ 0) : j = 0 ∨ j = s := by
    have hjq := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [hc j hjq] at hne
    split_ifs at hne with hjs
    · exact outer_columns hmin hjq hjs ((lead_ne_iff hα hjq).mp hne)
    · contradiction
  have hpos : ∃ j ∈ range (q+1), j ≠ 0 ∧ c j 0 ≠ 0 := by
    by_contra! h
    obtain ⟨j,hj,hne⟩ := hnon
    have hj0 : j = 0 := by by_contra h0; exact hne (h j hj h0)
    subst j
    have hr := w.root
    rw [family, sum_eq_single_of_mem 0 hj] at hr
    · exact hne (by simpa using hr)
    · intro k hk hk0
      simp [h k hk hk0]
  obtain ⟨j,hj,hj0,hne⟩ := hpos
  have he := (hout j hj hne).resolve_left hj0
  subst j
  have h0 : 0 ∈ range (q+1) := mem_range.mpr (by omega)
  have hform (u : ℂ) : family q c (0,u) = c s 0 * u^s + c 0 0 := by
    rw [family, ← add_sum_erase _ _ h0,
      sum_eq_single_of_mem s (mem_erase.mpr ⟨hj0,hj⟩)]
    · simp [add_comm]
    · intro k hk hks
      obtain ⟨hk0,hkq⟩ := mem_erase.mp hk
      have hz : c k 0 = 0 := by
        by_contra h
        exact hks ((hout k hkq h).resolve_left hk0)
      simp [hz]
  refine ⟨Nat.pos_of_ne_zero hj0, Nat.le_of_lt_succ (mem_range.mp hj), hne, ?_, hform⟩
  intro hz
  have hr := w.root
  rw [hform, hz, add_zero] at hr
  exact mul_ne_zero hne (pow_ne_zero _ w.u_ne) hr

/-- The rescaled family, its two boundary jets and a converging sequence of zeros. -/
structure Expansion (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (S : Set ℂ) where
  s : ℕ
  pos : 0 < s
  le : s ≤ q
  c : ℕ → ℂ → ℂ
  analytic : ∀ j ≤ q, AnalyticAt ℂ (c j) 0
  factor : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ u : ℂ, A q α F z (z*u) = z^s * family q c (z,u)
  lower : c s 0 = (-α)^s * (q.choose s : ℂ) * iteratedDeriv (q-s) F 0
  upper : c 0 0 = iteratedDeriv (q+s) F 0 / s.factorial
  lower_ne : c s 0 ≠ 0
  upper_ne : c 0 0 ≠ 0
  gap : ∀ k : ℕ, q < k+s → k < q+s → iteratedDeriv k F 0 = 0
  fiber : ∀ u : ℂ, family q c (0,u) = c s 0 * u^s + c 0 0
  w : Witnesses S (family q c)

namespace Expansion

variable (e : Expansion q α F S)

theorem boundary_jets : iteratedDeriv (q-e.s) F 0 ≠ 0 ∧ iteratedDeriv (q+e.s) F 0 ≠ 0 := by
  constructor
  · intro h
    exact e.lower_ne (by rw [e.lower, h, mul_zero])
  · intro h
    exact e.upper_ne (by rw [e.upper, h, zero_div])

theorem joint (u : ℂ) : AnalyticAt ℂ (family q e.c) (0,u) := family_analytic e.analytic u

/-- The two occupied boundary coefficients have equal norm. -/
theorem balanced : ‖e.c e.s 0‖ = ‖e.c 0 0‖ := by
  have h := e.w.root
  rw [e.fiber, add_eq_zero_iff_eq_neg] at h
  simpa [norm_mul, norm_pow, e.w.norm] using congrArg norm h

/-- Every other limiting direction differs from the chosen one by an s-th root of unity. -/
theorem directions (u : ℂ) :
    family q e.c (0,u) = 0 ↔ u^e.s = e.w.u^e.s := by
  have h := e.w.root
  rw [e.fiber] at h ⊢
  constructor
  · exact fun he => mul_left_cancel₀ e.lower_ne (add_right_cancel (he.trans h.symm))
  · intro he
    rw [he,h]

def du : ℂ := e.c e.s 0 * ((e.s : ℂ) * e.w.u^(e.s-1))

/-- This supplies the scalar derivative input of the complex implicit function theorem. -/
theorem simple :
    HasDerivAt (fun u => family q e.c (0,u)) e.du e.w.u ∧ e.du ≠ 0 := by
  constructor
  · rw [funext e.fiber]
    simpa [du] using
      (((hasDerivAt_id' e.w.u).fun_pow e.s).const_mul (e.c e.s 0)).add_const (e.c 0 0)
  · exact mul_ne_zero e.lower_ne (mul_ne_zero (by exact_mod_cast e.pos.ne')
      (pow_ne_zero _ e.w.u_ne))

end Expansion

/-- No assumption on the Taylor order or on q is required. In particular q = 0
is ruled out by the conclusion 0 < s ≤ q. -/
theorem at_zero (hα : α ≠ 0) (hf : Differentiable ℂ F) (hne : F ≠ 0)
    (hacc : AccPt 0 (𝓟 S)) (hzero : ∀ z ∈ S, A q α F z (conj z) = 0) :
    Nonempty (Expansion q α F S) := by
  obtain ⟨s,ho,hmin⟩ := first_order q hf hne
  obtain ⟨c,ha,hc,hfac⟩ := factor_family α (hf.analyticAt 0) hmin
  obtain ⟨w⟩ := get_witnesses hacc hzero (fun u => (family_analytic ha u).continuousAt) hfac
  obtain ⟨hs,hsq,hcs,hc0,hform⟩ := two_columns hα ho hmin hc w
  refine ⟨⟨s,hs,hsq,c,ha,hfac,?_,?_,hcs,hc0,jet_gap hmin,hform,w⟩⟩
  · simp [hc s hsq, lead]
  · simp [hc 0 (Nat.zero_le _), lead, Nat.add_comm s q]

section Translation

/-- Magnetic translation sending the original point p to the origin. -/
def translate (α p : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  F (z+p) * Complex.exp (-α * conj p * z - α * (‖p‖ : ℂ)^2 / 2)

theorem translate_entire (hf : Differentiable ℂ F) (α p : ℂ) :
    Differentiable ℂ (translate α p F) := by unfold translate; fun_prop

theorem translate_ne (hne : F ≠ 0) (α p : ℂ) : translate α p F ≠ 0 := by
  intro h
  apply hne
  funext z
  have hz := congrFun h (z-p)
  simpa [translate, Complex.exp_ne_zero] using hz

private theorem gauge (hf : Differentiable ℂ F) (q : ℕ) (α z w : ℂ) :
    iteratedDeriv q (fun y => F y * Complex.exp (-α*w*y)) z =
      A q α F z w * Complex.exp (-α*w*z) := by
  rw [iteratedDeriv_fun_mul hf.contDiff.contDiffAt (by fun_prop), A, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_cexp_const_mul]
  ring

/-- Covariance for independent complex variables, including the nonzero scalar. -/
theorem A_translate (hf : Differentiable ℂ F) (q : ℕ) (α p z w : ℂ) :
    A q α (translate α p F) z w = Complex.exp (-α * conj p * z - α * (‖p‖ : ℂ)^2 / 2) *
      A q α F (z+p) (w+conj p) := by
  let b := -α * (w+conj p)
  let k := -α * (‖p‖ : ℂ)^2 / 2 - b*p
  have hscale (x : ℂ) : Complex.exp k * Complex.exp (b*(x+p)) =
      Complex.exp (-α * conj p * x - α * (‖p‖ : ℂ)^2 / 2) * Complex.exp (-α*w*x) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [k, b]
    ring
  let f := fun y => F y * Complex.exp (b*y)
  have he : (fun x => translate α p F x * Complex.exp (-α*w*x)) =
      (fun x => Complex.exp k * f (x+p)) := by
    funext x
    unfold translate f
    rw [mul_left_comm (Complex.exp k), mul_assoc, hscale]
  apply mul_right_cancel₀ (Complex.exp_ne_zero (-α*w*z))
  rw [← gauge (translate_entire hf α p), he, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_add_const]
  have hg : iteratedDeriv q f (z+p) = A q α F (z+p) (w+conj p) * Complex.exp (b*(z+p)) :=
    gauge hf q α (z+p) (w+conj p)
  dsimp only
  rw [hg, mul_left_comm (Complex.exp k), hscale]
  ring

theorem translate_acc {p : ℂ} (hacc : AccPt p (𝓟 S)) :
    AccPt (0 : ℂ) (𝓟 ((fun z => z+p) ⁻¹' S)) := by
  rw [accPt_principal_iff_nhdsWithin, ← mem_closure_iff_nhdsWithin_neBot,
      mem_closure_iff_seq_limit] at hacc ⊢
  obtain ⟨x,hx,ht⟩ := hacc
  refine ⟨fun n => x n - p, fun n => ?_, by simpa using ht.sub_const p⟩
  exact ⟨by simpa using (hx n).1, sub_ne_zero.mpr (hx n).2⟩

theorem at_point {p : ℂ} (hα : α ≠ 0) (hf : Differentiable ℂ F) (hne : F ≠ 0)
    (hacc : AccPt p (𝓟 S)) (hzero : ∀ z ∈ S, A q α F z (conj z) = 0) :
    Nonempty (Expansion q α (translate α p F) ((fun z => z+p) ⁻¹' S)) := by
  refine at_zero hα (translate_entire hf _ _) (translate_ne hne _ _) (translate_acc hacc) ?_
  intro z hz
  rw [A_translate hf, ← map_add, hzero (z+p) hz, mul_zero]

end Translation

section Branch

open scoped ContDiff

/-- Specialize the analytic implicit function theorem to this expansion.
The local uniqueness part puts the original diagonal witnesses on the graph. -/
theorem Expansion.branch (e : Expansion q α F S) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = e.w.u ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), A q α F z (z * g z) = 0) ∧
      ∀ᶠ n in atTop, e.w.z n * g (e.w.z n) = conj (e.w.z n) := by
  have ha := e.joint e.w.u
  have hinv : (fderiv ℂ (family q e.c) (0,e.w.u) ∘L
      ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 e.du e.simple.2), ?_⟩
    exact (e.simple.1.hasFDerivAt_equiv e.simple.2).unique
      (ha.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right 0 e.w.u))
  have hc : ContDiffAt ℂ ω (family q e.c) (0,e.w.u) := ha.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.implicitFunction hn hinv
  refine ⟨g, (hc.contDiffAt_implicitFunction hn hinv).analyticAt,
    hc.implicitFunction_apply_self hn hinv, ?_, ?_⟩
  · filter_upwards [e.factor, hc.eventually_apply_implicitFunction hn hinv] with z hz hg
    rw [hz, show family q e.c (z,g z) = 0 from hg.trans e.w.root, mul_zero]
  · filter_upwards [e.w.tends.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hinv)]
      with n h
    have he : g (e.w.z n) = slope (e.w.z n) := h.mp ((e.w.zeros n).trans e.w.root.symm)
    rw [he, mul_slope (e.w.ne n)]

def B (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  conj (A q α F (conj w) (conj z))

private theorem mirror_analytic {p : ℂ} {g : ℂ → ℂ} (h : AnalyticAt ℂ g (conj p)) :
    AnalyticAt ℂ (fun z => conj (g (conj z))) p := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(Complex.continuous_conj.continuousAt (x := p)).eventually
    h.eventually_analyticAt] with z hz
  simpa [Function.comp_def] using! hz.differentiableAt.conj_conj

theorem A_along {p : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f p)
    (hg : AnalyticAt ℂ g p) (hF : Differentiable ℂ F) (q : ℕ) (α : ℂ) :
    AnalyticAt ℂ (fun z => A q α F (f z) (g z)) p := by
  refine Finset.analyticAt_fun_sum (f := fun i z =>
    (-α * g z)^(q-i) * (q.choose i : ℂ) * iteratedDeriv i F (f z)) (range (q+1)) ?_
  intro i _
  have hd : AnalyticAt ℂ (iteratedDeriv i F) (f p) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hF.analyticAt _).iterated_deriv _
  exact (((analyticAt_const.mul hg).pow _).mul analyticAt_const).mul (hd.comp hf)

theorem B_along {p : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g p)
    (hF : Differentiable ℂ F) (q : ℕ) (α : ℂ) :
    AnalyticAt ℂ (fun z => B q α F z (g z)) p := by
  have hm : AnalyticAt ℂ (fun z => conj (g (conj z))) (conj p) :=
    mirror_analytic (by simpa using hg)
  simpa [B] using mirror_analytic (p := p) (A_along hm analyticAt_id hF q α)

/-- A local common graph in the original coordinates. The witness condition
retains the specified set even when p itself does not belong to that set. -/
structure CommonGerm (q : ℕ) (α p : ℂ) (F : ℂ → ℂ) (S : Set ℂ) where
  W : ℂ → ℂ
  analytic : AnalyticAt ℂ W p
  value : W p = conj p
  unit_tangent : ‖deriv W p‖ = 1
  hits : ∃ᶠ z in 𝓝[≠] p, z ∈ S ∧ W z = conj z
  vanishes : ∀ᶠ z in 𝓝 p, A q α F z (W z) = 0 ∧ B q α F z (W z) = 0
  reflection : ∀ᶠ z in 𝓝 p, conj (W (conj (W z))) = z

theorem common_at_point {p : ℂ} (hα : α ≠ 0) (hf : Differentiable ℂ F) (hne : F ≠ 0)
    (hacc : AccPt p (𝓟 S)) (hzero : ∀ z ∈ S, A q α F z (conj z) = 0) :
    Nonempty (CommonGerm q α p F S) := by
  obtain ⟨e⟩ := at_point hα hf hne hacc hzero
  obtain ⟨g,ha,hg,_,hhit⟩ := e.branch
  let W := fun z => (z-p) * g (z-p) + conj p
  have hv : W p = conj p := by simp [W]
  have han : AnalyticAt ℂ W p := by
    have hgp : AnalyticAt ℂ (fun z => g (z-p)) p := by simpa using ha.comp_sub p
    exact ((analyticAt_id.sub analyticAt_const).mul hgp).add analyticAt_const
  have htan : ‖deriv W p‖ = 1 := by
    have hs := (hasDerivAt_id' p).sub_const p
    have hd : HasDerivAt W e.w.u p := by
      simpa [W, Function.comp_def, hg] using
        (hs.mul (ha.differentiableAt.hasDerivAt.comp_of_eq p hs (sub_self p).symm)).add_const (conj p)
    rw [hd.deriv, e.w.norm]
  have hmany : ∃ᶠ z in 𝓝[≠] p, z ∈ S ∧ W z = conj z := by
    have ht : Tendsto (fun n => e.w.z n + p) atTop (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa using e.w.tends.fst_nhds.add_const p
      · simpa using e.w.ne n
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [hhit] with n hn
    exact ⟨e.w.mem n, by simp [W, hn]⟩
  refine ⟨⟨W,han,hv,htan,hmany,?_,?_⟩⟩
  · apply Eventually.and
    · apply (A_along analyticAt_id han hf q α).frequently_zero_iff_eventually_zero.mp
      exact hmany.mono fun z hz => by rw [hz.2]; exact hzero z hz.1
    · apply (B_along han hf q α).frequently_zero_iff_eventually_zero.mp
      exact hmany.mono fun z hz => by simp [B, hz.2, hzero z hz.1]
  · have hm : AnalyticAt ℂ (fun z => conj (W (conj z))) (W p) :=
      mirror_analytic (by simpa [hv] using han)
    apply ((hm.comp han).frequently_eq_iff_eventually_eq analyticAt_id).mp
    exact hmany.mono fun z hz => by simp [hz.2]

/-- The same disk works simultaneously for every entire state vanishing on S.
Even the degree and nonzero magnetic parameter of the original state need
not be shared by the other states. -/
theorem CommonGerm.uniform {p : ℂ} (e : CommonGerm q α p F S) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ e.W (Metric.ball p r) ∧
      ∀ (k : ℕ) (β : ℂ) (H : ℂ → ℂ), Differentiable ℂ H →
        (∀ z ∈ S, A k β H z (conj z) = 0) →
        ∀ z ∈ Metric.ball p r, A k β H z (e.W z) = 0 ∧ B k β H z (e.W z) = 0 := by
  obtain ⟨r,hr,hW⟩ := Metric.mem_nhds_iff.mp e.analytic.eventually_analyticAt
  have ha : AnalyticOnNhd ℂ e.W (Metric.ball p r) := fun _ hz => hW hz
  have hconn := (convex_ball p r).isPreconnected
  have hp := Metric.mem_ball_self hr (x := p)
  refine ⟨r,hr,ha,?_⟩
  intro k β H hH hzero
  have hA : AnalyticOnNhd ℂ (fun z => A k β H z (e.W z)) (Metric.ball p r) :=
    fun _ hz => A_along analyticAt_id (ha _ hz) hH k β
  have hB : AnalyticOnNhd ℂ (fun z => B k β H z (e.W z)) (Metric.ball p r) :=
    fun _ hz => B_along (ha _ hz) hH k β
  have a := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hp
    (e.hits.mono fun z hz => by rw [hz.2]; exact hzero z hz.1)
  have b := hB.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hp
    (e.hits.mono fun z hz => by simp [B, hz.2, hzero z hz.1])
  exact fun _ hz => ⟨a hz, b hz⟩

end Branch

end LandauGerm
