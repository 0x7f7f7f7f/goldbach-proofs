import Mathlib

/-! Weighted blow-up of a plane polynomial at infinity. The top face of
a persistent Landau divisor is a pure power even if several branches coalesce. -/

noncomputable section
namespace LandauScale
open Finset Polynomial Filter Topology

abbrev BiPoly := Polynomial ℂ[X]

variable (P : BiPoly) (N r L : ℕ)

def Within : Prop := ∀ i ∈ P.support, N * (P.coeff i).natDegree + r * i ≤ L

/-- A polynomial family which interpolates between dilations and the initial form
for the weights `(N,r)`. The auxiliary shear `v` will permit centering before dilation. -/
def chart (a b v : ℂ) : ℂ[X] :=
  ∑ i ∈ P.support, C (∑ j ∈ (P.coeff i).support,
    (P.coeff i).coeff j * a^(L - (N*j + r*i)) * b^j) * (X + C v)^i

def face : ℂ[X] := chart P N r L 0 1 0

variable {P N r L}

lemma coeff_chart (P : BiPoly) (N r L : ℕ) (a b v : ℂ) (k : ℕ) :
    (chart P N r L a b v).coeff k =
    ∑ i ∈ P.support, (∑ j ∈ (P.coeff i).support,
      (P.coeff i).coeff j * a^(L - (N*j + r*i)) * b^j) *
        (v^(i-k) * (i.choose k : ℂ)) := by
  simp only [chart, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]

lemma deg_chart (P : BiPoly) (N r L : ℕ) (a b v : ℂ) :
    (chart P N r L a b v).natDegree ≤ P.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_chart]
  exact sum_eq_zero fun i hi => by
    simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_natDegree_of_mem_supp i hi) hk)]

lemma face_coeff (h : Within P N r L) (hN : 0 < N) (i : ℕ) :
    (face P N r L).coeff i =
      if N*(P.coeff i).natDegree+r*i = L then (P.coeff i).leadingCoeff else 0 := by
  simp only [face, chart, map_zero, add_zero, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hi : i ∈ P.support
  · rw [sum_eq_single_of_mem i hi (by intro k _ hk; simp [Ne.symm hk])]
    simp only [ite_true, mul_one, one_pow]
    rw [sum_eq_single_of_mem _ (natDegree_mem_support_of_ne_zero (mem_support_iff.mp hi))]
    · simp only [leadingCoeff]
      split
      · next he => simp [he]
      · next he =>
        rw [zero_pow (by have := h i hi; omega : L - (N * (P.coeff i).natDegree + r * i) ≠ 0),
          mul_zero]
    · intro j hj hne
      have := Nat.mul_lt_mul_of_pos_left
        (lt_of_le_of_ne (le_natDegree_of_mem_supp j hj) hne) hN
      have := h i hi
      rw [zero_pow (by omega : L - (N*j + r*i) ≠ 0), mul_zero]
  · have hzero := notMem_support_iff.mp hi
    rw [sum_eq_zero]
    · simp [hzero]
    · intro k hk
      have hne : k ≠ i := fun e => hi (e ▸ hk)
      simp [Ne.symm hne]

lemma chart_eval (h : Within P N r L) {a : ℂ} (ha : a ≠ 0) (b v w : ℂ) :
    (chart P N r L a b v).eval w =
      a^L * (P.map (evalRingHom (a⁻¹^N * b))).eval (a⁻¹^r * (w+v)) := by
  rw [chart, eval_finsetSum, eval_map, eval₂_eq_sum, Polynomial.sum_def,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_C]
  change _ = a^L * (((P.coeff i).eval (a⁻¹^N * b)) * _)
  rw [eval_eq_sum, Polynomial.sum_def, sum_mul, sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hl : N*j + r*i ≤ L := le_trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left N (le_natDegree_of_mem_supp j hj)) _) (h i hi)
  rw [pow_sub₀ a ha hl, pow_add, mul_inv, pow_mul, pow_mul, mul_pow, mul_pow]
  simp only [inv_pow]
  ring

theorem chart_comp (h : Within P N r L) {a : ℂ} (ha : a ≠ 0) (b v : ℂ) :
    chart P N r L a b v =
      C (a^L) * (P.map (evalRingHom (a⁻¹^N*b))).comp (C (a⁻¹^r)*(X + C v)) := by
  apply Polynomial.funext
  intro w
  rw [chart_eval h ha, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_C]

lemma regular_chart (P : BiPoly) (N r L : ℕ) (k : ℕ) :
    Differentiable ℂ (fun t : ℂ × ℂ × ℂ => (chart P N r L t.1 t.2.1 t.2.2).coeff k) := by
  simp only [coeff_chart]
  fun_prop

theorem top_on_face (h : Within P N r (N*P.leadingCoeff.natDegree+r*P.natDegree))
    (hN : 0 < N) :
    let H := face P N r (N*P.leadingCoeff.natDegree+r*P.natDegree)
    H.natDegree = P.natDegree ∧ H.leadingCoeff = P.leadingCoeff.leadingCoeff := by
  intro H
  have hcoef : H.coeff P.natDegree = P.leadingCoeff.leadingCoeff := by
    unfold H
    rw [face_coeff h hN, coeff_natDegree]
    simp
  have hd : H.natDegree = P.natDegree := by
    refine le_antisymm (deg_chart _ _ _ _ _ _ _) ?_
    by_cases hP : P = 0
    · simp [hP]
    exact le_natDegree_of_ne_zero (by rw [hcoef]; simp [hP])
  exact ⟨hd, by rw [leadingCoeff, hd]; exact hcoef⟩

theorem exists_weights (h : ∃ i, P.leadingCoeff.natDegree < (P.coeff i).natDegree) :
    ∃ N r : ℕ, 0 < N ∧ 0 < r ∧
    Within P N r (N*P.leadingCoeff.natDegree+r*P.natDegree) ∧
    ∃ i < P.natDegree, (face P N r (N*P.leadingCoeff.natDegree+r*P.natDegree)).coeff i ≠ 0 := by
  let d := P.natDegree
  let e := P.leadingCoeff.natDegree
  let N := d.factorial
  let I := P.support.erase d
  let wt (i : ℕ) := N * ((P.coeff i).natDegree - e) / (d-i)
  have hN : 0 < N := Nat.factorial_pos _
  have hi : ∀ i ∈ I, i < d := fun i h' => lt_of_le_of_ne
    (le_natDegree_of_mem_supp _ (mem_of_mem_erase h')) (ne_of_mem_erase h')
  have eq : ∀ i ∈ I, wt i * (d-i) = N * ((P.coeff i).natDegree - e) := by
    intro i h'
    rw [mul_comm]
    exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left
      (Nat.dvd_factorial (by have := hi i h'; omega) (Nat.sub_le _ _)) _)
  obtain ⟨j,hj⟩ := h
  have hjI : j ∈ I := by
    refine mem_erase.mpr ⟨?_, mem_support_iff.mpr ?_⟩
    · rintro rfl
      exact lt_irrefl _ hj
    · intro he
      simp [he] at hj
  obtain ⟨k,hk,hmax⟩ := exists_max_image I wt ⟨j,hjI⟩
  have hr : 0 < wt k := by
    apply lt_of_lt_of_le _ (hmax j hjI)
    have hpos : 0 < wt j * (d-j) := by
      rw [eq _ hjI]
      exact Nat.mul_pos hN (Nat.sub_pos_of_lt hj)
    exact Nat.pos_of_mul_pos_right hpos
  have hw : Within P N (wt k) (N * e + wt k * d) := by
    intro i h'
    by_cases he : i = d
    · subst i; exact le_rfl
    have hI : i ∈ I := mem_erase.mpr ⟨he,h'⟩
    have hl := Nat.mul_le_mul_right (d-i) (hmax _ hI)
    rw [eq i hI, Nat.mul_sub, Nat.mul_sub] at hl
    have := Nat.mul_le_mul_left (wt k) (hi _ hI).le
    omega
  refine ⟨N,wt k,hN,hr,hw,k,hi _ hk,?_⟩
  have hpos : 0 < wt k * (d-k) := Nat.mul_pos hr (Nat.sub_pos_of_lt (hi _ hk))
  have htop : N * (P.coeff k).natDegree + wt k * k = N * e + wt k * d := by
    have hh := eq k hk
    rw [Nat.mul_sub] at hpos
    rw [Nat.mul_sub, Nat.mul_sub] at hh
    omega
  rw [face_coeff hw hN]
  simp only [htop, ↓reduceIte]
  exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp (mem_of_mem_erase hk))

/-- Normalization in the signed coefficient coordinates of ConfluentJet.mono. -/
def low (p : ℂ[X]) (d : ℕ) (i : Fin d) : ℂ := - (p.coeff d)⁻¹ * p.coeff i.val

lemma normalization {p : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hd : p.coeff d ≠ 0) :
    X^d - ∑ i : Fin d, C (low p d i) * X^i.val = C (p.coeff d)⁻¹ * p := by
  ext k
  rw [coeff_sub, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk : k < d
  · let j : Fin d := ⟨k,hk⟩
    rw [sum_eq_single j]
    · simp [low, j, ne_of_lt hk]
    · intro i _ hij
      have : k ≠ i.val := fun e => hij (Fin.ext e.symm)
      simp [this]
    · simp
  · rw [sum_eq_zero]
    · rcases (le_of_not_gt hk).eq_or_lt with h|h
      · subst k; simp [hd]
      · simp [ne_of_gt h, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h)]
    · intro i _
      simp [show k ≠ i.val by omega]

theorem sampling (hN : 0 < N) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0)
    {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) :
    ∃ a : ℕ → ℂ, (∀ n, a n ∈ U ∧ a n ≠ 0 ∧ f ((a n)⁻¹^N) ≠ 0) ∧
      Tendsto a atTop (𝓝 0) := by
  refine (mem_closure_iff_seq_limit
    (s := {t : ℂ | t ∈ U ∧ t ≠ 0 ∧ f (t⁻¹^N) ≠ 0})).mp ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (Metric.ball_mem_nhds 0 hε))
  let R := (δ⁻¹)^N
  have hr : 0 < R := pow_pos (inv_pos.mpr hδ) _
  have hex : ∃ z : ℂ, R < ‖z‖ ∧ f z ≠ 0 := by
    by_contra! hh
    have hnorm : R < ‖((R+1:ℝ):ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact lt_add_one _
    have he : f =ᶠ[𝓝 ((R+1:ℝ):ℂ)] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm] with z hz
      exact hh z hz
    exact hn (funext fun z =>
      (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        isPreconnected_univ (Set.mem_univ _) he (Set.mem_univ z))
  obtain ⟨z,hz,hfz⟩ := hex
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z hN
  have hx' : δ⁻¹ < ‖x‖ := by
    rw [← hx, norm_pow] at hz
    exact lt_of_not_ge fun h => hz.not_ge (pow_le_pow_left₀ (norm_nonneg _) h _)
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hδ).trans hx')
  have hem : x⁻¹ ∈ Metric.ball (0:ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact (inv_lt_comm₀ (norm_pos_iff.mpr hx0) hδ).mpr hx'
  exact ⟨x⁻¹, ⟨(hd hem).1,inv_ne_zero hx0,by simpa [hx] using hfz⟩,
    by rw [dist_comm]; exact (hd hem).2⟩

/-- On going from the base point to a surrounding point, shifting by an
affine function of the base introduces a small translation in the fiber. -/
def param (N r : ℕ) (α l a z : ℂ) : ℂ × ℂ × ℂ :=
  (a, 1 + a^N * ((a^r * α⁻¹) * z), -(l * ((a^r * α⁻¹) * z) * a^r))

def localPoly (P : BiPoly) (N r L : ℕ) (α l a z : ℂ) : ℂ[X] :=
  let t := param N r α l a z
  chart P N r L t.1 t.2.1 t.2.2

lemma local_zero (hN : 0 < N) {l : ℂ} (hr : 0 < r ∨ l = 0) (α z : ℂ) :
    localPoly P N r L α l 0 z = face P N r L := by
  rcases hr with h|rfl
  · simp [localPoly, param, face, zero_pow hN.ne', zero_pow h.ne']
  · simp [localPoly, param, face, zero_pow hN.ne']

lemma local_smooth (P : BiPoly) (N r L : ℕ) (α l : ℂ) (k : ℕ) :
    Differentiable ℂ (fun x : ℂ × ℂ => (localPoly P N r L α l x.1 x.2).coeff k) := by
  have hd : Differentiable ℂ (fun x : ℂ × ℂ => param N r α l x.1 x.2) := by
    unfold param
    fun_prop
  exact (regular_chart P N r L k).comp hd

lemma eval_affine {m : ℂ[X]} (hm : m.natDegree ≤ 1) (x y : ℂ) :
    m.eval (x+y) = m.eval x + m.coeff 1 * y := by
  have h := m.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, zero_add, mul_one] at h
  conv_lhs => rw [h]
  conv_rhs => lhs; rw [h]
  simp [mul_add, add_assoc]

lemma local_eq {m : ℂ[X]} (hm : m.natDegree ≤ 1) {α a : ℂ} (ha : a ≠ 0)
    (h : Within (P.comp (C m + X)) N r L) (z : ℂ) :
    let u := a⁻¹^N
    let s := a⁻¹^r
    localPoly (P.comp (C m + X)) N r L α (m.coeff 1) a z =
      C (a^L) * (P.map (evalRingHom (u + (α*s)⁻¹*z))).comp
        (C (m.eval u) + C s * X) := by
  intro u s
  let t := (α*s)⁻¹*z
  have et : a^r * α⁻¹ * z = t := by simp [t,s,mul_comm]
  have eb : a⁻¹^N * (1+a^N*t) = u + t := by
    simp [u, mul_add, inv_pow, ha]
  unfold localPoly param
  dsimp only
  rw [chart_comp h ha, et, eb, map_comp, Polynomial.map_add, map_C, map_X, comp_assoc]
  rw [coe_evalRingHom]
  rw [add_comp, C_comp, X_comp, eval_affine hm]
  congr 2
  apply Polynomial.funext
  intro w
  simp only [eval_mul, eval_C, eval_X, eval_add, s, inv_pow]
  field_simp
  ring

lemma regular_fiber (P : BiPoly) (a z c s : ℂ) (d : ℕ) (hd : d = P.natDegree)
    (h : (C a * (P.map (evalRingHom z)).comp (C c + C s * X)).coeff d ≠ 0) :
    P.leadingCoeff.eval z ≠ 0 := by
  have hdeg : d ≤ (P.map (evalRingHom z)).natDegree := by
    have h1 : (C c + C s * X).natDegree ≤ 1 :=
      natDegree_add_le _ _ |>.trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    apply (le_natDegree_of_ne_zero h).trans
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left (P.map (evalRingHom z)).natDegree h1)
  subst d
  have hn : P.map (evalRingHom z) ≠ 0 := by
    intro e
    simp [e] at h
  have hc := leadingCoeff_ne_zero.mpr hn
  rwa [leadingCoeff, le_antisymm (natDegree_map_le) hdeg, coeff_map, coe_evalRingHom,
    coeff_natDegree] at hc

lemma rectangle {F : ℂ × ℂ → ℂ} (hc : Continuous F) (h : F (0,0) ≠ 0) :
    ∃ U V : Set ℂ, U ∈ 𝓝 (0:ℂ) ∧ IsOpen V ∧ (0:ℂ) ∈ V ∧
      ∀ a ∈ U, ∀ z ∈ V, F (a,z) ≠ 0 := by
  have hm : {x | F x ≠ 0} ∈ 𝓝 ((0,0) : ℂ × ℂ) :=
    (isOpen_ne_fun hc continuous_const).mem_nhds h
  rw [nhds_prod_eq] at hm
  obtain ⟨U,hU,W,hW,hm⟩ := Filter.mem_prod_iff.mp hm
  obtain ⟨V,hVW,hV,h0⟩ := mem_nhds_iff.mp hW
  refine ⟨U,V,hU,hV,h0,?_⟩
  intro a ha z hz
  exact hm (show (a,z) ∈ U ×ˢ W from ⟨ha,hVW hz⟩)

lemma low_regular {R : ℂ × ℂ → ℂ[X]} {d : ℕ} {u : ℂ × ℂ}
    (hs : ∀ k, Differentiable ℂ fun x => (R x).coeff k)
    (hd : (R u).coeff d ≠ 0) :
    DifferentiableAt ℂ (fun x => low (R x) d) u := by
  rw [differentiableAt_pi]
  exact fun i => (((hs d u).inv hd).neg).mul (hs i.val u)

lemma low_limit {R : ℂ × ℂ → ℂ[X]} {d : ℕ} {z : ℂ}
    (hs : ∀ k, Differentiable ℂ fun x => (R x).coeff k) (hd : (R (0,z)).coeff d ≠ 0)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℂ => low (R (a p.1,p.2)) d)
      (atTop ×ˢ 𝓝 z) (𝓝 (low (R (0,z)) d)) := by
  have hh : Tendsto (fun p : ℕ × ℂ => (a p.1,p.2)) (atTop ×ˢ 𝓝 z)
      (𝓝 ((0,z) : ℂ × ℂ)) := by
    rw [nhds_prod_eq]
    exact (ha.comp tendsto_fst).prodMk tendsto_snd
  exact (low_regular hs hd).continuousAt.tendsto.comp hh

lemma low_smooth {R : ℂ × ℂ → ℂ[X]} {d : ℕ} {a : ℂ} {U : Set ℂ}
    (hs : ∀ k, Differentiable ℂ fun x => (R x).coeff k)
    (hd : ∀ z ∈ U, (R (a,z)).coeff d ≠ 0) :
    DifferentiableOn ℂ (fun z => low (R (a,z)) d) U := by
  intro z hz
  exact ((low_regular hs (hd z hz)).comp z
    (show DifferentiableAt ℂ (fun t : ℂ => (a,t)) z by fun_prop)).differentiableWithinAt

/-- A uniform family of monic divisors in rescaled coordinates.  The conclusion
contains no quantifiers over roots of nearby polynomials. -/
theorem family {d : ℕ} (hN : 0 < N) {α l : ℂ} (hr : 0 < r ∨ l = 0)
    (h : (face P N r L).coeff d ≠ 0)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) :
    let R := localPoly P N r L α l
    ∃ (a : ℕ → ℂ) (V : Set ℂ),
      IsOpen V ∧ 0 ∈ V ∧ (∀ n, a n ≠ 0) ∧ (∀ n, f ((a n)⁻¹^N) ≠ 0) ∧
      (∀ n, ∀ z ∈ V, (R (a n) z).coeff d ≠ 0) ∧
      (∀ n, DifferentiableOn ℂ (fun z => low (R (a n) z) d) V) ∧
      ∀ z ∈ V, Tendsto (fun p : ℕ × ℂ => low (R (a p.1) p.2) d)
        (atTop ×ˢ 𝓝 z) (𝓝 (low (face P N r L) d)) := by
  intro R
  let B : ℂ × ℂ → ℂ[X] := Function.uncurry R
  have hs : ∀ k, Differentiable ℂ fun x => (B x).coeff k := local_smooth P N r L α l
  have he : ∀ z, B (0,z) = face P N r L := local_zero (P:=P) (L:=L) hN hr α
  have hb : ∀ z, (B (0,z)).coeff d ≠ 0 := by intro z; rwa [he]
  obtain ⟨U,V,hU,hV,h0,hb'⟩ := rectangle (F := fun x => (B x).coeff d) (hs d).continuous (hb 0)
  obtain ⟨a,ha,ht⟩ := sampling hN hf hn hU
  refine ⟨a,V,hV,h0,(fun n => (ha n).2.1),(fun n => (ha n).2.2),
    (fun n => hb' _ (ha n).1), (fun n => low_smooth (R:=B) (d:=d) hs (hb' _ (ha n).1)),?_⟩
  intro z _
  have hlim := low_limit (R:=B) (d:=d) (z:=z) hs (hb z) ht
  rw [he] at hlim
  exact hlim

end LandauScale
end
