import Conjectures.Bsd.W28P709RoomTask.RoomLift.EnergyModel

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.RankLowerIndependentRational.Energy

open Conjectures.Bsd.LowerWaveFV1
variable {G : QGroup} {B : EvalBase}

namespace Diagonal

variable (P Q : Profile G)
def cell (n i : ℕ) : Profile G :=
  let j := n+1-i
  if i = 0 then Q.scale (j : ℝ)⁻¹
  else if j = 0 then P.scale (i : ℝ)⁻¹
  else P.scale (i : ℝ)⁻¹ ⊓ Q.scale (j : ℝ)⁻¹
lemma cell_zero (n : ℕ) :
    cell P Q n 0 = Q.scale (n+1 : ℝ)⁻¹ := by simp [cell]
lemma cell_last (n : ℕ) :
    cell P Q n (n+1) = P.scale (n+1 : ℝ)⁻¹ := by simp [cell]
def row (n : ℕ) : ℕ → Profile G
  | 0 => cell P Q n 0
  | k+1 => row n k ⊔ cell P Q n (k+1)
def diagonal (n : ℕ) : Profile G :=
  (row P Q n (n+1)).scale (n+1)

variable (z : Z G)
lemma le_cell (t : ℝ) {n i : ℕ} (hi : i ≤ n+1) :
    t ≤ cell P Q n i z ↔ t*i ≤ P z ∧ t * ((n:ℝ)+1-i) ≤ Q z := by
  by_cases h : i = 0
  · subst i
    rw [cell_zero, Q.scale_apply_of_nonneg (by positivity), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    simp [P.nonneg]
  by_cases h' : i = n+1
  · subst i
    rw [cell_last, P.scale_apply_of_nonneg (by positivity), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    simp [Q.nonneg]
  have hi0 : 0 < i := by omega
  have hj : 0 < n+1-i := by omega
  simp only [cell, ite_eq_right h, ite_eq_right hj.ne']
  rw [Profile.inf_apply, P.scale_apply_of_nonneg (by positivity),
    Q.scale_apply_of_nonneg (by positivity), le_inf_iff,
    ← div_eq_inv_mul, ← div_eq_inv_mul, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity),
    Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
lemma le_row (t : ℝ) {n k : ℕ} (hk : k ≤ n+1) :
    t ≤ row P Q n k z ↔ ∃ i ≤ k, t*i ≤ P z ∧ t * ((n:ℝ)+1-i) ≤ Q z := by
  induction k with
  | zero => simp [row, le_cell P Q z t hk]
  | succ k ih =>
    rw [row, Profile.sup_apply, le_sup_iff, ih (by omega), le_cell P Q z t hk]
    simp [show ∀ i : ℕ, i ≤ k+1 ↔ i ≤ k ∨ i = k+1 by omega, or_and_right, exists_or]
lemma row_inf_cell {n k : ℕ} (hk : k+1 ≤ n+1) :
    row P Q n k ⊓ cell P Q n (k+1) = cell P Q (n+1) (k+1) := by
  refine Profile.ext fun z => ?_
  apply eq_of_forall_le_iff
  intro t
  rcases le_total t 0 with ht|ht
  · exact iff_of_true (ht.trans ((row P Q n k ⊓ cell P Q n (k+1)).nonneg z))
      (ht.trans ((cell P Q (n+1) (k+1)).nonneg z))
  rw [Profile.inf_apply, le_inf_iff, le_row P Q z t (by omega),
    le_cell P Q z t hk, le_cell P Q z t (by omega)]
  push_cast
  constructor
  · rintro ⟨⟨i,hi,-,h⟩,h',-⟩
    have : (i:ℝ) ≤ k := by exact_mod_cast hi
    exact ⟨h', le_trans (mul_le_mul_of_nonneg_left (by linarith) ht) h⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨k, le_rfl, by linarith, by linarith⟩, h, by linarith⟩
lemma diagonal_le (n : ℕ) : diagonal P Q n ≤ P + Q := by
  intro z
  obtain ⟨i,-,h1,h2⟩ := (le_row P Q z _ (n := n) le_rfl).mp le_rfl
  rw [diagonal, Profile.scale_apply_of_nonneg _ (by positivity), Profile.add_apply]
  linarith
lemma row_lower (t : ℝ) {n : ℕ} (h : t * ((n:ℝ)+2) ≤ (P+Q) z) :
    t ≤ row P Q n (n+1) z := by
  rw [le_row P Q z t le_rfl]
  let i := Nat.findGreatest (fun i => t*i ≤ P z) (n+1)
  have hi : i ≤ n+1 := Nat.findGreatest_le _
  refine ⟨i, hi, Nat.findGreatest_spec (P := fun i => t*i ≤ P z) (Nat.zero_le _) (by simp [P.nonneg]), ?_⟩
  rcases hi.eq_or_lt with h' | h'
  · simp [h', Q.nonneg]
  have hx : P z < t * ((i:ℝ)+1) := by
    by_contra! hn
    have : i+1 ≤ i := Nat.le_findGreatest (P := fun i => t*i ≤ P z) h' (by push_cast; exact hn)
    omega
  rw [Profile.add_apply] at h
  linarith
lemma tendsto_diagonal : Tendsto (diagonal P Q) atTop (𝓝 (P+Q)) := by
  apply Profile.tendsto_of_dominated _ _ (diagonal_le P Q)
  intro z
  have hl : Tendsto (fun n : ℕ => (P+Q) z - (P+Q) z / (n+2 : ℝ)) atTop
      (𝓝 ((P+Q) z)) := by
    have : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds (x := (P+Q) z) |>.sub (this.const_div_atTop ((P+Q) z))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_
    (fun n => diagonal_le P Q n z)
  intro n
  change (P+Q) z - (P+Q) z / (n+2 : ℝ) ≤ diagonal P Q n z
  rw [diagonal, Profile.scale_apply_of_nonneg _ (by positivity)]
  have ht : (P+Q) z / ((n:ℝ)+2) * ((n:ℝ)+2) = (P+Q) z :=
    div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (row_lower P Q z _ ht.le) (by positivity : 0 ≤ (n:ℝ)+1)]

variable {P Q} {I : Band} (hp : Local I P) (hq : Local I Q)
include hp hq
lemma local_cell (n i : ℕ) : Local I (cell P Q n i) := by
  simp only [cell]
  split_ifs
  · exact hq.scale _
  · exact hp.scale _
  · exact (hp.scale _).inf (hq.scale _)
lemma local_row (n k : ℕ) : Local I (row P Q n k) := by
  induction k with
  | zero => rw [row]; exact local_cell hp hq ..
  | succ k ih => rw [row]; exact ih.sup (local_cell hp hq ..)
lemma local_diagonal (n : ℕ) : Local I (diagonal P Q n) :=
  (local_row hp hq ..).scale _

variable (m : Model B G)
def credit (M : Model B G) (P Q : Profile G) (n : ℕ) : EReal :=
  ∑ k ∈ Finset.range n, M.A (cell P Q n (k+1))
lemma credit_nonneg (n : ℕ) : 0 ≤ credit m P Q n :=
  Finset.sum_nonneg fun _ _ => m.A_nonneg (local_cell hp hq ..)
lemma prefix_bound (n k : ℕ) (hk : k ≤ n+1) :
    m.A (row P Q n k) + (∑ i ∈ Finset.range k, m.A (cell P Q (n+1) (i+1))) ≤
      m.A (cell P Q n 0) + (∑ i ∈ Finset.range k, m.A (cell P Q n (i+1))) := by
  induction k with
  | zero => rw [row]; simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, row, ← row_inf_cell P Q hk]
    conv_lhs => rhs; rw [add_comm]
    rw [← add_assoc]
    refine (add_le_add_left (m.A_lattice (local_row hp hq ..) (local_cell hp hq ..)) _).trans ?_
    rw [add_right_comm, ← add_assoc (m.A (cell P Q n 0))]
    exact add_le_add_left (ih (by omega)) _

omit hp hq
variable {m} {a b : ℝ} (hP : m.Can I P a) (hQ : m.Can I Q b)
include hP hQ
lemma row_bound (n : ℕ) :
    m.A (row P Q n (n+1)) + credit m P Q (n+1) ≤
      credit m P Q n + ↑((a+b)/(n+1 : ℝ)) := by
  refine (prefix_bound hP.toLocal hQ.toLocal m n (n+1) le_rfl).trans ?_
  rw [Finset.sum_range_succ, cell_zero, cell_last, add_left_comm]
  apply add_le_add_right
  have h : 0 ≤ (n+1 : ℝ)⁻¹ := by positivity
  refine (add_le_add (hQ.scale h).bound (hP.scale h).bound).trans_eq ?_
  rw [← EReal.coe_add]
  congr 1
  ring
lemma credit_bounded (n : ℕ) : ∃ c : ℝ, credit m P Q n ≤ ↑c := by
  induction n with
  | zero => exact ⟨0, by simp [credit]⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c + (a+b)/(n+1 : ℝ), ?_⟩
    rw [EReal.coe_add]
    exact (le_add_of_nonneg_left (m.A_nonneg (local_row hP.toLocal hQ.toLocal n (n+1)))).trans
      ((row_bound hP hQ n).trans (add_le_add_left hc _))
lemma row_lower_eventually {d : ℝ} (hd : ↑d < m.A (P+Q)) :
    ∀ᶠ n : ℕ in atTop, ↑(d/(n+1 : ℝ)) ≤ m.A (row P Q n (n+1)) := by
  filter_upwards [m.A_lsc (hP.toLocal.add hQ.toLocal) (local_diagonal hP.toLocal hQ.toLocal)
    (tendsto_diagonal P Q) (fun n z => (diagonal_le P Q n z).trans ((P+Q).le_height z)) hd]
    with n hn
  by_contra! h
  apply hn.not_ge
  rw [diagonal, m.A_scale (local_row hP.toLocal hQ.toLocal ..) (by positivity)]
  refine (mul_le_mul_of_nonneg_left h.le (EReal.coe_nonneg.mpr (by positivity))).trans_eq ?_
  rw [← EReal.coe_mul, mul_div_cancel₀ _ (by positivity)]
lemma bound_add : m.A (P+Q) ≤ ↑(a+b : ℝ) := by
  by_contra! h
  obtain ⟨d,hd,hbad⟩ := EReal.exists_between_coe_real h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (row_lower_eventually hP hQ hbad)
  obtain ⟨c,hc⟩ := credit_bounded hP hQ N
  let e := d - (a+b)
  have he : 0 < e := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hd)
  let f (n : ℕ) := e * ∑ i ∈ Finset.range n, 1/(i+1 : ℝ)
  let K := c + f N
  have hb (n : ℕ) (hn : N ≤ n) : credit m P Q n ≤ ↑(K - f n : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => simpa [K] using hc
    | succ n hn ih =>
      rw [← (EReal.addLECancellable_coe (d/(n+1 : ℝ))).add_le_add_iff_right, add_comm]
      refine (add_le_add_left (hN n hn) _).trans ((row_bound hP hQ n).trans ?_)
      refine (add_le_add_left ih _).trans_eq ?_
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1
      simp only [f, Finset.sum_range_succ, e]
      ring
  have ht : Tendsto f atTop atTop :=
    (tendsto_const_mul_atTop_of_pos he).mpr Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,hn,hf⟩ := ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop K))).exists
  exact hf.not_ge (sub_nonneg.mp (EReal.coe_nonneg.mp
    ((credit_nonneg hP.toLocal hQ.toLocal m n).trans (hb n hn))))

end Diagonal

namespace Model.Can

variable {m : Model B G} {I : Band}
theorem add {P Q : Profile G} {a b : ℝ} (hP : m.Can I P a) (hQ : m.Can I Q b) :
    m.Can I (P+Q) (a+b) :=
  ⟨hP.toLocal.add hQ.toLocal, Diagonal.bound_add hP hQ⟩
lemma sum {ι : Type*} {s : Finset ι} {P : ι → Profile G} {c : ι → ℝ}
    (h : ∀ i ∈ s, m.Can I (P i) (c i)) :
    m.Can I (∑ i ∈ s, P i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (m := m) (I := I)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Model.Can
end Conjectures.Bsd.RankLowerIndependentRational.Energy

namespace Conjectures.Bsd.RankLowerIndependentRational.Energy

open Conjectures.Bsd.LowerWaveFV1
variable {G : QGroup} {B : EvalBase}

namespace Mix

variable {f : Z G → Profile G} {K : Set (Z G)}
def avg (f : Z G → Profile G) (K : Set (Z G)) (z : Z G) : ℝ :=
  ∫ y in K, f y z ∂kappa G

variable (hc : Continuous f) (hm : Measurable (fun x : Z G × Z G => f x.1 x.2))
    (hK : IsCompact K)
include hc hm hK
lemma integrable {s : Set (Z G)} (hs : s ⊆ K) :
    Integrable (fun x : Z G × Z G => f x.1 x.2)
      (((kappa G).restrict s).prod (kappa G)) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun y => (f y).integrable, ?_⟩
  simp only [Real.norm_of_nonneg (Profile.nonneg _ _)]
  exact ((Profile.continuous_mass.comp hc).continuousOn.integrableOn_compact hK).mono_set hs
lemma integrable_avg {s : Set (Z G)} (hs : s ⊆ K) :
    Integrable (avg f s) (kappa G) :=
  (integrable hc hm hK hs).integral_prod_right
lemma one_piece {s : Set (Z G)} (hs : s ⊆ K) (hs' : MeasurableSet s)
    {P : Profile G} {e : ℝ} (h : ∀ y ∈ s, dist P (f y) ≤ e) :
    ∫ z, |P.scale ((kappa G).real s) z - avg f s z| ∂kappa G ≤ (kappa G).real s * e := by
  have : IsFiniteMeasure ((kappa G).restrict s) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (measure_mono hs).trans_lt hK.measure_lt_top⟩
  have hi := integrable hc hm hK hs
  have hd : Integrable (fun x : Z G × Z G => |P x.2 - f x.1 x.2|)
      (((kappa G).restrict s).prod (kappa G)) :=
    ((P.integrable.comp_snd _).sub hi).abs
  calc
    _ ≤ ∫ z, ∫ y in s, |P z - f y z| ∂kappa G ∂kappa G := by
      apply integral_mono_ae
        ((P.scale _).integrable.sub (integrable_avg hc hm hK hs)).abs hd.integral_prod_right
      filter_upwards [hi.prod_left_ae] with z hz
      change |P.scale ((kappa G).real s) z - avg f s z| ≤ _
      rw [P.scale_apply_of_nonneg measureReal_nonneg, ← smul_eq_mul, ← setIntegral_const,
        avg, ← integral_sub (integrable_const _) hz]
      exact abs_integral_le_integral_abs
    _ ≤ _ := by
      rw [← integral_integral_swap (show Integrable
        (Function.uncurry (fun y z => |P z - f y z|)) _ from hd),
        ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on hd.integral_prod_left (integrable_const _) hs' (fun y hy =>
        (P.dist_eq _).symm.trans_le (h y hy))
lemma union {s t : Set (Z G)} (hs : s ⊆ K) (ht : t ⊆ K) (ht' : MeasurableSet t)
    (hd : Disjoint s t) (P Q : Profile G) :
    ∫ z, |(P+Q) z - avg f (s ∪ t) z| ∂kappa G ≤
      (∫ z, |P z - avg f s z| ∂kappa G) + ∫ z, |Q z - avg f t z| ∂kappa G := by
  have hi := (P.integrable.sub (integrable_avg hc hm hK hs)).abs
  have hj := (Q.integrable.sub (integrable_avg hc hm hK ht)).abs
  rw [← integral_add]
  · apply integral_mono_ae
      ((P+Q).integrable.sub (integrable_avg hc hm hK (union_subset hs ht))).abs (hi.add hj)
    filter_upwards [(integrable hc hm hK hs).prod_left_ae,
      (integrable hc hm hK ht).prod_left_ae] with z hzs hzt
    change |(P+Q) z - avg f (s ∪ t) z| ≤ _
    rw [Profile.add_apply, avg, setIntegral_union hd ht' hzs hzt, add_sub_add_comm]
    exact abs_add_le ..
  · exact hi
  · exact hj

variable {m : Model B G} {I : Band} {c : ℝ} (hf : ∀ y ∈ K, m.Can I (f y) c)
include hf
lemma approx {e : ℝ} (he : 0 < e) :
    ∃ P : Profile G, m.Can I P ((kappa G).real K * c) ∧
      ∫ z, |P z - avg f K z| ∂kappa G ≤ (kappa G).real K * e := by
  classical
  let U (x : K) := {y | dist (f x) (f y) < e}
  have ho (x) : IsOpen (U x) := isOpen_lt (continuous_const.dist hc) continuous_const
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U ho fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩, by simpa [U] using he⟩
  suffices ∀ (a : Finset K) (s : Set (Z G)), MeasurableSet s → s ⊆ K →
      s ⊆ ⋃ x ∈ a, U x →
      ∃ P : Profile G, m.Can I P ((kappa G).real s * c) ∧
        ∫ z, |P z - avg f s z| ∂kappa G ≤ (kappa G).real s * e from
    this t K hK.measurableSet (Subset.refl _) ht
  intro a
  induction a using Finset.induction_on with
  | empty =>
    intro s _ _ h
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, subset_empty_iff] at h
    subst s
    refine ⟨0, by simpa using Model.Can.zero, by simp [avg]⟩
  | @insert x a _ ih =>
    intro s hms hs h
    rw [Finset.set_biUnion_insert] at h
    have hU := (ho x).measurableSet
    have hs₁ : s ∩ U x ⊆ K := inter_subset_left.trans hs
    have hs₂ : s \ U x ⊆ K := sdiff_subset.trans hs
    obtain ⟨Q,hQ,h₂⟩ := ih (s \ U x) (hms.diff hU) hs₂ fun y hy =>
      (h hy.1).resolve_left hy.2
    rw [← measureReal_inter_add_sdiff hU ((measure_mono hs).trans_lt hK.measure_lt_top).ne, add_mul, add_mul]
    let P := (f x).scale ((kappa G).real (s ∩ U x))
    refine ⟨P+Q, ((hf _ x.property).scale measureReal_nonneg).add hQ, ?_⟩
    have h₁ := one_piece hc hm hK hs₁ (hms.inter hU) (P := f x) (e := e)
      (fun _ hy => le_of_lt hy.2)
    have hu := union hc hm hK hs₁ hs₂ (hms.diff hU)
      (disjoint_left.mpr fun _ hy hz => hz.2 hy.2) P Q
    rw [inter_union_sdiff] at hu
    exact hu.trans (add_le_add h₁ h₂)
lemma clipped {P Q : Profile G} {b : ℝ} (hp : m.Can I P b) (hq : Local I Q)
    (heq : ∀ z, Q z = min (P z) (avg f K z)) :
    m.Can I Q (b + (kappa G).real K * c) := by
  choose S hS h using fun n : ℕ =>
    approx hc hm hK hf (show 0 < 1/(n+1 : ℝ) by positivity)
  apply Model.Can.limit hq (fun n => hp.inf (hS n)) _
    (fun n z => le_trans (min_le_left ..) (P.le_height z))
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => (kappa G).real K * (1/(n+1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((kappa G).real K)
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) ht
  rw [Profile.dist_eq]
  refine le_trans ?_ (h n)
  apply integral_mono ((P ⊓ S n).integrable.sub Q.integrable).abs
    ((S n).integrable.sub (integrable_avg hc hm hK (Subset.refl _))).abs
  intro z
  change |(P ⊓ S n) z - Q z| ≤ |S n z - avg f K z|
  rw [Profile.inf_apply, heq]
  grind

end Mix
end Conjectures.Bsd.RankLowerIndependentRational.Energy
