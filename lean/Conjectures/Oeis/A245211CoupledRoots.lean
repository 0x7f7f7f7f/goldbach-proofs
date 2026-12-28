import Mathlib

/-!
# A positive solution theorem for coupled polynomial equations

Motivated by Jaroslav Krizek's divisor-moment question, OEIS A245211
(oeis.org/A245211, entry content CC BY-SA 4.0 where applicable).
Here the family covers arbitrary nonnegative real row coefficients
with positive endpoints, and arbitrary strongly connected integral
exponent tables with specified column sums. It is independent of
primality assumptions. A preliminary independent reader (cyw_value)
derived the degree-only square-root bound by treating both signs. We use a weighted cut estimate and a strict
secant inequality to handle the actual edge sizes and the endpoint.
The proof uses only Mathlib.
-/

/-!
A quantitative maximum principle for flows with quantitative escape.
An edge from j to i has multiplicity m i j.  There is no assumption
of symmetry or of equal row sums. We only balance columns.
-/

open Finset

namespace IntegralFlow

variable {ι : Type*} [Fintype ι]

structure Network (ι : Type*) [Fintype ι] where
  e : ι → ℕ
  m : ι → ι → ℕ
  pos : ∀ j, 0 < e j
  col : ∀ j, ∑ i, m i j = e j
  exits : ∀ U : Finset ι, U.Nonempty → U ≠ univ →
    ∃ j ∈ U, ∃ i ∉ U, 0 < m i j

  q : ι → ℝ
  one : ∀ j, 1 ≤ q j
  lower : ∀ i j, i ≠ j → 0 < m i j → (e j : ℝ) ≤ q j * m i j

namespace Network

variable (A : Network ι)

def L (v : ι → ℝ) (i : ι) : ℝ :=
  A.e i * v i - ∑ j, A.m i j * v j

def cap (U : Finset ι) : ℝ := ∏ i ∈ U, A.q i

lemma cap_pos (U : Finset ι) : 0 < A.cap U :=
  prod_pos fun i _ => one_pos.trans_le (A.one i)

lemma L_sub (v w : ι → ℝ) : A.L (v - w) = A.L v - A.L w := by
  funext i
  simp only [L, Pi.sub_apply, mul_sub, sum_sub_distrib]
  ring

lemma sum_L (v : ι → ℝ) : ∑ i, A.L v i = 0 := by
  simp only [L, sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => (A.m i j : ℝ) * v j)]
  simp only [← sum_mul, ← Nat.cast_sum, A.col, sub_self]

def load (U : Finset ι) (j : ι) : ℝ := ∑ i ∈ U, (A.m i j : ℝ)

lemma load_range (U : Finset ι) (j : ι) :
    0 ≤ A.load U j ∧ A.load U j ≤ A.e j := by
  unfold load
  constructor
  · positivity
  · calc
      _ ≤ ∑ i, (A.m i j : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _ => by positivity)
      _ = _ := by rw [← Nat.cast_sum, A.col]

variable [DecidableEq ι]

lemma load_add (U : Finset ι) (j : ι) :
    A.load U j + A.load Uᶜ j = A.e j := by
  unfold load
  rw [sum_add_sum_compl, ← Nat.cast_sum, A.col]

lemma across (v : ι → ℝ) (U : Finset ι) :
    (∑ i ∈ U, A.L v i) + (∑ j ∈ Uᶜ, A.load U j * v j) =
      ∑ j ∈ U, A.load Uᶜ j * v j := by
  simp only [L, sum_sub_distrib]
  rw [sum_comm (s := U) (t := univ) (f := fun i j => (A.m i j : ℝ) * v j)]
  simp only [← sum_mul]
  change ((∑ i ∈ U, (A.e i : ℝ) * v i) - ∑ j, A.load U j * v j) + _ = _
  rw [← sum_add_sum_compl U (fun j => A.load U j * v j), sub_add_eq_sub_sub,
    sub_add_cancel, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul, ← A.load_add U i, add_sub_cancel_left]

def reserve (v : ι → ℝ) (R : ℝ) (U : Finset ι) : ℝ :=
  R + ∑ j ∈ Uᶜ, A.load U j * max (v j) 0

lemma exit_bound (v : ι → ℝ) (R : ℝ) (U : Finset ι)
    (hn : U.Nonempty) (hu : U ≠ univ) (hp : ∀ i ∈ U, 0 < v i)
    (hR : ∑ i ∈ U, A.L v i ≤ R) :
    ∃ j ∈ U, (A.e j : ℝ) * v j ≤ A.q j * A.reserve v R U ∧
      A.reserve v R (U.erase j) ≤ A.q j * A.reserve v R U := by
  obtain ⟨j,hj,i,hi,hm⟩ := A.exits U hn hu
  have hq := one_pos.trans_le (A.one j)
  have h1 : (A.e j : ℝ) ≤ A.q j * A.load Uᶜ j :=
    (A.lower i j (fun eq => hi (eq.symm ▸ hj)) hm).trans
      (mul_le_mul_of_nonneg_left (single_le_sum (f := fun a => (A.m a j : ℝ))
        (fun a _ => by positivity) (mem_compl.mpr hi)) hq.le)
  have h2 : A.load Uᶜ j * v j ≤ A.reserve v R U := by
    refine (single_le_sum (f := fun a => A.load Uᶜ a * v a)
      (fun a ha => mul_nonneg (A.load_range _ a).1 (hp a ha).le) hj).trans ?_
    rw [← A.across, reserve]
    exact add_le_add hR (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (le_max_left _ _) (A.load_range _ a).1)
  have he : (A.e j : ℝ) * v j ≤ A.q j * (A.load Uᶜ j * v j) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (hp _ hj).le
  refine ⟨j,hj,he.trans (mul_le_mul_of_nonneg_left h2 hq.le),?_⟩
  have h3 : A.reserve v R (U.erase j) ≤ A.reserve v R U + A.load U j * v j := by
    have hc : (U.erase j)ᶜ = insert j Uᶜ := by ext; simp
    unfold reserve
    rw [hc]
    calc
      _ ≤ R + ∑ k ∈ insert j Uᶜ, A.load U k * max (v k) 0 := by
        refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
        exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
          (erase_subset j U) (fun _ _ _ => by positivity)) (le_max_right _ _)
      _ = _ := by rw [sum_insert (by simpa using hj),max_eq_left (hp _ hj).le]; ring
  rw [← A.load_add U j, add_mul] at he
  exact h3.trans (by linarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (A.one j))])

lemma peel (v : ι → ℝ) (R : ℝ) (hR : ∀ U : Finset ι, ∑ i ∈ U, A.L v i ≤ R)
    (U : Finset ι) (hu : U ≠ univ) (hp : ∀ i ∈ U, 0 < v i) :
    ∀ i ∈ U, (A.e i : ℝ) * v i ≤ A.cap U * A.reserve v R U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro i hi
    obtain ⟨j,hj,hjv,hres⟩ := A.exit_bound v R U ⟨i,hi⟩ hu hp (hR U)
    have hss := erase_ssubset hj
    have hne : U.erase j ≠ univ := fun h => hss.2 (h.symm ▸ subset_univ U)
    have eq : A.cap U = A.cap (U.erase j) * A.q j := (prod_erase_mul U A.q hj).symm
    rw [eq, mul_assoc]
    by_cases h : i = j
    · subst i
      exact hjv.trans (le_mul_of_one_le_left
        ((mul_nonneg (Nat.cast_nonneg _) (hp _ hj).le).trans hjv)
        (one_le_prod₀ fun a _ => A.one a))
    · exact (ih _ hss hne (fun a ha => hp a (mem_of_mem_erase ha))
        i (mem_erase.mpr ⟨h,hi⟩)).trans
        (mul_le_mul_of_nonneg_left hres (A.cap_pos _).le)

/-- The value at any positive vertex is controlled by the net
supply and by the escape factors on just the positive vertices. -/
lemma positive_bound (v : ι → ℝ) (S : Finset ι) (hs : S ≠ univ)
    (hp : ∀ j, j ∈ S ↔ 0 < v j) (i : ι) (hi : i ∈ S) :
    (A.e i : ℝ) * v i ≤ A.cap S * ∑ j, max (A.L v j) 0 := by
  let R := ∑ j, max (A.L v j) 0
  have hR (U : Finset ι) : ∑ j ∈ U, A.L v j ≤ R :=
    (sum_le_sum fun j _ => le_max_left (A.L v j) (0:ℝ)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => le_max_right _ _))
  have eq : A.reserve v R S = R := by
    rw [reserve,sum_eq_zero,add_zero]
    intro j hj
    have hle : v j ≤ 0 := le_of_not_gt fun h => mem_compl.mp hj ((hp j).mpr h)
    rw [max_eq_right hle, mul_zero]
  exact (A.peel v R hR S hs (fun j h => (hp j).mp h) i hi).trans_eq (congrArg _ eq)

omit [DecidableEq ι] in
lemma L_neg (v : ι → ℝ) : A.L (-v) = -A.L v := by
  funext i
  simp only [L, Pi.neg_apply, mul_neg, sum_neg_distrib]
  ring

lemma no_positive (v : ι → ℝ) (hz : A.L v = 0) (h₁ : ∃ i, v i ≤ 0) : ∀ i, v i ≤ 0 := by
  let S := univ.filter fun i => 0 < v i
  have hp (j : ι) : j ∈ S ↔ 0 < v j := by simp [S]
  obtain ⟨i,hi⟩ := h₁
  have hs : S ≠ univ := fun he => hi.not_gt ((hp i).mp (by rw [he]; exact mem_univ _))
  intro j
  by_contra! hj
  have h := A.positive_bound v S hs hp j ((hp _).mpr hj)
  rw [hz] at h
  simp at h
  exact (mul_pos (Nat.cast_pos.mpr (A.pos j)) hj).not_ge h

theorem zero (v : ι → ℝ) (hz : A.L v = 0)
    (h₁ : ∃ i, v i ≤ 0) (h₂ : ∃ i, 0 ≤ v i) : v = 0 := by
  funext i
  have h := A.no_positive (-v) (by rw [A.L_neg,hz,neg_zero])
    (by simpa only [Pi.neg_apply,neg_nonpos] using h₂) i
  exact le_antisymm (A.no_positive _ hz h₁ i) (neg_nonpos.mp h)

end Network
end IntegralFlow

/-!
Solving the linear flow equations with a prescribed total.
The positive kernel direction also allows nonlinear normalization.
-/
namespace IntegralFlow.Network

open Filter Topology
variable {ι : Type*} [Fintype ι] (A : Network ι)

/-- Add the total at every coordinate to kill the null direction. -/
noncomputable def augment : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := A.L v i + ∑ j, v j
  map_add' v w := by
    funext i
    simp only [L, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c v := by
    funext i
    simp only [L, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add, mul_sub,
      mul_left_comm (a := c), mul_sum]

lemma augment_sum (v : ι → ℝ) :
    ∑ i, A.augment v i = (Fintype.card ι : ℝ) * ∑ i, v i := by
  change ∑ i, (A.L v i + ∑ j, v j) = _
  rw [sum_add_distrib, A.sum_L, zero_add, sum_const, card_univ, nsmul_eq_mul]

variable [Nonempty ι]

lemma some_nonneg {v : ι → ℝ} (h : 0 ≤ ∑ i, v i) : ∃ i, 0 ≤ v i := by
  by_contra! hneg
  exact (sum_neg (fun i _ => hneg i) univ_nonempty).not_ge h

lemma some_nonpos {v : ι → ℝ} (h : ∑ i, v i ≤ 0) : ∃ i, v i ≤ 0 := by
  by_contra! hpos
  exact (sum_pos (fun i _ => hpos i) univ_nonempty).not_ge h

variable [DecidableEq ι]

theorem surj : Function.Surjective A.augment := by
  apply LinearMap.injective_iff_surjective.mp
  intro x y h
  have hz : A.augment (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hsum := A.augment_sum (x - y)
  rw [hz] at hsum
  simp only [Pi.zero_apply, sum_const_zero] at hsum
  have hs := (mul_eq_zero.mp hsum.symm).resolve_left
    (by exact_mod_cast Fintype.card_pos.ne')
  apply sub_eq_zero.mp
  apply A.zero _ _ (some_nonpos hs.le) (some_nonneg hs.ge)
  funext i
  simpa only [augment, LinearMap.coe_mk, AddHom.coe_mk, hs, add_zero] using congrFun hz i

theorem balance {b : ι → ℝ} (hb : ∑ i, b i = 0) :
    ∃ v, A.L v = b := by
  obtain ⟨v,hv⟩ := A.surj b
  have ht := A.augment_sum v
  rw [hv, hb] at ht
  have hs := (mul_eq_zero.mp ht.symm).resolve_left
    (by exact_mod_cast Fintype.card_pos.ne')
  refine ⟨v,?_⟩
  funext i
  have h : A.L v i + ∑ j, v j = b i := congrFun hv i
  rwa [hs, add_zero] at h

theorem direction : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ A.L w = 0 := by
  obtain ⟨w,hw⟩ := A.surj (fun _ => 1)
  have ht := A.augment_sum w
  rw [hw, sum_const, card_univ, nsmul_eq_mul] at ht
  have hs := (mul_left_cancel₀ (by exact_mod_cast Fintype.card_pos.ne') ht).symm
  have hz : A.L w = 0 := by
    funext i
    have h : A.L w i + ∑ j, w j = 1 := congrFun hw i
    rw [hs, add_eq_right] at h
    exact h
  refine ⟨w, fun i => ?_,hz⟩
  by_contra! hi
  have h := A.zero _ hz ⟨i,hi⟩ (some_nonneg (by rw [hs]; norm_num))
  rw [h] at hs
  simp at hs

omit [Nonempty ι] [DecidableEq ι] in
lemma shift {v w : ι → ℝ} (h : A.L w = 0) (t : ℝ) :
    A.L (fun i => v i + t*w i) = A.L v := by
  funext i
  have hw : A.L w i = 0 := congrFun h i
  calc
    _ = A.L v i + t * A.L w i := by
      simp only [L, mul_add, mul_left_comm (a := t), mul_sub, mul_sum, sum_add_distrib]
      ring
    _ = A.L v i := by rw [hw, mul_zero, add_zero]

/-- Normalize at any positive total by moving parallel to the positive kernel. -/
theorem slice {b : ι → ℝ} (hb : ∑ i, b i = 0) {d : ℝ} (hd : 0 < d)
    (g : ι → ℝ → ℝ) (hc : ∀ i, Continuous (g i))
    (hp : ∀ i y, 0 ≤ g i y) (hbig : ∀ i, ∃ x, d ≤ g i x)
    (ht : ∀ i, Tendsto (g i) atTop (𝓝 0)) :
    ∃ v, A.L v = b ∧ ∑ i, g i (v i) = d := by
  obtain ⟨v,hv⟩ := A.balance hb
  obtain ⟨w,hw,hw0⟩ := A.direction
  let f := fun t : ℝ => ∑ i, g i (v i + t*w i)
  have hf : Continuous f :=
    continuous_finsetSum _ fun i _ => (hc i).comp (by fun_prop)
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  obtain ⟨x,hx⟩ := hbig j
  let r := (x - v j) / w j
  have ha : d ≤ f r := by
    have eq : v j + r * w j = x := by
      dsimp [r]
      rw [div_mul_cancel₀ _ (hw j).ne']
      ring
    have hj : d ≤ g j (v j + r * w j) := by rwa [eq]
    exact hj.trans (single_le_sum (f := fun i => g i (v i + r*w i))
      (fun i _ => hp i _) (mem_univ j))
  have htop : Tendsto f atTop (𝓝 0) := by
    have hi (i : ι) (_ : i ∈ univ) :
        Tendsto (fun t : ℝ => g i (v i + t*w i)) atTop (𝓝 0) :=
      (ht i).comp (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const (hw i)))
    simpa only [sum_const_zero] using tendsto_finsetSum _ hi
  obtain ⟨s,hrs,hs⟩ := ((eventually_ge_atTop r).and (htop.eventually (gt_mem_nhds hd))).exists
  obtain ⟨t,_,ht'⟩ := intermediate_value_Icc' hrs hf.continuousOn (show d ∈ Set.Icc (f s) (f r) from
    ⟨le_of_lt hs,ha⟩)
  exact ⟨fun i => v i + t*w i,(A.shift hw0 t).trans hv,ht'⟩

end IntegralFlow.Network

/-!
Finite-dimensional contraction with the sum of absolute errors.
-/
namespace IntegralFlow

open Filter Topology
variable {ι : Type*} [Fintype ι]

def gap (x y : ι → ℝ) := ∑ i, |x i - y i|

@[simp]
lemma gap_self (x : ι → ℝ) : gap x x = 0 := by simp [gap]

lemma coord_le (x y : ι → ℝ) (i : ι) : |x i - y i| ≤ gap x y :=
  single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma gap_eq {x y : ι → ℝ} (h : gap x y ≤ 0) : x = y := by
  funext i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((coord_le x y i).trans h))

lemma continuous_gap {X : Type*} [TopologicalSpace X] {S : Set X} {f g : X → ι → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => gap (f x) (g x)) S :=
  continuousOn_finsetSum _ fun i _ =>
    (((continuous_apply i).comp_continuousOn hf).sub
      ((continuous_apply i).comp_continuousOn hg)).abs

lemma contracts {S : Set (ι → ℝ)} (f : (ι → ℝ) → (ι → ℝ))
    (hc : ∀ x ∈ S, ∀ y ∈ S, gap (f x) (f y) ≤ gap x y) :
    ContinuousOn f S := by
  intro x hx
  apply continuousWithinAt_pi.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun y => gap y x) (𝓝[S] x) (𝓝 0) := by
    have h := continuous_gap (S := S) continuousOn_id
      (show ContinuousOn (fun _ => x) S from continuousOn_const) x hx
    simpa only [ContinuousWithinAt, id_eq, gap_self] using h
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq]
  have h := coord_le (f y) (f x) i
  have h' := hc y hy x hx
  change |f y i - f x i| ≤ gap y x
  linarith [abs_nonneg (f y i - f x i)]

/-- Compactness replaces completeness machinery for the L¹ norm. -/
theorem compact_fixed {S : Set (ι → ℝ)} (hs : IsCompact S) (hne : S.Nonempty)
    (f : (ι → ℝ) → (ι → ℝ)) (hf : Set.MapsTo f S S)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → gap (f x) (f y) < gap x y) :
    ∃ x ∈ S, x = f x := by
  have weak : ∀ x ∈ S, ∀ y ∈ S, gap (f x) (f y) ≤ gap x y := by
    intro x hx y hy
    by_cases he : x = y
    · simp [he]
    · exact (hc x hx y hy he).le
  obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn hne (continuous_gap continuousOn_id (contracts f weak))
  have h : gap x (f x) ≤ gap (f x) (f (f x)) := hmin (hf hx)
  exact ⟨x,hx,Classical.byContradiction fun hn => (hc x hx (f x) (hf hx) hn).not_ge h⟩

def simplex (ι : Type*) [Fintype ι] (d : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = d}

theorem compact_simplex (d : ℝ) : IsCompact (simplex ι d) := by
  have h : IsClosed (simplex ι d) := by
    change IsClosed (Set.Ici (0 : ι → ℝ) ∩ {x | ∑ i, x i = d})
    exact isClosed_Ici.inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => d)).of_isClosed_subset h
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  exact (single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2

theorem simplex_nonempty [Nonempty ι] {d : ℝ} (hd : 0 < d) :
    (simplex ι d).Nonempty := by
  classical
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨fun j => if i = j then d else 0,
    fun j => by dsimp only; split <;> positivity, by simp⟩

/-- At a fixed total the sum over the drop coordinates
is exactly half the distance. -/
lemma half_mass {x y : ι → ℝ} (he : ∑ i, x i = ∑ i, y i) :
    (∑ i, max (x i - y i) 0) = gap x y / 2 := by
  have eq (i : ι) : 2 * max (x i - y i) 0 = |x i - y i| + (x i - y i) := by
    rcases le_total (x i - y i) 0 with h|h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm,mul_sum]
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,he,sub_self,add_zero,gap]

lemma gap_symm (x y : ι → ℝ) : gap x y = gap y x :=
  sum_congr rfl fun i _ => abs_sub_comm (x i) (y i)

end IntegralFlow

/-!
A nonlinear flow equation with a prescribed total error.
-/
namespace IntegralFlow.Network

open Filter Topology
variable {ι : Type*} [Fintype ι] (A : Network ι)

structure Curve (d : ℝ) where
  g : ι → ℝ → ℝ
  cont : ∀ i, Continuous (g i)
  nonneg : ∀ i s, 0 ≤ g i s
  anti : ∀ i, StrictAnti (g i)
  high : ∀ i, ∃ s, d ≤ g i s
  vanishes : ∀ i, Tendsto (g i) atTop (𝓝 0)
  drop : ∀ i s t, s < t →
    2 * (g i s - g i t) < (A.e i : ℝ) * (t - s) * (g i s + g i t)
  small : A.cap univ * d^2 ≤ 4

namespace Curve

variable {A} {d : ℝ} (C : Curve A d)

def values (v : ι → ℝ) : ι → ℝ := fun i => C.g i (v i)

lemma value_mem {v : ι → ℝ} (h : ∑ i, C.values v i = d) :
    C.values v ∈ simplex ι d := ⟨fun i => C.nonneg i _, h⟩

noncomputable def rising (v w : ι → ℝ) : Finset ι := univ.filter (fun i => w i < v i)

lemma rising_mem (v w : ι → ℝ) (i : ι) :
    i ∈ rising v w ↔ w i < v i := by simp [rising]

lemma rise_nonempty {v w : ι → ℝ} (hv : ∑ i, C.values v i = d)
    (hw : ∑ i, C.values w i = d) (hne : v ≠ w) : (rising v w).Nonempty := by
  by_contra h
  have hle (i : ι) : v i ≤ w i :=
    le_of_not_gt fun ht => h ⟨i,(rising_mem _ _ _).mpr ht⟩
  have he : ∀ i ∈ univ, C.values w i = C.values v i :=
    (sum_eq_sum_iff_of_le (fun i _ => (C.anti i).antitone (hle i))).mp (hw.trans hv.symm)
  exact hne (funext fun i => (C.anti i).injective (he i (mem_univ i)).symm)

lemma rise_drop {v w : ι → ℝ} (hv : ∑ i, C.values v i = d)
    (hw : ∑ i, C.values w i = d) :
    ∑ i ∈ rising v w, 2 * (C.values w i - C.values v i) =
      gap (C.values v) (C.values w) := by
  have he : 2 * (∑ i, max (C.values w i - C.values v i) 0) =
      gap (C.values v) (C.values w) := by
    rw [half_mass (hw.trans hv.symm), gap_symm]
    ring
  rw [← mul_sum, ← he]
  refine congrArg (2 * ·) ?_
  rw [rising,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  next h => exact (max_eq_left (sub_nonneg.mpr (C.anti i h).le)).symm
  next h => exact (max_eq_right (sub_nonpos.mpr ((C.anti i).antitone (not_lt.mp h)))).symm

variable [DecidableEq ι]

/-- If there is no contraction, each sign class consumes a
definite amount of the available normalized total. -/
lemma pressure {v w : ι → ℝ} (hv : ∑ i, C.values v i = d)
    (hw : ∑ i, C.values w i = d) (hne : v ≠ w)
    (h : gap (A.L v) (A.L w) ≤ gap (C.values v) (C.values w)) :
    2 < A.cap (rising v w) *
      ∑ i ∈ rising v w, (C.values w i + C.values v i) := by
  have hne' := C.rise_nonempty hv hw hne
  have hne'' : rising v w ≠ univ := by
    obtain ⟨j,hj⟩ := C.rise_nonempty hw hv (Ne.symm hne)
    intro he
    exact (rising_mem _ _ _ |>.mp hj).not_ge
      ((rising_mem v w j).mp (by rw [he]; exact mem_univ _)).le
  let M := A.cap (rising v w) * (gap (A.L v) (A.L w) / 2)
  have hc (i : ι) (hi : i ∈ rising v w) :
      (A.e i : ℝ) * (v i - w i) ≤ M := by
    have h1 := A.positive_bound (v-w) _ hne''
      (fun j => by rw [rising_mem, Pi.sub_apply, sub_pos]) i hi
    rw [A.L_sub] at h1
    simp only [Pi.sub_apply] at h1
    rw [half_mass ((A.sum_L v).trans (A.sum_L w).symm)] at h1
    exact h1
  have h2 : gap (C.values v) (C.values w) <
      M * ∑ i ∈ rising v w, (C.values w i + C.values v i) := by
    rw [← C.rise_drop hv hw, mul_sum]
    refine sum_lt_sum_of_nonempty hne' fun i hi => ?_
    refine (C.drop i _ _ ((rising_mem _ _ _).mp hi)).trans_le ?_
    exact mul_le_mul_of_nonneg_right (hc i hi) (add_nonneg (C.nonneg i _) (C.nonneg i _))
  have h3 := h.trans_lt h2
  have hn : 0 ≤ gap (A.L v) (A.L w) := sum_nonneg fun _ _ => abs_nonneg _
  dsimp only [M] at h3
  by_contra! h4
  linarith only [h3,mul_le_mul_of_nonneg_left h4 hn]

lemma shrink {v w : ι → ℝ} (hv : ∑ i, C.values v i = d)
    (hw : ∑ i, C.values w i = d) (hne : v ≠ w) :
    gap (C.values v) (C.values w) < gap (A.L v) (A.L w) := by
  by_contra! h
  let S := rising v w
  let T := rising w v
  let f := fun i => C.values w i + C.values v i
  have hf (i : ι) : 0 ≤ f i := add_nonneg (C.nonneg i _) (C.nonneg i _)
  have hs : Disjoint S T := disjoint_left.mpr fun i hi ht =>
    ((rising_mem v w i).mp hi).not_ge ((rising_mem w v i).mp ht).le
  have h1 : 2 < A.cap S * ∑ i ∈ S, f i := C.pressure hv hw hne h
  rw [gap_symm, gap_symm (C.values v)] at h
  have h2 : 2 < A.cap T * ∑ i ∈ T, f i := by
    have h' := C.pressure hw hv hne.symm h
    simpa only [f, T, add_comm] using h'
  have h3 : A.cap S * A.cap T ≤ A.cap univ := by
    rw [cap,cap,cap,← prod_union hs,← prod_mul_prod_compl (S ∪ T) A.q]
    exact le_mul_of_one_le_right (A.cap_pos _).le (one_le_prod₀ fun i _ => A.one i)
  have h4 : (∑ i ∈ S, f i) + (∑ i ∈ T, f i) ≤ d + d := by
    rw [← sum_union hs]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)).trans_eq ?_
    dsimp only [f]
    rw [sum_add_distrib,hv,hw]
  have hp : 0 ≤ ∑ i ∈ S, f i := sum_nonneg fun i _ => hf i
  have hm : 0 ≤ ∑ i ∈ T, f i := sum_nonneg fun i _ => hf i
  have h5 : (∑ i ∈ S, f i) * (∑ i ∈ T, f i) ≤ d^2 := by
    have hsq := pow_le_pow_left₀ (add_nonneg hp hm) h4 2
    nlinarith only [hsq,sq_nonneg ((∑ i ∈ S, f i) - ∑ i ∈ T, f i)]
  have h6 := mul_le_mul h3 h5 (mul_nonneg hp hm) (A.cap_pos _).le
  have h7 := mul_lt_mul_of_pos_left h1 (show (0:ℝ)<2 by norm_num)
  have h8 := mul_lt_mul_of_pos_right h2 ((by norm_num : (0:ℝ)<2).trans h1)
  linarith only [h7,h8,h6,C.small]

end Curve
end IntegralFlow.Network

namespace IntegralFlow.Network.Curve

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Network ι} {d : ℝ} (C : Curve A d)

lemma step_bound {b x y v w : ι → ℝ} (hx : A.L v = b - x)
    (hy : A.L w = b - y) (hv : ∑ i, C.values v i = d)
    (hw : ∑ i, C.values w i = d) (hne : v ≠ w) :
    gap (C.values v) (C.values w) < gap x y := by
  have h := C.shrink hv hw hne
  rw [hx, hy] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  dsimp only [Pi.sub_apply]
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

variable [Nonempty ι]

lemma trial {b : ι → ℝ} (hd : 0 < d) (hb : ∑ i, b i = d) (x : ι → ℝ) :
    ∃ v, x ∈ simplex ι d → A.L v = b - x ∧ ∑ i, C.values v i = d := by
  by_cases h : x ∈ simplex ι d
  · have hm : ∑ i, (b - x) i = 0 := by
      simp only [Pi.sub_apply, sum_sub_distrib, hb, h.2, sub_self]
    obtain ⟨v,hv⟩ := A.slice hm hd C.g C.cont C.nonneg C.high C.vanishes
    exact ⟨v, fun _ => hv⟩
  · exact ⟨0,fun hx => (h hx).elim⟩

theorem solve {b : ι → ℝ} (hd : 0 < d) (hb : ∑ i, b i = d) :
    ∃ v, A.L v + C.values v = b := by
  choose V hV using C.trial hd hb
  have hmap : Set.MapsTo (fun x => C.values (V x)) (simplex ι d) (simplex ι d) :=
    fun x hx => C.value_mem (hV x hx).2
  have hcontr : ∀ x ∈ simplex ι d, ∀ y ∈ simplex ι d,
      x ≠ y → gap (C.values (V x)) (C.values (V y)) < gap x y := by
    intro x hx y hy hne
    apply C.step_bound (hV x hx).1 (hV y hy).1 (hV x hx).2 (hV y hy).2
    intro he
    have h : b - x = b - y := (hV x hx).1.symm.trans ((congrArg A.L he).trans (hV y hy).1)
    exact hne (sub_right_injective h)
  obtain ⟨x,hx,he⟩ := compact_fixed (compact_simplex d) (simplex_nonempty hd) _ hmap hcontr
  refine ⟨V x,?_⟩
  change x = C.values (V x) at he
  rw [(hV x hx).1, ← he, sub_add_cancel]

omit [Nonempty ι] [DecidableEq ι] in
lemma total {b v : ι → ℝ} (hb : ∑ i, b i = d) (hv : A.L v + C.values v = b) :
    ∑ i, C.values v i = d := by
  rw [← hv] at hb
  simpa only [Pi.add_apply, sum_add_distrib, A.sum_L, zero_add] using hb

omit [Nonempty ι] in
theorem injective_at {b v w : ι → ℝ} (hb : ∑ i, b i = d)
    (hv : A.L v + C.values v = b) (hw : A.L w + C.values w = b) : v = w := by
  by_contra hne
  exact (C.step_bound (eq_sub_of_add_eq hv) (eq_sub_of_add_eq hw)
    (C.total hb hv) (C.total hb hw) hne).false

/-- Unique inversion of the perturbed directed Laplacian at a fixed positive total. -/
theorem inversion {b : ι → ℝ} (hd : 0 < d) (hb : ∑ i, b i = d) :
    ∃! v, A.L v + C.values v = b := by
  obtain ⟨v,hv⟩ := C.solve hd hb
  exact ⟨v,hv,fun _ hw => C.injective_at hb hw hv⟩

end IntegralFlow.Network.Curve

/-!
Logarithms of reversed polynomials close to the leading term.
The positive constant coefficient guarantees strict monotonicity.
-/
namespace IntegralFlow
open Filter Topology Real

structure Row (n : ℕ) where
  c : ℕ → ℝ
  degree : 0 < n
  nonneg : ∀ j ∈ Icc 1 n, 0 ≤ c j
  last : 0 < c n

namespace Row

variable {n : ℕ} (P : Row n)

noncomputable def remainder (t : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 n, P.c j * exp (-(j : ℝ) * t)

noncomputable def cost (t : ℝ) : ℝ := log (1 + P.remainder t)

include P in
lemma mem : n ∈ Icc 1 n := mem_Icc.mpr ⟨P.degree,le_rfl⟩

lemma term_nonneg (t : ℝ) (j : ℕ) (hj : j ∈ Icc 1 n) :
    0 ≤ P.c j * exp (-(j : ℝ) * t) :=
  mul_nonneg (P.nonneg j hj) (exp_pos _).le

lemma rem_nonneg (t : ℝ) : 0 ≤ P.remainder t :=
  sum_nonneg (P.term_nonneg t)

lemma pos (t : ℝ) : 0 < 1 + P.remainder t := by linarith [P.rem_nonneg t]

lemma cost_nonneg (t : ℝ) : 0 ≤ P.cost t :=
  log_nonneg (by linarith [P.rem_nonneg t])

lemma cost_cont : Continuous P.cost := by
  unfold cost remainder
  exact Continuous.log (by fun_prop) (fun t => (P.pos t).ne')

lemma cost_anti : StrictAnti P.cost := by
  intro s t h
  apply log_lt_log (P.pos t)
  refine add_lt_add_right ?_ _
  refine sum_lt_sum (fun j hj => ?_) ⟨n,P.mem,?_⟩
  · have hn : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr hn.le))) (P.nonneg _ hj)
  · have hn : (0:ℝ) < n := by exact_mod_cast P.degree
    exact mul_lt_mul_of_pos_left
      (exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_neg_of_pos hn))) P.last

lemma cost_high (d : ℝ) : ∃ t, d ≤ P.cost t := by
  let t := (d - log (P.c n)) / (-(n:ℝ))
  have hn : (0:ℝ) < n := by exact_mod_cast P.degree
  have h : P.c n * exp (-(n:ℝ)*t) ≤ P.remainder t :=
    single_le_sum (f := fun j => P.c j * exp (-(j:ℝ)*t)) (P.term_nonneg t) P.mem
  have h1 : P.c n * exp (-(n:ℝ)*t) = exp d := by
    dsimp only [t]
    rw [mul_div_cancel₀ _ (neg_ne_zero.mpr hn.ne'), exp_sub, exp_log P.last,
      mul_div_cancel₀ _ P.last.ne']
  rw [h1] at h
  exact ⟨t,(le_log_iff_exp_le (P.pos t)).mpr (by linarith)⟩

lemma tends : Tendsto P.cost atTop (𝓝 0) := by
  have hr : Tendsto P.remainder atTop (𝓝 0) := by
    have hi (j : ℕ) (hj : j ∈ Icc 1 n) :
        Tendsto (fun t : ℝ => P.c j * exp (-(j:ℝ)*t)) atTop (𝓝 0) := by
      have hn : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
      have h : Tendsto (fun t : ℝ => -(j:ℝ)*t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hn)
      simpa using (tendsto_exp_atBot.comp h).const_mul (P.c j)
    simpa only [sum_const_zero] using! tendsto_finsetSum _ hi
  have h := (hr.const_add 1).log (by norm_num)
  simpa only [add_zero, log_one] using! h

/-- The logarithmic mean is bounded by the arithmetic mean. -/
lemma log_mean {x : ℝ} (hx : 1 ≤ x) : 2 * (x - 1) ≤ log x * (x + 1) := by
  let f := fun y : ℝ => log y * (y+1) - 2 * (y-1)
  have hd (y : ℝ) (hy : y ∈ Set.Ici (1:ℝ)) :
      HasDerivAt f (y⁻¹ * (y+1) + log y * 1 - 2 * 1) y := by
    have hp : 0 < y := one_pos.trans_le hy
    exact ((hasDerivAt_log hp.ne').mul ((hasDerivAt_id' y).add_const 1)).sub
      (((hasDerivAt_id' y).sub_const 1).const_mul 2)
  have hmono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hp : 0 < y := one_pos.trans_le (show 1 ≤ y from interior_subset hy)
    linarith [one_sub_inv_le_log_of_pos hp,inv_mul_cancel₀ hp.ne']
  have ht := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f,log_one,sub_self,mul_zero,zero_mul] at ht
  linarith

lemma secant {a b D : ℝ} (hb : 0 < b) (ha : b < a) (h : a < exp D * b) :
    2 * (a-b) < D * (a+b) := by
  have hc := log_mean ((one_le_div hb).mpr ha.le)
  have hl := (log_lt_iff_lt_exp (div_pos (hb.trans ha) hb)).mpr ((div_lt_iff₀ hb).mpr h)
  have ha0 := hb.trans ha
  have he := hc.trans_lt (mul_lt_mul_of_pos_right hl (by positivity))
  have hn := mul_lt_mul_of_pos_right he hb
  rw [mul_assoc,mul_assoc,sub_mul,add_mul,div_mul_cancel₀ _ hb.ne',one_mul] at hn
  exact hn

lemma rem_pos (s : ℝ) : 0 < P.remainder s := by
  exact sum_pos' (P.term_nonneg s) ⟨n,P.mem,mul_pos P.last (exp_pos _)⟩

lemma rem_ratio {s t : ℝ} (hst : s < t) :
    P.remainder s ≤ exp ((n:ℝ)*(t-s)) * P.remainder t := by
  rw [remainder,remainder,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_left_comm (exp _) (P.c _), ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (P.nonneg j hj)
  have hjn : (j:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hj).2
  linarith [mul_le_mul_of_nonneg_right hjn (sub_nonneg.mpr hst.le)]

lemma drop (s t : ℝ) (hst : s < t) :
    2 * (P.cost s - P.cost t) < (n:ℝ) * (t-s) * (P.cost s + P.cost t) := by
  have hp := P.rem_pos t
  have hd : 1 < exp ((n:ℝ)*(t-s)) :=
    one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr P.degree) (sub_pos.mpr hst))
  have ha := one_add_mul_self_lt_rpow_one_add (by linarith : -1 ≤ P.remainder t) hp.ne' hd
  have hb := (add_le_add_right (P.rem_ratio hst) 1).trans_lt ha
  apply secant (log_pos (lt_add_of_pos_right _ hp)) (P.cost_anti hst)
  have hr := log_lt_log (P.pos s) hb
  rw [log_rpow (P.pos t)] at hr
  exact hr

def poly (x : ℝ) : ℝ :=
  x^n + ∑ j ∈ Icc 1 n, P.c j * x^(n-j)

lemma exp_identity (s : ℝ) :
    exp ((n:ℝ) * s + P.cost s) = P.poly (exp s) := by
  rw [exp_add, cost, exp_log (P.pos s), mul_add, mul_one, poly, exp_nat_mul,
    remainder, mul_sum]
  refine congrArg ((exp s)^n + ·) (sum_congr rfl fun j hj => ?_)
  rw [mul_left_comm, ← exp_nat_mul, ← exp_add, ← exp_nat_mul, Nat.cast_sub (mem_Icc.mp hj).2]
  ring_nf

end Row
end IntegralFlow

namespace IntegralFlow.Network
open Real

variable {ι : Type*} [Fintype ι] (A : Network ι)
  (P : ∀ i, Row (A.e i)) (r : ι → ℝ)

noncomputable def response {d : ℝ} (hd : A.cap univ * d^2 ≤ 4) :
    Curve A d where
  g i := (P i).cost
  cont i := (P i).cost_cont
  nonneg i := (P i).cost_nonneg
  anti i := (P i).cost_anti
  high i := (P i).cost_high d
  vanishes i := (P i).tends
  drop i := (P i).drop
  small := hd

def equations (x : ι → ℝ) : Prop :=
  ∀ i, (P i).poly (x i) = r i * ∏ j, x j ^ A.m i j

lemma equation_iff {d : ℝ} (hd : A.cap univ * d^2 ≤ 4)
    (hr : ∀ i, 0 < r i) (v : ι → ℝ) :
    A.L v + (A.response P hd).values v = (fun i => log (r i)) ↔
      A.equations P r (fun i => exp (v i)) := by
  rw [funext_iff]
  unfold equations
  refine forall_congr' fun i => ?_
  change (A.e i : ℝ) * v i - (∑ j, (A.m i j : ℝ) * v j) + (P i).cost (v i) = log (r i) ↔ _
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, ← exp_eq_exp, Row.exp_identity,
    exp_add, exp_log (hr i), exp_sum]
  simp only [exp_nat_mul]

variable [DecidableEq ι] [Nonempty ι]

/-- Every permitted ratio yields one positive root. -/
theorem unique_root (hr : ∀ i, 0 < r i) (hl : 1 < ∏ i, r i)
    (hu : A.cap univ * (log (∏ i, r i))^2 ≤ 4) :
    ∃! x : ι → ℝ, (∀ i, 0 < x i) ∧ A.equations P r x := by
  have hd := hu
  have hb : ∑ i, log (r i) = log (∏ i, r i) := (log_prod (fun i _ => (hr i).ne')).symm
  obtain ⟨v,hv,huniq⟩ := (A.response P hd).inversion (log_pos hl)
    (b := fun i => log (r i)) hb
  refine ⟨fun i => exp (v i), ⟨fun i => exp_pos _,(A.equation_iff P r hd hr v).mp hv⟩, ?_⟩
  rintro y ⟨hy,he⟩
  have hrw : (fun i => exp (log (y i))) = y := funext fun i => exp_log (hy i)
  have he' : (fun i => log (y i)) = v := by
    apply huniq
    rw [A.equation_iff P r hd hr,hrw]
    exact he
  rw [← he']
  exact hrw.symm

end IntegralFlow.Network

namespace IntegralFlow

noncomputable def normalize {n : ℕ} (a : ℕ → ℝ) (hn : 0 < n) (ha : ∀ j ≤ n, 0 ≤ a j)
    (h₀ : 0 < a 0) (ht : 0 < a n) : Row n where
  c j := a (n-j) / a n
  degree := hn
  nonneg j _ := div_nonneg (ha _ (Nat.sub_le n j)) ht.le
  last := by rw [Nat.sub_self]; exact div_pos h₀ ht

lemma normalize_spec {n : ℕ} (a : ℕ → ℝ) (hn : 0 < n) (ha : ∀ j ≤ n, 0 ≤ a j)
    (h₀ : 0 < a 0) (ht : 0 < a n) (x : ℝ) :
    a n * (normalize a hn ha h₀ ht).poly x =
      ∑ j ∈ range (n+1), a j * x^j := by
  have h : insert 0 (Icc 1 n) = Icc 0 n := by
    ext i
    rw [mem_insert, mem_Icc, mem_Icc]
    omega
  rw [← sum_range_reflect (fun j => a j * x^j) (n+1),
    Nat.range_succ_eq_Icc_zero, ← h, sum_insert (by simp)]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Row.poly, mul_add, mul_sum]
  refine congrArg (a n * x^n + ·) (sum_congr rfl fun j _ => ?_)
  change a n * (a (n-j) / a n * x^(n-j)) = _
  rw [← mul_assoc, mul_div_cancel₀ _ ht.ne']

/-- Unique positive root of a family of balanced polynomial systems. -/
theorem unique_positive : (by
  classical
  exact
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (e : ι → ℕ) (m : ι → ι → ℕ),
      (∀ i, 0 < e i) → (∀ j, ∑ i, m i j = e j) →
      (∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
        ∃ j ∈ S, ∃ i ∉ S, 0 < m i j) →
      ∀ q : ι → ℝ, (∀ j, 1 ≤ q j) →
      (∀ i j, i ≠ j → 0 < m i j → (e j : ℝ) ≤ q j * m i j) →
      ∀ (a : ι → ℕ → ℝ) (u : ι → ℝ), (∀ i, ∀ j ≤ e i, 0 ≤ a i j) →
        (∀ i, 0 < a i 0) → (∀ i, 0 < a i (e i)) → (∀ i, 0 < u i) →
        let R := ∏ i, u i / a i (e i)
        1 < R → (∏ i, q i) * (Real.log R)^2 ≤ 4 →
        ∃! x : ι → ℝ, (∀ i, 0 < x i) ∧
          ∀ i, (∑ j ∈ Finset.range (e i + 1), a i j * x i ^ j) =
            u i * ∏ j, x j ^ m i j) := by
  classical
  intro ι _ _ e m he hc hs q hq hq' a u ha h0 ht hu R hl hr
  let A : Network ι := ⟨e,m,he,hc,hs,q,hq,hq'⟩
  let P := fun i => normalize (a i) (he i) (ha i) (h0 i) (ht i)
  let r := fun i => u i / a i (e i)
  have h := A.unique_root P r (fun i => div_pos (hu i) (ht i)) hl hr
  have eq (x : ι → ℝ) : A.equations P r x ↔
      ∀ i, (∑ j ∈ range (e i + 1), a i j * x i ^ j) = u i * ∏ j, x j ^ m i j := by
    unfold Network.equations
    refine forall_congr' fun i => ?_
    rw [← normalize_spec (a i) (he i) (ha i) (h0 i) (ht i)]
    have hdiv : a i (e i) * r i = u i := mul_div_cancel₀ _ (ht i).ne'
    rw [← mul_right_inj' (ht i).ne', ← mul_assoc, hdiv]
  obtain ⟨v,⟨hv,hq⟩,ho⟩ := h
  exact ⟨v,⟨hv,(eq v).mp hq⟩,fun w hw => ho w ⟨hw.1,(eq w).mpr hw.2⟩⟩

end IntegralFlow

theorem Conjectures.Oeis.A245211CoupledRoots : (by
  classical
  exact
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (e : ι → ℕ) (m : ι → ι → ℕ),
      (∀ i, 0 < e i) → (∀ j, ∑ i, m i j = e j) →
      (∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
        ∃ j ∈ S, ∃ i ∉ S, 0 < m i j) →
      ∀ q : ι → ℝ, (∀ j, 1 ≤ q j) →
      (∀ i j, i ≠ j → 0 < m i j → (e j : ℝ) ≤ q j * m i j) →
      ∀ (a : ι → ℕ → ℝ) (u : ι → ℝ), (∀ i, ∀ j ≤ e i, 0 ≤ a i j) →
        (∀ i, 0 < a i 0) → (∀ i, 0 < a i (e i)) → (∀ i, 0 < u i) →
        let R := ∏ i, u i / a i (e i)
        1 < R → (∏ i, q i) * (Real.log R)^2 ≤ 4 →
        ∃! x : ι → ℝ, (∀ i, 0 < x i) ∧
          ∀ i, (∑ j ∈ Finset.range (e i + 1), a i j * x i ^ j) =
            u i * ∏ j, x j ^ m i j) :=
  IntegralFlow.unique_positive
