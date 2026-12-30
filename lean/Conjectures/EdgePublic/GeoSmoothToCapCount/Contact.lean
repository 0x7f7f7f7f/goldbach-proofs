import Mathlib
import Conjectures.EdgePublic.GeoLogarithmicCriticalCount.SphereMeasure

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}

def K (s r : ℝ) : ℝ :=
  if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
def pair (s : ℝ) (x : Fin N → S d) (i j : Fin N) : ℝ :=
  if i = j then 0 else K s (dist (x i) (x j))
def energy (s : ℝ) (x : Fin N → S d) : ℝ := ∑ i, ∑ j, pair s x i j
def Opt (s : ℝ) (x : Fin N → S d) : Prop :=
  (0 ≤ s → Function.Injective x) ∧
  ∀ y : Fin N → S d, (0 ≤ s → Function.Injective y) → energy s x ≤ energy s y
def row (s : ℝ) (x : Fin N → S d) (i : Fin N) (z : S d) :=
  ∑ j ∈ Finset.univ.erase i, K s (dist z (x j))

lemma rowsum (i : Fin N) : ∑ j, pair s x i j = row s x i (x i) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have he : pair s x i i = 0 := by simp [pair]
  rw [he,add_zero]
  exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1.symm

lemma contact (ho : Opt s x) (i : Fin N) (z : S d)
    (hz : 0 ≤ s → ∀ j, j ≠ i → x j ≠ z) :
    row s x i (x i) ≤ row s x i z := by
  let y := Function.update x i z
  have he : y i = z := Function.update_self i z x
  have he' {j} (hj : j ≠ i) : y j = x j := Function.update_of_ne hj _ _
  have ha : 0 ≤ s → Function.Injective y := by
    intro hs j k e
    by_cases hj : j = i
    · by_contra hne
      subst j
      exact hz hs _ (Ne.symm hne) ((he' (Ne.symm hne)).symm.trans (e.symm.trans he))
    by_cases hk : k = i
    · subst k
      exact (hz hs _ hj ((he' hj).symm.trans (e.trans he))).elim
    exact ho.1 hs ((he' hj).symm.trans (e.trans (he' hk)))
  have h := sub_nonneg.mpr (ho.2 y ha)
  unfold energy at h
  rw [← Finset.sum_sub_distrib,← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    rowsum, rowsum,he] at h
  have hr : row s y i z = row s x i z := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [he' (Finset.mem_erase.mp hj).1]
  rw [hr] at h
  have hh : ∑ j ∈ Finset.univ.erase i, ((∑ k, pair s y j k) - ∑ k, pair s x j k) =
      row s x i z - row s x i (x i) := by
    rw [row,row,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [pair,hj',he,he' hj',dist_comm]
    · intro k _ hk; simp [pair,he' hj',he' hk]
    simp
  rw [hh] at h
  linarith

lemma Kneg (hs : s < 0) (r : ℝ) : K s r = -(r^(-s)) := by
  simp [K,hs.ne,not_lt.mpr hs.le]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}

lemma no_cusp (hp : p < 2) (F : ℝ → ℝ) (hf : ContDiffAt ℝ 2 F 0)
    (hm : ∀ t : ℝ, F 0 ≤ F t) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → F 0 + t^p ≤ F t) :
    False := by
  have h0 := IsLocalMin.deriv_eq_zero (show IsLocalMin F 0 from Eventually.of_forall hm)
  obtain ⟨K,U,hU,hk⟩ := (hf.derivWithin (m := 1) (by norm_num)).exists_lipschitzOnWith
  have ht : ContinuousAt (fun x : ℝ => (K:ℝ)*x^(2-p)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith)))
  have hr := ht.eventually (gt_mem_nhds (show (K:ℝ)*(0:ℝ)^(2-p) < 1 by
    rw [Real.zero_rpow (by linarith),mul_zero]; norm_num))
  obtain ⟨r,hpos,hgood⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by norm_num)).and ((eventually_mem_set.mpr hU).and hr))
  let t := min (r / 2) 1
  have hpt : 0 < t := by unfold t; positivity
  have hlt : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hg {x : ℝ} (hx : x ∈ Set.Icc 0 t) := hgood (show dist x 0 < r by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]; exact hx.2.trans_lt hlt)
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope F hpt
    (fun _ hx => (hg hx).1.continuousAt.continuousWithinAt)
    (fun _ hx => ((hg (Set.Ioo_subset_Icc_self hx)).1.differentiableAt
      (by norm_num)).differentiableWithinAt)
  have hb := hk.dist_le_mul c (hg (Set.Ioo_subset_Icc_self hc)).2.1 0 (mem_of_mem_nhds hU)
  rw [h0,he,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,sub_zero,abs_of_pos hc.1] at hb
  have hu := (div_le_iff₀ hpt).mp ((le_abs_self _).trans
    (hb.trans (mul_le_mul_of_nonneg_left hc.2.le K.coe_nonneg)))
  have ha : (K:ℝ)*t^(2-p) < 1 := (hg (Set.right_mem_Icc.mpr hpt.le)).2.2
  rw [Real.rpow_sub hpt,Real.rpow_two,← mul_div_assoc,div_lt_one (by positivity)] at ha
  nlinarith only [ha,hu,h t hpt (min_le_right _ _)]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}

lemma unit (z : S d) : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property

lemma tangent_exists (hd : 2 ≤ d) (z : S d) :
    ∃ u : E d, ‖u‖ = 1 ∧ ⟪z.val,u⟫ = 0 := by
  let j : Fin (d+1) := ⟨1,by omega⟩
  have hj : j ≠ 0 := by simp [j,Fin.ext_iff]
  let v : E d := EuclideanSpace.single j 1
  refine ⟨householderIso z v, by simp [v], ?_⟩
  rw [← householderIso_apply_e0 z,LinearIsometryEquiv.inner_map_map]
  simp [e0,v,EuclideanSpace.inner_single_left,hj.symm]

def u₁ (t : ℝ) := (1-t^2) / (1+t^2)
def u₂ (t : ℝ) := 2*t / (1+t^2)

lemma uv (t : ℝ) : (u₁ t)^2 + (u₂ t)^2 = 1 := by
  unfold u₁ u₂
  field_simp
  ring

lemma sphere_path (hd : 2 ≤ d) (z : S d) : ∃ g : ℝ → S d, g 0 = z ∧
    ContDiff ℝ 2 (fun t => (g t).val) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ dist (g t) z := by
  obtain ⟨u,hu,hzu⟩ := tangent_exists hd z
  let f (t : ℝ) : E d := u₁ t • z.val + u₂ t • u
  have hf (t : ℝ) : f t ∈ Metric.sphere (0 : E d) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have h : ‖f t‖ ^ 2 = 1 := by
      unfold f
      rw [norm_add_sq_real, real_inner_smul_left,real_inner_smul_right,
        hzu,norm_smul,norm_smul,unit,hu,Real.norm_eq_abs,Real.norm_eq_abs,
        mul_one,mul_one,sq_abs,sq_abs]
      linarith [uv t]
    nlinarith [norm_nonneg (f t)]
  refine ⟨fun t => ⟨f t,hf t⟩,Subtype.ext ?_,?_,?_⟩
  · simp [f,u₁,u₂]
  · change ContDiff ℝ 2 f
    unfold f u₁ u₂
    fun_prop (disch := intros; positivity)
  intro t ht h1
  change t ≤ dist (f t) z.val
  have he : dist (f t) z.val ^ 2 = 2-2*u₁ t := by
    rw [dist_eq_norm,norm_sub_sq_real,mem_sphere_zero_iff_norm.mp (hf t),unit]
    unfold f
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_comm z.val u,hzu,unit]
    ring
  have hlow : t^2 ≤ 2-2*u₁ t := by
    unfold u₁
    field_simp
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t^2 by nlinarith)]
  nlinarith [dist_nonneg (x := f t) (y := z.val)]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}

lemma no_repeat (hd : 2 ≤ d) (hp : -2 < s) (ho : Opt s x) :
    Function.Injective x := by
  classical
  by_cases hs : 0 ≤ s
  · exact ho.1 hs
  have hneg := not_le.mp hs
  have hpos : 0 < -s := neg_pos.mpr hneg
  intro i j e
  by_contra hne
  obtain ⟨g,h0,hg,hg'⟩ := sphere_path hd (x i)
  let U := Finset.univ.erase i
  let D := U.filter fun k => x k = x i
  let B := U.filter fun k => x k ≠ x i
  let F (t : ℝ) := ∑ k ∈ B, -(dist (g t) (x k))^(-s)
  have hF : ContDiffAt ℝ 2 F 0 := by
    unfold F
    apply ContDiffAt.sum
    intro k hk
    have hh := (Finset.mem_filter.mp hk).2
    have hd' : ContDiffAt ℝ 2 (fun t => dist (g t) (x k)) 0 :=
      hg.contDiffAt.dist ℝ contDiffAt_const (by
        rw [h0]
        exact fun h => hh (Subtype.ext h.symm))
    exact (hd'.rpow_const_of_ne (by simp [h0,Ne.symm hh])).neg
  have hr (t : ℝ) : row s x i (g t) = F t - D.card * dist (g t) (x i)^(-s) := by
    rw [row, ← Finset.sum_filter_add_sum_filter_not (s := U) (fun k => x k = x i)]
    simp only [Kneg hneg]
    have he : (∑ k ∈ D, -(dist (g t) (x k))^(-s)) = -(D.card * dist (g t) (x i)^(-s)) := by
      calc
        _ = ∑ _ ∈ D, -(dist (g t) (x i))^(-s) := Finset.sum_congr rfl
          (fun k hk => by rw [(Finset.mem_filter.mp hk).2])
        _ = _ := by simp
    rw [he]
    exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm
  have hu : (1 : ℝ) ≤ D.card := by
    have hj : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨Ne.symm hne,Finset.mem_univ _⟩,e.symm⟩
    exact_mod_cast (show 1 ≤ D.card from Finset.card_pos.mpr ⟨j,hj⟩)
  have hh (t : ℝ) : F 0 + dist (g t) (x i)^(-s) ≤ F t := by
    have h := contact ho i (g t) (fun h => (hs h).elim)
    have hz := hr 0
    rw [h0,dist_self,Real.zero_rpow hpos.ne',mul_zero,sub_zero] at hz
    rw [hz,hr] at h
    have hm := mul_le_mul_of_nonneg_right hu
      (Real.rpow_nonneg (dist_nonneg (x := g t) (y := x i)) (-s))
    linarith
  apply no_cusp (show -s < 2 by linarith) F hF
  · intro t
    exact le_trans (le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg _)) (hh t)
  intro t ht ht'
  exact (add_le_add_right (Real.rpow_le_rpow ht.le (hg' t ht ht') hpos.le) _).trans (hh t)
end CapScale
end
