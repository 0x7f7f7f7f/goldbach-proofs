import Conjectures.Bsd.W28P709RoomTask.RoomLift.Variation

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09, covariance induction, secants, center laws, deletion and spread volume. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion
open Conjectures.Bsd.SeedC03 (HMat QMat QCol)

namespace Conjectures.Bsd.SpineP677.C09

open Filter
open scoped Topology Classical Quaternion
variable {ι : Type} [Finite ι]

/-- Entry and trace formulas for the finite support matrices used by the spine. -/
lemma pivot_col (D : HMat ι) (i j : ι) :
    (D.mat * QMat.unitCol i) j () = D j i := by
  let := Fintype.ofFinite ι
  simp [QMat.unitCol, QMat.single_apply, QMat.mul_apply, finsum_eq_sum_of_fintype, mul_ite]

lemma pivot_quad (D : HMat ι) (i : ι) :
    D.quad (QMat.unitCol i) = D.diagonal i := by
  let := Fintype.ofFinite ι
  rw [HMat.quad, QMat.mul_assoc, QMat.tr_fintype, Fintype.sum_unique]
  simp [QMat.mul_apply, QMat.unitCol, QMat.single_apply, HMat.diagonal,
    finsum_eq_sum_of_fintype, apply_ite star, ite_mul, mul_ite]

lemma pivot_nonneg {D : HMat ι} (h : 0 ≤ D) (i : ι) : 0 ≤ D.diagonal i :=
  pivot_quad D i ▸ HMat.quad_nonneg h (QMat.unitCol i)

lemma trace_nonneg {D : HMat ι} (h : 0 ≤ D) : 0 ≤ D.tr := by
  let := Fintype.ofFinite ι
  rw [HMat.tr, QMat.tr_fintype]
  exact Finset.sum_nonneg fun i _ => pivot_nonneg h i

lemma col_diag (v : QCol ι) (i : ι) : v.cov.diagonal i = ‖v i ()‖ ^ 2 := by
  simp [HMat.diagonal, QMat.mul_apply, finsum_eq_sum_of_fintype,
    Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, pow_two]

@[simp] lemma trace_col (v : QCol ι) : v.cov.tr = ∑ᶠ i, ‖v i ()‖ ^ 2 := by
  exact finsum_congr (col_diag v)

@[simp] lemma trace_add (A B : HMat ι) : (A + B).tr = A.tr + B.tr := by
  simp [HMat.tr]

@[simp] lemma trace_zero : (0 : HMat ι).tr = 0 := by simp [HMat.tr]

@[simp] lemma trace_smul (t : ℝ) (A : HMat ι) : (t • A).tr = t * A.tr := by
  simp [HMat.tr]

@[simp] lemma zero_col_cov : (0 : QCol ι).cov = 0 := by apply HMat.ext; simp

lemma col_positive (v : QCol ι) : 0 ≤ v.cov := by
  apply HMat.nonneg_iff.mpr
  intro x
  let z := x.adj * v
  have e : v.cov.quad x = (z * z.adj).tr := by
    simp [HMat.quad, z, QMat.mul_assoc]
  rw [e]
  change 0 ≤ (z.cov : HMat Unit).tr
  rw [trace_col, finsum_eq_sum_of_fintype, Fintype.sum_unique]
  exact sq_nonneg _

lemma trace_col_pos {v : QCol ι} (h : v ≠ 0) : 0 < ∑ᶠ i, ‖v i ()‖ ^ 2 := by
  let := Fintype.ofFinite ι
  have hv : ∃ i, v i () ≠ 0 := by
    by_contra! h0
    exact h (by apply QMat.ext; rintro i ⟨⟩; exact h0 i)
  obtain ⟨i, hi⟩ := hv
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩

lemma pull_nonnegative {D : HMat ι} (h : 0 ≤ D) (M : QMat ι ι) :
    0 ≤ D.pull M := by
  apply HMat.nonneg_iff.mpr
  intro x
  simpa [HMat.quad, QMat.mul_assoc] using HMat.quad_nonneg h (M * x)

/-- A single elimination step expressed by a congruence, valid even for a zero pivot. -/
lemma pivot_update (D : HMat ι) (i : ι) (t : ℝ) :
    let e := QMat.unitCol i
    let v := D.mat * e
    D.pull (1 - t • (e * v.adj)) = D + (t ^ 2 * D.diagonal i - 2 * t) • v.cov := by
  intro e v
  have h₀ : e.adj * v = D.diagonal i • (1 : QMat Unit Unit) := by
    apply QMat.ext
    rintro ⟨⟩ ⟨⟩
    let := Fintype.ofFinite ι
    simp [v, e, QMat.mul_apply, QMat.one_apply, QMat.unitCol, QMat.single_apply,
      apply_ite star, ite_mul, mul_ite, finsum_eq_sum_of_fintype,
      ← Quaternion.coe_mul_eq_smul]
  have hx : D.mat * (e * v.adj) = v * v.adj := (QMat.mul_assoc ..).symm
  have hy : (e * v.adj).adj * D.mat = v * v.adj := by
    simpa [D.adj_mat] using congrArg QMat.adj hx
  have hz : (e * v.adj).adj * (v * v.adj) = D.diagonal i • (v * v.adj) := by
    rw [QMat.adj_mul, QMat.adj_adj, QMat.mul_assoc, ← QMat.mul_assoc e.adj v,
      h₀, QMat.smul_mul, QMat.one_mul, QMat.mul_smul]
  apply HMat.ext
  rw [HMat.mat_pull, QMat.mul_assoc, QMat.adj_sub, QMat.adj_one, QMat.adj_smul,
    QMat.mul_sub, QMat.mul_one, QMat.mul_smul, hx, QMat.sub_mul, QMat.one_mul,
    QMat.smul_mul, QMat.mul_sub, hy, QMat.mul_smul, hz, HMat.mat_add, HMat.mat_smul,
    HMat.mat_cov]
  simp only [sub_smul, pow_two, mul_smul, two_smul, smul_sub]
  abel

lemma zero_pivot {D : HMat ι} (h : 0 ≤ D) (i : ι) (hi : D.diagonal i = 0) :
    ∀ j, D j i = 0 := by
  intro j
  by_contra hji
  have hp : 0 < ‖D j i‖ ^ 2 := by exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hji)
  let t := (D.diagonal j + 1) / (‖D j i‖ ^ 2)
  have h' := pull_nonnegative h (1 - t •
    (QMat.unitCol i * (D.mat * QMat.unitCol i).adj))
  rw [pivot_update] at h'
  have hv := HMat.quad_nonneg h' (QMat.unitCol j)
  rw [HMat.add_quad, HMat.smul_quad, pivot_quad, pivot_quad, col_diag, pivot_col, hi] at hv
  have ht : t * ‖D j i‖ ^ 2 = D.diagonal j + 1 := div_mul_cancel₀ _ hp.ne'
  nlinarith [pivot_nonneg h j]

lemma pivot_sub {D : HMat ι} (h : 0 ≤ D) (i : ι) (hi : 0 < D.diagonal i) :
    let v := D.mat * QMat.unitCol i
    let w := (Real.sqrt (D.diagonal i))⁻¹ • v
    0 ≤ D - w.cov ∧ ∀ j, (D - w.cov) j i = 0 := by
  intro v w
  have hw : w.cov = (D.diagonal i)⁻¹ • v.cov := by
    apply HMat.ext
    simp only [w, HMat.mat_cov, QMat.adj_smul, QMat.smul_mul, QMat.mul_smul,
      smul_smul, ← pow_two, inv_pow, Real.sq_sqrt hi.le, HMat.mat_smul]
  rw [hw]
  constructor
  · have hv := pull_nonnegative h (1 - (D.diagonal i)⁻¹ • (QMat.unitCol i * v.adj))
    rw [pivot_update] at hv
    have hs : (D.diagonal i)⁻¹ ^ 2 * D.diagonal i - 2 * (D.diagonal i)⁻¹ =
        -(D.diagonal i)⁻¹ := by field_simp; ring
    rw [hs, neg_smul, ← sub_eq_add_neg] at hv
    exact hv
  · intro j
    change D j i - (D.diagonal i)⁻¹ • (v * v.adj) j i = 0
    rw [QMat.mul_apply, finsum_eq_sum_of_fintype, Fintype.sum_unique, QMat.adj_apply]
    change D j i - (D.diagonal i)⁻¹ • (v j () * star (v i ())) = 0
    simp only [v, pivot_col, HMat.star_apply]
    rw [← D.coe_diagonal i, Quaternion.mul_coe_eq_smul, inv_smul_smul₀ hi.ne', sub_self]

/-- Finite rank-one decomposition by induction over the remaining columns. -/
lemma nonneg_cov_induction (P : HMat ι → Prop) (base : P 0)
    (step : ∀ D, 0 ≤ D → P D → ∀ v : QCol ι, P (D + v.cov))
    {D : HMat ι} (h : 0 ≤ D) : P D := by
  let := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι) (E : HMat ι), 0 ≤ E → (∀ i, i ∉ s → ∀ j, E j i = 0) →
      P E from this Finset.univ D h (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro E _ hs
    have hz : E = 0 := HMat.ext_apply fun i j => hs j (by simp) i
    rwa [hz]
  | @insert i s his ih =>
    intro E he hs
    rcases (pivot_nonneg he i).eq_or_lt with hz|hp
    · apply ih E he
      intro k hk
      by_cases hi : k = i
      · subst k; exact zero_pivot he i hz.symm
      exact hs k (by simp [hi,hk])
    let v := E.mat * QMat.unitCol i
    let w := (Real.sqrt (E.diagonal i))⁻¹ • v
    obtain ⟨hn, hcol⟩ := pivot_sub he i hp
    have hnext : P (E - w.cov) := by
      apply ih _ hn
      intro k hk j
      by_cases hi : k = i
      · subst k; exact hcol j
      have hh := hs k (by simp [hi,hk])
      have hki : E k i = 0 := by rw [← E.star_apply, hh, star_zero]
      have hw : w k () = 0 := by simp only [w, v, QMat.smul_apply, pivot_col, hki, smul_zero]
      simp [QMat.mul_apply, finsum_eq_sum_of_fintype, hh, hw]
    simpa using step (E - w.cov) hn hnext w

end Conjectures.Bsd.SpineP677.C09


namespace Conjectures.Bsd.SpineP677.C09

open Filter
open scoped Topology Classical Quaternion
variable {ι κ : Type} [Finite ι] [Finite κ]

lemma continuous_entries_bound {v : HMat ι → ℝ} (hv : Continuous v)
    (D : HMat ι) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : HMat ι, (∀ i j, ‖E i j - D i j‖ < δ) →
      |v E - v D| < ε := by
  by_contra! h
  choose E hc hb using fun n : ℕ => h (1 / (n+1 : ℝ)) (by positivity)
  have hl : Tendsto E atTop (𝓝 D) := by
    refine tendsto_entries.mpr fun i j => tendsto_iff_dist_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [dist_eq_norm]; exact (hc n i j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ((hv.tendsto D).comp hl) ε he).exists
  rw [Real.dist_eq] at hn
  exact (hb n).not_gt hn

lemma continuous_aug_fixed (x : QCol ι) (t : ℝ) :
    Continuous fun D : HMat ι => hmatAug D x t := by
  apply continuous_iff_continuousAt.mpr
  intro D
  refine tendsto_entries.mpr ?_
  rintro (i|i) (j|j)
  · exact tendsto_entries.mp (tendsto_id (x := 𝓝 D)) i j
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

lemma recover_ul (A : HMat ι) (X : QMat ι κ) (C : HMat κ) :
    hmatUl (hmatBlock A X C) = A :=
  HMat.ext_apply fun i j => entry_select _ Sum.inl i j

lemma recover_ur (A : HMat ι) (X : QMat ι κ) (C : HMat κ) :
    hmatUr (hmatBlock A X C) = X := by apply QMat.ext; intro i j; rfl

lemma recover_lr (A : HMat ι) (X : QMat ι κ) (C : HMat κ) :
    hmatLr (hmatBlock A X C) = C :=
  HMat.ext_apply fun i j => entry_select _ Sum.inr i j

end Conjectures.Bsd.SpineP677.C09

open Filter
open scoped Quaternion Topology Classical

namespace Conjectures.Bsd.SpineP677.C09

instance addTopology {ι : Type} [Finite ι] : IsTopologicalAddGroup (HMat ι) := by
  let := Fintype.ofFinite ι
  infer_instance

instance smulTopology {ι : Type} [Finite ι] : ContinuousSMul ℝ (HMat ι) := by
  let := Fintype.ofFinite ι
  infer_instance

end Conjectures.Bsd.SpineP677.C09

/- C09/Center/Secant -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

open Set Filter
open scoped Topology

variable {G : QGroup} {a : ℕ}

namespace LocalSlope

lemma segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Continuous f) (D H : E) (c : ℝ)
    {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ u ∈ Icc 0 s, ALE (𝓝[≠] (0:ℝ)) (fun _ => c) fun t =>
      (f (D + u • H + t • H) - f (D + u • H)) / t) :
    s * c ≤ f (D + s • H) - f D := by
  rcases hs.eq_or_lt with e|hs
  · simp [← e]
  rw [← le_div_iff₀' hs]
  by_contra! hn
  obtain ⟨b,hb,hbc⟩ := exists_between hn
  let g u := f (D + u • H) - u*b
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.le) hg.continuousOn
  have hus : u < s := by
    apply hu.2.lt_of_ne; rintro rfl
    have h0 := hm (left_mem_Icc.mpr hs.le)
    simp [g] at h0
    linarith [(div_lt_iff₀ hs).mp hb]
  obtain ⟨t, ht, hm'⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (sub_pos.mpr hus))).and
      (((h u hu).eventually_gt hbc).filter_mono (nhdsGT_le_nhdsNE _))).exists
  have hi : u+t ∈ Icc 0 s := ⟨add_nonneg hu.1 ht.1.le, by linarith [ht.2]⟩
  have hf' : g (u+t) ≤ g u := hm hi
  simp only [g, add_smul, ← add_assoc] at hf'
  linarith only [hf', (lt_div_iff₀ ht.1).mp hm']

variable {ι : Type}

lemma mono_cov [Finite ι] {f : HMat ι → ℝ}
    (h : ∀ D (x : QCol ι), f D ≤ f (D + x.cov)) : Monotone f := by
  intro D D' hd
  rw [← add_sub_cancel D D']
  exact nonneg_cov_induction (fun E => f D ≤ f (D+E)) (by simp)
    (fun _ _ ih x => by rw [← add_assoc]; exact ih.trans (h _ x)) (sub_nonneg.mpr hd)

variable [Finite ι]

def bump (x : QCol ι) (δ : ℝ) : HMat ι := δ • HMat.diag (fun i => ‖x i ()‖)

lemma bump_lim (x : QCol ι) : Tendsto (bump x) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (bump x) := by unfold bump; fun_prop
  simpa [bump] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi _))

lemma bump_vcat (x : QCol ι) (δ : ℝ) :
    bump ((QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * x) δ = hmatAug (bump x δ) 0 0 := by
  classical
  apply HMat.ext_apply
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [bump, hmatAug, QMat.diag_apply, entry_pad_inl, entry_pad_inr]

lemma cov_vcat (x : QCol ι) (t : ℝ) :
    t • ((QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * x).cov = hmatAug (t • x.cov) 0 0 := by
  apply HMat.ext_apply
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [hmatAug, col_mul_row_apply, -QMat.adj_mul, QMat.diag_apply, entry_pad_inl, entry_pad_inr]

lemma aug_add_base' (D E : HMat ι) (x : QCol ι) (s : ℝ) :
    hmatAug D x s + hmatAug E 0 0 = hmatAug (D+E) x s := by rw [← aug_add, add_zero, add_zero]

variable {S : Sky G a} (hS : S.LocalSlope) (B : Edges ι Packet)
    (D : HMat ι) (x y : QCol ι)
include hS

lemma lo :
    ALE (𝓝[≠] (0:ℝ)) (fun _ => S.rate B D x) fun t =>
      (S.center B (D + t • x.cov) - S.center B D) / t := by
  simpa only [one_smul] using hS B D x 1 _ (.inl ⟨rfl,rfl⟩)

lemma hi {δ : ℝ} (hδ : 0 < δ) :
    ALE (𝓝[≠] (0:ℝ)) (fun t => (S.center B (D + t • x.cov) - S.center B D) / t) fun _ => S.rate B (D + bump x δ) x := by
  have ht : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0:ℝ)).mono_left
              (nhdsWithin_le_nhds (s := {0}ᶜ)),
       by simpa using (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := {0}ᶜ))⟩
  simpa [bump, div_neg, Function.comp_def] using
    ((hS B D x (-1) _ (.inr ⟨rfl,δ,hδ,rfl⟩)).comp_tendsto ht).neg

variable [S.LossLaw]

omit hS in
lemma rate_aug {t : ℝ} (ht : 0 ≤ t) :
    S.rate (B.aug 0) (hmatAug D x (t/a)) ((QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * y) ≤ t * S.rate B D y :=
  le_of_tendsto_of_tendsto (S.tendsto_loss _ _ _) ((S.tendsto_loss _ _ _).const_mul t)
    ((eventually_ge_atTop 0).mono fun _ hu => S.loss_aug B D x y ht hu)

lemma loss_step {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    let f (D' : HMat ι) :=
      t * S.center B (D' + bump y δ) - S.center (B.aug 0) (hmatAug D' x (t/a))
    f D ≤ f (D + y.cov) := by
  intro f
  let := Fintype.ofFinite ι
  have hf : Continuous f :=
    (continuous_const.mul ((S.continuous_center B).comp
      (continuous_id.add continuous_const))).sub
      ((S.continuous_center _).comp (continuous_aug_fixed x (t/a)))
  suffices (1:ℝ) * 0 ≤ f (D + (1:ℝ) • y.cov) - f D by simpa using this
  let := Fintype.ofFinite ι
  refine segment hf D _ 0 zero_le_one ?_
  intro u _
  generalize D + u • y.cov = D'
  have h₁ := (hS.lo B (D' + bump y δ) y).const_mul ht
  have h₂ := hS.hi (B.aug 0) (hmatAug D' x (t/a)) ((QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * y) hδ
  simp only [bump_vcat, cov_vcat, aug_add_base'] at h₂
  have hr := rate_aug (S := S) B (D'+bump y δ) x y ht
  refine (ALE.const (sub_nonneg.mpr hr)).trans ((h₁.sub h₂).trans ?_)
  refine ALE.of_forall fun s => ?_
  dsimp only [f]
  rw [add_right_comm D' (bump y δ)]
  apply le_of_eq; ring

lemma loss_mono {t : ℝ} (ht : 0 ≤ t) :
    Monotone (fun D => S.loss B D x t) := by
  apply mono_cov
  intro D y
  unfold loss
  have ht' (E : HMat ι) := ((S.continuous_center B).tendsto (E+0)).comp
    ((bump_lim y).const_add E)
  simp only [add_zero,Function.comp_def] at ht'
  apply le_of_tendsto_of_tendsto (((ht' D).const_mul t).sub_const _)
    (((ht' (D+y.cov)).const_mul t).sub_const _)
  filter_upwards [self_mem_nhdsWithin] with _ hδ
  exact hS.loss_step B D x y ht hδ

lemma rate_mono : Monotone (fun D => S.rate B D x) := by
  intro D D' h
  exact le_of_tendsto_of_tendsto (S.tendsto_loss B D x) (S.tendsto_loss B D' x)
    ((eventually_ge_atTop 0).mono fun _ ht => hS.loss_mono B x ht h)

lemma sec_down {s : ℝ} (hs : 0 ≤ s) :
    s * S.rate B D x ≤ S.center B (D + s • x.cov) - S.center B D := by
  let := Fintype.ofFinite ι
  exact segment (S.continuous_center B) D _ _ hs fun _ hu =>
    (ALE.const (hS.rate_mono B x (le_add_of_nonneg_right
      (smul_nonneg hu.1 (col_positive x))))).trans (hS.lo _ _ _)

lemma sec_backward {s : ℝ} (hs : 0 ≤ s) :
    S.center B D - S.center B (D - s • x.cov) ≤ s * S.rate B D x := by
  have ht : Tendsto (fun δ => D - bump x δ) (𝓝[>] 0) (𝓝 D) := by
    simpa using (bump_lim x).const_sub D
  have hc := S.continuous_center B
  apply le_of_tendsto (((hc.tendsto _).comp ht).sub
    ((hc.tendsto _).comp (ht.sub_const _)))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  suffices s * (-S.rate B D x) ≤
      S.center B (D - bump x δ + s • ((-1:ℝ) • x.cov)) - S.center B (D - bump x δ) by
    simpa [sub_eq_add_neg,add_comm] using neg_le_neg this
  let := Fintype.ofFinite ι
  refine segment hc _ _ _ hs fun u hu => ?_
  let E := D - bump x δ + u • ((-1:ℝ) • x.cov)
  have hle : E + bump x δ ≤ D := by
    unfold E
    rw [add_right_comm, sub_add_cancel]
    simp [ smul_nonneg hu.1 (col_positive x)]
  exact (ALE.const (neg_le_neg (hS.rate_mono B x hle))).trans
    (hS B E x (-1) _ (.inr ⟨rfl,δ,hδ,rfl⟩))

lemma sec_up {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + s • x.cov) - S.center B D ≤ s * S.rate B (D + s • x.cov) x := by
  simpa using hS.sec_backward B (D + s • x.cov) x hs

lemma center_mono : Monotone (S.center B) := by
  apply mono_cov
  intro D x
  have h := hS.sec_down B D x zero_le_one
  rw [one_mul,one_smul] at h
  exact sub_nonneg.mp ((S.rate_nonneg ..).trans h)

lemma left_lim :
    Tendsto (fun s => (S.center B (D + s • x.cov) - S.center B D) / s)
      (𝓝[<] 0) (𝓝 (S.rate B D x)) := by
  refine ((hS.lo B D x).filter_mono (nhdsLT_le_nhdsNE _)).tendsto (ALE.of_eventually ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [div_le_iff_of_neg hs]
  have h := hS.sec_backward B D x (neg_nonneg.mpr (show s < 0 from hs).le)
  rw [neg_smul, sub_neg_eq_add] at h
  linarith only [h]

lemma deriv (t : ℝ) :
    HasDerivWithinAt (fun s => S.center B (D + s • x.cov))
      (S.rate B (D + t • x.cov) x) (Set.Iic t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
  have ht : Tendsto (fun s => s-t) (𝓝[<] t) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.sub_const t) (s := Iio t) (a := t)),
      (eventually_mem_nhdsWithin).mono fun s h => show s-t < 0 from sub_neg.mpr h⟩
  refine ((hS.left_lim B (D + t • x.cov) x).comp ht).congr (fun s => ?_)
  rw [slope_def_field, Function.comp_apply, add_assoc, ← add_smul, add_sub_cancel]

omit hS in
lemma budget_more (E : HMat ι) :
    budget (widths a (D+E)) = budget (widths a D) * Real.exp (a * E.tr) := by
  let := Fintype.ofFinite ι
  rw [widths_add, budget_add]
  simp [widths,HMat.tr,QMat.tr,HMat.diagonal, finsum_eq_sum_of_fintype, Finset.mul_sum]

lemma rate_le :
    S.rate B D x ≤ Real.exp 1 * a * (∑ᶠ i, ‖x i ()‖ ^ 2) * budget (widths a D) := by
  by_cases hx : x = 0
  · subst x; simpa using hS.sec_down B D 0 zero_le_one
  have ha : 0 < (a : ℝ) := by exact_mod_cast S.pos
  have hxp := trace_col_pos hx
  let t := (a * (∑ᶠ i, ‖x i ()‖ ^ 2) : ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = t * S.rate B D x := by ring
    _ ≤ _ := hS.sec_down B D x ht.le
    _ ≤ budget (widths a (D + t • x.cov)) :=
      (sub_le_self _ (S.center_nonneg B D)).trans (S.center_le_budget ..)
    _ = _ := by
      have h : (a : ℝ) * (t • x.cov).tr = 1 := by
        rw [trace_smul, trace_col]
        unfold t
        field_simp
      rw [budget_more,h]
      unfold t; field_simp

lemma sub_le {E : HMat ι} (h : 0 ≤ E) :
    S.center B (D+E) - S.center B D ≤
      Real.exp 1 * a * E.tr * budget (widths a (D+E)) := by
  refine nonneg_cov_induction (fun E =>
    S.center B (D+E) - S.center B D ≤
      Real.exp 1 * a * E.tr * budget (widths a (D+E))) (by simp) ?_ h
  · clear E h
    intro E h ih x
    have hb : budget (widths a (D+E)) ≤ budget (widths a (D+E+x.cov)) := by
      rw [budget_more _ x.cov]
      exact le_mul_of_one_le_right (budget_nonneg _) (Real.one_le_exp
        (mul_nonneg (by positivity) (trace_nonneg (col_positive x))))
    rw [← add_assoc, ← sub_add_sub_cancel _ (S.center B (D+E)) (S.center B D)]
    have hsec := hS.sec_up B (D+E) x zero_le_one
    rw [one_smul,one_mul] at hsec
    have := trace_nonneg h
    refine (add_le_add (hsec.trans (hS.rate_le B _ _)) (ih.trans
      (mul_le_mul_of_nonneg_left hb (by positivity)))).trans ?_
    apply le_of_eq; simp; ring

lemma eventual_bound {α : Type} {l : Filter α} {r A k} {D : HMat ι}
    {p : α → ι → Packet} (h : Centering a l r A k D)
    (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
    (hδ : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ t, 0 ≤ t → S.probeLoss (B + A n) (k n) (p n) t ≤
      (S.center B (D + s • x.cov) - S.center B D) / s + ε := by
  let f E := (S.center B (E + s • x.cov) - S.center B E) / s
  have hf : Continuous f :=
    (((S.continuous_center B).comp (continuous_id.add continuous_const)).sub
      (S.continuous_center B)).div_const _
  have ht : Tendsto (fun d => D + bump x d) (𝓝[>] 0) (𝓝 D) := by
    simpa using (bump_lim x).const_add D
  obtain ⟨d,hd,hfd⟩ := (eventually_mem_nhdsWithin.and
    (((hf.tendsto D).comp ht).eventually_lt_const (show f D < f D + ε from by linarith))).exists
  have hr : S.rate B (D + bump x d) x ≤ f (D + bump x d) :=
    (le_div_iff₀' hs).mpr (hS.sec_down _ _ _ hs.le)
  filter_upwards [S.moving_upper B h x hq hδ hd (lt_of_le_of_lt hr hfd)] with n hn t ht
  exact (hn t ht).le

theorem solve : S.CenterLaw where
  raw_laws := inferInstance
  isCenter := S.isCenter
  continuous_center B D := continuous_entries_bound (S.continuous_center B) D
  center_nonneg := S.center_nonneg
  center_bound := S.center_bound
  center_le_budget := S.center_le_budget
  center_eq_zero := S.center_eq_zero
  center_wdiag := S.center_wdiag
  center_wdiag_zero := S.center_wdiag_zero
  center_reindex := S.center_reindex
  center_block := S.center_block
  center_secant := S.center_secant
  center_convex := S.center_convex
  center_scale := S.center_scale
  center_proj := S.center_proj
  loss_aug := S.loss_aug
  center_three := S.center_three
  center_internal := S.center_internal
  tendsto_center_add B _ _ _ _ _ _ h hf := S.tendsto_center_add B h (tendsto_entries.mpr hf)
  loss_nonneg := S.loss_nonneg
  loss_mono_width := S.loss_mono_width
  rate_nonneg := S.rate_nonneg
  loss_le_rate := S.loss_le_rate
  tendsto_loss := S.tendsto_loss
  rate_le_loss_add := S.rate_le_loss_add
  center_mono B _ _ h := hS.center_mono B h
  loss_mono B _ _ h x _ ht := hS.loss_mono B x ht h
  rate_mono B _ _ h x := hS.rate_mono B x h
  secant_cov B D x _ hs := ⟨hS.sec_down B D x hs,hS.sec_up B D x hs⟩
  deriv_center B D x := hS.deriv B D x
  rate_le B D x := hS.rate_le B D x
  center_sub_le B D D' h := by
    simpa using hS.sub_le B D (sub_nonneg.mpr h)
  eventually_probeLoss_le B _ _ _ _ _ x := hS.eventual_bound B x

end LocalSlope

theorem centerLaw_of_laws {G : QGroup} {a : ℕ} (S : Sky G a) [S.Laws] : S.CenterLaw := by
  letI := S.base
  letI := middleServiceProof.proveMiddle S
  letI := S.solveLoss
  exact (S.localSlope_of_laws).solve

end Conjectures.Bsd.SpineP677.C09.Raw.Sky

/- C09/Matrix/SpreadVol -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

open Filter
open scoped Quaternion Topology Classical

namespace Sky

variable {G : QGroup} {a : ℕ} (S : Sky G a)
variable {J K : Type} [Finite J] [Finite K]

theorem spreadVol_block (B : Edges K Packet)
    (A : HMat J) (X : QMat J K) (C : HMat K) :
    S.spreadVol B (hmatBlock A X C) = A.detP ^ a * S.center B (hmatSchur A X C) := by
  simp only [spreadVol, recover_ul, recover_ur, recover_lr]

theorem spreadVol_of_posDef (B : Edges K Packet) {D : HMat (J ⊕ K)}
    (h : (hmatUl D).PosDef) :
    S.spreadVol B D = (hmatUl D).det ^ a * S.center B (hmatSchur (hmatUl D) (hmatUr D) (hmatLr D)) := by
  rw [spreadVol, HMat.detP, ite_eq_left h]

theorem spreadVol_nonneg [S.BaseLaw] (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    0 ≤ S.spreadVol B D :=
  mul_nonneg (pow_nonneg (HMat.detP_nonneg _) _) (S.center_nonneg _ _)

theorem spreadVol_of_not_posDef [S.Basic] (B : Edges K Packet) {D : HMat (J ⊕ K)}
    (h : ¬ (hmatUl D).PosDef) :
    S.spreadVol B D = 0 := by
  rw [spreadVol, HMat.detP, ite_eq_right h, zero_pow (Basic.pos' S).ne', zero_mul]

end Sky

end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Matrix/Deletion -/
namespace Conjectures.Bsd.SpineP677.C09

open Filter
open Raw
open scoped Quaternion Topology Classical

variable {ι κ : Type}

theorem widths_select [Finite ι] (a : ℕ) [Finite κ] (D : HMat ι) (f : κ → ι) :
    widths a (D.select f) = widths a D ∘ f := by
  funext i
  simp only [widths, HMat.diagonal, entry_select, Function.comp_apply]

section Diagonal

variable [Finite ι] [Finite κ] (a : ℕ)

theorem select_wdiag (k : ι → ℝ) {f : κ → ι} (hf : Function.Injective f) :
    (wdiag a k).select f = wdiag a (k ∘ f) := by
  apply HMat.ext_apply; intro i j
  rw [entry_select]; simp [wdiag_apply, hf.eq_iff]

theorem select_wdiag_atOne {f : κ → ι} (hf : Function.Injective f) (i : κ) (s : ℝ) :
    (wdiag a (atOne (f i) s)).select f = wdiag a (atOne i s) := by
  rw [select_wdiag _ _ hf]
  congr 1
  funext; simp [atOne, hf.eq_iff]

theorem select_wdiag_atOne_zero {f : κ → ι} {i : ι}
    (hi : i ∉ Set.range f) (s : ℝ) :
    (wdiag a (atOne i s)).select f = 0 := by
  apply HMat.ext_apply; intro j k
  rw [entry_select]; simp [wdiag_apply, show f j ≠ i from fun eq => hi ⟨_, eq⟩]

theorem block_add_wdiag_inl (A : HMat ι) (X : QMat ι κ) (C : HMat κ)
    (i : ι) (s : ℝ) :
    hmatBlock A X C + wdiag a (atOne (.inl i) s) =
      hmatBlock (A + wdiag a (atOne i s)) X C := by
  rw [show atOne (Sum.inl (β := κ) i) s = Sum.elim (atOne i s) 0 by
    funext i; cases i <;> simp [atOne]]
  rw [wdiag_block, wdiag_zero]
  apply HMat.ext_apply
  rintro (j|j) (k|k) <;> simp

theorem block_add_wdiag_inr (A : HMat ι) (X : QMat ι κ) (C : HMat κ)
    (i : κ) (s : ℝ) :
    hmatBlock A X C + wdiag a (atOne (.inr i) s) =
      hmatBlock A X (C + wdiag a (atOne i s)) := by
  rw [show atOne (Sum.inr (α := ι) i) s = Sum.elim (0 : ι → ℝ) (atOne i s) by
    funext i; cases i <;> simp [atOne]]
  rw [wdiag_block, wdiag_zero]
  apply HMat.ext_apply
  rintro (j|j) (k|k) <;> simp

theorem aug_add_wdiag_inl (D : HMat ι) (x : QCol ι) (t : ℝ) (i : ι) (s : ℝ) :
    hmatAug D x t + wdiag a (atOne (.inl i) s) =
      hmatAug (D + wdiag a (atOne i s)) x t :=
  block_add_wdiag_inl ..

theorem aug_add_wdiag_inr (D : HMat ι) (x : QCol ι) (t s : ℝ) :
    hmatAug D x t + wdiag a (atOne (.inr ()) s) =
      hmatAug D x (t + s / a) := by
  rw [hmatAug, block_add_wdiag_inr, hmatAug]
  congr 1
  apply HMat.ext_apply; rintro ⟨⟩ ⟨⟩
  simp [QMat.diag_apply]

theorem select_add (D E : HMat ι) (f : κ → ι) :
    (D+E).select f = D.select f + E.select f := by
  apply HMat.ext_apply; intro i j
  rw [entry_select]
  simp only [HMat.mat_add, QMat.add_apply, entry_select]

end Diagonal

namespace Raw.Sky

variable {G : QGroup} {a : ℕ} (S : Sky G a)

section
variable [Finite ι]

/-- Centered volume after deletion of one vertex. -/
def without (B : Edges ι Packet) (D : HMat ι) (i : ι) : ℝ :=
  S.center (B.erase i) (D.select Subtype.val)

theorem without_add (B : Edges ι Packet) (D : HMat ι) (i : ι) (s : ℝ) :
    S.without B (D + wdiag a (atOne i s)) i = S.without B D i := by
  rw [without, select_add, select_wdiag_atOne_zero, add_zero, without]
  rintro ⟨j, hj⟩; exact j.2 hj

variable [S.BaseLaw]

theorem center_congr [Finite κ] {B : Edges ι Packet} {B' : Edges κ Packet}
    {D : HMat ι} {D' : HMat κ} (e : κ ≃ ι)
    (hb : B.submatrix e = B') (hd : D.select e = D') :
    S.center B D = S.center B' D' := by
  rw [← hb, ← hd, S.center_reindex]

theorem center_isEmpty [IsEmpty ι] (B : Edges ι Packet) (D : HMat ι) :
    S.center B D = 1 := by
  let := Fintype.ofFinite ι
  have hb : B = 0 := Edges.ext fun i => isEmptyElim i
  have hd : D = wdiag a 0 := HMat.ext_apply fun i => isEmptyElim i
  rw [hb, hd, S.center_wdiag_zero]; simp

theorem without_nonneg (B : Edges ι Packet) (D : HMat ι) (i : ι) :
    0 ≤ S.without B D i :=
  S.center_nonneg ..

theorem without_reindex [Finite κ] (B : Edges ι Packet) (D : HMat ι)
    (e : κ ≃ ι) (i : κ) :
    S.without (B.submatrix e) (D.select e) i = S.without B D (e i) := by
  symm
  apply S.center_congr (Equiv.subtypeEquiv e (by simp))
  · rfl
  · apply HMat.ext_apply; intro r c; simp [-HMat.mat_select, entry_select]

theorem without_aug_inr (B : Edges ι Packet) (p : ι → Packet)
    (D : HMat ι) (x : QCol ι) (t : ℝ) :
    S.without (B.aug p) (hmatAug D x t) (.inr ()) = S.center B D := by
  refine S.center_congr (eraseProbe ι) rfl ?_
  apply HMat.ext_apply; intro r c; simp [-HMat.mat_select, entry_select, hmatAug]

theorem without_aug_inl (B : Edges ι Packet) (p : ι → Packet)
    (D : HMat ι) (x : QCol ι) (t : ℝ) (i : ι) :
    S.without (B.aug p) (hmatAug D x t) (.inl i) =
      S.center ((B.erase i).aug (verase p i))
        (hmatAug (D.select Subtype.val) (QMat.select (Subtype.val : {j // j ≠ i} → ι) * x) t) := by
  refine S.center_congr (eraseInl i Unit) (Edges.submatrix_eraseInl ..) ?_
  apply HMat.ext_apply; rintro (r|u) (c|v) <;> simp [-HMat.mat_select, entry_select, hmatAug]
  · cases v; exact (entry_pick Subtype.val x r).symm
  · cases u; exact (entry_pick Subtype.val x c).symm

theorem without_block_inl [Finite κ] (B : Edges ι Packet) (B' : Edges κ Packet)
    (D : HMat ι) (D' : HMat κ) (i : ι) :
    S.without (B.block B' 0) (hmatBlock D 0 D') (.inl i) =
      S.without B D i * S.center B' D' := by
  rw [without, without, ← S.center_block]
  apply S.center_congr (eraseInl i κ)
  · apply Edges.ext; rintro (r|r) (c|c) <;> rfl
  · apply HMat.ext_apply; rintro (r|r) (c|c) <;> simp [-HMat.mat_select, entry_select]

theorem center_le_without (B : Edges ι Packet) (D : HMat ι) (i : ι) :
    S.center B D ≤ max (widths a D i) 0 * S.without B D i := by
  let s := max (widths a D i) 0
  let D' := D - wdiag a (atOne i s)
  have he : D' + wdiag a (atOne i s) = D := sub_add_cancel _ _
  have hw : widths a D' i ≤ 0 := by
    rw [widths_sub, widths_wdiag (Basic.pos' S), Pi.sub_apply, atOne_self]
    exact sub_nonpos.mpr (le_max_left _ _)
  have h := (S.center_secant B D' i (le_max_right (widths a D i) 0)).2
  change S.center B (D' + _) - S.center B D' ≤ s * S.without B D' i at h
  rw [← S.without_add B D' i s, he, S.center_eq_zero _ hw, sub_zero] at h
  exact h

theorem center_aug_le (B : Edges ι Packet) (p : ι → Packet)
    (D : HMat ι) (x : QCol ι) (t : ℝ) :
    S.center (B.aug p) (hmatAug D x (t/a)) ≤ max t 0 * S.center B D := by
  have h := S.center_le_without (B.aug p) (hmatAug D x (t/a)) (.inr ())
  rwa [widths_aug (Basic.pos' S), vaug_inr, S.without_aug_inr] at h

theorem center_aug_secant (B : Edges ι Packet) (p : ι → Packet)
    (D : HMat ι) (x : QCol ι) {t u : ℝ} (h : t ≤ u) :
    S.center (B.aug p) (hmatAug D x (u/a)) - S.center (B.aug p) (hmatAug D x (t/a)) ∈
      Set.Icc 0 ((u-t) * S.center B D) := by
  rw [← S.without_aug_inr B p D x (t/a)]
  simpa only [without, aug_add_wdiag_inr, ← add_div, add_sub_cancel] using
    S.center_secant (B.aug p) (hmatAug D x (t/a)) (.inr ()) (sub_nonneg.mpr h)

theorem center_le_select_finset (B : Edges ι Packet) (D : HMat ι)
    [Finite κ] {f : κ → ι} (hf : Function.Injective f)
    (s : Finset ι) (hs : ∀ i, i ∈ s ↔ i ∉ Set.range f) :
    S.center B D ≤
      S.center (B.submatrix f) (D.select f) * ∏ i ∈ s, max (widths a D i) 0 := by
  induction s using Finset.induction_on generalizing κ with
  | empty =>
    have hb : Function.Bijective f :=
      ⟨hf, fun i => not_not.mp (fun h => Finset.notMem_empty i ((hs i).mpr h))⟩
    rw [Finset.prod_empty, mul_one]
    exact (S.center_reindex B D (Equiv.ofBijective f hb)).ge
  | @insert i s hi ih =>
    let g : κ ⊕ Unit → ι := vaug f i
    have hfi k : f k ≠ i := fun h =>
      (hs i).mp (Finset.mem_insert_self ..) ⟨_, h⟩
    have hg : Function.Injective g := by
      rintro (_|_) (_|_) <;> simp [g, hf.eq_iff, hfi, Ne.symm (hfi _)]
    have hs' j : j ∈ s ↔ j ∉ Set.range g := by
      constructor
      · rintro hj ⟨k|u, rfl⟩
        · exact (hs _).mp (Finset.mem_insert_of_mem hj) ⟨_, rfl⟩
        · exact hi hj
      · intro hj
        have hne : j ≠ i := fun he => hj ⟨.inr (), he.symm⟩
        simpa [hne] using (hs j).mpr (by rintro ⟨k, rfl⟩; exact hj ⟨.inl k, rfl⟩)
    apply (ih hg hs').trans
    rw [Finset.prod_insert hi, ← mul_assoc, mul_comm _ (max (widths a D i) 0)]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => le_max_right ..)
    have h := S.center_le_without (B.submatrix g) (D.select g) (.inr ())
    have he : S.without (B.submatrix g) (D.select g) (.inr ()) =
        S.center (B.submatrix f) (D.select f) := by
      refine S.center_congr (eraseProbe κ) rfl ?_
      apply HMat.ext_apply; intro r c; simp [-HMat.mat_select, entry_select, g]
    rw [he, widths_select] at h
    exact h

end

variable [S.BaseLaw]

theorem center_le_select [Fintype ι] [Finite κ] (B : Edges ι Packet) (D : HMat ι)
    {f : κ → ι} (hf : Function.Injective f) [DecidablePred (fun i => i ∉ Set.range f)] :
    S.center B D ≤
      S.center (B.submatrix f) (D.select f) * ∏ i with i ∉ Set.range f, max (widths a D i) 0 :=
  S.center_le_select_finset B D hf _ (by simp)

theorem center_eq_zero_of_select [Finite ι] [Finite κ] {B : Edges ι Packet} {D : HMat ι}
    {f : κ → ι} (hf : Function.Injective f)
    (h : S.center (B.submatrix f) (D.select f) = 0) :
    S.center B D = 0 := by
  let := Fintype.ofFinite ι
  apply le_antisymm _ (S.center_nonneg ..)
  simpa [h] using S.center_le_select B D hf

end Raw.Sky
end Conjectures.Bsd.SpineP677.C09

namespace Conjectures.Bsd.SpineP677.C09

variable {J K L : Type} [Finite J] [Finite K] [Finite L]

def amplitude (f : L → J) (j : J) : ℝ := (Real.sqrt (fiberSize f j : ℝ))⁻¹

@[simp] theorem fiberSize_fst (j : J) :
    fiberSize (Prod.fst : J × L → J) j = Nat.card L :=
  Nat.card_congr
    { toFun := fun l => l.1.2
      invFun := fun l => ⟨(j, l), rfl⟩
      left_inv := by rintro ⟨⟨_, _⟩, rfl⟩; rfl
      right_inv := by intro; rfl }

@[simp] theorem amplitude_fst (j : J) :
    amplitude (Prod.fst : J × L → J) j = (Real.sqrt (Nat.card L : ℝ))⁻¹ := by
  rw [amplitude, fiberSize_fst]

variable (a : ℕ) (f : L → J) (D : HMat (J ⊕ K))

theorem expandMat_inl_inl (l l' : L) :
    expandMat a f D (.inl l) (.inl l') =
      (a : ℝ)⁻¹ • (1 : QMat L L) l l' +
      (amplitude f (f l) * amplitude f (f l')) •
        (D (.inl (f l)) (.inl (f l')) - (1 : QMat J J) (f l) (f l')) :=
  rfl

theorem expandMat_inl_inr (l : L) (k : K) :
    expandMat a f D (.inl l) (.inr k) =
      amplitude f (f l) • D (.inl (f l)) (.inr k) :=
  rfl

theorem expandMat_inr_inl (k : K) (l : L) :
    expandMat a f D (.inr k) (.inl l) =
      amplitude f (f l) • D (.inr k) (.inl (f l)) := rfl

theorem expandMat_inr_inr (k k' : K) :
    expandMat a f D (.inr k) (.inr k') = D (.inr k) (.inr k') := rfl


namespace Raw.Sky

theorem tendsto_center_expand_fst {G : QGroup} {a : ℕ} {S : Sky G a} (h : S.MatrixLaw)
    (B : Edges K Packet) {α : Type} {l : Filter α}
    {A : α → HMat (J ⊕ K)} {E : HMat (J ⊕ K)} {n : α → ℕ}
    (ht : Tendsto A l (𝓝 E)) (hn : Tendsto n l atTop) :
    Tendsto (fun x => S.center (Edges.block 0 B 0)
      (expandMat a (Prod.fst : J × Fin (n x) → J) (A x))) l (𝓝 (S.spreadVol B E)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := h.center_expand E hε
  have he : ∀ᶠ x in l, ∀ i j, ‖A x i j - E i j‖ < (m + 1 : ℝ)⁻¹ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
      (tendsto_entries.mp ht i j) ((m + 1 : ℝ)⁻¹) (by positivity)
  filter_upwards [he, hn.eventually (eventually_ge_atTop m)] with x hx hn'
  rw [Real.dist_eq]
  exact hm _ hx B _ fun _ => Or.inr (by simpa using hn')

end Raw.Sky
end Conjectures.Bsd.SpineP677.C09

end

namespace Conjectures.Bsd.SpineP677.C10.Calib
open Conjectures.Bsd.SeedC03 (QMat)
@[simp] lemma vcat_l {L M K : Type} [Finite L] [Finite M] [Finite K]
    (A : QMat L K) (B : QMat M K) (i : L) (k : K) :
    qmatVcat A B (.inl i) k = A i k := rfl

@[simp] lemma vcat_r {L M K : Type} [Finite L] [Finite M] [Finite K]
    (A : QMat L K) (B : QMat M K) (i : M) (k : K) :
    qmatVcat A B (.inr i) k = B i k := rfl

end Conjectures.Bsd.SpineP677.C10.Calib

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   C09/Matrix/Saturation and Complete. Positivity is tested on finite quaternion columns. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.SpineP677.C10 (qmatVcat)
open Filter
open scoped Topology Classical

namespace Conjectures.Bsd.SpineP677.C09
open Raw
variable {I J K : Type} [Finite I] [Finite J] [Finite K]

lemma select_mono_matrix (f : I → J) {D E : HMat J} (h : D ≤ E) :
    D.select f ≤ E.select f := by
  apply HMat.le_iff.mpr
  intro x
  simpa [HMat.quad, QMat.mul_assoc] using HMat.quad_le h ((QMat.select f).adj * x)

lemma scalar_order {u v : ℝ} (h : u ≤ v) {D : HMat I} (hD : 0 ≤ D) :
    u • D ≤ v • D := by
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr h) hD

lemma finite_one_pos (I : Type) [Finite I] : (1 : HMat I).PosDef := by
  intro x hx
  rw [HMat.quad, HMat.mat_one, QMat.mul_one, QMat.tr_mul_comm]
  change 0 < x.cov.tr
  rw [trace_col]
  exact trace_col_pos hx

lemma pd_of_le {D E : HMat I} (h : D.PosDef) (hDE : D ≤ E) : E.PosDef :=
  fun _ hx => (h hx).trans_le (HMat.quad_le hDE _)

lemma pd_smul {D : HMat I} (h : D.PosDef) {t : ℝ} (ht : 0 < t) : (t • D).PosDef := by
  intro x hx
  rw [HMat.smul_quad]; exact mul_pos ht (h hx)

lemma pd_diagonal {D : HMat I} (h : D.PosDef) (i : I) : 0 < D.diagonal i := by
  rw [← pivot_quad]
  apply h
  intro e
  have ev := congrArg (fun v : QCol I => v i ()) e
  simp [QMat.unitCol, QMat.single_apply] at ev

lemma picked_inj {f : I → J} (hf : Function.Injective f) :
    QMat.select f * (QMat.select f).adj = 1 := by
  let := Fintype.ofFinite J
  apply QMat.ext
  intro i j
  simp [QMat.mul_apply_fintype, QMat.select_apply, apply_ite star, ite_mul,
    QMat.one_apply, hf.eq_iff, eq_comm]

lemma pd_select {D : HMat J} (h : D.PosDef) {f : I → J} (hf : Function.Injective f) :
    (D.select f).PosDef := by
  intro x hx
  have nz : (QMat.select f).adj * x ≠ 0 := by
    intro e
    have he := congrArg (fun y : QCol J => QMat.select f * y) e
    rw [← QMat.mul_assoc, picked_inj hf, QMat.one_mul, QMat.mul_zero] at he
    exact hx he
  simpa [HMat.quad, QMat.mul_assoc] using h nz

def columnOf (v : I → ℍ) : QCol I := QMat.ofMatrix (Matrix.of fun i _ => v i)

lemma columnOf_eq (x : QCol I) : columnOf (fun i => x i ()) = x := by
  apply QMat.ext; rintro i ⟨⟩; rfl

lemma quad_column_cont [Fintype I] (D : HMat I) :
    Continuous fun v : I → ℍ => D.quad (columnOf v) := by
  simp only [HMat.quad, QMat.tr_fintype, Fintype.sum_unique, QMat.mul_apply_fintype,
    QMat.adj_apply, columnOf, QMat.ofMatrix_apply, Matrix.of_apply]
  have hc : Continuous (fun v : I → ℍ =>
      ∑ j : I, (∑ i : I, star (v i) * D i j) * v j) :=
    continuous_finsetSum _ fun j _ => Continuous.mul
      (continuous_finsetSum _ fun i _ => (continuous_apply i).star.mul continuous_const)
      (continuous_apply j)
  exact Quaternion.continuous_re.comp hc

lemma quad_scale (D : HMat I) (t : ℝ) (x : QCol I) :
    D.quad (t • x) = t^2 * D.quad x := by
  simp [HMat.quad, QMat.mul_smul, QMat.smul_mul, pow_two, mul_assoc]

lemma pd_margin {D : HMat I} (h : D.PosDef) (E : HMat I) :
    ∃ t : ℝ, 0 < t ∧ (D - t • E).PosDef := by
  let := Fintype.ofFinite I
  let K := Metric.sphere (0 : I → ℍ) 1
  have hk : IsCompact K := isCompact_sphere _ _
  have hpos : ∀ v ∈ K, 0 < D.quad (columnOf v) := by
    intro v hv
    apply h
    intro e
    have he : v = 0 := by
      funext i
      exact congrArg (fun x : QCol I => x i ()) e
    simp [he, K] at hv
  have hc := (quad_column_cont E).continuousOn.div (quad_column_cont D).continuousOn
    (s := K) (fun v hv => (hpos v hv).ne')
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  let C := |M| + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C⁻¹, by positivity, ?_⟩
  intro x hx
  let v := fun i => x i ()
  have hv : v ≠ 0 := by
    intro e
    apply hx
    apply QMat.ext
    rintro i ⟨⟩
    exact congrFun e i
  have hv' := norm_pos_iff.mpr hv
  let t := ‖v‖⁻¹
  have ht : 0 < t := by unfold t; positivity
  have htv : t • v ∈ K := by
    unfold K
    rw [Metric.mem_sphere, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact inv_mul_cancel₀ hv'.ne'
  have hlt : E.quad (columnOf (t • v)) / D.quad (columnOf (t • v)) < C :=
    ((le_abs_self _).trans (hM _ htv)).trans_lt ((le_abs_self M).trans_lt
      (lt_add_one _))
  have h1 := (div_lt_iff₀ (hpos _ htv)).mp hlt
  have heq : columnOf (t • v) = t • x := by
    apply QMat.ext; rintro i ⟨⟩; rfl
  rw [heq, quad_scale, quad_scale, mul_left_comm C] at h1
  rw [HMat.sub_quad, HMat.smul_quad, sub_pos, inv_mul_lt_iff₀ hC]
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos ht)).mp h1

lemma pd_lower {D : HMat I} (h : D.PosDef) :
    ∃ d : ℝ, 0 < d ∧ d • (1 : HMat I) ≤ D := by
  obtain ⟨t, ht, hh⟩ := pd_margin h 1
  exact ⟨t, ht, sub_nonneg.mp hh.nonneg⟩

lemma pd_near {D : HMat I} (h : D.PosDef) (x : QCol I) :
    ∀ᶠ t : ℝ in 𝓝 0, (D + t • x.cov).PosDef := by
  obtain ⟨u, hu, hh⟩ := pd_margin h x.cov
  filter_upwards [lt_mem_nhds (neg_neg_of_pos hu)] with t ht
  apply pd_of_le hh
  rw [sub_eq_add_neg, ← neg_smul]
  exact add_le_add le_rfl (scalar_order ht.le (col_positive _))

lemma cov_scale (t : ℝ) (x : QCol I) : (t • x).cov = t^2 • x.cov := by
  apply HMat.ext
  simp only [HMat.mat_cov, QMat.adj_smul, QMat.smul_mul, QMat.mul_smul, smul_smul,
    pow_two, HMat.mat_smul]

lemma pd_diagblock {D : HMat I} {E : HMat J} (hd : D.PosDef) (he : E.PosDef) :
    (hmatBlock D 0 E).PosDef := by
  let L := QMat.select (Sum.inl : I → I ⊕ J)
  let R := QMat.select (Sum.inr : J → I ⊕ J)
  have e : hmatBlock D 0 E = D.pull L + E.pull R := by
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    apply HMat.ext_apply
    rintro (i|i) (j|j) <;>
      simp [L, R, QMat.mul_apply_fintype, QMat.select_apply, apply_ite star, ite_mul, mul_ite]
  intro x hx
  rw [e, HMat.add_quad]
  have eq {K : Type} (C : HMat K) (M : QMat K (I ⊕ J)) : (C.pull M).quad x = C.quad (M * x) := by
    simp [HMat.quad, QMat.mul_assoc]
  rw [eq, eq]
  by_cases h : L * x = 0
  · have hR : R * x ≠ 0 := by
      intro hr
      apply hx; apply QMat.ext
      rintro (i|j) ⟨⟩
      · rw [← entry_pick Sum.inl x i]; exact congrArg (fun v : QCol I => v i ()) h
      · rw [← entry_pick Sum.inr x j]; exact congrArg (fun v : QCol J => v j ()) hr
    exact add_pos_of_nonneg_of_pos (HMat.quad_nonneg hd.nonneg _) (he hR)
  exact add_pos_of_pos_of_nonneg (hd h) (HMat.quad_nonneg he.nonneg _)

lemma aug_zero_pos {D : HMat I} (h : D.PosDef) : (hmatAug D 0 1).PosDef := by
  have e : HMat.diag (fun _ : Unit => (1 : ℝ)) = (1 : HMat Unit) := by
    apply HMat.ext_apply; intro i j; simp [QMat.diag_apply, QMat.one_apply]
  rw [hmatAug, e]
  exact pd_diagblock h (finite_one_pos _)

lemma aug_mono {D E : HMat I} (h : D ≤ E) (x : QCol I) (d : ℝ) :
    hmatAug D x d ≤ hmatAug E x d := by
  have e : hmatAug E x d - hmatAug D x d =
      (E-D).pull (QMat.select (Sum.inl : I → I ⊕ Unit)) := by
    let := Fintype.ofFinite I
    apply HMat.ext_apply
    rintro (i|i) (j|j) <;>
      simp [hmatAug, QMat.mul_apply_fintype, QMat.select_apply, apply_ite star, ite_mul, mul_ite]
  rw [← sub_nonneg, e]
  apply HMat.nonneg_iff.mpr
  intro y
  simpa [HMat.quad, QMat.mul_assoc] using HMat.quad_nonneg (sub_nonneg.mpr h)
    (QMat.select (Sum.inl : I → I ⊕ Unit) * y)

lemma rank_augmentation (D : HMat I) (p x : QCol I) (d : ℝ) {t : ℝ} (ht : 0 < t) :
    hmatAug D (p+x) (d + t⁻¹^2) =
      hmatAug (D - (t • x).cov) p d + (qmatVcat (t • x) (t⁻¹ • (1 : QMat Unit Unit))).cov := by
  apply HMat.ext_apply
  rintro (i|i) (j|j) <;>
    simp [hmatAug, QMat.mul_apply_fintype, QMat.one_apply, QMat.diag_apply, star_smul,
      star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, ht.ne', pow_two,
      ← Quaternion.coe_mul_eq_smul]
  all_goals try simp [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
    smul_smul, ht.ne']
  · rw [← Quaternion.coe_inv, Quaternion.mul_coe_eq_smul, smul_inv_smul₀ ht.ne']
  · rw [← Quaternion.coe_inv, Quaternion.coe_mul_eq_smul, smul_inv_smul₀ ht.ne']

lemma pd_augment {D : HMat I} (h : D.PosDef) (x : QCol I) :
    ∃ d : ℝ, (hmatAug D x d).PosDef := by
  obtain ⟨t, ht, hs⟩ := pd_margin h x.cov
  refine ⟨1 + (√t)⁻¹^2, ?_⟩
  rw [← zero_add x, rank_augmentation D 0 x 1 (Real.sqrt_pos.mpr ht),
      cov_scale, Real.sq_sqrt ht.le]
  exact pd_of_le (aug_zero_pos hs) (le_add_of_nonneg_right (col_positive _))

end Conjectures.Bsd.SpineP677.C09

namespace Conjectures.Bsd.SpineP677.C09

open Filter
open scoped Quaternion Topology Classical


lemma continuous_pick {I J : Type} [Finite I] [Finite J] (f : I → J) :
    Continuous (fun D : HMat J => D.select f) := by
  apply continuous_iff_continuousAt.mpr
  intro D
  refine tendsto_entries.mpr fun i j => ?_
  simp only [entry_select]
  exact tendsto_entries.mp (tendsto_id (x := 𝓝 D)) _ _

lemma pivot_monotone {I : Type} [Finite I] {D E : HMat I} (h : D ≤ E) (i : I) :
    D.diagonal i ≤ E.diagonal i := by
  rw [← pivot_quad, ← pivot_quad]; exact HMat.quad_le h _

section Derivative
variable {f f' : ℝ → ℝ} {a b : ℝ}

theorem le_of_deriv_left_nonpos (h : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioc a b, HasDerivWithinAt f (f' x) (Set.Iic x) x)
    (hn : ∀ x ∈ Set.Ioc a b, f' x ≤ 0) :
    f b ≤ f a := by
  have mx x (hx : x ∈ Set.Ico (-b) (-a)) : -x ∈ Set.Ioc a b :=
    ⟨by linarith [hx.2], neg_le.mp hx.1⟩
  have hd' : ∀ x ∈ Set.Ico (-b) (-a),
      HasDerivWithinAt (fun t => - f (-t)) (f' (-x)) (Set.Ici x) x := by
    intro x hx
    simpa [Function.comp_def] using! ((hd _ (mx x hx)).scomp x
      ((hasDerivWithinAt_id x (Set.Ici x)).neg) (fun y hy => (neg_le_neg hy : -y ≤ -x))).neg
  have hc' : ContinuousOn (fun x => - f (-x)) (Set.Icc (-b) (-a)) :=
    (hc.comp continuous_neg.continuousOn (fun x (hx : x ∈ Set.Icc (-b) (-a)) =>
      ⟨by linarith [hx.2], neg_le.mp hx.1⟩)).neg
  simpa using image_le_of_deriv_right_le_deriv_boundary (f' := fun x => f' (-x))
    (B := fun _ => - f b) (B' := fun _ => 0) hc' hd' (by simp) continuousOn_const
    (by intro x _; exact hasDerivWithinAt_const ..) (fun x hx => hn _ (mx x hx))
    (Set.right_mem_Icc.mpr (neg_le_neg h))

theorem eq_of_deriv_left_zero (h : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioc a b, HasDerivWithinAt f 0 (Set.Iic x) x) :
    f b = f a :=
  le_antisymm (le_of_deriv_left_nonpos (f' := fun _ => 0) h hc hd (fun _ _ => le_rfl))
    (neg_le_neg_iff.mp (le_of_deriv_left_nonpos (f := fun x => - f x) (f' := fun _ => -0) h hc.neg
      (fun x hx => (hd x hx).neg) (by simp)))

theorem nonpos_of_deriv_left_le (h : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioc a b, HasDerivWithinAt f (f' x) (Set.Iic x) x)
    (C : ℝ) (hn : ∀ x ∈ Set.Ioc a b, f' x ≤ C * f x)
    (ha : f a = 0) : f b ≤ 0 := by
  have le : Real.exp (-C * b) * f b ≤ Real.exp (-C * a) * f a := by
    refine le_of_deriv_left_nonpos (f := fun x => Real.exp (-C * x) * f x)
      (f' := fun x => Real.exp (-C * x) * (-C * 1) * f x + Real.exp (-C * x) * f' x)
      h (ContinuousOn.mul (by fun_prop) hc) ?_ ?_
    · intro x hx
      exact ((hasDerivWithinAt_id _ _).const_mul (-C)).exp.mul (hd x hx)
    · intro x hx
      linarith [mul_le_mul_of_nonneg_left (hn x hx) (Real.exp_pos (-C * x)).le]
  rw [ha, mul_zero] at le
  exact nonpos_of_mul_nonpos_right le (Real.exp_pos _)

end Derivative

namespace Raw.Sky

variable {G : QGroup} {a : ℕ}
variable (S : Sky G a)
variable {I J : Type} [Finite I] [Finite J]
variable {D : HMat I} {i : I} {s : ℝ}

/-- Deficit from full slope across a width interval. -/
def satGap (D : HMat I) (i : I) (s : ℝ) : ℝ :=
  s * S.without 0 D i -
    (S.center 0 (D + wdiag a (atOne i s)) - S.center 0 D)

/-- Saturated at an index (zero background). -/
def Sat (D : HMat I) (i : I) : Prop :=
  ∀ ⦃s⦄, 0 ≤ s → S.satGap D i s = 0

variable [S.BaseLaw]

theorem satGap_nonneg (D : HMat I) (i : I) (hs : 0 ≤ s) :
    0 ≤ S.satGap D i s :=
  sub_nonneg.mpr (S.center_secant 0 D i hs).2

theorem continuous_satGap (i : I) (s : ℝ) :
    Continuous (fun D => S.satGap D i s) :=
  (continuous_const.mul ((S.continuous_center _).comp
    (continuous_pick _))).sub
      (((S.continuous_center _).comp (continuous_id.add continuous_const)).sub
        (S.continuous_center _))

theorem isClosed_sat (i : I) : IsClosed {D | S.Sat D i} := by
  simp only [Sat, Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_eq (S.continuous_satGap i s) continuous_const

omit [S.BaseLaw] in
theorem sat_iff : S.Sat D i ↔ ∀ s, 0 ≤ s →
    s * S.without 0 D i =
      S.center 0 (D + wdiag a (atOne i s)) - S.center 0 D := by
  simp [Sat, satGap, sub_eq_zero]

theorem sat_select (D : HMat I) (e : J ≃ I) (j : J) :
    S.Sat (D.select e) j ↔ S.Sat D (e j) := by
  simp only [sat_iff]
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  rw [← select_wdiag_atOne a e.injective j s, ← select_add]
  rw [← S.without_reindex 0 D e j, ← S.center_reindex 0 D e,
    ← S.center_reindex 0 (D + _) e]
  rfl

theorem sat_block_inl (h : S.Sat D i) (D' : HMat J) :
    S.Sat (hmatBlock D 0 D') (.inl i) := by
  rw [sat_iff]
  intro s hs
  rw [block_add_wdiag_inl, ← Edges.block_zero, S.without_block_inl,
    S.center_block, S.center_block, ← sub_mul, ← mul_assoc, S.sat_iff.mp h s hs]

theorem sat_aug_iff (D : HMat I) (x : QCol I) {t : ℝ} (ht : 0 ≤ t) :
    S.Sat (hmatAug D x (t/a)) (.inr ()) ↔ S.loss 0 D x t = S.rate 0 D x := by
  have h : S.Sat (hmatAug D x (t/a)) (.inr ()) ↔
      ∀ s, 0 ≤ s → S.loss 0 D x (t+s) = S.loss 0 D x t := by
    rw [sat_iff]
    apply forall_congr'; intro s
    apply forall_congr'; intro _
    rw [aug_add_wdiag_inr, ← add_div, ← Edges.aug_zero, S.without_aug_inr,
      loss, loss]
    constructor <;> intro h <;> linarith
  rw [h]
  constructor
  · intro hh
    refine tendsto_nhds_unique tendsto_const_nhds ((S.centerLaw_of_laws.tendsto_loss 0 D x).congr' ?_)
    filter_upwards [eventually_ge_atTop t] with u hu
    simpa only [add_sub_cancel] using hh _ (sub_nonneg.mpr hu)
  · intro hh s hs
    apply le_antisymm
    · rw [hh]
      exact S.centerLaw_of_laws.loss_le_rate _ _ _ (add_nonneg ht hs)
    · exact S.centerLaw_of_laws.loss_mono_width _ _ _ ht (le_add_of_nonneg_right hs)

theorem center_aug_lower (D : HMat I) (x : QCol I) {t : ℝ} (ht : 0 ≤ t) :
    t * S.center 0 D - S.rate 0 D x ≤ S.center 0 (hmatAug D x (t/a)) := by
  have h := S.centerLaw_of_laws.loss_le_rate 0 D x ht
  rw [loss, Edges.aug_zero] at h
  exact sub_le_comm.mp h

theorem center_aug_of_sat (D : HMat I) (x : QCol I) {t : ℝ} (ht : 0 ≤ t)
    (h : S.Sat (hmatAug D x (t/a)) (.inr ())) :
    S.center 0 (hmatAug D x (t/a)) = t * S.center 0 D - S.rate 0 D x := by
  rw [← (S.sat_aug_iff _ _ ht).mp h, loss, Edges.aug_zero, sub_sub_cancel]

/-! ## Derivative and propagation -/

abbrev cutMat (D : HMat I) (i : I) : HMat {j // j ≠ i} :=
  D.select Subtype.val

abbrev cutCol (x : QCol I) (i : I) : QCol {j // j ≠ i} :=
  QMat.select (Subtype.val : {j // j ≠ i} → I) * x

omit [S.BaseLaw] in
theorem without_eq (D : HMat I) (i : I) :
    S.without 0 D i = S.center 0 (cutMat D i) := rfl

def satGapRate (D : HMat I) (i : I) (s : ℝ) (x : QCol I) : ℝ :=
  s * S.rate 0 (cutMat D i) (cutCol x i) -
    (S.rate 0 (D + wdiag a (atOne i s)) x - S.rate 0 D x)

theorem deriv_satGap (D : HMat I) (i : I) (s : ℝ) (x : QCol I) (t : ℝ) :
    HasDerivWithinAt (fun u => S.satGap (D + u • x.cov) i s)
      (S.satGapRate (D + t • x.cov) i s x) (Set.Iic t) t := by
  have cut (u : ℝ) :
      cutMat (D + u • x.cov) i = cutMat D i + u • (cutCol x i).cov := by
    apply HMat.ext_apply
    intro j k
    simp [cutMat, cutCol, -HMat.mat_select, col_mul_row_apply, entry_pick, -QMat.adj_mul]
  simp only [satGap, without_eq, satGapRate, cut,
    (add_right_comm _ _ (wdiag a (atOne i s)))]
  exact ((S.centerLaw_of_laws.deriv_center ..).const_mul s).sub
    ((S.centerLaw_of_laws.deriv_center ..).sub (S.centerLaw_of_laws.deriv_center ..))

theorem sat_propagate_of_bound (h : S.Sat D i) (x : QCol I) (C : ℝ)
    (hb : ∀ u ∈ Set.Ioc (0:ℝ) 1, ∀ s, 0 ≤ s →
      S.satGapRate (D + u • x.cov) i s x ≤ C * S.satGap (D + u • x.cov) i s) :
    S.Sat (D + x.cov) i := by
  intro s hs
  rw [← one_smul ℝ x.cov]
  refine le_antisymm ?_ (S.satGap_nonneg _ _ hs)
  exact nonpos_of_deriv_left_le (f := fun u => S.satGap (D + u • x.cov) i s)
    (f' := fun u => S.satGapRate (D + u • x.cov) i s x) zero_le_one
    ((S.continuous_satGap i s).comp (by fun_prop)).continuousOn
    (fun _ _ => S.deriv_satGap ..) C (fun u hu => hb u hu s hs)
    (by simpa using h hs)

theorem satGapRate_le (x : QCol I) (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t)
    (h : S.Sat (hmatAug (cutMat D i) (cutCol x i) (t/a)) (.inr ())) :
    S.satGapRate D i s x ≤ t * S.satGap D i s := by
  let D' := D + wdiag a (atOne i s)
  rw [satGapRate, satGap, without_eq]
  refine le_of_tendsto ((tendsto_const_nhds (x := s * S.rate 0 (cutMat D i) (cutCol x i))).sub
    ((S.centerLaw_of_laws.tendsto_loss 0 D' x).sub (S.centerLaw_of_laws.tendsto_loss 0 D x))) ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  have he := S.centerLaw_of_laws.center_proj 0 D x i hs ht hT
  change S.center _ (hmatAug D' x _) - _ ≤
    _ + s * S.center ((0 : Edges {j // j ≠ i} Packet).aug 0)
      (hmatAug (cutMat D i) (cutCol x i) _) at he
  simp only [loss, D', Edges.aug_zero] at he ⊢
  rw [S.center_aug_of_sat _ _ ht h] at he
  linarith only [he]

theorem sat_propagate (h : S.Sat D i) (x : QCol I) {t : ℝ} (ht : 0 ≤ t)
    (hsat : ∀ u ∈ Set.Ioc (0:ℝ) 1,
      S.Sat (hmatAug (cutMat (D + u • x.cov) i) (cutCol x i) (t/a)) (.inr ())) :
    S.Sat (D + x.cov) i :=
  S.sat_propagate_of_bound h x t fun u hu _ hs => S.satGapRate_le x hs ht (hsat u hu)

/-! ## Two indices -/

theorem center_subsingleton [Subsingleton I] (D : HMat I) (i : I) :
    S.center 0 D = max (widths a D i) 0 := by
  let : Unique I := uniqueOfSubsingleton i
  let := Fintype.ofFinite I
  conv =>
    lhs
    rw [show D = wdiag a (widths a D) by
      apply HMat.ext_apply
      intro j k
      rw [Subsingleton.elim k j, wdiag_diag, coe_widths_div (S.pos)]]
  rw [S.center_wdiag_zero, Fintype.prod_unique, Subsingleton.elim default i]

include S in
theorem widths_pos_of_pd (h : D.PosDef) (i) : 0 < widths a D i :=
  mul_pos (by exact_mod_cast S.pos) (pd_diagonal h i)

private theorem satGapRate_two (h : D.PosDef)
    (x : QCol I) (hs : 0 ≤ s)
    {j : I} (hne : i ≠ j) (hcov : ∀ r, r = i ∨ r = j) :
    S.satGapRate D i s x ≤
      (S.rate 0 (cutMat D i) (cutCol x i) / widths a D j) * S.satGap D i s := by
  let : Subsingleton {r // r ≠ i} :=
    ⟨fun r v => Subtype.ext (((hcov r).resolve_left r.2).trans
      ((hcov v).resolve_left v.2).symm)⟩
  have he : S.center 0 (cutMat D i) = widths a D j := by
    rw [S.center_subsingleton _ ⟨j,hne.symm⟩, cutMat, widths_select]
    exact max_eq_left (S.widths_pos_of_pd h j).le
  let D' := D + wdiag a (atOne i s)
  have le : (S.center 0 D' - S.center 0 D) * S.rate 0 (cutMat D i) (cutCol x i) ≤
      widths a D j * (S.rate 0 D' x - S.rate 0 D x) := by
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (S.centerLaw_of_laws.tendsto_loss ..))
      (tendsto_const_nhds.mul ((S.centerLaw_of_laws.tendsto_loss ..).sub (S.centerLaw_of_laws.tendsto_loss ..))) ?_
    -- positive widths eventually
    filter_upwards [eventually_gt_atTop 0] with t ht
    have g := S.centerLaw_of_laws.center_three D (S.widths_pos_of_pd h) x i j hne hcov hs ht
    change widths a D j * (S.center 0 (hmatAug D' x (t/a)) - _) ≤
      (S.center 0 D' - _) * S.center 0 (hmatAug (cutMat D i) (cutCol x i) (t/a)) at g
    simp only [loss, he, Edges.aug_zero]
    linarith only [g]
  rw [satGapRate, satGap, without_eq, he,
    div_mul_eq_mul_div, le_div_iff₀ (S.widths_pos_of_pd h j)]
  dsimp only [D'] at le
  linarith only [le]

theorem sat_propagate_two (hpd : D.PosDef) (h : S.Sat D i) (x : QCol I)
    {j : I} (hne : i ≠ j) (hcov : ∀ r, r = i ∨ r = j) :
    S.Sat (D + x.cov) i := by
  refine S.sat_propagate_of_bound h x
    (S.rate 0 (cutMat (D + x.cov) i) (cutCol x i) / widths a D j)
    (fun u hu s hs => ?_)
  have hlo : D ≤ D + u • x.cov := le_add_of_nonneg_right (smul_nonneg hu.1.le (col_positive x))
  have hhi : D + u • x.cov ≤ D + x.cov := by
    simpa using add_le_add_right (scalar_order hu.2 (col_positive x)) D
  refine (S.satGapRate_two (pd_of_le hpd hlo) x hs hne hcov).trans ?_
  apply mul_le_mul_of_nonneg_right _ (S.satGap_nonneg _ _ hs)
  exact div_le_div₀ (S.centerLaw_of_laws.rate_nonneg ..)
    (S.centerLaw_of_laws.rate_mono _ (select_mono_matrix _ hhi) _) (S.widths_pos_of_pd hpd j)
    (mul_le_mul_of_nonneg_left (pivot_monotone hlo j) (by positivity))

/-! ## Switching indices -/

theorem satGapRate_eq_zero (h : D.PosDef) (hall : ∀ D' : HMat I, D'.PosDef → S.Sat D' i)
    (x : QCol I) (hs : 0 ≤ s) :
    S.satGapRate D i s x = 0 := by
  have hd := S.deriv_satGap D i s x 0
  rw [zero_smul, add_zero] at hd
  have he : ∀ᶠ u in 𝓝 (0:ℝ), S.satGap (D + u • x.cov) i s = 0 := by
    filter_upwards [pd_near h x] with u hu using hall _ hu hs
  exact (uniqueDiffWithinAt_Iic _).eq_deriv _ hd
    ((hasDerivWithinAt_const _ _ 0).congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds)

/-- Saturation claim through size n on positive definite matrices. -/
def Through (n : ℕ) : Prop :=
  ∀ ⦃K : Type⦄ [Finite K], Nat.card K ≤ n → ∀ D : HMat K, D.PosDef → ∀ i, S.Sat D i

theorem card_cut (i : I) : Nat.card {j // j ≠ i} + 1 = Nat.card I := by
  simpa using Nat.card_congr (eraseEquiv i)

variable {n : ℕ}

theorem sat_switch_aug (ih : S.Through n) (hn : Nat.card I ≤ n)
    (x : QCol I) {t : ℝ}
    (h : (hmatAug D x (t/a)).PosDef) (hsat : S.Sat (hmatAug D x (t/a)) (.inr ())) (i : I) :
    S.Sat (hmatAug D x (t/a)) (.inl i) := by
  have hd : D.PosDef := by
    rw [← recover_ul D x (HMat.diag (fun _ : Unit => t/a))]
    exact pd_select h Sum.inl_injective
  have ht : 0 ≤ t := by
    simpa [widths_aug (S.pos)] using (S.widths_pos_of_pd h (.inr ())).le
  have hcut : (hmatAug (cutMat D i) (cutCol x i) (t/a)).PosDef := by
    let f := Sum.map (Subtype.val : {j // j ≠ i} → I) (id : Unit → Unit)
    have e : (hmatAug D x (t/a)).select f = hmatAug (cutMat D i) (cutCol x i) (t/a) := by
      apply HMat.ext_apply
      rintro (r|⟨⟩) (v|⟨⟩) <;>
        simp [f, cutMat, cutCol, hmatAug, -HMat.mat_select]
      · exact (entry_pick Subtype.val x r).symm
      · exact (entry_pick Subtype.val x v).symm
    rw [← e]
    exact pd_select h (Subtype.val_injective.sumMap Function.injective_id)
  have hc := ih (by simpa [card_cut] using hn) _ hcut (.inr ())
  intro s hs
  apply le_antisymm _ (S.satGap_nonneg _ _ hs)
  have hw : S.without 0 (hmatAug D x (t/a)) (.inl i) =
      S.center 0 (hmatAug (cutMat D i) (cutCol x i) (t/a)) := by
    simpa using S.without_aug_inl 0 0 D x (t/a) i
  rw [satGap, aug_add_wdiag_inl, hw, S.center_aug_of_sat _ _ ht hc,
    S.center_aug_of_sat _ _ ht hsat]
  have hr := S.satGapRate_eq_zero hd (fun D' h' => ih hn D' h' i) x hs
  have hv := ih hn D hd i hs
  rw [satGapRate] at hr
  rw [satGap, without_eq] at hv
  linarith only [hr, congrArg (t * ·) hv, S.center_aug_lower
    (D + wdiag a (atOne i s)) x ht]

include S in
theorem exists_aug (D : HMat (I ⊕ Unit)) :
    ∃ (A : HMat I) (x : QCol I) (t : ℝ), D = hmatAug A x (t/a) := by
  refine ⟨hmatUl D, hmatUr D, a * D.diagonal (.inr ()), ?_⟩
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast S.pos.ne'
  rw [mul_div_cancel_left₀ _ ha]
  apply HMat.ext_apply
  rintro (i|⟨⟩) (j|⟨⟩) <;>
    simp [hmatAug, hmatUl, hmatUr, hmatSelect, -HMat.mat_select, QMat.diag_apply,
      HMat.star_apply]

theorem sat_switch (ih : S.Through n) (hn : Nat.card I ≤ n+1)
    (h : D.PosDef) (hsat : S.Sat D i) (j : I) :
    S.Sat D j := by
  by_cases hj : j = i
  · rwa [hj]
  obtain ⟨A, x, t, e⟩ := S.exists_aug (D.select (eraseEquiv i))
  apply (S.sat_select D (eraseEquiv i) (.inl ⟨j,hj⟩)).mp
  rw [e]
  refine S.sat_switch_aug ih (by have := card_cut i; omega) _ ?_ ?_ _
  · rw [← e]
    exact pd_select h (eraseEquiv i).injective
  · rwa [← e, sat_select]

end Raw.Sky
end Conjectures.Bsd.SpineP677.C09


namespace Conjectures.Bsd.SpineP677.C09

open Filter
open scoped Quaternion Topology Classical


namespace Raw.Sky

variable {G : QGroup} {a n : ℕ}
variable (S : Sky G a) [S.BaseLaw]
variable {I : Type} [Finite I]

theorem center_scalar (d : ℝ) : S.center 0 (HMat.diag (fun _ : Unit => d)) = max (a * d) 0 :=
  by simpa [widths, HMat.diagonal, QMat.diag_apply] using S.center_subsingleton (HMat.diag (fun _ : Unit => d)) ()

theorem center_zero_aug (D : HMat I) (d : ℝ) :
    S.center 0 (hmatAug D 0 d) = S.center 0 D * max (a * d) 0 := by
  rw [hmatAug, ← Edges.block_zero, S.center_block, S.center_scalar]

theorem sat_zero_aug (D : HMat I) {d : ℝ} (hd : 0 ≤ d) :
    S.Sat (hmatAug D 0 d) (.inr ()) := by
  rw [sat_iff]
  intro s hs
  rw [aug_add_wdiag_inr, center_zero_aug, center_zero_aug, max_eq_left (by positivity),
    max_eq_left (by positivity), ← Edges.aug_zero, S.without_aug_inr]
  have ha : 0 < (a : ℝ) := by exact_mod_cast S.pos
  rw [mul_add, mul_div_cancel₀ _ ha.ne']
  ring

theorem sat_smul_one {d : ℝ} (hd : 0 ≤ d) (i : I) :
    S.Sat (d • (1 : HMat I)) i := by
  apply (S.sat_select _ (eraseEquiv i) (.inr ())).mp
  have e : (d • (1 : HMat I)).select (eraseEquiv i) =
      hmatAug (d • (1 : HMat {j // j ≠ i})) 0 d := by
    apply HMat.ext_apply
    have ne (j : {j // j ≠ i}) := j.property
    have ne' (j : {j // j ≠ i}) := Ne.symm j.property
    rintro (j|⟨⟩) (k|⟨⟩) <;>
      simp [hmatAug, -HMat.mat_select, QMat.one_apply, QMat.diag_apply, ne, ne', ← Quaternion.coe_mul_eq_smul, Subtype.ext_iff]
  rw [e]
  exact S.sat_zero_aug _ hd

theorem sat_block_inr {D : HMat I} {i : I} (h : S.Sat D i)
    {J : Type} [Finite J] (D' : HMat J) :
    S.Sat (hmatBlock D' 0 D) (.inr i) := by
  apply (S.sat_select _ (Equiv.sumComm I J) (.inl i)).mp
  rw [show (hmatBlock D' 0 D).select (Equiv.sumComm I J) = hmatBlock D 0 D' by
    apply HMat.ext_apply
    rintro (_|_) (_|_) <;> simp [-HMat.mat_select]]
  exact S.sat_block_inl h _

private theorem split_auxiliary (ih : S.Through n) (hn : 2 ≤ n)
    (D : HMat I) (x : QCol I) (j : I) (d : ℝ)
    (h : (hmatAug D x d).PosDef)
    (hd : ∀ i, i ≠ j → D i j = 0)
    (hx : ∀ i, i ≠ j → x i () = 0) :
    S.Sat (hmatAug D x d) (.inr ()) := by
  let e := (Equiv.sumAssoc {r // r ≠ j} Unit Unit).symm.trans
    (Equiv.sumCongr (eraseEquiv j) (Equiv.refl Unit))
  let B := hmatAug (HMat.diag (fun _ : Unit => D.diagonal j)) (QMat.scalar (x j ())) d
  have hd' (i) (hi : i ≠ j) : D j i = 0 := by
    rw [← HMat.star_apply, hd i hi, star_zero]
  have he : (hmatAug D x d).select e = hmatBlock (cutMat D j) 0 B := by
    apply HMat.ext_apply
    rintro (i|⟨⟩|⟨⟩) (k|⟨⟩|⟨⟩) <;>
      simp [e, cutMat, B, hmatAug, QMat.diag_apply, -HMat.mat_select]
    · exact hd i i.2
    · exact hx i i.2
    · exact hd' k k.2
    · exact hx k k.2
  apply (S.sat_select _ e (.inr (.inr ()))).mp
  have hp := pd_select h e.injective
  rw [he] at hp ⊢
  have hb : B.PosDef := by
    rw [← recover_lr (cutMat D j) 0 B]
    exact pd_select hp Sum.inr_injective
  exact S.sat_block_inr (ih (by simpa) _ hb _) _

private theorem propagate_pair (ih : S.Through n) (hn : Nat.card I ≤ n+1)
    {D : HMat I} (hpd : D.PosDef) {i j : I} (hij : i ≠ j)
    (h : S.Sat D i) (x : QCol I)
    (hd : ∀ k, k ≠ i → k ≠ j → D k j = 0)
    (hx : ∀ k, k ≠ i → k ≠ j → x k () = 0) :
    S.Sat (D + x.cov) j := by
  have hp := pd_of_le hpd (le_add_of_nonneg_right (col_positive x))
  refine S.sat_switch ih hn hp (i := i) ?_ j
  let j' : {k // k ≠ i} := ⟨j, hij.symm⟩
  by_cases hn' : 2 ≤ n
  · obtain ⟨t,hp0⟩ := pd_augment (pd_select hpd (Subtype.val_injective (p := fun k => k ≠ i))) (cutCol x i)
    have ht : 0 < t := by
      simpa [HMat.diagonal, hmatAug, QMat.diag_apply] using pd_diagonal hp0 (.inr ())
    have ha : 0 < (a : ℝ) := by exact_mod_cast S.pos
    refine S.sat_propagate h x (mul_nonneg ht.le ha.le) (fun u hu => ?_)
    rw [mul_div_cancel_right₀ _ ha.ne']
    have hle : D ≤ D + u • x.cov :=
      le_add_of_nonneg_right (smul_nonneg hu.1.le (col_positive x))
    refine S.split_auxiliary ih hn' _ _ j' _ (pd_of_le hp0 ?_) ?_ ?_
    · exact aug_mono (select_mono_matrix _ hle) _ _
    · intro k hk
      have hj : (k : I) ≠ j := fun he => hk (Subtype.ext he)
      rw [cutMat, entry_select]
      simp [col_mul_row_apply, j', hd k k.2 hj, hx k k.2 hj]
    · intro k hk
      simpa [cutCol, entry_pick] using hx k k.2 (fun he => hk (Subtype.ext he))
  · have : Subsingleton {k // k ≠ i} :=
      Finite.card_le_one_iff_subsingleton.mp (by have := card_cut i; omega)
    apply S.sat_propagate_two hpd h x hij
    intro r
    by_cases hr : r = i
    · exact .inl hr
    exact .inr (congrArg Subtype.val (Subsingleton.elim ⟨r,hr⟩ j'))

private def Good (x : QCol I) : Prop :=
  ∀ B : HMat I, B.PosDef → ∃ d : ℝ, ∀ D : HMat I, B ≤ D →
    (hmatAug D x d).PosDef ∧ S.Sat (hmatAug D x d) (.inr ())

private theorem propagate_good {D : HMat I} (hpd : D.PosDef) {i : I}
    (h : S.Sat D i) (x : QCol I) (hg : S.Good (cutCol x i)) :
    S.Sat (D + x.cov) i := by
  obtain ⟨d, hd⟩ := hg (cutMat D i) (pd_select hpd Subtype.val_injective)
  have hd' : 0 < d := by
    simpa [HMat.diagonal, hmatAug, QMat.diag_apply] using pd_diagonal (hd _ le_rfl).1 (.inr ())
  have ha : 0 < (a : ℝ) := by exact_mod_cast S.pos
  refine S.sat_propagate h x (mul_nonneg hd'.le ha.le) (fun u hu => ?_)
  rw [mul_div_cancel_right₀ _ ha.ne']
  exact (hd _ (select_mono_matrix _ (le_add_of_nonneg_right
    (smul_nonneg hu.1.le (col_positive x))))).2

private theorem good_zero : S.Good (0 : QCol I) := by
  intro B hB
  refine ⟨1, fun D h => ⟨?_, S.sat_zero_aug _ zero_le_one⟩⟩
  exact aug_zero_pos (pd_of_le hB h)

private def Single (x : QCol I) (i : I) : Prop := ∀ k, k ≠ i → x k () = 0

omit [S.BaseLaw] in
private theorem good_add {p x : QCol I} {i : I} (hp : S.Good p) (hx : Single x i)
    (step : ∀ (D : HMat I) (d : ℝ), (hmatAug D p d).PosDef →
      S.Sat (hmatAug D p d) (.inr ()) →
      ∀ y : QCol (I ⊕ Unit), Single (QMat.select (Sum.inl : I → I ⊕ Unit) * y) i →
      S.Sat (hmatAug D p d + y.cov) (.inr ())) :
    S.Good (p+x) := by
  intro B hB
  obtain ⟨s,hs,hpd'⟩ := pd_margin hB x.cov
  let t := √s
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have ht' : (B - (t • x).cov).PosDef := by
    rw [cov_scale, Real.sq_sqrt hs.le]
    exact hpd'
  obtain ⟨d, hd⟩ := hp _ ht'
  refine ⟨d + t⁻¹^2, fun D h => ?_⟩
  obtain ⟨hpd, hs⟩ := hd _ (sub_le_sub_right h _)
  let y := qmatVcat (t • x) (t⁻¹ • (1 : QMat Unit Unit))
  rw [rank_augmentation D p x d ht]
  refine ⟨pd_of_le hpd (le_add_of_nonneg_right (col_positive y)), step _ _ hpd hs _ ?_⟩
  intro k hk
  simp [entry_pick, hx k hk]

private theorem good_single (ih : S.Through n) (hn : Nat.card I ≤ n)
    (x : QCol I) (i : I) (hx : Single x i) :
    S.Good x := by
  rw [← zero_add x]
  refine S.good_add S.good_zero hx (fun D d hpd hs y hy => ?_)
  have hn' : Nat.card (I ⊕ Unit) ≤ n+1 := by simpa
  refine S.propagate_pair ih hn' hpd (i := .inl i) (by simp)
    (S.sat_switch ih hn' hpd hs _) y ?_ ?_
  · rintro (k | ⟨⟩) <;> simp [hmatAug]
  · rintro (k | ⟨⟩)
    · exact fun h _ => by simpa [entry_pick] using hy k (by simpa using h)
    · simp

private theorem good_add_single (ih : S.Through n) (hn : Nat.card I ≤ n)
    {p x : QCol I} {i : I} (hp : S.Good p) (hx : Single x i) :
    S.Good (p+x) := by
  refine S.good_add hp hx (fun D d hpd hs y hy => S.propagate_good hpd hs y ?_)
  refine S.good_single ih (by rwa [← Nat.card_congr (eraseProbe I)]) _
    (eraseProbe I i) ?_
  intro k
  obtain ⟨k, rfl⟩ := (eraseProbe I).surjective k
  intro hk
  simpa [cutCol, entry_pick] using hy k (by simpa using hk)

private theorem good_any (ih : S.Through n) (hn : Nat.card I ≤ n)
    (x : QCol I) : S.Good x := by
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∀ y : QCol I, (∀ i, i ∉ s → y i () = 0) → S.Good y by
    exact this Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    rw [show y = 0 by apply QMat.ext; rintro i ⟨⟩; exact hy i (by simp)]
    exact S.good_zero
  | insert i s hi ih' =>
    intro y hy
    let v : QCol I := QMat.single i () (y i ())
    rw [← sub_add_cancel y v]
    refine S.good_add_single ih hn (i := i) (ih' _ ?_) ?_
    · intro k hk
      by_cases e : k = i
      · simp [v, e, QMat.single_apply]
      · simp [v, e, QMat.single_apply, hy k (by simp [hk, e])]
    · intro k hk
      simp [v, hk, QMat.single_apply]

theorem through_all (n : ℕ) : S.Through n := by
  induction n with
  | zero =>
    intro K _ hn D _ i
    have := card_cut i
    omega
  | succ n ih =>
    intro K _ hn D h i
    obtain ⟨d, hd, hle⟩ := pd_lower h
    rw [show D = d • 1 + (D - d • 1) by abel]
    refine nonneg_cov_induction (fun B => S.Sat (d • 1 + B) i)
      ?_ (fun B hb hs x => ?_) (sub_nonneg.mpr hle)
    · rw [add_zero]
      exact S.sat_smul_one hd.le i
    · rw [← add_assoc]
      exact S.propagate_good
        (pd_of_le (pd_smul (finite_one_pos _) hd) (le_add_of_nonneg_right hb)) hs x
        (S.good_any ih (by have := card_cut i; omega) _)

theorem sat_nonneg {D : HMat I} (h : 0 ≤ D) (i) : S.Sat D i := by
  have ht : Tendsto (fun t : ℝ => D + t • (1 : HMat I)) (𝓝[>] 0) (𝓝 D) := by
    simpa using (tendsto_const_nhds (x := D)).add
      ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.smul
        (tendsto_const_nhds (x := (1 : HMat I))))
  apply (S.isClosed_sat i).mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact S.through_all _ le_rfl _ (pd_of_le (pd_smul (finite_one_pos I) ht')
    (le_add_of_nonneg_left h)) i

theorem center_aug_of_nonneg {D : HMat I} {x : QCol I} {d : ℝ} (h : 0 ≤ hmatAug D x d) :
    S.center 0 (hmatAug D x d) = (d * a) * S.center 0 D - S.rate 0 D x := by
  have hd : 0 ≤ d := by
    simpa [hmatAug, HMat.diagonal, QMat.diag_apply] using pivot_nonneg h (.inr ())
  have ha : 0 < (a : ℝ) := by exact_mod_cast S.pos
  have e := mul_div_cancel_right₀ d ha.ne'
  simpa only [e] using S.center_aug_of_sat D x (mul_nonneg hd ha.le)
    (by rw [e]; exact S.sat_nonneg h _)

end Raw.Sky
end Conjectures.Bsd.SpineP677.C09

end

/- C09/Matrix/Repeat and Pivot. Reindexing and block scaling. -/
noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.SpineP677.C10 (qmatVcat)
open Filter
open scoped Quaternion Classical Topology
namespace Conjectures.Bsd.SpineP677.C09
open Raw
variable {G : QGroup} {a : ℕ} {I J K L : Type}
def firstEquiv (i : I) : Unit ⊕ {j // j ≠ i} ≃ I where
  toFun := Sum.elim (fun _ => i) Subtype.val
  invFun j := if h : j = i then .inl () else .inr ⟨j,h⟩
  left_inv := by
    rintro (_|j)
    · simp
    · simp [j.property]
  right_inv := by intro j; by_cases h : j = i <;> simp [h]

@[simp] theorem firstEquiv_inl (i : I) (u : Unit) : firstEquiv i (.inl u) = i := rfl

@[simp] theorem firstEquiv_inr (i : I) (j) : firstEquiv i (.inr j) = j := rfl

theorem card_ne [Finite I] (i : I) : Nat.card {j // j ≠ i} + 1 = Nat.card I := by
  simpa [Nat.card_sum, add_comm] using Nat.card_congr (firstEquiv i)

def oneEquiv (K : Type) (j : J) :
    Unit ⊕ ({i // i ≠ j} ⊕ K) ≃ J ⊕ K :=
  (Equiv.sumAssoc ..).symm.trans
    (Equiv.sumCongr (firstEquiv j) (Equiv.refl K))

def cutFiber (f : L → J) (j : J) :
    {x // f x ≠ j} → {i // i ≠ j} := fun x => ⟨f x, x.2⟩

@[simp] theorem cutFiber_val (f : L → J) (j : J) (x) :
    (cutFiber f j x).val = f x := rfl

@[simp] theorem fiberSize_cutFiber [Finite L] (f : L → J) (j : J) (i) :
    fiberSize (cutFiber f j) i = fiberSize f i.val :=
  Nat.card_congr
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.2⟩
      invFun := fun x => ⟨⟨x.val, by rw [x.2]; exact i.2⟩, Subtype.ext x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def fiberEquiv (K : Type) (f : L → J) (j : J) :
    {x // f x = j} ⊕ ({x // f x ≠ j} ⊕ K) ≃ L ⊕ K :=
  (Equiv.sumAssoc ..).symm.trans
    (Equiv.sumCongr (Equiv.sumCompl _) (Equiv.refl K))

def onesCol (I : Type) [Finite I] : QCol I :=
  QMat.select (fun _ => ())

@[simp] theorem onesCol_apply (I : Type) [Finite I] (i j) : onesCol I i j = 1 := by
  simp [onesCol, QMat.select_apply]


namespace Raw.Sky
variable (S : Sky G a) [S.BaseLaw]
theorem center_block_scale [Finite I] [Finite J] (D : HMat I) (P : QMat I J) (U : HMat J)
    (B : Edges I Packet) {s : ℝ} (hs : 0 ≤ s) :
    S.center (B.block 0 0) (hmatBlock D (s • P) (s^2 • U)) =
      (s^2) ^ Nat.card J * S.center (B.block 0 0) (hmatBlock D P U) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let f := Sum.elim (fun _ : I => (1:ℝ)) (fun _ : J => s)
  have he : hmatBlock D (s • P) (s^2 • U) = (hmatBlock D P U).push (HMat.diag f).mat := by
    apply HMat.ext_apply
    intro i j
    rw [push_diag]
    cases i <;> cases j <;> simp [f, pow_two, star_smul, star_trivial]
  rw [he, S.center_scale]
  · rw [Fintype.prod_sum_type]
    simp [f, Nat.card_eq_fintype_card]
  · rintro (_|_)
    · exact zero_le_one
    exact hs
  · rintro (_|_) hn
    · exact (hn rfl).elim
    rintro (_|_) <;> simp

end Raw.Sky
end Conjectures.Bsd.SpineP677.C09
end
