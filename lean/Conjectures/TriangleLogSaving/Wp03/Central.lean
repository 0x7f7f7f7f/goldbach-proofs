import Conjectures.TriangleLogSaving.Wp03.Defs
import Conjectures.TriangleLogSaving.D02dV2

/- Uses ZUpper.Jc from kamyururi's TriangleLogSaving.D02dV2. -/
noncomputable section
namespace WTot
open MeasureTheory Set ZUpper

private def err (h x : ℝ) := (WTot.psi (x+h)-WTot.psi x-h)^2
private def V (X h : ℝ) := Jc X h / h^2
private def cutoff (X : ℝ) := X * Real.exp (-(Real.log X)^(2/3:ℝ))

private lemma jc_pos (X h : ℝ) : 0 ≤ Jc X h :=
  setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _

private lemma v_pos (X h : ℝ) : 0 ≤ V X h :=
  div_nonneg (jc_pos X h) (sq_nonneg _)

private lemma jc_int {X : ℝ} (h : ℝ) (hx : 0 < X) :
    Jc X h = ∫ x in X..2*X, err h x := by
  rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2*X),
    ← integral_Icc_eq_integral_Ioc]
  rfl

private lemma split_jc {X h u : ℝ} (hx : 0 < X) (hu : 0 ≤ u) (hux : u ≤ X)
    (ih : IntegrableOn (err h) (Icc X (2*X)))
    (iu : IntegrableOn (err u) (Icc X (2*X)))
    (iv : IntegrableOn (err (h-u)) (Icc X (2*X)))
    (iv' : IntegrableOn (err (h-u)) (Icc (2*X) (2*(2*X)))) :
    Jc X h ≤ 2 * (Jc X u + Jc X (h-u) + Jc (2*X) (h-u)) := by
  have hx2 : X ≤ 2*X := by linarith
  have hx4 : 2*X ≤ 2*(2*X) := by linarith
  have ih' := (intervalIntegrable_iff_integrableOn_Icc_of_le hx2).mpr ih
  have iu' := (intervalIntegrable_iff_integrableOn_Icc_of_le hx2).mpr iu
  have ia := (intervalIntegrable_iff_integrableOn_Icc_of_le hx2).mpr iv
  have ib := (intervalIntegrable_iff_integrableOn_Icc_of_le hx4).mpr iv'
  have iall := ia.trans ib
  have ist : IntervalIntegrable (err (h-u)) volume (X+u) (2*X+u) := by
    apply iall.mono_set
    rw [uIcc_of_le (by linarith : X+u ≤ 2*X+u), uIcc_of_le (hx2.trans hx4)]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have ish : IntervalIntegrable (fun x => err (h-u) (x+u)) volume X (2*X) := by
    simpa only [add_sub_cancel_right] using ist.comp_add_right u
  have hp : ∀ x ∈ Icc X (2*X), err h x ≤ 2 * (err u x + err (h-u) (x+u)) := by
    intro x _
    unfold err
    rw [show x+u+(h-u) = x+h by ring]
    nlinarith [sq_nonneg ((WTot.psi (x+u)-WTot.psi x-u) -
      (WTot.psi (x+h)-WTot.psi (x+u)-(h-u)))]
  have hm := intervalIntegral.integral_mono_on hx2 ih' ((iu'.add ish).const_mul 2) hp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iu' ish,
    intervalIntegral.integral_comp_add_right] at hm
  rw [jc_int h hx, jc_int u hx, jc_int (h-u) hx, jc_int (h-u) (show 0 < 2*X by positivity), add_assoc, intervalIntegral.integral_add_adjacent_intervals ia ib]
  exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) iall)) (by norm_num))

private lemma bins (s : Finset ℕ) {f : ℝ → ℝ} {H : ℝ}
    (hf : IntegrableOn f (Icc 1 H)) (hp : ∀ t, 0 ≤ f t)
    (a b : ℕ → ℝ) (hs : ∀ i ∈ s, 1 ≤ a i ∧ a i ≤ b i ∧ b i ≤ H)
    (hd : ∀ i j : ℕ, i < j → b i ≤ a j) :
    (∑ i ∈ s, ∫ t in a i..b i, f t) ≤ ∫ t in Set.Icc 1 H, f t := by
  let D := fun i => Ioc (a i) (b i)
  have hsub : ∀ i ∈ s, D i ⊆ Icc 1 H :=
    fun i hi => Ioc_subset_Icc_self.trans (Icc_subset_Icc (hs i hi).1 (hs i hi).2.2)
  have hdis : (s : Set ℕ).PairwiseDisjoint D := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact Ioc_disjoint_Ioc_of_le (hd i j h)
    · exact (Ioc_disjoint_Ioc_of_le (hd j i h)).symm
  calc
    _ = ∑ i ∈ s, ∫ t in D i, f t :=
      Finset.sum_congr rfl fun i hi => intervalIntegral.integral_of_le (hs i hi).2.1
    _ = ∫ t in ⋃ i ∈ s, D i, f t :=
      (integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) hdis
        (fun i hi => hf.mono_set (hsub i hi))).symm
    _ ≤ _ := setIntegral_mono_set hf (Filter.Eventually.of_forall hp)
      (Filter.Eventually.of_forall (show (⋃ i ∈ s, D i) ⊆ Icc 1 H from iUnion₂_subset hsub))

private lemma av {X h : ℝ} (hx : 0 < X) (hh : 4 ≤ h)
    (hX : h ≤ X) (hi : h ≤ cutoff X) (hi' : h ≤ cutoff (2*X))
    (ig : ∀ t ∈ Icc 1 (cutoff X), IntegrableOn (err t) (Icc X (2*X)))
    (ig' : ∀ t ∈ Icc 1 (cutoff (2*X)), IntegrableOn (err t) (Icc (2*X) (2*(2*X))))
    (iv : IntegrableOn (V X) (Icc 1 (cutoff X)))
    (iv' : IntegrableOn (V (2*X)) (Icc 1 (cutoff (2*X)))) :
    Jc X h / h ≤ 8 * ((∫ t in h/4..h/2, V X t) +
      (∫ t in h-h/2..h-h/4, V X t) + ∫ t in h-h/2..h-h/4, V (2*X) t) := by
  have hpos : 0 < h := by linarith
  have hab : h/4 ≤ h/2 := by linarith
  have i1 : IntervalIntegrable (V X) volume (h/4) (h/2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (iv.mono_set (Icc_subset_Icc (by linarith) (by linarith)))
  have refl (Y : ℝ) (hY : h ≤ cutoff Y) (iy : IntegrableOn (V Y) (Icc 1 (cutoff Y))) :
      IntervalIntegrable (fun u => V Y (h-u)) volume (h/4) (h/2) := by
    have ia : IntervalIntegrable (V Y) volume (h-h/2) (h-h/4) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (iy.mono_set (Icc_subset_Icc (by linarith) (by linarith)))
    simpa only [sub_sub_cancel] using ia.symm.comp_sub_left h
  have i2 := refl X hi iv
  have i3 := refl (2*X) hi' iv'
  have hp : ∀ u ∈ Icc (h/4) (h/2), V X h ≤ 2 * (V X u + V X (h-u) + V (2*X) (h-u)) := by
    rintro u ⟨hu,hu'⟩
    have e := split_jc (h:=h) (u:=u) hx (by linarith) (by linarith)
      (ig h ⟨by linarith, hi⟩) (ig u ⟨by linarith, by linarith⟩)
      (ig (h-u) ⟨by linarith, by linarith⟩) (ig' (h-u) ⟨by linarith, by linarith⟩)
    have aux (Y t : ℝ) (ht : 0 < t) (hle : t ≤ h) : Jc Y t / h^2 ≤ V Y t :=
      div_le_div_of_nonneg_left (jc_pos Y t) (by positivity) (pow_le_pow_left₀ ht.le hle 2)
    refine (div_le_div_of_nonneg_right e (sq_nonneg h)).trans ?_
    rw [mul_div_assoc, add_div, add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (aux X u (by linarith) (by linarith)) (aux X (h-u) (by linarith) (by linarith)))
      (aux (2*X) (h-u) (by linarith) (by linarith))) (by norm_num)
  have hm := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (((i1.add i2).add i3).const_mul 2) hp
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left] at hm
  rw [show Jc X h / h = 4 * ((h/2-h/4) * V X h) by unfold V; field_simp; ring]
  linarith

private lemma sum_av {s : Finset ℕ} {a b c d : ℕ → ℝ} {u v w : ℝ}
    (h : ∀ i ∈ s, a i ≤ 8 * (b i + c i + d i))
    (h1 : ∑ i ∈ s, b i ≤ u) (h2 : ∑ i ∈ s, c i ≤ v) (h3 : ∑ i ∈ s, d i ≤ w) :
    ∑ i ∈ s, a i ≤ 8 * (u + v + w) := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (by norm_num)

private lemma aa {x y : ℝ} (h : 4 ≤ x) (hh : x ≤ y) :
    1 ≤ x/4 ∧ x/4 ≤ x/2 ∧ x/2 ≤ y := by
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma bb {x y : ℝ} (h : 4 ≤ x) (hh : x ≤ y) :
    1 ≤ x-x/2 ∧ x-x/2 ≤ x-x/4 ∧ x-x/4 ≤ y := by
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma cc {x y : ℝ} (h : 2*x ≤ y) : x/2 ≤ y/4 := by linarith
private lemma dd {x y : ℝ} (h : 2*x ≤ y) (hp : 0 ≤ x) : x-x/4 ≤ y-y/2 := by linarith

private lemma collect_aux (s : Finset ℕ) (d : ℕ → ℝ) (U H K : ℝ)
    (hu1 : U ≤ H) (hu2 : U ≤ K)
    (hs : ∀ i ∈ s, 4 ≤ d i ∧ d i ≤ U)
    (hd : ∀ i j : ℕ, i < j → 2 * d i ≤ d j) (dp : ∀ i, 0 ≤ d i)
    (f g : ℝ → ℝ) (pf : ∀ t, 0 ≤ f t) (pg : ∀ t, 0 ≤ g t)
    (iv : IntegrableOn f (Icc 1 H))
    (iv' : IntegrableOn g (Icc 1 K)) (a : ℕ → ℝ)
    (hc : ∀ i ∈ s, a i ≤ 8 * ((∫ t in d i/4..d i/2, f t) +
      (∫ t in d i-d i/2..d i-d i/4, f t) +
      ∫ t in d i-d i/2..d i-d i/4, g t)) :
    (∑ i ∈ s, a i) ≤ 8 * (((∫ t in Icc 1 H, f t) +
      ∫ t in Icc 1 H, f t) + ∫ t in Icc 1 K, g t) := by
  apply sum_av (a := a)
    (b := fun i => ∫ t in d i/4..d i/2, f t)
    (c := fun i => ∫ t in d i-d i/2..d i-d i/4, f t)
    (d := fun i => ∫ t in d i-d i/2..d i-d i/4, g t) hc
  · exact bins s iv pf (fun i => d i/4) (fun i => d i/2)
      (fun i hi => aa (hs i hi).1 ((hs i hi).2.trans hu1))
      (fun i j hij => cc (hd i j hij))
  · exact bins s iv pf (fun i => d i - d i/2) (fun i => d i - d i/4)
      (fun i hi => bb (hs i hi).1 ((hs i hi).2.trans hu1))
      (fun i j hij => dd (hd i j hij) (dp i))
  · exact bins s iv' pg (fun i => d i - d i/2) (fun i => d i - d i/4)
      (fun i hi => bb (hs i hi).1 ((hs i hi).2.trans hu2))
      (fun i j hij => dd (hd i j hij) (dp i))

private lemma collect (s : Finset ℕ) (d : ℕ → ℝ) (X U : ℝ)
    (hx0 : 0 < X) (hu : U ≤ X) (hu1 : U ≤ cutoff X) (hu2 : U ≤ cutoff (2*X))
    (hs : ∀ i ∈ s, 4 ≤ d i ∧ d i ≤ U)
    (hd : ∀ i j : ℕ, i < j → 2 * d i ≤ d j) (dp : ∀ i, 0 ≤ d i)
    (ig : ∀ t ∈ Icc 1 (cutoff X), IntegrableOn (err t) (Icc X (2*X)))
    (ig' : ∀ t ∈ Icc 1 (cutoff (2*X)), IntegrableOn (err t) (Icc (2*X) (2*(2*X))))
    (iv : IntegrableOn (V X) (Icc 1 (cutoff X)))
    (iv' : IntegrableOn (V (2*X)) (Icc 1 (cutoff (2*X)))) :
    (∑ i ∈ s, Jc X (d i) / d i) ≤ 8 * (((∫ t in Icc 1 (cutoff X), V X t) +
      ∫ t in Icc 1 (cutoff X), V X t) + ∫ t in Icc 1 (cutoff (2*X)), V (2*X) t) := by
  have hc : ∀ i ∈ s, Jc X (d i) / d i ≤ 8 * ((∫ t in d i/4..d i/2, V X t) +
      (∫ t in d i-d i/2..d i-d i/4, V X t) +
      ∫ t in d i-d i/2..d i-d i/4, V (2*X) t) := by
    intro i hi
    obtain ⟨h1,h2⟩ := hs i hi
    exact av hx0 h1 (h2.trans hu) (h2.trans hu1) (h2.trans hu2) ig ig' iv iv'
  exact collect_aux s d U _ _ hu1 hu2 hs hd dp (V X) (V (2*X)) (v_pos X)
    (v_pos (2*X)) iv iv' (fun i => Jc X (d i) / d i) hc

theorem central (h : B3) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 10 ≤ X → ∀ k : ℕ,
    (∑ i ∈ (Finset.range k).filter (fun i : ℕ => 4 ≤ (2:ℝ)^i ∧
      (2:ℝ)^i ≤ X * Real.exp (-(Real.log (2*X))^(2/3:ℝ))),
      ZUpper.Jc X ((2:ℝ)^i)/(2:ℝ)^i) ≤ C * X * (Real.log (2*X))^2 := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨32*C, by positivity, fun X hx k => ?_⟩
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hl := Real.log_le_log hx0 (show X ≤ 2*X by linarith)
  have hl0 := Real.log_nonneg hx1
  let d := fun i : ℕ => (2:ℝ)^i
  let U := X * Real.exp (-(Real.log (2*X))^(2/3:ℝ))
  let s := (Finset.range k).filter (fun i => 4 ≤ d i ∧ d i ≤ U)
  have hu : U ≤ X := by
    dsimp only [U]
    exact mul_le_of_le_one_right hx0.le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (Real.rpow_nonneg (hl0.trans hl) _)))
  have hu1 : U ≤ cutoff X := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (Real.rpow_le_rpow hl0 hl (by norm_num)))) hx0.le
  have hu2 : U ≤ cutoff (2*X) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hs : ∀ i ∈ s, 4 ≤ d i ∧ d i ≤ U := fun _ hi => (Finset.mem_filter.mp hi).2
  have hd (i j : ℕ) (hij : i < j) : 2 * d i ≤ d j := by
    dsimp only [d]
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hij
  obtain ⟨ig,iv,ub⟩ := hb X hx
  obtain ⟨ig',iv',ub'⟩ := hb (2*X) (by linarith)
  change IntegrableOn (V X) (Icc 1 (cutoff X)) at iv
  change IntegrableOn (V (2*X)) (Icc 1 (cutoff (2*X))) at iv'
  change ∀ t ∈ Icc 1 (cutoff X), IntegrableOn (err t) (Icc X (2*X)) at ig
  change ∀ t ∈ Icc 1 (cutoff (2*X)), IntegrableOn (err t) (Icc (2*X) (2*(2*X))) at ig'
  change (∫ t in Icc 1 (cutoff X), V X t) ≤ C * X * (Real.log X)^2 at ub
  change (∫ t in Icc 1 (cutoff (2*X)), V (2*X) t) ≤ C * (2*X) * (Real.log (2*X))^2 at ub'
  change (∑ i ∈ s, Jc X (d i) / d i) ≤ _
  refine (collect s d X U hx0 hu hu1 hu2 hs hd (by intro i; unfold d; positivity) ig ig' iv iv').trans ?_
  have e := add_le_add (add_le_add ub ub) ub'
  refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 2)
    (show 0 ≤ C*X by positivity)]

end WTot
