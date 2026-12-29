import Mathlib

namespace Approx115

open scoped Pointwise

theorem approx (b : ℕ) (f : (Fin b → ℝ) → ℝ) (hf : Continuous f)
    (R ε : ℝ) (_hR : 0 < R) (hε : 0 < ε) :
    ∃ g : (Fin b → ℝ) → ℝ,
      g ∈ Submodule.span ℝ {h : (Fin b → ℝ) → ℝ |
        ∃ t : Fin b → ℝ, (∀ i, 0 ≤ t i) ∧ h = fun x => Real.exp (-(∑ i, t i * x i))} ∧
      ∀ x : Fin b → ℝ, (∀ i, 0 ≤ x i) →
        |f (fun i => min (x i) R) - g x| ≤ ε := by
  classical
  let S : Set ((Fin b → ℝ) → ℝ) := {h |
    ∃ t : Fin b → ℝ, (∀ i, 0 ≤ t i) ∧ h = fun x => Real.exp (-(∑ i, t i * x i))}
  let V := Submodule.span ℝ S
  have h1 : (1 : (Fin b → ℝ) → ℝ) ∈ V := by
    apply Submodule.subset_span
    exact ⟨0, fun _ => le_rfl, by funext x; simp⟩
  have hm : V * V ≤ V := by
    unfold V
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    intro g hg
    obtain ⟨_, ⟨t,ht,rfl⟩, _, ⟨u,hu,rfl⟩, rfl⟩ := Set.mem_mul.mp hg
    refine ⟨t+u, fun i => add_nonneg (ht i) (hu i), ?_⟩
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      neg_add, Real.exp_add]
  let E (x : Fin b → ℝ) (i : Fin b) := Real.exp (-x i)
  let A : Subalgebra ℝ C(Fin b → ℝ, ℝ) := {
    carrier := {g | (fun x => g (E x)) ∈ V}, add_mem' := fun {_ _} hg hh => V.add_mem hg hh
    algebraMap_mem' := by
      intro r
      rw [Algebra.algebraMap_eq_smul_one]
      change (fun x => r • (1 : ℝ)) ∈ V
      exact V.smul_mem r h1
    mul_mem' := by
      intro g h hg hh
      exact hm (Submodule.mul_mem_mul hg hh)
  }
  have hmem (g : C(Fin b → ℝ, ℝ)) : g ∈ A ↔ (fun x => g (E x)) ∈ V := Iff.rfl
  have sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    let g : C(Fin b → ℝ, ℝ) := ⟨fun v => v i, continuous_apply i⟩
    refine ⟨fun v => v i, ⟨g, (hmem g).mpr ?_, rfl⟩, hi⟩
    dsimp only [g, E, ContinuousMap.coe_mk]
    apply Submodule.subset_span
    refine ⟨fun j => if i = j then 1 else 0, fun j => by by_cases heq : i = j <;> simp [heq], ?_⟩
    funext x
    simp [ite_mul]
  let L (y : Fin b → ℝ) (i : Fin b) := -Real.log (max (y i) (Real.exp (-R)))
  have hL : Continuous L := by
    refine continuous_pi fun i => Continuous.neg (Continuous.log ?_ ?_)
    · exact (continuous_apply i).max continuous_const
    · intro y
      exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
  let F : C(Fin b → ℝ, ℝ) := ⟨f ∘ L, hf.comp hL⟩
  obtain ⟨g,hg,ha⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      sep F (isCompact_Icc (a := (0 : Fin b → ℝ)) (b := 1)) hε
  refine ⟨fun x => g (E x), (hmem g).mp hg, ?_⟩
  intro x hx
  have he : E x ∈ Set.Icc (0 : Fin b → ℝ) 1 :=
    ⟨fun i => (Real.exp_pos _).le, fun i => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx i))⟩
  have hel : L (E x) = fun i => min (x i) R := by
    funext i
    unfold L E
    rcases le_total (x i) R with hi | hi
    · rw [max_eq_left (Real.exp_le_exp.mpr (neg_le_neg hi)), Real.log_exp, neg_neg,
        min_eq_left hi]
    · rw [max_eq_right (Real.exp_le_exp.mpr (neg_le_neg hi)), Real.log_exp, neg_neg,
        min_eq_right hi]
  rw [← hel, abs_sub_comm, ← Real.norm_eq_abs]
  exact (ha (E x) he).le

end Approx115

namespace Moment115

theorem bound (b : ℕ) (M : ℕ → ℕ) (p : (l : ℕ) → Fin (M l) → ℝ)
    (N : (l : ℕ) → Fin (M l) → Fin b → ℕ) (D : ℕ → ℝ)
    (hp : ∀ l, 0 < D l ∧ (∀ j, 0 ≤ p l j ∧ 0 < ∑ i, N l j i) ∧ ∑ j, p l j = 1)
    (hD : Filter.Tendsto D Filter.atTop Filter.atTop)
    (hm : ∀ k : ℕ, ∃ C : ℝ, ∀ l, (∑ j, p l j * (((∑ i, N l j i).descFactorial k : ℕ) : ℝ)) ≤
      C*(D l)^k) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l in Filter.atTop, (∑ j, p l j * (∑ i, (N l j i : ℝ) / D l)^k) ≤ C := by
  obtain ⟨C,hC⟩ := hm k
  let A : ℝ := (2*(k:ℝ))^k
  have hA : 0 ≤ A := by unfold A; positivity
  have hpow (n : ℕ) : (n:ℝ)^k ≤ A + 2^k*(n.descFactorial k : ℝ) := by
    have hn : n^k ≤ (2*k)^k + 2^k*n.descFactorial k := by
      by_cases h : 2*k ≤ n
      · calc
          n^k ≤ (2*(n+1-k))^k := Nat.pow_le_pow_left (by omega) _
          _ = 2^k*(n+1-k)^k := mul_pow _ _ _
          _ ≤ 2^k*n.descFactorial k := Nat.mul_le_mul_left _ (n.pow_sub_le_descFactorial k)
          _ ≤ _ := Nat.le_add_left _ _
      · exact (Nat.pow_le_pow_left (le_of_not_ge h) _).trans (Nat.le_add_right _ _)
    unfold A
    exact_mod_cast hn
  refine ⟨A + 2^k * |C| + 1, by positivity, ?_⟩
  filter_upwards [hD.eventually (Filter.eventually_ge_atTop (1:ℝ))] with l hl
  let m (j : Fin (M l)) := ∑ i, N l j i
  have hd : 0 < D l ^ k := pow_pos (hp l).1 _
  calc
    _ = (∑ j, p l j * (m j : ℝ)^k) / D l ^ k := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_div, ← Nat.cast_sum, div_pow, ← mul_div_assoc]
    _ ≤ (A + 2^k * (C * D l ^ k)) / D l ^ k := by
      apply div_le_div_of_nonneg_right _ hd.le
      calc
        _ ≤ ∑ j, (p l j * A + 2^k * (p l j * ((m j).descFactorial k : ℝ))) := by
          apply Finset.sum_le_sum
          intro j _
          exact (mul_le_mul_of_nonneg_left (hpow (m j)) ((hp l).2.1 j).1).trans_eq (by ring)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (hp l).2.2, one_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC l) (by positivity))
    _ ≤ _ := by
      apply (div_le_iff₀ hd).mpr
      rw [add_mul, add_mul, ← mul_assoc]
      have ha := le_mul_of_one_le_right hA (one_le_pow₀ hl (n := k))
      have hc := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self C) (show 0 ≤ (2:ℝ)^k by positivity)) hd.le
      exact (add_le_add ha hc).trans (le_add_of_nonneg_right (by positivity))

end Moment115

namespace Ratio115

open MeasureTheory Filter Set Topology

theorem ratio : (by
  classical
  exact (∀ (b : ℕ) (a : Fin b → ℝ) (r : ℝ) (w : ℝ → ℝ),
 (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 → 0 < r → (∀ x, 0 ≤ w x) →
 MeasureTheory.IntegrableOn w (Set.Icc (0:ℝ) 2) → (∫ s in (0:ℝ)..2, w s) = 1 →
∀ (M : ℕ → ℕ) (p : (l : ℕ) → Fin (M l) → ℝ)
 (N : (l : ℕ) → Fin (M l) → Fin b → ℕ) (D : ℕ → ℝ),
 (∀ l, 0 < D l ∧ (∀ j, 0 ≤ p l j ∧ 0 < ∑ i, N l j i) ∧ ∑ j, p l j = 1) →
 Filter.Tendsto D Filter.atTop Filter.atTop →
let E := fun (l : ℕ) (f : (Fin b → ℝ) → ℝ) =>
 ∑ j, p l j*f (fun i => N l j i/D l)
let L := fun (f : (Fin b → ℝ) → ℝ) => ∫ s in (0:ℝ)..2, w s*f (fun i => 2*r*s*a i)
let conv := fun f => Filter.Tendsto (fun l => E l f) Filter.atTop (nhds (L f))
(∀ f, Continuous f → (∃ C, ∀ x, |f x| ≤ C) → conv f) →
∀ i, Filter.Tendsto (fun l => E l (fun x => |x i/(∑ j, x j)-a i|)) Filter.atTop (nhds 0))) := by
  classical
  intro b a r w ha hsum hr hw hint _ M p N D hdata _ E L conv hc i
  let S := fun x : Fin b → ℝ => ∑ j, x j
  let F := fun x : Fin b → ℝ => |x i / S x - a i|
  let δ := fun n : ℕ => (1:ℝ) / (n+1)
  let g := fun n (x : Fin b → ℝ) =>
    min 1 ((|x i - a i*S x| + δ n) / max (δ n) (S x))
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hm (n : ℕ) (x : Fin b → ℝ) : 0 < max (δ n) (S x) :=
    (hd n).trans_le (le_max_left _ _)
  have hgc (n : ℕ) : Continuous (g n) := by
    have hsc : Continuous S := by unfold S; fun_prop
    dsimp only [g]
    fun_prop (disch := exact fun x => (hm n x).ne')
  have hgb (n : ℕ) (x : Fin b → ℝ) : |g n x| ≤ 1 := by
    have hg0 : 0 ≤ g n x := le_min zero_le_one
      (div_nonneg (add_nonneg (abs_nonneg _) (hd n).le) (hm n x).le)
    rw [abs_of_nonneg hg0]
    exact min_le_left _ _
  have hcv (n : ℕ) : conv (g n) := hc _ (hgc n) ⟨1, hgb n⟩
  let Y := fun (s : ℝ) (j : Fin b) => 2*r*s*a j
  have hY (s : ℝ) : S (Y s) = 2*r*s := by
    dsimp only [Y, S]
    rw [← Finset.mul_sum, hsum, mul_one]
  have hpoint (s : ℝ) (hs : 0 < s) :
      Tendsto (fun n => w s * g n (Y s)) atTop (𝓝 0) := by
    have hs' : 0 < 2*r*s := by positivity
    have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hden : Tendsto (fun n => max (δ n) (2*r*s)) atTop (𝓝 (2*r*s)) := by
      simpa only [max_eq_right hs'.le] using
        (hδ.max (tendsto_const_nhds (x := 2*r*s)))
    have hnum : Y s i - a i*(2*r*s) = 0 := by dsimp only [Y]; ring
    simp only [g, hnum, abs_zero, zero_add, hY]
    simpa only [Pi.div_apply, zero_div, min_eq_right zero_le_one, mul_zero] using
      (tendsto_const_nhds (x := w s)).mul
        ((tendsto_const_nhds (x := (1:ℝ))).min (hδ.div hden hs'.ne'))
  have hL : Tendsto (fun n => L (g n)) atTop (𝓝 0) := by
    have hw' : Integrable w (volume.restrict (Ioc (0:ℝ) 2)) := hint.mono_set Ioc_subset_Icc_self
    have hm' (n : ℕ) : AEStronglyMeasurable (fun s => w s * g n (Y s))
        (volume.restrict (Ioc (0:ℝ) 2)) := by
      have hcont : Continuous Y := by unfold Y; fun_prop
      exact hw'.aestronglyMeasurable.mul ((hgc n).comp hcont).aestronglyMeasurable
    have hb (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 2), ‖w s * g n (Y s)‖ ≤ w s := by
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw s)]
      exact mul_le_of_le_one_right (hw s) (hgb n _)
    have hl := tendsto_integral_of_dominated_convergence
      (F := fun n s => w s * g n (Y s)) (f := fun _ => (0:ℝ)) w hm' hw' hb (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hpoint s hs.1)
    simpa only [L, Y, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
      integral_zero] using hl
  have hdom (n : ℕ) (x : Fin b → ℝ) (hx : ∀ j, 0 ≤ x j) (hs : 0 < S x) : F x ≤ g n x := by
    have ha1 : a i ≤ 1 := hsum ▸ Finset.single_le_sum (f := a) (fun j _ => ha j)
      (Finset.mem_univ i)
    have hxi : x i / S x ≤ 1 := (div_le_one hs).mpr
      (Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i))
    have h0 := div_nonneg (hx i) hs.le
    have h1 : F x ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [ha i], by linarith⟩
    refine le_min h1 ?_
    rcases le_total (S x) (δ n) with h | h
    · rw [max_eq_left h]
      exact h1.trans ((le_div_iff₀ (hd n)).mpr (by rw [one_mul]; exact le_add_of_nonneg_left (abs_nonneg _)))
    · rw [max_eq_right h]
      dsimp only [F]
      rw [show x i / S x - a i = (x i - a i*S x)/S x by field_simp, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (hd n).le) hs.le
  have hub (n l : ℕ) : E l F ≤ E l (g n) := by
    apply Finset.sum_le_sum
    intro j _
    have hj := ((hdata l).2.1 j)
    have hd' := (hdata l).1
    apply mul_le_mul_of_nonneg_left _ hj.1
    apply hdom n _ (fun k => by positivity)
    dsimp only [S]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_pos (by exact_mod_cast hj.2) hd'
  change Tendsto (fun l => E l F) atTop (𝓝 0)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro z hz
    filter_upwards with l
    exact hz.trans_le (Finset.sum_nonneg fun j _ =>
      mul_nonneg ((hdata l).2.1 j).1 (abs_nonneg _))
  · intro z hz
    obtain ⟨n, hn⟩ := (hL.eventually_lt_const hz).exists
    filter_upwards [(tendsto_order.mp (hcv n)).2 z hn] with l hl
    exact (hub n l).trans_lt hl

end Ratio115

namespace Clock115
open Filter MeasureTheory
noncomputable section

variable {b : ℕ} {M : ℕ → ℕ}

def avg (p : ∀ l, Fin (M l) → ℝ) (X : ∀ l, Fin (M l) → (Fin b → ℝ))
    (l : ℕ) (f : (Fin b → ℝ) → ℝ) := ∑ j, p l j * f (X l j)

def lim (w : ℝ → ℝ) (Y : ℝ → (Fin b → ℝ)) (f : (Fin b → ℝ) → ℝ) :=
  ∫ s in (0:ℝ)..2, w s * f (Y s)

def lap (b : ℕ) := {h : (Fin b → ℝ) → ℝ |
  ∃ t : Fin b → ℝ, (∀ i, 0 ≤ t i) ∧ h = fun x => Real.exp (-(∑ i, t i * x i))}

variable (p : ∀ l, Fin (M l) → ℝ) (X : ∀ l, Fin (M l) → (Fin b → ℝ))
    (w : ℝ → ℝ) (Y : ℝ → Fin b → ℝ)

theorem spanLimit (hw : IntervalIntegrable w volume 0 2) (hY : Continuous Y)
    (hLap : ∀ t : Fin b → ℝ, (∀ i, 0 ≤ t i) →
      let f := fun x : Fin b → ℝ => Real.exp (-(∑ i, t i * x i))
      Tendsto (fun l => avg p X l f) atTop (nhds (lim w Y f)))
    (g : (Fin b → ℝ) → ℝ) (hg : g ∈ Submodule.span ℝ (lap b)) :
    Continuous g ∧ Tendsto (fun l => avg p X l g) atTop (nhds (lim w Y g)) := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, ht, rfl⟩ := hf
    exact ⟨by fun_prop, hLap t ht⟩
  | zero =>
    refine ⟨continuous_const, ?_⟩
    simp [avg, lim]
  | add f g _ _ hf hg =>
    refine ⟨hf.1.add hg.1, ?_⟩
    have hi := hw.mul_continuousOn (hf.1.comp hY).continuousOn
    have hj := hw.mul_continuousOn (hg.1.comp hY).continuousOn
    have e : lim w Y (f + g) = lim w Y f + lim w Y g := by
      simp only [lim, Pi.add_apply, mul_add]
      exact intervalIntegral.integral_add hi hj
    rw [e]
    simpa only [avg, Pi.add_apply, mul_add, Finset.sum_add_distrib] using hf.2.add hg.2
  | smul c f _ hf =>
    refine ⟨continuous_const.smul hf.1, ?_⟩
    have e : lim w Y (c • f) = c * lim w Y f := by
      simp only [lim, Pi.smul_apply, smul_eq_mul, mul_left_comm (w _) c,
        intervalIntegral.integral_const_mul]
    rw [e]
    simpa only [avg, Pi.smul_apply, smul_eq_mul, mul_left_comm (p _ _) c,
      Finset.mul_sum] using hf.2.const_mul c

theorem truncError (x : Fin b → ℝ) (hx : ∀ i, 0 ≤ x i)
    (f : (Fin b → ℝ) → ℝ) (k : ℕ) (C R δ : ℝ)
    (hC : 0 ≤ C) (hR : 0 < R) (hd : 0 < δ) (hbig : 2 * C ≤ δ * R)
    (hf : ∀ z : Fin b → ℝ, (∀ i, 0 ≤ z i) → |f z| ≤ C * (∑ i, z i)^k) :
    |f x - f (fun i => min (x i) R)| ≤ δ * (∑ i, x i)^(k+1) := by
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  by_cases h : ∀ i, x i ≤ R
  · simp only [min_eq_left (h _), sub_self, abs_zero]
    exact mul_nonneg hd.le (pow_nonneg hs _)
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hl : R ≤ ∑ i, x i := hi.le.trans
    (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i))
  have hc : ∀ i, 0 ≤ min (x i) R := fun j => le_min (hx j) hR.le
  have hp : (∑ j, min (x j) R)^k ≤ (∑ j, x j)^k :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hc j)
      (Finset.sum_le_sum fun j _ => min_le_left _ _) _
  calc
    _ ≤ |f x| + |f (fun j => min (x j) R)| := abs_sub _ _
    _ ≤ C * (∑ j, x j)^k + C * (∑ j, x j)^k := add_le_add (hf x hx) ((hf _ hc).trans (mul_le_mul_of_nonneg_left hp hC))
    _ = (2 * C) * (∑ j, x j)^k := by ring
    _ ≤ (δ * (∑ j, x j)) * (∑ j, x j)^k :=
      mul_le_mul_of_nonneg_right (hbig.trans (mul_le_mul_of_nonneg_left hl hd.le)) (pow_nonneg hs _)
    _ = _ := by rw [pow_succ]; ring

theorem prodBound (k : Fin b → ℕ) (x : Fin b → ℝ) (hx : ∀ i, 0 ≤ x i) :
    |∏ i, x i ^ k i| ≤ 1 * (∑ i, x i)^(∑ i, k i) := by
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  rw [one_mul, abs_of_nonneg (Finset.prod_nonneg (fun i _ => pow_nonneg (hx i) _))]
  suffices ∀ s : Finset (Fin b), ∏ i ∈ s, x i ^ k i ≤ (∑ i, x i)^(∑ i ∈ s, k i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (hx i)
      (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)) _) ih
      (Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _) (pow_nonneg hs _)

theorem limError (hY : Continuous Y)
    (hw : ∀ t, 0 ≤ w t) (hwi : IntervalIntegrable w volume 0 2)
    (hw1 : (∫ s in (0:ℝ)..2, w s) = 1)
    (f g : (Fin b → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (δ : ℝ) (he : ∀ s ∈ Set.Icc (0:ℝ) 2, |f (Y s) - g (Y s)| ≤ δ) :
    |lim w Y f - lim w Y g| ≤ δ := by
  have hi : IntervalIntegrable (fun s => w s * f (Y s)) volume 0 2 :=
    hwi.mul_continuousOn (hf.comp hY).continuousOn
  have hj : IntervalIntegrable (fun s => w s * g (Y s)) volume 0 2 :=
    hwi.mul_continuousOn (hg.comp hY).continuousOn
  unfold lim
  rw [← intervalIntegral.integral_sub hi hj]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  calc
    _ ≤ ∫ s in (0:ℝ)..2, w s * δ := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hi.sub hj).abs (hwi.mul_const δ)
      intro s hs
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw s)]
      exact mul_le_mul_of_nonneg_left (he s hs) (hw s)
    _ = δ := by rw [intervalIntegral.integral_mul_const, hw1, one_mul]

theorem avgError (l : ℕ) (hp : ∀ j, 0 ≤ p l j) (hp1 : ∑ j, p l j = 1)
    (f g h : (Fin b → ℝ) → ℝ) (C δ : ℝ) (hd : 0 < δ)
    (hm : avg p X l h ≤ C) (he : ∀ j, |f (X l j) - g (X l j)| ≤ δ * h (X l j) + δ) :
    |avg p X l f - avg p X l g| ≤ δ * C + δ := by
  unfold avg at *
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, (δ * (p l j * h (X l j)) + δ * p l j) := by
      refine Finset.sum_le_sum ?_
      intro j _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp j)]
      exact (mul_le_mul_of_nonneg_left (he j) (hp j)).trans_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, mul_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hm hd.le) _

theorem transfer (hp : ∀ l j, 0 ≤ p l j) (hp1 : ∀ l, ∑ j, p l j = 1)
    (hX : ∀ l j i, 0 ≤ X l j i) (hw : ∀ s, 0 ≤ w s)
    (hwi : IntervalIntegrable w volume 0 2) (hw1 : (∫ s in (0:ℝ)..2, w s) = 1)
    (hY : Continuous Y) (T : ℝ) (hT : 0 < T)
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 2, ∀ i, 0 ≤ Y s i ∧ Y s i ≤ T)
    (hLap : ∀ t : Fin b → ℝ, (∀ i, 0 ≤ t i) →
      let f := fun x : Fin b → ℝ => Real.exp (-(∑ i, t i * x i))
      Tendsto (fun l => avg p X l f) atTop (nhds (lim w Y f)))
    (hm : ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ l in atTop,
        avg p X l (fun x => (∑ i, x i)^k) ≤ A)
    (f : (Fin b → ℝ) → ℝ) (hf : Continuous f) (k : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x : Fin b → ℝ, (∀ i, 0 ≤ x i) → |f x| ≤ C * (∑ i, x i)^k) :
    Tendsto (fun l => avg p X l f) atTop (nhds (lim w Y f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A, hA, hmA⟩ := hm (k+1)
  let δ := ε / (A+3)
  have hd : 0 < δ := by unfold δ; positivity
  let R := max T (2*C/δ)
  have hR : 0 < R := hT.trans_le (le_max_left _ _)
  have hbig : 2*C ≤ δ * R := by
    rw [mul_comm δ R]; exact (div_le_iff₀ hd).mp (le_max_right T (2*C/δ))
  obtain ⟨g, hg, hg'⟩ := Approx115.approx b f hf R δ hR hd
  obtain ⟨hgc, hgl⟩ := spanLimit p X w Y hwi hY hLap g hg
  have hnear : |lim w Y g - lim w Y f| ≤ δ := by
    rw [abs_sub_comm]
    apply limError w Y hY hw hwi hw1 f g hf hgc
    intro s hs
    have e : (fun i => min (Y s i) R) = Y s :=
      funext fun i => min_eq_left ((hB s hs i).2.trans (le_max_left _ _))
    simpa only [e] using hg' (Y s) (fun i => (hB s hs i).1)
  filter_upwards [hmA, Metric.tendsto_nhds.mp hgl δ hd] with l hml hgl'
  rw [Real.dist_eq] at hgl' ⊢
  have had : |avg p X l f - avg p X l g| ≤ δ * A + δ := by
    apply avgError p X l (hp l) (hp1 l) f g _ A δ hd hml
    intro j
    exact (abs_sub_le _ (f (fun i => min (X l j i) R)) _).trans
      (add_le_add (truncError _ (hX l j) f k C R δ hC hR hd hbig hbound) (hg' _ (hX l j)))
  calc
    _ ≤ |avg p X l f - avg p X l g| + |avg p X l g - lim w Y f| := abs_sub_le _ _ _
    _ ≤ δ * A + δ + (|avg p X l g - lim w Y g| + |lim w Y g - lim w Y f|) := add_le_add had (abs_sub_le _ _ _)
    _ < δ * A + δ + (δ + δ) := add_lt_add_right (add_lt_add_of_lt_of_le hgl' hnear) _
    _ = ε := by
      rw [show δ*A+δ+(δ+δ) = δ*(A+3) by ring]
      exact div_mul_cancel₀ ε (by positivity)

theorem supportBound (a : Fin b → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1) (r : ℝ)
    (hr : 0 < r) :
    ∀ s ∈ Set.Icc (0:ℝ) 2, ∀ i, 0 ≤ 2*r*s*a i ∧ 2*r*s*a i ≤ 4*r := by
  intro s hs i
  have hai : a i ≤ 1 := (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans_eq ha1
  have h2r : 0 ≤ 2*r := by positivity
  have hsr := mul_nonneg h2r hs.1
  refine ⟨mul_nonneg hsr (ha i), ?_⟩
  exact (mul_le_of_le_one_right hsr hai).trans
    ((mul_le_mul_of_nonneg_left hs.2 h2r).trans_eq (by ring))

theorem tests (b : ℕ) (conv : ((Fin b → ℝ) → ℝ) → Prop)
    (ht : ∀ f : (Fin b → ℝ) → ℝ, Continuous f → ∀ (k : ℕ) (C : ℝ), 0 ≤ C →
      (∀ x, (∀ i, 0 ≤ x i) → |f x| ≤ C * (∑ i, x i)^k) → conv f) :
    (∀ f, Continuous f → (∃ C, ∀ x, |f x| ≤ C) → conv f) ∧
      (∀ k : Fin b → ℕ, conv (fun x => ∏ i, x i^k i)) := by
  constructor
  · rintro f hf ⟨C,hC⟩
    refine ht f hf 0 C ((abs_nonneg _).trans (hC 0)) ?_
    intro x _
    simpa only [pow_zero, mul_one] using hC x
  · intro k
    exact ht (fun x => ∏ i, x i^k i) (by fun_prop) (∑ i, k i) 1 zero_le_one (prodBound k)

end
end Clock115

theorem Conjectures.EdgePublic.TothClockVarianceShares : (by
  classical
  exact (∀ (b : ℕ) (a : Fin b → ℝ) (r : ℝ) (w : ℝ → ℝ),
 (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 → 0 < r → (∀ x, 0 ≤ w x) →
 MeasureTheory.IntegrableOn w (Set.Icc (0:ℝ) 2) → (∫ s in (0:ℝ)..2, w s) = 1 →
∀ (M : ℕ → ℕ) (p : (l : ℕ) → Fin (M l) → ℝ)
 (N : (l : ℕ) → Fin (M l) → Fin b → ℕ) (D : ℕ → ℝ),
 (∀ l, 0 < D l ∧ (∀ j, 0 ≤ p l j ∧ 0 < ∑ i, N l j i) ∧ ∑ j, p l j = 1) →
 Filter.Tendsto D Filter.atTop Filter.atTop →
let E := fun (l : ℕ) (f : (Fin b → ℝ) → ℝ) =>
 ∑ j, p l j*f (fun i => N l j i/D l)
let L := fun (f : (Fin b → ℝ) → ℝ) => ∫ s in (0:ℝ)..2, w s*f (fun i => 2*r*s*a i)
let conv := fun f => Filter.Tendsto (fun l => E l f) Filter.atTop (nhds (L f))
(∀ k : ℕ, ∃ C : ℝ, ∀ l, (∑ j, p l j * (((∑ i, N l j i).descFactorial k : ℕ) : ℝ)) ≤ C*(D l)^k) →
(∀ t : Fin b → ℝ, (∀ i, 0 ≤ t i) → conv (fun x => Real.exp (-(∑ i, t i*x i)))) →
(∀ f, Continuous f → (∃ C, ∀ x, |f x| ≤ C) → conv f) ∧
(∀ k : Fin b → ℕ, conv (fun x => ∏ i, x i^k i)) ∧
∀ i, Filter.Tendsto (fun l => E l (fun x => |x i/(∑ j, x j)-a i|)) Filter.atTop (nhds 0))) := by
  classical
  intro b a r w ha ha1 hr hw hwi hw1 M p N D hp hD E L conv hm hl
  let X := fun (l : ℕ) (j : Fin (M l)) (i : Fin b) => (N l j i : ℝ)/D l
  let Y := fun (s : ℝ) (i : Fin b) => 2*r*s*a i
  have hx : ∀ l j i, 0 ≤ X l j i :=
    fun l j i => div_nonneg (Nat.cast_nonneg _) (hp l).1.le
  have hy : Continuous Y := by unfold Y; fun_prop
  have hb := Clock115.supportBound a ha ha1 r hr
  have hi : IntervalIntegrable w MeasureTheory.volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hwi
  have ht := Clock115.transfer p X w Y (fun l j => ((hp l).2.1 j).1)
    (fun l => (hp l).2.2) hx hw hi hw1 hy (4*r) (by positivity) hb hl
    (Moment115.bound b M p N D hp hD hm)
  obtain ⟨hc, ht'⟩ := Clock115.tests b conv ht
  exact ⟨hc, ht', Ratio115.ratio b a r w ha ha1 hr hw hwi hw1 M p N D hp hD hc⟩
