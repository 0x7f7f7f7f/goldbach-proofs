import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationLower.AL02WedgeToShow

/- Adapted from the merged ShaPackE proofs, openai/math, Apache-2.0. -/
noncomputable section
namespace Conjectures.Bsd.ShaActivationLower.Wedge
open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaPackA
open Conjectures.Bsd.ShaPackE
open Conjectures.Bsd.ShaPackE.Activation
open Conjectures.Bsd.ShaPackE.Chi

universe u

/-! ## Elementary parameter bounds replacing upstream tactic -/

private lemma exp_le_L (p : Param) : Real.exp 1e100 ≤ p.L := by
  have ht : Real.exp 1e100 ≤ (p.t : ℝ) := p.t_big
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    exact this
  have hL_eq : p.L = (p.t : ℝ) * Real.log 2 * 100 := by
    simp only [Param.L, Param.h, Param.X, Param.r_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hL_eq]
  have ht_pos : 0 ≤ (p.t : ℝ) := (Real.exp_pos _).le.trans ht
  nlinarith

private lemma L_pos (p : Param) : 0 < p.L :=
  (Real.exp_pos _).trans_le (exp_le_L p)

private lemma scope_pos (p : Param) : 0 < scope p :=
  Real.rpow_pos_of_pos (L_pos p) _

private lemma const_le_L_rpow (p : Param) {c ε : ℝ} (hε : (1e-4 : ℝ) ≤ ε) (hc : c ≤ 1e90) :
    c ≤ p.L ^ ε := by
  have h1 : Real.exp 1e100 ≤ p.L := exp_le_L p
  have h2 : (Real.exp 1e100) ^ ε ≤ p.L ^ ε :=
    Real.rpow_le_rpow (Real.exp_pos _).le h1 (by linarith)
  rw [← Real.exp_mul] at h2
  have h3 : 1e100 * ε + 1 ≤ Real.exp (1e100 * ε) := Real.add_one_le_exp _
  linarith

private lemma div_L_rpow_le (p : Param) {a b : ℝ} (hdiff : (1e-4 : ℝ) ≤ b - a)
    {c : ℝ} (hc : c ≤ 1e90) :
    c / p.L ^ b ≤ 1 / p.L ^ a := by
  have hLp : 0 < p.L := L_pos p
  have hpa : 0 < p.L ^ a := Real.rpow_pos_of_pos hLp a
  have hpb : 0 < p.L ^ b := Real.rpow_pos_of_pos hLp b
  have hsplit : p.L ^ b = p.L ^ a * p.L ^ (b - a) := by
    rw [← Real.rpow_add hLp, add_sub_cancel]
  rw [hsplit, div_le_div_iff₀ (mul_pos hpa (Real.rpow_pos_of_pos hLp _)) hpa, one_mul]
  have hbound : c ≤ p.L ^ (b - a) := const_le_L_rpow p hdiff hc
  nlinarith

private lemma L_rpow_mul_div (p : Param) {m a b : ℝ} :
    p.L ^ a * (m / p.L ^ b) = m / p.L ^ (b - a) := by
  have hLp : 0 < p.L := L_pos p
  have hsplit : p.L ^ b = p.L ^ a * p.L ^ (b - a) := by
    rw [← Real.rpow_add hLp, add_sub_cancel]
  rw [hsplit]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hLp a), ne_of_gt (Real.rpow_pos_of_pos hLp (b - a))]

private lemma sq_add_two_le (a b : ℝ) : (a + 2 * b) ^ 2 ≤ 2 * a ^ 2 + 8 * b ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * b)]

private lemma sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma sq_add_three_w_le (a b c : ℝ) :
    (a + b + 2 * c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 12 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 2 * c), sq_nonneg (b - 2 * c)]

/-! ## Activation.Criterion helpers -/

private lemma rebound {X : Type u} [Flags X] (y f n h : X)
    (s : size n ^ 2 = size f ^ 2)
    (d : dist y h ^ 2 ≤ size f ^ 2)
    (o : 0 ≤ pair n y) (p : size f ^ 2 ≤ pair f h) :
    dist y (cadd h n) ^ 2 ≤ 2 * size (cadd f n) * size h := by
  rw [dist_comm, dist_sq_eq, size_sq_cadd]
  rw [dist_comm, dist_sq_eq] at d
  linarith only [d, o, p, s, pair_cadd f n h, pair_cadd h n y,
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm n h, pair_le (cadd f n) h]

lemma shift_compare {X : Type u} [Flags X] {T : X → X} (h : Isometry T) (x y : X) :
    dist (T x) x ≤ dist (T y) y + 2 * dist x y := by
  refine (dist_triangle4 (T x) (T y) y x).trans_eq ?_
  rw [h.dist_eq, dist_comm y x]
  ring

lemma leakage_nonneg {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    0 ≤ leak p δ := by
  refine setIntegral_nonneg measurableSet_Icc fun t ht => ?_
  obtain ⟨_, _, _, h, _⟩ := k.shield t ht
  exact (gap_nonneg ..).trans h

lemma leakage_control {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ)
    {g : ℝ → ℝ} (hint : IntegrableOn g (band p))
    (hle : ∀ t ∈ band p, g t ≤ 2 * δ t + m / p.L ^ (0.9 : ℝ)) :
    ∫ t in band p, g t ≤ 2 * leak p δ + m / p.L ^ (0.79 : ℝ) := by
  refine (setIntegral_mono_on hint ((k.integrable.const_mul _).add (integrable_const _))
      measurableSet_Icc hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (k.integrable.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  refine add_le_add le_rfl ?_
  have hsp : 0 ≤ scope p := (scope_pos p).le
  have hvol : max (scope p - -scope p) 0 = 2 * p.L ^ (0.1 : ℝ) := by
    rw [show scope p - -scope p = 2 * scope p by ring, max_eq_left (by linarith)]
    rfl
  rw [hvol, mul_assoc, L_rpow_mul_div p, show (0.9 : ℝ) - 0.1 = 0.8 by norm_num, mul_div_assoc']
  have hc : 2 / p.L ^ (0.8 : ℝ) ≤ 1 / p.L ^ (0.79 : ℝ) :=
    div_L_rpow_le p (by norm_num) (by norm_num)
  have hmul : m * (2 / p.L ^ (0.8 : ℝ)) ≤ m * (1 / p.L ^ (0.79 : ℝ)) :=
    mul_le_mul_of_nonneg_left hc k.nonneg
  calc 2 * m / p.L ^ (0.8 : ℝ)
      = m * (2 / p.L ^ (0.8 : ℝ)) := by ring
    _ ≤ m * (1 / p.L ^ (0.79 : ℝ)) := hmul
    _ = m / p.L ^ (0.79 : ℝ) := by ring

lemma leakage_overlap {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    ∫ t in band p, len (cut f t ⊓ cut n (-t)) ≤
      2 * leak p δ + m / p.L ^ (0.79 : ℝ) := by
  refine leakage_control k (gap_cadd_clip f n (scope_pos p).le).1 fun t ht => ?_
  obtain ⟨-, H, -, hb, ha⟩ := k.shield t ht
  have h := (sub_le_gap _ _).trans (gap_inf_left_le (cut f t) (cut n (-t)) H)
  linarith only [h, hb, ha, gap_nonneg (cut n (-t)) H]

lemma leakage_displacement {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    ∫ t in band p, gap (cut (push e n : X) t) (cut n t) ≤
      2 * leak p δ + m / p.L ^ (0.79 : ℝ) := by
  have hp := (volume : Measure ℝ).measurePreserving_neg
  have hm : MeasurableEmbedding (fun t : ℝ => -t) := measurableEmbedding_neg
  have hband : Neg.neg ⁻¹' band p = band p := by
    ext t
    simp [band, neg_le, and_comm]
  let pn : X := push e n
  have hint_all : Integrable (fun t : ℝ => gap (cut pn t) (cut n t)) :=
    integrable_gap_cut pn n
  have hint : IntegrableOn (fun t : ℝ => gap (cut pn (-t)) (cut n (-t))) (Neg.neg ⁻¹' band p) :=
    (hp.integrableOn_comp_preimage hm).mpr (hint_all.integrableOn (s := band p))
  rw [← hp.setIntegral_preimage_emb hm, hband]
  rw [hband] at hint
  refine leakage_control k hint fun t ht => ?_
  simp only [k.auto.toPush.cut_push]
  obtain ⟨hc, H, he, hb, ha⟩ := k.shield t ht
  rw [← total_obj] at hc
  refine (gap_triangle _ H _).trans ?_
  have hg := k.auto.gap_eq (cut n (-t)) H
  rw [he] at hg
  linarith only [hb, ha, hc, hg, len_le_total (cut f t ⊔ H),
    len_val (cut f t) H, gap_sub_rev H (cut n (-t))]

lemma leakage_opposite_sq {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    size (cadd f n) ^ 2 ≤ m / p.L ^ (0.49 : ℝ) + p.L ^ (0.2 : ℝ) * leak p δ := by
  let clip' (x : X) := clip x (-scope p) (scope p)
  have hLp : 0 < p.L := L_pos p
  have hcut : size (cadd (clip' f) (clip' n)) ^ 2 ≤
      8 * scope p * (2 * leak p δ + m / p.L ^ (0.79 : ℝ)) :=
    (size_cadd_clip (scope_pos p).le k.center).trans
      (mul_le_mul_of_nonneg_left (leakage_overlap k) (by linarith [scope_pos p]))
  have hdist : dist (cadd f n) (cadd (clip' f) (clip' n)) ≤ dist f (clip' f) + dist n (clip' n) :=
    dist_cadd_le f n (clip' f) (clip' n)
  have hsize : size (cadd f n) ≤ dist f (clip' f) + dist n (clip' n) + size (cadd (clip' f) (clip' n)) := by
    linarith only [size_triangle (cadd f n) (cadd (clip' f) (clip' n)), hdist]
  have hsq : size (cadd f n) ^ 2 ≤
      3 * (dist f (clip' f) ^ 2 + dist n (clip' n) ^ 2 + size (cadd (clip' f) (clip' n)) ^ 2) := by
    have h1 := sq_le_sq₀ (size_nonneg (cadd f n)) (by
      have := dist_nonneg (x := f) (y := clip' f)
      have := dist_nonneg (x := n) (y := clip' n)
      have := size_nonneg (cadd (clip' f) (clip' n))
      linarith) |>.mpr hsize
    exact h1.trans (sq_add_three_le _ _ _)
  have hterm1 : 6 * (m / p.L ^ (0.5 : ℝ)) ≤ (1 / 2) * (m / p.L ^ (0.49 : ℝ)) := by
    have h := div_L_rpow_le p (a := 0.49) (b := 0.5) (by norm_num) (c := 12) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h k.nonneg
    have hmul' : 12 * (m / p.L ^ (0.5 : ℝ)) ≤ m / p.L ^ (0.49 : ℝ) := by
      simpa only [mul_div_assoc', mul_one, mul_comm, mul_left_comm] using hmul
    linarith
  have hterm2 : 24 * (p.L ^ (0.1 : ℝ) * (m / p.L ^ (0.79 : ℝ))) ≤ (1 / 2) * (m / p.L ^ (0.49 : ℝ)) := by
    rw [L_rpow_mul_div p, show (0.79 : ℝ) - 0.1 = 0.69 by norm_num]
    have h := div_L_rpow_le p (a := 0.49) (b := 0.69) (by norm_num) (c := 48) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h k.nonneg
    have hmul' : 48 * (m / p.L ^ (0.69 : ℝ)) ≤ m / p.L ^ (0.49 : ℝ) := by
      simpa only [mul_div_assoc', mul_one, mul_comm, mul_left_comm] using hmul
    linarith
  have hterm3 : 48 * (p.L ^ (0.1 : ℝ) * leak p δ) ≤ p.L ^ (0.2 : ℝ) * leak p δ := by
    have hpow : p.L ^ (0.2 : ℝ) = p.L ^ (0.1 : ℝ) * p.L ^ (0.1 : ℝ) := by
      rw [← Real.rpow_add hLp]; norm_num
    have h48 : (48 : ℝ) ≤ p.L ^ (0.1 : ℝ) := const_le_L_rpow p (by norm_num) (by norm_num)
    have hl : 0 ≤ leak p δ := leakage_nonneg k
    have h1 : 48 * p.L ^ (0.1 : ℝ) ≤ p.L ^ (0.2 : ℝ) := by
      rw [hpow]
      nlinarith [Real.rpow_pos_of_pos hLp (0.1 : ℝ)]
    nlinarith
  have hsc : scope p = p.L ^ (0.1 : ℝ) := rfl
  rw [hsc] at hcut
  linarith only [hsq, k.tail_f, k.tail_n, hcut, hterm1, hterm2, hterm3]

lemma leakage_isom {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    Isometry (push e : X → X) :=
  Isometry.of_dist_eq fun x y =>
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((k.auto.dist_push_sq x y).trans (one_mul _))

lemma leakage_shift_sq {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    dist (push e n : X) n ^ 2 ≤ m / p.L ^ (0.49 : ℝ) + p.L ^ (0.2 : ℝ) * leak p δ := by
  let y := clip n (-scope p) (scope p)
  have hLp : 0 < p.L := L_pos p
  have hr := neg_le_self (scope_pos p).le
  have hy : dist (push e y : X) y ^ 2 ≤
      4 * scope p * (2 * leak p δ + m / p.L ^ (0.79 : ℝ)) := by
    have he : len (push e y : X) = len y := (k.auto.len_push y).trans (one_mul _)
    refine (dist_sq_cap ?_ (inCap_clip _ hr)).trans ?_
    · unfold y
      rw [k.auto.toPush.push_clip]
      exact inCap_clip _ hr
    rw [d1_eq_of_len_eq he, ← mul_assoc]
    unfold y
    rw [k.auto.toPush.push_clip, gap_clip _ _ hr,
      show (scope p - -scope p) * 2 = 4 * scope p by ring]
    exact mul_le_mul_of_nonneg_left (leakage_displacement k) (by linarith [scope_pos p])
  have hcmp := shift_compare (leakage_isom k) n y
  have hsq : dist (push e n : X) n ^ 2 ≤
      2 * dist (push e y : X) y ^ 2 + 8 * dist n y ^ 2 := by
    have h1 := sq_le_sq₀ dist_nonneg (by
      have := dist_nonneg (x := (push e y : X)) (y := y)
      have := dist_nonneg (x := n) (y := y)
      linarith) |>.mpr hcmp
    exact h1.trans (sq_add_two_le _ _)
  have hsc : scope p = p.L ^ (0.1 : ℝ) := rfl
  rw [hsc] at hy
  have hterm1 : 8 * (p.L ^ (0.1 : ℝ) * (m / p.L ^ (0.79 : ℝ))) ≤ (1 / 2) * (m / p.L ^ (0.49 : ℝ)) := by
    rw [L_rpow_mul_div p, show (0.79 : ℝ) - 0.1 = 0.69 by norm_num]
    have h := div_L_rpow_le p (a := 0.49) (b := 0.69) (by norm_num) (c := 16) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h k.nonneg
    have hmul' : 16 * (m / p.L ^ (0.69 : ℝ)) ≤ m / p.L ^ (0.49 : ℝ) := by
      simpa only [mul_div_assoc', mul_one, mul_comm, mul_left_comm] using hmul
    linarith
  have hterm2 : 8 * (m / p.L ^ (0.5 : ℝ)) ≤ (1 / 2) * (m / p.L ^ (0.49 : ℝ)) := by
    have h := div_L_rpow_le p (a := 0.49) (b := 0.5) (by norm_num) (c := 16) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h k.nonneg
    have hmul' : 16 * (m / p.L ^ (0.5 : ℝ)) ≤ m / p.L ^ (0.49 : ℝ) := by
      simpa only [mul_div_assoc', mul_one, mul_comm, mul_left_comm] using hmul
    linarith
  have hterm3 : 16 * (p.L ^ (0.1 : ℝ) * leak p δ) ≤ p.L ^ (0.2 : ℝ) * leak p δ := by
    have hpow : p.L ^ (0.2 : ℝ) = p.L ^ (0.1 : ℝ) * p.L ^ (0.1 : ℝ) := by
      rw [← Real.rpow_add hLp]; norm_num
    have h16 : (16 : ℝ) ≤ p.L ^ (0.1 : ℝ) := const_le_L_rpow p (by norm_num) (by norm_num)
    have hl : 0 ≤ leak p δ := leakage_nonneg k
    have h1 : 16 * p.L ^ (0.1 : ℝ) ≤ p.L ^ (0.2 : ℝ) := by
      rw [hpow]
      nlinarith [Real.rpow_pos_of_pos hLp (0.1 : ℝ)]
    nlinarith
  linarith only [hsq, hy, k.tail_n, hterm1, hterm2, hterm3]

lemma leakage_transport {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
    {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ)
    (y h : X) (s : size n ^ 2 = size f ^ 2)
    (d : dist y h ^ 2 ≤ size f ^ 2)
    (o : 0 ≤ pair n y) (q : size f ^ 2 ≤ pair f h)
    (small : size h ^ 2 ≤ m * p.L ^ (0.02 : ℝ))
    (absorb : dist (push e h : X) h ^ 2 ≤ m / p.L ^ (0.15 : ℝ)) :
    dist (push e y : X) y ^ 2 ≤ m / p.L ^ (0.14 : ℝ) + p.L * leak p δ := by
  have hLp : 0 < p.L := L_pos p
  have hd := rebound y f n h s d o q
  have hamgm : 2 * size (cadd f n) * size h ≤
      p.L ^ (0.25 : ℝ) * size (cadd f n) ^ 2 + size h ^ 2 / p.L ^ (0.25 : ℝ) := by
    let α := p.L ^ (0.25 : ℝ)
    have hα : 0 < α := Real.rpow_pos_of_pos hLp _
    have hsq : 0 ≤ (α * size (cadd f n) - size h) ^ 2 := sq_nonneg _
    have hdiv : 2 * size (cadd f n) * size h ≤ (α ^ 2 * size (cadd f n) ^ 2 + size h ^ 2) / α := by
      rw [le_div_iff₀ hα]
      nlinarith
    calc 2 * size (cadd f n) * size h
        ≤ (α ^ 2 * size (cadd f n) ^ 2 + size h ^ 2) / α := hdiv
      _ = α * size (cadd f n) ^ 2 + size h ^ 2 / α := by
          field_simp [ne_of_gt hα]
  have hd_raw : dist y (cadd h n) ^ 2 ≤
      m / p.L ^ (0.24 : ℝ) + p.L ^ (0.45 : ℝ) * leak p δ + m / p.L ^ (0.23 : ℝ) := by
    have h1 : p.L ^ (0.25 : ℝ) * size (cadd f n) ^ 2 ≤
        p.L ^ (0.25 : ℝ) * (m / p.L ^ (0.49 : ℝ) + p.L ^ (0.2 : ℝ) * leak p δ) :=
      mul_le_mul_of_nonneg_left (leakage_opposite_sq k) (Real.rpow_pos_of_pos hLp _).le
    rw [mul_add, L_rpow_mul_div p, show (0.49 : ℝ) - 0.25 = 0.24 by norm_num,
      ← mul_assoc, ← Real.rpow_add hLp, show (0.25 : ℝ) + 0.2 = 0.45 by norm_num] at h1
    have h2 : size h ^ 2 / p.L ^ (0.25 : ℝ) ≤ m / p.L ^ (0.23 : ℝ) := by
      refine (div_le_div_of_nonneg_right small (Real.rpow_pos_of_pos hLp _).le).trans_eq ?_
      rw [show (m * p.L ^ (0.02 : ℝ)) / p.L ^ (0.25 : ℝ) = m * (p.L ^ (0.02 : ℝ) / p.L ^ (0.25 : ℝ)) by ring,
        ← Real.rpow_sub hLp, show (0.02 : ℝ) - 0.25 = -0.23 by norm_num,
        Real.rpow_neg hLp.le, div_eq_mul_inv]
    linarith only [hd, hamgm, h1, h2]
  have hd' : dist y (cadd h n) ^ 2 ≤ m / p.L ^ (0.2 : ℝ) + p.L ^ (0.8 : ℝ) * leak p δ := by
    have ha : m / p.L ^ (0.24 : ℝ) ≤ (1 / 2) * (m / p.L ^ (0.2 : ℝ)) := by
      have hc := div_L_rpow_le p (a := 0.2) (b := 0.24) (by norm_num) (c := 2) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hc k.nonneg
      have hmul' : 2 * (m / p.L ^ (0.24 : ℝ)) ≤ m / p.L ^ (0.2 : ℝ) := by
        simpa only [mul_div_assoc', mul_one, mul_comm, mul_left_comm] using hmul
      linarith
    have hb : m / p.L ^ (0.23 : ℝ) ≤ (1 / 2) * (m / p.L ^ (0.2 : ℝ)) := by
      have hc := div_L_rpow_le p (a := 0.2) (b := 0.23) (by norm_num) (c := 2) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hc k.nonneg
      have hmul' : 2 * (m / p.L ^ (0.23 : ℝ)) ≤ m / p.L ^ (0.2 : ℝ) := by
        simpa only [mul_div_assoc', mul_one, mul_comm, mul_left_comm] using hmul
      linarith
    have hl : p.L ^ (0.45 : ℝ) * leak p δ ≤ p.L ^ (0.8 : ℝ) * leak p δ := by
      have h1 : (1 : ℝ) ≤ p.L ^ (0.35 : ℝ) := const_le_L_rpow p (by norm_num) (by norm_num)
      have hpow : p.L ^ (0.8 : ℝ) = p.L ^ (0.45 : ℝ) * p.L ^ (0.35 : ℝ) := by
        rw [← Real.rpow_add hLp]; norm_num
      have h2 : p.L ^ (0.45 : ℝ) ≤ p.L ^ (0.8 : ℝ) := by
        rw [hpow]; nlinarith [Real.rpow_pos_of_pos hLp (0.45 : ℝ)]
      exact mul_le_mul_of_nonneg_right h2 (leakage_nonneg k)
    linarith only [hd_raw, ha, hb, hl]
  have hcmp := shift_compare (leakage_isom k) y (cadd h n)
  rw [k.auto.push_cadd] at hcmp
  have hstep : dist (push e y : X) y ≤
      dist (push e h : X) h + dist (push e n : X) n + 2 * dist y (cadd h n) := by
    linarith only [hcmp, dist_cadd_le (push e h : X) (push e n) h n]
  have hsq : dist (push e y : X) y ^ 2 ≤
      3 * dist (push e h : X) h ^ 2 + 3 * dist (push e n : X) n ^ 2 + 12 * dist y (cadd h n) ^ 2 := by
    have h1 := sq_le_sq₀ dist_nonneg (by
      have := dist_nonneg (x := (push e h : X)) (y := h)
      have := dist_nonneg (x := (push e n : X)) (y := n)
      have := dist_nonneg (x := y) (y := cadd h n)
      linarith) |>.mpr hstep
    exact h1.trans (sq_add_three_w_le _ _ _)
  have hm1 : 3 * (m / p.L ^ (0.15 : ℝ)) ≤ (1 / 3) * (m / p.L ^ (0.14 : ℝ)) := by
    have hc := div_L_rpow_le p (a := 0.14) (b := 0.15) (by norm_num) (c := 9) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hc k.nonneg
    have hmul' : 9 * (m / p.L ^ (0.15 : ℝ)) ≤ m / p.L ^ (0.14 : ℝ) := by
      simpa only [mul_div_assoc', mul_one, mul_comm, mul_left_comm] using hmul
    linarith
  have hm2 : 3 * (m / p.L ^ (0.49 : ℝ)) ≤ (1 / 3) * (m / p.L ^ (0.14 : ℝ)) := by
    have hc := div_L_rpow_le p (a := 0.14) (b := 0.49) (by norm_num) (c := 9) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hc k.nonneg
    have hmul' : 9 * (m / p.L ^ (0.49 : ℝ)) ≤ m / p.L ^ (0.14 : ℝ) := by
      simpa only [mul_div_assoc', mul_one, mul_comm, mul_left_comm] using hmul
    linarith
  have hm3 : 12 * (m / p.L ^ (0.2 : ℝ)) ≤ (1 / 3) * (m / p.L ^ (0.14 : ℝ)) := by
    have hc := div_L_rpow_le p (a := 0.14) (b := 0.2) (by norm_num) (c := 36) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hc k.nonneg
    have hmul' : 36 * (m / p.L ^ (0.2 : ℝ)) ≤ m / p.L ^ (0.14 : ℝ) := by
      simpa only [mul_div_assoc', mul_one, mul_comm, mul_left_comm] using hmul
    linarith
  have hl1 : 3 * p.L ^ (0.2 : ℝ) ≤ (1 / 2) * p.L := by
    have h6 : (6 : ℝ) ≤ p.L ^ (0.8 : ℝ) := const_le_L_rpow p (by norm_num) (by norm_num)
    calc 3 * p.L ^ (0.2 : ℝ)
        ≤ (1 / 2 * p.L ^ (0.8 : ℝ)) * p.L ^ (0.2 : ℝ) := by
          nlinarith [Real.rpow_pos_of_pos hLp (0.2 : ℝ)]
      _ = 1 / 2 * p.L := by
          rw [mul_assoc, ← Real.rpow_add hLp, show (0.8 : ℝ) + 0.2 = 1 by norm_num, Real.rpow_one]
  have hl2 : 12 * p.L ^ (0.8 : ℝ) ≤ (1 / 2) * p.L := by
    have h24 : (24 : ℝ) ≤ p.L ^ (0.2 : ℝ) := const_le_L_rpow p (by norm_num) (by norm_num)
    calc 12 * p.L ^ (0.8 : ℝ)
        ≤ (1 / 2 * p.L ^ (0.2 : ℝ)) * p.L ^ (0.8 : ℝ) := by
          nlinarith [Real.rpow_pos_of_pos hLp (0.8 : ℝ)]
      _ = 1 / 2 * p.L := by
          rw [mul_assoc, ← Real.rpow_add hLp, show (0.2 : ℝ) + 0.8 = 1 by norm_num, Real.rpow_one]
  have hleak : 0 ≤ leak p δ := leakage_nonneg k
  linarith only [hsq, absorb, leakage_shift_sq k, hd', hm1, hm2, hm3,
    mul_le_mul_of_nonneg_right hl1 hleak, mul_le_mul_of_nonneg_right hl2 hleak]

lemma leakage_transport_push {X Y : Type u} [Flags X] [Flags Y] {p : Param}
    {c m : ℝ} {r : Obj Y → Obj X} {e : Obj X → Obj X} {δ : ℝ → ℝ} {y f n : Y}
    (k : Leakage p m (push r f : X) (push r n) e δ) (hr : Grade c r)
    (hop : cadd f n = 0) (o : pair n y = 0) (q : pair y f = 0)
    (small : c * size (cadd y f) ^ 2 ≤ m * p.L ^ (0.02 : ℝ))
    (absorb : dist (push e (push r (cadd y f) : X) : X) (push r (cadd y f)) ^ 2 ≤
      m / p.L ^ (0.15 : ℝ)) :
    dist (push e (push r y : X) : X) (push r y) ^ 2 ≤
      m / p.L ^ (0.14 : ℝ) + p.L * leak p δ := by
  refine leakage_transport k _ (push r (cadd y f)) ?_ ?_ ?_ ?_ ?_ absorb
  · have h := dist_cadd_left f n
    rw [hop, dist_origin_left] at h
    rw [hr.size_push_sq, hr.size_push_sq, h]
  · refine (hr.toPush.dist_push_sq_le _ _).trans_eq ?_
    rw [dist_comm, dist_cadd_left, hr.size_push_sq]
  · simpa [o] using hr.le_pair_push (Y := X) n y
  · rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm]
    refine le_trans ?_ (hr.le_pair_push _ _)
    rw [hr.size_push_sq, pair_cadd_right, q, zero_add]
  · rwa [hr.size_push_sq]

end Conjectures.Bsd.ShaActivationLower.Wedge
end

/- Adapted from the merged ShaPackE proofs, openai/math, Apache-2.0. -/
noncomputable section
namespace Conjectures.Bsd.ShaActivationLower.Tally
open Set Function Filter MeasureTheory ProbabilityTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness
open Conjectures.Bsd.ShaPackA
open Conjectures.Bsd.ShaPackE.Activation
/-! ## Integrated tally proofs -/

lemma tally_mono' {L : Type 1} [RankLat L] [FlagTheory.{1}] {x y : F L} {a b : ℝ}
    {f g : L → ℝ} (hx : Simple x) (hy : Simple y)
    (h : ∀ t ∈ Ioc a b, f (cut x t) ≤ g (cut y t)) :
    tally f x a b ≤ tally g y a b :=
  setIntegral_mono_on (hx.integrableOn _) (hy.integrableOn _) measurableSet_Ioc h

lemma tally_sub_le' {L : Type 1} [RankLat L] [FlagTheory.{1}] {x : F L}
    {a b c d : ℝ} {f : L → ℝ} (hx : Simple x) (h : ∀ t, 0 ≤ f (cut x t))
    (ha : c ≤ a) (hb : b ≤ d) :
    tally f x a b ≤ tally f x c d :=
  setIntegral_mono_set (hx.integrableOn _) (.of_forall h) (ae_of_all _ (Ioc_subset_Ioc ha hb))

lemma tally_add' {L : Type 1} [RankLat L] [FlagTheory.{1}] {x : F L}
    (hx : Simple x) (f g : L → ℝ) (a b : ℝ) :
    tally (fun U => f U + g U) x a b = tally f x a b + tally g x a b :=
  integral_add (hx.integrableOn _) (hx.integrableOn _)

lemma tally_shift' {L : Type 1} [RankLat L] [FlagTheory.{1}]
    (f : L → ℝ) (x : F L) (s a b : ℝ) :
    tally f (shift x s) a b = tally f x (a - s) (b - s) := by
  unfold tally
  simp_rw [cut_shift]
  rw [← (measurePreserving_sub_right volume s).setIntegral_preimage_emb
    (MeasurableEquiv.subRight s).measurableEmbedding _ (Ioc (a - s) (b - s))]
  simp

theorem tally_eq_thm {L : Type 1} [RankLat L] [FlagTheory.{1}] {D : Set L} {f : L → ℝ}
    (hf : GoodCost D f) {x : F L} {a b : ℝ}
    (hx : Simple x) (h : InCap a b x) (hab : a ≤ b) :
    tally (deficit f) x a b = spread f x - b * f ⊤ := by
  unfold deficit tally
  rw [hx.spread_eq hf.bot h, integral_sub (hx.integrableOn _) (integrable_const _),
    setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
  ring

private lemma deficit_sup' {L : Type 1} [RankLat L] {D : Set L} {f : L → ℝ}
    (hf : GoodCost D f) {U V : L} (hU : U ∈ D) (hV : V ∈ D) :
    deficit f (U ⊔ V) ≤ deficit f U + deficit f V := by
  have h := hf.nonneg _ (hf.base.infClosed hU hV)
  unfold deficit at *
  linarith only [hf.submod _ hU _ hV, h]

theorem tally_sup_thm {L : Type 1} [RankLat L] [FlagTheory.{1}] {D : Set L} {f : L → ℝ}
    (hf : GoodCost D f) {x y : F L} (hx : SimpleOn D x) (hy : SimpleOn D y) (a b : ℝ) :
    tally (deficit f) (x ⊔ y) a b ≤ tally (deficit f) x a b + tally (deficit f) y a b := by
  unfold tally
  rw [← integral_add (hx.simple.integrableOn _) (hy.simple.integrableOn _)]
  refine integral_mono ((hx.simple.sup hy.simple).integrableOn _)
    ((hx.simple.integrableOn _).add (hy.simple.integrableOn _)) fun t => ?_
  rw [cut_sup]
  exact deficit_sup' hf (hx.mem _) (hy.mem _)

private lemma cap_cadd' {L : Type 1} [RankLat L] [FlagTheory.{1}] {x y : F L} {a b c d : ℝ}
    (hx : InCap a b x) (hy : InCap c d y) : InCap (a + c) (b + d) (cadd x y) := by
  constructor
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.1 hy.1
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.2 hy.2

theorem tally_cadd_thm {L : Type 1} [RankLat L] [FlagTheory.{1}] {D : Set L} {f : L → ℝ}
    (hf : GoodCost D f) {x y : F L} {a b c d : ℝ}
    (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : InCap c d y) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (a + c) (b + d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d := by
  rw [tally_eq_thm hf hx.simple h hab, tally_eq_thm hf hy.simple h' hcd,
    tally_eq_thm hf (hx.simple.cadd hy.simple) (cap_cadd' h h') (add_le_add hab hcd)]
  linarith only [hx.spread_cadd_le hy hf.base.toIsSublattice hf.bot hf.submod]

private lemma scoreLaw_le_of_ae' {X : Type*} [Flags X] {S : Set X} {μ : Measure (X → ℝ)}
    (m : ScoreLaw S μ) (hs : MaxFlat S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ᵐ ω ∂μ, ω x ≤ ω y) : x ≤ y := by
  refine le_iff_cut.mpr fun t =>
    (m.seen_le_iff hs (hs.cut_mem hx t) (hs.cut_mem hy t) one_ne_zero).mp ?_
  filter_upwards [m.seen_cut hx t, h, m.seen_cut hy t] with ω h1 hxy h2 ht
  exact h2.mpr (le_trans (h1.mp ht) hxy)

private lemma scoreLaw_eq_of_ae' {X : Type*} [Flags X] {S : Set X} {μ : Measure (X → ℝ)}
    (m : ScoreLaw S μ) (hs : MaxFlat S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ᵐ ω ∂μ, ω x = ω y) : x = y :=
  le_antisymm (scoreLaw_le_of_ae' m hs hx hy (h.mono fun _ => Eq.le))
    (scoreLaw_le_of_ae' m hs hy hx (h.mono fun _ => Eq.ge))

private lemma cadd_anchor_sup' {L : Type 1} [RankLat L] [FlagTheory.{1}]
    (x y : F L) (c : ℝ) :
    cadd x (anchor c ⊔ y) = shift x c ⊔ cadd x y := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hS.scores
  have ha := hS.anchor_mem c
  have hc := hS.flat.cadd_mem hx hy
  have hd := hS.shift_mem hx c
  have hm := hS.sup_mem ha hy
  refine scoreLaw_eq_of_ae' h hS (hS.flat.cadd_mem hx hm) (hS.sup_mem hd hc) ?_
  filter_upwards [h.ae_cadd hx hy, h.ae_shift hx c, h.ae_anchor c,
    h.ae_cadd hx hm, h.ae_sup ha hy, h.ae_sup hd hc]
  intros
  simp [*, add_max]

theorem tally_cadd_tail_thm {L : Type 1} [RankLat L] [FlagTheory.{1}]
    {D : Set L} {f : L → ℝ} (hf : GoodCost D f) {x y : F L} {a b c d : ℝ}
    (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (b + c) (b + d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d := by
  let z := anchor c ⊔ y
  have hanc : SimpleOn D (anchor c : F L) :=
    ⟨simple_anchor c, fun t => by
      rw [cut_anchor]
      split_ifs
      · exact hf.base.top_mem
      · exact hf.base.bot_mem⟩
  have hz : SimpleOn D z := hanc.sup hy hf.base.toIsSublattice
  have hz' : InCap c d z := ⟨le_sup_left, sup_le (anchor_mono hcd) h'⟩
  have hcost := tally_cadd_thm hf hx hz h hz' hab hcd
  have he : tally (deficit f) z c d = tally (deficit f) y c d :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp [z, cut_sup, cut_anchor, ht.1.not_ge]
  rw [he] at hcost
  have hm := hx.cadd hz hf.base.toIsSublattice
  refine le_trans ?_ ((tally_sub_le' hm.simple (fun t => hf.nonneg _ (hm.mem t))
    (add_le_add hab (le_refl c)) le_rfl).trans hcost)
  refine le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
  simp [z, cadd_anchor_sup', cut_sup, cut_shift, h.cut_bot (lt_sub_iff_add_lt.mpr ht.1)]

theorem tally_cadd_tax_thm {L : Type 1} [RankLat L] [FlagTheory.{1}]
    {D : Set L} {f : L → ℝ} (hf : GoodCost D f) {x y : F L} {a b c d : ℝ}
    (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d)
    {tax : L → ℝ} (htax : MonotoneOn tax D) :
    tally (fun U => deficit f U + tax U) (cadd x y) (b + c) (b + d) ≤
      tally (deficit f) x a b + tally (fun U => deficit f U + tax U) y c d := by
  have hm := hx.cadd hy hf.base.toIsSublattice
  have hn := hy.shift b
  have hle : cadd x y ≤ shift y b := (cadd_mono h.2 le_rfl).trans_eq (anchor_cadd ..)
  have he : tally tax (shift y b) (b + c) (b + d) = tally tax y c d := by
    simp [tally_shift']
  rw [tally_add' hm.simple, tally_add' hy.simple, ← add_assoc, ← he]
  apply add_le_add (tally_cadd_tail_thm hf hx hy h h' hab hcd)
  exact tally_mono' hm.simple hn.simple fun t _ => htax (hm.mem t) (hn.mem t) (cut_mono hle t)

end Conjectures.Bsd.ShaActivationLower.Tally
end

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) OpenAI. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2, ShaFiniteness/Activation.
Criterion Tally Voucher Pad EyeMore Depth
The fixed scene and grid use the local ShaAccessExact A04 derivation.
The gauge and bucket proofs use the ShaWearFixed and ShaInitialWear ports.
-/

noncomputable section
namespace Conjectures.Bsd.ShaActivationLower
open scoped BigOperators Topology NNReal
open Filter MeasureTheory ProbabilityTheory Set
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
  (cut_ext' push_cut gateAct_cut' exists_maxFlat_pair' Simple
   grade_toPush embed_toPush riso_embed embed_dist_push_sq embed_pair_push
   antitone_cut' tail_displ')
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

local instance actDataNF3 {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance actDataGal3 {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal

open ShaWearFixed ShaWearFixed.Buckets
open ShaAvArenaV2.NSA

section
open PriceFixed
variable {L : Type 1} [RankLat L]
lemma simple_integrableOn [FlagTheory.{1}] {X : Type 1} [Flags X] {x : X}
    (hx : Simple x) (f : AR.Obj X → ℝ) {a b : ℝ} :
    IntegrableOn (fun t => f (cut x t)) (Ioc a b) volume :=
  (hx.cutFunc.map f).integrable_of_isFiniteMeasure
/-- Cost above ambient. -/
def deficit (f : L → ℝ) (U : L) : ℝ := f U - f ⊤

/-- Cost with ambient minimum. -/
structure GoodCost (D : Set L) (f : L → ℝ) : Prop where
  base : IsBasisLattice D
  bot : f ⊥ = 0
  submod : ∀ U ∈ D, ∀ V ∈ D, f (U ⊓ V) + f (U ⊔ V) ≤ f U + f V
  nonneg : ∀ U ∈ D, 0 ≤ deficit f U
variable [FlagTheory.{1}]

/-- Integrated cost of upper cuts on `Ioc`. -/
def tally (f : L → ℝ) (x : F L) (a b : ℝ) :=
  ∫ t in Ioc a b, f (cut x t)

variable {D : Set L} {x y : F L} {a b c d : ℝ} {f g : L → ℝ}

lemma tally_mono (hx : Simple x) (hy : Simple y)
    (h : ∀ t ∈ Ioc a b, f (cut x t) ≤ g (cut y t)) : tally f x a b ≤ tally g y a b :=
  setIntegral_mono_on (simple_integrableOn hx _) (simple_integrableOn hy _) measurableSet_Ioc h

lemma tally_sub_le (hx : Simple x) (h : ∀ t, 0 ≤ f (cut x t)) (ha : c ≤ a) (hb : b ≤ d) :
    tally f x a b ≤ tally f x c d :=
  setIntegral_mono_set (simple_integrableOn hx _) (.of_forall h) (ae_of_all _ (Ioc_subset_Ioc ha hb))

lemma tally_nonneg (h : ∀ t, 0 ≤ f (cut x t)) : 0 ≤ tally f x a b := integral_nonneg h

lemma tally_const (x : F L) (r : ℝ) (hab : a ≤ b) :
    tally (fun _ => r) x a b = (b - a) * r := by
  simp [tally, Real.volume_real_Ioc, hab]

lemma tally_add (hx : Simple x) (f g : L → ℝ) (a b : ℝ) :
    tally (fun U => f U + g U) x a b = tally f x a b + tally g x a b :=
  integral_add (simple_integrableOn hx _) (simple_integrableOn hx _)

lemma tally_shift (f : L → ℝ) (x : F L) (s a b : ℝ) :
    tally f (shift x s) a b = tally f x (a-s) (b-s) := by
  unfold tally
  simp_rw [cut_shift]
  rw [← (measurePreserving_sub_right volume s).setIntegral_preimage_emb
    (MeasurableEquiv.subRight s).measurableEmbedding _ (Ioc (a-s) (b-s))]
  simp

namespace GoodCost
variable (hf : GoodCost D f)
include hf

lemma tally_eq (hx : Simple x) (h : InCap a b x) (hab : a ≤ b) :
    tally (deficit f) x a b = spread f x - b * f ⊤ := by
  unfold deficit tally
  rw [hx.spread_eq hf.bot h, integral_sub (simple_integrableOn hx _) (integrable_const _),
    setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
  ring

omit [FlagTheory] in
lemma deficit_sup {U V} (hU : U ∈ D) (hV : V ∈ D) :
    deficit f (U ⊔ V) ≤ deficit f U + deficit f V := by
  have h := hf.nonneg _ (hf.base.infClosed hU hV)
  unfold deficit at *
  linarith only [hf.submod _ hU _ hV, h]

lemma tally_sup (hx : SimpleOn' D x) (hy : SimpleOn' D y) (a b) :
    tally (deficit f) (x ⊔ y) a b ≤ tally (deficit f) x a b + tally (deficit f) y a b := by
  unfold tally
  rw [← integral_add (simple_integrableOn hx.simple _) (simple_integrableOn hy.simple _)]
  refine integral_mono (simple_integrableOn (hx.simple.sup hy.simple) _)
    ((simple_integrableOn hx.simple _).add (simple_integrableOn hy.simple _)) fun t => ?_
  rw [cut_sup']
  exact hf.deficit_sup (hx.mem _) (hy.mem _)

end GoodCost
end

section
open ShaAvArenaV2.Jets FsRebuildFixed.OpExt
variable {u : ParamV}

structure Voucher (d : ActDataV u) (q : ℚ) where
  w : WorkshopV d (scale q)
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ w.gauge.J
  fine : u.P ^ (100 * Param.A) ≤ (N : ℝ) * slack d.script

instance voucherNeZero {d : ActDataV u} {q : ℚ} (v : Voucher d q) : NeZero v.N := v.pos

namespace Voucher
variable (d : ActDataV u) (q : ℚ)

lemma sized :
    hnatToReal d.n * std (scale q * u.L ^ 2) ≤ hnatToReal (pK u d.n (scale q)) ∧
    hnatToReal (pK u d.n (scale q)) ≤ hnatToReal d.n * std (2 * (scale q * u.L ^ 2)) := by
  let a := scale q * u.L ^ 2
  have ha : 0 < a := mul_pos (scale_pos q) (pow_pos (pL_pos_V u) _)
  have h := std_le_of_much_one d.fits.large (1 / a)
  generalize he : d.n = n at h ⊢
  obtain ⟨j,m,rfl⟩ := hy_single_germ n
  unfold hnatToReal at h
  rw [← germ_const j (1 / a), hyMap_germ] at h
  change hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) (hnatToReal _) (std a))
      (hnatToReal (dyLen _ a)) ∧
    hyPred₂ (· ≤ ·) (hnatToReal (dyLen _ a))
      (hyMap₂ (· * ·) (hnatToReal _) (std (2*a)))
  unfold hnatToReal dyLen
  rw [← germ_const j a, ← germ_const j (2*a), hyMap_germ, hyMap_germ,
    hyMap_germ, hyMap₂_germ, hyMap₂_germ]
  constructor
  · exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i => (upDySpec _).property.2.1)
  · refine (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun i hi => ?_)
    have hm : 1 ≤ (m i : ℝ) * a := (div_le_iff₀ ha).mp hi
    have hu := (upDySpec ((m i : ℝ) * a)).property.2.2
    change (upDy ((m i : ℝ) * a) : ℝ) ≤ 2 * max 1 ((m i : ℝ) * a) at hu
    rw [max_eq_right hm, mul_left_comm (2:ℝ) (m i : ℝ) a] at hu
    exact hu

lemma dyadic_dvd (k : ℕ) : std (2 ^ k : ℕ) ∣ pK u d.n (scale q) := by
  let a := scale q * u.L ^ 2
  have ha : 0 < a := mul_pos (scale_pos q) (pow_pos (pL_pos_V u) _)
  have h := std_le_of_much_one d.fits.large (((2 ^ k : ℕ) : ℝ) / a)
  generalize he : d.n = n at h ⊢
  obtain ⟨j,m,rfl⟩ := hy_single_germ n
  unfold hnatToReal at h
  rw [← germ_const j (((2 ^ k : ℕ) : ℝ) / a), hyMap_germ] at h
  refine ⟨germ j (fun i => upDy ((m i : ℝ) * a) / 2 ^ k), ?_⟩
  change hyMap (fun l : ℕ => upDy ((l : ℝ) * a)) (germ j m) =
    hyMap₂ (· * ·) (std (2 ^ k : ℕ)) (germ j _)
  rw [← germ_const j (2 ^ k : ℕ), hyMap_germ, hyMap₂_germ]
  refine germ_eq.mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun i hi => ?_)
  have hle : 2 ^ k ≤ upDy ((m i : ℝ) * a) :=
    Nat.cast_le.mp (((div_le_iff₀ ha).mp hi).trans (upDySpec _).property.2.1)
  obtain ⟨l,hl⟩ := (upDySpec ((m i : ℝ) * a)).property.1
  change upDy ((m i : ℝ) * a) = 2 ^ l at hl
  rw [hl] at hle
  have hkl := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hle
  exact (Nat.mul_div_cancel' (show 2 ^ k ∣ upDy ((m i : ℝ) * a) by
    rw [hl]; exact pow_dvd_pow _ hkl)).symm

private lemma mesh_exists (a b : ℝ) (hb : 0 < b) :
    ∃ m : ℕ, a ≤ ((64 * 2 ^ m : ℕ) : ℝ) * b := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (a / b) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, (div_le_iff₀ hb).mp (hm.le.trans ?_)⟩
  push_cast
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem ofWorkshop (w : WorkshopV d (scale q)) : Nonempty (Voucher d q) := by
  obtain ⟨m,hm⟩ := mesh_exists (u.P ^ (100 * Param.A)) (slack d.script) (slack_pos _)
  have hn : NeZero (64 * 2 ^ m : ℕ) := ⟨by positivity⟩
  have hN : (64 * 2 ^ m : ℕ) = 2 ^ (6+m) := by rw [pow_add]; rfl
  have hd : std (64 * 2 ^ m : ℕ) ∣ w.gauge.J := by
    rw [hN]
    exact dyadic_dvd d q (6+m)
  exact ⟨⟨w,64 * 2 ^ m,dvd_mul_right ..,hd,hm⟩⟩

variable {d q}

def planOfInverse (v : Voucher d q) {B : d.script.Bop}
    (ok : ShaInitialV2.W5.GaugeExt.OK v.w.gauge B) : Budget.Plan u d.script q where
  g := v.w.gauge
  inverse := B
  ok := ok
  lo := (sized d q).1
  hi := (sized d q).2
  N := v.N
  many := v.many
  dvd := v.dvd
  fine := v.fine
end Voucher

def accountOfPlans {d : ActDataV u} (p : ∀ q, Budget.Plan u d.script q) : Account d where
  bill q := (p q).bill
  isFee q := (p q).bill_isFee
  congr {_} := (p _).bill_congr
  opening hC ho q := (p q).opening hC ho
end

namespace Pad
variable [FlagTheory.{1}] {L : Type 1} [RankLat L] {x y z : F L}

def padded (z shelf : F L) : F L := z ⊔ shelf

theorem simple_padded (hz : Simple z) (hs : Simple x) : Simple (padded z x) :=
  hz.sup hs

theorem cap_padded (hz : InCap (-C0) C0 z) (hs : InCap (-C0) C0 x) :
    InCap (-C0) C0 (padded z x) :=
  ⟨hz.1.trans le_sup_left, sup_le hz.2 hs.2⟩

theorem cap_cadd {a b c d : ℝ} (hx : InCap a b x) (hy : InCap c d y) :
    InCap (a+c) (b+d) (cadd x y) := by
  constructor
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.1 hy.1
  · simpa only [cadd_anchor, shift_anchor] using cadd_mono hx.2 hy.2

def padOffset (z shelf offset : F L) := cadd (padded z shelf) offset

theorem padOffset_le (hz : InCap (-C0) C0 z) (hs : InCap (-C0) C0 x) (y : F L) :
    padOffset z x y ≤ shift y C0 :=
  (cadd_mono (cap_padded hz hs).2 le_rfl).trans_eq (anchor_cadd ..)

theorem padOffset_cap (hz : InCap (-C0) C0 z) (hs : InCap (-C0) C0 x)
    (hy : InCap (-r0) 0 y) : InCap (-C0 + -r0) C0 (padOffset z x y) := by
  simpa only [padOffset, add_zero] using cap_cadd (cap_padded hz hs) hy

theorem height_padded {D : Set L} {f : L → ℝ} {a b : ℝ}
    (hz : PriceFixed.SimpleOn' D z) (hs : PriceFixed.SimpleOn' D x)
    (hn : ∀ U ∈ D, ∀ V ∈ D, 0 ≤ f (U ⊓ V))
    (hm : ∀ U ∈ D, ∀ V ∈ D, f (U ⊓ V) + f (U ⊔ V) ≤ f U + f V)
    (hc : ∀ t, f (cut x t) = 0) : tally f (padded z x) a b ≤ tally f z a b := by
  refine tally_mono (simple_padded hz.simple hs.simple) hz.simple fun t _ => ?_
  rw [padded, PriceFixed.cut_sup']
  exact (le_add_of_nonneg_left (hn _ (hz.mem t) _ (hs.mem t))).trans
    ((hm _ (hz.mem t) _ (hs.mem t)).trans_eq (by rw [hc, add_zero]))
end Pad

namespace Eye
open Stage Stage.Obj
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
variable {P : Board D W s} (e : Eye P) {A : D.Bop}
theorem trace_bot : e.trace ⊥ = ⊥ := by
  refine (eq_of_len_eq bot_le ?_).symm
  rw [e.len_trace, Stage.Obj.Cut.len_bot, Stage.Obj.Cut.len_bot, mul_zero]
theorem map_trace_projector (a : e.Valid A) (p : A * A = A)
    {X} (hx : (P.act A).Stable X) :
    (e.see A).map (e.trace X) = e.trace ((P.act A).map X) := by
  apply (e.map_trace_le a le_rfl).antisymm
  have b : e.Valid (1-A) := Branch.Valid.sub Branch.Valid.one a
  have hz : (P.act (1-A)).map ((P.act A).map X) ≤ ⊥ := by
    have h0 : P.act 0 = 0 := by
      have hZ : scriptBopRat D 0 := fun _ => FsRebuildFixed.OpExt.rat_zero
      have hh := P.act_add hZ hZ
      rw [add_zero] at hh
      exact add_left_cancel (show P.act 0 + P.act 0 = P.act 0 + 0 by rw [← hh, add_zero])
    rw [← Hom.comp_map, ← P.act_mul b.rat a.rat, sub_mul, one_mul, p, sub_self,
      h0, Hom.zero_map]
  have h := e.map_trace_le b hz
  rw [e.trace_bot, e.see_sub Branch.Valid.one a, e.see_one] at h
  intro y hy
  have : (1-e.see A) y = 0 := h (Hom.mem_map.mpr ⟨_,hy,rfl⟩)
  rw [Hom.sub_apply, Hom.one_apply, sub_eq_zero] at this
  exact Hom.mem_map.mpr ⟨y, e.trace_mono hx hy, this.symm⟩

theorem range_projector (a : e.Valid A) (p : A * A = A) :
    (e.see A).range = e.trace (P.act A).range := by
  have h := e.map_trace_projector a p (X := ⊤) le_top
  rwa [e.trace_top] at h

omit [W.Sound] in
theorem see_bijective_of_left_inverse {f : Hom e.bar e.bar}
    (h : f * e.see A = 1) : Function.Bijective (e.see A) := by
  have hi : Function.LeftInverse f (e.see A) :=
    fun x => by rw [← Hom.mul_apply, h, Hom.one_apply]
  exact ⟨hi.injective, Hom.range_eq_top.mp
    (eq_of_len_eq le_top (Hom.len_map_of_injective hi.injective ⊤))⟩

end Eye

namespace Suffix
open Stage Stage.Obj
variable {D : Script} (C : CabinetFull D)

lemma some_eq (s t : C.menu) (h : t.val.Thin s.val) :
    C.suffix s (some t.val) = (C.res s t).ker := by
  simp only [CabinetFull.suffix, Fee.request, dif_pos (show t.val ∈ C.menu ∧ t.val.Thin s.val from ⟨t.prop,h⟩)]
  rfl

lemma self (s : C.menu) : C.suffix s (some s.val) = ⊥ := by
  have hs : s.val.Thin s.val := ⟨rfl,le_rfl⟩
  rw [some_eq C s s hs, Hom.ker_eq_bot]
  obtain ⟨w,hw⟩ := C.surj s
  have e (x : (C.slot s).obj) : C.res s s x = x := by
    obtain ⟨y,rfl⟩ := hw x
    rw [← Hom.comp_apply, C.res_ev hs]
  exact fun x y h => by rwa [e x, e y] at h

lemma anti {s t v : C.menu} (h : v.val.Thin t.val) (k : t.val.Thin s.val) :
    C.suffix s (some t.val) ≤ C.suffix s (some v.val) := by
  have hk : v.val.Thin s.val := ⟨h.1.trans k.1,h.2.trans k.2⟩
  rw [some_eq C s t k, some_eq C s v hk]
  obtain ⟨w,hw⟩ := C.surj s
  intro x hx
  obtain ⟨y,rfl⟩ := hw x
  rw [Hom.mem_ker, ← Hom.comp_apply, C.res_ev k] at hx
  rw [Hom.mem_ker, ← Hom.comp_apply, C.res_ev hk, ← C.res_ev h,
    Hom.comp_apply, hx, map_zero]

lemma stable (s : C.menu) (v : Option Stamp) {T : D.Bop} (ht : scriptBopRat D T) :
    ((C.slot s).act T).Stable (C.suffix s v) := by
  cases v with
  | none => exact Hom.Stable.top
  | some t =>
    by_cases h : t ∈ C.menu ∧ t.Thin s.val
    · let v : C.menu := ⟨t,h.1⟩
      have hv : v.val.Thin s.val := h.2
      rw [some_eq C s v hv]
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Hom.mem_map.mp hy
      rw [Hom.mem_ker] at hx
      rw [Hom.mem_ker, ← Hom.comp_apply, C.res_act hv ht, Hom.comp_apply, hx, map_zero]
    · simp only [CabinetFull.suffix,Fee.request,dif_neg h]
      exact Hom.Stable.top
end Suffix

namespace Scene
variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : Scene d)
open Budget Filter Topology
variable (N : ℕ) [NeZero N]

def ledge (i : Fin (N+1)) : c.Cut := c.S.toCabinetFull.suffix c.slot (thinner c.q N i)

lemma ledge_zero : c.ledge N 0 = ⊤ := by simp [ledge,thinner,CabinetFull.suffix,Fee.request]

private lemma last : thinner c.q N (Fin.last N) = some (actSlot c.q) := by
  rw [thinner, dite_eq_left (by simpa using NeZero.pos N)]
  congr 1
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h : (Fin.last N).val / (N : ℚ) = 1 := by simp [hN]
  simp only [thinSlot, h, Rat.cast_one, mul_one]
  rfl

lemma ledge_last : c.ledge N (Fin.last N) = ⊥ := by
  rw [ledge, last]
  exact Suffix.self c.S.toCabinetFull c.slot

lemma ledge_anti : Antitone (c.ledge N) := by
  intro i j h
  unfold ledge
  cases hi : thinner c.q N i with
  | none => simp [CabinetFull.suffix, Fee.request]
  | some t =>
    let ti : c.S.menu := ⟨t, c.menu (thinner_spec _ _ _ _ hi).1⟩
    cases hj : thinner c.q N j with
    | none =>
      rw [thinner] at hi hj
      split at hi
      · rw [dite_eq_left ((by assumption : 0 < i.val).trans_le h)] at hj; cases hj
      · cases hi
    | some v =>
      let tj : c.S.menu := ⟨v, c.menu (thinner_spec _ _ _ _ hj).1⟩
      refine Suffix.anti c.S.toCabinetFull (s := c.slot) (v := ti) (t := tj) (show ti.val.Thin tj.val from ?_)
        (show tj.val.Thin c.slot.val from (thinner_spec _ _ _ _ hj).2)
      change t.Thin v
      unfold thinner at hi hj
      split at hi <;> cases hi
      split at hj <;> cases hj
      refine ⟨rfl, ?_⟩
      simp only [thinSlot]
      gcongr
      · exact (scale_pos _).le
      · exact h

def depth : c.Flag :=
  assemble _ (c.ledge N ∘ mark u N)

omit [TapeTheoryFull] [FlagTheory] [NeZero N] in
private lemma mark_left (u : ParamV) (t : ℝ) :
    ∀ᶠ r in 𝓝[≤] t, mark u N r = mark u N t := by
  have h : Tendsto (fun r => N * u.L * r) (𝓝[≤] t) (𝓝[≤] (N * u.L * t)) :=
    (continuousWithinAt_id.const_mul _).tendsto_nhdsWithin
      (fun _ h => mul_le_mul_of_nonneg_left (show _ ≤ t from h) (show 0 ≤ N * u.L by have := (pL_pos_V u); positivity))
  filter_upwards [tendsto_pure.mp ((tendsto_ceil_left_pure_ceil _).comp h)] with r hr
  exact Fin.ext (congrArg (fun i : ℤ => min N i.toNat) hr)

private lemma edge_left (t : ℝ) (ht : t ≤ 0) :
    c.ledge N (mark u N t) = ⊤ := by
  rw [show mark u N t = 0 by
    apply Fin.ext
    change min N ⌈_⌉₊ = 0
    rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by have := (pL_pos_V u); positivity) ht), Nat.min_zero], ledge_zero]

private lemma edge_right (t : ℝ) (ht : 1 / u.L < t) :
    c.ledge N (mark u N t) = ⊥ := by
  rw [show mark u N t = Fin.last N by
    apply Fin.ext
    exact min_eq_left (Nat.le_ceil _ |>.trans' (by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity)
        ((div_lt_iff₀' (pL_pos_V u)).mp ht).le) |> Nat.cast_le.mp), ledge_last]

lemma cut_depth (t : ℝ) : cut (c.depth N) t = c.ledge N (mark u N t) := by
  refine congrFun (PriceFixed.cut_assemble' (CutTheory.isFil_bounded (X := c.Flag) _ (fun _ _ h =>
    c.ledge_anti N (monotone_mark u N h)) ?_ _ _ (c.edge_left N) (c.edge_right N))) t
  intro t
  exact (tendsto_pure.mpr ((mark_left N u t).mono fun _ => congrArg (c.ledge N))).mono_right
    (pure_le_nhds _)

lemma simple_depth : Simple (c.depth N) :=
  (Set.finite_range (c.ledge N)).subset (by
    rintro _ ⟨_,rfl⟩; rw [cut_depth]; apply Set.mem_range_self)

lemma cap_depth : InCap 0 (1/u.L) (c.depth N) :=
  ⟨PriceFixed.anchor_le_iff'.mpr ((c.cut_depth N _).trans (c.edge_left _ _ le_rfl)),
    PriceFixed.le_anchor_iff'.mpr fun _ h => (c.cut_depth N _).trans (c.edge_right _ _ h)⟩

lemma stable_depth {T : d.script.Bop} (h : scriptBopRat d.script T) (t) :
    (c.P.act T).Stable (cut (c.depth N) t) := by
  rw [cut_depth]
  exact Suffix.stable c.S.toCabinetFull c.slot _ h

lemma fresh_depth (N : ℕ) [NeZero N] (w : ShaAvArenaV2.Jets.WorkshopV d (scale c.q)) (t : ℝ) :
    FreshPorts.Fresh c.P.toBAction w.probe (cut (c.depth N) t) :=
  fun _ h _ _ => c.stable_depth N h t

end Scene

end Conjectures.Bsd.ShaActivationLower
