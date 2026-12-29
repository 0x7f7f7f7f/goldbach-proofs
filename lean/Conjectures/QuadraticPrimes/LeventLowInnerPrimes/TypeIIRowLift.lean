import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIInterface
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.PairOrbitSpectral

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

open Matrix MeasureTheory
open scoped MatrixGroups SchwartzMap Classical ContDiff
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases

theorem typeII_real_window (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc 1 2) :
    ContDiff ℝ ∞ (fun t => (w t).re) ∧
    Function.support (fun t => (w t).re) ⊆ Set.Icc 1 2 := by
  refine ⟨Complex.reCLM.contDiff.comp (w.smooth ⊤), ?_⟩
  intro t ht
  change (w t).re ≠ 0 at ht
  apply hw
  change w t ≠ 0
  exact fun h => ht (by simp [h])

theorem typeII_zero_of_obstruction (w : 𝓢(ℝ, ℂ)) (x : ℝ)
    {u q : ℕ} (hu : 0 < u) (hq : 0 < q)
    (hb : 4 ∣ u ∨ ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p % 4 = 3) :
    rho (u * q) = 0 ∧ smoothedCount w x (u * q) = 0 := by
  have hz : rho (u * q) = 0 := by
    rcases hb with h | ⟨p, hp, hd, hm⟩
    · exact rho_zero_of_four_dvd (h.trans (dvd_mul_right _ _))
    by_contra hn
    have h := rho_positive_of_positive_multiple (Nat.mul_pos hu hq)
      (hd.trans (dvd_mul_right u q)) hn
    exact h (by rw [rho_prime_formula hp, if_neg (by omega), hm]; norm_num)
  refine ⟨hz, ?_⟩
  have he : quadraticRoots (u * q) = ∅ := Finset.card_eq_zero.mp hz
  letI : NeZero (u * q) := ⟨(Nat.mul_pos hu hq).ne'⟩
  have hn (n : ℤ) : ¬ ((u * q : ℕ) : ℤ) ∣ n ^ 2 + 1 := by
    obtain ⟨⟨m, r⟩, rfl⟩ := (Int.divModEquiv (u * q)).symm.surjective n
    intro h
    have ht := (quadratic_congruence_of_class (u * q) r m).mp h
    simp [he] at ht
  simp only [smoothedCount, hn, ↓reduceIte, tsum_zero]

def typeIIRow (u : ℕ) (r : Fin u) (g : SL2Z) : Prop :=
  0 < g 1 0 ∧ 0 < g 1 1 ∧
  g 1 0 ^ 2 + g 1 1 ^ 2 = (u : ℤ) ∧
  g 0 0 * g 1 0 + g 0 1 * g 1 1 = (r.val : ℤ)

private theorem nonaxis {a b c d : ℤ}
    (hd : a * d - b * c = 1) (hs : 1 < c ^ 2 + d ^ 2) : c ≠ 0 := by
  rintro rfl
  have h : a * d = 1 := by simpa using hd
  have ha : a ≠ 0 := fun h0 => by simp [h0] at h
  have h1 : 1 ≤ a ^ 2 := by have := sq_pos_of_ne_zero ha; omega
  have h2 : a ^ 2 * d ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg d)]

private theorem typeII_row_exists {u : ℕ} (hu : 1 < u)
    (r : Fin u) (hr : r ∈ quadraticRoots u) : ∃ g, typeIIRow u r g := by
  have hd : (u : ℤ) ∣ (r.val : ℤ) ^ 2 + 1 := (Finset.mem_filter.mp hr).2
  obtain ⟨e⟩ := quadratic_congruence_four_lifts_bottom (by omega : 0 < u) hd
  obtain ⟨g, hg, ht⟩ := e 0
  have hs : g 1 0 ^ 2 + g 1 1 ^ 2 = (u : ℤ) := by
    simpa [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two] using hg
  have hv : g 0 0 * g 1 0 + g 0 1 * g 1 1 = (r.val : ℤ) := by
    simpa [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two] using ht
  have hdet := pair_det g
  have hlarge : 1 < g 1 0 ^ 2 + g 1 1 ^ 2 := by rw [hs]; exact_mod_cast hu
  have hc := nonaxis hdet hlarge
  have he := nonaxis (a := -(g 0 1)) (b := -(g 0 0))
    (c := g 1 1) (d := g 1 0) (by linarith) (by linarith)
  have build (a b c d : ℤ) (h : a * d - b * c = 1)
      (hc' : 0 < c) (hd' : 0 < d) (hn : c ^ 2 + d ^ 2 = (u : ℤ))
      (hv' : a * c + b * d = (r.val : ℤ)) : ∃ t, typeIIRow u r t :=
    ⟨⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩, hc', hd', hn, hv'⟩
  rcases lt_or_gt_of_ne hc with h | h <;> rcases lt_or_gt_of_ne he with k | k
  · apply build (-g 0 0) (-g 0 1) (-g 1 0) (-g 1 1) <;> linarith
  · apply build (g 0 1) (-g 0 0) (g 1 1) (-g 1 0) <;> linarith
  · apply build (-g 0 1) (g 0 0) (-g 1 1) (g 1 0) <;> linarith
  · exact ⟨g, h, k, hs, hv⟩

private theorem row_first_coord {a b c d m n : ℤ}
    (hd : a * d - b * c = 1) (hs : c ^ 2 + d ^ 2 = m)
    (hr : a * c + b * d = n) : d = a * m - n * c := by
  linear_combination a * hs - c * hr - d * hd

private theorem row_unique_coords {a b c d A B C D m n : ℤ}
    (hc : 0 < c) (hd : 0 < d) (hC : 0 < C) (hD : 0 < D)
    (hg : a * d - b * c = 1) (hh : A * D - B * C = 1)
    (hs : c ^ 2 + d ^ 2 = m) (hS : C ^ 2 + D ^ 2 = m)
    (ht : a * c + b * d = n) (hT : A * C + B * D = n) :
    a = A ∧ b = B ∧ c = C ∧ d = D := by
  have hm : 0 < m := by rw [← hs]; positivity
  have hdet : c * D - d * C = (c * A - a * C) * m := by
    have hx := row_first_coord hh hS hT
    have hy := row_first_coord hg hs ht
    linear_combination c * hx - C * hy
  have hid : (c * C + d * D) ^ 2 + (c * D - d * C) ^ 2 = m ^ 2 := by
    linear_combination (C ^ 2 + D ^ 2) * hs + m * hS
  have hp : 0 < c * C + d * D := by positivity
  have hz : c * A - a * C = 0 := by
    by_contra hne
    have h1 : 1 ≤ (c * A - a * C) ^ 2 := by
      have := sq_pos_of_ne_zero hne
      omega
    rw [hdet, mul_pow] at hid
    nlinarith only [hid, sq_pos_of_pos hp, mul_le_mul_of_nonneg_right h1 (sq_nonneg m)]
  rw [hdet, hz, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at hid
  have hdot : c * C + d * D = m := by
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hid).resolve_right (by linarith)
  have hsum : (c - C) ^ 2 + (d - D) ^ 2 = 0 := by
    linear_combination hs + hS - 2 * hdot
  have h₁ : c = C := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (d - D), sq_nonneg (c - C)]))
  have h₂ : d = D := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (d - D), sq_nonneg (c - C)]))
  subst C
  subst D
  have h₃ : a = A := mul_left_cancel₀ hc.ne' (by linarith)
  exact ⟨h₃, mul_left_cancel₀ hd.ne' (by rw [h₃] at ht; linarith), rfl, rfl⟩

theorem typeII_row_unique {u : ℕ} (hu : 1 < u)
    (r : Fin u) (hr : r ∈ quadraticRoots u) : ∃! g, typeIIRow u r g := by
  obtain ⟨g, hg⟩ := typeII_row_exists hu r hr
  refine ⟨g, hg, ?_⟩
  rintro t ⟨hc, hd, hs, ht⟩
  obtain ⟨hC, hD, hS, hT⟩ := hg
  obtain ⟨ha, hb, he, hf⟩ := row_unique_coords hc hd hC hD
    (pair_det t) (pair_det g) hs hS ht hT
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact he
  · exact hf

def typeIIHit (q : ℕ) (g : SL2Z) (k : ℤ) : Prop :=
  ∃! z : (p : PairPrime q) → ZMod p.val,
    ∀ p, z p ^ 2 = -1 ∧ pairLineAct p.val g (some (z p)) = some (-(k : ZMod p.val))

theorem typeII_hit_iff {u q : ℕ} (hu : 0 < u) (hq : Squarefree q)
    {r : Fin u} {g : SL2Z} (hg : typeIIRow u r g) (k : ℤ) :
    ((u * q : ℕ) : ℤ) ∣ ((r.val : ℤ) + k * u) ^ 2 + 1 ↔ typeIIHit q g k := by
  have hl := lifted_quadratic_identity _ _ _ _ k (pair_det g)
  dsimp only at hl
  rw [hg.2.2.1, hg.2.2.2] at hl
  rw [Nat.cast_mul, hl, mul_dvd_mul_iff_left (by exact_mod_cast hu.ne' : (u : ℤ) ≠ 0),
    pair_squarefree_dvd_iff hq]
  letI (p : PairPrime q) : Fact p.val.Prime := ⟨pairPrime_prime p⟩
  constructor
  · intro h
    have hh (p : PairPrime q) : ∃ z : ZMod p.val,
        z ^ 2 = -1 ∧ pairLineAct p.val g (some z) = some (-(k : ZMod p.val)) := by
      apply (prime_lift_iff_projective_root p.val (k := k) (pair_det g)).mp
      simpa only [Int.cast_add, Int.cast_pow] using h p
    choose z hz using hh
    refine ⟨z, hz, ?_⟩
    intro y hy
    funext p
    exact Option.some.inj ((sl2ActP_bijective p.val (pair_det g)).1
      ((hy p).2.trans (hz p).2.symm))
  · rintro ⟨z, hz, _⟩ p
    simpa only [Int.cast_add, Int.cast_pow] using
      (prime_lift_iff_projective_root p.val (k := k) (pair_det g)).mpr ⟨z p, hz p⟩

def typeIILift {u : ℕ} (hu : 1 < u) (r : Fin u) : SL2Z :=
  if h : r ∈ quadraticRoots u then (typeII_row_exists hu r h).choose else 1

theorem typeIILift_spec {u : ℕ} (hu : 1 < u) {r : Fin u}
    (hr : r ∈ quadraticRoots u) : typeIIRow u r (typeIILift hu r) := by
  rw [typeIILift, dif_pos hr]
  exact (typeII_row_exists hu r hr).choose_spec

def typeIIClasses (q : ℕ) (g : SL2Z) : Finset (Fin q) :=
  Finset.univ.filter fun j => typeIIHit q g (j.val : ℤ)

theorem typeII_class_sum {u q : ℕ} (hu : 1 < u) (hq : Squarefree q)
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ t ∈ quadraticRoots (u * q), f t.val) =
      ∑ r ∈ quadraticRoots u, ∑ j ∈ typeIIClasses q (typeIILift hu r),
        f (r.val + u * j.val) := by
  rw [Nat.mul_comm u q]
  let F (t : Fin (q * u)) : R :=
    if ((q * u : ℕ) : ℤ) ∣ (t.val : ℤ) ^ 2 + 1 then f t.val else 0
  calc
    _ = ∑ t : Fin (q * u), F t := by rw [quadraticRoots, Finset.sum_filter]
    _ = ∑ p : Fin q × Fin u, F (finProdFinEquiv p) :=
      (Equiv.sum_comp finProdFinEquiv F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, quadraticRoots, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r ∈ quadraticRoots u
      · rw [if_pos (Finset.mem_filter.mp hr).2, typeIIClasses, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        have h := typeII_hit_iff (by omega : 0 < u) hq (typeIILift_spec hu hr) (j.val : ℤ)
        have he : ((q * u : ℕ) : ℤ) ∣ ((↑(r.val + u * j.val) : ℤ) ^ 2 + 1) ↔
            typeIIHit q (typeIILift hu r) (j.val : ℤ) := by
          have hj : (↑(r.val + u * j.val) : ℤ) = (r.val : ℤ) + j.val * (u : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, mul_comm (u : ℤ)]
          rw [Nat.mul_comm q u, hj]
          exact h
        change (if ((q * u : ℕ) : ℤ) ∣ (↑(r.val + u * j.val) : ℤ) ^ 2 + 1
          then f (r.val + u * j.val) else 0) = _
        simp only [he]
      · have hn : ¬ (u : ℤ) ∣ (r.val : ℤ) ^ 2 + 1 :=
          fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [if_neg hn]
        apply Finset.sum_eq_zero
        intro j _
        change (if ((q * u : ℕ) : ℤ) ∣ (↑(r.val + u * j.val) : ℤ) ^ 2 + 1
          then f (r.val + u * j.val) else 0) = 0
        apply if_neg
        intro h
        have hd : (u : ℤ) ∣ (↑(r.val + u * j.val) : ℤ) ^ 2 + 1 :=
          (Int.natCast_dvd_natCast.mpr (dvd_mul_left u q)).trans h
        rw [Nat.cast_add, Nat.cast_mul, mul_comm (u : ℤ), add_comm (r.val : ℤ)] at hd
        exact hr ((quadratic_congruence_of_class u r j.val).mp hd)

theorem typeII_rho_classes {u q : ℕ} (hu : 1 < u) (hq : Squarefree q) :
    rho (u * q) =
      ∑ r ∈ quadraticRoots u, (typeIIClasses q (typeIILift hu r)).card := by
  simpa [rho] using typeII_class_sum hu hq (fun _ => (1 : ℕ))

def typeIIProgression (w : 𝓢(ℝ, ℂ)) (x : ℝ) (N t : ℕ) : ℝ :=
  (∑' m : ℤ, w (((m : ℝ) * (N : ℝ) + (t : ℝ)) / x)).re

theorem typeII_discrepancy_classes (w : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 0 < x)
    {u q : ℕ} (hu : 1 < u) (hq : Squarefree q) (P : ℝ) :
    fsixWindowDiscrepancy w x (5 / 4) P ((∫ t, (w t).re) * x) (u * q) =
      fsixWindowWeight (5 / 4) P (u * q) *
        ∑ r ∈ quadraticRoots u, ∑ j ∈ typeIIClasses q (typeIILift hu r),
          (typeIIProgression w x (u * q) (r.val + u * j.val) -
            ((∫ t, (w t).re) * x) / ((u * q : ℕ) : ℝ)) := by
  have hn : 0 < u * q := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hq.ne_zero)
  unfold fsixWindowDiscrepancy
  congr 1
  rw [smoothedCount_eq_residue_classes w hx hn, Complex.re_sum]
  refine Eq.trans ?_ (typeII_class_sum hu hq (fun t =>
    typeIIProgression w x (u * q) t - ((∫ y, (w y).re) * x) / ((u * q : ℕ) : ℝ)))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold typeIIProgression rho
  congr 1
  ring

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes

end
