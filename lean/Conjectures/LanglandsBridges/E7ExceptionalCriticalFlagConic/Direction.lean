import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.DirectionDefs
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Jacobi
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Grading

noncomputable section
open scoped Classical
namespace EFC

private theorem root_minus (K : Type) [Field K] {a b : L}
    (h : Rt a ∧ Rt b ∧ b ≠ -a ∧ Rt (a + b) ∧ D a b % 2 ≠ 0) :
    rootOp K a (rv K b) = -rv K (a + b) := by
  obtain ⟨ha, hb, hne, hr, hs⟩ := h
  rw [rootOp_rv K ha hb, ite_eq_right hne, ite_eq_left hr, sign, ite_eq_right hs,
    neg_one_smul]

private theorem root_vanish (K : Type) [Field K] {a b : L}
    (h : Rt a ∧ Rt b ∧ b ≠ -a ∧ ¬Rt (a + b)) :
    rootOp K a (rv K b) = 0 := by
  obtain ⟨ha, hb, hne, hr⟩ := h
  rw [rootOp_rv K ha hb, ite_eq_right hne, ite_eq_right hr]

private theorem ad_dir_eq (K : Type) [Field K] :
    ad (dir K) = rootOp K slope - rootOp K side := by
  rw [dir, ad_sub, ad_rv K (show Rt slope by decide +kernel),
    ad_rv K (show Rt side by decide +kernel)]

private theorem dir_start (K : Type) [Field K] :
    ad (dir K) (start K) = rv K (side + -theta) - rv K (slope + -theta) := by
  rw [ad_dir_eq, start, LinearMap.sub_apply,
    root_minus K (a := slope) (b := -theta) (by decide +kernel),
    root_minus K (a := side) (b := -theta) (by decide +kernel)]
  abel

private theorem dir_square (K : Type) [Field K] :
    ad (dir K) (ad (dir K) (start K)) = (2 : K) • (-last K) := by
  rw [dir_start, ad_dir_eq, LinearMap.sub_apply, map_sub, map_sub,
    root_minus K (a := slope) (b := side + -theta) (by decide +kernel),
    root_minus K (a := side) (b := slope + -theta) (by decide +kernel),
    root_vanish K (a := slope) (b := slope + -theta) (by decide +kernel),
    root_vanish K (a := side) (b := side + -theta) (by decide +kernel),
    show slope + (side + -theta) = e 6 by decide +kernel,
    show side + (slope + -theta) = e 6 by decide +kernel, two_smul K, last]
  abel

private theorem indep_origin (K : Type) [Field K] :
    LinearIndependent K ![-start K, -ad (dir K) (start K), last K] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • (-start K) + c 1 • (-ad (dir K) (start K)) + c 2 • last K = 0 at hc
  rw [dir_start, last, start] at hc
  have h₀ : c 0 = 0 := by
    have h := congrArg (fun v => coord v (-theta)) hc
    have hr : Rt (-theta) := by decide +kernel
    simpa [coord_rv K _ hr, show -theta ≠ side + -theta by decide +kernel,
      show -theta ≠ slope + -theta by decide +kernel, show -theta ≠ e 6 by decide +kernel] using h
  rw [h₀, zero_smul, zero_add] at hc
  have h₁ : c 1 = 0 := by
    have h := congrArg (fun v => coord v (slope + -theta)) hc
    have hr : Rt (slope + -theta) := by decide +kernel
    simpa [coord_rv K _ hr, show slope + -theta ≠ side + -theta by decide +kernel,
      show slope + -theta ≠ e 6 by decide +kernel] using h
  rw [h₁, zero_smul, zero_add] at hc
  have h₂ : c 2 = 0 := by
    have h := congrArg (fun v => coord v (e 6)) hc
    simpa [coord_rv K _ (show Rt (e 6) by decide +kernel)] using h
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

variable {K : Type} [Field K] {n : Space K}

private theorem half_cross [CharP K 3] (t : K) (v w : Space K) :
    (2 : K)⁻¹ • (t • v + t • (v + t • ((2 : K) • w))) =
      t • v + (t ^ 2) • w := by
  have h₂ : (2 : K) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two (show 3 ≠ 2 by decide)
  rw [smul_add t, ← add_assoc, ← two_smul K, smul_comm t (2 : K), smul_comm t (2 : K),
    ← mul_smul t t, ← pow_two, ← smul_add, inv_smul_smul₀ h₂]

theorem point_line [CharP K 3] (hn : top n) (t : K) :
    point (n + t • dir K) = point n + t • lin n + (t ^ 2) • (-last K) := by
  have h := ad_bracket_ring (dir K) n
  rw [ad_top (top_dir K) hn, ad_zero, eq_comm, sub_eq_zero] at h
  have hc : ad (dir K) (ad n (start K)) = ad n (ad (dir K) (start K)) :=
    LinearMap.congr_fun h (start K)
  simp only [point, expAct, lin, ad_add, ad_smul, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, hc, dir_square]
  rw [add_assoc (ad n (ad n (start K))), smul_add, half_cross, smul_add t]
  abel

theorem line_indep (hn : top n) :
    LinearIndependent K ![-point n, -lin n, last K] := by
  let R : Op K := 1 - ad n + (1 - (2 : K)⁻¹) • (ad n * ad n)
  have hr (v : Space K) : R v = v - ad n v + (1 - (2 : K)⁻¹) • ad n (ad n v) := rfl
  have hp : R (point n) = start K := by
    rw [hr, point, expAct]
    simp only [map_add, map_smul, positive_triple hn hn hn, smul_zero, add_zero,
      sub_smul, one_smul]
    abel
  have hl : R (lin n) = ad (dir K) (start K) := by
    rw [hr, lin]
    simp only [map_add, positive_triple hn hn (top_dir K), smul_zero, add_zero, add_sub_cancel_right]
  have hy : R (last K) = last K := by
    have hlast : top (last K) :=
      top_rv K (a := e 6) ⟨by decide +kernel, rfl⟩
    rw [hr, ad_top hn hlast, map_zero, smul_zero, sub_zero, add_zero]
  apply LinearIndependent.of_comp R
  have he : R ∘ ![-point n, -lin n, last K] =
      ![-start K, -ad (dir K) (start K), last K] := by
    funext i
    fin_cases i
    · change R (-point n) = -start K
      rw [map_neg, hp]
    · change R (-lin n) = -ad (dir K) (start K)
      rw [map_neg, hl]
    · exact hy
  rw [he]
  exact indep_origin K

end EFC
