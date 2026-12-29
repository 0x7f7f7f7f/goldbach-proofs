import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.JetStep
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.JetUpdate
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Constant
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.FrozenSeries

noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [Field K] [CharP K 3]

open PowerSeries (coeff)
omit [CharP K 3] in
private theorem jet_start (n : ℕ) (c : PowerSeries K) :
    jet n (start c) = (if n = 0 then xi K else 0) + coeff n c • rv K beta := by
  have hx : jet n (xi (PowerSeries K)) = if n = 0 then xi K else 0 := by
    apply space_ext
    · intro i
      split <;> simp [jet, xi, Prod.fst_sum, rv]
    · intro a ha
      rw [coord_jet, xi, coord_sum, map_sum]
      split
      next hn =>
        rw [xi, coord_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [coord_rv _ _ ha, coord_rv _ _ ha]
        split <;> simp [PowerSeries.coeff_one, hn]
      next hn =>
        rw [coord_zero]
        apply Finset.sum_eq_zero
        intro i _
        rw [coord_rv _ _ ha]
        split <;> simp [PowerSeries.coeff_one, hn]
  rw [start, jet_add, hx]
  congr 1
  apply space_ext
  · intro i
    simp [jet, rv]
  · intro a ha
    rw [coord_jet, coord_smul, coord_smul, coord_rv _ _ ha, coord_rv _ _ ha]
    split <;> simp

private def Jets (c d : K) (v : Space (PowerSeries K)) : Prop :=
  ∃ g ∈ rootWords (x (K:=K)), ∃ X Q Z W : Space K,
    jet 0 v = g (xi K) ∧ jet 1 v = g Z ∧ jet 2 v = g W ∧
    Z = c • rv K beta + ad X (xi K) ∧
    (2 : K) • W = (2*d) • rv K beta + ad Q (xi K) + ad X (c • rv K beta + Z)

omit [CharP K 3] in
private theorem initial (c : PowerSeries K) (h : coeff 0 c = 0) :
    Jets (coeff 1 c) (coeff 2 c) (start c) := by
  refine ⟨1, (rootWords (x (K:=K))).one_mem, 0, 0, coeff 1 c • rv K beta,
    coeff 2 c • rv K beta, ?_, ?_, ?_, ?_, ?_⟩
  · simp [jet_start,h]
  · simp [jet_start]
  · simp [jet_start]
  · simp
  · simp [mul_smul]

private theorem step_jets {c d : K} {v : Space (PowerSeries K)}
    (hv : Jets c d v) (a : L) (ha : Rt a) (z : PowerSeries K) :
    Jets c d (x a z v) := by
  obtain ⟨g, hg, X, Q, Z, W, h0, h1, h2, hz, hw⟩ := hv
  obtain ⟨hu, hb⟩ := word_action g hg
  obtain ⟨X', Q', Z', W', hZ, hW, hZ', hW'⟩ :=
    jet_update g hu hb a ha c d (coeff 1 z) (coeff 2 z) X Q Z W hz hw
  have hmem : x a (coeff 0 z) ∈ rootWords (x (K:=K)) :=
    Submonoid.subset_closure ⟨a, ha, _, rfl⟩
  refine ⟨x a (coeff 0 z) * g, (rootWords (x (K:=K))).mul_mem hmem hg, X', Q', Z', W',
    ?_, ?_, ?_, hZ', hW'⟩
  · rw [step_zero a ha, h0, mul_apply_eq_comp]
  · rw [step_one a ha, h0, h1, mul_apply_eq_comp, hZ]
  · rw [step_two a ha, h0, h1, h2, mul_apply_eq_comp, hW]

private theorem run_jets {c d : K} (word : List (L × PowerSeries K))
    (hw : ∀ p ∈ word, Rt p.1) {v : Space (PowerSeries K)} (hv : Jets c d v) :
    Jets c d (run v word) := by
  induction word generalizing v with
  | nil => exact hv
  | cons p l ih =>
    exact ih (fun q h => hw q (List.mem_cons_of_mem _ h))
      (step_jets hv p.1 (hw p (List.mem_cons_self ..)) p.2)

theorem normalized (c : PowerSeries K) (κ : I → ℕ) (word : List (L × PowerSeries K))
    (hc : PowerSeries.order c = 1) (hw : ∀ p ∈ word, Rt p.1)
    (hv : ∀ b : L, Rt b →
      (PowerSeries.X : PowerSeries K) ^ (wt κ b).toNat ∣ (word.foldl step (0, source c)).2 b) :
    ∃ a d : K, a ≠ 0 ∧ ∃ X Q Z W : Space K,
      Z = a • rv K beta + ad X (xi K) ∧
      (2 : K) • W = (2*d) • rv K beta + ad Q (xi K) + ad X (a • rv K beta + Z) ∧
      cut κ 1 Z ∧ cut κ 2 W := by
  obtain ⟨ha, hzero⟩ := (PowerSeries.order_eq_nat (φ := c) (n := 1)).mp (by simpa using hc)
  obtain ⟨g, hg, X, Q, Z, W, h0, h1, h2, hz, hwm⟩ :=
    run_jets word hw (initial c (hzero 0 (by decide)))
  have hv' (i : ℕ) : cut κ i (jet i (run (start c) word)) := by
    intro b hb hwt
    rw [coord_jet, run_coord c word hw b hb]
    exact (PowerSeries.X_pow_dvd_iff.mp (hv b hb)) i (by omega)
  have u0 := hv' 0
  have u1 := hv' 1
  have u2 := hv' 2
  rw [h0] at u0
  rw [h1] at u1
  rw [h2] at u2
  exact ⟨_, _, ha, X, Q, Z, W, hz, hwm, word_cut κ g hg u0 1 (by decide) Z u1,
    word_cut κ g hg u0 2 (by decide) W u2⟩

end EIC
