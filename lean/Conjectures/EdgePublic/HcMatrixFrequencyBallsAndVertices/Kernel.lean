import Mathlib

noncomputable section
open Finset
open scoped Classical Topology
namespace MFreq

theorem kernel {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
    (π : F) (hp : 0<‖π‖) (hp' : ‖π‖<1) (ψ : F → ℂ) (hψ : IsLocallyConstant ψ)
    (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y) (ht : ∀ x, ‖x‖≤1 → ψ x=1) (B : ℝ) (hb : 0≤B) :
    let M := Matrix (Fin 1) (Fin 1) F
    ∃ (c : ℕ) (R : M → LocallyConstant M ℂ), 0 < c ∧ IsLocallyConstant R ∧
      (∀ x, HasCompactSupport (R x : M → ℂ)) ∧
      (∀ x Z, ‖Z 0 0‖ ≤ B → R x Z = ψ (Matrix.trace (Z*x))) ∧
      (∀ n : ℕ, ∀ x y : M, (∀ i j, ‖y i j-x i j‖≤‖π‖^(c*(n+1))) → R y = R x) := by
  intro M
  let e : M → F := fun Z => Z 0 0
  have he : Continuous e := by
    change Continuous (fun Z : Matrix (Fin 1) (Fin 1) F => Z 0 0)
    fun_prop
  have hb' : 0 < B+1 := by linarith
  let K := Metric.closedBall (0 : F) (B+1)
  have hK : IsClopen K := IsUltrametricDist.isClopen_closedBall _ hb'.ne'
  let f : M → M → ℂ := fun x Z => if e Z ∈ K then ψ (e Z * e x) else 0
  have hf (x : M) : IsLocallyConstant (f x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro Z
    by_cases hz : e Z ∈ K
    · have hfun := hψ.comp_continuous (he.mul (continuous_const (y := e x)))
      filter_upwards [(hK.isOpen.preimage he).mem_nhds hz, hfun.eventually_eq Z] with W hw hv
      simpa only [Function.comp_apply, Pi.mul_apply, f, ite_eq_left (show e W ∈ K from hw), ite_eq_left hz] using hv
    · filter_upwards [(hK.isClosed.isOpen_compl.preimage he).mem_nhds hz] with W hw
      simp only [f, ite_eq_right (show e W ∉ K from hw), ite_eq_right hz]
  let R : M → LocallyConstant M ℂ := fun x => ⟨f x, hf x⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hb') hp'
  let c := k+1
  have hc : ‖π‖ ^ c * (B+1) ≤ 1 :=
    (le_div_iff₀ hb').mp ((pow_le_pow_of_le_one hp.le hp'.le (Nat.le_succ k)).trans hk.le)
  have hstable (x y : M) (h : ‖e y - e x‖ ≤ ‖π‖ ^ c) : R y = R x := by
    apply LocallyConstant.ext
    intro Z
    change f y Z = f x Z
    by_cases hz : e Z ∈ K
    · have hZ : ‖e Z‖ ≤ B+1 := by simpa [K, Metric.mem_closedBall] using hz
      have ht' : ‖e Z * (e y - e x)‖ ≤ 1 := by
        rw [norm_mul, mul_comm]
        exact (mul_le_mul h hZ (norm_nonneg _) (pow_nonneg hp.le _)).trans hc
      simp only [f, ite_eq_left hz]
      calc
        ψ (e Z * e y) = ψ (e Z * e x + e Z * (e y - e x)) := by ring_nf
        _ = ψ (e Z * e x) := by rw [hadd, ht _ ht', mul_one]
    · simp [f, hz]
  refine ⟨c, R, Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [(he.tendsto x) (Metric.closedBall_mem_nhds (e x) (pow_pos hp c))] with y hy
    exact hstable x y (by simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] using hy)
  · intro x
    let d : F → M := fun u _ _ => u
    have hd : Continuous d := continuous_matrix (fun _ _ => continuous_id)
    apply HasCompactSupport.intro ((isCompact_closedBall (0 : F) (B+1)).image hd)
    intro Z hz
    have hout : e Z ∉ K := by
      intro hz'
      apply hz
      refine ⟨e Z, hz', ?_⟩
      ext i j
      fin_cases i
      fin_cases j
      rfl
    exact ite_eq_right hout
  · intro x Z hz
    have hin : e Z ∈ K := by
      simpa [K, Metric.mem_closedBall, e] using (show ‖Z 0 0‖ ≤ B+1 by linarith)
    change f x Z = _
    rw [show f x Z = ψ (e Z * e x) from ite_eq_left hin]
    simp [Matrix.trace_fin_one, Matrix.mul_apply, e, M]
  · intro n x y h
    apply hstable
    exact (h 0 0).trans (pow_le_pow_of_le_one hp.le hp'.le (by simp [Nat.mul_succ]))

end MFreq
