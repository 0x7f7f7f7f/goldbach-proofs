import Conjectures.Cuts.Refute9d23e16de781e80561548adf.MixDensity

open Finset ComplexConjugate

namespace P61.Base
noncomputable section

namespace FourPhase

def Axis (z : ℂ) : Prop :=
  z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I

def diag (b : Bool) (z : ℂ) : ℝ :=
  if b then z.re + z.im else z.re - z.im

def flipSign (x : ℝ) : ℝ := if 0 ≤ x then -1 else 1

def pick (z : ℂ) : ℂ :=
  ⟨(flipSign (diag true z) + flipSign (diag false z)) / 2,
   (flipSign (diag true z) - flipSign (diag false z)) / 2⟩

theorem pick_axis (z : ℂ) : Axis (pick z) := by
  by_cases hp : 0 ≤ diag true z <;> by_cases hm : 0 ≤ diag false z
  · right; left; apply Complex.ext <;> norm_num [pick, flipSign, hp, hm]
  · right; right; right; apply Complex.ext <;> norm_num [pick, flipSign, hp, hm]
  · right; right; left; apply Complex.ext <;> norm_num [pick, flipSign, hp, hm]
  · left; apply Complex.ext <;> norm_num [pick, flipSign, hp, hm]

theorem pick_conj (z : ℂ) : pick (conj z) = conj (pick z) := by
  have hp : diag true (conj z) = diag false z := by simp [diag, sub_eq_add_neg]
  have hm : diag false (conj z) = diag true z := by simp [diag]
  apply Complex.ext <;> simp only [pick, hp, hm, Complex.conj_re, Complex.conj_im] <;> ring

theorem diag_pick (b : Bool) (z : ℂ) :
    diag b (pick z) = flipSign (diag b z) := by
  cases b <;> simp [pick, diag] <;> ring

theorem diag_add (b : Bool) (z w : ℂ) : diag b (z + w) = diag b z + diag b w := by
  cases b <;> simp [diag] <;> ring

theorem diag_sub (b : Bool) (z w : ℂ) : diag b (z - w) = diag b z - diag b w := by
  cases b <;> simp [diag] <;> ring

theorem diag_smul (b : Bool) (t : ℝ) (z : ℂ) : diag b (t • z) = t * diag b z := by
  cases b <;> simp [diag] <;> ring

theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem diag_error (b : Bool) (z : ℂ) {R : ℝ} (hr : 0 < R)
    (hz : ‖z‖ ≤ 2 / 3 * R) : |diag b z| ≤ 17 / 18 * R := by
  have hs : ‖z‖ ^ 2 ≤ (2 / 3 * R) ^ 2 := by gcongr
  rw [norm_sq] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  cases b <;> simp only [diag, Bool.false_eq_true, ite_true, ite_false] <;>
    nlinarith [sq_nonneg (z.re - z.im), sq_nonneg (z.re + z.im), sq_nonneg R]

theorem norm_bound (z : ℂ) {s : ℝ} (hs : 0 ≤ s)
    (hz : ∀ b, |diag b z| ≤ s) : ‖z‖ ≤ s := by
  have u : |diag true z| ^ 2 ≤ s ^ 2 := by gcongr; exact hz true
  have v : |diag false z| ^ 2 ≤ s ^ 2 := by gcongr; exact hz false
  rw [sq_abs] at u v
  simp [diag] at u v
  apply le_of_sq_le_sq _ hs
  rw [norm_sq]
  linarith

theorem scalar_step {x y t R : ℝ} (ht : 0 < t)
    (hx : |x| ≤ t * R) (hy : |y - R * flipSign x| ≤ 17 / 18 * R) :
    |(1 / (1 + t / 2)) * x + ((t / 2) / (1 + t / 2)) * y| ≤ t * (35 / 36) * R := by
  have hm : |x + t / 2 * (R * flipSign x)| ≤ t / 2 * R := by
    rw [abs_le] at hx ⊢
    unfold flipSign
    split <;> constructor <;> nlinarith
  have he : |t / 2 * (y - R * flipSign x)| ≤ t / 2 * (17 / 18 * R) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < t / 2)]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have h : |x + t / 2 * y| ≤ t * (35 / 36) * R := by
    rw [show x + t / 2 * y = x + t / 2 * (R * flipSign x) +
      t / 2 * (y - R * flipSign x) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  rw [show 1 / (1 + t / 2) * x + t / 2 / (1 + t / 2) * y =
    (x + t / 2 * y) / (1 + t / 2) by ring, abs_div,
    abs_of_pos (by positivity : 0 < 1 + t / 2)]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans h

end FourPhase

open FourPhase

structure PhaseRealizes (B : Base) (E : Finset (ℕ × ℤ)) (W : ℕ × ℤ → ℝ)
    (R : ℝ) (L Q : ℕ) : Prop where
  radius : 0 < R
  weight : ∀ i ∈ E, 1 ≤ W i
  even : ∀ i ∈ E, W (barFreq i) = W i
  length : L ≤ Q
  approx : ∀ a : ℕ × ℤ → ℂ, (∀ i ∈ E, Axis (a i)) →
    (∀ i ∈ E, a (barFreq i) = conj (a i)) →
    ∃ ρ : WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ‖B.coeff ρ L i - (R / W i) • a i‖ * W i ≤ 2 / 3 * R

variable {B : Base} {E : Finset (ℕ × ℤ)} {W : ℕ × ℤ → ℝ} {R : ℝ} {L Q : ℕ}

namespace PhaseRealizes

theorem normalized (h : B.PhaseRealizes E W R L Q) (a : ℕ × ℤ → ℂ)
    (ha : ∀ i ∈ E, Axis (a i)) (hc : ∀ i ∈ E, a (barFreq i) = conj (a i)) :
    ∃ ρ : WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ‖W i • B.coeff ρ L i - R • a i‖ ≤ 2 / 3 * R := by
  obtain ⟨ρ, hρ, he⟩ := h.approx a ha hc
  refine ⟨ρ, hρ, fun i hi => ?_⟩
  have hw : 0 < W i := lt_of_lt_of_le zero_lt_one (h.weight i hi)
  have eq : W i • (B.coeff ρ L i - (R / W i) • a i) =
      W i • B.coeff ρ L i - R • a i := by
    rw [smul_sub, smul_smul, show W i * (R / W i) = R by field_simp]
  rw [← eq, norm_smul, Real.norm_eq_abs, abs_of_pos hw, mul_comm]
  exact he i hi

theorem step (h : B.PhaseRealizes E W R L Q) {t : ℝ} (ht : 0 < t)
    {ρ : WordDensity} (hρ : B.Consistent ρ Q)
    (hu : ∀ i ∈ E, ∀ b, |diag b (W i • B.coeff ρ L i)| ≤ t * R) :
    ∃ ρ' : WordDensity, B.Consistent ρ' Q ∧
      ∀ i ∈ E, ∀ b, |diag b (W i • B.coeff ρ' L i)| ≤ t * (35 / 36) * R := by
  let a := fun i => pick (W i • B.coeff ρ L i)
  have ha : ∀ i ∈ E, a (barFreq i) = conj (a i) := by
    intro i hi
    unfold a
    rw [h.even i hi, B.coeff_bar, ← pick_conj]
    congr 1
    apply Complex.ext <;> simp
  obtain ⟨σ, hσ, hs⟩ := h.normalized a (fun i _ => pick_axis _) ha
  let p := 1 / (1 + t / 2)
  let q := t / 2 / (1 + t / 2)
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hsum : p + q = 1 := by
    unfold p q
    rw [← add_div, div_self (by positivity)]
  refine ⟨mixDensity p q ρ σ, hρ.mix hσ hp hq hsum, ?_⟩
  intro i hi b
  have he := diag_error b _ h.radius (hs i hi)
  rw [diag_sub, diag_smul b R, show a i = pick _ from rfl, diag_pick] at he
  rw [coeff_mix hρ hσ h.length, smul_add, smul_comm (W i) p, smul_comm (W i) q,
    diag_add, diag_smul b p, diag_smul b q]
  exact scalar_step ht (hu i hi b) he

theorem iterate (h : B.PhaseRealizes E W R L Q) (n : ℕ) :
    ∃ ρ : WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ∀ b, |diag b (W i • B.coeff ρ L i)| ≤ 2 * (35 / 36) ^ n * R := by
  induction n with
  | zero =>
    obtain ⟨ρ, hρ, hs⟩ := h.normalized (fun _ => 1) (fun _ _ => Or.inl rfl)
      (fun _ _ => by simp)
    refine ⟨ρ, hρ, ?_⟩
    intro i hi b
    have he := diag_error b _ h.radius (hs i hi)
    rw [diag_sub, diag_smul b R, show diag b 1 = 1 by cases b <;> simp [FourPhase.diag],
      mul_one, abs_le] at he
    rw [pow_zero, abs_le]
    constructor <;> linarith [h.radius]
  | succ n ih =>
    obtain ⟨ρ, hρ, hu⟩ := ih
    rw [pow_succ, ← mul_assoc]
    exact h.step (by positivity) hρ hu

theorem small (h : B.PhaseRealizes E W R L Q) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : WordDensity, B.Consistent ρ Q ∧ ∀ i ∈ E, ‖B.coeff ρ L i‖ ≤ η := by
  have hr := h.radius
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hη (by positivity : 0 < 2 * R))
    (by norm_num : (35 / 36 : ℝ) < 1)
  obtain ⟨ρ, hρ, hs⟩ := h.iterate n
  refine ⟨ρ, hρ, ?_⟩
  intro i hi
  have hd := norm_bound _ (by positivity : 0 ≤ 2 * (35 / 36 : ℝ) ^ n * R) (hs i hi)
  have hw := h.weight i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ W i)] at hd
  refine (le_mul_of_one_le_left (norm_nonneg _) hw).trans (hd.trans ?_)
  linarith [(lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hn]

end PhaseRealizes

def PhaseLaws (B : Base) : Prop :=
  ∀ E : Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀ : ℕ, ∃ L ≥ L₀, ∃ W R, ∀ Q ≥ L, B.PhaseRealizes E W R L Q

theorem PhaseLaws.densityLaws (h : B.PhaseLaws) : B.DensityLaws := by
  intro N hN η hη L₀
  let E := B.freqSet N ∪ (B.freqSet N).image barFreq
  have he : E.Nonempty := by
    refine ⟨B.reduced 1, mem_union_left _ (B.reduced_mem (by decide) ?_)⟩
    exact Nat.succ_le_of_lt hN
  have hv : ∀ i ∈ E, B.Valid i := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact B.freqSet_valid hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simpa only [Valid, barFreq, neg_ne_zero, dvd_neg] using B.freqSet_valid hj
  have hb : ∀ i ∈ E, barFreq i ∈ E := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_right _ (mem_image_of_mem _ hi)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    rw [barFreq_barFreq]
    exact mem_union_left _ hj
  obtain ⟨L, hL, W, R, hw⟩ := h E he hv hb L₀
  refine ⟨L, hL, fun Q hQ => ?_⟩
  have hr := hw Q (by omega)
  obtain ⟨ρ, hρ, hs⟩ := hr.small hη
  exact ⟨ρ, hρ, fun i hi => hs i (mem_union_left _ hi)⟩

end
end P61.Base
