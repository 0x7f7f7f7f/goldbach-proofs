import Conjectures.TriangleLogSaving.Rv03.CoupleOrtho

noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows Finset
open scoped Classical ComplexConjugate
variable {K p q n m : ℕ} {s : Finset ℕ}

def basePhase (d : ℕ → ℝ) (θ z : ℂ) (n : ℕ) :=
  θ + (d n:ℂ) - z*(Real.log n:ℂ)

def weightP (d : ℕ → ℝ) (θ z : ℂ) (n : ℕ) :=
  Complex.exp (basePhase d θ z n * Complex.I) / (Real.sqrt n:ℂ)
def weightN (d : ℕ → ℝ) (θ z : ℂ) (n : ℕ) :=
  conj (Complex.exp (-basePhase d θ z n * Complex.I) / (Real.sqrt n:ℂ))

def groupSig (p : ℕ) (s : Finset ℕ) (d : ℕ → ℝ) (θ z : ℂ) (x : X K) :=
  ∑ n ∈ s, sigAtom n (usual p d x n) θ z

lemma split_sample (p n : ℕ) (d : ℕ → ℝ) (θ z : ℂ) (x : X K) :
    sigAtom n (usual p d x n) θ z =
      term p (weightP d θ z) n x + conj (term p (weightN d θ z) n x) := by
  have he : θ + (usual p d x n:ℂ) - z*(Real.log n:ℂ) =
      basePhase d θ z n + angle p x n := by
    rw [usual,Pi.add_apply,Complex.ofReal_add,basePhase]
    ring
  have hc (u : ℝ) : conj (e u) = Complex.exp (-(Complex.I * (u:ℂ))) := by
    rw [e,←Complex.exp_conj]
    simp
  rw [sigAtom,he,Complex.cos,term,term,map_mul,weightP,weightN,starRingEnd_self_apply,hc,e]
  rw [show (basePhase d θ z n + angle p x n) * Complex.I =
       basePhase d θ z n * Complex.I + Complex.I * angle p x n by ring,
      show -(basePhase d θ z n + angle p x n) * Complex.I =
       -basePhase d θ z n * Complex.I + -(Complex.I * angle p x n) by ring,
      Complex.exp_add,Complex.exp_add]
  ring

lemma group_split (p : ℕ) (s : Finset ℕ) (d : ℕ → ℝ) (θ z : ℂ) (x : X K) :
    groupSig p s d θ z x =
      poly p s (weightP d θ z) x + conj (poly p s (weightN d θ z) x) := by
  simp only [groupSig,poly,split_sample,sum_add_distrib,map_sum]

lemma group_cont (p : ℕ) (s : Finset ℕ) (d : ℕ → ℝ) (θ z : ℂ) :
    Continuous (groupSig (K:=K) p s d θ z) := by
  have he : groupSig (K:=K) p s d θ z = fun x =>
      poly p s (weightP d θ z) x + conj (poly p s (weightN d θ z) x) :=
    funext (group_split p s d θ z)
  rw [he]
  exact (poly_cont ..).add (poly_cont ..).star

def charge := Real.exp 17 ^ 2
lemma charge_pos : 0 < charge := by rw [charge];positivity

lemma weight_both (d : ℕ → ℝ) (θ z : ℂ)
    (hn : |(θ-z*(Real.log n : ℂ)).im| ≤ 17) :
    ‖weightP d θ z n‖^2 ≤ charge * (n:ℝ)⁻¹ ∧
    ‖weightN d θ z n‖^2 ≤ charge * (n:ℝ)⁻¹ := by
  have he : (basePhase d θ z n).im = (θ-z*(Real.log n:ℂ)).im := by simp [basePhase]
  have aux (w : ℂ) (hw : -w.im ≤ 17) :
      ‖Complex.exp (w*Complex.I) / (Real.sqrt n:ℂ)‖^2 ≤ charge * (n:ℝ)⁻¹ := by
    have hx : (w * Complex.I).re ≤ 17 := by simpa using hw
    rw [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      charge,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr hx) 2) (by positivity)
  rw [weightP,weightN,Complex.norm_conj]
  exact ⟨aux _ (by rw [he];linarith [(abs_le.mp hn).1]),
    aux _ (by rw [Complex.neg_im,he];linarith [(abs_le.mp hn).2])⟩

lemma harmonic_sub {r : ℕ} (hr : 0 < r) (hs : s ⊆ PrimeRows.I K)
    (hd : ∀ n ∈ s, r ∣ n) :
    (r:ℝ) * (∑ n ∈ s, (n:ℝ)⁻¹) ≤ 1 + Real.log K := by
  let k := fun n : ℕ => n / r
  have hmul (n : ℕ) (hn : n ∈ s) : r * k n = n := Nat.mul_div_cancel' (hd n hn)
  have hi : Set.InjOn k ↑s := by
    intro n hn m hm he
    exact (hmul n hn).symm.trans ((congrArg (r * ·) he).trans (hmul m hm))
  have ht : (s.image k) ⊆ Icc 1 K := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := memI.mp (hs hn)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha (hd n hn)) hr,
      (Nat.div_le_self n r).trans hb⟩
  have hh := harmonic_le_one_add_log K
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg ht
    (fun i _ _ => by positivity : ∀ i ∈ Icc 1 K, i ∉ s.image k → 0 ≤ (i:ℝ)⁻¹)).trans hh)
  rw [sum_image hi,mul_sum]
  refine sum_le_sum fun n hn => le_of_eq ?_
  have hp : (r:ℝ) ≠ 0 := by positivity
  have he : (r:ℝ)*k n = n := by exact_mod_cast hmul n hn
  rw [←he,mul_inv,←mul_assoc,mul_inv_cancel₀ hp,one_mul]

lemma sq_pair (f g u : X K → ℂ) (hf : Continuous f) (hg : Continuous g) (hu : Continuous u)
    (he : ∀ x, ‖u x‖ ≤ ‖f x‖ + ‖g x‖) :
    (∫ x, ‖u x‖^2 ∂μ K) ≤
      2 * ((∫ x, ‖f x‖^2 ∂μ K) + ∫ x, ‖g x‖^2 ∂μ K) := by
  have h1 : Integrable (fun x => ‖f x‖^2) (μ K) := on_cube (hf.norm.pow 2)
  have h2 : Integrable (fun x => ‖g x‖^2) (μ K) := on_cube (hg.norm.pow 2)
  rw [←integral_add h1 h2,←integral_const_mul]
  refine integral_mono (on_cube (hu.norm.pow 2)) ((h1.add h2).const_mul 2)
    (fun x => ?_)
  apply (pow_le_pow_left₀ (norm_nonneg _) (he x) 2).trans
  change _ ≤ 2*(‖f x‖^2+‖g x‖^2)
  nlinarith only [sq_nonneg (‖f x‖ - ‖g x‖)]

lemma group_bound {r : ℕ} (hr : 0 < r) (hp : p ≤ K) (hs : s ⊆ PrimeRows.I K)
    (hd : ∀ n ∈ s, r ∣ n) (d : ℕ → ℝ) (θ z : ℂ)
    (hz : ∀ n ∈ Finset.Icc 1 K, |(θ-z*(Real.log n : ℂ)).im| ≤ 17) :
    (r:ℝ) * (∫ x, ‖groupSig p s d θ z x‖^2 ∂μ K) ≤ 4 * charge * (1+Real.log K) := by
  have hw (c : ℕ → ℂ) (hc : ∀ n ∈ s, ‖c n‖^2 ≤ charge * (n:ℝ)⁻¹) :
      (r:ℝ) * (∫ x, ‖poly p s c x‖^2 ∂μ K) ≤ charge * (1+Real.log K) := by
    rw [poly_energy hp hs]
    have hh := sum_le_sum hc
    rw [← mul_sum] at hh
    apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (harmonic_sub hr hs hd) charge_pos.le
  have h₁ := hw (weightP d θ z) (fun n hn => (weight_both d θ z (hz n (hs hn))).1)
  have h₂ := hw (weightN d θ z) (fun n hn => (weight_both d θ z (hz n (hs hn))).2)
  have hu := sq_pair (K:=K) (poly p s (weightP d θ z)) (poly p s (weightN d θ z))
    (groupSig p s d θ z) (poly_cont ..) (poly_cont ..) (group_cont ..) (fun x => by
      rw [group_split]
      exact (norm_add_le ..).trans_eq (by rw [Complex.norm_conj]))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) r)]

end TriangleRv03
end
