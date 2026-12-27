import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Orthogonal
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Expansion

/- Fourth moments as a form on the finite space of phases. -/

open MeasureTheory Finset
noncomputable section
namespace Annulus.Random
variable {T : ℝ}

def form (A B C D : Toss T → ℂ) : ℂ :=
  avg T (fun draw => A draw * B draw * star (C draw) * star (D draw))

def bandPoly (T u a : ℝ) : Toss T → ℂ := fun draw => poly draw u a

lemma form_prod (T u v w r a b c d : ℝ) :
    form (bandPoly T u a) (bandPoly T v b) (bandPoly T w c) (bandPoly T r d) =
    ∏ p ∈ primes T, four T p u v w r a b c d := by
  let g (p : ↥(primes T)) (i : Fin (order T)) :=
    atom T p.val u a i * atom T p.val v b i * star (atom T p.val w c i) *
      star (atom T p.val r d i)
  have h := avg_prod T g
  simp only [g,prod_mul_distrib,← star_prod] at h
  rw [← prod_attach]
  exact h

lemma form_comm (A B C D : Toss T → ℂ) : form A B C D = form B A C D := by
  unfold form
  congr 1; funext draw; rw [mul_comm (A draw)]

lemma form_end (A B C D : Toss T → ℂ) : form A B C D = form A B D C := by
  unfold form
  congr 1; funext draw; ring

lemma form_switch (A B C D : Toss T → ℂ) : form A B C D = star (form C D A B) := by
  simp only [form,avg,star_div₀,star_sum,star_mul',star_star,star_natCast]
  congr 1
  exact sum_congr rfl fun draw _ => by ring

lemma form_norm (A : Toss T → ℂ) :
    form A A A A = avg T (fun draw => (‖A draw‖ : ℂ)^4) := by
  unfold form
  congr 1
  funext draw
  rw [show ∀ z : ℂ, z*z*star z*star z = (z*star z)^2 from fun z => by ring]
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  ring

def mix (w : ℝ → ℂ) (A : ℝ → Toss T → ℂ) (draw : Toss T) : ℂ :=
  ∫ s : ℝ, w s * A s draw

def Defined (w : ℝ → ℂ) (A : ℝ → Toss T → ℂ) : Prop :=
  ∀ draw : Toss T, Integrable (fun s => w s * A s draw)

theorem mix_first {w : ℝ → ℂ} {A : ℝ → Toss T → ℂ} (ha : Defined w A)
    (B C D : Toss T → ℂ) :
    form (mix w A) B C D = ∫ s : ℝ, w s * form (A s) B C D := by
  let F (draw : Toss T) (s : ℝ) :=
    w s * A s draw * B draw * star (C draw) * star (D draw)
  have hi (draw : Toss T) : Integrable (F draw) :=
    (((ha draw).mul_const _).mul_const _).mul_const _
  have he (s : ℝ) :
      w s * form (A s) B C D = (∑ draw, F draw s) / Fintype.card (Toss T) := by
    simp only [form,avg,F,← mul_div_assoc,mul_sum,mul_assoc]
  simp_rw [he]
  rw [integral_div,integral_finsetSum _ (fun draw _ => hi draw)]
  simp only [F,integral_mul_const,form,mix,avg]

theorem mix_bound {w : ℝ → ℂ} {A : ℝ → Toss T → ℂ} (ha : Defined w A)
    (B C D : Toss T → ℂ) {f : ℝ → ℝ} (hi : Integrable f)
    (hb : ∀ s, ‖w s‖ * ‖form (A s) B C D‖ ≤ f s) :
    ‖form (mix w A) B C D‖ ≤ ∫ s : ℝ, f s := by
  rw [mix_first ha]
  exact norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun s => by
    rw [norm_mul]; exact hb s)

theorem mix_bound₂ {w : ℝ → ℂ} {B : ℝ → Toss T → ℂ} (hb : Defined w B)
    (A C D : Toss T → ℂ) {f : ℝ → ℝ} (hi : Integrable f)
    (h : ∀ s, ‖w s‖ * ‖form A (B s) C D‖ ≤ f s) :
    ‖form A (mix w B) C D‖ ≤ ∫ s : ℝ, f s := by
  rw [form_comm]
  exact mix_bound hb _ _ _ hi (fun s => by rw [form_comm]; exact h s)

theorem mix_bound₃ {w : ℝ → ℂ} {C : ℝ → Toss T → ℂ} (hc : Defined w C)
    (A B D : Toss T → ℂ) {f : ℝ → ℝ} (hi : Integrable f)
    (h : ∀ s, ‖w s‖ * ‖form A B (C s) D‖ ≤ f s) :
    ‖form A B (mix w C) D‖ ≤ ∫ s : ℝ, f s := by
  rw [form_switch,norm_star]
  exact mix_bound hc _ _ _ hi (fun s => by rw [form_switch,norm_star]; exact h s)

theorem mix_bound₄ {w : ℝ → ℂ} {D : ℝ → Toss T → ℂ} (hd : Defined w D)
    (A B C : Toss T → ℂ) {f : ℝ → ℝ} (hi : Integrable f)
    (h : ∀ s, ‖w s‖ * ‖form A B C (D s)‖ ≤ f s) :
    ‖form A B C (mix w D)‖ ≤ ∫ s : ℝ, f s := by
  rw [form_end]
  exact mix_bound₃ hd _ _ _ hi (fun s => by rw [form_end]; exact h s)

end Annulus.Random
