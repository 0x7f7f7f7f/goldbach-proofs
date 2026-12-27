import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Bridge.Mass
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Small

/- A positive budget for two individual tails entails a positive budget
for their difference. The discarded exceptional mass of the second zero
sum is controlled independently. -/

open MeasureTheory Filter
noncomputable section
namespace Annulus

def flag (X : ℝ → ℂ) (t : ℝ) : ℝ := if 1 < ‖X t‖ then 1 else 0

def Modest (δ b h T : ℝ) (G : Finset ℝ) : Prop :=
  IntegrableOn (flag (tail G b h T)) (J T) ∧
  (∫ t in J T, flag (tail G b h T) t) < δ*T/2

def SmallTails : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ b : ℝ in atTop,
    ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ, 0 < h → h ≤ r →
      ∀ᶠ T : ℝ in atTop, ∃ G : Finset ℝ, Complete T G ∧ Modest δ b h T G

namespace Bridge

lemma attrition {T η P c : ℝ} {X U V : ℝ → ℂ} {E : ℝ → ℝ}
    (hp : 0 < P) (hc : 0 < c) (hs : 4*P*c ≤ 1)
    (hu : IntegrableOn (flag U) (J T)) (hv : IntegrableOn (flag V) (J T))
    (hb : (∫ t in J T, flag U t) < (η/2)*T/2)
    (hd : (∫ t in J T, flag V t) < (η/2)*T/2)
    (hi : Integrable E) (he : ∀ t, 0 ≤ E t)
    (hm : 2*P*(∫ t : ℝ, E t) ≤ η/2*T)
    (hx : ∀ t, ‖(c:ℂ) * (U t - V t) - X t‖ ≤ E t) :
    Rare (J T) (η*T) P X := by
  let r := fun t => flag U t + flag V t + 2*P*E t
  have hr (Y : ℝ → ℂ) (t : ℝ) : 0 ≤ flag Y t := by unfold flag; split <;> norm_num
  refine ⟨r,(hu.add hv).add (hi.integrableOn.const_mul _),?_,?_⟩
  · intro t _
    have h₁ := hr U t
    have h₂ := hr V t
    have h₃ : 0 ≤ 2*P*E t := by have := he t; positivity
    constructor
    · exact add_nonneg (add_nonneg h₁ h₂) h₃
    intro hq
    by_cases hU : 1 < ‖U t‖
    · have hf : flag U t = 1 := ite_eq_left hU
      unfold r; linarith
    by_cases hV : 1 < ‖V t‖
    · have hf : flag V t = 1 := ite_eq_left hV
      unfold r; linarith
    have hl : ‖X t‖ ≤ c*2+E t := by
      refine (norm_le_norm_add_norm_sub ((c:ℂ) * (U t - V t)) (X t)).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      exact add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (by linarith [not_lt.mp hU,not_lt.mp hV])) hc.le) (hx t)
    have hm' := mul_le_mul_of_nonneg_left hl hp.le
    unfold r; linarith
  · unfold r
    rw [integral_add (f := fun t => flag U t + flag V t) (g := fun t => 2*P*E t)
      (hu.add hv) (hi.integrableOn.const_mul (2*P)),integral_add hu hv,
      integral_const_mul]
    have h' := mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := J T)
      hi (Eventually.of_forall he)) (by positivity : 0 ≤ 2*P)
    linarith

lemma growth (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    ∀ᶠ j : ℕ in atTop, x ≤ (2:ℝ)^(k*j) := by
  have hh : 1 < (2:ℝ)^k := one_lt_pow₀ (by norm_num) (by omega)
  simp only [pow_mul]
  exact (tendsto_pow_atTop_atTop_of_one_lt hh).eventually_ge_atTop _

lemma small_width {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j : ℕ in atTop, (width j)⁻¹ ≤ r := by
  filter_upwards [growth 80 (by decide) r⁻¹] with j hj
  exact (inv_le_comm₀ (by unfold width; positivity) hr).mpr hj

lemma scaled_budget {T D η : ℝ} (ht : 1 < T) (hD : 0 < D) {j m : ℕ} (hm : 1 ≤ m)
    (hj : 4*Real.pi^2*B m*D ≤ η/2*(2:ℝ)^(10*j)) (G : Finset ℝ) (W : ℝ → ℝ)
    (hs : (∑ y ∈ G, (mult y:ℝ)*W y) ≤ D * (2:ℝ)^(20*j) * (T*Real.log T)) :
    2*(2:ℝ)^(50*j)*(∫ t : ℝ, (2*Real.pi*(width j)⁻¹^2*B m) *
      smoothMass G (width j)⁻¹ T W t) ≤ η/2*T := by
  have ht' : 0 < T := by linarith
  have hl := Real.log_pos ht
  have hp := Bpos hm
  have hh : 0 < (width j)⁻¹ := by unfold width; positivity
  rw [integral_const_mul,mass_integral G W hh ht]
  calc
    _ ≤ 2*(2:ℝ)^(50*j)*((2*Real.pi*(width j)⁻¹^2*B m) *
        ((D*2^(20*j)*(T*Real.log T))*(Real.pi/((width j)⁻¹*Real.log T)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        hs (by positivity)) (by positivity)) (by positivity)
    _ = (4*Real.pi^2*B m*D) * T / 2^(10*j) := by
      have hw : width j = (2:ℝ)^(10*j)*2^(50*j)*2^(20*j) := by
        rw [width,← pow_add,← pow_add]; congr 1; omega
      rw [hw]
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hj ht'.le).trans_eq (by ring)

lemma rare_pulse {η D : ℝ} (hη : 0 < η) (hD : 0 < D) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ j : ℕ in atTop, ∀ T : ℝ, 1 < T → ∀ G : Finset ℝ,
      Modest (η/2) (B m) (width j)⁻¹ T G → Modest (η/2) (C m) (width j)⁻¹ T G →
      (∃ W : ℝ → ℝ, (∀ y ∈ G, 0 ≤ W y) ∧
        (∑ y ∈ G, (mult y:ℝ)*W y) ≤ D * (2:ℝ)^(20*j) * (T*Real.log T) ∧
        ∀ y ∈ G, ∀ z : ℝ, ‖sliceErr G m (width j) T y z‖ ≤ W y/(1+z^2)) →
      Rare (J T) (η*T) ((2:ℝ)^(50*j)) (pulseSum G m (width j)⁻¹ T) := by
  filter_upwards [growth 30 (by decide) (16*Real.pi*B m),
    growth 10 (by decide) (4*Real.pi^2*B m*D/(η/2))] with j hs hj
  rintro T ht G ⟨hu,hb⟩ ⟨hv,hd⟩ ⟨W,hW,hbnd,he⟩
  have hh : 0 < width j := by unfold width; positivity
  have hp := Bpos hm
  have hs' : 4*(2:ℝ)^(50*j)*(4*Real.pi*(width j)⁻¹*B m) ≤ 1 := by
    rw [show width j = (2:ℝ)^(50*j)*2^(30*j) by
      rw [width,← pow_add]; congr 1; omega]
    field_simp; linarith
  have hmain := scaled_budget ht hD hm ((div_le_iff₀' (by positivity : 0 < η/2)).mp hj) G W hbnd
  refine attrition (by positivity) (by positivity) hs' hu hv hb hd
    ((mass_integrable G W (inv_pos.mpr hh) ht).const_mul _) ?_ hmain ?_
  · exact fun t => mul_nonneg (by positivity) (mass_nn _ _ hW _)
  · intro t
    rw [show ((4*Real.pi*(width j)⁻¹*B m : ℝ):ℂ) *
        (tail G (B m) (width j)⁻¹ T t - tail G (C m) (width j)⁻¹ T t) =
        cutDiff G m (width j)⁻¹ T t by rfl]
    exact err_le hm hh he t

end Bridge
end Annulus
