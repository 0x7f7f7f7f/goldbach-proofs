import Conjectures.TriangleLogSaving.Zn06.Law
import Conjectures.TriangleLogSaving.Zn06.Carrier

noncomputable section
open MeasureTheory Filter ZE
open scoped Real ContDiff Topology
namespace OneSide

def rates : Set ℝ := {r | ∃ (f : ℝ → ℝ) (R M : ℝ), Law f R ∧ 0 < M ∧ mean f ≤ r*M ∧
  ∀ y : ℝ, 1 ≤ |y| → ‖lap f (point 0 y)‖ ≤ Real.exp (-M)}

lemma rate_nonneg {r : ℝ} (hr : r ∈ rates) : 0 ≤ r := by
  obtain ⟨f,R,M,hf,hm,h,_⟩ := hr
  exact nonneg_of_mul_nonneg_left (hf.mean_nonneg.trans h) hm

lemma smooth_law : ∃ f, Law f 2 ∧ ContDiff ℝ ∞ f := by
  let f := fun x => cut (x-1)
  have hs : ContDiff ℝ ∞ f := cut_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x-1))
  have hh : Box f 2 := by
    refine ⟨hs.continuous,fun x hx => cut_zero ?_⟩
    linarith [abs_sub_abs_le_abs_sub x 1,abs_one (α := ℝ)]
  have hp : Causal.posSupp f := fun x hx => cut_zero (by linarith [neg_le_abs (x-1)])
  have hm : 0 < ∫ x, f x := hs.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hh.cp (fun _ => cut.nonneg) (x := 1) (by simp [f,cut_one])
  exact ⟨_,law_of_mass hh hp (fun _ => cut.nonneg) rfl hm,hs.div_const _⟩

structure Size (δ T u a : ℝ) (n : ℕ) : Prop where
  big : 512 ≤ u
  le : u ≤ a
  rel : a*u = T
  pow : T = u^n
  log : 4*Real.log u ≤ δ * Real.log T

variable {T u a δ : ℝ} {n : ℕ}

lemma Size.up (h : Size δ T u a n) : 0 < u := by linarith [h.big]
lemma Size.ap (h : Size δ T u a n) : 0 < a := h.up.trans_le h.le
lemma Size.atT (h : Size δ T u a n) : a ≤ T :=
  h.rel ▸ le_mul_of_one_le_right h.ap.le (by linarith [h.big] : 1 ≤ u)
lemma Size.ut (h : Size δ T u a n) : u ≤ T := h.le.trans h.atT
lemma Size.tp (h : Size δ T u a n) : 0 < T := h.ap.trans_le h.atT
lemma Size.tl (h : Size δ T u a n) : 0 < Real.log T := Real.log_pos (by linarith [h.ut,h.big])

lemma Size.save (h : Size δ T u a n) :
    u^4 ≤ Real.exp (δ*Real.log T) := by
  have := h.up
  rw [← Real.exp_log (by positivity : 0 < u^4),Real.log_pow]
  exact Real.exp_le_exp.mpr (by simpa using h.log)

lemma eventually_size (hn : 2 ≤ n) (hd : 4 ≤ (n:ℝ)*δ) {p : ℝ → Prop}
    (hp : ∀ᶠ u : ℝ in atTop, ∀ T a : ℝ, Size δ T u a n → p T) :
    ∀ᶠ T : ℝ in atTop, p T := by
  have hn' : n ≠ 0 := by omega
  have hh : Tendsto (fun T : ℝ => T ^ ((n:ℝ)⁻¹)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  filter_upwards [hh.eventually hp,hh.eventually (eventually_ge_atTop 512),
    eventually_ge_atTop (1 : ℝ)] with T ht hu ht'
  let u := T ^ ((n:ℝ)⁻¹)
  change 512 ≤ u at hu
  have hu' : 0 < u := by linarith
  have he : T = u^n := (Real.rpow_inv_natCast_pow (by linarith) hn').symm
  change ∀ T a : ℝ, Size δ T u a n → p T at ht
  refine ht T (T/u) ⟨hu,?_,div_mul_cancel₀ _ hu'.ne',he,?_⟩
  · rw [le_div_iff₀ hu',← sq,he]
    exact pow_le_pow_right₀ (by linarith) hn
  rw [he,Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_right hd (Real.log_nonneg (by linarith : 1 ≤ u))]

lemma choose_power (hd : 0 < δ) : ∃ n : ℕ, 2 ≤ n ∧ 4 ≤ (n:ℝ)*δ := by
  obtain ⟨n,hn⟩ := exists_nat_ge (4/δ)
  exact ⟨n+2,by omega,by push_cast; nlinarith [(div_le_iff₀ hd).mp hn]⟩

lemma eventually_logs (n k : ℕ) (D : ℝ) :
    ∀ᶠ u : ℝ in atTop, D*(Real.log (u^n))^k ≤ u := by
  let E := |D| *(n:ℝ)^k + 1
  have hE : 0 < E := by unfold E; positivity
  have hh := (isLittleO_log_rpow_rpow_atTop (k:ℝ) zero_lt_one).bound (inv_pos.mpr hE)
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with u hu ht
  have hp : 0 ≤ u := by linarith
  have hl := Real.log_nonneg ht
  simp only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg hp,
    abs_of_nonneg (pow_nonneg hl k)] at hu
  rw [Real.log_pow,mul_pow,← mul_assoc]
  apply le_trans _ ((le_inv_mul_iff₀ hE).mp hu)
  gcongr
  unfold E
  exact le_add_of_le_of_nonneg (by gcongr; exact le_abs_self _) zero_le_one

end OneSide
