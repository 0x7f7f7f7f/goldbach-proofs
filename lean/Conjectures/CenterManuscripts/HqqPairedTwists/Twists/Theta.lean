import Conjectures.CenterManuscripts.HqqDenominatorGuard.Hecke
import Conjectures.CenterManuscripts.HqqDenominatorGuard.GaloisAction

-- Twists.Theta.Bounds
section

/-! The shared analytic hypotheses on the two ternary generating series.
The first and second cusp parameters are q^(1/8) and q^(1/16). -/
namespace HqqPT.Theta
open UpperHalfPlane ModularGroup Complex
open scoped Manifold

noncomputable section

def rootFactor (z : ℍ) : ℂ := (-Complex.I * (z : ℂ)) ^ (1/2 : ℂ)

def reflect (f : ℍ → ℂ) (z : ℍ) : ℂ := f (S • z) / rootFactor z ^ 3

def lastCusp (f : ℍ → ℂ) : ℍ → ℂ :=
  reflect (fun z => reflect f ((2:ℝ) +ᵥ z))

def boundedStrip (f : ℍ → ℂ) : Prop :=
  ∃ C R : ℝ, ∀ z : ℍ, R ≤ z.im → |z.re| ≤ 4 → ‖f z‖ ≤ C

def expansion (a : ℕ → ℂ) (f : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n : ℕ => a n * Function.Periodic.qParam 8 (z:ℂ) ^ n) (f z)

structure Series (t : ℕ) (a : ℕ → ℂ) (f : ℍ → ℂ) : Prop where
  support : ∀ n, n % 8 ≠ t → a n = 0
  series : expansion a f
  shift : ∀ z : ℍ, reflect f ((4:ℝ) +ᵥ z) = Complex.I * reflect f z
  dual : boundedStrip (reflect f)
  last : boundedStrip (lastCusp f)

end
end HqqPT.Theta

end

-- Twists.Theta.Cosets
section

/-!
The norm from Γ₀(4) in weight six. All shifts are kept integral.
The six entries are I, S, ST, ST², ST³ and ST²S. We check the two
permutations using relations of integral determinant-one matrices.
-/

namespace HqqPT.Theta

open UpperHalfPlane ModularGroup SlashAction Matrix ModularForm
open scoped MatrixGroups

noncomputable section

def bundle (F : ℍ → ℂ) : ℍ → ℂ :=
  let G := F ∣[(6:ℤ)] S
  F * G * (G ∣[(6:ℤ)] T) * (G ∣[(6:ℤ)] (T^2)) *
    (G ∣[(6:ℤ)] (T^3)) * ((G ∣[(6:ℤ)] (T^2)) ∣[(6:ℤ)] S)

private theorem four_steps (P : ℍ → ℂ) :
    (((P ∣[(6:ℤ)] (T^3)) ∣[(6:ℤ)] T)) = P ∣[(6:ℤ)] (T^4) := by
  rw [← slash_mul,← pow_succ]

theorem twice_S (F : ℍ → ℂ) : ((F ∣[(6:ℤ)] S) ∣[(6:ℤ)] S) = F := by
  rw [← slash_mul,S_mul_S_eq]
  funext z
  rw [SL_slash_apply, SL_neg_smul,one_smul]
  rw [ModularGroup.denom_apply]
  norm_num

theorem cancel_T {F G : ℍ → ℂ} (h : F ∣[(6:ℤ)] T = G ∣[(6:ℤ)] T) : F = G := by
  have e := congrArg (fun f => f ∣[(6:ℤ)] T⁻¹) h
  simpa only [← slash_mul,mul_inv_cancel,slash_one] using e

structure Law (F : ℍ → ℂ) : Prop where
  first : F ∣[(6:ℤ)] T = -F
  other : ((F ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^4)) = F ∣[(6:ℤ)] S

namespace Law
variable {F : ℍ → ℂ} (h : Law F)
include h

theorem one_S :
    (((F ∣[(6:ℤ)] S) ∣[(6:ℤ)] T) ∣[(6:ℤ)] S) =
      -((F ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^3)) := by
  have key : T * (((S*T)*S)*T) = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have eq : F ∣[(6:ℤ)] (T * (((S*T)*S)*T)) = F ∣[(6:ℤ)] S := by rw [key]
  simp only [slash_mul,h.first,neg_slash] at eq
  apply cancel_T
  rw [neg_slash,four_steps,h.other]
  exact neg_eq_iff_eq_neg.mp eq

theorem three_S :
    (((F ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^3)) ∣[(6:ℤ)] S) =
      -((F ∣[(6:ℤ)] S) ∣[(6:ℤ)] T) := by
  have H := congrArg (fun P => P ∣[(6:ℤ)] S) h.one_S
  simp only [twice_S,neg_slash] at H
  exact (neg_eq_iff_eq_neg.mp H.symm)

theorem last_T :
    ((((F ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^2)) ∣[(6:ℤ)] S) ∣[(6:ℤ)] T) =
      -(((F ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^2)) ∣[(6:ℤ)] S) := by
  have key : ((S*T^4)*S)*(T*(((S*T^2)*S)*T)) = (S*T^2)*S := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have eq : F ∣[(6:ℤ)] (((S*T^4)*S)*(T*(((S*T^2)*S)*T))) =
      F ∣[(6:ℤ)] ((S*T^2)*S) := by rw [key]
  simp only [slash_mul,h.other,twice_S,h.first,neg_slash] at eq
  exact neg_eq_iff_eq_neg.mp eq

theorem bundle_S : bundle F ∣[(36:ℤ)] S = bundle F := by
  unfold bundle
  rw [show (36:ℤ) = ((((6+6)+6)+6)+6)+6 from rfl]
  simp only [mul_slash_SL2,twice_S,h.one_S,h.three_S]
  ring

theorem bundle_T : bundle F ∣[(36:ℤ)] T = bundle F := by
  have h₂ (P : ℍ → ℂ) : ((P ∣[(6:ℤ)] T) ∣[(6:ℤ)] T) = P ∣[(6:ℤ)] (T^2) := by
    rw [← slash_mul,sq]
  have h₃ (P : ℍ → ℂ) : ((P ∣[(6:ℤ)] (T^2)) ∣[(6:ℤ)] T) = P ∣[(6:ℤ)] (T^3) := by
    rw [← slash_mul,← pow_succ]
  unfold bundle
  rw [show (36:ℤ) = ((((6+6)+6)+6)+6)+6 from rfl]
  simp only [mul_slash_SL2,h.first,h₂,h₃,four_steps,h.other,h.last_T]
  ring

theorem invariant (γ : SL(2, ℤ)) : bundle F ∣[(36:ℤ)] γ = bundle F := by
  have mem : γ ∈ Subgroup.closure ({S,T} : Set (SL(2, ℤ))) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction mem using Subgroup.closure_induction with
  | one => exact slash_one _ _
  | mem g hg =>
    rcases (show g = S ∨ g = T from hg) with rfl|rfl
    · exact h.bundle_S
    · exact h.bundle_T
  | mul g k _ _ hg hk => rw [slash_mul,hg,hk]
  | inv g _ hg =>
    have e := congrArg (fun P => P ∣[(36:ℤ)] g⁻¹) hg
    simpa only [← slash_mul,mul_inv_cancel,slash_one] using e.symm

end Law
end
end HqqPT.Theta

end

-- Twists.Theta.Orders
section

/-! Elementary order bounds for the six translates used in the norm. -/

namespace HqqPT.Theta
open UpperHalfPlane ModularGroup Modular Function.Periodic LaurentSeries
open scoped Manifold LaurentSeries MatrixGroups

noncomputable section

def Vanishes (n : ℤ) (f : ℍ → ℂ) : Prop :=
  ∃ φ : ℂ⸨X⸩, HasQExpansion 8 f φ ∧ n ≤ φ.orderTop

variable {a : ℕ → ℂ} {f g : ℍ → ℂ} {m n : ℤ}

theorem expansion.qseries (h : expansion a f) :
    HasQExpansion 8 f (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk a)) := by
  apply hasQExpansion_ofPowerSeries_iff.mpr
  simpa only [expansion,PowerSeries.coeff_mk,Nat.cast_ofNat] using h

theorem expansion.coeff_unique {b : ℕ → ℂ} (h : expansion a f) (k : expansion b f) : a = b := by
  have e := h.qseries.unique k.qseries
  funext j
  have t := congrArg (fun φ : ℂ⸨X⸩ => φ.coeff j) e
  simpa only [coeff_coe_powerSeries, PowerSeries.coeff_mk] using t

theorem expansion.order (h : expansion a f) (ha : ∀ j < 5, a j = 0) :
    Vanishes 5 f := by
  refine ⟨_,h.qseries,le_orderTop_iff.mpr fun j hj => ?_⟩
  rw [PowerSeries.coeff_coe]
  split
  · rfl
  rw [PowerSeries.coeff_mk, ha _ (by omega)]

theorem Vanishes.mul (hf : Vanishes m f) (hg : Vanishes n g) :
    Vanishes (m+n) (f*g) := by
  obtain ⟨φ,hφ,e⟩ := hf
  obtain ⟨ψ,hψ,d⟩ := hg
  exact ⟨_,hφ.mul hψ,le_orderTop_mul e d⟩

theorem Vanishes.sq (hf : Vanishes m f) : Vanishes (m+m) (f^2) := by
  rw [pow_two]
  exact hf.mul hf

theorem Vanishes.neg (hf : Vanishes n f) : Vanishes n (-f) := by
  obtain ⟨φ,hφ,e⟩ := hf
  refine ⟨-φ,fun z => ?_,le_orderTop_iff.mpr fun j hj => ?_⟩
  · simpa only [HahnSeries.coeff_neg,neg_mul,Pi.neg_apply] using (hφ z).neg
  · rw [HahnSeries.coeff_neg,le_orderTop_iff.mp e _ hj,neg_zero]

theorem Vanishes.shift (hf : Vanishes n f) (r : ℝ) :
    Vanishes n (fun z => f (r +ᵥ z)) := by
  obtain ⟨φ,hφ,e⟩ := hf
  let b : ℂˣ := Units.mk0 (qParam (8:ℕ) r) (qParam_ne_zero _)
  refine ⟨_, hφ.vadd (ζ := b) (b := r) rfl, le_orderTop_iff.mpr fun j hj => ?_⟩
  change ((b^j : ℂˣ) : ℂ) * φ.coeff j = 0
  rw [le_orderTop_iff.mp e _ hj,mul_zero]

theorem Vanishes.nonzero (hf : Vanishes n f) (hne : f ≠ 0) :
    ∃ F : QSeriesFunction 8, F ≠ 0 ∧ QSeriesFunction.toFun F = f ∧ n ≤ F.series.orderTop := by
  obtain ⟨φ,hφ,e⟩ := hf
  exact ⟨hφ.toQSeriesFunction,fun h => hne (by
    change QSeriesFunction.toFun hφ.toQSeriesFunction = 0
    rw [h,map_zero]),rfl,e⟩

theorem boundedStrip.full (hf : boundedStrip f)
    (h : ∀ z : ℍ, ‖f ((4:ℝ) +ᵥ z)‖ = ‖f z‖) : IsBoundedAtImInfty f := by
  obtain ⟨C,R,hc⟩ := hf
  refine isBoundedAtImInfty_iff.mpr ⟨C,R,fun z hz => ?_⟩
  have per : Function.Periodic (fun a : ℝ => ‖f (a +ᵥ z)‖) 4 := by
    intro a
    change ‖f ((a+4) +ᵥ z)‖ = ‖f (a +ᵥ z)‖
    rw [add_comm,add_vadd,h]
  let j := ⌊z.re/4⌋
  have h₁ : (j:ℝ) ≤ z.re/4 := Int.floor_le _
  have h₂ : z.re/4 < (j:ℝ)+1 := Int.lt_floor_add_one _
  have eq : ‖f ((-(j:ℝ)*4) +ᵥ z)‖ = ‖f z‖ := by
    simpa only [zsmul_eq_mul,Int.cast_neg,zero_add,zero_vadd] using
      (per.zsmul (-j)) 0
  rw [← eq]
  exact hc _ (by simpa using hz) (by
    rw [abs_le]
    simp only [vadd_re]
    constructor <;> linarith)

theorem regular_order (hf : MDiff f) (hperiod : ∀ z : ℍ, f ((8:ℝ) +ᵥ z) = f z)
    (hb : IsBoundedAtImInfty f) : Vanishes 0 f := by
  obtain ⟨φ,hφ,e⟩ := exists_hasQExpansion (N := 8) hf
    (by simpa only [Nat.cast_ofNat] using hperiod) (A := 0)
    (by simpa only [zpow_zero,one_mul] using hb)
  exact ⟨φ,hφ,by simpa using e⟩

theorem twisted_order (hf : MDiff f) (hp : ∀ z : ℍ, f ((4:ℝ) +ᵥ z) = -f z)
    (hb : boundedStrip f) : Vanishes 1 f := by
  have bound := hb.full (by intro z; rw [hp,norm_neg])
  have periodic (z : ℍ) : f ((8:ℝ) +ᵥ z) = f z := by
    rw [show (8:ℝ)=4+4 by norm_num,add_vadd,hp,hp,neg_neg]
  obtain ⟨φ,hφ,e⟩ := regular_order hf periodic bound
  have hn : HasQExpansion 8 (-f) (-φ) := fun z => by
    simpa only [HahnSeries.coeff_neg,neg_mul,Pi.neg_apply] using (hφ z).neg
  have hz := hφ.coeff_eq_of_T_zpow_smul hn (b := 4) (by
    intro z
    rw [modular_T_zpow_smul]
    norm_num [hp]) 0
  have h0 : φ.coeff 0 = 0 := by
    simp only [HahnSeries.coeff_neg,Int.cast_zero,mul_zero,AddChar.map_zero_eq_one,one_mul] at hz
    exact CharZero.neg_eq_self_iff.mp hz
  exact ⟨φ,hφ,startsWith_zero_iff.mp (show StartsWith φ 0 0 from ⟨e,h0⟩)⟩

end
end HqqPT.Theta

end

-- Twists.Theta.Norm
section

/-! The valence inequality on the full modular group applied to the six translates. -/

namespace HqqPT.Theta
open UpperHalfPlane ModularGroup ModularForm SlashAction Modular Modular.HqqCM LaurentSeries
open scoped MatrixGroups LaurentSeries Manifold

noncomputable section

variable {f g : ℍ → ℂ} {m n : ℤ}

def RegularNonzero (m : ℤ) (f : ℍ → ℂ) : Prop := Vanishes m f ∧ f ≠ 0

theorem RegularNonzero.mul (hf : RegularNonzero m f) (hg : RegularNonzero n g) :
    RegularNonzero (m+n) (f*g) := by
  refine ⟨hf.1.mul hg.1,fun he => ?_⟩
  obtain ⟨F,hF,ef,-⟩ := hf.1.nonzero hf.2
  obtain ⟨G,hG,eg,-⟩ := hg.1.nonzero hg.2
  refine mul_ne_zero hF hG (QSeriesFunction.ext fun z => ?_)
  rw [map_mul,ef,eg,he,map_zero]

theorem slash_shift (f : ℍ → ℂ) (a : ℕ) (k : ℤ) :
    f ∣[k] (T^a) = (fun z => f ((a:ℝ) +ᵥ z)) := by
  funext z
  rw [← zpow_natCast,SL_slash_apply,modular_T_zpow_smul]
  rw [ModularGroup.denom_apply,ModularGroup.coe_T_zpow]
  simp

theorem RegularNonzero.shift (hf : RegularNonzero m f) (a : ℕ) :
    RegularNonzero m (f ∣[(6:ℤ)] (T^a)) := by
  refine ⟨?_,(slash_eq_zero_iff ..).not.mpr hf.2⟩
  rw [slash_shift]
  exact hf.1.shift _

theorem slash_shift_one (f : ℍ → ℂ) (k : ℤ) :
    f ∣[k] T = (fun z => f ((1:ℝ) +ᵥ z)) := by
  simpa only [pow_one,Nat.cast_one] using slash_shift f 1 k

private theorem full_valence (hi : ∀ γ : SL(2, ℤ), f ∣[(36:ℤ)] γ = f)
    (hv : Vanishes 28 f) : f = 0 := by
  by_contra hn
  obtain ⟨F,hF,ef,ord⟩ := hv.nonzero hn
  let D := levelOneMonomial 8 0 0 (-3)
  have hD : D ≠ 0 := by
    have hv' : D UpperHalfPlane.I ≠ 0 := by
      simp [D,zpow_ne_zero,discriminant_ne_zero]
    intro e
    exact hv' (by rw [e,map_zero,Pi.zero_apply])
  have inv (γ : SL(2, ℤ)) (z : ℍ) : (F*D) (γ • z) = (F*D) z := by
    have eq := congrFun (hi γ) z
    rw [SL_slash_apply] at eq
    have power (v : ℂ) : (v^12) ^ (-3:ℤ) = v ^ (-(36:ℤ)) := by
      rw [← zpow_ofNat,← zpow_mul]
      rfl
    simp only [map_mul,Pi.mul_apply,ef,D,levelOneMonomial_apply,pow_zero,one_mul,
      discriminant_smul,mul_zpow,power,← mul_assoc,eq]
  have lower : (4:ℤ) ≤ (F*D).series.orderTop := by
    rw [map_mul]
    exact le_orderTop_mul ord (startsWith_levelOneMonomial 8 0 0 (-3)).le (by norm_num)
  obtain ⟨c,hc⟩ := exists_eq_algebraMap_of_zero_le_orderTop inv
    (le_trans (by norm_num : (0 : WithTop ℤ) ≤ ↑(4 : ℤ)) lower)
  have hc0 := le_orderTop_iff.mp lower 0 (by decide)
  rw [hc,QSeriesFunction.series_algebraMap] at hc0
  have zero : c = 0 := by simpa [HahnSeries.C_apply] using hc0
  exact mul_ne_zero hF hD (by rw [hc,zero,map_zero])

theorem Law.valence (h : Law f) (hf : Vanishes 20 f)
    (hg : Vanishes 2 (f ∣[(6:ℤ)] S))
    (hl : Vanishes 0 (((f ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^2)) ∣[(6:ℤ)] S)) :
    f = 0 := by
  by_contra hn
  have hF : RegularNonzero 20 f := ⟨hf,hn⟩
  have hG : RegularNonzero 2 (f ∣[(6:ℤ)] S) :=
    ⟨hg,(slash_eq_zero_iff ..).not.mpr hn⟩
  have hL : RegularNonzero 0 (((f ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^2)) ∣[(6:ℤ)] S) :=
    ⟨hl,(slash_eq_zero_iff ..).not.mpr (hG.shift 2).2⟩
  have hT := hG.shift 1
  rw [pow_one] at hT
  have hall : RegularNonzero 28 (bundle f) :=
    ((((hF.mul hG).mul hT).mul (hG.shift 2)).mul (hG.shift 3)).mul hL
  exact hall.2 (full_valence h.invariant hall.1)

end
end HqqPT.Theta

end

-- Twists.Theta.Cusps
section

/-! The root factors disappear after passage to even integral weights. -/

namespace HqqPT.Theta
open UpperHalfPlane ModularGroup ModularForm SlashAction Modular Function.Periodic
open scoped MatrixGroups Manifold

noncomputable section

variable {f g : ℍ → ℂ} {a b : ℕ → ℂ} {t : ℕ}

theorem rootFactor_sq (z : ℍ) : (rootFactor z)^2 = -Complex.I * (z:ℂ) := by
  unfold rootFactor
  rw [← Complex.cpow_mul_nat]
  norm_num

theorem reflect_sq (f : ℍ → ℂ) :
    (reflect f)^2 = fun z => (-Complex.I) * ((f^2) ∣[(3:ℤ)] S) z := by
  funext z
  rw [Pi.pow_apply,reflect,div_pow,← pow_mul,Nat.mul_comm, pow_mul,rootFactor_sq]
  rw [SL_slash_apply,ModularGroup.denom_S,Pi.pow_apply]
  have hi : (-Complex.I)^3 = Complex.I := by
    rw [show (3:ℕ)=2+1 by rfl,pow_succ,neg_sq,Complex.I_sq]
    ring
  rw [mul_pow,hi,div_eq_mul_inv,mul_inv,Complex.inv_I,zpow_neg,zpow_ofNat]
  ring

theorem reflect_four (f : ℍ → ℂ) : (reflect f)^4 = -((f^4) ∣[(6:ℤ)] S) := by
  have e : ((f^2)^2) ∣[(6:ℤ)] S = ((f^2) ∣[(3:ℤ)] S)^2 :=
    pow_slash_SL2 2 3 S (f^2)
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,pow_mul f,e,reflect_sq]
  funext z
  simp only [Pi.pow_apply,Pi.neg_apply,mul_pow,neg_sq,Complex.I_sq,neg_one_mul]

theorem reflect_last (f : ℍ → ℂ) :
    (lastCusp f)^4 = ((((f^4) ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^2)) ∣[(6:ℤ)] S) := by
  have e : (fun z : ℍ => reflect f ((2:ℝ) +ᵥ z))^4 =
      ((reflect f)^4) ∣[(6:ℤ)] (T^2) := by
    rw [slash_shift]
    norm_num [funext_iff]
  rw [lastCusp,reflect_four,e,reflect_four,neg_slash,neg_slash,neg_neg]

theorem boundedStrip.pow (h : boundedStrip f) (n : ℕ) : boundedStrip (f^n) := by
  obtain ⟨C,R,hc⟩ := h
  refine ⟨(C : ℝ) ^ n,R,fun z hz hx => ?_⟩
  rw [Pi.pow_apply,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc z hz hx) _

theorem mdiff_integral_slash (h : MDiff f) (k : ℤ) (A : SL(2, ℤ)) :
    MDiff (f ∣[k] A) := h.slash k A

theorem Series.dual_order (h : Series t a f) :
    Vanishes 2 ((f^4) ∣[(6:ℤ)] S) := by
  have hmd : MDiff ((reflect f)^2) := by
    rw [reflect_sq]
    exact mdifferentiable_const.mul (mdiff_integral_slash
      (h.series.qseries.mdifferentiable.pow 2) 3 S)
  have ht (z : ℍ) : ((reflect f)^2) ((4:ℝ) +ᵥ z) = -((reflect f)^2) z := by
    simp only [Pi.pow_apply,h.shift,mul_pow,Complex.I_sq,neg_one_mul]
  have v := (twisted_order hmd ht (h.dual.pow 2)).sq.neg
  rw [← pow_mul,show (2:ℕ)*2=4 by rfl,reflect_four,neg_neg] at v
  exact v

theorem Series.first_shift (h : Series t a f) (ho : Odd t) :
    (f^4) ∣[(6:ℤ)] T = -(f^4) := by
  let ξ := qParam 8 1
  have e4 : ξ^4 = -1 := by
    unfold ξ qParam
    rw [← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have e8 : ξ^8 = 1 := by
    rw [show (8:ℕ)=4*2 by rfl,pow_mul,e4]
    norm_num
  have e (j : ℕ) (hj : j % 8 = t) : ξ^j = ξ^t := by
    calc
      _ = ξ^(j % 8+8*(j/8)) := by rw [Nat.mod_add_div]
      _ = ξ^t := by rw [pow_add,pow_mul,e8,one_pow,mul_one,hj]
  have trans (z : ℍ) : f ((1:ℝ) +ᵥ z) = ξ^t * f z := by
    apply (h.series _).unique
    refine ((h.series z).mul_left (ξ^t)).congr_fun fun n => ?_
    by_cases he : n % 8 = t
    · rw [coe_vadd,Complex.qParam_add,mul_pow,Complex.ofReal_one]
      dsimp only [ξ] at e ⊢
      rw [e n he]
      ring
    simp [h.support _ he]
  rw [slash_shift_one]
  funext z
  rw [Pi.pow_apply,Pi.neg_apply,Pi.pow_apply,trans,mul_pow,← pow_mul,Nat.mul_comm t 4,
    pow_mul ξ 4,e4,ho.neg_one_pow,neg_one_mul]

theorem Series.law (h : Series t a f) (ho : Odd t) : Law (f^4) := by
  refine ⟨h.first_shift ho,?_⟩
  have h4 : (f^4) ∣[(6:ℤ)] S = -(reflect f)^4 := by rw [reflect_four,neg_neg]
  rw [h4,slash_shift]
  funext z
  norm_num [h.shift,mul_pow,Complex.I_pow_four]

theorem Series.last_order (h : Series t a f) (ho : Odd t) :
    Vanishes 0 ((((f^4) ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^2)) ∣[(6:ℤ)] S) := by
  let H := ((((f^4) ∣[(6:ℤ)] S) ∣[(6:ℤ)] (T^2)) ∣[(6:ℤ)] S)
  have hmd : MDiff H := mdiff_integral_slash (mdiff_integral_slash (mdiff_integral_slash
    (h.series.qseries.mdifferentiable.pow 4) 6 S) 6 (T^2)) 6 S
  have he : H ∣[(6:ℤ)] T = -H := (h.law ho).last_T
  rw [slash_shift_one] at he
  have e (z : ℍ) : H ((1:ℝ) +ᵥ z) = -H z := congrFun he z
  have e4 (z : ℍ) : H ((4:ℝ) +ᵥ z) = H z := by
    rw [show (4:ℝ) = 1+(1+(1+1)) by norm_num,add_vadd,add_vadd,add_vadd,e,e,e,e,
      neg_neg,neg_neg]
  have hb : boundedStrip H := by
    have bnd := h.last.pow 4
    rwa [reflect_last] at bnd
  have e8 (z : ℍ) : H ((8:ℝ) +ᵥ z) = H z := by
    rw [show (8:ℝ) = 4+4 by norm_num,add_vadd,e4,e4]
  exact regular_order hmd e8 (hb.full fun z => by rw [e4])

end
end HqqPT.Theta

end

-- Twists.Theta.Valence
section

/-! Uniqueness and vanishing for both theta kernels. -/

namespace HqqPT.Theta
open UpperHalfPlane ModularGroup Function.Periodic

noncomputable section

variable {a b : ℕ → ℂ} {f g : ℍ → ℂ} {t : ℕ}

theorem boundedStrip.lin (h : boundedStrip f) (k : boundedStrip g) (x y : ℂ) :
    boundedStrip (fun z => x*f z - y*g z) := by
  obtain ⟨C,R,hc⟩ := h
  obtain ⟨D,T,hd⟩ := k
  refine ⟨‖x‖*C + ‖y‖*D,max R T, fun z hz hx =>
    (norm_sub_le _ _).trans ?_⟩
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc z (le_of_max_le_left hz) hx) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hd z (le_of_max_le_right hz) hx) (norm_nonneg _))

theorem reflect_lin (f g : ℍ → ℂ) (x y : ℂ) :
    reflect (fun z => x*f z - y*g z) = fun z => x*reflect f z - y*reflect g z := by
  funext z
  simp only [reflect,sub_div,mul_div_assoc]

theorem Series.lin (h : Series t a f) (k : Series t b g) (x y : ℂ) :
    Series t (fun n => x*a n - y*b n) (fun z => x*f z - y*g z) where
  support n hn := by simp [h.support n hn,k.support n hn]
  series z := by
    refine (((h.series z).mul_left x).sub ((k.series z).mul_left y)).congr_fun fun m => ?_
    simp only [sub_mul,mul_assoc]
  shift z := by
    simp only [reflect_lin,h.shift,k.shift]
    ring
  dual := by rw [reflect_lin]; exact h.dual.lin k.dual x y
  last := by
    unfold lastCusp
    rw [reflect_lin]
    exact (reflect_lin (fun z => reflect f ((2:ℝ) +ᵥ z))
      (fun z => reflect g ((2:ℝ) +ᵥ z)) x y).symm ▸ h.last.lin k.last x y

theorem Series.zero (h : Series t a f) (ho : Odd t) (ha : ∀ j < 5, a j = 0) (m : ℕ) :
    a m = 0 := by
  have v : Vanishes 20 (f^4) := by
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul]
    exact (h.series.order ha).sq.sq
  have eq := (h.law ho).valence v h.dual_order (h.last_order ho)
  have h0 : f = 0 := by
    funext z
    exact eq_zero_of_pow_eq_zero (by simpa only [Pi.pow_apply,Pi.zero_apply] using congrFun eq z :
      (f z)^4 = 0)
  have k : expansion (fun _ => 0) f := by
    intro z
    simp [h0]
  exact congrFun (h.series.coeff_unique k) m

theorem Series.proportional (ht : t = 1 ∨ t = 3) (hf : Series t a f) (hg : Series t b g)
    (m : ℕ) : b t * a m = a t * b m := by
  have ho : Odd t := by rcases ht with rfl|rfl <;> decide
  apply sub_eq_zero.mp
  exact (hf.lin hg (b t) (a t)).zero ho (fun n hn => by
    by_cases he : n = t
    · rw [he,mul_comm,sub_self]
    have ne : n % 8 ≠ t := by omega
    simp [hf.support _ ne,hg.support _ ne]) m

theorem Series.vanish (ht : t = 5 ∨ t = 7) (hf : Series t a f) (m : ℕ) : a m = 0 := by
  have ho : Odd t := by rcases ht with rfl|rfl <;> decide
  exact hf.zero ho (fun j hj => hf.support _ (by omega)) m

end
end HqqPT.Theta

end

-- Twists.Theta.Partial
section

/-!
Finite Fourier transform on the second column of the level matrices.
The alternating character makes this transform commute with all
changes of basis on the left.
-/

namespace HqqPT.Theta
open Modular Modular.HqqCM Matrix Finset UpperHalfPlane
open ZMod (stdAddChar)
open scoped MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N]

abbrev Column (N : ℕ) := Fin 2 → ZMod N
abbrev Family (N : ℕ) := MatMod N → QSeriesFunction N

def insertRight (Y : MatMod N) (v : Column N) : MatMod N :=
  of fun i j => if j = 0 then Y i 0 else v i

def frequency (Y : MatMod N) (v : Column N) : MatMod N :=
  of fun i j => if j = 0 then v i else Y i 1

theorem insertRight_mul (G Y : MatMod N) (v : Column N) :
    insertRight (G * Y) (G *ᵥ v) = G * insertRight Y v := by
  ext i j
  fin_cases j <;> simp [insertRight, Matrix.mul_apply, mulVec, dotProduct]

theorem frequency_mul (G Y : MatMod N) (v : Column N) :
    frequency (G * Y) (G *ᵥ v) = G * frequency Y v := by
  ext i j
  fin_cases j <;> simp [frequency, Matrix.mul_apply, mulVec, dotProduct]

def fourier (f : Family N) (Y : MatMod N) : QSeriesFunction N :=
  (N : ℂ)⁻¹ • ∑ v : Column N, stdAddChar (frequency Y v).det • f (insertRight Y v)

theorem fourier_val (f : Family N) (Y : MatMod N) (τ : ℍ) :
    fourier f Y τ = (N : ℂ)⁻¹ *
      ∑ v : Column N, stdAddChar (frequency Y v).det * f (insertRight Y v) τ := by
  simp only [fourier, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

theorem fourier_mem {f : Family N} {k : ℤ} (hf : f ∈ forms N (MatMod N) k) :
    fourier f ∈ forms N (MatMod N) k := by
  intro g Y τ
  let G : MatMod N := reduce N g
  have hd : G.det = 1 := by simp [G, det_reduce]
  have hG : IsUnit G := (isUnit_iff_isUnit_det _).mpr (hd ▸ isUnit_one)
  have bij : Function.Bijective G.mulVec :=
    Finite.injective_iff_bijective.mp (mulVec_injective_of_isUnit hG)
  change fourier f (G * Y) (g • τ) = denom g τ ^ k * fourier f Y τ
  rw [fourier_val, fourier_val, ← Equiv.sum_comp (Equiv.ofBijective _ bij)]
  simp only [Equiv.ofBijective_apply, frequency_mul, det_mul, hd, one_mul, insertRight_mul]
  rw [mul_left_comm (denom _ _ ^ _), Finset.mul_sum _ _ (denom g τ ^ k)]
  refine congrArg ((N:ℂ)⁻¹ * ·) (sum_congr rfl fun v _ => ?_)
  rw [mul_left_comm (denom _ _ ^ _), ← apply_smul_of_mem_forms hf]

private theorem split_coeff (k c h : ZMod N) (g : MatMod N → ℂ) :
    (∑ v : Column N, stdAddChar (frequency !![k,c;0,h] v).det * g (insertRight !![k,c;0,h] v)) =
      ∑ b : ZMod N, ∑ a : ZMod N, stdAddChar (b*h - c*a) * g !![k,b;0,a] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (ZMod N)).symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have eq : insertRight !![k,c;0,h] ((finTwoArrowEquiv _).symm (b,a)) = !![k,b;0,a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hd : frequency !![k,c;0,h] ((finTwoArrowEquiv _).symm (b,a)) = !![b,c;a,h] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [eq,hd,det_fin_two]
  rfl

theorem fourier_coeff (f : Family N) (k c h : ZMod N) (l : ℤ) :
    (fourier f !![k,c;0,h]).series.coeff l =
      (N : ℂ)⁻¹ * ∑ b : ZMod N, ∑ a : ZMod N,
        stdAddChar (b*h - c*a) * (f !![k,b;0,a]).series.coeff l := by
  simp only [fourier, QSeriesFunction.series_smul, map_sum,
    HahnSeries.coeff_smul, HahnSeries.coeff_sum, smul_eq_mul]
  exact congrArg ((N:ℂ)⁻¹ * ·) (split_coeff k c h (fun A => (f A).series.coeff l))

end
end HqqPT.Theta

end

-- Twists.Theta.Reciprocity
section

/-!
Reciprocity of the determinant and Fourier indices for weight two.
The indicator at the two indices is the same common-divisor test. The
remaining two finite sums are interchanged by Fourier inversion on one
entry of the level matrix.
-/

namespace HqqPT.Theta

open Modular Modular.HqqCM Matrix Finset
open ZMod (stdAddChar)
open scoped MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N]

theorem cancel (g : ZMod N → ℂ) (a b h : ZMod N) :
    (∑ c : ZMod N, (∑ d : ZMod N, stdAddChar (b*h - c*d) * g d) * stdAddChar (c*a))
      = N * (g a * stdAddChar (b*h)) := by
  simp only [sum_mul]
  rw [sum_comm]
  have line (d c : ZMod N) :
      stdAddChar (b*h - c*d) * g d * stdAddChar (c*a) =
      g d * stdAddChar (b*h) * stdAddChar (c*(a-d)) := by
    rw [mul_comm _ (g d), mul_assoc, mul_assoc (g d), ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, show b*h - c*d + c*a = b*h + c*(a-d) by ring]
  simp_rw [line, ← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  simp [sub_eq_zero, ZMod.card, mul_comm]

theorem collapse (f : Family N) (k a h : ZMod N) (l : ℤ) :
    (∑ c : ZMod N, (fourier f !![k,c;0,h]).series.coeff l * stdAddChar (c*a)) =
    ∑ b : ZMod N, (f !![k,b;0,a]).series.coeff l * stdAddChar (b*h) := by
  have one (c : ZMod N) :
      (fourier f !![k,c;0,h]).series.coeff l * stdAddChar (c*a) =
        (N:ℂ)⁻¹ * ∑ b : ZMod N, (∑ d : ZMod N,
          stdAddChar (b*h - c*d) * (f !![k,b;0,d]).series.coeff l) * stdAddChar (c*a) := by
    rw [fourier_coeff, mul_assoc, sum_mul]
  simp_rw [one]
  rw [← mul_sum, sum_comm]
  have hsum (b : ZMod N) := cancel (fun d => (f !![k,b;0,d]).series.coeff l) a b h
  simp_rw [hsum]
  rw [← mul_sum, inv_mul_cancel_left₀ (NeZero.ne (N : ℂ))]

def block (f : Family N) (k a h : ℕ) :=
  (k : ℂ) / N * ∑ b : ZMod N, (f !![k,b;0,a]).series.coeff ((a:ℤ)*h) * stdAddChar (b*(h:ZMod N))

theorem block_flip (f : Family N) (k a h : ℕ) :
    block f k a h = block (fourier f) k h a := by
  rw [block, block, collapse, mul_comm (h : ℤ)]

variable {f : Family N} (hf : f ∈ forms N (MatMod N) 2)

def kernel (n : ℕ) (Y : MatMod N) := (n : ℂ)⁻¹ • heckeOperator hf n Y

private theorem simplify_term (k n m : ℕ) (hk : k ∣ n) (hn : 0 < n) :
    (n : ℂ)⁻¹ * ((k:ℂ) ^ (2:ℤ) * heckeCoeff (n/k) k f ((m:ℤ) / k) 1) =
      block f k (n/k) (m/k) := by
  have eq : (k : ℂ) * ((n/k:ℕ):ℂ) = n := by exact_mod_cast Nat.mul_div_cancel' hk
  have hne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [block,heckeCoeff,mul_one, ← Int.natCast_ediv, Int.cast_natCast]
  have hc : (n:ℂ)⁻¹ * ((k:ℂ)^(2:ℤ) * (((n/k:ℕ):ℂ) / N)) = k / (N:ℂ) := by
    calc
      _ = (n:ℂ)⁻¹ * ((k : ℂ) * ((n/k:ℕ):ℂ) * (k / (N:ℂ))) := by
        rw [show (k:ℂ)^(2:ℤ) = (k:ℂ)^2 from zpow_natCast _ 2]
        ring
      _ = _ := by rw [eq, inv_mul_cancel_left₀ hne]
  rw [← mul_assoc ((k:ℂ)^(2:ℤ)), ← mul_assoc, hc]

theorem kernel_coeff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (kernel hf n 1).series.coeff m =
      ∑ k ∈ n.divisors ∩ m.divisors, block f k (n/k) (m/k) := by
  simp only [kernel,QSeriesFunction.series_smul,HahnSeries.coeff_smul,
    smul_eq_mul,coeff_heckeOperator,sum_filter,Int.natCast_dvd_natCast]
  rw [Nat.sum_divisorsAntidiagonal (fun k a => if k ∣ m then
    (k:ℂ) ^ (2:ℤ) * heckeCoeff a k f ((m:ℤ) / k) 1 else 0), mul_sum]
  have e : n.divisors ∩ m.divisors = {k ∈ n.divisors | k ∣ m} := by
    ext k
    simp only [mem_inter,mem_filter,Nat.mem_divisors,hm.ne',ne_eq,
      not_false_eq_true,and_true]
  rw [e,sum_filter]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_ite,mul_zero,simplify_term k n m (Nat.dvd_of_mem_divisors hk) hn]

theorem reciprocal {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (kernel hf n 1).series.coeff m =
      (kernel (fourier_mem hf) m 1).series.coeff n := by
  rw [kernel_coeff hf hn hm, kernel_coeff _ hm hn, inter_comm]
  exact sum_congr rfl fun k _ => block_flip f _ _ _

end
end HqqPT.Theta

end

-- Twists.Theta.Spaces
section

/-!
Finite-dimensionality of families of positive order, including the
extension to any fixed principal-part bound. We need only evaluate finitely
many coefficients on all sheets together.
-/

namespace HqqPT.Theta
open UpperHalfPlane ModularForm Modular Modular.HqqCM LaurentSeries Finset
open scoped MatrixGroups LaurentSeries

noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type} [MulAction SL(2, ZMod N) ι]
    {k : ℤ} {f : ι → QSeriesFunction N}

theorem scalar_zero {F : QSeriesFunction N} (inv : ∀ (γ : SL(2, ℤ)) z, F (γ • z) = F z)
    (h : (1 : ℤ) ≤ F.series.orderTop) : F = 0 := by
  obtain ⟨c,hc⟩ := exists_eq_algebraMap_of_zero_le_orderTop inv (le_orderTop_mono h)
  have hc0 := le_orderTop_iff.mp h 0 (by decide)
  rw [hc,QSeriesFunction.series_algebraMap] at hc0
  have zero : c = 0 := by simpa [HahnSeries.C_apply] using hc0
  rw [hc,zero,map_zero]

theorem invariant_zero [Fintype ι] (hf : f ∈ forms N ι 0)
    (ho : ∀ i, (1:ℤ) ≤ (f i).series.orderTop) : f = 0 := by
  classical
  by_contra hn
  let s := univ.filter fun i => f i ≠ 0
  have hne : s.Nonempty := by
    by_contra hs
    exact hn (funext fun i => by
      by_contra hi
      exact hs ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  have eq : (∑ t ∈ powersetCard s.card univ, ∏ i ∈ t, f i) = ∏ i ∈ s, f i := by
    refine sum_eq_single_of_mem s (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩) ?_
    intro t ht hts
    by_contra h
    apply hts
    refine eq_of_subset_of_card_le (fun i hi => mem_filter.mpr ⟨mem_univ i,?_⟩)
      (mem_powersetCard.mp ht).2.ge
    exact (prod_ne_zero_iff.mp h) _ hi
  have inv := sum_prod_apply_smul hf s.card
  rw [eq] at inv
  have zero : (∏ i ∈ s, f i) = 0 := by
    apply scalar_zero inv
    rw [map_prod]
    refine le_orderTop_prod (k := fun _ => 1) (fun i _ => ho i) ?_
    simpa using card_pos.mpr hne
  exact (prod_ne_zero_iff.mpr (fun i hi => (mem_filter.mp hi).2)) zero

theorem order_power {F : QSeriesFunction N} {m : ℤ}
    (h : m ≤ F.series.orderTop) (r : ℕ) :
    ((r:ℤ) * m) ≤ (F^r).series.orderTop := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,map_mul]
    exact le_orderTop_mul ih h (by push_cast; rw [add_mul,one_mul])

theorem all_zero [Fintype ι] (hf : f ∈ forms N ι k)
    (ho : ∀ i, ((N:ℤ)*k + 1) ≤ (f i).series.orderTop) (hk : 0 ≤ k) : f = 0 := by
  let D := levelOneMonomial N 0 0 (-k)
  let F := fun i => (f i)^12 * D
  have hF : F ∈ forms N ι 0 := by
    apply mem_forms_zero.mpr
    intro γ i z
    have inv : D (γ • z) = denom γ z ^ (12 * -k) * D z := by
      simpa only [Nat.cast_zero,mul_zero,zero_add] using
        (levelOneMonomial_mem_forms (N := N) (ι := ι) 0 0 (-k) γ i z)
    have powers (d : ℂ) (hd : d ≠ 0) : (d^k)^12 * d^(12 * -k) = 1 := by
      rw [← zpow_ofNat,← zpow_mul,← zpow_add₀ hd,show k*12+12 * -k=0 by ring,zpow_zero]
    simp only [F,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,hf γ i z,inv,mul_pow]
    rw [mul_mul_mul_comm,powers _ (denom_ne_zero γ z),one_mul]
  have hh : ∀ i, (1:ℤ) ≤ (F i).series.orderTop := by
    intro i
    unfold F
    rw [map_mul]
    refine le_orderTop_mul (order_power (ho i) 12)
      (startsWith_levelOneMonomial N 0 0 (-k)).le ?_
    push_cast
    nlinarith [mul_nonneg (Int.natCast_nonneg N) hk]
  have hD : D ≠ 0 := by
    have h : D UpperHalfPlane.I ≠ 0 := by
      simp [D,zpow_ne_zero,discriminant_ne_zero]
    intro e
    exact h (by rw [e,map_zero,Pi.zero_apply])
  funext i
  have e : (f i)^12 * D = 0 := congrFun (invariant_zero hF hh) i
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_right hD)

def space (N : ℕ) (ι : Type) [MulAction SL(2, ZMod N) ι] (k a : ℤ) :
    Submodule ℂ (ι → QSeriesFunction N) :=
  { carrier := {f | f ∈ forms N ι k ∧ ∀ i, a ≤ (f i).series.orderTop}
    zero_mem' := ⟨zero_mem _,fun i => by simp⟩, add_mem' := by
      rintro f g ⟨hf,h⟩ ⟨hg,h'⟩
      refine ⟨add_mem hf hg,fun i => ?_⟩
      rw [Pi.add_apply,map_add]
      exact le_orderTop_add (h i) (h' i)
    smul_mem' := by
      rintro c f ⟨hf,h⟩
      refine ⟨Submodule.smul_mem _ _ hf,fun i => ?_⟩
      rw [Pi.smul_apply,QSeriesFunction.series_smul]
      exact le_orderTop_smul (h i) c }

abbrev positive (N : ℕ) [NeZero N] := space N (MatMod N) 2 1

variable {a : ℤ}

def initialPart (N : ℕ) (ι : Type) [MulAction SL(2, ZMod N) ι] (k a : ℤ) :
    space N ι k a →ₗ[ℂ] ι → Fin ((N*k + 1 - a : ℤ).toNat) → ℂ where
  toFun f i l := (f.val i).series.coeff (a + l.val)
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

theorem initialPart_injective [Fintype ι] (hk : 0 ≤ k) (a : ℤ) :
    Function.Injective (initialPart N ι k a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  apply Subtype.ext
  refine all_zero f.property.1 (fun i => le_orderTop_iff.mpr fun j hj => ?_) hk
  change j < (N:ℤ) * k + 1 at hj
  by_cases ha : j < a
  · exact le_orderTop_iff.mp (f.property.2 i) j ha
  let l : Fin ((N*k + 1 - a : ℤ).toNat) := ⟨(j-a).toNat,by
    apply (Int.toNat_lt_toNat (by linarith)).mpr
    linarith⟩
  have he : (f.val i).series.coeff (a + l.val) = 0 := congrFun (congrFun h i) l
  rwa [show a + (l.val:ℤ) = j by unfold l; dsimp; omega] at he

theorem space_finite [Fintype ι] (hk : 0 ≤ k) (a : ℤ) :
    FiniteDimensional ℂ (space N ι k a) :=
  FiniteDimensional.of_injective _ (initialPart_injective hk a)

instance : FiniteDimensional ℂ (positive N) := space_finite (by decide) _

end
end HqqPT.Theta

end

-- Twists.Theta.Dual
section

/-! The paired values on the I and S sheets of the weight two kernel. -/

namespace HqqPT.Theta
open UpperHalfPlane ModularGroup ModularForm Modular Modular.HqqCM LaurentSeries Finset
open scoped MatrixGroups LaurentSeries

noncomputable section

variable {N : ℕ} [NeZero N] {f : Family N}

theorem kernel_positive (hf : f ∈ positive N) (n : ℕ) :
    kernel hf.1 n ∈ positive N := by
  have h : heckeOperator hf.1 n ∈ positive N := by
    refine ⟨heckeOperator_mem_forms hf.1 n,fun Y =>
      le_orderTop_iff.mpr fun j hj => ?_⟩
    by_cases hn : j < 0
    · exact le_orderTop_iff.mp (zero_le_orderTop_heckeOperator hf.1 n Y
        (fun i => le_orderTop_mono (hf.2 i))) _ hn
    have h0 (X) : (f X).series.coeff 0 = 0 := le_orderTop_iff.mp (hf.2 X) _ (by decide)
    rw [show j=0 by omega,coeff_heckeOperator]
    simp [heckeCoeff,h0]
  exact Submodule.smul_mem _ (n:ℂ)⁻¹ h

theorem fourier_positive (hf : f ∈ positive N) : fourier f ∈ positive N := by
  refine ⟨fourier_mem hf.1,fun Y => le_orderTop_iff.mpr fun j hj => ?_⟩
  have h0 (X) : (f X).series.coeff j = 0 := le_orderTop_iff.mp (hf.2 X) _ hj
  simp [fourier,QSeriesFunction.series_smul,HahnSeries.coeff_sum,h0]

def right (f : Family N) (X : MatMod N) : Family N := fun Y => f (Y*X)

theorem right_positive (hf : f ∈ positive N) (X : MatMod N) :
    right f X ∈ positive N := by
  refine ⟨fun γ Y z => ?_,fun Y => hf.2 (Y*X)⟩
  change f ((reduce N γ * Y) * X) (γ • z) = _
  rw [mul_assoc]
  exact apply_smul_of_mem_forms hf.1 γ (Y*X) z

theorem kernel_right (hf : f ∈ positive N) (X : MatMod N) (m : ℕ) :
    kernel (right_positive hf X).1 m 1 = kernel hf.1 m X := by
  unfold kernel
  apply congrArg ((m:ℂ)⁻¹ • ·)
  apply QSeriesFunction.series_injective
  ext l
  simp only [coeff_heckeOperator,heckeCoeff,right,mul_one]

def turnS (N : ℕ) : MatMod N := reduce N S

def dual (f : Family N) : Family N := fourier (right (fourier f) (turnS N))

theorem dual_positive (hf : f ∈ positive N) : dual f ∈ positive N :=
  fourier_positive (right_positive (fourier_positive hf) _)

def rowImage (f : positive N) (m : ℕ) : positive N :=
  ⟨_,kernel_positive (fourier_positive f.prop) m⟩

def coefficient (X : MatMod N) (j : ℕ) : positive N →ₗ[ℂ] ℂ where
  toFun f := (f.val X).series.coeff (j:ℤ)
  map_add' f g := by simp
  map_smul' c f := by simp

def hit (hf : f ∈ positive N) (n m : ℕ) := (kernel hf.1 n 1).series.coeff m

theorem rowImage_pair (f : positive N) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    coefficient 1 n (rowImage f m) = hit f.prop n m ∧
    coefficient (turnS N) n (rowImage f m) = hit (dual_positive f.prop) n m := by
  constructor
  · exact (reciprocal f.prop.1 hn hm).symm
  · have e := reciprocal (right_positive (fourier_positive f.prop) (turnS N)).1 hm hn
    rw [kernel_right (fourier_positive f.prop)] at e
    exact e

theorem atS (f : positive N) (z : ℍ) :
    f.val 1 (S • z) = (z:ℂ)^2 * f.val (turnS N) z := by
  have e := apply_smul_of_mem_forms f.prop.1 S (turnS N) z
  have hs : reduce N S * turnS N = -1 := by
    rw [turnS,← map_mul]
    have eq : (S : MatInt) * (S : MatInt) = -1 :=
      congrArg (fun x : SL(2,ℤ) => x.val) S_mul_S_eq
    rw [eq,map_neg,map_one]
  rw [hs,apply_neg_of_mem_forms f.prop.1 (by decide),ModularGroup.denom_S,zpow_ofNat] at e
  exact e

end
end HqqPT.Theta

end

-- Twists.Theta.Separation
section

/-! Constructing a vector from any compatible set of evaluations.
To pass from integral relations to complex ones, use the field of
definition of a shortest dependency and clear its denominators. -/

namespace HqqPT.Theta

open Finset
noncomputable section

variable {ι : Type} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem interpolate [FiniteDimensional ℂ V] (w : ι → Module.Dual ℂ V) (z : ι → ℂ)
    (h : ∀ (s : Finset ι) (a : ι → ℂ),
      (∀ x : V, (∑ i ∈ s, a i * w i x) = 0) → (∑ i ∈ s, a i * z i) = 0) :
    ∃ x : V, ∀ i, w i x = z i := by
  classical
  let A := Finsupp.linearCombination ℂ w
  let b := Finsupp.linearCombination ℂ z
  have hb : b ∈ LinearMap.range A.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro a ha
    change A a = 0 at ha
    simp only [b,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    apply h
    intro x
    simpa only [A,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.zero_apply,smul_eq_mul] using LinearMap.congr_fun ha x
  obtain ⟨g,hg⟩ := hb
  refine ⟨(Module.evalEquiv ℂ V).symm g,fun i => ?_⟩
  have hi : g (A (Finsupp.single i 1)) = b (Finsupp.single i 1) :=
    LinearMap.congr_fun hg _
  simpa only [A,b,Finsupp.linearCombination_single,one_smul,Module.apply_evalEquiv_symm_apply]
    using hi

def row (s : Finset ι) (c x : ι → ℂ) : ℂ := ∑ i ∈ s, c i * x i

def relation (X : Set (ι → ℂ)) (s : Finset ι) (c : ι → ℂ) : Prop :=
  ∀ x ∈ X, row s c x = 0

def certifies (X : Set (ι → ℂ)) (z : ι → ℂ) : Prop :=
  ∀ (s : Finset ι) (c : ι → ℤ),
    relation X s (fun i => (c i:ℂ)) → row s (fun i => (c i:ℂ)) z = 0

variable {X : Set (ι → ℂ)} {s : Finset ι} {z a b : ι → ℂ}

lemma row_sub (s : Finset ι) (d : ℂ) (a b x : ι → ℂ) :
    row s (fun i => a i - d * b i) x = row s a x - d * row s b x := by
  simp only [row,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

lemma relation.sub (ha : relation X s a) (hb : relation X s b) (d : ℂ) :
    relation X s (fun i => a i - d * b i) := by
  intro x hx
  rw [row_sub,ha x hx,hb x hx,mul_zero,sub_zero]

lemma row_scale (s : Finset ι) (d : ℂ) (a x : ι → ℂ) :
    row s (fun i => d * a i) x = d * row s a x := by
  simp only [row,mul_assoc,mul_sum]

lemma clear_coefficients (s : Finset ι) (r : ι → ℚ) :
    ∃ (d : ℂ) (c : ι → ℤ), d ≠ 0 ∧ ∀ i ∈ s, (c i:ℂ) = d * (r i : ℂ) := by
  let D := ∏ j ∈ s, (r j).den
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun j _ => (r j).den_ne_zero
  refine ⟨D,fun i => (D/(r i).den:ℕ) * (r i).num, by exact_mod_cast hd, fun i hi => ?_⟩
  have hv : (r i).den ∣ D := dvd_prod_of_mem (fun j => (r j).den) hi
  have he : ((D / (r i).den:ℕ):ℂ) * ((r i).den:ℂ) = D :=
    by exact_mod_cast Nat.div_mul_cancel hv
  have hr : ((r i).den:ℂ) * (r i:ℂ) = (r i).num := by
    exact_mod_cast (r i).den_mul_eq_num
  rw [Int.cast_mul,Int.cast_natCast,← hr,← mul_assoc,he]

lemma certifies.rational (hz : certifies X z) (ha : relation X s a)
    (hr : ∀ i ∈ s, ∃ q : ℚ, (q:ℂ) = a i) : row s a z = 0 := by
  classical
  choose! r h using hr
  obtain ⟨d,c,hd,e⟩ := clear_coefficients s r
  have he (x) : row s (fun i => (c i:ℂ)) x = d * row s a x := by
    rw [← row_scale]
    exact sum_congr rfl fun i hi => by simp only [e i hi,h i hi]
  have eq := hz s c (fun x hx => by rw [he,ha x hx,mul_zero])
  rw [he] at eq
  exact (mul_eq_zero.mp eq).resolve_left hd

def stable (X : Set (ι → ℂ)) : Prop :=
  ∀ (g : ℂ ≃+* ℂ) (s : Finset ι) (a : ι → ℂ),
    relation X s a → relation X s (fun i => g (a i))

lemma certifies.complex (hz : certifies X z) (hs : stable X)
    (s : Finset ι) (a : ι → ℂ) (ha : relation X s a) : row s a z = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    have vanish (b : ι → ℂ) (hb : relation X s b) (j : ι) (hj : j ∈ s) (zero : b j = 0) :
        row s b z = 0 := by
      have hr (x) : row s b x = row (s.erase j) b x := by
        unfold row
        rw [← add_sum_erase _ _ hj,zero,zero_mul,zero_add]
      rw [hr]
      exact ih _ (erase_ssubset hj) b (fun x hx => by rw [← hr,hb x hx])
    by_cases he : ∃ j ∈ s, a j ≠ 0
    · obtain ⟨j,hj,hj'⟩ := he
      let b := fun i => (a j)⁻¹ * a i
      have hb : relation X s b := fun x hx => by
        unfold b
        rw [row_scale,ha x hx,mul_zero]
      have bj : b j = 1 := inv_mul_cancel₀ hj'
      by_contra hn
      have fixed (i) (hi : i ∈ s) (g : ℂ ≃+* ℂ) : g (b i) = b i := by
        by_contra hne
        let c := fun k => g (b k) - 1 * b k
        have hc : relation X s c := (hs g s b hb).sub hb 1
        have zero : row s c z = 0 := vanish c hc j hj (by simp [c,bj])
        have nci : c i ≠ 0 := by simpa [c] using sub_ne_zero.mpr hne
        have close := vanish _ (ha.sub hc (a i / c i)) i hi
          (by rw [div_mul_cancel₀ _ nci,sub_self])
        rw [row_sub,zero,mul_zero,sub_zero] at close
        exact hn close
      have hbz := hz.rational hb (fun i hi => HqqTwin.Sum.rational (fixed i hi))
      unfold b at hbz
      rw [row_scale] at hbz
      exact mul_ne_zero (inv_ne_zero hj') hn hbz
    push Not at he
    exact sum_eq_zero fun i hi => by rw [he i hi,zero_mul]

end
end HqqPT.Theta

end

-- Twists.Theta.Pairing
section

/-! Passage from integral test relations to a single full-level form
with prescribed coefficients both at the identity and at S. -/

namespace HqqPT.Theta

open Modular Modular.HqqCM Finset
noncomputable section

abbrev Key (N : ℕ) := ℕ+ × MatMod N
abbrev Table (N : ℕ) := Key N → ℂ
abbrev Weight (N : ℕ) := MatMod N → ℂ
abbrev Site := Bool × ℕ+

variable {N : ℕ} [NeZero N]

def sample (x : Table N) (w : Weight N) (n : ℕ+) : ℂ :=
  ∑ Y : MatMod N, w Y * x (n,Y)

def atSite (N : ℕ) [NeZero N] (i : Site) : Module.Dual ℂ (positive N) :=
  coefficient (if i.1 then turnS N else 1) i.2

def realizes (x : Table N) (w : Bool → Weight N) : Prop :=
  ∃ f : positive N, ∀ i : Site, atSite N i f = sample x (w i.1) i.2

theorem realizes_of_hit {x : Table N} {w : Bool → Weight N} {m : ℕ} (hm : 0 < m)
    (f : positive N)
    (a : ∀ n : ℕ+, hit f.prop n m = sample x (w false) n)
    (b : ∀ n : ℕ+, hit (dual_positive f.prop) n m = sample x (w true) n) :
    realizes x w := by
  refine ⟨rowImage f m,fun i => ?_⟩
  rcases i with ⟨_|_,n⟩
  · exact (rowImage_pair f n.2 hm).1.trans (a n)
  · exact (rowImage_pair f n.2 hm).2.trans (b n)

def combined (s : Finset Site) (a : Site → ℂ) (w : Bool → Weight N)
    (j : Key N) : ℂ :=
  ∑ i ∈ s, if j.1 = i.2 then a i * w i.1 j.2 else 0

theorem combine (s : Finset Site) (a : Site → ℂ) (w : Bool → Weight N)
    (x : Table N) :
    row (s.image Prod.snd ×ˢ univ) (combined s a w) x =
      ∑ i ∈ s, a i * sample x (w i.1) i.2 := by
  unfold row combined
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_product]
  have hmem : i.2 ∈ s.image Prod.snd := mem_image_of_mem _ hi
  rw [sum_eq_single_of_mem i.2 hmem]
  · simp [sample,mul_sum,mul_assoc]
  exact fun j _ hne => by simp [hne]

theorem realizes_of_certifies {X : Set (Table N)} {z : Table N} (hs : stable X)
    (hz : certifies X z) (w : Bool → Weight N)
    (h : ∀ x ∈ X, realizes x w) : realizes z w := by
  apply interpolate
  intro s a h0
  rw [← combine]
  apply hz.complex hs
  intro x hx
  obtain ⟨f,hf⟩ := h x hx
  rw [combine]
  simpa only [hf] using h0 f

end
end HqqPT.Theta

end

-- Twists.Theta.Polar
section

/-! The normalized finite transform for the determinant lattice. -/

namespace HqqPT.Theta
open Modular Modular.HqqCM Matrix Finset UpperHalfPlane ModularGroup
open ZMod (stdAddChar)
open scoped MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N]

def polar (X Y : MatMod N) : ZMod N := (X+Y).det - X.det - Y.det

theorem polar_eq (X Y : MatMod N) :
    polar X Y = X 0 0 * Y 1 1 - X 0 1 * Y 1 0 + X 1 1 * Y 0 0 - X 1 0 * Y 0 1 := by
  simp only [polar,det_fin_two,Matrix.add_apply]
  ring

def detTransform (w : MatMod N → ℂ) (Y : MatMod N) : ℂ :=
  ((N:ℂ)⁻¹)^2 * ∑ X : MatMod N, stdAddChar (polar X Y) * w X

def columns (N : ℕ) : Column N × Column N ≃ MatMod N where
  toFun v := Matrix.of fun i j => if j = 0 then v.1 i else v.2 i
  invFun X := (fun i => X i 0,fun i => X i 1)
  left_inv v := by rfl
  right_inv X := by
    ext i j
    fin_cases j <;> rfl

theorem col_zero (v w : Column N) (i : Fin 2) : columns N (v,w) i 0 = v i := rfl
theorem col_one (v w : Column N) (i : Fin 2) : columns N (v,w) i 1 = w i := rfl

theorem turn_entries (Y : MatMod N) (v : Column N) :
    insertRight Y v * reduce N S = columns N (v,fun i => -Y i 0) := by
  ext i j
  fin_cases j <;> simp [col_zero,col_one,S,Matrix.mul_apply,Fin.sum_univ_two,insertRight]

theorem both_entries (Y : MatMod N) (v w : Column N) :
    (frequency Y v).det +
    (frequency (columns N (v,fun i => -Y i 0)) w).det =
      polar (columns N (v,w)) Y := by
  simp [frequency,col_zero,col_one,det_fin_two,polar_eq]
  ring

theorem double_fourier (f : Family N) (Y : MatMod N) (z : ℍ) :
    fourier (fun X => fourier f (X * reduce N S)) Y z =
      detTransform (fun X => f X z) Y := by
  rw [fourier_val,detTransform,← Equiv.sum_comp (columns N),Fintype.sum_prod_type,sq, mul_assoc]
  simp_rw [fourier_val,turn_entries]
  simp only [mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  have h : insertRight (columns N (v,fun i => -Y i 0)) w = columns N (v,w) := by
    ext i j
    fin_cases j <;> rfl
  rw [h,← both_entries,AddChar.map_add_eq_mul]
  ring

theorem detTransform_move (e : MatMod N ≃ MatMod N)
    (he : ∀ A B, polar (e A) (e B) = polar A B) (w : MatMod N → ℂ) (Y : MatMod N) :
    detTransform (fun X => w (e X)) Y = detTransform w (e Y) := by
  unfold detTransform
  rw [← Equiv.sum_comp e (fun X => stdAddChar (polar X (e Y)) * w X)]
  simp only [he]

theorem detTransform_sum {ι : Type} (s : Finset ι) (w : ι → MatMod N → ℂ)
    (v : ι → ℂ) (Y : MatMod N) :
    detTransform (fun X => ∑ i ∈ s, w i X * v i) Y =
      ∑ i ∈ s, detTransform (w i) Y * v i := by
  unfold detTransform
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

end
end HqqPT.Theta

end

-- Twists.Theta.Twist
section

/-!
Residue weights on the correspondence with a fixed choice of determinant
component. Moving both sheets by the same matrix preserves the weight.
-/

namespace HqqPT.Theta
open Modular Modular.HqqCM UpperHalfPlane Finset LaurentSeries
open Matrix hiding mul_inv_rev
open scoped MatrixGroups

noncomputable section
variable {N : ℕ} [NeZero N]

abbrev UnitSheet (N : ℕ) := (MatMod N)ˣ

def transport (B X : UnitSheet N) : MatMod N ≃ MatMod N where
  toFun Y := (↑B⁻¹ : MatMod N) * Y * ↑X
  invFun Y := ↑B * Y * (↑X⁻¹ : MatMod N)
  left_inv Y := by simp only [← mul_assoc,Units.inv_mul,Units.mul_inv,one_mul,
    Units.inv_mul_cancel_right,Units.mul_inv_cancel_right]
  right_inv Y := by simp only [← mul_assoc,Units.inv_mul,Units.mul_inv,one_mul,
    Units.inv_mul_cancel_right,Units.mul_inv_cancel_right]

theorem transport_det {B X : UnitSheet N} (h : B.val.det = X.val.det)
    (Y : MatMod N) : (transport B X Y).det = Y.det := by
  have hi := congrArg Matrix.det B.inv_mul
  rw [det_mul,det_one] at hi
  change ((↑B⁻¹ : MatMod N) * Y * ↑X).det = _
  rw [det_mul,det_mul,← h]
  rw [mul_right_comm,hi,one_mul]

theorem transport_polar {B X : UnitSheet N} (h : B.val.det = X.val.det)
    (Y Z : MatMod N) : polar (transport B X Y) (transport B X Z) = polar Y Z := by
  have hadd : transport B X Y + transport B X Z = transport B X (Y+Z) := by
    change (↑B⁻¹ : MatMod N) * Y * ↑X + (↑B⁻¹ : MatMod N) * Z * ↑X =
      (↑B⁻¹ : MatMod N) * (Y+Z) * ↑X
    rw [mul_add,add_mul]
  rw [polar,hadd,transport_det h,transport_det h,transport_det h,polar]

def restrictDet (X B : UnitSheet N) (f : Family N) : QSeriesFunction N :=
  if B.val.det = X.val.det then f B else 0

def lifted (X : UnitSheet N) (f : Family N) (w : MatMod N → ℂ) : Family N :=
  fun Y => ∑ B : UnitSheet N, w (transport B X Y) • restrictDet X B f

theorem lifted_apply (X : UnitSheet N) (f : Family N)
    (w : MatMod N → ℂ) (Y : MatMod N) (z : ℍ) :
    lifted X f w Y z =
      ∑ B : UnitSheet N, w (transport B X Y) * restrictDet X B f z := by
  simp only [lifted,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

def sheetSL (N : ℕ) [NeZero N] (γ : SL(2,ℤ)) : UnitSheet N :=
  ((isUnit_iff_isUnit_det (reduce N γ)).mpr (by simp [det_reduce])).unit

theorem transport_left (B X : UnitSheet N) (γ : SL(2,ℤ)) (Y : MatMod N) :
    transport (sheetSL N γ * B) X (reduce N γ * Y) = transport B X Y := by
  change (↑((sheetSL N γ * B)⁻¹) : MatMod N) * (↑(sheetSL N γ) * Y) * ↑X =
    (↑B⁻¹ : MatMod N) * Y * ↑X
  rw [mul_inv_rev,Units.val_mul,mul_assoc (↑B⁻¹ : MatMod N),← mul_assoc
    (↑(sheetSL N γ)⁻¹ : MatMod N),Units.inv_mul,one_mul]

theorem restrictDet_smul (X B : UnitSheet N) {f : Family N} (hf : f ∈ positive N)
    (γ : SL(2,ℤ)) (z : ℍ) :
    restrictDet X (sheetSL N γ * B) f (γ • z) = denom γ z ^ (2:ℤ) * restrictDet X B f z := by
  have hγ : (sheetSL N γ).val = reduce N γ := rfl
  have he : (sheetSL N γ * B).val.det = B.val.det := by
    rw [Units.val_mul,hγ,det_mul]
    simp [det_reduce]
  rw [restrictDet,he,restrictDet]
  by_cases hb : B.val.det = X.val.det
  · rw [ite_eq_left hb,ite_eq_left hb,Units.val_mul,hγ]
    exact apply_smul_of_mem_forms hf.1 γ B z
  simp [hb]

theorem lifted_positive (X : UnitSheet N) {f : Family N} (hf : f ∈ positive N)
    (w : MatMod N → ℂ) : lifted X f w ∈ positive N := by
  constructor
  · intro γ Y z
    change lifted X f w (reduce N γ * Y) (γ • z) = _
    rw [lifted_apply,lifted_apply,← Equiv.sum_comp (Equiv.mulLeft (sheetSL N γ)),mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [show (Equiv.mulLeft (sheetSL N γ)) B = sheetSL N γ * B from rfl,
      transport_left,restrictDet_smul _ _ hf,mul_left_comm]
  intro Y
  apply le_orderTop_iff.mpr
  intro j hj
  have zero (B : UnitSheet N) : (restrictDet X B f).series.coeff j = 0 := by
    unfold restrictDet
    split
    · exact le_orderTop_iff.mp (hf.2 _) j hj
    simp
  simp [lifted,QSeriesFunction.series_smul,HahnSeries.coeff_sum,zero]

theorem lifted_transform (X : UnitSheet N) (f : Family N)
    (w : MatMod N → ℂ) (Y : MatMod N) (z : ℍ) :
    detTransform (fun A => lifted X f w A z) Y =
      lifted X f (detTransform w) Y z := by
  simp only [lifted_apply]
  rw [detTransform_sum univ (fun B A => w (transport B X A)) (fun B => restrictDet X B f z)]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : B.val.det = X.val.det
  · rw [detTransform_move (transport B X) (transport_polar h)]
  simp [restrictDet,h]

end
end HqqPT.Theta

end

-- Twists.Theta.Rows
section

/-! Test rows indexed by the determinant and the residue matrix. -/

namespace HqqPT.Theta
open Modular Modular.HqqCM Finset Matrix
open scoped MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N]

def singleWeight (Y : MatMod N) : Weight N :=
  fun X => if X=Y then 1 else 0

def test (X : UnitSheet N) (g : positive N) (m : ℕ) : Table N :=
  fun i => hit (lifted_positive X g.prop (singleWeight i.2)) i.1 m

def allTests (N : ℕ) [NeZero N] : Set (Table N) :=
  {x | ∃ (X : UnitSheet N) (g : positive N) (m : ℕ), 0 < m ∧ x = test X g m}

def fLift (X : UnitSheet N) (g : positive N) (w : Weight N) : positive N :=
  ⟨lifted X g.val w,lifted_positive X g.prop w⟩

theorem hit_add (g h : positive N) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    hit (g+h).prop n m = hit g.prop n m + hit h.prop n m := by
  unfold hit
  rw [kernel_coeff _ hn hm,kernel_coeff _ hn hm,kernel_coeff _ hn hm]
  simp only [block,Submodule.coe_add,Pi.add_apply,map_add,HahnSeries.coeff_add, add_mul,sum_add_distrib,mul_add]

theorem hit_smul (g : positive N) (c : ℂ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    hit (c • g).prop n m = c * hit g.prop n m := by
  unfold hit
  rw [kernel_coeff _ hn hm,kernel_coeff _ hn hm,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [block,block,mul_left_comm c,mul_sum _ _ c]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,QSeriesFunction.series_smul,
    HahnSeries.coeff_smul,smul_eq_mul,mul_assoc]

def hitLinear {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : positive N →ₗ[ℂ] ℂ where
  toFun g := hit g.prop n m
  map_add' g h := hit_add g h hn hm
  map_smul' c g := hit_smul g c hn hm

theorem fLift_sum (X : UnitSheet N) (g : positive N) (w : Weight N) :
    fLift X g w = ∑ Y : MatMod N, w Y • fLift X g (singleWeight Y) := by
  apply Subtype.ext
  ext A : 1
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,
    fLift,lifted,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  simp [singleWeight,ite_smul,smul_ite]

theorem sample_test (X : UnitSheet N) (g : positive N) (w : Weight N)
    {m : ℕ} (hm : 0 < m) (n : ℕ+) :
    hit (fLift X g w).prop n m = sample (test X g m) w n := by
  change hitLinear n.2 hm (fLift X g w) = _
  rw [fLift_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem fLift_dual (X : UnitSheet N) (g : positive N) (w : Weight N) :
    (⟨dual (fLift X g w).val,dual_positive (fLift X g w).prop⟩ : positive N) =
      fLift X g (detTransform w) := by
  apply Subtype.ext
  funext A
  apply QSeriesFunction.ext
  intro z
  exact (double_fourier (lifted X g.val w) A z).trans (lifted_transform X g.val w A z)

def both (w : Weight N) (i : Bool) : Weight N :=
  if i then detTransform w else w

theorem allTests_realize (w : Weight N) : ∀ x ∈ allTests N, realizes x (both w) := by
  rintro _ ⟨X,g,m,hm,rfl⟩
  refine realizes_of_hit hm (fLift X g w) (sample_test X g w hm) (fun n => ?_)
  have e := congrArg (hitLinear n.2 hm) (fLift_dual X g w)
  exact e.trans (sample_test X g (detTransform w) hm n)

end
end HqqPT.Theta

end

-- Twists.Theta.Covariance
section

/-!
Cyclotomic descent. The row for one residue is carried to the row
for the very same residue on the conjugate sheet. In particular, the
kernel of the full system of rows is stable under all automorphisms.
-/

namespace HqqPT.Theta
open Modular Modular.HqqCM Finset
open Matrix hiding mul_inv_rev
open ProfiniteInt (cyclotomic isUnit_cyclotomic)
open scoped MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N]

def cyclo (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : UnitSheet N :=
  (isUnit_cyclotomicMatrix N σ).unit

def Conjugate (σ : ℂ ≃+* ℂ) (f g : positive N) : Prop :=
  ∀ (B : UnitSheet N) (j : ℤ),
    σ ((f.val B).series.coeff j) = (g.val (cyclo N σ * B : UnitSheet N)).series.coeff j

def Descent (N : ℕ) [NeZero N] : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (f : positive N), ∃ g : positive N, Conjugate σ f g

theorem moved (B X D : UnitSheet N) (Y Z : MatMod N) (h : Z * D.val = D.val * Y) :
    transport (D * B) (D * X) Z = transport B X Y := by
  change (↑((D*B)⁻¹) : MatMod N) * Z * ↑(D*X) = (↑B⁻¹ : MatMod N) * Y * ↑X
  rw [mul_inv_rev,Units.val_mul,Units.val_mul,mul_assoc _ Z,← mul_assoc Z,h,
    mul_assoc (↑D : MatMod N),mul_assoc (↑B⁻¹ : MatMod N),Units.inv_mul_cancel_left,mul_assoc]

theorem det_iff (B X D : UnitSheet N) :
    (D*B).val.det = (D*X).val.det ↔ B.val.det = X.val.det := by
  constructor
  · intro h
    have e := congrArg ((↑D⁻¹ : MatMod N).det * ·) h
    simpa only [← det_mul,Units.val_mul,Units.inv_mul_cancel_left] using e
  simp only [Units.val_mul,det_mul]
  exact fun e => by rw [e]

variable {σ : ℂ ≃+* ℂ} {f g : positive N}

theorem Conjugate.restrict (h : Conjugate σ f g) (B X : UnitSheet N) (j : ℤ) :
    σ ((restrictDet X B f.val).series.coeff j) =
      (restrictDet (cyclo N σ * X) (cyclo N σ * B) g.val).series.coeff j := by
  simp only [restrictDet,det_iff]
  by_cases hb : B.val.det = X.val.det
  · simp only [hb,ite_true,h B j]
  simp [hb]

theorem Conjugate.lift (h : Conjugate σ f g) (A Y Z : MatMod N)
    (he : Z * (cyclo N σ).val = (cyclo N σ).val * Y) (X : UnitSheet N) (j : ℤ) :
    σ ((lifted X f.val (singleWeight A) Y).series.coeff j) =
      (lifted (cyclo N σ * X) g.val (singleWeight A) Z).series.coeff j := by
  simp only [lifted,map_sum,HahnSeries.coeff_sum,QSeriesFunction.series_smul,
    HahnSeries.coeff_smul,smul_eq_mul,map_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft (cyclo N σ)) _ _ fun B => ?_
  rw [show (Equiv.mulLeft (cyclo N σ)) B = cyclo N σ * B from rfl,moved B X (cyclo N σ) Y Z he,h.restrict]
  simp [singleWeight,apply_ite σ]

theorem Conjugate.map_block (h : Conjugate σ f g) (A : MatMod N)
    (X : UnitSheet N) (k a b : ℕ) :
    σ (block (lifted X f.val (singleWeight A)) k a b) =
    block (lifted (cyclo N σ * X) g.val (singleWeight A)) k a b := by
  let c := (cyclotomic σ).reduce N
  simp only [block,map_mul,map_div₀,map_natCast,map_sum,map_stdAddChar]
  refine congrArg (_ * ·) <| Fintype.sum_bijective (c • ·)
    ((isUnit_cyclotomic σ).map _).smul_bijective _ _ fun t => ?_
  have hm : (!![(k:ZMod N),c • t;0,(a:ZMod N)] : MatMod N) * (cyclo N σ).val =
      (cyclo N σ).val * !![(k:ZMod N),t;0,(a:ZMod N)] := by
    change (!![(k:ZMod N),c • t;0,(a:ZMod N)] : MatMod N) * !![c,0;0,1] = !![c,0;0,1] * !![(k:ZMod N),t;0,(a:ZMod N)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul,mul_comm]
  rw [h.lift A _ _ hm X]
  simp [c,mul_assoc,mul_comm,mul_left_comm]

theorem Conjugate.map_test (h : Conjugate σ f g) (X : UnitSheet N) {m : ℕ}
    (hm : 0 < m) (i : Key N) :
    σ (test X f m i) = test (cyclo N σ * X) g m i := by
  obtain ⟨⟨n,hn⟩,A⟩ := i
  have e (Y : UnitSheet N) (p : positive N) :
      test Y p m (⟨n,hn⟩,A) =
        ∑ k ∈ n.divisors ∩ m.divisors,
          block (lifted Y p.val (singleWeight A)) k (n/k) (m/k) :=
    kernel_coeff (lifted_positive Y p.prop (singleWeight A)).1 hn hm
  rw [e,e,map_sum]
  exact sum_congr rfl fun _ _ => h.map_block ..

theorem tests_stable (d : Descent N) : stable (allTests N) := by
  intro σ s a ha
  rintro _ ⟨X,f,m,hm,rfl⟩
  obtain ⟨g,hg⟩ := d σ.symm f
  apply σ.symm.injective
  have e := ha _ (show test (cyclo N σ.symm * X) g m ∈ allTests N from
    ⟨_,_,_,hm,rfl⟩)
  simpa only [row,map_sum,map_mul,RingEquiv.symm_apply_apply,hg.map_test X hm,map_zero] using e

theorem kernel_form (d : Descent N) {z : Table N} (hz : certifies (allTests N) z)
    (w : Weight N) : realizes z (both w) :=
  realizes_of_certifies (tests_stable d) hz _ (allTests_realize w)

end
end HqqPT.Theta

end
