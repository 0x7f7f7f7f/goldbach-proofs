import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.CoeffLattice
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.FourGeometry

/-! Multiplication on real coefficient space for the two real places and one
complex pair. Coefficient coordinates give the lattice covolume one. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Qrt2.Semi
open Supply
abbrev Places := Fin 4
abbrev Target := ℝ × ℝ × ℂ
abbrev vals := Fejer.entries

def α₀ := Fejer.root_exists.choose
lemma αroot : Fejer.Root α₀ := Fejer.root_exists.choose_spec
lemma αpos : 0 < α₀ := zero_lt_one.trans αroot.lo
lemma αneg : (-α₀)^4 = 2 := by rw [show (-α₀)^4 = α₀^4 by ring,αroot.cubic]

def evaluation : Space →ₗ[ℝ] Target where
  toFun x := (x 0 + x 1*α₀ + x 2*α₀^2 + x 3*α₀^3,
    x 0 + x 1*(-α₀) + x 2*(-α₀)^2 + x 3*(-α₀)^3,
    ⟨x 0 - x 2*α₀^2,x 1*α₀ - x 3*α₀^3⟩)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp <;> ring
  map_smul' a x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp <;> ring

lemma evaluation_inj : Function.Injective evaluation := by
  apply (injective_iff_map_eq_zero evaluation).mpr
  intro x hx
  have h₁ := congrArg Prod.fst hx
  have h₂ := congrArg (fun y : Target => y.2.1) hx
  have h₃ := congrArg (fun y : Target => y.2.2.re) hx
  have h₄ := congrArg (fun y : Target => y.2.2.im) hx
  simp [evaluation] at h₁ h₂ h₃ h₄
  have ht := αpos
  funext j
  fin_cases j
  · change x 0 = 0
    linarith
  · change x 1 = 0
    apply (mul_eq_zero.mp (show x 1 * α₀ = 0 by linarith)).resolve_right ht.ne'
  · change x 2 = 0
    exact (mul_eq_zero.mp (show x 2 * α₀^2 = 0 by linarith)).resolve_right (by positivity)
  · change x 3 = 0
    exact (mul_eq_zero.mp (show x 3 * α₀^3 = 0 by linarith)).resolve_right (by positivity)

lemma evaluation_bij : Function.Bijective evaluation := by
  have he : Module.finrank ℝ Space = Module.finrank ℝ Target := by
    simp [Space,Target,Module.finrank_prod,Complex.finrank_real_complex]
  exact ⟨evaluation_inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp evaluation_inj⟩

def ev : Space ≃L[ℝ] Target :=
  (LinearEquiv.ofBijective evaluation evaluation_bij).toContinuousLinearEquiv

lemma ev_coeff (x : Triple) : ev (coeff x) =
    (Qrt2.ev α₀ x,Qrt2.ev (-α₀) x,imPlace α₀ x) := rfl

lemma ev_prod (x y : Triple) : ev (coeff (prod x y)) = ev (coeff x) * ev (coeff y) := by
  rw [ev_coeff,ev_coeff,ev_coeff,ev_mul αroot.cubic,ev_mul αneg,im_mul αroot.cubic]
  rfl

def place (v : Target) : Places → ℂ := ![(v.1:ℂ),(v.2.1:ℂ),v.2.2,v.2.2]

lemma place_norm (v : Target) (i : Places) : ‖place v i‖ ≤ ‖v‖ := by
  fin_cases i <;> simp [place,Prod.norm_def]

lemma norm_bound {v : Target} {r : ℝ} (h : ∀ i : Places, ‖place v i‖ ≤ r) : ‖v‖ ≤ r := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨by simpa [place] using h 0,by simpa [place] using h 1,by simpa [place] using h 2⟩

lemma place_mul (v w : Target) (i : Places) : place (v*w) i = place v i * place w i := by
  fin_cases i <;> simp [place]
lemma place_sub (v w : Target) (i : Places) : place (v-w) i = place v i - place w i := by
  fin_cases i <;> simp [place]
lemma place_smul (a : ℝ) (v : Target) (i : Places) : place (a • v) i = a • place v i := by
  fin_cases i <;> simp [place,Complex.real_smul]
@[simp] lemma place_one (i : Places) : place 1 i = 1 := by fin_cases i <;> simp [place]

def size (x : Space) : ℝ := ∏ i, ‖place (ev x) i‖

lemma mass_eq (x : Triple) : mass x = size (coeff x) := by
  have h := congrArg (fun r : ℝ => |r|) (places_prod αroot.cubic x)
  rw [Fin.prod_univ_three] at h
  change |Qrt2.ev α₀ x * Qrt2.ev (-α₀) x * Complex.normSq (imPlace α₀ x)| = _ at h
  rw [abs_mul,abs_mul,abs_of_nonneg (Complex.normSq_nonneg _),← Complex.sq_norm] at h
  unfold size mass nval
  rw [Nat.cast_natAbs,Int.cast_abs,← h,ev_coeff,Fin.prod_univ_four]
  simp [place,sq,mul_assoc]

lemma size_cont : Continuous size := by
  unfold size
  rw [show (fun x => ∏ i, ‖place (ev x) i‖) = fun x => ‖(ev x).1‖ * ‖(ev x).2.1‖ *
    ‖(ev x).2.2‖ * ‖(ev x).2.2‖ by funext x; simp [Fin.prod_univ_four,place]]
  fun_prop

lemma size_smul (a : ℝ) (x : Space) : size (a • x) = a^4 * size x := by
  simp only [size,map_smul,place_smul,norm_smul,Real.norm_eq_abs,
    prod_mul_distrib,prod_const,card_univ,Places,Fintype.card_fin]
  rw [show |a|^4 = a^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]]

lemma evLipschitz : ∃ C : ℝ, 1 ≤ C ∧ (∀ x, ‖ev x‖ ≤ C * ‖x‖) ∧
    (∀ y, ‖ev.symm y‖ ≤ C*‖y‖) := by
  let C := max 1 (max ‖ev.toContinuousLinearMap‖ ‖ev.symm.toContinuousLinearMap‖)
  refine ⟨C,le_max_left _ _,fun x => (ev.toContinuousLinearMap.le_opNorm x).trans ?_,
    fun y => (ev.symm.toContinuousLinearMap.le_opNorm y).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

end Qrt2.Semi
end
