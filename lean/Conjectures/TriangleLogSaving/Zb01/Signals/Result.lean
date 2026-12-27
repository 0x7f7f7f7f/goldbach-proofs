import Conjectures.TriangleLogSaving.Zb01.Basic
import Conjectures.TriangleLogSaving.Zb01.Signals.Differences
import Conjectures.TriangleLogSaving.Za01.Basis.Result
import Conjectures.TriangleLogSaving.Za01.Zeros.Result

noncomputable section
open MeasureTheory Polynomial
open scoped Classical
namespace ZeroWindow
namespace Signals

open ZetaWindow in
private lemma phi_vanish : ZetaWindow.vanish ZetaWindow.phi := by
  apply (vanish_iff (trans_diff phi_cont phi_env) (trans_deriv phi_cont phi_env)).mpr
  exact ⟨fun _ => 1, differentiable_const _, fun s => by simp [ZetaWindow.phi_transform]⟩

/- Taking the real part after multiplication by I^j gives the same argument for both parities. -/
private lemma phi_coord {y : ℝ} {j : ℕ} (hy : hit y) (hj : j < mu y) :
    Integrable (fun x => ZetaWindow.phi x * coord y j x) ∧
    (∫ x : ℝ, ZetaWindow.phi x * coord y j x) = 0 := by
  have hr : (rho y).re = 1/2 := by
    rw [rho, Complex.add_re, Complex.I_mul_re, Complex.ofReal_im]
    norm_num
  have hz : ZetaWindow.zero (rho y) := ⟨by rw [hr]; norm_num, by rw [hr]; norm_num, hy.2⟩
  let F (x : ℝ) := Complex.I^j *
    ((x : ℂ)^j * Complex.exp ((rho y-1/2)*x) * ZetaWindow.phi x)
  have hi : Integrable F :=
    (ZetaWindow.decay_integrable ZetaWindow.phi_cont ZetaWindow.phi_env (rho y) j).const_mul _
  have hv : (∫ x : ℝ, F x) = 0 := by
    unfold F
    rw [integral_const_mul]
    change Complex.I^j * ZetaWindow.J ZetaWindow.phi (rho y) j = 0
    rw [(phi_vanish (rho y) hz).2 j hj, mul_zero]
  have he : (fun x => ZetaWindow.phi x * coord y j x) = fun x => (F x).re := by
    funext x
    have he' : (rho y-1/2) * (x : ℂ) = Complex.I * (y*x : ℝ) := by
      unfold rho
      push_cast
      ring
    dsimp only [coord, phase, F]
    rw [← Complex.re_ofReal_mul, he']
    congr 1
    ring
  rw [he]
  refine ⟨hi.re, ?_⟩
  have hreal : (∫ x : ℝ, (F x).re) = (∫ x : ℝ, F x).re := integral_re hi
  rw [hreal, hv, Complex.zero_re]

theorem phi_test {S : Finset ℝ} {A T : ℝ} (hd : Data S A T) (c : Index S → ℝ) :
    Integrable (fun x => ZetaWindow.phi x * test c x) ∧
    (∫ x : ℝ, ZetaWindow.phi x * test c x) = 0 := by
  have h (i : Index S) := phi_coord ((hd.spec i.1.val).mp i.1.property).1 i.2.isLt
  obtain ⟨hi, he⟩ := weighted_test c (w := ZetaWindow.phi) (ν := volume) (fun i => (h i).1)
  refine ⟨hi, he.trans ?_⟩
  exact Finset.sum_eq_zero fun i _ => by rw [(h i).2, mul_zero]

end Signals

theorem signal_data {S : Finset ℝ} {A T h α b : ℝ} {P : ℂ[X]}
    (hd : Data S A T) (hh : 0 < h) (ha : 0 < α) (hp : covers S h P) (c : Index S → ℝ) :
    Continuous (test c) ∧ sym (test c) ∧ IntegrableOn (tail (test c) α b) (Set.Ici (-b)) ∧
    act h 1 P (fun x => (test c x : ℂ)) = 0 ∧
    Integrable (fun x => ZetaWindow.phi x * test c x) ∧
    (∫ x : ℝ, ZetaWindow.phi x * test c x) = 0 :=
  ⟨Signals.test_cont c, Signals.test_sym c, Signals.test_tail_int c ha b,
    Signals.test_annihilated hh hp c, Signals.phi_test hd c⟩

end ZeroWindow
