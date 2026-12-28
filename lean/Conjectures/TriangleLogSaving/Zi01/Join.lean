import Conjectures.TriangleLogSaving.Zi01.Reg

noncomputable section
open MeasureTheory Complex
namespace ZI

def form (a b c : ℂ) (t : ℝ) : ℝ := Real.log ‖a+b*e t+c*e (-t)‖

private theorem rep (a b c r s : ℂ) (d : ℝ) (hd : 0 < d)
    (he : ∀ t : ℝ, ‖a+b*e t+c*e (-t)‖ = d * ‖1-r*e t‖ * ‖1-s*e t‖) :
    form a b c =ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)] (fun t => Real.log d + L r t + L s t) := by
  filter_upwards [neL r, neL s] with t hr hs
  unfold form L
  rw [he, Real.log_mul (mul_ne_zero hd.ne' (norm_ne_zero_iff.mpr hr))
    (norm_ne_zero_iff.mpr hs), Real.log_mul hd.ne' (norm_ne_zero_iff.mpr hr)]

theorem formula
    (hc : ∀ (x : ℝ) (m : ℕ), 1 ≤ m → cf (fun _ => x) m = 0)
    (hf : ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ (m : ℕ), 1 ≤ m → cf (L z) m = -(z^m) / (2 * (m:ℂ)))
    (a b c r s : ℂ) (d : ℝ) (m : ℕ) (hm : 1 ≤ m) (hr : ‖r‖ ≤ 1)
    (hs : ‖s‖ ≤ 1) (hd : 0 < d)
    (he : ∀ t : ℝ, ‖a+b*e t+c*e (-t)‖ = d * ‖1-r*e t‖ * ‖1-s*e t‖) :
    IntegrableOn (form a b c) (Set.Icc (0:ℝ) 1) ∧
    (m:ℝ) * ‖cf (form a b c) m‖ = ‖r^m+s^m‖ / 2 := by
  have h0 : IntegrableOn (fun _ : ℝ => Real.log d) (Set.Icc (0:ℝ) 1) :=
    integrableOn_const (by simp)
  have hw := rep a b c r s d hd he
  refine ⟨((h0.add (intL r)).add (intL s)).congr hw.symm, ?_⟩
  have eq : cf (form a b c) m = cf (fun _ => Real.log d) m + cf (L r) m + cf (L s) m := by
    unfold cf
    erw [← integral_add (wave _ h0 m) (wave _ (intL r) m),
      ← integral_add ((wave _ h0 m).add (wave _ (intL r) m)) (wave _ (intL s) m)]
    apply integral_congr_ae
    filter_upwards [hw] with t ht
    rw [ht]
    simp only [Complex.ofReal_add, add_mul, Pi.add_apply]
  have mp : 0 < (m:ℝ) := by exact_mod_cast Nat.lt_of_succ_le hm
  rw [eq, hc _ m hm, zero_add, hf r hr m hm, hf s hs m hm, ← add_div,
    ← neg_add, norm_div, norm_neg, norm_mul]
  simp only [norm_ofNat, Complex.norm_natCast]
  field_simp

theorem special (t : ℝ) :
    ‖(-2:ℂ)+1*e t+1*e (-t)‖ = 1 * ‖1-(1:ℂ)*e t‖ * ‖1-(1:ℂ)*e t‖ := by
  have h : e t * e (-t) = 1 := by rw [← e_add]; simp
  have q : e t * ((-2:ℂ)+1*e t+1*e (-t)) = (1-(1:ℂ)*e t) * (1-(1:ℂ)*e t) := by
    linear_combination h
  have r := congrArg (fun z : ℂ => ‖z‖) q
  simpa only [norm_mul, e_norm, one_mul] using r
end ZI
