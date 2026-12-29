import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Feature

noncomputable section
open scoped Classical
open Matrix
namespace MCV

private theorem power_detector (d : ℕ) :
    ∃ φ : (ℚ → ℚ) →ₗ[ℚ] ℚ, ∀ (m : ℕ) (a : ℚ),
      φ (fun t => t ^ m * a) = if d = m then a else 0 := by
  let evp : Polynomial ℚ →ₗ[ℚ] (ℚ → ℚ) :=
    { toFun := fun p t => p.eval t
      map_add' := fun _ _ => funext fun _ => Polynomial.eval_add
      map_smul' := fun r p => funext fun t => Polynomial.eval_smul r p t }
  have hi : Function.Injective evp := fun _ _ h => Polynomial.funext (congrFun h)
  obtain ⟨ψ, hψ⟩ := evp.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(Polynomial.lcoeff ℚ d).comp ψ, fun m a => ?_⟩
  have he : evp (Polynomial.monomial m a) = fun t => t ^ m * a :=
    funext fun t => Polynomial.eval_monomial.trans (mul_comm a (t ^ m))
  have hinv (p : Polynomial ℚ) : ψ (evp p) = p := LinearMap.congr_fun hψ p
  rw [← he, LinearMap.comp_apply, hinv]
  change (Polynomial.monomial m a).coeff d = _
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, eq_comm]

private theorem push_scale (c : Cub ℚ) (A : Mat ℚ) (t : ℚ) (w : Word 3) :
    push (t • A) c w = t ^ 3 * push A c w := by
  simp only [push, liftMat, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ac_rfl

private theorem tower_scale (c : Cub ℚ) (A : Mat ℚ) (t : ℚ) (n : ℕ) (x : Slots n) :
    tower n (push (t • A) c) x = t ^ (3 * n) * tower n (push A c) x := by
  simp only [tower, push_scale, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_mul]

private theorem in_closure_tower {c : Cub ℚ} {f : Func}
    (hf : f ∈ Submonoid.closure (Set.range (fun z => fun A : Mat ℚ => push A c z))) :
    ∃ (m : ℕ) (x : Slots m), ∀ A, f A = tower m (push A c) x := by
  induction hf using Submonoid.closure_induction_left with
  | one =>
    refine ⟨0, Fin.elim0, ?_⟩
    intro A
    simp [tower]
  | mul_left g hg f _ ih =>
    obtain ⟨w, rfl⟩ := hg
    obtain ⟨m, x, hx⟩ := ih
    refine ⟨m+1, Fin.cons w x, ?_⟩
    intro A
    rw [Pi.mul_apply, hx]
    simp only [tower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem tower_component (n : ℕ) (φ : (ℚ → ℚ) →ₗ[ℚ] ℚ)
    (hφ : ∀ (m : ℕ) (a : ℚ), φ (fun t => t ^ m * a) = if 3 * n = m then a else 0)
    {c : Cub ℚ} {f : Func} (hf : f ∈ cubicAlg c) :
    ∃ u : Slots n → ℚ, ∀ A : Mat ℚ, u ⬝ᵥ tower n (push A c) = φ (fun t => f (t • A)) := by
  change f ∈ (cubicAlg c).toSubmodule at hf
  rw [cubicAlg, Algebra.adjoin_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, x, hx⟩ := in_closure_tower hg
    by_cases h : n = m
    · subst m
      refine ⟨Pi.single x 1, fun A => ?_⟩
      simp only [hx, tower_scale, hφ, ite_true, single_dotProduct, one_mul]
    · have hm : 3 * n ≠ 3 * m := by omega
      refine ⟨0, fun A => ?_⟩
      simp only [hx, tower_scale, hφ, ite_eq_right hm, zero_dotProduct]
  | zero =>
    refine ⟨0, fun A => ?_⟩
    rw [zero_dotProduct]
    exact (map_zero φ).symm
  | add g k _ _ hg hk =>
    obtain ⟨u, hu⟩ := hg
    obtain ⟨v, hv⟩ := hk
    refine ⟨u + v, fun A => ?_⟩
    rw [add_dotProduct, hu, hv, ← map_add]
    rfl
  | smul r g _ hg =>
    obtain ⟨u, hu⟩ := hg
    refine ⟨r • u, fun A => ?_⟩
    rw [smul_dotProduct, hu, ← map_smul]
    rfl

theorem det_coeff {c : Cub ℚ} {h : ℕ} (hh : 0 < h) (hd : detF ^ h ∈ cubicAlg c) :
    ∃ (n : ℕ) (u : Slots (n+1) → ℚ), ∀ A : Mat ℚ, u ⬝ᵥ tower (n+1) (push A c) = A.det ^ h := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 3 * (n + 1) = 27 * h := ⟨9 * h - 1, by omega⟩
  obtain ⟨φ, hφ⟩ := power_detector (3 * (n + 1))
  obtain ⟨u, hu⟩ := tower_component (n + 1) φ hφ hd
  refine ⟨n, u, fun A => ?_⟩
  rw [hu]
  simp only [Pi.pow_apply, detF, Matrix.det_smul, I, Fintype.card_fin, mul_pow, ← pow_mul]
  exact (hφ (27 * h) (A.det ^ h)).trans (ite_eq_left hn)

end MCV
