import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWPowers
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWCompact

/-! Valuation cocharacters from the algebraicity of the kernel.

The weight argument is informed by ZanyDReam's
`Conjectures.LanglandsBridges.OuterWeilParameterContinuousExtension`
(commit 33448dbf807819a2e7d9c698c12055470849165c). Clearing denominators follows
van-zxc's `WE.weights_zero` in
`Conjectures.LanglandsBridges.E7WeilExtensionAlgebraicCoefficients`
(commit 0e6b1662c8da103d6a352bf4f45089dd45c87493).
The transfer of polynomial identities uses generalized eigenspaces of the shift. -/

noncomputable section
namespace PW
open Shift

variable {G C k : Type} [Group G] [Group C] [NontriviallyNormedField k]
    {n : ℕ}

private theorem power_co (pr : G →* C) (x : G)
    (A : G →* Matrix (Fin n) (Fin n) k) (v : k → ℚ)
    (P : Matrix (Fin n) (Fin n) k) (hP : IsUnit P)
    (hv : ∀ u w : k, u ≠ 0 → w ≠ 0 → v (u*w) = v u + v w)
    (halg : ∀ X : Matrix (Fin n) (Fin n) k,
      (∀ f, van A (pr.ker : Set G) f → ev f X = 0) → ∃ g ∈ pr.ker, A g = X)
    (ht : ∀ i j, (j < i ∨ conj A P hP x i i ≠ conj A P hP x j j) →
      conj A P hP x i j = 0)
    (hne : ∀ i, conj A P hP x i i ≠ 0)
    (d : ℕ) (w : Fin n → ℤ) (hw : ∀ i, (w i : ℚ) = v (conj A P hP x i i) * d) :
    co A pr.ker P (fun i => w i * (orderOf (pr x) : ℤ)) := by
  let B := conj A P hP
  let e := orderOf (pr x)
  have hu := P.isUnit_iff_isUnit_det.mp hP
  have unp (g : G) : P * B g * P⁻¹ = A g := by
    change P * (P⁻¹ * A g * P) * P⁻¹ = A g
    rw [← mul_assoc, P.mul_nonsing_inv_cancel_left _ hu, P.mul_nonsing_inv_cancel_right _ hu]
  have hker (m : ℕ) : (x^m)^e ∈ pr.ker := by
    rw [MonoidHom.mem_ker, map_pow, map_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    rw [pow_orderOf_eq_one, one_pow]
  refine ⟨hP, ?_⟩
  intro a
  let D := Matrix.diagonal (fun j => (a ^ w j : kˣ).val)
  have hpow : Weighted v d a (fun m : ℕ => B x ^ m) D :=
    Weighted.powers _ ht hne w hw
  have hmat : Weighted v d a (fun m : ℕ => P * (B x ^ m)^e * P⁻¹) (P * D^e * P⁻¹) :=
    Weighted.mul hv (Weighted.mul hv (Weighted.const hv P) (Weighted.pow hv hpow e))
      (Weighted.const hv P⁻¹)
  have hvan : ∀ f, van A (pr.ker : Set G) f → ev f (P * D^e * P⁻¹) = 0 := by
    intro f hf
    apply (Weighted.eval hv hmat f).zero_of_eq_zero
    funext m
    change ev f (P * (B x ^ m)^e * P⁻¹) = 0
    rw [← map_pow, ← map_pow, unp]
    exact hf _ (hker m)
  obtain ⟨g,hg,hg'⟩ := halg _ hvan
  refine ⟨g,hg,?_⟩
  rw [hg', P.nonsing_inv_mul_cancel_right _ hu]
  unfold D
  rw [Matrix.diagonal_pow]
  congr 2
  funext j
  rw [Pi.pow_apply, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

theorem valuation_co [Finite C] (pr : G →* C) (x : G)
    (A : G →* Matrix (Fin n) (Fin n) k) (v : k → ℚ)
    (P : Matrix (Fin n) (Fin n) k) (hP : IsUnit P)
    (hv : ∀ u w : k, u ≠ 0 → w ≠ 0 → v (u*w) = v u + v w ∧ (v u = v w ↔ ‖u‖ = ‖w‖))
    (halg : ∀ X : Matrix (Fin n) (Fin n) k,
      (∀ f, van A (pr.ker : Set G) f → ev f X = 0) → ∃ g ∈ pr.ker, A g = X)
    (ht : ∀ i j, (j < i ∨ conj A P hP x i i ≠ conj A P hP x j j) →
      conj A P hP x i j = 0) :
    ∃ W : Fin n → ℤ, co A pr.ker P W ∧
      (∀ i j, W i = W j ↔ ‖conj A P hP x i i‖ = ‖conj A P hP x j j‖) ∧
      ∀ i, W i = 0 ↔ ‖conj A P hP x i i‖ = 1 := by
  let T := conj A P hP x
  have ht' : T.IsUpperTriangular := fun i j h => ht i j (.inl h)
  have hunit : IsUnit T := (Group.isUnit x).map (conj A P hP)
  have hn : ∀ i, T i i ≠ 0 :=
    ht'.det_ne_zero_iff.mp ((T.isUnit_iff_isUnit_det.mp hunit).ne_zero)
  let r := fun i => v (T i i)
  let d : ℕ := ∏ i, (r i).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (r i).den_ne_zero
  have integral (i : Fin n) : ∃ z : ℤ, (z : ℚ) = r i * d := by
    have hi : (r i).den ∣ d := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
    obtain ⟨q,hq⟩ := hi
    refine ⟨(r i).num * q, ?_⟩
    rw [hq, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]
  choose w hw using integral
  have hco := power_co pr x A v P hP (fun u t hu ht => (hv u t hu ht).1) halg ht hn d w hw
  have h1 : v 1 = 0 := by
    have hh := (hv 1 1 one_ne_zero one_ne_zero).1
    rw [one_mul] at hh
    exact add_eq_left.mp hh.symm
  let e : ℤ := orderOf (pr x)
  have he : e ≠ 0 := Int.natCast_ne_zero.mpr (orderOf_pos _).ne'
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have cancel (i j : ℤ) : i * e = j * e ↔ (i : ℚ) = j := by
    constructor
    · intro h
      rw [mul_right_cancel₀ he h]
    · intro h
      rw [Int.cast_injective (α := ℚ) h]
  refine ⟨fun i => w i * e, hco, ?_, ?_⟩
  · intro i j
    rw [cancel,hw,hw]
    exact (show r i * d = r j * d ↔ r i = r j from
      ⟨mul_right_cancel₀ hdq, fun h => by rw [h]⟩).trans (hv _ _ (hn i) (hn j)).2
  · intro i
    change w i * e = 0 ↔ ‖T i i‖ = 1
    have hn1 := (hv (T i i) 1 (hn i) one_ne_zero).2
    rw [h1,norm_one] at hn1
    rw [← zero_mul e, cancel, Int.cast_zero, hw, mul_eq_zero, or_iff_left hdq]
    exact hn1

end PW
