import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWBracket
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWTrace
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormSlTwo
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormMax

/-! The trace of a normalized coroot on the common kernel controls the sign
of its root on the characteristic element. -/

noncomputable section
namespace PW
open Module

variable {k V H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {U : Submodule k (End k V)}

private theorem scaled_coroot_trace (x y T : End k V) (C : Submodule k V) (b : k)
    (hb0 : b ≠ 0) (hn : IsNilpotent x) (he : x*y-y*x = T)
    (htr : LinearMap.trace k V (x*y) = 1)
    (hb : T*x-x*T = b • x) (hc : ∃ c : k, T*y-y*T = c • y)
    (hC : ∀ v ∈ C, x v = 0) (hs : ∀ v ∈ C, T v ∈ C) :
    ∃ m : ℕ, (2/b) * LinearMap.trace k C (T.restrict hs) = (m:k) ∧
      ((∃ v ∈ C, v ≠ 0 ∧ v ∈ LinearMap.range x) → 0 < m) := by
  obtain ⟨c,hc⟩ := hc
  have hcb : c = -b := by
    have hh := trace_bracket x T y
    rw [← neg_sub, hb, hc, neg_mul, map_neg, smul_mul_assoc, mul_smul_comm,
      map_smul, map_smul, htr, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hh
    exact hh.symm
  let a := 2/b
  have hab : a * b = 2 := div_mul_cancel₀ 2 hb0
  have hxy : x * (a • y) - (a • y) * x = a • T := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, he]
  have htx : (a • T)*x-x*(a • T) = (2:k) • x := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hb, smul_smul, hab]
  have hty : (a • T)*y-y*(a • T) = -((2:k) • y) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hc, hcb, smul_smul, mul_neg, hab, neg_smul]
  have hty' : (a • T)*(a • y)-(a • y)*(a • T) = -((2:k) • (a • y)) := by
    calc
      _ = a • ((a • T)*y-y*(a • T)) := by
        simp only [smul_sub, smul_mul_assoc, mul_smul_comm]
      _ = _ := by rw [hty, smul_neg, smul_comm a]
  have hs' : ∀ v ∈ C, (a • T) v ∈ C := fun v hv => C.smul_mem a (hs v hv)
  obtain ⟨m,hm,hpos⟩ := sl2_trace x (a • y) (a • T) C hn hxy htx hty' hC hs'
  have hr : (a • T).restrict hs' = a • T.restrict hs :=
    LinearMap.ext fun _ => Subtype.ext rfl
  rw [hr, map_smul, smul_eq_mul] at hm
  exact ⟨m,hm,hpos⟩

theorem root_sign (π : Representation k H V) (X D x y : End k V)
    (f : k →ₗ[ℚ] ℚ) (hf : f 1 = 1) (hu : LieClosed U) (hn : NilSpace U)
    (hx : x ∈ U) (hx0 : x ≠ 0) (ht : x*y-y*x ∈ nrm (UPEC.tangSpace π) U)
    (htr : LinearMap.trace k V (x*y) = 1)
    (hc : Commute X (x*y-y*x)) (hne : LinearMap.trace k V ((x*y-y*x)*X) ≠ 0)
    (hb : ∃ b : k, (x*y-y*x)*x-x*(x*y-y*x) = b • x)
    (hb' : ∃ c : k, (x*y-y*x)*y-y*(x*y-y*x) = c • y)
    (hd : ∃ d : k, D*x-x*D = d • x)
    (hD : ∀ z (hz : z ∈ nrm (UPEC.tangSpace π) U),
      LinearMap.trace k V (D*z) = LinearMap.trace k (commonKer U) (z.restrict (nrm_ker hz))) :
    ∃ d : k, D*x-x*D = d • x ∧ (0 < f d ∨ d = 0) ∧
      ((∀ z ∈ U, Commute x z) → 0 < f d) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨d,hd⟩ := hd
  have hfb := bracket_positive π x y _ X b ht.1 rfl htr hb hc hne f hf
  have hb0 : b ≠ 0 := by
    intro e
    rw [e,map_zero] at hfb
    exact lt_irrefl _ hfb
  have hdtr : LinearMap.trace k V (D*(x*y-y*x)) = d := by
    rw [← trace_bracket, hd, smul_mul_assoc, map_smul, htr, smul_eq_mul, mul_one]
  obtain ⟨m,hm,hpos⟩ := scaled_coroot_trace x y _ (commonKer U) b hb0 (hn x hx) rfl htr hb hb'
    (fun _ hv => (mem_commonKer.mp hv) x hx) (nrm_ker ht)
  rw [← hD _ ht, hdtr] at hm
  have hdval : d = ((m:ℚ)/2) • b := by
    rw [Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    calc
      d = (b/2) * (2/b*d) := by field_simp
      _ = _ := by rw [hm]; ring
  have hdpos (hm' : 0 < m) : 0 < f d := by
    rw [hdval, map_smul, smul_eq_mul]
    exact mul_pos (by positivity) hfb
  refine ⟨d,hd,?_,?_⟩
  · rcases Nat.eq_zero_or_pos m with he | he
    · right
      simpa [he] using hdval
    · exact .inl (hdpos he)
  · intro hcomm
    obtain ⟨v,hv,hv0,hr⟩ := center_fixed hu hn x hx0 (fun z hz => (hcomm z hz).symm)
    exact hdpos (hpos ⟨v, mem_commonKer.mpr hv, hv0, hr⟩)

end PW
