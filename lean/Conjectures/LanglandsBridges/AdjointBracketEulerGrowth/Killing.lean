import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Cartan

/-! The root strings in the verified EIC model rule out abelian ideals.
    The square of a root operator extracts the opposite coordinate. -/
noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG

variable {K : Type} [Field K]

set_option maxHeartbeats 1000000 in
theorem charge_separates (v : I → K) (h : ∀ i, charge (e i) v = 0) : v = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  norm_num [charge, ip, EIC.D, e, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  funext i
  change v i = 0
  fin_cases i <;> simp only [Fin.reduceFinMk]
  · linear_combination 30 * h0 + 15 * h1 + 20 * h2 + 10 * h3 + 24 * h4 + 18 * h5 + 12 * h6 + 6 * h7
  · linear_combination 15 * h0 + 8 * h1 + 10 * h2 + 5 * h3 + 12 * h4 + 9 * h5 + 6 * h6 + 3 * h7
  · linear_combination 20 * h0 + 10 * h1 + 14 * h2 + 7 * h3 + 16 * h4 + 12 * h5 + 8 * h6 + 4 * h7
  · linear_combination 10 * h0 + 5 * h1 + 7 * h2 + 4 * h3 + 8 * h4 + 6 * h5 + 4 * h6 + 2 * h7
  · linear_combination 24 * h0 + 12 * h1 + 16 * h2 + 8 * h3 + 20 * h4 + 15 * h5 + 10 * h6 + 5 * h7
  · linear_combination 18 * h0 + 9 * h1 + 12 * h2 + 6 * h3 + 15 * h4 + 12 * h5 + 8 * h6 + 4 * h7
  · linear_combination 12 * h0 + 6 * h1 + 8 * h2 + 4 * h3 + 10 * h4 + 8 * h5 + 6 * h6 + 3 * h7
  · linear_combination 6 * h0 + 3 * h1 + 4 * h2 + 2 * h3 + 5 * h4 + 4 * h5 + 3 * h6 + 2 * h7

variable [CharZero K] {f : V8 K →ₗ[K] Space K}

omit [CharZero K] in
private theorem root_twice {a : EIC.L} (ha : Rt a) (v : Space K) :
    EIC.ad (rv K a) (EIC.ad (rv K a) v) = (2 * coord v (-a)) • rv K a := by
  rw [ad_rv K ha, ← mul_apply_eq_comp, rootOp_sq K ha, mul_smul]
  rfl

private theorem no_root (hf : Model K f) (J : LieIdeal K (V8 K)) (hJ : IsLieAbelian J)
    {a : EIC.L} (ha : Rt a) (x : V8 K) (hx : f x = rv K a) : x ∉ J := by
  intro hm
  obtain ⟨y,hy⟩ := (model_bijective hf).2 (rv K (-a))
  have he : ⁅x,⁅x,y⁆⁆ = 0 :=
    congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨x,hm⟩ : J)
      (⟨⁅x,y⁆,by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hm)⟩ : J))
  have he' := congrArg f he
  rw [hf.2.2.2,hf.2.2.2,hx,hy,root_twice ha,coord_rv K _ (rt_neg ha),
    ite_eq_left rfl,mul_one,map_zero] at he'
  have hz := (smul_eq_zero.mp he').resolve_left two_ne_zero
  have hh := coord_rv K a ha
  rw [hz,coord_zero,ite_eq_left rfl] at hh
  exact zero_ne_one hh

private theorem no_root_multiple (hf : Model K f) (J : LieIdeal K (V8 K))
    (hJ : IsLieAbelian J) {a : EIC.L} (ha : Rt a) {c : K} {v : V8 K}
    (hv : v ∈ J) (he : f v = c • rv K a) : c = 0 := by
  by_contra h
  exact no_root hf J hJ ha (c⁻¹ • v)
    (by rw [map_smul,he,inv_smul_smul₀ h]) (J.smul_mem _ hv)

theorem isKilling (K : Type) [Field K] [CharZero K] : LieAlgebra.IsKilling K (V8 K) := by
  obtain ⟨f,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  apply (LieAlgebra.hasTrivialRadical_iff_isKilling K (V8 K)).mp
  apply (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals K (V8 K)).mpr
  intro J hJ
  apply bot_unique
  intro v hv
  have hc : (f v).2 = 0 := by
    funext a
    obtain ⟨x,hx⟩ := (model_bijective hf).2 (rv K (-a.val))
    have hm : ⁅x,⁅x,v⁆⁆ ∈ J := J.lie_mem (J.lie_mem hv)
    have he := no_root_multiple hf J hJ (rt_neg a.property) (c := 2 * coord (f v) (- -a.val))
      hm (by rw [hf.2.2.2,hf.2.2.2,hx,root_twice (rt_neg a.property)])
    rw [neg_neg,coord_rt _ a.property] at he
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  have ht : f v = cart (f v).1 := Prod.ext rfl hc
  have h0 : (f v).1 = 0 := by
    apply charge_separates
    intro i
    obtain ⟨x,hx⟩ := (model_bijective hf).2 (rv K (e i))
    exact no_root_multiple hf J hJ (rt_e i) (v := ⁅v,x⁆) (by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hv))
      (by rw [hf.2.2.2,hx,ht,ad_cart,torOp_rv]; rfl)
  change v = 0
  apply (model_bijective hf).1
  rw [map_zero]
  exact Prod.ext h0 hc

end ABEG
