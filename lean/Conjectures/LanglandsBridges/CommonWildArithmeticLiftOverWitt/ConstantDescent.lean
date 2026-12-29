import Mathlib
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.CoefficientRings
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.TameTests

section WLSeriesPrimitive

/-! An element of exact Frobenius period on the residue field can
be lifted with that same period, using a primitive root of unity. -/

namespace WL
open IsLocalRing Polynomial

theorem pow_predecessor_lt {q n : ℕ} (hq : 1 < q) (hn : 2 ≤ n) :
    q^(n-1) < q^n-1 := by
  have h : 1 < q^(n-1) := one_lt_pow₀ hq (by omega)
  have hm : q^n = q^(n-1)*q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hq' : q^(n-1)*2 ≤ q^(n-1)*q := Nat.mul_le_mul_left _ hq
  omega

theorem primitive_inj {q n : ℕ} (hq : 1 < q) {L : Type} [CommMonoid L] {z : L}
    (hz : IsPrimitiveRoot z (q^n-1)) : Function.Injective (fun i : Fin n => z^(q^i.val)) := by
  by_cases hn : 2 ≤ n
  · have hl (i : Fin n) : q^i.val < q^n-1 :=
      lt_of_le_of_lt (pow_le_pow_right₀ hq.le (by omega)) (pow_predecessor_lt hq hn)
    exact fun i j h => Fin.ext ((pow_right_strictMono₀ hq).injective (hz.pow_inj (hl i) (hl j) h))
  · intro i j _
    exact Fin.ext (by omega)

theorem primitive_lift (W C : Type) [CommRing W] [Field C] [Algebra W C] [IsLocalRing (O W C)]
    [IsAlgClosed C] [CharZero C] (M : ℕ) (hm : 0 < M) (hu : (M : Res W C) ≠ 0) :
    ∃ z : O W C, IsPrimitiveRoot z M ∧ IsPrimitiveRoot (residue (O W C) z) M := by
  have : NeZero (M : C) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have : NeZero (M : Res W C) := ⟨hu⟩
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C M
  let z : O W C := ⟨x,(hx.isIntegral hm).tower_top⟩
  have hz : IsPrimitiveRoot z M :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (O W C) C) hx Subtype.coe_injective
  refine ⟨z,hz,isRoot_cyclotomic_iff.mp ?_⟩
  have hr := (hz.isRoot_cyclotomic hm).map (residue (O W C))
  rwa [map_cyclotomic] at hr

namespace Constants

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem Φ_pow (i : ℕ) (x : O W C) : ((c.Φ^i) x : C) = (c.φ^i) (x : C) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,AlgEquiv.one_apply,AlgEquiv.one_apply]
  | succ i ih => rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,c.coe_Φ,ih]

theorem frob_pow (i : ℕ) (x : O W C) :
    residue (O W C) ((c.Φ^i) x) = residue (O W C) x ^ (Nat.card k₀ ^ i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,pow_one,AlgEquiv.one_apply]
  | succ i ih => rw [pow_succ',AlgEquiv.mul_apply,c.frob,ih,pow_succ,pow_mul]

theorem periodic_root [Finite k₀] [IsAlgClosed C] [CharZero C] {n : ℕ} (hn : 0 < n) :
    ∃ z : O W C, IsPrimitiveRoot z (Nat.card k₀ ^ n - 1) ∧
      IsPrimitiveRoot (residue (O W C) z) (Nat.card k₀ ^ n - 1) ∧ (c.Φ^n) z = z ∧
      Function.Injective (fun i : Fin n => residue (O W C) ((c.Φ^i.val) z)) := by
  let q := Nat.card k₀
  let := Fintype.ofFinite k₀
  have hq : 1 < q := by unfold q; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hp : 1 < q^n := one_lt_pow₀ hq hn.ne'
  have hq0 : (q : Res W C) = 0 := by
    have hk : (q : k₀) = 0 := by unfold q; rw [Nat.card_eq_fintype_card,FiniteField.cast_card_eq_zero]
    rw [← map_natCast (algebraMap k₀ (Res W C)),hk,map_zero]
  have hu : ((q^n-1 : ℕ) : Res W C) ≠ 0 := by
    rw [Nat.cast_sub hp.le,Nat.cast_pow,Nat.cast_one,hq0,zero_pow hn.ne',zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨z,hz,hr⟩ := primitive_lift W C _ (by omega : 0 < q^n-1) hu
  refine ⟨z,hz,hr,?_,?_⟩
  · by_cases hm : 1 < q^n-1
    · have : NeZero (q^n-1) := ⟨by omega⟩
      have he : residue (O W C) ((c.Φ^n) z) = residue (O W C) z := by
        rw [c.frob_pow,show Nat.card k₀ ^ n = q^n-1+1 from (Nat.sub_add_cancel hp.le).symm,
          pow_succ,hr.pow_eq_one,one_mul]
      obtain ⟨i,hi,hei⟩ := hz.eq_pow_of_pow_eq_one (ξ := (c.Φ^n) z)
        (by rw [← map_pow,hz.pow_eq_one,map_one])
      rw [← hei,map_pow] at he
      have hii := hr.pow_inj hi hm (he.trans (pow_one _).symm)
      rw [← hei,hii,pow_one]
    · have h := hz.pow_eq_one
      rw [show q^n-1 = 1 by omega,pow_one] at h
      rw [h,map_one]
  · simp only [c.frob_pow]
    exact primitive_inj hq hr

theorem periodic_lift [Finite k₀] [IsAlgClosed C] [CharZero C] {n : ℕ} (hn : 2 ≤ n) :
    ∃ z : O W C, (c.Φ^n) z = z ∧
      Function.Injective (fun i : Fin n => residue (O W C) ((c.Φ^i.val) z)) := by
  obtain ⟨z,_,_,he,hi⟩ := c.periodic_root (by omega : 0 < n)
  exact ⟨z,he,hi⟩

end Constants
end WL

end WLSeriesPrimitive

section WLSeriesEmbed

/-! Embeddings of finite unramified coefficient rings into the common
constant field, with compatible residue embeddings. -/

namespace WL
open IsLocalRing

theorem dvr_injective {p : ℕ} [hp : Fact p.Prime] {A K D : Type} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [CommRing D] [IsDomain D] [CharZero D]
    {r : A →+* K} (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : A)})
    (f : A →+* D) : Function.Injective f := by
  have hp' : Irreducible (p : A) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
      ((ker_eq_maximalIdeal r hr).symm.trans hk)
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  obtain ⟨i,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hp'
  rw [hu,map_mul,map_pow,map_natCast] at hx
  exact mul_ne_zero (u.isUnit.map f).ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hx

theorem orbit_bound {L : Type} [Field L] {m : ℕ} (x : Fin m → L) (hx : Function.Injective x)
    (v : Fin m → L) (h : ∀ i, (∑ j, v j * (x i) ^ j.val) = x i ^ m)
    (y : L) (hy : (∑ j, v j * y ^ j.val) = y ^ m) : y ∈ Set.range x := by
  by_contra hn
  let f : Fin (m+1) → L := Fin.snoc x y
  let w : Fin (m+1) → L := Fin.snoc v (-1)
  have hf : Function.Injective f := Fin.snoc_injective_iff.mpr ⟨hx,hn⟩
  have hw (i : Fin (m+1)) : (∑ j, w j * f i ^ j.val) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w,Fin.snoc_castSucc,Fin.val_castSucc,Fin.snoc_last,Fin.val_last,neg_one_mul,
      ← sub_eq_add_neg,sub_eq_zero]
    cases i using Fin.lastCases with
    | last => simpa only [f,Fin.snoc_last] using hy
    | cast i => simpa only [f,Fin.snoc_castSucc] using h i
  have he := congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf hw) (Fin.last m)
  simp only [w,Fin.snoc_last,Pi.zero_apply,neg_eq_zero,one_ne_zero] at he

namespace Constants

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem fixed_residue_ext [Finite k₀] {k : Type} [Field k] [Finite k] [Algebra k₀ k]
    (κ : k →ₐ[k₀] Res W C) (x : O W C)
    (hx : (c.φ ^ Module.finrank k₀ k) (x : C) = x) :
    ∃ t : k, κ t = residue (O W C) x := by
  have he : (c.Φ ^ Module.finrank k₀ k) x = x := Subtype.ext ((c.Φ_pow _ x).trans hx)
  have hf := c.frob_pow (Module.finrank k₀ k) x
  rw [he,← Module.natCard_eq_pow_finrank] at hf
  let : Algebra k (Res W C) := κ.toRingHom.toAlgebra
  exact fixed_card_range k _ hf.symm

include c in
theorem residue_embedding {p : ℕ} {B k : Type} [CommRing B] [Algebra W B] [Module.Finite W B]
    [Field k] [Algebra k₀ k] {r : B →+* k}
    (hr₀ : Function.Surjective r₀) (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})
    (hr : Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : B)} ∧
      ∀ w, r (algebraMap W B w) = algebraMap k₀ k (r₀ w))
    (ι : B →ₐ[W] C) :
    ∃ κ : k →ₐ[k₀] Res W C, ∀ b : B, ∃ h : ι b ∈ integralClosure W C,
      residue (O W C) ⟨ι b,h⟩ = κ (r b) := by
  let g := ι.codRestrict (integralClosure W C) fun b => (Algebra.IsIntegral.isIntegral b).map ι
  let s := (residue (O W C)).comp g.toRingHom
  have he (w : W) : s (algebraMap W B w) = algebraMap k₀ (Res W C) (r₀ w) := by
    change residue (O W C) (g _) = _
    rw [g.commutes,c.base]
  have hs : RingHom.ker r ≤ RingHom.ker s := by
    rw [hr.2.1,Ideal.span_le,Set.singleton_subset_iff]
    change s (p : B) = 0
    have hp : r₀ (p : W) = 0 := RingHom.mem_ker.mp (hk₀.symm ▸ Ideal.mem_span_singleton_self _)
    rw [← map_natCast (algebraMap W B),he,hp,map_zero]
  let t := RingHom.liftOfSurjective r hr.1 ⟨s,hs⟩
  have ht (b : B) : t (r b) = s b := RingHom.liftOfSurjective_comp_apply r hr.1 ⟨s,hs⟩ b
  have ht' (a : k₀) : t (algebraMap k₀ k a) = algebraMap k₀ (Res W C) a := by
    obtain ⟨w,rfl⟩ := hr₀ a
    rw [← hr.2.2,ht,he]
  exact ⟨⟨t,ht'⟩,fun b => ⟨(g b).2,(ht b).symm⟩⟩

end Constants
end WL

end WLSeriesEmbed

section WLSeriesPower

/-! Lift a residue power basis through the given reduction. Completeness
upstairs and separatedness downstairs lift surjectivity of the linear
combination map. -/

namespace WL

theorem power_coordinates {k₀ k : Type} [Field k₀] [Field k] [Algebra k₀ k]
    (e : PowerBasis k₀ k) (x : k) :
    ∃ w : Fin (Module.finrank k₀ k) → k₀, (∑ i, w i • e.gen ^ i.val) = x := by
  rw [e.finrank]
  exact ⟨fun i => e.basis.repr x i,by simpa only [e.basis_eq_pow] using e.basis.sum_repr x⟩

theorem power_inj {k₀ k : Type} [Field k₀] [Finite k₀] [Field k] [Finite k] [Algebra k₀ k]
    (e : PowerBasis k₀ k) :
    Function.Injective (fun i : Fin (Module.finrank k₀ k) => e.gen ^ (Nat.card k₀ ^ i.val)) := by
  let := Fintype.ofFinite k₀
  let := Fintype.ofFinite k
  intro i j h
  apply (FiniteField.bijective_frobeniusAlgHom_pow k₀ k).injective
  apply e.algHom_ext
  simp only [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate]
  simpa only [Nat.card_eq_fintype_card] using h

theorem span_lifts {p : ℕ} {W k₀ B k : Type} [CommRing W] [IsNoetherianRing W]
    [IsAdicComplete (Ideal.span {(p : W)}) W] [Field k₀]
    [CommRing B] [Algebra W B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    [Field k] [Algebra k₀ k] {r₀ : W →+* k₀} {r : B →+* k}
    (hr₀ : Function.Surjective r₀)
    (hr : RingHom.ker r = Ideal.span {(p : B)})
    (hc : ∀ w, r (algebraMap W B w) = algebraMap k₀ k (r₀ w))
    {m : ℕ} (u : Fin m → B) (h : ∀ x : k, ∃ w : Fin m → k₀, (∑ i, w i • r (u i)) = x) :
    Function.Surjective (Fintype.linearCombination W u) := by
  let I := Ideal.span {(p : W)}
  have he : I.map (algebraMap W B) = Ideal.span {(p : B)} := by
    rw [show I = _ from rfl,Ideal.map_span,Set.image_singleton,map_natCast]
  have : IsHausdorff I B := (IsHausdorff.map_algebraMap_iff (S := B)).mp
    (by rw [he]; infer_instance)
  have := complete_finite I (Fin m → W)
  apply surjective_of_mkQ_comp_surjective (I := I)
  rw [Ideal.smul_top_eq_map]
  intro y
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨w,hw⟩ := h (r b)
  choose a ha using fun i => hr₀ (w i)
  refine ⟨a,?_⟩
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  change _ ∈ I.map (algebraMap W B)
  rw [he,← hr,RingHom.mem_ker,map_sub,sub_eq_zero,Fintype.linearCombination_apply,map_sum]
  simp only [Algebra.smul_def,map_mul,hc,ha] at hw ⊢
  exact hw

theorem power_lifts {p : ℕ} {W k₀ B k : Type} [CommRing W] [IsNoetherianRing W]
    [IsAdicComplete (Ideal.span {(p : W)}) W] [Field k₀]
    [CommRing B] [Algebra W B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    [Field k] [Algebra k₀ k] {r₀ : W →+* k₀} {r : B →+* k}
    (hr₀ : Function.Surjective r₀)
    (hr : Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : B)} ∧
      ∀ w, r (algebraMap W B w) = algebraMap k₀ k (r₀ w))
    (e : PowerBasis k₀ k) {b : B} (hb : r b = e.gen) :
    Module.Finite W B ∧
      ∀ x : B, ∃ w : Fin (Module.finrank k₀ k) → W, (∑ i, w i • b ^ i.val) = x := by
  have hs := span_lifts hr₀ hr.2.1 hr.2.2
    (fun i : Fin (Module.finrank k₀ k) => b ^ i.val) (by simp only [map_pow,hb]; exact power_coordinates e)
  exact ⟨Module.Finite.of_surjective _ hs,hs⟩

end WL

end WLSeriesPower

section WLSeriesUnramified

/-! The reduction of a power-basis generator distinguishes its first
m Frobenius conjugates. A degree m relation bounds the number of
conjugates upstairs, so each embedding is fixed by the m-th power. -/

namespace WL.Constants
open IsLocalRing

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem φ_base (n : ℕ) (w : W) : (c.φ^n) (algebraMap W C w) = algebraMap W C w :=
  (c.Φ_pow n (algebraMap W (O W C) w)).symm.trans
    (congrArg (fun x : O W C => (x : C)) ((c.Φ^n).commutes w))

theorem separate_power [Finite k₀] {k : Type} [Field k] [Finite k] [Algebra k₀ k]
    (κ : k →ₐ[k₀] Res W C) (e : PowerBasis k₀ k) (z : O W C)
    (hz : residue (O W C) z = κ e.gen) :
    Function.Injective (fun i : Fin (Module.finrank k₀ k) => (c.φ^i.val) (z : C)) ∧
    ∀ i : Fin (Module.finrank k₀ k), (c.φ^i.val) (z : C) = (c.φ^Module.finrank k₀ k) (z : C) →
      (c.φ^Module.finrank k₀ k) (z : C) = (z : C) := by
  have hc (i j : ℕ) (h : (c.φ^i) (z : C) = (c.φ^j) (z : C)) :
      e.gen ^ (Nat.card k₀ ^ i) = e.gen ^ (Nat.card k₀ ^ j) := by
    have he : (c.Φ^i) z = (c.Φ^j) z :=
      Subtype.ext ((c.Φ_pow i z).trans (h.trans (c.Φ_pow j z).symm))
    have hf := congrArg (residue (O W C)) he
    rw [c.frob_pow,c.frob_pow,hz,← map_pow,← map_pow] at hf
    exact κ.injective hf
  refine ⟨fun i j h => power_inj e (hc _ _ h),fun i h => ?_⟩
  let j : Fin (Module.finrank k₀ k) := ⟨0,Module.finrank_pos⟩
  have hi : i = j := by
    apply power_inj e
    have hi := hc _ _ h
    let := Fintype.ofFinite k
    rw [← Module.natCard_eq_pow_finrank,Nat.card_eq_fintype_card (α := k),FiniteField.pow_card] at hi
    change e.gen ^ (Nat.card k₀ ^ i.val) = e.gen ^ (Nat.card k₀ ^ 0)
    rwa [pow_zero,pow_one]
  rw [← h,hi,show j.val = 0 from rfl,pow_zero,AlgEquiv.one_apply]

theorem φ_combination {B : Type} [CommRing B] [Algebra W B] (ι : B →ₐ[W] C)
    (b : B) {m : ℕ} (v : Fin m → W) (i : ℕ) :
    (c.φ^i) (ι (∑ j, v j • b^j.val)) =
      ∑ j, algebraMap W C (v j) * ((c.φ^i) (ι b))^j.val := by
  simp only [map_sum,Algebra.smul_def,map_mul,ι.commutes,map_pow,c.φ_base]

theorem fixed_coefficient {B : Type} [CommRing B] [Algebra W B] (ι : B →ₐ[W] C)
    (b : B) {m : ℕ} (hs : ∀ x : B, ∃ w : Fin m → W, (∑ i, w i • b ^ i.val) = x)
    (hi : Function.Injective (fun i : Fin m => (c.φ^i.val) (ι b)))
    (he : ∀ i : Fin m, (c.φ^i.val) (ι b) = (c.φ^m) (ι b) → (c.φ^m) (ι b) = ι b) :
    ∀ x : B, (c.φ^m) (ι x) = ι x := by
  obtain ⟨w,hw⟩ := hs (b^m)
  have h (i : ℕ) : (∑ j, algebraMap W C (w j) * ((c.φ^i) (ι b))^j.val) =
      ((c.φ^i) (ι b))^m := by rw [← c.φ_combination,hw,map_pow,map_pow]
  obtain ⟨i,hi'⟩ := orbit_bound _ hi (fun j => algebraMap W C (w j)) (fun i => h i.val) _ (h m)
  have hf := he i hi'
  intro x
  obtain ⟨v,rfl⟩ := hs x
  rw [c.φ_combination,hf]
  simp only [map_sum,Algebra.smul_def,map_mul,ι.commutes,map_pow]

theorem unramified {p : ℕ} [Fact p.Prime] [Finite k₀] [IsDomain W] [IsDiscreteValuationRing W]
    [IsAdicComplete (Ideal.span {(p : W)}) W] [CharZero C] [IsAlgClosed C]
    {B k : Type} [CommRing B] [IsDomain B] [CharZero B] [IsDiscreteValuationRing B] [Algebra W B]
    [IsAdicComplete (Ideal.span {(p : B)}) B] [Field k] [Finite k] [Algebra k₀ k] {r : B →+* k}
    (hr₀ : Function.Surjective r₀) (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})
    (hr : Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : B)} ∧
      ∀ w, r (algebraMap W B w) = algebraMap k₀ k (r₀ w)) :
    ∃ (ι : B →ₐ[W] C) (κ : k →ₐ[k₀] Res W C), Function.Injective ι ∧
      (∀ b : B, ∃ h : ι b ∈ integralClosure W C, residue (O W C) ⟨ι b,h⟩ = κ (r b)) ∧
      ∀ b : B, (c.φ ^ Module.finrank k₀ k) (ι b) = ι b := by
  let e := Field.powerBasisOfFiniteOfSeparable k₀ k
  obtain ⟨b,hb⟩ := hr.1 e.gen
  obtain ⟨hfin,hs⟩ := power_lifts hr₀ hr e hb
  have : Module.IsTorsionFree W B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (dvr_injective hr₀ hk₀ _)
  have : Module.IsTorsionFree W C :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (dvr_injective hr₀ hk₀ _)
  let ι : B →ₐ[W] C := IsAlgClosed.lift
  obtain ⟨κ,hκ⟩ := c.residue_embedding hr₀ hk₀ hr ι
  obtain ⟨hz,he⟩ := hκ b
  rw [hb] at he
  have h := c.separate_power κ e ⟨ι b,hz⟩ he
  exact ⟨ι,κ,dvr_injective hr.1 hr.2.1 ι.toRingHom,hκ,c.fixed_coefficient ι b hs h.1 h.2⟩

end WL.Constants

end WLSeriesUnramified

section WLSeriesInterpolate

/-! Vandermonde interpolation over a Frobenius orbit. All interpolating
coefficients are fixed because applying the automorphism simply permutes
the equations. -/

namespace WL
open Matrix

theorem orbit_interpolate {F C : Type} [Field F] [Field C] [Algebra F C]
    (σ : Gal(C/F)) (b : C) {m : ℕ} (hm : 0 < m) (hb : (σ^m) b = b)
    (hi : Function.Injective (fun i : Fin m => (σ^i.val) b))
    (x : C) (hx : (σ^m) x = x) :
    ∃ w : Fin m → C, (∀ i, σ (w i) = w i) ∧ (∑ i, b^i.val * w i) = x := by
  let f (i : Fin m) := (σ^i.val) b
  let A := vandermonde f
  have hd : IsUnit A.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hi)
  have hs : Function.Surjective A.mulVec :=
    mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,mul_nonsing_inv A hd⟩
  obtain ⟨w,hw⟩ := hs (fun i => (σ^i.val) x)
  have he (i : Fin m) : (∑ j, (f i)^j.val * w j) = (σ^i.val) x := congrFun hw i
  have h₀ : (∑ j, b^j.val * w j) = x := by
    simpa only [f,pow_zero,AlgEquiv.one_apply] using he ⟨0,hm⟩
  have ha (n : ℕ) (hn : n ≤ m) : (∑ j, ((σ^n) b)^j.val * w j) = (σ^n) x := by
    rcases hn.eq_or_lt with rfl|h
    · rw [hb,hx,h₀]
    · exact he ⟨n,h⟩
  have ht (i : Fin m) : (∑ j, (f i)^j.val * σ.symm (w j)) = (σ^i.val) x := by
    apply σ.injective
    simp only [map_sum,map_mul,map_pow,AlgEquiv.apply_symm_apply,f]
    simp only [
      ← AlgEquiv.mul_apply,← pow_succ']
    exact ha _ i.isLt
  have hz : (fun j => σ.symm (w j) - w j) = 0 :=
    eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := f) hi (fun i => by
      simp only [mul_sub,Finset.sum_sub_distrib,ht,he,sub_self])
  refine ⟨w,fun i => ?_,h₀⟩
  exact (σ.symm_apply_eq.mp (sub_eq_zero.mp (congrFun hz i))).symm

theorem orbit_span_finset {F C : Type} [Field F] [Field C] [Algebra F C]
    (σ : Gal(C/F)) (b : C) {m : ℕ} (hm : 0 < m) (hb : (σ^m) b = b)
    (hi : Function.Injective (fun i : Fin m => (σ^i.val) b))
    (S : Finset C) (hS : ∀ x ∈ S, (σ^m) x = x) :
    ∃ S₀ : Finset C, (∀ x ∈ S₀, σ x = x) ∧
      ∀ x ∈ S, ∃ w : Fin m → C, (∀ i, w i ∈ S₀) ∧ (∑ i, b^i.val * w i) = x := by
  classical
  choose w hw he using fun x : S => orbit_interpolate σ b hm hb hi x (hS _ x.2)
  let g (y : S × Fin m) := w y.1 y.2
  refine ⟨Finset.univ.image g,?_,fun x hx => ⟨w ⟨x,hx⟩,?_,he ⟨x,hx⟩⟩⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact hw _ _
  · intro i
    exact Finset.mem_image.mpr ⟨(⟨x,hx⟩,i),Finset.mem_univ _,rfl⟩

end WL

end WLSeriesInterpolate

section WLSeriesTensorImage

/-! Tensoring with a fixed coefficient ring preserves injectivity when
the conjugates of a power-basis generator are distinct. -/

namespace WL
open scoped TensorProduct

theorem fixed_pow {F C : Type} [Field F] [Field C] [Algebra F C] {σ : Gal(C/F)} {x : C}
    (hx : σ x = x) (n : ℕ) : (σ^n) x = x := by
  induction n with
  | zero => rw [pow_zero,AlgEquiv.one_apply]
  | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,hx]

section
variable {W B R : Type} [CommRing W] [CommRing B] [Algebra W B] [CommRing R] [Algebra W R]
    {F C : Type} [Field F] [Field C] [Algebra W C] [Algebra F C]

theorem tensor_expansion {m : ℕ} (b : B)
    (hs : ∀ x : B, ∃ w : Fin m → W, (∑ i, w i • b ^ i.val) = x) (z : B ⊗[W] R) :
    ∃ w : Fin m → R, (∑ i, (b ^ i.val) ⊗ₜ[W] w i) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b',rfl⟩ := hy
    exact ⟨fun i => a i + b' i,by simp only [TensorProduct.tmul_add,Finset.sum_add_distrib]⟩
  | tmul x y =>
    obtain ⟨a,rfl⟩ := hs x
    exact ⟨fun i => a i • y,by simp only [TensorProduct.sum_tmul,TensorProduct.smul_tmul]⟩

theorem tensor_injective {m : ℕ} (b : B)
    (hs : ∀ x : B, ∃ w : Fin m → W, (∑ i, w i • b ^ i.val) = x)
    (σ : Gal(C/F)) (ι : B →ₐ[W] C) (j : R →ₐ[W] C)
    (hi : Function.Injective (fun i : Fin m => (σ^i.val) (ι b)))
    (hj : Function.Injective j) (hfix : ∀ y, σ (j y) = j y)
    (ψ : B ⊗[W] R →ₐ[W] C) (ht : ∀ x y, ψ (x ⊗ₜ[W] y) = ι x * j y) :
    Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w,rfl⟩ := tensor_expansion b hs z
  have h (i : Fin m) :
      ∑ l, ((σ^i.val) (ι b)) ^ l.val * j (w l) = 0 := by
    have he := congrArg (σ^i.val) hz
    simp only [map_sum,ht,map_pow,map_mul,fixed_pow (hfix _),map_zero] at he
    exact he
  have hw := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (v := fun i => j (w i)) hi h
  have hw' (l) : w l = 0 := hj ((congrFun hw l).trans (map_zero j).symm)
  simp only [hw',TensorProduct.tmul_zero,Finset.sum_const_zero]

theorem tensor_fixed {m : ℕ} (σ : Gal(C/F)) (ι : B →ₐ[W] C) (j : R →ₐ[W] C)
    (hb : ∀ x, (σ^m) (ι x) = ι x) (hj : ∀ y, σ (j y) = j y)
    (ψ : B ⊗[W] R →ₐ[W] C) (ht : ∀ x y, ψ (x ⊗ₜ[W] y) = ι x * j y)
    (z : B ⊗[W] R) : (σ^m) (ψ z) = ψ z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x y => rw [ht,map_mul,hb,fixed_pow (hj y)]

theorem tensor_contains {m : ℕ} (ι : B →ₐ[W] C) (j : R →ₐ[W] C)
    (hj : Function.Injective j)
    (ψ : B ⊗[W] R →ₐ[W] C) (ht : ∀ x y, ψ (x ⊗ₜ[W] y) = ι x * j y)
    (b : B) (w : Fin m → C) (hw : ∀ i, ∃ u v : R, v ≠ 0 ∧ w i = j u / j v) :
    ∃ u v : B ⊗[W] R, v ≠ 0 ∧ (∑ i, ι b ^ i.val * w i) = ψ u / ψ v := by
  let P (x : C) := ∃ u v : B ⊗[W] R, ψ v ≠ 0 ∧ x = ψ u / ψ v
  have h0 : P 0 := ⟨0,1,by rw [map_one]; exact one_ne_zero,by rw [map_zero,zero_div]⟩
  have hadd (x y) (hx : P x) (hy : P y) : P (x+y) := by
    obtain ⟨a,b,hb,rfl⟩ := hx
    obtain ⟨c,d,hd,rfl⟩ := hy
    exact ⟨a*d+b*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,
      by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hb hd]⟩
  have h (i : Fin m) : P (ι b ^ i.val * w i) := by
    obtain ⟨u,v,hv,he⟩ := hw i
    refine ⟨(b ^ i.val) ⊗ₜ[W] u,(1 : B) ⊗ₜ[W] v,?_,?_⟩
    · rw [ht,map_one,one_mul]
      exact (map_ne_zero_iff j hj).mpr hv
    · rw [he,ht,ht,map_one,one_mul,map_pow,mul_div_assoc]
  obtain ⟨u,v,hv,he⟩ := Finset.sum_induction (fun i => ι b ^ i.val * w i) P
    hadd h0 (fun i _ => h i) (s := Finset.univ)
  exact ⟨u,v,fun he => hv (he ▸ map_zero ψ),he⟩

end
end WL

end WLSeriesTensorImage

section WLSeriesDescent

/-! Reduce all finite descent requirements to fixed constants. -/

namespace WL.Constants
open scoped TensorProduct
open IsLocalRing

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem descend {p : ℕ} [Finite k₀] [IsNoetherianRing W] [IsAdicComplete (Ideal.span {(p : W)}) W]
    {B k : Type} [CommRing B] [Algebra W B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    [Field k] [Finite k] [Algebra k₀ k] {r : B →+* k}
    (hr₀ : Function.Surjective r₀)
    (hr : Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : B)} ∧
      ∀ w, r (algebraMap W B w) = algebraMap k₀ k (r₀ w))
    (ι : B →ₐ[W] C) (κ : k →ₐ[k₀] Res W C)
    (hικ : ∀ b : B, ∃ h : ι b ∈ integralClosure W C, residue (O W C) ⟨ι b,h⟩ = κ (r b))
    (hιφ : ∀ b, (c.φ ^ Module.finrank k₀ k) (ι b) = ι b)
    (S : Finset C) (hS : ∀ x ∈ S, (c.φ ^ Module.finrank k₀ k) x = x) :
    ∃ S₀ : Finset C, (∀ x ∈ S₀, c.φ x = x) ∧
      ∀ (R : Type) [CommRing R] [Algebra W R] (j : R →ₐ[W] C), Function.Injective j →
        (∀ x : R, c.φ (j x) = j x) → (∀ x ∈ S₀, ∃ u v : R, v ≠ 0 ∧ x = j u / j v) →
        ∃ ψ : B ⊗[W] R →ₐ[W] C, Function.Injective ψ ∧
          (∀ b y, ψ (b ⊗ₜ[W] y) = ι b * j y) ∧
          (∀ t, (c.φ ^ Module.finrank k₀ k) (ψ t) = ψ t) ∧
          (∀ x ∈ S, ∃ u v : B ⊗[W] R, v ≠ 0 ∧ x = ψ u / ψ v) := by
  let e := Field.powerBasisOfFiniteOfSeparable k₀ k
  obtain ⟨b,hb⟩ := hr.1 e.gen
  have hs := (power_lifts hr₀ hr e hb).2
  obtain ⟨hz,he⟩ := hικ b
  rw [hb] at he
  have hi := (c.separate_power κ e ⟨ι b,hz⟩ he).1
  obtain ⟨S₀,h₀,hW⟩ := orbit_span_finset c.φ (ι b) Module.finrank_pos (hιφ b) hi S hS
  refine ⟨S₀,h₀,?_⟩
  intro R _ _ j hj hfix hR
  let ψ : B ⊗[W] R →ₐ[W] C := Algebra.TensorProduct.lift ι j (fun _ _ => Commute.all _ _)
  have ht (x : B) (y : R) : ψ (x ⊗ₜ[W] y) = ι x * j y := rfl
  refine ⟨ψ,tensor_injective b hs c.φ ι j hi hj hfix ψ ht,ht,
    tensor_fixed c.φ ι j hιφ hfix ψ ht,?_⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := hW x hx
  exact tensor_contains ι j hj ψ ht b w fun i => hR _ (hw i)

end WL.Constants

end WLSeriesDescent

section WLSeriesBase

/-! A finite free base change is still complete along the rational prime.
If the uniformizer generates the reduction kernel, completeness and the
domain property follow without knowing a ramification index in advance. -/

namespace WL
open scoped TensorProduct

theorem tensor_charZero {W R : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    (B : Type) [CommRing B] [IsDomain B] [CharZero B] [Algebra W B]
    [CommRing R] [IsDomain R] [Algebra W R] [Module.Finite W R] [Nontrivial (B ⊗[W] R)]
    (hinj : Function.Injective (algebraMap W R)) : CharZero (B ⊗[W] R) := by
  have : Module.IsTorsionFree W R := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.Free W R := inferInstance
  have : Module.Free B (B ⊗[W] R) := inferInstance
  exact charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective B (B ⊗[W] R))

theorem complete_uniformizer {R T k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing T] [CharZero T] [Field k] (p : ℕ) (hp : p ≠ 0)
    [IsAdicComplete (Ideal.span {(p : T)}) T]
    (f : R →+* T) (a : R) (ha : Irreducible a) (hpa : a ∣ (p : R))
    (s : T →+* k) (hs : Function.Surjective s) (he : RingHom.ker s = Ideal.span {f a}) :
    IsAdicComplete (RingHom.ker s) T ∧ IsLocalRing T ∧ IsDomain T := by
  have hpR : (p : R) ≠ 0 := by
    intro h
    have hf := congrArg f h
    rw [map_natCast,map_zero] at hf
    exact (Nat.cast_ne_zero.mpr hp) hf
  obtain ⟨e,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hpR ha
  have hpos : 0 < e := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero,mul_one] at hu
    exact ha.not_isUnit (isUnit_of_dvd_unit hpa (hu.symm ▸ u.isUnit))
  have hpT : Ideal.span {(p : T)} = (Ideal.span {f a}) ^ e := by
    have h := congrArg f hu
    rw [map_natCast,map_mul,map_pow] at h
    rw [h,Ideal.span_singleton_mul_left_unit (u.isUnit.map f),Ideal.span_singleton_pow]
  have hc := complete_of_power (Ideal.span {f a}) hpos (hpT ▸
    (inferInstance : IsAdicComplete (Ideal.span {(p : T)}) T))
  have hker : IsAdicComplete (RingHom.ker s) T := he.symm ▸ hc
  have := RingHom.ker_isMaximal_of_surjective s hs
  have hl : IsLocalRing T := isLocalRing_of_isAdicComplete_maximal (RingHom.ker s)
  refine ⟨hker,hl,principal_domain (f a)
    ((IsLocalRing.ker_eq_maximalIdeal s hs).symm.trans he) hc.toIsHausdorff ?_⟩
  intro n h
  have hd := pow_dvd_pow_of_dvd (map_dvd f hpa) n
  rw [h,map_natCast,zero_dvd_iff,← Nat.cast_pow] at hd
  exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp) hd

end WL

end WLSeriesBase

section WLSeriesResidue

/-! A totally ramified extension has the same residue field. The two
compatible reduction maps therefore determine a reduction of the tensor
product. -/

namespace WL
open IsLocalRing
open scoped TensorProduct

theorem ramified_residue {W k₀ R : Type} [CommRing W] [IsLocalRing W] [Field k₀]
    [CommRing R] [IsLocalRing R] [Algebra W R]
    (r₀ : W →+* k₀) (hr₀ : Function.Surjective r₀)
    (htot : ∀ x : R, ∃ w : W, ¬ IsUnit (x - algebraMap W R w)) :
    ∃ s₀ : R →+* k₀, (∀ w, s₀ (algebraMap W R w) = r₀ w) ∧
      Function.Surjective s₀ ∧ RingHom.ker s₀ = maximalIdeal R := by
  let f := (residue R).comp (algebraMap W R)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := residue_surjective z
    obtain ⟨w,hw⟩ := htot x
    refine ⟨w,Eq.symm (sub_eq_zero.mp ?_)⟩
    rw [show f w = residue R (algebraMap W R w) from rfl,← map_sub,residue_eq_zero_iff]
    exact hw
  have hk : RingHom.ker f ≤ RingHom.ker r₀ := by
    rw [ker_eq_maximalIdeal f hf,ker_eq_maximalIdeal r₀ hr₀]
  let g := RingHom.liftOfSurjective f hf ⟨r₀,hk⟩
  let s₀ := g.comp (residue R)
  have he (w : W) : s₀ (algebraMap W R w) = r₀ w :=
    RingHom.liftOfSurjective_comp_apply f hf ⟨r₀,hk⟩ w
  have hs : Function.Surjective s₀ := by
    intro y
    obtain ⟨w,rfl⟩ := hr₀ y
    exact ⟨_,he w⟩
  exact ⟨s₀,he,hs,ker_eq_maximalIdeal s₀ hs⟩

theorem reduced_tensor_map {W k₀ B k R : Type}
    [CommRing W] [Field k₀] [CommRing B] [Algebra W B] [Field k] [Algebra k₀ k]
    [CommRing R] [Algebra W R]
    (r₀ : W →+* k₀) (r : B →+* k) (s₀ : R →+* k₀)
    (hb : ∀ w, r (algebraMap W B w) = algebraMap k₀ k (r₀ w))
    (hs : ∀ w, s₀ (algebraMap W R w) = r₀ w) :
    ∃ s : B ⊗[W] R →+* k, ∀ b x, s (b ⊗ₜ[W] x) = r b * algebraMap k₀ k (s₀ x) := by
  let c := (algebraMap k₀ k).comp r₀
  let : Algebra W k := c.toAlgebra
  let f : B →ₐ[W] k := ⟨r,hb⟩
  let g : R →ₐ[W] k := ⟨(algebraMap k₀ k).comp s₀,fun w => congrArg (algebraMap k₀ k) (hs w)⟩
  let s : B ⊗[W] R →ₐ[W] k := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  exact ⟨s.toRingHom,fun _ _ => rfl⟩

end WL

end WLSeriesResidue

section WLSeriesTensor

/-! Base change of the coefficient rings along a common totally ramified
extension. The tensor is local and complete along the kernel of its given
reduction. Its principal maximal ideal and characteristic zero give
integrality. -/

namespace WL
open scoped TensorProduct
open IsLocalRing

theorem tensor_residue {p : ℕ} [hp : Fact p.Prime] {W k₀ B k R : Type}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field k₀] [CharP k₀ p]
    [CommRing B] [IsDomain B] [CharZero B] [IsDiscreteValuationRing B] [Algebra W B]
    [IsAdicComplete (Ideal.span {(p : B)}) B] [Field k] [Algebra k₀ k]
    [CommRing R] [IsDomain R] [Algebra W R] [IsDiscreteValuationRing R] [Module.Finite W R]
    (r₀ : W →+* k₀) (r : B →+* k) (hr₀ : Function.Surjective r₀)
    (hr : Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : B)} ∧
      ∀ w, r (algebraMap W B w) = algebraMap k₀ k (r₀ w))
    (hinj : Function.Injective (algebraMap W R))
    (htot : ∀ x : R, ∃ w : W, ¬ IsUnit (x - algebraMap W R w)) :
    ∃ s : B ⊗[W] R →+* k, (∀ b : B, s (algebraMap B (B ⊗[W] R) b) = r b) ∧
      Function.Surjective s ∧ IsAdicComplete (RingHom.ker s) (B ⊗[W] R) ∧
      IsLocalRing (B ⊗[W] R) ∧ CharZero (B ⊗[W] R) ∧
      IsDomain (B ⊗[W] R) ∧ (p : B ⊗[W] R) ≠ 0 := by
  obtain ⟨s₀,hs₀,_,hk₀⟩ := ramified_residue r₀ hr₀ htot
  obtain ⟨s,h⟩ := reduced_tensor_map r₀ r s₀ hr.2.2 hs₀
  let T := B ⊗[W] R
  have hb (b : B) : s (algebraMap B T b) = r b := by
    change s (b ⊗ₜ[W] (1 : R)) = r b
    rw [h,map_one,map_one,mul_one]
  have hs : Function.Surjective s := by
    intro y
    obtain ⟨b,rfl⟩ := hr.1 y
    exact ⟨_,hb b⟩
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer a).mp ha
  have hlift (y : R) : ∃ w : W, a ∣ y - algebraMap W R w := by
    obtain ⟨w,hw⟩ := htot y
    exact ⟨w,Ideal.mem_span_singleton.mp (hm ▸
      (show y - algebraMap W R w ∈ maximalIdeal R from hw))⟩
  have hpa : a ∣ (p : R) := by
    rw [← Ideal.mem_span_singleton,← hm,← hk₀,RingHom.mem_ker,map_natCast]
    exact CharP.cast_eq_zero k₀ p
  have ha0 : s ((1 : B) ⊗ₜ[W] a) = 0 := by
    have hz : s₀ a = 0 := by
      rw [← RingHom.mem_ker,hk₀,hm]
      exact Ideal.mem_span_singleton_self _
    rw [h,hz,map_zero,mul_zero]
  have he := tensor_ker hr.2.1 a hpa hlift s hb ha0
  have : Nontrivial T := s.domain_nontrivial
  have hz : CharZero T := tensor_charZero B hinj
  have : IsAdicComplete (Ideal.span {(p : T)}) T := complete_span_nat (B := B) p T
  let f : R →ₐ[W] T := Algebra.TensorProduct.includeRight
  obtain ⟨hc,hl,hd⟩ := complete_uniformizer p hp.out.ne_zero f.toRingHom a ha hpa s hs he
  exact ⟨s,hb,hs,hc,hl,hz,hd,Nat.cast_ne_zero.mpr hp.out.ne_zero⟩

end WL

end WLSeriesTensor

section WLSeriesCompatible

/-! The residue map of the tensor product agrees with the chosen
residue embedding through the common field. -/

namespace WL
open IsLocalRing
open scoped TensorProduct

theorem compatible_reduction {W k₀ B k C T : Type}
    [CommRing W] [Field k₀] [CommRing B] [Algebra W B] [Field k] [Algebra k₀ k]
    [Field C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    [CommRing T] [Algebra W T] [Module.Finite W T] [IsLocalRing T] [Algebra B T]
    {r : B →+* k} (hr : Function.Surjective r)
    (ι : B →ₐ[W] C) (κ : k →ₐ[k₀] Res W C)
    (hικ : ∀ b : B, ∃ h : ι b ∈ integralClosure W C, residue (O W C) ⟨ι b,h⟩ = κ (r b))
    (ψ : T →ₐ[W] C) (hψ : Function.Injective ψ)
    (hleft : ∀ b, ψ (algebraMap B T b) = ι b)
    (s : T →+* k) (hs : Function.Surjective s) (hb : ∀ b, s (algebraMap B T b) = r b)
    (t : T) : ∃ h : ψ t ∈ integralClosure W C, residue (O W C) ⟨ψ t,h⟩ = κ (s t) := by
  let g := ψ.codRestrict (integralClosure W C) fun y => (Algebra.IsIntegral.isIntegral y).map ψ
  have hg : g.toRingHom.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (algebraMap W T) g.toRingHom
    rw [show g.toRingHom.comp (algebraMap W T) = algebraMap W (O W C) from g.comp_algebraMap]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have : IsLocalHom g.toRingHom :=
    hg.isLocalHom fun _ _ he => hψ (congrArg (fun x : O W C => (x : C)) he)
  obtain ⟨b,he⟩ := hr (s t)
  have hm : t - algebraMap B T b ∈ maximalIdeal T := by
    rw [← ker_eq_maximalIdeal s hs,RingHom.mem_ker,map_sub,hb,he,sub_self]
  obtain ⟨hx,hrx⟩ := hικ b
  have hi : g.toRingHom (algebraMap B T b) = (⟨ι b,hx⟩ : O W C) := Subtype.ext (hleft b)
  have h0 := (residue_eq_zero_iff _).mpr (map_nonunit g.toRingHom _ hm)
  rw [map_sub,map_sub,hi,hrx,he,sub_eq_zero] at h0
  exact ⟨(g t).2,h0⟩

theorem tensor_compatible {p : ℕ} [Fact p.Prime] {W k₀ B k R C : Type}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [IsAdicComplete (Ideal.span {(p : W)}) W] [Field k₀] [CharP k₀ p]
    [CommRing B] [IsDomain B] [CharZero B] [IsDiscreteValuationRing B] [Algebra W B]
    [IsAdicComplete (Ideal.span {(p : B)}) B] [Field k] [Finite k] [Algebra k₀ k]
    [CommRing R] [IsDomain R] [Algebra W R]
    [Field C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} {r : B →+* k}
    (hr₀ : Function.Surjective r₀)
    (hr : Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : B)} ∧
      ∀ w, r (algebraMap W B w) = algebraMap k₀ k (r₀ w))
    (hR : CommonBase p W R)
    (ι : B →ₐ[W] C) (κ : k →ₐ[k₀] Res W C)
    (hικ : ∀ b : B, ∃ h : ι b ∈ integralClosure W C, residue (O W C) ⟨ι b,h⟩ = κ (r b))
    (ψ : B ⊗[W] R →ₐ[W] C) (hψ : Function.Injective ψ)
    (hleft : ∀ b, ψ (algebraMap B (B ⊗[W] R) b) = ι b) :
    ∃ s : B ⊗[W] R →+* k, (∀ b : B, s (algebraMap B (B ⊗[W] R) b) = r b) ∧
      Function.Surjective s ∧ IsAdicComplete (RingHom.ker s) (B ⊗[W] R) ∧
      IsLocalRing (B ⊗[W] R) ∧ CharZero (B ⊗[W] R) ∧ IsDomain (B ⊗[W] R) ∧
      (p : B ⊗[W] R) ≠ 0 ∧ ∀ t, ∃ h : ψ t ∈ integralClosure W C,
        residue (O W C) ⟨ψ t,h⟩ = κ (s t) := by
  obtain ⟨hd,hfin,_,hinj,htot⟩ := hR
  obtain ⟨s,hb,hs,hc,hl,hz,hd',hp⟩ := tensor_residue r₀ r hr₀ hr hinj htot
  have : Finite k₀ := Finite.of_injective _ (algebraMap k₀ k).injective
  let e := Field.powerBasisOfFiniteOfSeparable k₀ k
  obtain ⟨b,he⟩ := hr.1 e.gen
  have := (power_lifts hr₀ hr e he).1
  have : Module.Finite W (B ⊗[W] R) := Module.Finite.trans B _
  exact ⟨s,hb,hs,hc,hl,hz,hd',hp,compatible_reduction hr.1 ι κ hικ ψ hψ hleft s hs hb⟩

end WL

end WLSeriesCompatible
