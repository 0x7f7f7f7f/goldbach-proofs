import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Topology.Algebra.Group.Subgroup
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.GaloisCohomology.ArtinSchreier.CohomologyVanishing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.Tsen
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.Galois.CrossedProduct
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Kummer
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Cyclic
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Constants

/- 将标量二余循环按素数阶归约。特征 p 用 Artin–Schreier；其他素数在几何函数域用 Tsen、交叉积和 Kummer 修正。 -/

section
namespace PL

variable {G k : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field k]

def Coc (c : G → G → kˣ) : Prop :=
  ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z)

def Splits (c : G → G → kˣ) : Prop :=
  ∃ B : G → kˣ, IsLocallyConstant B ∧ ∀ x y, B (x*y) = B x * B y * c x y

theorem prime_reduction [IsAlgClosed k]
    (hp : ∀ r : ℕ, r.Prime → ∀ c : G → G → kˣ, IsLocallyConstant (Function.uncurry c) →
      Coc c → (∀ x y, c x y ^ r = 1) → Splits c)
    (n : ℕ) (hn : 0 < n) (c : G → G → kˣ)
    (hl : IsLocallyConstant (Function.uncurry c)) (hc : Coc c)
    (hpow : ∀ x y, c x y ^ n = 1) : Splits c := by
  classical
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases h1 : n = 1
    · refine ⟨fun _ => 1, IsLocallyConstant.const _, fun x y => ?_⟩
      simpa [h1] using (hpow x y).symm
    obtain ⟨r, hr, m, hnm⟩ := Nat.exists_prime_and_dvd h1
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [hnm, h] at hn
    have he : m < n := by rw [hnm]; exact (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hr.one_lt hm)
    let d := fun x y => c x y ^ m
    have hd : Coc d := by
      intro x y z
      unfold d
      rw [← mul_pow, ← mul_pow, hc x y z]
    have hd' : ∀ x y, d x y ^ r = 1 := by
      intro x y
      unfold d
      rw [← pow_mul, mul_comm m r, ← hnm, hpow]
    obtain ⟨B, hB, hδ⟩ := hp r hr d (hl.comp (· ^ m)) hd hd'
    have roots : ∀ u : kˣ, ∃ b : kˣ, b ^ m = u := by
      intro u
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) hm
      have hnz : b ≠ 0 := fun h => u.ne_zero (by rw [← hb, h, zero_pow hm.ne'])
      exact ⟨Units.mk0 b hnz, Units.ext (by simpa using hb)⟩
    choose f hf using roots
    let a := f ∘ B
    have ha : IsLocallyConstant a := hB.comp f
    let e := fun x y => (a x * a y * c x y) / a (x*y)
    have hel : IsLocallyConstant (Function.uncurry e) :=
      (((ha.comp_continuous continuous_fst).mul (ha.comp_continuous continuous_snd)).mul hl).div
        (ha.comp_continuous continuous_mul)
    have hep : ∀ x y, e x y ^ m = 1 := by
      intro x y
      unfold e a
      simp only [div_pow, mul_pow, Function.comp_apply, hf]
      rw [hδ, div_self']
    have hec : Coc e := by
      intro x y z
      have haux (u v w s t : kˣ) : (u / v) * (v * w * s / t) = u * w * s / t := by
        rw [mul_assoc v w s, div_mul_div_comm, mul_comm v (w*s), ← mul_assoc,
          mul_comm v t, mul_div_mul_right_eq_div, mul_assoc u]
      unfold e
      rw [haux, mul_comm (a x) (a (y*z)), haux, mul_assoc x y z]
      congr 1
      calc
        _ = (a x * a y * a z) * (c x y * c (x*y) z) := by ac_rfl
        _ = _ := by rw [hc]; ac_rfl
    obtain ⟨b, hb, hbb⟩ := ih m he hm e hel hec hep
    refine ⟨fun x => b x * a x, hb.mul ha, fun x y => ?_⟩
    dsimp only
    rw [hbb, mul_assoc, show e x y * a (x*y) = a x * a y * c x y from div_mul_cancel _ _]
    ac_rfl

end PL
end

section
namespace PL

-- 在剩余特征分支，将 μ_p 作为平凡的阶 p 循环群处理。
theorem additive_transfer {G k : Type} [Group G] [TopologicalSpace G]
    [Field k] [CharZero k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    (has : ∀ z : G → G → ZMod p, (∀ x y w, z x (y*w) + z y w = z (x*y) w + z x y) →
      IsLocallyConstant (Function.uncurry z) →
      ∃ d : G → ZMod p, IsLocallyConstant d ∧ ∀ x y, d y - d (x*y) + d x = z x y)
    (c : G → G → kˣ) (hl : IsLocallyConstant (Function.uncurry c)) (hc : Coc c)
    (hp : ∀ x y, c x y ^ p = 1) : Splits c := by
  classical
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have : NeZero (p : k) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne p)⟩
  let e : ZMod p ≃+ Additive (rootsOfUnity p k) :=
    addEquivOfPrimeCardEq (by rw [Nat.card_eq_fintype_card, ZMod.card])
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity k p)
  let f : ZMod p → kˣ := fun a => ((e a).toMul : kˣ)
  have hf : Function.Injective f := Subtype.val_injective.comp (Additive.toMul.injective.comp e.injective)
  have hfadd (x y : ZMod p) : f (x+y) = f x * f y := by unfold f; rw [map_add]; rfl
  let z := fun x y => Function.invFun f (c x y)
  have he (x y) : f (z x y) = c x y := by
    apply Function.invFun_eq
    refine ⟨e.symm (Additive.ofMul (⟨c x y, (mem_rootsOfUnity _ _).mpr (hp x y)⟩ : rootsOfUnity p k)), ?_⟩
    unfold f
    rw [e.apply_symm_apply]
    rfl
  have hz : ∀ x y w, z x (y*w) + z y w = z (x*y) w + z x y := by
    intro x y w
    apply hf
    rw [hfadd, hfadd, he, he, he, he, mul_comm, ← hc, mul_comm]
  obtain ⟨d, hd, hδ⟩ := has z hz (hl.comp (Function.invFun f))
  refine ⟨fun x => f (-d x), hd.comp (fun x => f (-x)), ?_⟩
  intro x y
  change f (-d (x*y)) = f (-d x) * f (-d y) * c x y
  rw [← he, ← hfadd, ← hfadd, ← hδ]
  congr 1
  abel

end PL
end

section
namespace PL

variable {G k : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field k]

-- 在 H 上已有的截面与它的共轭截面相差一个特征。
theorem conjugation_correction (H : Subgroup G) (t : G) (hn : H.Normal)
    (c : G → G → kˣ) (hl : IsLocallyConstant (Function.uncurry c)) (hc : Coc c)
    (r : ℕ) (hr : ∀ x y, c x y ^ r = 1)
    (b : H → kˣ) (hlb : IsLocallyConstant b)
    (hb : ∀ x y, b (x*y) = b x * b y * c x y) (hbr : ∀ h, b h ^ r = 1)
    (solve : ∀ D : H →* kˣ, IsLocallyConstant D → (∀ h, D h ^ r = 1) →
      ∃ χ : H →* kˣ, IsLocallyConstant χ ∧
        ∀ x y : H, t * (x:G) = (y:G) * t → χ y = D x * χ x) :
    ∃ a : H → kˣ, IsLocallyConstant a ∧ (∀ x y, a (x*y) = a x * a y * c x y) ∧
      ∀ x y : H, t * (x:G) = (y:G) * t → a x * c t x = a y * c y t := by
  let φ : H ≃* H := MulAut.conjNormal t
  have hφ (h : H) : (φ h : G) * t = t * h := by simp [φ]
  have cφ : Continuous φ :=
    (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _
  let d := fun h : H => (b h * c t h) / (b (φ h) * c (φ h) t)
  have hmul (x y : H) : d (x*y) = d x * d y := by
    have h : (c x y * c t (x * y)) / (c (φ x) (φ y) * c (φ x * φ y) t) =
        (c t x * c t y) / (c (φ x) t * c (φ y) t) := by
      rw [← hc, hc (φ x) (φ y) t, hφ y, ← hφ x, div_eq_div_iff_mul_eq_mul]
      calc
        _ = c t x * c (φ y) t * (c (φ x) t * c ((φ x:G)*t) y) := by ac_rfl
        _ = _ := by rw [hc]; ac_rfl
    unfold d
    rw [map_mul, hb, hb, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc (b x * b y),
      mul_assoc (b (φ x) * b (φ y)), ← div_mul_div_comm, h, div_mul_div_comm,
      div_mul_div_comm]
    congr 1 <;> ac_rfl
  let D : H →* kˣ := { toFun := d, map_mul' := hmul, map_one' := by simpa using (hmul 1 1).symm }
  have hd : IsLocallyConstant D := by
    have h₁ : IsLocallyConstant (fun x : H => c t x) :=
      hl.comp_continuous (continuous_const.prodMk continuous_subtype_val)
    have h₂ : IsLocallyConstant (fun x : H => c (φ x) t) :=
      hl.comp_continuous ((continuous_subtype_val.comp cφ).prodMk continuous_const)
    exact (hlb.mul h₁).div ((hlb.comp_continuous cφ).mul h₂)
  have hd' : ∀ h, D h ^ r = 1 := by
    intro h
    change d h ^ r = 1
    simp only [d, div_pow, mul_pow, hbr, hr, mul_one, div_self']
  obtain ⟨χ, hχ, he⟩ := solve D hd hd'
  refine ⟨fun h => b h * χ h, hlb.mul hχ, ?_, ?_⟩
  · intro x y
    dsimp only
    rw [hb, map_mul]
    ac_rfl
  · intro x y hy
    have e : y = φ x := Subtype.ext (mul_right_cancel (hy.symm.trans (hφ x).symm))
    subst y
    dsimp only
    rw [he x (φ x) (hφ x).symm]
    have heq : D x * (b (φ x) * c (φ x) t) = b x * c t x := div_mul_cancel _ _
    calc
      _ = (b x * c t x) * χ x := by ac_rfl
      _ = _ := by rw [← heq]; ac_rfl

end PL
end

section
namespace PL

variable {G G' k : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
    [Field k] [CharZero k] [IsAlgClosed k]

-- 把局部常值二余循环沿拓扑群同构搬到可分闭包，再拉回解。
theorem transport_add (e : G ≃ₜ* G') (p : ℕ) [Fact p.Prime]
    (has : ∀ z : G' → G' → ZMod p, (∀ x y w, z x (y*w) + z y w = z (x*y) w + z x y) →
      IsLocallyConstant (Function.uncurry z) →
      ∃ d : G' → ZMod p, IsLocallyConstant d ∧ ∀ x y, d y - d (x*y) + d x = z x y)
    (c : G → G → kˣ) (hl : IsLocallyConstant (Function.uncurry c)) (hc : Coc c)
    (hp : ∀ x y, c x y ^ p = 1) : Splits c := by
  let d := fun x y => c (e.symm x) (e.symm y)
  have hd : IsLocallyConstant (Function.uncurry d) :=
    hl.comp_continuous ((e.symm.continuous.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd))
  have he : Coc d := by
    intro x y z
    simp only [d, map_mul]
    exact hc _ _ _
  obtain ⟨b, hb, h⟩ := additive_transfer p has d hd he (fun _ _ => hp _ _)
  refine ⟨b ∘ e, hb.comp_continuous e.continuous, fun x y => ?_⟩
  simp only [Function.comp_apply, map_mul, h, d, e.symm_apply_apply]

theorem transport_geom {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    [IsSepClosed E] (e : G ≃ₜ* Gal(E/F)) (hvan : Geo.Vanish F E) (hfac : Geo.Factor F E)
    (r : ℕ) [Fact r.Prime] (hr : (r : E) ≠ 0)
    (hμ : ∀ x : E, x ^ r = 1 → ∃ y : F, algebraMap F E y = x)
    (c : G → G → kˣ) (hl : IsLocallyConstant (Function.uncurry c)) (hc : Coc c)
    (hp : ∀ x y, c x y ^ r = 1) :
    ∃ b : G → kˣ, IsLocallyConstant b ∧ (∀ x y, b (x*y) = b x * b y * c x y) ∧
      ∀ h, b h ^ r = 1 := by
  let d := fun x y => c (e.symm x) (e.symm y)
  have hd : IsLocallyConstant (Function.uncurry d) :=
    hl.comp_continuous ((e.symm.continuous.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd))
  have he : ∀ x y z, d y z * d x (y*z) = d (x*y) z * d x y := by
    intro x y z
    simp only [d, map_mul]
    exact (hc _ _ _).symm.trans (mul_comm _ _)
  obtain ⟨b, hb, h, hb'⟩ := geometric_split hvan hfac r hr hμ d hd he (fun _ _ => hp _ _)
  refine ⟨b ∘ e, hb.comp_continuous e.continuous, fun x y => ?_, fun x => hb' (e x)⟩
  simp only [Function.comp_apply, map_mul, h, d, e.symm_apply_apply]

end PL
end

section
namespace PL

-- 将特征 p 的 Artin–Schreier 引理和几何函数域的有限层消失接合起来。
theorem scalar_correction (p : ℕ) [Fact p.Prime] (F E k : Type) [Field F] [Field E]
    [Algebra (ZMod p) F] [Algebra (RatFunc (ZMod p)) F]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) F] [FiniteDimensional (RatFunc (ZMod p)) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    [Algebra.IsAlgebraic F E] [IsAlgClosed E] [CharP E p]
    [Field k] [CharZero k] [IsAlgClosed k]
    (has : ∀ z : Gal((separableClosure F E)/F) → Gal((separableClosure F E)/F) → ZMod p,
      (∀ x y w, z x (y*w) + z y w = z (x*y) w + z x y) →
      IsLocallyConstant (Function.uncurry z) →
      ∃ d : Gal((separableClosure F E)/F) → ZMod p, IsLocallyConstant d ∧
        ∀ x y, d y - d (x*y) + d x = z x y)
    (hvan : Geo.Vanish (PGGeo p F E) (separableClosure (PGGeo p F E) E))
    (hfac : Geo.Factor (PGGeo p F E) (separableClosure (PGGeo p F E) E))
    (n : ℕ) (hn : 0 < n)
    (c : Gal(E/F) → Gal(E/F) → kˣ) (hl : IsLocallyConstant (Function.uncurry c))
    (hc : Coc c) (hp : ∀ x y, c x y ^ n = 1) : Splits c := by
  have : CompactSpace Gal(E/F) := aut_compact F E
  have : TotallyDisconnectedSpace Gal(E/F) := aut_td F E
  obtain ⟨t, q, hq, ht, hgen⟩ := frobenius_generator p F E
  refine prime_reduction ?_ n hn c hl hc hp
  intro r hr a hla hca hra
  have : Fact r.Prime := ⟨hr⟩
  by_cases hz : (r : E) = 0
  · have hd : p ∣ r := (CharP.cast_eq_zero_iff E p r).mp hz
    have he : p = r := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hr).mp hd
    subst r
    exact transport_add (sep_equiv F E) p has a hla hca hra
  let L := PGGeo p F E
  let H := L.fixingSubgroup
  let S := separableClosure L E
  have : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := F) ..
  have : IsAlgClosure L E := ⟨inferInstance, inferInstance⟩
  have : IsSepClosed S := sep_closed L E
  have hrS : (r : S) ≠ 0 := fun he => hz (by simpa using congrArg (algebraMap S E) he)
  have hμ : ∀ x : S, x ^ r = 1 → ∃ y : L, algebraMap L S y = x := by
    intro x hx
    have h : (x : E) ^ r = 1 := by simpa using congrArg (algebraMap S E) hx
    have hx' : (x : E) ∈ L := IntermediateField.subset_adjoin F _ (mu_constant p hr.pos h)
    exact ⟨⟨x, hx'⟩, Subtype.ext rfl⟩
  let e := (fixing_equiv L).trans (sep_equiv L E)
  let d : H → H → kˣ := fun x y => a x y
  have hld : IsLocallyConstant (Function.uncurry d) :=
    hla.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  obtain ⟨b, hlb, hb, hbr⟩ := transport_geom e hvan hfac r hrS hμ d hld
    (fun x y z => hca x y z) (fun x y => hra x y)
  have hfix : ∀ h : H, ∀ x : E, ∀ m : ℕ, 0 < m → x ^ m = 1 → (h : Gal(E/F)) x = x :=
    fun h x _ hm hx => (fixes_constants p h.val).mp h.property x (mu_constant p hm hx)
  have ht' : ∀ x : E, ∀ m : ℕ, 0 < m → x ^ m = 1 → t x = x ^ q :=
    fun x _ hm hx => ht x (mu_constant p hm hx)
  have hnorm : H.Normal := ker_normal p
  obtain ⟨B, hB, hmul, hcon⟩ := conjugation_correction H t hnorm a hla hca r hra b hlb hb hbr
    (kummer_diff H t q hq hnorm hfix ht' r hz)
  exact profinite_cyclic_split H t hgen hnorm (ker_closed p) a hla hca B hB hmul hcon

end PL
end

section
namespace PL

-- 有限常数域上的算术输入。在几何函数域使用 Tsen，在特征 p 分支直接用 Artin–Schreier。
theorem global_correction (p : ℕ) [Fact p.Prime] (F E k : Type) [Field F] [Field E]
    [Algebra (RatFunc (ZMod p)) F] [FiniteDimensional (RatFunc (ZMod p)) F]
    [Algebra F E] [Algebra.IsAlgebraic F E] [IsAlgClosed E] [Field k] [CharZero k] [IsAlgClosed k]
    (n : ℕ) (hn : 0 < n)
    (c : Gal(E/F) → Gal(E/F) → kˣ) (hl : IsLocallyConstant (Function.uncurry c))
    (hc : Coc c) (hp : ∀ x y, c x y ^ n = 1) : Splits c := by
  let _ : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  have : IsScalarTower (ZMod p) (RatFunc (ZMod p)) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (ZMod p) E := ((algebraMap F E).comp (algebraMap (ZMod p) F)).toAlgebra
  have : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP F p := charP_of_injective_ringHom (algebraMap (ZMod p) F).injective p
  have : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
  let K := PGConst p E
  let L := PGGeo p F E
  have : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
  have : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := F) ..
  have : IsAlgClosure L E := ⟨inferInstance, inferInstance⟩
  refine scalar_correction p F E k ?_ ?_ ?_ n hn c hl hc hp
  · have : IsSepClosed (separableClosure F E) := sep_closed F E
    have : CharP (separableClosure F E) p :=
      charP_of_injective_ringHom (algebraMap F (separableClosure F E)).injective p
    exact ArtinSchreierTheory.exists_zmod_primitive_of_two_cocycle p
  · have : IsAlgClosed K := PGConst.isAlgClosed p E
    obtain ⟨a, h⟩ := PGGeo.tower p F E
    have : IsQuasiAlgClosed L := IsQuasiAlgClosed.of_trdeg_le_one K (PGGeo.trdeg p F E)
    intro M f hf
    exact IsQuasiAlgClosed.exists_eq_of_isCocycle f hf
  · intro Y _ _ _ z hz
    exact GaloisCohomology.exists_finiteGalois_factor_continuous_pair z hz

end PL
end
