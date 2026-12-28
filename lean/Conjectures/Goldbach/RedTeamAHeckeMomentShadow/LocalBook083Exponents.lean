import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook082HighTrace
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book083Exponents.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- Exponents.Three
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {f g : Fin 3 → ℤ_[p]} {a : Fin 3 → ℕ}
lemma Coherent.combine (hc : Coherent f g) :
    Coherent (combination f) (combination g) := by
  intro k
  obtain ⟨x,y,hx,hy,ht⟩ := hc k
  choose t ht ht' using ht
  refine ⟨x,y,hx,hy,fun e => ⟨∑ i, t i * e i,?_,?_⟩⟩
  · simp only [combination,map_prod,map_pow,ht,← prod_pow_eq_pow_sum,pow_mul]
  · simp only [combination,map_prod,map_pow,ht',← prod_pow_eq_pow_sum,pow_mul]
lemma read_coordinate (ha : ∀ i, (a i).Prime) (hi : Function.Injective a) (e : Triple)
    (i : Fin 3) :
    (∏ j, a j^(k*e j)).factorization (a i) = k*e i := by
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (ha j).ne_zero),Finsupp.finsetSum_apply,
    Finset.sum_eq_single i]
  · rw [(ha i).factorization_pow,Finsupp.single_eq_same]
  · intro j _ hj
    rw [(ha j).factorization_pow,Finsupp.single_eq_of_ne (hi.ne hj.symm)]
  · simp
lemma prime_injective (ha : ∀ i, (a i).Prime) (hi : Function.Injective a) (hk : 0 < k) :
    Function.Injective (combination (fun i => (a i : (ℤ_[p]))^k)) := by
  intro e e' h
  have he : (∏ j, a j^(k*e j)) = ∏ j, a j^(k*e' j) := by
    apply (Nat.cast_injective (R:=ℤ_[p]))
    simpa only [combination,Nat.cast_prod,Nat.cast_pow,pow_mul] using h
  funext i
  apply Nat.eq_of_mul_eq_mul_left hk
  rw [← read_coordinate ha hi e i,← read_coordinate ha hi e' i,he]
lemma three (ha : ∀ i, (a i).Prime) (hi : Function.Injective a) (hk : 0 < k)
    (hg : ∀ i, IsIntegral ℤ (g i:ℚ_[p]))
    (hc : Coherent (fun i => (a i:(ℤ_[p]))^k) g) :
    ∃ (L : ℕ) (i j : Slot L), i ≠ j ∧
      mon i ((a 0:ℚ_[p])^k) (g 0:ℚ_[p]) = mon j ((a 0:ℚ_[p])^k) (g 0:ℚ_[p]) := by
  have hf (i) : IsIntegral ℤ (((a i:(ℤ_[p]))^k):ℚ_[p]) := by
    exact (show IsIntegral ℤ (a i : ℚ_[p]) from isIntegral_natCast _).pow _
  obtain ⟨L,i,j,hne,h⟩ := six _ _ hc.combine (prime_injective ha hi hk) (linear_of_integral hf hg)
  refine ⟨L,i,j,hne,?_⟩
  simpa only [mon,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast] using
    congrArg (fun x : (ℤ_[p]) => (x:ℚ_[p])) h
end GLPrime.LinearGrowth
end
end

-- AbTrace.Dependence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open GLPrime.LinearGrowth GLPrime.Growth
variable {K E : Type} [Field K] [CharZero K] [Field E] [NumberField E]
  {x y a b u v : K} {L n k p : ℕ}
lemma power_collision {i j : ℕ} (hx : x ≠ 0) (he : x ^ i = x ^ j) (hn : i ≠ j) :
    ∃ k : ℕ, 0 < k ∧ x^k = 1 := by
  have h (i j : ℕ) (hlt : i < j) (he : x ^ i = x ^ j) :
      ∃ k : ℕ, 0 < k ∧ x^k = 1 := by
    refine ⟨j-i,by omega,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero i hx)
    rw [mul_one,← pow_add,Nat.add_sub_of_le hlt.le,he]
  exact (lt_or_gt_of_ne hn).elim (fun e => h i j e he) (fun e => h j i e he.symm)
lemma dependence (φ : K →+* ℂ) (ha : ‖φ x‖ = ‖φ y‖) (hb : 1 < ‖φ y‖)
    {i j : Slot L} (hne : i ≠ j) (he : mon i x y = mon j x y) :
    ∃ n : ℕ, 0 < n ∧ (x/y)^n = 1 := by
  have hx : x ≠ 0 := fun h => by simp [h] at ha;linarith
  have hy : y ≠ 0 := fun h => by simp [h] at hb;linarith
  have hs : i.1.val + i.2.val = j.1.val + j.2.val := by
    have hv := congrArg (fun a => ‖φ a‖) he
    simp only [mon,map_mul,map_pow,norm_mul,norm_pow,ha,← pow_add] at hv
    exact (pow_right_strictMono₀ hb).injective hv
  have hm (i : Slot L) : mon i x y = (x/y)^i.1.val * y^(i.1.val + i.2.val) := by
    rw [mon,pow_add,← mul_assoc,← mul_pow,div_mul_cancel₀ _ hy]
  rw [hm,hm,hs] at he
  apply power_collision (div_ne_zero hx hy) (mul_right_cancel₀ (pow_ne_zero _ hy) he)
  intro h
  exact hne (Prod.ext (Fin.ext h) (Fin.ext (by omega)))
lemma integral_ratio (hu : u ≠ 0) (hv : v ≠ 0) (hn : 0 < n)
    (he : ((u*v)^n/u^(2*n))^k = 1) (hk : 0 < k) :
    IsIntegral ℤ ((u+v)^2 / (u*v)) := by
  have h : (v/u)^(n*k) = 1 := by
    rw [pow_mul,show v/u = (u*v)/u^2 by field_simp,div_pow,← pow_mul]
    exact he
  have h' : (u/v)^(n*k) = 1 := by rw [← inv_div,inv_pow,h,inv_one]
  have h₁ : IsIntegral ℤ (v/u) := IsIntegral.of_pow (Nat.mul_pos hn hk) (by rw [h];exact isIntegral_one)
  have h₂ : IsIntegral ℤ (u/v) := IsIntegral.of_pow (Nat.mul_pos hn hk) (by rw [h'];exact isIntegral_one)
  rw [show (u+v)^2 / (u*v) = v/u + u/v + ((2:ℕ):K) by push_cast;field_simp;ring]
  exact (h₁.add h₂).add (isIntegral_natCast _)
end GLPrime.AbTrace
end
end

-- AbTrace.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open GLPrime.LinearGrowth GLPrime.Growth
variable {K E : Type} [Field K] [CharZero K] [Field E] [NumberField E]
  {x y a b u v : K} {L n k p : ℕ}
open Polynomial
lemma integral_root (ht : IsIntegral ℤ (u+v)) (hd : IsIntegral ℤ (u*v)) :
    IsIntegral ℤ u := by
  let A := integralClosure ℤ K
  let t : A := ⟨u+v,ht⟩
  let d : A := ⟨u*v,hd⟩
  apply isIntegral_trans (A:=A)
  refine ⟨X^2 - (C t * X - C d),monic_X_pow_sub ?_,?_⟩
  · apply lt_of_le_of_lt (degree_sub_le _ _)
    refine max_lt ?_ ?_
    · have hh : degree (C t * X) ≤ 1 := by
        apply le_trans (degree_mul_le _ _)
        rw [degree_X]
        exact (add_le_add_left degree_C_le _).trans (by simp)
      exact lt_of_le_of_lt hh (by norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  change aeval u (X^2 - (C t * X - C d)) = 0
  rw [map_sub,map_pow,aeval_X,map_sub,map_mul,aeval_C,aeval_C,aeval_X]
  change u^2 - ((u+v)*u-u*v) = 0
  ring
lemma algebraic_field (j : E →+* K) :
    ∃ f : E →+* algebraicClosure ℚ K, ∀ x, (f x:K) = j x := by
  exact ⟨j.codRestrict (algebraicClosure ℚ K) (fun x => mem_algebraicClosure_iff'.mpr
    ((Algebra.IsIntegral.isIntegral (R:=ℚ) x).map j.toRatAlgHom)),fun _ => rfl⟩
end GLPrime.AbTrace
end
end

-- AbTrace.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open GLPrime.LinearGrowth GLPrime.Growth
variable {K E : Type} [Field K] [CharZero K] [Field E] [NumberField E]
  {x y a b u v : K} {L n k p : ℕ}
lemma two_roots {x y z w : ℂ} (ht : x+y=z+w) (hd : x*y=z*w) :
    x = z ∨ x = w := by
  have he : (x-z)*(x-w) = 0 := by linear_combination x*ht - hd
  simpa only [mul_eq_zero,sub_eq_zero] using he
lemma pair_norm {x y : ℂ} (h : Pair p k x y) (σ : ℂ ≃+* ℂ) (φ : K →+* ℂ)
    (ht : φ (u+v) = σ x) (hd : φ (u*v) = σ y) : ‖φ u‖^2 = (p:ℝ)^(k-1) := by
  obtain ⟨z,w,rfl,rfl,hz,hw⟩ := h
  rw [map_add,map_add] at ht
  rw [map_mul,map_mul] at hd
  rcases two_roots ht hd with h|h
  · rw [h];exact hz σ
  · rw [h];exact hw σ
lemma equal_magnitude (φ : K →+* ℂ) (hu : ‖φ u‖^2 = (p:ℝ)^(k-1))
    (hv : ‖φ v‖^2 = (p:ℝ)^(k-1)) (hp : p.Prime) (hk : 2 ≤ k) (hn : 0 < n)
    {i j : Slot L} (hne : i ≠ j)
    (he : mon i ((u*v)^n) (u^(2*n)) = mon j ((u*v)^n) (u^(2*n))) :
    IsIntegral ℤ ((u+v)^2/(u*v)) := by
  have hr : 1 < (p:ℝ)^(k-1) :=
    one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by omega)
  have hu' : u ≠ 0 := fun h => by simp [h] at hu;linarith
  have hv' : v ≠ 0 := fun h => by simp [h] at hv;linarith
  have ha : ‖φ ((u*v)^n)‖ = ‖φ (u^(2*n))‖ := by
    rw [map_pow,map_mul,norm_pow,norm_mul,map_pow,norm_pow,pow_mul]
    have hvu : ‖φ v‖ = ‖φ u‖ := by nlinarith [norm_nonneg (φ v),norm_nonneg (φ u)]
    rw [hvu,sq]
  have hb : 1 < ‖φ (u^(2*n))‖ := by
    rw [map_pow,norm_pow,pow_mul,hu]
    exact one_lt_pow₀ hr hn.ne'
  obtain ⟨m,hm,he'⟩ := dependence φ ha hb hne he
  exact integral_ratio hu' hv' hn he' hm
lemma pair_integral (ι : E →+* ℂ) (j : E →+* K)
    {t d : E} (ht : IsIntegral ℤ t) (hd : IsIntegral ℤ d) (hp : p.Prime)
    (hk : 2 ≤ k) (h : Pair p k (ι t) (ι d))
    (hs : u+v=j t) (hm : u*v=j d)
    (hn : 0 < n) {i l : Slot L} (hne : i ≠ l)
    (he : mon i ((u*v)^n) (u^(2*n)) = mon l ((u*v)^n) (u^(2*n))) :
    IsIntegral ℤ ((u+v)^2/(u*v)) := by
  have hs' : IsIntegral ℤ (u+v) := hs.symm ▸ (ht.map j.toIntAlgHom)
  have hm' : IsIntegral ℤ (u*v) := hm.symm ▸ (hd.map j.toIntAlgHom)
  let A := algebraicClosure ℚ K
  let u' : A := ⟨u,mem_algebraicClosure_iff'.mpr ((integral_root hs' hm').tower_top)⟩
  let v' : A := ⟨v,mem_algebraicClosure_iff'.mpr ((integral_root
    (show IsIntegral ℤ (v+u) by rwa [add_comm]) (show IsIntegral ℤ (v*u) by rwa [mul_comm])).tower_top)⟩
  obtain ⟨f,hf⟩ := algebraic_field j
  let φ := (IsAlgClosed.lift (R:=ℚ) (S:=A) (M:=ℂ)).toRingHom
  obtain ⟨σ,hσ⟩ := move ι (φ.comp f)
  have hs₁ : φ (u'+v') = σ (ι t) := by
    rw [hσ]
    exact congrArg φ (show u'+v' = f t from Subtype.ext (hs.trans (hf t).symm))
  have hm₁ : φ (u'*v') = σ (ι d) := by
    rw [hσ]
    exact congrArg φ (show u'*v' = f d from Subtype.ext (hm.trans (hf d).symm))
  have hu := pair_norm h σ φ hs₁ hm₁
  have hv := pair_norm (u:=v') (v:=u') h σ φ (by rwa [add_comm]) (by rwa [mul_comm])
  have he' : mon i ((u'*v')^n) (u'^(2*n)) = mon l ((u'*v')^n) (u'^(2*n)) :=
    Subtype.ext he
  exact (equal_magnitude φ hu hv hp hk hn hne he').map A.val.toRingHom.toIntAlgHom
end GLPrime.AbTrace
end
end

-- AbTrace.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open scoped Matrix
variable {K G : Type*} [Field K] [CharZero K] [Group G] {ρ : G →* M₂ K} {c : G}
def t (ρ : G →* M₂ K) (g : G) := (ρ g).trace
def d (ρ : G →* M₂ K) : G →* K := Matrix.detMonoidHom.comp ρ
lemma quadratic (A B : M₂ K) :
    (A*B).trace * B.trace = (A*B*B).trace + B.det * A.trace := by
  simp [Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,Matrix.det_fin_two]
  ring
lemma odd (hc : c^2 = 1) (hd : (ρ c).det = -1) :
    OddLaw (t ρ) (d ρ) c := by
  refine ⟨⟨isUnit_iff_ne_zero.mpr (by norm_num),?_,?_,?_⟩,hc,hd⟩
  · simp [t,Matrix.trace,Fin.sum_univ_two]
  · intro g h
    simp only [t,map_mul]
    exact Matrix.trace_mul_comm _ _
  intro g h
  have he := quadratic (ρ (g*h⁻¹)) (ρ h)
  rw [← map_mul,inv_mul_cancel_right,← map_mul] at he
  exact he
lemma vanish_link (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ) (x y : G) :
    link c (t ρ) x y = 0 := by
  have e (x y z : G) : t ρ (x*y*z) = t ρ (y*x*z) := h x y z
  have ha : up c (t ρ) (x*c*y) = up c (t ρ) (x*y) := by
    rw [up,up,e x c y,mul_assoc x c y,← mul_assoc c x,e c x (c*y),
      mul_assoc x c,← mul_assoc c c,← sq,hl.invol,one_mul,mul_assoc c x,add_comm]
  have hu := hl.insert_plus x y
  rw [ha] at hu
  unfold link
  linear_combination hu / 2
def upper (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ) : G →* K where
  toFun := up c (t ρ)
  map_one' := hl.up_one
  map_mul' x y := sub_eq_zero.mp (vanish_link hl h x y)
lemma upper_spec (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ) (x : G) :
    upper hl h x + down c (t ρ) x = (ρ x).trace ∧
    upper hl h x * down c (t ρ) x = (ρ x).det := by
  constructor
  · change up c (t ρ) x + down c (t ρ) x = t ρ x
    rw [up,down];ring
  have he := hl.determinant x
  rw [vanish_link hl h,sub_zero] at he
  exact he
end GLPrime.AbTrace
end
end

-- AbTrace.Continuous
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar
open scoped Matrix
variable {ℓ k N p : ℕ} [Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c x : GQ}
lemma integral_char (f : GQ →* ℚ_[ℓ]) (hf : Continuous f) :
    ∃ u : GQ →* ℤ_[ℓ], Continuous u ∧ ∀ x, (u x:ℚ_[ℓ]) = f x := by
  have hb (x : GQ) : ‖f x‖ ≤ 1 := by
    obtain ⟨M,hM⟩ := (isCompact_range hf.norm).bddAbove
    by_contra! ht
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M ht
    rw [← norm_pow,← map_pow] at hn
    exact hn.not_ge (hM (Set.mem_range_self _))
  let u : GQ →* ℤ_[ℓ] :=
    { toFun := fun x => ⟨f x,hb x⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x y) }
  exact ⟨u,hf.subtype_mk hb,fun _ => rfl⟩
lemma upper_cont (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ)
    (hr : Continuous ρ) : Continuous (upper hl h) := by
  have ht : Continuous (t ρ) := Harmonic.continuous hr 1
  exact (ht.add (ht.comp (continuous_const.mul continuous_id))).div_const 2
lemma det_cont (hr : Continuous ρ) : Continuous (d ρ) := by
  have h (i j : Fin 2) : Continuous fun g => ρ g i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hr)
  change Continuous fun g => (ρ g).det
  simp only [Matrix.det_fin_two]
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
lemma upper_one (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ) (hx : ρ x = 1) :
    upper hl h x = 1 := by
  rw [← map_one (upper hl h)]
  change up c (t ρ) x = up c (t ρ) 1
  simp only [up,t,map_mul,map_one,hx]
end GLPrime.AbTrace
end
end

-- AdicLine.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
def embed (C : Type) [CommGroup C] [Finite C] [IsCyclic C] : C →* Multiplicative QZ :=
  (QZ.ofZMod (Nat.card C)).toMultiplicative.comp (zmodCyclicMulEquiv inferInstance).symm.toMonoidHom
lemma embed_injective (C : Type) [CommGroup C] [Finite C] [IsCyclic C] :
    Function.Injective (embed C) := by
  intro x y h
  apply (zmodCyclicMulEquiv (G:=C) inferInstance).symm.injective
  exact Multiplicative.toAdd.injective (QZ.ofZMod_injective
    (congrArg Multiplicative.toAdd h))
def residue (f : GQ →* ℤ_[ℓ]) (k : ℕ) : GQ →* (ZMod (ℓ^k))ˣ :=
  ((toZModPow k).toMonoidHom.comp f).toHomUnits
lemma residue_kill (k : ℕ) (hk : 0 < k) (x : (ZMod (ℓ^k))ˣ) :
    x^(ℓ^(k-1)*(ℓ-1)) = 1 := by
  have : NeZero (ℓ^k) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  rw [← Nat.totient_prime_pow hl.out hk,← ZMod.card_units_eq_totient]
  exact pow_card_eq_one
lemma record (hℓ : ℓ ≠ 2) (f : GQ →* ℤ_[ℓ]) (hf : Continuous f) (k : ℕ) (hk : 0 < k) :
    ∃ χ : QZChar GQ, (∀ g h : GQ, toHom χ g = toHom χ h ↔
        toZModPow k (f g) = toZModPow k (f h)) ∧
      ∀ a : (TopologicalAbelianization GQ), (abelianLift χ a)^(ℓ^(k-1)*(ℓ-1)) = 1 := by
  let C := (ZMod (ℓ^k))ˣ
  have : NeZero (ℓ^k) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  have : IsCyclic C := ZMod.isCyclic_units_of_prime_pow ℓ hl.out hℓ k
  let ψ := (embed C).comp (residue f k)
  have hc : Continuous ψ := by
    apply continuous_iff_continuousAt.mpr
    intro g
    apply ContinuousAt.congr_of_eventuallyEq (f:=fun _ => ψ g) continuousAt_const
    filter_upwards [(hf.continuousAt (x:=g)).eventually (precision_near k (f g))] with x hx
    exact congrArg (embed C) (Units.ext hx)
  let χ : QZChar GQ := ⟨fun g => (ψ g).toAdd,continuous_toAdd.comp hc,by simp⟩
  refine ⟨χ,?_,?_⟩
  · intro g h
    change embed C (residue f k g) = embed C (residue f k h) ↔ _
    rw [(embed_injective C).eq_iff]
    exact Units.ext_iff
  · intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    change embed C (residue f k g) ^ _ = 1
    rw [← map_pow,residue_kill k hk,map_one]
end GLPrime.ReciprocityLine
end
end

-- AdicLine.Place
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
open WithZero
lemma place_surj (w : (FinPlace ℚ)) : ∃ p : ℕ, ∃ hp : p.Prime, w = ratPlace hp := by
  by_contra! h
  have hv : w.valuation ℚ (w.q:ℚ) = 1 := by
    have e : ∀ n ∈ w.q.primeFactorsList, w.valuation ℚ (n:ℚ) = 1 := fun n hn =>
      valuation_eq_one_of_ne_ratPlace (Nat.prime_of_mem_primeFactorsList hn) (h n _)
    rw [← Nat.prod_primeFactorsList w.q_ne_zero,Nat.cast_list_prod,map_list_prod]
    simp only [List.map_map]
    exact List.prod_eq_one fun a ha => by
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
      exact e n hn
  have ha := w.isPlaceOver_placeOver.valuation_q_lt_one
  have hb := w.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mp ha
  apply (w.valuation_eq_one_iff_notMem (K:=ℚ)).mp _ hb
  simpa using hv
lemma prime_q (w : (FinPlace ℚ)) : w.q.Prime := by
  obtain ⟨p,hp,rfl⟩ := place_surj w
  rw [q_ratPlace];exact hp
lemma q_inj : Function.Injective (fun w : (FinPlace ℚ) => w.q) := by
  intro v w e
  obtain ⟨p,hp,rfl⟩ := place_surj v
  obtain ⟨q,hq,rfl⟩ := place_surj w
  simp only [q_ratPlace] at e
  subst q
  rfl
lemma loc_nat (w : (FinPlace ℚ)) (n : ℕ) :
    Valued.v (n:LocField w) = w.valuation ℚ (n:ℚ) := by
  simpa only [map_natCast] using v_algebraMap_eq_valuation (w:=w) (n:ℚ)
lemma loc_q (w : (FinPlace ℚ)) : Valued.v (w.q:LocField w) = exp (-1) := by
  obtain ⟨p,hp,rfl⟩ := place_surj w
  rw [q_ratPlace,loc_nat,valuation_ratPlace]
lemma loc_co (w : (FinPlace ℚ)) (hn : n.Coprime w.q) :
    Valued.v (n:LocField w) = 1 := by
  have hn' : n ≠ 0 := by
    intro h
    rw [h,Nat.coprime_zero_left] at hn
    exact w.one_lt_q.ne' hn
  rw [loc_nat,← Nat.prod_primeFactorsList hn',Nat.cast_list_prod,map_list_prod]
  simp only [List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  have hp := Nat.prime_of_mem_primeFactorsList hr
  apply valuation_eq_one_of_ne_ratPlace hp
  intro he
  rw [he,q_ratPlace] at hn
  exact hp.coprime_iff_not_dvd.mp hn.symm (Nat.dvd_of_mem_primeFactorsList hr)
end GLPrime.ReciprocityLine
end
end

-- AdicLine.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
open WithZero
lemma open_ball (w : (FinPlace ℚ)) (χ : QZChar GQ) :
    ∃ b : ℕ, ∀ x : (LocField w)ˣ, Valued.v (x.val-1) ≤ Valued.v (w.q:LocField w)^b →
      abelianLift χ (artinAt GQ w x) = 1 := by
  let f := (abelianLift χ).comp (artinAt GQ w)
  have hf : Continuous f := (continuous_abelianLift χ).comp (continuous_hom_locField_units _)
  have hs : f ⁻¹' ({1} : Set (Multiplicative QZ)) ∈ 𝓝 (1 : (LocField w)ˣ) :=
    (hf.isOpen_preimage _ (isOpen_discrete _)).mem_nhds (by simp)
  rw [Units.isEmbedding_val₀.toIsInducing.nhds_eq_comap,Units.val_one] at hs
  obtain ⟨s,hs,he⟩ := Filter.mem_comap.mp hs
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hs
  let v : Valuation (LocField w) ℤᵐ⁰ := Valued.v
  have hv : v (w.q:LocField w) < 1 := by
    change Valued.v _ < _
    rw [loc_q,← exp_zero,exp_lt_exp];norm_num
  obtain ⟨b,hb⟩ := exists_pow_lt₀ hv
    (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding (f:=(v : LocField w →*₀ ℤᵐ⁰))) γ)
  refine ⟨b,fun x hx => he (hγ ?_)⟩
  change v.restrict (x.val-1) < _
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact hx.trans_lt hb
def rational (n : ℕ) (hn : 0 < n) : ℚˣ :=
  Units.mk0 (n:ℚ) (Nat.cast_ne_zero.mpr hn.ne')
def symbol (w : (FinPlace ℚ)) : ℚˣ →* (TopologicalAbelianization GQ) := (artinAt GQ w).comp ((ideleAt w).comp principalIdele)
lemma local_valued (w : (FinPlace ℚ)) (hn : 0 < n) :
    (ideleAt w (principalIdele (rational n hn))).val = (n:LocField w) := by
  simp [ideleAt,principalIdele,rational]
lemma val_int (w : (FinPlace ℚ)) (z : ℤ) : Valued.v (z:LocField w) ≤ 1 :=
  (Valuation.mem_valuationSubring_iff _ _).mp (intCast_mem _ z)
end GLPrime.ReciprocityLine
end
end

-- AdicLine.Conductor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
variable {m : ℕ}
lemma local_conductor (w : (FinPlace ℚ)) (χ : QZChar GQ) :
    ∃ b : ℕ, ∀ n m : ℕ, ∀ hn : 0 < n, ∀ hm : 0 < m,
      m.Coprime w.q → n ≡ m [MOD w.q^b] →
      abelianLift χ (symbol w (rational n hn)) = abelianLift χ (symbol w (rational m hm)) := by
  obtain ⟨b,hb⟩ := open_ball w χ
  refine ⟨b,?_⟩
  intro n m hn hm hu he
  rw [← div_eq_one,← map_div,← map_div]
  apply hb
  rw [map_div,MonoidHom.comp_apply,MonoidHom.comp_apply,Units.val_div_eq_div_val,local_valued,local_valued,
    div_sub_one (Nat.cast_ne_zero.mpr hm.ne'),Valuation.map_div,loc_co w hu,div_one]
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp he.symm
  have h : (n:LocField w) - m = (w.q:LocField w)^b * z := by exact_mod_cast hz
  rw [h,map_mul,map_pow]
  exact mul_le_of_le_one_right' (val_int w z)
lemma rational_pow (hn : 0 < n) (r : ℕ) :
    rational n hn ^ r = rational (n^r) (pow_pos hn _) := by
  apply Units.ext
  simp [rational]
lemma local_order (w : (FinPlace ℚ)) (χ : QZChar GQ) (hn : 0 < n) (hu : n.Coprime w.q) :
    ∃ b : ℕ, (abelianLift χ (symbol w (rational n hn)))^(w.q^b*(w.q-1)) = 1 := by
  obtain ⟨b,hb⟩ := local_conductor w χ
  have hv := Nat.ModEq.pow_totient (hu.pow_right (b+1))
  rw [Nat.totient_prime_pow (prime_q w) (Nat.succ_pos _),Nat.succ_sub_one] at hv
  have he := hv.of_dvd (pow_dvd_pow _ (Nat.le_succ b))
  refine ⟨b,?_⟩
  rw [← map_pow,← map_pow,rational_pow,hb _ 1 _ (by decide) (Nat.coprime_one_left _) he]
  simp [show rational 1 (by decide) = 1 from Units.ext (Nat.cast_one (R:=ℚ))]
end GLPrime.ReciprocityLine
end
end

-- AdicLine.Global
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
variable {S : Finset (FinPlace ℚ)}
def clean (S : Finset (FinPlace ℚ)) (χ : QZChar GQ) : Prop :=
  ∀ v : (FinPlace ℚ), v ∉ S → ∀ A : ClosurePlace, IsPlaceOver A v → inertiaGroup GQ A ≤ ker χ
lemma unsplit (hp : p.Prime) (h : clean S χ) (hw : ratPlace hp ∉ S) (hg : Arithmetic p g) :
    abelianLift χ (symbol (ratPlace hp) (rational p hp.pos)) = (toHom χ g)⁻¹ := by
  obtain ⟨A,hA,hg⟩ := hg
  have ha := isPlaceOver_ratPlace_of_valuation_lt_one hp hA
  rw [symbol,MonoidHom.comp_apply,MonoidHom.comp_apply,
    ha.abelianLift_artinAt_of_inertiaGroup_le_ker χ (h _ hw _ ha)
      (show IsFrob A (ratPlace hp).q g by rwa [q_ratPlace])]
  simp only [rational,Units.val_mk0,valuation_ratPlace,WithZero.log_exp,neg_smul,one_smul]
  rfl
lemma unramified (hp : p.Prime) (h : clean S χ) {w : (FinPlace ℚ)} (hw : w ∉ S)
    (hwp : w ≠ ratPlace hp) :
    abelianLift χ (symbol w (rational p hp.pos)) = 1 := by
  have ha := w.isPlaceOver_placeOver
  apply (ha.artinAt_units_trivial_iff_inertiaGroup_le χ).mpr (h w hw _ ha)
  rw [MonoidHom.comp_apply,local_valued,loc_nat,valuation_eq_one_of_ne_ratPlace hp hwp]
lemma global_product (hp : p.Prime) (h : clean S χ) (hw : ratPlace hp ∉ S) (hg : Arithmetic p g) :
    toHom χ g = ∏ v ∈ S, abelianLift χ (symbol v (rational p hp.pos)) := by
  let x := rational p hp.pos
  let F (v : (FinPlace ℚ)) := abelianLift χ (symbol v x)
  have he : ∏ᶠ v : (FinPlace ℚ), F v = 1 := by
    have ht : IsTotallyPositive (x:ℚ) := by
      intro φ
      change 0 < φ (p:ℚ)
      rw [map_natCast]
      exact_mod_cast hp.pos
    unfold F
    simp only [symbol,MonoidHom.comp_apply]
    rw [← abelianLift_artinMap_eq_finprod,artinMap_principalIdele_eq_one_of_isTotallyPositive ht,map_one]
  have hs : Function.mulSupport F ⊆ (↑(insert (ratPlace hp) S) : Set (FinPlace ℚ)) := by
    intro w hn
    by_contra hx
    simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe,not_or] at hx
    exact hn (unramified hp h hx.2 hx.1)
  rw [finprod_eq_prod_of_mulSupport_subset _ hs,Finset.prod_insert hw,
    show F (ratPlace hp) = _ from unsplit hp h hw hg,inv_mul_eq_one] at he
  exact he
end GLPrime.ReciprocityLine
end
end

-- AdicLine.Tame
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
variable {S : Finset (FinPlace ℚ)}
def taper (S : Finset (FinPlace ℚ)) := ∏ v ∈ S, (v.q-1)
lemma taper_pos (S : Finset (FinPlace ℚ)) : 0 < taper S :=
  Finset.prod_pos fun v _ => Nat.sub_pos_of_lt v.one_lt_q
lemma taper_dvd {v : (FinPlace ℚ)} (hv : v ∈ S) : v.q-1 ∣ taper S :=
  Finset.dvd_prod_of_mem (fun w : (FinPlace ℚ) => w.q-1) hv
lemma power_raise {A : Type*} [Monoid A] {a : A} {r s : ℕ} (h : a^r = 1) (hd : r ∣ s) :
    a^s = 1 := by obtain ⟨l,rfl⟩ := hd;rw [pow_mul,h,one_pow]
lemma tame {v : (FinPlace ℚ)} (hv : v ∈ S) (hℓ : ratPlace hl.out ∈ S) (hvl : v ≠ ratPlace hl.out)
    (hk : ∀ a : (TopologicalAbelianization GQ), (abelianLift χ a)^(ℓ^(k-1)*(ℓ-1)) = 1)
    (hp : p.Prime) (hw : ratPlace hp ∉ S) :
    abelianLift χ (symbol v (rational p hp.pos)) ^ taper S = 1 := by
  have hne : v.q ≠ ℓ := fun he => hvl (q_inj (he.trans (q_ratPlace hl.out).symm))
  have hne' : v.q ≠ p := fun he => hw ((q_inj (he.trans (q_ratPlace hp).symm)) ▸ hv)
  have hc := (Nat.coprime_primes (prime_q v) hl.out).mpr hne
  have hc' := (Nat.coprime_primes (prime_q v) hp).mpr hne'
  obtain ⟨b,hb⟩ := local_order v χ hp.pos hc'.symm
  apply (pow_eq_one_iff_of_coprime ((hc.pow_left b).pow_right (k-1))).mp
  constructor
  · rw [← pow_mul,mul_comm]
    exact power_raise hb (Nat.mul_dvd_mul_left _ (taper_dvd hv))
  · rw [← pow_mul,mul_comm]
    have hd := taper_dvd hℓ
    rw [q_ratPlace] at hd
    exact power_raise (hk _) (Nat.mul_dvd_mul_left _ hd)
lemma retained (hp : p.Prime) (h : clean S χ) (hw : ratPlace hp ∉ S)
    (hg : Arithmetic p g) (hℓ : ratPlace hl.out ∈ S)
    (hk : ∀ a : (TopologicalAbelianization GQ), (abelianLift χ a)^(ℓ^(k-1)*(ℓ-1)) = 1) :
    toHom χ g ^ taper S = abelianLift χ (symbol (ratPlace hl.out) (rational p hp.pos)) ^ taper S := by
  rw [global_product hp h hw hg,← Finset.prod_pow]
  exact Finset.prod_eq_single_of_mem _ hℓ (fun v hv hvl => tame hv hℓ hvl hk hp hw)
end GLPrime.ReciprocityLine
end
end

-- AdicLine.Generate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
variable {S : Finset (FinPlace ℚ)}
lemma cyclic (hℓ : ℓ ≠ 2) (b : ℕ) (hb : 0 < b) :
    ∃ n : ℕ, 0 < n ∧ ∀ p : ℕ, p.Coprime ℓ → ∃ t : ℕ, n^t ≡ p [MOD ℓ^b] := by
  let N := ℓ^b
  have : NeZero N := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  have : IsCyclic (ZMod N)ˣ := ZMod.isCyclic_units_of_prime_pow ℓ hl.out hℓ b
  obtain ⟨u,hu⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod N)ˣ)
  let n := u.val.val
  have hn : (n:ZMod N) = u.val := ZMod.natCast_zmod_val _
  have hc : n.Coprime N := (ZMod.isUnit_iff_coprime n N).mp (by rw [hn];exact u.isUnit)
  have hn' : 0 < n := by
    by_contra! he
    have hN : 1 < N := one_lt_pow₀ hl.out.one_lt hb.ne'
    rw [Nat.eq_zero_of_le_zero he,Nat.coprime_zero_left] at hc
    exact hN.ne' hc
  refine ⟨n,hn',fun p hp => ?_⟩
  obtain ⟨t,ht⟩ := hu (ZMod.unitOfCoprime p (hp.pow_right b))
  refine ⟨t,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_pow,hn]
  exact congrArg Units.val ht
def capped (χ : QZChar GQ) (ℓ k : ℕ) :=
  ∀ a : (TopologicalAbelianization GQ), (abelianLift χ a)^(ℓ^(k-1)*(ℓ-1)) = 1
lemma powered {p n : ℕ} (hp : p.Prime) (hw : ratPlace hp ∉ S)
    (hg : Arithmetic p g) (hℓ : ratPlace hl.out ∈ S) (hk : capped χ ℓ k)
    (h : clean S χ) (hn : 0 < n)
    (he : abelianLift χ (symbol (ratPlace hl.out) (rational n hn)) =
      abelianLift χ (symbol (ratPlace hl.out) (rational p hp.pos))) :
    toHom χ (g^(taper S)) =
      abelianLift χ (symbol (ratPlace hl.out) (rational n hn)) ^ taper S := by
  rw [map_pow,retained hp h hw hg hℓ hk,he]
lemma generate (hℓ : ℓ ≠ 2) (hs : ratPlace hl.out ∈ S) (χ ψ : QZChar GQ)
    (hχ : clean S χ) (hψ : clean S ψ) (hc : capped χ ℓ k) (hd : capped ψ ℓ k) :
    ∃ h : GQ, ∀ p : ℕ, ∀ hp : p.Prime, ratPlace hp ∉ S → ∀ g : GQ, Arithmetic p g →
      ∃ t : ℕ, toHom χ (g^taper S) = toHom χ ((h^t)^taper S) ∧
        toHom ψ (g^taper S) = toHom ψ ((h^t)^taper S) := by
  let w := ratPlace hl.out
  obtain ⟨b,hb⟩ := local_conductor w χ
  obtain ⟨c,hc'⟩ := local_conductor w ψ
  have hw : w.q = ℓ := q_ratPlace _
  rw [hw] at hb hc'
  obtain ⟨n,hn,hgen⟩ := cyclic hℓ (b+c+1) (Nat.succ_pos _)
  obtain ⟨h,he⟩ := QuotientGroup.mk_surjective (symbol w (rational n hn))
  refine ⟨h,?_⟩
  intro p hp hps g hg
  have hco : p.Coprime ℓ := (Nat.coprime_primes hp hl.out).mpr (by rintro rfl;exact hps hs)
  obtain ⟨t,ht⟩ := hgen p hco
  have hu (φ : QZChar GQ) :
      toHom φ ((h^t)^taper S) =
        abelianLift φ (symbol w (rational (n^t) (pow_pos hn _))) ^ taper S := by
    rw [map_pow,map_pow,← rational_pow hn,map_pow,map_pow,← he]
    rfl
  exact ⟨t,(powered hp hps hg hs hc hχ (pow_pos hn t)
    (hb _ _ _ _ hco (ht.of_dvd (pow_dvd_pow _ (by omega))))).trans (hu χ).symm,
    (powered hp hps hg hs hd hψ (pow_pos hn t)
    (hc' _ _ _ _ hco (ht.of_dvd (pow_dvd_pow _ (by omega))))).trans (hu ψ).symm⟩
end GLPrime.ReciprocityLine
end
end

-- AdicLine.Coherent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
open LinearGrowth
variable {S : Finset (FinPlace ℚ)} {ι : Type*}
def unram (S : Finset (FinPlace ℚ)) (f : GQ →* ℤ_[ℓ]) :=
  ∀ v : (FinPlace ℚ), v ∉ S → ∀ A : ClosurePlace, IsPlaceOver A v →
    ∀ g ∈ inertiaGroup GQ A, f g = 1
def common (S : Finset (FinPlace ℚ)) (ℓ m : ℕ) := taper S * (ℓ*(ℓ-1)*m)
lemma common_pos (S : Finset (FinPlace ℚ)) (hm : 0 < n) : 0 < common S ℓ n :=
  Nat.mul_pos (taper_pos _) (Nat.mul_pos
    (Nat.mul_pos hl.out.pos (Nat.sub_pos_of_lt hl.out.one_lt)) hm)
lemma depth (f : GQ →* ℤ_[ℓ]) (h : GQ) (S : Finset (FinPlace ℚ)) (n : ℕ) :
    (ℓ : ℤ_[ℓ])^2 ∣ f h ^ common S ℓ n - 1 := by
  have hu := residue_kill 2 (by decide) (residue f 2 h)
  have hd : ℓ^(2-1)*(ℓ-1) ∣ common S ℓ n := by
    rw [show 2-1 = (1:ℕ) by rfl,pow_one,common]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  apply digit_eq.mp
  rw [map_pow,map_one]
  exact congrArg Units.val (power_raise hu hd)
lemma clean_of_record {f : GQ →* ℤ_[ℓ]} (hf : unram S f)
    (hχ : ∀ g h, toHom χ g = toHom χ h ↔ toZModPow k (f g) = toZModPow k (f h)) :
    clean S χ := by
  intro v hv A hA g hg
  change toHom χ g = 1
  rw [← map_one (toHom χ),hχ,hf v hv A hA g hg,map_one f]
lemma digits_power {f : GQ →* ℤ_[ℓ]} (t n : ℕ)
    (hχ : ∀ g h, toHom χ g = toHom χ h ↔
      toZModPow (k+1) (f g) = toZModPow (k+1) (f h))
    (hpow : toHom χ (g^taper S) = toHom χ ((h^t)^taper S)) :
    toZModPow k (f g ^ common S ℓ n) = toZModPow k ((f h ^ common S ℓ n)^t) := by
  have hd := lower ((hχ _ _).mp hpow) (Nat.le_succ k)
  simp only [map_pow] at hd
  rw [← pow_mul,mul_comm (common S ℓ n) t,pow_mul (f h) t,common]
  simp only [map_pow,pow_mul _ (taper S),hd]
theorem coherent (hℓ : ℓ ≠ 2) (hs : ratPlace hl.out ∈ S) (f u : GQ →* ℤ_[ℓ])
    (hf : Continuous f) (hu : Continuous u) (hfr : unram S f) (hur : unram S u)
    (a : ι → ℕ) (x : ι → GQ) (ha : ∀ i, (a i).Prime)
    (he : ∀ i, ratPlace (ha i) ∉ S) (hx : ∀ i, Arithmetic (a i) (x i)) (n : ℕ) :
    Coherent (fun i => f (x i)^common S ℓ n) (fun i => u (x i)^common S ℓ n) := by
  intro k
  obtain ⟨χ,hχ,hr⟩ := record hℓ f hf (k+1) (Nat.succ_pos _)
  obtain ⟨ψ,hψ,hr'⟩ := record hℓ u hu (k+1) (Nat.succ_pos _)
  obtain ⟨h,hh⟩ := generate hℓ hs χ ψ (clean_of_record hfr hχ) (clean_of_record hur hψ) hr hr'
  refine ⟨_,_,depth f h S n,depth u h S n,?_⟩
  intro i
  obtain ⟨t,ht,ht'⟩ := hh _ (ha i) (he i) (x i) (hx i)
  exact ⟨t,digits_power t n hχ ht,digits_power t n hψ ht'⟩
end GLPrime.ReciprocityLine
end
end

-- BigImage.Table
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
def DataAt (T : Table ℓ c k a) (χ : DirichletCharacter ℂ N) (p : ℕ) : Prop :=
  ∃ x y : T.E, IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
    T.arch x = a p ∧ T.arch y = χ p * (p:ℂ)^(k-1) ∧
    ∀ g : GQ, Arithmetic p g → (T.ρ g).trace = T.localMap x ∧ (T.ρ g).det = T.localMap y
lemma data (hf : OGP.Form N k χ a) (T : Table ℓ c k a) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], DataAt T χ p := by
  filter_upwards [T.primes] with p hp hfp
  obtain ⟨x,hx,he,hu,_⟩ := hp.2 1
  obtain ⟨z,hz,ha,hv,_⟩ := hp.2 2
  rw [pow_one] at he
  refine ⟨x,x*x-z,hx,(hx.mul hx).sub hz,he,?_,?_⟩
  · rw [map_sub,map_mul,he,ha,← power hf hfp.out]
    simp [H]
  intro g hg
  have ht : (T.ρ g).trace = T.localMap x := hu g hg
  refine ⟨ht,?_⟩
  rw [map_sub,map_mul,← ht,← hv g hg]
  simp [character,H]
lemma finite_bad (T : Table ℓ c k a) :
    ∃ S : Finset (FinPlace ℚ), ratPlace hl.out ∈ S ∧
      ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v →
        ∀ x ∈ inertiaGroup GQ A, T.ρ x = 1 := by
  let P := fun v : FinPlace ℚ => ∀ A : ClosurePlace, IsPlaceOver A v →
    ∀ x ∈ inertiaGroup GQ A, T.ρ x = 1
  have he : ∀ᶠ v : FinPlace ℚ in cofinite, P v := by
    filter_upwards [q_tends.eventually T.primes] with w hw A hA
    have : Fact w.q.Prime := ⟨prime_q w⟩
    exact hw.1 A hA.valuation_q_lt_one
  have h := eventually_cofinite.mp he
  refine ⟨insert (ratPlace hl.out) h.toFinset,mem_insert_self _ _,?_⟩
  intro v hv
  by_contra ht
  exact hv (mem_insert_of_mem (h.mem_toFinset.mpr ht))
lemma det_power (T : Table ℓ c k a) (h : DataAt T χ p)
    (hco : p.Coprime N) (hg : Arithmetic p g) :
    (T.ρ g).det ^ Nat.card (ZMod N)ˣ =
      (p:ℚ_[ℓ]) ^ ((k-1)*Nat.card (ZMod N)ˣ) := by
  obtain ⟨x,y,_,_,_,hy,he⟩ := h
  have hχ : χ p ^ Nat.card (ZMod N)ˣ = 1 := by
    have hu := (ZMod.isUnit_iff_coprime p N).mpr hco
    rw [← map_pow,show (p:ZMod N)^Nat.card (ZMod N)ˣ = 1 from
      congrArg Units.val (pow_card_eq_one' (x:=hu.unit)),map_one]
  have ht : y^Nat.card (ZMod N)ˣ = (p:T.E)^((k-1)*Nat.card (ZMod N)ˣ) := by
    apply T.arch.injective
    rw [map_pow,map_pow,map_natCast,hy,mul_pow,hχ,one_mul,pow_mul]
  rw [(he g hg).2,← map_pow,ht,map_pow,map_natCast]
end GLPrime.Projective
end
end

-- BigImage.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
lemma split (hℓ : ℓ ≠ 2) (h : Commuting ρ) (hr : Continuous ρ)
    (ho : OddLaw (t ρ) (d ρ) c)
    (hs : ratPlace hl.out ∈ S)
    (hu : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v →
        ∀ x ∈ inertiaGroup GQ A, ρ x = 1)
    (P : Fin 3 → ℕ) (G : Fin 3 → GQ) (hp : ∀ i, (P i).Prime)
    (he : ∀ i, ratPlace (hp i) ∉ S) (hg : ∀ i, Arithmetic (P i) (G i))
    (hm : 0 < m) (k : ℕ)
    (hd : ∀ i, (ρ (G i)).det ^ m = (P i:ℚ_[ℓ])^((k-1)*m)) :
    ∃ (n : ℕ) (Y : Fin 3 → ℤ_[ℓ]), 0 < n ∧
      (∀ i, (P i:ℚ_[ℓ])^((k-1)*n) = (ρ (G i)).det ^ n) ∧
      (∀ i, (Y i:ℚ_[ℓ]) = upper ho h (G i) ^ (2*n)) ∧
      Coherent (fun i => (P i:ℤ_[ℓ])^((k-1)*n)) Y := by
  obtain ⟨u,hc,hf⟩ := integral_char (d ρ) (det_cont hr)
  obtain ⟨z,hz,hi⟩ := integral_char (upper ho h) (upper_cont ho h hr)
  have hf' : unram S u := by
    intro v hv A hA x hx
    apply Subtype.ext
    rw [hf]
    change (ρ x).det = 1
    rw [hu v hv A hA x hx,Matrix.det_one]
  have hi' : unram S (z^2) := by
    intro v hv A hA x hx
    rw [MonoidHom.pow_apply]
    have hh : z x = 1 := by
      apply Subtype.ext
      rw [hi,upper_one ho h (hu v hv A hA x hx)]
      rfl
    rw [hh,one_pow]
  let n := common S ℓ m
  have ha := coherent hℓ hs u (z^2) hc (hz.pow 2) hf' hi' P G hp he hg m
  have hnm : m ∣ n := by
    dsimp [n,common]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ht (i) : (P i:ℚ_[ℓ])^((k-1)*n) = (ρ (G i)).det ^ n := by
    obtain ⟨a,he⟩ := hnm
    rw [he,← mul_assoc,pow_mul,pow_mul _ m,hd i]
  refine ⟨n,fun i => (z^2) (G i) ^ n,common_pos _ hm,ht,?_,?_⟩
  · intro i
    dsimp only
    rw [MonoidHom.pow_apply,PadicInt.coe_pow,PadicInt.coe_pow,hi,pow_mul]
  have hem : (fun i => (P i:ℤ_[ℓ])^((k-1)*n)) = (fun i => u (G i) ^ n) := by
    funext i
    apply Subtype.ext
    rw [PadicInt.coe_pow,PadicInt.coe_natCast,ht,PadicInt.coe_pow,hf]
    rfl
  rw [hem]
  exact ha
end GLPrime.Projective
end
end

-- BigImage.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
lemma upper_integral (T : Table ℓ c k a) (ho : OddLaw (t T.ρ) (d T.ρ) c)
    (h : Commuting T.ρ) (hu : DataAt T χ p) (hg : Arithmetic p g) :
    IsIntegral ℤ (upper ho h g) := by
  obtain ⟨x,y,hx,hy,_,_,hf⟩ := hu
  obtain ⟨h₁,h₂⟩ := upper_spec ho h g
  apply integral_root (v:=down c (t T.ρ) g)
  · rw [h₁,(hf g hg).1]
    exact hx.map T.localMap.toIntAlgHom
  · rw [h₂,(hf g hg).2]
    exact hy.map T.localMap.toIntAlgHom
lemma trio (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (ho : OddLaw (t T.ρ) (d T.ρ) c)
    (h : Commuting T.ρ) (hs : ratPlace hl.out ∈ S)
    (hu : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v →
        ∀ x ∈ inertiaGroup GQ A, T.ρ x = 1)
    (P : Fin 3 → ℕ) (G : Fin 3 → GQ) (hp : ∀ i, (P i).Prime)
    (he : ∀ i, ratPlace (hp i) ∉ S) (hg : ∀ i, Arithmetic (P i) (G i)) (hinj : Function.Injective P)
    (hd : ∀ i, DataAt T χ (P i)) (hm : ∀ i, (P i).Coprime N)
    (hw : Pair (P 0) k (a (P 0)) (χ (P 0) * (P 0:ℂ)^(k-1))) :
    IsIntegral ℤ (Q (T.ρ (G 0))) := by
  have : NeZero N := ⟨hf.level.ne'⟩
  obtain ⟨n,Y,hn,ht,hY,hcur⟩ := split hℓ h T.cont ho hs hu P G hp he hg
    (Nat.card_pos (α:=(ZMod N)ˣ)) k (fun i => det_power T (hd i) (hm i) (hg i))
  have hi (i) : IsIntegral ℤ (Y i:ℚ_[ℓ]) := by
    rw [hY]
    exact (upper_integral T ho h (hd i) (hg i)).pow _
  have hw' := hf.weight
  obtain ⟨L,i,j,hne,hmon⟩ := three hp hinj (Nat.mul_pos (by omega : 0 < k-1) hn) hi hcur
  obtain ⟨x,y,hx,hy,h₁,h₂,h₃⟩ := hd 0
  obtain ⟨hs₀,hm₀⟩ := upper_spec ho h (G 0)
  rw [ht,hY,← hm₀] at hmon
  rw [Q,← hs₀,← hm₀]
  rw [← h₁,← h₂] at hw
  exact pair_integral T.arch T.localMap hx hy (hp 0) hw' hw (hs₀.trans (h₃ _ (hg 0)).1)
    (hm₀.trans (h₃ _ (hg 0)).2) hn hne hmon
end GLPrime.Projective
end
end

-- BigImage.AtPrimes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
lemma three_primes (hp : p.Prime) (hg : Arithmetic p g) :
    ∃ (P : Fin 3 → ℕ) (G : Fin 3 → GQ), P 0 = p ∧ G 0 = g ∧
      Function.Injective P ∧ (∀ i, p ≤ P i) ∧ (∀ i, (P i).Prime) ∧ ∀ i, Arithmetic (P i) (G i) := by
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨r,hr,hr'⟩ := Nat.exists_infinite_primes (q+1)
  obtain ⟨u,hu⟩ := IndexSign.arithmetic_exists hq'
  obtain ⟨v,hv⟩ := IndexSign.arithmetic_exists hr'
  refine ⟨![p,q,r],![g,u,v],rfl,rfl,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · intro i
    fin_cases i <;> simp <;> omega
  · intro i
    fin_cases i <;> first | exact hp | exact hq' | exact hr'
  · intro i
    fin_cases i <;> first | exact hg | exact hu | exact hv
lemma excluded (S : Finset (FinPlace ℚ)) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ratPlace hp ∉ S := by
  filter_upwards [eventually_gt_atTop (S.sup FinPlace.q)] with p h hp hn
  exact h.not_ge ((q_ratPlace hp).symm.le.trans (Finset.le_sup hn))
theorem frobenius (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (hc : IsComplexConj c) (h : Commuting T.ρ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : GQ), Arithmetic p g → IsIntegral ℤ (Q (T.ρ g)) := by
  obtain ⟨S,hs,hu⟩ := finite_bad T
  have ho := odd (ρ:=T.ρ) (c:=c) (by rw [sq,hc.mul_self (K:=ℚ)]) T.odd
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((data hf T).and ((excluded S).and
    ((eventually_gt_atTop N).and (pure_pairs hf))))
  filter_upwards [eventually_ge_atTop M] with p hp hfp g hg
  obtain ⟨P,G,he,he',hi,hp',hP,hG⟩ := three_primes hfp.out hg
  have hv (i) := hM _ (hp.trans (hp' i))
  rw [← he']
  refine trio hℓ hf T ho h hs hu P G hP (fun i => (hv i).2.1 (hP i)) hG hi ?_ ?_ ?_
  · intro i
    have : Fact (P i).Prime := ⟨hP i⟩
    exact (hv i).1
  · exact fun i => (hP i).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf.level (hv i).2.2.1)
  · rw [he];exact (hM _ hp).2.2.2
end GLPrime.Projective
end
end

-- BigImage.Northcott
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
lemma cont_q (hr : Continuous ρ) : Continuous fun x => Q (ρ x) := by
  have ht : Continuous (t ρ) := Harmonic.continuous hr 1
  exact (ht.pow 2).div (det_cont hr) (fun x => det_ne ρ x)
theorem finite_range (hf : OGP.Form N k χ a) (T : Table ℓ c k a)
    (hi : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : GQ),
      Arithmetic p g → IsIntegral ℤ (Q (T.ρ g))) :
    (Set.range fun g => Q (T.ρ g)).Finite ∧ ¬UnboundedRatio T.ρ := by
  let s := {x : T.E | IsIntegral ℤ x ∧ ∀ φ : T.E →+* ℂ, ‖φ x‖ ≤ 4}
  have hs : s.Finite := NumberField.Embeddings.finite_of_norm_le T.E ℂ 4
  have hd : Dense {g | Q (T.ρ g) ∈ T.localMap '' s} := by
    apply dense_arithmetic
    filter_upwards [data hf T,pure_pairs hf,hi] with p h hq he hp g hg
    obtain ⟨x,y,_,_,hx,hy,ht⟩ := h
    obtain ⟨hm,hn⟩ := ht g hg
    have hu : T.localMap (x^2/y) = Q (T.ρ g) := by rw [Q,hm,hn,map_div₀,map_pow]
    refine ⟨x^2/y,⟨remove_int T.localMap (hu.symm ▸ he g hg),?_⟩,hu⟩
    intro φ
    obtain ⟨σ,hσ⟩ := move T.arch φ
    rw [← hσ,map_div₀,map_pow,hx,hy]
    exact bounded hq σ hp.out
  have hsub : Set.range (fun g => Q (T.ρ g)) ⊆ T.localMap '' s := by
    rintro _ ⟨g,rfl⟩
    exact ((hs.image T.localMap).isClosed.preimage (cont_q T.cont)).closure_subset_iff.mpr
      (Set.Subset.refl _) (hd g)
  refine ⟨(hs.image _).subset hsub,?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨x,hx,he⟩ := hsub ⟨g,rfl⟩
  dsimp only at he
  apply hg
  rw [← he]
  exact hx.1.map T.localMap.toIntAlgHom
theorem nonabelian (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (hc : IsComplexConj c) (hi : UnboundedRatio T.ρ) :
    ¬Commuting T.ρ :=
  fun h => (finite_range hf T (frobenius hℓ hf T hc h)).2 hi
end GLPrime.Projective
end
end

-- BigImage.Large
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
lemma large (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (hc : IsComplexConj c) (hn : ¬HolShift.HasCM a)
    (hi : UnboundedRatio T.ρ) (j : ℚ_[ℓ] →+* L) :
    ∃ U : (M₂ L)ˣ, Large (transport T.ρ j U) := by
  have ho : IsOpen {g | (T.ρ g).trace ≠ 0} :=
    isOpen_ne_fun (Harmonic.continuous T.cont 1) continuous_const
  obtain ⟨u,hu⟩ := hi
  exact exists_large (ρ:=T.ρ) (u:=u) j ho (nonabelian hℓ hf T hc ⟨u,hu⟩)
    (IndexSign.table_no_pair T hn) hu
theorem even_unbounded (hf : OGP.Form N k χ a) (T : Table ℓ c k a) (hk : Even k) :
    UnboundedRatio T.ρ := by
  refine angle T.arch T.localMap hf hk T.ρ T.cont ?_
  filter_upwards [data hf T] with p h hp
  obtain ⟨x,y,_,_,he⟩ := h
  exact ⟨x,y,he⟩
end GLPrime.Projective
end
end

end DeltaShadowAngles
