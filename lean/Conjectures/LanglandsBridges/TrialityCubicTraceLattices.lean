import Mathlib

section
namespace TrialLattice

variable {A L J : Type*} [CommRing A] [CommRing L] [Algebra A L]

theorem regular (x y : A) (B P : Submodule A L) (v : J → L → WithTop ℤ)
    (hx : IsUnit (algebraMap A L x))
    (hB : ∀ z, z ∈ B ↔ ∀ j, 0 ≤ v j z)
    (hv : ∀ j z w, v j (z*w) = v j z + v j w)
    (hxy : ∀ j, v j (algebraMap A L x) = 0 ∨ v j (algebraMap A L y) = 0)
    (hp : P ≤ B) (hs : ∀ z ∈ B, algebraMap A L x * z ∈ P → z ∈ P) :
    Function.Injective (fun a : P => x • a) ∧
    ∀ a b : P, x • a = y • b → ∃ t : P, b = x • t := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply hx.mul_left_cancel
    simpa only [Submodule.coe_smul_of_tower, Algebra.smul_def] using
      congrArg (fun z : P => (z : L)) h
  intro a b h
  obtain ⟨t,ht⟩ := (show algebraMap A L x ∣ (b : L) from hx.dvd)
  have ha : (a : L) = algebraMap A L y * t := by
    apply hx.mul_left_cancel
    rw [mul_left_comm (algebraMap A L x), ← ht]
    simpa only [Submodule.coe_smul_of_tower, Algebra.smul_def] using
      congrArg (fun z : P => (z : L)) h
  have hb := (hB t).mpr (fun j => by
    rcases hxy j with h0|h0
    · have h1 := (hB _).mp (hp b.property) j
      rwa [ht, hv, h0, zero_add] at h1
    · have h1 := (hB _).mp (hp a.property) j
      rwa [ha, hv, h0, zero_add] at h1)
  refine ⟨⟨t, hs t hb (ht ▸ b.property)⟩, ?_⟩
  apply Subtype.ext
  simpa only [Submodule.coe_smul_of_tower, Algebra.smul_def] using ht

theorem bound (e m : ℕ) (w : WithTop ℤ)
    (hw : ((if m = 0 then (0 : ℤ) else 1 - (e : ℤ)) : WithTop ℤ) ≤ w) :
    ((↑(if m = 0 then 0 else e * (m-1) + 1) : ℤ) : WithTop ℤ) ≤
      ((↑(e*m) : ℤ) : WithTop ℤ) + w := by
  refine le_trans ?_ (add_le_add_right hw _)
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
      Nat.cast_mul, Nat.cast_succ]
    change (↑((e : ℤ)*m+1) : WithTop ℤ) ≤ ↑((e : ℤ)*((m : ℤ)+1)+(1-e))
    apply WithTop.coe_le_coe.mpr
    exact le_of_eq (by ring)

end TrialLattice
end

section
namespace TrialLattice

open TensorProduct IsLocalRing

theorem free {A E : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup E] [Module A E] [Module.Finite A E] (x y : A)
    (hm : IsLocalRing.maximalIdeal A = Ideal.span {x,y})
    (hx : Function.Injective (fun a : E => x • a))
    (hy : ∀ a b : E, x • a = y • b → ∃ t : E, b = x • t) :
    Module.Free A E := by
  let I := maximalIdeal A
  let X : I := ⟨x, by rw [show I = Ideal.span {x,y} from hm]; exact Ideal.subset_span (by simp)⟩
  let Y : I := ⟨y, by rw [show I = Ideal.span {x,y} from hm]; exact Ideal.subset_span (by simp)⟩
  have decomp (z : I ⊗[A] E) : ∃ a b : E, z = X ⊗ₜ[A] a + Y ⊗ₜ[A] b := by
    induction z using TensorProduct.inductionOn with

    | tmul r e =>
      have hr : r.val ∈ Ideal.span {x,y} := hm ▸ r.property
      obtain ⟨u,v,huv⟩ := Ideal.mem_span_pair.mp hr
      have h : r = u • X + v • Y := Subtype.ext huv.symm
      exact ⟨u • e, v • e, by rw [h, add_tmul, smul_tmul, smul_tmul]⟩
    | add z w hz hw =>
      obtain ⟨a,b,rfl⟩ := hz
      obtain ⟨c,d,rfl⟩ := hw
      exact ⟨a+c, b+d, by rw [tmul_add, tmul_add]; abel⟩
  have : Module.FinitePresentation A E := Module.finitePresentation_of_finite A E
  apply Module.free_of_maximalIdeal_rTensor_injective
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a,b,rfl⟩ := decomp z
  have hab : x • a + y • b = 0 := by
    have h := congrArg (TensorProduct.lid A E) hz
    simpa [X,Y] using h
  have hneg : x • (-a) = y • b := by
    rw [smul_neg, eq_comm]
    exact eq_neg_of_add_eq_zero_right hab
  obtain ⟨t,rfl⟩ := hy (-a) b hneg
  have ha : -a = y • t := hx (hneg.trans (smul_comm y x t))
  rw [neg_eq_iff_eq_neg.mp ha, tmul_neg, ← smul_tmul, ← smul_tmul]
  have hxy : y • X = x • Y := Subtype.ext (mul_comm y x)
  rw [hxy, neg_add_cancel]

end TrialLattice
end

section
namespace TrialLattice

theorem flat {R L : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup L] [Module R L] (p : R) (_hp : p ≠ 0)
    (hpow : ∀ b : R, b ≠ 0 → ∃ (a : ℕ) (u : R), IsUnit u ∧ b = p^a * u)
    (P Q : Submodule R L) (hPQ : P ≤ Q) (hs : ∀ z ∈ Q, p • z ∈ P → z ∈ P) :
    ∀ (N : Type*) [AddCommGroup N] [Module R N],
      Function.Injective (TensorProduct.map (Submodule.inclusion hPQ)
        (LinearMap.id : N →ₗ[R] N)) := by
  have hs' (a : ℕ) (z : L) (hz : z ∈ Q) (hm : p^a • z ∈ P) : z ∈ P := by
    induction a with
    | zero => simpa using hm
    | succ a ih =>
      rw [pow_succ', mul_smul] at hm
      exact ih (hs _ (Q.smul_mem _ hz) hm)
  let j := Submodule.inclusion hPQ
  let S := LinearMap.range j
  have hmem (x : Q) : x ∈ S ↔ x.val ∈ P := by
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · exact fun h => ⟨⟨x.val,h⟩, rfl⟩
  have ht : Module.IsTorsionFree R (Q ⧸ S) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro b x hx
    by_cases hb : b = 0
    · exact Or.inl hb
    right
    obtain ⟨y, rfl⟩ := S.mkQ_surjective x
    rw [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ, hmem] at hx
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, hmem]
    change b • y.val ∈ P at hx
    obtain ⟨a, u, hu, he⟩ := hpow b hb
    rw [he, mul_smul] at hx
    have hm := hs' a _ (Q.smul_mem u y.property) hx
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    simpa only [← mul_smul, hv, one_smul] using P.smul_mem v hm
  have : Module.Flat R (Q ⧸ S) :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp ht)
  have hex : Function.Exact j S.mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  intro N _ _
  exact (j.lTensor_inj_iff_rTensor_inj N).mp
    (LinearMap.lTensor_injective_of_exact_of_flat S.mkQ S.mkQ_surjective j
      (Submodule.inclusion_injective hPQ) hex N)

end TrialLattice
end

section
namespace TrialLattice

theorem trace_sat {A L : Type*} [CommRing A] [IsDomain A] [CommRing L] [Algebra A L]
    (x d : A) (K C M : Submodule A L) (tr : L →ₗ[A] L) :
    let i := algebraMap A L
    let dual := fun z : L => z ∈ K ∧ ∀ c, (c ∈ C → tr (z*c) ∈ Set.range i)
    Function.Injective i → IsUnit (i x) → IsUnit (i d) →
    (∀ a b : A, (x*a = d*b → ∃ t, a = d*t)) →
    (∀ z, (i x * z ∈ K → z ∈ K)) →
    (∀ z, (z ∈ C → dual z)) →
    (∀ z, (z ∈ M ↔ ∃ w, dual w ∧ z = i d * w)) →
    ∀ z ∈ C, i x * z ∈ M → z ∈ M := by
  intro i dual hi _hx hd hdiv hK hC hM z hz hMZ
  obtain ⟨u,hu,he⟩ := (hM _).mp hMZ
  obtain ⟨w,hw⟩ := (show i d ∣ z from hd.dvd)
  have hu' : i x * w = u := by
    apply hd.mul_right_inj.mp
    rw [mul_left_comm, ← hw, he]
  have hlin (a : A) (y c : L) : tr ((i a * y) * c) = i a * tr (y*c) := by
    rw [mul_assoc]
    simpa only [Algebra.smul_def] using tr.map_smul a (y*c)
  refine (hM z).mpr ⟨w,⟨hK w (by rw [hu']; exact hu.1),?_⟩,hw⟩
  intro c hc
  obtain ⟨a,ha⟩ := (hC z hz).2 c hc
  obtain ⟨b,hb⟩ := hu.2 c hc
  have hab : x*a = d*b := hi (by
    rw [map_mul,map_mul,ha,hb,← hlin,← hlin,he])
  obtain ⟨t,ht⟩ := hdiv a b hab
  refine ⟨t,hd.mul_right_inj.mp ?_⟩
  rw [← map_mul,← ht,ha,hw,hlin]

end TrialLattice
end

theorem Conjectures.LanglandsBridges.TrialityCubicTraceLattices : (by
  classical
  exact
    ∀ (R A L J : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (ha : IsDomain A)
      [CommRing L] [Algebra R A] [Algebra A L] [Algebra R L]
      [IsScalarTower R A L] (p : R) (y d : A)
      (B K C M U : Submodule A L) (tr : L →ₗ[A] L)
      (v : J → L → WithTop ℤ) (e m : J → ℕ),
      letI : IsDomain A := ha
      let x := algebraMap R A p
      let i := algebraMap A L
      let dual := fun z : L => z ∈ K ∧ ∀ c, (c ∈ C → tr (z*c) ∈ Set.range i)
      let ram := fun j => if m j = 0 then 0 else e j * (m j - 1) + 1
      let stable := fun P Q : Submodule A L =>
        ∃ h : P.restrictScalars R ≤ Q.restrictScalars R,
          ∀ (N : Type*) [AddCommGroup N] [Module R N],
            Function.Injective (TensorProduct.map (Submodule.inclusion h)
              (LinearMap.id : N →ₗ[R] N))
      p ≠ 0 → (∀ b : R, (b ≠ 0 → ∃ (a : ℕ) (u : R), IsUnit u ∧ b = p^a * u)) →
      IsLocalRing.maximalIdeal A = Ideal.span {x,y} →
      Function.Injective i → IsUnit (i x) → IsUnit (i d) →
      (∀ a b : A, (x*a = d*b → ∃ t, a = d*t)) →
      (∃ s : Finset L, B ≤ Submodule.span A (s : Set L)) →
      (∀ z, (z ∈ B ↔ ∀ j, 0 ≤ v j z)) →
      (∀ j z w, v j (z*w) = v j z + v j w) →
      (∀ j, 0 < e j ∧ (v j (i x) = 0 ∨ v j (i y) = 0) ∧
        (v j (i x) = 0 ∨ m j = 0) ∧
        v j (i d) = ((↑(e j * m j) : ℤ) : WithTop ℤ)) →
      (∀ z, (i x * z ∈ K → z ∈ K)) → (∀ z, (i d * z ∈ K → z ∈ K)) →
      C = B ⊓ K →
      (∀ z, (z ∈ C → dual z)) →
      (∀ z, (dual z → ∀ j, ((if m j = 0 then (0 : ℤ) else 1 - (e j : ℤ)) : WithTop ℤ) ≤ v j z)) →
      (∀ z, (z ∈ M ↔ ∃ w, dual w ∧ z = i d * w)) →
      (∀ z, (z ∈ U ↔ ∃ w, w ∈ C ∧ z = i d * w)) →
      Module.Finite A ↥B ∧ Module.Free A ↥B ∧
      Module.Finite A ↥C ∧ Module.Free A ↥C ∧
      U ≤ M ∧ M ≤ C ∧
      (∀ z, (z ∈ M → ∀ j, ((ram j : ℤ) : WithTop ℤ) ≤ v j z)) ∧
      stable U M ∧ stable M C) := by
  classical
  intro R A L J _ _ _ _ _ _ ha _ _ _ _ _ p y d B K C M U tr v e m
  intro x i dual ram stable hp hpow hm hi hx hd hdiv hf hB hv hj hK _hdK hCK
    hC hdual hM hU
  obtain ⟨s,hs⟩ := hf
  have hCB : C ≤ B := by rw [hCK]; exact inf_le_left
  have hCK' (z : L) : z ∈ C ↔ z ∈ B ∧ z ∈ K := by rw [hCK]; rfl
  have hxy (j : J) : v j (i x) = 0 ∨ v j (i y) = 0 := (hj j).2.1
  have hfg := (Submodule.fg_span s.finite_toSet (R := A)).of_le hs
  have fb : Module.Finite A ↥B := .of_fg hfg
  have fc : Module.Finite A ↥C := .of_fg (hfg.of_le hCB)
  obtain ⟨hxB,hyB⟩ := TrialLattice.regular x y B B v hx hB hv hxy le_rfl
    (fun _ hz _ => hz)
  obtain ⟨hxC,hyC⟩ := TrialLattice.regular x y B C v hx hB hv hxy hCB
    (fun z hz h => (hCK' _).mpr ⟨hz,hK z ((hCK' _).mp h).2⟩)
  have um : U ≤ M := by
    intro z hz
    obtain ⟨w,hw,he⟩ := (hU z).mp hz
    exact (hM z).mpr ⟨w,hC w hw,he⟩
  have hr (z : L) (hz : z ∈ M) (j : J) : ((ram j : ℤ) : WithTop ℤ) ≤ v j z := by
    obtain ⟨w,hw,he⟩ := (hM z).mp hz
    rw [he,hv,(hj j).2.2.2]
    exact TrialLattice.bound (e j) (m j) (v j w) (hdual w hw j)
  have mc : M ≤ C := by
    intro z hz
    refine (hCK' z).mpr ⟨(hB z).mpr (fun j => le_trans ?_ (hr z hz j)),?_⟩
    · exact_mod_cast (Nat.zero_le (ram j))
    · obtain ⟨w,hw,he⟩ := (hM z).mp hz
      rw [he]
      exact (show i d * w ∈ K from by
        simpa only [Algebra.smul_def] using K.smul_mem d hw.1)
  have ps (z : L) : p • z = i x * z := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A L]
  refine ⟨fb,TrialLattice.free x y hm hxB hyB,fc,TrialLattice.free x y hm hxC hyC,
    um,mc,hr,⟨um,TrialLattice.flat p hp hpow _ _ _ ?_⟩,
    ⟨mc,TrialLattice.flat p hp hpow _ _ _ ?_⟩⟩
  · intro z hz hu
    rw [ps] at hu
    obtain ⟨w,hw,he⟩ := (hM z).mp hz
    obtain ⟨u,hc,he'⟩ := (hU _).mp hu
    have hwx : i x * w = u := hd.mul_left_cancel (by rw [mul_left_comm,← he,he'])
    refine (hU z).mpr ⟨w,(hCK' _).mpr ⟨(hB w).mpr ?_,hw.1⟩,he⟩
    intro j
    rcases (hj j).2.2.1 with h|h
    · have ht := (hB u).mp (hCB hc) j
      rwa [← hwx,hv,h,zero_add] at ht
    · simpa only [h,ite_true,WithTop.coe_zero] using hdual w hw j
  · intro z hz h
    rw [ps] at h
    exact TrialLattice.trace_sat x d K C M tr hi hx hd hdiv hK hC hM z hz h
