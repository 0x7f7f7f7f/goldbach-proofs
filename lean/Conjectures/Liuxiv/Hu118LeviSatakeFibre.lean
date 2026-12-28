import Mathlib

open scoped Pointwise

private theorem hu118ext {K B G : Type} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
    [Group G] [Finite G] (C : Subalgebra K B) (a : G → B →ₐ[K] B)
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g h x, a (g*h) x = a g (a h x))
    (hf : ∀ x, x ∈ C ↔ ∀ g, a g x = x) :
    (∀ φ : C →ₐ[K] K, ∃ f : B →ₐ[K] K, ∀ c : C, f c.val = φ c) ∧
    (∀ f p : B →ₐ[K] K, (∀ c : C, f c.val = p c.val) → ∃ g : G, ∀ x, f (a g x) = p x) := by
  classical
  letI : MulSemiringAction G B := {
    smul g x := a g x
    one_smul := h1
    mul_smul := hm
    smul_zero g := map_zero (a g)
    smul_add g := map_add (a g)
    smul_one g := map_one (a g)
    smul_mul g := map_mul (a g) }
  haveI : Algebra.IsInvariant C B G := ⟨fun x h => ⟨⟨x, (hf x).mpr h⟩, rfl⟩⟩
  haveI : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B G
  haveI : SMulCommClass G C B := ⟨fun g c x => by
    change a g (c.val * x) = c.val * a g x
    rw [map_mul, (hf c.val).mp c.property g]⟩
  constructor
  · intro φ
    haveI : (RingHom.ker φ).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective φ (fun t => ⟨algebraMap K C t, φ.commutes t⟩)
    obtain ⟨Q,hQ,hq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) (RingHom.ker φ)
    have he (c : C) : algebraMap C (B ⧸ Q) c = algebraMap K (B ⧸ Q) (φ c) := by
      have hc : c - algebraMap K C (φ c) ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, map_sub, φ.commutes, Algebra.algebraMap_self_apply, sub_self]
      rw [hq.over] at hc
      change (c.val - algebraMap K B (φ c)) ∈ Q at hc
      simpa only [map_sub, sub_eq_zero] using! (Ideal.Quotient.eq_zero_iff_mem.mpr hc)
    have hi : (algebraMap K (B ⧸ Q)).IsIntegral := by
      apply RingHom.IsIntegral.tower_top φ.toRingHom
      have ha : (algebraMap K (B ⧸ Q)).comp φ.toRingHom = algebraMap C (B ⧸ Q) :=
        RingHom.ext fun c => (he c).symm
      rw [ha]
      exact Algebra.IsIntegral.isIntegral
    let e := AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ Q))
      (IsAlgClosed.ringHom_bijective_of_isIntegral _ hi)
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K Q), fun c => ?_⟩
    change e.symm (algebraMap C (B ⧸ Q) c) = _
    rw [he]
    exact e.symm_apply_apply _
  · intro f p hp
    have hu : (RingHom.ker f).under C = (RingHom.ker p).under C := by
      ext c
      change f c.val = 0 ↔ p c.val = 0
      rw [hp c]
    haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
    haveI : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p
    obtain ⟨g,hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C B G _ _ hu
    refine ⟨g⁻¹, fun x => ?_⟩
    have ht : x - algebraMap K B (p x) ∈ RingHom.ker p := by
      rw [RingHom.mem_ker, map_sub, p.commutes, Algebra.algebraMap_self_apply, sub_self]
    rw [hg] at ht
    have hz := Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp ht
    change f (a g⁻¹ (x - algebraMap K B (p x))) = 0 at hz
    rwa [map_sub, AlgHom.commutes, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hz

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.Hu118LeviSatakeFibre : (∀ (K W : Type) [Field K] [IsAlgClosed K] [Group W] [Finite W] (r : ℕ),
  let X := Multiplicative (Fin r → ℤ)
  let A := MonoidAlgebra K X
  ∀ (ρ : W →* MulAut X) (U : Subgroup W) (H L : Subalgebra K A),
    let a := fun w : W => MonoidAlgebra.mapDomainAlgHom K K (ρ w).toMonoidHom
    (∀ p : A, p ∈ H ↔ ∀ w : W, a w p = p) →
    (∀ p : A, p ∈ L ↔ ∀ u : U, a u.val p = p) →
    ∀ χ : H →ₐ[K] K,
      let F := {ψ : L →ₐ[K] K // ∀ h : H, ∀ l : L, h.val = l.val → ψ l = χ h}
      ∃ t : X →* Kˣ,
        let S := {w : W | ∀ x : X, t (ρ w x) = t x}
        let ev := MonoidAlgebra.lift K K X ((Units.coeHom K).comp t)
        ∃ e : DoubleCoset.Quotient S (U : Set W) ≃ F,
          ∀ (w : W) (l : L),
            (e (Quotient.mk (DoubleCoset.setoid S (U : Set W)) w)).val l = ev (a w l.val)) := by
  intro K W _ _ _ _ r X A ρ U H L a hH hL χ F
  classical
  have h1 (x : A) : a 1 x = x := by
    dsimp only [a]
    rw [map_one]
    exact DFunLike.congr_fun (MonoidAlgebra.mapDomainAlgHom_id (R := K) (A := K) (M := X)) x
  have hm (g h : W) (x : A) : a (g*h) x = a g (a h x) := by
    dsimp only [a]
    rw [map_mul]
    exact DFunLike.congr_fun (MonoidAlgebra.mapDomainAlgHom_comp (R := K) (A := K)
      (ρ h).toMonoidHom (ρ g).toMonoidHom) x
  obtain ⟨exH,orbH⟩ := hu118ext H a h1 hm hH
  obtain ⟨exL,orbL⟩ := hu118ext L (fun u : U => a u.val) h1 (fun g h => hm g.val h.val) hL
  obtain ⟨f,hf⟩ := exH χ
  let t := (f.toMonoidHom.comp (MonoidAlgebra.of K X)).toHomUnits
  refine ⟨t,?_⟩
  intro S ev
  have hev : ev = f := (MonoidAlgebra.lift_unique' f).symm
  have hs (w : W) : w ∈ S ↔ ∀ x : A, f (a w x) = f x := by
    have ho (x : X) : a w (MonoidAlgebra.of K X x) = MonoidAlgebra.of K X (ρ w x) := by
      change MonoidAlgebra.mapDomain (ρ w) (MonoidAlgebra.single x (1:K)) = MonoidAlgebra.single (ρ w x) (1:K)
      rw [MonoidAlgebra.mapDomain_single]
    constructor
    · intro hw
      have h : f.comp (a w) = f := by
        apply (MonoidAlgebra.lift K K X).symm.injective
        apply MonoidHom.ext
        intro x
        change f (a w (MonoidAlgebra.of K X x)) = f (MonoidAlgebra.of K X x)
        rw [ho]
        exact congrArg Units.val (hw x)
      exact fun x => DFunLike.congr_fun h x
    · intro hw x
      apply Units.ext
      change f (MonoidAlgebra.of K X (ρ w x)) = f (MonoidAlgebra.of K X x)
      rw [← ho, hw]
  let T : Subgroup W := {
    carrier := S
    one_mem' := (hs 1).mpr (fun x => by rw [h1])
    mul_mem' := fun {x y} hx hy => (hs _).mpr (fun z => by rw [hm, (hs x).mp hx, (hs y).mp hy])
    inv_mem' := fun {x} hx => (hs _).mpr (fun z => by
      have hh := (hs x).mp hx (a x⁻¹ z)
      rw [← hm, mul_inv_cancel, h1] at hh
      exact hh.symm) }
  let E : W → F := fun w => ⟨(f.comp (a w)).comp L.val, fun h l he => by
    change f (a w l.val) = χ h
    rw [← he, (hH h.val).mp h.property w, hf]⟩
  have hrel (x y : W) : DoubleCoset.setoid S (U : Set W) x y ↔ E x = E y := by
    change DoubleCoset.setoid (T : Set W) (U : Set W) x y ↔ _
    rw [DoubleCoset.rel_iff (H := T) (K := U)]
    constructor
    · rintro ⟨s,hs',u,hu,rfl⟩
      apply Subtype.ext
      apply AlgHom.ext
      intro l
      change f (a x l.val) = f (a (s*x*u) l.val)
      have hfix : a u l.val = l.val := (hL l.val).mp l.property ⟨u,hu⟩
      rw [hm, hfix, hm, (hs s).mp hs']
    · intro he
      obtain ⟨u,hu⟩ := orbL (f.comp (a x)) (f.comp (a y))
        (fun l => congrArg (fun z : F => z.val l) he)
      refine ⟨y * (x*u.val)⁻¹,(hs _).mpr ?_,u.val,u.property,by group⟩
      intro z
      have hh := hu (a (x*u.val)⁻¹ z)
      change f (a x (a u.val (a (x*u.val)⁻¹ z))) = f (a y (a (x*u.val)⁻¹ z)) at hh
      rw [← hm, ← hm, mul_inv_cancel, h1] at hh
      rw [hm, ← hh]
  let e : DoubleCoset.Quotient S (U : Set W) → F := Quotient.lift E (fun x y => (hrel x y).mp)
  have hinj : Function.Injective e := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun x y he => Quotient.sound ((hrel x y).mpr he)
  have hsur : Function.Surjective e := by
    intro z
    obtain ⟨p,hp⟩ := exL z.val
    have hh (h : H) : f h.val = p h.val := by
      let l : L := ⟨h.val,(hL _).mpr (fun u => (hH _).mp h.property u.val)⟩
      exact (hf h).trans ((z.property h l rfl).symm.trans (hp l).symm)
    obtain ⟨w,hw⟩ := orbH f p hh
    refine ⟨Quotient.mk _ w,?_⟩
    change E w = z
    apply Subtype.ext
    apply AlgHom.ext
    intro l
    exact (hw l.val).trans (hp l)
  refine ⟨Equiv.ofBijective e ⟨hinj,hsur⟩,fun w l => ?_⟩
  rw [hev]
  rfl

