import Mathlib

theorem Conjectures.LanglandsBridges.EnlargedVertexAffineCancellation : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (h b u l c : ℤ → ℕ),
      let V := fun n : ℕ => Fin n → k
      let H := fun i => V (h i)
      let B := fun i => V (b i)
      let U := fun i => V (u i)
      let L := fun i => V (l i)
      let A := fun i => H i × U i
      let D := fun i => U i × L i
      let P := fun i => V (c i)
      let I := fun i => B i × L (i+1)
      ∀ (v : ∀ i, D i →ₗ[k] A i)
        (a : ∀ i, A i →ₗ[k] P i)
        (s : ∀ i, P i →ₗ[k] D (i+1))
        (g : ∀ i, P i →ₗ[k] I i)
        (q : ∀ i, I i →ₗ[k] L (i+1)),
        (∀ i x, v i (x,0) = (0,x)) →
        (∀ i, LinearMap.range (v i) = LinearMap.ker (a i) ∧
          LinearMap.range (a i) = LinearMap.ker (s i) ∧
          LinearMap.range (s i) = LinearMap.ker (v (i+1))) →
        (∀ i, Function.Bijective (fun x => q i (0,x))) →
        (∀ i x, q i (g i x) = (s i x).2) →
        let j := fun i => (a i).comp (LinearMap.inl k (H i) (U i))
        let f := fun i => (LinearMap.fst k (B i) (L (i+1))).comp ((g i).comp (j i))
        (∀ i, LinearMap.range (j i) = LinearMap.ker ((q i).comp (g i))) ∧
        (∀ i, ∀ y ∈ LinearMap.ker (g i), ∃ x ∈ LinearMap.ker (f i), j i x = y) ∧
        (∀ i, Nonempty
          ((↥(LinearMap.ker (g (i+1))) × (I i ⧸ LinearMap.range (g i))) ≃ₗ[k]
           (↥(LinearMap.ker (f (i+1))) × (B i ⧸ LinearMap.range (f i))))) ∧
        ∀ i, ∃ (r : (I i ⧸ LinearMap.range (g i)) →ₗ[k] ↥(LinearMap.ker (f (i+1))))
          (p : ↥(LinearMap.ker (f (i+1))) →ₗ[k] ↥(LinearMap.ker (g (i+1)))),
          Function.Surjective p ∧
          (∀ x, (p x).val = j (i+1) x.val) ∧
          LinearMap.range r = LinearMap.ker p ∧
          ∀ y : I i, (r ((LinearMap.range (g i)).mkQ y)).val = (v (i+1) (0, q i y)).1) := by
  classical
  intro k field char h b u l c V H B U L A D P I v a s g q hv ex bij hq j f
  have vv (i) (x : D i) : v i x = (0,x.1) + v i (0,x.2) := by
    rw [← hv, ← map_add]
    apply congrArg
    exact Prod.ext (add_zero x.1).symm (zero_add x.2).symm
  have az (i) (x : D i) : a i (v i x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← (ex i).1]
    exact ⟨x,rfl⟩
  have aa (i) (x : A i) : a i x = j i x.1 := by
    have hu := az i (x.2,0)
    rw [hv] at hu
    change _ = a i (x.1,0)
    rw [← add_zero (a i (x.1,0)), ← hu, ← map_add]
    apply congrArg
    exact Prod.ext (add_zero x.1).symm (zero_add x.2).symm
  have ja (i) : LinearMap.range (j i) = LinearMap.range (a i) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨(z,0),rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z.1,(aa i z).symm⟩
  have vs (i) (x : P i) : v (i+1) (s i x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← (ex i).2.2]
    exact ⟨x,rfl⟩
  have hj (i) : LinearMap.range (j i) = LinearMap.ker ((q i).comp (g i)) := by
    rw [ja, (ex i).2.1]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, hq]
    constructor
    · intro e
      rw [e]
      rfl
    · intro e
      have z := vs i x
      rw [vv, e, show ((0,0) : D (i+1)) = 0 from rfl, map_zero, add_zero] at z
      exact Prod.ext (congrArg Prod.snd z) e
  have ff (i) (x : H i) : x ∈ LinearMap.ker (f i) ↔ j i x ∈ LinearMap.ker (g i) := by
    change (g i (j i x)).1 = 0 ↔ g i (j i x) = 0
    constructor
    · intro hz
      have hz' : q i (g i (j i x)) = 0 := by
        change j i x ∈ LinearMap.ker ((q i).comp (g i))
        rw [← hj]
        exact ⟨x,rfl⟩
      suffices (g i (j i x)).2 = 0 from Prod.ext hz this
      apply (bij i).1
      change q i (0,_) = q i (0,0)
      rw [← hz, Prod.mk.eta,hz',hz]
      exact (map_zero (q i)).symm
    · intro e
      rw [e]
      rfl
  have sur (i) (y) (hy : y ∈ LinearMap.ker (g i)) :
      ∃ x ∈ LinearMap.ker (f i), j i x = y := by
    have hy' : y ∈ LinearMap.range (j i) := by
      rw [hj, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hy, map_zero]
    obtain ⟨x,rfl⟩ := hy'
    exact ⟨x,(ff i x).mpr hy,rfl⟩
  have kj (i) (x : H i) (hx : x ∈ LinearMap.ker (j i)) : x ∈ LinearMap.ker (f i) := by
    rw [ff, LinearMap.mem_ker.mp hx]
    exact zero_mem _
  let t := fun i => (j i).comp (LinearMap.ker (f i)).subtype
  have td (i) : Module.finrank k ↥(LinearMap.ker (g i)) + Module.finrank k ↥(LinearMap.ker (j i)) =
      Module.finrank k ↥(LinearMap.ker (f i)) := by
    have rt : LinearMap.range (t i) = LinearMap.ker (g i) := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact (ff i x.val).mp x.property
      · intro hy
        obtain ⟨x,hx,e⟩ := sur i y hy
        exact ⟨⟨x,hx⟩,e⟩
    let e := (LinearMap.ker (f i)).subtype.comp (LinearMap.ker (t i)).subtype
    have re : LinearMap.range e = LinearMap.ker (j i) := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩
        exact z.property
      · intro hx
        exact ⟨⟨⟨x,kj i x hx⟩,hx⟩,rfl⟩
    have ei : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext h)
    rw [← rt, ← re, LinearMap.finrank_range_of_inj ei]
    exact (t i).finrank_range_add_finrank_ker
  refine ⟨hj, sur, ?_, ?_⟩
  · intro i
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    rw [Module.finrank_prod, Module.finrank_prod]
    have U1 := td i
    have U2 := td (i+1)
    have U3 := (g i).range.finrank_quotient_add_finrank
    have U4 := (f i).range.finrank_quotient_add_finrank
    have U5 := (g i).finrank_range_add_finrank_ker
    have U6 := (f i).finrank_range_add_finrank_ker
    have U7 := (j i).finrank_range_add_finrank_ker
    have U8 := (j (i+1)).finrank_range_add_finrank_ker
    have U9 := (s i).finrank_range_add_finrank_ker
    have U10 := (v (i+1)).finrank_range_add_finrank_ker
    have U11 := (a (i+1)).finrank_range_add_finrank_ker
    rw [← (ex i).2.1, ← ja i, (ex i).2.2] at U9
    rw [(ex (i+1)).1] at U10
    rw [← ja] at U11
    change _ = Module.finrank k (B i × L (i+1)) at U3
    change _ = Module.finrank k (U (i+1) × L (i+1)) at U10
    change _ = Module.finrank k (H (i+1) × U (i+1)) at U11
    rw [Module.finrank_prod] at U3 U10 U11
    omega
  · intro i
    let w := (LinearMap.fst k (H (i+1)) (U (i+1))).comp
      ((v (i+1)).comp ((LinearMap.inr k (U (i+1)) (L (i+1))).comp (q i)))
    have wk (x : I i) : w x ∈ LinearMap.ker (j (i+1)) := by
      change j (i+1) (v (i+1) (0,q i x)).1 = 0
      rw [← aa, az]
    let d := w.codRestrict (LinearMap.ker (f (i+1))) (fun x => kj _ _ (wk x))
    have wd : LinearMap.range (g i) ≤ LinearMap.ker d := by
      rintro _ ⟨x,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change (v (i+1) (0, q i (g i x))).1 = 0
      rw [hq]
      have z := vs i x
      rw [vv] at z
      exact (zero_add _).symm.trans (congrArg Prod.fst z)
    let p := (t (i+1)).codRestrict (LinearMap.ker (g (i+1)))
      (fun x => (ff (i+1) x.val).mp x.property)
    let r := (LinearMap.range (g i)).liftQ d wd
    refine ⟨r,p,?_, fun x => rfl,?_,fun y => rfl⟩
    · intro y
      obtain ⟨x,hx,e⟩ := sur _ _ y.property
      exact ⟨⟨x,hx⟩,Subtype.ext e⟩
    · ext z
      constructor
      · rintro ⟨y,rfl⟩
        obtain ⟨x,rfl⟩ := (LinearMap.range (g i)).mkQ_surjective y
        exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp (wk x)))
      · intro hz
        have e : (z.val, (0 : U (i+1))) ∈ LinearMap.ker (a (i+1)) :=
          LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hz))
        rw [← (ex (i+1)).1] at e
        obtain ⟨y,hy⟩ := e
        obtain ⟨x,hx⟩ := (bij i).2 y.2
        refine ⟨(LinearMap.range (g i)).mkQ (0,x),Subtype.ext ?_⟩
        change (v (i+1) (0, q i (0,x))).1 = z.val
        rw [show q i (0,x) = y.2 from hx]
        rw [vv] at hy
        exact (zero_add _).symm.trans (congrArg Prod.fst hy)
