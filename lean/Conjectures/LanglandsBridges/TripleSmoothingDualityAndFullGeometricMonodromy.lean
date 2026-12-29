import Mathlib

private theorem algebra_part :
    (∀ (R : Type) [CommRing R] (t : R),
      let change := fun x : R × R => (x.2, x.2-x.1)
      let undo := fun x : R × R => (x.1-x.2,x.1)
      (∀ x, undo (change x) = x ∧ change (undo x) = x ∧
        (change x).1 * (change x).2 - t = x.2 ^ 2 - x.1 * x.2 - t) ∧
      (∀ d u : R, ((u*(u-d) = t ∧ 2*u-d = 0 ∧ -u = 0) ↔
        t = 0 ∧ u = 0 ∧ d = 0)) ∧
      ∀ (D : Type) [CommRing D] [Algebra R D] (u : D) (d : R),
        let i := algebraMap R D
        u*(u-i d) = i t →
        (∀ x : D, ∃! z : R × R, x = i z.1 + i z.2 * u) →
        ∃! L : Module.Dual R D,
          L 1 = 0 ∧ L u = 1 ∧
          (∀ f : Module.Dual R D, ∃! a : D, ∀ x : D, f x = L (a*x)) ∧
          (t = 0 → Function.Injective (fun x : R => d*x) →
            ∀ j : D →ₐ[R] (R × R), (j u = (d,0) →
              (∀ x, d * L x = (j x).1 - (j x).2) ∧
              (∀ a b : R, ((∃ x, ∀ y, d * L (x*y) =
                a * (j y).1 + b * (j y).2) ↔ d ∣ a + b))))) := by
  classical
  intro R _ t change undo
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩
    dsimp [change,undo]
    constructor
    · simp
    constructor
    · simp
    ring
  · intro d u
    constructor
    · rintro ⟨h,h',hu⟩
      have : u = 0 := neg_eq_zero.mp hu
      subst u
      simp at h h'
      exact ⟨h.symm,rfl,h'⟩
    · rintro ⟨rfl,rfl,rfl⟩
      simp
  intro D _ _ u d i hu hb
  let F : R × R →ₗ[R] D :=
    { toFun := fun z => i z.1 + i z.2 * u
      map_add' := by intro x y; simp [i,add_mul]; ring
      map_smul' := by intro c x; simp [i,Algebra.smul_def]; ring }
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      exact (hb (F x)).unique (show F x = F x from rfl) h
    · intro x
      obtain ⟨z,h,_⟩ := hb x
      exact ⟨z,h.symm⟩
  let e := LinearEquiv.ofBijective F hF
  let L : Module.Dual R D := (LinearMap.snd R R R).comp e.symm.toLinearMap
  have hL (x y : R) : L (i x + i y * u) = y :=
    congrArg Prod.snd (e.symm_apply_apply (x,y))
  have h1 : L 1 = 0 := by simpa using hL 1 0
  have h2 : L u = 1 := by simpa using hL 0 1
  have lin (f : Module.Dual R D) (x y : R) : f (i x + i y * u) = x*f 1 + y*f u := by
    rw [show i x + i y * u = x • (1:D) + y • u by simp [Algebra.smul_def,i],map_add,map_smul,map_smul]; rfl
  have mul (x y : R) : L ((i x + i y * u)*u) = x+y*d := by
    have he : (i x + i y * u)*u = i (y*t) + i (x+y*d)*u := by
      rw [map_mul,map_add,map_mul,← hu]; ring
    rw [he,hL]
  refine ⟨L,⟨h1,h2,?_,?_⟩,?_⟩
  · intro f
    let a := i (f u - f 1*d) + i (f 1)*u
    have ha : L a = f 1 := hL _ _
    have hau : L (a*u) = f u := by unfold a; rw [mul]; ring
    refine ⟨a,?_,?_⟩
    · intro x
      obtain ⟨⟨r,s⟩,rfl,_⟩ := hb x
      change f (i r + i s*u) = L (a*(i r + i s*u))
      rw [lin,show a*(i r + i s*u) = r • a + s • (a*u) by
        simp only [Algebra.smul_def,i]; ring,map_add,map_smul,map_smul,ha,hau]
      rfl
    · intro x hx
      obtain ⟨⟨r,s⟩,rfl,_⟩ := hb x
      have hh : f 1 = s := by simpa only [mul_one,hL] using hx 1
      have hh' : f u = r+s*d := by simpa only [mul] using hx u
      change i r + i s*u = _
      unfold a
      rw [hh',hh,add_sub_cancel_right]
  · intro _ _ j hj
    have he (x : D) : d * L x = (j x).1 - (j x).2 := by
      obtain ⟨⟨r,s⟩,rfl,_⟩ := hb x
      change d * L (i r + i s*u) = (j (i r + i s*u)).1 - (j (i r + i s*u)).2
      rw [hL,map_add,map_mul,hj]
      simp [i,AlgHom.commutes,Prod.algebraMap_apply]
      ring
    refine ⟨he,?_⟩
    intro a b
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨L x,?_⟩
      simpa using (hx 1).symm
    · rintro ⟨c,hc⟩
      refine ⟨i (-b) + i c*u,fun y => ?_⟩
      rw [he,map_mul,map_add,map_mul,hj]
      simp [i,AlgHom.commutes,Prod.algebraMap_apply]
      linear_combination -(j y).1 * hc
  · rintro f ⟨hf,hg,_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨⟨r,s⟩,rfl,_⟩ := hb x
    change f (i r + i s*u) = L (i r + i s*u)
    rw [lin,hL,hf,hg,mul_zero,zero_add,mul_one]

private theorem group_part :
    (∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [CompactSpace Q] [TotallyDisconnectedSpace Q] [T2Space Q]
      (M N V : Subgroup Q) (F : Q) (r s : ℕ),
      IsClosed (M : Set Q) → IsClosed (N : Set Q) → IsClosed (V : Set Q) →
      N.Normal → Nat.Coprime r s →
      (∀ (G : Type) [Group G] [Finite G] (π : Q →* G),
        (Function.Surjective π → IsOpen (π.ker : Set Q) →
          V.map π ≤ N.map π ∧ (V.map π).index ≤ (N.map π).index ∧
          ∃ (C : Type) (_ : Group C) (_ : Finite C) (p : G →* C),
            let a := p (π F)
            let edge := fun x y : Fin 3 × C =>
              (x.1 = 0 ∧ y.1 = 1 ∧ y.2 = x.2) ∨
              (x.1 = 1 ∧ y.1 = 2 ∧
                (y.2 = x.2 ∨ y.2 = a^r*x.2 ∨ y.2 = a^s*x.2))
            Function.Surjective p ∧ p.ker = N.map π ∧
            (∀ x : C, ∃ z : ℤ, x = a^z) ∧
            (M.map π).index ≤ Nat.card
              (Set.range fun x => {y | Relation.EqvGen edge x y}))) →
      V = N ∧ M = ⊤ ∧
      (∀ (G : Type) [Group G] [Finite G] (π : Q →* G),
        (Function.Surjective π → IsOpen (π.ker : Set Q) →
          ∀ x y : G, ∃ z ∈ M, π z * x = y))) := by
  classical
  intro Q _ _ _ _ _ _ M N V F r s hm hn hv _ hrs hq
  have hfin (G : Type) [Group G] [Finite G] (π : Q →* G)
      (hsur : Function.Surjective π) (hop : IsOpen (π.ker : Set Q)) :
      V.map π = N.map π ∧ M.map π = ⊤ := by
    obtain ⟨hle,hidx,C,cg,cf,p,hp⟩ := hq G π hsur hop
    let a := p (π F)
    let edge := fun x y : Fin 3 × C =>
      (x.1 = 0 ∧ y.1 = 1 ∧ y.2 = x.2) ∨
      (x.1 = 1 ∧ y.1 = 2 ∧
        (y.2 = x.2 ∨ y.2 = a^r*x.2 ∨ y.2 = a^s*x.2))
    obtain ⟨_,_,hgen,hbound⟩ := hp
    refine ⟨hle.eq_or_lt.resolve_right (fun hlt => (Subgroup.index_strictAnti hlt).not_ge hidx), ?_⟩
    let R := Relation.EqvGen edge
    let D : Subgroup C := {
      carrier := {c | ∀ x : C, R (1,x) (1,c*x)}
      one_mem' := by intro x; rw [one_mul]; exact .refl _
      mul_mem' := by
        intro x y hx hy z
        rw [mul_assoc]
        exact .trans _ _ _ (hy z) (hx (y*z))
      inv_mem' := by
        intro x hx y
        have hh := hx (x⁻¹*y)
        rw [mul_inv_cancel_left] at hh
        exact .symm _ _ hh }
    have hstep (u : C) (hu : u = a^r ∨ u = a^s) : u ∈ D := by
      intro x
      refine Relation.EqvGen.trans _ (2,u*x) _ (.rel _ _ (.inr ⟨rfl,rfl,.inr ?_⟩))
        (.symm _ _ (.rel _ _ (.inr ⟨rfl,rfl,.inl rfl⟩)))
      exact hu.imp (fun h => congrArg (· * x) h) (fun h => congrArg (· * x) h)
    have ha : a ∈ D := by
      have hbez := Nat.gcd_eq_gcd_ab r s
      rw [hrs.gcd_eq_one, Nat.cast_one] at hbez
      have hh := D.mul_mem (D.zpow_mem (hstep _ (.inl rfl)) (Nat.gcdA r s))
        (D.zpow_mem (hstep _ (.inr rfl)) (Nat.gcdB r s))
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez,zpow_one] at hh
      exact hh
    have reach (z : Fin 3 × C) : R (1,1) z := by
      obtain ⟨i,x⟩ := z
      have hh : x ∈ D := by
        obtain ⟨k,hk⟩ := hgen x
        rw [hk]
        exact D.zpow_mem ha k
      have h1 := hh 1
      rw [mul_one] at h1
      refine Relation.EqvGen.trans _ _ _ h1 ?_
      fin_cases i
      · exact .symm _ _ (.rel _ _ (.inl ⟨rfl,rfl,rfl⟩))
      · exact .refl _
      · exact .rel _ _ (.inr ⟨rfl,rfl,.inl rfl⟩)
    have eqall (x y : Fin 3 × C) : R x y :=
      .trans _ _ _ (.symm _ _ (reach x)) (reach y)
    let f := fun x => {y | R x y}
    have hsub : Subsingleton (Set.range f) := by
      constructor
      rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
      apply Subtype.ext
      exact Set.ext fun z => iff_of_true (eqall x z) (eqall y z)
    have hcard : Nat.card (Set.range f) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hsub,⟨⟨_,(1,1),rfl⟩⟩⟩
    change (M.map π).index ≤ Nat.card (Set.range f) at hbound
    rw [hcard] at hbound
    exact Subgroup.index_eq_one.mp (Nat.le_antisymm hbound (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite))
  have recov (A B : Subgroup Q) (hb : IsClosed (B : Set Q))
      (hh : ∀ (G : Type) [Group G] [Finite G] (π : Q →* G), Function.Surjective π →
        IsOpen (π.ker : Set Q) → A.map π ≤ B.map π) : A ≤ B := by
    intro x hx
    by_contra h
    let U := (fun y : Q => x*y) ⁻¹' (B : Set Q)ᶜ
    have hopen : IsOpen U := hb.isOpen_compl.preimage (continuous_const.mul continuous_id)
    have hu : 1 ∈ U := by simpa [U] using h
    obtain ⟨L,hL⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hu
    let π := QuotientGroup.mk' L.toSubgroup
    have hker : π.ker = L.toSubgroup := QuotientGroup.ker_mk' _
    have ho : IsOpen (π.ker : Set Q) := by rw [hker]; exact L.isOpen
    have : Finite (Q ⧸ L.toSubgroup) := L.toSubgroup.quotient_finite_of_isOpen L.isOpen
    obtain ⟨y,hy,hxy⟩ := hh _ π (QuotientGroup.mk'_surjective _) ho
      (show π x ∈ A.map π from ⟨x,hx,rfl⟩)
    have hh1 : x⁻¹*y ∈ π.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hxy,inv_mul_cancel]
    rw [hker] at hh1
    have ht := hL hh1
    change x * (x⁻¹*y) ∉ B at ht
    rw [mul_inv_cancel_left] at ht
    exact ht hy
  have htop : M = ⊤ := top_unique (recov ⊤ M hm (by
    intro G _ _ π hsur hop
    rw [(hfin G π hsur hop).2]
    exact le_top))
  refine ⟨le_antisymm (recov V N hn ?_) (recov N V hv ?_), htop, ?_⟩
  · intro G _ _ π hsur hop
    exact (hfin G π hsur hop).1.le
  · intro G _ _ π hsur hop
    exact (hfin G π hsur hop).1.ge
  · intro G _ _ π hsur _ x y
    obtain ⟨z,hz⟩ := hsur (y*x⁻¹)
    exact ⟨z,by rw [htop]; exact Subgroup.mem_top z,by rw [hz,inv_mul_cancel_right]⟩

theorem Conjectures.LanglandsBridges.TripleSmoothingDualityAndFullGeometricMonodromy : (by
  classical
  exact
    (∀ (R : Type) [CommRing R] (t : R),
      let change := fun x : R × R => (x.2, x.2-x.1)
      let undo := fun x : R × R => (x.1-x.2,x.1)
      (∀ x, undo (change x) = x ∧ change (undo x) = x ∧
        (change x).1 * (change x).2 - t = x.2 ^ 2 - x.1 * x.2 - t) ∧
      (∀ d u : R, ((u*(u-d) = t ∧ 2*u-d = 0 ∧ -u = 0) ↔
        t = 0 ∧ u = 0 ∧ d = 0)) ∧
      ∀ (D : Type) [CommRing D] [Algebra R D] (u : D) (d : R),
        let i := algebraMap R D
        u*(u-i d) = i t →
        (∀ x : D, ∃! z : R × R, x = i z.1 + i z.2 * u) →
        ∃! L : Module.Dual R D,
          L 1 = 0 ∧ L u = 1 ∧
          (∀ f : Module.Dual R D, ∃! a : D, ∀ x : D, f x = L (a*x)) ∧
          (t = 0 → Function.Injective (fun x : R => d*x) →
            ∀ j : D →ₐ[R] (R × R), (j u = (d,0) →
              (∀ x, d * L x = (j x).1 - (j x).2) ∧
              (∀ a b : R, ((∃ x, ∀ y, d * L (x*y) =
                a * (j y).1 + b * (j y).2) ↔ d ∣ a + b))))) ∧
    (∀ (g m n r : ℤ), (2 ≤ g → 0 < m → 0 < n → 0 < r →
      let w : Fin 3 → ℤ := ![m,m+n,n]
      let h := 3*g + m + n - 2
      1 < h ∧ (∑ i, (2*g - 2 + w i)) = 2*h - 2 ∧
        (∀ i, 0 < r * (2*g - 2 + w i)) ∧ 0 < r * (2*h - 2))) ∧
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [CompactSpace Q] [TotallyDisconnectedSpace Q] [T2Space Q]
      (M N V : Subgroup Q) (F : Q) (r s : ℕ),
      IsClosed (M : Set Q) → IsClosed (N : Set Q) → IsClosed (V : Set Q) →
      N.Normal → Nat.Coprime r s →
      (∀ (G : Type) [Group G] [Finite G] (π : Q →* G),
        (Function.Surjective π → IsOpen (π.ker : Set Q) →
          V.map π ≤ N.map π ∧ (V.map π).index ≤ (N.map π).index ∧
          ∃ (C : Type) (_ : Group C) (_ : Finite C) (p : G →* C),
            let a := p (π F)
            let edge := fun x y : Fin 3 × C =>
              (x.1 = 0 ∧ y.1 = 1 ∧ y.2 = x.2) ∨
              (x.1 = 1 ∧ y.1 = 2 ∧
                (y.2 = x.2 ∨ y.2 = a^r*x.2 ∨ y.2 = a^s*x.2))
            Function.Surjective p ∧ p.ker = N.map π ∧
            (∀ x : C, ∃ z : ℤ, x = a^z) ∧
            (M.map π).index ≤ Nat.card
              (Set.range fun x => {y | Relation.EqvGen edge x y}))) →
      V = N ∧ M = ⊤ ∧
      (∀ (G : Type) [Group G] [Finite G] (π : Q →* G),
        (Function.Surjective π → IsOpen (π.ker : Set Q) →
          ∀ x y : G, ∃ z ∈ M, π z * x = y))) := by
  refine ⟨algebra_part,?_,group_part⟩
  intro g m n r hg hm hn hr w h
  refine ⟨by unfold h; omega,?_,?_,mul_pos hr (by unfold h; omega)⟩
  · simp [Fin.sum_univ_succ,w,h]
    <;> ring
  · intro i
    apply mul_pos hr
    fin_cases i <;> simp [w] <;> omega
