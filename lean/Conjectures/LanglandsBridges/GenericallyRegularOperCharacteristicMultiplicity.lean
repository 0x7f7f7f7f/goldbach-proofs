import Mathlib

private theorem gr71Head {k A V M : Type*} [Field k] [CharZero k]
    [CommRing A] [Algebra k A] [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    {r : ℕ} (n : ℕ) (u h : A) (m : Fin r → M)
    (red : M →ₗ[k] (Fin r → V)) (top : (Fin r → V) →ₗ[k] M)
    (f : Module.End k V) (v : V)
    (ht : Function.Injective top)
    (hm : ∀ i j, red (m i) j = if i = j then v else 0)
    (hu : ∀ x i, red (u • x) i = f (red x i))
    (hh : ∀ x, h • x = top (red x))
    (hr : 0 < r) (hv : (f^n) v ≠ 0) :
    h * u^n ≠ 0 ∧ LinearIndependent k (fun i => (h * u^n) • m i) := by
  have powred (a : ℕ) (i j : Fin r) :
      red (u^a • m i) j = if i = j then (f^a) v else 0 := by
    induction a with
    | zero => simpa using hm i j
    | succ a ih =>
      rw [pow_succ',mul_smul,hu,ih,pow_succ']
      split <;> simp
  have li : LinearIndependent k (fun i => (h * u^n) • m i) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro b hb j
    have hz : ∑ i, b i • red (u^n • m i) = 0 := by
      apply ht
      simp only [map_sum,map_smul,map_zero,← hh,← mul_smul]
      simpa only [mul_smul] using hb
    have hj := congrFun hz j
    simp only [Finset.sum_apply,Pi.smul_apply,powred,smul_ite,smul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,Pi.zero_apply] at hj
    exact (smul_eq_zero.mp hj).resolve_right hv
  refine ⟨fun hs => li.ne_zero ⟨0,hr⟩ ?_,li⟩
  simp [hs]


private theorem gr71V {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (n : ℕ) (e f H : Module.End k V) (v : V) (hv : v ≠ 0) (he : e v = 0)
    (hh : H v = (n : k) • v) (hef : e*f-f*e = H) (hhf : H*f-f*H = (-2 : k) • f) :
    (f^n) v ≠ 0 := by
  have hstep (w : V) : H (f w) = (-2 : k) • f w + f (H w) := by
    apply sub_eq_iff_eq_add.mp
    exact DFunLike.congr_fun hhf w
  have estep (w : V) : e (f w) = H w + f (e w) := by
    apply sub_eq_iff_eq_add.mp
    exact DFunLike.congr_fun hef w
  have hpow (j : ℕ) : H ((f^j) v) = ((n:k) - 2 * j) • (f^j) v := by
    induction j with
    | zero => simpa using hh
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, hstep, ih, map_smul, ← add_smul, Nat.cast_succ]
      congr 1
      ring
  have epow (j : ℕ) : e ((f^(j+1)) v) = (((j:k) + 1) * ((n:k) - j)) • (f^j) v := by
    induction j with
    | zero => simp [estep, he, hh]
    | succ j ih =>
      rw [pow_succ' f (j+1), Module.End.mul_apply, estep, hpow, ih, map_smul,
        pow_succ' f j, Module.End.mul_apply, ← add_smul, Nat.cast_succ]
      congr 1
      ring
  have hne (j : ℕ) (hj : j ≤ n) : (f^j) v ≠ 0 := by
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      intro h
      have hz := epow j
      rw [h, map_zero, eq_comm, smul_eq_zero_iff_left (ih (by omega)),
        mul_eq_zero, sub_eq_zero, Nat.cast_inj] at hz
      exact (Nat.ne_of_gt hj) (hz.resolve_left (Nat.cast_add_one_ne_zero j))
  exact hne n le_rfl




private theorem gr71Free {k A M : Type*} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [Module A M] [IsScalarTower k A M] {r : ℕ}
    (s : A) (J : Ideal A) (m : Fin r → M) (hn : ∃ p : ℕ, J^p = ⊥)
    (hs : ∀ a : A, ((∀ t ∈ J, t*a = 0) → ∃ c : k, a = c • s))
    (hd : Module.finrank k M = r * Module.finrank k A)
    (hi : LinearIndependent k (fun i => s • m i)) :
    Function.Bijective (fun x : Fin r → A => ∑ i, x i • m i) := by
  classical
  let F : (Fin r → A) →ₗ[k] M :=
    { toFun := fun x => ∑ i, x i • m i
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [smul_assoc, Finset.smul_sum] }
  have hk : ∀ p : ℕ, ∀ x : Fin r → A, F x = 0 →
      (∀ t ∈ J^p, ∀ i, t * x i = 0) → x = 0 := by
    intro p
    induction p with
    | zero =>
      intro x _ h
      funext i
      simpa using h 1 (by simp) i
    | succ p ih =>
      intro x hx h
      have ha (t : A) (ht : t ∈ J) : (fun i => t * x i) = 0 := by
        apply ih
        · change (∑ i, (t * x i) • m i) = 0
          simp_rw [mul_smul, ← Finset.smul_sum]
          exact (congrArg (t • ·) hx).trans (smul_zero _)
        · intro u hu i
          rw [← mul_assoc]
          exact h (u*t) (by rw [pow_succ]; exact Ideal.mul_mem_mul hu ht) i
      choose c hc using fun i => hs (x i) (fun t ht => congrFun (ha t ht) i)
      have hz : ∑ i, c i • (s • m i) = 0 := by
        change (∑ i, x i • m i) = 0 at hx
        simpa only [hc, smul_assoc] using hx
      funext i
      rw [hc, Fintype.linearIndependent_iff.mp hi c hz i, zero_smul]
      rfl
  obtain ⟨p, hp⟩ := hn
  have hin : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    apply hk p x hx
    simp [hp]
  have he : Module.finrank k (Fin r → A) = Module.finrank k M := by
    simp [Module.finrank_pi_fintype, hd]
  exact ⟨hin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F) he).mp hin⟩



private theorem gr71Tail {k A M : Type*} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (r : ℕ) (Φ : (Fin r → A) →ₗ[k] M) (hΦ : Function.Bijective Φ) :
    ∀ (N : Type*) [AddCommGroup N] [Module k N] [FiniteDimensional k N]
        (q : ℕ → ℕ),
        let X := fun i => Fin (q i) → A
        let C := fun i => Fin (q i) → M
        let sp := fun i (x : Fin r → X i) (j : Fin (q i)) => Φ (fun l => x l j)
        ∀ (d : ∀ i, X (i+1) →ₗ[k] X i) (a : X 0 →ₗ[k] N)
          (D : ∀ i, C (i+1) →ₗ[k] C i)
          (page loss : ℕ → ℕ → ℕ) (mult : ℕ → ℕ),
          Function.Surjective a → LinearMap.range (d 0) = LinearMap.ker a →
          (∀ i, LinearMap.range (d (i+1)) = LinearMap.ker (d i)) →
          (∀ i x, D i (sp (i+1) x) = sp i (fun l => d i (x l))) →
          page 0 0 + Module.finrank k ↥(LinearMap.range (D 0)) =
            Module.finrank k (C 0) →
          (∀ i, page 0 (i+1) + Module.finrank k ↥(LinearMap.range (D (i+1))) =
            Module.finrank k ↥(LinearMap.ker (D i))) →
          (∀ j, loss j 0 = 0) →
          (∀ j i, page j i = page (j+1) i + loss j i + loss j (i+1)) →
          (∀ i, ∃ j, mult i = page j i) →
          (∀ i, LinearMap.range (D (i+1)) = LinearMap.ker (D i)) ∧
          (∀ i, mult (i+1) = 0) ∧ mult 0 = r * Module.finrank k N := by
  classical
  intro N _ _ _ q X C sp d a D page loss mult ha ha0 hd hD hp0 hp hl hm ht
  let e : ∀ i, (Fin r → X i) ≃ₗ[k] C i := fun i =>
    LinearEquiv.ofBijective
      (show (Fin r → X i) →ₗ[k] C i from
        { toFun := sp i
          map_add' := by
            intro x y
            funext j
            exact Φ.map_add (fun l => x l j) (fun l => y l j)
          map_smul' := by
            intro c x
            funext j
            exact Φ.map_smul c (fun l => x l j) })
      ⟨by
        intro x y h
        funext l j
        exact congrFun (hΦ.1 (show Φ (fun l => x l j) = Φ (fun l => y l j)
          from congrFun h j)) l,
       by
        intro y
        choose t ht using fun j => hΦ.2 (y j)
        exact ⟨fun l j => t j l, funext ht⟩⟩
  have hde (i) (x) : D i (e (i+1) x) = e i (fun l => d i (x l)) := hD i x
  have hex (i) : LinearMap.range (D (i+1)) = LinearMap.ker (D i) := by
    ext v
    obtain ⟨x,rfl⟩ := (e (i+1)).surjective v
    rw [LinearMap.mem_ker, hde, map_eq_zero_iff _ (e i).injective]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (e (i+2)).surjective y
      rw [hde] at hy
      rw [← (e (i+1)).injective hy]
      funext l
      exact (LinearMap.mem_ker.mp (show d (i+1) (z l) ∈ LinearMap.ker (d i)
        from hd i ▸ LinearMap.mem_range_self _ _))
    · intro hx
      have h (l) : x l ∈ LinearMap.range (d (i+1)) := by
        rw [hd,LinearMap.mem_ker]
        exact congrFun hx l
      choose y hy using fun l => LinearMap.mem_range.mp (h l)
      exact ⟨e (i+2) y,(hde (i+1) y).trans (congrArg (e (i+1)) (funext hy))⟩
  let g : C 0 →ₗ[k] (Fin r → N) :=
    { toFun := fun y l => a ((e 0).symm y l)
      map_add' := by intros; funext l; simp
      map_smul' := by intros; funext l; simp }
  have hg (x : Fin r → X 0) : g (e 0 x) = fun l => a (x l) := by
    funext l
    change a ((e 0).symm (e 0 x) l) = _
    rw [LinearEquiv.symm_apply_apply]
  have hgs : Function.Surjective g := by
    intro y
    choose x hx using fun l => ha (y l)
    exact ⟨e 0 x,(hg x).trans (funext hx)⟩
  have hker : LinearMap.range (D 0) = LinearMap.ker g := by
    ext v
    obtain ⟨x,rfl⟩ := (e 0).surjective v
    rw [LinearMap.mem_ker,hg]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (e 1).surjective y
      rw [hde] at hy
      rw [← (e 0).injective hy]
      funext l
      exact LinearMap.mem_ker.mp (show d 0 (z l) ∈ LinearMap.ker a from
        ha0 ▸ LinearMap.mem_range_self _ _)
    · intro hx
      have h (l) : x l ∈ LinearMap.range (d 0) := by
        rw [ha0,LinearMap.mem_ker]
        exact congrFun hx l
      choose y hy using fun l => LinearMap.mem_range.mp (h l)
      exact ⟨e 1 y,(hde 0 y).trans (congrArg (e 0) (funext hy))⟩
  have hdim := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hgs, finrank_top, ← hker, Module.finrank_pi_fintype] at hdim
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdim
  have hzero (j i : ℕ) : page j (i+1) = 0 := by
    induction j with
    | zero =>
      have h := hp i
      rw [hex] at h
      omega
    | succ j ih =>
      have h := hm j (i+1)
      omega
  have hbase (j : ℕ) : page j 0 = page 0 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := hm j 0
      have h' := hm j 1
      rw [hzero j 0] at h'
      rw [Nat.zero_add] at h
      have := hl j
      omega
  refine ⟨hex,fun i => ?_,?_⟩
  · obtain ⟨j,hj⟩ := ht (i+1)
    exact hj.trans (hzero j i)
  · obtain ⟨j,hj⟩ := ht 0
    rw [hj,hbase]
    omega



theorem Conjectures.LanglandsBridges.GenericallyRegularOperCharacteristicMultiplicity : (by
  classical
  exact
    ∀ (k A V M : Type*) [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [FiniteDimensional k A] [AddCommGroup V] [Module k V]
      [AddCommGroup M] [Module k M] [FiniteDimensional k M]
      [Module A M] [IsScalarTower k A M]
      (r n : ℕ) (u h : A) (J : Ideal A) (m : Fin r → M)
      (red : M →ₗ[k] (Fin r → V)) (top : (Fin r → V) →ₗ[k] M)
      (e f H : Module.End k V) (v : V),
      let s := h * u^n
      let Φ := fun x : Fin r → A => ∑ i, x i • m i
      v ≠ 0 → e v = 0 → H v = (n : k) • v →
      e*f-f*e = H → H*f-f*H = (-2 : k) • f →
      Function.Injective top →
      (∀ i j, red (m i) j = if i = j then v else 0) →
      (∀ x i, red (u • x) i = f (red x i)) →
      (∀ x, h • x = top (red x)) →
      (∃ p : ℕ, J^p = ⊥) →
      (s ≠ 0 → ∀ a : A, ((∀ t ∈ J, t*a = 0) → ∃ c : k, a = c • s)) →
      Module.finrank k M = r * Module.finrank k A →
      0 < r →
      (f^n) v ≠ 0 ∧ s ≠ 0 ∧ LinearIndependent k (fun i => s • m i) ∧
      Function.Bijective Φ ∧
      ∀ (N : Type*) [AddCommGroup N] [Module k N] [FiniteDimensional k N]
        (q : ℕ → ℕ),
        let X := fun i => Fin (q i) → A
        let C := fun i => Fin (q i) → M
        let sp := fun i (x : Fin r → X i) (j : Fin (q i)) => Φ (fun l => x l j)
        ∀ (d : ∀ i, X (i+1) →ₗ[k] X i) (a : X 0 →ₗ[k] N)
          (D : ∀ i, C (i+1) →ₗ[k] C i)
          (page loss : ℕ → ℕ → ℕ) (mult : ℕ → ℕ),
          Function.Surjective a → LinearMap.range (d 0) = LinearMap.ker a →
          (∀ i, LinearMap.range (d (i+1)) = LinearMap.ker (d i)) →
          (∀ i x, D i (sp (i+1) x) = sp i (fun l => d i (x l))) →
          page 0 0 + Module.finrank k ↥(LinearMap.range (D 0)) =
            Module.finrank k (C 0) →
          (∀ i, page 0 (i+1) + Module.finrank k ↥(LinearMap.range (D (i+1))) =
            Module.finrank k ↥(LinearMap.ker (D i))) →
          (∀ j, loss j 0 = 0) →
          (∀ j i, page j i = page (j+1) i + loss j i + loss j (i+1)) →
          (∀ i, ∃ j, mult i = page j i) →
          (∀ i, LinearMap.range (D (i+1)) = LinearMap.ker (D i)) ∧
          (∀ i, mult (i+1) = 0) ∧ mult 0 = r * Module.finrank k N) := by
  classical
  intro k A V M _ _ _ _ _ _ _ _ _ _ _ _ r n u h J m red top e f H v s Φ
    hv he hh hef hhf ht hm hu ha hn hs hd hr
  have hv' := gr71V n e f H v hv he hh hef hhf
  obtain ⟨hs0,hi⟩ := gr71Head n u h m red top f v ht hm hu ha hr hv'
  have hb : Function.Bijective Φ := gr71Free s J m hn (hs hs0) hd hi
  let L : (Fin r → A) →ₗ[k] M :=
    { toFun := Φ
      map_add' := by
        intro x y
        simp only [Φ, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Φ, Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply] }
  exact ⟨hv',hs0,hi,hb,gr71Tail r L hb⟩

