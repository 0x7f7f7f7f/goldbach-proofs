import Mathlib

theorem Conjectures.LanglandsBridges.SmoothCurveAndReducedMarkingCompatibleLift : (by
  classical
  exact
    ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
      [Algebra R A] [Algebra R B]
      [Algebra.FormallySmooth R A] [Algebra.FormallySmooth R B]
      (p : R),
      let I := fun (C : Type) [CommRing C] [Algebra R C] (n : ℕ) =>
        Ideal.span ({(algebraMap R C p)^(n+1)} : Set C)
      let a := fun n => Ideal.Quotient.mk (I A n)
      let b := fun n => Ideal.Quotient.mk (I B n)
      (∀ e : (A ⧸ I A 0) ≃ₐ[R] (B ⧸ I B 0),
        ∃ f : ∀ n : ℕ, (A ⧸ I A n) ≃ₐ[R] (B ⧸ I B n),
          f 0 = e ∧
          (∀ (m n : ℕ) (x : A) (y : B),
            (m ≤ n → f n (a n x) = b n y → f m (a m x) = b m y)) ∧
          (∀ (m n : ℕ) (x : A) (y : B),
            (m ≤ n → (f n).symm (b n y) = a n x → (f m).symm (b m y) = a m x))) ∧
      (∀ (C S : Type) [CommRing C] [CommRing S] [Algebra R C] [Algebra R S]
        [Algebra.FormallySmooth R C] (x : C →ₐ[R] (S ⧸ I S 0)),
        Function.Surjective x →
        ∃ z : ∀ n : ℕ, C →ₐ[R] (S ⧸ I S n),
          z 0 = x ∧
          (∀ n, Function.Surjective (z n)) ∧
          (∀ (m n : ℕ) (u : C) (v : S), (m ≤ n →
            z n u = Ideal.Quotient.mk (I S n) v →
            z m u = Ideal.Quotient.mk (I S m) v)) ∧
          (∀ n : ℕ, ∃ w : (C ⧸ I C n) →ₐ[R] (S ⧸ I S n),
            Function.Surjective w ∧ ∀ u : C, w (Ideal.Quotient.mk (I C n) u) = z n u))) := by
  classical
  intro R A B _ _ _ _ _ _ _ p I a b
  have down (S : Type) [CommRing S] [Algebra R S] (m n : ℕ) (hm : m ≤ n) : I S n ≤ I S m := by
    unfold I
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact pow_dvd_pow _ (by omega)
  have nil (S : Type) [CommRing S] [Algebra R S] (n : ℕ) :
      (algebraMap R (S ⧸ I S n) p)^(n+1) = 0 := by
    change (Ideal.Quotient.mk (I S n) (algebraMap R S p))^(n+1) = 0
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have trans (C S : Type) [CommRing C] [CommRing S] [Algebra R C] [Algebra R S]
      [Algebra.FormallySmooth R C] (x : C →ₐ[R] (S ⧸ I S 0)) (hx : Function.Surjective x) :
      ∃ z : ∀ n : ℕ, C →ₐ[R] (S ⧸ I S n),
        z 0 = x ∧
        (∀ n, Function.Surjective (z n)) ∧
        (∀ (m n : ℕ) (u : C) (v : S), (m ≤ n →
          z n u = Ideal.Quotient.mk (I S n) v →
          z m u = Ideal.Quotient.mk (I S m) v)) ∧
        (∀ n : ℕ, ∃ w : (C ⧸ I C n) →ₐ[R] (S ⧸ I S n),
          Function.Surjective w ∧ ∀ u : C, w (Ideal.Quotient.mk (I C n) u) = z n u) := by
    let Q := fun n => Ideal.Quotient.mk (I S n)
    let g := fun n => Ideal.Quotient.factorₐ R (down S n (n+1) (by omega))
    have sur (n : ℕ) : Function.Surjective (g n) := Ideal.Quotient.factor_surjective (down S n (n+1) (by omega))
    have kn (n : ℕ) : IsNilpotent (RingHom.ker (g n).toRingHom) := by
      refine ⟨2,?_⟩
      rw [sq]
      apply le_bot_iff.mp
      rw [Ideal.mul_le]
      intro r hr s hs
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective s
      change Q n r = 0 at hr
      change Q n s = 0 at hs
      obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr)
      obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hs)
      rw [Ideal.mem_bot,← map_mul,Ideal.Quotient.eq_zero_iff_mem,hv,hw]
      apply Ideal.mem_span_singleton.mpr
      rw [mul_mul_mul_comm,← pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    let z : ∀ n : ℕ, C →ₐ[R] (S ⧸ I S n) := Nat.rec
      (motive := fun n => C →ₐ[R] (S ⧸ I S n)) x
      (fun n y => Algebra.FormallySmooth.liftOfSurjective y (g n) (sur n) (kn n))
    have step (n : ℕ) (u : C) : g n (z (n+1) u) = z n u :=
      Algebra.FormallySmooth.liftOfSurjective_apply (z n) (g n) (sur n) (kn n) u
    have compat (m n : ℕ) (u : C) (v : S) (h : m ≤ n) (e : z n u = Q n v) :
        z m u = Q m v := by
      induction h with
      | refl => exact e
      | @step n _ ih =>
        apply ih
        rw [← step n,e]
        rfl
    have onto (n : ℕ) : Function.Surjective (z n) := by
      intro y
      obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
      let q := algebraMap R (S ⧸ I S n) p
      have lift (j : ℕ) : ∃ (u : C) (w : S), z n u + q^j * Q n w = Q n v := by
        induction j with
        | zero => exact ⟨0,v,by simp⟩
        | succ j ih =>
          obtain ⟨u,w,h⟩ := ih
          obtain ⟨r,hr⟩ := hx (Q 0 w)
          obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective (z n r)
          have he : Q 0 w = Q 0 s := hr.symm.trans (compat 0 n r s (by omega) hs.symm)
          have dvd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
          rw [pow_one] at dvd
          obtain ⟨b,hb⟩ := dvd
          have eq : Q n w = Q n s + q * Q n b := by
            rw [← sub_eq_iff_eq_add',← map_sub,hb,map_mul];rfl
          refine ⟨u+(algebraMap R C p)^j*r,b,?_⟩
          rw [map_add,map_mul,map_pow,AlgHom.commutes,← hs,← h,eq,pow_succ]
          change z n u + q^j * Q n s + q^j*q*Q n b = _
          ring
      obtain ⟨u,w,h⟩ := lift (n+1)
      rw [show q^(n+1) = 0 from nil S n,zero_mul,add_zero] at h
      exact ⟨u,h⟩
    refine ⟨z,rfl,onto,compat,?_⟩
    intro n
    have hz (y : C) (hy : y ∈ I C n) : z n y = 0 := by
      obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hy
      rw [map_mul,map_pow,AlgHom.commutes,nil S n,zero_mul]
    let w := Ideal.Quotient.liftₐ _ (z n) hz
    refine ⟨w,?_,fun _ => rfl⟩
    intro y
    obtain ⟨u,rfl⟩ := onto n y
    exact ⟨Ideal.Quotient.mk _ u,rfl⟩
  refine ⟨?_,trans⟩
  intro e
  obtain ⟨z,hz,_,hc,hw⟩ := trans A B (e.toAlgHom.comp (Ideal.Quotient.mkₐ R (I A 0)))
    (e.surjective.comp Ideal.Quotient.mk_surjective)
  obtain ⟨y,hy,_,hc',hw'⟩ := trans B A (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R (I B 0)))
    (e.symm.surjective.comp Ideal.Quotient.mk_surjective)
  choose w hs he using hw
  choose v _ hv using hw'
  have comp (m n : ℕ) (x : A) (r : B) (hm : m ≤ n)
      (hn : w n (a n x) = b n r) : w m (a m x) = b m r := by
    unfold a at *
    rw [he] at hn ⊢
    exact hc m n x r hm hn
  have inj (n : ℕ) : Function.Injective (w n) := by
    let f := (v n).comp (w n)
    let q := algebraMap R (A ⧸ I A n) p
    have diff (x : A ⧸ I A n) : q ∣ x - f x := by
      obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (z n u)
      obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective (y n r)
      have h1 := hc 0 n u r (by omega) hr.symm
      have h2 := hc' 0 n r s (by omega) hs.symm
      rw [hz] at h1
      rw [hy] at h2
      change e (a 0 u) = b 0 r at h1
      change e.symm (b 0 r) = a 0 s at h2
      rw [← h1,e.symm_apply_apply] at h2
      have h3 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h2)
      rw [pow_one] at h3
      obtain ⟨t,ht⟩ := h3
      refine ⟨a n t,?_⟩
      rw [AlgHom.comp_apply,he,← hr,hv,← hs,← map_sub,ht,map_mul]
      rfl
    have zero (x : A ⧸ I A n) (hx : w n x = 0) : x = 0 := by
      have hfx : f x = 0 := by rw [AlgHom.comp_apply,hx,map_zero]
      have div (j : ℕ) : q^j ∣ x := by
        induction j with
        | zero => simp
        | succ j ih =>
          obtain ⟨b,hb⟩ := ih
          have hq : f q = q := f.commutes p
          rw [hb,map_mul,map_pow,hq] at hfx
          have eq : x = q^j * (b - f b) := by rw [mul_sub,hfx,sub_zero,hb]
          rw [pow_succ,eq]
          exact mul_dvd_mul_left _ (diff b)
      have hz' := div (n+1)
      rw [show q^(n+1) = 0 from nil A n,zero_dvd_iff] at hz'
      exact hz'
    intro x y h
    exact sub_eq_zero.mp (zero _ (by rw [map_sub,h,sub_self]))
  let F := fun n => AlgEquiv.ofBijective (w n) ⟨inj n,hs n⟩
  refine ⟨F,?_,comp,?_⟩
  · apply DFunLike.ext
    intro x
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    change w 0 _ = _
    rw [he,hz]
    rfl
  · intro m n x y h hy
    exact (F m).symm_apply_eq.mpr ((comp m n x y h ((F n).symm_apply_eq.mp hy).symm).symm)
