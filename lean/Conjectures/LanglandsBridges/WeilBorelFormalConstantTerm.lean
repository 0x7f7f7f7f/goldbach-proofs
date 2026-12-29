import Mathlib

private theorem wbGlue {W P B G : Type} [Group W] [CommRing B] [Group G]
    (move : W →* Equiv.Perm P) (q : (P → Bˣ) →* G) (τ b : W →* G)
    (inj : Function.Injective q)
    (conj : ∀ x t, τ x * q t * (τ x)⁻¹ = q (t ∘ (move x).symm))
    (loc : ∀ x, ∃ t, b x = q t * τ x * (q t)⁻¹) :
    ∃ t, ∀ x, b x = q t * τ x * (q t)⁻¹ := by
  classical
  choose a ha using loc
  let c := fun x => a x * ((a x)⁻¹ ∘ (move x).symm)
  have f (x : W) : b x = q (c x) * τ x := by
    dsimp only [c]
    rw [ha,map_mul,← conj,map_inv]
    group
  have cy (x y : W) (p : P) : c (x*y) p = c x p * c y ((move x).symm p) := by
    have e : c (x*y) = c x * (c y ∘ (move x).symm) := by
      apply inj
      apply mul_right_cancel (b:=τ (x*y))
      rw [← f, map_mul b, f x, f y, map_mul q (c x), ← conj,map_mul τ]
      group
    exact congrFun e p
  let R : Setoid P := {
    r := fun p r => ∃ x, move x r = p
    iseqv := {
      refl := fun p => ⟨1,by simp⟩
      symm := by
        rintro p r ⟨x,rfl⟩
        exact ⟨x⁻¹,by simp⟩
      trans := by
        rintro p r s ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨x*y,by simp⟩ } }
  let base := fun p => (Quotient.mk R p).out
  have ex (p : P) : ∃ x, move x (base p) = p := R.symm (Quotient.mk_out (s:=R) p)
  choose u hu using ex
  have eq (x y : W) (p s : P) (hx : move x s = p) (hy : move y s = p) :
      c x p = c y p := by
    let h := x*y⁻¹
    have he : move h p = p := by
      dsimp only [h]
      rw [map_mul,Equiv.Perm.mul_apply,map_inv,← hy]
      rw [Equiv.Perm.inv_def,Equiv.symm_apply_apply,hx,hy]
    have hp : (move h).symm p = p := (Equiv.symm_apply_eq _).mpr he.symm
    have hh : c h p = 1 := by simp [c,hp]
    have hh' := cy h y p
    rw [hh,hp,one_mul,show h*y = x by simp [h]] at hh'
    exact hh'
  let t := fun p => c (u p) p
  have ct (x : W) : c x = t * (t⁻¹ ∘ (move x).symm) := by
    funext p
    let r := (move x).symm p
    have br : base p = base r := congrArg Quotient.out
      (Quotient.sound (s:=R) (show R p r from ⟨x,(move x).apply_symm_apply p⟩))
    have e := eq (x*u r) (u p) p (base p) (by
      rw [map_mul,Equiv.Perm.mul_apply,br,hu]; exact (move x).apply_symm_apply p) (hu p)
    rw [cy] at e
    exact (eq_mul_inv_iff_mul_eq.mpr e)
  refine ⟨t,fun x => ?_⟩
  rw [f,ct,map_mul,← conj,map_inv]
  group

private theorem wbDeg {W : Type} [Group W] (d : W → ℤ)
    (mul : ∀ x y, d (x*y) = d x+d y) (x : W) (n : ℤ) : d (x^n) = n * d x := by
  have h := mul (1:W) 1
  rw [one_mul] at h
  have h1 : d 1 = 0 := by omega
  induction n using Int.inductionOn' (b:=0) with
  | zero => simp [h1]
  | succ i _ ih => rw [zpow_add,zpow_one,mul,ih]; ring
  | pred i _ ih =>
    have e := mul (x^(i-1)) x
    rw [← zpow_add_one,sub_add_cancel,ih] at e
    linear_combination -e

private theorem wbReverse {R X D : Type} [CommRing R] [AddCommGroup X] [Module R X]
    (T : X ≃ₗ[R] X) (r : D → X) (f : X →ₗ[R] R) (N : ℕ)
    (large : ∀ n : ℕ, N ≤ n → ∀ d, f ((T^n) (r d)) = 0)
    (rec : ∀ d, ∃ (s : Finset ℤ) (c : ℤ → R), (∀ n ∈ s, 0 < n) ∧
      r d = ∑ n ∈ s, c n • (T^n) (r d)) :
    ∀ (n : ℤ) (d : D), f ((T^n) (r d)) = 0 := by
  have ext (k : ℕ) : ∀ (n : ℤ), (N:ℤ) ≤ n+k → ∀ d, f ((T^n) (r d)) = 0 := by
    induction k with
    | zero =>
      intro n hn d
      lift n to ℕ using by omega
      rw [zpow_natCast]
      exact large n (by omega) d
    | succ k ih =>
      intro n hn d
      obtain ⟨s,c,pos,eq⟩ := rec d
      rw [eq,map_sum,map_sum]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [map_smul,map_smul,← mul_apply_eq_comp,← zpow_add,
        ih (n+l) (by have := pos l hl;omega) d,smul_zero]
  exact fun n d => ext ((N:ℤ)-n).toNat n (by omega) d

private theorem wbValues {F E J : Type} [Field E] [Field F] [Algebra E F]
    (z : (J → ℤ) → F) (h0 : z 0 = 1) (hm : ∀ x y, z (x+y) = z x * z y)
    (v : F) (hv : v ∈ Algebra.adjoin E (Set.range z)) :
    ∃ a : (J → ℤ) →₀ E, v = a.sum (fun t c => algebraMap E F c * z t) := by
  let Z : Multiplicative (J → ℤ) →* F :=
    { toFun := fun x => z x.toAdd, map_one' := h0, map_mul' := fun _ _ => hm _ _ }
  let Φ := AddMonoidAlgebra.lift E F _ Z
  have h : Algebra.adjoin E (Set.range z) ≤ Φ.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    exact ⟨AddMonoidAlgebra.of E _ (Multiplicative.ofAdd x),AddMonoidAlgebra.lift_of _ _⟩
  obtain ⟨a,rfl⟩ := h hv
  refine ⟨a.coeff,?_⟩
  refine (AddMonoidAlgebra.lift_apply Z a).trans ?_
  simp only [Algebra.smul_def]
  rfl

set_option maxHeartbeats 1280000 in
theorem Conjectures.LanglandsBridges.WeilBorelFormalConstantTerm : (by
  classical
  exact
    ∀ (E F A M Y V H : Type) [Field E] [Field F] [Algebra E F] [CharZero F] [CommRing A] [Algebra F A]
      [AddCommGroup M] [Module F M] [AddCommGroup Y] [Module F Y]
      (act : A →ₐ[F] Module.End F M) (val : A →ₐ[F] F)
      (ct : M →ₗ[F] Y) (mel : Y →ₗ[F] F)
      (S : V → H → A) (pr : A) (J : Type) [Fintype J]
      (z : (J → ℤ) → F) (A₀ : Subring A)
      (N P₀ : Type) (inc : N → M) (co : F → (J → ℤ) → E)
      (cut : N → (J → ℤ) → Finset P₀) (val0 : N → (J → ℤ) → P₀ → E),
      let L := mel.comp ct
      let diff := fun v h => S v h - algebraMap F A (val (S v h))
      let I := Ideal.span (Set.range (fun x : V × H => diff x.1 x.2))
      val pr = 1 →
      z 0 = 1 → (∀ x y, z (x+y) = z x * z y) →
      (∀ x ∈ A₀, val x ∈ Algebra.adjoin E (Set.range z)) →
      (∀ x d, co (L (inc x)) d = ∑ p ∈ cut x d, val0 x d p) →
      (∀ x, ∃ C : J → ℤ, ∀ d p, (val0 x d p ≠ 0 → ∀ i,
        ∃ (s : Finset ℕ) (a t b : ℕ → ℤ),
          (∑ h ∈ s, a h) = 0 ∧ (∑ h ∈ s, t h) = d i ∧
          (∑ h ∈ s, b h) = C i ∧ ∀ h ∈ s, b h ≤ a h + t h)) →
      (∀ v h, ∃ (D : Type) (_ : Fintype D) (w : D → F)
        (t : D → Module.End F Y) (b : D → F),
        val (S v h) = ∑ i, w i * b i ∧
        (∀ x, ct (act (S v h) x) = ∑ i, w i • t i (ct x)) ∧
        ∀ i y, mel (t i y) = b i * mel y) →
      ∀ (W P : Type) [Group W]
        (deg : W → ℤ) (fr : V → W) (w : W) (m : ℕ)
        (move : W →* Equiv.Perm P),
        (∀ x y, deg (x*y) = deg x + deg y) → deg w = 1 → 0 < m →
        let D := {x : W // deg x = 0}
        let u := w ^ m
        move u = 1 →
        ∀ (Λ : Type) (B G : Λ → Type)
          [∀ i, CommRing (B i)] [∀ i, Algebra F (B i)] [∀ i, Group (G i)]
          (j : ∀ i, A →ₐ[F] B i) (K : ∀ i, Subgroup (G i))
          (q : ∀ i, (P → (B i)ˣ) →* G i)
          (τ b : ∀ i, W →* G i) (cl : ∀ i, H → G i → B i),
          (∀ x, ((∀ i, j i x = 0) → x ∈ I)) →
          (∀ i, Function.Injective (q i) ∧ ∀ t, q i t ∈ K i) →
          (∀ i h t, τ i h * q i t * (τ i h)⁻¹ = q i (t ∘ (move h).symm)) →
          (∀ i, ∃ z₀, q i z₀ = τ i u) →
          (∀ i h, (τ i h)^m = (τ i u)^(deg h)) →
          (∀ i (n : ℤ) (g : G i), (n ≠ 0 → g ∈ K i →
            Commute g ((τ i u)^n) → ∃ t, q i t = g)) →
          (∀ i v h, cl i h (b i (fr v)) = cl i h (τ i (fr v))) →
          (∀ i h, ∃ (X : Type) (_ : AddCommGroup X) (_ : Module (B i) X)
            (r : D → X) (T : X ≃ₗ[B i] X) (f : X →ₗ[B i] B i) (N : ℕ),
            (∀ (d : D) (n : ℤ),
              cl i h (b i (d.val * w^n)) - cl i h (τ i (d.val * w^n)) =
                f ((T^n) (r d))) ∧
            (∀ (n : ℕ), (N ≤ n →
              ∀ d, r d ∈ Submodule.span (B i) {x | ∃ (v : V) (e : D),
                fr v = e.val * w^n ∧ x = r e})) ∧
            (∀ d, ∃ (s : Finset ℤ) (c : ℤ → B i),
              (∀ n ∈ s, 0 < n) ∧ r d = ∑ n ∈ s, c n • (T^n) (r d))) →
          (∀ i (d : D), ((∀ h (x : D), cl i h (b i (d.val*x.val)) = cl i h (b i x.val)) →
            b i d.val = 1)) →
          (∀ i, ((∀ h, cl i h (b i u) = cl i h (τ i u)) → b i u = τ i u)) →
          (∀ i x, (deg x ≠ 0 → (b i x)^m = (τ i x)^m →
            (∀ h, cl i h (b i x) = cl i h (τ i x)) →
              ∃ k ∈ K i, b i x = k * τ i x * k⁻¹)) →
          (∀ i t, ((∀ x, b i x = q i t * τ i x * (q i t)⁻¹) →
            ∀ x, j i x = algebraMap F (B i) (val x))) →
          (∀ i, ∃ t, ∀ x, b i x = q i t * τ i x * (q i t)⁻¹) ∧
          (∀ x, x - algebraMap F A (val x) ∈ I) ∧
          (∀ v h x, L (act (S v h) x) = val (S v h) * L x) ∧
          (∀ x, ∃ C : J → ℤ, ∀ d, (co (L (inc x)) d ≠ 0 → ∀ i, C i ≤ d i)) ∧
          (∀ x y, L (act x y) = val x * L y) ∧
          (∀ x ∈ A₀, ∃ a : (J → ℤ) →₀ E,
            val x = a.sum (fun t c => algebraMap E F c * z t) ∧
            ∀ y, L (act x y) = a.sum (fun t c => algebraMap E F c * z t) * L y) ∧
          ∀ y, L (act pr y) = L y ∧ ∀ d, co (L (act pr y)) d = co (L y) d) := by
  classical
  intro E F A M Y V H _ _ _ _ _ _ _ _ _ _ act val ct mel S pr J _ z A₀ N P₀ inc co cut val0 L
    diff I pr1 z0 zm gen coords bd spec W P _ deg fr w m move hom dw hm D u mu Λ B G _ _ _ j K q τ b cl
    det qk conj zt power central frcl seq sep sepU localConj ev
  have d1 : deg 1 = 0 := by have e := hom 1 1; rw [one_mul] at e;omega
  have dinv (x : W) : deg x⁻¹ = -deg x := by
    have e := hom x x⁻¹
    rw [mul_inv_cancel,d1] at e
    omega
  have dpow (x : W) (m : ℕ) : deg (x^m) = m * deg x := by
    simpa only [zpow_natCast] using wbDeg deg hom x m
  have du : deg u = m := by rw [show u = w^m from rfl,dpow,dw,mul_one]
  have allcl (i h x) : cl i h (b i x) = cl i h (τ i x) := by
    obtain ⟨X,_,_,r,T,f,N,fe,span,rec⟩ := seq i h
    have large (n : ℕ) (hn : N ≤ n) (d : D) : f ((T^n) (r d)) = 0 := by
      let g := f.comp (T^n).toLinearMap
      have le : Submodule.span (B i) {x | ∃ (v : V) (e : D),
          fr v = e.val * w^n ∧ x = r e} ≤ LinearMap.ker g := by
        apply Submodule.span_le.mpr
        rintro _ ⟨v,e,hev,rfl⟩
        have a := fe e (n:ℤ)
        rw [zpow_natCast,← hev,frcl,sub_self,zpow_natCast] at a
        exact a.symm
      exact le (span n hn d)
    let d : D := ⟨x * (w^deg x)⁻¹,by rw [hom,dinv,wbDeg deg hom,dw,mul_one,add_neg_cancel]⟩
    have a := fe d (deg x)
    rw [wbReverse T r f N large rec,show d.val*w^deg x = x by dsimp [d];group] at a
    exact sub_eq_zero.mp a
  have globalC (i) : ∃ t, ∀ x, b i x = q i t * τ i x * (q i t)⁻¹ := by
    have bu := sepU i (fun h => allcl i h u)
    have kernel (x) (de : deg x = 0) (te : τ i x = 1) : b i x = 1 := by
      apply sep i (⟨x,de⟩:D)
      intro h y
      change cl i h (b i (x*y.val)) = _
      rw [allcl,allcl,map_mul,te,one_mul]
    have pow (x : W) : b i x ^ m = τ i x ^ m := by
      have kn := kernel (x^m * (u ^ deg x)⁻¹)
        (by rw [hom,dpow,dinv,wbDeg deg hom,du];ring)
        (by rw [map_mul,map_inv,map_pow,map_zpow,power,mul_inv_cancel])
      rw [map_mul,map_pow,map_inv,map_zpow,bu,← power i x,mul_inv_eq_one] at kn
      exact kn
    have nz (x : W) (ne : deg x ≠ 0) :
        ∃ t, b i x = q i t * τ i x * (q i t)⁻¹ := by
      obtain ⟨k,hk,hk'⟩ := localConj i x ne (pow x) (fun h => allcl i h x)
      have comm : Commute k ((τ i u)^deg x) := by
        have e := pow x
        rw [hk',conj_pow, power] at e
        exact show k * (τ i u)^deg x = _ from (mul_inv_eq_iff_eq_mul.mp e)
      obtain ⟨t,rfl⟩ := central i _ k ne hk comm
      exact ⟨t,hk'⟩
    apply wbGlue move (q i) (τ i) (b i) (qk i).1 (conj i)
    intro x
    by_cases ne : deg x = 0
    · obtain ⟨t,ht⟩ := nz (x*u) (by rw [hom,ne,du];omega)
      have ce := conj i u t
      rw [mu] at ce
      have cm : Commute (τ i u) (q i t) := mul_inv_eq_iff_eq_mul.mp ce
      rw [map_mul (b i),map_mul (τ i),bu,← mul_assoc (q i t) (τ i x),mul_assoc _ (τ i u),
        cm.inv_right.eq,← mul_assoc (q i t * τ i x)] at ht
      exact ⟨t,mul_right_cancel ht⟩
    exact nz x ne
  have ideal (x) : x - algebraMap F A (val x) ∈ I := by
    apply det
    intro i
    obtain ⟨t,h⟩ := globalC i
    rw [map_sub,(j i).commutes,ev i t h,sub_self]
  have eig (v h x) : L (act (S v h) x) = val (S v h) * L x := by
    obtain ⟨D,_,w,t,b,e,ht,hb⟩ := spec v h
    simp only [L,LinearMap.comp_apply,ht,map_sum,map_smul,hb,smul_eq_mul,e,Finset.sum_mul,mul_assoc]
  have diag (c : F) (x : M) : L (act (algebraMap F A c) x) = c * L x := by
    rw [act.commutes,Algebra.algebraMap_eq_smul_one]
    simp
  have annih (a : A) (ha : a ∈ I) : ∀ y, L (act a y) = 0 := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rintro y
      obtain ⟨⟨v,h⟩,rfl⟩ := hx
      dsimp only [diff]
      rw [map_sub,LinearMap.sub_apply,map_sub,eig,diag,sub_self]
    | zero => simp
    | add x y _ _ u v => intro t;rw [map_add,LinearMap.add_apply,map_add,u,v,add_zero]
    | smul r x _ u => intro t;rw [smul_eq_mul,mul_comm,map_mul,mul_apply_eq_comp,u]
  have full (x y) : L (act x y) = val x * L y := by
    have e := annih _ (ideal x) y
    rwa [map_sub,LinearMap.sub_apply,map_sub,diag,sub_eq_zero] at e
  refine ⟨globalC,ideal,eig,?_,full,?_,?_⟩
  · intro x
    obtain ⟨C,hC⟩ := bd x
    refine ⟨C,fun d ne i => ?_⟩
    rw [coords] at ne
    obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨s,a,t,b,ha,ht,hb,le⟩ := hC d p hp i
    have sl := Finset.sum_le_sum le
    rwa [Finset.sum_add_distrib,hb,ha,ht,zero_add] at sl
  · intro x hx
    obtain ⟨a,eq⟩ := wbValues z z0 zm _ (gen x hx)
    exact ⟨a,eq,fun y => by rw [full,eq]⟩
  · intro y
    rw [full,pr1,one_mul]
    exact ⟨rfl,fun _ => rfl⟩
