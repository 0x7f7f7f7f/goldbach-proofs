import Mathlib

set_option maxHeartbeats 400000 in
private theorem mixLin78 : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 3] (r n m : ℕ) (_ : 0 < r),
      let d := (![r+1+81*r,143*r,59*r] : Fin 3 → ℕ)
      let M := Fin n
      let H := Σ w : Fin 3, Fin (d w)
      let V := (Fin 7 → k) × (M → k) × (H → k)
      let C := ∀ w : Fin 3, (Fin (d w) → k) →ₗ[k] (Fin m → k)
      ∀ (pp : ∀ w : Fin 3, (Fin m → k) →ₗ[k] (Fin (d w) → k))
        (_ : ∀ w, Function.Surjective (pp w))
        (R : (M → k) →ₗ[k] (H → k)) (_ : Function.Surjective R)
        (weight : M → Fin 3)
        (_ : ∀ w : Fin 3, ∀ (x : M → k) (t : H),
          R (fun i => if weight i = w then x i else 0) t =
          if t.1 = w then R x t else 0),
        ∃ (l : C) (N : (H → k) →ₗ[k] (M → k)),
          (∀ w x, pp w (l w x) = x) ∧ (∀ z, R (N z) = z) ∧
          (∀ (w : Fin 3) (t : Fin (d w)) (j : M), weight j ≠ w →
            N (fun i => if i = (⟨w,t⟩ : H) then 1 else 0) j = 0) ∧
          (Function.Bijective (fun v : k × (H → k) =>
            (v.1, fun i : H => pp i.1 (l i.1 (fun j => v.2 ⟨i.1,j⟩)) i.2))) ∧
          (∀ (Y : Type) [AddCommGroup Y] [Module k Y]
            (ks : ((Fin 8 → k) × (M → k)) →ₗ[k] Y)
            (newer : (H → k) →ₗ[k] Y), Function.Surjective ks →
            Function.Surjective (fun v : ((Fin 8 → k) × (M → k)) × (H → k) =>
              (ks v.1 + newer v.2, v.2)))) := by
  classical
  intro k _ _ r n m hr d M H V C pp hpp R hR weight hw
  choose l hl using fun w => (pp w).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hpp w))
  have hs (w : Fin 3) (x : Fin (d w) → k) : pp w (l w x) = x :=
    DFunLike.congr_fun (hl w) x
  obtain ⟨U, hU⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hR)
  have hU' (z : H → k) : R (U z) = z := DFunLike.congr_fun hU z
  let P (w : Fin 3) : (H → k) →ₗ[k] (H → k) := {
    toFun := fun z i => if i.1 = w then z i else 0
    map_add' := by
      intro x y
      funext i
      by_cases h : i.1 = w <;> simp [h]
    map_smul' := by
      intro c x
      funext i
      by_cases h : i.1 = w <;> simp [h] }
  let N : (H → k) →ₗ[k] (M → k) :=
    LinearMap.pi fun j => (LinearMap.proj j).comp (U.comp (P (weight j)))
  have hN (z : H → k) (j : M) : N z j = U (P (weight j) z) j := rfl
  refine ⟨l, N, hs, ?_, ?_, ?_, ?_⟩
  · intro z
    funext t
    have hm : (fun i => if weight i = t.1 then N z i else 0) =
        (fun i => if weight i = t.1 then U (P t.1 z) i else 0) := by
      funext i
      by_cases h : weight i = t.1 <;> simp [h,hN]
    have hh := hw t.1 (N z) t
    rw [hm, hw, hU', if_pos rfl, if_pos rfl] at hh
    exact hh.symm.trans (by simp [P])
  · intro w t j hj
    let z : H → k := fun i => if i = (⟨w,t⟩ : H) then 1 else 0
    have hz : P (weight j) z = 0 := by
      funext i
      by_cases hi : i = (⟨w,t⟩ : H)
      · subst i
        simp [P, Ne.symm hj]
      · simp [P,z,hi]
    change N z j = 0
    rw [hN, hz, map_zero, Pi.zero_apply]
  · have h : (fun v : k × (H → k) =>
        (v.1, fun i : H => pp i.1 (l i.1 (fun j => v.2 ⟨i.1,j⟩)) i.2)) = id := by
      funext v
      refine Prod.ext rfl ?_
      funext i
      change pp i.1 (l i.1 (fun j => v.2 ⟨i.1,j⟩)) i.2 = v.2 i
      exact congrFun (hs i.1 (fun j => v.2 ⟨i.1,j⟩)) i.2
    rw [h]
    exact Function.bijective_id
  · intro Y _ _ ks newer hks
    rintro ⟨y,z⟩
    obtain ⟨x,hx⟩ := hks (y - newer z)
    exact ⟨(x,z), Prod.ext (eq_sub_iff_add_eq.mp hx) rfl⟩

private theorem mixGroup78 (M H : Type) [Fintype M] :
    ∀ (A U : Type) [CommRing A]
      (act : U → A →+* A) (wt : U → M → Aˣ) (zero : A →+* A)
      (_ : ∀ u a, act u (zero a) = zero (act u a))
      (_ : ∀ a, zero (zero a) = zero a)
      (G G₀ Q H₀ L L₀ : Type) [Group G] [Group G₀] [Group Q] [Group H₀] [AddCommGroup L] [AddCommGroup L₀]
      [DistribMulAction Q L] (res : G →* Q) (emb : H₀ →* Q)
      (orig F₁ F₂ : G) (trace : H₀) (lift : Fin 3 → G) (u : Fin 3 → H₀)
      (start : G →* G₀) (scale : U → G →* G)
      (_ : ∀ i, start (lift i) = 1)
      (_ : ∀ v, scale v orig = orig ∧ scale v F₁ = F₁ ∧
        ∀ i, scale v (lift i) = lift i)
      (_ : res orig = res F₁ * emb trace * res F₂)
      (_ : ∀ i, res (lift i) = emb (u i))
      (pair : L →+ L₀) (dlog : Q → L)
      (_ : ∀ q t, dlog (q*t) = dlog q + q • dlog t)
      (_ : ∀ x v, pair (emb x • v) = pair v)
      (_ : pair (dlog (emb trace)) = 0)
      (_ : ∀ i, pair (dlog (emb (u i))) = 0)
      (b : Fin 7 → A) (p h : M → A) (z : H → A)
      (_ : ∀ i, zero (b i) = b i ∧ ∀ u, act u (b i) = b i)
      (_ : ∀ j, zero (p j) = p j ∧ zero (h j) = h j ∧ ∀ u,
        act u (p j) = ↑(wt u j) * p j ∧ ↑(wt u j) * act u (h j) = h j)
      (c : Fin 7 → A) (e : M → A),
      let J := Ideal.span (Set.range b ∪ Set.range p ∪ Set.range z)
      let f := fun (a : Fin 7 → A) (y : M → A) =>
        (∑ i, b i * a i) + ∑ j, p j * y j
      (∀ i, zero (c i) - 1 ∈ J ∧ ∀ u, act u (c i) = c i) →
      (∀ j, zero (e j) - h j ∈ J ∧ ∀ u, ↑(wt u j) * act u (e j) = e j) →
      let tors := u 0 * u 1 * u 2 * trace
      ∃ (bundle : G) (a : Fin 7 → A) (y : M → A),
        bundle = F₁ * (lift 0 * lift 1 * lift 2) * F₁⁻¹ * orig ∧
        start bundle = start orig ∧ (∀ v, scale v bundle = bundle) ∧
        res bundle = res F₁ * emb tors * res F₂ ∧ pair (dlog (emb tors)) = 0 ∧
        (∀ i, a i - c i ∈ J) ∧ (∀ j, y j - e j ∈ J) ∧
        zero (f a y) = f (fun _ => 1) h ∧
        (∀ u, act u (f a y) = f a y) ∧ f a y ∈ J ∧
        (∀ i, a i = c i + (1 - zero (c i))) ∧
        (∀ q, y q = e q + (h q - zero (e q))) := by
  classical
  intro A U _ act wt zero hcomm hzero G G₀ Q H₀ L L₀ _ _ _ _ _ _ _ res emb
  intro orig F₁ F₂ trace lift u start scale hstart hscale hres hlift pair dlog hdlog hpair htrace hu
  intro b p h z hb hp c e J f hc he tors
  let bundle := F₁ * (lift 0 * lift 1 * lift 2) * F₁⁻¹ * orig
  let a (i : Fin 7) := c i + (1 - zero (c i))
  let y (j : M) := e j + (h j - zero (e j))
  refine ⟨bundle, a, y, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · simp [bundle, hstart]
  · intro v
    obtain ⟨ho, hf, hl⟩ := hscale v
    simp [bundle, ho, hf, hl]
  · simp only [bundle, map_mul, map_inv, hlift, hres, tors, mul_assoc, inv_mul_cancel_left]
  · have hd (v w : H₀) : pair (dlog (emb (v*w))) =
        pair (dlog (emb v)) + pair (dlog (emb w)) := by
      rw [map_mul, hdlog, map_add, hpair]
    simp only [tors, hd, htrace, hu, add_zero]
  · intro i
    simpa [a] using J.neg_mem (hc i).1
  · intro j
    simpa [y] using J.neg_mem (he j).1
  · have ha (i : Fin 7) : zero (a i) = 1 := by simp [a, hzero]
    have hy (j : M) : zero (y j) = h j := by simp [y, hzero, (hp j).2.1]
    simp only [f, map_add, map_sum, map_mul, fun i => (hb i).1, fun j => (hp j).1, ha, hy]
  · intro v
    have ha (i : Fin 7) : act v (b i * a i) = b i * a i := by
      simp only [a, map_mul, map_add, map_sub, map_one, hcomm, (hb i).2 v, (hc i).2 v]
    have hy (j : M) : act v (p j * y j) = p j * y j := by
      have hh (t : A) (ht : ↑(wt v j) * act v t = t) : act v (p j * t) = p j * t := by
        rw [map_mul, ((hp j).2.2 v).1, mul_comm _ (p j), mul_assoc, ht]
      have he' := hh (e j) ((he j).2 v)
      have hh' := hh (h j) ((hp j).2.2 v).2
      have hz : act v (p j * zero (e j)) = p j * zero (e j) := by
        have h0 := hcomm v (p j * e j)
        rw [he'] at h0
        simpa only [map_mul zero, (hp j).1] using h0
      simp only [y, mul_add, mul_sub, map_add, map_sub, he', hh', hz]
    simp only [f, map_add, map_sum, ha, hy]
  · apply J.add_mem
    · apply J.sum_mem
      intro i _
      exact J.mul_mem_right _ (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
    · apply J.sum_mem
      intro j _
      exact J.mul_mem_right _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))

private theorem mixNak78 {B k ι : Type} [CommRing B] [IsLocalRing B] [Field k]
    [Fintype ι] [DecidableEq ι] (ev : B →+* k) (hev : Function.Surjective ev)
    (I J : Ideal B) (x : ι → B) (T : ι → B →+ k)
    (hi : I = Ideal.span (Set.range x)) (hker : I ≤ RingHom.ker ev) (hj : J ≤ I)
    (ht : ∀ i s t, T i (s*t) = ev s * T i t + T i s * ev t)
    (hx : ∀ i j, T i (x j) = if i = j then 1 else 0)
    (hfull : ∀ j, ∃ y ∈ J, ∀ i, T i y = if i = j then 1 else 0) : J = I := by
  have hxi (i : ι) : x i ∈ I := hi.symm ▸ Ideal.subset_span (Set.mem_range_self i)
  have hzero (i : ι) : ev (x i) = 0 := hker (hxi i)
  have hsm (z : B) (hz : z ∈ I) (hT : ∀ i, T i z = 0) : z ∈ RingHom.ker ev • I := by
    rw [hi] at hz
    obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
    apply Submodule.sum_mem
    intro i _
    have hci : ev (c i) = 0 := by
      simpa [map_sum, ht, hx, hzero] using hT i
    exact Submodule.smul_mem_smul (show c i ∈ RingHom.ker ev from hci) (hxi i)
  have hfg : I.FG := by
    rw [hi]
    exact Submodule.fg_span (Set.finite_range x)
  have hJac : RingHom.ker ev ≤ Ring.jacobson B := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ev)
  refine le_antisymm hj (Submodule.le_of_le_smul_of_le_jacobson hfg hJac ?_)
  conv_lhs => rw [hi]
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨y,hy,hty⟩ := hfull j
  refine Submodule.mem_sup.mpr ⟨y,hy,x j - y,hsm _ (I.sub_mem (hxi j) (hj hy)) ?_,?_⟩
  · intro i
    rw [map_sub, hx, hty, sub_self]
  · exact add_sub_cancel _ _

private theorem mixFix78 {B k ι : Type} [CommRing B] [Field k] [Fintype ι] [DecidableEq ι]
    (ev : B →+* k) (hev : Function.Surjective ev) (J : Ideal B) (T : ι → B →+ k)
    (hj : J ≤ RingHom.ker ev)
    (ht : ∀ i s t, T i (s*t) = ev s * T i t + T i s * ev t)
    (j : ι) (z : B) (hz : z ∈ J)
    (hc : ∀ i, T i z ≠ (if i = j then 1 else 0) →
      ∃ y ∈ J, ∀ u, T u y = if u = i then 1 else 0) :
    ∃ y ∈ J, ∀ i, T i y = if i = j then 1 else 0 := by
  classical
  let f : ι → k := fun i => if i = j then 1 else 0
  have aux (s : Finset ι) : ∃ x ∈ J, ∀ i, T i x = if i ∈ s then f i else T i z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨z, hz, fun i => by simp⟩
    | @insert i s hnot ih =>
      obtain ⟨x,hx,he⟩ := ih
      by_cases hi : T i z = f i
      · refine ⟨x,hx,fun t => ?_⟩
        rw [he]
        by_cases h : t = i
        · subst t
          simp [hi]
        · simp [h]
      obtain ⟨y,hy,hy'⟩ := hc i hi
      obtain ⟨b,hb⟩ := hev (f i - T i z)
      have hy0 : ev y = 0 := hj hy
      refine ⟨x + b*y,J.add_mem hx (J.mul_mem_left b hy),fun t => ?_⟩
      rw [map_add, ht, hy0, mul_zero, add_zero, hb, hy', he]
      by_cases h : t = i
      · subst t
        simp [hnot]
      · simp [h]
  obtain ⟨x,hx,h⟩ := aux Finset.univ
  exact ⟨x,hx, fun i => by simpa [f] using h i⟩

private theorem mixFlag78 {B k M H : Type} [CommRing B] [Field k]
    [Fintype M] [Fintype H] [DecidableEq M] [DecidableEq H]
    (ev : B →+* k) (hev : Function.Surjective ev) (J : Ideal B)
    (T : (Fin 7 → k) × (M → k) × (H → k) → B →+ k)
    (hj : J ≤ RingHom.ker ev)
    (ht : ∀ v s t, T v (s*t) = ev s * T v t + T v s * ev t)
    (hp : ∀ t : M, ∃ y ∈ J, ∀ v, T v y = v.2.1 t)
    (hx : ∀ t : Fin 7, ∃ y ∈ J, ∀ v, v.2.1 = 0 → T v y = v.1 t)
    (hz : ∀ t : H, ∃ y ∈ J, ∀ u, T (0,0,u) y = u t) :
    let e : Fin 7 ⊕ M ⊕ H → (Fin 7 → k) × (M → k) × (H → k) :=
      Sum.elim (fun i => (Pi.single i 1,0,0))
        (Sum.elim (fun i => (0,Pi.single i 1,0)) (fun i => (0,0,Pi.single i 1)))
    ∀ j, ∃ y ∈ J, ∀ i, T (e i) y = if i = j then 1 else 0 := by
  intro e
  let full (j : Fin 7 ⊕ M ⊕ H) := ∃ y ∈ J, ∀ i, T (e i) y = if i = j then 1 else 0
  have hp' (t : M) : full (.inr (.inl t)) := by
    obtain ⟨y,hy,hy'⟩ := hp t
    refine ⟨y,hy,?_⟩
    rintro (i|i|i) <;> rw [hy'] <;> simp [e, Pi.single_apply, eq_comm]
  have hx' (t : Fin 7) : full (.inl t) := by
    obtain ⟨y,hy,hy'⟩ := hx t
    apply mixFix78 ev hev J (fun i => T (e i)) hj (fun i => ht (e i)) (.inl t) y hy
    rintro (i|i|i) hi
    · exact (hi (by rw [hy' _ rfl]; simp [e, Pi.single_apply, eq_comm])).elim
    · exact hp' i
    · exact (hi (by rw [hy' _ rfl]; simp [e])).elim
  rintro (t|t|t)
  · exact hx' t
  · exact hp' t
  obtain ⟨y,hy,hy'⟩ := hz t
  apply mixFix78 ev hev J (fun i => T (e i)) hj (fun i => ht (e i)) (.inr (.inr t)) y hy
  rintro (i|i|i) hi
  · exact hx' i
  · exact hp' i
  · refine (hi ?_).elim
    change T (0,0,Pi.single i 1) y = _
    rw [hy']
    simp [Pi.single_apply, eq_comm]

private theorem mixUpper78 {B M : Type} [CommRing B] [Fintype M]
    (I : Ideal B) (X : Fin 7 → B) (P : M → B) (a c : Fin 7 → B) (y e : M → B)
    (D : B →+ B) (hd : ∀ s t, D (s*t) = s * D t + D s * t)
    (hx : ∀ i, X i ∈ I) (hp : ∀ q, P q ∈ I)
    (ha : ∀ i, a i - c i ∈ I) (hy : ∀ q, y q - e q ∈ I)
    (hc : (∑ i, D (X i) * c i) + (∑ q, D (P q) * e q) ∈ I) :
    D ((∑ i, X i * a i) + ∑ q, P q * y q) ∈ I := by
  have hterm (x u t : B) (h1 : x ∈ I) (h2 : u - t ∈ I) :
      D (x * u) - D x * t ∈ I := by
    rw [hd, add_sub_assoc, ← mul_sub]
    exact I.add_mem (I.mul_mem_right _ h1) (I.mul_mem_left _ h2)
  have hfirst : D (∑ i, X i * a i) - (∑ i, D (X i) * c i) ∈ I := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact I.sum_mem fun i _ => hterm _ _ _ (hx i) (ha i)
  have hsecond : D (∑ q, P q * y q) - (∑ q, D (P q) * e q) ∈ I := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact I.sum_mem fun q _ => hterm _ _ _ (hp q) (hy q)
  rw [map_add]
  have h := I.add_mem (I.add_mem hfirst hsecond) hc
  rw [sub_add_sub_comm, sub_add_cancel] at h
  exact h

private theorem mixRank78 {B k M H : Type} [CommRing B] [IsLocalRing B] [Field k]
    [Fintype M] [Fintype H] [DecidableEq M] [DecidableEq H]
    (ev : B →+* k) (hev : Function.Surjective ev) (I J : Ideal B) (X : Fin 7 → B) (P : M → B) (Z : H → B)
    (T : (Fin 7 → k) × (M → k) × (H → k) → B →+ k)
    (hi : I = Ideal.span (Set.range X ∪ Set.range P ∪ Set.range Z))
    (hker : I ≤ RingHom.ker ev) (hj : J ≤ I)
    (ht : ∀ v s t, T v (s*t) = ev s * T v t + T v s * ev t)
    (htx : ∀ v i, T v (X i) = v.1 i)
    (htp : ∀ v q, T v (P q) = v.2.1 q)
    (htz : ∀ v q, T v (Z q) = v.2.2 q)
    (hp : ∀ t : M, ∃ y ∈ J, ∀ v, T v y = v.2.1 t)
    (hx : ∀ t : Fin 7, ∃ y ∈ J, ∀ v, v.2.1 = 0 → T v y = v.1 t)
    (hz : ∀ t : H, ∃ y ∈ J, ∀ u, T (0,0,u) y = u t) : J = I := by
  let e : Fin 7 ⊕ M ⊕ H → (Fin 7 → k) × (M → k) × (H → k) :=
    Sum.elim (fun i => (Pi.single i 1,0,0))
      (Sum.elim (fun i => (0,Pi.single i 1,0)) (fun i => (0,0,Pi.single i 1)))
  refine mixNak78 ev hev I J (Sum.elim X (Sum.elim P Z)) (fun i => T (e i)) ?_
    hker hj (fun i => ht (e i)) ?_ (mixFlag78 ev hev J T (hj.trans hker) ht hp hx hz)
  · simp [hi, Set.union_assoc]
  · rintro (i|i|i) (j|j|j) <;> simp [e, htx, htp, htz, Pi.single_apply, eq_comm]

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.MixedEnlargementAndTorsorCriticalIdeal : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 3] (r n m : ℕ) (_ : 0 < r),
      let d := (![r+1+81*r,143*r,59*r] : Fin 3 → ℕ)
      let M := Fin n
      let H := Σ w : Fin 3, Fin (d w)
      let V := (Fin 7 → k) × (M → k) × (H → k)
      let C := ∀ w : Fin 3, (Fin (d w) → k) →ₗ[k] (Fin m → k)
      ∀ (pp : ∀ w : Fin 3, (Fin m → k) →ₗ[k] (Fin (d w) → k))
        (_ : ∀ w, Function.Surjective (pp w))
        (R : (M → k) →ₗ[k] (H → k)) (_ : Function.Surjective R)
        (weight : M → Fin 3)
        (_ : ∀ w : Fin 3, ∀ (x : M → k) (t : H),
          R (fun i => if weight i = w then x i else 0) t =
          if t.1 = w then R x t else 0),
        ∃ (l : C) (N : (H → k) →ₗ[k] (M → k)),
          (∀ w x, pp w (l w x) = x) ∧ (∀ z, R (N z) = z) ∧
          (∀ (w : Fin 3) (t : Fin (d w)) (j : M), weight j ≠ w →
            N (fun i => if i = (⟨w,t⟩ : H) then 1 else 0) j = 0) ∧
          (Function.Bijective (fun v : k × (H → k) =>
            (v.1, fun i : H => pp i.1 (l i.1 (fun j => v.2 ⟨i.1,j⟩)) i.2))) ∧
          (∀ (Y : Type) [AddCommGroup Y] [Module k Y]
            (ks : ((Fin 8 → k) × (M → k)) →ₗ[k] Y)
            (newer : (H → k) →ₗ[k] Y), Function.Surjective ks →
            Function.Surjective (fun v : ((Fin 8 → k) × (M → k)) × (H → k) =>
              (ks v.1 + newer v.2, v.2))) ∧
          ∀ (A U : Type) [CommRing A]
            (act : U → A →+* A) (wt : U → M → Aˣ) (zero : A →+* A)
            (_ : ∀ u a, act u (zero a) = zero (act u a))
            (_ : ∀ a, zero (zero a) = zero a)
            (G G₀ Q H₀ L L₀ : Type) [Group G] [Group G₀] [Group Q] [Group H₀] [AddCommGroup L] [AddCommGroup L₀]
            [DistribMulAction Q L] (res : G →* Q) (emb : H₀ →* Q)
            (orig F₁ F₂ : G) (trace : H₀) (lift : Fin 3 → G) (u : Fin 3 → H₀)
            (start : G →* G₀) (scale : U → G →* G)
            (_ : ∀ i, start (lift i) = 1)
            (_ : ∀ v, scale v orig = orig ∧ scale v F₁ = F₁ ∧
              ∀ i, scale v (lift i) = lift i)
            (_ : res orig = res F₁ * emb trace * res F₂)
            (_ : ∀ i, res (lift i) = emb (u i))
            (pair : L →+ L₀) (dlog : Q → L)
            (_ : ∀ q t, dlog (q*t) = dlog q + q • dlog t)
            (_ : ∀ x v, pair (emb x • v) = pair v)
            (_ : pair (dlog (emb trace)) = 0)
            (_ : ∀ i, pair (dlog (emb (u i))) = 0)
            (b : Fin 7 → A) (p h : M → A) (z : H → A)
            (_ : ∀ i, zero (b i) = b i ∧ ∀ u, act u (b i) = b i)
            (_ : ∀ j, zero (p j) = p j ∧ zero (h j) = h j ∧ ∀ u,
              act u (p j) = ↑(wt u j) * p j ∧ ↑(wt u j) * act u (h j) = h j)
            (c : Fin 7 → A) (e : M → A),
            let J := Ideal.span (Set.range b ∪ Set.range p ∪ Set.range z)
            let f := fun (a : Fin 7 → A) (y : M → A) =>
              (∑ i, b i * a i) + ∑ j, p j * y j
            (∀ i, zero (c i) - 1 ∈ J ∧ ∀ u, act u (c i) = c i) →
            (∀ j, zero (e j) - h j ∈ J ∧ ∀ u, ↑(wt u j) * act u (e j) = e j) →
            let tors := u 0 * u 1 * u 2 * trace
            ∃ (bundle : G) (a : Fin 7 → A) (y : M → A),
              bundle = F₁ * (lift 0 * lift 1 * lift 2) * F₁⁻¹ * orig ∧
              start bundle = start orig ∧ (∀ v, scale v bundle = bundle) ∧
              res bundle = res F₁ * emb tors * res F₂ ∧ pair (dlog (emb tors)) = 0 ∧
              (∀ i, a i - c i ∈ J) ∧ (∀ j, y j - e j ∈ J) ∧
              zero (f a y) = f (fun _ => 1) h ∧
              (∀ u, act u (f a y) = f a y) ∧ f a y ∈ J ∧
              ∀ (B : Type) [CommRing B] [IsLocalRing B] (j : A →+* B) (ev : B →+* k) (T : V → B →+ k)
                (ds : Set (B →+ B)),
                let I := J.map j
                let X := fun i => j (b i)
                let P := fun q => j (p q)
                let Z := fun q => j (z q)
                let Y := fun q => j (h q)
                let fixed := fun D : B →+ B =>
                  (∀ w, ev (D (j (zero w))) = ev (D (j w))) ∧
                  (∀ i, ev (D (X i)) = 0) ∧ (∀ q, ev (D (P q)) = 0)
                Function.Surjective ev → I ≤ RingHom.ker ev →
                (∀ v s t, T v (s*t) = ev s * T v t + T v s * ev t) →
                (∀ v w, T v (j (zero w)) = T v (j w) ∧ ev (j (zero w)) = ev (j w)) →
                (∀ v i, T v (X i) = v.1 i) →
                (∀ v q, T v (P q) = v.2.1 q) →
                (∀ v q, T v (Z q) = v.2.2 q) →
                (∀ u q, T (0,0,u) (Y q) = N u q) →
                (∀ D ∈ ds, ∀ s t, D (s*t) = s * D t + D s * t) →
                (∀ D ∈ ds,
                  (∑ i, D (X i) * j (c i)) + (∑ q, D (P q) * j (e q)) ∈ I) →
                (∀ t : M, ∃ D ∈ ds, fixed D ∧
                  (∀ q, ev (D (Y q)) = if t = q then 1 else 0) ∧
                  (∀ v i, T v (D (X i)) = 0) ∧ (∀ v q, T v (D (P q)) = 0)) →
                (∀ t : Fin 7, ∃ D ∈ ds, fixed D ∧
                  (∀ v : V, v.2.1 = 0 →
                    (∀ i, T v (D (X i)) = if i = t then v.1 i else 0) ∧
                    (∀ q, T v (D (P q)) = 0))) →
                (∀ t : H, ∃ D ∈ ds,
                  (∀ u i, T (0,0,u) (D (X i)) = 0) ∧
                  (∀ u q, T (0,0,u) (D (P q)) = 0) ∧
                  (∀ w : M → k, (∑ q, w q * ev (D (P q))) =
                    - ∑ i, R w ⟨t.1,i⟩ * pp t.1 (l t.1
                      (fun i => if i = t.2 then 1 else 0)) i)) →
                Ideal.span ((fun D : B →+ B => D (j (f a y))) '' ds) = I) := by
  classical
  intro k _ _ r n m hr d M H V C pp hpp R hR weight hw
  obtain ⟨l,N,hl,hN,hwt,hbij,hsur⟩ := mixLin78 k r n m hr pp hpp R hR weight hw
  refine ⟨l,N,hl,hN,hwt,hbij,hsur,?_⟩
  intro A U _ act wt zero hcomm hzero G G₀ Q H₀ L L₀ _ _ _ _ _ _ _
    res emb orig F₁ F₂ trace lift u start scale hstart hscale hres hlift
    pair dlog hdlog hpair htrace hu b p h z hb hp c e J f hc he tors
  obtain ⟨bundle,a,y,hbundle,hst,hsc,hrb,hpa,hac,hye,hze,hact,hmem,ha,hy⟩ :=
    mixGroup78 M H A U act wt zero hcomm hzero G G₀ Q H₀ L L₀ res emb orig F₁ F₂
      trace lift u start scale hstart hscale hres hlift pair dlog hdlog hpair htrace hu
      b p h z hb hp c e hc he
  refine ⟨bundle,a,y,hbundle,hst,hsc,hrb,hpa,hac,hye,hze,hact,hmem,?_⟩
  intro B _ _ j ev T ds I X P Z Y fixed hev hker ht ht0 htx htp htz hty hd
    hsum hdP hdX hdZ
  let K := Ideal.span ((fun D : B →+ B => D (j (f a y))) '' ds)
  have hi : I = Ideal.span (Set.range X ∪ Set.range P ∪ Set.range Z) := by
    simp only [I, J, X, P, Z, Ideal.map_span, Set.image_union, Set.range_comp']
  have hxi (i : Fin 7) : X i ∈ I := by
    rw [hi]
    exact Ideal.subset_span (Or.inl (Or.inl (Set.mem_range_self i)))
  have hpi (q : M) : P q ∈ I := by
    rw [hi]
    exact Ideal.subset_span (Or.inl (Or.inr (Set.mem_range_self q)))
  have hx0 (i : Fin 7) : ev (X i) = 0 := hker (hxi i)
  have hp0 (q : M) : ev (P q) = 0 := hker (hpi q)
  have hfe : j (f a y) = (∑ i, X i * j (a i)) + ∑ q, P q * j (y q) := by
    simp only [f, X, P, map_add, map_sum, map_mul]
  have hki : K ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨D,hD,rfl⟩
    rw [hfe]
    refine mixUpper78 I X P (fun i => j (a i)) (fun i => j (c i)) (fun q => j (y q))
      (fun q => j (e q)) D (hd D hD) hxi hpi ?_ ?_ (hsum D hD)
    · intro i
      rw [← map_sub]
      exact Ideal.mem_map_of_mem j (hac i)
    · intro q
      rw [← map_sub]
      exact Ideal.mem_map_of_mem j (hye q)
  have hm (D : B →+ B) (hD : D ∈ ds) : D (j (f a y)) ∈ K :=
    Ideal.subset_span ⟨D,hD,rfl⟩
  have hta (v : V) (i : Fin 7) : T v (j (a i)) = 0 := by
    have h1 := ht v 1 1
    have ht1 : T v 1 = 0 := by simpa using h1.symm
    rw [ha, map_add, map_sub, map_one, map_add, map_sub, ht1, (ht0 v (c i)).1]
    abel
  have hty' (v : V) (q : M) : T v (j (y q)) = T v (Y q) := by
    rw [hy, map_add, map_sub, map_add, map_sub, (ht0 v (e q)).1]
    dsimp only [Y]
    abel
  have hea (i : Fin 7) : ev (j (a i)) = 1 := by
    rw [ha, map_add, map_sub, map_one, map_add, map_sub, map_one, (ht0 0 (c i)).2]
    abel
  have formD (D : B →+ B) (hD : D ∈ ds) (v : V) :
      T v (D (j (f a y))) =
        (∑ i, (v.1 i * ev (D (j (a i))) + T v (D (X i)))) +
        ∑ q, (v.2.1 q * ev (D (j (y q))) +
          (ev (D (P q)) * T v (Y q) + T v (D (P q)) * ev (j (y q)))) := by
    rw [hfe]
    simp only [map_add, map_sum, hd D hD, ht, hx0, hp0, htx, htp, hta, hty', hea,
      zero_mul, mul_zero, mul_one, zero_add]
  have fixedD (D : B →+ B) (hD : D ∈ ds) (hf : fixed D) (v : V) :
      T v (D (j (f a y))) =
        (∑ i, T v (D (X i))) + ∑ q,
          (v.2.1 q * ev (D (Y q)) + T v (D (P q)) * ev (j (y q))) := by
    have h1 := hd D hD 1 1
    have hd1 : D 1 = 0 := by simpa using h1.symm
    have hda (i : Fin 7) : ev (D (j (a i))) = 0 := by
      rw [ha,map_add,map_sub,map_one,map_add,map_sub,hd1,map_add,map_sub,map_zero,hf.1]
      abel
    have hdy (q : M) : ev (D (j (y q))) = ev (D (Y q)) := by
      rw [hy,map_add,map_sub,map_add,map_sub,map_add,map_sub,hf.1]
      dsimp only [Y]
      abel
    rw [formD D hD]
    simp only [hda,hdy,hf.2.2,mul_zero,zero_mul,zero_add]
  refine mixRank78 ev hev I K X P Z T hi hker hki ht htx htp htz ?_ ?_ ?_
  · intro t
    obtain ⟨D,hD,hf,hdY,hdx,hdp⟩ := hdP t
    refine ⟨_,hm D hD,fun v => ?_⟩
    rw [fixedD D hD hf]
    simp [hdY,hdx,hdp]
  · intro t
    obtain ⟨D,hD,hf,hh⟩ := hdX t
    refine ⟨_,hm D hD,fun v hv => ?_⟩
    rw [fixedD D hD hf]
    simp [(hh v hv).1,(hh v hv).2,hv]
  · intro t
    obtain ⟨D,hD,hdx,hdp,hrow⟩ := hdZ t
    refine ⟨_,K.neg_mem (hm D hD),fun w => ?_⟩
    rw [map_neg,formD D hD]
    simp only [hdx,hdp,hty,Pi.zero_apply,zero_mul,zero_add,add_zero,
      Finset.sum_const_zero]
    have hrow' := hrow (N w)
    rw [hN] at hrow'
    simp only [hl] at hrow'
    simp [mul_comm (ev (D (P _))), hrow']

