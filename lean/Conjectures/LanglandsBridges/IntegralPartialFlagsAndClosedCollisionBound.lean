import Mathlib

set_option maxHeartbeats 1200000 in
private theorem ifRootBound : (by
  classical
  exact
    let D := Fin 6 → ℕ
    let positive := fun u : D =>
        (∑ j, u j * u j) = 1 + u 0 * (u 1 + u 2 + u 4) + u 2*u 3 + u 4*u 5
    let wt := fun w u : D => ∑ j, u j * w j
    ∀ roots : Finset D,
      let orb := fun w : D => ∑ u ∈ roots, wt w u
      let fiber := fun w : D => ∑ u ∈ roots, (wt w u - 1)
      (∀ u : D, (u ∈ roots ↔ positive u)) →
      ∀ w : D, (w ≠ 0 → fiber w + 16 ≤ orb w)) := by
  intro D positive wt roots orb fiber hr w hw
  let S : Finset D := ([
      ![0,0,0,0,0,1], ![0,0,0,0,1,0], ![0,0,0,0,1,1], ![0,0,0,1,0,0],
      ![0,0,1,0,0,0], ![0,0,1,1,0,0], ![0,1,0,0,0,0], ![1,0,0,0,0,0],
      ![1,0,0,0,1,0], ![1,0,0,0,1,1], ![1,0,1,0,0,0], ![1,0,1,0,1,0],
      ![1,0,1,0,1,1], ![1,0,1,1,0,0], ![1,0,1,1,1,0], ![1,0,1,1,1,1],
      ![1,1,0,0,0,0], ![1,1,0,0,1,0], ![1,1,0,0,1,1], ![1,1,1,0,0,0],
      ![1,1,1,0,1,0], ![1,1,1,0,1,1], ![1,1,1,1,0,0], ![1,1,1,1,1,0],
      ![1,1,1,1,1,1], ![2,1,1,0,1,0], ![2,1,1,0,1,1], ![2,1,1,0,2,1],
      ![2,1,1,1,1,0], ![2,1,1,1,1,1], ![2,1,1,1,2,1], ![2,1,2,1,1,0],
      ![2,1,2,1,1,1], ![2,1,2,1,2,1], ![3,1,2,1,2,1], ![3,2,2,1,2,1]] : List D).toFinset
  have hs : (∀ u ∈ S, positive u) ∧ ∀ i : Fin 6, 16 ≤ (S.filter fun u => 0 < u i).card := by
    unfold S positive D
    decide +kernel
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    exact hw (funext fun j => Nat.eq_zero_of_le_zero (h j))
  let T := roots.filter (fun u => 0 < wt w u)
  have hsub : S.filter (fun u => 0 < u i) ⊆ T := by
    intro u hu
    obtain ⟨hu,hui⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨(hr u).mpr (hs.1 u hu), ?_⟩
    exact lt_of_lt_of_le (Nat.mul_pos hui hi)
      (Finset.single_le_sum (f := fun j => u j * w j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have ht : 16 ≤ T.card := (hs.2 i).trans (Finset.card_le_card hsub)
  have he : fiber w + T.card = orb w := by
    have hcard : T.card = ∑ u ∈ roots, if 0 < wt w u then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp [T]
    unfold fiber orb
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split <;> omega
  exact (Nat.add_le_add_left ht (fiber w)).trans_eq he

private theorem ifLossBound : (by
  classical
  exact
    ∀ (r : ℕ) (q : Fin r → ℕ),
      let n := ∑ i, q i
      let D := Fin 6 → ℕ
      let c : D := ![6, 3, 5, 4, 4, 2]
      let delta : D := ![2, 1, 2, 2, 1, 0]
      ∀ (R K k : Type) [CommRing R] [Field K] [Field k]
        (ι : R →+* K) (φ : R →+* k) (losses : Finset D),
      Function.Injective ι →
      (∀ m ∈ losses, ∀ j : Fin 6,
          ∃ (a : Fin r → R) (b : Fin r → D) (M : ℕ) (F : Polynomial R),
            Function.Injective a ∧ (∀ i, φ (a i) = 0) ∧
            (∀ i l, delta l ≤ b i l) ∧
            3 * m j ≤ n * c j ∧ n * c j - 3 * m j ≤ r * M ∧
            (F.map φ).coeff (r * M - (n * c j - 3 * m j)) ≠ 0 ∧
            ∀ i, 3 * b i j ≤ q i * c j ∧ q i * c j - 3 * b i j ≤ M ∧
              ((Polynomial.X : Polynomial K) - Polynomial.C (ι (a i))) ^ (M - (q i * c j - 3 * b i j)) ∣
                F.map ι) →
      ∀ m ∈ losses, ∀ j, r * delta j ≤ m j) := by
  classical
  intro r q n D c delta R K k _ _ _ ι φ losses hi h m hm j
  obtain ⟨a, b, M, F, ha, hφ, hd, hm₁, hm₂, hcoeff, hb⟩ := h m hm j
  let e := fun i => M - (q i * c j - 3 * b i j)
  let P : Polynomial R := ∏ i, (Polynomial.X - Polynomial.C (a i)) ^ e i
  have hmon : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C (a i)).pow _
  have hdiv : P ∣ F := by
    apply (Polynomial.map_dvd_map ι hi hmon).mp
    dsimp only [P]
    simp only [Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    refine Fintype.prod_dvd_of_coprime (fun i i' hne => ?_) fun i => (hb i).2.2
    exact (Polynomial.pairwise_coprime_X_sub_C (hi.comp ha) hne).pow
  have hpow : (Polynomial.X : Polynomial k) ^ (∑ i, e i) ∣ F.map φ := by
    simpa only [P, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, hφ, map_zero, sub_zero, Finset.prod_pow_eq_pow_sum] using
      Polynomial.map_dvd φ hdiv
  have he : (∑ i, e i) ≤ r * M - (n * c j - 3 * m j) :=
    le_of_not_gt fun hh => hcoeff (Polynomial.X_pow_dvd_iff.mp hpow _ hh)
  have hle (i : Fin r) : M + 3 * delta j ≤ e i + q i * c j := by
    have := hd i j
    have := (hb i).1
    dsimp only [e]
    omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_add, Nat.mul_left_comm r 3, Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  change r * M + 3 * (r * delta j) ≤ (∑ i, e i) + n * c j at hs
  omega

private theorem ifSizeBound : (by
  classical
  exact
    ∀ (r : ℕ) (q : Fin r → ℕ),
      1 ≤ r → (∀ i, 5 ≤ q i) →
      let n := ∑ i, q i
      let D := Fin 6 → ℕ
      let delta : D := ![2, 1, 2, 2, 1, 0]
      let ht := fun m : D => ∑ j, m j
      ∀ (orb fiber : D → ℕ)
        (P : Fin r → D → Type) (inc : ∀ i w, Set (P i w))
        (losses : Finset D) (sdim : D → ℕ),
      (∀ i w, (inc i w).Finite) →
      (∀ w : D, (w ≠ 0 → fiber w + 16 ≤ orb w)) →
      fiber 0 = 0 →
      (∀ m ∈ losses,
          ∃ (b w : Fin r → D) (X : Type)
            (flag : X → ∀ i, P i (w i))
            (sz : Set X → ℕ) (dimTotal : ℕ),
            (∀ i j, delta j ≤ b i j) ∧
            (∀ i, orb (w i) + 2 * ht (b i) = 16 * q i) ∧
            (∀ x i, flag x i ∈ inc i (w i)) ∧
            sz ∅ = 0 ∧
            (∀ U V, sz (U ∪ V) ≤ max (sz U) (sz V)) ∧
            (∀ p : ∀ i, P i (w i), sz {x | flag x = p} ≤ ∑ i, fiber (w i)) ∧
            (if r = 1 then sdim m ≤ sz Set.univ
             else sdim m + 1 ≤ dimTotal ∧ dimTotal = sz Set.univ + 1)) →
      losses.sup sdim ≤ 16 * (n - 2 * r)) := by
  classical
  intro r q _ hq n D delta ht orb fiber P inc losses sdim hinc hgap hzero hdata
  apply Finset.sup_le
  intro m hm
  obtain ⟨b,w,X,flag,sz,dimTotal,hb,horb,hflag,hempty,hunion,hfiber,hdim⟩ := hdata m hm
  have hfinite : (Set.range flag).Finite := by
    apply (Set.Finite.pi' (t := fun i => inc i (w i)) (fun i => hinc i (w i))).subset
    rintro _ ⟨x,rfl⟩
    exact hflag x
  have hbound (s : Finset (∀ i, P i (w i))) :
      sz {x | flag x ∈ s} ≤ ∑ i, fiber (w i) := by
    induction s using Finset.induction_on with
    | empty => simp [hempty]
    | @insert p s _ ih =>
      have he : {x | flag x ∈ insert p s} = {x | flag x = p} ∪ {x | flag x ∈ s} := by
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_union]
      rw [he]
      exact (hunion _ _).trans (max_le (hfiber p) ih)
  have hall : sz Set.univ ≤ ∑ i, fiber (w i) := by
    have he : {x | flag x ∈ hfinite.toFinset} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.Finite.mem_toFinset, Set.mem_univ, iff_true]
      exact ⟨x,rfl⟩
    rw [← he]
    exact hbound _
  have hsize : sdim m ≤ sz Set.univ := by
    split at hdim
    · exact hdim
    · omega
  have hd : ht delta = 8 := by norm_num [ht,delta,Fin.sum_univ_succ]
  have hi (i : Fin r) : fiber (w i) + 32 ≤ 16 * q i := by
    by_cases hw : w i = 0
    · rw [hw,hzero]
      have := hq i
      omega
    have hht : ht delta ≤ ht (b i) := Finset.sum_le_sum (fun j _ => hb i j)
    have := hgap (w i) hw
    have := horb i
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at hsum
  unfold n
  omega

theorem Conjectures.LanglandsBridges.IntegralPartialFlagsAndClosedCollisionBound : (by
  classical
  exact
    ∀ (r : ℕ) (q : Fin r → ℕ),
      1 ≤ r → (∀ i, 5 ≤ q i) →
      let n := ∑ i, q i
      let N := if Even n then n else n + 1
      let D := Fin 6 → ℕ
      let c : D := ![6, 3, 5, 4, 4, 2]
      let delta : D := ![2, 1, 2, 2, 1, 0]
      let ht := fun m : D => ∑ j, m j
      let positive := fun u : D =>
        (∑ j, u j * u j) = 1 + u 0 * (u 1 + u 2 + u 4) + u 2*u 3 + u 4*u 5
      let wt := fun w u : D => ∑ j, u j * w j
      ∀ (roots : Finset D) (R K k : Type) [CommRing R] [Field K] [Field k]
        (ι : R →+* K) (φ : R →+* k)
        (losses : Finset D) (sdim : D → ℕ)
        (B : Type) [TopologicalSpace B] (o t : B)
        (P Q : Fin r → D → Type) [∀ i w, TopologicalSpace (Q i w)]
        (base : ∀ i w, P i w)
        (read : ∀ i w, B → P i w → D → K)
        (inv : ∀ i w, P i w → Fin 6 → Fin 6 → ℤ)
        (pi : ∀ i w, Q i w → B) (bad : ∀ i w, Set (Q i w)),
        let orb := fun w : D => ∑ u ∈ roots, wt w u
        let fiber := fun w : D => ∑ u ∈ roots, (wt w u - 1)
        let rt := fun u : D => fun j => (u j : ℤ)
        let inc := fun (i : Fin r) (w : D) (y : B) => {p : P i w | ∀ u ∈ roots,
          (0 < wt w u → read i w y p u = 0)}
        (∀ u : D, (u ∈ roots ↔ positive u)) →
        Function.Injective ι →
        o ∈ closure ({t} : Set B) →
        (∀ i w, IsClosedMap (pi i w) ∧ IsClosed (bad i w) ∧
          ∀ y, ((inc i w y).Finite ↔ ∀ z ∈ bad i w, pi i w z ≠ y)) →
        (∀ i w, base i w ∈ inc i w o) →
        (∀ i w (p : P i w), (p ≠ base i w →
          (∀ j, ∃ u ∈ roots, inv i w p j = rt u ∨ inv i w p j = -(rt u)) ∧
          (∃ u ∈ roots, ∃ l, (∑ j, (u j : ℤ) * inv i w p j l) < 0) ∧
          (∀ j u, (u ∈ roots → inv i w p j = -(rt u) →
            0 < wt w u ∧ read i w o p u ≠ 0)))) →
        (∀ m ∈ losses,
          ∃ (b w : Fin r → D) (X : Type)
            (flag : X → ∀ i, P i (w i))
            (sz : Set X → ℕ) (dimTotal : ℕ),
            (∀ i j, delta j ≤ b i j) ∧
            (∀ i, orb (w i) + 2 * ht (b i) = 16 * q i) ∧
            (∀ x i, flag x i ∈ inc i (w i) t) ∧
            sz ∅ = 0 ∧
            (∀ U V, sz (U ∪ V) ≤ max (sz U) (sz V)) ∧
            (∀ p : ∀ i, P i (w i), sz {x | flag x = p} ≤ ∑ i, fiber (w i)) ∧
            (if r = 1 then sdim m ≤ sz Set.univ
             else sdim m + 1 ≤ dimTotal ∧ dimTotal = sz Set.univ + 1)) →
        (∀ m ∈ losses, ∀ j : Fin 6,
          ∃ (a : Fin r → R) (b : Fin r → D) (M : ℕ) (F : Polynomial R),
            Function.Injective a ∧ (∀ i, φ (a i) = 0) ∧
            (∀ i l, delta l ≤ b i l) ∧
            3 * m j ≤ n * c j ∧ n * c j - 3 * m j ≤ r * M ∧
            (F.map φ).coeff (r * M - (n * c j - 3 * m j)) ≠ 0 ∧
            ∀ i, 3 * b i j ≤ q i * c j ∧ q i * c j - 3 * b i j ≤ M ∧
              ((Polynomial.X : Polynomial K) - Polynomial.C (ι (a i))) ^ (M - (q i * c j - 3 * b i j)) ∣
                F.map ι) →
        (∀ i w,
          (∀ p : P i w, (p ≠ base i w → ∃ j, ∃ u ∈ roots,
            inv i w p j = -(rt u) ∧ 0 < wt w u ∧ read i w o p u ≠ 0)) ∧
          inc i w o = {base i w} ∧
          IsOpen {y : B | (inc i w y).Finite} ∧ (inc i w t).Finite) ∧
        (∀ w : D, (w ≠ 0 → fiber w + 16 ≤ orb w)) ∧
        (∀ m ∈ losses, ∀ j, r * delta j ≤ m j) ∧
        losses.sup sdim ≤ 16 * (n - 2 * r) ∧
        ht (r • delta) = 8 * r ∧ 2 * ht (r • delta) = 16 * r ∧
        ∀ (E : Type) [Field E] [CharZero E] (j : ℤ)
          (U Y Z G V : Type)
          [AddCommGroup U] [Module E U] [AddCommGroup Y] [Module E Y]
          [AddCommGroup Z] [Module E Z] [FiniteDimensional E Z]
          [AddCommGroup G] [Module E G] [AddCommGroup V] [Module E V]
          (ext : U →ₗ[E] Y) (res : Y →ₗ[E] Z)
          (spU : U →ₗ[E] V) (spY : Y ≃ₗ[E] G) (extG : V →ₗ[E] G),
          LinearMap.range ext = LinearMap.ker res →
          (∀ u, spY (ext u) = extG (spU u)) → (∀ v : V, v = 0) →
          Function.Injective res ∧
          ∀ t : ℤ → ℕ,
            let basis := Fin (t (j - (N : ℤ))) ×
              (∀ i : Fin r, {s : Finset (Fin 27) // s.card = q i})
            (Nonempty (Y ≃ₗ[E] (basis → E)) →
              t (j - (N : ℤ)) * (∏ i, Nat.choose 27 (q i)) ≤ Module.finrank E Z)) := by
  classical
  intro r q hr hq n N D c delta ht positive wt roots R K k _ _ _ ι φ losses sdim
    B _ o t P Q _ base read inv pi bad orb fiber rt inc hroots hi hot hclosed hb hneg hsize hdiv
  have hf : (∀ i w,
          (∀ p : P i w, (p ≠ base i w → ∃ j, ∃ u ∈ roots,
            inv i w p j = -(rt u) ∧ 0 < wt w u ∧ read i w o p u ≠ 0)) ∧
          inc i w o = {base i w} ∧
          IsOpen {y : B | (inc i w y).Finite} ∧ (inc i w t).Finite) := by
    intro i w
    have hn : ∀ p : P i w, p ≠ base i w → ∃ j, ∃ u ∈ roots,
        inv i w p j = -(rt u) ∧ 0 < wt w u ∧ read i w o p u ≠ 0 := by
      intro p hp
      obtain ⟨hj, ⟨v, _, l, hlt⟩, hh⟩ := hneg i w p hp
      by_contra hc
      apply (not_le_of_gt hlt)
      apply Finset.sum_nonneg
      intro j _
      obtain ⟨u, hu, he | he⟩ := hj j
      · rw [he]
        simp only [rt]
        positivity
      · exact (hc ⟨j, u, hu, he, hh j u hu he⟩).elim
    have he : inc i w o = {base i w} := by
      ext p
      constructor
      · intro hp
        change p = base i w
        by_contra hne
        obtain ⟨_, u, hu, _, hw, hz⟩ := hn p hne
        exact hz (hp u hu hw)
      · rintro (rfl : p = base i w)
        exact hb i w
    obtain ⟨hp, hbad, hfin⟩ := hclosed i w
    have ho : IsOpen {y : B | (inc i w y).Finite} := by
      have hs : {y : B | (inc i w y).Finite} = (pi i w '' bad i w)ᶜ := by
        ext y
        simp only [Set.mem_ofPred_eq, hfin, Set.mem_compl_iff, Set.mem_image, not_exists,
          not_and, ne_eq]
      rw [hs]
      exact (hp _ hbad).isOpen_compl
    have hfo : (inc i w o).Finite := he.symm ▸ Set.finite_singleton _
    obtain ⟨y, hy, hyt⟩ := (mem_closure_iff.mp hot) _ ho hfo
    rw [Set.mem_singleton_iff] at hyt
    exact ⟨hn, he, ho, hyt ▸ hy⟩
  have hw := ifRootBound roots hroots
  have hz : fiber 0 = 0 := by
    have zz : ∀ i, (0 : D) i = 0 := fun _ => rfl
    simp [fiber, wt, zz]
  have hm := ifLossBound r q R K k ι φ losses hi hdiv
  have hd := ifSizeBound r q hr hq orb fiber P (fun i w => inc i w t) losses sdim
    (fun i w => (hf i w).2.2.2) hw hz hsize
  have ht : ht (r • delta) = 8 * r := by
    have hh' : ∀ j, (r • delta) j = r * delta j := fun j => nsmul_eq_mul r (delta j)
    simp only [ht, hh']
    rw [← Finset.mul_sum, mul_comm]
    have hh : ∑ j, delta j = 8 := by simp [delta, Fin.sum_univ_succ]
    rw [hh]
  refine ⟨hf, hw, hm, hd, ht, by rw [ht]; ring, ?_⟩
  intro E _ _ j U Y Z G V _ _ _ _ _ _ _ _ _ _ _ ext res spU spY extG hrange hext hv
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, ← hrange, LinearMap.range_eq_bot]
    ext u
    apply spY.injective
    rw [hext, hv (spU u), map_zero, LinearMap.zero_apply, map_zero]
  refine ⟨hinj, ?_⟩
  intro t basis h
  obtain ⟨e⟩ := h
  have le := LinearMap.finrank_le_finrank_of_injective hinj
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card] at le
  simpa only [basis, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_finset_len] using le
