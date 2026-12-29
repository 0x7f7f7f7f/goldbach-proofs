import Mathlib

namespace ArtinSeat

theorem collapse {A J : Type} [CommRing A] [Fintype J] [DecidableEq J]
    (t u : J → A) (j₀ : J) (n : ℕ) (htu : (∑ i, t i * u i) = 0)
    (a : (m : ℕ) → (Fin m → J) → A)
    (ha : ∀ m, m < n → ∃ H : Fin m → (Fin m → J) → A, ∀ x : Fin m → J,
      a m x = (∑ i : J, t i * a (m+1) (Fin.cons i x)) +
        ∑ j : Fin m, u (x j) * H j (Function.update x j j₀)) :
    a 0 (fun _ => j₀) ∈ (Ideal.span (Set.range t)) ^ n := by
  classical
  let w := fun {m : ℕ} (x : Fin m → J) => ∏ i, t (x i)
  let F := fun m : ℕ => ∑ x : Fin m → J, w x * a m x
  have cancel (m : ℕ) (j : Fin m) (H : (Fin m → J) → A) :
      (∑ x : Fin m → J, w x * (u (x j) * H (Function.update x j j₀))) = 0 := by
    let e := Equiv.funSplitAt j J
    let R := fun y : {i : Fin m // i ≠ j} → J =>
      let z := e.symm (j₀, y)
      (∏ i ∈ Finset.univ.erase j, t (z i)) * H z
    calc
      _ = ∑ q : J × ({i : Fin m // i ≠ j} → J), t q.1 * u q.1 * R q.2 := by
        refine Fintype.sum_equiv e _ _ ?_
        intro x
        have he : e.symm (j₀, (e x).2) = Function.update x j j₀ := by
          funext i
          by_cases hi : i = j
          · subst i
            simp [e]
          · simp [e, hi]
        have hp : (∏ i ∈ Finset.univ.erase j, t (Function.update x j j₀ i)) =
            ∏ i ∈ Finset.univ.erase j, t (x i) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        have hw : w x = t (x j) * ∏ i ∈ Finset.univ.erase j, t (x i) :=
          (Finset.mul_prod_erase Finset.univ (fun i => t (x i)) (Finset.mem_univ j)).symm
        have he₁ : (e x).1 = x j := rfl
        dsimp only [R]
        rw [hw, he, hp, he₁]
        ring
      _ = 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro y _
        dsimp only
        rw [← Finset.sum_mul, htu, zero_mul]
  have step (m : ℕ) (hm : m < n) : F m = F (m+1) := by
    obtain ⟨H, hH⟩ := ha m hm
    have herr : (∑ x : Fin m → J, w x *
        ∑ j : Fin m, u (x j) * H j (Function.update x j j₀)) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => cancel m j (H j)
    dsimp only [F]
    simp only [hH, mul_add, Finset.sum_add_distrib, herr, add_zero]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Fintype.sum_prod_type (fun q : J × (Fin m → J) =>
      w q.2 * (t q.1 * a (m+1) (Fin.cons q.1 q.2)))).symm ?_
    refine Fintype.sum_equiv (Fin.consEquiv (n := m) (fun _ => J)) _ _ ?_
    rintro ⟨i, x⟩
    change w x * (t i * a (m+1) (Fin.cons i x)) =
      w (m := m+1) (Fin.cons i x) * a (m+1) (Fin.cons i x)
    have hw : w (m := m+1) (Fin.cons i x) = t i * w x := by
      dsimp only [w]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hw]
    ring
  have level (m : ℕ) (hm : m ≤ n) : F m = a 0 (fun _ => j₀) := by
    induction m with
    | zero =>
      have he : (default : Fin 0 → J) = fun _ => j₀ := Subsingleton.elim _ _
      dsimp only [F]
      rw [Fintype.sum_unique, he]
      simp [w]
    | succ m ih =>
      rw [← step m hm, ih (Nat.le_of_succ_le hm)]
  rw [← level n le_rfl]
  apply Ideal.sum_mem
  intro x _
  apply Ideal.mul_mem_right
  have hp := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ : Fin n => Ideal.span (Set.range t))
    (x := fun i => t (x i)) (fun i _ => Ideal.subset_span (Set.mem_range_self _))
  simpa only [w, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp

end ArtinSeat

namespace ArtinSeat

theorem mixed (k : Type) [Field k] [CharZero k] {A : Type} [CommRing A] [Algebra k A]
    (I : Ideal A) (x y : A) (r : ℕ)
    (h : ∀ c : k, (c • x + y) ^ (r+1) ∈ I) : y ^ r * x ∈ I := by
  let W := I.restrictScalars k
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro φ hφ
  let v (j : Fin (r+2)) := φ (x ^ j.val * y ^ (r+1-j.val) * ((r+1).choose j.val : A))
  let f (j : Fin (r+2)) := (j.val : k)
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := k) hij)
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf
    intro j
    have h0 := (Submodule.mem_dualAnnihilator φ).mp hφ _ (h (f j))
    rw [add_pow, ← Fin.sum_univ_eq_sum_range, map_sum] at h0
    refine Eq.trans ?_ h0
    apply Finset.sum_congr rfl
    intro i _
    simp only [v, smul_pow, smul_mul_assoc, map_smul, smul_eq_mul]
  have h₁ := congrFun hv (⟨1, by omega⟩ : Fin (r+2))
  change φ (x ^ 1 * y ^ (r+1-1) * ((r+1).choose 1 : A)) = 0 at h₁
  rw [pow_one, Nat.add_sub_cancel, Nat.choose_one_right, mul_comm x,
    mul_comm _ (((r+1 : ℕ) : A)), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left (by exact_mod_cast Nat.succ_ne_zero r)

theorem polar (k : Type) [Field k] [CharZero k] {A J : Type} [CommRing A]
    [Algebra k A] [Fintype J] (t : J → A) (r : ℕ) :
    (Ideal.span (Set.range t)) ^ r ≤
      Ideal.span (Set.range (fun a : J → k => (∑ i, a i • t i) ^ r)) := by
  classical
  induction r with
  | zero =>
    have h : (1 : A) ∈ Ideal.span (Set.range (fun a : J → k => (∑ i, a i • t i) ^ 0)) :=
      Ideal.subset_span ⟨0, pow_zero _⟩
    rw [(Ideal.eq_top_iff_one _).mpr h]
    exact le_top
  | succ r ih =>
    rw [pow_succ]
    refine le_trans (Ideal.mul_mono ih le_rfl) ?_
    rw [Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp hz
    apply mixed k
    intro c
    apply Ideal.subset_span
    refine ⟨fun i => (if i = j then c else 0) + a i, ?_⟩
    simp [add_smul, Finset.sum_add_distrib, ite_smul]

end ArtinSeat

namespace ArtinSeat

theorem layer (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] (X P : Type) [Fintype X] [Fintype P]
    (d : P → ℕ) (q : P → X → k) (I : Ideal A) (s : ℕ)
    (hd : ∀ j, 1 ≤ d j ∧ d j ≤ s) (w : X → A)
    (he : ∀ j, (∑ i, q j i • w i) ∈ I^(d j)) : (by
  classical
  exact
    let V := X → k
    let W := X → A
    let ι := fun v : V => fun i => algebraMap k A (v i)
    let F := fun r : ℕ => {v : V | ∀ j, r < d j → (∑ i, q j i * v i) = 0}
    w ∈ Submodule.span A {z : W |
      ∃ (r : ℕ) (v : V) (c : A), r ≤ s ∧ v ∈ F r ∧ c ∈ I^r ∧ z = c • ι v}) := by
  classical
  intro V W ι F
  let target := Submodule.span A {z : W |
    ∃ (r : ℕ) (v : V) (c : A), r ≤ s ∧ v ∈ F r ∧ c ∈ I^r ∧ z = c • ι v}
  have emit (r : ℕ) (hr : r ≤ s) (z : W) (hz : ∀ i, z i ∈ I^r)
      (hzero : ∀ j, r < d j → (∑ i, q j i • z i) = 0) : z ∈ target := by
    let J := (I^r : Ideal A).restrictScalars k
    obtain ⟨K, hK⟩ := J.exists_isCompl
    let π := J.projection K hK
    let b := Module.finBasis k A
    let v := fun l i => b.coord l (z i)
    have hv (l) : v l ∈ F r := by
      intro j hj
      have h := congrArg (b.coord l) (hzero j hj)
      rw [map_sum, map_zero] at h
      simpa only [map_smul, smul_eq_mul] using h
    have hzsum : z = ∑ l, π (b l) • ι (v l) := by
      funext i
      have hx : π (z i) = z i := Submodule.projection_apply_of_mem_left hK (hz i)
      rw [Finset.sum_apply]
      calc
        z i = π (∑ l, b.repr (z i) l • b l) := by rw [b.sum_repr, hx]
        _ = _ := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul, Algebra.smul_def, mul_comm]
          rfl
    rw [hzsum]
    exact target.sum_mem fun l _ =>
      Submodule.subset_span ⟨r, v l, π (b l), hr, hv l, Submodule.projection_apply_mem hK _, rfl⟩
  have layers (r : ℕ) (hr : r ≤ s) : ∀ z : W, (∀ i, z i ∈ I^r) →
      (∀ j, r < d j → (∑ i, q j i • z i) ∈ I^(d j)) → z ∈ target := by
    induction hr using Nat.decreasingInduction with
    | self =>
      intro z hz _
      exact emit s le_rfl z hz fun j hj => ((hd j).2.not_gt hj).elim
    | of_succ r hr ih =>
      intro z hz hez
      let J := (I^(r+1) : Ideal A).restrictScalars k
      obtain ⟨K, hK⟩ := J.exists_isCompl
      let π := J.projection K hK
      let y : W := fun i => π (z i)
      have hy (i) : y i ∈ I^(r+1) := Submodule.projection_apply_mem hK _
      have eval (j) (hj : r < d j) : (∑ i, q j i • y i) = ∑ i, q j i • z i := by
        have h : (∑ i, q j i • z i) ∈ J := Ideal.pow_le_pow_right hj (hez j hj)
        have hp : π (∑ i, q j i • z i) = _ := Submodule.projection_apply_of_mem_left hK h
        simpa only [map_sum, map_smul] using hp
      have hy' : y ∈ target := ih y hy fun j hj => by
        rw [eval j (by omega)]
        exact hez j (by omega)
      have hz' : z - y ∈ target := by
        apply emit r (by omega)
        · intro i
          exact (I^r : Ideal A).sub_mem (hz i) (Ideal.pow_le_pow_right (Nat.le_succ r) (hy i))
        · intro j hj
          change (∑ i, q j i • (z i - y i)) = 0
          simp only [smul_sub, Finset.sum_sub_distrib, eval j hj, sub_self]
      exact (sub_add_cancel z y) ▸ target.add_mem hz' hy'
  apply layers 0 (Nat.zero_le _) w
  · intro i
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · exact fun j _ => he j

end ArtinSeat

theorem Conjectures.LanglandsBridges.ArtinConfigurationCompactFiltration : (by
  classical
  exact
    ∀ (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [FiniteDimensional k A] (g n : ℕ), 1 < g → 1 ≤ n →
      let s := n / 2
      let J := Fin (2*g)
      ∀ (X P : Type) [Fintype X] [Fintype P]
        (d : P → ℕ) (q : P → X → k) (t u : J → A) (j₀ : J),
        let V := X → k
        let W := X → A
        let ι := fun v : V => fun i => algebraMap k A (v i)
        let eval := fun (j : P) (w : W) => ∑ i, q j i • w i
        let F := fun r : ℕ => {v : V |
          ∀ j, r < d j → (∑ i, q j i * v i) = 0}
        let I := Ideal.span (Set.range t)
        let L := fun a : J → k => ∑ i, a i • t i
        let target := Submodule.span A {w : W |
          ∃ (r : ℕ) (v : V) (c : A), r ≤ s ∧ v ∈ F r ∧ c ∈ I^r ∧ w = c • ι v}
        let adapted := fun b : W →ₗ[A] W =>
          ∀ (r : ℕ) (v : V), v ∈ F r →
            b (ι v) ∈ Submodule.span A {w : W |
              ∃ (h : ℕ) (x : V) (c : A), x ∈ F (r+h) ∧ c ∈ I^h ∧ w = c • ι x}
        (∀ j, 1 ≤ d j ∧ d j ≤ s) →
        (∑ i, t i * u i) = 0 →
        ∀ (Z Y : Type) [AddCommGroup Z] [Module A Z]
          [AddCommGroup Y] [Module A Y]
          (read : Z →ₗ[A] W) (diff : Z →ₗ[A] Y),
          (∀ (z : Z), diff z = 0 → ∀ p : P,
            ∃ a : (m : ℕ) → (Fin m → J) → A,
              a 0 (fun _ => j₀) = eval p (read z) ∧
              ∀ m, m < d p →
                ∃ H : Fin m → (Fin m → J) → A,
                  ∀ x : Fin m → J,
                    a m x = (∑ i : J, t i * a (m+1) (Fin.cons i x)) +
                      ∑ j : Fin m, u (x j) * H j (Function.update x j j₀)) →
          (∀ a : J → k, ∃ put : (ℕ → W) →ₗ[A] Z,
            (∀ v, read (put v) = v 0) ∧
            ∃ err : P → Y, ∀ v,
              diff (put v) =
                ∑ p, (eval p (v (d p-1)) - L a * eval p (v (d p))) • err p) →
          read '' (LinearMap.ker diff : Set Z) = (target : Set W) ∧
          ∀ b : W ≃ₗ[A] W, adapted b.toLinearMap → adapted b.symm.toLinearMap →
            (b ∘ read) '' (LinearMap.ker diff : Set Z) = (target : Set W)) := by
  classical
  intro k A _ _ _ _ _ g n _ _ s J X P _ _ d q t u j₀ V W ι eval F I L target adapted
    hd htu Z Y _ _ _ _ read diff hc hp
  have hL (r : ℕ) : I ^ r ≤ Ideal.span (Set.range fun a : J → k => L a ^ r) :=
    ArtinSeat.polar k t r
  let res := Submodule.map read (LinearMap.ker diff)
  have hleft : res ≤ target := by
    rintro _ ⟨z, hz, rfl⟩
    apply ArtinSeat.layer k A X P d q I s hd (read z)
    intro p
    obtain ⟨a, ha, ha'⟩ := hc z hz p
    change eval p (read z) ∈ I ^ d p
    rw [← ha]
    exact ArtinSeat.collapse t u j₀ (d p) htu a ha'
  have hright : target ≤ res := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, v, c, _, hv, hcr, rfl⟩
    let z := LinearMap.toSpanSingleton A W (ι v)
    suffices h : Ideal.span (Set.range fun a : J → k => L a ^ r) ≤ res.comap z from
      h (hL r hcr)
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨put, hread, err, hdiff⟩ := hp a
    let y : ℕ → W := fun m => (L a) ^ (r - m) • ι v
    have hy (p : P) (m : ℕ) : eval p (y m) =
        (L a) ^ (r - m) * algebraMap k A (∑ j, q p j * v j) := by
      dsimp only [eval, y, ι]
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]
      ring
    refine Submodule.mem_map.mpr ⟨put y, ?_, ?_⟩
    · rw [LinearMap.mem_ker, hdiff]
      apply Finset.sum_eq_zero
      intro p _
      rw [hy, hy]
      by_cases h : r < d p
      · rw [hv p h, map_zero, mul_zero, mul_zero, mul_zero, sub_self, zero_smul]
      · have hl := (hd p).1
        have ht : r - (d p - 1) = r - d p + 1 := by omega
        rw [ht, pow_succ', mul_assoc, sub_self, zero_smul]
    · rw [hread]
      change L a ^ (r - 0) • ι v = L a ^ r • ι v
      rw [Nat.sub_zero]
  have hm : read '' (LinearMap.ker diff : Set Z) = (target : Set W) :=
    congrArg SetLike.coe (le_antisymm hleft hright)
  have preserve (b : W →ₗ[A] W) (hb : adapted b) : target ≤ target.comap b := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, v, c, _, hv, hc', rfl⟩
    change b (c • ι v) ∈ target
    rw [map_smul]
    let f := LinearMap.lsmul A W c
    have hle : Submodule.span A {w : W | ∃ (h : ℕ) (x : V) (a : A),
        x ∈ F (r+h) ∧ a ∈ I^h ∧ w = a • ι x} ≤ target.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨h, x, a, hx, ha, rfl⟩
      change c • a • ι x ∈ target
      rw [smul_smul]
      refine Submodule.subset_span ⟨min (r+h) s, x, c*a, min_le_right _ _, ?_, ?_, rfl⟩
      · intro p hp'
        exact hx p (by have := (hd p).2; omega)
      · apply Ideal.pow_le_pow_right (min_le_left (r+h) s)
        rw [pow_add]
        exact Ideal.mul_mem_mul hc' ha
    exact hle (hb r v hv)
  refine ⟨hm, ?_⟩
  intro b hb hb'
  change (fun x => b (read x)) '' (LinearMap.ker diff : Set Z) = (target : Set W)
  rw [← Set.image_image (f := ⇑read) (g := ⇑b), hm]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact preserve _ hb hx
  · intro x hx
    exact ⟨b.symm x, preserve _ hb' hx, b.apply_symm_apply x⟩
