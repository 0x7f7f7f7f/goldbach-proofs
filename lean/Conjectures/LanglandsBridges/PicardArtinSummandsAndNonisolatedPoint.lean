import Mathlib

namespace PicardSeat

theorem chains (E : Type) [Field E] [CharZero E] (r b : ℕ) (hr : 0 < r) :
      ∀ (R M : Type) [CommRing R] [Nontrivial R] [Algebra E R]
        [AddCommGroup M] [Module E M] [Module R M] [IsScalarTower E R M]
        (p : M →ₗ[R] (Fin b → R)),
        (Function.Surjective p →
          ∃ s : (Fin b → R) →ₗ[R] M,
            p.comp s = LinearMap.id ∧ IsCompl (LinearMap.range s) (LinearMap.ker p) ∧
            ∀ z : R, (z^r = 0 → z^(r-1) ≠ 0 →
              LinearIndependent E (fun i : Fin b × Fin r =>
                z^i.2.val • s (fun j => if j = i.1 then 1 else 0)))) := by
  intro R M _ _ _ _ _ _ _ p hp
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have ps (x) : p (s x) = x := LinearMap.congr_fun hs x
  refine ⟨s, hs, ?_, ?_⟩
  · constructor
    · rw [disjoint_iff_inf_le]
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ps] at hx
      simp [hx]
    · rw [codisjoint_iff_le_sup]
      intro x _
      refine Submodule.mem_sup.mpr ⟨s (p x), ⟨_, rfl⟩, x - s (p x), ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, ps, sub_self]
  intro z hz hn
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  rintro ⟨j, i⟩
  have row : (∑ l : Fin r, g (j,l) • z^l.val) = 0 := by
    have h := congrArg (fun w => p w j) hg
    simp only [Fintype.sum_prod_type, map_sum, p.map_smul_of_tower, ps, Finset.sum_apply,
      Pi.smul_apply, map_zero, Pi.zero_apply] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := congrArg (fun t => t * z^(r-1-i.val)) row
    simp only [Finset.sum_mul, smul_mul_assoc, ← pow_add, zero_mul] at h
    rw [Finset.sum_eq_single i] at h
    · rw [show i.val + (r-1-i.val) = r-1 by omega] at h
      exact (smul_eq_zero.mp h).resolve_right hn
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with hlt | hgt
      · rw [ih l hlt, zero_smul]
      · rw [pow_eq_zero_of_le (by omega : r ≤ l.val + (r-1-i.val)) hz, smul_zero]
    · simp

end PicardSeat

namespace PicardSeat

theorem point (E : Type) [Field E] [CharZero E] (g b : ℕ) (hg : 1 < g) (hb : 0 < b) : (by
  classical
  exact
      let V := fun n : ℕ => Fin n → E
      (∀ (X : Type) [TopologicalSpace X] (y : X) (Z : Finset (Set X))
        (a c n : ℕ) (j : V b →ₗ[E] V a) (f : V a →ₗ[E] V c)
        (u : V b →ₗ[E] V n) (v : V n →ₗ[E] V c),
        let bad := fun x : X => ∃ W ∈ Z, x ∈ W
        (IsClosed ({y} : Set X) → (∀ W ∈ Z, IsClosed W ∧ IsIrreducible W) →
          Function.Injective j → u = 0 → f.comp j = v.comp u →
          (∀ U : Set X, (IsOpen U → y ∈ U → (∀ x ∈ U, (x ≠ y → ¬bad x)) →
            ∃ h : ℕ, ∃ k : V ((if g = 1 then h else 0) + (if g = 0 then h else 0)) →ₗ[E] V a,
              LinearMap.range k = LinearMap.ker f)) →
          f.comp j = 0 ∧
          (∀ x : V b, (x ≠ 0 → ∀ p : V c →ₗ[E] V b, p (f (j x)) ≠ x)) ∧
          (∀ U : Set X, (IsOpen U → y ∈ U → ∃ x ∈ U, x ≠ y ∧ bad x)) ∧
          (∃ W ∈ Z, IsClosed W ∧ IsIrreducible W ∧ y ∈ W ∧ ∃ x ∈ W, x ≠ y)))) := by
  intro V X _ y Z a c n j f u v bad _ hZ hj hu hcomp hmodel
  have hfj : f.comp j = 0 := by rw [hcomp, hu, LinearMap.comp_zero]
  have hz (x : Fin b → E) : f (j x) = 0 := LinearMap.congr_fun hfj x
  have hlocal (U : Set X) (ho : IsOpen U) (hy : y ∈ U) : ∃ x ∈ U, x ≠ y ∧ bad x := by
    by_contra hn
    have ha : ∀ x ∈ U, x ≠ y → ¬bad x := fun x hx hxy hbad => hn ⟨x, hx, hxy, hbad⟩
    obtain ⟨h, k, hk⟩ := hmodel U ho hy ha
    let e := fun _i : Fin b => (1 : E)
    have he : j e ∈ LinearMap.range k := by rw [hk, LinearMap.mem_ker, hz]
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp he
    have hx0 : x = 0 := by
      funext i
      have hn0 : ((if g = 1 then h else 0) + (if g = 0 then h else 0)) = 0 := by
        simp [show g ≠ 1 by omega, show g ≠ 0 by omega]
      exact Fin.elim0 (Fin.cast hn0 i)
    rw [hx0, map_zero] at hx
    have hbad : e = 0 := hj (hx.symm.trans (map_zero j).symm)
    exact one_ne_zero (congrFun hbad ⟨0, hb⟩)
  refine ⟨hfj, ?_, hlocal, ?_⟩
  · intro x hx p
    rw [hz, map_zero]
    exact Ne.symm hx
  · classical
    let T := Z.filter (fun W => y ∉ W)
    have hc : IsClosed (⋃ W ∈ T, W) :=
      isClosed_biUnion_finset fun W hW => (hZ W (Finset.mem_filter.mp hW).1).1
    have hy : y ∈ (⋃ W ∈ T, W)ᶜ := by
      intro h
      obtain ⟨W, hW, hw⟩ := Set.mem_iUnion₂.mp h
      exact (Finset.mem_filter.mp hW).2 hw
    obtain ⟨x, hx, hxy, W, hW, hmem⟩ := hlocal _ hc.isOpen_compl hy
    refine ⟨W, hW, (hZ W hW).1, (hZ W hW).2, ?_, x, hmem, hxy⟩
    by_contra hny
    exact hx (Set.mem_iUnion₂.mpr ⟨W, Finset.mem_filter.mpr ⟨hW, hny⟩, hmem⟩)

end PicardSeat

namespace PicardSeat

def coeff {E : Type} [Field E] (a : E) (j : ℕ) : E :=
  (∏ i ∈ Finset.range j, (a - i)) / (j.factorial : E)

theorem vand {E : Type} [Field E] [CharZero E] (a b : E) (n : ℕ) :
    coeff (a+b) n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, coeff a ij.1 * coeff b ij.2 := by
  have hp (x : E) (m : ℕ) :
      (∏ i ∈ Finset.range m, (x - i)) = (descPochhammer ℤ m).smeval x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
      simp
  have hc (x : E) (m : ℕ) : coeff x m = Ring.choose x m := by
    rw [coeff, hp, Ring.choose_eq_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
  simpa only [hc] using Ring.add_choose_eq n (Commute.all a b)

end PicardSeat

namespace PicardSeat

theorem seriesMul {E R : Type} [Field E] [CharZero E] [CommRing R] [Algebra E R]
    {r : ℕ} (z : R) (hz : z^r = 0) (a b : E) :
    (∑ j ∈ Finset.range r, algebraMap E R (coeff (a+b) j) * z^j) =
    (∑ j ∈ Finset.range r, algebraMap E R (coeff a j) * z^j) *
    (∑ j ∈ Finset.range r, algebraMap E R (coeff b j) * z^j) := by
  let S := Finset.range r
  let D := S ×ˢ S
  let P := fun p : ℕ × ℕ =>
    (algebraMap E R (coeff a p.1) * z^p.1) * (algebraMap E R (coeff b p.2) * z^p.2)
  have aux (j : ℕ) (hj : j ∈ S) :
      algebraMap E R (coeff (a+b) j) * z^j =
        ∑ p ∈ D, if p.1+p.2 = j then P p else 0 := by
    have heq : D.filter (fun p => p.1+p.2 = j) =
        Finset.HasAntidiagonal.antidiagonal j := by
      ext p
      simp only [D, S, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      have hj' : j < r := Finset.mem_range.mp hj
      omega
    rw [← Finset.sum_filter, heq, vand, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    dsimp only [P]
    rw [map_mul, ← h, pow_add]
    ring
  rw [Finset.sum_congr (s₁ := S) rfl aux, Finset.sum_comm]
  have hs (p : ℕ × ℕ) (_ : p ∈ D) :
      (∑ j ∈ S, if p.1+p.2 = j then P p else 0) = P p := by
    rw [Finset.sum_ite_eq]
    split
    · rfl
    · rename_i h
      have hge : r ≤ p.1+p.2 := le_of_not_gt (fun h' => h (Finset.mem_range.mpr h'))
      have hp := pow_eq_zero_of_le hge hz
      dsimp only [P]
      rw [mul_mul_mul_comm, ← pow_add, hp, mul_zero]
  rw [Finset.sum_congr rfl hs, Finset.sum_product]
  simp only [S, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end PicardSeat

theorem Conjectures.LanglandsBridges.PicardArtinSummandsAndNonisolatedPoint : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (g b : ℕ),
      let r := 248 * (g - 1)
      let V := fun n : ℕ => Fin n → E
      1 < g → 0 < b →
      (∀ (R M : Type) [CommRing R] [Nontrivial R] [Algebra E R]
        [AddCommGroup M] [Module E M] [Module R M] [IsScalarTower E R M]
        (p : M →ₗ[R] (Fin b → R)),
        (Function.Surjective p →
          ∃ s : (Fin b → R) →ₗ[R] M,
            p.comp s = LinearMap.id ∧ IsCompl (LinearMap.range s) (LinearMap.ker p) ∧
            ∀ z : R, (z^r = 0 → z^(r-1) ≠ 0 →
              LinearIndependent E (fun i : Fin b × Fin r =>
                z^i.2.val • s (fun j => if j = i.1 then 1 else 0))))) ∧
      (∀ (R T : Type) [CommRing R] [Algebra E R] [AddCommGroup T]
        [TopologicalSpace T] [TopologicalSpace E] [IsTopologicalRing E]
        [TopologicalSpace R] [IsTopologicalRing R] (z : R) (l : T →+ E),
        (Continuous (algebraMap E R) → Continuous l → z^r = 0 →
          let pow := fun a : E => ∑ j ∈ Finset.range r,
            algebraMap E R ((∏ i ∈ Finset.range j, (a - i)) / (j.factorial : E)) * z^j
          Continuous (fun t => pow (l t)) ∧
          pow (l 0) = 1 ∧ (∀ t, IsUnit (pow (l t))) ∧
          (∀ t u, pow (l (t+u)) = pow (l t) * pow (l u)) ∧
          (∀ t, pow (l t) - 1 ∈ Ideal.span ({z} : Set R)))) ∧
      (∀ (X : Type) [TopologicalSpace X] (y : X) (Z : Finset (Set X))
        (a c n : ℕ) (j : V b →ₗ[E] V a) (f : V a →ₗ[E] V c)
        (u : V b →ₗ[E] V n) (v : V n →ₗ[E] V c),
        let bad := fun x : X => ∃ W ∈ Z, x ∈ W
        (IsClosed ({y} : Set X) → (∀ W ∈ Z, IsClosed W ∧ IsIrreducible W) →
          Function.Injective j → u = 0 → f.comp j = v.comp u →
          (∀ U : Set X, (IsOpen U → y ∈ U → (∀ x ∈ U, (x ≠ y → ¬bad x)) →
            ∃ h : ℕ, ∃ k : V ((if g = 1 then h else 0) + (if g = 0 then h else 0)) →ₗ[E] V a,
              LinearMap.range k = LinearMap.ker f)) →
          f.comp j = 0 ∧
          (∀ x : V b, (x ≠ 0 → ∀ p : V c →ₗ[E] V b, p (f (j x)) ≠ x)) ∧
          (∀ U : Set X, (IsOpen U → y ∈ U → ∃ x ∈ U, x ≠ y ∧ bad x)) ∧
          (∃ W ∈ Z, IsClosed W ∧ IsIrreducible W ∧ y ∈ W ∧ ∃ x ∈ W, x ≠ y)))) := by
  classical
  intro E _ _ g b r V hg hb
  have hr : 0 < r := by dsimp [r]; omega
  refine ⟨PicardSeat.chains E r b hr, ?_, PicardSeat.point E g b hg hb⟩
  intro R T _ _ _ _ _ _ _ _ z l ha hl hz pow
  have hc : Continuous (fun t => pow (l t)) := by
    unfold pow
    simp only [div_eq_mul_inv]
    fun_prop
  have h0 : pow (l 0) = 1 := by
    rw [map_zero]
    unfold pow
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have hp : (∏ i ∈ Finset.range j, ((0 : E) - i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hj)) (by simp)
      rw [hp,zero_div,map_zero,zero_mul]
    · exact fun h => False.elim (h (Finset.mem_range.mpr hr))
  have hadd (t u : T) : pow (l (t+u)) = pow (l t) * pow (l u) := by
    rw [map_add]
    exact PicardSeat.seriesMul z hz (l t) (l u)
  refine ⟨hc,h0,?_,hadd,?_⟩
  · intro t
    apply IsUnit.of_mul_eq_one (pow (l (-t)))
    rw [← hadd, add_neg_cancel, h0]
  · intro t
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    unfold pow
    rw [hm,Finset.sum_range_succ']
    have h : algebraMap E R ((∏ i ∈ Finset.range 0, (l t - i)) /
        ((0 : ℕ).factorial : E)) * z^0 = 1 := by simp
    rw [h, add_sub_cancel_right]
    apply Submodule.sum_mem
    intro j _
    apply Ideal.mem_span_singleton.mpr
    exact dvd_mul_of_dvd_right (dvd_pow_self z (Nat.succ_ne_zero j)) _
