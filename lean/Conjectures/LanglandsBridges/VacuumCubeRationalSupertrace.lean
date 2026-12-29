import Mathlib

namespace VacuumSeat

open LinearMap

variable {E A B C : Type} [Field E]
  [AddCommGroup A] [Module E A] [FiniteDimensional E A]
  [AddCommGroup B] [Module E B] [FiniteDimensional E B]
  [AddCommGroup C] [Module E C]

omit [FiniteDimensional E A] [FiniteDimensional E B] in
theorem stable (f : A →ₗ[E] B) (X : A ≃ₗ[E] A) (Y : B ≃ₗ[E] B)
    (h : ∀ x, f (X x) = Y (f x)) :
    ∀ y ∈ range f, Y.toLinearMap y ∈ range f := by
  rintro _ ⟨x, rfl⟩
  exact ⟨X x, h x⟩

noncomputable def part (f : A →ₗ[E] B) (X : A ≃ₗ[E] A) (Y : B ≃ₗ[E] B)
    (h : ∀ x, f (X x) = Y (f x)) : E :=
  trace E (range f) (Y.toLinearMap.restrict (stable f X Y h))

theorem middle (f : A →ₗ[E] B) (g : B →ₗ[E] C)
    (X : A ≃ₗ[E] A) (Y : B ≃ₗ[E] B) (Z : C ≃ₗ[E] C)
    (hex : range f = ker g)
    (hf : ∀ x, f (X x) = Y (f x)) (hg : ∀ y, g (Y y) = Z (g y)) :
    trace E B Y.toLinearMap = part f X Y hf + part g Y Z hg := by
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  have hsec (y : range g) : g (s y) = y.val :=
    congrArg (fun z : range g => z.val) (LinearMap.congr_fun hs y)
  have mem (x : B) : (LinearMap.id - s.comp g.rangeRestrict : B →ₗ[E] B) x ∈ range f := by
    rw [hex, mem_ker]
    change g (x - s (g.rangeRestrict x)) = 0
    rw [map_sub, hsec]
    exact sub_self _
  let p := (LinearMap.id - s.comp g.rangeRestrict : B →ₗ[E] B).codRestrict (range f) mem
  have iden : Y.toLinearMap =
      (Y.toLinearMap.comp (range f).subtype).comp p +
        (Y.toLinearMap.comp s).comp g.rangeRestrict := by
    apply LinearMap.ext
    intro x
    change Y x = Y (x - s (g.rangeRestrict x)) + Y (s (g.rangeRestrict x))
    rw [map_sub, sub_add_cancel]
  have first : p.comp (Y.toLinearMap.comp (range f).subtype) =
      Y.toLinearMap.restrict (stable f X Y hf) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hz : g.rangeRestrict (Y x.val) = 0 := by
      apply Subtype.ext
      change g (Y x.val) = 0
      exact mem_ker.mp (hex ▸ stable f X Y hf _ x.property)
    change Y x.val - s (g.rangeRestrict (Y x.val)) = Y x.val
    rw [hz, map_zero, sub_zero]
  have second : g.rangeRestrict.comp (Y.toLinearMap.comp s) =
      Z.toLinearMap.restrict (stable g Y Z hg) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change g (Y (s y)) = Z y.val
    rw [hg, hsec]
  conv_lhs => rw [iden, map_add, trace_comp_comm' p, trace_comp_comm' g.rangeRestrict,
    first, second]
  rfl

end VacuumSeat

namespace VacuumSeat

theorem cube {E : Type} [Field E] {r : ℕ}
    (tr : Finset (Fin r) → Finset (Fin r) → E)
    (h : ∀ (U S : Finset (Fin r)) (i : Fin r), Disjoint U S → i ∉ U → i ∉ S →
      tr U (insert i S) = tr U S + tr (insert i U) S) :
    (∑ S : Finset (Fin r), (-1 : E) ^ (r - S.card) * tr ∅ S) = tr Finset.univ ∅ := by
  have expand (U S : Finset (Fin r)) (hd : Disjoint U S) :
      (∑ T ∈ U.powerset, (-1 : E) ^ (U.card - T.card) * tr ∅ (T ∪ S)) = tr U S := by
    induction U using Finset.induction_on generalizing S with
    | empty => simp
    | @insert i U hi ih =>
      obtain ⟨his, hus⟩ := Finset.disjoint_insert_left.mp hd
      have hui := Finset.disjoint_insert_right.mpr ⟨hi, hus⟩
      rw [Finset.sum_powerset_insert hi, Finset.card_insert_of_notMem hi]
      calc
        _ = -tr U S + tr U (insert i S) := by
          rw [← ih S hus, ← ih (insert i S) hui, ← Finset.sum_neg_distrib]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl ?_
            intro T ht
            have hc := Finset.card_le_card (Finset.mem_powerset.mp ht)
            rw [show U.card + 1 - T.card = U.card - T.card + 1 by omega, pow_succ]
            ring
          · refine Finset.sum_congr rfl ?_
            intro T ht
            have hiT : i ∉ T := fun hm => hi (Finset.mem_powerset.mp ht hm)
            rw [Finset.card_insert_of_notMem hiT, Nat.add_sub_add_right,
              Finset.insert_union, Finset.union_insert]
        _ = _ := by rw [h U S i hus hi his, neg_add_cancel_left]
  simpa only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, Finset.union_empty]
    using expand Finset.univ ∅ (by simp)

end VacuumSeat

namespace VacuumSeat

theorem top {E H A B : Type} [Field E] [CharZero E] [AddCommGroup H] [Module E H]
    [FiniteDimensional E H] [AddCommGroup A] [Module E A] [FiniteDimensional E A]
    [AddCommGroup B] [Module E B] [FiniteDimensional E B]
    (U : A ≃ₗ[E] A) (W : B ≃ₗ[E] B) :
    let R := A × B
    let ret := fun x : R => (U x.1, W x.2)
    let sign := fun x : R => (x.1, -x.2)
    ∀ (L : Type) [AddCommGroup L] [Module E L] [FiniteDimensional E L]
      (P : Module.End E H) (T : H ≃ₗ[E] H) (Y : L ≃ₗ[E] L)
      (cup : H →ₗ[E] L →ₗ[E] R) (e : L) (s : E),
      (Module.finrank E L = 1 → e ≠ 0 → s^2 = 1 →
       P * P = 1 → P * T.toLinearMap = T.toLinearMap * P →
       (∀ h : H, sign (cup h e) = s • cup (P h) e) →
       Function.Bijective (fun h => cup h e) →
       (∀ (h : H) (x : L), ret (cup h x) = cup (T h) (Y x)) →
       LinearMap.trace E H (P * T.toLinearMap) ≠ 0 →
       LinearMap.trace E A U.toLinearMap - LinearMap.trace E B W.toLinearMap ≠ 0) := by
  intro R ret sign L _ _ _ P T Y cup e s hL he hs _ _ hsign hbij hret htr
  have hmem : Y e ∈ Submodule.span E {e} := by
    rw [(finrank_eq_one_iff_of_ne_zero e he).mp hL]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  have hane : a ≠ 0 := by
    intro h
    apply he
    apply Y.injective
    rw [← ha, h, zero_smul, map_zero]
  have hsne : s ≠ 0 := by
    intro h
    simp [h] at hs
  let C : H ≃ₗ[E] R := LinearEquiv.ofBijective (cup.flip e) hbij
  have hscalar (c : E) (x : R) : sign (c • x) = c • sign x := by
    change (c • x.1, -(c • x.2)) = (c • x.1, c • -x.2)
    rw [smul_neg]
  have hconj : U.toLinearMap.prodMap (-W.toLinearMap) =
      C.conj ((a * s) • (P * T.toLinearMap)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨h, rfl⟩ := C.surjective x
    rw [LinearEquiv.conj_apply_apply, C.symm_apply_apply, LinearMap.smul_apply, map_smul]
    change sign (ret (cup h e)) = (a * s) • cup (P (T h)) e
    rw [hret, ← ha, map_smul, hscalar, hsign, mul_smul]
  have h := congrArg (LinearMap.trace E (A × B)) hconj
  rw [LinearMap.trace_prodMap', map_neg, ← sub_eq_add_neg, LinearMap.trace_conj',
    map_smul, smul_eq_mul] at h
  rw [h]
  exact mul_ne_zero (mul_ne_zero hane hsne) htr

end VacuumSeat

theorem Conjectures.LanglandsBridges.VacuumCubeRationalSupertrace : (by
  classical
  exact
    ∀ (E H : Type) [Field E] [CharZero E] [AddCommGroup H] [Module E H]
      [FiniteDimensional E H] (r : ℕ), (0 < r →
      let X := Finset (Fin r)
      let V := fun n : ℕ => Fin n → E
      ∀ (d : X → X → Bool → ℕ)
        (F : ∀ U S : X, ∀ p : Bool, V (d U S p) ≃ₗ[E] V (d U S p)),
        let tr := fun U S : X =>
          LinearMap.trace E (V (d U S false)) (F U S false).toLinearMap -
          LinearMap.trace E (V (d U S true)) (F U S true).toLinearMap
        (∀ (U S : X) (i : Fin r), (Disjoint U S → i ∉ U → i ∉ S →
          let A := fun p => V (d U S p)
          let B := fun p => V (d U (insert i S) p)
          let C := fun p => V (d (insert i U) S p)
          ∃ (a : ∀ p, A p →ₗ[E] B p)
            (b : ∀ p, B p →ₗ[E] C p) (c : ∀ p : Bool, C p →ₗ[E] A (!p)),
            ∀ p : Bool,
              LinearMap.range (a p) = LinearMap.ker (b p) ∧
              LinearMap.range (b p) = LinearMap.ker (c p) ∧
              LinearMap.range (c p) = LinearMap.ker (a (!p)) ∧
              (∀ x, a p (F U S p x) = F U (insert i S) p (a p x)) ∧
              (∀ x, b p (F U (insert i S) p x) = F (insert i U) S p (b p x)) ∧
              (∀ x, c p (F (insert i U) S p x) = F U S (!p) (c p x)))) →
        let R := V (d Finset.univ ∅ false) × V (d Finset.univ ∅ true)
        let ret := fun x : R => (F Finset.univ ∅ false x.1, F Finset.univ ∅ true x.2)
        let sign := fun x : R => (x.1, -x.2)
        ∀ (L : Type) [AddCommGroup L] [Module E L] [FiniteDimensional E L]
          (P : Module.End E H) (T : H ≃ₗ[E] H) (Y : L ≃ₗ[E] L)
          (cup : H →ₗ[E] L →ₗ[E] R) (e : L) (s : E),
          (Module.finrank E L = 1 → e ≠ 0 → s^2 = 1 →
           P * P = 1 → P * T.toLinearMap = T.toLinearMap * P →
           (∀ h : H, sign (cup h e) = s • cup (P h) e) →
           Function.Bijective (fun h => cup h e) →
           (∀ (h : H) (x : L), ret (cup h x) = cup (T h) (Y x)) →
           LinearMap.trace E H (P * T.toLinearMap) ≠ 0 →
           (∑ S : X, (-1 : E) ^ (r-S.card) * tr ∅ S) ≠ 0))) := by
  classical
  intro E H _ _ _ _ _ r _ X V d F tr he R ret sign L _ _ _ P T Y cup e s
    hL he0 hs hP hPT hsign hbij hret htr
  have diff (U S : X) (i : Fin r) (hus : Disjoint U S) (hu : i ∉ U) (hv : i ∉ S) :
      tr U (insert i S) = tr U S + tr (insert i U) S := by
    obtain ⟨a,b,c,h⟩ := he U S i hus hu hv
    have ha (p : Bool) := (h p).2.2.2.1
    have hb (p : Bool) := (h p).2.2.2.2.1
    have hc (p : Bool) := (h p).2.2.2.2.2
    have midB (p : Bool) := VacuumSeat.middle (a p) (b p)
      (F U S p) (F U (insert i S) p) (F (insert i U) S p)
      (h p).1 (ha p) (hb p)
    have midC (p : Bool) := VacuumSeat.middle (b p) (c p)
      (F U (insert i S) p) (F (insert i U) S p) (F U S (!p))
      (h p).2.1 (hb p) (hc p)
    have midA (p : Bool) := VacuumSeat.middle (c p) (a (!p))
      (F (insert i U) S p) (F U S (!p)) (F U (insert i S) (!p))
      (h p).2.2.1 (hc p) (ha (!p))
    dsimp only [tr]
    erw [midB false, midB true, midC false, midC true, midA true, midA false]
    ring!
  rw [VacuumSeat.cube tr diff]
  exact VacuumSeat.top (H := H) (F Finset.univ ∅ false) (F Finset.univ ∅ true)
    L P T Y cup e s hL he0 hs hP hPT hsign hbij hret htr
