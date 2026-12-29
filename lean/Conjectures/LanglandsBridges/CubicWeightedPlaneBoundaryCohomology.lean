import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Multiset.Sort

theorem Conjectures.LanglandsBridges.CubicWeightedPlaneBoundaryCohomology : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (t : ℤ → ℕ),
      let I := Fin 3 → Fin 27
      let H := fun i : ℤ => Fin (t i) → E
      let A := fun i : ℤ => Fin (t i) → I → E
      let S := fun i : ℤ => Submodule.span E {x : A i |
        ∀ l : Fin (t i), ∀ p : I, ∀ g : Equiv.Perm (Fin 3), x l (p ∘ g) = x l p}
      let B := fun i : ℤ => ↥(S i)
      let J := {p : I // Monotone p}
      ∀ (C F Z : ℤ → Type)
        [∀ i, AddCommGroup (C i)] [∀ i, Module E (C i)] [∀ i, FiniteDimensional E (C i)]
        [∀ i, AddCommGroup (F i)] [∀ i, Module E (F i)] [∀ i, FiniteDimensional E (F i)]
        [∀ i, AddCommGroup (Z i)] [∀ i, Module E (Z i)]
        (u : ∀ i, C i →ₗ[E] H (i-4))
        (v : ∀ i, H (i-4) →ₗ[E] H (i-2))
        (δ : ∀ i, H (i-2) →ₗ[E] C (i+1))
        (j : ∀ i, C i →ₗ[E] B i)
        (r : ∀ i, B i →ₗ[E] F i)
        (s : ∀ i, F i →ₗ[E] C (i+1))
        (p : ∀ i, F i →ₗ[E] Z i)
        (ev : ∀ i, B i →ₗ[E] Z i),
        (∀ i, v i = 0 ∧ LinearMap.range (u i) = LinearMap.ker (v i) ∧
          LinearMap.range (v i) = LinearMap.ker (δ i) ∧
          LinearMap.range (δ i) = LinearMap.ker (u (i+1))) →
        (∀ i, LinearMap.range (j i) = LinearMap.ker (r i) ∧
          LinearMap.range (r i) = LinearMap.ker (s i) ∧
          LinearMap.range (s i) = LinearMap.ker (j (i+1))) →
        (∀ i, Function.Injective (ev i) ∧ (p i).comp (r i) = ev i) →
        Fintype.card J = 3654 ∧
        ∀ i : ℤ,
          (∃ e : B i ≃ₗ[E] (Fin (t i) → J → E),
            ∀ x l w, e x l w = x.val l w.val) ∧
          Function.Injective (r i) ∧ j i = 0 ∧ Function.Surjective (s i) ∧
          Module.finrank E (F i) = 3654*t i + t (i-2) + t (i-3)) := by
  classical
  intro E _ _ t I H A S B J C F Z _ _ _ _ _ _ _ _ u v δ j r s p ev hu hj hp
  let sort : I → J := fun x => ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩
  have hcard : Fintype.card J = 3654 := by
    let encode : J → Sym (Fin 27) 3 := fun w =>
      ⟨(List.ofFn w.val : Multiset (Fin 27)), by simp⟩
    have hinj : Function.Injective encode := by
      intro x y h
      have he : (List.ofFn x.val : Multiset (Fin 27)) = List.ofFn y.val :=
        congrArg Subtype.val h
      apply Subtype.ext
      apply List.ofFn_injective
      exact (Multiset.coe_eq_coe.mp he).eq_of_pairwise'
        x.property.sortedLE_ofFn.pairwise y.property.sortedLE_ofFn.pairwise
    have hsur : Function.Surjective encode := by
      intro m
      have aux (n : ℕ) (l : List (Fin 27)) (h : l.length = n) :
          ∃ f : Fin n → Fin 27, List.ofFn f = l := by
        subst n
        exact ⟨l.get, List.ofFn_get l⟩
      obtain ⟨f, hf⟩ := aux 3 (m.val.sort (· ≤ ·)) (by simp)
      refine ⟨sort f, Subtype.ext ?_⟩
      change (List.ofFn (f ∘ Tuple.sort f) : Multiset (Fin 27)) = m.val
      rw [Multiset.coe_eq_coe.mpr ((Tuple.sort f).ofFn_comp_perm f), hf, Multiset.sort_eq]
    rw [Fintype.card_congr (Equiv.ofBijective encode ⟨hinj, hsur⟩),
      Sym.card_sym_eq_choose, Fintype.card_fin]
    decide
  have hir (i : ℤ) : Function.Injective (r i) := by
    intro x y h
    apply (hp i).1
    rw [← (hp i).2, LinearMap.comp_apply, LinearMap.comp_apply, h]
  have hj0 (i : ℤ) : j i = 0 :=
    LinearMap.range_eq_bot.mp ((hj i).1.trans (LinearMap.ker_eq_bot.mpr (hir i)))
  refine ⟨hcard, ?_⟩
  intro i
  have hs : Function.Surjective (s i) := by
    rw [← LinearMap.range_eq_top, (hj i).2.2, hj0, LinearMap.ker_zero]
  let proj : B i →ₗ[E] (Fin (t i) → J → E) :=
    { toFun := fun x l w => x.val l w.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective proj := by
    have inv (x : B i) (l : Fin (t i)) (a : I) (g : Equiv.Perm (Fin 3)) :
        x.val l (a ∘ g) = x.val l a := by
      have h := x.property
      change x.val ∈ Submodule.span E {y : A i | ∀ l : Fin (t i), ∀ p : I,
        ∀ g : Equiv.Perm (Fin 3), y l (p ∘ g) = y l p} at h
      generalize x.val = z at *
      induction h using Submodule.span_induction with
      | mem z hz => exact hz l a g
      | zero => rfl
      | add x y _ _ ih jh => exact congrArg₂ (· + ·) ih jh
      | smul c x _ ih => exact congrArg (fun z : E => c • z) ih
    intro x y h
    apply Subtype.ext
    funext l a
    rw [← inv x l a (Tuple.sort a), ← inv y l a (Tuple.sort a)]
    exact congrFun (congrFun h l) (sort a)
  have hsur : Function.Surjective proj := by
    intro y
    have h : (fun l a => y l (sort a)) ∈ S i := by
      apply Submodule.subset_span
      intro l a g
      exact congrArg (y l) (Subtype.ext Tuple.comp_perm_comp_sort_eq_comp_sort)
    refine ⟨⟨_, h⟩, ?_⟩
    funext l w
    change y l (sort w.val) = y l w
    apply congrArg (y l)
    apply Subtype.ext
    change w.val ∘ Tuple.sort w.val = w.val
    rw [Tuple.sort_eq_refl_iff_monotone.mpr w.property]
    rfl
  let e := LinearEquiv.ofBijective proj ⟨hi, hsur⟩
  refine ⟨⟨e, fun _ _ _ => rfl⟩, hir i, hj0 i, hs, ?_⟩
  have hd : Function.Injective (δ i) := by
    rw [← LinearMap.ker_eq_bot, ← (hu i).2.2.1, (hu i).1, LinearMap.range_zero]
  have ht (a : ℤ) : LinearMap.range (u a) = ⊤ := by
    rw [(hu a).2.1, (hu a).1, LinearMap.ker_zero]
  have hc := (u (i+1)).finrank_range_add_finrank_ker
  rw [ht, finrank_top, ← (hu i).2.2.2, LinearMap.finrank_range_of_inj hd] at hc
  have hf := (s i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, ← (hj i).2.1,
    LinearMap.finrank_range_of_inj (hir i), e.finrank_eq] at hf
  simp only [H, Module.finrank_pi, Fintype.card_fin,
    show i+1-4 = i-3 by omega] at hc
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Nat.mul_one, hcard, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hf
  omega
