import Mathlib

namespace FlagSeat

theorem splitEven {R : Type} [CommRing R] {U V W : Bool → Type}
    [∀ p, AddCommGroup (U p)] [∀ p, Module R (U p)]
    [∀ p, AddCommGroup (V p)] [∀ p, Module R (V p)]
    [∀ p, AddCommGroup (W p)] [∀ p, Module R (W p)]
    (f : ∀ p, U p →ₗ[R] V p)
    (g : ∀ p, V p →ₗ[R] W p)
    (h : ∀ p, W p →ₗ[R] U (!p))
    (he : ∀ p, LinearMap.range (f p) = LinearMap.ker (g p) ∧
      LinearMap.range (g p) = LinearMap.ker (h p) ∧
      LinearMap.range (h p) = LinearMap.ker (f (!p)))
    {i j : ℕ}
    (hU : Subsingleton (U true) ∧ Nonempty (U false ≃ₗ[R] (Fin i → R)))
    (hW : Subsingleton (W true) ∧ Nonempty (W false ≃ₗ[R] (Fin j → R))) :
    Subsingleton (V true) ∧ Nonempty (V false ≃ₗ[R] (Fin (i+j) → R)) := by
  obtain ⟨hu, ⟨e⟩⟩ := hU
  obtain ⟨hw, ⟨e'⟩⟩ := hW
  constructor
  · have hs : Function.Surjective (f true) := by
      rw [← LinearMap.range_eq_top, (he true).1, LinearMap.ker_eq_top]
      ext x
      exact hw.elim _ _
    exact hs.subsingleton
  · have hi : Function.Injective (f false) := by
      have he' : (h true).range = (f false).ker := (he true).2.2
      rw [← LinearMap.ker_eq_bot, ← he', LinearMap.range_eq_bot]
      ext x
      exact (congrArg (h true) (hw.elim x 0)).trans (map_zero _)
    have hs : Function.Surjective (g false) := by
      rw [← LinearMap.range_eq_top, (he false).2.1, LinearMap.ker_eq_top]
      ext x
      exact hu.elim _ _
    have hx : Function.Exact (f false) (g false) := LinearMap.exact_iff.mpr (he false).1.symm
    let : Module.Projective R (W false) := Module.Projective.of_equiv' e'.symm
    obtain ⟨s, hs'⟩ := Module.projective_lifting_property (g false) LinearMap.id hs
    let d := (hx.splitSurjectiveEquiv hi ⟨s, hs'⟩).val
    exact ⟨((d.trans (e.prodCongr e')).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin i) (Fin j) R R).symm).trans
      (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)⟩

theorem elementary {R : Type} [CommRing R] [IsLocalRing R] [Finite R]
    (E : ℕ → ℕ → Bool → Type)
    [∀ a b p, AddCommGroup (E a b p)] [∀ a b p, Module R (E a b p)]
    (base : ∀ a : ℕ, Nonempty (E a 0 false ≃ₗ[R] R) ∧ Subsingleton (E a 0 true) ∧
      Nonempty (E 0 a false ≃ₗ[R] R) ∧ Subsingleton (E 0 a true))
    (symm : ∀ a b : ℕ, ∀ p, Nonempty (E a b p ≃ₗ[R] E b a p))
    (step : ∀ a b : ℕ, (a ≤ b → ∃ (f : ∀ p, E a (b + 1) p →ₗ[R] E (a + 1) (b + 1) p)
      (g : ∀ p, E (a + 1) (b + 1) p →ₗ[R] E (a + 1) b p)
      (h : ∀ p, E (a + 1) b p →ₗ[R] E a (b + 1) (!p)),
      ∀ p, LinearMap.range (f p) = LinearMap.ker (g p) ∧
        LinearMap.range (g p) = LinearMap.ker (h p) ∧
        LinearMap.range (h p) = LinearMap.ker (f (!p))))
    (a b : ℕ) :
    Subsingleton (E a b true) ∧ Nonempty (E a b false ≃ₗ[R] (Fin (Nat.choose (a+b) a) → R)) := by
  let P := fun i j => Subsingleton (E i j true) ∧
    Nonempty (E i j false ≃ₗ[R] (Fin (Nat.choose (i+j) i) → R))
  have zero (j : ℕ) : P 0 j := by
    obtain ⟨⟨e⟩, ht⟩ := (base j).2.2
    refine ⟨ht, ?_⟩
    rw [Nat.choose_zero_right]
    exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) R R).symm⟩
  have flip (i j : ℕ) (hp : P j i) : P i j := by
    obtain ⟨ht, ⟨e⟩⟩ := hp
    obtain ⟨u⟩ := symm i j true
    obtain ⟨v⟩ := symm i j false
    refine ⟨u.injective.subsingleton, ?_⟩
    rw [Nat.choose_symm_add, Nat.add_comm i j]
    exact ⟨v.trans e⟩
  have go : ∀ n i j : ℕ, i+j = n → P i j := by
    intro n
    induction n with
    | zero =>
      intro i j he
      have hi : i = 0 := by omega
      subst i
      exact zero j
    | succ n ih =>
      have small (i j : ℕ) (he : i+j = n+1) (hle : i ≤ j) : P i j := by
        cases i with
        | zero => exact zero j
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            obtain ⟨f, g, h, hx⟩ := step i j (by omega)
            have hleft := ih i (j+1) (by omega)
            have hright := ih (i+1) j (by omega)
            have hs := splitEven f g h hx hleft hright
            have hc : (i.succ + j.succ).choose i.succ =
                (i + (j+1)).choose i + (i+1+j).choose (i+1) := by
              rw [Nat.add_succ, Nat.choose_succ_succ]
              rw [show i.succ + j = i + (j+1) by omega]
            unfold P
            rw [hc]
            exact hs
      intro i j he
      rcases le_total i j with h | h
      · exact small i j he h
      · exact flip i j (small j i (by omega) h)
  exact go (a+b) a b rfl

end FlagSeat

namespace FlagSeat

theorem summand {R : Type} [CommRing R] [IsLocalRing R] [Finite R]
    {ι : Type} [Fintype ι] (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {m : ℕ} (he : Nonempty ((Fin m → R) ≃ₗ[R] ((i : ι) → V i))) :
    (∀ i, Module.Finite R (V i) ∧ Module.Free R (V i)) ∧ (∑ i, Module.finrank R (V i)) = m := by
  classical
  obtain ⟨e⟩ := he
  let : Module.Finite R ((i : ι) → V i) := Module.Finite.equiv e
  let : Module.Free R ((i : ι) → V i) := Module.Free.of_equiv e
  let finiteV : ∀ i, Module.Finite R (V i) := fun i =>
    Module.Finite.of_surjective (LinearMap.proj i) (LinearMap.proj_surjective (φ := V) i)
  let freeV : ∀ i, Module.Free R (V i) := by
    intro i
    let : Module.Projective R (V i) := Module.Projective.of_split
      (LinearMap.single R V i) (LinearMap.proj i) (LinearMap.proj_comp_single_same R V i)
    exact Module.free_of_flat_of_isLocalRing
  refine ⟨fun i => ⟨finiteV i, freeV i⟩, ?_⟩
  rw [← Module.finrank_pi_fintype R (M := V), ← e.finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

theorem coords {R : Type} [CommRing R] [IsLocalRing R] (V : Type) [AddCommGroup V]
    [Module R V] [Module.Finite R V] [Module.Free R V] (m : ℕ) (h : Module.finrank R V = m) :
    Nonempty (V ≃ₗ[R] (Fin m → R)) :=
  ⟨(Module.finBasisOfFinrankEq R V h).equivFun⟩

end FlagSeat

namespace FlagSeat

open Polynomial

noncomputable def count (l d : ℕ) : ℕ :=
  Polynomial.lcoeff ℕ (l + d) ((1 + X + X ^ 2 : Polynomial ℕ) ^ l)

theorem count_sum (l d : ℕ) (hd : d ≤ l) :
    (∑ S : Finset (Fin l), count (l - S.card) d) =
      Nat.choose ((l + d) + (l - d)) (l + d) := by
  let W : Polynomial ℕ := 1 + X + X ^ 2
  have he : (1 + X : Polynomial ℕ) ^ ((l + d) + (l - d)) =
      ∑ S : Finset (Fin l), W ^ (l - S.card) * X ^ S.card := by
    calc
      _ = ∏ _i : Fin l, (X + W) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          show (l + d) + (l - d) = 2 * l by omega, pow_mul]
        exact congrArg (fun z : Polynomial ℕ => z ^ l) (by dsimp [W]; ring)
      _ = _ := by
        rw [Finset.prod_add (fun _i : Fin l => (X : Polynomial ℕ)) (fun _i => W),
          Finset.powerset_univ]
        refine Finset.sum_congr rfl ?_
        intro S _
        rw [Finset.prod_const, Finset.prod_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, mul_comm]
  have hcoeff := congrArg (Polynomial.lcoeff ℕ (l + d)) he
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_one_add_X_pow, Nat.cast_id,
    map_sum] at hcoeff
  refine Eq.trans ?_ hcoeff.symm
  refine Finset.sum_congr rfl ?_
  intro S _
  have hs : S.card ≤ l := by simpa only [Fintype.card_fin] using S.card_le_univ
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul_X_pow', ite_eq_left (by omega),
    show l + d - S.card = l - S.card + d by omega]
  rfl

theorem count_zero (l d : ℕ) (h : l < d) : count l d = 0 := by
  rw [count, Polynomial.lcoeff_apply]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hw : (1 + X + X ^ 2 : Polynomial ℕ).natDegree ≤ 2 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    refine max_le ((Polynomial.natDegree_add_le _ _).trans ?_) ?_
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X]
      omega
    · rw [Polynomial.natDegree_X_pow]
  exact lt_of_le_of_lt (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left l hw))
    (show l * 2 < l + d by omega)

end FlagSeat

namespace FlagSeat

theorem recover (x y : ℕ → ℕ) (d : ℕ)
    (below : ∀ l, l < d → x l = y l)
    (hsum : ∀ l, d ≤ l →
      (∑ S : Finset (Fin l), x (l - S.card)) =
      (∑ S : Finset (Fin l), y (l - S.card))) (l : ℕ) : x l = y l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases h : d ≤ l
    · have he := hsum l h
      let S : Finset (Fin l) := ∅
      let T := (Finset.univ : Finset (Finset (Fin l))).erase S
      have hrest : (∑ t ∈ T, x (l - t.card)) = (∑ t ∈ T, y (l - t.card)) := by
        apply Finset.sum_congr rfl
        intro t ht
        have hn : t ≠ ∅ := (Finset.mem_erase.mp ht).1
        have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
        have hle := Finset.card_le_univ t
        rw [Fintype.card_fin] at hle
        exact ih _ (by omega)
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S),
        ← Finset.sum_erase_add Finset.univ (fun t => y (l - t.card)) (Finset.mem_univ S),
        hrest] at he
      simpa [S] using Nat.add_left_cancel he
    · exact below l (lt_of_not_ge h)

theorem vanish {R : Type} [CommRing R] {ι : Type} (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {B : Type} [AddCommGroup B] [Module R B]
    (hb : Subsingleton B) (e : B ≃ₗ[R] ((i : ι) → V i)) (i : ι) :
    Subsingleton (V i) := by
  classical
  have hh := e.surjective.subsingleton
  refine ⟨fun x y => ?_⟩
  have he : (Pi.single i x : ∀ i, V i) = Pi.single i y := hh.elim _ _
  simpa using congrFun he i

end FlagSeat

theorem Conjectures.LanglandsBridges.PairedLatticeFlagFibre : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [Finite R]
      (E H : ℕ → ℕ → Bool → Type)
      [∀ a b p, AddCommGroup (E a b p)] [∀ a b p, Module R (E a b p)]
      [∀ l d p, AddCommGroup (H l d p)] [∀ l d p, Module R (H l d p)],
      IsUnit (2 : R) →
      (∀ a : ℕ, Nonempty (E a 0 false ≃ₗ[R] R) ∧ Subsingleton (E a 0 true) ∧
        Nonempty (E 0 a false ≃ₗ[R] R) ∧ Subsingleton (E 0 a true)) →
      (∀ a b : ℕ, ∀ p, Nonempty (E a b p ≃ₗ[R] E b a p)) →
      (∀ a b : ℕ, (a ≤ b → ∃ (f : ∀ p, E a (b + 1) p →ₗ[R] E (a + 1) (b + 1) p)
        (g : ∀ p, E (a + 1) (b + 1) p →ₗ[R] E (a + 1) b p)
        (h : ∀ p, E (a + 1) b p →ₗ[R] E a (b + 1) (!p)),
        ∀ p, LinearMap.range (f p) = LinearMap.ker (g p) ∧
          LinearMap.range (g p) = LinearMap.ker (h p) ∧
          LinearMap.range (h p) = LinearMap.ker (f (!p)))) →
      (∀ l d : ℕ, (l < d → ∀ p, Subsingleton (H l d p))) →
      (∀ l d : ℕ, (d ≤ l → ∀ p, Nonempty
        (E (l + d) (l - d) p ≃ₗ[R] ((s : Finset (Fin l)) → H (l - s.card) d p)))) →
      ∀ l d : ℕ, (d ≤ l →
        let c := Polynomial.lcoeff ℕ (l+d) ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ l)
        Subsingleton (H l d true) ∧ Nonempty (H l d false ≃ₗ[R] (Fin c → R)))) := by
  classical
  intro R _ _ _ E H _ _ _ _ _hu hbase hsym hstep hzero hflag l d hd c
  have elementary := FlagSeat.elementary (R := R) E hbase hsym hstep
  have split (a : ℕ) (ha : d ≤ a) :=
    FlagSeat.summand (R := R) (fun S : Finset (Fin a) => H (a-S.card) d false)
      (m := Nat.choose ((a+d)+(a-d)) (a+d)) (by
        obtain ⟨e⟩ := (elementary (a+d) (a-d)).2
        obtain ⟨f⟩ := hflag a d ha false
        exact ⟨e.symm.trans f⟩)
  constructor
  · obtain ⟨e⟩ := hflag l d hd true
    have hh := FlagSeat.vanish (R := R) (fun S : Finset (Fin l) => H (l-S.card) d true)
      (elementary (l+d) (l-d)).1 e ∅
    simpa using hh
  · have hh := (split l hd).1 ∅
    simp only [Finset.card_empty, Nat.sub_zero] at hh
    have : Module.Finite R (H l d false) := hh.1
    have : Module.Free R (H l d false) := hh.2
    apply FlagSeat.coords
    refine FlagSeat.recover (fun i => Module.finrank R (H i d false))
      (fun i => FlagSeat.count i d) d ?_ ?_ l
    · intro i hi
      have : Subsingleton (H i d false) := hzero i d hi false
      exact Module.finrank_zero_of_subsingleton.trans (FlagSeat.count_zero i d hi).symm
    · intro i hi
      exact (split i hi).2.trans (FlagSeat.count_sum i d hi).symm
