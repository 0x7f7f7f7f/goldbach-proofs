import Mathlib
open scoped Classical

/-- Torsion denominator bridge for the BSD entrances, in the
porting line from openai/math (Apache-2.0, main 0364b3e06d1c;
the strong BSD statement there is over the rationals, while the
platform leading-coefficient entrance is over a number field).
The entrance denominator contains the squared cardinality of
`AddCommGroup.torsion E.Point`, whereas the regulator and rank
pieces quotient by `Submodule.torsion ℤ E.Point`.  Under the
entrance hypothesis `Module.Finite ℤ W.Point` this lemma shows
the two torsion objects have the same cardinality, that the
torsion group is finite, and that the squared denominator
factor is a nonzero real number, so entrance and U-line
solutions can use `Conjectures.Bsd.TorsionCardFiniteApi`
directly.  Self-proved: finite additive order is the same as
being killed by a nonzero integer, and a finitely generated
torsion abelian group is finite.  The BSD formula itself, the
period, the regulator value and the Tate-Shafarevich group are
not claimed. -/
theorem Conjectures.Bsd.TorsionCardFiniteApi : ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic] [Module.Finite ℤ W.Point], Finite (AddCommGroup.torsion W.Point) ∧ Nat.card (AddCommGroup.torsion W.Point) = Nat.card (Submodule.torsion ℤ W.Point) ∧ 1 ≤ Nat.card (AddCommGroup.torsion W.Point) ∧ ((Nat.card (AddCommGroup.torsion W.Point) : ℝ) ^ 2) ≠ 0 := by
  intro K _ _ _ W _ _
  have hmem : ∀ x : W.Point,
      x ∈ AddCommGroup.torsion W.Point ↔
        x ∈ Submodule.torsion ℤ W.Point := by
    intro x
    have hiter : ∀ (n : ℕ) (y : W.Point),
        (fun z : W.Point => x + z)^[n] y = n • x + y := by
      intro n
      induction n with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply, ih]
        simp only [succ_nsmul]
        abel
    constructor
    · intro hx
      obtain ⟨n, hn, hnx⟩ := hx
      refine ⟨⟨(n : ℤ), ?_⟩, ?_⟩
      · simp only [mem_nonZeroDivisors_iff_ne_zero]
        exact_mod_cast hn.ne'
      · show ((n : ℤ)) • x = 0
        rw [Nat.cast_smul_eq_nsmul]
        have hnx' : (fun y : W.Point => x + y)^[n] 0 = 0 := hnx
        rw [hiter n 0, add_zero] at hnx'
        exact hnx'
    · intro hx
      obtain ⟨⟨r, hr⟩, hrx⟩ := hx
      rw [mem_nonZeroDivisors_iff_ne_zero] at hr
      have hrx' : r • x = 0 := hrx
      refine ⟨r.natAbs, Int.natAbs_pos.mpr hr, ?_⟩
      have h : r.natAbs • x = 0 := by
        rw [← Nat.cast_smul_eq_nsmul ℤ]
        by_cases hr0 : 0 ≤ r
        · have h2 : ((r.natAbs : ℤ)) = r := by omega
          rw [h2]
          exact hrx'
        · have h2 : ((r.natAbs : ℤ)) = -r := by omega
          rw [h2, neg_smul, hrx', neg_zero]
      show (fun y : W.Point => x + y)^[r.natAbs] 0 = 0
      rw [hiter r.natAbs 0, add_zero]
      exact h
  let e : (AddCommGroup.torsion W.Point) ≃
      (Submodule.torsion ℤ W.Point) :=
    { toFun := fun x => ⟨x.1, (hmem x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hmem x.1).mpr x.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  have hfin_sub : Finite (Submodule.torsion ℤ W.Point) := by
    apply Module.finite_of_fg_torsion
    intro x
    obtain ⟨a, ha⟩ := x.2
    refine ⟨a, ?_⟩
    apply Subtype.ext
    show a • x.1 = 0
    exact ha
  haveI := hfin_sub
  have hfin : Finite (AddCommGroup.torsion W.Point) :=
    Finite.of_equiv _ e.symm
  have hcard : Nat.card (AddCommGroup.torsion W.Point) =
      Nat.card (Submodule.torsion ℤ W.Point) :=
    Nat.card_congr e
  have hpos : 1 ≤ Nat.card (AddCommGroup.torsion W.Point) := by
    haveI := hfin
    haveI : Nonempty (AddCommGroup.torsion W.Point) := ⟨0⟩
    exact Nat.card_pos
  refine ⟨hfin, hcard, hpos, ?_⟩
  apply pow_ne_zero
  exact_mod_cast (by omega : Nat.card (AddCommGroup.torsion W.Point) ≠ 0)
