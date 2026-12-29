import Mathlib
import Conjectures.Bsd.W28JetVanKernelField

/- W28 finite jet supply. Bound every non-archimedean place away from
the finitely many factors of a common integral multiplier.
Bill and AV interfaces from the Apache-2.0 C03 and C07C08 modules. -/

namespace W28FiniteJet
open Filter
open scoped PadicComplex

theorem norm_small (p : ℕ) [Fact p.Prime] {x : PadicComplex p} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by
  have hi : IsIntegral (PadicComplexInt p) x := hx.tower_top
  have hh := (PadicComplexInt.integers p).isIntegral_iff_v_le_one.mp hi
  rw [PadicComplex.norm_eq_norm]
  simp only [Valued.v.norm_def, PadicComplex.RankOne.hom_eq_embedding]
  rw [Valuation.embedding_restrict (PadicComplex.valued p).v x]
  exact_mod_cast hh

theorem unit_norm (p : ℕ) [Fact p.Prime] (m : ℕ) (h : m < p) (hm : m ≠ 0) :
    ‖(m : PadicComplex p)‖ = 1 := by
  have e := PadicComplex.norm_extends' p (m : ℚ_[p])
  rw [map_natCast, PadicComplex.coe_natCast] at e
  rw [e, Padic.norm_natCast_eq_one_iff]
  exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr (fun d =>
    (Nat.not_le.mpr h) (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) d))

theorem mult {K : Type} [Field K] [CharZero K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (y : K) :
    ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * y) := by
  letI : Algebra.IsAlgebraic ℤ ℚ := by
    constructor
    intro q
    refine ⟨Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num, ?_, ?_⟩
    · intro h
      have he := congrArg (fun f : Polynomial ℤ => f.coeff 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C,
        Polynomial.coeff_zero, Nat.one_ne_zero, if_false, if_true, sub_zero] at he
      exact q.den_ne_zero (by exact_mod_cast he)
    · simp [mul_comm, Rat.mul_den_eq_num]
  have a : IsAlgebraic ℤ y := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y).restrictScalars ℤ
  obtain ⟨z, hz, h⟩ := a.exists_integral_multiple
  rw [zsmul_eq_mul] at h
  refine ⟨z.natAbs,Int.natAbs_ne_zero.mpr hz,?_⟩
  rcases le_total 0 z with hz' | hz'
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hz']
    exact h
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos hz', Int.cast_neg, neg_mul]
    exact h.neg

open Conjectures.Bsd.SeedC03
open scoped Conjectures.Bsd.SeedC03.RankCircuits

theorem small (y : KB) : ∀ᶠ r in cofinite, ∀ v : Abs r, v.abs y ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := mult y
  have q : {p : Nat.Primes | p.val ≤ n}.Finite :=
    (Set.finite_Iic n).preimage (f := fun p : Nat.Primes => p.val) Subtype.val_injective.injOn
  apply eventually_cofinite.mpr
  apply Set.Finite.subset ((q.image (some : Nat.Primes → RP)).insert none)
  rintro (_|p) h
  · exact Set.mem_insert _ _
  by_contra hnot
  have np : n < p.val := lt_of_not_ge fun hp => hnot (Set.mem_insert_of_mem none
    (Set.mem_image_of_mem some (show p ∈ {a : Nat.Primes | a.val ≤ n} from hp)))
  apply h
  intro v
  obtain ⟨σ,e⟩ := v.isEmb
  rw [e]
  have hb : IsIntegral ℤ ((n : PadicComplex p.val) * σ y) := by
    rw [← map_natCast σ n, ← map_mul]
    apply hi.map_of_comp_eq (RingHom.id ℤ) σ
    exact Subsingleton.elim _ _
  have hh := norm_small p.val hb
  rw [norm_mul,unit_norm p.val n np hn,one_mul] at hh
  exact hh

end W28FiniteJet


open Conjectures.Bsd.SeedC03 Conjectures.Bsd.RadcomMegaC07C08
open Filter

namespace W28FiniteJet

theorem one_cost (y : KB) : ∃ b : Bill, 0 ≤ b ∧ Budget.Covers b y := by
  obtain ⟨F, hy⟩ := NF.exists_mem y
  let b : Bill :=
    { fn := fun _ v => Real.log (max 1 (v.abs y))
      cofinite := by
        filter_upwards [small y] with r hr
        intro v
        rw [max_eq_left (hr v), Real.log_one]
      field := by
        refine ⟨F, ?_⟩
        intro r v w h
        rw [AV.restr_eq_iff.mp h y hy] }
  refine ⟨b, ?_, ?_⟩
  · intro r v
    exact Real.log_nonneg (le_max_left _ _)
  · intro r v
    change v.abs y ≤ Real.exp (Real.log (max 1 (v.abs y)))
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    exact le_max_right _ _

end W28FiniteJet

theorem Conjectures.Bsd.W28JetFiniteCoversSupply : ((∀ (y : Conjectures.Bsd.SeedC03.KB), ∃ d : Conjectures.Bsd.RadcomMegaC07C08.Bill, 0 ≤ d ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Covers d y) ∧ (∀ (n : ℕ) (x : Fin n → Conjectures.Bsd.SeedC03.KB), ∃ b : Fin n → Conjectures.Bsd.RadcomMegaC07C08.Bill, (∀ j, 0 ≤ b j) ∧ ∀ j, Conjectures.Bsd.RadcomMegaC07C08.Budget.Covers (b j) (x j)) ∧ (∀ (n : ℕ) (c : Fin n → Conjectures.Bsd.SeedEcTower.KB), ∃ b : Fin n → Conjectures.Bsd.RadcomMegaC07C08.Bill, (∀ j, 0 ≤ b j) ∧ ∀ j, Conjectures.Bsd.RadcomMegaC07C08.Budget.Covers (b j) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (c j)))) := by
  classical
  choose d hd hcov using W28FiniteJet.one_cost
  exact ⟨W28FiniteJet.one_cost,
    fun _ x => ⟨fun j => d (x j), fun j => hd _, fun j => hcov _⟩,
    fun _ c => ⟨fun j => d (CohExt.kbEquiv.symm (c j)), fun j => hd _, fun j => hcov _⟩⟩
