import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Height
import Mathlib.RingTheory.Valuation.LocalSubring
import Conjectures.Bsd.ClosureOaiPort02.OAI_Algebra_Order_MultiplicationBounds
import Mathlib.RingTheory.Norm.Transitivity
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase02
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase01
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase04
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.Real
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_EllipticRank_Apex_Burke_Mean
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Place_Basic -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section


namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}


lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  simpa using norm_algebraMap (Cp p) (x : Padic p.val)

lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_p (p : Nat.Primes) : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ :=
  (cp_norm_nat ..).trans Padic.norm_p

lemma cp_norm_nat_lt {x : ℕ} : ‖(x : Cp p)‖ < 1 ↔ p.val ∣ x := by
  rw [cp_norm_nat, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]

lemma cp_norm_nat_unit {x : ℕ} : ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  rw [cp_norm_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

lemma cp_norm_int_unit {x : ℤ} : ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]


def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) := {
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    show ‖_‖ ≤ 1
    rw [norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  , add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' {x} hx := by simpa using hx
  mem_or_inv_mem' x := by
    show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀

}

omit [NumberField K] in
lemma finEmb_norm_le_one (v : FinEmb K p) (x : 𝓞 K) : ‖v x‖ ≤ 1 := by

  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

lemma rat_integer {x : ℚ} (hx : ∀ p : Nat.Primes, ‖(x : Cp p)‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = x := by
  suffices x.den = 1 from ⟨_, by simpa [this] using (Rat.den_mul_eq_num x).symm⟩
  by_contra ne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ne
  let p : Nat.Primes := ⟨q,hq⟩
  have hn : ¬ q ∣ x.num.natAbs := hq.coprime_iff_not_dvd.mp
    (x.reduced.symm.of_dvd_left hd)
  have eq := congrArg (fun z : ℚ => ‖(z : Cp p)‖) (Rat.den_mul_eq_num x)
  push_cast at eq
  have : ‖(x.num : Cp p)‖ = 1 := cp_norm_int_unit.mpr (by rw [← Int.dvd_natAbs]; exact_mod_cast hn)
  rw [norm_mul, this] at eq
  exact ne_of_lt (OAI.OrderedMultiplication.mul_lt_one_of_left_lt (norm_nonneg _) (cp_norm_nat_lt.mpr hd) (hx p)) eq

open Polynomial


lemma integral_of_fin {x : K} (hx : ∀ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ ≤ 1) :
    IsIntegral ℤ x := by
  classical
  have hm := minpoly.monic (IsIntegral.of_finite ℚ x)
  suffices minpoly ℚ x ∈ lifts (algebraMap ℤ ℚ) by
    obtain ⟨P,hP⟩ := (mem_lifts _).mp this
    refine ⟨P, monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hP.symm ▸ hm), ?_⟩
    show aeval x P = 0
    rw [← aeval_map_algebraMap ℚ, hP, minpoly.aeval]
  rw [lifts_iff_coeff_lifts]
  intro n
  apply rat_integer
  intro p
  let R := cpInt p
  suffices h : (minpoly ℚ x).map (algebraMap ℚ (Cp p)) ∈ lifts (algebraMap R (Cp p)) by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp h n
    rw [coeff_map, eq_ratCast] at hc
    rw [← hc]
    exact c.2
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)]
  apply Multiset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _)
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hb
  have : z ∈ (minpoly ℚ x).rootSet (Cp p) := by simpa [rootSet_def] using hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
  obtain ⟨v,rfl⟩ := this
  exact ⟨X - C (⟨_,hx p v⟩ : R), by simp⟩

open Filter

def finPlaces (K : Type*) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) := s.sigma fun _ => Finset.univ

@[simp] lemma mem_finPlaces (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ finPlaces K s ↔ v.1 ∈ s := by simp [finPlaces]

lemma cofinite_finPlace (P : FinPlace K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ p in cofinite, ∀ v, P ⟨p,v⟩ := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    apply (h.image Sigma.fst).subset
    intro p hp
    obtain ⟨v,hv⟩ := not_forall.mp hp
    exact ⟨⟨p,v⟩,hv,rfl⟩
  · intro h
    apply (finPlaces K h.toFinset).finite_toSet.subset
    rintro ⟨p,v⟩ hp
    simp
    exact ⟨v,hp⟩

lemma cofinite_place (P : Place K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.fin v) := by
  constructor
  · exact fun h => Function.Injective.tendsto_cofinite (f := Place.fin)
      (fun _ _ => Place.fin.inj) |>.eventually h
  rw [eventually_cofinite, eventually_cofinite]
  intro h
  apply ((Set.finite_range Place.arch).union (h.image Place.fin)).subset
  rintro (σ|v) hv
  · exact .inl ⟨σ,rfl⟩
  · exact .inr ⟨v,hv,rfl⟩


lemma integral_multiple (x : K) :
    ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  have h := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  simpa [zsmul_eq_mul] using h.exists_integral_multiple

lemma cofinite_nat_unit {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ p in cofinite, ‖(n : Cp p)‖ = 1 := by
  have h : ∀ᶠ p in cofinite, p ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]; exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  exact cp_norm_nat_unit.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨p.prop,h,hn⟩)

lemma cofinite_abs_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n*x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  simpa [hu, norm_mul] using h

lemma cofinite_abs_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abs x = 1 := by
  filter_upwards [cofinite_abs_le_one x, cofinite_abs_le_one x⁻¹] with v h hi
  exact h.antisymm (by rwa [map_inv₀, inv_le_one₀ (v.abs.pos hx)] at hi)


lemma cofinite_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abs x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  filter_upwards [cofinite_abs_eq_one h] with v hv
  simp [hv]

variable {f g : Place K → ℝ}

lemma psum_add (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0) :
    psum (fun v => f v + g v) = psum f + psum g := by
  rw [psum, finsum_add_distrib hf hg, add_div]; rfl

lemma psum_nonneg (hf : ∀ v, 0 ≤ f v) : 0 ≤ psum f :=
  div_nonneg (finsum_nonneg hf) (by positivity)

lemma psum_mono (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0)
    (h : ∀ v, f v ≤ g v) : psum f ≤ psum g := by
  rw [psum, psum, ← sub_nonneg, ← sub_div, ← finsum_sub_distrib hg hf]
  exact psum_nonneg (f := fun v => g v - f v) fun v => sub_nonneg.mpr (h v)


lemma psum_finite_basic (s : Finset (FinPlace K))
    (hf : ∀ v, v ∉ s → f (.fin v) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v)) / finrank ℚ K := by
  let a : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
  let b : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩
  have hd : Disjoint (Finset.univ.map a) (s.map b) := by
    simp [Finset.disjoint_left, a, b]
  rw [psum, finsum_eq_sum_of_support_subset f
      (s := Finset.disjUnion _ _ hd),
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  · rfl
  · rintro (σ|v) h
    · exact Finset.mem_disjUnion.mpr (.inl (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _,rfl⟩))
    · have hv : v ∈ s := by_contradiction fun h' => h (hf v h')
      exact Finset.mem_disjUnion.mpr (.inr (Finset.mem_map.mpr ⟨v,hv,rfl⟩))

lemma psum_finite (s : Finset Nat.Primes)
    (hf : ∀ p, p ∉ s → ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ p ∈ s, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [psum_finite_basic (finPlaces K s), Finset.sum_sigma']
  · rfl
  · intro v hv; exact hf _ (by simpa using hv) _

end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_Place_Product -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Filter Real

lemma prod_embeddings (F : Type*) [Field F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∏ v : K →+* F, v x = (Algebra.norm ℚ x : F) := by
  rw [← eq_ratCast (algebraMap ℚ F), Algebra.norm_eq_prod_embeddings]
  exact (RingHom.equivRatAlgHom K F).prod_comp fun v => v x

lemma sum_log_norm_embeddings (F : Type*) [NormedField F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∑ v : K →+* F, log ‖v x‖ = log ‖(Algebra.norm ℚ x : F)‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← prod_embeddings, norm_prod, log_prod]
  exact fun v _ => norm_ne_zero_iff.mpr ((map_ne_zero v).mpr hx)


private def adel (x : ℚ) : ℝ := log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖

lemma cofinite_rat_log (x : ℚ) : ∀ᶠ p in cofinite, log ‖(x : Cp p)‖ = 0 := by
  filter_upwards [(cofinite_finPlace _).mp ((cofinite_place _).mp (cofinite_log x))]
    with p hp
  simpa [Algebra.algebraMap_eq_smul_one] using hp (Rat.castHom _)

private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x*y) = adel x + adel y := by
  have h p : log ‖((x*y:ℚ):Cp p)‖ = log ‖(x:Cp p)‖ + log ‖(y:Cp p)‖ := by
    rw [Rat.cast_mul, norm_mul, log_mul] <;> simp [hx,hy]
  simp only [adel, h, finsum_add_distrib (cofinite_rat_log x) (cofinite_rat_log y)]
  rw [Rat.cast_mul, abs_mul, log_mul] <;> try simp [hx,hy]
  ring

private lemma adel_nat (n : ℕ) : adel n = 0 := by
  induction n using Nat.recOnMul with
  | zero | one => simp [adel]
  | prime q hq =>
    simp only [adel, Rat.cast_natCast]
    rw [finsum_eq_single _ ⟨q,hq⟩]
    · rw [cp_norm_p (p:=⟨q,hq⟩)]
      simp
    · intro p hp
      rw [cp_norm_nat_unit.mpr, log_one]
      exact fun h => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop hq).mp h))
  | mul a b ha hb =>
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp_all [adel_mul]

private lemma adel_int (n : ℤ) : adel n = 0 := by
  cases n with
  | ofNat k => simpa using adel_nat k
  | negSucc k =>
    have h (x : ℚ) : adel (-x) = adel x := by simp [adel]
    change adel (↑(- (k+1 : ℕ) : ℤ)) = 0
    rw [Int.cast_neg, h, Int.cast_natCast, adel_nat]

lemma rat_product_formula (x : ℚ) : log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := adel_mul (by exact_mod_cast x.den_ne_zero) hx (x := x.den)
  rw [x.den_mul_eq_num, adel_nat, adel_int, zero_add] at h
  exact h.symm

lemma psum_split {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ᶠ p, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [cofinite_place, cofinite_finPlace, eventually_cofinite] at hf
  have h p (hp : p ∉ hf.toFinset) : ∀ v, f (.fin ⟨p,v⟩) = 0 := by simpa using hp
  rw [psum_finite hf.toFinset h, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  intro p hp
  exact by_contradiction fun hn => hp (Finset.sum_eq_zero fun v _ => h p hn v)

lemma psum_log (x : K) : psum (fun v => log (v.abs x)) = 0 := by
  rw [psum_split (cofinite_log x)]
  -- Retain the two absolute-value rewrites so the kernel need not reduce p-adic norms.
  simp -implicitDefEqProofs only [Place.arch_abs, Place.fin_abs, sum_log_norm_embeddings]
  rw [Complex.norm_ratCast, rat_product_formula, zero_div]

lemma finsum_log (x : K) : ∑ᶠ v : Place K, log (v.abs x) = 0 := by
  simpa [psum, Module.finrank_pos.ne'] using psum_log x

end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_Place_PadicAbsoluteValue -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

/-- The absolute value on `Cp p`. Sharing this term between tariffs lets
the kernel compare them without unfolding the norm on the completion. -/
def cpAbsoluteValue (p : Nat.Primes) : AbsoluteValue (Cp p) ℝ :=
  NormedField.toAbsoluteValue _

theorem cpAbsoluteValue_nat_le_one (p : Nat.Primes) (n : ℕ) :
    cpAbsoluteValue p (n : Cp p) ≤ 1 := by
  have norm_eq {F : Type} [NormedField F] (x : F) :
      NormedField.toAbsoluteValue F x = ‖x‖ := rfl
  rw [cpAbsoluteValue, norm_eq, cp_norm_nat]
  simpa using Padic.norm_int_le_one (p := p.val) n

end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Adic -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A

lemma q_gt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
lemma q_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := one_pos.trans (q_gt p)
lemma log_pos (p : Nat.Primes) : 0 < log (p.val : ℝ) := Real.log_pos (q_gt p)

lemma regular : IsRegular ((p.val : W p A)) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  apply W.ext
  intro i
  exact (p_unit_alg p A).mul_right_inj.mp (by simpa using congrArg (ghost i) h)

omit [WBase A] in
lemma norm_p_mul (x : A) :
    ‖(p.val : A) * x‖ = ((p.val : ℝ))⁻¹ * ‖x‖ := by
  rw [← map_natCast (algebraMap (Cp p) A), ← Algebra.smul_def, norm_smul, cp_norm_p]

lemma norm_ghost_le_of_dvd {x : W p A} {n : ℕ} (h : ((p.val : W p A)) ^ n ∣ x) (i : ℤ) :
    ‖ghost i x‖ ≤ ((p.val : ℝ))⁻¹ ^ n := by
  obtain ⟨y,rfl⟩ := h
  rw [map_mul, map_pow, map_natCast, ← map_natCast (algebraMap (Cp p) A), ← map_pow,
    ← Algebra.smul_def, norm_smul, norm_pow, cp_norm_p]
  exact mul_le_of_le_one_right (by positivity) (norm_ghost_le _ _)

lemma inv_pow_tendsto (p : Nat.Primes) :
    Tendsto (fun n : ℕ => (p.val : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (q_gt p))

lemma separated (x : W p A) (h : ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ x) : x = 0 := by
  apply W.ext
  intro i
  rw [map_zero, ← norm_le_zero_iff]
  exact ge_of_tendsto' (inv_pow_tendsto p) fun n => norm_ghost_le_of_dvd (h n) i

omit [WBase A] in
private lemma continuous_delta : Continuous (delta p (A := A)) := by
  unfold delta
  refine continuous_pi fun i => ?_
  show Continuous fun x : ℤ → A => (p.val : Cp p)⁻¹ • (x i - x (i + -1)^ p.val)
  fun_prop


private lemma ghost_limit (f : ℕ → W p A)
    (hf : ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ f (n+1) - f n) :
    ∃ x : W p A, ∀ i, Tendsto (fun n => ghost i (f n)) atTop (𝓝 (ghost i x)) := by
  have h (i : ℤ) : CauchySeq fun n => ghost i (f n) := by
    apply cauchySeq_of_le_geometric ((p.val : ℝ))⁻¹ 1 (inv_lt_one_of_one_lt₀ (q_gt p))
    intro n
    rw [dist_comm, dist_eq_norm_sub, ← map_sub, one_mul]
    exact norm_ghost_le_of_dvd (hf n) _
  choose x hx using fun i => cauchySeq_tendsto_of_complete (h i)
  have ht : Tendsto (fun n => seq (f n)) atTop (𝓝 x) := by
    simpa only [tendsto_pi_nhds, ← ghost_eq] using hx
  have hv (n : ℕ) : Valid p n x := by
    intro i hi j
    have hd := ((continuous_apply j).comp (continuous_delta (p:=p) (A:=A) |>.iterate i)).norm
    exact le_of_tendsto' ((hd.tendsto x).comp ht) fun m => valid (f m) n i hi j
  exact ⟨mk x hv, by simpa using hx⟩

lemma complete (f : ℕ → W p A)
    (hf : ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ f (n+1) - f n) :
    ∃ x, ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ x - f n := by
  obtain ⟨x,hx⟩ := ghost_limit f hf
  refine ⟨x,fun n => ?_⟩
  have hd (m : ℕ) : ((p.val : W p A)) ^ n ∣ f (n+m) - f n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← sub_add_sub_cancel _ (f (n+m))]
      exact dvd_add ((pow_dvd_pow ((p.val : W p A)) (Nat.le_add_right n m)).trans (hf _)) ih
  choose g hg using hd
  obtain ⟨y,hy⟩ := ghost_limit g (by
    intro m
    obtain ⟨a,ha⟩ := hf (n+m)
    refine ⟨a, (regular.pow n).left ?_⟩
    beta_reduce
    rw [mul_sub, ← hg, ← hg, sub_sub_sub_cancel_right,
      ← mul_assoc, ← pow_add]
    exact ha)
  refine ⟨y, ?_⟩
  apply W.ext
  intro i
  rw [map_sub, map_mul]
  have ht : Tendsto (fun m => n+m) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id
  apply tendsto_nhds_unique (((hx i).comp ht).sub_const _)
  apply ((hy i).const_mul (ghost i (((p.val : W p A)) ^ n))).congr'
  filter_upwards with m
  rw [← map_mul, ← hg, map_sub]
  rfl

/-- Lift solution modulo p along a map that contracts on fibers. -/
lemma fixed (F : W p A → W p A)
    (hF : ∀ (x y) (n : ℕ), ((p.val : W p A)) ^ (n+1) ∣ x-y → ((p.val : W p A)) ^ (n+1+1) ∣ F x - F y)
    (x : W p A) (hx : ((p.val : W p A)) ∣ F x - x) :
    ∃ y, F y = y ∧ ((p.val : W p A)) ∣ y - x := by
  have h (n : ℕ) : ((p.val : W p A)) ^ (n+1) ∣ F (F^[n] x) - F^[n] x := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hF _ _ _ ih
  obtain ⟨y,hy⟩ := complete (fun n => F^[n] x) (by
    intro n
    rw [Function.iterate_succ_apply']
    exact (pow_dvd_pow _ n.le_succ).trans (h n))

  refine ⟨y, sub_eq_zero.mp (separated _ ?_), ?_⟩
  · intro n
    refine (pow_dvd_pow _ (Nat.le_add_right n 2)).trans ?_
    have e := hF _ _ _ (hy (n+1))
    have e' := hy (n+1+1)
    rw [Function.iterate_succ_apply'] at e'
    simpa using dvd_sub e e'
  · rw [← sub_add_sub_cancel _ (F x)]
    exact dvd_add (by simpa using hy 1) hx

lemma unit_one_add {x : W p A} (h : ((p.val : W p A)) ∣ x) : IsUnit (1 + x) := by
  obtain ⟨y,e,_⟩ := fixed (fun y => 1 - x*y) (by
    intro a b n hn
    rw [sub_sub_sub_cancel_left, ← mul_sub, ← neg_sub a, pow_succ']
    exact mul_dvd_mul h (dvd_neg.mpr hn))
    1 (by simpa using h)
  exact isUnit_iff_exists_inv.mpr ⟨y, by rw [add_mul, one_mul]; linear_combination -e⟩

@[simp] lemma D_zero : D (0 : W p A) = 0 := by
  apply seq_inj
  rw [seq_D, map_zero, delta_zero]

lemma D_add (x y : W p A) :
    D (x + y) = D x + D y -
      phi (-1) (∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : W p A)) := by
  apply seq_inj
  simp [seq_D, delta_add, seq_phi]

lemma D_mul (x y : W p A) :
    D (x * y) = D x * y + phi (-1) x ^ p.val * D y := by
  apply seq_inj
  simp [seq_D, delta_mul, seq_phi]

@[simp] lemma D_phi (x : W p A) (i : ℤ) :
    D (phi i x) = phi i (D x) := by
  apply seq_inj
  simp only [seq_D, seq_phi, delta_shift]

@[simp] lemma phi_zero (x : W p A) : phi 0 x = x := by apply W.ext; intro i; simp

lemma phi_phi (x : W p A) (i j : ℤ) : phi i (phi j x) = phi (i+j) x := by
  apply W.ext; intro k; simp [add_assoc]

lemma D_p_mul (x : W p A) :
    D (((p.val : W p A)) * x) = x - ((p.val : W p A)) ^ (p.val-1) * phi (-1) x ^ p.val := by
  apply regular.left
  beta_reduce
  rw [D_spec, map_mul, map_natCast, mul_pow, mul_sub, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel p.prop.pos]

lemma IsTeich.iff {x : W p A} :
    IsTeich x ↔ phi (-1) x ^ p.val = x := by
  rw [IsTeich, ← regular.left.eq_iff, mul_zero, D_spec, sub_eq_zero]
  exact eq_comm

lemma IsTeich.ghost {x : W p A} (h : IsTeich x) (i : ℤ) :
    W.ghost (i+1) x = W.ghost i x ^ p.val := by
  simpa using congrArg (W.ghost (i+1)) (iff.mp h).symm

lemma IsTeich.D_mul {x : W p A} (h : IsTeich x) (y : W p A) :
    D (x*y) = x * D y := by
  rw [W.D_mul, iff.mp h, h, zero_mul, zero_add]

lemma IsTeich.phi {x : W p A} (h : IsTeich x) (i : ℤ) : IsTeich (phi i x) := by
  rw [IsTeich, D_phi, h, map_zero]

lemma IsTeich.zero : IsTeich (0 : W p A) := D_zero
lemma IsTeich.one : IsTeich (1 : W p A) := by simp [iff]

lemma IsTeich.mul {x y : W p A} (hx : IsTeich x) (hy : IsTeich y) : IsTeich (x*y) := by
  rw [IsTeich, hx.D_mul, hy, mul_zero]

lemma IsTeich.power {x : W p A} (h : IsTeich x) (n : ℕ) : IsTeich (x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma phi_scalar (x : Ainf p) (i : ℤ) :
    phi i (scalar A x) = scalar A (phi i x) := by apply W.ext; intro i; simp

lemma IsTeich.scalar {x : Ainf p} (h : IsTeich x) : IsTeich (scalar A x) := by
  rw [iff, phi_scalar, ← map_pow, iff.mp h]

private lemma contract (x y : W p A) (n : ℕ) (h : ((p.val : W p A)) ^ (n+1) ∣ x-y) :
    ((p.val : W p A)) ^ (n+1+1) ∣ phi (-1) x ^ p.val - phi (-1) y ^ p.val := by
  rw [← map_pow, ← map_pow, ← map_sub, ← map_natCast (phi (-1) (p:=p) (A:=A)),
    ← map_pow]
  apply map_dvd
  nth_rw 1 [← sub_add_cancel x y]
  apply p.prop.dvd_add_pow_sub_pow_of_dvd
  · exact (pow_dvd_pow _ (show n+1+1 ≤ (n+1)*p.val by
      nlinarith [p.prop.two_le])).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h _)
  · rw [pow_succ']; exact mul_dvd_mul_left _ h

private lemma exists_head (x : W p A) : ∃ y, IsTeich y ∧ ((p.val : W p A)) ∣ x - y := by
  obtain ⟨y,e,h⟩ := fixed _ contract x
    (dvd_sub_comm.mpr (by rw [← D_spec]; simp))
  exact ⟨y, IsTeich.iff.mpr e, dvd_sub_comm.mpr h⟩

def head (x : W p A) := (exists_head x).choose

lemma head_teich (x : W p A) : IsTeich (head x) := (exists_head x).choose_spec.1

lemma head_dvd (x : W p A) : ((p.val : W p A)) ∣ x - head x := (exists_head x).choose_spec.2

lemma IsTeich.eq {x y : W p A} (hx : IsTeich x) (hy : IsTeich y)
    (h : ((p.val : W p A)) ∣ x-y) : x = y := by
  apply sub_eq_zero.mp (separated _ ?_)
  rintro (_|n)
  · simp
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [iff.mp hx, iff.mp hy] using contract _ _ _ ih

lemma head_eq {x y : W p A} (hy : IsTeich y) (h : ((p.val : W p A)) ∣ x-y) : head x = y :=
  (head_teich x).eq hy ((sub_add_sub_cancel _ x _) ▸
    dvd_add (dvd_sub_comm.mpr (head_dvd _)) h)

lemma IsTeich.head {x : W p A} (h : IsTeich x) : W.head x = x := head_eq h (by simp)

@[simp] lemma head_zero : head (0 : W p A) = 0 := IsTeich.zero.head
@[simp] lemma head_one : head (1 : W p A) = 1 := IsTeich.one.head

@[simp] lemma head_mul (x y : W p A) : head (x*y) = head x * head y := by
  apply head_eq ((head_teich x).mul (head_teich y))
  rw [← sub_add_sub_cancel _ (x * head y), ← mul_sub, ← sub_mul]
  exact dvd_add (dvd_mul_of_dvd_right (head_dvd _) _) (dvd_mul_of_dvd_left (head_dvd _) _)

lemma head_eq_zero {x : W p A} : head x = 0 ↔ ((p.val : W p A)) ∣ x := by
  constructor
  · intro h
    simpa [h] using head_dvd x
  · exact fun h => head_eq .zero (by simpa)

@[simp] lemma head_phi (i) (x : W p A) : head (phi i x) = phi i (head x) :=
  head_eq ((head_teich x).phi i) (by simpa using map_dvd (phi i) (head_dvd x))

lemma ghost_head_le (x : W p A) (i) :
    ‖ghost i x - ghost i (head x)‖ ≤ ((p.val : ℝ))⁻¹ := by
  rw [← map_sub]
  simpa using norm_ghost_le_of_dvd (n:=1) (x:=x-head x) (by simpa using head_dvd x) i

lemma IsTeich.eq_zero_of_ghost {x : W p A} (h : IsTeich x) (i : ℤ) (hi : W.ghost i x = 0) :
    x = 0 := by
  apply W.ext
  intro j
  rw [map_zero]
  induction j using (Int.inductionOn' (b:=i)) with
  | zero => exact hi
  | succ j _ e => rw [h.ghost, e, zero_pow p.prop.ne_zero]
  | pred j _ e =>
    have h' := congrArg norm (h.ghost (j-1))
    rw [sub_add_cancel, e, norm_zero, WBase.norm_pow _ _ p.prop.ne_zero] at h'
    simpa [p.prop.ne_zero] using h'.symm

lemma teich_div {t : Ainf p} {x : W p A} (ht : IsTeich t) (hx : IsTeich x)
    (h : ‖ghost 0 x‖ ≤ ‖ghost 0 t‖) :
    ∃ y, IsTeich y ∧ x = scalar A t * y := by
  by_cases ht0 : t = 0
  · exact ⟨0,.zero, by rw [mul_zero]; exact hx.eq_zero_of_ghost 0 (by simpa [ht0] using h)⟩

  have hne i : ghost i t ≠ 0 := fun h => ht0 (ht.eq_zero_of_ghost i h)
  obtain ⟨y,hy,e⟩ := Teich_exists_of_seq (p:=p)
    (fun i => (ghost i t)⁻¹ • ghost i x)
    (by intro i; rw [ht.ghost, hx.ghost, ← inv_pow, smul_pow])
    (by rw [norm_smul, norm_inv]; exact (inv_mul_le_one₀ (norm_pos_iff.mpr (hne _))).mpr h)
  refine ⟨y,hy,?_⟩
  apply W.ext
  intro i
  rw [map_mul, ghost_scalar, ← Algebra.smul_def, ghost_eq i y, e]
  exact (smul_inv_smul₀ (hne i) _).symm

end OAI.NumberTheory.RankCircuits.W
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Depth -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A

/-- Tilt valuation at least h in the first digit. -/
def High (h : ℝ) (x : W p A) : Prop := ‖ghost 0 (head x)‖ ≤ exp (-h)

lemma qpow_pos (p : Nat.Primes) (j : ℤ) : 0 < (p.val : ℝ)^j := zpow_pos (q_pos p) _

lemma exists_bound (p : Nat.Primes) (h : ℝ) :
    ∃ j : ℤ, (p.val : ℝ)^j * h ≤ log p.val := by
  have ht := (inv_pow_tendsto p).mul_const h
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (log_pos p))).exists
  use -(n:ℤ)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn.le

variable {x y : W p A} {k : ℕ} {h g : ℝ}


private lemma slope_step (p : Nat.Primes) (h : ℝ) (j : ℤ) :
    exp (-((p.val : ℝ)^(j+1)*h)) = exp (-((p.val : ℝ)^j*h)) ^ p.val := by
  rw [← exp_nat_mul, zpow_add_one₀ (q_pos p).ne']
  congr 1
  ring

lemma IsTeich.ghost_norm (hx : IsTeich x)
    (hh : ‖W.ghost 0 x‖ = exp (-h)) (j : ℤ) :
    ‖W.ghost j x‖ = exp (-(((p.val : ℝ))^j*h)) := by
  induction j using Int.induction_on with
  | zero => simpa
  | succ i ih => rw [hx.ghost, WBase.norm_pow _ _ p.prop.ne_zero, ih, slope_step]
  | pred i ih =>
    apply pow_left_inj₀ (norm_nonneg _) (exp_pos _).le p.prop.ne_zero |>.mp
    rw [← slope_step, ← WBase.norm_pow _ _ p.prop.ne_zero, ← hx.ghost, sub_add_cancel]
    exact ih

lemma high_shift (j : ℤ) :
    High h x ↔ ‖ghost j (head x)‖ ≤ exp (-(((p.val : ℝ))^j*h)) := by
  have step (i : ℤ) :
      (‖ghost (i+1) (head x)‖ ≤ exp (-(((p.val : ℝ))^(i+1)*h))) ↔
      ‖ghost i (head x)‖ ≤ exp (-(((p.val : ℝ))^i*h)) := by
    rw [(head_teich x).ghost, WBase.norm_pow _ _ p.prop.ne_zero, slope_step]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (exp_pos _).le p.prop.ne_zero
  induction j using Int.induction_on with
  | zero => simp [High]
  | succ i ih => rwa [step]
  | pred i ih => rwa [← step, sub_add_cancel]


lemma high_ghost {j : ℤ} (hj : ((p.val : ℝ))^j*h ≤ log ((p.val : ℝ))) :
    High h x ↔ ‖ghost j x‖ ≤ exp (-(((p.val : ℝ))^j*h)) := by
  rw [high_shift j]
  have h' : ((p.val : ℝ))⁻¹ ≤ exp (-(((p.val : ℝ))^j*h)) := by
    simpa [exp_neg, exp_log (q_pos p)] using (exp_le_exp.mpr (neg_le_neg hj))
  have d := (ghost_head_le x j).trans h'
  constructor
  · intro hh
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le d hh)
  · intro hh
    rw [norm_sub_rev] at d
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le d hh)

lemma High.add (hx : High h x) (hy : High h y) : High h (x+y) := by
  obtain ⟨j,hj⟩ := exists_bound p h
  rw [high_ghost hj] at *
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma High.mul (hx : High h x) (hy : High g y) : High (h+g) (x*y) := by
  rw [High, head_mul, map_mul, neg_add, exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (exp_pos _).le)

lemma High.mono (hx : High h x) (hle : g ≤ h) : High g x :=
  hx.trans (exp_le_exp.mpr (neg_le_neg hle))

lemma deep_iff :
    Deep k h x ↔ ∀ i < k, High h (D^[i] x) := by
  constructor
  · intro hx i hi
    obtain ⟨j,hj⟩ := exists_bound p h
    exact (high_ghost hj).mpr (hx i hi j hj)
  · exact fun hx i hi _ hj => (high_ghost hj).mp (hx i hi)


lemma deep_succ :
    Deep (k+1) h x ↔ High h x ∧ Deep k h (D x) := by
  simp only [deep_iff]
  constructor
  · exact fun hx => ⟨hx 0 (Nat.zero_lt_succ _), fun i hi => hx (i+1) (by omega)⟩
  · rintro ⟨a,b⟩ (_|i) hi
    · exact a
    · exact b i (by omega)

lemma deep_ghost {j : ℤ} (hj : ((p.val : ℝ))^j*h ≤ log ((p.val : ℝ))) :
    Deep k h x ↔ ∀ i < k, ‖ghost j (D^[i] x)‖ ≤ exp (-(((p.val : ℝ))^j*h)) := by
  simp only [deep_iff, high_ghost hj]

@[simp] lemma deep_empty : Deep 0 h x := by simp [deep_iff]

lemma Deep.shorten (hx : Deep k h x) {m} (hm : m ≤ k) : Deep m h x :=
  fun i hi => hx i (lt_of_lt_of_le hi hm)

lemma Deep.prev (hx : Deep (k+1) h x) : Deep k h x := hx.shorten k.le_succ

lemma Deep.mono (hx : Deep k h x) (hle : g ≤ h) : Deep k g x :=
  deep_iff.mpr fun i hi => (deep_iff.mp hx i hi).mono hle

lemma deep_nonpos (hle : h ≤ 0) : Deep k h x :=
  deep_iff.mpr fun _ _ => (norm_ghost_le ..).trans
    (one_le_exp_iff.mpr (neg_nonneg.mpr hle))

lemma deep_closed : IsClosed {g | Deep k g x} := by
  simp only [deep_iff, High, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)


lemma deep_of_lt (hx : ∀ g < h, Deep k g x) : Deep k h x :=
  deep_closed.mem_of_tendsto (f := id) (b := 𝓝[<] h) nhdsWithin_le_nhds
    (mem_of_superset self_mem_nhdsWithin fun _ => hx _)

lemma deep_phi (j : ℤ) :
    Deep k (((p.val : ℝ))^j*h) (phi j x) ↔ Deep k h x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [deep_succ, deep_succ, D_phi, ih, High, head_phi, ghost_phi, zero_add,
      ← high_shift]

@[simp] lemma deep_zero : Deep k h (0 : W p A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [deep_succ, D_zero]
    exact ⟨by simp [High, (exp_pos _).le], ih⟩

/-- Basic closure of a family of tilted-depth predicates. -/
structure Filtered (F : ℝ → W p A → Prop) : Prop where
  zero (h : ℝ) : F h 0
  int (n : ℤ) : F 0 n
  add {h : ℝ} {x y : W p A} : F h x → F h y → F h (x+y)
  mul {h g : ℝ} {x y : W p A} : F h x → F g y → F (h+g) (x*y)
  phi {h : ℝ} {x : W p A} (j : ℤ) : F h x → F (((p.val : ℝ))^j*h) (phi j x)

namespace Filtered
variable {F : ℝ → W p A → Prop} (f : Filtered F)
include f
lemma neg (hx : F h x) : F h (-x) := by simpa using f.mul (f.int (-1)) hx
lemma sub (hx : F h x) (hy : F h y) : F h (x-y) :=
  sub_eq_add_neg x y ▸ f.add hx (f.neg hy)


lemma sum {ι : Type*} {s : Finset ι} {z : ι → W p A} (hz : ∀ i ∈ s, F h (z i)) :
    F h (∑ i ∈ s, z i) :=
  Finset.sum_induction z _ (fun _ _ => f.add) (f.zero _) hz

lemma pow (hx : F h x) (n : ℕ) : F (n*h) (x^n) := by
  induction n with
  | zero => simpa using f.int 1
  | succ n ih => simpa [pow_succ,add_mul] using f.mul ih hx

lemma down {z} (hz : F (((p.val : ℝ))*h) z) : F h (W.phi (-1) z) := by
  simpa [inv_mul_cancel_left₀ (q_pos p).ne'] using f.phi (-1) hz

lemma error_add (hx : F h x) (hy : F h y) :
    F h (D x + D y - D (x+y)) := by
  rw [D_add, sub_sub_cancel]
  apply f.down
  apply f.sum
  intro i hi
  have hz (n : ℕ) : F 0 n := by simpa using f.int n
  have hm := f.mul (f.pow hx i) (f.pow hy (p.val-i))
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le] at hm
  exact add_zero (((p.val : ℝ))*h) ▸ f.mul hm (hz _)

end Filtered


lemma deep_filtered (k : ℕ) : Filtered (Deep k (p:=p) (A:=A)) := by
  induction k with
  | zero => constructor <;> intros <;> exact deep_empty
  | succ k f =>
    refine ⟨fun _ => deep_zero, fun _ => deep_nonpos le_rfl, ?_, ?_, fun _ => (deep_phi _).mpr⟩
    · intro h x y hx hy
      obtain ⟨hx₀,hx'⟩ := deep_succ.mp hx
      obtain ⟨hy₀,hy'⟩ := deep_succ.mp hy
      refine deep_succ.mpr ⟨hx₀.add hy₀, ?_⟩
      simpa using f.sub (f.add hx' hy') (f.error_add hx.prev hy.prev)
    · intro h g x y hx hy
      obtain ⟨hx₀,hx'⟩ := deep_succ.mp hx
      obtain ⟨hy₀,hy'⟩ := deep_succ.mp hy
      refine deep_succ.mpr ⟨hx₀.mul hy₀, ?_⟩
      rw [D_mul, ← map_pow]
      exact f.add (f.mul hx' hy.prev) (f.mul (f.down (f.pow hx.prev p.val)) hy')

lemma Deep.add (hx : Deep k h x) (hy : Deep k h y) : Deep k h (x+y) :=
  (deep_filtered k).add hx hy
lemma Deep.neg (hx : Deep k h x) : Deep k h (-x) := (deep_filtered k).neg hx
lemma Deep.sub (hx : Deep k h x) (hy : Deep k h y) : Deep k h (x-y) :=
  (deep_filtered k).sub hx hy
lemma Deep.mul (hx : Deep k h x) (hy : Deep k g y) : Deep k (h+g) (x*y) :=
  (deep_filtered k).mul hx hy


lemma Deep.mul_right (hx : Deep k h x) (y) : Deep k h (x*y) := by
  simpa using hx.mul (deep_nonpos (x:=y) le_rfl)

lemma Deep.mul_left (hx : Deep k h x) (y) : Deep k h (y*x) :=
  mul_comm x y ▸ hx.mul_right y

lemma Deep.of_dvd (hx : Deep k h x) (hxy : x ∣ y) : Deep k h y := by
  obtain ⟨z,rfl⟩ := hxy
  exact hx.mul_right z

lemma deep_p_mul : Deep (k+1) h (((p.val : W p A))*x) ↔ Deep k h x := by
  have step {n} (hx : Deep n h x) : Deep n h (phi (-1) x ^ p.val) := by
    rw [← map_pow]
    exact (deep_filtered n).down ((deep_filtered n).pow hx _)
  have aux {x : W p A} {n} (hx : Deep n h x) : Deep (n+1) h (((p.val : W p A))*x) := by
    refine deep_succ.mpr ⟨?_, ?_⟩
    · rw [High, head_eq_zero.mpr (dvd_mul_right ..), map_zero, norm_zero]; positivity
    rw [D_p_mul, ← map_pow]
    exact hx.sub (((deep_filtered n).down ((deep_filtered n).pow hx _)).mul_left _)
  refine ⟨?_,aux⟩
  induction k with
  | zero => simp
  | succ k ih =>
    intro hx
    have hy := deep_succ.mp hx |>.2
    rw [D_p_mul] at hy
    obtain ⟨r,hr⟩ : ((p.val : W p A)) ∣ ((p.val : W p A)) ^ (p.val-1) :=
      dvd_pow_self _ (by have := p.prop.two_le; omega)
    rw [hr, mul_assoc] at hy
    simpa using hy.add (aux ((step (ih hx.prev)).mul_left r))


lemma deep_of_p_pow_dvd (hx : ((p.val : W p A))^k ∣ x) : Deep k h x := by
  refine Deep.of_dvd ?_ hx
  clear hx
  induction k with
  | zero => simp
  | succ k ih => rwa [pow_succ', deep_p_mul]

variable {t : Ainf p}

lemma deep_scalar_mul (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-g)) :
    Deep k h (scalar A t * x) ↔ Deep k (h-g) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [deep_succ, deep_succ, ht.scalar.D_mul, ih]
    apply and_congr _ .rfl
    rw [High, High, head_mul, ht.scalar.head, map_mul, ghost_scalar, ← Algebra.smul_def,
      norm_smul, hh, neg_sub, ← neg_sub_neg h g, exp_sub,
      le_div_iff₀' (exp_pos _)]

lemma deep_teich (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) :
    Deep k h (scalar A t) := by
  rw [← mul_one (scalar A t), deep_scalar_mul ht hh]
  exact deep_nonpos (by simp)

lemma deep_factor (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) (hx : Deep k h x) :
    ∃ z w, x = scalar A t * z + ((p.val : W p A)) ^ k * w := by
  induction k generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ k ih =>
    obtain ⟨u,_,hu⟩ := teich_div ht (head_teich x) (hh.symm ▸ (deep_succ.mp hx).1)
    obtain ⟨y,hy⟩ := head_dvd x
    rw [hu] at hy

    have dy : Deep k h y := by
      rw [← deep_p_mul, ← hy]
      exact hx.sub ((deep_teich ht hh).mul_right u)
    obtain ⟨z,w,e⟩ := ih dy
    refine ⟨u + ((p.val : W p A))*z, w, ?_⟩
    rw [pow_succ']
    rw [e] at hy
    linear_combination hy

lemma deep_ideal (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) :
    Deep k h x ↔ x ∈ Ideal.span {scalar A t, ((p.val : W p A)) ^ k} := by
  rw [Ideal.mem_span_pair]
  constructor
  · intro h
    obtain ⟨z,w,e⟩ := deep_factor ht hh h
    exact ⟨z,w,by rw [e]; ring⟩
  · rintro ⟨z,w,rfl⟩
    exact ((deep_teich ht hh).mul_left z).add (deep_of_p_pow_dvd (by simp))


lemma exists_teich_between (p : Nat.Primes) {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∃ c, a < c ∧ c < b ∧ ∃ t : Ainf p, IsTeich t ∧ ‖ghost 0 t‖ = exp (-c) := by
  let q' := (p.val : ℝ)
  have ht := (inv_pow_tendsto p).mul_const (log q')
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
  let j := -(n:ℤ)
  let d := q'^j * log q'
  have hd : 0 < d := mul_pos (qpow_pos p j) (log_pos p)
  have hl : d < b - a := by simpa [d, j, q'] using hn
  let m := ⌊a/d⌋₊ + 1
  have h1 : a < m*d := (div_lt_iff₀ hd).mp (by simpa [m] using Nat.lt_floor_add_one (a/d))
  have h2 : (m-1:ℝ)*d ≤ a := (le_div_iff₀ hd).mp (by
    simpa [m] using Nat.floor_le (div_nonneg ha hd.le))
  obtain ⟨ht,h⟩ := pflat_spec p
  refine ⟨m*d,h1,by linarith, phi j (pflat p)^m, (ht.phi j).power _, ?_⟩
  rw [map_pow, ghost_phi, zero_add, norm_pow,
    show -(m*d) = (m:ℝ) * -d by ring, exp_nat_mul]
  exact congrArg (· ^ m) (ht.ghost_norm (h := log q') (by
    rw [h, cp_norm_p, exp_neg, exp_log (q_pos p)]) j)


lemma Deep.apply {B : Type*} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
    (hx : Deep k h x) (f : W p A →+ W p B)
    (hf : ∀ t z, f (scalar A t * z) = scalar B t * f z) :
    Deep k h (f x) := by
  apply deep_of_lt
  intro g hg
  rcases le_total g 0 with hg0|hg0
  · exact deep_nonpos hg0
  obtain ⟨c,hc,hc',t,ht,he⟩ := exists_teich_between p hg0 hg
  obtain ⟨z,w,rfl⟩ := deep_factor ht he (hx.mono hc'.le)
  rw [map_add, hf, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul,
    nsmul_eq_mul, Nat.cast_pow]
  exact (((deep_teich ht he).mul_right _).add (deep_of_p_pow_dvd (dvd_mul_right ..))).mono hc.le

end OAI.NumberTheory.RankCircuits.W
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Xi -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A


lemma head_congr {x y : W p A} (h : ((p.val : W p A)) ∣ x-y) : head x = head y :=
  head_eq (head_teich y) ((sub_add_sub_cancel x y (head y)) ▸ dvd_add h (head_dvd y))

lemma head_scalar (t : Ainf p) : head (scalar A t) = scalar A (head t) :=
  head_eq (head_teich t).scalar (by simpa using map_dvd (scalar A) (head_dvd t))

lemma ghost_head_unit (t : Ainf p) (i) :
    ‖ghost i t‖ = 1 ↔ ‖ghost i (head t)‖ = 1 := by
  have d := lt_of_le_of_lt (ghost_head_le t i) (inv_lt_one_of_one_lt₀ (q_gt p))
  constructor
  · intro h
    by_contra! h'
    have := IsUltrametricDist.norm_add_le_max (ghost i t - ghost i (head t)) (ghost i (head t))
    rw [sub_add_cancel, h] at this
    exact lt_irrefl _ (this.trans_lt (max_lt d ((norm_ghost_le ..).lt_of_ne h')))
  · intro h
    by_contra! h'
    rw [norm_sub_rev] at d
    have := IsUltrametricDist.norm_add_le_max (ghost i (head t) - ghost i t) (ghost i t)
    rw [sub_add_cancel, h] at this
    exact lt_irrefl _ (this.trans_lt (max_lt d ((norm_ghost_le ..).lt_of_ne h')))


private lemma unit_ghost_zero (t : Ainf p) (h : ‖ghost 0 t‖ = 1) : IsUnit t := by
  rw [ghost_head_unit] at h
  obtain ⟨y,_,e⟩ := teich_div (head_teich t) (x := (1 : Ainf p)) .one (by simp [h])
  rw [scalar_self] at e
  have u : IsUnit (t*y) := by
    have h' : t*y = 1 + (t-head t)*y := by rw [e]; ring
    rw [h']
    exact unit_one_add (dvd_mul_of_dvd_left (head_dvd _) _)
  exact isUnit_of_mul_isUnit_left u

lemma unit_ghost (t : Ainf p) (i) : IsUnit t ↔ ‖ghost i t‖ = 1 := by
  constructor
  · intro h
    obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp h
    refine le_antisymm (norm_ghost_le _ _) ?_
    calc
      _ = ‖ghost i t‖ * ‖ghost i y‖ := by rw [← norm_mul, ← map_mul,e,map_one,norm_one]
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (norm_ghost_le ..)
  · intro h
    simpa using (unit_ghost_zero (phi i t) (by simpa)).map (phi i).symm


lemma scalar_cancel_p (t : Ainf p) (ht : head t ≠ 0) (x : W p A)
    (n : ℕ) (h : ((p.val : W p A))^n ∣ scalar A t * x) : ((p.val : W p A))^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hx := head_eq_zero.mpr ((dvd_pow_self _ n.succ_ne_zero).trans h)
    rw [head_mul, head_scalar] at hx
    have hxg := congrArg (ghost 0) hx
    rw [map_mul, ghost_scalar, map_zero] at hxg
    have hu : IsUnit (ghost 0 (head t)) :=
      isUnit_iff_ne_zero.mpr (fun h => ht ((head_teich _).eq_zero_of_ghost 0 h))
    obtain ⟨y,rfl⟩ := head_eq_zero.mp ((head_teich x).eq_zero_of_ghost 0
      ((hu.map (algebraMap _ A)).mul_right_inj.mp (by rw [hxg,mul_zero])))
    obtain ⟨z,e⟩ := h
    rw [mul_left_comm, pow_succ', mul_assoc] at e
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨z,regular.left e⟩)

lemma scalar_regular_head (t : Ainf p) (ht : head t ≠ 0) : IsRegular (scalar A t) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  apply sub_eq_zero.mp
  beta_reduce at h
  exact separated _ fun n => scalar_cancel_p t ht _ _ (by simp [mul_sub,h])


private lemma peel (t : Ainf p) (ht : ghost 0 t = 0)
    (hne : ((p.val : ℝ))⁻¹ ≤ ‖ghost 0 (head t)‖)
    (x : W p A) (hx : ghost 0 x = 0) :
    ∃ y z, ghost 0 z = 0 ∧ x = scalar A t * y + ((p.val : W p A))*z := by
  have h : ‖ghost 0 (head x)‖ ≤ ((p.val : ℝ))⁻¹ := by simpa [hx] using ghost_head_le x 0
  obtain ⟨y,_,he⟩ := teich_div (head_teich t) (head_teich x) (h.trans hne)
  have d : ((p.val : W p A)) ∣ scalar A (head t) - scalar A t := by
    rw [← map_sub, ← map_natCast (scalar A)]
    exact map_dvd _ (dvd_sub_comm.mpr (head_dvd _))
  obtain ⟨z,hz⟩ : ((p.val : W p A)) ∣ x - scalar A t * y := by
    rw [← sub_add_sub_cancel _ (head x)]
    apply dvd_add (head_dvd _)
    rw [he, ← sub_mul]
    exact dvd_mul_of_dvd_left d _
  refine ⟨y,z,?_,sub_eq_iff_eq_add'.mp hz⟩
  apply (p_unit_alg p A).mul_right_inj.mp
  simpa [hx,ht] using congrArg (ghost 0) hz.symm


lemma generator_zero (t : Ainf p) (ht : ghost 0 t = 0)
    (hne : ((p.val : ℝ))⁻¹ ≤ ‖ghost 0 (head t)‖)
    (x : W p A) :
    scalar A t ∣ x ↔ ghost 0 x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩; simp [ht]
  intro hx
  have hn : head t ≠ 0 := by
    intro e
    simp [e] at hne
    exact p.prop.ne_zero hne
  have approx (n : ℕ) : ∃ y, ((p.val : W p A))^n ∣ x - scalar A t * y := by
    induction n generalizing x with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨y,z,hz,rfl⟩ := peel t ht hne x hx
      obtain ⟨w,a,ha⟩ := ih z hz
      exact ⟨y+((p.val : W p A))*w,a, by rw [pow_succ]; linear_combination ((p.val : W p A))*ha⟩
  choose f hf using approx
  obtain ⟨y,hy⟩ := complete f (by
    intro n
    apply scalar_cancel_p t hn
    rw [mul_sub]
    simpa using dvd_sub (hf n) ((pow_dvd_pow ((p.val : W p A)) n.le_succ).trans (hf (n+1))))
  refine ⟨y, sub_eq_zero.mp (separated _ fun n => ?_)⟩
  rw [← sub_add_sub_cancel _ (scalar A t * f n)]
  refine dvd_add (hf n) ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_sub_comm.mpr (hy n)) _


lemma generator (j : ℤ) (t : Ainf p) (ht : ghost j t = 0)
    (hne : ((p.val : ℝ))⁻¹ ≤ ‖ghost j (head t)‖)
    (x : W p A) :
    scalar A t ∣ x ↔ ghost j x = 0 := by
  have h := generator_zero (phi j t) (by simpa) (by simpa) (phi j x)
  rw [← phi_scalar, ghost_phi, zero_add] at h
  rw [← h]
  exact ⟨map_dvd _, fun h' => by simpa using map_dvd (phi j).symm h'⟩

lemma xi_ghost_zero (p : Nat.Primes) : ghost 0 (xi p) = 0 := by
  simp [xi, (pflat_spec p).2]

lemma head_neg_xi (p : Nat.Primes) : head (-xi p) = pflat p :=
  head_eq (pflat_spec p).1 (by simp [xi])

lemma xi_regular : IsRegular (scalar A (xi p)) := by
  apply scalar_regular_head
  intro h
  have : pflat p = 0 := by rwa [← head_neg_xi, head_eq_zero, dvd_neg, ← head_eq_zero]
  have h' := (pflat_spec p).2
  rw [this, map_zero] at h'
  exact (p_unit p).ne_zero h'.symm

lemma xi_dvd (x : W p A) : scalar A (xi p) ∣ x ↔ ghost 0 x = 0 := by
  rw [← neg_dvd, ← map_neg]
  exact generator_zero _ (by simp [xi_ghost_zero])
    (by rw [head_neg_xi, (pflat_spec p).2, cp_norm_p]) x


lemma xi_ghost_ne {j : ℤ} (hj : j ≠ 0) : ghost j (xi p) ≠ 0 := by
  obtain ⟨ht,h⟩ := pflat_spec p
  have hh : ‖ghost 0 (pflat p)‖ = exp (-log ((p.val : ℝ))) := by
    rw [h, cp_norm_p, exp_neg, exp_log (q_pos p)]
  intro he
  rw [xi, map_sub, map_natCast, sub_eq_zero] at he
  have hhj := ht.ghost_norm hh j
  rw [h, he, hhj, exp_eq_exp, neg_inj] at hh
  have e : ((p.val : ℝ))^j = ((p.val : ℝ))^(0:ℤ) :=
    mul_right_cancel₀ (log_pos p).ne' (by simpa)
  exact hj ((zpow_right_strictMono₀ (q_gt p)).injective e)

end OAI.NumberTheory.RankCircuits.W
end
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Compact -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical

variable {S T U K X : Type} [Field K] {v : AbsoluteValue K ℝ}
  {W : Finset S → ℝ}

variable {I : Type*}

lemma scaleBot_eq_pow {r : ℝ} (hr : r ≠ 0) (x : WithBot ℝ) :
    scaleBot r x = logBot (expBot x ^ r) := by
  induction x with
  | bot => simp [hr]
  | coe x =>
    simp [Real.rpow_def_of_pos (Real.exp_pos _), mul_comm,scaleBot_coe]

lemma tendsto_scaleBot {l : Filter I} {r : ℝ} {x : WithBot ℝ}
    {s : I → ℝ} {y : I → WithBot ℝ}
    (hr : 0 < r) (hs : Tendsto s l (𝓝 r)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => scaleBot (s i) (y i)) l (𝓝 (scaleBot r x)) := by
  rw [scaleBot_eq_pow hr.ne']
  refine Tendsto.congr' ?_ ((continuous_logBot.tendsto _).comp
    (((continuous_expBot.tendsto _).comp hy).rpow hs (.inr hr)))
  filter_upwards [hs.eventually (eventually_gt_nhds hr)] with i hi
  exact (scaleBot_eq_pow hi.ne' _).symm

lemma tendsto_soft {J : Type*} [Fintype J] {l : Filter I} {r : ℝ}
    {x : J → WithBot ℝ} {s : I → ℝ} {y : I → J → WithBot ℝ}
    (hr : 0 ≤ r) (hs : Tendsto s l (𝓝 r)) (hn : ∀ᶠ i in l, 0 ≤ s i)
    (hy : ∀ j, Tendsto (fun i => y i j) l (𝓝 (x j))) :
    Tendsto (fun i => soft (s i) (y i)) l (𝓝 (soft r x)) := by
  rcases eq_or_lt_of_le hr with rfl|hp

  · have h0 : Tendsto (fun i => soft 0 (y i)) l (𝓝 (soft 0 x)) :=
      ((continuous_soft hr).tendsto _).comp (tendsto_pi_nhds.mpr hy)
    have h1 : Tendsto (fun i => soft 0 (y i) + ↑(s i * Real.log (Fintype.card J))) l
        (𝓝 (soft 0 x)) := by
      simpa [Function.comp_def] using h0.add ((WithBot.isEmbedding_coe.continuous.tendsto _).comp
        (hs.mul_const (Real.log (Fintype.card J))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
    · filter_upwards [hn] with i hi
      rw [soft_zero]
      exact Finset.sup_le fun j _ => le_soft hi _ j
    · filter_upwards [hn] with i hi
      exact soft_le_add_log_card hi (fun j => le_soft hr _ j)
  · simp only [soft,ite_eq_right hp.ne']
    refine Tendsto.congr' ?_ (tendsto_scaleBot hp hs ((continuous_logBot.tendsto _).comp
      (tendsto_finsetSum _ fun j _ => (continuous_expBot.tendsto _).comp
        (tendsto_scaleBot (inv_pos.mpr hp) (hs.inv₀ hp.ne') (hy j)))))
    filter_upwards [hs.eventually (eventually_gt_nhds hp)] with i hi
    rw [ite_eq_right hi.ne']
    rfl


lemma width_move (p : Price W v) [Fintype T] [Nonempty T]
    (f g : T → S) {D : ℝ} (h : ∀ i, p.d (f i) (g i) ≤ D) :
    |W (Finset.univ.image f) - W (Finset.univ.image g)| ≤ Fintype.card T * D := by
  let L := Layout.shared (@id T) (Fin 2)
  let t := shared T (Fin 2) K
  have eqn (f : T → S) :
      p.real (L.map f) t = W (Finset.univ.image f) * Real.log 2 := by
    have hh := (p.pull f).val_shared (@id T) (Fin 2)
    simpa [FlexPrice.real,pull_val,L,t] using congrArg (WithBot.unbotD 0) hh
  have hh := p.move_le L t f g (fun i _ => h i)
  rw [eqn,eqn, ← sub_mul, abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
    at hh
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, Nat.card_eq_fintype_card,
      ← mul_assoc, mul_comm D] at hh
  exact le_of_mul_le_mul_right (by simpa using hh) (Real.log_pos (by norm_num : (1:ℝ)<2))


lemma width_le (p : Price W v) (a : S) {s : Finset S} (hs : s.Nonempty)
    {D : ℝ} (h : ∀ i ∈ s, p.d i a ≤ D) :
    W s ≤ s.card * D := by
  have := hs.to_subtype
  have hh := le_of_abs_le (p.width_move ((↑) : s → S) (fun _ => a) (fun i => h i i.2))
  rw [show Finset.univ.image ((↑) : s → S) = s by ext; simp] at hh
  rw [show Finset.univ.image (fun _ : s => a) = {a} by ext; simp [eq_comm]] at hh
  simpa [p.width_singleton] using hh

lemma eventually_width_le {Ws : I → Finset S → ℝ} (l : Filter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, (ps i).d a b ≤ C)
    {s : Finset S} (hs : s.Nonempty) :
    ∃ C, ∀ᶠ i in l, Ws i s ≤ C := by
  let a := hs.choose
  choose C hC using fun x => hb x a
  refine ⟨s.card * s.sup' hs C, ?_⟩
  filter_upwards [eventually_all.mpr (fun x : s => hC x)] with i hi
  exact (ps i).width_le a hs (fun x hx => (hi ⟨x,hx⟩).trans (Finset.le_sup' _ hx))


lemma eventually_val_le {Ws : I → Finset S → ℝ} (l : Filter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, (ps i).d a b ≤ C)
    [Finite X] (L : Layout S X) (t : X → K) :
    ∃ C, ∀ᶠ i in l, (ps i).val L t ≤ C := by
  cases isEmpty_or_nonempty X
  · have : t = 0 := funext isEmptyElim
    exact ⟨⊥, Eventually.of_forall fun i => by simp [this]⟩
  cases isEmpty_or_nonempty S
  · let x := Classical.arbitrary X
    have : t = (fun _ => t x) := funext fun _ => congrArg t (L.separate isEmptyElim)
    rw [this]
    exact ⟨_, Eventually.of_forall fun i => ((ps i).val_const L _).le⟩
  let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  obtain ⟨b,hb'⟩ := (Set.finite_range (fun x => logBot (v (t x)))).bddAbove
  obtain ⟨C,hC⟩ := eventually_width_le l ps hb hs
  refine ⟨b + ↑(C * Real.log (Nat.card X)), ?_⟩
  filter_upwards [hC] with i hi
  exact ((ps i).val_le_of_entry_le hs (by simp [s]) (fun x => hb' ⟨x,rfl⟩)).trans
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi
      (Real.log_nonneg (by exact_mod_cast Nat.card_pos)))))

private lemma hasLim {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    {s : Set Y} (hs : IsCompact s)
    {u : Ultrafilter I} {f : I → Y} (h : ∀ᶠ i in u, f i ∈ s) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  obtain ⟨a, _, ha⟩ := hs.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨a,ha⟩

theorem compact {Ws : I → Finset S → ℝ} (u : Ultrafilter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C) :
    ∃ W, ∃ p : Price W v,
      (∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
        Tendsto (fun i => (ps i).val L t) u (𝓝 (p.val L t))) ∧
      (∀ a b, Tendsto (fun i => (ps i).d a b) u (𝓝 (p.d a b))) ∧
      (∀ s : Finset S, s.Nonempty → Tendsto (fun i => Ws i s) u (𝓝 (W s))) := by

  let w s := limUnder u (fun i => Ws i s)
  have hw (s : Finset S) (hs : s.Nonempty) :
      Tendsto (fun i => Ws i s) u (𝓝 (w s)) := by
    obtain ⟨_,hh⟩ := eventually_width_le u ps hb hs
    exact hasLim isCompact_Icc (hh.mono fun i hi => ⟨(ps i).width_nonneg _ hs,hi⟩)
  have hn (s : Finset S) (hs : s.Nonempty) : 0 ≤ w s :=
    ge_of_tendsto (hw s hs) (.of_forall fun i => (ps i).width_nonneg _ hs)
  let f {X : Type} [Finite X] (L : Layout S X) (t : X → K) :=
    limUnder u (fun i => (ps i).val L t)
  have hf {X : Type} [Finite X] (L : Layout S X) (t : X → K) :
      Tendsto (fun i => (ps i).val L t) u (𝓝 (f L t)) := by
    obtain ⟨_,hh⟩ := eventually_val_le u ps hb L t
    exact hasLim isCompact_Icc (hh.mono fun _ hi => ⟨bot_le,hi⟩)
  have m : Model (F := fun _ : I => K) u (fun _ => id) := by constructor <;> simp
  refine ⟨w,{
    toFlexPrice := m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl)
      (fun i => (ps i).toFlexPrice) f hf
    width_nonneg := hn
    width_singleton a := tendsto_nhds_unique_of_eventuallyEq (hw _ (by simp))
      tendsto_const_nhds (.of_forall fun i => (ps i).width_singleton a)
    direct := ?_
  },hf,fun a b => hw _ (by simp),hw⟩
  intro X J _ _ s L t hs hL ht
  exact tendsto_nhds_unique_of_eventuallyEq (hf L _)
    (tendsto_soft (hn s hs) (hw s hs)
      (.of_forall fun i => (ps i).width_nonneg s hs) (fun j => hf L (t j)))
    (.of_forall fun i => (ps i).direct hs hL ht)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Insert -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical

variable {S T U K X : Type} [Field K] {v : AbsoluteValue K ℝ}
  {W : Finset S → ℝ}

open OAI.NumberTheory.RankCircuits

lemma minorant (q : FlexPrice T v) [Finite X] (L : Layout T X)
    (t : X → K) {w : ℝ} (hw : 0 < w)
    (hsoft : ∀ (n : ℕ) (I : Type) (_ : Fintype I) (f : I → (Fin n → X) → K),
      q.val (L.pow n) (∑ i, f i) ≤ soft w (fun i => q.val (L.pow n) (f i))) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v,
      (∀ {Y : Type} [Finite Y] (M : Layout T Y) u, r.val M u ≤ q.val M u) ∧
      r.val L t = q.val L t := by
  obtain ⟨m,hle,hfold,hpin⟩ := Envelope.exists_minorant q hw L t

  let r : QPrice T v true 1 := {
    val := m.val
    val_eq_bot := m.val_eq_bot
    val_tmul := m.val_tmul
    val_smul := by simp [m.val_smul]
    mono_kernel hf hi := m.mono_kernel hf (fun ⟨x,y⟩ => ColumnBound.true_iff.mp (hi x) y)
    binary _ _ := by
      refine ⟨w * Real.log (Fintype.card Bool), ?_⟩
      intro Y _ L _ t u
      let f (b : Bool) := if b then t else u
      rw [show t + u = ∑ b, f b by simp [f]]
      exact (hfold L f).trans (soft_le_add_log_card hw.le (by rintro (_|_) <;> simp [f]))
  }
  refine ⟨_,r.toUnitPrice m.ultra,hle, (hle _ _).antisymm ?_⟩
  by_contra! hlt
  obtain ⟨n,I,_,f,hf,hh⟩ := (hpin _ hlt).exists
  have h := hsoft n I inferInstance f
  rw [hf,q.val_tpow] at h
  exact h.not_gt hh


variable [Nonempty S] (p : Price W v) (q : FlexPrice T v) (a : S → T)

structure Pin (S K : Type) [Field K] where
  X : Type
  [fin : Finite X]
  lay : Layout S X
  t : X → K
  nz : t ≠ 0

local instance {S K : Type} [Field K] (x : Pin S K) : Finite x.X := x.fin

def Pin.holds (i : Pin S K) : Prop :=
  q.val (i.lay.map a) i.t = p.val i.lay i.t

def Minor (q r : FlexPrice T v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout T X) t, r.val L t ≤ q.val L t

variable (he : ∀ {X : Type} [Finite X] (L : Layout S X) t,
    q.val (L.map a) t = p.val L t)
include he

lemma minor_one (i : Pin S K) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v, Minor q r.toFlexPrice ∧ i.holds p r.toFlexPrice a := by
  let s := insert (Classical.arbitrary S) i.lay.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  let w := if W s = 0 then 1 else W s
  have hw : 0 < w := by
    unfold w
    split
    · exact zero_lt_one
    · exact lt_of_le_of_ne (p.width_nonneg _ hs) (Ne.symm ‹_›)
  obtain ⟨W',r,h1,h2⟩ := minorant q (i.lay.map a) i.t hw (by
    intro n I _ f
    rw [show (i.lay.map a).pow n = (i.lay.pow n).map a from (Layout.map_pi ..).symm]
    simp only [he]
    refine (p.val_sum_le_soft hs ((i.lay.supp_pow n).trans (by simp [s])) f).trans ?_
    unfold w
    split
    · rename_i h
      rw [h,soft_zero]
      exact Finset.sup_le fun j _ => le_soft zero_le_one (fun k => p.val _ (f k)) j
    · exact le_rfl)
  exact ⟨W',r,h1,h2.trans (he _ _)⟩

lemma minor_finite (s : Finset (Pin S K)) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v,
      Minor q r.toFlexPrice ∧ ∀ i ∈ s, i.holds p r.toFlexPrice a := by
  have claim : ∃ i : Pin S K, ∀ r : FlexPrice T v, Minor q r → i.holds p r a →
      ∀ j ∈ s, j.holds p r a := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⟨Unit, Layout.atom (Classical.arbitrary S) Unit, 1, one_ne_zero⟩,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨i,ih⟩ := ih
      refine ⟨⟨_,i.lay.prod j.lay, _, tmul_ne_zero i.nz j.nz⟩, ?_⟩
      intro r hr h
      simp only [Pin.holds, Layout.map_prod, r.val_tmul,p.val_tmul] at h
      have hi := (hr _ _).trans_eq (he i.lay i.t)
      have hj := (hr _ _).trans_eq (he j.lay j.t)
      rcases hi.eq_or_lt with hi'|hi'
      · rcases hj.eq_or_lt with hj'|hj'
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl|hk
          · exact hj'
          · exact ih r hr hi' _ hk
        · exact False.elim ((WithBot.add_lt_add_of_le_of_lt
            (mt r.val_eq_bot.mp i.nz) hi hj').ne h)
      · exact False.elim ((WithBot.add_lt_add_of_lt_of_le
          (mt r.val_eq_bot.mp j.nz) hi' hj).ne h)
  obtain ⟨i,hi⟩ := claim
  obtain ⟨_,r,hr,h⟩ := minor_one p q a he i
  exact ⟨_,r,hr,hi _ hr h⟩

lemma minor_ext :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v, Minor q r.toFlexPrice ∧ r.Extends a p := by
  choose Ws ps hps hi using minor_finite p q a he
  let u : Ultrafilter (Finset (Pin S K)) := Ultrafilter.of atTop
  obtain ⟨_,r,hr,_⟩ := compact u ps (by
    intro x y
    refine ⟨q.real (Layout.wire x y (Fin 2)) (wire _ K) / Real.log 2, .of_forall fun s => ?_⟩
    rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← WithBot.coe_le_coe]
    have hh := (hps s (Layout.wire x y (Fin 2)) (wire _ K)).trans (q.val_le_real _ _)
    rw [(ps s).val_wire] at hh
    simpa [d] using hh)
  refine ⟨_,r,fun M u => le_of_tendsto (hr M u) (.of_forall fun s => hps s M u),?_⟩
  intro X _ L t
  rcases eq_or_ne t 0 with rfl|ht
  · simp
  let i : Pin S K := ⟨X,L,t,ht⟩
  refine tendsto_nhds_unique_of_eventuallyEq (hr _ _) tendsto_const_nhds ?_
  filter_upwards [show ∀ᶠ s : Finset (Pin S K) in u, {i} ≤ s from Ultrafilter.of_le _ (eventually_ge_atTop ({i} : Finset (Pin S K)))]
    with s hs
  exact hi s i (hs (Finset.mem_singleton_self i))

omit he


def mix (c : ℝ) (x y : WithBot ℝ) := scaleBot (1-c) x + scaleBot c y

lemma mix_self (c : ℝ) (x : WithBot ℝ) : mix c x x = x := by
  induction x <;> simp [-WithBot.coe_mul,mix, scaleBot_coe, ← WithBot.coe_add, ← add_mul]

lemma mix_add (c : ℝ) (x y x' y' : WithBot ℝ) :
    mix c (x+x') (y+y') = mix c x y + mix c x' y' := by
  simp only [mix,scaleBot_add]
  exact add_add_add_comm ..

def blend (q r : FlexPrice T v) {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    FlexPrice T v where
  val M u := mix c (q.val M u) (r.val M u)
  ultra := q.ultra
  val_eq_bot := by simp [mix,q.val_eq_bot,r.val_eq_bot]
  val_tmul := by intros; rw [q.val_tmul,r.val_tmul,mix_add]
  val_smul := by intros; rw [q.val_smul,r.val_smul,mix_add,mix_self]
  mono_kernel hf hi h := add_le_add (scaleBot_mono (sub_nonneg.mpr hc.2) (q.mono_kernel hf hi h))
      (scaleBot_mono hc.1 (r.mono_kernel hf hi h))


lemma insert_convex {W₁ W₂ : Finset T → ℝ} {q : Price W₁ v} {r : Price W₂ v}
    (hq : q.Extends a p) (hr : r.Extends a p) {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    ∃ W' : Finset T → ℝ, ∃ p' : Price W' v, p'.Extends a p ∧
      ∀ x y, p'.d x y ≤ (1-c)*q.d x y + c*r.d x y := by
  obtain ⟨_,p',hp,h⟩ := minor_ext p (blend q.toFlexPrice r.toFlexPrice hc) a (by
    intros
    change mix c _ _ = _
    rw [hq _ _,hr _ _,mix_self])
  refine ⟨_,p',h, fun x y => ?_⟩
  have hh := hp (Layout.wire x y (Fin 2)) (wire _ K)
  change p'.val _ _ ≤ mix c _ _ at hh
  rw [p'.val_wire,q.val_wire,r.val_wire,mix,scaleBot_coe,scaleBot_coe,
    ← WithBot.coe_add,WithBot.coe_le_coe,← mul_assoc,← mul_assoc c,← add_mul] at hh
  exact le_of_mul_le_mul_right hh (Real.log_pos (by simp))

open WireGeometry

variable (l r : T → S) (t : T → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
include ht

lemma insert_finite (s : Finset T) :
    ∃ W' : Finset (S ⊕ T) → ℝ, ∃ q : Price W' v, q.Extends Sum.inl p ∧
      ∀ i ∈ s, ∀ x, q.d (.inl x) (.inr i) ≤
        (1-t i)*p.d x (l i) + t i*p.d x (r i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_,p.pull (Sum.elim id l),Extends.pull (Extends.refl p),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨_,q,hq,hd⟩ := ih
    let f (x : S) : S ⊕ T → S ⊕ T := Sum.elim Sum.inl
      (fun j => if j = i then .inl x else .inr j)
    have hh (x : S) : (q.pull (f x)).Extends Sum.inl p := Extends.pull (a := f x) (b := Sum.inl) hq
    obtain ⟨_,q',hq',hd'⟩ := insert_convex p Sum.inl (hh (l i)) (hh (r i)) (ht i)
    refine ⟨_,q',hq', fun j hj x => (hd' _ _).trans ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simp [f,hq.d]
    · simpa [f,ne_of_mem_of_not_mem hj hi,← add_mul] using hd j hj x


lemma insert_full :
    ∃ W' : Finset (S ⊕ T) → ℝ, ∃ q : Price W' v, q.Extends Sum.inl p ∧
      ∀ i, Between q.d (.inl (l i)) (.inl (r i)) (.inr i) (t i) := by
  choose Ws qs hq hd using insert_finite p l r t ht
  let u : Ultrafilter (Finset T) := Ultrafilter.of atTop
  have hh (i : T) : ∀ᶠ s : Finset T in u, i ∈ s :=
    ((eventually_ge_atTop ({i} : Finset T)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ h => h (Finset.mem_singleton_self i)
  obtain ⟨_,q,hv,hqd,_⟩ := compact u qs (by
    let x := Classical.arbitrary S
    have hb (y) : ∃ C, ∀ᶠ s in u, (qs s).d (.inl x) y ≤ C := by
      cases y with
      | inl y => exact ⟨_, .of_forall fun s => (Extends.d (hq s) x y).le⟩
      | inr i => exact ⟨_, (hh i).mono fun s hi => hd s _ hi _⟩
    intro y z
    obtain ⟨_,hy⟩ := hb y
    obtain ⟨_,hz⟩ := hb z
    exact ⟨_, (hy.and hz).mono fun s h =>
      ((qs s).d_triangle ..).trans (add_le_add ((qs s).d_comm .. ▸ h.1) h.2)⟩)
  have he : q.Extends Sum.inl p :=
    fun L t => tendsto_nhds_unique_of_eventuallyEq (hv _ _) tendsto_const_nhds
      (.of_forall fun s => hq s L t)

  refine ⟨_,q,he, fun i => ?_⟩
  have h (x) := le_of_tendsto (hqd _ _) ((hh i).mono fun s hi => hd s _ hi x)
  have tri := q.d_triangle (.inl (l i)) (.inr i) (.inl (r i))
  have h₁ := h (l i)
  have h₂ := h (r i)
  rw [q.d_comm,p.d_comm] at h₂
  rw [p.d_self] at h₁ h₂
  rw [Between, he.d]
  rw [he.d] at tri
  constructor <;> linarith only [tri,h₁,h₂]

omit [Nonempty S] in
theorem insert_many :
    ∃ W' : Finset (S ⊕ T) → ℝ, ∃ q : Price W' v, q.Extends Sum.inl p ∧
      ∀ i, Between q.d (.inl (l i)) (.inl (r i)) (.inr i) (t i) := by
  cases isEmpty_or_nonempty T
  · exact ⟨_,p.pull (Sum.elim id l),Extends.pull (Extends.refl p),isEmptyElim⟩
  · have : Nonempty S := Nonempty.map l inferInstance
    exact insert_full p l r t ht

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Interface -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical



open WireGeometry

/-- Geometry inputs on spectral prices. -/
class Geometry : Prop where
  laws {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) : WireLaws p.d
  cat {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) {t : ℝ} (ht : t ∈ Set.Icc 0 1) {a b m : S}
    (h : Between p.d a b m t) (z : S) :
    p.d m z ^ 2 ≤ (1-t)*p.d a z^2 + t*p.d b z^2 - t*(1-t)*p.d a b^2
  insert_many {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) {I : Type}
    (a b : I → S) (t : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    ∃ W' : Finset (S ⊕ I) → ℝ, ∃ q : Price W' v, q.Extends Sum.inl p ∧
      ∀ i, Between q.d (.inl (a i)) (.inl (b i)) (.inr i) (t i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

/- OAI_NumberTheory_RankCircuits_Cash_Lemmas -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Small proof steps used in polynomial certificates. -/

namespace OAI.NumberTheory.RankCircuits.Cash.Proof

section

universe u

class Setup (K : Type u) extends Field K, LinearOrder K where
  h : IsStrictOrderedRing K

local instance {K : Type u} [s : Setup K] : IsStrictOrderedRing K := s.h

structure Q where
  p : Nat
  n : Nat
  d : Nat

variable {K : Type u} [Setup K]

noncomputable section

def val (a : Q) : K := (a.p - (a.n : K)) / (a.d + 1 : K)

-- Fast syntactic arithmetic via cross-multiplication
def okAdd (a b c : Q) : Bool :=
  let r := Nat.add a.d 1
  let s := Nat.add b.d 1
  let t := Nat.add c.d 1
  let left := (a.p*s+b.p*r)*t + c.n*(r*s)
  let right := (a.n*s+b.n*r)*t + c.p*(r*s)
  left == right

def okMul (a b c : Q) : Bool :=
  let u := (a.d+1)*(b.d+1)
  let t := Nat.add c.d 1
  let left := (a.p*b.p+a.n*b.n)*t + c.n*u
  let right := (a.p*b.n+a.n*b.p)*t + c.p*u
  left == right

theorem add_ok (a b c : Q) (h : okAdd a b c = true) :
    val a + val b = (val c : K) := by
  unfold okAdd at h
  have h := congrArg (fun z : Nat => (z : K)) (eq_of_beq h)
  push_cast at h
  unfold val
  field_simp
  linear_combination h

theorem mul_ok (a b c : Q) (h : okMul a b c = true) :
    val a * val b = (val c : K) := by
  unfold okMul at h
  have h := congrArg (fun z : Nat => (z : K)) (eq_of_beq h)
  push_cast at h
  unfold val
  field_simp
  linear_combination h

theorem pos_ok (a : Q) (h : Nat.ble (Nat.add a.n 1) a.p = true) :
    0 < (val a : K) := div_pos
  (sub_pos.mpr (Nat.cast_lt.mpr (Nat.le_of_ble_eq_true h))) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg a.d) one_pos)

-- Normal form expressions
def z : K := 0
def node (a b : K) : K := a+b
def leaf (c : Q) (m : K) : K := val c * m
def eps : K := 1
def pre (x : K) (n : Nat) (m : K) : K := x ^ n * m

def AddOK (a b c : K) := a+b=c
def MulOK (a b c : K) := a*b=c

-- Addition
theorem azl (x : K) : AddOK z x x := zero_add _
theorem azr (x : K) : AddOK x z x := add_zero _
theorem aj (x y : K) : AddOK x y (node x y) := rfl
theorem ajs (x y : K) : AddOK x y (node y x) := add_comm _ _

theorem both (x y u v s t r : K)
    (a : AddOK x u s) (b : AddOK y v t) (c : AddOK s t r) :
    AddOK (node x y) (node u v) r := by
  unfold AddOK at *
  unfold node
  subst s; subst t; subst r; exact add_add_add_comm ..

theorem left0 (x y u t r : K)
    (a : AddOK x u t) (b : AddOK t y r) :
    AddOK (node x y) u r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem left1 (x y u t r : K)
    (a : AddOK y u t) (b : AddOK x t r) :
    AddOK (node x y) u r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem right0 (x y u t r : K)
    (a : AddOK u x t) (b : AddOK t y r) :
    AddOK u (node x y) r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem right1 (x y u t r : K)
    (a : AddOK u y t) (b : AddOK x t r) :
    AddOK u (node x y) r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem aLeaf (m : K) (a b c : Q) (h : okAdd a b c = true) :
    AddOK (leaf a m) (leaf b m) (leaf c m) := by
  unfold AddOK leaf; rw [← add_mul, add_ok _ _ _ h]

theorem cLeaf (m : K) (a b : Q) (h : okAdd a b ⟨0, 0, 0⟩ = true) :
    AddOK (leaf a m) (leaf b m) z := by
  unfold AddOK leaf z
  rw [← add_mul, add_ok _ _ _ h]
  simp [val]

-- Multiplication
theorem mzl (x : K) : MulOK z x z := zero_mul _
theorem mzr (x : K) : MulOK x z z := mul_zero _

theorem mulL (x y u s t r : K)
    (a : MulOK x u s) (b : MulOK y u t) (c : AddOK s t r) :
    MulOK (node x y) u r := by
  unfold MulOK at *
  unfold node
  rw [add_mul, a, b]; exact c

theorem mulR (x y u s t r : K)
    (a : MulOK u x s) (b : MulOK u y t) (c : AddOK s t r) :
    MulOK u (node x y) r := by
  unfold MulOK at *
  unfold node
  rw [mul_add, a, b]; exact c

theorem mLeaf (m n r : K) (a b c : Q)
    (h : MulOK m n r) (p : okMul a b c = true) :
    MulOK (leaf a m) (leaf b n) (leaf c r) := by
  unfold MulOK leaf
  unfold MulOK at h
  rw [mul_mul_mul_comm, h, mul_ok _ _ _ p]

theorem epsL (x : K) : MulOK eps x x := one_mul _
theorem epsR (x : K) : MulOK x eps x := mul_one _

theorem preL (x u v r : K) (n : Nat) (h : MulOK u v r) :
    MulOK (pre x n u) v (pre x n r) := by
  unfold MulOK at *
  unfold pre; rw [mul_assoc, h]

theorem preR (x u v r : K) (n : Nat) (h : MulOK u v r) :
    MulOK u (pre x n v) (pre x n r) := by
  unfold MulOK at *
  unfold pre; rw [mul_left_comm, h]

theorem preB (x u v r : K) (m n : Nat) (h : MulOK u v r) :
    MulOK (pre x m u) (pre x n v) (pre x (Nat.add m n) r) := by
  unfold MulOK at *
  unfold pre
  rw [mul_mul_mul_comm, h, ← pow_add]
  rfl

-- Sign calculus
inductive Kind
  | eq | ge | gt
  deriving BEq, Inhabited, Repr

def Kind.add : Kind → Kind → Kind
  | .eq, b => b
  | a, .eq => a
  | .ge, .ge => .ge
  | _, _ => .gt

def Kind.mul : Kind → Kind → Kind
  | .eq, _ | _, .eq => .eq
  | .gt, .gt => .gt
  | _, _ => .ge

def Holds (k : Kind) (x : K) : Prop :=
  match k with
  | .eq => x = 0
  | .ge => 0 ≤ x
  | .gt => 0 < x

theorem hadd (a b : Kind) (x y r : K) (h : Holds a x) (j : Holds b y)
    (p : AddOK x y r) : Holds (a.add b) r := by
  unfold AddOK at p
  subst r
  cases a <;> cases b <;> dsimp [Holds, Kind.add] at *
  all_goals first | simpa [h] using j | simpa [j] using h |
    exact add_nonneg h j | exact add_pos_of_nonneg_of_pos h j |
    exact add_pos_of_pos_of_nonneg h j | exact add_pos h j

theorem hge (a : Kind) (x : K) (h : Holds a x) : Holds .ge x := by
  cases a <;> dsimp [Holds] at *
  · exact h.ge
  · exact h
  · exact h.le

theorem hmul (a b : Kind) (x y r : K) (h : Holds a x) (j : Holds b y)
    (p : MulOK x y r) : Holds (a.mul b) r := by
  have hx : 0 ≤ x := hge a x h
  have hy : 0 ≤ y := hge b y j
  unfold MulOK at p
  subst r
  cases a <;> cases b <;> dsimp [Holds, Kind.mul] at *
    <;> first | exact mul_nonneg hx hy | exact mul_pos h j |
        exact mul_eq_zero_of_left h _ | exact mul_eq_zero_of_right _ j

theorem heqMul (x y r : K) (h : Holds .eq x) (p : MulOK x y r) :
    Holds .eq r := by
  change x = 0 at h
  exact Eq.trans (Eq.symm p) (mul_eq_zero_of_left h _)

theorem hsq (x r : K) (p : MulOK x x r) : Holds .ge r := by
  unfold MulOK at p
  subst r; exact mul_self_nonneg _

theorem hpos (a : Q) (h : Nat.ble (Nat.add a.n 1) a.p = true) :
    Holds .gt (leaf a eps : K) :=
  mul_pos (pos_ok a h) one_pos

theorem hz : Holds .eq (z : K) := rfl

theorem hfalse (h : Holds .gt (z : K)) : False := lt_irrefl (0 : K) h

theorem heq (x y : K) (h : Holds .ge x) (j : Holds .ge y)
    (p : AddOK x y z) : Holds .eq x := by
  change 0 ≤ x at h
  exact le_antisymm ((le_add_of_nonneg_right j).trans (le_of_eq p)) h

theorem branchWeak (x y : K) (h : AddOK x y z) :
    Holds .ge x ∨ Holds .gt y := by
  have e : -x=y := neg_eq_of_add_eq_zero_right h
  subst y
  exact (le_or_gt 0 x).imp_right neg_pos.mpr

theorem branchStrong (x y : K) (h : AddOK x y z) :
    Holds .gt x ∨ Holds .ge y := by
  have e : -x=y := neg_eq_of_add_eq_zero_right h
  subst y
  exact (lt_or_ge 0 x).imp_right neg_nonneg.mpr

end
end
end Proof
end Cash
end RankCircuits
end NumberTheory
end OAI
end

/- OAI_NumberTheory_RankCircuits_Cash_ParseLemmas -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Lemmas supporting the parser/normalizer for the cash tactic. -/

namespace OAI.NumberTheory.RankCircuits.Cash

section

universe u v

/--
Hook for lifting comparisons from X to the scalar field; give a transparent
instance and, typically, rewrite rules reducing arithmetic under the lift.
-/
class Embedding (X : Type v) (K : Type u) [Field K] [LinearOrder K] where
  order : LinearOrder X
  send : X → K
  mono : letI := order; StrictMono send
  discrete : Bool := false
  gap : letI := order; discrete = true → ∀ x y, x < y → send x + 1 ≤ send y := by
    intros; contradiction

instance embeddingNat (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding Nat K where
  order := inferInstance
  send x := x
  mono := fun _ _ h => Nat.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Nat.succ_le_of_lt h

instance embeddingInt (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding Int K where
  order := inferInstance
  send x := x
  mono := fun _ _ h => Int.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Int.add_one_le_of_lt h

/-- Suggest a field type, to consider in lieu of X itself. -/
class Preferred (X : Type u) where
  field : Type u

namespace Proof

local instance {K : Type u} [s : Setup K] : IsStrictOrderedRing K := s.h

noncomputable section

variable {K : Type u} [Setup K]

def cmp {X : Type v} [LinearOrder X] (k : Kind) (x y : X) : Prop :=
  match k with
  | .eq => x = y
  | .ge => x ≤ y
  | .gt => x < y

theorem certify (k : Kind) (x y r : K) (e : y-x=r) (h : cmp k x y) : Holds k r := by
  subst r
  cases k <;> dsimp [cmp, Holds] at *
  · rw [h, sub_self]
  · exact sub_nonneg.mpr h
  · exact sub_pos.mpr h

theorem sendCmp (X : Type v) (e : Embedding X K) (k : Kind) (x y : X)
    (h : @cmp X e.order k x y) :
    cmp k (e.send x) (e.send y) := by
  let := e.order
  cases k
  · exact congrArg e.send h
  · exact e.mono.monotone h
  · exact e.mono h

theorem sendGap (X : Type v) (e : Embedding X K) (x y : X)
    (hd : e.discrete = true) (h : @cmp X e.order .gt x y) :
    cmp .ge (e.send x+1) (e.send y) := by
  exact e.gap hd x y h

theorem neCases (X : Type v) [LinearOrder X] (x y : X) (h : x ≠ y) :
    x < y ∨ y < x := lt_or_gt_of_ne h

theorem negLE (X : Type v) [LinearOrder X] (x y : X) (h : ¬ x ≤ y) :
    y < x := lt_of_not_ge h
theorem negLT (X : Type v) [LinearOrder X] (x y : X) (h : ¬ x < y) :
    y ≤ x := le_of_not_gt h

theorem normZero : (0 : K) = z := rfl
theorem normOne : (1 : K) = leaf ⟨1, 0, 0⟩ eps := by simp [leaf, val, eps]

theorem normNat (n : Nat) : (n : K) = leaf ⟨n, 0, 0⟩ eps := by simp [leaf, val, eps]
theorem normNatZero : ((0:Nat) : K) = z := by simp [z]

theorem normAtom (x : K) :
    x = leaf ⟨1, 0, 0⟩ (pre x 1 eps) := by simp [leaf, val, pre, eps]

theorem normAdd (x y p q r : K) (hx : x = p) (hy : y = q) (h : AddOK p q r) :
    x+y=r := by rw [hx, hy]; exact h

theorem normNeg (x p q : K) (hx : x = p) (h : AddOK p q z) :
    -x=q := by rw [hx]; exact neg_eq_of_add_eq_zero_right h

theorem normSub (x y p q r : K) (hx : x = p) (hy : -y = q) (h : AddOK p q r) :
    x-y=r := by rw [sub_eq_add_neg, hx, hy]; exact h

theorem normMul (x y p q r : K) (hx : x = p) (hy : y = q) (h : MulOK p q r) :
    x*y=r := by rw [hx, hy]; exact h

theorem normPowZero (x : K) :
    x^0=leaf ⟨1, 0, 0⟩ eps := by rw [pow_zero]; exact normOne

theorem normPowOne (x p : K) (hx : x=p) : x^1=p := by rwa [pow_one]

theorem powDouble (x : K) (n : Nat) (p r : K)
    (hx : x^n=p) (h : MulOK p p r) : x^(n+n)=r := by rw [pow_add, hx]; exact h
theorem powSucc (x : K) (n : Nat) (p q r : K)
    (hx : x^n=p) (hy : x=q) (h : MulOK p q r) : x^(n+1)=r := by
  rw [pow_succ, hx, hy]
  exact h

theorem invZero (x : K) (hx : x=z) : x⁻¹=z := by rw [hx]; exact inv_zero
theorem invConst (x p q : K) (hx : x=p)
    (h : MulOK p q (leaf ⟨1, 0, 0⟩ eps)) : x⁻¹=q := by
  rw [hx]; apply inv_eq_of_mul_eq_one_right
  exact Eq.trans h normOne.symm

theorem invOther (x y p q : K) (hx : x=p) (hy : y=p) (h : y⁻¹=q) :
    x⁻¹=q := by rwa [hx, ← hy]

theorem aliasBetween (x p q : K) (h : x = p) (g : x = q) : p = q := h.symm.trans g

theorem aliasRewrite (x p q : K) (h : x = p) (g : p = q) : x = q := h.trans g

theorem aliasFact (x r : K) (h : x-x=r) : Holds .eq r := by
  subst r
  exact sub_self _

def powTerm (x : K) (n : Nat) : K := x^n
end
end Proof
end
end Cash
end RankCircuits
end NumberTheory
end OAI
end

/- OAI_NumberTheory_RankCircuits_Cash_Field -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Cash rules for ordered fields. -/
section
namespace OAI.NumberTheory.RankCircuits.Cash.Rules

open Proof

universe u'
local instance h {K : Type u'} [s : Setup K] : IsStrictOrderedRing K := s.h

universe u

variable {K : Type u} [Setup K]

theorem div_rule (x y : K) : x / y = x * y⁻¹ := div_eq_mul_inv x y

theorem abs_rule (x : K) : 0 ≤ |x| ∧ x ≤ |x| ∧ -x ≤ |x| ∧ (|x| = x ∨ |x| = -x) :=
  ⟨abs_nonneg _, le_abs_self _, neg_le_abs _, abs_choice x⟩

theorem max_rule (x y : K) : x ≤ max x y ∧ y ≤ max x y ∧ (max x y = x ∨ max x y = y) :=
  ⟨le_max_left _ _, le_max_right _ _, max_choice x y⟩

theorem min_rule (x y : K) : min x y ≤ x ∧ min x y ≤ y ∧ (min x y = x ∨ min x y = y) :=
  ⟨min_le_left _ _, min_le_right _ _, min_choice x y⟩

theorem inv_rule (x : K) :
    (0 ≤ x⁻¹ ∨ x < 0) ∧ (x⁻¹ ≤ 0 ∨ 0 < x) ∧
    (0 < x⁻¹ ∨ x ≤ 0) ∧ (x⁻¹ < 0 ∨ 0 ≤ x) ∧
    (x = 0 ∨ x*x⁻¹ = 1) := by
  rw [inv_nonneg, inv_nonpos, inv_pos, inv_neg'']
  refine ⟨le_or_gt _ _, le_or_gt _ _, lt_or_ge _ _, lt_or_ge _ _, ?_⟩
  exact or_iff_not_imp_left.mpr fun hx => mul_inv_cancel₀ hx

theorem zpowOfNat (x : K) (n : Nat) :
    x ^ (OfNat.ofNat n : ℤ) = x ^ n :=
  zpow_natCast _ _

theorem zpowCast (x : K) (n : Nat) :
    x ^ (n : ℤ) = x ^ n := zpow_natCast _ _

theorem zpowNeg (x : K) (n : ℤ) :
    x ^ (-n) = (x ^ n)⁻¹ := zpow_neg _ _

theorem smulN (n : Nat) (x : K) :
    n • x = n*x := nsmul_eq_mul _ _

theorem castNatAdd (x y : Nat) :
    (↑(x+y) : K) = (x : K) + y := Nat.cast_add _ _

theorem castNatMul (x y : Nat) :
    (↑(x*y) : K) = (x : K) * y := Nat.cast_mul _ _

theorem castNatPow (x : Nat) (n : Nat) :
    (↑(x^n) : K) = (x : K) ^ n := Nat.cast_pow _ _

theorem castNatMax (x y : Nat) :
    (↑(max x y) : K) = max (x : K) y := Nat.cast_max _ _

theorem castNatMin (x y : Nat) :
    (↑(min x y) : K) = min (x : K) y := Nat.cast_min _ _

theorem castNatSucc (x : Nat) :
    (↑(x.succ) : K) = (x : K) + 1 := Nat.cast_succ _

theorem castNatSub (x y : Nat) :
    (↑(x-y) : K) = max ((x : K) - y) 0 := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem castIntAdd (x y : Int) :
    (↑(x+y) : K) = (x : K) + y := Int.cast_add _ _

theorem castIntMul (x y : Int) :
    (↑(x*y) : K) = (x : K) * y := Int.cast_mul _ _

theorem castIntPow (x : Int) (n : Nat) :
    (↑(x^n) : K) = (x : K) ^ n := Int.cast_pow _ _

theorem castIntMax (x y : Int) :
    (↑(max x y) : K) = max (x : K) y := Int.cast_max

theorem castIntMin (x y : Int) :
    (↑(min x y) : K) = min (x : K) y := Int.cast_min

theorem castIntNeg (x : Int) :
    (↑(-x) : K) = -(x : K) := Int.cast_neg _

theorem castIntSub (x y : Int) :
    (↑(x-y) : K) = (x : K) - y := Int.cast_sub _ _

theorem castIntAbs (x : Int) :
    (↑(|x|) : K) = |(x : K)| := Int.cast_abs

theorem castIntNum (n : Nat) :
    ((OfNat.ofNat n : Int) : K) = n := Int.cast_natCast n

theorem castIntOfNat (n : Nat) :
    ((Int.ofNat n : Int) : K) = n := Int.cast_natCast n

theorem castIntNat (n : Nat) :
    ((n : Int) : K) = n := Int.cast_natCast n

theorem castIntToNat (x : Int) :
    (x.toNat : K) = max (x : K) 0 := by
  rw [← castIntNat, Int.toNat_eq_max, castIntMax, Int.cast_zero]

theorem natNonneg (x : Nat) : 0 ≤ (x : K) := Nat.cast_nonneg _

theorem natCastAlt (x : Nat) : NatCast.natCast x = (x : K) := rfl

theorem intCastAlt (x : Int) : IntCast.intCast x = (x : K) := rfl

theorem castIntNatAbs (x : Int) :
    (x.natAbs : K) = |(x : K)| := by
  rw [← castIntNat, Int.natCast_natAbs, castIntAbs]

theorem castNatPred (x : Nat) :
    (x.pred : K) = ↑(x - 1) := rfl

theorem castNatMod (x y : Nat) :
    (↑(x % y) : K) = x - y*↑(x / y) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

theorem castNatDiv (x y : Nat) :
    (↑(x / y) : K) ≤ x ∧
    x / y * y ≤ x ∧
    (y = 0 ∨ x < (x/y+1)*y) ∧
    (x/y = 0 ∨ y > 0) := by
  refine ⟨Nat.cast_le.mpr (Nat.div_le_self x y), Nat.div_mul_le_self x y, ?_⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact ⟨.inl rfl, .inl (Nat.div_zero _)⟩
  · exact ⟨.inr ((Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)), .inr hy⟩

theorem powAdd (x : K) (m n : Nat) :
    x ^ (m+n) = x^m * x^n := pow_add _ _ _

theorem powSucc (x : K) (n : Nat) :
    x ^ n.succ = x^n * x := pow_succ _ _

theorem powFacts (x : K) (n : Nat) :
    (0 ≤ x^n ∨ x < 0) ∧
    (0 < x^n ∨ x ≤ 0) ∧
    (1 ≤ x^n ∨ x < 1) :=
  ⟨(le_or_gt 0 x).imp_left fun h => pow_nonneg h _,
   (lt_or_ge 0 x).imp_left fun h => pow_pos h _,
   (le_or_gt 1 x).imp_left fun h => one_le_pow₀ h⟩

theorem smulK (x y : K) :
    x • y = x * y := rfl

theorem smulZ (n : Int) (x : K) :
    n • x = n*x := by simp

-- Fin expressions; just treating the value and adding the upper bound.
--
-- Here the trigger is a Fin.val under the cast; we don't rewrite arithmetic on Fin.
theorem fin_bound {n : Nat} (x : Fin n) :
    0 ≤ (x.val : K) ∧ x.val < n := ⟨Nat.cast_nonneg _, x.isLt⟩

instance {n : Nat} (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding (Fin n) K where
  order := inferInstance
  send x := x.val
  mono := fun _ _ h => Nat.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Nat.succ_le_of_lt (show x.val < y.val from h)
end Rules
end Cash
end RankCircuits
end NumberTheory
end OAI
end
end

/- OAI_NumberTheory_RankCircuits_Cash -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
namespace OAI.NumberTheory.RankCircuits.Cash.Rules

theorem realSqrt (x : ℝ) :
    0 ≤ √x ∧
    x ≤ √x^2 ∧
    (x < 0 ∨ √x^2 = x) ∧
    (√x = 0 ∨ 0 < x) ∧
    (x ≤ 0 ∨ 0 < √x) :=
  ⟨Real.sqrt_nonneg _,
   by rw [Real.sq_sqrt']; exact le_max_left _ _,
   (lt_or_ge x 0).imp_right Real.sq_sqrt,
   (le_or_gt x 0).imp_left Real.sqrt_eq_zero_of_nonpos,
   (le_or_gt x 0).imp_right Real.sqrt_pos.mpr⟩

theorem realFloor (x : ℝ) :
    (⌊x⌋ : ℝ) ≤ x ∧ x < ⌊x⌋ + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem realCeil (x : ℝ) :
    x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x+1 :=
  ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

-- Natural floor and ceiling via rewriting toNat.
theorem realNFloor (x : ℝ) :
    (⌊x⌋₊ : ℝ) = ⌊x⌋.toNat := rfl

theorem realNCeil (x : ℝ) :
    (⌈x⌉₊ : ℝ) = ⌈x⌉.toNat := rfl

theorem realNorm (x : ℝ) : ‖x‖ = |x| := rfl

theorem realDist (x y : ℝ) : dist x y = |x-y| := rfl
end Rules
end Cash
end RankCircuits
end NumberTheory
end OAI
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Draw -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Draw
open Finset

/-- Route p mass (within s) into q mass, not decreasing values.
Handle largest values first; tail comparison means always room. -/
theorem kernel {Y : Type} [Fintype Y] (v : Y → ℕ) (p : ℕ → ℝ) (nn : ∀ n, 0 ≤ p n)
    (q : Y → ℝ) (qn : ∀ y, 0 ≤ q y) (s : Finset ℕ)
    (h : ∀ k ∈ s, (∑ n ∈ s with k ≤ n, p n) ≤ ∑ y with k ≤ v y, q y) :
    ∃ f : ℕ → Y → ℝ,
      (∀ n y, 0 ≤ f n y) ∧ (∀ n y, f n y ≠ 0 → n ≤ v y) ∧
      (∀ n ∈ s, ∑ y, f n y = p n) ∧ (∀ y, ∑ n ∈ s, f n y ≤ q y) := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ _ => 0, by simp [qn]⟩
  | @insert k s lt ih =>
    obtain ⟨f,pos,used,frow,col⟩ := ih (fun n hn => by
      simpa [filter_insert, (lt n hn).not_ge] using h n (mem_insert_of_mem hn))
    let rem (y : Y) := if k ≤ v y then q y - ∑ n ∈ s, f n y else 0
    let total := ∑ y, rem y
    have rem_bound y : rem y ∈ Set.Icc (0 : ℝ) (q y - ∑ n ∈ s, f n y) := by
      simp only [rem,Set.mem_Icc]; split <;> simp [col]
    have ne n (hn : n ∈ s) : n ≠ k := (lt n hn).ne'
    have nk : k ∉ s := fun hh => (ne k hh) rfl
    have total_ge : p k ≤ total := by
      simp only [total,rem,←sum_filter,sum_sub_distrib]
      rw [le_sub_iff_add_le,sum_comm]
      have hk := h k (mem_insert_self ..)
      rw [filter_true_of_mem,sum_insert nk] at hk
      · apply le_trans _ hk
        gcongr with n hn
        rw [←frow _ hn]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => pos _ _
      · simp; exact fun _ hn => (lt _ hn).le
    let a := p k / total
    have an : 0 ≤ a := div_nonneg (nn k) ((nn k).trans total_ge)
    refine ⟨fun n y => if n=k then a*rem y else f n y, ?_,?_,?_,?_⟩ <;> dsimp only
    · intro n y; split
      · exact mul_nonneg an (rem_bound y).1
      · exact pos _ _
    · intro n y; split
      · intro h
        subst n; contrapose! h
        simp [rem,h.not_ge]
      · exact used _ _
    · intro n hn; rcases mem_insert.mp hn with rfl | hn
      · simp only [↓reduceIte,←mul_sum]
        change a*total = p n
        by_cases ht : total = 0
        · exact (show a * total = 0 by rw [ht, mul_zero]).trans
            (le_antisymm (total_ge.trans_eq ht) (nn n)).symm
        · exact div_mul_cancel₀ _ ht
      · simpa [ne n hn] using frow n hn
    · intro y
      rw [sum_insert nk, ite_eq_left rfl, sum_congr rfl (fun n hn => ite_eq_right (ne n hn))]
      rw [←le_sub_iff_add_le]
      exact le_trans (mul_le_of_le_one_left (rem_bound y).1
        (div_le_one_of_le₀ total_ge ((nn k).trans total_ge))) (rem_bound y).2

/-- Thus for product weights compare sums of increasing costs. -/
theorem dominate {I : Type} [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)]
    (v : ∀ i, Y i → ℕ)
    (p : I → ℕ → ℝ) (pn : ∀ i n, 0 ≤ p i n)
    (q : ∀ i, Y i → ℝ) (qn : ∀ i y, 0 ≤ q i y)
    (f : (I → ℕ) → ℝ) (mono : Monotone f) (nn : ∀ z, 0 ≤ f z)
    (s : I → Finset ℕ)
    (h : ∀ i, ∀ k ∈ s i, (∑ n ∈ s i with k ≤ n, p i n) ≤ ∑ y with k ≤ v i y, q i y)
    {t : Finset (I → ℕ)} (ht : ∀ z ∈ t, ∀ i, z i ∈ s i) :
    (∑ z ∈ t, (∏ i, p i (z i)) * f z) ≤
      ∑ y : ∀ i, Y i, (∏ i, q i (y i)) * f (fun i => v i (y i)) := by
  choose a pos use' rows cols using fun i => kernel (v i) (p i) (pn i)
    (q i) (qn i) (s i) (h i)
  calc
    _ = ∑ z ∈ t, ∑ y : ∀ i, Y i, (∏ i, a i (z i) (y i)) * f z := by
      refine sum_congr rfl fun z hz => ?_
      rw [←sum_mul, ← Fintype.prod_sum (fun i => a i (z i)),
          prod_congr rfl (fun i _ => rows i _ (ht _ hz i))]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum; intro y _
      calc
        _ ≤ (∑ z ∈ t, ∏ i, a i (z i) (y i)) * f (fun i => v i (y i)) := by
          rw [sum_mul]; apply sum_le_sum; intro z _
          by_cases he : ∏ i, a i (z i) (y i) = 0
          · simp [he]
          exact mul_le_mul_of_nonneg_left (mono fun i => use' _ _ _
            (prod_ne_zero_iff.mp he _ (mem_univ i))) (prod_nonneg fun _ _ => pos ..)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (nn _)
          refine le_trans ?_ (prod_le_prod₀
            (fun i _ => sum_nonneg fun _ _ => pos ..) (fun i _ => cols i (y i)))
          rw [prod_univ_sum]
          exact sum_le_sum_of_subset_of_nonneg
            (fun z hz => Fintype.mem_piFinset.mpr (ht z hz))
            (fun _ _ _ => prod_nonneg fun _ _ => pos ..)

end Draw
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Geom -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die

def ratio (a : ℝ) : ℝ := max a 0 / (max a 0 + 1)

theorem ratio_nonneg (a : ℝ) : 0 ≤ ratio a :=
  div_nonneg (le_max_right _ _) (add_nonneg (le_max_right _ _) zero_le_one)

theorem ratio_lt (a : ℝ) : |ratio a| < 1 := by
  rw [abs_of_nonneg (ratio_nonneg a)]
  exact (div_lt_one (add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one)).mpr
    (lt_add_one _)

/-- Geometric on ℕ, parametrized by mean (clamped below at zero). -/
def geom (a : ℝ) : Die ℕ where
  w n := (1-ratio a) * ratio a ^ n
  nn n := mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (ratio_lt a).le)) (pow_nonneg (ratio_nonneg a) _)
  total := by
    have h := (hasSum_geometric_of_abs_lt_one (ratio_lt a)).mul_left (1-ratio a)
    rwa [mul_inv_cancel₀ (sub_pos.mpr ((le_abs_self _).trans_lt (ratio_lt a))).ne'] at h

variable {a : ℝ}

theorem geom_first (ha : 0 ≤ a) : (geom a).Mean (fun n => n) a := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖ratio a‖ < 1 by simpa using ratio_lt a)).mul_left (1-ratio a)
  simp only [Mean,geom]
  convert! h using 1
  · ext; ring
  · have hsub : 1-ratio a = 1/(a+1) := by
      rw [ratio, max_eq_left ha]
      field_simp
      <;> ring
    rw [hsub, ratio, max_eq_left ha]
    field_simp

theorem geom_second (ha : 0 ≤ a) : (geom a).Mean (fun n => ((n:ℝ)-a)^2) (a*(a+1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 2
    (show ‖ratio a‖ < 1 by simpa using ratio_lt a)
  have k : (geom a).Mean (fun n => ((n:ℝ)+2)*(n+1)) (2*(a+1)^2) := by
    simp only [Mean,geom]
    convert! h.mul_left (2*(1-ratio a)) using 1
    · ext n
      have eq : (n+2).choose 2 * 2 = (n+2)*(n+1) := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (n+1) 1).symm
      rw [← show (((n+2).choose 2:ℕ):ℝ)*2 = ((n:ℝ)+2)*(n+1) by exact_mod_cast eq]
      ring
    · rw [show 1-ratio a = 1/(a+1) by rw [ratio, max_eq_left ha]; field_simp <;> ring]
      norm_num
      field_simp
  convert! (k.sub ((geom_first ha).scale (3+2*a))).add (mean_const _ (a^2-2)) using 1
  · ext; ring
  · ring

variable {I J : Type} [Fintype I] [Fintype J] {A : I → ℝ}

/-- Independent geometrics (not necessarily identically distributed!). -/
def iid (A : I → ℝ) := Die.pi (geom ∘ A)

theorem iid_first (h : ∀ i, 0 ≤ A i) (s : J → I) :
    (iid A).Mean (fun z => ∑ j, (z (s j):ℝ)) (∑ j, A (s j)) :=
  Mean.sum fun _ => at_mean (p := geom ∘ A) _ (geom_first (h _))

/-- Variance of sum on distinct coordinates. -/
theorem iid_second (h : ∀ i, 0 ≤ A i) {s : J → I} (inj : Function.Injective s) :
    (iid A).Mean (fun z => ((∑ j, (z (s j):ℝ)) - ∑ j, A (s j))^2)
      (∑ j, A (s j) * (A (s j)+1)) := by
  have zero (i : I) : (geom (A i)).Mean (fun n => (n:ℝ) - A i) 0 := by
    simpa using (geom_first (h i)).sub (mean_const _ (A i))
  have step (j k : J) : (iid A).Mean
      (fun z => ((z (s j):ℝ)-A (s j))*((z (s k):ℝ)-A (s k)))
      (if j=k then A (s j)*(A (s j)+1) else 0) := by
    split
    · subst k
      simpa only [pow_two,iid] using at_mean (p := geom ∘ A) _ (geom_second (h (s j)))
    · simpa [iid] using at2_mean (p := geom ∘ A) (inj.ne ‹_›) (zero (s j)) (zero (s k))
  simp only [←Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
  simpa using Mean.sum fun j => Mean.sum (step j)

/-- Total geometric tail. -/
theorem geom_tail (a : ℝ) (k : ℕ) :
    (geom a).Mean (fun n => if k ≤ n then 1 else 0) (ratio a ^ k) := by
  unfold Mean
  rw [←hasSum_nat_add_iff' k]
  have e : ∑ n ∈ Finset.range k,
      (geom a).w n * (if k ≤ n then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp [(Finset.mem_range.mp hn).not_ge]
  rw [e]
  simpa [geom, pow_add, ←mul_assoc] using (geom a).total.mul_right (ratio a ^ k)

end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Route -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke

/-- One usable route. Nodes y select one Y entry in
each column i of some initial segment, row increasing. Marks x additionally
select an X entry for some such i's, lane decreasing (all orders strict). -/
structure Route (l m n : ℕ) where
  x : Fin l → Fin n → Prop
  y : Fin l → Fin m → Prop
  xchain {i j i' j'} : x i j → x i' j' → i ≤ i' → j ≤ j' → i=i' ∧ j=j'
  ychain {i k i' k'} : y i k → y i' k' → i ≤ i' → k' ≤ k → i=i' ∧ k=k'
  closed {i k i'} : y i k → i' ≤ i → ∃ k', y i' k'
  link {i j} : x i j → ∃ k, y i k

variable {l m n : ℕ}
variable {x : Fin l → Fin n → ℕ} {y : Fin l → Fin m → ℕ}

def Route.marks (r : Route l m n) :=
  ∑ i, ∑ j, if r.x i j then (1:ℕ) else 0

/-- Pack routes totaling a marks within given capacities. -/
def Packs (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) (a : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (r : U → Route l m n),
    (∀ i j, (∑ u, if (r u).x i j then 1 else 0) ≤ x i j) ∧
    (∀ i k, (∑ u, if (r u).y i k then 1 else 0) ≤ y i k) ∧
    a = ∑ u, (r u).marks

/-- Maximum total marks. -/
def bonus (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) : ℕ :=
  sSup {a | Packs x y a}

theorem Packs.le {a} (h : Packs x y a) : a ≤ ∑ i, ∑ j, x i j := by
  obtain ⟨U,_,r,hx,_,rfl⟩ := h
  simp only [Route.marks]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => hx i j

theorem packs_bdd : BddAbove {a | Packs x y a} :=
  ⟨_,fun _ h => Packs.le h⟩

theorem Packs.wins {a} (h : Packs x y a) : a ≤ bonus x y :=
  le_csSup packs_bdd h

theorem win (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) : Packs x y (bonus x y) :=
  Nat.sSup_mem (show {a | Packs x y a}.Nonempty from
    ⟨0,Empty,inferInstance,Empty.elim,by simp⟩) packs_bdd

theorem bonus_mono {x' y'} (hx : x ≤ x') (hy : y ≤ y') :
    bonus x y ≤ bonus x' y' := by
  obtain ⟨U,_,r,rx,ry,e⟩ := win x y
  exact Packs.wins ⟨U,_,r,fun i j => (rx i j).trans (hx i j),
    fun i k => (ry i k).trans (hy i k),e⟩

def unit (j : Fin n) : Route 1 1 n where
  x _ j' := j=j'
  y _ _ := True
  xchain h h' _ _ := ⟨Subsingleton.elim ..,h.symm.trans h'⟩
  ychain _ _ _ _ := ⟨Subsingleton.elim ..,Subsingleton.elim ..⟩
  closed _ _ := ⟨0,trivial⟩
  link _ := ⟨0,trivial⟩

/-- Scalar case: mark all X-capacity if Y-capacity suffices. -/
theorem bonus_unit (x : Fin 1 → Fin n → ℕ) (y : Fin 1 → Fin 1 → ℕ)
    (h : ∑ j, x 0 j ≤ y 0 0) : ∑ j, x 0 j ≤ bonus x y := by
  refine Packs.wins ⟨(j : Fin n) × Fin (x 0 j), inferInstance,
    fun u => unit u.1, ?_, ?_, ?_⟩
  · intro i j; rw [Subsingleton.elim i 0,Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp [unit]
    · intro _ _ e; simp [unit,e]
    · simp
  · intro i k; rw [Subsingleton.elim i 0,Subsingleton.elim k 0]
    simpa [unit,Fintype.sum_sigma]
  · rw [Fintype.sum_sigma]
    have step (j : Fin n) : (unit j).marks = 1 := by
      unfold Route.marks
      rw [Fin.sum_univ_one, Finset.sum_eq_single j]
      · simp [unit]
      · intro _ _ e; simp [unit,e.symm]
      · simp
    simp [step]

end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Badge -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
namespace Route

variable {l m n : ℕ}
variable (r : Route l m n)

/-- Inner indices i of route (a initial segment). -/
abbrev Node := {i : Fin l // ∃ k, r.y i k}

def row (i : r.Node) : Fin m := i.property.choose

theorem row_mem (i : r.Node) : r.y i (r.row i) := i.property.choose_spec

theorem row_eq (i : r.Node) (k : Fin m) : r.y i k ↔ r.row i = k := by
  constructor
  · intro h
    rcases le_total k (r.row i) with le|le
    · exact (r.ychain (r.row_mem i) h le_rfl le).2
    · exact (r.ychain h (r.row_mem i) le_rfl le).2.symm
  · rintro rfl
    apply row_mem

def Mark (i : r.Node) := ∃ j, r.x i j

variable {r}

def lane {i : r.Node} (h : r.Mark i) : Fin n := h.choose

theorem lane_mem {i : r.Node} (h : r.Mark i) : r.x i (lane h) := h.choose_spec

theorem lane_eq {i : r.Node} (h : r.Mark i) (j : Fin n) : r.x i j ↔ lane h = j := by
  constructor
  · intro hj
    rcases le_total (lane h) j with le|le
    · exact (r.xchain (lane_mem h) hj le_rfl le).2
    · exact (r.xchain hj (lane_mem h) le_rfl le).2.symm
  · rintro rfl
    apply lane_mem

def base (l : ℕ) : ℤ := 2*((l:ℤ)^2+1)

/-- Competing injective column assignment f loses: first
deviation increases column number; its weight outweighs any later savings. -/
private theorem priority_aux (cost : r.Node → Fin l → ℤ)
    (f : r.Node → Fin l) (inj : Function.Injective f)
    (wt : r.Node → ℕ)
    (lin : ∀ i, f i ≠ i → ∀ j, cost i j = base l ^ wt i * j.val)
    (strict : ∀ i j, f i ≠ i → f j ≠ j → i.val < j.val → wt j < wt i)
    (ne : f ≠ Subtype.val) :
    ∑ i, cost i i < ∑ i, cost i (f i) := by
  have bad : (Finset.univ.filter fun i => f i ≠ i).Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    exact ⟨i, by simp [h]⟩
  obtain ⟨a,ha,first⟩ := Finset.exists_min_image _ Subtype.val bad
  simp only [Finset.mem_filter, Finset.mem_univ,true_and] at ha first
  have gt : a.val < f a := by
    by_contra! le
    let b : r.Node := ⟨f a,r.closed (r.row_mem a) le⟩
    have e : f b = f a := by
      by_contra h; exact ha (le.antisymm (first b h))
    exact ha (congrArg Subtype.val (inj e))
  have bp : 1 ≤ base l := by unfold base; nlinarith
  have wp : ∀ k : ℕ, 0 < base l ^ k := fun k => pow_pos (by omega) k
  let w := base l ^ wt a
  have pos : 0 < w := wp _
  have test (i : r.Node) :
      (if i = a then base l * w else 0) ≤
        w * l + base l * (cost i (f i) - cost i i) := by
    have bn : 0 ≤ base l := by omega
    split
    · subst i
      have le : w ≤ cost a (f a) - cost a a := by
        rw [lin a ha,lin a ha, ←mul_sub]
        exact le_mul_of_one_le_right pos.le (by omega)
      exact (mul_le_mul_of_nonneg_left le bn).trans
        (le_add_of_nonneg_left (by positivity))
    · rename_i h
      by_cases eq : f i = i
      · rw [eq,sub_self,mul_zero,add_zero]; positivity
      rw [lin i eq,lin i eq]
      have small : base l * base l ^ wt i ≤ w := by
        rw [←pow_succ']
        apply pow_le_pow_right₀ bp
        exact strict _ _ ha eq ((first i eq).lt_of_ne (fun e => h (Subtype.ext e.symm)))
      rw [←mul_sub,←mul_assoc, ←neg_le_iff_add_nonneg, neg_mul_eq_mul_neg,neg_sub]
      exact le_trans (mul_le_mul_of_nonneg_left
        (show ((i.val.val:ℤ)-(f i).val) ≤ (l:ℤ) from by omega)
        (mul_nonneg bn (wp _).le)) (mul_le_mul_of_nonneg_right small (by positivity))
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => test i)
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Finset.mul_sum, Finset.sum_sub_distrib] at q
  have count : Fintype.card r.Node ≤ l := by
    simpa using Fintype.card_le_of_injective
      (Subtype.val : r.Node → Fin l) Subtype.val_injective
  have area : (Fintype.card r.Node:ℤ) * l < base l := by
    unfold base; norm_cast; nlinarith
  by_contra! le
  nlinarith [mul_lt_mul_of_pos_right area pos]

def cx (i : Fin l) (j : Fin n) : ℤ := base l ^ j.val * i.val
def cy (k : Fin m) (i : Fin l) : ℤ := base l ^ (m-k.val) * i.val

variable (r)

def cx' (i : r.Node) (a : Fin l) :=
  if h : r.Mark i then cx a (lane h) else 0

/-- Weight in determinant term with column assignment f,
row permutation p. -/
def charge (f : r.Node → Fin l) (p : Equiv.Perm r.Node) :=
  ∑ i, (r.cx' i (f i) + cy (r.row (p i)) (f i))

/-- Both X and Y contributions minimized in diagonal term;
unique minimum for their sum. -/
theorem priority (f : r.Node → Fin l) (p : Equiv.Perm r.Node)
    (inj : Function.Injective f)
    (rule : ∀ i, ¬ r.Mark i → f i = i)
    (low : r.charge f p ≤ r.charge Subtype.val 1) :
    f = Subtype.val ∧ p = 1 := by
  have x (ne : f ≠ Subtype.val) :
      ∑ i, r.cx' i i < ∑ i, r.cx' i (f i) := by
    have mark i (ne : f i ≠ i) : r.Mark i :=
      of_not_not fun h => ne (rule i h)
    refine priority_aux _ f inj
      (fun i => if h : r.Mark i then (lane h).val else 0)
      (fun i h _ => by rw [cx',dite_eq_left (mark i h),dite_eq_left (mark i h)]; rfl) ?_ ne
    intro i j hi hj lt
    rw [dite_eq_left (mark i hi),dite_eq_left (mark j hj)]
    exact Fin.val_fin_lt.mpr (lt_of_not_ge fun le =>
      lt.ne (r.xchain (lane_mem (mark i hi)) (lane_mem (mark j hj)) lt.le le).1)
  have y (ne : f ∘ p.symm ≠ Subtype.val) :
      ∑ i, cy (r.row i) i.val < ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    refine priority_aux (fun i => cy (r.row i)) _ (inj.comp p.symm.injective)
      (fun i => m-(r.row i).val) (fun _ _ _ => rfl) ?_ ne
    intro i j _ _ lt
    have : r.row i < r.row j := lt_of_not_ge fun le =>
      lt.ne (r.ychain (r.row_mem i) (r.row_mem j) lt.le le).1
    omega
  have reindex : (∑ i, cy (r.row (p i)) (f i)) =
      ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    conv => rhs; rw [←Equiv.sum_comp p]
    simp
  simp only [charge, Finset.sum_add_distrib, Equiv.Perm.one_apply,reindex] at low
  by_cases hp : f ∘ p.symm = Subtype.val
  · rw [hp,add_le_add_iff_right] at low
    have hf : f = Subtype.val := by_contra fun ne => (x ne).not_ge low
    rw [hf] at hp
    refine ⟨hf,Equiv.ext fun i => Subtype.ext ?_⟩
    simpa using (congrFun hp (p i)).symm
  · have ylt := y hp
    by_cases hf : f = Subtype.val
    · subst f; omega
    · have := x hf; omega

end Route
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Shape -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

/-- Shape of a matrix product YX: m rows, ℓ inner indices, n lanes (output columns). -/
structure Chunk where
  l : ℕ
  m : ℕ
  n : ℕ

namespace Chunk
variable (c : Chunk)

abbrev Col := Fin c.l
abbrev Row := Fin c.m
abbrev Lane := Fin c.n

/-- Input slots of a chunk. -/
abbrev Slot := (c.Col × c.Lane) ⊕ (c.Row × c.Col)

/-- Output entries. -/
abbrev Entry := c.Row × c.Lane

def x (i : c.Col) (j : c.Lane) : c.Slot := .inl (i,j)
def y (k : c.Row) (i : c.Col) : c.Slot := .inr (k,i)

variable {c}

/-- Geometric rates `R` (typically lower bounds on window masses)
eligible for a target payoff. -/
structure Wet (R : c.Slot → ℝ) (q : ℝ) : Prop where
  q_pos : 0 < q
  q_le : q ≤ 1/100
  rate : ∀ r, 0 < R r
  service : 0 < c.n →
    (c.l = 1 ∧ c.m = 1 ∧
      ∀ i k, (∑ j, R (c.x i j)) ≤ 4*q*R (c.y k i)) ∨
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ i j, R (c.x i j) = a) ∧ (∀ k i, R (c.y k i) = b) ∧
      c.n ≤ q^2 * (c.l:ℝ) ∧ c.l*(a+b) ≤ c.m*b)

/-- Target rate per unit output threshold: nearly the whole input rate counting X. -/
def payoff (R : c.Slot → ℝ) (q : ℝ) :=
  (1-20*q) * ∑ i, ∑ j, R (c.x i j)

end Chunk

/-- Decomposition into chunks. -/
structure Fleet where
  I : Type
  [finite : Fintype I]
  c : I → Chunk

instance (x : Fleet) : Fintype x.I := x.finite

namespace Fleet
variable (F : Fleet)
abbrev Slot := (i : F.I) × (F.c i).Slot
abbrev Entry := (i : F.I) × (F.c i).Entry

def x (k : F.I) (i : (F.c k).Col) (j : (F.c k).Lane) : F.Slot :=
  ⟨k,(F.c k).x i j⟩

def y (k : F.I) (r : (F.c k).Row) (i : (F.c k).Col) : F.Slot :=
  ⟨k,(F.c k).y r i⟩

def Wet (R : F.Slot → ℝ) (q : ℝ) :=
  ∀ k, (F.c k).Wet (fun s => R ⟨k,s⟩) q

/-- Credit formula: input rate contribution scaled by output threshold, chunkwise. -/
def payoff (R : F.Slot → ℝ) (q : ℝ) (height : F.I → ℝ) :=
  ∑ k, height k * (F.c k).payoff (fun s => R ⟨k,s⟩) q

end Fleet
end OAI.NumberTheory.EllipticRank.Apex
end
end
end
