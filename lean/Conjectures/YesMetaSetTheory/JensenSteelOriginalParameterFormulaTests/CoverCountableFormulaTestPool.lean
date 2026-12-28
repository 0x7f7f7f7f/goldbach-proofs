import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.Model.SetTheory.Types.CanonicalSatisfaction

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Jcf_candidate_env_d / jcf_candidate_env_m (W Compat r s f) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ w ∈ W, kpair0_sat_l(w, r, s) ∧ rd_entry0_sat_l(w, f, Compat)⟫

theoremₛ jcf_candidate_env_exists_l
    {W R D E Compat r s : M.Domain}
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W R D) (compatible : Fn0_d W E Compat)
    (hr : M.mem r R) (hs : M.mem s D) :
    ∃ f, M.mem f E ∧ Jcf_candidate_env_d W Compat r s f := by
  obtain_dep ⟨w, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total r s
  have hw : M.mem w W := (product w).mpr ⟨r, hr, s, hs, pair⟩
  obtain_dep ⟨f, hf, edge⟩ := compatible.2.1 w hw
  exact ⟨f, hf, w, hw, pair, edge⟩

include Z in
theoremₛ jcf_candidate_env_unique_l
    {W E Compat r s f g : M.Domain} (compatible : Fn0_d W E Compat)
    (hf : Jcf_candidate_env_d W Compat r s f)
    (hg : Jcf_candidate_env_d W Compat r s g) : f = g := by
  obtain_dep ⟨w, _, pair, edge⟩ := hf
  obtain_dep ⟨w', _, pair', edge'⟩ := hg
  have same := kpair_unique_l M Z.1 pair pair'
  subst w'
  exact (fn0_function_l (ZF.modelsKP Z) compatible).1.2 w f g edge edge'

set_predicate Jcf_positive_d / jcf_positive_m (ω c D W Compat p T) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ z r, kpair0_sat_l(p, z, r) ∧
    ∀ s, s ∈ T ↔
      (s ∈ D ∧ ∃ f, Jcf_candidate_env_d(W, Compat, r, s, f) ∧ sc_sat_formula_l(ω, c, z, f))⟫

set_predicate Jcf_negative_d / jcf_negative_m (ω c D W Compat p T) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ z r, kpair0_sat_l(p, z, r) ∧
    ∀ s, s ∈ T ↔
      (s ∈ D ∧ ∃ f, Jcf_candidate_env_d(W, Compat, r, s, f) ∧ ¬ sc_sat_formula_l(ω, c, z, f))⟫

structure Js_countable_formula_test_pool_d
    (ω c X R D W E Compat D₀ N Pool Number Pos Neg : M.Domain) : Prop where
  code_nat : M.MemberSubset N ω
  codes : ∀ z, M.mem z N ↔ ∃ a, Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z
  candidate_product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W R D
  compatible : Fn0_d W E Compat
  environments : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X
  product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Pool N R
  number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) Number Pool ω
  positive : Fn0_d Pool D₀ Pos
  negative : Fn0_d Pool D₀ Neg
  positive_read : ∀ p T, Rd_entry_d p T Pos ↔
    M.mem p Pool ∧ Jcf_positive_d Z ω c D W Compat p T
  negative_read : ∀ p T, Rd_entry_d p T Neg ↔
    M.mem p Pool ∧ Jcf_negative_d Z ω c D W Compat p T

theoremₛ js_cover_countable_formula_test_pool_l
    {ω c X R D W E Compat D₀ : M.Domain}
    (hw : M.IsOmega ω) (candidateProduct : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W R D)
    (compatible : Fn0_d W E Compat) (environments : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ω) (power : M.IsPowerSetOf D₀ D) :
    ∃ N Pool Number Pos Neg,
      Js_countable_formula_test_pool_d Z ω c X R D W E Compat D₀ N Pool Number Pos Neg := by
  obtainₛ N, hN := ⟪z ∈ ω | ∃ a, sc_num_sat_l(ω, a, z)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have codeNat {a z} (h : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z) : M.mem z ω :=
    sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw h
  have codes : ∀ z, M.mem z N ↔ ∃ a, Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z := fun z =>
    (hN z).trans ⟨fun h => h.2, fun ⟨a, h⟩ => ⟨codeNat h, ⟨a, h⟩⟩⟩
  have nat : M.MemberSubset N ω := fun z hz => ((hN z).mp hz).1
  obtainₛ K, inc := ⟪N ↪ ω⟫ using (kp_pair_l (ZF.modelsKP Z)) via nat
  have smallN : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) N ω :=
    ⟨K, inc⟩
  obtainₛ Pool, product := ⟪N × R⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨Number, number⟩ := ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw smallN small product
  obtainₛ Pos, posFn, posRead := ⟪p ∈ Pool ↦ T ∈ D₀ |
    Jcf_positive_d(ω, c, D, W, Compat, p, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain_dep ⟨z, _, r, _, pair⟩ := (product p).mp hp
    obtainₛ T, read := ⟪s ∈ D |
      ∃ f, Jcf_candidate_env_d(W, Compat, r, s, f) ∧ sc_sat_formula_l(ω, c, z, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
    exact ⟨T, z, r, pair, read⟩
  case unique =>
    intro p _ T U hT hU
    obtain_dep ⟨z, r, pair, readT⟩ := hT
    obtain_dep ⟨z', r', pair', readU⟩ := hU
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    exact Z.1.eq_of_same_members T U fun s => (readT s).trans (readU s).symm
  case bound =>
    intro p T _ hT
    obtain_dep ⟨z, r, pair, readT⟩ := hT
    exact (power T).mpr fun s hs => ((readT s).mp hs).1
  have positive : Fn0_d Pool D₀ Pos := fn0_of_function_l (ZF.modelsKP Z) posFn
  obtainₛ Neg, negFn, negRead := ⟪p ∈ Pool ↦ T ∈ D₀ |
    Jcf_negative_d(ω, c, D, W, Compat, p, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain_dep ⟨z, _, r, _, pair⟩ := (product p).mp hp
    obtainₛ T, read := ⟪s ∈ D |
      ∃ f, Jcf_candidate_env_d(W, Compat, r, s, f) ∧ ¬ sc_sat_formula_l(ω, c, z, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
    exact ⟨T, z, r, pair, read⟩
  case unique =>
    intro p _ T U hT hU
    obtain_dep ⟨z, r, pair, readT⟩ := hT
    obtain_dep ⟨z', r', pair', readU⟩ := hU
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    exact Z.1.eq_of_same_members T U fun s => (readT s).trans (readU s).symm
  case bound =>
    intro p T _ hT
    obtain_dep ⟨z, r, pair, readT⟩ := hT
    exact (power T).mpr fun s hs => ((readT s).mp hs).1
  have negative : Fn0_d Pool D₀ Neg := fn0_of_function_l (ZF.modelsKP Z) negFn
  refine ⟨N, Pool, Number, Pos, Neg, ⟨nat, codes, candidateProduct, compatible, environments,
    product, number, positive, negative, posRead, negRead⟩⟩

theoremₛ js_countable_formula_test_pool_candidate_l
    {ω c X R D W E Compat D₀ N Pool Number Pos Neg p s : M.Domain}
    (pool : Js_countable_formula_test_pool_d Z ω c X R D W E Compat D₀ N Pool Number Pos Neg)
    (hw : M.IsOmega ω) (hp : M.mem p Pool) (hs : M.mem s D) :
    ∃ z r f a Tpos Tneg, M.mem z N ∧ M.mem r R ∧ M.mem f E ∧
      KPair_d M p z r ∧ Jcf_candidate_env_d W Compat r s f ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω X ∧ Rd_entry_d p Tpos Pos ∧ Rd_entry_d p Tneg Neg ∧
      (M.mem s Tpos ↔ Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c z f) ∧
      (M.mem s Tneg ↔ ¬ Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c z f) ∧
      (M.mem s Tpos ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f) ∧
      (M.mem s Tneg ↔ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f) ∧
      (M.mem s Tpos ↔ ¬ M.mem s Tneg) ∧
      (M.mem s Tneg ↔ ¬ M.mem s Tpos) := by
  obtain_dep ⟨z, hz, r, hr, pair⟩ := (pool.product p).mp hp
  obtain_dep ⟨a, code⟩ := (pool.codes z).mp hz
  obtain_dep ⟨f, hf, env⟩ :=
    jcf_candidate_env_exists_l Z pool.candidate_product pool.compatible hr hs
  obtain_dep ⟨Tpos, _, positiveRow⟩ := pool.positive.2.1 p hp
  obtain_dep ⟨Tneg, _, negativeRow⟩ := pool.negative.2.1 p hp
  obtain_dep ⟨z₁, r₁, pair₁, readPos⟩ := ((pool.positive_read p Tpos).mp positiveRow).2
  obtain_dep ⟨z₂, r₂, pair₂, readNeg⟩ := ((pool.negative_read p Tneg).mp negativeRow).2
  obtain ⟨sameZ₁, sameR₁⟩ := kpair_injective_l M pair₁ pair
  obtain ⟨sameZ₂, sameR₂⟩ := kpair_injective_l M pair₂ pair
  subst z₁ r₁ z₂ r₂
  have actual : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω X := (pool.environments f).mp hf
  have positiveRaw : M.mem s Tpos ↔ Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c z f := by
    constructor
    · intro h
      obtain_dep ⟨_, f', env', sat⟩ := (readPos s).mp h
      have same := jcf_candidate_env_unique_l Z pool.compatible env' env
      subst f'
      exact sat
    · intro sat
      exact (readPos s).mpr ⟨hs, f, env, sat⟩
  have negativeRaw : M.mem s Tneg ↔ ¬ Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c z f := by
    constructor
    · intro h
      obtain_dep ⟨_, f', env', noSat⟩ := (readNeg s).mp h
      have same := jcf_candidate_env_unique_l Z pool.compatible env' env
      subst f'
      exact noSat
    · intro noSat
      exact (readNeg s).mpr ⟨hs, f, env, noSat⟩
  have decode : Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c z f ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f :=
    sc_sat_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw code
  have negativeDecode : ¬ Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c z f ↔ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f :=
    ⟨fun h sat => h (decode.mpr sat), fun h sat => h (decode.mp sat)⟩
  have positiveSat : M.mem s Tpos ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f := positiveRaw.trans decode
  have negativeSat : M.mem s Tneg ↔ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f := negativeRaw.trans negativeDecode
  have positiveNotNegative : M.mem s Tpos ↔ ¬ M.mem s Tneg :=
    positiveSat.trans ⟨fun sat negative => (negativeSat.mp negative) sat,
      fun noNegative => Classical.byContradiction fun noSat => noNegative (negativeSat.mpr noSat)⟩
  have negativeNotPositive : M.mem s Tneg ↔ ¬ M.mem s Tpos :=
    negativeSat.trans ⟨fun noSat positive => noSat (positiveSat.mp positive),
      fun noPositive sat => noPositive (positiveSat.mpr sat)⟩
  exact ⟨z, r, f, a, Tpos, Tneg, hz, hr, hf, pair, env, code, actual, positiveRow, negativeRow,
    positiveRaw, negativeRaw, positiveSat, negativeSat, positiveNotNegative, negativeNotPositive⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
