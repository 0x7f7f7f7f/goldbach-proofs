import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStablePhalanxAppend

/-! # The first comparison exchange at the original root cut

The first active arrow after the two roots has the weasel root as its
predecessor.  The existing overflow obstruction can therefore be applied at
the original exchange cut `α`; no bound for the newly appended exchange
value is needed.  The only ambient cutoff hypothesis is `α ≤ τ`.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The root exchange index is strictly before the append index of the first
active arrow after the roots.  This keeps the two indices separate and is
the ordering premise used by the original overflow obstruction. -/
theoremₛ js_local_core_first_arrow_root_before_append_l
    {zero one β T Q G E Applied Degrees N L D i s : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (second : M.SuccessorOf one zero)
    (oneS : M.mem one s)
    (successor : M.SuccessorOf s i)
    (predecessor : It_pred_d T zero s) :
    M.mem zero i := by
  rcases (successor zero).mp predecessor.1 with zeroI | same
  · exact zeroI
  · have eq := Z.1.eq_of_same_members zero i same
    subst i
    have oOne : M.IsOrdinal one := tree.order.ordinal.mem tree.last_root
    rcases (successor one).mp oneS with oneZero | same
    · have oZero : M.IsOrdinal zero := oOne.mem second.predecessor_mem
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) zero
        (oZero.transitive one oneZero zero second.predecessor_mem)).elim
    · have eq := Z.1.eq_of_same_members one zero same
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) zero (eq ▸ second.predecessor_mem)).elim

/-- Exclude the first post-root owner measure at the original exchange cut.
The append index `i` and root exchange index `zero` are distinct inputs.
The proof consumes the existing earliest-exchange overflow obstruction at
`zero` and `α`, then discharges its stability clause from `α ≤ τ`.  In
particular, it assumes neither a new exchange value at `i` nor a bound for
that value by `τ`. -/
theoremₛ js_local_core_first_exchange_root_cut_excluded_l
    {ω Ω τ μ zero one β T Q G E Applied Degrees N L D α i s
      c w P R W S p κ ℓ F H U : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (second : M.SuccessorOf one zero)
    (hω : M.IsOmega ω)
    (sources : ∀ h d, Rd_entry_d h d Q → It_source_d Z ω d)
    (first : Js_first_exchange_d T E N)
    (exchangeNu : Rd_entry_d zero α N)
    (exchange : Rd_entry_d zero α L)
    (oneS : M.mem one s)
    (successor : M.SuccessorOf s i)
    (predecessor : It_pred_d T zero s)
    (move : Rd_entry_d i p E)
    (payload : It_payload_d p κ ℓ F)
    (ownerRow : Rd_entry_d i c Q)
    (rootRow : Rd_entry_d zero w Q)
    (exchangeData : ∀ h v l, M.mem h i → Rd_entry_d h v N → Rd_entry_d h l L →
      M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l P ∧
        ∀ a f, M.mem a l → M.mem f P → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a l)
    (mp : Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R) (tp : M.TransitiveSet P)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) w W S) (tx : M.TransitiveSet W)
    (oΩ : M.IsOrdinal Ω) (noΩ : ¬ M.mem Ω P)
    (height : Ra_height_d Ω W)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ ℓ F)
    (agree : Ea_agree_d ω κ P W)
    (cf : Js_internal_cofinality_d W κ μ)
    (measure : Js_owner_measure_d Z ω P κ ℓ F H U)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (ατ : α = τ ∨ M.mem α τ) :
    False := by
  have rootBeforeAppend :=
    js_local_core_first_arrow_root_before_append_l Z tree second oneS successor predecessor
  refine js_phalanx_exchange_overflow_obstruction_l Z hω sources first tree.nus
    successor predecessor rootBeforeAppend ownerRow rootRow move payload
    exchangeNu exchange exchangeData mp tp mx tx oΩ noΩ height loc agree cf measure ?_
  intro δ next bound _ _ _
  exact (js_local_core_comparison_cut_successor_excluded_l Z cf ambient next ατ) bound

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
