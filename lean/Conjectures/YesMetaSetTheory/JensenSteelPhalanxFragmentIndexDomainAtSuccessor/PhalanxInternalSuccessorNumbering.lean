import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import YesMetaZFC.Model.SetTheory.Source.Relation

/-! # 原施加前驱中低于 κ⁺ 的实际编号

若 κ⁺ 以下的序数不能在原载体中注入 κ，则它也没有由 κ 以下序数给出的原
内部双射。把它用作截界会在原有 κ⁺ 之下再构造一个内部 κ⁺，违反最小性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一个原 `κ⁺` 证书给出后继基数性，并为每个较小序数提供属于原
    载体的、指向 `κ` 的实际单射图。 -/
theoremₛ js_phalanx_internal_successor_numbering_l
    {ω κ K N R ν : M.Domain} (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R)
    (next : Js_internal_cardinal_successor_d Z N κ ν) :
    M.IsOrdinal ν ∧ M.mem κ ν ∧ M.mem ν N ∧
      (∀ ζ f, M.mem ζ ν → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ν) ∧
      (∀ μ, M.mem μ ν → ∃ q, M.mem q N ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q μ κ) := by
  obtain_dep ⟨trans, pairs, hκ, hν, card⟩ := next
  let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, hκ⟩⟩
  let W := rt_model_l N ne
  let J := rt_pair_l trans ne Z.1 pairs
  let a : W.Domain := ⟨κ, hκ⟩
  let b : W.Domain := ⟨ν, hν⟩
  change W.IsCardinalSuccessor J b a at card
  have oν : M.IsOrdinal ν := (rt_ordinal_iff_l trans ne (ZF.modelsKP Z) b).mp card.1.1
  have κν : M.mem κ ν := card.2.1
  refine ⟨oν, κν, hν, ?_, ?_⟩
  · intro ζ f ζν fN bf
    let x : W.Domain := ⟨ζ, trans ν hν ζ ζν⟩
    let g : W.Domain := ⟨f, fN⟩
    exact card.1.2 x ζν ⟨g, (rt_bijection_l trans ne Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs g x b).mpr bf⟩
  · intro μ μν
    have hμ := trans ν hν μ μν
    have oμ := oν.mem μν
    have oκ := oν.mem κν
    obtain_dep ⟨_, model⟩ := source.code
    have incl (bound : M.MemberSubset μ κ) :
        ∃ q, M.mem q N ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q μ κ := by
      obtain_dep ⟨g, gN, identity, diag⟩ :=
        sc_identity_l Z source.omega source.transitive model source.theory hμ
      exact ⟨g, gN, ⟨fn0_function_l (ZF.modelsKP Z) (identity.mono_target_l bound), fun x y z xz yz =>
        ((diag x z).mp xz).2.trans ((diag y z).mp yz).2.symm⟩⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oμ oκ with equal | small | large
    · exact incl (fun x hx => equal ▸ hx)
    · exact incl (oκ.transitive μ small)
    · apply Classical.byContradiction
      intro missing
      have noShort ζ f (short : ζ = κ ∨ M.mem ζ κ) (fN : M.mem f N)
          (bf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ μ) : False := by
        have ζN := short.elim (fun eq => eq.symm ▸ hκ) (trans κ hκ ζ)
        have bound : M.MemberSubset ζ κ :=
          short.elim (fun eq x hx => eq ▸ hx) (oκ.transitive ζ)
        obtainₛ q, inv, flipped := ⟪invₛ(f)⟫ via bf
        have fn := fn0_of_function_l (ZF.modelsKP Z) inv.1.1
        have qN := sc_inverse_mem_l Z source.omega source.transitive model source.theory ζN hμ fN fn flipped
        exact missing ⟨q, qN, ⟨fn0_function_l (ZF.modelsKP Z) (fn.mono_target_l bound), inv.1.2⟩⟩
      obtain_dep ⟨δ, nextδ, δμ⟩ :=
        js_phalanx_internal_successor_bound_l Z source hμ oμ large noShort
      have δν : M.mem δ ν := δμ.elim (fun eq => eq.symm ▸ μν) (oν.transitive μ μν δ)
      obtain_dep ⟨_, _, _, δN, cardδ⟩ := nextδ
      let d : W.Domain := ⟨δ, δN⟩
      change W.IsCardinalSuccessor J d a at cardδ
      rcases card.2.2 d cardδ.1 cardδ.2.1 with equal | νδ
      · have eq : ν = δ := congrArg Subtype.val equal
        exact KP.mem_irrefl_d (ZF.modelsKP Z) ν (eq.symm ▸ δν)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) ν (oν.transitive δ δν ν νδ)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
