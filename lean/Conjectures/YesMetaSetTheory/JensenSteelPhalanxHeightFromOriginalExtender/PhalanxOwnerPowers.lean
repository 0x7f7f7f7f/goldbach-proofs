import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint

/-! # 原后继扩张子决定的相对幂集

原拥有者中的有限列空间有一个由原扩张子给出的主分量。将该分量与
其成员在同一有限列空间中的补集族取并，得到拥有者中的实际相对幂集。
这为 Jensen–Steel 引理 4.8 的后继高度反证提供原回返测度的幂集数据。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一源内的主分量及其补集纤维精确枚举该源的相对幂集。 -/
private theoremₛ js_phalanx_power_from_principal_l
    {ω c X R D a U : M.Domain} (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hD : M.mem D X) (ha : M.mem a D) (hU : M.mem U X)
    (principal : ∀ B, M.mem B X → (M.mem B U ↔ M.MemberSubset B D ∧ M.mem a B)) :
    ∃ P, M.mem P X ∧ Source_d X D P := by
  let φ : BinarySchema 0 := { code := closedₛ .neg (.mem (.bound 1) .newest) }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => D⟩
  have read x B : φ.denote ρ x B ↔ ¬ M.mem x B := by
    rw [BinarySchema.denote_iff]
    simp only [φ, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff] <;> rfl
  obtain_dep ⟨G, hG, _, graph⟩ := sc_relation_source_l Z hw tr model theory φ
    (by simp only [schema_read, φ]; exact .neg (.mem ..)) ρ (fun i => Fin.elim0 i) hD hU
  have entry x B : Rd_entry_d x B G ↔ M.mem x D ∧ M.mem B U ∧ ¬ M.mem x B :=
    (graph x B).trans (and_congr_right fun _ => and_congr_right fun _ => read x B)
  have algebra := theory.algebra_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) tr model
  obtain_dep ⟨C, hC, fibers⟩ := algebra.fibers G U hG hU
  obtain_dep ⟨S, hS, pair⟩ := algebra.pair U C hU hC
  obtain_dep ⟨P, hP, union⟩ := algebra.union S hS
  have members B : M.mem B P ↔ M.mem B U ∨ M.mem B C := by
    refine (union B).trans ⟨?_, ?_⟩
    · rintro ⟨A, hA, hB⟩
      rcases (pair A).mp hA with rfl | rfl
      · exact Or.inl hB
      · exact Or.inr hB
    · rintro (hB | hB)
      · exact ⟨U, (pair U).mpr (Or.inl rfl), hB⟩
      · exact ⟨C, (pair C).mpr (Or.inr rfl), hB⟩
  refine ⟨P, hP, fun B => ⟨?_, ?_⟩⟩
  · intro hB
    have hBX := tr P hP B hB
    refine ⟨hBX, ?_⟩
    rcases (members B).mp hB with h | h
    · exact ((principal B hBX).mp h).1
    · obtain_dep ⟨A, _, fiber⟩ := (fibers B).mp h
      exact fun x hx => ((entry x A).mp ((fiber x).mp hx)).1
  · rintro ⟨hB, sub⟩
    classical
    by_cases inside : M.mem a B
    · exact (members B).mpr (Or.inl ((principal B hB).mpr ⟨sub, inside⟩))
    let ψ : UnarySchema 1 := { code := closedₛ .neg (.mem .newest (.bound 1)) }
    let η : Env M 1 := ⟨fun _ => B, fun _ => D⟩
    have test x : ψ.denote η x ↔ ¬ M.mem x B := by
      simp only [ψ, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff] <;> rfl
    obtain_dep ⟨A, hA, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw tr model theory ψ
      (by simp only [schema_read, ψ]; exact .neg (.mem ..)) η (fun _ => hB) hD
    have complement x : M.mem x A ↔ M.mem x D ∧ ¬ M.mem x B :=
      (spec x).trans (and_congr_right fun _ => test x)
    have hAU := (principal A hA).mpr
      ⟨fun x hx => ((complement x).mp hx).1, (complement a).mpr ⟨ha, inside⟩⟩
    refine (members B).mpr (Or.inr ((fibers B).mpr ⟨A, hAU, fun x => ⟨?_, ?_⟩⟩))
    · intro hx
      exact (entry x A).mpr ⟨sub x hx, hAU, fun h => ((complement x).mp h).2 hx⟩
    · intro hx
      obtain ⟨hxD, _, hxA⟩ := (entry x A).mp hx
      exact Classical.byContradiction (fun no => hxA ((complement x).mpr ⟨hxD, no⟩))

/-- 从原所属判断读出临界点以下的常值支撑及其主分量，构造每个有限
    `κ` 列空间的实际相对幂集。 -/
theoremₛ js_phalanx_owner_finite_powers_l
    {ω K X R κ L F : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R κ L F) :
    ∀ n D, M.mem n ω → M.mem D X → Ep_space_d κ n D →
      ∃ P, M.mem P X ∧ Source_d X D P := by
  intro n D hn hD space
  obtain_dep ⟨hw, hκ, hL, hF, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  obtain_dep ⟨c, model⟩ := owner.code
  let nx : Nonempty {x // M.mem x X} := ⟨⟨ω, hw⟩⟩
  let N := rt_model_l X nx
  let w : N.Domain := ⟨ω, hw⟩
  let k : N.Domain := ⟨κ, hκ⟩
  let l : N.Domain := ⟨L, hL⟩
  let e : N.Domain := ⟨F, hF⟩
  let J := rt_pair_l owner.transitive nx Z.1 (owner.algebra_l (ZF.modelsKP Z)).pair
  let ρ : Env N 4 := ⟨Fin.cases e (Fin.cases l (Fin.cases k (fun _ => w))), fun _ => w⟩
  have pre : Ex_short_d J w k l e :=
    (ex_short_sat_l J (rt_model_ext_l Z.1 owner.transitive nx) ρ (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  have ωκ : M.mem ω κ := pre.uncountable
  have κL : M.mem κ L := pre.above
  have ord := loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code
  have small := sc_ordinal_small_l Z owner.omega owner.transitive model owner.theory hκ ord.1
  obtain_dep ⟨_, source⟩ := owner.rebase_l hκ (ord.1.transitive ω ωκ) small
  obtainₛ a, fn, _ := ⟪n ↦ ω⟫ using (kp_pair_l (ZF.modelsKP Z)) via ωκ
  have aκ := fn0_of_function_l (ZF.modelsKP Z) fn
  have aL := aκ.mono_target_l (ord.2.transitive κ κL)
  have ha := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive (owner.algebra_l (ZF.modelsKP Z)).pair
    (owner.algebra_l (ZF.modelsKP Z)).union hw (owner.transitive κ hκ) hn aκ
  let n' : N.Domain := ⟨n, owner.transitive ω hw n hn⟩
  let a' : N.Domain := ⟨a, ha⟩
  obtain_dep ⟨U, aU⟩ :=
    pre.measures.total n' a' hn ((rt_fn_l owner.transitive nx Z.1 n' l a').mpr aL)
  have row := (rt_entry_l owner.transitive nx Z.1 a' U e).mp aU
  exact js_phalanx_power_from_principal_l Z owner.omega owner.transitive model owner.theory
    hD ((space a).mpr aκ) U.property (fun B hB =>
      (loc.principal_l Z source hn aκ row hB).trans
        (and_congr ⟨fun h x hx => (space x).mpr (h x hx), fun h x hx => (space x).mp (h x hx)⟩ Iff.rfl))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
