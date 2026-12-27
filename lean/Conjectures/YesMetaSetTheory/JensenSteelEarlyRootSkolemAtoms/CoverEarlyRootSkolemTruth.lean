import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootRepresentative
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameAtoms
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # Skolem 代表的实际原子真值集

把原有限幂的各点送进层内的 κ 编号。对编号编译统一的 Σ₁ 查询，
在第一投影以下分离命中的编号，再沿同一编号回拉真值集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_early_root_sigma1_separate_l
    {ω κ K X R c c₀ A R₀ ρ u₀ n D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (hn : M.mem n ω) (space : Ep_space_d κ n D) (uX : M.mem u₀ X)
    {m : Nat} {φ : Formula 1 (m + 1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) sx.1.2.1) m) :
    ∃ T, M.mem T X ∧ ∀ s, M.mem s T ↔ ∃ hs : M.mem s D,
      Formula.satisfies (η.push ⟨s, source.transitive D (source.space_mem_l Z hn space) s hs⟩) φ := by
  let k := ZF.modelsKP Z
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) sx.1.2.1
  have dX := source.space_mem_l Z hn space
  have dK : M.MemberSubset D K := fun s hs =>
    (source.finite_l (ZF.modelsKP Z) s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)⟩
  obtain_dep ⟨e, eX, index⟩ := source.finite_index_l Z (projectum.1.mem lt)
  let σ : Env N (m + 2) := ⟨Fin.cases ⟨D, dX⟩ (Fin.cases ⟨e, eX⟩ η.bound), fun _ => ⟨u₀, uX⟩⟩
  let guard : Formula 1 (m + 4) :=
    .conj (.mem .newest (.bound 2)) (rd_entry0_m .newest (.bound 1) (.bound 3))
  let arg : Fin (m + 1) → Term (m + 4) :=
    Fin.cases .newest (fun j => .bound j.succ.succ.succ.succ)
  have dg : guard.IsDelta0 := .conj (.mem ..) (rd_entry0_delta_l ..)
  have cg : guard.FreeClosed := ⟨⟨rfl, rfl⟩, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  obtain_dep ⟨ψ, hψ, cψ, read⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l guard cg) (hφ.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (Fin.cases rfl (fun _ => rfl)) φ).mpr cφ)
  obtain_dep ⟨a, l, F, r, i, b, f, ha, iw, bw, ff, query⟩ :=
    pr_s1_query_l Z source.omega sx source.transitive (fun _ h => h) uX
      (.existsE hψ) cψ σ (fun j => (σ.bound j).property)
  have row (z s : N.Domain) : Formula.satisfies ((σ.push z).push s) ψ ↔
      (M.mem s.val D ∧ Rd_entry_d s.val z.val e) ∧ Formula.satisfies (η.push s) φ := by
    have base : Formula.satisfies ((σ.push z).push s) (pr_base_m guard) ↔
        M.mem s.val D ∧ Rd_entry_d s.val z.val e := by
      rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) k sx source.transitive _ _ dg]
      simp only [guard, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1, pr_eval_l]
      rfl
    have truth : Formula.satisfies ((σ.push z).push s) (φ.bind arg) ↔ Formula.satisfies (η.push s) φ := by
      refine (Formula.satisfies_bind_closed_l ⟨φ, cφ⟩ _ .newest arg).trans ?_
      apply Formula.closed_env_l _ cφ
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    exact (read ((σ.push z).push s)).trans (and_congr base truth)
  let hit (s : M.Domain) (hs : M.mem s D) :=
    Formula.satisfies (η.push ⟨s, source.transitive D dX s hs⟩) φ
  have spec (z : N.Domain) : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X u₀ a i f z.val ↔
      ∃ s, ∃ hs : M.mem s D, Rd_entry_d s z.val e ∧ hit s hs := by
    refine (query z).trans ((Formula.satisfies_exists_iff ..).trans ⟨?_, ?_⟩)
    · rintro ⟨s, good⟩
      obtain ⟨⟨hs, sz⟩, yes⟩ := (row z s).mp good
      exact ⟨s.val, hs, sz, yes⟩
    · rintro ⟨s, hs, sz, yes⟩
      exact ⟨⟨s, source.transitive D dX s hs⟩, (row z _).mpr ⟨⟨hs, sz⟩, yes⟩⟩
  obtain_dep ⟨B, bX, bSpec⟩ := projectum.separation_l Z lt ha bw ff uX iw
  have marked z : M.mem z B ↔ M.mem z κ ∧ ∃ s, ∃ hs : M.mem s D, Rd_entry_d s z e ∧ hit s hs :=
    (bSpec z).trans (and_congr_right fun hz => spec ⟨z, source.transitive κ source.cardinal_mem z hz⟩)
  let χ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let τ : Env M 2 := ⟨Fin.cases B (fun _ => e), fun _ => e⟩
  have entry s : χ.toUnarySchema.denote τ s ↔ ∃ z, M.mem z B ∧ Rd_entry_d s z e := by
    simp only [χ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨T, tX, tSpec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive mx source.theory
    χ.toUnarySchema χ.delta0 τ (Fin.cases bX (fun _ => eX)) dX
  refine ⟨T, tX, fun s => ((tSpec s).trans (and_congr_right fun _ => entry s)).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hs, z, hz, sz⟩
    obtain_dep ⟨_, t, ht, tz, yes⟩ := (marked z).mp hz
    have eq := index.2 t s z tz sz
    subst t
    exact ⟨hs, yes⟩
  · rintro ⟨hs, yes⟩
    obtain_dep ⟨z, hz, sz⟩ := index.1.2.2 s (dK s hs)
    exact ⟨hs, z, (marked z).mpr ⟨hz, s, hs, sz, yes⟩, sz⟩

/-- 两个共用默认值的规范项在原有限幂上的原子真值集属于原施加模型。 -/
theoremₛ js_cover_early_root_skolem_truth_l (atom : Pr_name_atom)
    {ω κ K X R c c₀ A R₀ ρ α γ L u₀ a i b j n D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (uX : M.mem u₀ X) (aX : M.mem a X) (iX : M.mem i X) (bX : M.mem b X) (jX : M.mem j X) :
    ∃ T, M.mem T X ∧ ∀ s, M.mem s T ↔ M.mem s D ∧ ∃ x y, M.mem x X ∧ M.mem y X ∧
      Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i s x ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ b j s y ∧ atom.read_d A x y := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) sx.1.2.1
  let η : Env N 5 := ⟨fun t => [⟨i, iX⟩, ⟨a, aX⟩, ⟨j, jX⟩, ⟨b, bX⟩, ⟨u₀, uX⟩].get t, fun _ => ⟨u₀, uX⟩⟩
  let arg : Fin 7 → Term 6 := fun t =>
    [Term.newest, .bound 1, .bound 2, .newest, .bound 3, .bound 4, .bound 5].get t
  have closed : ∀ t, (arg t).freeSupport = [] := by
    intro t
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))))) t
  have cp := pr_name_pair_closed_l atom
  have cb := (Definitional.Formula.freeClosed_bind_iff_of_closed arg closed (pr_name_pair_m atom)).mpr cp
  obtain_dep ⟨T, tX, read⟩ := js_cover_early_root_sigma1_separate_l Z source mx sx projectum lt
    hn space uX ((pr_name_pair_sigma1_l atom).bind_l arg) cb η
  have point (s : N.Domain) : Formula.satisfies (η.push s) ((pr_name_pair_m atom).bind arg) ↔
      ∃ x y, M.mem x X ∧ M.mem y X ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i s.val x ∧
        Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ b j s.val y ∧ atom.read_d A x y := by
    let τ : Env N 7 := ⟨fun t => [s, ⟨i, iX⟩, ⟨a, aX⟩, s, ⟨j, jX⟩, ⟨b, bX⟩, ⟨u₀, uX⟩].get t,
      fun _ => ⟨u₀, uX⟩⟩
    refine (Formula.satisfies_bind_closed_l ⟨pr_name_pair_m atom, cp⟩ _ .newest arg).trans ?_
    refine (Formula.closed_env_l _ cp ?_).trans (pr_name_pair_read_l Z oa hx og hl sx (fun _ _ => Iff.rfl) τ atom)
    funext t
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))))) t
  exact ⟨T, tX, fun s => (read s).trans ⟨fun ⟨hs, yes⟩ => ⟨hs, (point _).mp yes⟩,
    fun ⟨hs, yes⟩ => ⟨hs, (point _).mpr yes⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
