import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootRepresentative
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameAtoms
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 两条坐标投影后的 Skolem 原子真值集

一个 Σ₁ 查询同时读取两条投影的实际输出，再比较在两个不同坐标上
取得的规范值。用源内的 κ 编号分离共同有限幂上的真值集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在同一编号槽上读出两份独立输入坐标，再分离命中的源内有限列。 -/
theoremₛ js_cover_early_root_skolem_reindex_truth_l (atom : Pr_name_atom)
    {ω κ K X R c c₀ A R₀ ρ α γ L u₀ a i b j n D p q : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (uX : M.mem u₀ X) (aX : M.mem a X) (iX : M.mem i X) (bX : M.mem b X) (jX : M.mem j X)
    (pX : M.mem p X) (qX : M.mem q X) :
    ∃ T, M.mem T X ∧ ∀ s, M.mem s T ↔ M.mem s D ∧ ∃ v w x y,
      Rd_entry_d s v p ∧ Rd_entry_d s w q ∧ M.mem x X ∧ M.mem y X ∧
      Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i v x ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ b j w y ∧ atom.read_d A x y := by
  let k := ZF.modelsKP Z
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) sx.1.2.1
  have dX := source.space_mem_l Z hn space
  have dK : M.MemberSubset D K := fun s hs =>
    (source.finite_l (ZF.modelsKP Z) s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)⟩
  obtain_dep ⟨e, eX, index⟩ := source.finite_index_l Z (projectum.1.mem lt)
  let σ : Env N 9 := ⟨fun t => [⟨D, dX⟩, ⟨e, eX⟩, ⟨p, pX⟩, ⟨q, qX⟩,
    ⟨i, iX⟩, ⟨a, aX⟩, ⟨j, jX⟩, ⟨b, bX⟩, ⟨u₀, uX⟩].get t, fun _ => ⟨u₀, uX⟩⟩
  let guard : Formula 1 13 := .conj (.mem (.bound 2) (.bound 4))
    (.conj (rd_entry0_m (.bound 2) (.bound 3) (.bound 5))
      (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 6))
        (rd_entry0_m (.bound 2) .newest (.bound 7))))
  let arg : Fin 7 → Term 13 := fun t =>
    [Term.bound 1, .bound 8, .bound 9, .newest, .bound 10, .bound 11, .bound 12].get t
  have dg : guard.IsDelta0 :=
    .conj (.mem ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
  have cg : guard.FreeClosed := ⟨⟨rfl, rfl⟩, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
    rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  have closed : ∀ t, (arg t).freeSupport = [] := by
    intro t
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun t => t.elim0))))))) t
  have cp := pr_name_pair_closed_l atom
  have cb := (Definitional.Formula.freeClosed_bind_iff_of_closed arg closed (pr_name_pair_m atom)).mpr cp
  obtain_dep ⟨ψ, hψ, cψ, read⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l guard cg)
    ((pr_name_pair_sigma1_l atom).bind_l arg) cb
  obtain_dep ⟨a₀, l, F, r, i₀, b₀, f, ha, iw, bw, ff, query⟩ :=
    pr_s1_query_l Z source.omega sx source.transitive (fun _ h => h) uX
      (.existsE (.existsE (.existsE hψ))) cψ σ (fun j => (σ.bound j).property)
  have row (z s v w : N.Domain) :
      Formula.satisfies ((((σ.push z).push s).push v).push w) ψ ↔
      (M.mem s.val D ∧ Rd_entry_d s.val z.val e ∧ Rd_entry_d s.val v.val p ∧ Rd_entry_d s.val w.val q) ∧
      ∃ x y, M.mem x X ∧ M.mem y X ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i v.val x ∧
        Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ b j w.val y ∧ atom.read_d A x y := by
    let η := (((σ.push z).push s).push v).push w
    have base : Formula.satisfies η (pr_base_m guard) ↔
        M.mem s.val D ∧ Rd_entry_d s.val z.val e ∧ Rd_entry_d s.val v.val p ∧ Rd_entry_d s.val w.val q := by
      rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) k sx source.transitive _ _ dg]
      simp only [guard, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1, pr_eval_l] <;> rfl
    let τ : Env N 7 := ⟨fun t => [v, ⟨i, iX⟩, ⟨a, aX⟩, w, ⟨j, jX⟩, ⟨b, bX⟩, ⟨u₀, uX⟩].get t,
      fun _ => ⟨u₀, uX⟩⟩
    have truth := pr_name_pair_read_l Z oa hx og hl sx (fun _ _ => Iff.rfl) τ atom
    refine (read η).trans (and_congr base ?_)
    refine (Formula.satisfies_bind_closed_l ⟨pr_name_pair_m atom, cp⟩ η .newest arg).trans ?_
    refine (Formula.closed_env_l _ cp ?_).trans truth
    funext t
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun t => t.elim0))))))) t
  let hit (s : M.Domain) := ∃ v w x y,
    Rd_entry_d s v p ∧ Rd_entry_d s w q ∧ M.mem x X ∧ M.mem y X ∧
    Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i v x ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ b j w y ∧ atom.read_d A x y
  have spec (z : N.Domain) : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X u₀ a₀ i₀ f z.val ↔
      ∃ s, M.mem s D ∧ Rd_entry_d s z.val e ∧ hit s := by
    refine (query z).trans ?_
    simp only [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨s, v, w, h⟩
      obtain ⟨⟨hs, sz, sv, sw⟩, x, y, xX, yX, fx, gy, lit⟩ := (row z s v w).mp h
      exact ⟨s.val, hs, sz, v.val, w.val, x, y, sv, sw, xX, yX, fx, gy, lit⟩
    · rintro ⟨s, hs, sz, v, w, x, y, sv, sw, xX, yX, fx, gy, lit⟩
      have vX := (rd_entry_transitive_l source.transitive pX sv).2
      have wX := (rd_entry_transitive_l source.transitive qX sw).2
      exact ⟨⟨s, source.transitive D dX s hs⟩, ⟨v, vX⟩, ⟨w, wX⟩,
        (row z _ _ _).mpr ⟨⟨hs, sz, sv, sw⟩, x, y, xX, yX, fx, gy, lit⟩⟩
  obtain_dep ⟨B, bX', bSpec⟩ := projectum.separation_l Z lt ha bw ff uX iw
  have marked z : M.mem z B ↔ M.mem z κ ∧ ∃ s, M.mem s D ∧ Rd_entry_d s z e ∧ hit s :=
    (bSpec z).trans (and_congr_right fun hz => spec ⟨z, source.transitive κ source.cardinal_mem z hz⟩)
  let χ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let env : Env M 2 := ⟨Fin.cases B (fun _ => e), fun _ => e⟩
  have entry s : χ.toUnarySchema.denote env s ↔ ∃ z, M.mem z B ∧ Rd_entry_d s z e := by
    simp only [χ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨T, tX, tSpec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive mx source.theory
    χ.toUnarySchema χ.delta0 env (Fin.cases bX' (fun _ => eX)) dX
  refine ⟨T, tX, fun s => ((tSpec s).trans (and_congr_right fun _ => entry s)).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hs, z, hz, sz⟩
    obtain_dep ⟨_, t, _, tz, yes⟩ := (marked z).mp hz
    have eq := index.2 t s z tz sz
    subst t
    exact ⟨hs, yes⟩
  · rintro ⟨hs, yes⟩
    obtain_dep ⟨z, hz, sz⟩ := index.1.2.2 s (dK s hs)
    exact ⟨hs, z, (marked z).mpr ⟨hz, s, hs, sz, yes⟩, sz⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
