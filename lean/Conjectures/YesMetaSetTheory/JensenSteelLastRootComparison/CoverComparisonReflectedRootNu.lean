import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedRootStability.PhalanxCoverAppendExchange

/-! # 原反射根的两个交换点

Jensen–Steel 4.5、5.5–5.7。把同一个反射截点加到原终点的 ν 列。
利用 λ 列的基数证书控制旧 ν 值，再从实际比较树的根前缀读取末根之前
的交换行和旧根界。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原终点 t 成为新末根 a 的前一根。新 ν 表保留旧值并在 t 记录 κ。 -/
structure Js_cover_reflected_root_nus_d (t a N Nroot κ : M.Domain) : Prop where
  tip : M.SuccessorOf a t
  sequence : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) Nroot a
  rows : ∀ i ν, Rd_entry_d i ν Nroot ↔ Rd_entry_d i ν N ∨ i = t ∧ ν = κ
  bounded : ∀ i ν, Rd_entry_d i ν Nroot → M.MemberSubset ν κ

/-- 构造实际 ν 列，而 λ 列沿用 Claim 5.5 的同一反射根和截点。
    原 phalanx 的 ν≤λ 条件和 λ 列的界一同控制追加前的每个 ν 值。 -/
theoremₛ js_cover_append_reflected_nus_l
    {r t a T Q G E Applied Degree N L D Lroot Ebar Wbar κ : M.Domain}
    (old : Js_phalanx_tables_d Z r a T Q G E Applied Degree N L D)
    (tip : M.SuccessorOf a t)
    (appended : Js_cover_appended_exchanges_d Z t a Q E L Lroot Ebar Wbar κ)
    (oldGap : ∀ i ν ell, Rd_entry_d i ν N → Rd_entry_d i ell L → M.MemberSubset ν ell) :
    ∃ Nroot, Js_cover_reflected_root_nus_d Z t a N Nroot κ := by
  have oa := old.order.ordinal
  have oldDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) t N := by
    intro i
    constructor
    · intro hi
      obtain_dep ⟨ell, row⟩ := (appended.graph.2.2 i).mp (oa.transitive t tip.predecessor_mem i hi)
      rcases (appended.rows i ell).mp row with prior | ⟨eq, _⟩
      · exact (old.nu_domain i).mpr ((old.lambda_domain i).mp ⟨ell, prior⟩)
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) t (eq ▸ hi)).elim
    · intro row
      obtain_dep ⟨j, hj, step⟩ := (old.nu_domain i).mp row
      rcases (tip i).mp (oa.transitive j hj i step.predecessor_mem) with hi | same
      · exact hi
      · have eq := Z.1.eq_of_same_members i t same
        subst i
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (Structure.SuccessorOf.eq Z.1 step tip ▸ hj)).elim
  have oldSequence : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) N t := ⟨oa.mem tip.predecessor_mem, old.nus, oldDomain⟩
  obtain_dep ⟨Nroot, sequence, rows⟩ :=
    Structure.IsSequenceOfLength.exists_append (value := κ) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z)) oldSequence oa tip
  refine ⟨Nroot, tip, sequence, rows, ?_⟩
  intro i ν row
  rcases (rows i ν).mp row with prior | ⟨_, eq⟩
  · obtain_dep ⟨ell, read⟩ := (old.lambda_domain i).mpr ((old.nu_domain i).mp ⟨ν, prior⟩)
    have gap := oldGap i ν ell prior read
    have upper := (appended.cardinals i ell ((appended.rows i ell).mpr (Or.inl read))).1
    exact upper.elim (fun same x hx => same ▸ gap x hx)
      (fun lt x hx => appended.ordinal.transitive ell lt x (gap x hx))
  · exact fun x hx => eq ▸ hx

/-- Read the original comparison ν table from its root restriction. The row
    at t is used by the last-root branch, and all old-root rows are bounded
    by the same cut in the exclusion argument. -/
theoremₛ Js_cover_reflected_root_nus_d.comparison_l
    {t a b T Q G E A K N L D
      Troot Qroot Groot Eroot Aroot Kroot Nroot Lroot Droot Nold κ : M.Domain}
    (appended : Js_cover_reflected_root_nus_d Z t a Nold Nroot κ)
    (rootLength : M.SuccessorOf b a)
    (rootPart : Js_phalanx_restriction_d b T Q G E A K N L D
      Troot Qroot Groot Eroot Aroot Kroot Nroot Lroot Droot) :
    M.mem t a ∧ Rd_entry_d t κ N ∧
      ∀ i ν, M.mem i a → Rd_entry_d i ν N → M.MemberSubset ν κ := by
  have ta := appended.tip.predecessor_mem
  have row : Rd_entry_d t κ Nroot := (appended.rows t κ).mpr (Or.inr ⟨rfl, rfl⟩)
  have oa := appended.sequence.1
  refine ⟨ta, ((rootPart.nu t κ).mp row).2, ?_⟩
  intro i ν ia original
  obtain_dep ⟨j, oj, step⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (oa.mem ia)
  have jb : M.mem j b := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj oa with eq | lt | gt
    · exact eq.symm ▸ rootLength.predecessor_mem
    · exact (rootLength j).mpr (Or.inl lt)
    · rcases (step a).mp gt with ai | same
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (oa.transitive i ia a ai)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members a i same ▸ ia)).elim
  exact appended.bounded i ν ((rootPart.nu i ν).mpr ⟨⟨j, jb, step⟩, original⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
